import LowRankSOS.Ternary

/-! # A quartic decrease that the Hessian misses -/

noncomputable section
open Filter Topology
namespace LowRankSOS.Ternary

def escape (t : ℝ) : Factors :=
  point + t • (![![0,0,0,0,2,0], ![0,0,0,-4,0,0], 0] : Factors) +
    t^2 • (![![0,0,0,0,0,-4], 0, ![0,0,0,0,0,-1]] : Factors)

theorem escape_zero : escape 0 = point := by simp [escape]

set_option maxHeartbeats 1000000 in
theorem loss_escape (t : ℝ) :
    loss target (escape t) = 1 + t^4 * (-34 + 256*t^2 + 289*t^4) := by
  simp [loss, sqNorm, Fin.sum_univ_succ, sos, square, escape, point, target]
  ring

/-- A negative fourth-order term gives smaller loss arbitrarily close to the candidate. -/
theorem not_localMin : ¬ IsLocalMin (loss target) point := by
  intro h
  rw [← escape_zero] at h
  have hc : Continuous escape := by unfold escape; fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), loss target (escape 0) ≤ loss target (escape t) :=
    h.comp_continuous hc.continuousAt
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), -34 + 256*t^2 + 289*t^4 < 0 :=
    (show Continuous (fun t : ℝ => -34 + 256*t^2 + 289*t^4) by fun_prop).continuousAt
      |>.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨t, ⟨hle, hn⟩, ht⟩ := ((hnear.and hneg).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin |>.exists
  change 0 < t at ht
  rw [escape_zero, loss_point, loss_escape] at hle
  exact (not_lt_of_ge hle) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hn))

/-- Varying only the z² coefficient of the first quadratic increases the loss. -/
theorem not_localMax : ¬ IsLocalMax (loss target) point := by
  let v : Factors := ![![0,0,0,0,0,1], 0, 0]
  have he (t : ℝ) : loss target (point + t • v) = 1 + 14*t^2 + t^4 := by
    simp [loss, sqNorm, Fin.sum_univ_succ, sos, square, point, target, v]
    ring
  intro h
  have hc : Continuous (fun t : ℝ => point + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => point + t • v) (𝓝[>] 0) (𝓝 point) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, loss target (point + t • v) ≤ loss target point :=
    ht.eventually h
  obtain ⟨t, hle, hpos⟩ := (hh.and self_mem_nhdsWithin).exists
  change 0 < t at hpos
  rw [he, loss_point] at hle
  linarith only [hle, show 0 < t^2 by positivity, show 0 < t^4 by positivity]

theorem target_positive (x y z : ℝ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < eval₄ target x y z := by
  rw [target_eval]
  rcases h with h | h | h <;> positivity

end LowRankSOS.Ternary
