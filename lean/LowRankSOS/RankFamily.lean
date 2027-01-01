import LowRankSOS.RankNorm

/-! # No degree-independent rank works uniformly over inner products

At the limiting parameter s=0, vanishing of the penalty requires every
entry of b to vanish at nodes 1,...,r-1. Thus every entry is a multiple of
one cardinal polynomial. The cross product with the independent top row
can then vanish only for b=0. Compactness gives stability for positive s.
-/

noncomputable section
open Polynomial Finset Filter Topology
namespace LowRankSOS.Family

variable {n : ℕ}

def penalty (s : ℝ) (a b : Row n) := energy n (cross a b) - test n s (cross b b)

private theorem zero_test (b : Row n) :
    test n 0 (cross b b) = -∑ j ∈ (univ : Finset (Idx n)).erase 0, ∑ i, (b i j)^2 := by
  change (0 : ℝ)^2 * _ - _ = _
  simp [eval_cross, sq, at_node]

private theorem penalty_pos (b : Row n) (hb : b ≠ 0) : 0 < penalty 0 (base n) b := by
  by_contra! h
  rw [penalty, zero_test, sub_neg_eq_add] at h
  have he := energy_nonneg n (cross (base n) b)
  have hs : 0 ≤ ∑ j ∈ (univ : Finset (Idx n)).erase 0, ∑ i, (b i j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hz := energy_definite _ (degree_cross (base n) b) (by linarith only [h, he, hs])
  have hzero : ∀ j ∈ (univ : Finset (Idx n)).erase 0, ∀ i, b i j = 0 := by
    have hh : ∑ j ∈ (univ : Finset (Idx n)).erase 0, ∑ i, (b i j)^2 = 0 := by
      linarith only [h, he, hs]
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)] at hh
    intro j hj
    simpa [sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i j))] using hh j hj
  let c : Values n := fun i => b i 0
  have hbasis (i : Idx n) : b i = c i • delta n := by
    funext j
    by_cases hj : j = 0
    · simp [hj, c, delta]
    · simp [delta, hj, hzero j (mem_erase.mpr ⟨hj, mem_univ _⟩) i]
  have hlin : (∑ i, poly n (base n i) * C (c i)) * poly n (delta n) = 0 := by
    simpa only [cross, hbasis, map_smul, smul_eq_C_mul, sum_mul, mul_assoc] using hz
  have hg : poly n (delta n) ≠ 0 := by
    intro h0
    have hh := q_zero (n := n)
    simp [q, h0] at hh
  have hc : c = 0 := by
    apply base_independent
    intro j
    have hh := congrArg (Polynomial.eval (node j)) ((mul_eq_zero.mp hlin).resolve_right hg)
    simpa [eval_finset_sum] using hh
  apply hb
  funext i
  rw [hbasis, hc, Pi.zero_apply, zero_smul, Pi.zero_apply]

private theorem penalty_smul (s : ℝ) (a b : Row n) (t : ℝ) :
    penalty s a (t • b) = t^2 * penalty s a b := by
  have h₁ : cross a (t • b) = t • cross a b := by
    simp [cross, Finset.smul_sum]
  have h₂ : cross (t • b) (t • b) = t^2 • cross b b := by
    simp [cross, Finset.smul_sum, sq, ← smul_smul]
  rw [penalty, penalty, h₁, h₂, energy_smul, map_smul, smul_eq_mul, mul_sub]

@[fun_prop] private theorem smooth_eval (t : ℝ) :
    ContDiff ℝ 2 (fun v : Values n => (poly n v).eval t) :=
  ((Polynomial.leval t).comp (poly n)).toContinuousLinearMap.contDiff

private theorem smooth_cross (t : ℝ) :
    ContDiff ℝ 2 (fun u : Factors n => (cross u.1 u.2).eval t) := by
  simp only [eval_cross]
  apply ContDiff.sum
  intro i _
  exact ((smooth_eval t).comp (f := fun u : Factors n => u.1 i) (by fun_prop)).mul
    ((smooth_eval t).comp (f := fun u : Factors n => u.2 i) (by fun_prop))

private theorem smooth_penalty :
    ContDiff ℝ 2 (fun z : (ℝ × Row n) × Row n => penalty z.1.1 z.1.2 z.2) := by
  have he (t : ℝ) : ContDiff ℝ 2 (fun z : (ℝ × Row n) × Row n =>
      (cross z.1.2 z.2).eval t) :=
    (smooth_cross t).comp (f := fun z : (ℝ × Row n) × Row n => (z.1.2, z.2)) (by fun_prop)
  have hb (t : ℝ) : ContDiff ℝ 2 (fun z : (ℝ × Row n) × Row n =>
      (cross z.2 z.2).eval t) :=
    (smooth_cross t).comp (f := fun z : (ℝ × Row n) × Row n => (z.2, z.2)) (by fun_prop)
  simp only [penalty, energy, sqNorm, sample, test, LinearMap.coe_mk, AddHom.coe_mk]
  fun_prop

set_option maxHeartbeats 600000 in
theorem smooth_loss (s : ℝ) (p : Sym) : ContDiff ℝ 2 (loss (n := n) s p) := by
  have ha (t : ℝ) : ContDiff ℝ 2 (fun u : Factors n => (cross u.1 u.1).eval t) :=
    (smooth_cross t).comp (f := fun u : Factors n => (u.1, u.1)) (by fun_prop)
  have hb (t : ℝ) : ContDiff ℝ 2 (fun u : Factors n => (cross u.2 u.2).eval t) :=
    (smooth_cross t).comp (f := fun u : Factors n => (u.2, u.2)) (by fun_prop)
  have hc (t : ℝ) := smooth_cross (n := n) t
  unfold loss
  simp only [gram, metricSq, Prod.fst_sub, Prod.snd_sub, energy, sqNorm, sample,
    remainder, test, LinearMap.coe_mk, AddHom.coe_mk, eval_sub, eval_smul, smul_eq_mul]
  fun_prop

private theorem uniform (n : ℕ) :
    ∀ᶠ z : ℝ × Row n in 𝓝 (0, base n), ∀ b, 0 ≤ penalty z.1 z.2 b := by
  have hs : ∀ᶠ z : ℝ × Row n in 𝓝 (0, base n),
      ∀ b ∈ Metric.sphere (0 : Row n) 1, 0 < penalty z.1 z.2 b := by
    apply (isCompact_sphere (0 : Row n) 1).eventually_forall_of_forall_eventually
    intro b hb
    have hb' : b ≠ 0 := by intro h; simp [h] at hb
    exact continuousAt_const.eventually_lt
      (smooth_penalty.continuous.continuousAt (x := (((0 : ℝ), base n), b))) (penalty_pos b hb')
  filter_upwards [hs] with z hz b
  by_cases hb : b = 0
  · simp [hb, penalty]
  have hn := norm_pos_iff.mpr hb
  have hunit : ‖b‖⁻¹ • b ∈ Metric.sphere (0 : Row n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hp := hz _ hunit
  rw [penalty_smul] at hp
  exact (pos_of_mul_pos_right hp (sq_nonneg _)).le

theorem loss_fit (n : ℕ) (s : ℝ) : loss s (target n) (fit n) = 0 := by
  simp [loss, exact_fit, metricSq]

theorem loss_point (n : ℕ) (s : ℝ) : loss s (target n) (point n) = s^4 := by
  simp [loss, target, point, gram, metricSq]
  ring

/-- Exact splitting. Only the penalty term could lower the objective. -/
theorem loss_split (s : ℝ) (a b : Row n) :
    loss s (target n) (a,b) = s^4 + energy n (cross a a - cross (base n) (base n)) +
      2 * s^2 * penalty s a b + (test n s (cross b b))^2 +
      energy n (remainder n (cross b b)) := by
  simp [loss, metricSq, target, gram, penalty]
  ring

/-- A spurious local minimum at every width n + 3. Each instance has a fixed
positive parameter, and the target admits an exact fit with the same width. -/
theorem all_widths (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ IsLocalMin (loss s (target n)) (point n) ∧
      Spurious (loss s (target n)) (point n) ∧
      gram (fit n) = target n ∧ loss s (target n) (fit n) = 0 ∧
      loss s (target n) (point n) = s^4 := by
  have h := uniform n
  rw [nhds_prod_eq] at h
  have hh : ∀ᶠ s : ℝ in 𝓝 0, ∀ᶠ a in 𝓝 (base n), ∀ b, 0 ≤ penalty s a b := h.curry
  obtain ⟨s, ha, hs⟩ := ((hh.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  change 0 < s at hs
  have hm : IsLocalMin (loss s (target n)) (point n) := by
    have ht : Tendsto (fun z : Factors n => z.1) (𝓝 (point n)) (𝓝 (base n)) :=
      continuous_fst.continuousAt
    change ∀ᶠ z in 𝓝 (point n), loss s (target n) (point n) ≤ loss s (target n) z
    filter_upwards [ht.eventually ha] with z hz
    rw [loss_point, ← Prod.eta z, loss_split s z.1 z.2]
    have hp := mul_nonneg (show 0 ≤ 2*s^2 by positivity) (hz z.2)
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (energy_nonneg _ _)) hp) (sq_nonneg _)) (energy_nonneg _ _)
  refine ⟨s, hs, hm, ?_, exact_fit n, loss_fit n s, loss_point n s⟩
  apply spurious_of_gap (y := fit n) (secondOrder_of_localMin (smooth_loss s _) hm)
  rw [loss_fit, loss_point]
  positivity

end LowRankSOS.Family
