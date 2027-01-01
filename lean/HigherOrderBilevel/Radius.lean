import HigherOrderBilevel.LowerBound

/-! Quantifying the cost of the missing lower-level initialization budget. -/
noncomputable section
open Real
namespace HigherOrderBilevel

theorem log_ratio {κ : ℝ} (hk : 16 ≤ κ) :
    2/√κ ≤ -log (ratio κ) ∧ -log (ratio κ) ≤ 4/√κ := by
  have hp : 0 < κ := by linarith
  have hs : 0 < √κ := sqrt_pos.mpr hp
  have h4 : 4 ≤ √κ := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hr := (ratio_props (show 4 < κ by linarith)).1
  constructor
  · have h := log_le_sub_one_of_pos hr
    unfold ratio at *
    linarith
  · rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hr)).trans ?_
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hr]
    unfold ratio
    field_simp
    nlinarith

theorem log_radius {κ R : ℝ} (hk : 16 ≤ κ) (hR : 0 < R) {N : ℕ}
    (hN : (N:ℝ) ≤ √κ/4 * log (2*R/(π*√κ))) :
    (π/(ratio κ)^N)/(1-ratio κ) ≤ R := by
  have hp : 0 < κ := by linarith
  have hs : 0 < √κ := sqrt_pos.mpr hp
  obtain ⟨hr,hl,_⟩ := ratio_props (show 4 < κ by linarith)
  have he : (ratio κ ^ N)⁻¹ ≤ 2*R/(π*√κ) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_inv, log_pow, ← mul_neg]
    refine (mul_le_mul_of_nonneg_left (log_ratio hk).2 (Nat.cast_nonneg N)).trans ?_
    calc
      _ ≤ (√κ/4 * log (2*R/(π*√κ))) * (4/√κ) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by field_simp
  rw [show 1 - ratio κ = 2/√κ from sub_sub_cancel _ _, div_eq_mul_inv π]
  calc
    _ ≤ (π*(2*R/(π*√κ)))/(2/√κ) := by gcongr
    _ = _ := by field_simp

/-- Even with radius at most R, every budget in the displayed range can
fail. This is a logarithmic lower bound in R, not a separation from a rate
that is allowed to include logarithms of R. -/
theorem bounded_radius_obstruction {κ R : ℝ} (hk : 16 ≤ κ) (hR : 0 < R) {N d : ℕ}
    (hN : (N:ℝ) ≤ √κ/4 * log (2*R/(π*√κ))) (hd : 4*N+2 ≤ d)
    (A : Method (Space d) N) :
    ∃ (f g : Objective (Space d)) (Y : Space d → Space d),
      (∀ p, InClass p κ f g Y) ∧ QuadraticLower g ∧
      (¬ ConvexOn ℝ Set.univ (Hyper f Y)) ∧ ‖Y 0‖ ≤ R ∧
      ∀ x ∈ trace (oracle f g) A, ‖gradient (Hyper f Y) x‖ = 1/2 := by
  obtain ⟨f,g,Y,c,q,nc,_,up,bad⟩ := adversarial_instance (show 4 < κ by linarith) hd A
  exact ⟨f,g,Y,c,q,nc,up.trans (log_radius hk hR hN),bad⟩

/-- Conversely, the radius needed by this construction grows at least
exponentially with N/√κ. -/
theorem construction_scale {κ R : ℝ} (hk : 16 ≤ κ) {N : ℕ} (hR : π/ratio κ^N ≤ R) :
    (N:ℝ) ≤ √κ/2 * log (R/π) := by
  have hp : 0 < κ := by linarith
  have hs : 0 < √κ := sqrt_pos.mpr hp
  have hr := (ratio_props (show 4 < κ by linarith)).1
  have ht : (ratio κ ^ N)⁻¹ ≤ R/π := by
    rw [le_div_iff₀ pi_pos,mul_comm,← div_eq_mul_inv]
    exact hR
  have h := log_le_log (by positivity) ht
  rw [log_inv,log_pow,← mul_neg] at h
  have e := (mul_le_mul_of_nonneg_left (log_ratio hk).1 (Nat.cast_nonneg N)).trans h
  calc
    _ = √κ/2 * (N * (2/√κ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

end HigherOrderBilevel
