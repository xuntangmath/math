import LowRankSOS.MatrixBound

/-! # A spurious local minimum with a positive definite matrix target

The Hessian is certified directly. To prove local minimality as well, use
compactness of the unit sphere of second rows to make the strict lower bound
uniform under a small perturbation of the first row.
-/

noncomputable section
open Filter Topology
namespace LowRankSOS.MatPoly

private theorem norm_zero : sqNorm (0 : Poly₄) = 0 := by simp [sqNorm]
private theorem pair_zero (p : Poly₄) : pairing p 0 = 0 := by simp [pairing]
private theorem zero_pair (p : Poly₄) : pairing 0 p = 0 := by simp [pairing]
private theorem neg_pair (p r : Poly₄) : pairing (-p) r = -pairing p r := by
  simp [pairing, Finset.sum_neg_distrib]

private theorem loss_base : loss target point = sqNorm (-q) := by
  simp [loss, target, point, gram, norm_zero]

private theorem cross_add_right (a b c : Row) : cross a (b + c) = cross a b + cross a c := by
  rw [cross_comm, cross_add, cross_comm b, cross_comm c]

private theorem top_expansion (v : Row) (t : ℝ) :
    cross (base + t • v) (base + t • v) - cross base base =
      0 + t • (cross base v + cross base v) + t^2 • cross v v := by
  rw [cross_add, cross_add_right, cross_add_right, cross_smul_right, cross_smul, cross_smul,
    cross_smul_right, cross_comm v base, smul_smul, ← pow_two, smul_add]
  abel

private theorem off_expansion (v w : Row) (t : ℝ) :
    cross (base + t • v) (t • w) - 0 = 0 + t • cross base w + t^2 • cross v w := by
  rw [sub_zero, zero_add, cross_add, cross_smul_right, cross_smul, cross_smul_right,
    smul_smul, ← pow_two]

private theorem bot_expansion (w : Row) (t : ℝ) :
    cross (t • w) (t • w) - q = -q + t • (0 : Poly₄) + t^2 • cross w w := by
  rw [cross_smul, cross_smul_right, smul_smul, ← pow_two, smul_zero, add_zero, sub_eq_neg_add]

/-- Exact second-order criticality in all 18 coefficient variables of the factor. -/
theorem second_order : SecondOrder (loss target) point := by
  apply secondOrder_of_expansion (smooth_loss target)
  rintro ⟨v, w⟩
  let a := cross base v + cross base v
  refine ⟨sqNorm a + 2 * penalty base w,
    2 * pairing a (cross v v) + 4 * pairing (cross base w) (cross v w),
    sqNorm (cross v v) + 2 * sqNorm (cross v w) + sqNorm (cross w w),
    add_nonneg (sqNorm_nonneg _) (mul_nonneg (by norm_num) (penalty_nonneg w)), ?_⟩
  intro t
  rw [loss_base]
  change sqNorm (cross (base + t • v) (base + t • v) - cross base base) +
    2 * sqNorm (cross (base + t • v) (0 + t • w) - 0) +
    sqNorm (cross (0 + t • w) (0 + t • w) - q) = _
  rw [zero_add, top_expansion, off_expansion, bot_expansion,
    sqNorm_expand, sqNorm_expand, sqNorm_expand]
  simp only [norm_zero, zero_pair, pair_zero, neg_pair, a, penalty]
  ring

theorem spurious : Spurious (loss target) point :=
  spurious_of_gap (y := fit) second_order (by rw [loss_fit, loss_point]; norm_num)

private theorem loss_split (a b : Row) :
    loss target (a, b) = loss target point + sqNorm (cross a a - cross base base) +
      2 * penalty a b + sqNorm (cross b b) := by
  have h : sqNorm (cross b b - q) =
      sqNorm (-q) - 2 * pairing q (cross b b) + sqNorm (cross b b) := by
    have he := sqNorm_expand (-q) (cross b b) 0 1
    rw [sub_eq_neg_add]
    simp only [one_smul, one_pow, add_zero, pair_zero, norm_zero, neg_pair] at he
    rw [he]
    ring
  rw [loss_base]
  change sqNorm (cross a a - cross base base) + 2 * sqNorm (cross a b - 0) +
    sqNorm (cross b b - q) = _
  rw [sub_zero, h, penalty]
  ring

private theorem penalty_continuous : Continuous (fun z : Factors => penalty z.1 z.2) := by
  have hc : Continuous (fun z : Factors => cross z.2 z.2) :=
    smooth_cross.continuous.comp (f := fun z : Factors => (z.2, z.2)) (by fun_prop)
  have hp : Continuous (pairing q) := by unfold pairing; fun_prop
  exact (smooth_sqNorm.continuous.comp smooth_cross.continuous).sub (hp.comp hc)

private theorem penalty_smul (a b : Row) (s : ℝ) :
    penalty a (s • b) = s^2 * penalty a b := by
  simp only [penalty, cross_smul_right, cross_smul, sqNorm, pairing, Pi.smul_apply,
    smul_eq_mul, mul_sub, Finset.mul_sum, mul_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- For every nearby first row, the quadratic term is nonnegative for all second rows. -/
theorem stable : ∀ᶠ a in 𝓝 base, ∀ b : Row, 0 ≤ penalty a b := by
  have hs : ∀ᶠ a in 𝓝 base, ∀ b ∈ Metric.sphere (0 : Row) 1, 0 < penalty a b := by
    apply (isCompact_sphere (0 : Row) 1).eventually_forall_of_forall_eventually
    intro b hb
    have hb' : b ≠ 0 := by
      intro h
      simp [h] at hb
    exact continuousAt_const.eventually_lt (penalty_continuous.continuousAt (x := (base, b)))
      (penalty_pos b hb')
  filter_upwards [hs] with a ha b
  by_cases hb : b = 0
  · simp [hb, penalty, norm_zero, pair_zero]
  have hn := norm_pos_iff.mpr hb
  have hunit : ‖b‖⁻¹ • b ∈ Metric.sphere (0 : Row) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hpos := ha _ hunit
  rw [penalty_smul] at hpos
  exact (pos_of_mul_pos_right hpos (sq_nonneg _)).le

/-- The zero-loss competitor is separated from this genuine local minimum. -/
theorem localMin : IsLocalMin (loss target) point := by
  have ha : Tendsto (fun z : Factors => z.1) (𝓝 point) (𝓝 base) :=
    continuous_fst.continuousAt
  change ∀ᶠ z in 𝓝 point, loss target point ≤ loss target z
  filter_upwards [ha.eventually stable] with z hz
  rw [← Prod.eta z, loss_split z.1 z.2]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (sqNorm_nonneg _))
    (mul_nonneg (by norm_num) (hz z.2))) (sqNorm_nonneg _)

end LowRankSOS.MatPoly
