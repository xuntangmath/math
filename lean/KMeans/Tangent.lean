import KMeans.Interior

/-! Curvature of the log penalty after imposing the row constraints. -/
noncomputable section
open Finset
namespace KMeans.Barrier

variable {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
  {g : I → R} {b : ℝ} {H : I → R → ℝ}

def col (H : I → R → ℝ) (a : R) := ∑ i, H i a

def colSq (H : I → R → ℝ) := ∑ a, col H a ^ 2

theorem Five.linear (h : Five g b) (H : I → R → ℝ) (i : I) :
    rowDiff (point g b) H i = b * (∑ a, H i a) +
      (1 / (10 * b) * (∑ a, col H a) + 1 / (2 * b) * col H (g i)) := by
  unfold rowDiff
  rw [sum_comm]
  simp only [sum_add_distrib, ← mul_sum, h.colSum, ← sum_mul]
  change (∑ a, H i a) * b + (∑ a, point g b i a * col H a) = _
  simp only [point_add g h.pos, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq,
    mem_univ, if_true, ← mul_sum]
  ring

theorem Five.colTotal (h : Five g b) (ht : Tangent (point g b) H) : ∑ a, col H a = 0 := by
  have hh (i : I) : 0 = (∑ a, H i a) * b + ∑ a, point g b i a * col H a := by
    have he := (ht.row i).symm
    unfold rowDiff at he
    rw [sum_comm] at he
    simpa only [sum_add_distrib, ← mul_sum, h.colSum, ← sum_mul, col] using he
  have hz := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  rw [sum_const_zero, sum_add_distrib, ← sum_mul, sum_comm,
    sum_comm (s := (univ : Finset I)) (t := (univ : Finset R))] at hz
  simp only [← sum_mul, h.colSum, ← mul_sum] at hz
  unfold col
  have hb := h.pos
  unfold col at hz
  apply mul_left_cancel₀ hb.ne'
  rw [mul_zero]
  linarith

theorem Five.colIdentity (h : Five g b) (ht : Tangent (point g b) H) :
    colSq H = 4 * b ^ 2 * ∑ i, (∑ a, H i a) ^ 2 := by
  have hb := h.pos
  have he (i : I) : col H (g i) = -2 * b ^ 2 * (∑ a, H i a) := by
    have hr := ht.row i
    rw [h.linear, h.colTotal ht, mul_zero, zero_add] at hr
    field_simp at hr
    linarith
  have hcount : ∑ i, col H (g i) ^ 2 = b ^ 2 * colSq H := by
    rw [← sum_fiberwise univ g (fun i => col H (g i) ^ 2), colSq, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    calc
      _ = ∑ _i ∈ fiber g a, col H a ^ 2 :=
        sum_congr rfl fun i hi => by rw [show g i = a from mem_fiber.mp hi]
      _ = _ := by rw [sum_constant, h.balance]
  apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
  rw [← hcount, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [he]; ring

/-- An elementary weighted sum of squares with one distinguished coordinate. -/
theorem row_bound (hw : Fintype.card R = 5) (k : R) (v : R → ℝ) :
    1 / 5 * (∑ a, v a ^ 2) ≤
      140 / 3 * (∑ a, v a) ^ 2 +
       ∑ a, ((if k = a then (-125 / 9 : ℝ) else 250 / 3) * v a ^ 2) := by
  let s := univ.erase k
  have hs : s.card = 4 := by simp [s, hw]
  have hadd (w : R → ℝ) : ∑ a, w a = (∑ a ∈ s, w a) + w k :=
    (sum_erase_add univ w (mem_univ k)).symm
  have hwgt :
      (∑ a, ((if k = a then (-125 / 9 : ℝ) else 250 / 3) * v a ^ 2)) =
      250 / 3 * (∑ a ∈ s, v a ^ 2) + (-125 / 9) * v k ^ 2 := by
    rw [hadd, mul_sum, if_pos rfl]
    congr 1
    exact sum_congr rfl fun a ha => by rw [if_neg (Ne.symm (mem_erase.mp ha).1)]
  have hlow : 0 ≤ ∑ a ∈ s, (82 * v a ^ 2 + 28 * v k * v a + 12 / 5 * v k ^ 2) := by
    refine sum_nonneg fun a _ => ?_
    nlinarith [sq_nonneg (41 * v a + 7 * v k), sq_nonneg (v k)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, hs, nsmul_eq_mul] at hlow
  have ht : 0 ≤ 46 * (∑ a, v a) ^ 2 - 28 * v k * (∑ a, v a) + 43 / 10 * v k ^ 2 := by
    nlinarith [sq_nonneg (23 * (∑ a, v a) - 7 * v k), sq_nonneg (v k)]
  rw [hwgt, hadd (fun a => v a ^ 2), hadd v]
  rw [hadd v] at ht
  have hsq : 0 ≤ ∑ a ∈ s, v a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  norm_num at hlow
  nlinarith [sq_nonneg (v k), sq_nonneg ((∑ a ∈ s, v a) + v k)]

def logDiag (U H : I → R → ℝ) (t : ℝ) :=
  ∑ i, ∑ a, ((U i a)⁻¹ ^ 2 + t) * H i a ^ 2

theorem Five.logBound (h : Five g b) (ht : Tangent (point g b) H) :
    b ^ 2 / 5 * pairing H H ≤
    (35 / 3) * colSq H + logDiag (point g b) H (-50 / 3 * b ^ 2) := by
  have hb := h.pos
  have he (i : I) (a : R) :
      (point g b i a)⁻¹ ^ 2 + -50 / 3 * b ^ 2 =
      b ^ 2 * (if g i = a then (-125 / 9 : ℝ) else 250 / 3) := by
    unfold point
    split <;> field_simp <;> ring
  unfold logDiag pairing
  rw [h.colIdentity ht]
  simp only [he, mul_assoc, mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left (row_bound h.width (g i) (H i)) (sq_nonneg b)
  simp only [← mul_sum, ← sq]
  convert hh using 1 <;> ring

end KMeans.Barrier
