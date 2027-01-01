import LowRankSOS.MatrixModel

/-! # A lower bound for the quadratic term in the second row

For each entry bᵢ = aᵢ + mᵢ t + cᵢ t², set dᵢ = bᵢ(1). The pairing with
the missing diagonal entry q is 112 dᵢ² - 38(aᵢ²+cᵢ²). The three dᵢ can
be recovered successively using the first three coefficients of the off-diagonal
entry around t = 1, together with the endpoints aᵢ,cᵢ. All estimates are rational.
-/

noncomputable section
namespace LowRankSOS.MatPoly

/-- Half the change in loss quadratic in b, with the first row a held fixed. -/
def penalty (a b : Row) : ℝ := sqNorm (cross a b) - pairing q (cross b b)

private def ends (v : Poly₂) := v 0 ^ 2 + v 2 ^ 2
private def value (v : Poly₂) := v 0 + v 1 + v 2
private def size (v : Poly₂) := ends v + value v ^ 2

private theorem missing (b : Row) :
    pairing q (cross b b) =
      112 * (value (b 0)^2 + value (b 1)^2 + value (b 2)^2) -
      38 * (ends (b 0) + ends (b 1) + ends (b 2)) := by
  simp [pairing, Fin.sum_univ_five, q, cross, conv, value, ends]
  ring

private def w₀ : Poly₄ := ![1,1,1,1,1]
private def w₁ : Poly₄ := ![1,0,-1,-2,-3]
private def w₂ : Poly₄ := ![1,0,0,1,3]

private theorem cs (w p : Poly₄) : pairing w p ^ 2 ≤ sqNorm w * sqNorm p :=
  Finset.sum_mul_sq_le_sq_mul_sq _ w p

private theorem sub_sq (x y : ℝ) : (x-y)^2 ≤ 2*x^2 + 2*y^2 := by
  linarith only [sq_nonneg (x+y)]

private theorem sub3_sq (x y z : ℝ) : (x-y-z)^2 ≤ 3*x^2 + 3*y^2 + 3*z^2 := by
  linarith only [sq_nonneg (x+y), sq_nonneg (x+z), sq_nonneg (y-z)]

private theorem bound₀ (b : Row) :
    1024 * value (b 0)^2 ≤ 5 * sqNorm (cross base b) := by
  have he : pairing w₀ (cross base b) = 32 * value (b 0) := by
    simp [w₀, pairing, Fin.sum_univ_five, cross, conv, base, value]
    ring
  have h := cs w₀ (cross base b)
  rw [he, show sqNorm w₀ = 5 by simp [sqNorm, w₀, Fin.sum_univ_five]; norm_num] at h
  linarith only [h]

private theorem bound₁ (b : Row) :
    102400 * value (b 1)^2 ≤ 30 * sqNorm (cross base b) + 4096 * ends (b 0) := by
  have he : pairing w₁ (cross base b) - 32 * (b 0 0 - b 0 2) = 320 * value (b 1) := by
    simp [w₁, pairing, Fin.sum_univ_five, cross, conv, base, value]
    ring
  have h := cs w₁ (cross base b)
  rw [show sqNorm w₁ = 15 by simp [sqNorm, w₁, Fin.sum_univ_five]; norm_num] at h
  have h' := sub_sq (pairing w₁ (cross base b)) (32 * (b 0 0 - b 0 2))
  rw [he] at h'
  unfold ends
  linarith only [h, h', sub_sq (b 0 0) (b 0 2)]

private theorem bound₂ (b : Row) :
    2560000 * value (b 2)^2 ≤
      33 * sqNorm (cross base b) + 3072 * ends (b 0) + 614400 * ends (b 1) := by
  have he : pairing w₂ (cross base b) - 32 * b 0 0 - 320 * (b 1 0 - b 1 2) =
      1600 * value (b 2) := by
    simp [w₂, pairing, Fin.sum_univ_five, cross, conv, base, value]
    ring
  have h := cs w₂ (cross base b)
  rw [show sqNorm w₂ = 11 by simp [sqNorm, w₂, Fin.sum_univ_five]; norm_num] at h
  have h' := sub3_sq (pairing w₂ (cross base b)) (32 * b 0 0) (320 * (b 1 0 - b 1 2))
  rw [he] at h'
  unfold ends
  linarith only [h, h', sub_sq (b 1 0) (b 1 2), sq_nonneg (b 0 2)]

private theorem ends_nonneg (v : Poly₂) : 0 ≤ ends v := by unfold ends; positivity

private theorem lower_bound (b : Row) :
    size (b 0) + size (b 1) + size (b 2) ≤ penalty base b := by
  rw [penalty, missing]
  unfold size
  linarith only [bound₀ b, bound₁ b, bound₂ b, sqNorm_nonneg (cross base b),
    ends_nonneg (b 0), ends_nonneg (b 1), ends_nonneg (b 2)]

private theorem size_nonneg (v : Poly₂) : 0 ≤ size v :=
  add_nonneg (ends_nonneg v) (sq_nonneg _)

private theorem size_zero (v : Poly₂) (h : size v ≤ 0) : v = 0 := by
  unfold size ends at h
  have h₀ : v 0 = 0 := by nlinarith only [h, sq_nonneg (v 2), sq_nonneg (value v)]
  have h₂ : v 2 = 0 := by nlinarith only [h, sq_nonneg (v 0), sq_nonneg (value v)]
  have h₁ : v 1 = 0 := by
    simp [value, h₀, h₂] at h
    nlinarith
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem penalty_nonneg (b : Row) : 0 ≤ penalty base b :=
  le_trans (add_nonneg (add_nonneg (size_nonneg _) (size_nonneg _)) (size_nonneg _)) (lower_bound b)

/-- Strict positivity in the entire nine-dimensional subspace of second rows. -/
theorem penalty_pos (b : Row) (hb : b ≠ 0) : 0 < penalty base b := by
  by_contra! h
  have hs := (lower_bound b).trans h
  apply hb
  funext i
  have h₀ := size_nonneg (b 0)
  have h₁ := size_nonneg (b 1)
  have h₂ := size_nonneg (b 2)
  fin_cases i
  · exact size_zero (b 0) (by linarith only [hs, h₁, h₂])
  · exact size_zero (b 1) (by linarith only [hs, h₀, h₂])
  · exact size_zero (b 2) (by linarith only [hs, h₀, h₁])

end LowRankSOS.MatPoly
