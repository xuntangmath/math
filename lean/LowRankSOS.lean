import LowRankSOS.Descent
import LowRankSOS.MatrixExample
import LowRankSOS.InnerProduct

/-! # Counterexamples to the low-rank sum-of-squares conjecture

The two rank-three examples use ordinary coefficient norms. The final theorem
allows any width r = n + 3 with a choice of positive definite inner product.
-/

noncomputable section
namespace LowRankSOS

/-- All second-order critical points are global minimizers. -/
def NoSpurious {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) : Prop :=
  ∀ x, SecondOrder f x → IsMinOn f Set.univ x

namespace Ternary

/-- A strictly positive ternary quartic, an exact fit, and a second-order saddle. -/
theorem counterexample :
    (∀ x y z : ℝ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < eval₄ target x y z) ∧
    sos fit = target ∧ loss target fit = 0 ∧ loss target point = 1 ∧
    Spurious (loss target) point ∧ ¬ IsLocalMin (loss target) point ∧
    ¬ IsLocalMax (loss target) point :=
  ⟨target_positive, exact_fit, loss_fit, loss_point, spurious, not_localMin, not_localMax⟩

/-- The rank-three assertion fails even on targets in the image of the SOS map. -/
theorem refutation : ¬ ∀ p : Quartic, (∃ u, sos u = p) → NoSpurious (loss p) :=
  fun h => spurious.2 (h target ⟨fit, exact_fit⟩ point second_order)

end Ternary

namespace MatPoly

/-- An everywhere positive definite target and a genuine spurious local minimum.
The squared loss uses the Frobenius norm of each coefficient matrix. -/
theorem counterexample :
    (∀ t : ℝ, (matrixAt target t).PosDef) ∧
    gram fit = target ∧ loss target fit = 0 ∧ loss target point = 48584 ∧
    Spurious (loss target) point ∧ IsLocalMin (loss target) point :=
  ⟨target_posDef, exact_fit, loss_fit, loss_point, spurious, localMin⟩

theorem refutation : ¬ ∀ p : Sym, (∃ u, gram u = p) → NoSpurious (loss p) :=
  fun h => spurious.2 (h target ⟨fit, exact_fit⟩ point second_order)

end MatPoly

namespace Family

/-- Pointwise positive semidefiniteness of every matrix target in the family. -/
theorem target_psd (n : ℕ) (t x y : ℝ) :
    0 ≤ (target n).1.eval t*x^2 + 2*(target n).2.1.eval t*x*y + (target n).2.2.eval t*y^2 := by
  rw [← exact_fit, eval_gram]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The objective written directly with a real inner product on the full space of
symmetric matrix polynomials of degree at most 2(n+2). -/
def objective {n : ℕ} (B : InnerProductSpace.Core ℝ (output n))
    (v u : Factors n) : ℝ := B.inner (residual u v) (residual u v)

/-- For every rank r = n+3, using 2 × r factors of degree ≤ r-1, a choice of
inner product and an exactly representable target give a spurious local minimum. -/
theorem counterexample (n : ℕ) :
    ∃ (B : InnerProductSpace.Core ℝ (output n)) (v u : Factors n),
      gram v = target n ∧ objective B v v = 0 ∧ 0 < objective B v u ∧
      Spurious (objective B v) u ∧ IsLocalMin (objective B v) u := by
  obtain ⟨s, hs, hm, hsp, hf, hfit, hu⟩ := all_widths n
  refine ⟨outputInner n hs, fit n, point n, hf, ?_⟩
  have he : objective (outputInner n hs) (fit n) = loss s (target n) := by
    funext u
    rw [← hf, loss_eq_inner hs]
    rfl
  rw [he, hfit, hu]
  exact ⟨rfl, by positivity, hsp, hm⟩

theorem refutation (n : ℕ) :
    ¬ ∀ (B : InnerProductSpace.Core ℝ (output n)) (v : Factors n), NoSpurious (objective B v) := by
  obtain ⟨B, v, u, _, _, _, h, _⟩ := counterexample n
  exact fun H => h.2 (H B v u h.1)

end Family
end LowRankSOS
