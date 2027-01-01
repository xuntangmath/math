import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent finite samples and randomized decisions

A sample law is a tree of Bernoulli choices. The output may have an arbitrary
probability distribution conditional on the observed list. Extended nonnegative
expectations keep infinite risk from being read as zero.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace UniversalSGD

/-- Only the leaf value is observed. The choices made inside the tree are private. -/
inductive Law where
  | atom (z : ℝ)
  | mix (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (P Q : Law)

namespace Law

/-- Ordinary finite expectation, used for signed moments. -/
def avg (P : Law) (f : ℝ → ℝ) : ℝ :=
  match P with
  | .atom z => f z
  | .mix p _ Q R => p * Q.avg f + (1 - p) * R.avg f

/-- The same probability weights for possibly infinite, nonnegative losses. -/
def expect (P : Law) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  match P with
  | .atom z => f z
  | .mix p _ Q R => ENNReal.ofReal p * Q.expect f + ENNReal.ofReal (1 - p) * R.expect f

theorem avg_nonneg (P : Law) {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) : 0 ≤ P.avg f := by
  induction P with
  | atom z => exact hf z
  | mix p hp P Q hP hQ =>
    exact add_nonneg (mul_nonneg hp.1 hP) (mul_nonneg (sub_nonneg.mpr hp.2) hQ)

theorem expect_ofReal (P : Law) {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    P.expect (fun z => ENNReal.ofReal (f z)) = ENNReal.ofReal (P.avg f) := by
  induction P with
  | atom z => rfl
  | mix p hp P Q hP hQ =>
    have hq := sub_nonneg.mpr hp.2
    rw [expect, avg, hP, hQ, ENNReal.ofReal_add (mul_nonneg hp.1 (P.avg_nonneg hf))
        (mul_nonneg hq (Q.avg_nonneg hf)), ENNReal.ofReal_mul hp.1, ENNReal.ofReal_mul hq]

theorem expect_const (P : Law) (c : ℝ≥0∞) : P.expect (fun _ => c) = c := by
  induction P with
  | atom z => rfl
  | mix p hp P Q hP hQ =>
    rw [expect, hP, hQ, ← add_mul, ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2),
        add_sub_cancel, ENNReal.ofReal_one, one_mul]

theorem expect_mono (P : Law) {f g : ℝ → ℝ≥0∞} (h : ∀ z, f z ≤ g z) :
    P.expect f ≤ P.expect g := by
  induction P with
  | atom z => exact h z
  | mix p hp P Q hP hQ =>
    exact add_le_add (mul_le_mul_right hP _) (mul_le_mul_right hQ _)

theorem expect_add (P : Law) (f g : ℝ → ℝ≥0∞) :
    P.expect (fun z => f z + g z) = P.expect f + P.expect g := by
  induction P with
  | atom z => rfl
  | mix p hp P Q hP hQ =>
    rw [expect, expect, expect, hP, hQ, mul_add, mul_add, add_add_add_comm]

theorem expect_mul (P : Law) (c : ℝ≥0∞) (f : ℝ → ℝ≥0∞) :
    P.expect (fun z => c * f z) = c * P.expect f := by
  induction P with
  | atom z => rfl
  | mix p hp P Q hP hQ =>
    rw [expect, expect, hP, hQ, mul_add, mul_left_comm _ c, mul_left_comm _ c]

/-- Integrate a statistic over exactly k fresh draws in chronological order. -/
def iid (P : Law) : ℕ → (List ℝ → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F []
  | k + 1, F => P.expect fun z => P.iid k (fun zs => F (z :: zs))

theorem iid_pair (P : Law) (k : ℕ) (c : ℝ≥0∞) (F G : List ℝ → ℝ≥0∞)
    (h : ∀ zs, c ≤ F zs + G zs) : c ≤ P.iid k F + P.iid k G := by
  induction k generalizing F G with
  | zero => exact h []
  | succ k ih =>
    rw [iid, iid, ← expect_add]
    calc
      c = P.expect (fun _ => c) := (P.expect_const _).symm
      _ ≤ _ := P.expect_mono fun z => ih _ _ (fun zs => h (z :: zs))

/-- Discard the paths containing even one draw from Q. The remaining unnormalized
law on complete lists is exactly p^k times that for P. -/
theorem iid_common (P Q : Law) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (F : List ℝ → ℝ≥0∞) :
    ENNReal.ofReal (p ^ k) * P.iid k F ≤ (mix p hp P Q).iid k F := by
  induction k generalizing F with
  | zero => simp [iid]
  | succ k ih =>
    rw [iid, iid, expect, pow_succ', ENNReal.ofReal_mul hp.1, mul_assoc, ← expect_mul]
    exact le_add_right (mul_le_mul_right (P.expect_mono fun _ => ih _) _)

end Law

/-- A rule sees the entire sample list and may randomize arbitrarily. It is the
same map on both problems. The list length reveals the budget. -/
abbrev Rule := List ℝ → ProbabilityMeasure ℝ

end UniversalSGD
