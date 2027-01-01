import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Order.Filter.AtTopBot.Finite

/-! The hard-constrained nonnegative Burer–Monteiro problem in coordinates.
The objective is -⟨A, UUᵀ⟩ / 2. We use half the trace residual and the full
row residual as equality constraints. All matrix types are finite function types. -/

noncomputable section
open Finset
namespace KMeans

variable {I R : Type*} [Fintype I] [Fintype R]

def gram (U : I → R → ℝ) (i j : I) : ℝ := ∑ a, U i a * U j a

def loss (A Z : I → I → ℝ) : ℝ := -(∑ i, ∑ j, A i j * Z i j) / 2

structure Feasible (K : ℕ) (U : I → R → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ U i a
  row : ∀ i, ∑ j, gram U i j = 1
  trace : ∑ i, gram U i i = (K : ℝ)

def rowDiff (U H : I → R → ℝ) (i : I) : ℝ :=
  ∑ j, ∑ a, (H i a * U j a + U i a * H j a)

def pairing (U H : I → R → ℝ) : ℝ := ∑ i, ∑ a, U i a * H i a

def applyLeft (S : I → I → ℝ) (U : I → R → ℝ) (i : I) (a : R) : ℝ :=
  ∑ j, S i j * U j a

/-- The linearized constraints. -/
structure Tangent (U H : I → R → ℝ) : Prop where
  row : ∀ i, rowDiff U H i = 0
  trace : pairing U H = 0

/-- For minimization, critical directions are linearized feasible directions
with nonpositive objective derivative. At a KKT point the derivative then vanishes. -/
structure Critical (A : I → I → ℝ) (U H : I → R → ℝ) : Prop extends Tangent U H where
  sign : ∀ i a, U i a = 0 → 0 ≤ H i a
  descent : 0 ≤ pairing (applyLeft A U) H

variable [DecidableEq I]

/-- The Lagrangian Hessian acts on each column by this same matrix. -/
def slack (A : I → I → ℝ) (y : I → ℝ) (t : ℝ) (i j : I) : ℝ :=
  y i + y j + (if i = j then t else 0) - A i j

/-- Exact second-order KKT conditions, using the full critical cone. The
nonnegativity multiplier is M = S U, so stationarity holds by construction. -/
def SOSP (K : ℕ) (A : I → I → ℝ) (U : I → R → ℝ) : Prop :=
  Feasible K U ∧ ∃ (y : I → ℝ) (t : ℝ),
    let S := slack A y t
    let M := applyLeft S U
    (∀ i a, 0 ≤ M i a) ∧ (∀ i a, M i a * U i a = 0) ∧
    ∀ H, Critical A U H → 0 ≤ pairing (applyLeft S H) H

/-- The equality multipliers contribute zero along every tangent direction. -/
theorem slack_pairing (A : I → I → ℝ) (y : I → ℝ) (t : ℝ)
    {U H : I → R → ℝ} (h : Tangent U H) :
    pairing (applyLeft (slack A y t) U) H = -pairing (applyLeft A U) H := by
  have hr : (∑ i, ∑ a, (∑ j, (y i + y j) * U j a) * H i a) =
      ∑ i, y i * rowDiff U H i := by
    simp only [rowDiff, sum_mul, add_mul, sum_add_distrib, mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
    · rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset R))]
      conv_rhs =>
        rw [sum_comm]
      rw [sum_comm (s := (univ : Finset R))]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
  have ht : (∑ i, ∑ a, t * U i a * H i a) = t * pairing U H := by
    simp only [pairing, mul_sum, mul_assoc]
  have hs (i : I) (a : R) :
      applyLeft (slack A y t) U i a =
        (∑ j, (y i + y j) * U j a) + t * U i a - applyLeft A U i a := by
    simp [applyLeft, slack, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul]
  unfold pairing
  simp only [hs, sub_mul, sum_sub_distrib]
  simp only [add_mul, sum_add_distrib] at hr ⊢
  rw [hr, ht, h.trace]
  simp [h.row]

theorem critical_zero (A : I → I → ℝ) (y : I → ℝ) (t : ℝ) {U H : I → R → ℝ}
    (hp : ∀ i a, 0 ≤ applyLeft (slack A y t) U i a)
    (hc : ∀ i a, applyLeft (slack A y t) U i a * U i a = 0)
    (h : Critical A U H) :
    ∀ i a, 0 < applyLeft (slack A y t) U i a → H i a = 0 := by
  let M := applyLeft (slack A y t) U
  have hn (i : I) (a : R) : 0 ≤ M i a * H i a := by
    rcases mul_eq_zero.mp (hc i a) with hz | hz
    · change 0 ≤ applyLeft _ _ _ _ * _
      rw [hz, zero_mul]
    · exact mul_nonneg (hp i a) (h.sign i a hz)
  have hs (i : I) : 0 ≤ ∑ a, M i a * H i a := sum_nonneg fun a _ => hn i a
  have hz : pairing M H = 0 :=
    le_antisymm ((slack_pairing A y t h.toTangent).trans_le (neg_nonpos.mpr h.descent))
      (sum_nonneg fun i _ => hs i)
  intro i a hi
  have hi0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hs i)).mp hz i (mem_univ _)
  have ha0 := (sum_eq_zero_iff_of_nonneg (fun a _ => hn i a)).mp hi0 a (mem_univ _)
  exact (mul_eq_zero.mp ha0).resolve_left hi.ne'

end KMeans
