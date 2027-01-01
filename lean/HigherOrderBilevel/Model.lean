import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
The deterministic primitive oracles and the NC–SC class. The derivative
bounds below use the maximum norm on `E × E`, hence also hold with Euclidean
product norms. Stationarity and strong convexity use the Hilbert space norm.
-/
noncomputable section
open scoped ContDiff RealInnerProductSpace
namespace HigherOrderBilevel

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Objective (E : Type) := E × E → ℝ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SmoothAtOrder (f : Objective E) (q : ℕ) (L : ℝ) : Prop :=
  ∀ z w, ‖iteratedFDeriv ℝ q f w - iteratedFDeriv ℝ q f z‖ ≤ L * ‖w-z‖

def Hyper (f : Objective E) (Y : E → E) (x : E) := f (x, Y x)

/-- A smooth subclass of Definition 2.1. The budgets are L₀ = ... = Lₚ₊₁ = 1,
Δ = 1 and μ = 1/κ. A single choice of functions works at every order. -/
structure InClass (p : ℕ) (κ : ℝ) (f g : Objective E) (Y : E → E) : Prop where
  condition : 1 ≤ κ
  upper : ContDiff ℝ ∞ f
  lower : ContDiff ℝ ∞ g
  upper_bounds : ∀ q ≤ p, SmoothAtOrder f q 1
  lower_bounds : ∀ q, 1 ≤ q → q ≤ p+1 → SmoothAtOrder g q 1
  strong : ∀ x y h, g (x,y) + fderiv ℝ g (x,y) (0,h) + (1/κ)/2 * ‖h‖^2 ≤ g (x,y+h)
  response : ∀ x y, g (x,Y x) ≤ g (x,y) ∧ (g (x,y) = g (x,Y x) → y = Y x)
  hyper_smooth : ContDiff ℝ ∞ (Hyper f Y)
  gap : ∀ x, Hyper f Y 0 - Hyper f Y x ≤ 1

theorem smooth_of_bound {f : Objective E} (s : ContDiff ℝ ∞ f) (q : ℕ)
    (h : ∀ z, ‖iteratedFDeriv ℝ (q+1) f z‖ ≤ 1) : SmoothAtOrder f q 1 := by
  intro z w
  apply (convex_univ : Convex ℝ (Set.univ : Set (E × E))).norm_image_sub_le_of_norm_fderiv_le
    (f := iteratedFDeriv ℝ q f) (fun x _ => s.differentiable_iteratedFDeriv (m := q) (by exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top q)) x) _ (Set.mem_univ z) (Set.mem_univ w)
  · intro x _
    rw [norm_fderiv_iteratedFDeriv]
    exact h x

/-- A single call returns values, both full differentials, and the full
differential of g's derivative in the lower direction v. This last functional
encodes both the xy and yy Hessian-vector products. -/
abbrev Query (E : Type) := E × E × E
abbrev Dual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × E →L[ℝ] ℝ
abbrev Reply (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × ℝ × Dual E × Dual E × Dual E

def oracle (f g : Objective E) (a : Query E) : Reply E :=
  let z := (a.1, a.2.1)
  (f z, g z, fderiv ℝ f z, fderiv ℝ g z, fderiv ℝ (fderiv ℝ g) z (0,a.2.2))

/-- No linear span restriction or measurability assumption. We even let the
method choose its first query and a free additional output. -/
inductive Method (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℕ → Type
  | stop (x : E) : Method E 0
  | ask {t : ℕ} (q : Query E) (next : Reply E → Method E t) : Method E (t+1)

def trace (O : Query E → Reply E) : {t : ℕ} → Method E t → List E
  | _, .stop x => [x]
  | _, .ask q next => q.1 :: trace O (next (O q))

@[simp] theorem trace_length (O : Query E → Reply E) {t : ℕ} (A : Method E t) :
    (trace O A).length = t+1 := by
  induction A with
  | stop => simp [trace]
  | ask _ _ ih => simp [trace, ih]

end HigherOrderBilevel
