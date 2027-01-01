import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second-order criticality for quartic losses

The definition uses the actual Fréchet derivative and its derivative.  For a smooth
quartic loss, an exact expansion on each affine line suffices to check both.
-/

noncomputable section
namespace LowRankSOS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconstrained second-order criticality, with smoothness included explicitly. -/
def SecondOrder (f : E → ℝ) (x : E) : Prop :=
  ContDiff ℝ 2 f ∧ fderiv ℝ f x = 0 ∧
    ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v

/-- Spurious means failing global optimality in the same parameter space. -/
def Spurious (f : E → ℝ) (x : E) : Prop :=
  SecondOrder f x ∧ ¬ IsMinOn f Set.univ x

theorem spurious_of_gap {f : E → ℝ} {x y : E} (hx : SecondOrder f x)
    (h : f y < f x) : Spurious f x :=
  ⟨hx, fun hm => h.not_ge (hm (Set.mem_univ y))⟩

private theorem line_deriv {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have h : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact ((hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t h)

set_option maxHeartbeats 500000 in
private theorem line_second {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  have h : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd := (hdf.differentiable one_ne_zero (x + (0 : ℝ) • v)).hasFDerivAt
  simpa [Function.comp_def] using
    (hd.comp_hasDerivAt 0 h).clm_apply (hasDerivAt_const (0 : ℝ) v)

/-- The standard necessary conditions, also for examples obtained by a local argument. -/
theorem secondOrder_of_localMin {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f)
    (hm : IsLocalMin f x) : SecondOrder f x := by
  refine ⟨hf, hm.fderiv_eq_zero, fun v => ?_⟩
  let g : ℝ → ℝ := fun t => f (x + t • v)
  have dg : deriv g = fun t : ℝ => fderiv ℝ f (x + t • v) v :=
    funext fun t => (line_deriv hf x v t).deriv
  have ddg : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
    rw [dg]
    exact (line_second hf x v).deriv
  rw [← ddg]
  by_contra! hneg
  have hmin : IsLocalMin g 0 := by
    have h : IsLocalMin f (x + (0 : ℝ) • v) := by simpa using hm
    exact h.comp_continuous (g := fun t : ℝ => x + t • v) (by fun_prop)
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero
    (line_deriv hf x v 0).continuousAt
  have he : Filter.EventuallyEq (nhds (0 : ℝ)) g (fun _ => g 0) := by
    filter_upwards [hmin, hmax] with y h₁ h₂ using le_antisymm h₂ h₁
  rw [he.deriv.deriv_eq] at hneg
  simp at hneg

/-- One exact identity for all real step sizes. No uniform remainder estimate is needed. -/
theorem secondOrder_of_expansion {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f)
    (hex : ∀ v : E, ∃ q c d : ℝ, 0 ≤ q ∧
      ∀ t : ℝ, f (x + t • v) = f x + t^2 * q + t^3 * c + t^4 * d) :
    SecondOrder f x := by
  have hboth (v : E) : fderiv ℝ f x v = 0 ∧ 0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
    obtain ⟨q, c, d, hq, he⟩ := hex v
    have hfirst : (fun t : ℝ => fderiv ℝ f (x + t • v) v) =
        fun t : ℝ => t * (2*q) + t^2 * (3*c) + t^3 * (4*d) := by
      funext t
      have h₁ := line_deriv hf x v t
      rw [show (fun s : ℝ => f (x + s • v)) = _ from funext he] at h₁
      have ht := hasDerivAt_id' t
      have h₂ := (((((ht.pow 2).mul_const q).const_add (f x)).add
        ((ht.pow 3).mul_const c)).add ((ht.pow 4).mul_const d))
      exact (h₁.unique h₂).trans (by ring)
    constructor
    · simpa using congrFun hfirst 0
    · have h₁ := line_second hf x v
      rw [hfirst] at h₁
      have ht := hasDerivAt_id' (0 : ℝ)
      have h₂ := (((ht.mul_const (2*q)).add ((ht.pow 2).mul_const (3*c))).add
        ((ht.pow 3).mul_const (4*d)))
      rw [h₁.unique h₂]
      simpa using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hq
  exact ⟨hf, ContinuousLinearMap.ext fun v => (hboth v).1, fun v => (hboth v).2⟩

variable {n : ℕ}

/-- Squared Euclidean norm in an ordered real coefficient basis. -/
def sqNorm (a : Fin n → ℝ) : ℝ := ∑ i, (a i)^2

def pairing (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i

theorem sqNorm_nonneg (a : Fin n → ℝ) : 0 ≤ sqNorm a :=
  Finset.sum_nonneg fun i _ => sq_nonneg (a i)

theorem sqNorm_eq_zero_iff (a : Fin n → ℝ) : sqNorm a = 0 ↔ a = 0 := by
  simp [sqNorm, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i)), funext_iff]

@[fun_prop] theorem smooth_sqNorm : ContDiff ℝ 2 (@sqNorm n) := by
  unfold sqNorm
  fun_prop

theorem sqNorm_expand (a b c : Fin n → ℝ) (t : ℝ) :
    sqNorm (a + t • b + t^2 • c) =
    sqNorm a + t * (2 * pairing a b) + t^2 * (sqNorm b + 2 * pairing a c) +
      t^3 * (2 * pairing b c) + t^4 * sqNorm c := by
  simp only [sqNorm, pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end LowRankSOS
