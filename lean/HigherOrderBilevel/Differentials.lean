import HigherOrderBilevel.Coercive
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Line calculus and bounds for iterated Fréchet derivatives. -/
noncomputable section
open scoped ContDiff Topology RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
abbrev Smooth {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : X → Z) := ContDiff ℝ ∞ f
abbrev Hess (f : X → ℝ) := fderiv ℝ (fderiv ℝ f)
def dn (k : ℕ) (f : X → ℝ) (x : X) := ‖iteratedFDeriv ℝ k f x‖
def ray (x v : X) (t : ℝ) := x + t • v
variable {f g : X → ℝ} {k : ℕ} {x : X}

theorem finite_order (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

theorem deriv_ray {f : X → Z} (h : Smooth f) (x v : X) (t : ℝ) :
    HasDerivAt (f ∘ ray x v) (fderiv ℝ f (ray x v t) v) t := by
  have a : HasDerivAt (ray x v) v t := by
    unfold ray
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ a

theorem second_ray (h : Smooth f) (x v : X) (t : ℝ) :
    deriv (deriv (f ∘ ray x v)) t = Hess f (ray x v t) v v := by
  rw [show deriv (f ∘ ray x v) = _ from funext fun r => (deriv_ray h x v r).deriv]
  simpa using ((deriv_ray (h.fderiv_right (by simp)) x v t).clm_apply
    (hasDerivAt_const t v)).deriv

theorem hess_symm (h : Smooth f) (x v w : X) : Hess f x v w = Hess f x w v :=
  h.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)) v w

theorem dn_first : dn 1 f x = ‖fderiv ℝ f x‖ := norm_iteratedFDeriv_one _
theorem dn_second : dn 2 f x = ‖Hess f x‖ := by
  rw [dn,← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]

theorem lin_bound {a : ℝ} (b : dn 1 f x ≤ a) (v : X) :
    |fderiv ℝ f x v| ≤ a * ‖v‖ := by
  rw [dn_first] at b
  exact ((fderiv ℝ f x).le_opNorm v).trans (by gcongr)

theorem hess_bound {a : ℝ} (b : dn 2 f x ≤ a) (v : X) :
    |Hess f x v v| ≤ a * ‖v‖^2 := by
  rw [dn_second] at b
  rw [pow_two,← mul_assoc]
  exact ((Hess f x v).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (((Hess f x).le_opNorm v).trans (by gcongr)) (norm_nonneg v))

theorem dn_add (hf : Smooth f) (hg : Smooth g) (k : ℕ) (x : X) :
    dn k (fun y => f y + g y) x ≤ dn k f x + dn k g x := by
  change ‖iteratedFDeriv ℝ k (f+g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (finite_order k)).contDiffAt
    (hg.of_le (finite_order k)).contDiffAt]
  exact norm_add_le _ _

theorem dn_scale (hf : Smooth f) (a : ℝ) (k : ℕ) (x : X) :
    dn k (fun y => a*f y) x = |a| * dn k f x := by
  change ‖iteratedFDeriv ℝ k (a • f) x‖ = _
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (finite_order k)).contDiffAt,
    norm_smul,Real.norm_eq_abs]; rfl

theorem dn_sub (hf : Smooth f) (hg : Smooth g) (k : ℕ) (x : X) :
    dn k (fun y => f y - g y) x ≤ dn k f x + dn k g x := by
  have e := dn_add hf (show Smooth (fun y => (-1:ℝ)*g y) by exact contDiff_const.mul hg) k x
  rw [dn_scale hg] at e
  simpa [sub_eq_add_neg] using e

theorem dn_const {k : ℕ} (hk : 0 < k) (a : ℝ) (x : X) :
    dn k (fun _ => a) x = 0 := by rw [dn,iteratedFDeriv_const_of_ne hk.ne']; simp

theorem dn_comp (hf : Smooth f) (A : Z →L[ℝ] X) (ha : ∀ z, ‖A z‖ ≤ ‖z‖) (k : ℕ) (z : Z) :
    dn k (f ∘ A) z ≤ dn k f (A z) := by
  have h : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simpa using ha)
  unfold dn
  rw [A.iteratedFDeriv_comp_right hf z (finite_order _)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (by positivity) (prod_le_one (by intros; positivity) (fun _ _ => h)))

theorem deriv_smooth {u : ℝ → ℝ} (h : Smooth u) : Smooth (deriv u) :=
  (contDiff_infty_iff_deriv.mp h).2
theorem dval {u : ℝ → ℝ} (h : Smooth u) (t : ℝ) : HasDerivAt u (deriv u t) t :=
  (h.differentiable (by simp) _).hasDerivAt

-- Scalar tangent argument adapted from Bilevel.Macro.
theorem tangent {f : ℝ → ℝ} (h : Smooth f) (k : ℝ) (h2 : ∀ x, k ≤ deriv (deriv f) x) (t : ℝ) :
    f 0 + deriv f 0*t + k/2*t^2 ≤ f t := by
  let g := fun x => f x - k/2*x^2
  have gd (x : ℝ) : HasDerivAt g (deriv f x - k*x) x := by
    have hp := (dval h x).sub (((hasDerivAt_id' x).pow 2).const_mul (k/2))
    convert hp using 1
    ring
  have e : deriv g = fun x => deriv f x - k*x := funext fun x => (gd x).deriv
  have gg (x : ℝ) : HasDerivAt (deriv g) (deriv (deriv f) x - k) x := by
    rw [e]
    simpa only [mul_one] using (dval (deriv_smooth h) x).sub ((hasDerivAt_id' x).const_mul k)
  have hm : Monotone (deriv g) := monotone_of_deriv_nonneg (fun x => (gg x).differentiableAt)
    (fun x => by rw [(gg x).deriv];exact sub_nonneg.mpr (h2 x))
  have eq : g 0 + deriv g 0*t ≤ g t := by
    have c : Continuous g := continuous_iff_continuousAt.mpr fun x => (gd x).continuousAt
    rcases lt_trichotomy 0 t with ht|ht|ht
    · obtain ⟨x,hx,h'⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht c.continuousOn
        (fun x _ => (gd x).differentiableAt.hasDerivAt)
      rw [eq_div_iff (by linarith)] at h'
      nlinarith [hm hx.1.le]
    · subst t; simp
    · obtain ⟨x,hx,h'⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht c.continuousOn
        (fun x _ => (gd x).differentiableAt.hasDerivAt)
      rw [eq_div_iff (by linarith)] at h'
      nlinarith [hm hx.2.le]
  rw [e] at eq; unfold g at eq;linarith

theorem tangent_ray (hf : Smooth f) (x v : X) (b : ℝ)
    (h : ∀ y, b ≤ Hess f y v v) :
    f x + fderiv ℝ f x v + b/2 ≤ f (x+v) := by
  have a : Smooth (f ∘ ray x v) := hf.comp (by unfold ray; fun_prop)
  have t := tangent a b (fun r => by rw [second_ray hf]; apply h) 1
  rw [(deriv_ray hf x v 0).deriv] at t
  simpa [ray] using t

theorem first_small (hf : Smooth f) (hp : ∀ x, 0 ≤ f x) {C : ℝ}
    (hc : 0 ≤ C) (hC : ∀ y, dn 2 f y ≤ C) (x : X) :
    dn 1 f x ≤ f x + C/2 := by
  have b (v : X) (hv : ‖v‖ = 1) : -(f x + C/2) ≤ fderiv ℝ f x v := by
    have d : Smooth (-f) := hf.neg
    have a : ∀ y, -C ≤ Hess (-f) y v v := by
      intro y
      have b := (abs_le.mp (hess_bound (hC y) v)).2
      simp only [hv,one_pow,mul_one] at b
      rw [Hess,show fderiv ℝ (-f) = -fderiv ℝ f from funext fun _ => fderiv_neg, fderiv_neg]
      simpa using neg_le_neg b
    have t := tangent_ray d x v (-C) a
    simp only [Pi.neg_apply,fderiv_neg,ContinuousLinearMap.neg_apply] at t
    linarith [hp (x+v)]
  rw [dn_first]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by have := hp x; positivity)
  intro v hv
  have e := b (-v) (by simpa)
  rw [map_neg] at e
  rw [Real.norm_eq_abs,abs_le]; exact ⟨b v hv,by linarith⟩

end HigherOrderBilevel.Initialized
