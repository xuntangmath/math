import HigherOrderBilevel.CorrectionBounds

/-! The scalar direction retains positive curvature. The cross term is
absorbed using the coercivity of the lower quadratic. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D A : ℝ} {a : E → ℝ}

def Safe (D : ℝ) := 3016 ≤ D ∧ ∀ x, 6032*|deriv cutoff x| ≤ D

theorem safe_exists : ∃ D, Safe D := by
  obtain ⟨B,b,c⟩ := tail_bound cutoff_smooth (by norm_num : (0:ℝ)<3) (fun x hx => by
    rw [cutoff_flat hx,cutoff_flat (by norm_num : 3 ≤ |(3:ℝ)|),
      cutoff_flat (by norm_num : 3 ≤ |(-3:ℝ)|),ite_self]) 1
  refine ⟨6032*B,by linarith,fun x => ?_⟩
  have h := c 1 le_rfl x
  rw [dn,norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,Real.norm_eq_abs] at h
  linarith

theorem scalar_curvature (hd : Safe D) (x b : ℝ) (hb : |b| ≤ 3016) :
    1/2 ≤ deriv (deriv (fun t => correction D b (x+t))) 0 := by
  have hp : 0 < D := by linarith [hd.1]
  have e : deriv (fun t => correction D b (x+t)) = fun t => x+t-cutoff ((x+t)/D)*b := by
    funext t
    have j := (hasDerivAt_id' t).const_add x
    have h := ((((j.pow 2).add_const (b^2)).div_const 2).sub
      (((scale_deriv hp (x+t)).comp t j).mul_const b))
    apply h.deriv.trans
    norm_num
  rw [e]
  have j := (hasDerivAt_id' (0:ℝ)).const_add x
  have h := j.sub (((dval cutoff_smooth ((x+0)/D)).comp 0 (j.div_const D)).mul_const b)
  rw [show deriv (fun t => x+t-cutoff ((x+t)/D)*b) 0 = _ from h.deriv]
  have c := hd.2 ((x+0)/D)
  have z := mul_le_mul_of_nonneg_left hb (abs_nonneg (deriv cutoff ((x+0)/D)))
  have t := le_abs_self (deriv cutoff ((x+0)/D) * b)
  rw [abs_mul] at t
  field_simp
  linarith

theorem extra_scalar (hd : Safe D) (ha : Smooth a) (ba : ∀ u, |a u| ≤ 3016)
    (z : Point E) :
    1/2 ≤ Hess (extra D a) z (0,0,1) (0,0,1) := by
  have h := second_ray (extra_smooth ha D) z (0,0,1) 0
  have e : extra D a ∘ ray z (0,0,1) = (fun t => correction D (a z.2.1) (z.2.2+t)) := by
    funext t; simp [ray,extra]
  rw [e,show ray z (0,0,1) 0 = z by simp [ray]] at h
  rw [← h]
  exact scalar_curvature hd _ _ (ba _)

theorem extra_lower (hd : Safe D) (ha : Smooth a) (ba : ∀ u, |a u| ≤ 3016)
    (z : Point E) (h : dn 2 (extra D a) z ≤ A) (v : E) (s : ℝ) :
    s^2/4 - (A+4*A^2)*‖v‖^2 ≤ Hess (extra D a) z (0,v,s) (0,v,s) := by
  let H := Hess (extra D a) z
  let u : Point E := (0,v,0)
  let e : Point E := (0,0,1)
  have u1 : ‖u‖ = ‖v‖ := by simp [u,Prod.norm_def]
  have e1 : ‖e‖ = 1 := by simp [e,Prod.norm_def]
  have c : 1/2 ≤ H e e := extra_scalar hd ha ba z
  have r : -A*‖v‖^2 ≤ H u u := by
    have b := (abs_le.mp (hess_bound h u)).1
    rw [u1,← neg_mul] at b; exact b
  have b : |H u e| ≤ A*‖v‖ := by
    rw [dn_second] at h
    have k := (H u).le_opNorm e
    rw [e1,mul_one,Real.norm_eq_abs] at k
    apply k.trans
    apply (H.le_opNorm u).trans
    rw [u1]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have d : -(A*‖v‖*|s|) ≤ H u e * s := by
    apply (neg_le_neg (mul_le_mul_of_nonneg_right b (abs_nonneg s))).trans
    rw [← abs_mul]; apply neg_abs_le
  have m : H e u = H u e := hess_symm (extra_smooth ha D) z e u
  change _ ≤ H (0,v,s) (0,v,s)
  rw [show (0,v,s) = u+s • e by simp [u,e]]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,m]
  have y := sq_nonneg (|s|/2-2*A*‖v‖)
  have j : (|s|/2-2*A*‖v‖)^2 = s^2/4-2*A*‖v‖*|s|+4*A^2*‖v‖^2 := by
    rw [show s^2 = |s|^2 from (sq_abs _).symm]; ring
  linarith [mul_le_mul_of_nonneg_right c (sq_nonneg s)]

end HigherOrderBilevel.Initialized
