import HigherOrderBilevel.Model

/-! An upper objective which is invisible to the primitive first-order
oracle on an orthogonal subspace but has a fixed hypergradient there. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Real
namespace HigherOrderBilevel
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def phase (v : E) : Dual E :=
  (1/2 : ℝ) • ((innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E E) +
               (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ E E))

theorem phase_apply (v : E) (z : E × E) :
    phase v z = (⟪v,z.1⟫ + ⟪v,z.2⟫)/2 := by
  change (1/2 : ℝ) * (⟪v,z.1⟫ + ⟪v,z.2⟫) = _
  ring

def upper (v : E) : Objective E := cos ∘ phase v

theorem upper_smooth (v : E) : ContDiff ℝ ∞ (upper v) :=
  Real.contDiff_cos.comp (phase v).contDiff

theorem phase_bound {v : E} (h : ‖v‖ = 1) : ‖phase v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul,phase_apply,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have a := abs_real_inner_le_norm v z.1
  have b := abs_real_inner_le_norm v z.2
  rw [h,one_mul] at a b
  rw [Prod.norm_def]
  linarith [abs_add_le ⟪v,z.1⟫ ⟪v,z.2⟫,le_max_left ‖z.1‖ ‖z.2‖,le_max_right ‖z.1‖ ‖z.2‖]

theorem upper_bound {v : E} (h : ‖v‖ = 1) (q : ℕ) : SmoothAtOrder (upper v) q 1 := by
  apply smooth_of_bound (upper_smooth v)
  intro z
  unfold upper
  rw [(phase v).iteratedFDeriv_comp_right (Real.contDiff_cos (n:=∞)) z (WithTop.coe_le_coe.mpr le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  exact mul_le_one₀ (Real.abs_iteratedDeriv_cos_le_one _ _)
    (by positivity) (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => phase_bound h))

theorem upper_blind {v x y : E} (hx : ⟪v,x⟫ = 0) (hy : ⟪v,y⟫ = 0) :
    upper v (x,y) = 1 ∧ fderiv ℝ (upper v) (x,y) = 0 := by
  have h : phase v (x,y) = 0 := by simp [phase_apply,hx,hy]
  refine ⟨by simp [upper,h],?_⟩
  rw [show fderiv ℝ (upper v) (x,y) = _ from ((phase v).hasFDerivAt (x:=(x,y))).cos.fderiv]
  simp [h]

theorem hyper_form {v y : E} (hy : ⟪v,y⟫ = π) :
    Hyper (upper v) (fun _ => y) = fun x => cos ((⟪v,x⟫ + π)/2) := by
  funext x
  simp [Hyper,upper,phase_apply,hy]

theorem hyper_gap {v y : E} (hy : ⟪v,y⟫ = π) (x : E) :
    Hyper (upper v) (fun _ => y) 0 - Hyper (upper v) (fun _ => y) x ≤ 1 := by
  simp only [hyper_form hy,inner_zero_right,zero_add,cos_pi_div_two]
  linarith [neg_one_le_cos ((⟪v,x⟫ + π)/2)]

theorem hyper_gradient [CompleteSpace E] {v x y : E} (hv : ‖v‖ = 1) (hy : ⟪v,y⟫ = π)
    (hx : ⟪v,x⟫ = 0) :
    ‖gradient (Hyper (upper v) (fun _ => y)) x‖ = 1/2 := by
  have hf := ((((innerSL ℝ v).hasFDerivAt (x:=x)).add_const π).mul_const (2:ℝ)⁻¹).cos
  rw [hyper_form hy,gradient,LinearIsometryEquiv.norm_map]
  simp only [div_eq_mul_inv]
  rw [show fderiv ℝ (fun z => cos ((⟪v,z⟫ + π)*2⁻¹)) x = _ from hf.fderiv]
  norm_num [innerSL_apply_apply,hx,← div_eq_mul_inv,Real.sin_pi_div_two,norm_smul,innerSL_apply_norm,hv]
  rw [show π * (1 / 2) = π/2 by ring, Real.sin_pi_div_two, abs_one]

theorem hyper_nonconvex {v y : E} (hv : ‖v‖ = 1) (hy : ⟪v,y⟫ = π) :
    ¬ ConvexOn ℝ Set.univ (Hyper (upper v) (fun _ => y)) := by
  rw [hyper_form hy]
  intro h
  have e := h.2 (Set.mem_univ ((-2*π) • v)) (Set.mem_univ (0:E))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  dsimp only at e
  rw [smul_zero,add_zero,smul_smul,inner_smul_right,inner_smul_right,
    real_inner_self_eq_norm_sq,hv,inner_zero_right,zero_add,cos_pi_div_two] at e
  rw [show ((1/2 * (-2*π)) * (1:ℝ)^2 + π)/2 = 0 by ring,
      show ((-2*π) * (1:ℝ)^2 + π)/2 = -(π/2) by ring,cos_zero,cos_neg,cos_pi_div_two] at e
  norm_num at e

end HigherOrderBilevel
