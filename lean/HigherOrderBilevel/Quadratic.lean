import HigherOrderBilevel.Model

/-! Differential bounds and strong convexity for a factorized quadratic.
The offset a is arbitrary, including in the derivative bounds. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
namespace HigherOrderBilevel
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def liftY (L : E →L[ℝ] E) : E × E →L[ℝ] E := L.comp (ContinuousLinearMap.snd ℝ E E)

def quad (L : E →L[ℝ] E) (a : E) : Objective E := fun z =>
  (1/8:ℝ) * ⟪liftY L z,liftY L z⟫ - (1/4:ℝ) * ⟪a,liftY L z⟫

def hess (L : E →L[ℝ] E) : (E × E) →L[ℝ] Dual E :=
  (1/4:ℝ) • (innerSL ℝ (E:=E)).bilinearComp (liftY L) (liftY L)

theorem hess_apply (L : E →L[ℝ] E) (z w : E × E) :
    hess L z w = (1/4:ℝ)*⟪L z.2,L w.2⟫ := rfl

theorem quad_smooth (L : E →L[ℝ] E) (a : E) : ContDiff ℝ ∞ (quad L a) := by
  have s : ContDiff ℝ ∞ (liftY L) := (liftY L).contDiff
  exact (contDiff_const.mul (s.inner ℝ s)).sub (contDiff_const.mul (contDiff_const.inner ℝ s))

theorem quad_first (L : E →L[ℝ] E) (a : E) :
    fderiv ℝ (quad L a) = fun z => hess L z - (1/4:ℝ) • (innerSL ℝ a).comp (liftY L) := by
  funext z
  have hl := (liftY L).hasFDerivAt (x:=z)
  have hq := ((hl.inner ℝ hl).const_mul (1/8:ℝ)).sub
    (((hasFDerivAt_const a z (𝕜:=ℝ)).inner ℝ hl).const_mul (1/4:ℝ))
  rw [show fderiv ℝ (quad L a) z = _ from hq.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
    ContinuousLinearMap.zero_apply,inner_zero_left,innerSL_apply_apply]
  change (1/8:ℝ) * (⟪liftY L z,liftY L w⟫ + ⟪liftY L w,liftY L z⟫) -
    (1/4:ℝ) * (⟪a,liftY L w⟫ + 0) =
    (1/4:ℝ) * ⟪liftY L z,liftY L w⟫ - (1/4:ℝ) * ⟪a,liftY L w⟫
  rw [real_inner_comm (liftY L w)]
  ring

theorem quad_d (L : E →L[ℝ] E) (a : E) (z w : E × E) :
    fderiv ℝ (quad L a) z w = (1/4:ℝ)*⟪L z.2 - a,L w.2⟫ := by
  rw [quad_first,ContinuousLinearMap.sub_apply,hess_apply,inner_sub_left,mul_sub]
  rfl

theorem quad_second (L : E →L[ℝ] E) (a : E) :
    fderiv ℝ (fderiv ℝ (quad L a)) = fun _ => hess L := by
  rw [quad_first]
  funext z
  have h := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=E × E) (F:=Dual E) (hess L) (x:=z)
  exact (HasFDerivAt.sub_const (𝕜:=ℝ) (E:=E × E) (F:=Dual E)
    ((1/4:ℝ) • (innerSL ℝ a).comp (liftY L)) h).fderiv

theorem quad_bound {L : E →L[ℝ] E} (a : E) (hL : ∀ y, ‖L y‖ ≤ 2*‖y‖)
    {q : ℕ} (hq : 1 ≤ q) : SmoothAtOrder (quad L a) q 1 := by
  apply smooth_of_bound (quad_smooth L a)
  intro z
  obtain ⟨n,rfl⟩ : ∃ n, q = n+1 := ⟨q-1,by omega⟩
  rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,quad_second]
  by_cases hn : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    change ‖hess L x y‖ ≤ _
    rw [hess_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    have b (w : E × E) : ‖L w.2‖ ≤ 2*‖w‖ :=
      (hL w.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    calc
      _ ≤ (1/4:ℝ)*((2*‖x‖)*(2*‖y‖)) := by gcongr <;> apply b
      _ = _ := by ring
  · rw [iteratedFDeriv_const_of_ne hn]
    simp

theorem quad_increment (L : E →L[ℝ] E) (a x y w : E) :
    quad L a (x,y+w) = quad L a (x,y) + fderiv ℝ (quad L a) (x,y) (0,w) +
      (1/8:ℝ)*‖L w‖^2 := by
  rw [quad_d]
  change (1/8:ℝ)*⟪L (y+w),L (y+w)⟫ - (1/4:ℝ)*⟪a,L (y+w)⟫ =
    (1/8:ℝ)*⟪L y,L y⟫ - (1/4:ℝ)*⟪a,L y⟫ + (1/4:ℝ)*⟪L y - a,L w⟫ + _
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,inner_add_right,
    inner_sub_left,real_inner_comm (L w) (L y),real_inner_self_eq_norm_sq (L w)]
  ring

theorem quad_strong {L : E →L[ℝ] E} {μ : ℝ} (a : E)
    (hL : ∀ w, 4*μ*‖w‖^2 ≤ ‖L w‖^2) (x y w : E) :
    quad L a (x,y) + fderiv ℝ (quad L a) (x,y) (0,w) + μ/2 * ‖w‖^2 ≤
      quad L a (x,y+w) := by
  rw [quad_increment]
  linarith [hL w]

theorem quad_optimal {L : E →L[ℝ] E} {μ : ℝ} {a u : E} (hu : L u = a)
    (hm : 0 < μ) (hL : ∀ w, 4*μ*‖w‖^2 ≤ ‖L w‖^2) (x y : E) :
    quad L a (x,u) ≤ quad L a (x,y) ∧ (quad L a (x,y) = quad L a (x,u) → y = u) := by
  have h := quad_strong a hL x u (y-u)
  rw [add_sub_cancel,quad_d] at h
  simp only [hu,sub_self,inner_zero_left,mul_zero,add_zero] at h
  constructor
  · exact (le_add_of_nonneg_right (by positivity)).trans h
  · intro he
    by_contra hn
    have hp : 0 < μ/2*‖y-u‖^2 := by have := norm_sub_pos_iff.mpr hn; positivity
    linarith

end HigherOrderBilevel
