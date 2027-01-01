import HigherOrderBilevel.Curvature

/-! Strong convexity in the Euclidean lower variable and uniqueness of Y. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Real Filter
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T m : ℕ} {W : Family E} {A D δ L : ℝ}

def Small (A δ : ℝ) := 0 < δ ∧ δ ≤ 1/3 ∧ δ*(A+4*A^2) ≤ 1/12

theorem small_exists (A : ℝ) (h : 0 ≤ A) : ∃ δ, Small A δ := by
  refine ⟨1/(12*(1+A+4*A^2)),by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

def Strong (g : DataFn E) (μ : ℝ) :=
  ∀ (z : Point E) (v : E) (s : ℝ),
    g z + fderiv ℝ g z (0,v,s) + μ/2*(‖v‖^2+s^2) ≤ g (z+(0,v,s))

theorem Strong.unique {g : DataFn E} {μ : ℝ} (h : Strong g μ) (hp : 0 < μ)
    (hg : Smooth g) (x : E) (y : E × ℝ) (hy : ∀ u s, g (x,y) ≤ g (x,u,s))
    (z : E × ℝ) (hz : g (x,z) = g (x,y)) : z=y := by
  let v : Point E := (0,z-y)
  have a : IsLocalMin (g ∘ ray (x,y) v) 0 := by
    apply Eventually.of_forall
    intro t
    simp only [Function.comp_apply,ray,zero_smul,add_zero]
    change g (x,y) ≤ g (x+t • (0:E),y+t • (z-y))
    rw [smul_zero,add_zero]; apply hy
  have b := a.hasDerivAt_eq_zero (deriv_ray hg (x,y) v 0)
  simp only [ray,zero_smul,add_zero] at b
  have e := h (x,y) (z.1-y.1) (z.2-y.2)
  change g (x,y) + fderiv ℝ g (x,y) v + _ ≤ g (x+0,y+(z-y)) at e
  rw [b,add_zero,add_zero,add_sub_cancel,hz] at e
  have c : ‖z.1-y.1‖^2+(z.2-y.2)^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) (by positivity : 0 < μ/2)
  have r : ‖z.1-y.1‖ = 0 := by nlinarith [sq_nonneg (z.2-y.2)]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp r)) (by nlinarith [sq_nonneg ‖z.1-y.1‖])

theorem Ortho.strong (w : Ortho T m W) (hm : 0 < m) (hd : Safe D) (hs : Small A δ)
    (b : ∀ z, dn 2 (extra D (alpha T m W L)) z ≤ A) :
    Strong (G T m W L D δ) (δ/4/(m:ℝ)^2) := by
  intro z v s
  let c := core T m W
  let a := alpha T m W L
  let d := extra D a
  let j := δ/(m:ℝ)^2
  have hc : Smooth c := w.core_smooth
  have ha : Smooth a := alpha_smooth _ _ _ _
  have hd' : Smooth d := extra_smooth ha D
  have he : ∀ x, |a x| ≤ 3016 := fun x => cap_bound _
  have b1 := tangent_ray hc z (0,v,s) (‖v‖^2/(6*(m:ℝ)^2)) (fun y => by
    rw [div_le_iff₀ (by positivity),mul_comm _ (6*(m:ℝ)^2)]
    exact w.core_hess hm y v s)
  have b2 := tangent_ray hd' z (0,v,s) (s^2/4-(A+4*A^2)*‖v‖^2)
    (fun y => extra_lower hd ha he y (b _) v s)
  have dd := ((hc.differentiable (by simp) z).hasFDerivAt.add
    ((hd'.differentiable (by simp) z).hasFDerivAt.const_mul j))
  have e : fderiv ℝ (G T m W L D δ) z (0,v,s) =
      fderiv ℝ c z (0,v,s)+j*fderiv ℝ d z (0,v,s) := by
    rw [show fderiv ℝ (G T m W L D δ) z = _ from dd.fderiv]
    rfl
  rw [e]
  change c z+j*d z+_+_ ≤ c (z+(0,v,s))+j*d (z+(0,v,s))
  have hp := hs.1
  have u : δ/4/(m:ℝ)^2/2*(‖v‖^2+s^2) ≤
      ‖v‖^2/(6*(m:ℝ)^2)/2+j*((s^2/4-(A+4*A^2)*‖v‖^2)/2) := by
    unfold j
    field_simp
    linarith [mul_le_mul_of_nonneg_right hs.2.2 (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_right hs.2.1 (sq_nonneg ‖v‖)]
  linarith [mul_le_mul_of_nonneg_left b2 (by unfold j; positivity : 0 ≤ j)]

theorem Ortho.G_smooth (w : Ortho T m W) (L D δ : ℝ) : Smooth (G T m W L D δ) := by
  rw [← w.G_eq]; exact oracleG_smooth _ _ _ _ _ _

theorem Ortho.G_bound (w : Ortho T m W) {k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hδ : 0 < δ)
    (x : Point E) {s : ℝ} (ha : 0 ≤ A)
    (b : dn k (extra D (alpha T m W L)) x ≤ A*s^k) (hs : s^k ≤ (m:ℝ)^2) :
    dn k (G T m W L D δ) x ≤ 16+δ*A := by
  have e := extra_smooth (alpha_smooth T m W L) D
  apply (dn_add w.core_smooth (contDiff_const.mul e) k x (f:=core T m W)
    (g:=fun z => δ/(m:ℝ)^2 * extra D (alpha T m W L) z)).trans
  rw [dn_scale e,abs_of_pos (by positivity)]
  apply add_le_add
  · simpa only [show (4:ℝ)*4=16 by norm_num] using w.core_along.bound w.core_smooth (by norm_num : (0:ℝ) ≤ 4) (w.core_bound hm) hk x
  apply (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left hs ha))
    (by positivity : 0 ≤ δ/(m:ℝ)^2)).trans
  exact le_of_eq (by field_simp)

end HigherOrderBilevel.Initialized
