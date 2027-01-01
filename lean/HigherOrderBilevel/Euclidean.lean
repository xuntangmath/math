import HigherOrderBilevel.Coordinates

/-! The Euclidean hypergradient lower bound on the whole hidden hyperplane. -/
noncomputable section
open scoped RealInnerProductSpace ContDiff
open Finset Real
namespace HigherOrderBilevel.Initialized

theorem psi_congr {T m : ℕ} {X Y : Net}
    (e : ∀ i ≤ T, ∀ j ≤ m, X i j = Y i j) : psi T m X = psi T m Y := by
  have a (i) (hi : i ∈ Icc 1 T) : X i 0 = Y i 0 := e i (mem_Icc.mp hi).2 0 (Nat.zero_le _)
  have b : meanP T m (endpoints X) = meanP T m (endpoints Y) := by
    unfold meanP endpoints
    rw [sum_congr rfl (fun i hi => congrArg (potential (m:ℝ)) (a i hi))]
  have c : energy T m X = energy T m Y := by
    rw [energy,energy,pair_self,pair_self,sum_congr rfl (fun i hi => congrArg (· ^ 2) (a i hi))]
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [jump,jump,e i (by omega) (j+1) hj,e i (by omega) j hj.le]
  rw [psi,psi,b,c]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def reduced (T m : ℕ) (U : Axes E) (L : ℝ) (x : E) :=
  psi T m (coordinates T m U L x)

theorem nodes_smooth (T : ℕ) (U : Axes E) (L : ℝ) (i : ℕ) :
    ContDiff ℝ ∞ (fun x => nodes T U L x i) := by
  unfold nodes
  split_ifs
  · exact contDiff_const
  · exact contDiff_const.mul (innerSL ℝ (U i 0)).contDiff
  · exact contDiff_const

theorem coord_smooth (T m : ℕ) (U : Axes E) (L : ℝ) (i j : ℕ) :
    ContDiff ℝ ∞ (fun x => coordinates T m U L x i j) := by
  unfold coordinates
  split_ifs
  · exact (nodes_smooth T U L i).add (contDiff_const.mul
      ((nodes_smooth T U L (i+1)).sub (nodes_smooth T U L i)))
  · exact nodes_smooth _ _ _ _
  · exact nodes_smooth _ _ _ _
  · exact contDiff_const.mul (innerSL ℝ (U i j)).contDiff

theorem reduced_smooth (T m : ℕ) (U : Axes E) (L : ℝ) :
    ContDiff ℝ ∞ (reduced T m U L) := by
  have d (i j) := coord_smooth T m U L i j
  have e : ContDiff ℝ ∞ (fun x => energy T m (coordinates T m U L x)) := by
    unfold energy pair jump
    fun_prop
  have s : ContDiff ℝ ∞ (fun x => meanP T m (endpoints (coordinates T m U L x))) := by
    unfold meanP endpoints potential poly
    have hc := clip_smooth
    fun_prop
  have r := (contDiff_const (c:=(1:ℝ)) |>.add e).sqrt (by
    intro x
    have := energy_nonneg T m (coordinates T m U L x)
    positivity)
  exact (r.add (contDiff_const.mul (clip_smooth.comp (s.div_const 1000)))).sub contDiff_const

theorem euclidean_margin [CompleteSpace E] {T m : ℕ} {U : Axes E} {L : ℝ}
    (hT : 0 < T) (hm : 2 ≤ m) (hp : 0 < L) (h : Grid T m U)
    {x : E} (hx : ⟪U T 0,x⟫ = 0) :
    L / (1000000*T) < ‖gradient (reduced T m U L) x‖ := by
  let X := coordinates T m U L x
  have hm' : 0 < m := by omega
  have ht : (0:ℝ) < T := by positivity
  have hX : X T 0 = 0 := by simp [X,nodes,hT.ne',hx]
  obtain ⟨V,hv,b⟩ := directional_margin hT hm (coordinates_admissible hm' T U L x) hX
  let v := liftDirection T m U L V
  have e : (fun u => psi T m (line X V u)) = fun u : ℝ => reduced T m U L (x+u • v) := by
    funext u
    exact psi_congr (fun i hi j hj => (h.coord_line hm' hp x hv u hi hj).symm)
  have dv : HasDerivAt (fun u : ℝ => x+u • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have df := ((reduced_smooth T m U L).differentiable (by simp) (x+(0:ℝ) • v)).hasFDerivAt
  have d : deriv (fun u : ℝ => reduced T m U L (x+u • v)) 0 =
      fderiv ℝ (reduced T m U L) x v := by
    simpa only [Function.comp_def,zero_smul,add_zero] using (df.comp_hasDerivAt 0 dv).deriv
  rw [e,d] at b
  rw [gradient,LinearIsometryEquiv.norm_map]
  by_contra! hi
  have n : ‖v‖ ≤ L⁻¹ * √(mass T m V) := by
    rw [show v = L⁻¹ • synth T m U V from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<L⁻¹)]
    exact mul_le_mul_of_nonneg_left ((le_sqrt (norm_nonneg _) (mass_nonneg _ _ _)).mpr
      (h.synth_mass hm' V)) (by positivity)
  have hh := (fderiv ℝ (reduced T m U L) x).le_opNorm v
  rw [Real.norm_eq_abs] at hh
  have he := (hh.trans (mul_le_mul hi n (norm_nonneg _) (by positivity)))
  have f := mul_le_mul_of_nonneg_left he ht.le
  have id : (T:ℝ)*(L/(1000000*T)*(L⁻¹*√(mass T m V))) = √(mass T m V)/1000000 := by
    field_simp
  exact b.not_ge (f.trans id.le)

end HigherOrderBilevel.Initialized
