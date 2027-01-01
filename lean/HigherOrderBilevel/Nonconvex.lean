import HigherOrderBilevel.Gap

/-! Explicit violation of midpoint convexity on the final hat direction. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T m : ℕ} {W : Family E} {D L : ℝ}

theorem last_value (ht : 2 ≤ T) (hm : 2 ≤ m) {t : ℝ} (h : |t| ≤ 2) :
    psi T m (line (hat m 0) (hat m T) t) =
      √(1+(1+3*t^2)/T) + (poly t-16)/T := by
  have hp : 0 < m := by omega
  have tp : 0 < T := by omega
  have k : T ∈ Icc 1 T := mem_Icc.mpr ⟨by omega,le_rfl⟩
  let X := line (hat m 0) (hat m T) t
  have e : energy T m X = (1+3*t^2)/T := by
    have a : pair T m (hat m 0) (hat m 0) = 1 := by
      rw [pair_origin hp (hat_linked hp T 0)]
      simp [spike]
    have b : pair T m (hat m T) (hat m 0) = 0 := by
      rw [pair_origin hp (hat_linked hp T T)]
      simp [spike,show 0 ≠ T by omega,show 1 ≠ T by omega]
    have c : pair T m (hat m T) (hat m T) = 3 := by
      rw [pair_hat hp (hat_linked hp T T) k]
      norm_num [spike,show T-1 ≠ T by omega]
    unfold energy X
    rw [pair_line,pair_sym _ _ (line _ _ _) (hat m 0),pair_sym _ _ (line _ _ _) (hat m T),
      pair_line,pair_line,pair_sym _ _ (hat m 0) (hat m T),a,b,c]
    ring
  have m2 : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have pe : potential m t = poly t := by rw [potential,(scale_eq m2 (by linarith : |t| ≤ 3)).1]
  have w : meanP T m (endpoints X) = 16 + (poly t-16)/T := by
    have a (i : ℕ) (hi : i ∈ Icc 1 T) :
        potential m (endpoints X i) = 16 + if i=T then poly t-16 else 0 := by
      have ne : i≠0 := by rw [mem_Icc] at hi; omega
      by_cases hiT : i=T
      · simp [endpoints,X,line,spike,hiT,tp.ne',pe]
      simp [endpoints,X,line,spike,hiT,ne,(potential_zero m2).1]
    rw [meanP,sum_congr rfl a,sum_add_distrib,sum_const,nsmul_eq_mul,
      show (Icc 1 T).card = T by simp,sum_ite_eq',if_pos k]
    field_simp
  have c : |meanP T m (endpoints X) / 1000| ≤ 2 := by
    rw [w]
    have b := potential_bounds m2 (by linarith : |t| ≤ 3)
    rw [pe] at b
    have j : |(poly t - 16) / (T:ℝ)| ≤ 491 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<T)]
      apply (div_le_self (abs_nonneg _) (by exact_mod_cast tp : 1 ≤ (T:ℝ))).trans
      rw [abs_le]; constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2]
    rw [abs_le]; constructor <;> linarith [(abs_le.mp j).1,(abs_le.mp j).2]
  change psi T m X = _
  rw [psi,e,cap,clip_eq c,w]
  ring

theorem root_secant {s : ℝ} (hs : 0 ≤ s) : √(1+s) ≤ 1+s/2 := by
  rw [sqrt_le_iff]; exact ⟨by positivity,by nlinarith [sq_nonneg s]⟩

theorem Ortho.nonconvex (w : Ortho T m W) (ht : 2 ≤ T) (hm : 2 ≤ m)
    (hd : 3016 ≤ D) (hl : 0 < L) : ¬ ConvexOn ℝ Set.univ (hyper T m W L D) := by
  have h : 0 < m := by omega
  have tp : 1 ≤ (T:ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  let U := axes W 0
  let M := L*m^2
  let v := liftDirection T m U M (hat m T)
  have mp : 0 < M := by unfold M; positivity
  have e (t : ℝ) (hb : |t| ≤ 2) :
      hyper T m W L D (t • v) = √(1+(1+3*t^2)/T)+(poly t-16)/T := by
    rw [w.reduction h hd,← last_value ht hm hb]
    apply psi_congr
    intro i hi j hj
    have a := w.grid.coord_line h mp 0 (hat_free h (mem_Icc.mpr ⟨by omega,le_rfl⟩ : T ∈ Icc 1 T))
      t hi hj
    rw [zero_add,coord_zero] at a
    exact a
  intro u
  have q := u.2 (Set.mem_univ ((0:ℝ) • v)) (Set.mem_univ ((2:ℝ) • v))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1/2:ℝ) • ((0:ℝ) • v) + (1/2:ℝ) • ((2:ℝ) • v) = (1:ℝ) • v by
    rw [smul_smul,smul_smul,← add_smul]; norm_num,
    e 1 (by norm_num),e 0 (by norm_num),e 2 (by norm_num),smul_eq_mul,smul_eq_mul] at q
  have t0 : (0:ℝ) < T := by linarith
  have r : 0 < 1/(T:ℝ) := by positivity
  have a : 1+1/(T:ℝ) ≤ √(1+4/T) := by
    rw [le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith
  have b := root_secant (by positivity : 0 ≤ 1/(T:ℝ))
  have c := root_secant (by positivity : 0 ≤ 13/(T:ℝ))
  norm_num [poly] at q
  simp only [div_eq_mul_inv,one_mul] at a b c q r
  linarith

end HigherOrderBilevel.Initialized
