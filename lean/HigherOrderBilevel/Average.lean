import HigherOrderBilevel.Profiles

/-! Summing rank-one derivatives without a dimension factor. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T m n p : ℕ} {W : Family E} {B : ℝ}

theorem Ortho.products (w : Ortho T m W) (hm : 0 < m) {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → E) :
    ∑ i ∈ Icc 1 T, ∏ j, |⟪axes W 0 i 0,v j⟫| ≤ ∏ j, ‖v j‖ := by
  obtain ⟨k,rfl⟩ : ∃ a, k = a+1+1 := ⟨k-2,by omega⟩
  let d := fun (i : ℕ) (z : E) => |⟪axes W 0 i 0,z⟫|
  have h (z : E) : √(∑ i ∈ Icc 1 T, d i z ^ 2) ≤ ‖z‖ := by
    simp only [d,sq_abs]
    exact (sqrt_le_sqrt (w.macro_bessel hm z)).trans (sqrt_sq (norm_nonneg _)).le
  have a (z y : E) : ∑ i ∈ Icc 1 T, d i z * d i y ≤ ‖z‖*‖y‖ :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => d i z) (fun i => d i y)).trans
      (mul_le_mul (h z) (h y) (by positivity) (norm_nonneg _))
  let t := ∏ j : Fin k, ‖v j.succ.succ‖
  calc
    _ ≤ ∑ i ∈ Icc 1 T, d i (v 0) * d i (v (Fin.succ 0)) * t := by
      apply sum_le_sum
      intro i hi
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ,mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
      apply prod_le_prod (by intros; positivity)
      intro j _
      exact le_trans (le_sqrt_of_sq_le (single_le_sum
        (f:=fun i => d i (v j.succ.succ)^2) (fun _ _ => sq_nonneg _) hi)) (h _)
    _ ≤ ‖v 0‖ * ‖v (Fin.succ 0)‖ * t := by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (a _ _) (by unfold t; positivity)
    _ = _ := by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,mul_assoc]

def avg (T m : ℕ) (W : Family E) (L : ℝ) (x : E) :=
  meanP T m (nodes T (axes W 0) L x)

theorem avg_smooth (T m : ℕ) (W : Family E) (L : ℝ) : Smooth (avg T m W L) := by
  have c := clip_smooth
  have b (i) := nodes_smooth T (axes W 0) L i
  unfold Smooth avg meanP potential poly
  fun_prop

theorem avg_nonneg (T m : ℕ) (W : Family E) (L : ℝ) (x : E) : 0 ≤ avg T m W L x :=
  div_nonneg (sum_nonneg (fun _ _ => poly_nonnegative _)) (by positivity)

def ProfileBudget (p : ℕ) (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ m : ℝ, 1 ≤ m → ∀ k ≤ p, 0 < k → ∀ x, dn k (profile m) x ≤ B*m^4

theorem Ortho.avg_bound (w : Ortho (lengthT n m) m W) (hm : 0 < m) (hn : 0 < n)
    (h : ProfileBudget p B) {k : ℕ} (hk : 2 ≤ k) (hp : k ≤ p) (x : E) :
    dn k (avg (lengthT n m) m W ((n*m:ℕ):ℝ)) x ≤ B * (n:ℝ)^(k-2) := by
  let T := lengthT n m
  let A := fun i => (n:ℝ) • (innerSL ℝ (axes W 0 i 0))
  let f := fun i => profile m ∘ A i
  have sm (i) : Smooth (f i) := (profile_smooth _).comp (A i).contDiff
  have t : 0 < T := by unfold T lengthT; positivity
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one h.1
  have eq : avg T m W ((n*m:ℕ):ℝ) = fun y => (T:ℝ)⁻¹ * ∑ i ∈ Icc 1 T, f i y := by
    funext y
    rw [avg,meanP,div_eq_inv_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mem_Icc] at hi
    simp only [nodes,if_neg (by omega : i ≠ 0),if_pos hi.2,potential,f,Function.comp_apply,
      profile,A,ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply_apply,Nat.cast_mul]
    rw [show ↑n * (m:ℝ) * ⟪axes W 0 i 0,y⟫ / ↑m = ↑n * ⟪axes W 0 i 0,y⟫ by field_simp]
  have b : dn k (fun y => ∑ i ∈ Icc 1 T, f i y) x ≤ B*(m:ℝ)^4*n^k := by
    rw [dn,iteratedFDeriv_sum (fun i _ => (sm i).of_le (finite_order _)),Finset.sum_apply]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    rw [ContinuousMultilinearMap.sum_apply]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (w.products hm hk v)
      (by positivity : (0:ℝ) ≤ B*(m:ℝ)^4*n^k))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [show f i = profile m ∘ A i from rfl,(A i).iteratedFDeriv_comp_right
      (profile_smooth _) x (finite_order k),ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply (ContinuousMultilinearMap.le_opNorm _ _).trans
    simp only [A,ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply_apply,Real.norm_eq_abs,
      abs_mul,Nat.abs_cast,Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (h.2 _ (by exact_mod_cast hm) k hp (by omega) _) (by positivity)
  rw [eq,dn_scale (ContDiff.sum (fun i _ => sm i)),abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (T:ℝ)⁻¹)).trans
  unfold T lengthT
  push_cast
  rw [show (n:ℝ)^k = n^(k-2)*(n:ℝ)^2 by rw [← pow_add,Nat.sub_add_cancel hk]]
  exact le_of_eq (by field_simp)

end HigherOrderBilevel.Initialized
