import HigherOrderBilevel.OuterLines

/-! Incidence counts give a dimension-free norm bound for the outer
quadratic, including both boundary interpolation rows. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T m i : ℕ} {W : Family E} {L : ℝ}

theorem cd_sum (hm : 0 < m) (hi : i < T) (hi' : 0 < i)
    (W : Family E) (L : ℝ) (v : E) (l : ℕ) :
    ∑ j ∈ range m, cd T m (axes W l) L v i j ^2 ≤
      (m:ℝ)*L^2*rowSq T m W l v i := by
  have a : i ∈ Icc 1 T := mem_Icc.mpr (by omega)
  have b : ¬(i=0 ∨ i=T) := by omega
  rw [rowSq,if_pos a,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  rw [cd,if_neg b]
  by_cases h : j=0
  · subst j
    rw [if_pos rfl,nd,if_pos a,mul_pow]
    have c : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) c
  rw [if_neg h,if_neg hj.ne,scale,if_neg h,mul_pow,mul_pow,sq_sqrt (by positivity)]
  unfold read axes
  exact le_of_eq (by ring)

theorem ed_row (hm : 0 < m) (hi : i ≤ T) (W : Family E) (L : ℝ) (v : E) :
    ∑ j ∈ range m, ed T m W L v i j ^2 ≤ 2*(m:ℝ)*L^2*
      (rowSq T m W 0 v i + rowSq T m W 0 v (i+1) + rowSq T m W m v i) := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have a := row_nonneg T m W 0 v i
  have b := row_nonneg T m W 0 v (i+1)
  have c := row_nonneg T m W m v i
  have u := nd_bound hm T W 0 L v (i+1)
  have v' := nd_bound hm T W 0 L v i
  have e : L^2*rowSq T m W 0 v (i+1) ≤ (m:ℝ)*L^2*rowSq T m W 0 v (i+1) := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h1
  by_cases h : i=0 ∨ i=T
  · let f := nd T (axes W 0) L v
    have g (j : ℕ) : ed T m W L v i j = (f (i+1)-f i)/m := by
      rw [ed,if_pos h,cd,cd,if_pos h,if_pos h,Nat.cast_add,Nat.cast_one]
      unfold f; ring
    simp only [g,sum_const,card_range,nsmul_eq_mul]
    rw [show (m:ℝ)*((f (i+1)-f i)/m)^2 = (f (i+1)-f i)^2/m by field_simp]
    apply (div_le_self (sq_nonneg _) h1).trans
    have o := le_mul_of_one_le_left (show 0 ≤ L^2*rowSq T m W 0 v i by positivity) h1
    have p : 0 ≤ (m:ℝ)*L^2*rowSq T m W m v i := by positivity
    unfold f
    nlinarith [sq_nonneg (nd T (axes W 0) L v (i+1)+nd T (axes W 0) L v i)]
  have d (l) := cd_sum hm (by omega : i < T) (by omega) W L v l
  let F := cd T m (axes W 0) L v i
  let G := cd T m (axes W m) L v i
  have t : ∑ j ∈ range m, ed T m W L v i j ^2 ≤
      ∑ j ∈ range m, (2*F (j+1)^2 + 2*G j^2) := by
    apply sum_le_sum
    intro j _
    rw [ed,if_neg h]
    change (F (j+1)-G j)^2 ≤ _
    nlinarith [sq_nonneg (F (j+1)+G j)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at t
  have r := sum_range_succ' (fun j => F j ^2) m
  rw [sum_range_succ,show F m = nd T (axes W 0) L v (i+1) by
    unfold F; rw [cd,if_neg h,if_neg hm.ne',if_pos rfl]] at r
  have z := sq_nonneg (F 0)
  unfold F G at *
  linarith [d 0,d m]

theorem Ortho.outer_bound (w : Ortho T m W) (hm : 0 < m) (ht : 0 < T)
    (he : (T:ℝ) = L^2*m^2) (v : E) : |outerQ T m W L v| ≤ 7*‖v‖^2 := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have a : ∑ i ∈ Icc 1 T, nd T (axes W 0) L v i ^2 ≤ L^2*‖v‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (w.macro_bessel hm v) (sq_nonneg L))
    rw [mul_sum]; apply sum_le_sum
    intro i hi
    rw [nd,if_pos hi,mul_pow]
  have r := w.rows_bound v (Nat.zero_le _)
  have s := w.rows_bound v le_rfl
  have b := sum_le_sum (s:=range (T+1)) (fun i hi =>
    ed_row hm (by rw [mem_range] at hi; exact Nat.le_of_lt_succ hi : i ≤ T) W L v)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at b
  have d := add_le_add (add_le_add r.1 r.2) s.1
  have c := b.trans (mul_le_mul_of_nonneg_left d (by positivity))
  rw [outerQ,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity : 0 < (T:ℝ)),← mul_sum,he]
  have e := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) h1) (by positivity : 0 ≤ L^2*‖v‖^2)
  linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) m)]

end HigherOrderBilevel.Initialized
