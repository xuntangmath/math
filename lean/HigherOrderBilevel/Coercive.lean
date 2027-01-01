import HigherOrderBilevel.Gap

/-! Two-sided spectral bounds for the quadratic lower paths. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T m : ℕ} {W : Family E}

def blockSq (m : ℕ) (W : Family E) (u : E) (a : Cell) :=
  ∑ l ∈ range (m+1), read W u (a,l)^2

theorem Ortho.parseval (w : Ortho T m W) (u : E) :
    ‖off T m W u‖^2 + ∑ a ∈ cells T m, blockSq m W u a = ‖u‖^2 := by
  rw [← w.remainder_eq,remainder,slots,sum_product]
  unfold blockSq
  ring

theorem Ortho.bessel (w : Ortho T m W) (u : E) {l : ℕ} (hl : l ≤ m) :
    ∑ a ∈ cells T m, read W u (a,l)^2 ≤ ‖u‖^2 := by
  rw [← w.parseval]
  apply le_add_of_nonneg_of_le (by positivity)
  exact sum_le_sum fun a _ => single_le_sum (f:=fun j => read W u (a,j)^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hl))

theorem Ortho.macro_bessel (w : Ortho T m W) (hm : 0 < m) (u : E) :
    ∑ i ∈ Icc 1 T, ⟪axes W 0 i 0,u⟫^2 ≤ ‖u‖^2 := by
  have e := w.bessel u (Nat.zero_le _)
  rw [cells,sum_product] at e
  exact le_trans (sum_le_sum fun i _ => single_le_sum (f:=fun j => read W u ((i,j),0)^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr hm)) e

theorem bridge_lower (hm : 0 < m) (W : Family E) (u : E) (a : Cell) :
    blockSq m W u a ≤ 6*(read W u (a,0)^2 + (m:ℝ)^2 * bridge m W u a) := by
  let B := read W u (a,0)^2 + (m:ℝ)^2 * bridge m W u a
  have bp : 0 ≤ B := by unfold B bridge; positivity
  have b (l : ℕ) (hl : l ≤ m) : weighted m W u a l ^2 ≤ 2*B := by
    have e := path_bound (fun _ => weighted m W u a) 0 hl
    simp only [jump,show weighted m W u a 0 = read W u (a,0) by simp [weighted]] at e
    have k : B = read W u (a,0)^2 + (m:ℝ) *
        ∑ i ∈ range m, (weighted m W u a (i+1)-weighted m W u a i)^2 := by
      unfold B bridge
      field_simp
    rw [k]
    nlinarith [sq_nonneg (weighted m W u a l - 2*read W u (a,0))]
  have inner : ∑ l ∈ range m, read W u (a,l)^2 ≤ 4*B := by
    have c : ∑ l ∈ range m, read W u (a,l)^2 ≤
        ∑ l ∈ range m, ((if l=0 then 2*B else 0) + 2*B/(m:ℝ)) := by
      apply sum_le_sum
      intro l hl
      rw [mem_range] at hl
      have h := b l hl.le
      by_cases e : l=0
      · subst l
        simp only [weighted,level_zero,one_mul] at h
        rw [if_pos rfl]
        exact le_add_of_le_of_nonneg h (by positivity)
      rw [weighted,level,if_neg hl.ne,scale,if_neg e,mul_pow,sq_sqrt (by positivity)] at h
      rw [if_neg e,zero_add,le_div_iff₀ (by positivity : 0 < (m:ℝ)),mul_comm]; exact h
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr hm),sum_const,card_range,
      nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at c
    linarith
  have e := b m le_rfl
  rw [weighted,level_last,one_mul] at e
  rw [blockSq,sum_range_succ]
  change _ ≤ 6*B
  linarith

theorem bridge_upper (hm : 0 < m) (W : Family E) (u : E) (a : Cell) :
    bridge m W u a ≤ 4*blockSq m W u a := by
  have h (j : ℕ) : weighted m W u a j ^2 ≤ (m:ℝ)*read W u (a,j)^2 := by
    rw [weighted,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have c : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    unfold level scale
    split_ifs <;> simp [c,sq_sqrt]
  have b : ∑ j ∈ range m, (weighted m W u a (j+1) - weighted m W u a j)^2 ≤
      ∑ j ∈ range m, (2*(m:ℝ)*read W u (a,j+1)^2 + 2*(m:ℝ)*read W u (a,j)^2) := by
    apply sum_le_sum
    intro j _
    nlinarith [h j,h (j+1),sq_nonneg (weighted m W u a (j+1) + weighted m W u a j)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at b
  have s : ∑ j ∈ range m, read W u (a,j+1)^2 ≤ blockSq m W u a := by
    rw [blockSq,sum_range_succ']; exact le_add_of_nonneg_right (by positivity)
  have t : ∑ j ∈ range m, read W u (a,j)^2 ≤ blockSq m W u a := by
    rw [blockSq,sum_range_succ]; exact le_add_of_nonneg_right (by positivity)
  rw [bridge,div_le_iff₀ (by positivity : 0 < (m:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) m)]

theorem Ortho.coercive (w : Ortho T m W) (hm : 0 < m) (u : E) :
    ‖u‖^2 ≤ 6*(m:ℝ)^2 * penalty T m W 0 u := by
  simp only [penalty,rhs,read,inner_zero_right,mul_zero,sub_zero]
  rw [← w.parseval,mul_add,Finset.mul_sum]
  apply add_le_add
  · field_simp; nlinarith [sq_nonneg ‖off T m W u‖]
  apply sum_le_sum
  intro a _
  apply (bridge_lower hm W u a).trans
  unfold read
  apply le_of_eq
  field_simp

end HigherOrderBilevel.Initialized
