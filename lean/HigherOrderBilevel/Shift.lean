import HigherOrderBilevel.Frame

/-! The finite shift and the exact inverse of I - r S on the first vector. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shift (N : ℕ) (U : Frame E) : E →L[ℝ] E :=
  ∑ i ∈ range N, (innerSL ℝ (U i)).smulRight (U (i+1))

theorem shift_apply (N : ℕ) (U : Frame E) (y : E) :
    shift N U y = ∑ i ∈ range N, ⟪U i,y⟫ • U (i+1) := by
  simp [shift, ContinuousLinearMap.sum_apply, innerSL_apply_apply]

def factor (N : ℕ) (U : Frame E) (r : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - r • shift N U

theorem factor_apply (N : ℕ) (U : Frame E) (r : ℝ) (y : E) :
    factor N U r y = y - r • shift N U y := rfl

variable {N : ℕ} {U : Frame E} {r : ℝ}

theorem Valid.shift_coord (h : Valid (N+1) U) {i : ℕ} (hi : i < N) (y : E) :
    ⟪U (i+1),shift N U y⟫ = ⟪U i,y⟫ := by
  rw [shift_apply,inner_sum,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [inner_smul_right,h _ (by omega) _ (by omega),if_pos rfl,mul_one]
  · intro j hj hn
    rw [mem_range] at hj
    rw [inner_smul_right,h _ (by omega) _ (by omega),if_neg (by omega),mul_zero]

theorem Valid.shift_bound (h : Valid (N+1) U) (y : E) : ‖shift N U y‖ ≤ ‖y‖ := by
  have ortho : Orthonormal ℝ (fun i : ↥(range N) => U i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [h _ (Nat.lt_succ_of_lt (mem_range.mp i.2)) _ (Nat.lt_succ_of_lt (mem_range.mp j.2))]
    simp only [Subtype.val_inj]
  have b := ortho.sum_inner_products_le (s:=(range N).attach) y
  have e : ‖shift N U y‖^2 = ∑ i ∈ range N, ‖⟪U i,y⟫‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [shift_apply]
    rw [sum_inner]
    apply sum_congr rfl
    intro i hi
    rw [real_inner_smul_left,h.shift_coord (mem_range.mp hi),Real.norm_eq_abs,sq_abs,pow_two]
  rw [← sum_attach (range N) (fun i => ‖⟪U i,y⟫‖^2)] at e
  have p : ‖shift N U y‖^2 ≤ ‖y‖^2 := e.le.trans b
  nlinarith [norm_nonneg (shift N U y),norm_nonneg y]

theorem Valid.factor_bounds (h : Valid (N+1) U) (hr : 0 ≤ r) (hl : r ≤ 1) (y : E) :
    (1-r)*‖y‖ ≤ ‖factor N U r y‖ ∧ ‖factor N U r y‖ ≤ 2*‖y‖ := by
  rw [factor_apply]
  have e : ‖r • shift N U y‖ ≤ r*‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (h.shift_bound y) hr
  constructor
  · linarith [norm_sub_norm_le y (r • shift N U y)]
  · nlinarith [norm_sub_le y (r • shift N U y),norm_nonneg y]

def response (N : ℕ) (U : Frame E) (r b : ℝ) : E :=
  ∑ i ∈ range (N+1), (b*r^i) • U i

theorem Valid.coord (h : Valid (N+1) U) (r b : ℝ) {i : ℕ} (hi : i ≤ N) :
    ⟪U i,response N U r b⟫ = b*r^i := by
  rw [response,inner_sum,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [inner_smul_right,h _ (by omega) _ (by omega),if_pos rfl,mul_one]
  · intro j hj hn
    rw [inner_smul_right,h _ (by omega) _ (mem_range.mp hj),if_neg (Ne.symm hn),mul_zero]

theorem Valid.inverse (h : Valid (N+1) U) (r b : ℝ) :
    factor N U r (response N U r b) = b • U 0 := by
  rw [factor_apply,shift_apply,Finset.smul_sum,sub_eq_iff_eq_add]
  conv_lhs => rw [response,sum_range_succ']
  rw [add_comm, pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [h.coord r b (mem_range.mp hi).le,smul_smul,pow_succ]
  congr 1
  ring

theorem Valid.radius (h : Valid (N+1) U) (hr : 0 < r) (hl : r < 1) {b : ℝ} (hb : 0 ≤ b) :
    b ≤ ‖response N U r b‖ ∧ ‖response N U r b‖ ≤ b/(1-r) := by
  have u := h.unit (show 0 < N+1 by omega)
  constructor
  · have t := abs_real_inner_le_norm (U 0) (response N U r b)
    simpa [h.coord r b (Nat.zero_le N),u,abs_of_nonneg hb] using t
  · have t := (h.factor_bounds hr.le hl.le (response N U r b)).1
    rw [h.inverse,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,u,mul_one] at t
    exact (le_div_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith)

end HigherOrderBilevel
