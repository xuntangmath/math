import HigherOrderBilevel.Potential

/-! The discrete maximum principle and propagation argument for (9). -/
noncomputable section
open Finset
namespace HigherOrderBilevel.Initialized

abbrev Nodes := ℕ → ℝ
def meanP (T : ℕ) (m : ℝ) (t : Nodes) :=
  (∑ i ∈ Icc 1 T, potential m (t i)) / T

def residual (T : ℕ) (m ρ : ℝ) (t : Nodes) (i : ℕ) :=
  ρ*(3*t i - t (i-1) - t (i+1)) + cutoff (meanP T m t / 1000)*slope m (t i)

variable {T : ℕ} {m ρ : ℝ} {t : Nodes}

theorem trapped (hm : 2 ≤ m) (hr : 0 < ρ) (h0 : t 0 = 1) (hT : t (T+1) = 0)
    (small : ∀ i ∈ Icc 1 T, |residual T m ρ t i| ≤ ρ/64) :
    ∀ i ≤ T+1, -(1/64) ≤ t i ∧ t i ≤ 2 := by
  have hne : (range (T+2)).Nonempty := ⟨0,by simp⟩
  have hp := (cutoff_bounds (meanP T m t / 1000)).1
  intro j hj
  have hj' : j ∈ range (T+2) := mem_range.mpr (by omega)
  constructor
  · obtain ⟨i,hi,e⟩ := exists_min_image (range (T+2)) t hne
    by_contra! h
    have hi' := mem_range.mp hi
    have a := (e j hj').trans_lt h
    have b : i ≠ 0 := by rintro rfl; linarith
    have c : i ≠ T+1 := by rintro rfl; linarith
    have left := e (i-1) (mem_range.mpr (by omega))
    have right := e (i+1) (mem_range.mpr (by omega))
    have s := (abs_le.mp (small i (mem_Icc.mpr (by omega)))).1
    have d := mul_nonpos_of_nonneg_of_nonpos hp ((slope_sign hm (t i)).1 (by linarith))
    unfold residual at s
    linarith [mul_lt_mul_of_pos_left (show 3*t i - t (i-1) - t (i+1) < -(1/64) by
      linarith) hr]
  · obtain ⟨i,hi,e⟩ := exists_max_image (range (T+2)) t hne
    by_contra! h
    have hi' := mem_range.mp hi
    have a := h.trans_le (e j hj')
    have b : i ≠ 0 := by rintro rfl; linarith
    have c : i ≠ T+1 := by rintro rfl; linarith
    have left := e (i-1) (mem_range.mpr (by omega))
    have right := e (i+1) (mem_range.mpr (by omega))
    have s := (abs_le.mp (small i (mem_Icc.mpr (by omega)))).2
    have d := mul_nonneg hp ((slope_sign hm (t i)).2 a.le)
    unfold residual at s
    linarith [mul_lt_mul_of_pos_left (show 2 < 3*t i - t (i-1) - t (i+1) by
      linarith) hr]

theorem cutoff_inactive (hT : 0 < T) (hm : 2 ≤ m)
    (h : ∀ i ≤ T+1, -(1/64) ≤ t i ∧ t i ≤ 2) :
    cutoff (meanP T m t / 1000) = 1 := by
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have e : |∑ i ∈ Icc 1 T, potential m (t i)| ≤ (T:ℝ)*475 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he : (Icc 1 T).card = T := by simp
    calc
      _ ≤ ∑ _i ∈ Icc 1 T, (475:ℝ) := by
        refine sum_le_sum fun i hi => potential_bounds hm ?_
        obtain ⟨a,b⟩ := h i (by rw [mem_Icc] at hi; omega)
        rw [abs_le]; constructor <;> linarith
      _ = _ := by rw [sum_const,he,nsmul_eq_mul]
  apply cutoff_eq
  rw [meanP,abs_div,abs_div,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<1000),
      div_le_iff₀ (by norm_num : (0:ℝ)<1000),div_le_iff₀ ht]
  linarith

theorem propagate (hT : 0 < T) (hm : 2 ≤ m) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (h0 : t 0 = 1) (hend : t (T+1) = 0)
    (small : ∀ i ∈ Icc 1 T, |residual T m ρ t i| ≤ ρ/64) : 1 ≤ t T := by
  have h := trapped hm hr h0 hend small
  have hc := cutoff_inactive hT hm h
  suffices ∀ i ≤ T, 1 ≤ t i from this T le_rfl
  intro i
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    intro hi
    have prev := ih (by omega)
    by_contra! bad
    have nxt := (h (i+1+1) (by omega)).1
    have cur := (h (i+1) (by omega)).1
    have s := (abs_le.mp (small (i+1) (mem_Icc.mpr (by omega)))).1
    rw [residual,hc,one_mul,Nat.add_sub_cancel,
      slope_eq hm (by rw [abs_le]; constructor <;> linarith)] at s
    have hf : force (t (i+1)) ≤ -12 * t (i+1)^2 := by
      unfold force
      nlinarith [mul_nonneg (sq_nonneg (t (i+1))) (sub_nonneg.mpr bad.le)]
    have f : force (t (i+1)) ≤ ρ * (-12*t (i+1)^2) :=
      hf.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (t (i+1)))])
    have a : 3*t (i+1) - t i - t (i+1+1) - 12*t (i+1)^2 < -(1/64) := by
      nlinarith [sq_nonneg (t (i+1)-1/8)]
    linarith [mul_lt_mul_of_pos_left a hr]

theorem obstruction (hT : 0 < T) (hm : 2 ≤ m) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (h0 : t 0 = 1) (hend : t (T+1) = 0) (hlast : t T = 0) :
    ∃ i ∈ Icc 1 T, ρ/64 < |residual T m ρ t i| := by
  by_contra! small
  linarith [propagate hT hm hr hr' h0 hend small]

end HigherOrderBilevel.Initialized
