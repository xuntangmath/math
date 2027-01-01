import HigherOrderBilevel.LineQuadratic

/-! The residual map in the upper objective is affine. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T m : ℕ} {W : Family E} {L : ℝ}

def nd (T : ℕ) (U : Axes E) (L : ℝ) (v : E) (i : ℕ) :=
  if i ∈ Icc 1 T then L*⟪U i 0,v⟫ else 0
def cd (T m : ℕ) (U : Axes E) (L : ℝ) (v : E) (i j : ℕ) :=
  if i=0 ∨ i=T then nd T U L v i + (j:ℝ)/m*(nd T U L v (i+1) - nd T U L v i)
  else if j=0 then nd T U L v i
  else if j=m then nd T U L v (i+1)
  else L*scale m j*⟪U i j,v⟫
def ed (T m : ℕ) (W : Family E) (L : ℝ) (v : E) (i j : ℕ) :=
  cd T m (axes W 0) L v i (j+1) -
    (if i=0 ∨ i=T then cd T m (axes W 0) L v i j else cd T m (axes W m) L v i j)

def outerQ (T m : ℕ) (W : Family E) (L : ℝ) (v : E) :=
  ((∑ i ∈ Icc 1 T, (nd T (axes W 0) L v i)^2) +
    ∑ i ∈ range (T+1), (m:ℝ) * ∑ j ∈ range m, (ed T m W L v i j)^2) / T

theorem nd_eq (T : ℕ) (U : Axes E) (L : ℝ) (x v : E) (i : ℕ) (t : ℝ) :
    nodes T U L (ray x v t) i = nodes T U L x i + t*nd T U L v i := by
  by_cases h : i ∈ Icc 1 T
  · have e := mem_Icc.mp h
    simp [nodes,nd,h,show i≠0 by omega,e.2,ray,inner_add_right,inner_smul_right]
    ring
  rw [nd,if_neg h,mul_zero,add_zero]
  rw [mem_Icc] at h
  unfold nodes
  split_ifs <;> first | rfl | omega

theorem cd_eq (T m : ℕ) (U : Axes E) (L : ℝ) (x v : E) (i j : ℕ) (t : ℝ) :
    coordinates T m U L (ray x v t) i j =
      coordinates T m U L x i j + t*cd T m U L v i j := by
  unfold coordinates cd
  simp only [nd_eq]
  simp only [ray,inner_add_right,inner_smul_right]
  split_ifs <;> ring

theorem ed_eq (T m : ℕ) (W : Family E) (L : ℝ) (x v : E) (i j : ℕ) (t : ℝ) :
    deltaEdge T m W L (ray x v t) i j =
      deltaEdge T m W L x i j + t*ed T m W L v i j := by
  unfold deltaEdge ed
  simp only [cd_eq]
  split_ifs <;> ring

theorem outer_along (T m : ℕ) (W : Family E) (L : ℝ) :
    Along (outerEnergy T m W L) (outerQ T m W L) := by
  intro x v
  simp only [Function.comp_def,outerEnergy,outerQ]
  apply QLine.div
  apply QLine.add
  · apply QLine.sum
    intro i _
    apply QLine.square
    intro t
    simp only [nd_eq,zero_mul,add_zero]
  apply QLine.sum
  intro i _
  apply QLine.mul
  apply QLine.sum
  intro j _
  apply QLine.square
  intro t
  simp only [ed_eq,zero_mul,add_zero]

theorem outer_nonneg (T m : ℕ) (W : Family E) (L : ℝ) (x : E) :
    0 ≤ outerEnergy T m W L x := by unfold outerEnergy; positivity

theorem outer_smooth (T m : ℕ) (W : Family E) (L : ℝ) : Smooth (outerEnergy T m W L) := by
  have n (i) := nodes_smooth T (axes W 0) L i
  have e (i j) : ContDiff ℝ ∞ (fun x => deltaEdge T m W L x i j) := by
    unfold deltaEdge
    split_ifs <;> exact (coord_smooth _ _ _ _ _ _).sub (coord_smooth _ _ _ _ _ _)
  unfold Smooth outerEnergy
  fun_prop

def rowSq (T m : ℕ) (W : Family E) (l : ℕ) (v : E) (i : ℕ) :=
  if i ∈ Icc 1 T then ∑ j ∈ range m, read W v ((i,j),l)^2 else 0

theorem row_nonneg (T m : ℕ) (W : Family E) (l : ℕ) (v : E) (i : ℕ) :
    0 ≤ rowSq T m W l v i := by unfold rowSq; split <;> positivity

theorem Ortho.rows_bound (w : Ortho T m W) (v : E) {l : ℕ} (hl : l ≤ m) :
    (∑ i ∈ range (T+1), rowSq T m W l v i) ≤ ‖v‖^2 ∧
    (∑ i ∈ range (T+1), rowSq T m W l v (i+1)) ≤ ‖v‖^2 := by
  have e := w.bessel v hl
  rw [cells,sum_product] at e
  have h : ∑ i ∈ range (T+1), rowSq T m W l v i ≤ ‖v‖^2 := by
    unfold rowSq
    rw [← sum_filter,show (range (T+1)).filter (fun i => i ∈ Icc 1 T) = Icc 1 T by
      ext i; simp]
    exact e
  have b := sum_range_succ' (rowSq T m W l v) (T+1)
  rw [sum_range_succ,show rowSq T m W l v 0 = 0 by simp [rowSq],
    show rowSq T m W l v (T+1) = 0 by simp [rowSq],add_zero,add_zero] at b
  exact ⟨h,by rw [← b]; exact h⟩

theorem nd_bound (hm : 0 < m) (T : ℕ) (W : Family E) (l : ℕ) (L : ℝ) (v : E) (i : ℕ) :
    nd T (axes W l) L v i ^2 ≤ L^2*rowSq T m W l v i := by
  unfold nd rowSq
  split
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun j => read W v ((i,j),l)^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr hm)) (sq_nonneg _)
  simp

end HigherOrderBilevel.Initialized
