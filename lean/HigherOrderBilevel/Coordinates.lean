import HigherOrderBilevel.Margin
import HigherOrderBilevel.Frame

/-! Realize the weighted directions by vectors in the original Euclidean space. -/
noncomputable section
open scoped RealInnerProductSpace ContDiff
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Axes (E : Type) := ℕ → ℕ → E
def Grid (T m : ℕ) (U : Axes E) : Prop :=
  ∀ i ∈ Icc 1 T, ∀ j < m, ∀ a ∈ Icc 1 T, ∀ b < m,
    ⟪U i j,U a b⟫ = if i=a ∧ j=b then 1 else 0

def scale (m j : ℕ) : ℝ := if j=0 then 1 else √(m:ℝ)
def synth (T m : ℕ) (U : Axes E) (V : Net) : E :=
  ∑ i ∈ Icc 1 T, ∑ j ∈ range m, (V i j / scale m j) • U i j

def nodes (T : ℕ) (U : Axes E) (L : ℝ) (x : E) (i : ℕ) :=
  if i = 0 then (1:ℝ) else if i ≤ T then L*⟪U i 0,x⟫ else 0

def coordinates (T m : ℕ) (U : Axes E) (L : ℝ) (x : E) : Net := fun i j =>
  if i = 0 ∨ i = T then
    nodes T U L x i + (j:ℝ)/m * (nodes T U L x (i+1)-nodes T U L x i)
  else if j = 0 then nodes T U L x i
  else if j = m then nodes T U L x (i+1)
  else L * scale m j * ⟪U i j,x⟫

variable {T m i j : ℕ} {U : Axes E} {L : ℝ}

theorem Grid.read (h : Grid T m U) (V : Net) (hi : i ∈ Icc 1 T) (hj : j < m) :
    ⟪U i j,synth T m U V⟫ = V i j / scale m j := by
  rw [synth,inner_sum,sum_eq_single_of_mem i hi]
  · rw [inner_sum,sum_eq_single_of_mem j (mem_range.mpr hj)]
    · rw [inner_smul_right,h _ hi _ hj _ hi _ hj,if_pos ⟨rfl,rfl⟩,mul_one]
    · intro b hb ne
      rw [inner_smul_right,h _ hi _ hj _ hi _ (mem_range.mp hb),if_neg (by tauto),mul_zero]
  · intro a ha ne
    rw [inner_sum]
    apply sum_eq_zero
    intro b hb
    rw [inner_smul_right,h _ hi _ hj _ ha _ (mem_range.mp hb),if_neg (by tauto),mul_zero]

theorem Grid.synth_mass (h : Grid T m U) (hm : 0 < m) (V : Net) :
    ‖synth T m U V‖^2 ≤ mass T m V := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [synth]
  rw [sum_inner]
  have e : ∑ i ∈ range (T+1), (∑ j ∈ range m, V i j^2)/(m:ℝ) ≥
      ∑ i ∈ Icc 1 T, (∑ j ∈ range m, V i j^2)/(m:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (by intro i hi; simp at hi ⊢; omega) (by intros; positivity)
  rw [mass]
  refine le_trans ?_ (add_le_add le_rfl e)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [sum_inner]
  have hz : (V i 0)^2 = ∑ j ∈ range m, if j=0 then (V i j)^2 else 0 := by
    rw [sum_ite_eq',if_pos (mem_range.mpr hm)]
  rw [hz,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [real_inner_smul_left,h.read V hi (mem_range.mp hj),← pow_two,div_pow]
  by_cases a : j=0
  · simp only [scale,if_pos a,one_pow,div_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [scale,if_neg a,if_neg a,sq_sqrt (by positivity),zero_add]

@[simp] theorem coordinates_start (T m : ℕ) (U : Axes E) (L : ℝ) (x : E) (i : ℕ) :
    coordinates T m U L x i 0 = nodes T U L x i := by
  simp [coordinates]

theorem coordinates_admissible (hm : 0 < m) (T : ℕ) (U : Axes E) (L : ℝ) (x : E) :
    Admissible T m (coordinates T m U L x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i _
    rw [coordinates_start]
    simp [coordinates,hm.ne',show (m:ℝ) ≠ 0 by positivity]
  · intro i hi j _
    rw [coordinates_start, coordinates_start]
    exact if_pos hi
  · simp [nodes]
  · simp [nodes]

def liftDirection (T m : ℕ) (U : Axes E) (L : ℝ) (V : Net) :=
  L⁻¹ • synth T m U V

theorem Grid.nodes_line (h : Grid T m U) (hm : 0 < m) (hp : 0 < L)
    (x : E) {V : Net} (hv : Free T m V) (u : ℝ) {i : ℕ} (hi : i ≤ T+1) :
    nodes T U L (x+u • liftDirection T m U L V) i = nodes T U L x i + u*V i 0 := by
  by_cases h0 : i = 0
  · subst i; simp [nodes,hv.2.2.1]
  by_cases he : i = T+1
  · subst i; simp [nodes,hv.2.2.2]
  simp only [nodes,if_neg h0,if_pos (show i ≤ T by omega),liftDirection,inner_add_right,
    inner_smul_right,h.read (i:=i) V (mem_Icc.mpr (by omega)) hm,scale,ite_true]
  field_simp

/-- The identity is needed only on the actual grid. -/
theorem Grid.coord_line (h : Grid T m U) (hm : 0 < m) (hp : 0 < L)
    (x : E) {V : Net} (hv : Free T m V) (u : ℝ) {i j : ℕ} (hi : i ≤ T) (hj : j ≤ m) :
    coordinates T m U L (x+u • liftDirection T m U L V) i j =
    line (coordinates T m U L x) V u i j := by
  have a := h.nodes_line hm hp x hv u (i:=i) (by omega)
  have b := h.nodes_line hm hp x hv u (i:=i+1) (by omega)
  unfold line
  by_cases hb : i = 0 ∨ i = T
  · rw [coordinates,coordinates,if_pos hb,if_pos hb,a,b]
    conv_rhs => rhs; rhs; rw [hv.2.1 i hb j hj]
    ring
  by_cases hj0 : j = 0
  · subst j; rw [coordinates_start,coordinates_start,a]
  by_cases hjm : j = m
  · subst j; rw [coordinates,coordinates,if_neg hb,if_neg hb,if_neg hj0,if_neg hj0,
      if_pos rfl,if_pos rfl,b,hv.1 i hi]
  have hs : 0 < scale m j := by rw [scale,if_neg hj0]; positivity
  rw [coordinates,coordinates,if_neg hb,if_neg hb,if_neg hj0,if_neg hj0,if_neg hjm,if_neg hjm,
      liftDirection,inner_add_right,inner_smul_right,inner_smul_right,
      h.read V (mem_Icc.mpr (by omega)) (by omega)]
  field_simp

end HigherOrderBilevel.Initialized
