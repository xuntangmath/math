import HigherOrderBilevel.Blocks
import HigherOrderBilevel.Scalar

/-! The initialized family. Defining the base through completed squares
makes it possible to check the exact lower response without differentiating
the minimizer map. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized

abbrev Point (E : Type) := E × E × ℝ
abbrev DataFn (E : Type) := Point E → ℝ
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bridge (m : ℕ) (W : Family E) (u : E) (a : Cell) :=
  (∑ l ∈ range m, (weighted m W u a (l+1) - weighted m W u a l)^2) / m
def penalty (T m : ℕ) (W : Family E) (x u : E) :=
  ‖off T m W u‖^2 / (m:ℝ)^2 +
  ∑ a ∈ cells T m,
    ((read W u (a,0) - rhs m W x a)^2 / (m:ℝ)^2 + bridge m W u a)
def base (T m : ℕ) (W : Family E) (x u : E) :=
  (penalty T m W x u - (∑ a ∈ cells T m, (rhs m W x a)^2) / (m:ℝ)^2)/2
def alpha (T m : ℕ) (W : Family E) (L : ℝ) (u : E) :=
  cap (meanP T m (nodes T (axes W 0) L u)) - 16
def G (T m : ℕ) (W : Family E) (L D δ : ℝ) : DataFn E := fun p =>
  base T m W p.1 p.2.1 + δ/(m:ℝ)^2 * correction D (alpha T m W L p.2.1) p.2.2

def deltaEdge (T m : ℕ) (W : Family E) (L : ℝ) (u : E) (i j : ℕ) :=
  coordinates T m (axes W 0) L u i (j+1) -
  (if i = 0 ∨ i = T then coordinates T m (axes W 0) L u i j
   else coordinates T m (axes W m) L u i j)

def outerEnergy (T m : ℕ) (W : Family E) (L : ℝ) (u : E) :=
  ((∑ i ∈ Icc 1 T, (nodes T (axes W 0) L u i)^2) +
    ∑ i ∈ range (T+1), (m:ℝ) * ∑ j ∈ range m, (deltaEdge T m W L u i j)^2) / T
def F (T m : ℕ) (W : Family E) (L D : ℝ) : DataFn E := fun p =>
  √(1 + outerEnergy T m W L p.2.1) + squash D p.2.2
def Y (T m : ℕ) (W : Family E) (L : ℝ) (x : E) : E × ℝ :=
  (solution T m W x, alpha T m W L (solution T m W x))
def hyper (T m : ℕ) (W : Family E) (L D : ℝ) (x : E) :=
  F T m W L D (x,Y T m W L x)

variable {T m : ℕ} {W : Family E} {L D δ : ℝ}

theorem penalty_nonneg (T m : ℕ) (W : Family E) (x u : E) : 0 ≤ penalty T m W x u := by
  unfold penalty bridge
  positivity

theorem Ortho.penalty_zero (h : Ortho T m W) (hm : 0 < m) (x : E) :
    penalty T m W x (solution T m W x) = 0 := by
  have e : off T m W (solution T m W x) = 0 := h.off_assemble _
  rw [penalty,e,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add]
  apply sum_eq_zero
  intro a ha
  have f := h.solution_weighted hm x ha (Nat.zero_le _)
  rw [weighted,level_zero,one_mul] at f
  rw [f,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,bridge]
  suffices (∑ l ∈ range m, (weighted m W (solution T m W x) a (l+1) -
      weighted m W (solution T m W x) a l)^2) = 0 by rw [this,zero_div]
  refine sum_eq_zero fun l hl => ?_
  rw [mem_range] at hl
  rw [h.solution_weighted hm x ha (Nat.succ_le_of_lt hl),h.solution_weighted hm x ha hl.le,
    sub_self,zero_pow (by decide : 2 ≠ 0)]

theorem Ortho.minimum (h : Ortho T m W) (hm : 0 < m) (hd : 3016 ≤ D) (hδ : 0 ≤ δ)
    (x u : E) (s : ℝ) :
    G T m W L D δ (x,Y T m W L x) ≤ G T m W L D δ (x,u,s) := by
  simp only [G,Y,base,alpha,h.penalty_zero hm x]
  rw [correction_zero hd (cap_bound _),mul_zero,add_zero]
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (correction_nonneg hd _ _)))
  linarith [penalty_nonneg T m W x u]

theorem alpha_zero (hT : 0 < T) (hm : 2 ≤ m) (W : Family E) (L : ℝ) :
    alpha T m W L 0 = 0 := by
  have e : meanP T m (nodes T (axes W 0) L 0) = 16 := by
    have z : ∀ i ∈ Icc 1 T, potential m (nodes T (axes W 0) L 0 i) = 16 := by
      intro i hi
      rw [mem_Icc] at hi
      simp [nodes,show i ≠ 0 by omega, (potential_zero (by exact_mod_cast hm : (2:ℝ) ≤ m)).1]
    rw [meanP,sum_congr rfl z,sum_const,nsmul_eq_mul,show (Icc 1 T).card = T by simp]
    field_simp
  rw [alpha,e,cap,clip_eq (by norm_num)]
  norm_num

theorem exact_initialization (hT : 0 < T) (hm : 2 ≤ m) (W : Family E) (L : ℝ) :
    Y T m W L 0 = 0 := by
  rw [Y,solution_zero,alpha_zero hT hm]
  rfl

theorem Ortho.node_read (h : Ortho T m W) (hm : 0 < m) (x : E)
    {l : ℕ} (hl : l = 0 ∨ l = m) {i j : ℕ} (hi : i ∈ Icc 1 T) (hj : j < m) :
    ⟪axes W l i j,solution T m W x⟫ = (m:ℝ)^2 * ⟪axes W 0 i j,x⟫ := by
  have e := h.solution_weighted hm x (a:=(i,j)) (mem_product.mpr ⟨hi,mem_range.mpr hj⟩)
    (l:=l) (by omega)
  have el : level m l = 1 := by rcases hl with rfl|rfl <;> simp
  rw [weighted,el,one_mul] at e
  exact e

theorem Ortho.node_eq (h : Ortho T m W) (hm : 0 < m) (x : E) (L : ℝ)
    {l : ℕ} (hl : l = 0 ∨ l = m) :
    nodes T (axes W l) L (solution T m W x) = nodes T (axes W 0) (L*m^2) x := by
  funext i
  unfold nodes
  split_ifs <;> try rfl
  rw [h.node_read hm x hl (mem_Icc.mpr (by omega)) hm]
  ring

theorem Ortho.coord_eq (h : Ortho T m W) (hm : 0 < m) (x : E) (L : ℝ)
    {l : ℕ} (hl : l = 0 ∨ l = m) (i : ℕ) (hi : i ≤ T) (j : ℕ) (hj : j ≤ m) :
    coordinates T m (axes W l) L (solution T m W x) i j =
    coordinates T m (axes W 0) (L*m^2) x i j := by
  unfold coordinates
  rw [h.node_eq hm x L hl]
  split_ifs <;> try rfl
  rw [h.node_read hm x hl (mem_Icc.mpr (by omega)) (by omega)]
  ring

theorem Ortho.outer_eq (h : Ortho T m W) (hm : 0 < m) (x : E) (L : ℝ) :
    outerEnergy T m W L (solution T m W x) =
    energy T m (coordinates T m (axes W 0) (L*m^2) x) := by
  rw [outerEnergy,energy,pair_self,h.node_eq hm x L (.inl rfl)]
  simp only [coordinates_start]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [deltaEdge,jump,h.coord_eq hm x L (.inl rfl) i (by omega) (j+1) hj,
    h.coord_eq hm x L (.inl rfl) i (by omega) j hj.le,
    h.coord_eq hm x L (.inr rfl) i (by omega) j hj.le,ite_self]

theorem Ortho.reduction (h : Ortho T m W) (hm : 0 < m) (hd : 3016 ≤ D) (L : ℝ) :
    hyper T m W L D = reduced T m (axes W 0) (L*m^2) := by
  funext x
  simp only [hyper,F,Y,h.outer_eq hm x L,alpha,squash_id hd (cap_bound _),
    h.node_eq hm x L (.inl rfl),reduced,psi]
  rw [show endpoints (coordinates T m (axes W 0) (L*m^2) x) =
    nodes T (axes W 0) (L*m^2) x from funext (coordinates_start _ _ _ _ _)]
  ring

theorem Ortho.hyper_margin [CompleteSpace E] (h : Ortho T m W) (hT : 0 < T) (hm : 2 ≤ m)
    (hd : 3016 ≤ D) (hl : 0 < L) {x : E} (hx : ⟪axes W 0 T 0,x⟫ = 0) :
    L*m^2/(1000000*T) < ‖gradient (hyper T m W L D) x‖ := by
  have hmp : 0 < m := by omega
  rw [h.reduction hmp hd]
  exact euclidean_margin hT hm (by positivity) h.grid hx

end HigherOrderBilevel.Initialized
