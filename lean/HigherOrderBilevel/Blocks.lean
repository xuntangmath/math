import HigherOrderBilevel.Euclidean

/-! An ordered family of lower paths, one for each grid coordinate. The
unused internal coordinates in the last row are harmless padding. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Cell := ℕ × ℕ
abbrev Slot := Cell × ℕ
abbrev Family (E : Type) := Slot → E

def cells (T m : ℕ) := Icc 1 T ×ˢ range m
def slots (T m : ℕ) := cells T m ×ˢ range (m+1)
def rank (m : ℕ) (a : Slot) := ((a.1.1-1)*m + a.1.2)*(m+1) + a.2
def family (m : ℕ) (U : Frame E) : Family E := fun a => U (rank m a)
def Ortho (T m : ℕ) (W : Family E) : Prop :=
  ∀ a ∈ slots T m, ∀ b ∈ slots T m, ⟪W a,W b⟫ = if a=b then 1 else 0

def axes (W : Family E) (k : ℕ) : Axes E := fun i j => W ((i,j),k)
def read (W : Family E) (u : E) (a : Slot) := ⟪W a,u⟫
def assemble (T m : ℕ) (W : Family E) (c : Slot → ℝ) := ∑ a ∈ slots T m, c a • W a
def off (T m : ℕ) (W : Family E) (u : E) := u - assemble T m W (read W u)
def level (m k : ℕ) : ℝ := if k = m then 1 else scale m k
def weighted (m : ℕ) (W : Family E) (u : E) (a : Cell) (k : ℕ) :=
  level m k * read W u (a,k)
def rhs (m : ℕ) (W : Family E) (x : E) (a : Cell) :=
  (m:ℝ)^2 * read W x (a,0)
def solution (T m : ℕ) (W : Family E) (x : E) :=
  assemble T m W (fun a => rhs m W x a.1 / level m a.2)

variable {T m : ℕ} {W : Family E} {a b : Slot}

theorem slot_mem {i j l : ℕ} :
    ((i,j),l) ∈ slots T m ↔ ((1 ≤ i ∧ i ≤ T) ∧ j < m) ∧ l ≤ m := by
  simp [slots,cells]

theorem radix_lt {a b c d m : ℕ} (ha : a < b) (hc : c < m) :
    a*m+c < b*m+d := by
  have e := Nat.mul_le_mul_right m (show a+1 ≤ b from ha)
  rw [Nat.add_mul,one_mul] at e
  omega

theorem radix_inj {a b c d m : ℕ} (hc : c < m) (hd : d < m)
    (h : a*m+c = b*m+d) : a=b ∧ c=d := by
  rcases lt_trichotomy a b with e|e|e
  · exact ((radix_lt (d:=d) e hc).ne h).elim
  · exact ⟨e,by rw [e] at h; omega⟩
  · exact ((radix_lt (d:=c) e hd).ne h.symm).elim

theorem rank_inj (ha : a ∈ slots T m) (hb : b ∈ slots T m) :
    rank m a = rank m b ↔ a=b := by
  rcases a with ⟨⟨i,j⟩,k⟩
  rcases b with ⟨⟨u,v⟩,l⟩
  rw [slot_mem] at ha hb
  refine ⟨fun e => ?_,fun e => congrArg _ e⟩
  obtain ⟨f,hkl⟩ := radix_inj (Nat.lt_succ_of_le ha.2) (Nat.lt_succ_of_le hb.2) e
  obtain ⟨g,hjv⟩ := radix_inj ha.1.2 hb.1.2 f
  have hiu : i=u := by change i-1 = u-1 at g; omega
  simp [hiu,hjv,hkl]

theorem rank_lt (ha : a ∈ slots T m) : rank m a < T*m*(m+1) := by
  rcases a with ⟨⟨i,j⟩,k⟩
  rw [slot_mem] at ha
  have b := radix_lt (b:=T) (a:=i-1) (d:=0) (by omega) ha.1.2
  simp only [Nat.add_zero] at b
  exact radix_lt (d:=0) b (Nat.lt_succ_of_le ha.2)

theorem ortho_family {U : Frame E} (h : Valid (T*m*(m+1)) U) : Ortho T m (family m U) := by
  intro a ha b hb
  rw [family,family,h _ (rank_lt ha) _ (rank_lt hb)]
  simp only [rank_inj ha hb]

theorem Ortho.grid (h : Ortho T m W) : Grid T m (axes W 0) := by
  intro i hi j hj k hk l hl
  have e := h ((i,j),0) (slot_mem.mpr ⟨⟨mem_Icc.mp hi,hj⟩,by omega⟩)
    ((k,l),0) (slot_mem.mpr ⟨⟨mem_Icc.mp hk,hl⟩,by omega⟩)
  simpa [axes] using e

theorem Ortho.read_assemble (h : Ortho T m W) (c : Slot → ℝ) (ha : a ∈ slots T m) :
    read W (assemble T m W c) a = c a := by
  rw [read,assemble,inner_sum,sum_eq_single_of_mem a ha]
  · rw [inner_smul_right,h _ ha _ ha,if_pos rfl,mul_one]
  · intro b hb ne
    rw [inner_smul_right,h _ ha _ hb,if_neg (Ne.symm ne),mul_zero]

theorem Ortho.off_assemble (h : Ortho T m W) (c : Slot → ℝ) :
    off T m W (assemble T m W c) = 0 := by
  unfold off
  apply sub_eq_zero.mpr
  exact sum_congr rfl fun a ha => by rw [h.read_assemble c ha]

theorem level_pos (hm : 0 < m) (j : ℕ) : 0 < level m j := by
  unfold level scale
  split_ifs <;> positivity

@[simp] theorem level_zero (m : ℕ) : level m 0 = 1 := by simp [level,scale]
@[simp] theorem level_last (m : ℕ) : level m m = 1 := by simp [level]

theorem Ortho.solution_weighted (h : Ortho T m W) (hm : 0 < m) (x : E)
    {a : Cell} (ha : a ∈ cells T m) {l : ℕ} (hl : l ≤ m) :
    weighted m W (solution T m W x) a l = rhs m W x a := by
  have e : (a,l) ∈ slots T m := mem_product.mpr ⟨ha,mem_range.mpr (Nat.lt_succ_of_le hl)⟩
  rw [weighted,solution,h.read_assemble _ e,mul_div_cancel₀ _ (level_pos hm _).ne']

theorem solution_zero (T m : ℕ) (W : Family E) : solution T m W 0 = 0 := by
  simp [solution,assemble,rhs,read]

end HigherOrderBilevel.Initialized
