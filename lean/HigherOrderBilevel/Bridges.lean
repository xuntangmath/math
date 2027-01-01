import HigherOrderBilevel.Propagation

/-!
Weighted coordinates for the hyperobjective. A row has m edges. Consecutive
rows share their endpoints. Rows 0 and T interpolate the two boundary costs.
All coordinates are dimensionless, with internal nodes scaled by λ√m.
-/
noncomputable section
open Finset Real
namespace HigherOrderBilevel.Initialized

abbrev Net := ℕ → ℕ → ℝ
def endpoints (X : Net) : Nodes := fun i => X i 0
def jump (X : Net) (i j : ℕ) := X i (j+1) - X i j
def pair (T m : ℕ) (X V : Net) :=
  (∑ i ∈ Icc 1 T, X i 0 * V i 0) +
  ∑ i ∈ range (T+1), (m:ℝ) * ∑ j ∈ range m, jump X i j * jump V i j

def mass (T m : ℕ) (V : Net) :=
  (∑ i ∈ Icc 1 T, (V i 0)^2) +
  ∑ i ∈ range (T+1), (∑ j ∈ range m, (V i j)^2) / m

def spike (k i : ℕ) : ℝ := if i = k then 1 else 0
def hat (m k : ℕ) : Net := fun i j =>
  spike k i + (j:ℝ)/m * (spike k (i+1) - spike k i)

def Linked (T m : ℕ) (X : Net) : Prop := ∀ i ≤ T, X i m = X (i+1) 0
def Boundary (T m : ℕ) (X : Net) : Prop :=
  ∀ i, i = 0 ∨ i = T → ∀ j ≤ m,
    X i j = X i 0 + (j:ℝ)/m * (X (i+1) 0 - X i 0)
def Free (T m : ℕ) (V : Net) : Prop :=
  Linked T m V ∧ Boundary T m V ∧ V 0 0 = 0 ∧ V (T+1) 0 = 0

variable {T m k : ℕ} {X : Net}
@[simp] theorem hat_start (m k i : ℕ) : hat m k i 0 = spike k i := by simp [hat]

theorem hat_linked (hm : 0 < m) (T k : ℕ) : Linked T m (hat m k) := by
  intro i _
  simp [hat,show (m:ℝ) ≠ 0 by positivity]

theorem hat_boundary (T m k : ℕ) : Boundary T m (hat m k) := by
  intro i _ j _
  rw [hat_start,hat_start]
  rfl

theorem hat_free (hm : 0 < m) (hk : k ∈ Icc 1 T) : Free T m (hat m k) := by
  rw [mem_Icc] at hk
  refine ⟨hat_linked hm _ _,hat_boundary _ _ _,?_,?_⟩ <;>
    simp [spike,show 0 ≠ k by omega,show T+1 ≠ k by omega]

theorem hat_jump (m k i j : ℕ) :
    jump (hat m k) i j = (spike k (i+1) - spike k i)/m := by
  unfold jump hat
  rw [Nat.cast_add,Nat.cast_one]
  ring

theorem row_test (hm : 0 < m) (h : Linked T m X) (k : ℕ) {i : ℕ} (hi : i ≤ T) :
    (m:ℝ) * ∑ j ∈ range m, jump X i j * jump (hat m k) i j =
      (X (i+1) 0 - X i 0) * (spike k (i+1) - spike k i) := by
  simp only [hat_jump, ← sum_mul]
  rw [show (∑ j ∈ range m, jump X i j) = X (i+1) 0 - X i 0 by
    unfold jump; rw [sum_range_sub,h i hi]]
  field_simp

theorem sum_spike (S : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ S, g i * spike k i = if k ∈ S then g k else 0 := by
  simp only [spike,mul_ite,mul_one,mul_zero,sum_ite_eq']

theorem pair_hat (hm : 0 < m) (h : Linked T m X) (hk : k ∈ Icc 1 T) :
    pair T m X (hat m k) = 3*X k 0 - X (k-1) 0 - X (k+1) 0 := by
  have h0 := mem_Icc.mp hk
  have e (i : ℕ) : spike k (i+1) = spike (k-1) i := by
    simp [spike,show i+1 = k ↔ i = k-1 by omega]
  unfold pair
  simp only [hat_start]
  rw [sum_spike, if_pos hk, sum_congr (s₁:=range (T+1)) (s₂:=range (T+1))
    rfl (fun i hi => row_test hm h k (i:=i) (by rw [mem_range] at hi; omega))]
  simp only [e,mul_sub,sum_sub_distrib]
  rw [sum_spike, sum_spike,if_pos (mem_range.mpr (by omega)),if_pos (mem_range.mpr (by omega)),
    show k-1+1=k by omega]
  ring

theorem pair_origin (hm : 0 < m) (h : Linked T m X) :
    pair T m X (hat m 0) = X 0 0 - X 1 0 := by
  unfold pair
  simp only [hat_start]
  rw [sum_spike, if_neg (by simp), sum_congr (s₁:=range (T+1)) (s₂:=range (T+1))
    rfl (fun i hi => row_test hm h 0 (i:=i) (by rw [mem_range] at hi; omega))]
  simp [spike,mul_ite]

theorem pair_sub (T m : ℕ) (X Y Z : Net) :
    pair T m X (Y-Z) = pair T m X Y - pair T m X Z := by
  have e (i j : ℕ) : jump (Y-Z) i j = jump Y i j - jump Z i j := by
    simp only [jump,Pi.sub_apply]; ring
  simp only [pair,Pi.sub_apply,e,mul_sub,sum_sub_distrib]
  ring

theorem pair_self (T m : ℕ) (X : Net) :
    pair T m X X = (∑ i ∈ Icc 1 T, (X i 0)^2) +
      ∑ i ∈ range (T+1), (m:ℝ) * ∑ j ∈ range m, (jump X i j)^2 := by
  simp [pair,pow_two]

theorem pair_nonneg (T m : ℕ) (X : Net) : 0 ≤ pair T m X X := by
  rw [pair_self]; positivity

theorem mass_nonneg (T m : ℕ) (X : Net) : 0 ≤ mass T m X := by
  unfold mass; positivity

theorem path_bound (X : Net) (i : ℕ) {j m : ℕ} (hj : j ≤ m) :
    (X i j - X i 0)^2 ≤ (m:ℝ)*∑ k ∈ range m, (jump X i k)^2 := by
  have c := sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1:ℝ)) (jump X i)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at c
  rw [show (∑ k ∈ range j, jump X i k) = X i j - X i 0 by
    unfold jump; rw [sum_range_sub]] at c
  exact c.trans (mul_le_mul (by exact_mod_cast hj)
    (sum_le_sum_of_subset_of_nonneg (range_mono hj) (by intros; positivity))
    (by positivity) (by positivity))

theorem mass_bound (hm : 0 < m) (T : ℕ) (V : Net) (h : V 0 0 = 0) :
    mass T m V ≤ 3*pair T m V V := by
  have hrow (i : ℕ) :
      (∑ j ∈ range m, V i j ^ 2) / m ≤ 2*(V i 0)^2 + 2*(m*∑ j ∈ range m, jump V i j ^ 2) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < m),mul_comm _ (m:ℝ),← nsmul_eq_mul]
    conv_rhs => lhs; rw [← card_range m]
    rw [← sum_const]
    apply sum_le_sum
    intro j hj
    nlinarith [path_bound V i (mem_range.mp hj).le,sq_nonneg (V i j - 2*V i 0)]
  have he : ∑ i ∈ range (T+1), (V i 0)^2 = ∑ i ∈ Icc 1 T, (V i 0)^2 := by
    rw [show Icc 1 T = Ico 1 (T+1) by ext i; simp, sum_Ico_eq_sub _ (by omega)]
    simp [h]
  rw [mass,pair_self]
  refine (add_le_add le_rfl (sum_le_sum (s:=range (T+1)) fun i _ => hrow i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,he]
  have ha : 0 ≤ ∑ i ∈ range (T+1), (m:ℝ)*∑ j ∈ range m, jump V i j ^ 2 := by positivity
  linarith

end HigherOrderBilevel.Initialized
