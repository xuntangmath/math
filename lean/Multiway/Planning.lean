import Multiway.Model

/-! Standard equality-form planning LP, with one zero-reward discard
column for each type. The positive columns have an explicit inverse. -/

namespace Multiway
open Item Job

@[ext] structure Plan (R : Type) where
  x : Job → R
  slack : Item → R

def Plan.balance {R : Type} [Add R] (p : Plan R) (i : Item) : R :=
  load p.x i + p.slack i

/-- Coordinates a,b,c stand for ABC, BD, CE. Coordinates d,e stand for
the two surplus types' singleton discard columns. -/
def basis {R : Type} [Zero R] (z : Item → R) : Plan R where
  x
    | abc => z a
    | bd => z b
    | ce => z c
  slack
    | d => z d
    | e => z e
    | _ => 0

def jobIndex : Job → Item
  | abc => a
  | bd => b
  | ce => c

theorem basis_job {R : Type} [Zero R] (z : Item → R) (j : Job) :
    (basis z).x j = z (jobIndex j) := by cases j <;> rfl

noncomputable section

def Feasible (q : Item → ℝ) (p : Plan ℝ) : Prop :=
  (∀ j, 0 ≤ p.x j) ∧ (∀ i, 0 ≤ p.slack i) ∧ p.balance = q

def UniqueOptimum (q : Item → ℝ) (p : Plan ℝ) : Prop :=
  Feasible q p ∧ ∀ y, Feasible q y →
    value y.x ≤ value p.x ∧ (value y.x = value p.x → y = p)

def coords (q : Item → ℝ) : Item → ℝ
  | a => q a
  | b => q b - q a
  | c => q c - q a
  | d => q d - (q b - q a)
  | e => q e - (q c - q a)

def solution (q : Item → ℝ) := basis (coords q)

theorem balance_solution (q : Item → ℝ) : (solution q).balance = q := by
  funext i
  cases i <;> simp [solution, basis, Plan.balance, load, coords]

theorem basis_invertible :
    Function.Bijective (fun z : Item → ℝ => (basis z).balance) := by
  have inv (z : Item → ℝ) : coords (basis z).balance = z := by
    funext i
    cases i <;> simp [coords, Plan.balance, basis, load]
  exact ⟨Function.LeftInverse.injective (g := coords) inv,
    fun q => ⟨coords q, balance_solution q⟩⟩

/-- A unique maximizer supported on exactly the five independent columns. -/
def GoodLP (q : Item → ℝ) : Prop :=
  Function.Bijective (fun z : Item → ℝ => (basis z).balance) ∧
  (∀ i, 0 < coords q i) ∧ UniqueOptimum q (solution q)

theorem dual_gap {q : Item → ℝ} {p : Plan ℝ} (h : Feasible q p) :
    q a + q b + q c - value p.x = p.slack a + p.slack b + p.slack c := by
  rw [← h.2.2]
  simp only [Plan.balance, load, value]
  ring

theorem optimum_value (q : Item → ℝ) :
    value (solution q).x = q a + q b + q c := by
  simp only [solution, value, basis, coords]
  ring

theorem good_of_positive {q : Item → ℝ} (hp : ∀ i, 0 < coords q i) : GoodLP q := by
  refine ⟨basis_invertible, hp, ⟨?_, ?_, balance_solution q⟩, ?_⟩
  · intro j
    cases j
    · exact (hp a).le
    · exact (hp b).le
    · exact (hp c).le
  · intro i
    cases i
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact (hp d).le
    · exact (hp e).le
  intro p h
  have gap := dual_gap h
  have sa := h.2.1 a
  have sb := h.2.1 b
  have sc := h.2.1 c
  rw [optimum_value]
  refine ⟨by linarith, fun heq => ?_⟩
  have ha := congrFun h.2.2 a
  have hb := congrFun h.2.2 b
  have hc := congrFun h.2.2 c
  have hd := congrFun h.2.2 d
  have he := congrFun h.2.2 e
  simp only [Plan.balance, load] at ha hb hc hd he
  ext k <;> cases k <;> simp only [solution, basis, coords] <;> linarith

theorem goodLP : GoodLP prob := by
  apply good_of_positive
  intro i
  cases i <;> norm_num [coords, prob]

theorem basic_values :
    coords prob a = 2/40 ∧ coords prob b = 1/40 ∧ coords prob c = 1/40 ∧
    coords prob d = 15/40 ∧ coords prob e = 15/40 := by norm_num [coords, prob]

/-- The same basis is uniquely optimal on a whole box of right hand sides. -/
theorem stable {q : Item → ℝ} (h : ∀ i, |q i - prob i| ≤ 1/160) : GoodLP q := by
  apply good_of_positive
  have h' (i : Item) := abs_le.mp (h i)
  have ha := h' a
  have hb := h' b
  have hc := h' c
  have hd := h' d
  have he := h' e
  simp only [prob] at ha hb hc hd he
  intro i
  cases i <;> simp only [coords] <;> linarith

theorem basic_jobs (j : Job) : 0 < (solution prob).x j := by
  rw [solution, basis_job]
  exact goodLP.2.1 _

theorem basic_discards (i : Item) : 0 < (solution prob).slack i ↔ i = d ∨ i = e := by
  cases i <;> simp [solution, basis, goodLP.2.1]

end
end Multiway
