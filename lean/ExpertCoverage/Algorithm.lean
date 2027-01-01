import ExpertCoverage.Data
import ExpertCoverage.Penalty
/-!
# Bernstein VI-LCB, specialized to γ = 1/2

Li, Shi, Chen, Chi and Wei (arXiv:2204.05275v4), Algorithm 1, equations
(24)–(28). The common log parameter is L = c_b log(2N/δ).
The empirical transition means below group the records by their five
possible types. All iterations reuse the same N samples.
-/
noncomputable section
namespace ExpertCoverage
open State Atom
variable {N : ℕ}

-- Unfold record fields at concrete atoms without re-generating the
-- private pattern-matching lemmas of the data module.
@[local simp] private theorem row_safe : row safe = (start, true) := rfl
@[local simp] private theorem row_up : row up = (start, false) := rfl
@[local simp] private theorem row_down : row down = (start, false) := rfl
@[local simp] private theorem row_high : row high = (win, false) := rfl
@[local simp] private theorem row_low : row low = (lose, false) := rfl
@[local simp] private theorem dest_safe : dest safe = lose := rfl
@[local simp] private theorem dest_up : dest up = win := rfl
@[local simp] private theorem dest_down : dest down = lose := rfl
@[local simp] private theorem dest_high : dest high = win := rfl
@[local simp] private theorem dest_low : dest low = lose := rfl

def visits (D : Data N) (s : State) (a : Bool) :=
  ∑ z, if row z = (s, a) then count D z else 0

def emp (D : Data N) (s : State) (a : Bool) (V : State → ℝ) :=
  if visits D s a = 0 then (∑ t, V t) / 3 else
    (∑ z, if row z = (s, a) then count D z * V (dest z) else 0) / visits D s a

def variance (D : Data N) (s : State) (a : Bool) (V : State → ℝ) :=
  emp D s a (fun t => V t ^ 2) - (emp D s a V) ^ 2

def backup (P : Penalty) (x L : ℝ) (D : Data N) (V : State → ℝ) (s : State) (a : Bool) :=
  max (reward x s a + (1 / 2) * emp D s a V -
    P.radius L (visits D s a) (variance D s a V) N) 0

abbrev Table := State → Bool → ℝ

def best (Q : Table) (s : State) := max (Q s false) (Q s true)

def iterate (P : Penalty) (x L : ℝ) (D : Data N) : ℕ → Table :=
  Nat.rec (motive := fun _ => Table) (fun _ _ => 0) fun _ Q => backup P x L D (best Q)

theorem iterate_succ (P : Penalty) (x L : ℝ) (D : Data N) (t : ℕ) :
    iterate P x L D (t+1) = backup P x L D (best (iterate P x L D t)) := rfl

def Greedy (Q : Table) (π : Policy) : Prop := ∀ s a, Q s a ≤ Q s (π s)

def greedy (Q : Table) : Policy := fun s => decide (Q s false < Q s true)

theorem greedy_spec (Q : Table) : Greedy Q (greedy Q) := by
  intro s a
  by_cases h : Q s false < Q s true
  · cases a <;> simp [greedy, h, h.le]
  · cases a <;> simp [greedy, h, le_of_not_gt h]

theorem visits_nonneg (D : Data N) (s : State) (a : Bool) : 0 ≤ visits D s a := by
  unfold visits
  exact Finset.sum_nonneg fun z _ => by split; exact count_nonneg D z; exact le_rfl

theorem emp_le_two (D : Data N) (s : State) (a : Bool) {V : State → ℝ}
    (hV : ∀ t, V t ≤ 2) : emp D s a V ≤ 2 := by
  unfold emp
  split
  · rw [sum_state]
    linarith [hV start, hV win, hV lose]
  · rename_i h
    apply (div_le_iff₀ (lt_of_le_of_ne (visits_nonneg D s a) (Ne.symm h))).mpr
    unfold visits
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    split
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hV _) (count_nonneg D z)
    · simp

theorem backup_bounds (P : Penalty) {x : ℝ} (hx : 2 ≤ x) (L : ℝ) (D : Data N) {V : State → ℝ}
    (hV : ∀ t, V t ≤ 2) (s : State) (a : Bool) : backup P x L D V s a ∈ Set.Icc (0:ℝ) 2 := by
  exact ⟨le_max_right .., max_le (by
    linarith [(rewards_bounded hx s a).2, emp_le_two D s a hV,
      P.nonneg L (visits D s a) (variance D s a V) N]) (by norm_num)⟩

private theorem zero_row (P : Penalty) (x L : ℝ) (D : Data N) {V : State → ℝ}
    (hV : ∀ t, V t ≤ 2) (a : Bool) (h : visits D lose a = 0) :
    backup P x L D V lose a = 0 := by
  rw [backup, reward, h, max_eq_right]
  linarith [emp_le_two D lose a hV, P.unseen L (variance D lose a V) N]

theorem backup_lose (P : Penalty) (x L : ℝ) (D : Data N) {V : State → ℝ}
    (hV : ∀ t, V t ≤ 2) (h0 : V lose = 0) (a : Bool) : backup P x L D V lose a = 0 := by
  by_cases h : visits D lose a = 0
  · exact zero_row P x L D hV a h
  cases a with
  | false =>
    have he : emp D lose false V = 0 := by
      rw [emp, if_neg h]
      simp [sum_atom, h0]
    rw [backup, reward, he, max_eq_right]
    linarith [P.nonneg L (visits D lose false) (variance D lose false V) N]
  | true => exact (h (by simp [visits, sum_atom])).elim

theorem invariant (P : Penalty) {x : ℝ} (hx : 2 ≤ x) (L : ℝ) (D : Data N) (t : ℕ) :
    (∀ s, best (iterate P x L D t) s ∈ Set.Icc (0:ℝ) 2) ∧ best (iterate P x L D t) lose = 0 := by
  induction t with
  | zero => norm_num [best, iterate]
  | succ t ih =>
    have hu := fun s => (ih.1 s).2
    constructor
    · intro s
      have h := backup_bounds P hx L D hu s
      exact ⟨le_max_of_le_left (h false).1, max_le (h false).2 (h true).2⟩
    · simp only [best, iterate_succ, backup_lose P x L D hu ih.2, max_self]

theorem expert_visits (D : Data N) :
    visits D start false = count D up + count D down := by
  simp [visits, sum_atom]

theorem safe_visits (D : Data N) : visits D start true = count D safe := by
  simp [visits, sum_atom]

def fraction (D : Data N) := count D up / visits D start false

theorem expert_emp (D : Data N) (hm : 0 < visits D start false)
    {V : State → ℝ} (h0 : V lose = 0) : emp D start false V = fraction D * V win := by
  rw [emp, if_neg hm.ne', fraction]
  simp [sum_atom, h0]
  ring

theorem expert_variance (D : Data N) (hm : 0 < visits D start false)
    {V : State → ℝ} (h0 : V lose = 0) :
    variance D start false V = fraction D * (1 - fraction D) * V win ^ 2 := by
  rw [variance, expert_emp D hm h0, expert_emp D hm (V := fun s => V s ^ 2) (by simp [h0])]
  ring

theorem safe_emp (D : Data N) (hm : 0 < visits D start true)
    {V : State → ℝ} (h0 : V lose = 0) : emp D start true V = 0 := by
  rw [emp, if_neg hm.ne']
  simp [sum_atom, h0]

theorem safe_variance (D : Data N) (hm : 0 < visits D start true)
    {V : State → ℝ} (h0 : V lose = 0) : variance D start true V = 0 := by
  rw [variance, safe_emp D hm h0, safe_emp D hm (V := fun s => V s ^ 2) (by simp [h0])]
  norm_num

end ExpertCoverage
