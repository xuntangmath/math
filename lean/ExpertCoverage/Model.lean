import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# A family of discounted three-state MDPs

The initial state is `start` and the discount is 1/2. At the initial state
`false` is the expert action and `true` is the safe, suboptimal action.
All rewards are deterministic. The parameter x will be N^(1/8).
-/

noncomputable section
namespace ExpertCoverage

inductive State
  | start | win | lose
  deriving Fintype, DecidableEq

open State

abbrev Policy := State → Bool
def expert : Policy := fun _ => false

theorem sum_state (f : State → ℝ) : ∑ s, f s = f start + f win + f lose := by
  have he : (Finset.univ : Finset State) = {start, win, lose} := by
    ext s
    cases s <;> simp
  simp [he, add_assoc]

def gap (x : ℝ) := 1 / x ^ 4

def reward (x : ℝ) : State → Bool → ℝ
  | start, false => 0
  | start, true => 1 / 2 - gap x
  | win, _ => 1
  | lose, _ => 0

def transition : State → Bool → State → ℝ
  | start, false, start => 0
  | start, false, _ => 1 / 2
  | start, true, t => if t = lose then 1 else 0
  | win, _, t => if t = win then 1 else 0
  | lose, _, t => if t = lose then 1 else 0

theorem kernel_law (s : State) (a : Bool) :
    (∀ t, 0 ≤ transition s a t) ∧ ∑ t, transition s a t = 1 := by
  constructor
  · intro t
    cases s <;> cases a <;> cases t <;> simp [transition]
  · cases s <;> cases a <;> norm_num [sum_state, transition]

theorem gap_bounds {x : ℝ} (hx : 2 ≤ x) : 0 < gap x ∧ gap x ≤ 1 / 16 := by
  have h : (2:ℝ)^4 ≤ x^4 := by gcongr
  have h0 : 0 < x := by linarith
  exact ⟨by unfold gap; positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem rewards_bounded {x : ℝ} (hx : 2 ≤ x) (s : State) (a : Bool) :
    reward x s a ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h, h'⟩ := gap_bounds hx
  cases s <;> cases a <;> simp [reward, Set.mem_Icc]
  constructor <;> linarith

/-- The discounted return of each deterministic stationary policy. -/
def value (x : ℝ) (π : Policy) : State → ℝ
  | start => if π start then 1 / 2 - gap x else 1 / 2
  | win => 2
  | lose => 0

def Evaluates (x : ℝ) (π : Policy) (V : State → ℝ) : Prop :=
  ∀ s, V s = reward x s (π s) + (1 / 2) * ∑ t, transition s (π s) t * V t

theorem value_unique (x : ℝ) (π : Policy) (V : State → ℝ) :
    Evaluates x π V ↔ V = value x π := by
  constructor
  · intro h
    have hw := h win
    have hl := h lose
    have hs := h start
    simp [sum_state, transition, reward] at hw hl hs
    funext s
    cases s with
    | start => cases ha : π start <;> simp [ha, value] at hs ⊢ <;> linarith
    | win => simp [value]; linarith
    | lose => simp [value]; linarith
  · rintro rfl s
    cases s <;> cases ha : π start <;>
      norm_num [ha, value, reward, transition, sum_state]

theorem optimal {x : ℝ} (hx : 2 ≤ x) (π : Policy) (s : State) :
    value x π s ≤ value x expert s := by
  have h := (gap_bounds hx).1
  cases s <;> cases ha : π start <;> simp [value, ha, expert]
  linarith

def loss (x : ℝ) (π : Policy) := value x expert start - value x π start

theorem loss_formula (x : ℝ) (π : Policy) :
    loss x π = if π start then gap x else 0 := by
  cases ha : π start <;> simp [loss, value, expert, ha]

/-- The normalized discounted state occupancy of the expert. -/
def occ : State → ℝ
  | start => 1 / 2
  | _ => 1 / 4

def Flow (d : State → ℝ) : Prop :=
  ∀ t, d t = (if t = start then 1 / 2 else 0) +
    (1 / 2) * ∑ s, d s * transition s (expert s) t

theorem occ_unique (d : State → ℝ) : Flow d ↔ d = occ := by
  constructor
  · intro h
    have hs := h start
    have hw := h win
    have hl := h lose
    simp [sum_state, transition, expert] at hs hw hl
    funext s
    cases s <;> simp [occ] <;> linarith
  · rintro rfl t
    cases t <;> simp [occ, sum_state, transition, expert] <;> norm_num

theorem occ_distribution : (∀ s, 0 ≤ occ s) ∧ ∑ s, occ s = 1 := by
  constructor
  · intro s
    cases s <;> norm_num [occ]
  · norm_num [sum_state, occ]

/-- q is the probability of logging the suboptimal action at the initial state. -/
def q (x : ℝ) := 1 / (x ^ 2 + 1)

def mu (x : ℝ) (s : State) (a : Bool) : ℝ :=
  if a then (if s = start then q x else 0) else (1 - q x) * occ s

def C (x : ℝ) := 1 + 1 / x ^ 2

theorem q_bounds {x : ℝ} (hx : 2 ≤ x) : 0 < q x ∧ q x ≤ 1 / 2 := by
  unfold q
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

theorem mu_distribution {x : ℝ} (hx : 2 ≤ x) :
    (∀ s a, 0 ≤ mu x s a) ∧ ∑ s, ∑ a, mu x s a = 1 := by
  obtain ⟨h, h'⟩ := q_bounds hx
  constructor
  · intro s a
    cases s <;> cases a <;> simp [mu, occ] <;> linarith
  · simp [sum_state, mu, occ]
    ring

/-- The inequality formulation handles rows of zero logging mass. -/
def Covers (x c : ℝ) : Prop :=
  ∀ s a, (if a = expert s then occ s else 0) ≤ c * mu x s a

theorem exact_coverage {x : ℝ} (hx : 2 ≤ x) (c : ℝ) : Covers x c ↔ C x ≤ c := by
  have h0 : 0 < x := by linarith
  have hC : 0 < C x := by unfold C; positivity
  have hq := (q_bounds hx).2
  have he : C x * (1 - q x) = 1 := by
    unfold C q
    field_simp
    ring
  constructor
  · intro h
    have hh := h start false
    simp [mu, expert, occ] at hh
    apply le_of_mul_le_mul_right _ (show 0 < 1 - q x by linarith)
    rw [he]
    linarith
  · intro hc s a
    calc
      _ ≤ C x * mu x s a := by
        cases a with
        | false => simp [expert, mu, ← mul_assoc, he]
        | true =>
          simp only [expert, Bool.true_eq_false, ↓reduceIte]
          exact mul_nonneg hC.le ((mu_distribution hx).1 _ _)
      _ ≤ c * mu x s a := mul_le_mul_of_nonneg_right hc ((mu_distribution hx).1 _ _)

end ExpertCoverage
