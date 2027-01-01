import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Five fully queueable types. One independent arrival in each period.
The same resource consumption map and rewards are used in the static LP,
the integer hindsight problem, and the online process. -/

namespace Multiway

inductive Item | a | b | c | d | e
  deriving DecidableEq, Fintype

inductive Job | abc | bd | ce
  deriving DecidableEq, Fintype

open Item Job

abbrev Stock := Item → ℕ
abbrev History := List Item

/-- Resource consumption of a collection of matches. -/
def load {R : Type} [Add R] (x : Job → R) : Item → R
  | a => x abc
  | b => x abc + x bd
  | c => x abc + x ce
  | d => x bd
  | e => x ce

def value {R : Type} [Semiring R] (x : Job → R) : R :=
  3 * x abc + x bd + x ce

def single (j : Job) : Job → ℕ := fun k => if k = j then 1 else 0
def column (j : Job) : Stock := load (single j)
def price (j : Job) : ℕ := value (single j)

def arrive (q : Stock) (i : Item) : Stock := fun k => q k + if k = i then 1 else 0

/-- Histories are stored most recent arrival first. -/
noncomputable def counts : History → Stock
  | [] => fun _ => 0
  | i :: w => arrive (counts w) i

noncomputable section

def prob : Item → ℝ
  | a => 2 / 40
  | b | c => 3 / 40
  | d | e => 16 / 40

theorem prob_pos (i : Item) : 0 < prob i := by cases i <;> norm_num [prob]

theorem sum_item {R : Type} [AddCommMonoid R] (f : Item → R) :
    ∑ i, f i = f a + (f b + (f c + (f d + f e))) := by
  have h : (Finset.univ : Finset Item) = {a,b,c,d,e} := by decide
  rw [h]
  simp

theorem prob_sum : ∑ i, prob i = 1 := by rw [sum_item]; norm_num [prob]

/-- Expectation over the next arrival. -/
def one (f : Item → ℝ) : ℝ := ∑ i, prob i * f i

theorem one_eq (f : Item → ℝ) :
    one f = (2*f a + 3*f b + 3*f c + 16*f d + 16*f e)/40 := by
  rw [one, sum_item]
  simp only [prob]
  ring

/-- Expectation under the actual finite i.i.d. product distribution. -/
def mean (t : ℕ) (f : History → ℝ) : ℝ :=
  ∑ w : Fin t → Item, (∏ k, prob (w k)) * f (List.ofFn w)

@[simp] theorem mean_zero (f : History → ℝ) : mean 0 f = f [] := by simp [mean]

theorem mean_succ (t : ℕ) (f : History → ℝ) :
    mean (t+1) f = mean t (fun w => one fun i => f (i :: w)) := by
  let E := Fin.consEquiv (n := t) (fun _ => Item)
  unfold mean
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.prod_univ_succ, List.ofFn_succ]
  simp [E, Fin.consEquiv, mul_assoc, mul_left_comm]

theorem mean_mono (t : ℕ) {f g : History → ℝ} (h : ∀ w, f w ≤ g w) :
    mean t f ≤ mean t g := by
  exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h _)
    (Finset.prod_nonneg fun _ _ => (prob_pos _).le)

@[simp] theorem mean_const (t : ℕ) (r : ℝ) : mean t (fun _ => r) = r := by
  have mass : (∑ w : Fin t → Item, ∏ k, prob (w k)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin t => Item) (fun _ i => prob i)]
    simp [prob_sum]
  rw [mean, ← Finset.sum_mul, mass, one_mul]

theorem mean_add (t : ℕ) (f g : History → ℝ) :
    mean t (fun w => f w + g w) = mean t f + mean t g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (t : ℕ) (f g : History → ℝ) :
    mean t (fun w => f w - g w) = mean t f - mean t g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_scale (t : ℕ) (r : ℝ) (f : History → ℝ) :
    mean t (fun w => r * f w) = r * mean t f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem mean_count (t : ℕ) (k : Item) :
    mean t (fun w => (counts w k : ℝ)) = t * prob k := by
  have step (w : History) :
      one (fun i => (counts (i :: w) k : ℝ)) = counts w k + prob k := by
    rw [one_eq]
    cases k <;> simp [counts, arrive, prob] <;> ring
  induction t with
  | zero => simp [counts]
  | succ t ih =>
    rw [mean_succ]
    simp_rw [step]
    rw [mean_add, ih, mean_const, Nat.cast_succ]
    ring

/-- Additive drift on histories, with the input law fixed above. -/
theorem drift (f : History → ℝ) (r : ℝ)
    (h : ∀ w, one (fun i => f (i :: w)) ≤ f w + r) (t : ℕ) :
    mean t f ≤ f [] + t * r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mean_succ]
    refine (mean_mono t h).trans ?_
    rw [mean_add, mean_const, Nat.cast_succ]
    linarith

end
end Multiway
