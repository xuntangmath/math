import ExpertCoverage.Model

/-!
# The offline experiment

There are five possible transition records. The identity `joint_law` verifies
their probabilities against the logging law times the MDP transition kernel.
The expectation below uses the full product law of N independent records.
-/

noncomputable section
namespace ExpertCoverage
open State

inductive Atom
  | safe | up | down | high | low
  deriving DecidableEq, Fintype

open Atom

theorem sum_atom (f : Atom → ℝ) :
    ∑ z, f z = f safe + f up + f down + f high + f low := by
  have he : (Finset.univ : Finset Atom) = {safe, up, down, high, low} := by
    ext z
    cases z <;> simp
  simp [he, add_assoc]

def row : Atom → State × Bool
  | safe => (start, true)
  | up | down => (start, false)
  | high => (win, false)
  | low => (lose, false)

def dest : Atom → State
  | up | high => win
  | _ => lose

def weight (x : ℝ) (z : Atom) := if z = safe then q x else (1 - q x) / 4

theorem weight_nonneg {x : ℝ} (hx : 2 ≤ x) (z : Atom) : 0 ≤ weight x z := by
  obtain ⟨h, h'⟩ := q_bounds hx
  unfold weight
  split <;> linarith

theorem weight_total (x : ℝ) : ∑ z, weight x z = 1 := by
  simp [sum_atom, weight]
  ring

theorem joint_law (x : ℝ) (s : State) (a : Bool) (t : State) :
    (∑ z, if row z = (s, a) ∧ dest z = t then weight x z else 0) =
      mu x s a * transition s a t := by
  cases s <;> cases a <;> cases t <;>
    simp [sum_atom, row, dest, weight, mu, occ, transition] <;> ring

abbrev Data (N : ℕ) := Fin N → Atom

variable {N : ℕ}

def count (D : Data N) (z : Atom) : ℝ := ∑ i, if D i = z then (1 : ℝ) else 0

theorem count_nonneg (D : Data N) (z : Atom) : 0 ≤ count D z := by
  unfold count
  exact Finset.sum_nonneg fun i _ => by split <;> norm_num

theorem count_total (D : Data N) : ∑ z, count D z = (N : ℝ) := by
  unfold count
  rw [Finset.sum_comm]
  simp

def likelihood (x : ℝ) (D : Data N) : ℝ := ∏ i, weight x (D i)

def avg (x : ℝ) (F : Data N → ℝ) : ℝ := ∑ D, likelihood x D * F D

theorem avg_const (x : ℝ) (N : ℕ) (a : ℝ) : avg x (fun _ : Data N => a) = a := by
  unfold avg likelihood
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin N) (z : Atom) => weight x z)]
  simp [weight_total]

theorem avg_mono {x : ℝ} (hx : 2 ≤ x) {F G : Data N → ℝ} (h : ∀ D, F D ≤ G D) :
    avg x F ≤ avg x G :=
  Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (h D)
    (Finset.prod_nonneg fun _ _ => weight_nonneg hx _)

theorem avg_add (x : ℝ) (F G : Data N → ℝ) :
    avg x (fun D => F D + G D) = avg x F + avg x G := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_mul (x a : ℝ) (F : Data N → ℝ) :
    avg x (fun D => a * F D) = a * avg x F := by
  simp only [avg, mul_left_comm _ a, Finset.mul_sum]

theorem avg_succ (x : ℝ) (F : Data (N + 1) → ℝ) :
    avg x F = ∑ z, weight x z * avg x (fun D : Data N => F (Fin.cons z D)) := by
  unfold avg likelihood
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Atom)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  change (∏ i : Fin (N + 1), weight x ((Fin.cons z D : Data (N + 1)) i)) * F (Fin.cons z D) = _
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

end ExpertCoverage
