import Multiway.Regret

/-! A second convention ranks the two positive singleton discard
activities together with the three matches. A discarded arrival does
not wait. Here and in the planning LP, a,b,c index ABC,BD,CE and
d,e index discard-D,discard-E. -/

namespace Multiway
open Item Job

def jobRank (r : Item → ℕ) (j : Job) := r (jobIndex j)

/-- On a surplus arrival the job must beat the available discard.
The tie convention is immaterial for strict total orders. -/
def beatsDiscard (r : Item → ℕ) (i : Item) (j : Job) : Prop :=
  i = d ∨ i = e → jobRank r j < r i

def Cleared (P : Policy) : Prop :=
  ∀ w, (P.run w).stock d = 0 ∧ (P.run w).stock e = 0

/-- A policy that ranks all five basic activities. An unmatched D or E
is discarded, as its singleton activity is always feasible on arrival. -/
structure BasisPriority (P : Policy) (r : Item → ℕ) : Prop where
  cleared : Cleared P
  eligible : ∀ w i j, P.move w i = some j → beatsDiscard r i j
  work : ∀ w i j, Fits (P.run w).stock i j → beatsDiscard r i j → P.move w i ≠ none
  first : ∀ w i j, P.move w i = some j →
    ∀ k, Fits (P.run w).stock i k → beatsDiscard r i k → jobRank r j ≤ jobRank r k

/-- Ranking a discard before its only incident match deletes that pair. -/
def active (r : Item → ℕ) : Finset Job :=
  Finset.univ.filter fun j => (j = bd → r b < r d) ∧ (j = ce → r c < r e)

theorem active_iff {P : Policy} (hc : Cleared P) (r : Item → ℕ)
    {w : History} {i : Item} {j : Job} (hf : Fits (P.run w).stock i j) :
    j ∈ active r ↔ beatsDiscard r i j := by
  obtain ⟨hd, he⟩ := hc w
  cases j with
  | abc =>
    have h := hf.1
    cases i <;> simp [column, load, single, active, beatsDiscard] at h ⊢
  | bd =>
    have h := hf.2 d
    have hi : i = d := by
      by_contra hn
      simp [arrive, hd, Ne.symm hn, column, load, single] at h
    subst i
    simp [active, beatsDiscard, jobRank, jobIndex]
  | ce =>
    have h := hf.2 e
    have hi : i = e := by
      by_contra hn
      simp [arrive, he, Ne.symm hn, column, load, single] at h
    subst i
    simp [active, beatsDiscard, jobRank, jobIndex]

theorem basis_priority_iff (P : Policy) (r : Item → ℕ) :
    BasisPriority P r ↔ Cleared P ∧ Priority P (active r) (fun _ => jobRank r) := by
  constructor
  · intro h
    refine ⟨h.cleared, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro w i j hm
      exact (active_iff h.cleared r (P.fits w i hm)).mpr (h.eligible w i j hm)
    · intro w i j hj hf
      exact h.work w i j hf ((active_iff h.cleared r hf).mp hj)
    · intro w i j hm k hk hf
      exact h.first w i j hm k hf ((active_iff h.cleared r hf).mp hk)
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_, ?_, ?_⟩
    · intro w i j hm
      exact (active_iff hc r (P.fits w i hm)).mp (h.only w i j hm)
    · intro w i j hf hw
      exact h.work w i j ((active_iff hc r hf).mpr hw) hf
    · intro w i j hm k hf hw
      exact h.first w i j hm k ((active_iff hc r hf).mpr hw) hf

noncomputable def rankBasis (r : Item → ℕ) : Policy :=
  ranked (active r) (fun _ => jobRank r) clearSurplus

theorem rankBasis_spec (r : Item → ℕ) : BasisPriority (rankBasis r) r := by
  apply (basis_priority_iff _ _).mpr
  refine ⟨?_, ranked_priority _ _ _⟩
  intro w
  cases w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w => simp [rankBasis, Policy.run, ranked, clearSurplus]

theorem basis_linear {P : Policy} {r : Item → ℕ} (h : BasisPriority P r) (t : ℕ) :
    (t : ℝ) / 80 - 4 ≤ regret P t :=
  linear_regret ((basis_priority_iff _ _).mp h).2.toGreedy t

theorem no_basis_priority :
    ¬ ∃ (P : Policy) (r : Item → ℕ), BasisPriority P r ∧ BoundedRegret P := by
  rintro ⟨P, r, h, hb⟩
  exact unbounded ((basis_priority_iff _ _).mp h).2.toGreedy hb

end Multiway
