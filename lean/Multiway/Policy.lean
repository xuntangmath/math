import Multiway.Hindsight

/-! A causal online matching process. All five types can wait. After a
decision the policy may discard any residual inventory. Greediness
restricts only the choice among matches involving the new arrival. -/

namespace Multiway
open Item Job

/-- The match uses the new arrival and the rest can be filled from stock. -/
def Fits (q : Stock) (i : Item) (j : Job) : Prop :=
  column j i ≠ 0 ∧ ∀ k, column j k ≤ arrive q i k

instance (q : Stock) (i : Item) (j : Job) : Decidable (Fits q i j) := by
  unfold Fits
  infer_instance

def increment : Option Job → Job → ℕ
  | none => fun _ => 0
  | some j => single j

structure Retention where
  keep : History → Item → Stock → Stock
  shrink : ∀ w i q k, keep w i q k ≤ q k

def storeAll : Retention where
  keep _ _ q := q
  shrink _ _ _ _ := le_rfl

/-- The usual convention of discarding all residual surplus types. -/
def clearSurplus : Retention where
  keep _ _ q k := if k = d ∨ k = e then 0 else q k
  shrink _ _ _ _ := by split <;> simp

structure Policy where
  pick : History → Stock → Item → Option Job
  legal : ∀ w q i j, pick w q i = some j → Fits q i j
  retention : Retention

structure State where
  stock : Stock
  done : Job → ℕ

noncomputable def Policy.run (P : Policy) : History → State
  | [] => ⟨fun _ => 0, fun _ => 0⟩
  | i :: w =>
    let s := P.run w
    let x := increment (P.pick w s.stock i)
    let left := fun k => arrive s.stock i k - load x k
    ⟨P.retention.keep w i left, fun j => s.done j + x j⟩

noncomputable def Policy.move (P : Policy) (w : History) (i : Item) := P.pick w (P.run w).stock i

theorem Policy.fits (P : Policy) (w : History) (i : Item) {j : Job}
    (h : P.move w i = some j) : Fits (P.run w).stock i j := P.legal _ _ _ _ h

theorem stock_step (P : Policy) (w : History) (i k : Item) :
    (P.run (i :: w)).stock k + load (increment (P.move w i)) k ≤
      arrive (P.run w).stock i k := by
  let left := fun t => arrive (P.run w).stock i t - load (increment (P.move w i)) t
  have enough : load (increment (P.move w i)) k ≤ arrive (P.run w).stock i k := by
    cases h : P.move w i with
    | none => cases k <;> simp [increment, load]
    | some j => exact (P.fits w i h).2 k
  exact (Nat.add_le_add_right (P.retention.shrink w i left k) _).trans
    (Nat.sub_add_cancel enough).le

theorem done_step (P : Policy) (w : History) (i : Item) (j : Job) :
    (P.run (i :: w)).done j = (P.run w).done j + increment (P.move w i) j := rfl

theorem stock_balance (P : Policy) (w : History) (k : Item) :
    load (P.run w).done k + (P.run w).stock k ≤ counts w k := by
  induction w with
  | nil => cases k <;> simp [Policy.run, counts, load]
  | cons i w ih =>
    have used : load (P.run (i :: w)).done k =
        load (P.run w).done k + load (increment (P.move w i)) k := by
      cases k <;> simp only [load, done_step] <;> omega
    have hm := stock_step P w i k
    rw [used, counts]
    unfold arrive at hm ⊢
    omega

theorem online_fits (P : Policy) (w : History) (k : Item) :
    load (P.run w).done k ≤ counts w k := by
  exact (Nat.le_add_right _ _).trans (stock_balance P w k)

noncomputable def earned (P : Policy) (w : History) : ℝ := ↑(value (P.run w).done : ℕ)

theorem earned_le_opt (P : Policy) (w : History) : earned P w ≤ opt (counts w) :=
  Nat.cast_le.mpr (opt_integer _ _ (online_fits P w))

/-- Greedy on a fixed menu. Tie-breaking may depend on the entire past. -/
structure Greedy (P : Policy) (S : Finset Job) : Prop where
  only : ∀ w i j, P.move w i = some j → j ∈ S
  work : ∀ w i j, j ∈ S → Fits (P.run w).stock i j → P.move w i ≠ none

/-- No enabled match on the menu remains after a greedy decision.
Consequently any match enabled next period must use the new item. -/
theorem Greedy.saturated {P : Policy} {S : Finset Job} (h : Greedy P S)
    (w : History) (j : Job) (hj : j ∈ S) :
    ¬ ∀ k, column j k ≤ (P.run w).stock k := by
  induction w with
  | nil =>
    intro hf
    cases j with
    | abc => exact (by decide : ¬ (1 : ℕ) ≤ 0) (hf a)
    | bd => exact (by decide : ¬ (1 : ℕ) ≤ 0) (hf b)
    | ce => exact (by decide : ¬ (1 : ℕ) ≤ 0) (hf c)
  | cons i w ih =>
    intro hf
    have avail (k : Item) : column j k ≤ arrive (P.run w).stock i k :=
      (hf k).trans ((Nat.le_add_right _ _).trans (stock_step P w i k))
    have other (k : Item) (hne : k ≠ i) : column j k ≤ (P.run w).stock k := by
      simpa [arrive, hne] using avail k
    have uses : column j i ≠ 0 := by
      intro hz
      apply ih
      intro k
      by_cases he : k = i
      · simp [he, hz]
      · exact other k he
    have hw := h.work w i j hj ⟨uses, avail⟩
    cases hm : P.move w i with
    | none => exact hw hm
    | some m =>
      apply ih
      intro k
      by_cases he : k = i
      · subst k
        have hp := (P.fits w i hm).1
        have hs := stock_step P w i i
        rw [hm, increment, arrive, if_pos rfl] at hs
        unfold column at hp
        have := hf i
        omega
      · exact other k he

theorem Greedy.uses_arrival {P : Policy} {S : Finset Job} (h : Greedy P S)
    (w : History) (i : Item) (j : Job) (hj : j ∈ S) :
    Fits (P.run w).stock i j ↔ ∀ k, column j k ≤ arrive (P.run w).stock i k := by
  refine ⟨fun hf => hf.2, fun hf => ⟨fun hz => h.saturated w j hj ?_, hf⟩⟩
  intro k
  by_cases he : k = i
  · simp [he, hz]
  · simpa [arrive, he] using hf k

/-- A fixed ranking, even allowing a different ranking for each arrival.
Smaller numbers denote higher priority. -/
structure Priority (P : Policy) (S : Finset Job) (rank : Item → Job → ℕ) : Prop
    extends Greedy P S where
  first : ∀ w i j, P.move w i = some j →
    ∀ k ∈ S, Fits (P.run w).stock i k → rank i j ≤ rank i k

def menu (S : Finset Job) (q : Stock) (i : Item) : Finset Job :=
  S.filter (Fits q i)

noncomputable def select (s : Finset Job) (p : Job → ℕ) : Option Job :=
  if h : s.Nonempty then some (s.exists_min_image p h).choose else none

theorem select_spec {s : Finset Job} {p : Job → ℕ} {j : Job}
    (h : select s p = some j) : j ∈ s ∧ ∀ k ∈ s, p j ≤ p k := by
  unfold select at h
  split at h
  · rename_i hn
    cases Option.some.inj h
    exact (s.exists_min_image p hn).choose_spec
  · contradiction

/-- An actual implementation for every ranking and retention rule. -/
noncomputable def ranked (S : Finset Job) (rank : Item → Job → ℕ) (R : Retention) : Policy where
  pick _ q i := select (menu S q i) (rank i)
  legal _ _ _ _ h := (Finset.mem_filter.mp (select_spec h).1).2
  retention := R

theorem ranked_priority (S : Finset Job) (rank : Item → Job → ℕ) (R : Retention) :
    Priority (ranked S rank R) S rank := by
  let P := ranked S rank R
  have spec (w : History) (i : Item) (j : Job) (h : P.move w i = some j) :
      j ∈ menu S (P.run w).stock i ∧
        ∀ k ∈ menu S (P.run w).stock i, rank i j ≤ rank i k := select_spec h
  refine ⟨⟨fun w i j h => (Finset.mem_filter.mp (spec w i j h).1).1, ?_⟩, ?_⟩
  · intro w i j hj hf
    have hn : (menu S (P.run w).stock i).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨hj,hf⟩⟩
    change select (menu S (P.run w).stock i) (rank i) ≠ none
    simp [select, hn]
  · intro w i j h k hk hf
    exact (spec w i j h).2 k (Finset.mem_filter.mpr ⟨hk,hf⟩)

end Multiway
