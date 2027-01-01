import Multiway.Planning
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Berge acyclicity via the ordinary incidence graph. Left vertices
are resource types, right vertices are the columns of the LP basis,
including both positive singleton discard columns. -/

namespace Multiway
open Item SimpleGraph Sum

abbrev Vertex := Item ⊕ Item

/-- Compute an incidence column by applying the actual balance map to
the corresponding unit vector. -/
def basicColumn (k : Item) : Stock :=
  (basis (fun j => if j = k then 1 else 0 : Item → ℕ)).balance

def incident : Vertex → Vertex → Prop
  | inl i, inr k | inr k, inl i => basicColumn k i ≠ 0
  | _, _ => False

def support : SimpleGraph Vertex where
  Adj := incident
  symm := by intro x y; cases x <;> cases y <;> exact id
  loopless := by intro x; cases x <;> exact id

instance : DecidableRel support.Adj := by
  intro x y
  change Decidable (incident x y)
  cases x <;> cases y <;> unfold incident <;> infer_instance

theorem support_connected : support.Connected := by
  have ha : support.Reachable (inl a) (inr a) := Adj.reachable (by decide)
  have hb : support.Reachable (inl b) (inr a) := Adj.reachable (by decide)
  have hc : support.Reachable (inl c) (inr a) := Adj.reachable (by decide)
  have hl : support.Reachable (inr b) (inr a) :=
    (Adj.reachable (by decide : support.Adj (inr b) (inl b))).trans hb
  have hr : support.Reachable (inr c) (inr a) :=
    (Adj.reachable (by decide : support.Adj (inr c) (inl c))).trans hc
  have hd : support.Reachable (inl d) (inr a) :=
    (Adj.reachable (by decide : support.Adj (inl d) (inr b))).trans hl
  have he : support.Reachable (inl e) (inr a) :=
    (Adj.reachable (by decide : support.Adj (inl e) (inr c))).trans hr
  have reach (v : Vertex) : support.Reachable v (inr a) := by
    rcases v with (i|i) <;> cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact Reachable.refl _
    · exact hl
    · exact hr
    · exact (Adj.reachable (by decide : support.Adj (inr d) (inl d))).trans hd
    · exact (Adj.reachable (by decide : support.Adj (inr e) (inl e))).trans he
  exact (connected_iff _).mpr ⟨fun x y => (reach x).trans (reach y).symm, ⟨inl a⟩⟩

theorem support_tree : support.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨support_connected, ?_⟩
  have h : ∑ v, support.degree v = 18 := by decide
  rw [support.sum_degrees_eq_twice_card_edges] at h
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  have hv : Fintype.card Vertex = 10 := by decide
  omega

theorem support_acyclic : support.IsAcyclic := support_tree.IsAcyclic

/-- Remove the two discard vertices to get the ordinary hypergraph of
positive-reward matches. -/
def includeJobs : Item ⊕ Job ↪ Vertex where
  toFun := Sum.map id jobIndex
  inj' := by
    have hinj : Function.Injective jobIndex := by
      intro j k h
      cases j <;> cases k <;> simp_all [jobIndex]
    intro x y h
    rcases x with (x | x) <;> rcases y with (y | y) <;>
      simp_all [hinj.eq_iff]

def jobSupport : SimpleGraph (Item ⊕ Job) := support.comap includeJobs

theorem jobSupport_incidence (i : Item) (j : Job) :
    jobSupport.Adj (inl i) (inr j) ↔ column j i ≠ 0 := by
  change basicColumn (jobIndex j) i ≠ 0 ↔ column j i ≠ 0
  cases i <;> cases j <;> decide

theorem jobSupport_acyclic : jobSupport.IsAcyclic := support_acyclic.of_comap includeJobs

end Multiway
