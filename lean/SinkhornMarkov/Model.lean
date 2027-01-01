import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

/-!
# Two fair chains with four real labels

Both transition matrices have two identical rows (1/2, 1/2).
We use the unnormalized discounted cost, with discount 1/2.
The bit d selects which of the two coordinates is pinned in a projection.
-/

noncomputable section
open Finset
namespace SinkhornMarkov

abbrev State := Bool × Bool
abbrev Plan := State → ℝ
abbrev Kernel := State → Plan

def bridge : State := (false, true)
def costly : State := (true, false)

def neighbor (d : Bool) : State := (d, d)

def penalty (c : Plan) : ℝ :=
  c costly + c bridge - c (false, false) - c (true, true)

/-- A cell which is cheapest along both its row and its column, although
the unique optimal coupling uses the diagonal. -/
structure Instance where
  cost : Plan
  cheap : ∀ d, cost bridge ≤ cost (neighbor d)
  gap : 1/2 ≤ penalty cost

/-- Labels (x,1) on the first chain and (0,y) on the second. -/
def labelCost (x y : ℝ) (s : State) : ℝ :=
  |(if s.1 then 1 else x) - (if s.2 then y else 0)|

def tied : Instance where
  cost := labelCost (1/3) (2/3)
  cheap := by intro d; cases d <;> norm_num [labelCost, neighbor, bridge]
  gap := by norm_num [penalty, labelCost, costly, bridge]

/-- The four costs are 7/20, 1/4, 1 and 2/5, in row-major order. -/
def strict : Instance where
  cost := labelCost (7/20) (3/5)
  cheap := by intro d; cases d <;> norm_num [labelCost, neighbor, bridge]
  gap := by norm_num [penalty, labelCost, costly, bridge]

theorem strict_margin (d : Bool) :
    1/10 ≤ strict.cost (neighbor d) - strict.cost bridge := by
  cases d <;> norm_num [strict, labelCost, neighbor, bridge]

def cell (d i j : Bool) : State := if d then (j, i) else (i, j)
def pin (d : Bool) (s : State) : Bool := if d then s.2 else s.1
def mass (f : Plan) (d i : Bool) : ℝ := ∑ j, f (cell d i j)

structure Prob (f : Plan) : Prop where
  nonneg : ∀ t, 0 ≤ f t
  total : ∑ t, f t = 1

structure Feasible (f : Plan) : Prop extends Prob f where
  margin : ∀ d i, mass f d i = 1 / 2

def Valid (P : Kernel) : Prop := ∀ s, Feasible (P s)

def productPlan : Plan := fun _ => 1 / 4
def synchronous : Plan := fun t => if t.1 = t.2 then 1 / 2 else 0

lemma sum_four (f : Plan) : ∑ t, f t =
    (f (true, true) + f (true, false)) + (f (false, true) + f (false, false)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

lemma mass_total (f : Plan) (d : Bool) : ∑ i, mass f d i = ∑ t, f t := by
  cases d <;> simp [mass, cell, sum_four]
  ring

lemma mass_nonneg {f : Plan} (h : ∀ t, 0 ≤ f t) (d i : Bool) :
    0 ≤ mass f d i := sum_nonneg fun _ _ => h _

lemma mass_pos {f : Plan} (h : ∀ t, 0 < f t) (d i : Bool) :
    0 < mass f d i := by
  rw [mass, Fintype.sum_bool]
  exact add_pos (h _) (h _)

lemma le_mass {f : Plan} (h : ∀ t, 0 ≤ f t) (d : Bool) (t : State) :
    f t ≤ mass f d (pin d t) := by
  have H := single_le_sum (s := univ) (f := fun j => f (cell d (pin d t) j))
    (fun _ _ => h _) (mem_univ (pin (!d) t))
  have he : cell d (pin d t) (pin (!d) t) = t := by cases d <;> rfl
  simp only [he] at H
  exact H

lemma mass_le_sum {f : Plan} (h : ∀ t, 0 ≤ f t) (d i : Bool) :
    mass f d i ≤ ∑ t, f t := by
  rw [← mass_total f d]
  exact single_le_sum (f := mass f d) (fun j _ => mass_nonneg h d j) (mem_univ i)

lemma prob_of_margin {f : Plan} (h : ∀ t, 0 ≤ f t) {d : Bool}
    (hm : ∀ i, mass f d i = 1 / 2) : Prob f := by
  refine ⟨h, ?_⟩
  rw [← mass_total f d, Fintype.sum_bool, hm, hm]
  norm_num

theorem product_feasible : Feasible productPlan := by
  constructor
  · exact ⟨by intro t; norm_num [productPlan], by norm_num [sum_four, productPlan]⟩
  · intro d i
    norm_num [mass, Fintype.sum_bool, productPlan]

theorem synchronous_feasible : Feasible synchronous := by
  constructor
  · refine ⟨?_, by norm_num [sum_four, synchronous]⟩
    intro t
    unfold synchronous
    split <;> norm_num
  · intro d i
    cases d <;> cases i <;> norm_num [mass, cell, synchronous, Fintype.sum_bool]

/-- Equal fair marginals force the two off-diagonal entries to agree. -/
theorem Feasible.offdiag {f : Plan} (h : Feasible f) : f costly = f bridge := by
  have H := (h.margin true false).trans (h.margin false false).symm
  simp [mass, cell] at H
  exact H

end SinkhornMarkov
