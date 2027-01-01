import SplittingStability.Closure

noncomputable section
open Filter Topology
namespace SplittingStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Problem
variable (P : Problem H) (z : State H)

private theorem cluster (U : Ultrafilter ℕ) (hU : U.toFilter ≤ atTop) {s : State H}
    (hs : P.step s = s) : ∃ v, P.step v = v ∧ WeakState (P.run z) U v ∧
      Weak (fun n => P.x (P.run z n)) U (P.t v) := by
  obtain ⟨B,hB⟩ := P.bounded z hs
  obtain ⟨r,hr⟩ := Weak.exists_limit U (f := fun n => (P.run z n).1) (fun n => (hB n).1)
  obtain ⟨h,hh⟩ := Weak.exists_limit U (f := fun n => (P.run z n).2) (fun n => (hB n).2)
  obtain ⟨_,hX⟩ := P.x_bounded z hs
  obtain ⟨q,hq⟩ := Weak.exists_limit U hX
  have hw : WeakState (P.run z) U (r,h) := ⟨hr,hh⟩
  obtain ⟨hv,he⟩ := P.closed z hs hU hw hq
  exact ⟨(r,h),hv,hw,by rw [he]; exact hq⟩

/-- Weak convergence of the state and all three shadows to an encoded solution. -/
theorem convergence (sol : ∃ q, P.Solves q) : ∃ v,
    P.step v = v ∧ P.Solves (P.t v) ∧ WeakState (P.run z) atTop v ∧
    Weak (fun n => P.x (P.run z n)) atTop (P.t v) ∧
    Weak (fun n => P.y (P.run z n)) atTop (P.t v) ∧
    Weak (fun n => P.t (P.run z n)) atTop (P.t v) := by
  obtain ⟨q,hq⟩ := sol
  obtain ⟨s,hs,_⟩ := P.fixed_of_solution hq
  obtain ⟨v,hv,hw,_⟩ := P.cluster z (Ultrafilter.of atTop) (Ultrafilter.of_le _) hs
  have allU (U : Ultrafilter ℕ) (hU : U.toFilter ≤ atTop) :
      WeakState (P.run z) U v ∧ Weak (fun n => P.x (P.run z n)) U (P.t v) := by
    obtain ⟨v',hv',hw',hx'⟩ := P.cluster z U hU hs
    rw [P.unique_weak z (Ultrafilter.of_le _) hU hv hv' hw hw']
    exact ⟨hw',hx'⟩
  have hx := Weak.via_ultra (fun U hU => (allU U hU).2)
  obtain ⟨hy,ht,_⟩ := P.shadows z hs le_rfl hx
  exact ⟨v,hv,P.solution_of_fixed hv,⟨Weak.via_ultra fun U hU => (allU U hU).1.1,
    Weak.via_ultra fun U hU => (allU U hU).1.2⟩,hx,hy,ht⟩

end Problem
end SplittingStability
