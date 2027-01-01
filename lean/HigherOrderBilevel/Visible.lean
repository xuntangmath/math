import HigherOrderBilevel.FirstJet

/-! Equality of the upper replies and of the nonlinear part of the lower
reply on a prefix, with no restrictions on the visible coordinates. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Prefix (T m k : ℕ) (z : Point E) (W V : Family E) : Prop where
  known : ∀ a ∈ slots T m, rank m a ≤ k → W a = V a
  tail : ∀ a ∈ slots T m, k ≤ rank m a →
    read W z.1 a = 0 ∧ read V z.1 a = 0 ∧ read W z.2.1 a = 0 ∧ read V z.2.1 a = 0

namespace Prefix
variable {T m k : ℕ} {z : Point E} {W V : Family E} {a : Slot} {i j : ℕ}
  (h : Prefix T m k z W V)
include h

theorem xwire (ha : a ∈ slots T m) :
    Wire z k (rank m a) (fun p => read W p.1 a) (fun p => read V p.1 a) := by
  refine ⟨?_,?_,fun e => by simp [read,h.known a ha e],fun e =>
    ⟨(h.tail a ha e).1,(h.tail a ha e).2.1⟩⟩ <;> unfold read <;> apply DifferentiableAt.inner ℝ <;> fun_prop

theorem uwire (ha : a ∈ slots T m) :
    Wire z k (rank m a) (fun p => read W p.2.1 a) (fun p => read V p.2.1 a) := by
  refine ⟨?_,?_,fun e => by simp [read,h.known a ha e],fun e =>
    (h.tail a ha e).2.2⟩ <;> unfold read <;> apply DifferentiableAt.inner ℝ <;> fun_prop

theorem node (hm : 0 < m) (hi : i ∈ Icc 1 T) (L : ℝ) :
    Wire z k (rank m ((i,0),0))
      (fun p => nodes T (axes W 0) L p.2.1 i) (fun p => nodes T (axes V 0) L p.2.1 i) := by
  rw [mem_Icc] at hi
  simp only [nodes,if_neg (show i ≠ 0 by omega),if_pos hi.2]
  exact (h.uwire (slot_mem.mpr ⟨⟨hi,hm⟩,by omega⟩)).factor L

theorem alpha_same (hm : 2 ≤ m) (L : ℝ) :
    Same z (fun p => alpha T m W L p.2.1) (fun p => alpha T m V L p.2.1) := by
  unfold alpha meanP
  apply Same.sub _ (Same.const _ _)
  apply Same.cap_eq
  apply Same.div
  apply Same.sum
  intro i hi
  exact (h.node (by omega) hi L).nonlinear (by exact_mod_cast hm)

theorem interior (hi : 0 < i) (hit : i < T) (hj : j < m) {l : ℕ} (hl : l ≤ m) (L : ℝ) :
    Wire z k (rank m ((i,j),l))
      (fun p => coordinates T m (axes W l) L p.2.1 i j)
      (fun p => coordinates T m (axes V l) L p.2.1 i j) := by
  have w := h.uwire (slot_mem.mpr ⟨⟨⟨hi,hit.le⟩,hj⟩,hl⟩)
  have hb : ¬(i=0 ∨ i=T) := by omega
  by_cases e : j = 0
  · subst j
    simp only [coordinates_start,nodes,if_neg hi.ne',if_pos hit.le]
    exact w.factor L
  simp only [coordinates,if_neg hb,if_neg e,if_neg hj.ne]
  exact w.factor (L*scale m j)

omit h in
theorem boundary_edge (U : Family E) (L : ℝ) (u : E) (hi : i=0 ∨ i=T) (j : ℕ) :
    deltaEdge T m U L u i j =
      (nodes T (axes U 0) L u (i+1) - nodes T (axes U 0) L u i)/m := by
  rw [deltaEdge,if_pos hi,coordinates,coordinates,if_pos hi,if_pos hi,Nat.cast_add,Nat.cast_one]
  ring

theorem edge_same (hT : 0 < T) (hm : 0 < m) (hi : i ≤ T) (hj : j < m) (L : ℝ) :
    Same z (fun p => (deltaEdge T m W L p.2.1 i j)^2)
      (fun p => (deltaEdge T m V L p.2.1 i j)^2) := by
  by_cases e : i=0
  · subst i
    have w := h.node hm (i:=1) (mem_Icc.mpr ⟨le_rfl,hT⟩) L
    have r := w.known (by simp [rank])
    simp only [boundary_edge (i:=0) _ _ _ (Or.inl rfl),zero_add,
      show ∀ (U : Family E) u, nodes T (axes U 0) L u 0 = 1 from fun _ _ => by simp [nodes]]
    have hs : Same z (fun p => nodes T (axes W 0) L p.2.1 1)
        (fun p => nodes T (axes V 0) L p.2.1 1) := by
      rw [← r]; exact Same.refl w.left
    exact ((hs.sub (Same.const _ _)).div _).sq
  by_cases f : i=T
  · subst i
    have w := h.node hm (i:=T) (mem_Icc.mpr ⟨hT,le_rfl⟩) L
    have r (U : Family E) (u : E) : (deltaEdge T m U L u T j)^2 =
        (-(m:ℝ)⁻¹ * nodes T (axes U 0) L u T)^2 := by
      rw [boundary_edge _ _ _ (Or.inr rfl)]
      have e' : nodes T (axes U 0) L u (T+1) = 0 := by simp [nodes]
      rw [e']; ring
    simp only [r]
    exact (w.factor _).sq
  have left := h.interior (i:=i) (by omega) (by omega) hj le_rfl L
  simp only [deltaEdge,if_neg (show ¬ (i=0 ∨ i=T) by omega)]
  by_cases g : j+1=m
  · have right := h.node hm (i:=i+1) (mem_Icc.mpr (by omega)) L
    have hc (U : Family E) (u : E) : coordinates T m (axes U 0) L u i (j+1) =
        nodes T (axes U 0) L u (i+1) := by
      rw [g,(coordinates_admissible hm T (axes U 0) L u).1 i hi,coordinates_start]
    simp only [hc]
    have eq : rank m ((i+1,0),0) = rank m ((i,j),m) + 1 := by
      simp only [rank, Nat.add_sub_cancel]
      have ea : (i-1)*m+j+1 = i*m := by
        rw [add_assoc,g,← Nat.succ_mul,show (i-1).succ=i by omega]
      rw [← ea]
      ring
    exact right.edge left (by omega) (by omega)
  · have right := h.interior (i:=i) (j:=j+1) (l:=0) (by omega) (by omega)
      (by omega) (by omega) L
    have eq : rank m ((i,j+1),0) = rank m ((i,j),m) + 1 := by simp only [rank]; ring
    exact right.edge left (by omega) (by omega)

theorem upper_same (hT : 0 < T) (hm : 0 < m) (L D : ℝ) :
    Same z (F T m W L D) (F T m V L D) := by
  have e : Same z (fun p => outerEnergy T m W L p.2.1)
      (fun p => outerEnergy T m V L p.2.1) := by
    unfold outerEnergy
    apply Same.div
    apply Same.add
    · apply Same.sum; intro i hi; exact (h.node hm hi L).sq
    · apply Same.sum; intro i hi
      apply Same.mul (Same.const _ _)
      apply Same.sum; intro j hj
      exact h.edge_same hT hm (Nat.le_of_lt_succ (mem_range.mp hi)) (mem_range.mp hj) L
  have a : Same z (fun p => squash D p.2.2) (fun p => squash D p.2.2) := by
    apply Same.refl
    have c := clip_smooth.differentiable (by simp)
    unfold squash; fun_prop
  apply Same.add _ a
  apply Same.sqrt ((Same.const _ _).add e)
  change 1 + outerEnergy T m W L z.2.1 ≠ 0
  unfold outerEnergy
  positivity

end Prefix
end HigherOrderBilevel.Initialized
