import HigherOrderBilevel.Primitives

/-! Locality rules for primitive values and first differentials. -/
noncomputable section
open Finset Real
namespace HigherOrderBilevel.Initialized

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
structure Same (z : X) (f g : X → ℝ) : Prop where
  val : f z = g z
  left : DifferentiableAt ℝ f z
  right : DifferentiableAt ℝ g z
  df : fderiv ℝ f z = fderiv ℝ g z

variable {z : X} {f g a b : X → ℝ}
namespace Same
theorem refl (h : DifferentiableAt ℝ f z) : Same z f f := ⟨rfl,h,h,rfl⟩
theorem const (z : X) (c : ℝ) : Same z (fun _ => c) (fun _ => c) :=
  refl (differentiableAt_const _)

theorem of_deriv (e : f z = g z) {u v : X →L[ℝ] ℝ}
    (h : HasFDerivAt f u z) (k : HasFDerivAt g v z) (d : u=v) : Same z f g :=
  ⟨e,h.differentiableAt,k.differentiableAt,by rw [h.fderiv,k.fderiv,d]⟩

theorem add (h : Same z f g) (k : Same z a b) :
    Same z (fun x => f x + a x) (fun x => g x + b x) :=
  of_deriv (congrArg₂ (· + ·) h.val k.val) (h.left.hasFDerivAt.add k.left.hasFDerivAt)
    (h.right.hasFDerivAt.add k.right.hasFDerivAt) (by rw [h.df,k.df])

theorem sub (h : Same z f g) (k : Same z a b) :
    Same z (fun x => f x - a x) (fun x => g x - b x) :=
  of_deriv (congrArg₂ (· - ·) h.val k.val) (h.left.hasFDerivAt.sub k.left.hasFDerivAt)
    (h.right.hasFDerivAt.sub k.right.hasFDerivAt) (by rw [h.df,k.df])

theorem mul (h : Same z f g) (k : Same z a b) :
    Same z (fun x => f x * a x) (fun x => g x * b x) :=
  of_deriv (congrArg₂ (· * ·) h.val k.val) (h.left.hasFDerivAt.mul k.left.hasFDerivAt)
    (h.right.hasFDerivAt.mul k.right.hasFDerivAt) (by rw [h.df,k.df,h.val,k.val])

theorem div (h : Same z f g) (c : ℝ) :
    Same z (fun x => f x / c) (fun x => g x / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (const z _)

theorem sq (h : Same z f g) : Same z (fun x => f x ^ 2) (fun x => g x ^ 2) := by
  simp only [pow_two]; exact h.mul h

theorem sq_zero (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (e : f z = 0) (d : g z = 0) : Same z (fun x => f x ^ 2) (fun x => g x ^ 2) :=
  of_deriv (by simp [e,d]) (hf.hasFDerivAt.pow 2) (hg.hasFDerivAt.pow 2) (by simp [e,d])

theorem sqrt (h : Same z f g) (hx : f z ≠ 0) :
    Same z (fun x => √(f x)) (fun x => √(g x)) :=
  of_deriv (congrArg _ h.val) (h.left.hasFDerivAt.sqrt hx)
    (h.right.hasFDerivAt.sqrt (by rwa [← h.val])) (by rw [h.df,h.val])

theorem cap_eq (h : Same z f g) : Same z (fun x => cap (f x)) (fun x => cap (g x)) :=
  of_deriv (congrArg _ h.val) ((cap_deriv _).comp_hasFDerivAt z h.left.hasFDerivAt)
    ((cap_deriv _).comp_hasFDerivAt z h.right.hasFDerivAt) (by rw [h.df,h.val])

theorem sum {ι : Type} {s : Finset ι} {F G : ι → X → ℝ} (h : ∀ i ∈ s, Same z (F i) (G i)) :
    Same z (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, G i x) :=
  of_deriv (sum_congr rfl (fun i hi => (h i hi).val))
    (HasFDerivAt.fun_sum (A:=F) (A':=fun i => fderiv ℝ (F i) z)
      fun i hi => (h i hi).left.hasFDerivAt)
    (HasFDerivAt.fun_sum (A:=G) (A':=fun i => fderiv ℝ (G i) z)
      fun i hi => (h i hi).right.hasFDerivAt)
    (sum_congr rfl (fun i hi => (h i hi).df))
end Same

/-- A coordinate with index r is fixed if r ≤ k, and vanishes at
the query if r ≥ k. The overlap at k is essential. -/
structure Wire (z : X) (k r : ℕ) (f g : X → ℝ) : Prop where
  left : DifferentiableAt ℝ f z
  right : DifferentiableAt ℝ g z
  known : r ≤ k → f = g
  hidden : k ≤ r → f z = 0 ∧ g z = 0

namespace Wire
variable {k r s : ℕ}
theorem factor (h : Wire z k r f g) (c : ℝ) :
    Wire z k r (fun x => c*f x) (fun x => c*g x) := by
  refine ⟨h.left.const_mul _,h.right.const_mul _,fun e => by rw [h.known e],?_⟩
  intro e
  simp [(h.hidden e).1,(h.hidden e).2]

theorem sq (h : Wire z k r f g) :
    Same z (fun x => f x ^ 2) (fun x => g x ^ 2) := by
  rcases le_total r k with l|l
  · rw [← h.known l]; exact Same.refl (h.left.pow _)
  exact Same.sq_zero h.left h.right (h.hidden l).1 (h.hidden l).2

theorem edge (h : Wire z k r f g) (l : Wire z k s a b) (hr : r ≤ s+1) (hs : s ≤ r+1) :
    Same z (fun x => (f x-a x)^2) (fun x => (g x-b x)^2) := by
  by_cases e : r ≤ k ∧ s ≤ k
  · rw [← h.known e.1,← l.known e.2]
    exact Same.refl ((h.left.sub l.left).pow _)
  obtain ⟨v,w⟩ := h.hidden (by omega)
  obtain ⟨u,t⟩ := l.hidden (by omega)
  exact Same.sq_zero (h.left.sub l.left) (h.right.sub l.right) (by simp [u,v]) (by simp [t,w])

theorem nonlinear (h : Wire z k r f g) {m : ℝ} (hm : 2 ≤ m) :
    Same z (fun x => potential m (f x)) (fun x => potential m (g x)) := by
  have mp : 0 < m := by linarith
  have A := (potential_deriv mp _).comp_hasFDerivAt z h.left.hasFDerivAt
  have B := (potential_deriv mp _).comp_hasFDerivAt z h.right.hasFDerivAt
  rcases le_total r k with e|e
  · rw [← h.known e]
    exact Same.refl A.differentiableAt
  obtain ⟨u,v⟩ := h.hidden e
  exact Same.of_deriv (by simp [u,v]) A B (by simp [u,v,(potential_zero hm).2])

end Wire
end HigherOrderBilevel.Initialized
