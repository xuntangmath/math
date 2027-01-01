import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
The example uses three unit-step resolvents and one forward map satisfying (1.5)
with β = 1. The internal variables (r,h) simplify the energy calculation.
A public state (p,q) = (r+h, 2(r-h)) is used for the matrix statement.
-/
noncomputable section
open RealInnerProductSpace
namespace SplittingStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Minty's parametrization. The graph consists of (J w, w - J w). -/
structure Resolvent (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  J : H → H
  mono : ∀ w v, 0 ≤ ⟪J w - J v, (w - J w) - (v - J v)⟫

structure Forward (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  C : H → H
  coco : ∀ w v, ‖C w - C v‖ ^ 2 ≤ ⟪w - v, C w - C v⟫

structure Problem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : Resolvent H
  B : Resolvent H
  D : Resolvent H
  F : Forward H

abbrev State (H : Type*) := H × H

def encode (z : State H) : State H := (z.1 + z.2, (2 : ℝ) • (z.1 - z.2))

def decode (z : State H) : State H :=
  ((1/2 : ℝ) • z.1 + (1/4 : ℝ) • z.2, (1/2 : ℝ) • z.1 - (1/4 : ℝ) • z.2)

@[simp] theorem decode_encode (z : State H) : decode (encode z) = z := by
  ext <;> simp only [decode, encode] <;> module

@[simp] theorem encode_decode (z : State H) : encode (decode z) = z := by
  ext <;> simp only [decode, encode] <;> module

def w₁ (z : State H) : H := (-5 : ℝ) • z.1 + z.2
def w₂ (z : State H) : H := (4 : ℝ) • z.1 + (2 : ℝ) • z.2
def w₃ (z : State H) : H := z.1 - (3 : ℝ) • z.2

def mix (x y : H) : H := (1/3 : ℝ) • (x + (2 : ℝ) • y)

namespace Problem
variable (P : Problem H)

/-- The solution predicate uses a separate graph element for each summand. -/
def Solves (t : H) : Prop :=
  ∃ a b c : H, P.A.J (t + a) = t ∧ P.B.J (t + b) = t ∧ P.D.J (t + c) = t ∧
    a + b + c + P.F.C t = 0

def x (z : State H) := P.A.J (w₁ z)
def y (z : State H) := P.B.J (w₂ z + P.x z)
def k (z : State H) := mix (P.x z) (P.y z)
def u (z : State H) := P.F.C (P.k z)
def t (z : State H) := P.D.J (w₃ z + P.x z + P.y z - P.u z)

def a (z : State H) := w₁ z - P.x z
def b (z : State H) := w₂ z + P.x z - P.y z
def c (z : State H) := w₃ z + P.x z + P.y z - P.u z - P.t z

def d (z : State H) :=
  (1/14 : ℝ) • ((-5 : ℝ) • P.x z + (4 : ℝ) • P.y z + P.t z)
def g (z : State H) :=
  (1/14 : ℝ) • (P.x z + (2 : ℝ) • P.y z - (3 : ℝ) • P.t z)
def step (z : State H) : State H := (z.1 - P.d z, z.2 - P.g z)
def run (z : State H) (n : ℕ) := P.step^[n] z
theorem run_succ (z : State H) (n : ℕ) : P.run z (n+1) = P.step (P.run z n) :=
  Function.iterate_succ_apply' _ _ _

theorem x_eq (z : State H) :
    P.x z = P.t z - (2 : ℝ) • P.d z + (4 : ℝ) • P.g z := by
  unfold d g
  module

theorem y_eq (z : State H) :
    P.y z = P.t z + P.d z + (5 : ℝ) • P.g z := by
  unfold d g
  module

theorem k_eq (z : State H) : P.k z = P.t z + (14/3 : ℝ) • P.g z := by
  unfold k mix g
  module

theorem fixed_iff (z : State H) : P.step z = z ↔ P.d z = 0 ∧ P.g z = 0 := by
  rw [Prod.ext_iff]
  simp [step]

theorem consensus {z : State H} (hz : P.step z = z) :
    P.x z = P.t z ∧ P.y z = P.t z ∧ P.k z = P.t z := by
  obtain ⟨hd,hg⟩ := (P.fixed_iff z).mp hz
  exact ⟨by simpa [hd,hg] using P.x_eq z, by simpa [hd,hg] using P.y_eq z,
    by simpa [hg] using P.k_eq z⟩

theorem solution_of_fixed {z : State H} (hz : P.step z = z) : P.Solves (P.t z) := by
  obtain ⟨hx,hy,hk⟩ := P.consensus hz
  refine ⟨P.a z, P.b z, P.c z, ?_, ?_, ?_, ?_⟩
  · rw [a, hx, add_sub_cancel]
    exact hx
  · rw [b, hy, add_sub_cancel]
    exact hy
  · rw [c, add_sub_cancel]
    rfl
  · rw [a, b, c, u, hk, hx, hy, w₁, w₂, w₃]
    module

theorem fixed_of_consensus {z : State H} {v : H}
    (hx : P.x z = v) (hy : P.y z = v) (ht : P.t z = v) : P.step z = z := by
  rw [fixed_iff, d, g, hx, hy, ht]
  constructor <;> module

theorem fixed_of_solution {v : H} (hv : P.Solves v) :
    ∃ z, P.step z = z ∧ P.t z = v := by
  obtain ⟨a,b,c,ha,hb,hc,hs⟩ := hv
  let z : State H := ((1/14 : ℝ) • (b - (2 : ℝ) • (v+a)),
    (1/14 : ℝ) • ((4 : ℝ) • (v+a) + (5 : ℝ) • b))
  have hw₁ : w₁ z = v+a := by simp only [z, w₁]; module
  have hw₂ : w₂ z = b := by simp only [z, w₂]; module
  have hw₃ : w₃ z = -(v+a) - b := by simp only [z, w₃]; module
  have hx : P.x z = v := by rw [x, hw₁, ha]
  have hy : P.y z = v := by rw [y, hw₂, hx, add_comm, hb]
  have hk : P.k z = v := by rw [k, mix, hx, hy]; module
  have ht : P.t z = v := by
    rw [t, hw₃, hx, hy, u, hk, show -(v+a) - b + v + v - P.F.C v = v + c by
      calc
        _ = v + c - (a+b+c+P.F.C v) := by abel
        _ = _ := by rw [hs, sub_zero], hc]
  exact ⟨z, P.fixed_of_consensus hx hy ht, ht⟩
end Problem
end SplittingStability
