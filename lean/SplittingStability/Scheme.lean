import SplittingStability.Convergence
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
A fixed causal template of the form (3.16). Only the two matrices in
question are variable. Γ = I, L has ones strictly below the diagonal,
K = (1/3,2/3,0) and H = (0,0,1)ᵀ. Setting the forward map to zero
and omitting that call gives the pure resolvent template.
-/
noncomputable section
open Filter Matrix
namespace SplittingStability

abbrev Input := Matrix (Fin 3) (Fin 2) ℝ
abbrev Update := Matrix (Fin 2) (Fin 3) ℝ

def M : Input := !![-2, -3/2; 3, 1/2; -1, 1]
def V : Update := !![-2/7, 3/7, -1/7; -6/7, 2/7, 4/7]

theorem not_proportional : ¬ ∃ θ : ℝ, V = θ • Mᵀ := by
  rintro ⟨θ,h⟩
  have ha := congrArg (fun a : Update => a 0 0) h
  have hb := congrArg (fun a : Update => a 1 0) h
  norm_num [M,V] at ha hb
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Evaluation (H : Type*) where
  x : H
  y : H
  t : H
  next : State H

def inputRow (m : Input) (i : Fin 3) (z : State H) :=
  m i 0 • z.1 + m i 1 • z.2

def updateRow (v : Update) (i : Fin 2) (x y t : H) :=
  v i 0 • x + v i 1 • y + v i 2 • t

/-- One call to each oracle, in order A, B, F, D. The only persistent
variables are the two components of z. -/
def evaluate (m : Input) (v : Update) (P : Problem H) (z : State H) : Evaluation H :=
  let x := P.A.J (inputRow m 0 z)
  let y := P.B.J (inputRow m 1 z + x)
  let u := P.F.C (mix x y)
  let t := P.D.J (inputRow m 2 z + x + y - u)
  ⟨x, y, t, (z.1 - updateRow v 0 x y t, z.2 - updateRow v 1 x y t)⟩

def T (m : Input) (v : Update) (P : Problem H) (z : State H) : State H :=
  (evaluate m v P z).next

/-- A solution is extracted from every fixed point, and every solution is encoded. -/
def Encoding (m : Input) (v : Update) (P : Problem H) : Prop :=
  ∀ q, P.Solves q ↔ ∃ z, T m v P z = z ∧ (evaluate m v P z).t = q

/-- Stability includes the solution map and each intermediate resolvent output. -/
def Converges (m : Input) (v : Update) (P : Problem H) (z : State H) : Prop :=
  ∃ w q, T m v P w = w ∧ (evaluate m v P w).t = q ∧ P.Solves q ∧
    WeakState (fun n => (T m v P)^[n] z) atTop w ∧
    Weak (fun n => (evaluate m v P ((T m v P)^[n] z)).x) atTop q ∧
    Weak (fun n => (evaluate m v P ((T m v P)^[n] z)).y) atTop q ∧
    Weak (fun n => (evaluate m v P ((T m v P)^[n] z)).t) atTop q

theorem evaluation_eq (P : Problem H) (z : State H) :
    evaluate M V P (encode z) = ⟨P.x z, P.y z, P.t z, encode (P.step z)⟩ := by
  have h₁ : inputRow M 0 (encode z) = w₁ z := by
    norm_num [inputRow,M,encode,w₁]; module
  have h₂ : inputRow M 1 (encode z) = w₂ z := by
    norm_num [inputRow,M,encode,w₂]; module
  have h₃ : inputRow M 2 (encode z) = w₃ z := by
    change (-1 : ℝ) • (z.1 + z.2) + (1 : ℝ) • ((2 : ℝ) • (z.1 - z.2)) = z.1 - (3 : ℝ) • z.2
    module
  unfold evaluate
  rw [h₁,h₂,h₃]
  change Evaluation.mk (P.x z) (P.y z) (P.t z)
    ((encode z).1 - updateRow V 0 (P.x z) (P.y z) (P.t z),
     (encode z).2 - updateRow V 1 (P.x z) (P.y z) (P.t z)) = _
  congr 1
  have v₀ (a b c : H) : updateRow V 0 a b c =
      (-2/7 : ℝ) • a + (3/7 : ℝ) • b + (-1/7 : ℝ) • c := rfl
  have v₁ (a b c : H) : updateRow V 1 a b c =
      (-6/7 : ℝ) • a + (2/7 : ℝ) • b + (4/7 : ℝ) • c := rfl
  rw [v₀,v₁]
  apply Prod.ext <;> simp only [encode,Problem.step,Problem.d,Problem.g] <;> module

theorem T_encode (P : Problem H) (z : State H) : T M V P (encode z) = encode (P.step z) := by
  rw [T, evaluation_eq]

theorem iterate_encode (P : Problem H) (z : State H) (n : ℕ) :
    (T M V P)^[n] (encode z) = encode (P.run z n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, T_encode, Problem.run_succ]

theorem encoding (P : Problem H) : Encoding M V P := by
  intro q
  constructor
  · intro h
    obtain ⟨z,hz,ht⟩ := P.fixed_of_solution h
    refine ⟨encode z, by rw [T_encode,hz], ?_⟩
    rw [evaluation_eq]
    exact ht
  · rintro ⟨z,hz,ht⟩
    have he : P.step (decode z) = decode z := by
      have h := congrArg decode (T_encode P (decode z))
      simpa only [encode_decode, decode_encode,hz] using h.symm
    have ht' : P.t (decode z) = q := by
      rw [← encode_decode z, evaluation_eq] at ht
      exact ht
    exact ht' ▸ P.solution_of_fixed he

theorem convergence [CompleteSpace H] (P : Problem H) (sol : ∃ q, P.Solves q) (z : State H) :
    Converges M V P z := by
  suffices aux : ∀ s, Converges M V P (encode s) by simpa only [encode_decode] using aux (decode z)
  intro s
  obtain ⟨v,hv,hsol,hw,hx,hy,ht⟩ := P.convergence s sol
  refine ⟨encode v,P.t v,by rw [T_encode,hv],by rw [evaluation_eq],hsol,?_⟩
  simp only [iterate_encode, evaluation_eq]
  exact ⟨⟨hw.1.add hw.2, (hw.1.sub hw.2).smul 2⟩,hx,hy,ht⟩

end SplittingStability
