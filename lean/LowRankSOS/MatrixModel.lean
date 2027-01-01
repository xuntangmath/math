import LowRankSOS.Core
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Real symmetric 2 × 2 matrix polynomials

A factor is an unrestricted 2 × 3 polynomial matrix of degree at most two.
Each polynomial is stored in increasing powers of the variable. A symmetric
matrix polynomial is stored by its upper triangle, in the order 11, 12, 22.
-/

noncomputable section
namespace LowRankSOS.MatPoly

abbrev Poly₂ := Fin 3 → ℝ
abbrev Poly₄ := Fin 5 → ℝ
abbrev Row := Fin 3 → Poly₂
abbrev Factors := Row × Row
abbrev Sym := Poly₄ × Poly₄ × Poly₄

def eval₂ (a : Poly₂) (t : ℝ) := a 0 + a 1*t + a 2*t^2

def eval₄ (p : Poly₄) (t : ℝ) := p 0 + p 1*t + p 2*t^2 + p 3*t^3 + p 4*t^4

def conv (a b : Poly₂) : Poly₄ :=
  ![a 0*b 0, a 0*b 1 + a 1*b 0, a 0*b 2 + a 1*b 1 + a 2*b 0,
    a 1*b 2 + a 2*b 1, a 2*b 2]

def cross (a b : Row) : Poly₄ :=
  conv (a 0) (b 0) + conv (a 1) (b 1) + conv (a 2) (b 2)

def gram (u : Factors) : Sym := (cross u.1 u.1, cross u.1 u.2, cross u.2 u.2)

def matrixAt (p : Sym) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![eval₄ p.1 t, eval₄ p.2.1 t; eval₄ p.2.1 t, eval₄ p.2.2 t]

def factorAt (u : Factors) (t : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j => eval₂ (![u.1, u.2] i j) t

theorem eval_cross (a b : Row) (t : ℝ) :
    eval₄ (cross a b) t = ∑ i, eval₂ (a i) t * eval₂ (b i) t := by
  simp [eval₂, eval₄, cross, conv, Fin.sum_univ_three]
  ring

/-- The coefficient map realizes polynomial matrix multiplication at every real input. -/
theorem matrixAt_gram (u : Factors) (t : ℝ) :
    matrixAt (gram u) t = factorAt u t * (factorAt u t).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixAt, gram, factorAt, Matrix.mul_apply, eval_cross, mul_comm]

/-- Sum of squared Frobenius norms over the five coefficient matrices. -/
def loss (p : Sym) (u : Factors) : ℝ :=
  sqNorm ((gram u).1 - p.1) + 2 * sqNorm ((gram u).2.1 - p.2.1) +
    sqNorm ((gram u).2.2 - p.2.2)

def coeff (p : Sym) (k : Fin 5) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1 k, p.2.1 k; p.2.1 k, p.2.2 k]

theorem frobenius_loss (p : Sym) (u : Factors) :
    loss p u = ∑ k, ∑ i, ∑ j, (coeff (gram u) k i j - coeff p k i j)^2 := by
  simp only [loss, sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [Fin.sum_univ_two, coeff]
  ring

theorem smooth_cross : ContDiff ℝ 2 (fun u : Factors => cross u.1 u.2) := by
  have hc : ContDiff ℝ 2 (fun z : Poly₂ × Poly₂ => conv z.1 z.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [conv] <;> fun_prop
  have hi (i : Fin 3) : ContDiff ℝ 2 (fun z : Factors => conv (z.1 i) (z.2 i)) :=
    hc.comp (f := fun z : Factors => (z.1 i, z.2 i)) (by fun_prop)
  exact ((hi 0).add (hi 1)).add (hi 2)

theorem smooth_loss (p : Sym) : ContDiff ℝ 2 (loss p) := by
  have h (f : Factors → Factors) (q : Poly₄) (hf : ContDiff ℝ 2 f) :
      ContDiff ℝ 2 (fun u => sqNorm (cross (f u).1 (f u).2 - q)) :=
    smooth_sqNorm.comp ((smooth_cross.comp hf).sub (contDiff_const (c := q)))
  exact ((h (fun u => (u.1, u.1)) p.1 (by fun_prop)).add
    ((contDiff_const (c := (2 : ℝ))).mul (h id p.2.1 contDiff_id))).add
    (h (fun u => (u.2, u.2)) p.2.2 (by fun_prop))

@[simp] theorem cross_zero (a : Row) : cross a 0 = 0 := by
  funext k
  fin_cases k <;> simp [cross, conv]

theorem cross_comm (a b : Row) : cross a b = cross b a := by
  funext k
  fin_cases k <;> simp [cross, conv] <;> ring

theorem cross_add (a b c : Row) : cross (a + b) c = cross a c + cross b c := by
  funext k
  fin_cases k <;> simp [cross, conv] <;> ring

theorem cross_smul (s : ℝ) (a b : Row) : cross (s • a) b = s • cross a b := by
  funext k
  fin_cases k <;> simp [cross, conv] <;> ring

theorem cross_smul_right (s : ℝ) (a b : Row) : cross a (s • b) = s • cross a b := by
  rw [cross_comm, cross_smul, cross_comm]

/-- The top row of the candidate is (32, 320(1-t), 1600(1-t)²). -/
def base : Row := ![![32,0,0], ![320,-320,0], ![1600,-3200,1600]]

def point : Factors := (base, 0)

/-- The lower diagonal entry of the target. -/
def q : Poly₄ := ![74,112,112,112,74]

def target : Sym := (cross base base, 0, q)

/-- The two nonzero entries of the second row square to q. -/
def fit : Factors :=
  (![![1632,-3200,1600], 0, 0], ![0, ![7,8,7], ![5,0,-5]])

theorem exact_fit : gram fit = target := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext k <;> fin_cases k <;>
    simp [gram, fit, target, q, cross, conv, base] <;> norm_num

theorem target_eval (t : ℝ) :
    matrixAt target t = Matrix.diagonal
      ![(32 + 1600*(1-t)^2)^2, (7+8*t+7*t^2)^2 + (5-5*t^2)^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixAt, target, q, eval₄, cross, conv, base, Matrix.diagonal] <;> ring

theorem target_posDef (t : ℝ) : (matrixAt target t).PosDef := by
  rw [target_eval]
  apply Matrix.PosDef.diagonal
  intro i
  have hp : 0 < 7 + 8*t + 7*t^2 := by linarith [sq_nonneg (7*t + 4)]
  fin_cases i
  · change 0 < (32 + 1600*(1-t)^2)^2
    positivity
  · change 0 < (7+8*t+7*t^2)^2 + (5-5*t^2)^2
    positivity

theorem loss_fit : loss target fit = 0 := by
  simp [loss, exact_fit, sqNorm]

theorem loss_point : loss target point = 48584 := by
  simp [loss, gram, target, point, sqNorm, q, Fin.sum_univ_five]
  norm_num

end LowRankSOS.MatPoly
