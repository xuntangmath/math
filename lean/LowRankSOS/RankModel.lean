import LowRankSOS.Core
import Mathlib.LinearAlgebra.Lagrange

/-! # Polynomial matrix factors of arbitrary width

For r = n + 3, parameterize each degree ≤ r-1 polynomial by its values at
0, ..., r-1. Lagrange interpolation covers the entire coefficient space.
We work with actual polynomials for the products and the target.
-/

noncomputable section
open Polynomial Finset
namespace LowRankSOS.Family

abbrev Idx (n : ℕ) := Fin (n + 3)
abbrev Values (n : ℕ) := Idx n → ℝ
abbrev Row (n : ℕ) := Idx n → Values n
abbrev Factors (n : ℕ) := Row n × Row n
/-- The three polynomial entries 11, 12, 22 of a symmetric matrix. -/
abbrev Sym := ℝ[X] × ℝ[X] × ℝ[X]

variable {n : ℕ}

def node {r : ℕ} (i : Fin r) : ℝ := i.val

theorem node_inj {r : ℕ} : Set.InjOn (@node r) (↑(univ : Finset (Fin r))) := by
  intro i _ j _ h
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val from h)

def poly (n : ℕ) : Values n →ₗ[ℝ] ℝ[X] := Lagrange.interpolate univ node

@[simp] theorem at_node (v : Values n) (i : Idx n) : (poly n v).eval (node i) = v i :=
  Lagrange.eval_interpolate_at_node v node_inj (mem_univ _)

theorem degree_poly (v : Values n) : (poly n v).degree ≤ ↑(n+2 : ℕ) := by
  simpa [poly] using Lagrange.degree_interpolate_le v node_inj

/-- No restriction on perturbations below the specified degree bound. -/
theorem every_poly (p : ℝ[X]) (hp : p.degree ≤ ↑(n+2 : ℕ)) :
    poly n (fun i => p.eval (node i)) = p := by
  symm
  apply Lagrange.eq_interpolate node_inj
  rw [card_univ, Fintype.card_fin]
  exact hp.trans_lt (by exact_mod_cast Nat.lt_succ_self (n+2))

def cross (a b : Row n) : ℝ[X] := ∑ i, poly n (a i) * poly n (b i)

def gram (u : Factors n) : Sym := (cross u.1 u.1, cross u.1 u.2, cross u.2 u.2)

theorem eval_cross (a b : Row n) (t : ℝ) :
    (cross a b).eval t = ∑ i, (poly n (a i)).eval t * (poly n (b i)).eval t := by
  simp [cross, eval_finset_sum]

theorem degree_cross (a b : Row n) : (cross a b).degree ≤ ↑(2*(n+2) : ℕ) := by
  apply (degree_sum_le _ _).trans
  rw [Finset.sup_le_iff, two_mul, Nat.cast_add]
  exact fun i _ => degree_mul_le_of_le (degree_poly _) (degree_poly _)

@[simp] theorem cross_zero (a : Row n) : cross a 0 = 0 := by simp [cross]

theorem eval_gram (u : Factors n) (t x y : ℝ) :
    (gram u).1.eval t*x^2 + 2*(gram u).2.1.eval t*x*y + (gram u).2.2.eval t*y^2 =
    ∑ i, ((poly n (u.1 i)).eval t*x + (poly n (u.2 i)).eval t*y)^2 := by
  simp only [gram, eval_cross, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- The tail consists of the cardinal polynomials for nodes 3, ..., n+2. -/
def tail (n : ℕ) (j : Fin n) : Values n := Pi.single j.succ.succ.succ 1

/-- First three columns 2, t, 2t², followed by the cardinal polynomials. -/
def base (n : ℕ) : Row n :=
  Matrix.vecCons (fun _ => 2) (Matrix.vecCons node
    (Matrix.vecCons (fun i => 2 * node i ^ 2) (tail n)))

def delta (n : ℕ) : Values n := Pi.single 0 1

def q (n : ℕ) : ℝ[X] := poly n (delta n) ^ 2

def point (n : ℕ) : Factors n := (base n, 0)

def target (n : ℕ) : Sym := (cross (base n) (base n), 0, q n)

/-- Compress the top triple using (2-2t²)² + (3t)² = 4 + t² + 4t⁴. -/
def fit (n : ℕ) : Factors n :=
  (Matrix.vecCons (fun i => 2 - 2 * node i ^ 2)
    (Matrix.vecCons (fun i => 3 * node i) (Matrix.vecCons 0 (tail n))),
   Matrix.vecCons 0 (Matrix.vecCons 0 (Matrix.vecCons (delta n) 0)))

@[simp] theorem q_zero : (q n).eval 0 = 1 := by
  have h : (poly n (delta n)).eval 0 = 1 := by
    simpa [delta, node] using at_node (delta n) 0
  rw [q, eval_pow, h, one_pow]

@[simp] theorem q_other (i : Idx n) (hi : i ≠ 0) : (q n).eval (node i) = 0 := by
  rw [q, eval_pow, at_node]
  simp [delta, hi]

theorem degree_q (n : ℕ) : (q n).degree ≤ ↑(2*(n+2) : ℕ) := by
  rw [q, sq, two_mul, Nat.cast_add]
  exact degree_mul_le_of_le (degree_poly _) (degree_poly _)

theorem exact_fit (n : ℕ) : gram (fit n) = target n := by
  have hX : poly n node = X := by
    simpa using (every_poly (n := n) X (by rw [degree_X]; exact_mod_cast (show 1 ≤ n + 2 by omega)))
  have hC : poly n (fun _ => 2) = C 2 := by
    simpa using (every_poly (n := n) (C 2) (degree_C_le.trans (by exact_mod_cast Nat.zero_le (n+2))))
  have h₂ : poly n (fun i => 2 * node i ^ 2) = C 2 * X^2 := by
    have h : (C (2 : ℝ) * X ^ 2).degree ≤ ↑(n+2 : ℕ) := by
      refine (degree_mul_le _ _).trans ?_
      rw [degree_C (by norm_num), zero_add, degree_X_pow]
      exact_mod_cast Nat.le_add_left 2 n
    simpa using every_poly (n := n) _ h
  have h₁ : poly n (fun i => 2 - 2 * node i ^ 2) = C 2 - C 2 * X^2 := by
    rw [← h₂, ← hC, ← map_sub]
    rfl
  have h₃ : poly n (fun i => 3 * node i) = C 3 * X := by
    rw [← hX, ← smul_eq_C_mul, ← map_smul]
    rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [gram, target, fit, base, cross, Fin.sum_univ_succ, hX, hC, h₂, h₁, h₃, q, map_ofNat] <;> ring

/-- Independence of all r columns despite the zero second row. -/
theorem base_independent (c : Values n)
    (h : ∀ j, (∑ i, base n i j * c i) = 0) : c = 0 := by
  let z : Idx n := 0
  let o : Idx n := (0 : Fin (n+2)).succ
  let t : Idx n := (0 : Fin (n+1)).succ.succ
  have he (j : Idx n) :
      2 * c z + (node j * c o + (2 * node j ^ 2 * c t +
        ∑ i : Fin n, tail n i j * c i.succ.succ.succ)) = 0 := by
    simpa only [base, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] using h j
  have hz := he z
  have ho := he o
  have ht := he t
  have hz' (i : Fin n) : tail n i z = 0 :=
    Pi.single_eq_of_ne (show z ≠ i.succ.succ.succ from (Fin.succ_ne_zero _).symm) _
  have ho' (i : Fin n) : tail n i o = 0 :=
    Pi.single_eq_of_ne (show o ≠ i.succ.succ.succ by
      intro e
      exact Fin.succ_ne_zero _ (Fin.succ_injective _ e.symm)) _
  have ht' (i : Fin n) : tail n i t = 0 :=
    Pi.single_eq_of_ne (show t ≠ i.succ.succ.succ by
      intro e
      exact Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ e.symm))) _
  have htval : node t = 2 := by
    change ((2 : ℕ) : ℝ) = 2
    norm_num
  simp only [hz', ho', ht', show node z = 0 by simp [node, z],
    show node o = 1 by simp [node, o], htval, zero_mul, sum_const_zero] at hz ho ht
  have hc₀ : c z = 0 := by linarith only [hz]
  have hc₁ : c o = 0 := by linarith only [hz, ho, ht]
  have hc₂ : c t = 0 := by linarith only [hz, ho, ht]
  funext j
  refine Fin.cases hc₀ (fun j => Fin.cases hc₁ (fun j => Fin.cases hc₂ (fun k => ?_) j) j) j
  have hk := he k.succ.succ.succ
  simpa [hc₀, hc₁, hc₂, tail, Pi.single_apply, ite_mul] using hk

end LowRankSOS.Family
