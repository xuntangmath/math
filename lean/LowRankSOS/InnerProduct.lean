import LowRankSOS.RankFamily
import Mathlib.Analysis.InnerProductSpace.Defs

/-! # An actual positive definite inner product on the output space -/

noncomputable section
open Polynomial
namespace LowRankSOS.Family

variable {n : ℕ}

/-- All symmetric polynomial matrices of degree at most 2(n+2). -/
def output (n : ℕ) : Submodule ℝ Sym where
  carrier := {p | InRange n p}
  zero_mem' := by simp [InRange]
  add_mem' := by
    intro p r hp hr
    change InRange n p at hp
    change InRange n r at hr
    exact ⟨(degree_add_le _ _).trans (max_le hp.1 hr.1),
      (degree_add_le _ _).trans (max_le hp.2.1 hr.2.1),
      (degree_add_le _ _).trans (max_le hp.2.2 hr.2.2)⟩
  smul_mem' := by
    intro t p hp
    change InRange n p at hp
    exact ⟨(degree_smul_le _ _).trans hp.1, (degree_smul_le _ _).trans hp.2.1,
      (degree_smul_le _ _).trans hp.2.2⟩

private def form (n : ℕ) (s : ℝ) (p r : Sym) : ℝ :=
  pairing (sample n p.1) (sample n r.1) +
  2*s^2 * pairing (sample n p.2.1) (sample n r.2.1) +
  test n s p.2.2 * test n s r.2.2 +
  pairing (sample n (remainder n p.2.2)) (sample n (remainder n r.2.2))

private theorem form_self (n : ℕ) (s : ℝ) (p : Sym) : form n s p p = metricSq n s p := by
  simp [form, metricSq, energy, sqNorm, pairing, sq]

private theorem pair_symm {m : ℕ} (x y : Fin m → ℝ) : pairing x y = pairing y x := by
  simp [pairing, mul_comm]

private theorem pair_add {m : ℕ} (x y z : Fin m → ℝ) :
    pairing (x+y) z = pairing x z + pairing y z := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

private theorem pair_smul {m : ℕ} (x y : Fin m → ℝ) (t : ℝ) :
    pairing (t • x) y = t * pairing x y := by
  simp [pairing, Finset.mul_sum, mul_assoc]

/-- The rank-dependent metric satisfies all real inner product axioms. -/
def outputInner (n : ℕ) {s : ℝ} (hs : 0 < s) : InnerProductSpace.Core ℝ (output n) where
  inner x y := form n s x.val y.val
  conj_inner_symm x y := by
    simp only [form, starRingEnd_apply, star_trivial]
    rw [pair_symm, pair_symm (sample n y.val.2.1),
      pair_symm (sample n (remainder n y.val.2.2)), mul_comm (test n s y.val.2.2)]
  re_inner_nonneg x := by
    rw [form_self]
    exact metric_nonneg n s _
  add_left x y z := by
    change form n s (x.val + y.val) z.val = _
    simp only [form, Prod.fst_add, Prod.snd_add, map_add, pair_add]
    ring
  smul_left x y t := by
    change form n s (t • x.val) y.val = _
    simp only [form, Prod.smul_fst, Prod.smul_snd, map_smul, pair_smul, smul_eq_mul,
      starRingEnd_apply, star_trivial]
    ring
  definite x h := by
    rw [form_self] at h
    exact Subtype.ext ((metric_definite hs (n := n) (p := x.val) x.property).mp h)

def residual (u v : Factors n) : output n := ⟨gram u - gram v, residual_in_range u v⟩

theorem loss_eq_inner {s : ℝ} (hs : 0 < s) (u v : Factors n) :
    loss s (gram v) u = (outputInner n hs).inner (residual u v) (residual u v) :=
  (form_self n s (gram u - gram v)).symm

end LowRankSOS.Family
