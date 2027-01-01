import LowRankSOS.RankModel

/-! # Positive definite output metric for the rank family

All measurements below are linear. The squared norm is the weighted sum of
their squares. The last two measurements separate the missing entry q from
the remaining directions. Injectivity is proved on the whole output space.
-/

noncomputable section
open Polynomial Finset
namespace LowRankSOS.Family

variable {n : ℕ}

abbrev Grid (n : ℕ) := Fin (2*(n+2)+1) → ℝ

def sample (n : ℕ) : ℝ[X] →ₗ[ℝ] Grid n where
  toFun p i := p.eval (node i)
  map_add' p r := by ext i; simp
  map_smul' a p := by ext i; simp [eval_smul]

def energy (n : ℕ) (p : ℝ[X]) := sqNorm (sample n p)

theorem energy_nonneg (n : ℕ) (p : ℝ[X]) : 0 ≤ energy n p := sqNorm_nonneg _

@[simp] theorem energy_zero (n : ℕ) : energy n 0 = 0 := by simp [energy, sqNorm]

theorem energy_smul (n : ℕ) (p : ℝ[X]) (s : ℝ) :
    energy n (s • p) = s^2 * energy n p := by
  simp [energy, sqNorm, mul_pow, mul_sum]

theorem energy_definite (p : ℝ[X]) (hd : p.degree ≤ ↑(2*(n+2) : ℕ)) (h : energy n p = 0) :
    p = 0 := by
  have hs : sample n p = 0 := (sqNorm_eq_zero_iff _).mp h
  apply eq_zero_of_degree_lt_of_eval_index_eq_zero (univ : Finset (Fin (2*(n+2)+1))) node_inj
  · rw [card_univ, Fintype.card_fin]
    exact hd.trans_lt (by exact_mod_cast Nat.lt_succ_self (2*(n+2)))
  · exact fun i _ => congrFun hs i

/-- For nonzero s this is positive on q and nonpositive on squares vanishing at 0. -/
def test (n : ℕ) (s : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := s^2 * p.eval 0 - ∑ i ∈ (univ : Finset (Idx n)).erase 0, p.eval (node i)
  map_add' p r := by simp [sum_add_distrib]; ring
  map_smul' a p := by simp [eval_smul, ← mul_sum]; ring

/-- Project away the line through q. -/
def remainder (n : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := p - p.eval 0 • q n
  map_add' p r := by simp [add_smul]; abel
  map_smul' a p := by simp [eval_smul, smul_sub, smul_smul]

@[simp] theorem test_q (n : ℕ) (s : ℝ) : test n s (q n) = s^2 := by
  have h : ∑ i ∈ (univ : Finset (Idx n)).erase 0, (q n).eval (node i) = 0 :=
    sum_eq_zero fun i hi => q_other i (mem_erase.mp hi).1
  change s^2 * (q n).eval 0 - _ = _
  rw [q_zero, h, mul_one, sub_zero]

@[simp] theorem remainder_q (n : ℕ) : remainder n (q n) = 0 := by
  change q n - (q n).eval 0 • q n = 0
  rw [q_zero, one_smul, sub_self]

/-- Squared norm on the three independent entries, using the linear maps above. -/
def metricSq (n : ℕ) (s : ℝ) (p : Sym) : ℝ :=
  energy n p.1 + 2 * s^2 * energy n p.2.1 + (test n s p.2.2)^2 + energy n (remainder n p.2.2)

theorem metric_nonneg (n : ℕ) (s : ℝ) (p : Sym) : 0 ≤ metricSq n s p :=
  add_nonneg (add_nonneg (add_nonneg (energy_nonneg _ _)
    (mul_nonneg (by positivity) (energy_nonneg _ _))) (sq_nonneg _)) (energy_nonneg _ _)

def InRange (n : ℕ) (p : Sym) : Prop :=
  p.1.degree ≤ ↑(2*(n+2) : ℕ) ∧ p.2.1.degree ≤ ↑(2*(n+2) : ℕ) ∧
  p.2.2.degree ≤ ↑(2*(n+2) : ℕ)

theorem gram_in_range (u : Factors n) : InRange n (gram u) :=
  ⟨degree_cross _ _, degree_cross _ _, degree_cross _ _⟩

theorem residual_in_range (u v : Factors n) : InRange n (gram u - gram v) := by
  constructor
  · exact (degree_sub_le _ _).trans (max_le (degree_cross _ _) (degree_cross _ _))
  constructor <;> exact (degree_sub_le _ _).trans (max_le (degree_cross _ _) (degree_cross _ _))

theorem metric_definite {s : ℝ} (hs : 0 < s) {p : Sym} (hd : InRange n p) :
    metricSq n s p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp [metricSq]⟩
  have hc : (remainder n p.2.2).degree ≤ ↑(2*(n+2) : ℕ) := by
    exact (degree_sub_le _ _).trans (max_le hd.2.2 ((degree_smul_le _ _).trans (degree_q n)))
  have ha := energy_nonneg n p.1
  have hb := energy_nonneg n p.2.1
  have hbb := mul_nonneg (show 0 ≤ 2*s^2 by positivity) hb
  have hh := sq_nonneg (test n s p.2.2)
  have hr := energy_nonneg n (remainder n p.2.2)
  unfold metricSq at h
  have h₁ := energy_definite _ hd.1 (by linarith)
  have h₂ := energy_definite _ hd.2.1 ((mul_eq_zero.mp
    (show 2*s^2 * energy n p.2.1 = 0 by linarith)).resolve_left (by positivity))
  have h₃ : test n s p.2.2 = 0 := by nlinarith
  have h₄ := energy_definite _ hc (by linarith)
  have he : p.2.2 = p.2.2.eval 0 • q n := sub_eq_zero.mp h₄
  have he0 : p.2.2.eval 0 = 0 := by
    rw [he, map_smul, test_q, smul_eq_mul] at h₃
    exact (mul_eq_zero.mp h₃).resolve_right (by positivity)
  rw [he0, zero_smul] at he
  exact Prod.ext h₁ (Prod.ext h₂ he)

def loss (s : ℝ) (p : Sym) (u : Factors n) := metricSq n s (gram u - p)

end LowRankSOS.Family
