import ExpertCoverage.Model

/-!
# Conditions on the Bernstein penalty

Only the variance term's lower bound and the radius at variance zero
matter for the comparison. Two explicit formulas satisfy both bounds.
-/
noncomputable section
namespace ExpertCoverage

/-- The arguments of `radius` are the log parameter, row count,
empirical variance of the successor value, and total sample size. -/
structure Penalty where
  radius : ℝ → ℝ → ℝ → ℕ → ℝ
  nonneg : ∀ L n v N, 0 ≤ radius L n v N
  unseen : ∀ L v N, 2 ≤ radius L 0 v N
  deterministic : ∀ {L n : ℝ} (N : ℕ), 0 < L → 0 < n →
    radius L n 0 N ≤ 4 * L / n + 5 / N
  stochastic : ∀ {L n : ℝ} (v : ℝ) (N : ℕ), 0 < L → 0 < n →
    min (Real.sqrt (L / n * v)) 2 ≤ radius L n v N

/-- Li et al. (arXiv:2204.05275v4), eq. (28), discount 1/2.
The zero-count convention is the cap, corresponding to infinite uncertainty. -/
def li : Penalty where
  radius L n v N :=
    (if n = 0 then 2 else min (max (Real.sqrt (L / n * v)) (4 * L / n)) 2) + 5 / N
  nonneg := by
    intro L n v N
    apply add_nonneg _ (by positivity)
    split
    · norm_num
    · exact le_min (le_max_of_le_left (Real.sqrt_nonneg _)) (by norm_num)
  unseen := by
    intro L v N
    rw [if_pos rfl]
    exact le_add_of_nonneg_right (by positivity)
  deterministic := by
    intro L n N hl hn
    rw [if_neg hn.ne', mul_zero, Real.sqrt_zero, max_eq_right (by positivity)]
    exact add_le_add_left (min_le_left _ _) _
  stochastic := by
    intro L n v N _ hn
    rw [if_neg hn.ne']
    exact le_add_of_le_of_nonneg (min_le_min_right _ (le_max_left ..)) (by positivity)

/-- Uncapped sum of the square-root and linear terms on observed rows,
without the 5/N offset. The positive part is redundant for L,n > 0. -/
def additive : Penalty where
  radius L n v _ :=
    if n = 0 then 2 else Real.sqrt (L / n * v) + max (4 * L / n) 0
  nonneg := by
    intro L n v N
    split
    · norm_num
    · exact add_nonneg (Real.sqrt_nonneg _) (le_max_right ..)
  unseen := by simp
  deterministic := by
    intro L n N hl hn
    rw [if_neg hn.ne', mul_zero, Real.sqrt_zero, zero_add, max_eq_left (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  stochastic := by
    intro L n v N _ hn
    rw [if_neg hn.ne']
    exact le_add_of_le_of_nonneg (min_le_left ..) (le_max_right ..)

end ExpertCoverage
