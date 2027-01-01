import ExpertCoverage.Rate

/-!
# Failure of adaptation for empirical Bernstein VI-LCB

A fixed discount of 1/2, three states and two actions suffice. For each
budget, the MDP and logging distribution are fixed before sampling.
-/
noncomputable section
namespace ExpertCoverage
open Filter

private theorem choose_width {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 1 ≤ w ∧ 1 / w^2 ≤ ε ∧ 1 / w^2 ≤ 1/2 := by
  let w := 2 + 1 / ε
  have hw : 2 ≤ w := by unfold w; exact le_add_of_nonneg_right (by positivity)
  have h2 : 2 ≤ w^2 := by nlinarith
  refine ⟨w, by linarith, ?_, one_div_le_one_div_of_le (by norm_num) h2⟩
  have hle : 1 / ε ≤ w^2 := by
    have h : 1 / ε ≤ w := by unfold w; linarith
    nlinarith
  rw [div_le_iff₀ (by linarith : 0 < w^2)]
  rwa [div_le_iff₀' hε] at hle

/-- **Counterexample.** For every fixed multiplier and logarithmic power,
every fixed positive Bernstein constant, and any desired probability
1-ε, all sufficiently large N have an instance violating the proposed
bound. This holds uniformly in polynomial confidence levels, the number
of iterations (even selected from the data) and every greedy tie-break. -/
theorem separation (P : Penalty) {cb K ε : ℝ} (hb : 0 < cb) (hK : 0 ≤ K) (hε : 0 < ε) (b d : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ size N ∧
      1 + 1 / (N : ℝ) ≤ C (size N) ∧ C (size N) ≤ 2 ∧
      (∀ c, Covers (size N) c ↔ C (size N) ≤ c) ∧
      ∀ δ : ℝ, 1 / (N : ℝ)^b ≤ δ → δ < 1 →
      ∀ A : Data N → Policy, IsVILCB P (size N) (logParam cb δ N) A →
        (1 - ε) / Real.sqrt N ≤ risk (size N) A ∧
        target K d N < risk (size N) A ∧
        1 - ε ≤ prob (size N) (fun D => target K d N < loss (size N) (A D)) := by
  obtain ⟨w, hw, hwε, hw2⟩ := choose_width hε
  filter_upwards [size_tendsto.eventually_ge_atTop 2, eventually_scale hb hw b,
    eventually_smaller hK d] with N hx hscale ht
  obtain ⟨hlo, hhi, hc⟩ := admissible hx (size_pow N)
  refine ⟨hx, hlo, hhi, hc, ?_⟩
  intro δ hd hd' A ha
  obtain ⟨hp, he⟩ := finite_failure P (hscale δ hd hd') ha
  have hs := Real.sqrt_nonneg (N : ℝ)
  refine ⟨le_trans (div_le_div_of_nonneg_right (by linarith only [hwε]) hs) he,
    ht.trans_le ((div_le_div_of_nonneg_right (by linarith only [hw2]) hs).trans he), ?_⟩
  apply (show 1 - ε ≤ 1 - 1 / w^2 by linarith).trans
  apply hp.trans
  apply prob_mono hx
  intro D heq
  rw [heq]
  exact ht.trans_le (div_le_div_of_nonneg_right (by norm_num) hs)

/-- In particular, even on this one sequence of instances, no choice
of a positive iteration schedule admits the specified expected rate
at the customary δ = 1/N. -/
theorem no_polylog_bound (P : Penalty) {cb : ℝ} (hb : 0 < cb)
    (steps : ℕ → ℕ) (hs : ∀ N, 0 < steps N) :
    ¬ ∃ (K : ℝ) (d : ℕ), 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      risk (size N) (fun D : Data N =>
        greedy (iterate P (size N) (logParam cb (1 / N) N) D (steps N))) ≤
        K * Real.log N ^ d * (3 / (N : ℝ) +
          Real.sqrt (3 * (C (size N) - 1) / (N : ℝ))) := by
  rintro ⟨K, d, hK, h⟩
  obtain ⟨N, hN, hu, hl⟩ := (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1).and
    (h.and (separation P hb hK (show (0:ℝ) < 1/2 by norm_num) 1 d))).exists
  have hδ : 1 / (N : ℝ) < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < (N : ℝ))]
    linarith
  have hh := hl.2.2.2.2 (1 / N) (by rw [pow_one]) hδ _ (fixed_run P _ _ N _ (hs N))
  exact hh.2.1.not_ge hu

end ExpertCoverage
