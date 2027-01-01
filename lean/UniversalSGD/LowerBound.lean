import UniversalSGD.Oracles

/-!
# Linear loss of a uniform multiplicative guarantee

For k ≥ 2 take r = k, d = 1, and m = 2k. The stochastic gradients on the
two problems share an entire k-sample experiment with weight at least 1/2.
-/

open scoped ENNReal

noncomputable section
namespace UniversalSGD

/-- The proposed benchmark at the smooth endpoint ν = 1, L₁ = 1.
Taking an infimum over admissible exponents could only decrease it. -/
def benchmark (k : ℕ) (d σ : ℝ) : ℝ :=
  d ^ 2 / k + σ * d / √(k : ℝ)

theorem benchmark_nonneg (k : ℕ) {d σ : ℝ} (hd : 0 ≤ d) (hσ : 0 ≤ σ) :
    0 ≤ benchmark k d σ := by
  unfold benchmark
  positivity

theorem all_shared_prob {k : ℕ} (hk : 2 ≤ k) :
    1 / 2 ≤ commonProb (2 * (k : ℝ)) ^ k := by
  have hx : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 < (k : ℝ) := by linarith
  have hb : (-2 : ℝ) ≤ -(1 / (2 * (k : ℝ))) := by
    have h := (commonProb_mem (m := 2 * (k : ℝ)) (by linarith)).1
    unfold commonProb at h
    linarith
  unfold commonProb
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow hb k)
  apply le_of_eq
  field_simp
  ring

/-- A quantitative dichotomy before substituting any upper rate. -/
theorem one_large_risk (A : Rule) (k : ℕ) (P Q : Law) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hpk : 1 / 2 ≤ p ^ k) {d r : ℝ} (hdr : d < r) :
    ENNReal.ofReal ((r - d) ^ 2 / 16) < risk A k (.mix p hp P Q) d ∨
    ENNReal.ofReal ((r - d) ^ 2 / 16) < risk A k P r := by
  by_contra! h
  have ht := tradeoff A k P Q hp d r _ _ (by positivity) (by positivity) h.1 h.2
  have hs : 0 < (r - d) ^ 2 := pow_pos (sub_pos.mpr hdr) 2
  nlinarith only [ht, hs, mul_nonneg (sub_nonneg.mpr hpk) hs.le]

/-- At least one of two explicit, strictly positive distances is hard.
The noise parameter here is the exact standard deviation. -/
theorem hard_pair (A : Rule) (k : ℕ) (hk : 2 ≤ k) :
    ∃ P d σ, IsOracle P d σ ∧
      ((d = 1 ∧ σ = noise (2 * k) 1 k) ∨ (d = k ∧ σ = 1)) ∧
      ENNReal.ofReal (((k : ℝ) - 1) ^ 2 / 16) < risk A k P d := by
  have hx : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hm : 1 ≤ 2 * (k : ℝ) := by linarith
  rcases one_large_risk A k (shared k) (coin (k + 2 * (k : ℝ) * (1 - k)) 1)
      (commonProb_mem hm) (all_shared_prob hk) (d := 1) (r := k) (by linarith) with h | h
  · exact ⟨_, _, _, contaminated_oracle hm 1 k, .inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, _, shared_oracle k, .inr ⟨rfl, rfl⟩, h⟩

theorem noise_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ noise (2 * x) 1 x ∧ noise (2 * x) 1 x ≤ x ^ 2 ∧
    noise (2 * x) 1 x ≤ 2 * x * √x := by
  have hx0 : 0 < x := by linarith
  have hm : 1 ≤ 2 * x := by linarith
  have h1 := one_le_noise hm 1 x
  have h2 : noise (2 * x) 1 x ^ 2 ≤ 2 * x * x ^ 2 := by
    rw [noise_sq hm]
    have ha : (x - 1) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hm),
      show 1 ≤ x ^ 2 by nlinarith]
  refine ⟨h1, ?_, ?_⟩
  · have h3 : 2 * x * x ^ 2 ≤ (x ^ 2) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hx (pow_nonneg hx0.le 3)]
    nlinarith only [h2.trans h3, sq_nonneg x, h1]
  · have h3 : 2 * x * x ^ 2 ≤ (2 * x * √x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx0.le]
      nlinarith only [pow_nonneg hx0.le 3]
    nlinarith only [h2.trans h3, h1, show 0 ≤ 2 * x * √x by positivity]

theorem pair_benchmark {k : ℕ} (hk : 2 ≤ k) {d σ : ℝ}
    (h : (d = 1 ∧ σ = noise (2 * k) 1 k) ∨ (d = k ∧ σ = 1)) :
    d ∈ Set.Icc (1 : ℝ) k ∧ σ ∈ Set.Icc (1 : ℝ) ((k : ℝ) ^ 2) ∧
    benchmark k d σ ≤ 3 * k := by
  have hx : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hx1 : 1 ≤ (k : ℝ) := by linarith
  have hx0 : 0 < (k : ℝ) := by linarith
  have hs : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.mpr hx1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := noise_bounds hx
    refine ⟨⟨le_rfl, hx1⟩, ⟨h1, h2⟩, ?_⟩
    simp only [benchmark, one_pow, mul_one]
    linarith [div_le_self zero_le_one hx1, (div_le_iff₀ (by positivity : 0 < √(k : ℝ))).mpr h3]
  · refine ⟨⟨hx1, le_rfl⟩, ⟨le_rfl, by nlinarith⟩, ?_⟩
    rw [benchmark, one_mul, sq, mul_div_cancel_right₀ _ hx0.ne']
    linarith [div_le_self hx0.le hs]

/-- **Finite-budget lower bound.** Any randomized rule incurs a factor greater
than k/192 over the proposed smooth benchmark, even on these polynomial ranges. -/
theorem finite_lower_bound (A : Rule) (k : ℕ) (hk : 2 ≤ k) :
    ∃ P d σ, IsOracle P d σ ∧ d ∈ Set.Icc (1 : ℝ) k ∧ σ ∈ Set.Icc (1 : ℝ) ((k : ℝ) ^ 2) ∧
      ENNReal.ofReal (((k : ℝ) - 1) ^ 2 / 16) < risk A k P d ∧
      ENNReal.ofReal ((k : ℝ) / 192 * benchmark k d σ) < risk A k P d := by
  obtain ⟨P, d, σ, ho, hpair, hgap⟩ := hard_pair A k hk
  obtain ⟨hd, hσ, hbase⟩ := pair_benchmark hk hpair
  refine ⟨P, d, σ, ho, hd, hσ, hgap, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hgap⟩
  have hx : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ (k : ℝ) / 192 * (3 * k) := mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg ((k : ℝ) - 2)]

end UniversalSGD
