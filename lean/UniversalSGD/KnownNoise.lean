import UniversalSGD.Polylog

/-!
# Exact unit noise, with no positive lower bound on the initial distance

At a fixed budget the shared experiment has weight 2^(-k). A uniform bound
that tends to zero as d decreases must still account for this event.
-/

open Filter
open scoped ENNReal

noncomputable section
namespace UniversalSGD

/-- For any small positive d, either the rare shared event is expensive
relative to d, or the risk at 1/2 stays above a constant. -/
theorem unit_noise_dichotomy (A : Rule) (k : ℕ) {d : ℝ} (hd' : d ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ k / 256) <
      risk A k (contaminated 2 (by norm_num) d (1 / 2) (adjusted d)) d ∨
    ENNReal.ofReal (1 / 256 : ℝ) < risk A k (shared (1 / 2)) (1 / 2) := by
  by_contra! h
  have ht := tradeoff A k (shared (1 / 2)) (coin (1 / 2 + 2 * (d - 1 / 2)) (adjusted d))
    (commonProb_mem (m := 2) (by norm_num)) d (1 / 2) _ _ (by positivity) (by positivity) h.1 h.2
  rw [show commonProb 2 = 1 / 2 by norm_num [commonProb]] at ht
  have hs : 1 / 16 ≤ (1 / 2 - d) ^ 2 := by nlinarith
  have hp : 0 < (1 / 2 : ℝ) ^ k := by positivity
  nlinarith only [ht, mul_le_mul_of_nonneg_left hs hp.le, hp]

private theorem unit_benchmark {k : ℕ} {x d : ℝ}
    (hk : 1 ≤ (k : ℝ)) (hkx : (k : ℝ) ≤ x) (hd : 0 < d) (hd' : d ≤ 1)
    (h : x = (k : ℝ) ∨ d = 1 / x) : benchmark k d 1 ≤ 2 / √x := by
  have hx := hk.trans hkx
  have hs := Real.one_le_sqrt.mpr hk
  have hs' : √(k : ℝ) ≤ k := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have ht : d ^ 2 / k ≤ d / √(k : ℝ) :=
    div_le_div₀ hd.le (by nlinarith) (zero_lt_one.trans_le hs) hs'
  have hu : d / √(k : ℝ) ≤ 1 / √x := by
    rcases h with rfl | he
    · exact div_le_div_of_nonneg_right hd' (by positivity)
    · apply (div_le_self hd.le hs).trans
      rw [he]
      exact one_div_le_one_div_of_le (zero_lt_one.trans_le (Real.one_le_sqrt.mpr hx))
        (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  rw [benchmark, one_mul, show (2 : ℝ) = 1 + 1 by norm_num, add_div]
  exact add_le_add (ht.trans hu) hu

private theorem unit_target_small (C : ℝ) (hC : 0 ≤ C) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 1 ≤ (k : ℝ) → (k : ℝ) ≤ x →
    ∀ d : ℝ, d ∈ Set.Icc (1 / x) 1 → (x = (k : ℝ) ∨ d = 1 / x) →
      target C a k d 1 < ε := by
  filter_upwards [small_log_ratio (2 * C) a (s := 1 / 2) (by norm_num) hε]
    with x h
  intro k hk hkx d hd he
  have hx := hk.trans hkx
  have hx0 := zero_lt_one.trans_le hx
  have hd0 := (one_div_pos.mpr hx0).trans_le hd.1
  have hl := logSize_le hk hkx h.1 (d := d) (σ := 1) ⟨hd.1, hd.2.trans hx⟩
    ⟨le_rfl, by nlinarith⟩
  have hb := unit_benchmark hk hkx hd0 hd.2 he
  have hl0 := logSize_nonneg k d 1
  have hb0 := benchmark_nonneg k hd0.le zero_le_one
  calc
    target C a k d 1 ≤ C * (5 * Real.log x) ^ a * (2 / √x) := by
      unfold target
      gcongr
      exact mul_nonneg hC (pow_nonneg (hl0.trans hl) _)
    _ = 2 * C * (5 * Real.log x) ^ a / x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      ring
    _ < ε := h.2

/-- Even if the exact σ = 1 is supplied, there is no uniform purely
multiplicative guarantee over *all* positive distances. In this theorem
the near distance may be much smaller than any inverse polynomial in k. -/
theorem known_noise_lower_bound (C : ℝ) (hC : 0 ≤ C) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Rule,
      ∃ P d, IsOracle P d 1 ∧ 0 < d ∧ d ≤ 1 / 2 ∧
        ENNReal.ofReal (target C a k d 1) < risk A k P d := by
  have hf := unit_target_small C hC a (ε := 1 / 256) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hf]
    with k hk hfar
  intro A
  have hk2 : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by linarith
  have hn := unit_target_small C hC a (ε := (1 / 2 : ℝ) ^ k / 256) (by positivity)
  obtain ⟨x, hn', hx, hkx⟩ := (hn.and ((eventually_ge_atTop 4).and
    (eventually_ge_atTop (k : ℝ)))).exists
  have hd : 0 < 1 / x := one_div_pos.mpr (by linarith)
  have hd' : 1 / x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hx
  rcases unit_noise_dichotomy A k hd' with h | h
  · have hsmall := hn' k hk1 hkx (1 / x) ⟨le_rfl, by linarith⟩ (.inr rfl)
    exact ⟨_, _, adjusted_oracle hd hd', hd, by linarith,
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsmall.le) h⟩
  · have hsmall := hfar k hk1 le_rfl (1 / 2)
      ⟨one_div_le_one_div_of_le (by norm_num) hk2, by norm_num⟩ (.inl rfl)
    exact ⟨_, _, shared_oracle (1 / 2), by norm_num, le_rfl,
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsmall.le) h⟩

end UniversalSGD
