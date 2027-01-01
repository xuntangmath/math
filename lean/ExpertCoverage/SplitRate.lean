import ExpertCoverage.Blocks
import ExpertCoverage.Rate
/-!
# Separation for logarithmically many fresh batches

The comparison in this file uses the total sample count N = (T+1)m.
The instance parameter x = m^(1/8) uses the per-batch sample count.
-/
noncomputable section
namespace ExpertCoverage.Split
open Filter

/-- A width whose fourth power grows quadratically in L. -/
private theorem width {a β L y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hl : a * y ≤ L)
    (hc : 4096 ≤ a * y) (hd : 40 * 4096^2 * β / a^2 ≤ y) :
    ∃ w : ℝ, 1 ≤ w ∧ (64*w)^2 = L ∧ 40 * (β * y) ≤ w^4 := by
  have hL : 0 ≤ L := by linarith
  let w := Real.sqrt L / 64
  have he : (64*w)^2 = L := by
    unfold w
    rw [mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0), Real.sq_sqrt hL]
  have hw : 0 ≤ w := by unfold w; positivity
  refine ⟨w, by nlinarith, he, ?_⟩
  have hsq := pow_le_pow_left₀ (mul_nonneg ha.le hy) hl 2
  rw [← he] at hsq
  rw [div_le_iff₀ (by positivity)] at hd
  linarith only [hsq, mul_le_mul_of_nonneg_right hd hy]

theorem half_gap (P : Penalty) {a β : ℝ} (ha : 0 < a) (β' : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ T : ℕ, 0 < T → ((T+1:ℕ):ℝ) ≤ β * Real.log m →
      ∀ L : ℝ, a * Real.log m ≤ L → L ≤ β' * Real.log m →
        (1/2) / Real.sqrt m ≤ risk P (size m) L m T := by
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [size_tendsto.eventually_ge_atTop 2,
    (hlog.const_mul_atTop ha).eventually_ge_atTop 4096,
    hlog.eventually_ge_atTop (40 * 4096^2 * β / a^2),
    log_power_lt_size (32 * β') 1] with m hx hc hd hu
  intro T ht ht' L hl hl'
  have hy : 0 ≤ Real.log m := by
    by_contra! hh
    linarith [mul_neg_of_pos_of_neg ha hh]
  obtain ⟨w, hw, he, hw'⟩ := width ha hy hl hc hd
  have hupper : 32 * L ≤ size m ^ 2 := by
    rw [pow_one] at hu
    nlinarith
  have hlarge : 64 * w ≤ size m ^ 2 := by nlinarith
  have h : Scale (size m) w L m := ⟨hx, hw, size_pow m, hlarge, he.le, hupper⟩
  have hw0 : 0 < w := by linarith
  have hfrac : ((T + 1 : ℕ) : ℝ) * (20 / w^4) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [ht', hw']
  apply le_trans _ (risk_ge P h ht)
  rw [sqrt_budget (size_pow m), ← one_div_mul_eq_div, ← gap]
  exact mul_le_mul_of_nonneg_left (by linarith only [hfrac]) (gap_bounds hx).1.le

theorem budget_range (β : ℝ) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ (m : ℝ) ∧ ∀ T : ℕ, ((T+1:ℕ):ℝ) ≤ β * Real.log m →
      let N := (T + 1) * m
      (m : ℝ) ≤ N ∧ Real.log m ≤ Real.log N ∧ Real.log N ≤ 2 * Real.log m := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 2,
    size_tendsto.eventually_ge_atTop 2, log_power_lt_size β 1] with m hm hx hu
  refine ⟨hm, ?_⟩
  intro T ht N
  have hm0 : 0 < (m:ℝ) := by linarith
  rw [pow_one] at hu
  have hT : ((T+1:ℕ):ℝ) ≤ m := by
    apply (ht.trans hu.le).trans
    rw [size_pow m]
    exact le_self_pow₀ (by linarith) (by decide)
  have hn : (m:ℝ) ≤ N := by
    dsimp [N]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  refine ⟨hn, Real.log_le_log hm0 hn, ?_⟩
  calc
    _ ≤ Real.log ((m:ℝ)^2) := by
      apply Real.log_le_log (hm0.trans_le hn)
      rw [show (N:ℝ) = ((T+1:ℕ):ℝ) * m from Nat.cast_mul _ _, sq]
      exact mul_le_mul_of_nonneg_right hT hm0.le
    _ = _ := by rw [Real.log_pow]; norm_num

private theorem compare_total {K : ℝ} (hK : 0 ≤ K) (d : ℕ) {m N : ℕ}
    (hm : 2 ≤ (m : ℝ)) (hn : (m:ℝ) ≤ N)
    (hl : Real.log N ≤ 2 * Real.log m) :
    K * Real.log N ^ d * benchmark N (C (size m)) ≤ target (K * 2^d) d m := by
  have hm0 : 0 < (m : ℝ) := by linarith
  have hn0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hh : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hC : 0 ≤ C (size m) - 1 := by rw [C, add_sub_cancel_left]; positivity
  have hb : benchmark N (C (size m)) ≤ benchmark m (C (size m)) :=
    add_le_add (div_le_div_of_nonneg_left (by norm_num) hm0 hn)
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hm0 hn))
  have he : K * Real.log N ^ d ≤ K * 2^d * Real.log m ^ d := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  exact mul_le_mul he hb (by unfold benchmark; positivity) (by positivity)

/-- The Bernstein version with sample splitting and retention fails
at δ = 1/N for every positive T with T+1 ≤ β log m. The log parameter
uses the full budget N, equivalent to a per-block level δ/(T+1). -/
theorem separation (P : Penalty) {cb K : ℝ} (hcb : 0 < cb) (hK : 0 ≤ K) (β : ℝ) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ T : ℕ, 0 < T → ((T+1:ℕ):ℝ) ≤ β * Real.log m →
      let N := (T+1) * m
      let x := size m
      let L := logParam cb (1 / N) N
      1 + 1 / (N:ℝ) ≤ C x ∧ C x ≤ 2 ∧ (∀ c, Covers x c ↔ C x ≤ c) ∧
        (1/2) / Real.sqrt m ≤ risk P x L m T ∧
        K * Real.log N ^ d * benchmark N (C x) < risk P x L m T := by
  filter_upwards [budget_range β, size_tendsto.eventually_ge_atTop 2,
    half_gap P (β := β) hcb (6 * cb), eventually_smaller
      (show 0 ≤ K * 2^d by positivity) d] with m hbudget hx hg hs
  intro T ht ht' N x L
  obtain ⟨hm, hr⟩ := hbudget
  obtain ⟨hn, hlog, hlog'⟩ := hr T ht'
  change (m:ℝ) ≤ N at hn
  change Real.log m ≤ Real.log N at hlog
  change Real.log N ≤ 2 * Real.log m at hlog'
  obtain ⟨hc, hc', hcov⟩ := admissible hx (size_pow m)
  have hd : 1 / (N:ℝ) < 1 := by rw [div_lt_iff₀ (by linarith : 0 < (N:ℝ))]; linarith
  obtain ⟨hl, hl'⟩ := logParam_bounds (b := 1) hcb (hm.trans hn) (by rw [pow_one]) hd
  norm_num at hl'
  have hhalf : (1/2) / Real.sqrt m ≤ risk P x L m T := by
    apply hg T ht ht'
    · exact (mul_le_mul_of_nonneg_left hlog hcb.le).trans hl
    · unfold L
      rw [one_div]
      linarith only [hl', mul_le_mul_of_nonneg_left hlog' hcb.le]
  exact ⟨(add_le_add_right (one_div_le_one_div_of_le (by linarith) hn) 1).trans hc,
    hc', hcov, hhalf, (compare_total hK d hm hn hlog').trans_lt (hs.trans_le hhalf)⟩

end ExpertCoverage.Split
