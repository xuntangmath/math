import ExpertCoverage.LowerBound

/-!
# Separation for all sufficiently large budgets

The construction is indexed by every N, with x = N^(1/8), not just
an integer subsequence. The confidence parameter can depend on N.
-/
noncomputable section
namespace ExpertCoverage
open Filter

def size (N : ℕ) := (N : ℝ) ^ (1 / 8 : ℝ)
def logParam (cb δ : ℝ) (N : ℕ) := cb * Real.log (2 * (N : ℝ) / δ)
def target (K : ℝ) (d N : ℕ) := K * Real.log N ^ d * benchmark N (C (size N))

theorem size_pow (N : ℕ) : (N : ℝ) = size N ^ 8 := by
  rw [size, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem size_tendsto : Tendsto size atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop

theorem log_power_lt_size (K : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, K * Real.log N ^ d < size N := by
  have h := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (by norm_num : (0:ℝ) < 1/8)
    ).tendsto_div_nhds_zero.const_mul K
  simp only [Real.rpow_natCast, mul_zero, ← mul_div_assoc] at h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.eventually_lt_const zero_lt_one),
      size_tendsto.eventually_ge_atTop 1] with N hN hsize
  change K * Real.log N ^ d / size N < 1 at hN
  rwa [div_lt_iff₀ (by linarith : 0 < size N), one_mul] at hN

theorem logParam_bounds {cb δ : ℝ} (hb : 0 < cb) {b N : ℕ}
    (hN : 2 ≤ (N : ℝ)) (hd : 1 / (N : ℝ)^b ≤ δ) (hd' : δ < 1) :
    cb * Real.log N ≤ logParam cb δ N ∧
    logParam cb δ N ≤ cb * ((b + 2 : ℕ) * Real.log N) := by
  have hn : 0 < (N : ℝ) := by linarith
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hd
  unfold logParam
  constructor
  · apply mul_le_mul_of_nonneg_left _ hb.le
    apply Real.log_le_log hn
    rw [le_div_iff₀ hδ]
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ hb.le
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hδ]
    calc
      _ ≤ (N : ℝ)^2 := by nlinarith
      _ = (N : ℝ)^(b+2) * (1 / (N : ℝ)^b) := by rw [pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem eventually_scale {cb w : ℝ} (hb : 0 < cb) (hw : 1 ≤ w) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ δ : ℝ, 1 / (N : ℝ)^b ≤ δ → δ < 1 →
      Scale (size N) w (logParam cb δ N) N := by
  have hlog : Tendsto (fun N : ℕ => cb * Real.log N) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
  filter_upwards [size_tendsto.eventually_ge_atTop 2, size_tendsto.eventually_ge_atTop (64 * w),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 2,
    hlog.eventually_ge_atTop ((64 * w)^2),
    log_power_lt_size (32 * cb * ((b + 2 : ℕ) : ℝ)) 1] with N hx hlarge hN hlogN hu
  intro δ hd hd'
  obtain ⟨h₁,h₂⟩ := logParam_bounds hb hN hd hd'
  have hsq : size N ≤ size N ^ 2 := by nlinarith
  refine ⟨hx, hw, size_pow N, hlarge.trans hsq, hlogN.trans h₁, ?_⟩
  rw [pow_one] at hu
  linarith only [h₂, hu, hsq]

theorem eventually_smaller {K : ℝ} (hK : 0 ≤ K) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, target K d N < (1/2) / Real.sqrt N := by
  filter_upwards [size_tendsto.eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1,
    log_power_lt_size (10 * K) d] with N hx hn hsmall
  have hx0 : 0 < size N := by linarith
  have hlog := Real.log_nonneg hn
  rw [target, sqrt_budget (size_pow N)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (benchmark_le hx (size_pow N)) (by positivity))
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hsmall (show 0 < size N^4 by positivity)]

end ExpertCoverage
