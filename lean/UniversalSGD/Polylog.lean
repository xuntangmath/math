import UniversalSGD.LowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr

/-!
# No fixed polylogarithmic overhead suffices

The multiplier allows logarithms of k, D, σ and their reciprocals. In
particular the exponent need not be known to the lower-bound construction.
-/

open Filter Topology
open scoped ENNReal

noncomputable section
namespace UniversalSGD

def logSize (k : ℕ) (d σ : ℝ) : ℝ :=
  1 + |Real.log k| + |Real.log d| + |Real.log σ|

def target (C : ℝ) (a k : ℕ) (d σ : ℝ) : ℝ :=
  C * logSize k d σ ^ a * benchmark k d σ

theorem logSize_nonneg (k : ℕ) (d σ : ℝ) : 0 ≤ logSize k d σ := by
  unfold logSize
  positivity

theorem logSize_le {k : ℕ} {x d σ : ℝ} (hk : 1 ≤ (k : ℝ)) (hkx : (k : ℝ) ≤ x)
    (hl : 1 ≤ Real.log x) (hd : d ∈ Set.Icc (1 / x) x)
    (hσ : σ ∈ Set.Icc 1 (x ^ 2)) : logSize k d σ ≤ 5 * Real.log x := by
  have hk0 := zero_lt_one.trans_le hk
  have hx0 := hk0.trans_le hkx
  have hd0 := (one_div_pos.mpr hx0).trans_le hd.1
  have hσ0 := zero_lt_one.trans_le hσ.1
  have hlogd : |Real.log d| ≤ Real.log x := by
    refine abs_le.mpr ⟨?_, Real.log_le_log hd0 hd.2⟩
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (one_div_pos.mpr hx0) hd.1
  have hlogs := Real.log_le_log hσ0 hσ.2
  rw [Real.log_pow] at hlogs
  norm_num at hlogs
  rw [logSize, abs_of_nonneg (Real.log_nonneg hk), abs_of_nonneg (Real.log_nonneg hσ.1)]
  linarith only [hl, Real.log_le_log hk0 hkx, hlogd, hlogs]

theorem small_log_ratio (C : ℝ) (a : ℕ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ C * (5 * Real.log x) ^ a / x ^ s < ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (a : ℝ) hs).tendsto_div_nhds_zero
  have h' := h.const_mul (C * 5 ^ a)
  simp only [mul_zero, Real.rpow_natCast] at h'
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    h'.eventually_lt_const hε] with x hx hx'
  refine ⟨hx, ?_⟩
  rw [mul_pow, ← mul_assoc, mul_div_assoc]
  exact hx'

/-- **Polylogarithmic impossibility.** For each sufficiently large budget
and *every* rule, there is an admissible oracle violating the proposed rate. -/
theorem polylog_lower_bound (C : ℝ) (hC : 0 ≤ C) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Rule,
      ∃ P d σ, IsOracle P d σ ∧ d ∈ Set.Icc (1 : ℝ) k ∧ σ ∈ Set.Icc (1 : ℝ) ((k : ℝ) ^ 2) ∧
        ENNReal.ofReal (target C a k d σ) < risk A k P d := by
  have hs := small_log_ratio C a (s := 1) (ε := 1 / 192) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hs]
    with k hk hlog
  intro A
  obtain ⟨P, d, σ, ho, hd, hσ, _, hgap⟩ := finite_lower_bound A k hk
  refine ⟨P, d, σ, ho, hd, hσ, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hgap⟩
  have hx : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hx0 := zero_lt_one.trans_le hx
  have hl := logSize_le hx le_rfl hlog.1
    (d := d) ⟨(div_le_self zero_le_one hx).trans hd.1, hd.2⟩ hσ
  have hb := benchmark_nonneg k (zero_le_one.trans hd.1) (zero_le_one.trans hσ.1)
  unfold target
  apply mul_le_mul_of_nonneg_right _ hb
  calc
    _ ≤ C * (5 * Real.log k) ^ a :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (logSize_nonneg _ _ _) hl a) hC
    _ ≤ (k : ℝ) / 192 := by
      have h := hlog.2
      rw [Real.rpow_one, div_lt_iff₀ hx0] at h
      linarith only [h]

/-- Explicit quantifier order for a uniform big-O assertion. The method may
choose an entirely different randomized rule for each budget k. -/
theorem no_universal_method :
    ¬ ∃ (A : ℕ → Rule) (C : ℝ) (a : ℕ), 0 ≤ C ∧
      ∀ᶠ k : ℕ in atTop, ∀ (P : Law) (d σ : ℝ), 0 < d → 0 < σ → IsOracle P d σ →
        risk (A k) k P d ≤ ENNReal.ofReal (target C a k d σ) := by
  rintro ⟨A, C, a, hC, hu⟩
  obtain ⟨k, hu', hl⟩ := (hu.and (polylog_lower_bound C hC a)).exists
  obtain ⟨P, d, σ, ho, hd, hσ, hgap⟩ := hl (A k)
  exact hgap.not_ge (hu' P d σ (zero_lt_one.trans_le hd.1) (zero_lt_one.trans_le hσ.1) ho)

end UniversalSGD
