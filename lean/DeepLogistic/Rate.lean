import DeepLogistic.Potential

/-! Sharp asymptotics for logistic risk along the actual vector GD trajectory. -/
noncomputable section
open Filter Topology Real Asymptotics

namespace DeepLogistic
open Scalar

variable {η b : ℝ} {k : ℕ}

/-- The exponent is zero at depth one and positive at every greater depth. -/
def exponent (M : ℕ) : ℝ := 2 - 2 / (M : ℝ)

private theorem logistic_ratio :
    Tendsto (fun u : ℝ => log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
  simpa [smul_eq_mul, div_eq_inv_mul] using
    (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero

/-- The extra factor x^(2k) is what the proposed two-sided 1/n rate misses. -/
theorem scaled_risk_limit (hη : 0 < η) :
    Tendsto (fun n : ℕ => (n : ℝ) * risk b (train (k+1) η b n) * weight k η b n ^ (k+k))
      atTop (𝓝 (η * ((k+1 : ℕ) : ℝ))⁻¹) := by
  have ha : Tendsto (fun n : ℕ => tail k b (weight k η b n)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tail_zero k b).comp (weight_atTop hη),
      Eventually.of_forall fun _ => (tail_pos _ _ _).ne'⟩
  have hp := (potential_limit (k := k) (b := b) hη).inv₀ (by positivity)
  have hr := hp.mul (logistic_ratio.comp ha)
  rw [mul_one] at hr
  refine hr.congr fun n => ?_
  simp only [Function.comp_apply, potential, scale, inv_div, div_inv_eq_mul, train_eq, risk,
    score_diagonal]
  have ht := tail_pos k b (weight k η b n)
  unfold tail at *
  field_simp

/-- For M ≥ 2, n times the logistic risk tends to zero. -/
theorem time_mul_risk_zero (hk : 0 < k) (hη : 0 < η) :
    Tendsto (fun n : ℕ => (n : ℝ) * risk b (train (k+1) η b n)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (n := k+k) (by omega)).comp
    (weight_atTop (k := k) (b := b) hη)
  refine ((scaled_risk_limit (k := k) (b := b) hη).div_atTop ht).congr fun n => ?_
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (weight_pos hη n).ne')

theorem risk_littleO (hk : 0 < k) (hη : 0 < η) :
    (fun n => risk b (train (k+1) η b n)) =o[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => False.elim ((by positivity : (0 : ℝ) < 1 / (n : ℝ)).ne' h)
  · simpa only [div_one, div_div_eq_mul_div, mul_comm] using
      time_mul_risk_zero (b := b) hk hη

theorem not_theta (hk : 0 < k) (hη : 0 < η) :
    ¬ ((fun n => risk b (train (k+1) η b n)) =Θ[atTop] (fun n : ℕ => 1 / (n : ℝ))) := by
  intro h
  exact (risk_littleO (b := b) hk hη).not_isBigO
    (Eventually.of_forall fun _ => (risk_pos _ _).ne').frequently h.isBigO_symm

private theorem log_identity {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    log t / x ^ (k+1) =
      1 + (b - log (potential k b x / t)) / x ^ (k+1) -
        ((↑(k+k : ℕ) : ℝ) / ↑(k+1 : ℕ)) * (log (x ^ (k+1)) / x ^ (k+1)) := by
  have hs : 0 < scale k b x := scale_pos hx
  rw [potential, log_div (inv_ne_zero hs.ne') ht.ne', log_inv, scale, tail,
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow]
  field_simp
  ring

theorem log_time_limit (hη : 0 < η) :
    Tendsto (fun n : ℕ => log n / weight k η b n ^ (k+1))
      atTop (𝓝 1) := by
  have hz := (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero k)).comp
    (weight_atTop (k := k) (b := b) hη)
  have hp := (potential_limit (k := k) (b := b) hη).log (by positivity)
  have h₁ := ((tendsto_const_nhds (x := b)).sub hp).div_atTop hz
  have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hz).const_mul
    ((↑(k+k : ℕ) : ℝ) / ↑(k+1 : ℕ))
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add h₁).sub h₂
  simp only [mul_zero, add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (log_identity (weight_pos hη n) (Nat.cast_pos.mpr hn)).symm

private theorem power_exponent {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (k+1)) ^ exponent (k+1) = x ^ (k+k) := by
  have h : ((k+1 : ℕ) : ℝ) * exponent (k+1) = ↑(k+k : ℕ) := by
    unfold exponent
    push_cast
    field_simp
    ring
  rw [← Real.rpow_natCast_mul hx, h, Real.rpow_natCast]

/-- Exact leading constant, including for k = 0 (the linear model). -/
theorem sharp_rate (hη : 0 < η) :
    Tendsto (fun n : ℕ => (n : ℝ) * risk b (train (k+1) η b n) *
      (log n) ^ exponent (k+1)) atTop (𝓝 (η * ((k+1 : ℕ) : ℝ))⁻¹) := by
  have hlog := (log_time_limit (k := k) (b := b) hη).rpow_const
    (p := exponent (k+1)) (Or.inl one_ne_zero)
  have h := (scaled_risk_limit (k := k) (b := b) hη).mul hlog
  rw [Real.one_rpow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx := weight_pos (k := k) (b := b) hη n
  rw [Real.div_rpow (Real.log_nonneg hn') (by positivity), power_exponent hx.le]
  field_simp

end DeepLogistic
