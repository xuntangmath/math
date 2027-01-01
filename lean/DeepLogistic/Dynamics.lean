import DeepLogistic.Model

/-! The trajectory crosses every fixed positive risk threshold, and even
thresholds with a degree-(M-1) polynomial offset in the exponent. -/
noncomputable section
open Filter Topology Real

namespace DeepLogistic

variable {k : ℕ} {η b : ℝ}

theorem step_gt (hη : 0 < η) {x : ℝ} (hx : 0 < x) : x < step k η b x := by
  unfold step
  exact lt_add_of_pos_right _ (by positivity)

theorem weight_pos (hη : 0 < η) (n : ℕ) : 0 < weight k η b n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact ih.trans (step_gt hη ih)

theorem weight_strictMono (hη : 0 < η) : StrictMono (weight k η b) :=
  strictMono_nat_of_lt_succ fun n => step_gt hη (weight_pos hη n)

theorem weight_ge_one (hη : 0 < η) (n : ℕ) : 1 ≤ weight k η b n :=
  (weight_strictMono hη).monotone (Nat.zero_le n)

/-- A finite limit would be a positive fixed point of the update. -/
theorem weight_atTop (hη : 0 < η) : Tendsto (weight k η b) atTop atTop := by
  have hm := (weight_strictMono (k := k) (b := b) hη).monotone
  apply tendsto_atTop_atTop_of_monotone' hm
  intro h
  let x := ⨆ n, weight k η b n
  have hx : 0 < x := (weight_pos hη 0).trans_le (le_ciSup h 0)
  have ht : Tendsto (weight k η b) atTop (𝓝 x) := tendsto_atTop_ciSup hm h
  have hc : Continuous (step k η b) := by
    unfold step
    fun_prop (disch := intros; positivity)
  have hf : x = step k η b x :=
    tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1)) (hc.continuousAt.tendsto.comp ht)
  exact (step_gt hη hx).ne hf

theorem risk_pos {M : ℕ} (b : ℝ) (w : Weights M) : 0 < risk b w :=
  log_pos (lt_add_of_pos_right _ (exp_pos _))

theorem risk_le_exp {M : ℕ} (b : ℝ) (w : Weights M) : risk b w ≤ exp (-score b w) := by
  unfold risk
  exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)

theorem risk_strictAnti (hη : 0 < η) :
    StrictAnti (fun n => risk b (train (k + 1) η b n)) := by
  intro m n hmn
  simp only [risk, train_eq, score_diagonal]
  have hx := weight_strictMono (k := k) (b := b) hη hmn
  have hp := weight_pos (k := k) (b := b) hη m
  apply Real.log_lt_log (by positivity)
  gcongr

theorem risk_at_zero (hη : 0 < η) :
    Tendsto (fun n => risk b (train (k + 1) η b n)) atTop (𝓝 0) := by
  have hx := weight_atTop (k := k) (b := b) hη
  have hz := tendsto_atTop_add_const_right _ b
    ((tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero k)).comp hx)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hz) (fun _ => (risk_pos _ _).le) ?_
  intro n
  apply (risk_le_exp _ _).trans
  simp [train_eq]

/-- Strong separation for *each* coefficient C and prefactor δ > 0.
Both can depend on the (arbitrarily large) fixed step size. -/
theorem enters_threshold (hη : 0 < η) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, risk b (train (k + 1) η b n) <
      δ * exp (-(C * ‖train (k + 1) η b n‖ ^ k)) := by
  let A := C * (√((k + 1 : ℕ) : ℝ)) ^ k
  have ht := weight_atTop (k := k) (b := b) hη
  filter_upwards [ht.eventually (eventually_gt_atTop (A + |b + log δ|))] with n hn
  refine (risk_le_exp _ _).trans_lt ?_
  rw [train_eq, score_diagonal, norm_diagonal (weight_pos hη n).le,
    mul_pow, ← mul_assoc, ← Real.exp_log hδ, ← Real.exp_add, Real.exp_lt_exp, pow_succ]
  have hp : 1 ≤ weight k η b n ^ k := one_le_pow₀ (weight_ge_one hη n)
  have ha : 0 < weight k η b n - A := by linarith [abs_nonneg (b + log δ)]
  have hh := le_mul_of_one_le_left ha.le hp
  change -(weight k η b n ^ k * weight k η b n + b) < log δ + -(A * weight k η b n ^ k)
  linarith [neg_le_abs (b + log δ)]

end DeepLogistic
