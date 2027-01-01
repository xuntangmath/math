import DeepLogistic

/-! Run with `lake env lean Audit.lean` after `lake build`. -/
open DeepLogistic Filter Topology Asymptotics Real

#print axioms DeepLogistic.no_rate_threshold
#print axioms DeepLogistic.no_descent_threshold
#print axioms DeepLogistic.counterexample
#print axioms DeepLogistic.smooth_score
#print axioms DeepLogistic.near_homogeneous
#print axioms DeepLogistic.hessian_bound
#print axioms DeepLogistic.risk_gradient
#print axioms DeepLogistic.train_eq
#print axioms DeepLogistic.sharp_rate
#print axioms DeepLogistic.risk_equivalent
#print axioms DeepLogistic.modified_limit
#print axioms DeepLogistic.margin_limit
#print axioms DeepLogistic.modified_le_margin
#print axioms DeepLogistic.TwoPaths.smooth
#print axioms DeepLogistic.TwoPaths.homogeneous
#print axioms DeepLogistic.TwoPaths.bounds
#print axioms DeepLogistic.TwoPaths.no_uniform_threshold

/-- A depth-three example with a nonzero output shift, for any fixed positive step. -/
example {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t : ℕ => (t : ℝ) * risk 1 (train 3 η 1 t) * (log t) ^ (4/3 : ℝ))
      atTop (𝓝 (1 / (3 * η))) := by
  have he : exponent 3 = (4/3 : ℝ) := by norm_num [exponent]
  have h := sharp_rate (b := 1) (k := 2) hη
  rw [← he, mul_comm (3 : ℝ), one_div]
  norm_num at h ⊢
  exact h

/-- At depth one the same formula recovers the 1/t rate. -/
example {η b : ℝ} (hη : 0 < η) :
    Tendsto (fun t : ℕ => (t : ℝ) * risk b (train 1 η b t)) atTop (𝓝 η⁻¹) := by
  simpa [exponent] using sharp_rate (b := b) (k := 0) hη
