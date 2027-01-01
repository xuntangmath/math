import DeepLogistic.Margin
import DeepLogistic.Rate

/-! The stable-phase claim fails for every fixed positive step and every
depth M ≥ 2, including if time is counted from entry into the small-risk set. -/
noncomputable section
open Filter Topology Real Asymptotics

namespace DeepLogistic

variable {k M : ℕ} {η b : ℝ}

theorem shifted_not_theta (hk : 0 < k) (hη : 0 < η) (s : ℕ) :
    ¬ ((fun t => risk b (train (k+1) η b (s+t))) =Θ[atTop]
      (fun t : ℕ => 1 / (t : ℝ))) := by
  have h : (fun t => risk b (train (k+1) η b (s+t))) =O[atTop]
      (fun t => risk b (train (k+1) η b t)) := by
    refine isBigO_of_le _ (fun t => ?_)
    simp only [Real.norm_of_nonneg (risk_pos _ _).le]
    exact (risk_strictAnti hη).antitone (Nat.le_add_left t s)
  exact fun hθ => not_theta (b := b) hk hη
    ⟨(risk_littleO hk hη).isBigO, hθ.isBigO_symm.trans h⟩

/-- The corrected asymptotic for the example, in mathlib's equivalence notation. -/
theorem risk_equivalent (hM : 0 < M) (hη : 0 < η) :
    (fun t => risk b (train M η b t)) ~[atTop]
      (fun t : ℕ => 1 / (η * M * t * (log t) ^ exponent M)) := by
  obtain _ | k := M
  · exact False.elim ((lt_irrefl _) hM)
  have hpos : 0 < η * ((k+1 : ℕ) : ℝ) := by positivity
  refine isEquivalent_of_tendsto_one ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with t ht
    have ht' : (1 : ℝ) < t := by exact_mod_cast ht
    have hp := Real.log_pos ht'
    exact fun he => False.elim ((by positivity :
      (0 : ℝ) < 1 / (η * ((k+1 : ℕ) : ℝ) * t * (log t) ^ exponent (k+1))).ne' he)
  · have h := (sharp_rate (k := k) (b := b) hη).const_mul (η * ((k+1 : ℕ) : ℝ))
    rw [mul_inv_cancel₀ hpos.ne'] at h
    refine h.congr fun t => ?_
    simp only [Pi.div_apply, div_one, div_div_eq_mul_div]
    ring

/-- Main counterexample. Every entry threshold displayed below is eventually
met. Even after an arbitrary restart s the proposed two-sided rate is false. -/
theorem counterexample (hM : 2 ≤ M) (hη : 0 < η)
    (b C : ℝ) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    (∀ᶠ s in atTop, risk b (train M η b s) <
      δ * exp (-(C * ‖train M η b s‖ ^ (M-1)))) ∧
    StrictAnti (fun t => risk b (train M η b t)) ∧
    StrictMono (fun t => modified b A (train M η b t)) ∧
    Tendsto (fun t : ℕ => (t : ℝ) * risk b (train M η b t)) atTop (𝓝 0) ∧
    (∀ s : ℕ, ¬ ((fun t => risk b (train M η b (s+t))) =Θ[atTop]
      (fun t : ℕ => 1 / (t : ℝ)))) ∧
    (fun t => risk b (train M η b t)) ~[atTop]
      (fun t : ℕ => 1 / (η * M * t * (log t) ^ exponent M)) := by
  obtain _ | k := M
  · omega
  have hk : 0 < k := by omega
  exact ⟨enters_threshold hη C hδ, risk_strictAnti hη, modified_strictMono hη hA,
    time_mul_risk_zero hk hη, shifted_not_theta hk hη, risk_equivalent (by omega) hη⟩

end DeepLogistic
