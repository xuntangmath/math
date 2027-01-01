import DeepLogistic.Counterexample
import DeepLogistic.Overshoot

/-!
Two precise negations of proposed stable-phase conclusions. The rate
obstruction allows a norm-dependent threshold. The one-step obstruction
concerns a scalar threshold uniform over all initial parameter vectors.
-/
open Filter Real Asymptotics
namespace DeepLogistic

/-- Even on one fixed trajectory, no choice of positive prefactor for
this threshold makes the proposed Θ(1/t) rate valid after entry. -/
theorem no_rate_threshold {M : ℕ} (hM : 2 ≤ M) {η : ℝ} (hη : 0 < η) (b C : ℝ) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℕ,
      risk b (train M η b s) < δ * exp (-(C * ‖train M η b s‖ ^ (M-1))) →
      (fun t => risk b (train M η b (s+t))) =Θ[atTop] (fun t : ℕ => 1 / (t : ℝ)) := by
  rintro ⟨δ, hδ, hθ⟩
  obtain ⟨hentry, _, _, _, hfail, _⟩ := counterexample hM hη b C hδ (A := 1) one_pos
  obtain ⟨s, hs⟩ := hentry.exists
  exact hfail s (hθ s hs)

open TwoPaths in
/-- A uniform risk-only cutoff already fails for a smooth homogeneous cubic. -/
theorem no_descent_threshold {η : ℝ} (hη : 0 < η) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ w : Params, loss w < δ → loss (gd η w) ≤ loss w := by
  rintro ⟨δ, hδ, hdesc⟩
  obtain ⟨w, hsmall, hbefore, hafter⟩ := no_uniform_threshold hη hδ
  exact (hbefore.trans hafter).not_ge (hdesc w hsmall)

end DeepLogistic
