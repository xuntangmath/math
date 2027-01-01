import KMeans.HighSignal
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-! Specialization to the product law of independent standard Gaussians.
The number of observations is 10 times the cardinality of J. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace KMeans.Mixture
open Barrier

def noiseLaw (J : Type*) [Fintype J] : Measure (Rows J → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (J : Type*) [Fintype J] : IsProbabilityMeasure (noiseLaw J) := by
  unfold noiseLaw
  infer_instance

/-- The coefficient of σ in Xu et al., equation (6), at K = 2 and d = 1. -/
def cutoff (n : ℕ) : ℝ :=
  Real.sqrt (4 * (1 + Real.sqrt (1 + 2 / (n * Real.log n))) * Real.log n)

/-- Explicit Gaussian counterexample. All parameters are chosen before
sampling. The inequality on μ applies only to the extra log-barrier result.
The hard-constrained corollary below removes μ and ε entirely. -/
theorem gaussian_counterexample (J R : Type*) [Fintype J] [Nonempty J] [DecidableEq J]
    [Fintype R] (hr : 2 ≤ Fintype.card R) {q : ℝ≥0∞} (hq : q < 1)
    {a μ ε α : ℝ} (ha : 0 < a) (hμ : a ^ 2 ≤ μ / 200) (hε : 0 < ε) (hα : 0 < α) :
    ∃ (E : Set (Rows J → ℝ)) (σ₀ : ℝ) (U : Rows J → R → ℝ) (V : Rows J → Fin 5 → ℝ),
      MeasurableSet E ∧ q < noiseLaw J E ∧ 0 < σ₀ ∧ 0 < μ * side J ^ 2 / 10 ∧
      8 / 5 ≤ distSq (gram U) (part label) ∧ 3 / 4 ≤ distSq (gram V) (part label) ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
        (1 + α) * cutoff (Fintype.card (Rows J)) * σ < 2 * a ∧ ∀ z ∈ E,
        let A := gram (sample a σ z)
        Recovers 2 A (part label) ∧ SOSP 2 A U ∧ Certificate A μ ε (μ * side J ^ 2 / 10) V ∧
        ∀ W : Rows J → Fin 5 → ℝ, Global A μ W → 1 / 10000 < distSq (gram V) (gram W) := by
  exact high_signal (noiseLaw J) R hr (fun z => z) (fun i => measurable_pi_apply i)
    hq ha hμ hε (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

/-- In the hard problem the far exact SOSP has strictly worse objective value.
This statement has no barrier hypothesis and covers every width r ≥ 2. -/
theorem gaussian_hard (J R : Type*) [Fintype J] [Nonempty J] [DecidableEq J]
    [Fintype R] (hr : 2 ≤ Fintype.card R) {q : ℝ≥0∞} (hq : q < 1)
    {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∃ (E : Set (Rows J → ℝ)) (σ₀ : ℝ) (U : Rows J → R → ℝ),
      MeasurableSet E ∧ q < noiseLaw J E ∧ 0 < σ₀ ∧
      8 / 5 ≤ distSq (gram U) (part label) ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
        (1 + α) * cutoff (Fintype.card (Rows J)) * σ < 2 * a ∧ ∀ z ∈ E,
        let A := gram (sample a σ z)
        Recovers 2 A (part label) ∧ SOSP 2 A U ∧ loss A (part label) < loss A (gram U) := by
  obtain ⟨E, s, U, _, hE, hqE, hs, _, hd, _, h⟩ :=
    gaussian_counterexample J R hr hq ha (μ := 200 * a ^ 2) (by linarith)
      (by norm_num : (0 : ℝ) < 1) hα
  have hne : gram U ≠ part label := by
    intro he
    rw [he] at hd
    norm_num [distSq] at hd
  refine ⟨E, s, U, hE, hqE, hs, hd, fun σ hσ hsmall => ?_⟩
  obtain ⟨ht, hz⟩ := h σ hσ hsmall
  refine ⟨ht, fun z hze => ?_⟩
  obtain ⟨hrec, hu, _⟩ := hz z hze
  exact ⟨hrec, hu, hrec.2 _ (SDP.of_factor hu.1) hne⟩

end KMeans.Mixture
