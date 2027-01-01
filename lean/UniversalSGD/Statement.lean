import UniversalSGD.KnownNoise

/-!
# The proposed guarantee, with the Hölder infimum

One dimension and finite-support oracles suffice to refute a universal claim.
Methods get the sample gradient functions themselves, so they can in particular
evaluate each one at any adaptively chosen point.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace UniversalSGD

/-- Global Hölder continuity of the derivative, including the smooth endpoint. -/
def HolderPair (g : ℝ → ℝ) (ν L : ℝ) : Prop :=
  ν ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ L ∧ ∀ x y, |g x - g y| ≤ L * |x - y| ^ ν

/-- Taking the infimum over all valid pairs avoids having to choose an optimal
constant for each exponent. Infeasible exponents contribute no candidates. -/
def prices (g : ℝ → ℝ) (k : ℕ) (D : ℝ) : Set ℝ :=
  {b | ∃ ν L : ℝ, HolderPair g ν L ∧ b = L * D ^ (1 + ν) / (k : ℝ) ^ ((1 + ν) / 2)}

theorem prices_bddBelow (g : ℝ → ℝ) (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    BddBelow (prices g k D) := by
  refine ⟨0, ?_⟩
  rintro b ⟨ν, L, ⟨_, hL, _⟩, rfl⟩
  positivity

theorem smooth_pair (d : ℝ) : HolderPair (grad d) 1 1 := by
  refine ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, ?_⟩
  intro x y
  rw [Real.rpow_one, unit_smooth]

theorem smooth_price (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    sInf (prices (grad d) k d) ≤ d ^ 2 / k := by
  apply csInf_le (prices_bddBelow _ _ hd)
  refine ⟨1, 1, smooth_pair d, ?_⟩
  rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      show (1 + 1 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul]

/-- Unconstrained stochastic optimization on ℝ, from x₀ = 0. The sample z
is fresh on each call. The function sampleGrad z is the random derivative
returned by the oracle as a function of the query point. -/
structure Problem where
  f : ℝ → ℝ
  g : ℝ → ℝ
  star : ℝ
  σ : ℝ
  P : Law
  sampleGrad : ℝ → ℝ → ℝ
  convex : ConvexOn ℝ Set.univ f
  derivative : ∀ x, HasDerivAt f (g x) x
  minimum : ∀ x, f star ≤ f x
  holder : ∃ ν L, HolderPair g ν L
  sigma_nonneg : 0 ≤ σ
  unbiased : ∀ x, P.avg (fun z => sampleGrad z x) = g x
  variance : ∀ x, P.avg (fun z => (sampleGrad z x - g x) ^ 2) ≤ σ ^ 2

/-- An arbitrary budget-dependent randomized rule on lists of sample gradients.
This gives at least as much information as k sequential gradient evaluations. -/
abbrev Method := ℕ → List (ℝ → ℝ) → ProbabilityMeasure ℝ

namespace Problem

def D (I : Problem) := dist (0 : ℝ) I.star

def exactNoise (I : Problem) : Prop :=
  ∀ x, I.P.avg (fun z => (I.sampleGrad z x - I.g x) ^ 2) = I.σ ^ 2

def expectedGap (I : Problem) (A : Method) (k : ℕ) : ℝ≥0∞ :=
  I.P.iid k (fun zs => ∫⁻ x, ENNReal.ofReal (I.f x - I.f I.star)
    ∂(A k (zs.map I.sampleGrad) : Measure ℝ))

/-- The reference constants 8 and 4 are included. -/
def bound (I : Problem) (C : ℝ) (a k : ℕ) : ℝ :=
  C * logSize k I.D I.σ ^ a *
    (8 * sInf (prices I.g k I.D) + 4 * I.σ * I.D / √(k : ℝ))

theorem prices_nonempty (I : Problem) (k : ℕ) : (prices I.g k I.D).Nonempty := by
  obtain ⟨ν, L, h⟩ := I.holder
  exact ⟨_, ν, L, h, rfl⟩

end Problem

def quadratic {P : Law} {d σ : ℝ} (ho : IsOracle P d σ) (hσ : 0 ≤ σ) : Problem where
  f := objective d
  g := grad d
  star := d
  σ := σ
  P := P
  sampleGrad := grad
  convex := convex_objective d
  derivative := objective_deriv d
  minimum := minimizer d
  holder := ⟨1, 1, smooth_pair d⟩
  sigma_nonneg := hσ
  unbiased := ho.gradient
  variance := fun x => (ho.variance x).le

theorem quadratic_bound {C : ℝ} (hC : 0 ≤ C) (a k : ℕ) {P : Law} {d σ : ℝ}
    (ho : IsOracle P d σ) (hd : 0 < d) (hσ : 0 ≤ σ) :
    (quadratic ho hσ).bound C a k ≤ target (8 * C) a k d σ := by
  have he : (quadratic ho hσ).D = d := initial_distance hd
  rw [Problem.bound, he]
  change C * logSize k d σ ^ a *
    (8 * sInf (prices (grad d) k d) + 4 * σ * d / √(k : ℝ)) ≤ _
  calc
    _ ≤ C * logSize k d σ ^ a * (8 * benchmark k d σ) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (pow_nonneg (logSize_nonneg _ _ _) _))
      unfold benchmark
      have hv : 0 ≤ σ * d / √(k : ℝ) := by positivity
      rw [mul_assoc (4 : ℝ) σ d, mul_div_assoc (4 : ℝ)]
      linarith only [smooth_price k hd.le, hv]
    _ = _ := by unfold target; ring

/-- Restriction of any general method to the quadratic sample functions. -/
def onQuadratics (A : Method) (k : ℕ) : Rule := fun zs => A k (zs.map grad)

theorem quadratic_gap (A : Method) (k : ℕ) {P : Law} {d σ : ℝ}
    (ho : IsOracle P d σ) (hσ : 0 ≤ σ) :
    (quadratic ho hσ).expectedGap A k = risk (onQuadratics A k) k P d := rfl

/-- **Main counterexample.** The method may know the budget and the ranges
[1,k] and [1,k²]. No fixed multiplicative polylogarithm yields the rate. -/
theorem universal_rate_fails (C : ℝ) (hC : 0 ≤ C) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Method,
      ∃ I : Problem, I.D ∈ Set.Icc (1 : ℝ) k ∧ I.σ ∈ Set.Icc (1 : ℝ) ((k : ℝ) ^ 2) ∧
        I.exactNoise ∧ ENNReal.ofReal (I.bound C a k) < I.expectedGap A k := by
  filter_upwards [polylog_lower_bound (8 * C) (by positivity) a] with k hk
  intro A
  obtain ⟨P, d, σ, ho, hd, hσ, hgap⟩ := hk (onQuadratics A k)
  have hd0 := zero_lt_one.trans_le hd.1
  have hσ0 := zero_le_one.trans hσ.1
  refine ⟨quadratic ho hσ0, ?_, hσ, ho.variance, ?_⟩
  · rw [show (quadratic ho hσ0).D = d from initial_distance hd0]
    exact hd
  · rw [quadratic_gap]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (quadratic_bound hC a k ho hd0 hσ0)) hgap

/-- If the exact noise is known, the obstruction persists when arbitrarily
small strictly positive distances are allowed. -/
theorem universal_rate_fails_unit_noise (C : ℝ) (hC : 0 ≤ C) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Method,
      ∃ I : Problem, 0 < I.D ∧ I.D ≤ 1 / 2 ∧ I.σ = 1 ∧ I.exactNoise ∧
        ENNReal.ofReal (I.bound C a k) < I.expectedGap A k := by
  filter_upwards [known_noise_lower_bound (8 * C) (by positivity) a] with k hk
  intro A
  obtain ⟨P, d, ho, hd, hd', hgap⟩ := hk (onQuadratics A k)
  have he : (quadratic ho zero_le_one).D = d := initial_distance hd
  refine ⟨quadratic ho zero_le_one, he.symm ▸ hd, he.symm ▸ hd', rfl, ho.variance, ?_⟩
  rw [quadratic_gap]
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (quadratic_bound hC a k ho hd zero_le_one)) hgap

/-- The negation of the proposed worst-case existence claim. -/
theorem no_universal_stochastic_gradient_method :
    ¬ ∃ (A : Method) (C : ℝ) (a : ℕ), 0 ≤ C ∧
      ∀ᶠ k : ℕ in atTop, ∀ I : Problem, 0 < I.D → 0 < I.σ →
        I.expectedGap A k ≤ ENNReal.ofReal (I.bound C a k) := by
  rintro ⟨A, C, a, hC, hu⟩
  obtain ⟨k, hu', hbad⟩ := (hu.and (universal_rate_fails C hC a)).exists
  obtain ⟨I, hd, hσ, _, hgap⟩ := hbad A
  exact hgap.not_ge (hu' I (zero_lt_one.trans_le hd.1) (zero_lt_one.trans_le hσ.1))

end UniversalSGD
