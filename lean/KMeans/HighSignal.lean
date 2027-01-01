import KMeans.Exchange

/-! The same event certifies exact SDP recovery and bad second-order points.
The noise can have any joint law, in particular independent standard normals. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace KMeans.Mixture
open Barrier

variable {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]

/-- The bad hard-constrained factor is independent of the observations. -/
theorem hard_instance (J R : Type*) [Fintype J] [Nonempty J] [DecidableEq J] [Fintype R]
    (hr : 2 ≤ Fintype.card R) :
    ∃ U : Rows J → R → ℝ, (∀ A, SOSP 2 A U) ∧
      (∀ k, ∃ i, 0 < U i k) ∧ 8 / 5 ≤ distSq (gram U) (part label) := by
  have hc := Fintype.card_bool
  obtain ⟨U, hu, hn, hd⟩ := counterexample R (onto J) hc.ge (hc.le.trans hr) size
  rw [hc] at hu hd
  refine ⟨U, hu, hn, le_trans ?_ hd⟩
  have hp : 1 ≤ (Fintype.card J : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hi : (5 * (Fintype.card J : ℝ))⁻¹ ≤ (5 : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by linarith)
  norm_num at hi ⊢
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- For any probability target q < 1, any positive absolute tolerance ε and
any finite required separation ratio T, choose σ before sampling. Uniformly
for all 0 < σ ≤ σ₀, the two means are farther apart than Tσ. The planted
partition is the unique SDP optimum on E. The two displayed factors on that
same event are far from the planting. -/
theorem high_signal (R : Type*) [Fintype R] (hr : 2 ≤ Fintype.card R)
    (z : Ω → Rows J → ℝ) (hz : ∀ i, Measurable fun ω => z ω i)
    {q : ℝ≥0∞} (hq : q < 1) {a μ ε T : ℝ} (ha : 0 < a) (hμ : a ^ 2 ≤ μ / 200)
    (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ (E : Set Ω) (σ₀ : ℝ) (U : Rows J → R → ℝ) (V : Rows J → Fin 5 → ℝ),
      MeasurableSet E ∧ q < ν E ∧ 0 < σ₀ ∧ 0 < μ * side J ^ 2 / 10 ∧
      8 / 5 ≤ distSq (gram U) (part label) ∧ 3 / 4 ≤ distSq (gram V) (part label) ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → T * σ < 2 * a ∧ ∀ ω ∈ E,
        let A := gram (sample a σ (z ω))
        Recovers 2 A (part label) ∧ SOSP 2 A U ∧ Certificate A μ ε (μ * side J ^ 2 / 10) V ∧
        ∀ W : Rows J → Fin 5 → ℝ, Global A μ W → 1 / 10000 < distSq (gram V) (gram W) := by
  obtain ⟨E, B, hE, hqE, hB, hb⟩ := bounded_event ν (fun ω i (_ : Unit) => z ω i)
    (fun i _ => hz i) hq
  obtain ⟨U, hu, _, hd⟩ := hard_instance J R hr
  let L := min (a ^ 2 / 100) (ε / (10 * side J ^ 2))
  have hside : 0 < side J := (five J).pos
  have hL : 0 < L := lt_min (by positivity) (by positivity)
  have hμ' : 0 < μ := by nlinarith
  let d := min a (L / (3 * a))
  have hd0 : 0 < d := lt_min ha (by positivity)
  refine ⟨E, min (a / (T + 1)) (d / Real.sqrt B), U, candidate J,
    hE, hqE, lt_min (by positivity) (by positivity), by positivity, hd, far J, ?_⟩
  intro σ hσ hsmall
  obtain ⟨h1, h2⟩ := le_min_iff.mp hsmall
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (le_div_iff₀ (by positivity : 0 < T + 1)).mp h1
    nlinarith
  · have hnoise (i : Rows J) : |σ * z ω i| ≤ d := by
      have hb' : (z ω i) ^ 2 ≤ B := by
        simpa only [gram, Fintype.sum_unique, ← sq, abs_of_nonneg (sq_nonneg (z ω i))] using hb ω hω i i
      rw [abs_mul, abs_of_pos hσ, ← Real.sqrt_sq_eq_abs]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb') hσ.le).trans
        ((le_div_iff₀ (by positivity : 0 < Real.sqrt B)).mp h2)
    have hpert (i j : Rows J) :
        |gram (sample a σ (z ω)) i j - ideal label (a ^ 2) i j| ≤ L := by
      refine (perturbation ha (min_le_left _ _) hnoise i j).trans ?_
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 3 * a)).mp (min_le_right _ _)
    have he : 10 * side J ^ 2 * L ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 10 * side J ^ 2)).mp (min_le_right _ _)
    have hl : L ≤ a ^ 2 / 100 := min_le_left _ _
    obtain ⟨hrec, hcert⟩ := simultaneous ha hμ hL.le (by nlinarith) he hpert
    exact ⟨hrec, hu _, hcert, fun _ hw =>
      away_from_global ha (fun i j => (hpert i j).trans hl) hw⟩

end KMeans.Mixture
