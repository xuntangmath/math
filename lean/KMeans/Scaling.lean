import KMeans.Barrier
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Uniformly high probability over any law after a deterministic change of
units. The same scale is used for the entire data set, before observing it. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped ENNReal
namespace KMeans.Barrier

variable {I J D P : Type*} [Fintype I] [Fintype J] [Fintype D]

theorem five_prod (J : Type*) [Fintype J] [Nonempty J] :
    Five (Prod.fst : Fin 5 × J → Fin 5) (Real.sqrt (Fintype.card J)) := by
  have hp : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Fintype.card_fin _, Real.sqrt_pos.mpr hp, fun a => ?_⟩
  rw [Real.sq_sqrt hp.le, count, fiber, card_filter, Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · simp
  · intro k _ hk; simp [hk]
  · simp

def scale (s : ℝ) (X : I → D → ℝ) (i : I) (d : D) := s * X i d

omit [Fintype I] in
theorem gram_scale (s : ℝ) (X : I → D → ℝ) (i j : I) :
    gram (scale s X) i j = s ^ 2 * gram X i j := by
  simp only [gram, scale, mul_sum]
  exact sum_congr rfl fun d _ => by ring

/-- The ordering on every fixed feasible set, in particular the SDP feasible
set, is unchanged. This includes ties and hence also uniqueness of recovery. -/
theorem loss_order {s : ℝ} (hs : 0 < s) (X : I → D → ℝ) (Z W : I → I → ℝ) :
    loss (gram (scale s X)) Z ≤ loss (gram (scale s X)) W ↔
    loss (gram X) Z ≤ loss (gram X) W := by
  have he (V : I → I → ℝ) : loss (gram (scale s X)) V = s ^ 2 * loss (gram X) V := by
    simp only [loss, gram_scale, mul_assoc, ← mul_sum]
    ring
  rw [he, he, mul_le_mul_iff_right₀ (sq_pos_of_pos hs)]

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem bounded_event (X : Ω → I → D → ℝ)
    (hx : ∀ i d, Measurable fun ω => X ω i d)
    {q : ℝ≥0∞} (hq : q < 1) :
    ∃ (E : Set Ω) (B : ℝ), MeasurableSet E ∧ q < ν E ∧ 0 < B ∧
      ∀ ω ∈ E, ∀ i j, |gram (X ω) i j| ≤ B := by
  let S (n : ℕ) := {ω | ∀ i j, |gram (X ω) i j| ≤ (n : ℝ)}
  have hm : Monotone S := by
    intro n m h ω hω i j
    exact (hω i j).trans (Nat.cast_le.mpr h)
  have ha : (⋃ n, S n) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ?_
    have he : ∀ᶠ n : ℕ in atTop, ∀ i j, |gram (X ω) i j| ≤ (n : ℝ) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    exact he.exists
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hm
  rw [ha, measure_univ] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).1 q hq).exists
  refine ⟨S n, (n : ℝ) + 1, ?_, hn, by positivity, fun ω hω i j =>
    (hω i j).trans (by linarith)⟩
  unfold S
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hgram : Measurable (fun ω => gram (X ω) i j) :=
    univ.measurable_fun_sum fun d _ => (hx i d).mul (hx j d)
  exact measurableSet_le (continuous_abs.measurable.comp hgram) measurable_const

/-- For any fixed positive barrier and absolute stationarity tolerance,
at all sufficiently small data scales a far positive approximate SOSP exists
on an event of probability greater than q. The result allows arbitrary q < 1.
The sample size is 5 times the size of J, which may be any positive even number
for balanced two-component mixtures. -/
theorem high_probability [Nonempty J] [Fintype P] [DecidableEq P]
    (X : Ω → (Fin 5 × J) → D → ℝ) (hx : ∀ i d, Measurable fun ω => X ω i d)
    {p : Fin 5 × J → P} (hp : Function.Surjective p) (hc : Fintype.card P = 2)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) {q : ℝ≥0∞} (hq : q < 1) :
    ∃ (E : Set Ω) (s₀ κ : ℝ) (U : (Fin 5 × J) → Fin 5 → ℝ),
      MeasurableSet E ∧ q < ν E ∧ 0 < s₀ ∧ 0 < κ ∧ 3 / 4 ≤ distSq (gram U) (part p) ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ ω ∈ E,
        Certificate (gram (scale s (X ω))) μ ε κ U := by
  obtain ⟨E, B, hE, hprob, hB, hbnd⟩ := bounded_event ν X hx hq
  let b := Real.sqrt (Fintype.card J)
  have h : Five (Prod.fst : Fin 5 × J → Fin 5) b := five_prod J
  have hb := h.pos
  let L := min (μ / 100) (ε / (10 * b ^ 2))
  have hL : 0 < L := lt_min (by positivity) (by positivity)
  refine ⟨E, Real.sqrt (L / B), μ * b ^ 2 / 10, point Prod.fst b, hE, hprob,
    by positivity, by positivity, h.far hp hc, ?_⟩
  intro s hs hle ω hω
  refine h.small_data hμ hL.le ?_ (min_le_left _ _) ?_
  · intro i j
    rw [gram_scale, abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact (mul_le_mul_of_nonneg_left (hbnd ω hω i j) (sq_nonneg s)).trans
      ((le_div_iff₀ hB).mp ((Real.le_sqrt hs.le (by positivity)).mp hle))
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 10 * b ^ 2)).mp (min_le_right _ _)

end KMeans.Barrier
