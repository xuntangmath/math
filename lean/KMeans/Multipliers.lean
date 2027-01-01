import KMeans.Partition

/-! Equality multipliers for a partition. Solve the row equations within each
cluster first, leaving a free trace multiplier to make every cross entry positive. -/
noncomputable section
open Finset Filter
namespace KMeans

variable {I R C : Type*} [Fintype I] [Fintype R] [DecidableEq C]
  {g : I → C} {f : R → C}

def rowMean (A : I → I → ℝ) (g : I → C) (i : I) : ℝ :=
  (∑ j ∈ fiber g (g i), A i j) / count g (g i)

def blockMean (A : I → I → ℝ) (g : I → C) (k : C) : ℝ :=
  (∑ i ∈ fiber g k, rowMean A g i) / count g k

def dual (A : I → I → ℝ) (g : I → C) (s : ℝ) (i : I) : ℝ :=
  rowMean A g i - blockMean A g (g i) / 2 + s / count g (g i)

theorem dual_sum (A : I → I → ℝ) (hg : Function.Surjective g) (s : ℝ) (k : C) :
    ∑ j ∈ fiber g k, dual A g s j = count g k * (blockMean A g k / 2) + s := by
  have hp := count_pos hg k
  calc
    _ = ∑ j ∈ fiber g k, (rowMean A g j - blockMean A g k / 2 + s / count g k) :=
      sum_congr rfl fun j hj => by rw [dual, mem_fiber.mp hj]
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_constant, sum_constant, blockMean]
      field_simp
      ring

variable [DecidableEq I]

theorem slack_sum (A : I → I → ℝ) (hg : Function.Surjective g) (s : ℝ) (i : I) :
    ∑ j ∈ fiber g (g i), slack A (dual A g s) (-2 * s) i j = 0 := by
  have hp := count_pos hg (g i)
  simp only [slack, sum_sub_distrib, sum_add_distrib]
  rw [sum_constant, dual_sum A hg, sum_ite_eq, if_pos (mem_fiber.mpr rfl), dual, rowMean]
  field_simp
  ring

theorem slack_cross (A : I → I → ℝ) (hg : Function.Surjective g) :
    ∃ s : ℝ, ∀ i j, g i ≠ g j → 0 < slack A (dual A g s) (-2 * s) i j := by
  have hev : ∀ᶠ s : ℝ in atTop, ∀ i j,
      (A i j - dual A g 0 i - dual A g 0 j) /
        ((count g (g i))⁻¹ + (count g (g j))⁻¹) < s := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  obtain ⟨s, hs⟩ := hev.exists
  refine ⟨s, fun i j hij => ?_⟩
  have hne : i ≠ j := fun e => hij (congrArg g e)
  have hb := (div_lt_iff₀ (add_pos (inv_pos.mpr (count_pos hg _))
    (inv_pos.mpr (count_pos hg _)))).mp (hs i j)
  rw [slack, if_neg hne]
  simp only [dual, add_zero, div_eq_mul_inv] at hb ⊢
  linarith

omit [DecidableEq I] in
theorem apply_factor (S : I → I → ℝ) (g : I → C) (f : R → C) (i : I) (a : R) :
    applyLeft S (factor g f) i a =
      (∑ j ∈ fiber g (f a), S i j) * weight g f (f a) := by
  simp [applyLeft, factor, fiber, mul_ite, sum_mul, sum_filter]

/-- Strict complementarity holds at all the zeros of the factor. -/
theorem multipliers (A : I → I → ℝ) (hg : Function.Surjective g) (hf : Function.Surjective f) :
    ∃ (y : I → ℝ) (t : ℝ),
      let S := slack A y t
      let M := applyLeft S (factor g f)
      (∀ i, ∑ j ∈ fiber g (g i), S i j = 0) ∧
      (∀ i a, g i = f a → M i a = 0) ∧ (∀ i a, g i ≠ f a → 0 < M i a) := by
  obtain ⟨s, hs⟩ := slack_cross A hg
  refine ⟨dual A g s, -2 * s, slack_sum A hg s, ?_, ?_⟩
  · intro i a ha
    rw [apply_factor, ← ha, slack_sum A hg, zero_mul]
  · intro i a ha
    rw [apply_factor]
    refine mul_pos (sum_pos ?_ ?_) (weight_pos hg hf _)
    · intro j hj
      exact hs i j (by rwa [mem_fiber.mp hj])
    · obtain ⟨j, hj⟩ := hg (f a)
      exact ⟨j, mem_fiber.mpr hj⟩

end KMeans
