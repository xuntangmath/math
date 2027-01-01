import KMeans.Multipliers

/-! On the critical cone, every column is constant on its support.
Thus the Lagrangian quadratic form vanishes. -/
noncomputable section
open Finset
namespace KMeans

variable {I R C : Type*} [Fintype I] [Fintype R] [DecidableEq C]
  {g : I → C} {f : R → C} {H : I → R → ℝ}

theorem one_column_row (ht : Tangent (factor g f) H)
    (hs : ∀ i a, g i ≠ f a → H i a = 0) {a : R} (ha : fiber f (f a) = {a})
    {i : I} (hi : g i = f a) :
    H i a * (∑ j, factor g f j a) + weight g f (f a) * (∑ j, H j a) = 0 := by
  have hr := ht.row i
  unfold rowDiff at hr
  rw [sum_comm, sum_eq_single a] at hr
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, show factor g f i a = weight g f (f a)
      from if_pos hi] at hr
    exact hr
  · intro b _ hne
    have hb : g i ≠ f b := by
      intro he
      have hm : b ∈ fiber f (f a) := mem_fiber.mpr (he.symm.trans hi)
      exact hne (mem_singleton.mp (ha ▸ hm : b ∈ ({a} : Finset R)))
    simp [hs i b hb, show factor g f i b = 0 from if_neg hb]
  · simp

theorem constant_on_support (hg : Function.Surjective g) (hf : Function.Surjective f)
    (hr : Rigid g f) (ht : Tangent (factor g f) H)
    (hs : ∀ i a, g i ≠ f a → H i a = 0) (a : R) (i j : I)
    (hi : g i = f a) (hj : g j = f a) : H i a = H j a := by
  rcases hr (f a) with ⟨u, hu⟩ | ⟨b, hb⟩
  · have hi' : i ∈ fiber g (f a) := mem_fiber.mpr hi
    have hj' : j ∈ fiber g (f a) := mem_fiber.mpr hj
    rw [hu, mem_singleton] at hi' hj'
    rw [hi', hj']
  · have he : a ∈ fiber f (f a) := mem_fiber.mpr rfl
    rw [hb, mem_singleton] at he
    subst b
    have hp : 0 < ∑ u, factor g f u a := by
      apply sum_pos'
      · intro u _
        unfold factor
        split
        · exact (weight_pos hg hf _).le
        · exact le_rfl
      · exact ⟨i, mem_univ _, by rw [factor, if_pos hi]; exact weight_pos hg hf _⟩
    apply mul_right_cancel₀ hp.ne'
    exact add_right_cancel ((one_column_row ht hs hb hi).trans
      (one_column_row ht hs hb hj).symm)

theorem curvature_zero (hg : Function.Surjective g) (hf : Function.Surjective f)
    (hr : Rigid g f) (ht : Tangent (factor g f) H)
    (hs : ∀ i a, g i ≠ f a → H i a = 0)
    {S : I → I → ℝ} (hS : ∀ i, ∑ j ∈ fiber g (g i), S i j = 0) :
    pairing (applyLeft S H) H = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun a _ => ?_
  by_cases hi : g i = f a
  · have hh (j : I) : H j a = if g j = g i then H i a else 0 := by
      split
      next he => exact constant_on_support hg hf hr ht hs a j i (he.trans hi) hi
      next he => exact hs j a (by rwa [← hi])
    have hz : applyLeft S H i a = (∑ j ∈ fiber g (g i), S i j) * H i a := by
      unfold applyLeft
      simp only [fiber, sum_mul, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [hh j, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [hz, hS, zero_mul, zero_mul]
  · rw [hs i a hi, mul_zero]

/-- A distribution-free obstruction, for every symmetric cost matrix.
In particular it applies to the Gram matrix of any data. -/
theorem rigid_sosp [Fintype C] [DecidableEq I] (A : I → I → ℝ)
    (hg : Function.Surjective g) (hf : Function.Surjective f) (hr : Rigid g f) :
    SOSP (Fintype.card C) A (factor g f) := by
  obtain ⟨y, t, hS, hon, hoff⟩ := multipliers A hg hf
  have hp : ∀ i a, 0 ≤ applyLeft (slack A y t) (factor g f) i a := by
    intro i a
    by_cases hi : g i = f a
    · exact (hon i a hi).ge
    · exact (hoff i a hi).le
  have hc : ∀ i a, applyLeft (slack A y t) (factor g f) i a * factor g f i a = 0 := by
    intro i a
    by_cases hi : g i = f a
    · rw [hon i a hi, zero_mul]
    · rw [factor, if_neg hi, mul_zero]
  refine ⟨feasible_factor hg hf, y, t, hp, hc, fun H h => ?_⟩
  have hs := critical_zero A y t hp hc h
  exact (curvature_zero hg hf hr h.toTangent
    (fun i a hi => hs i a (hoff i a hi)) hS).ge

end KMeans
