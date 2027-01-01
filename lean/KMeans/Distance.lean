import KMeans.Partition

/-! Quantitative distance from a balanced planting, in the matrix variable. -/
noncomputable section
open Finset
namespace KMeans

variable {I C P B : Type*} [Fintype I] [DecidableEq C] [DecidableEq P] [DecidableEq B]
  {g : I → C} {p : I → P}

def distSq (Z W : I → I → ℝ) : ℝ := ∑ i, ∑ j, (Z i j - W i j) ^ 2

theorem part_sq (hg : Function.Surjective g) (i : I) :
    ∑ j, part g i j ^ 2 = part g i i := by
  calc
    _ = ∑ j, part g i i * part g i j := by
      refine sum_congr rfl fun j _ => ?_
      by_cases e : g j = g i <;> simp [part, e, sq]
    _ = _ := by rw [← mul_sum, part_row hg, mul_one]

theorem part_distance [Fintype C] [Fintype P] (hg : Function.Surjective g)
    (hp : Function.Surjective p) :
    distSq (part g) (part p) = (Fintype.card C : ℝ) + Fintype.card P -
      2 * pairing (part g) (part p) := by
  have hh (i : I) : (∑ j, (part g i j - part p i j) ^ 2) =
      part g i i + part p i i - 2 * ∑ j, part g i j * part p i j := by
    rw [← part_sq hg i, ← part_sq hp i, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [distSq, hh, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    part_trace hg, part_trace hp, pairing]

theorem row_overlap (hg : Function.Surjective g) (hp : Function.Surjective p) (i : I) :
    ∑ j, part g i j * part p i j ≤ part g i i := by
  calc
    _ ≤ ∑ j, part g i i * part p i j := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ ?_
      · by_cases h : g j = g i
        · simp [part, h]
        · simpa [part, h] using (inv_pos.mpr (count_pos hg (g i))).le
      · unfold part
        split
        · exact (inv_pos.mpr (count_pos hp _)).le
        · exact le_rfl
    _ = _ := by rw [← mul_sum, part_row hp, mul_one]

theorem overlap_block_le (hg : Function.Surjective g) (hp : Function.Surjective p) (k : C) :
    ∑ i ∈ fiber g k, ∑ j, part g i j * part p i j ≤ 1 := by
  calc
    _ ≤ ∑ _i ∈ fiber g k, (count g k)⁻¹ := by
      refine sum_le_sum fun i hi => ?_
      simpa [part, mem_fiber.mp hi] using row_overlap hg hp i
    _ = 1 := by rw [sum_constant, mul_inv_cancel₀ (count_pos hg k).ne']

theorem overlap_singleton {k : C} {u : I} (hu : fiber g k = {u}) :
    ∑ i ∈ fiber g k, ∑ j, part g i j * part p i j = (count p (p u))⁻¹ := by
  have hu' : g u = k := mem_fiber.mp (hu.symm ▸ mem_singleton_self u : u ∈ fiber g k)
  rw [hu, sum_singleton, sum_eq_single u]
  · simp [part, hu', count, hu]
  · intro j _ hj
    have hne : g j ≠ g u := by
      intro h
      have hm : j ∈ fiber g k := mem_fiber.mpr (h.trans hu')
      rw [hu, mem_singleton] at hm
      exact hj hm
    simp [part, hne]
  · simp

theorem far_from_balanced [Fintype B] [Fintype P] {q : I → Option B}
    (hq : Function.Surjective q) (hs : ∀ b, ∃ i, fiber q (some b) = {i})
    (hp : Function.Surjective p) (hc : Fintype.card P = Fintype.card B + 1)
    {m : ℝ} (hm : ∀ k, count p k = m) :
    2 * (Fintype.card B : ℝ) * (1 - m⁻¹) ≤ distSq (part q) (part p) := by
  have ho : pairing (part q) (part p) ≤ 1 + Fintype.card B * m⁻¹ := by
    unfold pairing
    rw [← sum_fiberwise univ q (fun i => ∑ j, part q i j * part p i j), Fintype.sum_option]
    refine add_le_add (overlap_block_le hq hp none) (le_of_eq ?_)
    calc
      _ = ∑ _b : B, m⁻¹ := by
        refine sum_congr rfl fun b _ => ?_
        obtain ⟨i, hi⟩ := hs b
        exact (overlap_singleton (p := p) hi).trans (by rw [hm])
      _ = (Fintype.card B : ℝ) * m⁻¹ := by simp
  rw [part_distance hq hp, hc, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  linarith

end KMeans
