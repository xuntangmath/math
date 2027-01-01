import KMeans.Model

/-! A cluster may use several columns. Each column assigned to cluster k
has the same weight on its rows. The Gram matrix is independent of the number
of copies of each column. -/
noncomputable section
open Finset
namespace KMeans

variable {I R C : Type*} [Fintype I] [Fintype R] [DecidableEq C]

def fiber (g : I → C) (k : C) : Finset I := univ.filter fun i => g i = k

@[simp] theorem mem_fiber {g : I → C} {k : C} {i : I} : i ∈ fiber g k ↔ g i = k := by
  simp [fiber]

def count (g : I → C) (k : C) : ℝ := (fiber g k).card

theorem count_pos {g : I → C} (hg : Function.Surjective g) (k : C) : 0 < count g k := by
  obtain ⟨i, hi⟩ := hg k
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_fiber.mpr hi⟩)

theorem sum_constant (g : I → C) (k : C) (b : ℝ) :
    (∑ _i ∈ fiber g k, b) = count g k * b := by
  simp [count]

def weight (g : I → C) (f : R → C) (k : C) : ℝ :=
  (Real.sqrt (count g k * count f k))⁻¹

def factor (g : I → C) (f : R → C) (i : I) (a : R) : ℝ :=
  if g i = f a then weight g f (f a) else 0

/-- Normalized partition matrix. -/
def part (g : I → C) (i j : I) : ℝ :=
  if g j = g i then (count g (g i))⁻¹ else 0

variable {g : I → C} {f : R → C}

theorem weight_pos (hg : Function.Surjective g) (hf : Function.Surjective f) (k : C) :
    0 < weight g f k :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (count_pos hg k) (count_pos hf k)))

theorem gram_factor (hg : Function.Surjective g) (hf : Function.Surjective f) :
    gram (factor g f) = part g := by
  funext i j
  by_cases he : g j = g i
  · have hg' := count_pos hg (g i)
    have hf' := count_pos hf (g i)
    calc
      _ = ∑ a ∈ fiber f (g i), weight g f (g i) ^ 2 := by
        unfold gram fiber
        rw [sum_filter]
        refine sum_congr rfl fun a _ => ?_
        by_cases ha : f a = g i
        · simp [factor, he, ha, sq]
        · simp [factor, he, ha, Ne.symm ha]
      _ = _ := by
        rw [sum_constant, part, if_pos he, weight, inv_pow,
          Real.sq_sqrt (mul_pos hg' hf').le]
        field_simp
  · rw [part, if_neg he]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : g i = f a
    · simp [factor, ← ha, he]
    · simp [factor, ha]

theorem part_row (hg : Function.Surjective g) (i : I) : ∑ j, part g i j = 1 := by
  simp only [part, ← sum_filter]
  rw [show univ.filter (fun j => g j = g i) = fiber g (g i) from rfl,
      sum_constant, mul_inv_cancel₀ (count_pos hg _).ne']

theorem part_trace [Fintype C] (hg : Function.Surjective g) :
    ∑ i, part g i i = (Fintype.card C : ℝ) := by
  rw [← sum_fiberwise univ g (fun i => part g i i)]
  calc
    _ = ∑ _k : C, (1 : ℝ) := by
      refine sum_congr rfl fun k _ => ?_
      calc
        _ = ∑ _i ∈ fiber g k, (count g k)⁻¹ := by
          refine sum_congr rfl fun i hi => ?_
          simp [part, (mem_fiber.mp hi : g i = k)]
        _ = _ := by rw [sum_constant, mul_inv_cancel₀ (count_pos hg _).ne']
    _ = _ := by simp

theorem feasible_factor [Fintype C] (hg : Function.Surjective g) (hf : Function.Surjective f) :
    Feasible (Fintype.card C) (factor g f) := by
  constructor
  · intro i a
    unfold factor
    split
    · exact (weight_pos hg hf _).le
    · exact le_rfl
  · rw [gram_factor hg hf]
    exact part_row hg
  · rw [gram_factor hg hf]
    exact part_trace hg

/-- This structural criterion permits duplicated columns on singleton clusters. -/
def Rigid (g : I → C) (f : R → C) : Prop :=
  ∀ k, (∃ i, fiber g k = {i}) ∨ (∃ a, fiber f k = {a})

end KMeans
