import KMeans.Distance

/-! A strictly positive candidate for the log-barrier problem with K = 2,
r = 5 and n = 5 b². Its row pattern is a permutation of (6,1,1,1,1)/(10b).
The pattern classes are independent of the planted labels. -/
noncomputable section
open Finset
namespace KMeans.Barrier

variable {I R P : Type*} [Fintype I] [Fintype R] [DecidableEq R]
  {g : I → R} {b : ℝ}

structure Five (g : I → R) (b : ℝ) : Prop where
  width : Fintype.card R = 5
  pos : 0 < b
  balance : ∀ a, count g a = b ^ 2

def point (g : I → R) (b : ℝ) (i : I) (a : R) : ℝ :=
  if g i = a then 3 / (5 * b) else 1 / (10 * b)

theorem Five.rows (h : Five g b) : (Fintype.card I : ℝ) = 5 * b ^ 2 := by
  calc
    _ = ∑ _i : I, (1 : ℝ) := by simp
    _ = ∑ _a : R, b ^ 2 := by
      rw [← sum_fiberwise univ g (fun _ => (1 : ℝ))]
      exact sum_congr rfl fun a _ => by rw [← h.balance a]; simp [count, fiber]
    _ = _ := by simp [h.width]

theorem Five.positive (h : Five g b) (i : I) (a : R) : 0 < point g b i a := by
  have hb := h.pos
  unfold point
  split <;> positivity

omit [Fintype I] [Fintype R] in
theorem point_add (g : I → R) {b : ℝ} (hb : 0 < b) (i : I) (a : R) :
    point g b i a = 1 / (10 * b) + if g i = a then 1 / (2 * b) else 0 := by
  unfold point
  split
  · field_simp; ring
  · ring

theorem Five.rowSum (h : Five g b) (i : I) : ∑ a, point g b i a = 1 / b := by
  have hb := h.pos
  simp only [point_add g hb, sum_add_distrib, sum_const, card_univ, h.width,
    nsmul_eq_mul, sum_ite_eq, mem_univ, if_true]
  norm_num
  field_simp
  ring

theorem Five.colSum (h : Five g b) (a : R) : ∑ i, point g b i a = b := by
  have hb := h.pos
  simp only [point_add g hb, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, h.rows]
  rw [← sum_filter, show univ.filter (fun i => g i = a) = fiber g a from rfl,
    sum_constant, h.balance]
  field_simp
  ring

theorem Five.entry (h : Five g b) (i j : I) :
    gram (point g b) i j = 3 / (20 * b ^ 2) + part g i j / 4 := by
  have hb := h.pos
  have hh (a : R) : point g b i a * point g b j a =
      1 / (10 * b) * point g b j a + if g i = a then 1 / (2 * b) * point g b j a else 0 := by
    conv_lhs => rw [point_add g hb i a]
    rw [add_mul, ite_mul, zero_mul]
  simp only [gram, hh, sum_add_distrib, ← mul_sum, h.rowSum, sum_ite_eq, mem_univ, if_true]
  rw [part, h.balance, point]
  split <;> field_simp <;> ring

theorem Five.diag (h : Five g b) (i : I) :
    gram (point g b) i i = 2 / (5 * b ^ 2) := by
  have hb := h.pos
  rw [h.entry, part, if_pos rfl, h.balance]
  field_simp
  ring

theorem Five.feasible (h : Five g b) : Feasible 2 (point g b) := by
  have hb := h.pos
  refine ⟨fun i a => (h.positive i a).le, fun i => ?_, ?_⟩
  · unfold gram
    rw [sum_comm]
    simp only [← mul_sum, h.colSum, ← sum_mul, h.rowSum]
    field_simp
  · simp only [h.diag, sum_const, card_univ, nsmul_eq_mul, h.rows]
    norm_num
    field_simp

theorem Five.rowSquares (h : Five g b) (i : I) :
    ∑ j, gram (point g b) i j ^ 2 = 1 / (4 * b ^ 2) := by
  have hb := h.pos
  have hs : ∑ j, part g i j * gram (point g b) i j = 2 / (5 * b ^ 2) := by
    calc
      _ = ∑ _j ∈ fiber g (g i), (b ^ 2)⁻¹ * (2 / (5 * b ^ 2)) := by
        unfold fiber
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases e : g j = g i
        · rw [h.entry, part, if_pos e, if_pos e, h.balance]
          field_simp
          ring
        · rw [part, if_neg e, if_neg e, zero_mul]
      _ = _ := by rw [sum_constant, h.balance]; field_simp
  have hx (j : I) : gram (point g b) i j ^ 2 =
      3 / (20 * b ^ 2) * gram (point g b) i j +
        (1 / 4) * (part g i j * gram (point g b) i j) := by
    rw [h.entry]
    ring
  simp only [hx, sum_add_distrib, ← mul_sum, h.feasible.row, hs]
  field_simp
  ring

/-- A uniform distance bound, even if the two planted classes are unbalanced. -/
theorem Five.far [Fintype P] [DecidableEq P] (h : Five g b) {p : I → P}
    (hp : Function.Surjective p) (hc : Fintype.card P = 2) :
    3 / 4 ≤ distSq (gram (point g b)) (part p) := by
  have hb := h.pos
  have hr (i : I) : ∑ j, part g i j * part p i j ≤ part p i i := by
    have hg : Function.Surjective g := by
      intro a
      have hpos : 0 < count g a := by rw [h.balance]; positivity
      obtain ⟨j, hj⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
      exact ⟨j, mem_fiber.mp hj⟩
    simpa only [mul_comm] using row_overlap hp hg i
  have hd (i : I) :
      1 / (4 * b ^ 2) + part p i i - 2 * (3 / (20 * b ^ 2) + 1 / 4 * part p i i) ≤
        ∑ j, (gram (point g b) i j - part p i j) ^ 2 := by
    have hh (j : I) : (gram (point g b) i j - part p i j) ^ 2 =
        gram (point g b) i j ^ 2 + part p i j ^ 2 -
        2 * (3 / (20 * b ^ 2) * part p i j + 1 / 4 * (part g i j * part p i j)) := by
      rw [h.entry]; ring
    simp only [hh, sum_sub_distrib, sum_add_distrib, ← mul_sum, h.rowSquares, part_sq hp,
      part_row hp]
    linarith [hr i]
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hd i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, part_trace hp, hc, sum_const,
    card_univ, nsmul_eq_mul, h.rows]
  norm_num
  field_simp
  nlinarith [sq_nonneg b]

end KMeans.Barrier
