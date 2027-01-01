import XosStatic.Values

/-! Independent checks on the benchmark and the scale of the gap.
On a sufficiently large grid the optimum is exactly the item count.
A feasible single block at a positive static price loses only δr. -/
noncomputable section
open Finset
namespace XosStatic.Terms

variable (q : Terms) {J D : Type} [DecidableEq J] [DecidableEq D]
    [Fintype J] [Fintype D] [Nonempty D]

theorem opt_eq (hm : 3 * (q.r : ℝ) ≤ Fintype.card (J × D)) :
    opt (q.market J D) = Fintype.card (J × D) := by
  apply le_antisymm _ q.opt_lower
  apply avg_le
  intro z
  apply sup'_le
  rintro ⟨L, H⟩ h
  have hd : Disjoint L H := (mem_filter.mp h).2
  change q.low L + q.high z H ≤ _
  by_cases he : q.high z H = H.card
  · have hc : (L.card : ℝ) + H.card ≤ Fintype.card (J × D) := by
      exact_mod_cast (card_union_of_disjoint hd).symm.le.trans (card_le_univ _)
    linarith [q.low_size L]
  · linarith [q.low_le L, (q.high_other he).1]

/-- As a check on the size of the upper bound, half the first buyer's unit
value as a uniform price permits welfare m - δr in a single block. -/
theorem attainable (hm : 5 * (q.r : ℝ) ≤ Fintype.card (J × D)) :
    Runs (q.market J D) (fun _ => (1 - q.δ) / 2) 1 univ
      ((Fintype.card (J × D) : ℝ) - q.δ * q.r) := by
  have hr : q.r ≤ (univ : Finset (J × D)).card := by
    rw [card_univ]
    exact_mod_cast (show (q.r : ℝ) ≤ Fintype.card (J × D) by
      linarith [Nat.cast_nonneg (α := ℝ) q.r])
  obtain ⟨L, hL, he⟩ := exists_subset_card_eq hr
  let H := (univ : Finset (J × D)) \ L
  have hc : (H.card : ℝ) + q.r = Fintype.card (J × D) := by
    have := card_sdiff_add_card_eq_card hL
    rw [card_univ, he] at this
    exact_mod_cast this
  have hv : q.low L = (1 - q.δ) * q.r := by rw [low, he, min_self]
  have hbig : ∀ z : J → D, q.high z H = H.card := by
    intro z
    by_contra hn
    linarith [(q.high_other hn).1, q.high_base z H, Nat.cast_nonneg (α := ℝ) q.r,
      lt_of_le_of_ne (q.high_base z H) (Ne.symm hn)]
  rw [runs_succ]
  refine ⟨L, fun _ => H, fun _ => 0, ⟨hL, ?_⟩, ?_, fun _ => by rw [runs_zero], ?_⟩
  · intro S _
    change q.low S - _ ≤ q.low L - _
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hv, he]
    have hm1 : q.low S ≤ (1 - q.δ) * q.r :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left _ _) (sub_nonneg.mpr q.lt_one.le)
    linarith [q.low_le_size S]
  · intro z
    refine ⟨Subset.rfl, ?_⟩
    intro S hS
    change q.high z S - _ ≤ q.high z H - _
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hbig]
    by_cases hs : q.high z S = S.card
    · have hu : (S.card : ℝ) ≤ H.card := by exact_mod_cast card_le_card hS
      linarith [mul_le_mul_of_nonneg_right hu q.pos.le]
    · have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sub_nonneg.mpr q.lt_one.le)
      have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) H.card) q.pos.le
      linarith [(q.high_other hs).1]
  · change _ = avg (fun z => q.low L + q.high z H + 0)
    simp only [hv, hbig, add_zero, avg_const]
    linarith

end XosStatic.Terms
