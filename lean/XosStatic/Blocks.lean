import XosStatic.Expensive

/-! A uniform upper bound over all static prices and all online tie breaking. -/
noncomputable section
open Finset
namespace XosStatic.Terms

variable {q : Terms} {J D : Type} [DecidableEq J] [DecidableEq D]
  [Fintype J] [Fintype D] [Nonempty D]
  {p : J × D → ℝ} {A L H : Finset (J × D)} {z : J → D} {t : ℕ} {w : ℝ}

/-- Only the double-value clause can monetize items priced above one. -/
theorem affordable_run (run : Runs (q.market J D) p t A w) :
    w ≤ ((affordable p A).card : ℝ) + 2 * t * q.r := by
  induction t generalizing A w with
  | zero => rw [runs_zero] at run; simp [run]
  | succ t ih =>
    rw [runs_succ] at run
    obtain ⟨L, H, W, hL, hH, hW, rfl⟩ := run
    apply avg_le
    intro z
    change q.low L + q.high z (H z) + W z ≤ _
    rw [Nat.cast_succ]
    have h1 := affordable_split hL.1 (low_affordable (q := q) hL)
    have ht := ih (hW z)
    by_cases he : q.high z (H z) = (H z).card
    · have h2 := affordable_split (hH z).1 (bulk_price (hH z) he)
      linarith [q.low_size L, Nat.cast_nonneg (α := ℝ) q.r]
    · have hm : ((affordable p ((A \ L) \ H z)).card : ℝ) ≤ (affordable p (A \ L)).card := by
        exact_mod_cast card_le_card (affordable_mono p sdiff_subset)
      linarith [q.low_size L, (q.high_other he).1]

/-- With insufficient surplus to compete for r favourites, choosing the
additive clause reveals a large deficit in affordable inventory. -/
theorem small_bulk (hh : Demand (q.high z) p (A \ L) H)
    (he : q.high z H = H.card) (hu : (H.card : ℝ) - (∑ i ∈ H, p i) < q.r)
    (tail : Runs (q.market J D) p t ((A \ L) \ H) w) :
    q.low L + q.high z H + w ≤
      (Fintype.card (J × D) : ℝ) - Fintype.card J + q.r + 3 * (t + 1 : ℝ) * q.r := by
  have ht := affordable_run tail
  have hc := scarce hh he hu
  have hsplit := affordable_split hh.1 (bulk_price hh he)
  have htr : (0 : ℝ) ≤ t * (q.r : ℝ) := by positivity
  linarith [q.low_le L, Nat.cast_nonneg (α := ℝ) q.r]

omit [DecidableEq J] [DecidableEq D] in
theorem rows_le_items : (Fintype.card J : ℝ) ≤ Fintype.card (J × D) := by
  rw [Fintype.card_prod]
  exact_mod_cast Nat.le_mul_of_pos_right (Fintype.card J) Fintype.card_pos

/-- Once surplus is limited, either a block earns at most 3r and preserves
the invariant, or affordability already limits the entire continuation. -/
theorem limited_run (hs : q.Small J D) (hr : 0 < q.r) (ha : q.Limited p A)
    (run : Runs (q.market J D) p t A w) :
    w ≤ (Fintype.card (J × D) : ℝ) - Fintype.card J + q.r + 3 * t * q.r := by
  induction t generalizing A w with
  | zero =>
    rw [runs_zero] at run
    rw [run, Nat.cast_zero]
    linarith [rows_le_items (J := J) (D := D), Nat.cast_nonneg (α := ℝ) q.r]
  | succ t ih =>
    rw [runs_succ] at run
    obtain ⟨L, H, W, hL, hH, hW, rfl⟩ := run
    rw [Nat.cast_succ]
    apply avg_le
    intro z
    change q.low L + q.high z (H z) + W z ≤ _
    by_cases he : q.high z (H z) = (H z).card
    · exact small_bulk (hH z) he (strict_after_low hs hr ha hL _ (hH z).1) (hW z)
    · have ht := ih (limited_after (hH z)) (hW z)
      linarith [q.low_le L, (q.high_other he).1]

/-- If the first buyer fills its quota and the next takes a bulk bundle,
the first buyer's discount is lost. Future buyers face prices at least one. -/
theorem full_bulk (hr : 0 < q.r) (hl : Demand q.low p A L)
    (hh : Demand (q.high z) p (A \ L) H) (he : q.high z H = H.card)
    (hf : q.r ≤ L.card) (tail : Runs (q.market J D) p t ((A \ L) \ H) w)
    (ht : 2 * t ≤ Fintype.card D) :
    q.low L + q.high z H + w ≤
      (Fintype.card (J × D) : ℝ) - q.δ * q.r + (t + 1 : ℝ) * Fintype.card D := by
  have hu := expensive_total hr (bulk_remainder hh he) tail ht
  have hl' : ((A \ L).card : ℝ) + L.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hl.1
  have hh' : (((A \ L) \ H).card : ℝ) + H.card = (A \ L).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hh.1
  have ha : (A.card : ℝ) ≤ Fintype.card (J × D) := by exact_mod_cast card_le_univ A
  linarith [q.low_loss hf, Nat.cast_nonneg (α := ℝ) (Fintype.card D)]

/-- The initial block has three cases. A non-bulk purchase starts the
limited-surplus induction. A bulk purchase either exposes scarcity or
follows a full discounted purchase. -/
theorem static_bound (hs : q.Small J D) (hr : 0 < q.r)
    (hj : (3 * (t : ℝ) + 2) * q.r ≤ Fintype.card J) (hd : 2 * t ≤ Fintype.card D)
    (run : Runs (q.market J D) p t A w) :
    w ≤ (Fintype.card (J × D) : ℝ) - q.δ * q.r + t * Fintype.card D := by
  have hδ : q.δ * q.r ≤ (q.r : ℝ) := mul_le_of_le_one_left (by positivity) q.lt_one.le
  have ht : (0 : ℝ) ≤ t * (Fintype.card D : ℝ) := by positivity
  have hweak : (Fintype.card (J × D) : ℝ) - Fintype.card J + q.r + 3 * t * q.r ≤
      (Fintype.card (J × D) : ℝ) - q.δ * q.r + t * Fintype.card D := by linarith
  cases t with
  | zero =>
    apply le_trans _ hweak
    rw [runs_zero] at run
    rw [run, Nat.cast_zero]
    linarith [rows_le_items (J := J) (D := D), Nat.cast_nonneg (α := ℝ) q.r]
  | succ t =>
    rw [runs_succ] at run
    obtain ⟨L, H, W, hL, hH, hW, rfl⟩ := run
    rw [Nat.cast_succ] at hweak ⊢
    apply avg_le
    intro z
    change q.low L + q.high z (H z) + W z ≤ _
    by_cases he : q.high z (H z) = (H z).card
    · by_cases hf : q.r ≤ L.card
      · exact full_bulk hr hL (hH z) he hf (hW z) (by omega)
      · have hprice := low_unfilled (q := q) hL (lt_of_not_ge hf)
        exact (small_bulk (hH z) he (small_surplus hs hprice _ (hH z).1) (hW z)).trans hweak
    · have hu := limited_run hs hr (limited_after (hH z)) (hW z)
      apply le_trans _ hweak
      linarith [q.low_le L, (q.high_other he).1]

end XosStatic.Terms
