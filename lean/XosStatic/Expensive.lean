import XosStatic.Demand

/-! When all remaining prices are at least one, a bulk purchase is possible
only when the favourites miss all items priced at one. This allows even
ties that assign an entire zero-surplus bundle to the buyer. -/
noncomputable section
open Finset
namespace XosStatic.Terms

variable {q : Terms} {J D : Type} [DecidableEq J] [DecidableEq D]
variable {p : J × D → ℝ} {A T : Finset (J × D)} {z : J → D}

omit [DecidableEq J] in
theorem no_hit_of_bulk (hr : 0 < q.r) (hp : ∀ i ∈ A, 1 ≤ p i)
    (h : Demand (q.high z) p A T) (he : q.high z T = T.card) :
    hits z (affordable p A) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hiC, hzi⟩ := mem_filter.mp hi
  obtain ⟨hiA, hpi⟩ := mem_filter.mp hiC
  have hcost : (∑ _i ∈ T, (1 : ℝ)) ≤ ∑ i ∈ T, p i := sum_le_sum fun j hj => hp j (h.1 hj)
  rw [sum_const, nsmul_eq_mul, mul_one] at hcost
  have hd := h.2 _ (singleton_subset_iff.mpr hiA)
  have heq : hits z {i} = {i} := by simp [hits, hzi]
  have hone : 1 ≤ q.r := hr
  rw [he, high, heq, card_singleton, min_eq_right hone, Nat.cast_one, sum_singleton] at hd
  linarith [le_max_right (1 : ℝ) (2 * 1)]

variable [Fintype J] [Fintype D] [Nonempty D]

def allowance (A : Finset (J × D)) : ℝ :=
  2 * ((A.card : ℝ) / Fintype.card D) + Fintype.card D

omit [DecidableEq J] [DecidableEq D] [Fintype J] in
theorem allowance_mono (hs : T ⊆ A) : allowance T ≤ allowance A := by
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hs) (by positivity)

theorem expensive_step (hr : 0 < q.r) (hp : ∀ i ∈ A, 1 ≤ p i)
    {H : (J → D) → Finset (J × D)} (hd : ∀ z, Demand (q.high z) p A (H z)) :
    avg (fun z => q.high z (H z)) ≤ allowance A := by
  let C := affordable p A
  calc
    _ ≤ avg (fun z => 2 * ((hits z A).card : ℝ) +
        (if hits z C = ∅ then (C.card : ℝ) else 0)) := by
      apply avg_mono
      intro z
      by_cases he : q.high z (H z) = (H z).card
      · have he' : hits z C = ∅ := no_hit_of_bulk hr hp (hd z) he
        have hs : H z ⊆ C := fun i hi => mem_filter.mpr
          ⟨(hd z).1 hi, bulk_price (hd z) he i hi⟩
        rw [he, if_pos he']
        exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast card_le_card hs)
      · have hu := (q.high_other he).2
        have hh : ((hits z (H z)).card : ℝ) ≤ (hits z A).card := by
          exact_mod_cast card_le_card (hits_mono z (hd z).1)
        exact le_add_of_le_of_nonneg (by linarith) (by split <;> positivity)
    _ ≤ allowance A := by
      rw [avg_add, avg_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (avg_hits A) (by norm_num)) (avg_miss C)

/-- The bound is uniform over the policy and over the prior history. -/
theorem expensive_run (hr : 0 < q.r) (hp : ∀ i ∈ A, 1 ≤ p i)
    {t : ℕ} {w : ℝ} (run : Runs (q.market J D) p t A w) :
    w ≤ t * allowance A := by
  induction t generalizing A w with
  | zero => rw [runs_zero] at run; simp [run]
  | succ t ih =>
    rw [runs_succ] at run
    obtain ⟨L, H, W, hL, hH, hW, rfl⟩ := run
    have e : L = ∅ := low_empty hL hp
    subst L
    simp only [sdiff_empty] at hH hW
    change avg (fun z => q.low ∅ + q.high z (H z) + W z) ≤ _
    have h0 : q.low (∅ : Finset (J × D)) = 0 := by simp [low]
    simp only [h0, zero_add, avg_add, Nat.cast_succ]
    have htail : avg W ≤ t * allowance A := by
      apply avg_le
      intro z
      have hsub : A \ H z ⊆ A := sdiff_subset
      exact (ih (fun i hi => hp i (hsub hi)) (hW z)).trans
        (mul_le_mul_of_nonneg_left (allowance_mono hsub) (by positivity))
    linarith [expensive_step hr hp (H := H) hH]

theorem expensive_total (hr : 0 < q.r) (hp : ∀ i ∈ A, 1 ≤ p i)
    {t : ℕ} {w : ℝ} (run : Runs (q.market J D) p t A w)
    (ht : 2 * t ≤ Fintype.card D) :
    w ≤ (A.card : ℝ) + t * (Fintype.card D : ℝ) := by
  have hu := expensive_run hr hp run
  have hd : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have ht' : 2 * (t : ℝ) ≤ Fintype.card D := by exact_mod_cast ht
  have hx := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (A.card : ℝ) / Fintype.card D by positivity)
  rw [mul_div_cancel₀ _ hd.ne'] at hx
  unfold allowance at hu
  linarith

end XosStatic.Terms
