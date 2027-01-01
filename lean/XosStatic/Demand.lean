import XosStatic.Values

/-! Consequences of utility maximization for a fixed, arbitrary price vector. -/
noncomputable section
open Finset
namespace XosStatic

variable {I : Type} {p : I → ℝ} {A T : Finset I}

def affordable (p : I → ℝ) (A : Finset I) : Finset I := A.filter fun i => p i ≤ 1

theorem affordable_mono (p : I → ℝ) {A T : Finset I} (h : T ⊆ A) :
    affordable p T ⊆ affordable p A := filter_subset_filter _ h

theorem affordable_split [DecidableEq I] (h : T ⊆ A) (hp : ∀ i ∈ T, p i ≤ 1) :
    ((affordable p (A \ T)).card : ℝ) + T.card = (affordable p A).card := by
  have he : affordable p (A \ T) = affordable p A \ T := by
    ext i
    simp only [affordable, mem_filter, mem_sdiff]
    tauto
  rw [he]
  exact_mod_cast card_sdiff_add_card_eq_card (show T ⊆ affordable p A from
    fun i hi => mem_filter.mpr ⟨h hi, hp i hi⟩)

theorem price_le_marginal [DecidableEq I] {v : Finset I → ℝ}
    (h : Demand v p A T) {i : I} (hi : i ∈ T) : p i ≤ v T - v (T.erase i) := by
  have h' := h.2 _ ((erase_subset i T).trans h.1)
  rw [← sum_erase_add T p hi] at h'
  linarith

namespace Terms
variable {q : Terms}

theorem low_price [DecidableEq I] (h : Demand q.low p A T) (i : I) (hi : i ∈ T) :
    p i ≤ 1 - q.δ := by
  have hm := price_le_marginal h hi
  have hc : min q.r T.card ≤ min q.r (T.erase i).card + 1 := by
    have := card_erase_add_one hi
    omega
  have hc' : ((min q.r T.card : ℕ) : ℝ) ≤ (min q.r (T.erase i).card : ℕ) + (1 : ℝ) := by
    exact_mod_cast hc
  unfold low at hm
  linarith [mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr q.lt_one.le)]

theorem low_affordable [DecidableEq I] (h : Demand q.low p A T) (i : I) (hi : i ∈ T) :
    p i ≤ 1 := (low_price h i hi).trans (sub_le_self _ q.pos.le)

theorem low_empty [DecidableEq I] (h : Demand q.low p A T) (hp : ∀ i ∈ A, 1 ≤ p i) :
    T = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  linarith [low_price h i hi, hp i (h.1 hi), q.pos]

theorem low_unfilled [DecidableEq I] (h : Demand q.low p A T) (hc : T.card < q.r) :
    ∀ i ∈ A \ T, 1 - q.δ ≤ p i := by
  intro i hi
  obtain ⟨hia, hit⟩ := mem_sdiff.mp hi
  have hh := h.2 _ (insert_subset hia h.1)
  rw [sum_insert hit, low, card_insert_of_notMem hit, min_eq_right hc,
    low, min_eq_right hc.le, Nat.cast_add, Nat.cast_one] at hh
  linarith

/-- Every available subbundle has additive surplus at most the quota. -/
def Limited (q : Terms) (p : I → ℝ) (A : Finset I) : Prop :=
  ∀ S ⊆ A, (S.card : ℝ) - (∑ i ∈ S, p i) ≤ q.r

variable {J D : Type} [DecidableEq J] [DecidableEq D]
variable {z : J → D} {P : J × D → ℝ} {B H : Finset (J × D)}

/-- Compare with adding any remaining S to the chosen bundle. -/
theorem residual (h : Demand (q.high z) P B H) {S : Finset (J × D)} (hs : S ⊆ B \ H) :
    (S.card : ℝ) - (∑ i ∈ S, P i) ≤ q.high z H - H.card := by
  have hdis : Disjoint H S := disjoint_sdiff.mono_right hs
  have hd := h.2 (H ∪ S) (union_subset h.1 (hs.trans sdiff_subset))
  have hv := q.high_base z (H ∪ S)
  rw [card_union_of_disjoint hdis, Nat.cast_add] at hv
  rw [sum_union hdis] at hd
  linarith

theorem limited_after (h : Demand (q.high z) P B H) : q.Limited P (B \ H) := by
  intro S hs
  exact (residual h hs).trans (by linarith [q.high_bonus z H])

theorem bulk_remainder (h : Demand (q.high z) P B H) (eq : q.high z H = H.card) :
    ∀ i ∈ B \ H, 1 ≤ P i := by
  intro i hi
  have hr := residual h (singleton_subset_iff.mpr hi)
  rw [card_singleton, Nat.cast_one, sum_singleton, eq] at hr
  linarith

theorem bulk_price (h : Demand (q.high z) P B H) (eq : q.high z H = H.card) :
    ∀ i ∈ H, P i ≤ 1 := by
  intro i hi
  have hc : ((H.erase i).card : ℝ) + 1 = H.card := by exact_mod_cast card_erase_add_one hi
  linarith [price_le_marginal h hi, q.high_base z (H.erase i)]

variable [Fintype J] [Fintype D]

omit [DecidableEq J] [DecidableEq D] in
theorem small_surplus (hs : q.Small J D) (hp : ∀ i ∈ B, 1 - q.δ ≤ P i)
    (S : Finset (J × D)) (hS : S ⊆ B) :
    (S.card : ℝ) - (∑ i ∈ S, P i) < q.r := by
  have hh : (∑ _ ∈ S, (1 - q.δ)) ≤ ∑ i ∈ S, P i := sum_le_sum fun i hi => hp i (hS hi)
  rw [sum_const, nsmul_eq_mul] at hh
  have hc : (S.card : ℝ) ≤ Fintype.card (J × D) := by exact_mod_cast card_le_univ S
  unfold Small at hs
  linarith [mul_le_mul_of_nonneg_right hc q.pos.le]

/-- A nonempty early purchase uses strictly positive surplus. If empty,
every remaining item costs at least the first buyer's unit value. -/
theorem strict_after_low (hs : q.Small J D) (hr : 0 < q.r)
    (hl : q.Limited P B) (h : Demand q.low P B H) (S : Finset (J × D)) (hS : S ⊆ B \ H) :
    (S.card : ℝ) - (∑ i ∈ S, P i) < q.r := by
  rcases H.eq_empty_or_nonempty with he|⟨i, hi⟩
  · exact small_surplus hs (low_unfilled h (by simpa [he] using hr)) S hS
  · have hn : i ∉ S := fun hiS => (mem_sdiff.mp (hS hiS)).2 hi
    have hu := hl _ (insert_subset (h.1 hi) (hS.trans sdiff_subset))
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, sum_insert hn] at hu
    linarith [low_price h i hi, q.pos]

/-- A bulk purchase at surplus below r implies that some row favourites
are unavailable or too expensive. Count them against total affordable supply. -/
theorem scarce (h : Demand (q.high z) P B H) (eq : q.high z H = H.card)
    (hu : (H.card : ℝ) - (∑ i ∈ H, P i) < q.r) :
    ((affordable P B).card : ℝ) + Fintype.card J ≤
      (Fintype.card (J × D) : ℝ) + q.r := by
  let C := affordable P B
  have hc : (hits z C).card < q.r := by
    by_contra! hn
    obtain ⟨S, hS, hs⟩ := exists_subset_card_eq hn
    have he : hits z S = S := by
      exact Subset.antisymm (hits_sub z S)
        (fun i hi => mem_filter.mpr ⟨hi, (mem_filter.mp (hS hi)).2⟩)
    have hsub : S ⊆ C := hS.trans (hits_sub z C)
    have hp : ∑ i ∈ S, P i ≤ ∑ _i ∈ S, (1 : ℝ) := by
      exact sum_le_sum fun i hi => (mem_filter.mp (hsub hi)).2
    have hd := h.2 S (hsub.trans (filter_subset _ _))
    rw [sum_const, nsmul_eq_mul, mul_one, hs] at hp
    rw [eq, high, he, hs, min_self] at hd
    linarith [le_max_right (q.r : ℝ) (2 * q.r)]
  have hi : C ∩ hits z univ = hits z C := by ext i; simp [hits]
  have hi' := card_union_add_card_inter C (hits z univ)
  rw [hi, hits_univ] at hi'
  have ha : C.card + Fintype.card J ≤ Fintype.card (J × D) + q.r := by
    have := card_le_univ (C ∪ hits z univ)
    omega
  exact_mod_cast ha

end Terms
end XosStatic
