import XosStatic.Grid

/-! The early buyer has a uniform quota. The late buyer can use either a
unit-value additive clause or a double-value quota on a random graph. -/
noncomputable section
open Finset
namespace XosStatic

structure Terms where
  r : ℕ
  δ : ℝ
  pos : 0 < δ
  lt_one : δ < 1

namespace Terms
variable (q : Terms)

def low {I : Type} (S : Finset I) : ℝ := (1 - q.δ) * (min q.r S.card : ℕ)

def high {J D : Type} [DecidableEq D] (z : J → D) (S : Finset (J × D)) : ℝ :=
  max (S.card : ℝ) (2 * (min q.r (hits z S).card : ℕ))

def market (J D : Type) [DecidableEq D] : Auction (J × D) (J → D) :=
  ⟨q.low, q.high⟩

/-- A capped count is the maximum of the additive clauses supported on
at most r eligible items. A supporting clause is chosen separately at each S. -/
theorem capped_xos {I : Type} [DecidableEq I] (a : ℝ) (ha : 0 ≤ a)
    (F : Finset I → Finset I) (hf : ∀ S, F S ⊆ S)
    (ht : ∀ S T, S ∩ F T ⊆ F S) :
    XOS (fun S => a * (min q.r (F S).card : ℕ)) := by
  apply xos_of_support
  intro S
  obtain ⟨U, hU, he⟩ := exists_subset_card_eq (min_le_right q.r (F S).card)
  refine ⟨fun i => if i ∈ U then a else 0, fun i => by by_cases h : i ∈ U <;> simp [h, ha], ?_, ?_⟩
  · intro T
    have sub : T.filter (· ∈ U) ⊆ U := fun _ hi => (mem_filter.mp hi).2
    have sub' : T.filter (· ∈ U) ⊆ F T := by
      intro i hi
      obtain ⟨hiT, hiU⟩ := mem_filter.mp hi
      exact ht T S (mem_inter.mpr ⟨hiT, hU hiU⟩)
    have hc : (T.filter (· ∈ U)).card ≤ min q.r (F T).card :=
      le_min ((card_le_card sub).trans (he.le.trans (min_le_left _ _))) (card_le_card sub')
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) ha
  · have hs : S.filter (· ∈ U) = U := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hi => hf S (hU hi))
    rw [← sum_filter, hs, sum_const, nsmul_eq_mul, he, mul_comm]

theorem isXOS (J D : Type) [DecidableEq J] [DecidableEq D] :
    (q.market J D).IsXOS := by
  constructor
  · exact q.capped_xos _ (sub_nonneg.mpr q.lt_one.le) id (fun _ => Subset.rfl)
      (fun _ _ => inter_subset_left)
  · intro z
    apply XOS.max (u := fun S : Finset (J × D) => (S.card : ℝ))
    · apply xos_of_support
      intro S
      exact ⟨fun _ => 1, fun _ => zero_le_one, fun _ => by simp, by simp⟩
    · apply q.capped_xos 2 (by norm_num) (hits z) (hits_sub z)
      intro S T i hi
      obtain ⟨hS, hT⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨hS, (mem_filter.mp hT).2⟩

variable {I J D : Type}

theorem low_le (S : Finset I) : q.low S ≤ q.r := by
  have h : ((min q.r S.card : ℕ) : ℝ) ≤ q.r := by exact_mod_cast min_le_left _ _
  exact (mul_le_of_le_one_left (by positivity) (sub_le_self _ q.pos.le)).trans h

theorem low_le_size (S : Finset I) : q.low S ≤ (1 - q.δ) * S.card :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) (sub_nonneg.mpr q.lt_one.le)

theorem low_size (S : Finset I) : q.low S ≤ S.card :=
  (q.low_le_size S).trans (mul_le_of_le_one_left (by positivity) (sub_le_self _ q.pos.le))

theorem low_loss {S : Finset I} (h : q.r ≤ S.card) :
    q.low S ≤ (S.card : ℝ) - q.δ * q.r := by
  rw [low, min_eq_left h]
  linarith [show (q.r : ℝ) ≤ S.card by exact_mod_cast h]

variable [DecidableEq D]

theorem high_base (z : J → D) (S : Finset (J × D)) : (S.card : ℝ) ≤ q.high z S :=
  le_max_left _ _

theorem high_bonus (z : J → D) (S : Finset (J × D)) :
    q.high z S ≤ (S.card : ℝ) + q.r := by
  have hx : ((min q.r (hits z S).card : ℕ) : ℝ) ≤ q.r := by exact_mod_cast min_le_left _ _
  have hy : ((min q.r (hits z S).card : ℕ) : ℝ) ≤ S.card := by
    exact_mod_cast (min_le_right q.r _).trans (card_le_card (hits_sub z S))
  rw [high]
  exact max_le (by simp) (by linarith)

theorem high_other {z : J → D} {S : Finset (J × D)}
    (h : q.high z S ≠ S.card) :
    q.high z S ≤ 2 * q.r ∧ q.high z S ≤ 2 * (hits z S).card := by
  have hlt := lt_of_le_of_ne (q.high_base z S) (Ne.symm h)
  rw [high, lt_max_iff] at hlt
  rw [high, max_eq_right (hlt.resolve_left (lt_irrefl _)).le]
  constructor
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left _ _) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) (by norm_num)

variable [DecidableEq J] [Fintype J] [Fintype D]

theorem opt_lower [Nonempty D] :
    (Fintype.card (J × D) : ℝ) ≤ opt (q.market J D) := by
  apply le_opt
  intro z
  simpa [market, low] using q.high_base z univ

/-- Even pricing every item at the first buyer's unit value leaves the
additive clause strictly less surplus than a full quota of favourites at one. -/
def Small (J D : Type) [Fintype J] [Fintype D] : Prop :=
  (Fintype.card (J × D) : ℝ) * q.δ < q.r

end Terms
end XosStatic
