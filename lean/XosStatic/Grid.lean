import XosStatic.Model

/-! A type is a function picking one favourite item in each row.
Both probability bounds are proved by counting maps on this finite space. -/
noncomputable section
open Finset
namespace XosStatic

variable {J D : Type} [DecidableEq D]

def hits (z : J → D) (S : Finset (J × D)) : Finset (J × D) :=
  S.filter fun i => z i.1 = i.2

theorem hits_mono (z : J → D) {S T : Finset (J × D)} (h : S ⊆ T) :
    hits z S ⊆ hits z T := filter_subset_filter _ h

theorem hits_sub (z : J → D) (S : Finset (J × D)) : hits z S ⊆ S :=
  filter_subset _ _

variable [DecidableEq J] [Fintype J] [Fintype D]

theorem hits_univ (z : J → D) : (hits z univ).card = Fintype.card J := by
  have he : hits z univ = univ.image (fun j => (j, z j)) := by
    ext ⟨j, y⟩
    simp [hits]
  rw [he, card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ]

/-- Resampling the specified row is injective once the old entry is fixed. -/
theorem one_count (i : J × D) :
    (univ.filter (fun z : J → D => z i.1 = i.2)).card * Fintype.card D ≤
    Fintype.card (J → D) := by
  let E := univ.filter (fun z : J → D => z i.1 = i.2)
  let g : E × D → (J → D) := fun x => Function.update x.1.val i.1 x.2
  have inj : Function.Injective g := by
    rintro ⟨⟨z, hz⟩, a⟩ ⟨⟨y, hy⟩, b⟩ h
    change Function.update z i.1 a = Function.update y i.1 b at h
    have hab := congrFun h i.1
    simp only [Function.update_self] at hab
    have hzy : z = y := by
      funext j
      by_cases hj : j = i.1
      · rw [hj, (mem_filter.mp hz).2, (mem_filter.mp hy).2]
      · simpa only [Function.update_of_ne hj] using congrFun h j
    subst y
    subst b
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective g inj

/-- Change one entry of a missing graph to hit the marked item.
The resulting graph has exactly one hit, so the old entry suffices to invert. -/
theorem miss_count (S : Finset (J × D)) :
    (univ.filter (fun z : J → D => hits z S = ∅)).card * S.card ≤
    Fintype.card (J → D) * Fintype.card D := by
  let E := univ.filter (fun z : J → D => hits z S = ∅)
  let g : E × S → (J → D) × D := fun x =>
    (Function.update x.1.val x.2.val.1 x.2.val.2, x.1.val x.2.val.1)
  have inj : Function.Injective g := by
    rintro ⟨⟨z, hz⟩, ⟨⟨i, a⟩, hia⟩⟩ ⟨⟨y, hy⟩, ⟨⟨j, b⟩, hjb⟩⟩ h
    change (Function.update z i a, z i) = (Function.update y j b, y j) at h
    obtain ⟨hfun, hold⟩ := Prod.mk.inj h
    have key := congrFun hfun i
    rw [Function.update_self] at key
    have hij : i = j := by
      by_contra hn
      rw [Function.update_of_ne hn] at key
      have hi : (i, a) ∈ hits y S := mem_filter.mpr ⟨hia, key.symm⟩
      rw [(mem_filter.mp hy).2] at hi
      exact notMem_empty _ hi
    subst j
    rw [Function.update_self] at key
    subst b
    have hzy := congrArg (fun f : J → D => Function.update f i (z i)) hfun
    simp only [Function.update_idem, Function.update_eq_self] at hzy
    rw [hold, Function.update_eq_self] at hzy
    subst y
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective g inj

variable [Nonempty D]

theorem avg_hits (S : Finset (J × D)) :
    avg (fun z => ((hits z S).card : ℝ)) ≤ (S.card : ℝ) / Fintype.card D := by
  have hd : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hz : (0 : ℝ) < Fintype.card (J → D) := by exact_mod_cast Fintype.card_pos
  rw [avg, div_le_div_iff₀ hz hd]
  have h : (∑ z : J → D, (hits z S).card) * Fintype.card D ≤
      S.card * Fintype.card (J → D) := by
    simp only [hits, card_filter]
    rw [sum_comm, sum_mul]
    calc
      _ ≤ ∑ _i ∈ S, Fintype.card (J → D) := by
        refine sum_le_sum fun i _ => ?_
        simpa only [card_filter] using one_count i
      _ = _ := by simp
  exact_mod_cast h

theorem avg_miss (S : Finset (J × D)) :
    avg (fun z => if hits z S = ∅ then (S.card : ℝ) else 0) ≤ Fintype.card D := by
  have hz : (0 : ℝ) < Fintype.card (J → D) := by exact_mod_cast Fintype.card_pos
  rw [avg, div_le_iff₀ hz, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm (Fintype.card D : ℝ)]
  exact_mod_cast miss_count S

end XosStatic
