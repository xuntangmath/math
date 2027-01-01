import KMeans.Curvature
import KMeans.Distance

/-! The obstruction at all factor widths, including K, K+1, and cK.
There are K-1 singleton clusters and one cluster consisting of all other rows.
All spare columns are copies in the first singleton cluster. -/
noncomputable section
open Finset
namespace KMeans

variable {I R P : Type*} [Fintype I] [Fintype R] [Fintype P] [DecidableEq P]
  {K : ℕ}

theorem make_labels (hk : 2 ≤ K) (hn : K ≤ Fintype.card I) (hr : K ≤ Fintype.card R) :
    ∃ (q : I → Option (Fin (K - 1))) (f : R → Option (Fin (K - 1))),
      Function.Surjective q ∧ Function.Surjective f ∧ Rigid q f ∧
      ∀ b, ∃ i, fiber q (some b) = {i} := by
  let B := Fin (K - 1)
  let L := Fin (Fintype.card I - (K - 1))
  let E := Fin (Fintype.card R - K)
  let ei : I ≃ B ⊕ L := Fintype.equivOfCardEq (by
    simp only [B, L, Fintype.card_sum, Fintype.card_fin]
    omega)
  let er : R ≃ Option B ⊕ E := Fintype.equivOfCardEq (by
    simp only [B, E, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega)
  let b₀ : B := ⟨0, by omega⟩
  let l₀ : L := ⟨0, by omega⟩
  let q (i : I) : Option B := (ei i).elim some (fun _ => none)
  let f (a : R) : Option B := (er a).elim id (fun _ => some b₀)
  have hs (b : B) : ∃ i, fiber q (some b) = {i} := by
    refine ⟨ei.symm (.inl b), eq_singleton_iff_unique_mem.mpr ⟨by simp [q], ?_⟩⟩
    intro i hi
    apply ei.injective
    rw [Equiv.apply_symm_apply]
    have he := mem_fiber.mp hi
    cases h : ei i with
    | inl c => simp [q, h] at he; rw [he]
    | inr l => simp [q, h] at he
  refine ⟨q, f, ?_, ?_, ?_, hs⟩
  · rintro (_ | b)
    · exact ⟨ei.symm (.inr l₀), by simp [q]⟩
    · exact ⟨ei.symm (.inl b), by simp [q]⟩
  · exact fun k => ⟨er.symm (.inl k), by simp [f]⟩
  · rintro (_ | b)
    · right
      refine ⟨er.symm (.inl none), eq_singleton_iff_unique_mem.mpr ⟨by simp [f], ?_⟩⟩
      intro a ha
      apply er.injective
      rw [Equiv.apply_symm_apply]
      have he := mem_fiber.mp ha
      cases h : er a with
      | inl c => simp [f, h] at he; rw [he]
      | inr l => simp [f, h] at he
    · exact Or.inl (hs b)

variable [DecidableEq I]

/-- One and the same bad factor works for every realization of the data
(in every fixed feature dimension) and has no unused column. -/
theorem counterexample (R : Type*) [Fintype R] {p : I → P}
    (hp : Function.Surjective p) (hk : 2 ≤ Fintype.card P)
    (hr : Fintype.card P ≤ Fintype.card R) {m : ℝ} (hm : ∀ k, count p k = m) :
    ∃ U : I → R → ℝ,
      (∀ A : I → I → ℝ, SOSP (Fintype.card P) A U) ∧
      (∀ a, ∃ i, 0 < U i a) ∧
      2 * ((Fintype.card P : ℝ) - 1) * (1 - m⁻¹) ≤ distSq (gram U) (part p) := by
  obtain ⟨q, f, hq, hf, hrig, hs⟩ := make_labels hk (Fintype.card_le_of_surjective _ hp) hr
  have hc : Fintype.card P = Fintype.card (Fin (Fintype.card P - 1)) + 1 := by
    rw [Fintype.card_fin]
    omega
  refine ⟨factor q f, fun A => ?_, fun a => ?_, ?_⟩
  · have ht := rigid_sosp A hq hf hrig
    rw [Fintype.card_option, ← hc] at ht
    exact ht
  · obtain ⟨i, hi⟩ := hq (f a)
    exact ⟨i, by rw [factor, if_pos hi]; exact weight_pos hq hf _⟩
  · rw [gram_factor hq hf]
    have hd := far_from_balanced hq hs hp hc hm
    rw [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ Fintype.card P), Nat.cast_one] at hd
    exact hd

/-- Any proximity claim for a stationarity predicate that includes exact
second-order KKT points must allow at least this squared error. -/
theorem no_uniform_neighborhood {p : I → P} (hp : Function.Surjective p)
    (hk : 2 ≤ Fintype.card P) (hr : Fintype.card P ≤ Fintype.card R)
    {m : ℝ} (hm : ∀ k, count p k = m) (A : I → I → ℝ)
    (approx : (I → R → ℝ) → Prop)
    (hexact : ∀ U, SOSP (Fintype.card P) A U → approx U)
    {δ : ℝ} (hδ : δ < 2 * ((Fintype.card P : ℝ) - 1) * (1 - m⁻¹)) :
    ¬ ∀ U, approx U → distSq (gram U) (part p) ≤ δ := by
  obtain ⟨U, hu, _, hd⟩ := counterexample R hp hk hr hm
  exact fun h => (not_le.mpr (hδ.trans_le hd)) (h U (hexact U (hu A)))

end KMeans
