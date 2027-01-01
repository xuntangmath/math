import XosStatic.Family
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Check the sampling semantics against the full finite product space.
The bounds for pure runs also apply to mixtures of prices and policies. -/
noncomputable section
open Finset
namespace XosStatic

variable {I Ω : Type} {t : ℕ}

/-- A pathwise welfare function realized by online choices. The current
purchases cannot inspect the future entries of the input sequence. -/
def Online [DecidableEq I] (G : Auction I Ω) (p : I → ℝ) :
    (t : ℕ) → Finset I → ((Fin t → Ω) → ℝ) → Prop :=
  Nat.rec (motive := fun n => Finset I → ((Fin n → Ω) → ℝ) → Prop)
    (fun _ f => ∀ s, f s = 0)
    (fun t tail A f => ∃ (L : Finset I) (H : Ω → Finset I) (F : Ω → (Fin t → Ω) → ℝ),
      Demand G.first p A L ∧
      (∀ z, Demand (G.second z) p (A \ L) (H z)) ∧
      (∀ z, tail ((A \ L) \ H z) (F z)) ∧
      ∀ s, f s = G.first L + G.second (s 0) (H (s 0)) + F (s 0) (Fin.tail s))

theorem online_zero [DecidableEq I] {G : Auction I Ω} {p : I → ℝ} {A : Finset I}
    {f : (Fin 0 → Ω) → ℝ} : Online G p 0 A f ↔ ∀ s, f s = 0 := Iff.rfl

theorem online_succ [DecidableEq I] {G : Auction I Ω} {p : I → ℝ} {A : Finset I}
    {f : (Fin (t+1) → Ω) → ℝ} :
    Online G p (t+1) A f ↔ ∃ (L : Finset I) (H : Ω → Finset I) (F : Ω → (Fin t → Ω) → ℝ),
      Demand G.first p A L ∧
      (∀ z, Demand (G.second z) p (A \ L) (H z)) ∧
      (∀ z, Online G p t ((A \ L) \ H z) (F z)) ∧
      ∀ s, f s = G.first L + G.second (s 0) (H (s 0)) + F (s 0) (Fin.tail s) := Iff.rfl

variable [Fintype Ω]

theorem avg_cons (f : (Fin (t+1) → Ω) → ℝ) :
    avg f = avg (fun z : Ω => avg (fun s : Fin t → Ω => f (Fin.cons z s))) := by
  let e : (Ω × (Fin t → Ω)) ≃ (Fin (t+1) → Ω) := Fin.consEquiv (fun _ => Ω)
  have hc := Fintype.card_congr e
  unfold avg
  rw [← e.sum_comp f, Fintype.sum_prod_type, ← hc, Fintype.card_prod, Nat.cast_mul]
  change (∑ z : Ω, ∑ s : Fin t → Ω, f (Fin.cons z s)) / _ = _
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]

variable [DecidableEq I] {G : Auction I Ω} {p : I → ℝ} {A : Finset I} {w : ℝ}

variable [Nonempty Ω]

theorem avg_path {f : (Fin (t+1) → Ω) → ℝ} {cost : Ω → ℝ}
    {F : Ω → (Fin t → Ω) → ℝ} (h : ∀ s, f s = cost (s 0) + F (s 0) (Fin.tail s)) :
    avg f = avg (fun z => cost z + avg (F z)) := by
  rw [avg_cons]
  simp only [h, Fin.cons_zero, Fin.tail_cons, avg_add, avg_const]

/-- The recursion defining Runs computes the expectation under the uniform
law on all type sequences, i.e. the product of t independent uniform draws. -/
theorem runs_iff_product :
    Runs G p t A w ↔ ∃ f : (Fin t → Ω) → ℝ, Online G p t A f ∧ w = avg f := by
  induction t generalizing A w with
  | zero =>
    rw [runs_zero]
    constructor
    · intro h
      exact ⟨fun _ => 0, by rw [online_zero]; intro; rfl, h.trans (avg_const _).symm⟩
    · rintro ⟨f, hf, rfl⟩
      rw [online_zero] at hf
      exact (congrArg avg (funext hf)).trans (avg_const 0)
  | succ t ih =>
    rw [runs_succ]
    constructor
    · rintro ⟨L, H, W, hl, hh, hw, rfl⟩
      choose F hF he using fun z => ih.mp (hw z)
      let c := fun z => G.first L + G.second z (H z)
      let f := fun s : Fin (t+1) → Ω => c (s 0) + F (s 0) (Fin.tail s)
      refine ⟨f, ?_, ?_⟩
      · rw [online_succ]
        exact ⟨L, H, F, hl, hh, hF, fun _ => rfl⟩
      · rw [avg_path (cost := c) (F := F) (f := f) (fun _ => rfl)]
        simp only [he, c]
    · rintro ⟨f, hf, rfl⟩
      rw [online_succ] at hf
      obtain ⟨L, H, F, hl, hh, hF, he⟩ := hf
      exact ⟨L, H, fun z => avg (F z), hl, hh, fun z => ih.mpr ⟨_, hF z, rfl⟩,
        avg_path (cost := fun z => G.first L + G.second z (H z)) (F := F) he⟩

variable [Fintype I]

omit [Nonempty Ω] in
/-- Averaging over a random choice of prices, budget and tie-breaking
policy, with the random seed independent of the buyer draws. -/
theorem Gap.mixture {k : ℕ} {η : ℝ} (h : Gap G k η)
    {B : Type} [Fintype B] (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (hm : ∑ b, μ b = 1)
    (n : B → ℕ) (hn : ∀ b, n b ≤ k) (prices : B → I → ℝ) (pay : B → ℝ)
    (hp : ∀ b, Runs G (prices b) (n b) univ (pay b)) :
    ∑ b, μ b * pay b ≤ (1 - η) * opt G := by
  calc
    _ ≤ ∑ b, μ b * ((1 - η) * opt G) := sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (h.2.2 _ (hn b) _ _ (hp b)) (hμ b)
    _ = _ := by rw [← sum_mul, hm, one_mul]

end XosStatic
