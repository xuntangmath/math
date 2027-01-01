import XosStatic.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Static item prices need polynomially many buyer blocks in the worst case

Even the subclass consisting of one deterministic buyer followed by one
uniform finite-type buyer has no uniform logarithmic competition bound.
-/
noncomputable section
open Finset
namespace XosStatic

/-- This necessary test for any universal guarantee allows the number of
copies, prices and online tie breaking to depend on the instance. -/
def Guarantees (ε budget : ℝ) : Prop :=
  ∀ (I Ω : Type) [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    (G : Auction I Ω), G.IsXOS →
    ∃ (t : ℕ) (p : I → ℝ) (w : ℝ),
      (t : ℝ) ≤ budget ∧ Runs G p t univ w ∧ (1 - ε) * opt G ≤ w

/-- A universal guarantee for k blocks must lose at least 1/(4096 k⁴). -/
theorem necessary_error {ε budget : ℝ} {k : ℕ} (hk : 0 < k) (hb : budget ≤ k)
    (h : Guarantees ε budget) : 1 / (4096 * (k : ℝ)^4) ≤ ε := by
  obtain ⟨I, Ω, fi, di, fo, ne, G, hx, ho, hall⟩ := counterexample k hk
  obtain ⟨t, p, w, ht, hr, hw⟩ := h I Ω G hx
  have ht' : t ≤ k := by exact_mod_cast ht.trans hb
  have hm := hw.trans (hall t ht' p w hr)
  linarith only [le_of_mul_le_mul_right hm ho]

/-- A real budget B ≥ 1 must satisfy 4096 ε B⁴ ≥ 1.
The proof rounds B down, since copies are indivisible. -/
theorem polynomial_lower_bound {ε B : ℝ} (hb : 1 ≤ B) (h : Guarantees ε B) :
    1 ≤ 4096 * ε * B^4 := by
  let k := ⌊B⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hb)
  have hb' : (k : ℝ) ≤ B := Nat.floor_le (by linarith)
  have h' : Guarantees ε k := by
    intro I Ω fi di fo ne G hG
    obtain ⟨t, p, w, ht, hr, hw⟩ := h I Ω G hG
    exact ⟨t, p, w, Nat.cast_le.mpr (Nat.le_floor ht), hr, hw⟩
  have hl := necessary_error (k := k) hk le_rfl h'
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hε : 0 ≤ ε := le_trans (by positivity) hl
  have hm := (div_le_iff₀ (by positivity)).mp hl
  have hp := pow_le_pow_left₀ hk'.le hb' 4
  linarith [mul_le_mul_of_nonneg_left hp hε]

/-- Arbitrarily small errors defeat every affine function of log(1/ε).
The additive allowance also covers rounding a logarithmic budget up. -/
theorem defeats_log {C A ε₀ : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (h₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < ε₀ ∧ ¬ Guarantees ε (A + C * Real.log (1 / ε)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (1 / ε₀) (A + 8200 * C)))
  obtain ⟨hn1, hne, hnc⟩ := (show 1 < (n : ℝ) ∧ 1 / ε₀ < n ∧ A + 8200 * C < n by
    simpa only [max_lt_iff] using hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := Nat.cast_pos.mp hn0
  let ε := 1 / (8192 * (n : ℝ)^8)
  have he : ε < 1 / (n : ℝ) := by
    apply one_div_lt_one_div_of_lt hn0
    have hp : (n : ℝ) ≤ (n : ℝ)^8 := by
      simpa using pow_le_pow_right₀ hn1.le (show 1 ≤ 8 by decide)
    linarith
  have h1 : 1 / (n : ℝ) < 1 := by rw [div_lt_iff₀ hn0]; linarith
  refine ⟨ε, by unfold ε; positivity, he.trans h1,
    he.trans ((one_div_lt hn0 h₀).mpr hne), ?_⟩
  intro h
  have hlog : Real.log (1 / ε) ≤ 8200 * (n : ℝ) := by
    unfold ε
    rw [one_div_one_div, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_le_self (show (0 : ℝ) ≤ 8192 by norm_num), Real.log_le_self hn0.le]
  have hb : A + C * Real.log (1 / ε) ≤ ((n^2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    linarith [mul_le_mul_of_nonneg_left hlog hc, mul_lt_mul_of_pos_right hnc hn0,
      mul_le_mul_of_nonneg_left hn1.le ha]
  have hbad := necessary_error (k := n^2) (by positivity) hb h
  have hgap : ε < 1 / (4096 * (((n^2 : ℕ) : ℝ))^4) := by
    unfold ε
    rw [Nat.cast_pow, ← pow_mul]
    exact one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_right (by norm_num : (4096 : ℝ) < 8192) (by positivity))
  exact (not_lt_of_ge hbad) hgap

/-- The proposed O(log(1/ε)) competition complexity is false. -/
theorem not_logarithmic :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ε < ε₀ → Guarantees ε (C * Real.log (1 / ε)) := by
  rintro ⟨C, hc, ε₀, h₀, h⟩
  obtain ⟨ε, he, h1, hsmall, hn⟩ := defeats_log hc.le (le_refl (0 : ℝ)) h₀
  exact hn (by rw [zero_add]; exact h ε he h1 hsmall)

end XosStatic
