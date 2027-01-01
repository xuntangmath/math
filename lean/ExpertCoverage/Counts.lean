import ExpertCoverage.Sampling
import ExpertCoverage.Algorithm

/-!
# Typical data at the two initial actions

Write N = x^8. We get at least x^6 / 4 visits to the safe action. For
the expert, the empirical transition probability is within 8w / x^4
of 1/2. Here w controls the probability of the exceptional set.
-/
noncomputable section
namespace ExpertCoverage
open Atom State
variable {x w L : ℝ} {N : ℕ} {D : Data N}

/-- Explicit finite sample conditions. They hold eventually for every
fixed w ≥ 1 and L a positive constant times log(2N²). -/
structure Scale (x w L : ℝ) (N : ℕ) : Prop where
  hx : 2 ≤ x
  hw : 1 ≤ w
  hN : (N : ℝ) = x ^ 8
  large : 64 * w ≤ x ^ 2
  lower : (64 * w)^2 ≤ L
  upper : 32 * L ≤ x ^ 2

namespace Scale

theorem xpos (h : Scale x w L N) : 0 < x := by linarith [h.hx]
theorem wpos (h : Scale x w L N) : 0 < w := by linarith [h.hw]
theorem Lpos (h : Scale x w L N) : 0 < L := by nlinarith [h.lower, h.hw]

theorem powers (h : Scale x w L N) :
    16 ≤ x^4 ∧ 64 * w ≤ x^4 ∧ x^6 ≤ x^8 := by
  have h1 : 1 ≤ x := by linarith [h.hx]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.hx 4],
    h.large.trans (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)),
    pow_le_pow_right₀ h1 (by decide)⟩

theorem small (h : Scale x w L N) : 64 * w * gap x ≤ 1 := by
  rw [gap, ← mul_div_assoc, mul_one, div_le_iff₀ (by have := h.xpos; positivity), one_mul]
  exact h.powers.2.1

theorem safe_count (h : Scale x w L N) (hd : Typical x w D) :
    x^6 / 4 ≤ visits D start true := by
  have hx := h.xpos
  have hx2 : 1 ≤ x^2 := by nlinarith [h.hx]
  have hp : x^6 / 2 ≤ x^8 * q x := by
    rw [q, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hx2 (show 0 ≤ x^6 by positivity)]
  have ht := mul_le_mul_of_nonneg_right h.large (show 0 ≤ x^4 by positivity)
  have hdev := (abs_le.mp (hd safe)).1
  simp only [dev, weight, if_true, h.hN] at hdev
  rw [safe_visits]
  linarith only [hp, hdev, ht, show 0 ≤ x^6 by positivity]

theorem expert_count (h : Scale x w L N) (hd : Typical x w D) :
    x^8 / 8 ≤ visits D start false ∧ visits D start false ≤ x^8 := by
  have hx := h.xpos
  have h₁ := (abs_le.mp (hd up)).1
  have h₂ := (abs_le.mp (hd down)).1
  simp [dev, weight, h.hN] at h₁ h₂
  have hq := mul_le_mul_of_nonneg_left (q_bounds h.hx).2 (show 0 ≤ x^8 by positivity)
  have ht := mul_le_mul_of_nonneg_right h.powers.2.1 (show 0 ≤ x^4 by positivity)
  have ht' := count_total D
  rw [sum_atom, h.hN] at ht'
  rw [expert_visits]
  constructor
  · linarith only [h₁, h₂, hq, ht, show 0 ≤ x^8 by positivity]
  · linarith only [ht', count_nonneg D safe, count_nonneg D high, count_nonneg D low]

theorem expert_pos (h : Scale x w L N) (hd : Typical x w D) : 0 < visits D start false := by
  have := h.xpos
  exact lt_of_lt_of_le (by positivity) (h.expert_count hd).1

theorem safe_pos (h : Scale x w L N) (hd : Typical x w D) : 0 < visits D start true := by
  have := h.xpos
  exact lt_of_lt_of_le (by positivity) (h.safe_count hd)

theorem fraction_bounds (h : Scale x w L N) (hd : Typical x w D) :
    1 / 4 ≤ fraction D ∧ fraction D ≤ 3 / 4 ∧ fraction D ≤ 1 / 2 + 8 * w * gap x := by
  have hx := h.xpos
  have hw := h.wpos
  have h₁ := abs_le.mp (hd up)
  have h₂ := abs_le.mp (hd down)
  simp [dev, weight] at h₁ h₂
  have hm := (h.expert_count hd).1
  have hc : w * x^4 ≤ 8 * w * gap x * visits D start false := by
    calc
      _ = 8 * w * gap x * (x^8 / 8) := by unfold gap; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by unfold gap; positivity)
  have hu : fraction D ≤ 1 / 2 + 8 * w * gap x := by
    rw [fraction, div_le_iff₀ (h.expert_pos hd)]
    linarith only [hc, expert_visits D, h₁.2, h₂.1]
  refine ⟨?_, by linarith [h.small], hu⟩
  rw [fraction, le_div_iff₀ (h.expert_pos hd)]
  have ht := mul_le_mul_of_nonneg_right h.powers.2.1 (show 0 ≤ x^4 by positivity)
  linarith only [expert_visits D, hm, h₁.1, h₂.2, ht, show 0 ≤ x^8 by positivity]

end Scale
end ExpertCoverage
