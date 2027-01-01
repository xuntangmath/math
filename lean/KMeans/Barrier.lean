import KMeans.Tangent

/-! Approximate second-order conditions for the actual logarithmic objective
-⟨A, UUᵀ⟩ - μ ∑ log(Uᵢₐ). We exhibit constant row multipliers c/2 and
trace multiplier t/2. Their residual is measured in Frobenius norm.
The lower bound κ on the tangent Hessian is positive in the example. -/
noncomputable section
open Finset
namespace KMeans.Barrier

variable {I R : Type*} [Fintype I] [Fintype R]

def residual (A : I → I → ℝ) (μ c t : ℝ) (U : I → R → ℝ) (i : I) (a : R) : ℝ :=
  -2 * applyLeft A U i a - μ / U i a + c * col U a + t * U i a

def hessian (A : I → I → ℝ) (μ c t : ℝ) (U H : I → R → ℝ) : ℝ :=
  -2 * pairing (applyLeft A H) H + c * colSq H +
    ∑ i, ∑ a, (μ * (U i a)⁻¹ ^ 2 + t) * H i a ^ 2

def Certificate (A : I → I → ℝ) (μ ε κ : ℝ) (U : I → R → ℝ) : Prop :=
  Feasible 2 U ∧ (∀ i a, 0 < U i a) ∧ 0 ≤ ε ∧
    ∃ c t, (∑ i, ∑ a, (residual A μ c t U i a) ^ 2) ≤ ε ^ 2 ∧
      ∀ H, Tangent U H → κ * pairing H H ≤ hessian A μ c t U H

variable {A : I → I → ℝ} {L μ ε : ℝ}

theorem quadratic_le (hL : 0 ≤ L) (ha : ∀ i j, |A i j| ≤ L) (H : I → R → ℝ) :
    pairing (applyLeft A H) H ≤ (Fintype.card I : ℝ) * L * pairing H H := by
  have he (i j : I) (a : R) :
      A i j * H j a * H i a ≤ L / 2 * (H j a * H j a + H i a * H i a) := by
    have hh := abs_le.mp (ha i j)
    rcases le_total 0 (H j a * H i a) with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hh.2 h,
        mul_nonneg hL (sq_nonneg (H j a - H i a))]
    · nlinarith [mul_le_mul_of_nonpos_right hh.1 h,
        mul_nonneg hL (sq_nonneg (H j a + H i a))]
  have hr (i : I) :
      ∑ a, applyLeft A H i a * H i a ≤ L / 2 *
        (pairing H H + Fintype.card I * ∑ a, H i a * H i a) := by
    simp only [applyLeft, sum_mul]
    rw [sum_comm]
    calc
      _ ≤ ∑ j, ∑ a, L / 2 * (H j a * H j a + H i a * H i a) :=
        sum_le_sum fun j _ => sum_le_sum fun a _ => he i j a
      _ = _ := by simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, pairing]
  refine le_trans (sum_le_sum (s := univ) fun i _ => hr i) ?_
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, pairing]
  exact le_of_eq (by ring)

variable [DecidableEq R] {g : I → R} {b : ℝ}

theorem Five.residual_eq (h : Five g b) (A : I → I → ℝ) (μ : ℝ) (i : I) (a : R) :
    residual A μ (μ * (35 / 3)) (μ * (-50 / 3 * b ^ 2)) (point g b) i a =
      -2 * applyLeft A (point g b) i a := by
  have hb := h.pos
  rw [residual, col, h.colSum, point]
  split <;> field_simp <;> ring

theorem Five.hess_bound (h : Five g b) (hμ : 0 < μ) (ha : ∀ i j, |A i j| ≤ μ / 100)
    (H : I → R → ℝ) (ht : Tangent (point g b) H) :
    μ * b ^ 2 / 10 * pairing H H ≤
      hessian A μ (μ * (35 / 3)) (μ * (-50 / 3 * b ^ 2)) (point g b) H := by
  have hq := quadratic_le (by positivity) ha H
  rw [h.rows] at hq
  have hh := mul_le_mul_of_nonneg_left (h.logBound ht) hμ.le
  have he (i : I) (a : R) : (μ * (point g b i a)⁻¹ ^ 2 + μ * (-50 / 3 * b ^ 2)) * H i a ^ 2 =
      μ * (((point g b i a)⁻¹ ^ 2 + -50 / 3 * b ^ 2) * H i a ^ 2) := by ring
  simp only [hessian, he, ← mul_sum]
  unfold logDiag at hh
  linarith

/-- The exact residual can be used in place of a worst-case entrywise estimate. -/
theorem Five.certificate (h : Five g b) (hμ : 0 < μ) (ha : ∀ i j, |A i j| ≤ μ / 100)
    (hε : 0 ≤ ε) (hr : (∑ i, ∑ a, (-2 * applyLeft A (point g b) i a) ^ 2) ≤ ε ^ 2) :
    Certificate A μ ε (μ * b ^ 2 / 10) (point g b) := by
  refine ⟨h.feasible, h.positive, hε, μ * (35 / 3), μ * (-50 / 3 * b ^ 2),
    ?_, h.hess_bound hμ ha⟩
  simpa only [h.residual_eq] using hr

theorem Five.residual_bound (h : Five g b) (hL : 0 ≤ L)
    (ha : ∀ i j, |A i j| ≤ L) (he : 10 * b ^ 2 * L ≤ ε) :
    (∑ i, ∑ a, (-2 * applyLeft A (point g b) i a) ^ 2) ≤ ε ^ 2 := by
  have hb := h.pos
  have hp : 0 ≤ 10 * b ^ 2 * L := by positivity
  have hr (i : I) (a : R) : |applyLeft A (point g b) i a| ≤ L * b := by
    calc
      _ ≤ ∑ j, |A i j * point g b j a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, L * point g b j a := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_pos (h.positive j a)]
        exact mul_le_mul_of_nonneg_right (ha i j) (h.positive j a).le
      _ = _ := by rw [← mul_sum, h.colSum]
  calc
    _ ≤ ∑ _i : I, ∑ _a : R, (2 * (L * b)) ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
      rw [← sq_abs (-2 * _), abs_mul]
      norm_num
      exact pow_le_pow_left₀ (by positivity) (by linarith [hr i a]) _
    _ = (10 * b ^ 2 * L) ^ 2 := by
      simp only [sum_const, card_univ, h.width, nsmul_eq_mul, h.rows]
      norm_num
      ring
    _ ≤ _ := pow_le_pow_left₀ hp he _

theorem Five.small_data (h : Five g b) (hμ : 0 < μ) (hL : 0 ≤ L)
    (ha : ∀ i j, |A i j| ≤ L) (hl : L ≤ μ / 100) (he : 10 * b ^ 2 * L ≤ ε) :
    Certificate A μ ε (μ * b ^ 2 / 10) (point g b) := by
  have hb := h.pos
  have hp : 0 ≤ 10 * b ^ 2 * L := by positivity
  apply h.certificate hμ (fun i j => (ha i j).trans hl) (hp.trans he)
  exact h.residual_bound hL ha he

end KMeans.Barrier
