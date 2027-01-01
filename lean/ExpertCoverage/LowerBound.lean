import ExpertCoverage.Comparison

/-!
# From action selection to finite-sample risk

A learner may use an arbitrary positive stopping time and any greedy
tie-breaking rule. The procedure is non-vacuous by `fixed_run`.
-/
noncomputable section
namespace ExpertCoverage
open State
variable {N : ℕ} {x w L : ℝ}

def IsVILCB (P : Penalty) (x L : ℝ) (A : Data N → Policy) : Prop :=
  ∀ D, ∃ t, 0 < t ∧ Greedy (iterate P x L D t) (A D)

theorem fixed_run (P : Penalty) (x L : ℝ) (N t : ℕ) (ht : 0 < t) :
    IsVILCB P x L (fun D : Data N => greedy (iterate P x L D t)) :=
  fun _ => ⟨t, ht, greedy_spec _⟩

def risk (x : ℝ) (A : Data N → Policy) := avg x fun D => loss x (A D)

theorem prob_mono (hx : 2 ≤ x) {E F : Data N → Prop} (h : ∀ D, E D → F D) :
    prob x E ≤ prob x F := by
  classical
  apply avg_mono hx
  intro D
  by_cases he : E D
  · simp [he, h D he]
  · simp [he]
    split <;> norm_num

theorem risk_identity (x : ℝ) (A : Data N → Policy) :
    risk x A = gap x * prob x (fun D => A D start = true) := by
  classical
  unfold risk prob
  rw [← avg_mul]
  congr 1
  funext D
  rw [loss_formula]
  split <;> simp_all

theorem sqrt_budget (hN : (N : ℝ) = x^8) : Real.sqrt N = x ^ 4 := by
  rw [hN, show x^8 = (x^4)^2 by ring, Real.sqrt_sq (by positivity)]

/-- `C x` is inside the proposed interval and is the *least* valid
single-policy concentrability constant. -/
theorem admissible (hx : 2 ≤ x) (hN : (N : ℝ) = x^8) :
    1 + 1 / (N : ℝ) ≤ C x ∧ C x ≤ 2 ∧ ∀ c, Covers x c ↔ C x ≤ c := by
  have h1 : 1 ≤ x := by linarith
  have hx2 : 1 ≤ x^2 := by nlinarith
  rw [hN, C]
  refine ⟨add_le_add_right (one_div_le_one_div_of_le (by linarith)
    (pow_le_pow_right₀ h1 (by decide : 2 ≤ 8))) _, ?_, exact_coverage hx⟩
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hx2]

/-- Finite-sample lower bound. The high-probability statement identifies
the exact loss, in addition to lower bounding its expectation. -/
theorem finite_failure (P : Penalty) (h : Scale x w L N) {A : Data N → Policy} (ha : IsVILCB P x L A) :
    1 - 1 / w^2 ≤ prob x (fun D => loss x (A D) = 1 / Real.sqrt N) ∧
    (1 - 1 / w^2) / Real.sqrt N ≤ risk x A := by
  have he : 1 - 1 / w^2 ≤ prob x (fun D => A D start = true) := by
    refine (typical_prob h.hx h.hw h.hN).trans (prob_mono h.hx ?_)
    intro D hd
    obtain ⟨_, ht, hg⟩ := ha D
    exact h.wrong_action P hd ht hg
  constructor
  · apply he.trans
    apply prob_mono h.hx
    intro D hD
    rw [loss_formula, if_pos hD, gap, sqrt_budget h.hN]
  · rw [risk_identity, sqrt_budget h.hN, ← one_div_mul_eq_div, ← gap]
    exact mul_le_mul_of_nonneg_left he (gap_bounds h.hx).1.le

/-- The two terms in the question, specialized only in the state count. -/
def benchmark (N : ℕ) (c : ℝ) :=
  3 / (N : ℝ) + Real.sqrt (3 * (c - 1) / (N : ℝ))

theorem benchmark_le (hx : 2 ≤ x) (hN : (N : ℝ) = x^8) :
    benchmark N (C x) ≤ 5 / x^5 := by
  have hx0 : 0 < x := by linarith
  have hh : 1 ≤ x := by linarith
  have hf : 3 / (N : ℝ) ≤ 3 / x^5 := by
    rw [hN]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hh (by decide : 5 ≤ 8))
  have hg : Real.sqrt (3 * (C x - 1) / (N : ℝ)) ≤ 2 / x^5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [C, add_sub_cancel_left, hN]
    field_simp
    norm_num
  unfold benchmark
  exact (add_le_add hf hg).trans_eq (by rw [← add_div]; norm_num)

end ExpertCoverage
