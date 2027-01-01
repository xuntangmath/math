import SinkhornMarkov.Exact
import SinkhornMarkov.Output
import SinkhornMarkov.History
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-!
# No polylogarithmic round guarantee for inexact Sinkhorn value iteration

At discount 1/2, even the fixed instance `strict` defeats all positive learning
rates, inner iteration counts, and initial tables, with both the averaged
and last-policy outputs. See `no_polylog` and `persistent_error`.
-/

noncomputable section
open Filter Topology Real Polynomial
namespace SinkhornMarkov

/-- The paper evaluates the final rounded coupling exactly. -/
def error (I : Instance) (o : Output) (η : ℕ → ℝ) (m : ℕ → ℕ) (v₀ : Bool → Table)
    (a : State) (K : ℕ) : ℝ :=
  |pathValue I (stationary (outputPolicy I o η m v₀ a K)) a - transport I a|

lemma error_of_mass (I : Instance) (o : Output) {η : ℕ → ℝ} {m : ℕ → ℕ}
    (hη : ∀ n, 0 < η n) (hm : ∀ n, 0 < m n) (v₀ : Bool → Table)
    (a : State) {K : ℕ} (hK : 0 < K) {b : ℝ} (hb : ∀ k < K, b ≤ plans I η k bridge) :
    b / 6 ≤ error I o η m v₀ a K := by
  obtain ⟨hP, hcost⟩ := output_bound I o hη hm v₀ a hK hb
  have hgap := value_gap I hP hcost a
  rw [error, ← stationary_value I hP, transport_eq, distance_eq]
  exact (le_trans (le_of_eq (by ring : b/6 = (1/2) * (b/3))) hgap).trans (le_abs_self _)

/-- K includes the product initialization. Both output conventions incur
at least 1/(12(K+1)) error at every starting state. -/
theorem error_lower (I : Instance) (o : Output) {η : ℕ → ℝ} {m : ℕ → ℕ}
    (hη : ∀ n, 0 < η n) (hm : ∀ n, 0 < m n) (v₀ : Bool → Table)
    (a : State) {K : ℕ} (hK : 0 < K) :
    1 / (12 * ((K : ℝ) + 1)) ≤ error I o η m v₀ a K := by
  refine le_trans ?_ (error_of_mass I o hη hm v₀ a hK (fun _ hk => slow_before I hη hk))
  exact le_of_eq (by field_simp; ring)

/-- The policy loss at the optimal continuation value already has order
at least 1/K. This applies even to the rounded last iterate by itself. -/
theorem policy_error_lower (I : Instance) (o : Output) {η : ℕ → ℝ} {m : ℕ → ℕ}
    (hη : ∀ n, 0 < η n) (hm : ∀ n, 0 < m n) (v₀ : Bool → Table)
    (a s : State) {K : ℕ} (hK : 0 < K) :
    1 / (24 * ((K : ℝ) + 1)) ≤
      bellman I (outputPolicy I o η m v₀ a K) (optimum I) s - optimum I s := by
  obtain ⟨hP, hcost⟩ := output_bound I o hη hm v₀ a hK (fun _ hk => slow_before I hη hk)
  rw [greedy_gap I hP]
  have h := mul_le_mul_of_nonneg_right I.gap ((hP s).nonneg costly)
  have he : 1 / (24 * ((K : ℝ) + 1)) = (1/4) * (1 / (2 * ((K : ℝ) + 1)) / 3) := by
    field_simp
    ring
  rw [he]
  linarith [hcost s]

/-- Specialization to one concrete instance, constant m and constant step size. -/
theorem fixed_m_lower (o : Output) {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m)
    (v₀ : Bool → Table) (a : State) {K : ℕ} (hK : 0 < K) :
    1 / (12 * ((K : ℝ) + 1)) ≤ error strict o (fun _ => η) (fun _ => m) v₀ a K :=
  error_lower strict o (fun _ => hη) (fun _ => hm) v₀ a hK

/-- Step sizes bounded away from zero give a strictly positive error floor
on the four-distinct-cost example, for every number of rounds and sweeps. -/
theorem persistent_error (o : Output) {η : ℕ → ℝ} {m : ℕ → ℕ}
    {r : ℝ} (hr : 0 < r) (hη : ∀ n, r ≤ η n) (hm : ∀ n, 0 < m n)
    (v₀ : Bool → Table) (a : State) {K : ℕ} (hK : 0 < K) :
    0 < (1 - exp (-r / 20)) / 24 ∧
    (1 - exp (-r / 20)) / 24 ≤ error strict o η m v₀ a K := by
  constructor
  · exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (by norm_num)
  · refine le_trans ?_ (error_of_mass strict o (fun n => hr.trans_le (hη n)) hm v₀ a hK
      (fun k _ => persistent_entry hr hη k))
    exact le_of_eq (by ring)

theorem necessary_rounds (I : Instance) (o : Output) {η : ℕ → ℝ} {m : ℕ → ℕ}
    (hη : ∀ n, 0 < η n) (hm : ∀ n, 0 < m n) (v₀ : Bool → Table)
    (a : State) {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε)
    (h : error I o η m v₀ a K ≤ ε) : 1 / (12 * ε) - 1 ≤ (K : ℝ) := by
  have h₁ := (div_le_iff₀ (by positivity)).mp ((error_lower I o hη hm v₀ a hK).trans h)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

/-- At γ=1/2 a polynomial in the effective horizon and log(1/ε) restricts
to a univariate polynomial p. For every such p and all sufficiently small
positive ε, even p(log(1/ε)) *updates* fail. The tuning parameters can be
chosen after ε, and the number of sweeps need not be uniformly bounded. -/
theorem no_polylog (p : ℝ[X]) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (o : Output) (η : ℕ → ℝ) (m : ℕ → ℕ) (v₀ : Bool → Table) (a : State),
      (∀ n, 0 < η n) → (∀ n, 0 < m n) →
      ∀ N : ℕ, (N : ℝ) ≤ p.eval (log (1/ε)) → ε < error strict o η m v₀ a (N+1) := by
  have hlog : Tendsto (fun ε : ℝ => log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hsmall := ((p + C 2).tendsto_div_exp_atTop.comp hlog).eventually_lt_const
    (show (0 : ℝ) < 1/12 by norm_num)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε h hε
  change 0 < ε at hε
  change (p + C 2).eval (log (1 / ε)) / exp (log (1 / ε)) < 1/12 at h
  rw [eval_add, eval_C, exp_log (by positivity), div_div_eq_mul_div, div_one] at h
  intro o η m v₀ a hη hm N hN
  apply lt_of_lt_of_le _ (error_lower strict o hη hm v₀ a (Nat.succ_pos N))
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hN hε.le]

end SinkhornMarkov
