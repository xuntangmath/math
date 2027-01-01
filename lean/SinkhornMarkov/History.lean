import SinkhornMarkov.Value
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# History-dependent bicausal couplings

On finite state spaces a coupling can be specified by its conditional laws
at finite joint histories. Histories below store the most recent previous
pair first. Expected costs use the finite tree recursion for each date and
an absolutely convergent series over dates. No stationary optimality theorem
is assumed.
-/

noncomputable section
open Finset
namespace SinkhornMarkov

abbrev Strategy := List State → State → Plan

/-- At every joint history, the next pair has the two prescribed marginals. -/
def Bicausal (π : Strategy) : Prop := ∀ h s, Feasible (π h s)

def stationary (P : Kernel) : Strategy := fun _ => P

/-- Conditional expected ground cost exactly n transitions into the future. -/
def stage (I : Instance) (π : Strategy) : ℕ → List State → State → ℝ
  | 0, _, s => I.cost s
  | n+1, h, s => ∑ t, π h s t * stage I π n (s :: h) t

def pathValue (I : Instance) (π : Strategy) (s : State) : ℝ :=
  ∑' n : ℕ, (1/2 : ℝ) ^ n * stage I π n [] s

def transport (I : Instance) (s : State) : ℝ :=
  sInf {x | ∃ π : Strategy, Bicausal π ∧ pathValue I π s = x}

lemma stage_bound (I : Instance) {π : Strategy} (hπ : Bicausal π)
    (n : ℕ) (h : List State) (s : State) :
    |stage I π n h s| ≤ ∑ t, |I.cost t| := by
  induction n generalizing h s with
  | zero =>
    exact single_le_sum (f := fun t => |I.cost t|) (fun _ _ => abs_nonneg _) (mem_univ s)
  | succ n ih =>
    rw [stage]
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ t, π h s t * (∑ u, |I.cost u|) := by
        apply sum_le_sum
        intro t _
        rw [abs_mul, abs_of_nonneg ((hπ h s).nonneg t)]
        exact mul_le_mul_of_nonneg_left (ih _ _) ((hπ h s).nonneg t)
      _ = _ := by rw [← sum_mul, (hπ h s).total, one_mul]

lemma discounted_summable (I : Instance) {π : Strategy} (hπ : Bicausal π) (s : State) :
    Summable fun n : ℕ => (1/2 : ℝ) ^ n * stage I π n [] s := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply Summable.of_norm_bounded (hg.mul_right (∑ t, |I.cost t|))
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2 : ℝ) ^ n)]
  exact mul_le_mul_of_nonneg_left (stage_bound I hπ n [] s) (by positivity)

lemma stage_lower (I : Instance) {π : Strategy} (hπ : Bicausal π)
    (n : ℕ) (h : List State) (s : State) :
    diagonalMean I ≤ stage I π (n+1) h s := by
  induction n generalizing h s with
  | zero =>
    have he := expect_optimum I (hπ h s)
    simp only [optimum, mul_add, sum_add_distrib, ← sum_mul, (hπ h s).total, one_mul] at he
    simp only [stage]
    have hpen : 0 ≤ penalty I.cost := (by norm_num : (0:ℝ) ≤ 1/2).trans I.gap
    linarith [mul_nonneg hpen ((hπ h s).nonneg costly)]
  | succ n ih =>
    rw [stage]
    calc
      _ = ∑ t, π h s t * diagonalMean I := by rw [← sum_mul, (hπ h s).total, one_mul]
      _ ≤ _ := sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (ih _ t) ((hπ h s).nonneg t)

theorem path_lower (I : Instance) {π : Strategy} (hπ : Bicausal π) (s : State) :
    optimum I s ≤ pathValue I π s := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs := discounted_summable I hπ s
  rw [pathValue, hs.tsum_eq_zero_add, pow_zero, one_mul, stage, optimum]
  apply add_le_add_right
  calc
    _ = ∑' n : ℕ, (1/2 : ℝ) ^ (n+1) * diagonalMean I := by
      simp only [pow_succ, tsum_mul_right]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    _ ≤ _ := ((summable_nat_add_iff 1).mpr (hg.mul_right (diagonalMean I))).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (stage_lower I hπ n [] s) (by positivity))
      ((summable_nat_add_iff 1).mpr hs)

lemma stage_stationary (I : Instance) (P : Kernel) (n : ℕ) (h : List State) (s : State) :
    stage I (stationary P) n h s = stage I (stationary P) n [] s := by
  induction n generalizing h s with
  | zero => rfl
  | succ n ih =>
    rw [stage, stage]
    exact sum_congr rfl fun t _ => congrArg (fun x => P s t * x)
      ((ih (s :: h) t).trans (ih [s] t).symm)

/-- The reported Bellman value really is the discounted expected ground cost. -/
theorem stationary_value (I : Instance) {P : Kernel} (hP : Valid P) :
    value I P = pathValue I (stationary P) := by
  have hb : Bicausal (stationary P) := fun _ => hP
  apply value_unique I hP
  funext s
  symm
  change pathValue I (stationary P) s = I.cost s + (1/2) *
    ∑ t, P s t * pathValue I (stationary P) t
  have he := (discounted_summable I hb s).tsum_eq_zero_add
  rw [pathValue, he, pow_zero, one_mul, stage]
  congr 1
  let f := fun t (n : ℕ) => P s t * ((1/2 : ℝ)^n * stage I (stationary P) n [] t)
  have hf : ∀ t ∈ univ, Summable (f t) := fun t _ =>
    (discounted_summable I hb t).mul_left (P s t)
  calc
    _ = ∑' n : ℕ, (1/2 : ℝ) * ∑ t, f t n := by
      apply tsum_congr
      intro n
      rw [stage, pow_succ, mul_sum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [stage_stationary I P n [s] t]
      unfold f stationary
      ring
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_finsetSum hf]
      simp only [f, tsum_mul_left, pathValue]

/-- For these chains, optimizing over arbitrary joint histories and over
stationary kernels gives exactly the same value at each initial pair. -/
theorem transport_eq (I : Instance) (s : State) : transport I s = distance I s := by
  rw [distance_eq]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨stationary (fun _ => synchronous), fun _ _ => synchronous_feasible, ?_⟩
    rw [← stationary_value I (fun _ => synchronous_feasible), synchronous_optimal]
    rfl
  · rintro _ ⟨π, hπ, rfl⟩
    exact path_lower I hπ s

end SinkhornMarkov
