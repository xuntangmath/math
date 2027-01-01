import Multiway.Drift
import Multiway.Imbalance

/-! Uniform lower bound against the actual hindsight optimum, for every
greedy policy on every subset of the basic jobs. -/

noncomputable section
namespace Multiway
open Item Job

theorem absent_zero {P : Policy} {S : Finset Job} (h : Greedy P S) {j : Job}
    (hj : j ∉ S) (w : History) : (P.run w).done j = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [done_step, ih, zero_add]
    cases hm : P.move w i with
    | none => rfl
    | some k =>
      have hne : j ≠ k := fun heq => hj (heq ▸ h.only w i k hm)
      simp [increment, single, hne]

/-- If a pair is excluded, the corresponding type can only be served
by triples, whose count is at most the number of A arrivals. -/
theorem missing_upper {P : Policy} (h : (∀ w, (P.run w).done bd = 0) ∨
    (∀ w, (P.run w).done ce = 0)) (t : ℕ) : mean t (earned P) ≤ 3 * t / 16 := by
  have aux (i : Item) (hi : prob i = 3/40)
      (bound : ∀ w, value (P.run w).done ≤ 2 * counts w a + counts w i) :
      mean t (earned P) ≤ 3 * t / 16 := by
    have hreal (w : History) : earned P w ≤ 2 * (counts w a : ℝ) + counts w i := by
      unfold earned
      exact_mod_cast bound w
    apply (mean_mono t hreal).trans
    rw [mean_add, mean_scale, mean_count, mean_count, hi]
    norm_num [prob]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  rcases h with hl | hr
  · apply aux c rfl
    intro w
    have ha := online_fits P w a
    have hc := online_fits P w c
    simp only [load, value, hl] at *
    omega
  · apply aux b rfl
    intro w
    have ha := online_fits P w a
    have hb := online_fits P w b
    simp only [load, value, hr] at *
    omega

theorem online_upper {P : Policy} {S : Finset Job} (h : Greedy P S) (t : ℕ) :
    mean t (earned P) ≤ 3 * t / 16 := by
  by_cases hl : bd ∈ S
  · by_cases hr : ce ∈ S
    · exact forced_upper (forced_of_greedy h hl hr) t
    · exact missing_upper (.inr (absent_zero h hr)) t
  · exact missing_upper (.inl (absent_zero h hl)) t

/-- Expected regret, with both rewards evaluated on the same history. -/
def regret (P : Policy) (t : ℕ) : ℝ :=
  mean t (fun w => (opt (counts w) : ℝ) - earned P w)

def BoundedRegret (P : Policy) : Prop := ∃ K : ℝ, ∀ t : ℕ, regret P t ≤ K

theorem linear_regret {P : Policy} {S : Finset Job} (h : Greedy P S) (t : ℕ) :
    (t : ℝ) / 80 - 4 ≤ regret P t := by
  rw [regret, mean_sub]
  linarith [offline_lower t, online_upper h t]

theorem unbounded {P : Policy} {S : Finset Job} (h : Greedy P S) : ¬ BoundedRegret P := by
  rintro ⟨K, hK⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (80 * (K + 4))
  linarith [hK t, linear_regret h t]

theorem no_priority :
    ¬ ∃ (P : Policy) (S : Finset Job) (rank : Item → Job → ℕ),
        Priority P S rank ∧ BoundedRegret P := by
  rintro ⟨P, S, rank, h, hb⟩
  exact unbounded h.toGreedy hb

theorem every_ranking (S : Finset Job) (rank : Item → Job → ℕ) (R : Retention) (t : ℕ) :
    (t : ℝ) / 80 - 4 ≤ regret (ranked S rank R) t :=
  linear_regret (ranked_priority S rank R).toGreedy t

end Multiway
