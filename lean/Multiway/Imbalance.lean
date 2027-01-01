import Multiway.Hindsight

/-! An elementary exponential moment bound for negative-drift count
differences. No concentration theorem or asymptotic limit is assumed. -/

noncomputable section
namespace Multiway
open Item

def ratio (i j : Item) (w : History) : ℝ :=
  (3/2 : ℝ) ^ counts w i / (3/2 : ℝ) ^ counts w j

theorem ratio_pos (i j : Item) (w : History) : 0 < ratio i j w := by
  unfold ratio
  positivity

private theorem nat_le_pow (n : ℕ) : (n : ℝ) ≤ (3/2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
      rw [Nat.cast_succ, pow_succ]
      linarith
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num

theorem deficit_le_ratio (i j : Item) (w : History) :
    deficit i j w ≤ ratio i j w := by
  by_cases h : counts w j ≤ counts w i
  · refine (nat_le_pow (counts w i - counts w j)).trans ?_
    unfold ratio
    apply le_of_eq
    rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel h]
  · simpa [deficit, Nat.sub_eq_zero_of_le (le_of_not_ge h)] using (ratio_pos i j w).le

theorem ratio_drift {i j : Item} (hij : i ≠ j) (hp : 3 * prob i ≤ 2 * prob j)
    (w : History) : one (fun k => ratio i j (k :: w)) ≤ ratio i j w + 0 := by
  have step (k : Item) : ratio i j (k :: w) = ratio i j w +
      (if i = k then ratio i j w / 2 else 0) - (if j = k then ratio i j w / 3 else 0) := by
    by_cases hi : i = k
    · subst k
      simp [ratio, counts, arrive, hij.symm, pow_succ]
      ring
    by_cases hj : j = k
    · subst k
      simp [ratio, counts, arrive, hij, pow_succ]
      ring
    simp [ratio, counts, arrive, hi, hj]
  unfold one
  simp_rw [step]
  simp [mul_add, mul_sub, mul_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, prob_sum]
  linarith [mul_le_mul_of_nonneg_right hp (ratio_pos i j w).le]

theorem deficit_mean {i j : Item} (hij : i ≠ j) (hp : 3 * prob i ≤ 2 * prob j)
    (t : ℕ) : mean t (deficit i j) ≤ 1 := by
  refine (mean_mono t (deficit_le_ratio i j)).trans ?_
  simpa [ratio, counts] using drift (ratio i j) 0 (ratio_drift hij hp) t

theorem offline_lower (t : ℕ) :
    (t : ℝ) / 5 - 4 ≤ mean t (fun w => (opt (counts w) : ℝ)) := by
  have hab := deficit_mean (i := a) (j := b) (by decide) (by norm_num [prob]) t
  have hac := deficit_mean (i := a) (j := c) (by decide) (by norm_num [prob]) t
  have hbd := deficit_mean (i := b) (j := d) (by decide) (by norm_num [prob]) t
  have hce := deficit_mean (i := c) (j := e) (by decide) (by norm_num [prob]) t
  apply le_trans _ (mean_mono t pathwise_lower)
  rw [mean_sub, mean_sub, mean_sub, mean_sub, mean_add, mean_add, mean_count, mean_count,
    mean_count]
  simp only [prob]
  linarith

end Multiway
