import ExpertCoverage.FourthMoment
import ExpertCoverage.Split

/-!
# Expected loss for the split algorithm

The offline data consist of B independent blocks, each containing m
independent observations. Their joint likelihood is the product of all
B m individual record probabilities.
-/
noncomputable section
namespace ExpertCoverage.Split
open State
variable {m B T : ℕ} {x w L : ℝ}

def mean (x : ℝ) (F : Blocks m B → ℝ) :=
  ∑ D, (∏ i, likelihood x (D i)) * F D

theorem mean_const (x a : ℝ) (m B : ℕ) : mean x (fun _ : Blocks m B => a) = a := by
  have h : ∑ D : Data m, likelihood x D = 1 := by simpa [avg] using avg_const x m 1
  unfold mean
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin B) (D : Data m) => likelihood x D)]
  simp [h]

open scoped Classical in
theorem independent (x : ℝ) (B : ℕ) (E : Data m → Prop) :
    mean x (fun D : Blocks m B => if ∀ i, E (D i) then 1 else 0) = prob x E ^ B := by
  classical
  have he : prob x E ^ B = ∏ _ : Fin B, prob x E := by simp
  rw [he]
  unfold prob avg mean
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  dsimp only
  split
  · rename_i h
    simp [h]
  · rename_i h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

def risk (P : Penalty) (x L : ℝ) (m T : ℕ) :=
  mean x (fun D : Blocks m (T+1) => loss x (run P x L T D).π)

theorem risk_ge (P : Penalty) (h : Scale x w L m) (ht : 0 < T) :
    gap x * (1 - ((T+1:ℕ):ℝ) * (20 / w^4)) ≤ risk P x L m T := by
  classical
  let E : Data m → Prop := Typical x w
  have hp : 0 ≤ prob x E := by
    unfold prob avg
    refine Finset.sum_nonneg fun D _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => weight_nonneg h.hx _) ?_
    dsimp only
    split <;> norm_num
  have hq : 1 - 20 / w^4 ≤ prob x E := typical_prob_fourth h.hx h.hw h.hN
  have he : 1 - ((T+1:ℕ):ℝ) * (20 / w^4) ≤ prob x E ^ (T+1) := by
    have ha := one_add_mul_le_pow (a := prob x E - 1) (by linarith) (T+1)
    rw [add_sub_cancel] at ha
    exact le_trans (by
      linarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (T+1))]) ha
  have hg := (gap_bounds h.hx).1.le
  refine (mul_le_mul_of_nonneg_left he hg).trans ?_
  rw [← independent]
  unfold risk mean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ =>
    Finset.prod_nonneg fun j _ => weight_nonneg h.hx _)
  dsimp only
  rw [loss_formula]
  split
  · rename_i hd
    rw [if_pos (wrong P h D hd ht), mul_one]
  · rw [mul_zero]
    split <;> simp [hg]

end ExpertCoverage.Split
