import ExpertCoverage.Data
/-!
# Count fluctuations for the exact product law

The expected sum of the squared centered counts is at most N. A single
application of Markov's inequality therefore controls every count at once.
-/
noncomputable section
namespace ExpertCoverage
open Atom
variable {N : ℕ}

def dev (x : ℝ) (z : Atom) (D : Data N) := count D z - N * weight x z

def inc (x : ℝ) (z b : Atom) := (if b = z then (1 : ℝ) else 0) - weight x z

theorem inc_mean (x : ℝ) (z : Atom) : ∑ b, weight x b * inc x z b = 0 := by
  simp only [inc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_total]
  simp

private theorem inc_sq (x : ℝ) (z : Atom) :
    ∑ b, weight x b * (inc x z b)^2 = weight x z - weight x z ^ 2 := by
  have he (b : Atom) : weight x b * (inc x z b)^2 =
      (if b = z then weight x b * (1 - 2 * weight x z) else 0) +
      weight x b * (weight x z)^2 := by
    unfold inc
    split <;> ring
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, weight_total, Fintype.sum_ite_eq']
  ring

theorem dev_cons (x : ℝ) (z b : Atom) (D : Data N) :
    dev x z (Fin.cons b D : Data (N + 1)) = inc x z b + dev x z D := by
  simp only [dev, count, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, inc, Nat.cast_add,
    Nat.cast_one]
  ring

theorem count_moments (x : ℝ) (z : Atom) (N : ℕ) :
    avg x (dev x z (N := N)) = 0 ∧
    avg x (fun D : Data N => (dev x z D)^2) = N * (weight x z - weight x z ^ 2) := by
  induction N with
  | zero => simp [avg, dev, count]
  | succ n ih =>
    constructor
    · rw [avg_succ]
      simp only [dev_cons, avg_add, avg_const, ih.1, add_zero, inc_mean]
    · rw [avg_succ]
      simp only [dev_cons, add_sq, avg_add, avg_mul, avg_const, ih.1, ih.2, mul_zero,
        add_zero, mul_add, Finset.sum_add_distrib]
      rw [inc_sq, ← Finset.sum_mul, weight_total]
      push_cast
      ring

def scatter (x : ℝ) (D : Data N) := ∑ z, dev x z D ^ 2

theorem scatter_bound (x : ℝ) (N : ℕ) : avg x (scatter x (N := N)) ≤ N := by
  have he : avg x (scatter x (N := N)) = ∑ z, avg x (fun D : Data N => dev x z D ^ 2) := by
    simp only [avg, scatter, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  calc
    _ ≤ ∑ z, N * weight x z := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [(count_moments x z N).2]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = N := by rw [← Finset.mul_sum, weight_total, mul_one]

def Typical (x w : ℝ) (D : Data N) : Prop := ∀ z, |dev x z D| ≤ w * x ^ 4

open scoped Classical in
def prob (x : ℝ) (E : Data N → Prop) := avg x (fun D => if E D then 1 else 0)

theorem typical_prob {x w : ℝ} (hx : 2 ≤ x) (hw : 1 ≤ w) (hN : (N : ℝ) = x ^ 8) :
    1 - 1 / w ^ 2 ≤ prob x (Typical x w (N := N)) := by
  classical
  have hw0 : 0 < w := by linarith
  have hx0 : 0 < x := by linarith
  have hn : 0 < (N : ℝ) := by rw [hN]; positivity
  have h (D : Data N) : w^2 * (N : ℝ) ≤
      w^2 * (N : ℝ) * (if Typical x w D then 1 else 0) + scatter x D := by
    split
    · rw [mul_one]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rename_i hb
      unfold Typical at hb
      push Not at hb
      obtain ⟨z, hz⟩ := hb
      rw [mul_zero, zero_add]
      calc
        _ = (w * x ^ 4)^2 := by rw [hN]; ring
        _ ≤ |dev x z D|^2 := by gcongr
        _ = (dev x z D)^2 := sq_abs _
        _ ≤ _ := Finset.single_le_sum (f := fun a => dev x a D ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
  have h' := avg_mono hx h
  rw [avg_const, avg_add, avg_mul] at h'
  unfold prob
  apply le_of_mul_le_mul_left _ (show 0 < w^2 * (N : ℝ) by positivity)
  rw [show w^2 * (N : ℝ) * (1 - 1 / w ^ 2) = w^2 * (N : ℝ) - N by field_simp]
  linarith only [h', scatter_bound x N]

end ExpertCoverage
