import ExpertCoverage.Sampling

/-!
# Simultaneous control for logarithmically many batches

The one-batch second moment suffices for the full-data algorithm. For
the split version a fourth moment gives a vanishing bound after summing
over all the batches.
-/
noncomputable section
namespace ExpertCoverage
variable {x w : ℝ} {N : ℕ}

private theorem fourth_aux (a b : ℝ) (hb : b^2 ≤ 1) :
    (b + a)^4 ≤ a^4 + 4 * b * a^3 + 8 * a^2 + 3 := by
  have h1 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg b)
  linarith only [h1, h2, hb, sq_nonneg (a*b - b^2)]

theorem fourth_bound (hx : 2 ≤ x) (z : Atom) (N : ℕ) :
    avg x (fun D : Data N => dev x z D ^ 4) ≤ 4 * (N:ℝ)^2 := by
  have hw := weight_nonneg hx z
  have hw' : weight x z ≤ 1 :=
    (Finset.single_le_sum (f := weight x) (fun b _ => weight_nonneg hx b)
      (Finset.mem_univ z)).trans_eq (weight_total x)
  have hi (b : Atom) : inc x z b ^ 2 ≤ 1 := by
    unfold inc
    split <;> nlinarith
  induction N with
  | zero => simp [avg, dev, count]
  | succ n ih =>
    have hm := (count_moments x z n).2
    have hm' : avg x (fun D : Data n => dev x z D ^ 2) ≤ n := by
      rw [hm]
      exact (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (sq_nonneg _)).trans hw') (Nat.cast_nonneg n)).trans_eq (mul_one _)
    let M := avg x (fun D : Data n => dev x z D ^ 3)
    have hbound (b : Atom) : avg x (fun D : Data n => dev x z (Fin.cons b D : Data (n+1)) ^ 4)
        ≤ (4 * (n : ℝ)^2 + 8 * n + 3) + 4 * inc x z b * M := by
      simp only [dev_cons]
      have h := avg_mono hx (fun D : Data n => fourth_aux (dev x z D) (inc x z b) (hi b))
      simp only [avg_add, avg_const, avg_mul] at h
      unfold M
      linarith only [ih, h, hm']
    rw [avg_succ]
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      mul_le_mul_of_nonneg_left (hbound b) (weight_nonneg hx b)) ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, weight_total,
      show ∀ b, weight x b * (4 * inc x z b * M) = weight x b * inc x z b * (4 * M)
        from fun _ => by ring]
    rw [inc_mean]
    push_cast
    linarith

def quartic (x : ℝ) (D : Data N) := ∑ z, dev x z D ^ 4

theorem quartic_bound (hx : 2 ≤ x) (N : ℕ) :
    avg x (quartic x (N := N)) ≤ 20 * (N : ℝ)^2 := by
  have he : avg x (quartic x (N := N)) = ∑ z, avg x (fun D : Data N => dev x z D ^ 4) := by
    simp only [avg, quartic, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun z _ => fourth_bound hx z N)
  rw [sum_atom]
  linarith

theorem typical_prob_fourth (hx : 2 ≤ x) (hw : 1 ≤ w) (hN : (N : ℝ) = x ^ 8) :
    1 - 20 / w ^ 4 ≤ prob x (Typical x w (N := N)) := by
  classical
  have hw0 : 0 < w := by linarith
  have hx0 : 0 < x := by linarith
  have hn : 0 < (N : ℝ) := by rw [hN]; positivity
  have h (D : Data N) : w^4 * (N : ℝ)^2 ≤
      w^4 * (N : ℝ)^2 * (if Typical x w D then 1 else 0) + quartic x D := by
    split
    · rw [mul_one]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
    · rename_i hb
      unfold Typical at hb
      push Not at hb
      obtain ⟨z, hz⟩ := hb
      rw [mul_zero, zero_add]
      calc
        _ = (w * x ^ 4)^4 := by rw [hN]; ring
        _ ≤ |dev x z D|^4 := by gcongr
        _ = (dev x z D)^4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq_abs, pow_mul]
        _ ≤ _ := Finset.single_le_sum (f := fun a => dev x a D ^ 4)
          (fun _ _ => by positivity) (Finset.mem_univ z)
  have h' := avg_mono hx h
  rw [avg_const, avg_add, avg_mul] at h'
  unfold prob
  apply le_of_mul_le_mul_left _ (show 0 < w^4 * (N : ℝ)^2 by positivity)
  rw [show w^4 * (N : ℝ)^2 * (1 - 20 / w ^ 4) =
      w^4 * (N : ℝ)^2 - 20 * N^2 by field_simp]
  linarith only [h', quartic_bound hx N]

end ExpertCoverage
