import KMeans.SDP

/-! Above a simple deterministic separation margin, recovery and the bad
second-order points occur on the same instance. The constants here are
sufficient for a counterexample and are not intended to be sharp. -/
noncomputable section
open Finset
namespace KMeans

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]
  {p : I → P} {Z A : I → I → ℝ} {m : ℝ}

def entryError (W V : I → I → ℝ) := ∑ i, ∑ j, |W i j - V i j|

theorem error_pos (hne : Z ≠ A) : 0 < entryError Z A := by
  by_contra! h
  have hr (i : I) : 0 ≤ ∑ j, |Z i j - A i j| := sum_nonneg fun _ _ => abs_nonneg _
  have he := le_antisymm h (sum_nonneg fun i _ => hr i)
  apply hne
  funext i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => hr i)).mp he i (mem_univ _)
  have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (Z i j - A i j))).mp hi j
    (mem_univ _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hj)

theorem error_entry (hp : Function.Surjective p) (hz : SDP 2 Z) (i j : I) :
    |Z i j - part p i j| ≤ excess p Z i + excess p Z j + 2 * spill p Z i j -
      (Z i j - part p i j) := by
  have hi := excess_nonneg hp hz i
  have hj := excess_nonneg hp hz j
  have hs := spill_nonneg hz p i j
  refine abs_le.mpr ⟨by linarith, ?_⟩
  by_cases he : p j = p i
  · have hd (u : I) : Z u u - part p u u ≤ excess p Z u := by
      unfold excess
      exact le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (by norm_num) (sum_nonneg fun v _ => spill_nonneg hz p u v))
        (inv_pos.mpr (count_pos hp _)).le)
    have h1 := hd i
    have h2 := hd j
    simp only [part, he, if_true] at h1 h2 ⊢
    linarith [hz.offdiag i j]
  · simp only [part, spill, if_neg he]
    linarith

theorem balanced_size (hc : Fintype.card P = 2) (hm : ∀ k, count p k = m) :
    (Fintype.card I : ℝ) = 2 * m := by
  calc
    _ = ∑ _i : I, (1 : ℝ) := by simp
    _ = ∑ _k : P, m := by
      rw [← sum_fiberwise univ p (fun _ => (1 : ℝ))]
      exact sum_congr rfl fun k _ => by rw [← hm k]; simp [count, fiber]
    _ = _ := by simp [hc]

theorem error_bound (hp : Function.Surjective p) (hc : Fintype.card P = 2)
    (hm : ∀ k, count p k = m) (hm0 : 0 < m) (hz : SDP 2 Z) :
    entryError Z (part p) ≤ 10 * escaped p Z := by
  have he : ∑ i, excess p Z i = 2 * escaped p Z * m⁻¹ := by
    simp only [excess, hm, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hz.trace, part_trace hp, hc, escaped]
    ring
  have hr (i : I) : (∑ j, |Z i j - part p i j|) ≤
      Fintype.card I * excess p Z i + (2 * escaped p Z * m⁻¹) + 2 * outside p Z i := by
    refine le_trans (sum_le_sum (s := univ) fun j _ => error_entry hp hz i j) ?_
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, hz.row, part_row hp, he, outside]
    exact le_of_eq (by ring)
  refine le_trans (sum_le_sum (s := univ) fun i _ => hr i) ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, he,
    balanced_size hc hm]
  unfold escaped
  apply le_of_eq
  field_simp
  ring

/-- The ideal scalar two-center Gram matrix, with squared center magnitude w. -/
def ideal (p : I → P) (w : ℝ) (i j : I) := if p j = p i then w else -w

omit [Fintype P] in
theorem signal_gap (hp : Function.Surjective p) (hz : SDP 2 Z) (w : ℝ) :
    ∑ i, ∑ j, ideal p w i j * (Z i j - part p i j) = -2 * w * escaped p Z := by
  have he (i j : I) : ideal p w i j * (Z i j - part p i j) =
      w * (Z i j - part p i j) - 2 * w * spill p Z i j := by
    by_cases hij : p j = p i <;> simp [ideal, spill, part, hij]; ring
  simp only [he, sum_sub_distrib, ← mul_sum, hz.row, part_row hp, sub_self, mul_zero,
    zero_sub, sum_neg_distrib, escaped, outside]
  ring

/-- Recovery follows from an explicit neighbourhood of the ideal data.
No Gaussian recovery theorem or dual certificate is assumed. -/
theorem recover_two (hp : Function.Surjective p) (hc : Fintype.card P = 2)
    (hm : ∀ k, count p k = m) (hm0 : 0 < m) {w : ℝ} (hw : 0 < w)
    (ha : ∀ i j, |A i j - ideal p w i j| ≤ w / 10) :
    Recovers 2 A (part p) := by
  refine ⟨hc ▸ part_sdp hp, fun Z hz hne => ?_⟩
  have he := error_bound hp hc hm hm0 hz
  have hpos : 0 < escaped p Z := by linarith [error_pos hne]
  have hb (i j : I) : A i j * Z i j - A i j * part p i j ≤
      ideal p w i j * (Z i j - part p i j) + w / 10 * |Z i j - part p i j| := by
    have hu := mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg (Z i j - part p i j))
    rw [← abs_mul] at hu
    linarith [(le_abs_self _).trans hu]
  have hf := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hb i j
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, signal_gap hp hz] at hf
  have ht := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ w / 10)
  unfold entryError at ht
  unfold loss
  linarith [mul_pos hw hpos]

end KMeans
