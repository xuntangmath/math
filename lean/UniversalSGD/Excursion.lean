import UniversalSGD.LowerBound

/-!
# Consequence for distance control

An accurate output on the far problem requires a large displacement with
constant probability on the near problem. No assumption on update rules or
internal iterates is needed.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace UniversalSGD

/-- Probability of an output event, averaged over the independent samples. -/
def chance (A : Rule) (k : ℕ) (P : Law) (s : Set ℝ) : ℝ≥0∞ :=
  P.iid k fun zs => (A zs : Measure ℝ) s

theorem threshold_split (A : Rule) (k : ℕ) (P : Law) (t : ℝ) :
    ENNReal.ofReal (1 / 2) ≤ chance A k P (Iio t) ∨
    ENNReal.ofReal (1 / 2) ≤ chance A k P (Ici t) := by
  have h : 1 ≤ chance A k P (Iio t) + chance A k P (Ici t) := by
    apply Law.iid_pair
    intro zs
    simpa only [Iio_union_Ici, measure_univ] using
      (measure_union_le (μ := (A zs : Measure ℝ)) (Iio t) (Ici t))
  by_contra! hn
  have hc := h.trans_lt (ENNReal.add_lt_add hn.1 hn.2)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, ENNReal.ofReal_one] at hc
  exact lt_irrefl _ hc

theorem Law.iid_mul_le (P : Law) (k : ℕ) (c : ℝ≥0∞) (F G : List ℝ → ℝ≥0∞)
    (h : ∀ zs, c * F zs ≤ G zs) : c * P.iid k F ≤ P.iid k G := by
  induction k generalizing F G with
  | zero => exact h []
  | succ k ih =>
    rw [iid, iid, ← expect_mul]
    exact P.expect_mono fun z => ih _ _ fun zs => h (z :: zs)

theorem chance_to_risk (A : Rule) (k : ℕ) (P : Law) (d b : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (h : ∀ x ∈ s, b ≤ objective d x - objective d d) :
    ENNReal.ofReal b * chance A k P s ≤ risk A k P d := by
  apply Law.iid_mul_le
  intro zs
  rw [← setLIntegral_const]
  exact le_trans (setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (h x hx)))
    (setLIntegral_le_lintegral s (loss d))

/-- If the expected gap at distance k is below (k-1)²/16, the same rule
reaches at least (k+1)/2 with probability ≥ 1/4 at distance one. -/
theorem forced_excursion (A : Rule) (k : ℕ) (hk : 2 ≤ k)
    (hfar : risk A k (shared k) k < ENNReal.ofReal (((k : ℝ) - 1) ^ 2 / 16)) :
    ∃ P, IsOracle P 1 (noise (2 * k) 1 k) ∧
      ENNReal.ofReal (1 / 4) ≤ chance A k P (Ici (((k : ℝ) + 1) / 2)) := by
  have hx : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hm : 1 ≤ 2 * (k : ℝ) := by linarith
  let t := ((k : ℝ) + 1) / 2
  refine ⟨_, contaminated_oracle hm 1 k, ?_⟩
  rcases threshold_split A k (shared k) t with hlo | hhi
  · have hb : ∀ x ∈ Iio t, ((k : ℝ) - 1) ^ 2 / 8 ≤ objective k x - objective k k := by
      intro x hxt
      change x < ((k : ℝ) + 1) / 2 at hxt
      rw [gap_eq]
      have h1 : (k : ℝ) - 1 ≤ 2 * (k - x) := by linarith
      nlinarith only [pow_le_pow_left₀ (by linarith) h1 2]
    have hu := chance_to_risk A k (shared k) k _ measurableSet_Iio hb
    apply False.elim
    apply hfar.not_ge
    calc
      _ = ENNReal.ofReal (((k : ℝ) - 1) ^ 2 / 8) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := (mul_le_mul_right hlo _).trans hu
  · calc
      _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ ≤ ENNReal.ofReal (commonProb (2 * (k : ℝ)) ^ k) * chance A k (shared k) (Ici t) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (all_shared_prob hk)) hhi
      _ ≤ _ := Law.iid_common _ _ (commonProb_mem hm) k _

end UniversalSGD
