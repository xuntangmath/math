import KMeans.Mixture

/-! Permuting rows preserves feasibility and the log penalty. A strict gain
in the data term therefore separates a candidate from all global maximizers
of the logarithmic formulation. -/
noncomputable section
open Finset
namespace KMeans.Barrier

variable {I R : Type*} [Fintype I] [Fintype R]

def value (A : I → I → ℝ) (μ : ℝ) (U : I → R → ℝ) :=
  pairing A (gram U) + μ * ∑ i, ∑ a, Real.log (U i a)

/-- Global maximization over strictly positive feasible factors of the same width. -/
def Global (A : I → I → ℝ) (μ : ℝ) (V : I → R → ℝ) :=
  Feasible 2 V ∧ (∀ i k, 0 < V i k) ∧
    ∀ W : I → R → ℝ, Feasible 2 W → (∀ i k, 0 < W i k) → value A μ W ≤ value A μ V

theorem perm_feasible {U : I → R → ℝ} (h : Feasible 2 U) (e : I ≃ I) :
    Feasible 2 (U ∘ e) := by
  refine ⟨fun i k => h.nonneg _ _, fun i => ?_, ?_⟩
  · exact (Equiv.sum_comp e (gram U (e i))).trans (h.row (e i))
  · exact (Equiv.sum_comp e (fun i => gram U i i)).trans h.trace

theorem global_order {V : I → R → ℝ} {A : I → I → ℝ} {μ : ℝ}
    (h : Global A μ V) (e : I ≃ I) : pairing A (gram (V ∘ e)) ≤ pairing A (gram V) := by
  have hh := h.2.2 _ (perm_feasible h.1 e) (fun i k => h.2.1 _ _)
  unfold value at hh
  simp only [Function.comp_apply] at hh
  rw [Equiv.sum_comp e (fun i => ∑ a, Real.log (V i a))] at hh
  exact le_of_add_le_add_right hh

theorem perm_dist (U V : I → R → ℝ) (e : I ≃ I) :
    distSq (gram (U ∘ e)) (gram (V ∘ e)) = distSq (gram U) (gram V) := by
  let f (i j : I) := (gram U i j - gram V i j) ^ 2
  calc
    _ = ∑ i, ∑ j, f (e i) j := sum_congr rfl fun i _ => Equiv.sum_comp e (f (e i))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, f i j)

theorem entry_near {Z W : I → I → ℝ} (h : distSq Z W ≤ 1 / 10000) :
    entryError Z W ≤ Fintype.card I / (100 : ℝ) := by
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × I)) (fun _ => (1 : ℝ))
    (fun x => |Z x.1 x.2 - W x.1 x.2|)
  simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at hh
  change entryError Z W ^ 2 ≤ _ * distSq Z W at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
  nlinarith [show (0 : ℝ) ≤ Fintype.card I by positivity]

theorem pairing_difference {A B Z : I → I → ℝ} {L : ℝ}
    (ha : ∀ i j, |A i j - B i j| ≤ L) (hz : SDP 2 Z) :
    pairing A Z - pairing B Z ≤ L * Fintype.card I := by
  have he (i : I) : ∑ j, (A i j * Z i j - B i j * Z i j) ≤ L := by
    calc
      _ ≤ ∑ j, L * Z i j := by
        refine sum_le_sum fun j _ => ?_
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (ha i j)) (hz.nonneg i j)
      _ = _ := by rw [← mul_sum, hz.row, mul_one]
  have hs := sum_le_sum (s := univ) fun i _ => he i
  simpa only [pairing, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm L] using hs

theorem score_near {B Z W : I → I → ℝ} {w : ℝ} (hw : 0 < w)
    (hb : ∀ i j, |B i j| ≤ w) (hd : distSq Z W ≤ 1 / 10000) :
    pairing B Z - pairing B W ≤ w * (Fintype.card I / (100 : ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (entry_near hd) hw.le)
  simp only [pairing, entryError, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i j) (abs_nonneg _))

/-- If a permutation earns at least n w / 20 on the clean data, the gain
persists under entrywise perturbations and small changes of the Gram matrix. -/
theorem separated {A B : I → I → ℝ} {w μ : ℝ} (hw : 0 < w)
    (hb : ∀ i j, |B i j| ≤ w) (ha : ∀ i j, |A i j - B i j| ≤ w / 100)
    {U V : I → R → ℝ} (e : I ≃ I) (hn : (0 : ℝ) < Fintype.card I)
    (hg : w * Fintype.card I / 20 ≤ pairing B (gram (U ∘ e)) - pairing B (gram U))
    (hv : Global A μ V) :
    1 / 10000 < distSq (gram U) (gram V) := by
  by_contra! hd
  have hr' := score_near hw hb (Z := gram (U ∘ e)) (W := gram (V ∘ e))
    (by rw [perm_dist]; exact hd)
  have hl' := score_near hw hb (Z := gram V) (W := gram U) (by
    refine le_trans (le_of_eq ?_) hd
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  have ho := global_order hv e
  have he := pairing_difference ha (SDP.of_factor hv.1)
  have ha' (i j : I) : |B i j - A i j| ≤ w / 100 := by rw [abs_sub_comm]; exact ha i j
  have he' := pairing_difference ha' (SDP.of_factor (perm_feasible hv.1 e))
  linarith [mul_pos hw hn]

end KMeans.Barrier
