import KMeans.Comparison

/-! Exchange (0,false) and (1,true) for each replicate. The first column then has
its high entries exclusively on positive observations. -/
noncomputable section
open Finset
namespace KMeans.Mixture
open Barrier

variable {J : Type*}

def exchange (J : Type*) : Rows J ≃ Rows J :=
  (Equiv.prodAssoc (Fin 5) Bool J).symm.trans <|
    (Equiv.prodCongr (Equiv.swap ((0 : Fin 5), false) (1, true)) (Equiv.refl J)).trans
    (Equiv.prodAssoc (Fin 5) Bool J)

variable [Fintype J]

theorem clean_score (a : ℝ) (V : Rows J → Fin 5 → ℝ) :
    pairing (ideal label (a ^ 2)) (gram V) =
      ∑ k, (∑ i, center a i * V i k) ^ 2 := by
  simp only [pairing, gram, ← center_gram, sq (∑ _, _), mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem center_zero (a : ℝ) (k : Fin 5) :
    ∑ i : Rows J, center a i * candidate J i k = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun u _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  by_cases hu : u = k <;> simp [center, label, candidate, point, hu]

theorem after_swap (a : ℝ) (J : Type*) [Fintype J] [Nonempty J] :
    ∑ i : Rows J, center a i * (candidate J ∘ exchange J) i 0 = a * side J / 2 := by
  have hb := (five J).pos
  have hsq : side J ^ 2 = 2 * (Fintype.card J : ℝ) := by
    unfold side
    rw [Real.sq_sqrt (by positivity), Fintype.card_prod, Fintype.card_bool]
    norm_num
  have hs (u : Fin 5) (j : J) :
      center a (u, true, j) * (candidate J ∘ exchange J) (u, true, j) 0 +
      center a (u, false, j) * (candidate J ∘ exchange J) (u, false, j) 0 =
      if u = 0 ∨ u = 1 then a / (2 * side J) else 0 := by
    by_cases h0 : u = 0
    · subst u
      norm_num [center, label, candidate, exchange, point, Equiv.swap_apply_def]
      field_simp
      ring
    by_cases h1 : u = 1
    · subst u
      norm_num [center, label, candidate, exchange, point, Equiv.swap_apply_def]
      field_simp
      ring
    simp [center, label, candidate, exchange, point, Equiv.swap_apply_def, h0, h1]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, hs]
  have hh (u : Fin 5) : (if u = 0 ∨ u = 1 then a / (2 * side J) else 0) =
      (if u = 0 then a / (2 * side J) else 0) +
      (if u = 1 then a / (2 * side J) else 0) := by
    by_cases hu : u = 0
    · subst u; norm_num
    · simp [hu]
  simp only [hh, sum_add_distrib]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin 5))) (t := (univ : Finset J))]
  simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  nlinarith [congrArg (fun x => a * x) hsq]

theorem exchange_gap (a : ℝ) (J : Type*) [Fintype J] [Nonempty J] :
    a ^ 2 * Fintype.card (Rows J) / 20 ≤
      pairing (ideal label (a ^ 2)) (gram (candidate J ∘ exchange J)) -
      pairing (ideal label (a ^ 2)) (gram (candidate J)) := by
  rw [clean_score, clean_score]
  simp only [center_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    sub_zero]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (0 : Fin 5)))
  rw [after_swap, (five J).rows]
  ring

theorem away_from_global [Nonempty J] {a μ : ℝ} (ha : 0 < a)
    {A : Rows J → Rows J → ℝ} (he : ∀ i j, |A i j - ideal label (a ^ 2) i j| ≤ a ^ 2 / 100)
    {W : Rows J → Fin 5 → ℝ} (hw : Global A μ W) :
    1 / 10000 < distSq (gram (candidate J)) (gram W) := by
  apply separated (sq_pos_of_pos ha) _ he (exchange J) (by positivity) (exchange_gap a J) hw
  intro i j
  unfold ideal
  split <;> simp [abs_of_nonneg (sq_nonneg a)]

theorem noiseless_spurious (J : Type*) [Fintype J] [Nonempty J] {a μ : ℝ}
    (ha : 0 < a) (hμ : a ^ 2 ≤ μ / 200) :
    let A := ideal (label (J := J)) (a ^ 2)
    Recovers 2 A (part label) ∧ Certificate A μ 0 (μ * side J ^ 2 / 10) (candidate J) ∧
    ¬ Global A μ (candidate J) := by
  obtain ⟨hr, hc⟩ := noiseless J ha hμ
  refine ⟨hr, hc, fun hg => ?_⟩
  have hh := away_from_global ha (by intro i j; rw [sub_self, abs_zero]; positivity) hg
  norm_num [distSq] at hh

end KMeans.Mixture
