import KMeans.Scaling
import KMeans.Recovery
import KMeans.Counterexample

/-! Two equal scalar clusters with means ±a. Each of the five pattern classes
contains equally many rows of each label. The ideal data gradient vanishes at
the positive factor. -/
noncomputable section
open Finset
namespace KMeans.Mixture
open Barrier

abbrev Rows (J : Type*) := Fin 5 × Bool × J
variable {J : Type*}

def label (i : Rows J) := i.2.1

def center (a : ℝ) (i : Rows J) := if label i then a else -a

def sample (a σ : ℝ) (z : Rows J → ℝ) (i : Rows J) (_ : Unit) := center a i + σ * z i

theorem onto (J : Type*) [Nonempty J] : Function.Surjective (label (J := J)) := by
  obtain ⟨u⟩ := ‹Nonempty J›
  exact fun k => ⟨(0,k,u), rfl⟩

theorem center_gram (a : ℝ) (i j : Rows J) :
    center a i * center a j = ideal label (a ^ 2) i j := by
  unfold center ideal
  cases label i <;> cases label j <;> norm_num <;> ring

theorem abs_center {a : ℝ} (ha : 0 < a) (i : Rows J) : |center a i| = a := by
  unfold center
  split <;> simp [abs_of_pos ha]

theorem perturbation {a σ d : ℝ} {z : Rows J → ℝ} (ha : 0 < a)
    (hd : d ≤ a) (hz : ∀ i, |σ * z i| ≤ d) (i j : Rows J) :
    |gram (sample a σ z) i j - ideal label (a ^ 2) i j| ≤ 3 * a * d := by
  have hd0 := (abs_nonneg _).trans (hz i)
  have he : gram (sample a σ z) i j - ideal label (a ^ 2) i j =
      center a i * (σ * z j) + center a j * (σ * z i) + (σ * z i) * (σ * z j) := by
    rw [← center_gram, gram, Fintype.sum_unique]
    unfold sample
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  simp only [abs_mul (center a _), abs_mul (σ * z i) (σ * z j), abs_center ha]
  nlinarith [mul_le_mul (hz i) (hz j) (abs_nonneg _) hd0,
    mul_le_mul_of_nonneg_left (hz i) ha.le, mul_le_mul_of_nonneg_left (hz j) ha.le]

variable [Fintype J]

theorem size (k : Bool) : count (label (J := J)) k = 5 * Fintype.card J := by
  rw [count, fiber, card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, label]
  cases k <;> simp

def side (J : Type*) [Fintype J] := Real.sqrt (Fintype.card (Bool × J))

def candidate (J : Type*) [Fintype J] : Rows J → Fin 5 → ℝ := point Prod.fst (side J)

theorem cancel (a : ℝ) (i : Rows J) (k : Fin 5) :
    applyLeft (ideal label (a ^ 2)) (candidate J) i k = 0 := by
  unfold applyLeft
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun u _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  simp only [← center_gram, center, label, candidate, Bool.false_eq_true, if_false,
    if_true, point]
  ring

variable [Nonempty J]

theorem five (J : Type*) [Fintype J] [Nonempty J] :
    Five (Prod.fst : Rows J → Fin 5) (side J) := five_prod (Bool × J)

theorem far (J : Type*) [Fintype J] [Nonempty J] :
    3 / 4 ≤ distSq (gram (candidate J)) (part label) :=
  (five J).far (onto J) Fintype.card_bool

/-- Unique SDP recovery and a positive second-order certificate on the same data. -/
theorem simultaneous {A : Rows J → Rows J → ℝ} {a μ ε L : ℝ} (ha : 0 < a)
    (hμ : a ^ 2 ≤ μ / 200) (hL : 0 ≤ L) (hl : L ≤ a ^ 2 / 10)
    (he : 10 * side J ^ 2 * L ≤ ε) (helt : ∀ i j, |A i j - ideal label (a ^ 2) i j| ≤ L) :
    Recovers 2 A (part label) ∧
    Certificate A μ ε (μ * side J ^ 2 / 10) (candidate J) := by
  have h := five J
  have hμp : 0 < μ := by nlinarith
  have hp : 0 ≤ ε := le_trans (by positivity) he
  refine ⟨recover_two (onto J) Fintype.card_bool size (by positivity) (by positivity : 0 < a ^ 2)
    (fun i j => (helt i j).trans hl), h.certificate hμp ?_ hp ?_⟩
  · intro i j
    have hx : |ideal label (a ^ 2) i j| = a ^ 2 := by
      unfold ideal
      split <;> simp [abs_of_nonneg (sq_nonneg a)]
    have hu := abs_add_le (A i j - ideal label (a ^ 2) i j) (ideal label (a ^ 2) i j)
    rw [sub_add_cancel, hx] at hu
    linarith [helt i j]
  · have hx (i : Rows J) (k : Fin 5) :
        applyLeft (fun i j => A i j - ideal label (a ^ 2) i j) (candidate J) i k =
          applyLeft A (candidate J) i k := by
      simp only [applyLeft, sub_mul, sum_sub_distrib]
      exact sub_eq_self.mpr (cancel a i k)
    have hr := h.residual_bound (A := fun i j => A i j - ideal label (a ^ 2) i j) hL helt he
    change (∑ i, ∑ k, (-2 * applyLeft _ (candidate J) i k) ^ 2) ≤ ε ^ 2 at hr
    simp only [hx] at hr
    exact hr

theorem noiseless (J : Type*) [Fintype J] [Nonempty J] {a μ : ℝ} (ha : 0 < a)
    (hμ : a ^ 2 ≤ μ / 200) :
    Recovers 2 (ideal (label (J := J)) (a ^ 2)) (part label) ∧
    Certificate (ideal label (a ^ 2)) μ 0 (μ * side J ^ 2 / 10) (candidate J) :=
  simultaneous (L := 0) ha hμ le_rfl (by positivity) (by simp) (by simp)

end KMeans.Mixture
