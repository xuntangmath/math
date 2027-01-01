import XosStatic.Blocks
import XosStatic.Benchmark

/-! Polynomial separation for two-buyer finite product distributions. -/
noncomputable section
open Finset
namespace XosStatic

/-- All attainable expected welfare values up to and including k copies
miss a specified fraction of the actual single-copy optimum. -/
def Gap {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    (G : Auction I Ω) (k : ℕ) (η : ℝ) : Prop :=
  G.IsXOS ∧ 0 < opt G ∧
    ∀ t : ℕ, t ≤ k → ∀ (p : I → ℝ) (w : ℝ),
      Runs G p t univ w → w ≤ (1 - η) * opt G

namespace Family

def r (k : ℕ) : ℕ := 512 * k ^ 4
def δ (k : ℕ) : ℝ := 1 / (64 * (k : ℝ) ^ 2)
def gap (k : ℕ) : ℝ := 1 / (4096 * (k : ℝ) ^ 4)

def terms (k : ℕ) (hk : 0 < k) : Terms where
  r := r k
  δ := δ k
  pos := by unfold δ; positivity
  lt_one := by
    have h : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    rw [δ, div_lt_iff₀ (by positivity)]
    linarith [one_le_pow₀ (n := 2) h]

theorem gap_lt_one {k : ℕ} (hk : 0 < k) : gap k < 1 := by
  have h : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [gap, div_lt_iff₀ (by positivity)]
  linarith [one_le_pow₀ (n := 4) h]

theorem gap_pos {k : ℕ} (hk : 0 < k) : 0 < gap k := by unfold gap; positivity

theorem discount_total {k : ℕ} (hk : 0 < k) :
    δ k * (r k : ℝ) = 8 * (k : ℝ)^2 := by
  unfold δ r
  push_cast
  field_simp
  ring

theorem relative_loss {k : ℕ} (hk : 0 < k) :
    gap k * (16384 * (k : ℝ)^6) = 4 * (k : ℝ)^2 := by
  unfold gap
  field_simp
  ring

variable {J D : Type} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D] [Nonempty D]

/-- Keeping the row and column types abstract makes the size calculations
independent of the representation of finite types. -/
theorem family_gap {k : ℕ} (hk : 0 < k)
    (hj : Fintype.card J = 8 * k * r k) (hd : Fintype.card D = 4 * k) :
    Gap ((terms k hk).market J D) k (gap k) := by
  let q := terms k hk
  have hr : 0 < q.r := by change 0 < r k; unfold r; positivity
  have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm : (Fintype.card (J × D) : ℝ) = 16384 * (k : ℝ)^6 := by
    rw [Fintype.card_prod, hj, hd, r]
    push_cast
    ring
  have hs : q.Small J D := by
    rw [Terms.Small, hm]
    change 16384 * (k : ℝ)^6 * δ k < (r k : ℝ)
    have he : 16384 * (k : ℝ)^6 * δ k = 256 * (k : ℝ)^4 := by
      unfold δ
      field_simp
      ring
    rw [he, r]
    push_cast
    linarith [show 0 < (k : ℝ)^4 by positivity]
  have ho := q.opt_lower (J := J) (D := D)
  rw [hm] at ho
  refine ⟨q.isXOS J D, lt_of_lt_of_le (by positivity) ho, ?_⟩
  intro t ht p w run
  have ht' : (t : ℝ) ≤ k := by exact_mod_cast ht
  have hj' : (3 * (t : ℝ) + 2) * q.r ≤ Fintype.card J := by
    rw [hj]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hd' : 2 * t ≤ Fintype.card D := by omega
  have hw := Terms.static_bound hs hr hj' hd' run
  rw [hm, hd] at hw
  change w ≤ 16384 * (k : ℝ)^6 - δ k * (r k : ℝ) + (t : ℝ) * ((4 * k : ℕ) : ℝ) at hw
  rw [discount_total hk] at hw
  push_cast at hw
  apply le_trans _ (mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr (gap_lt_one hk).le))
  rw [sub_mul, one_mul, relative_loss hk]
  linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) k)]

/-- Numerically exact benchmark and a one-block sanity check on this same family. -/
theorem benchmark {k : ℕ} (hk : 0 < k)
    (hj : Fintype.card J = 8 * k * r k) (hd : Fintype.card D = 4 * k) :
    opt ((terms k hk).market J D) = 16384 * (k : ℝ)^6 ∧
    Runs ((terms k hk).market J D) (fun _ => (1 - δ k) / 2) 1 univ
      (16384 * (k : ℝ)^6 - 8 * (k : ℝ)^2) := by
  let q := terms k hk
  have hm : (Fintype.card (J × D) : ℝ) = 16384 * (k : ℝ)^6 := by
    rw [Fintype.card_prod, hj, hd, r]
    push_cast
    ring
  have h5 : 5 * (q.r : ℝ) ≤ Fintype.card (J × D) := by
    apply le_trans _ (Terms.rows_le_items (J := J) (D := D))
    rw [hj]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.one_le_cast (α := ℝ) |>.mpr hk])
      (by positivity)
  have h3 : 3 * (q.r : ℝ) ≤ Fintype.card (J × D) := by
    linarith [Nat.cast_nonneg (α := ℝ) q.r]
  refine ⟨(q.opt_eq h3).trans hm, ?_⟩
  rw [← hm, ← discount_total hk]
  exact q.attainable h5

end Family

/-- For each k, one finite XOS instance defeats every number of blocks
up to k. Prices may be arbitrary reals, and all utility ties are allowed. -/
theorem counterexample (k : ℕ) (hk : 0 < k) :
    ∃ (I Ω : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype Ω) (_ : Nonempty Ω)
      (G : Auction I Ω), Gap G k (1 / (4096 * (k : ℝ)^4)) := by
  let J := Fin (8 * k * Family.r k)
  let D := Fin (4 * k)
  haveI : Nonempty D := Fin.pos_iff_nonempty.mp (by positivity)
  exact ⟨J × D, J → D, inferInstance, inferInstance, inferInstance, inferInstance,
    (Family.terms k hk).market J D,
    Family.family_gap hk (Fintype.card_fin _) (Fintype.card_fin _)⟩

end XosStatic
