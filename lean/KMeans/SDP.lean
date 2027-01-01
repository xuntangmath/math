import KMeans.Distance

/-! A deterministic exact recovery estimate for the Peng–Wei SDP. -/
noncomputable section
open Finset
namespace KMeans

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]

def mv (Z : I → I → ℝ) (x : I → ℝ) (i : I) := ∑ j, Z i j * x j

structure SDP (K : ℕ) (Z : I → I → ℝ) : Prop where
  symm : ∀ i j, Z i j = Z j i
  psd : ∀ x, 0 ≤ ∑ i, x i * mv Z x i
  nonneg : ∀ i j, 0 ≤ Z i j
  row : ∀ i, ∑ j, Z i j = 1
  trace : ∑ i, Z i i = (K : ℝ)

def Recovers (K : ℕ) (A W : I → I → ℝ) : Prop :=
  SDP K W ∧ ∀ Z, SDP K Z → Z ≠ W → loss A W < loss A Z

theorem SDP.of_factor {R : Type*} [Fintype R] {U : I → R → ℝ} {K : ℕ} (hu : Feasible K U) :
    SDP K (gram U) := by
  refine ⟨fun i j => by simp only [gram, mul_comm], fun x => ?_, fun i j => ?_, hu.row, hu.trace⟩
  · have he (i : I) : x i * mv (gram U) x i =
        ∑ a, (x i * U i a) * ∑ j, x j * U j a := by
      simp only [mv, gram, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
    simp only [he]
    rw [sum_comm]
    exact sum_nonneg fun a _ => by rw [← sum_mul]; exact mul_self_nonneg _
  · exact sum_nonneg fun a _ => mul_nonneg (hu.nonneg i a) (hu.nonneg j a)

theorem part_sdp {p : I → P} (hp : Function.Surjective p) :
    SDP (Fintype.card P) (part p) := by
  have he := SDP.of_factor (feasible_factor hp (Function.surjective_id : Function.Surjective (@id P)))
  rwa [gram_factor hp Function.surjective_id] at he

variable {Z : I → I → ℝ} {K : ℕ}

/-- Test PSD on the difference of a basis vector and an arbitrary vector. -/
theorem SDP.test (hz : SDP K Z) (i : I) (x : I → ℝ) :
    2 * mv Z x i ≤ Z i i + ∑ j, x j * mv Z x j := by
  classical
  let v (j : I) := (if j = i then (1 : ℝ) else 0) - x j
  have hv (j : I) : mv Z v j = Z j i - mv Z x j := by
    simp [v, mv, mul_sub, sum_sub_distrib, mul_ite]
  have hp := hz.psd v
  simp only [hv, v, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', mem_univ, if_true, mul_sub] at hp
  have hs : ∑ j, x j * Z j i = mv Z x i :=
    sum_congr rfl fun j _ => by rw [hz.symm j i, mul_comm]
  rw [hs] at hp
  linarith

theorem SDP.offdiag (hz : SDP K Z) (i j : I) : 2 * Z i j ≤ Z i i + Z j j := by
  classical
  have he := hz.test i (fun k => if k = j then 1 else 0)
  simpa [mv, mul_ite, ite_mul] using he

def spill (p : I → P) (Z : I → I → ℝ) (i j : I) :=
  if p j = p i then 0 else Z i j

def outside (p : I → P) (Z : I → I → ℝ) (i : I) := ∑ j, spill p Z i j

def escaped (p : I → P) (Z : I → I → ℝ) := ∑ i, outside p Z i

def excess (p : I → P) (Z : I → I → ℝ) (i : I) :=
  Z i i - part p i i + 2 * outside p Z i * (count p (p i))⁻¹

omit [Fintype P] in
theorem spill_nonneg (hz : SDP K Z) (p : I → P) (i j : I) : 0 ≤ spill p Z i j := by
  unfold spill
  split
  · exact le_rfl
  · exact hz.nonneg i j

theorem excess_nonneg {p : I → P} (hp : Function.Surjective p) (hz : SDP K Z) (i : I) :
    0 ≤ excess p Z i := by
  let c := (count p (p i))⁻¹
  have hc : 0 < c := inv_pos.mpr (count_pos hp _)
  have hle (j : I) : part p i j ≤ c := by
    unfold part
    split
    · exact le_rfl
    · exact hc.le
  have hv (j : I) : mv Z (part p i) j ≤ c := by
    calc
      _ ≤ ∑ k, Z j k * c := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hle k) (hz.nonneg j k)
      _ = _ := by rw [← sum_mul, hz.row, one_mul]
  have hq : ∑ j, part p i j * mv Z (part p i) j ≤ c := by
    calc
      _ ≤ ∑ j, part p i j * c := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hv j) ((part_sdp hp).nonneg i j)
      _ = _ := by rw [← sum_mul, part_row hp, one_mul]
  have he : mv Z (part p i) i = (1 - outside p Z i) * c := by
    calc
      _ = ∑ j, (Z i j - spill p Z i j) * c := by
        refine sum_congr rfl fun j _ => ?_
        by_cases he : p j = p i <;> simp [part, spill, he, c]
      _ = _ := by rw [← sum_mul, sum_sub_distrib, hz.row, outside]
  have ht := hz.test i (part p i)
  rw [he] at ht
  rw [excess, part, if_pos rfl]
  change 0 ≤ Z i i - c + 2 * outside p Z i * c
  linarith

end KMeans
