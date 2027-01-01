import SplittingStability.Scheme

/-! A single piecewise linear instance precludes averagedness in every
Hilbert norm on the lifted space, even one chosen for this instance. -/
noncomputable section
open RealInnerProductSpace
namespace SplittingStability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Averagedness in the pullback of a Hilbert norm by the linear embedding L. -/
def AveragedIn (L : State ℝ →ₗ[ℝ] E) (S : State ℝ → State ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ N : State ℝ → State ℝ,
    (∀ x y, ‖L (N x - N y)‖ ≤ ‖L (x - y)‖) ∧
    ∀ x, S x = (1-α) • x + α • N x

private theorem strict_combo {a b : E} {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1)
    (hle : ‖b‖ ≤ ‖a‖) (hne : a ≠ b) : ‖(1-α) • a + α • b‖ < ‖a‖ := by
  have hi : ‖(1-α) • a + α • b‖^2 = (1-α) * ‖a‖^2 + α * ‖b‖^2 -
      α * (1-α) * ‖a-b‖^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul_of_nonneg (sub_nonneg.mpr h₁.le), norm_smul_of_nonneg h₀.le,
      norm_sub_sq_real]
    ring
  have hpos := mul_pos (mul_pos h₀ (sub_pos.mpr h₁)) (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hle 2) h₀.le
  nlinarith only [hi,hpos,hsq,norm_nonneg a,norm_nonneg ((1-α) • a + α • b)]

theorem AveragedIn.strict {L : State ℝ →ₗ[ℝ] E} {S : State ℝ → State ℝ}
    (h : AveragedIn L S) (hinj : Function.Injective L) (x y : State ℝ)
    (hne : S x - S y ≠ x - y) : ‖L (S x - S y)‖ < ‖L (x - y)‖ := by
  obtain ⟨α,h₀,h₁,N,hN,hS⟩ := h
  have he : S x - S y = (1-α) • (x-y) + α • (N x - N y) := by
    rw [hS,hS,smul_sub,smul_sub]
    abel
  rw [he,map_add,map_smul,map_smul]
  apply strict_combo h₀ h₁ (hN x y)
  intro eq
  apply hne
  rw [he, ← hinj eq, ← add_smul, sub_add_cancel, one_smul]

/-- The resolvent of the zero operator. -/
def identityOracle : Resolvent ℝ where
  J w := w
  mono w v := by simp

/-- The resolvent of the normal cone of [0,∞). -/
def positivePart : Resolvent ℝ where
  J w := max w 0
  mono w v := by
    change 0 ≤ (w - max w 0 - (v - max v 0)) * (max w 0 - max v 0)
    rcases le_total 0 w with hw|hw <;> rcases le_total 0 v with hv|hv
    · simp [max_eq_left hw,max_eq_left hv]
    · simp only [max_eq_left hw,max_eq_right hv, sub_self, sub_zero, zero_sub]
      exact mul_nonneg (neg_nonneg.mpr hv) hw
    · simp only [max_eq_right hw,max_eq_left hv, sub_self, sub_zero, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos hw (neg_nonpos.mpr hv)
    · simp [max_eq_right hw,max_eq_right hv]

def zeroForward : Forward ℝ where
  C _ := 0
  coco w v := by simp

/-- A nonconstant forward map which vanishes on the inputs used below. -/
def hinge : Forward ℝ where
  C w := positivePart.J (w-1)
  coco w v := by
    have h := positivePart.mono (w-1) (v-1)
    rw [show w-1-positivePart.J (w-1) - (v-1-positivePart.J (v-1)) =
      w-v-(positivePart.J (w-1)-positivePart.J (v-1)) by ring, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm (w-v)] at h
    linarith

def witness (F : Forward ℝ) : Problem ℝ :=
  ⟨identityOracle,positivePart,positivePart,F⟩

theorem hinge_nonconstant : hinge.C 2 ≠ hinge.C 0 := by
  norm_num [hinge,positivePart,max_def]

theorem witness_solves (F : Forward ℝ) (hf : ∀ w ≤ 1, F.C w = 0) :
    (witness F).Solves 0 := by
  refine ⟨0,0,0,?_,?_,?_,?_⟩ <;>
    simp [witness,identityOracle,positivePart,hf 0 zero_le_one]

private theorem formula (F : Forward ℝ) (p q : ℝ) :
    T M V (witness F) (p,q) =
      let x := -2*p + (-3/2)*q
      let y := max (3*p + 1/2*q + x) 0
      let t := max (-1*p + 1*q + x + y - F.C (1/3 * (x + 2*y))) 0
      (p - (-2/7*x + 3/7*y + -1/7*t),q - (-6/7*x + 2/7*y + 4/7*t)) := rfl

/-- Two *differences* for the same map, based at different points. -/
theorem two_differences (F : Forward ℝ) (hf : ∀ w ≤ 1, F.C w = 0) :
    let S := T M V (witness F)
    S (1,0) - S (0,0) = -((0,2) : State ℝ) ∧
    S (-1,2) - S (-1,0) = -((1,0) : State ℝ) := by
  dsimp only
  rw [formula,formula,formula,formula]
  have h0 := hf 0 zero_le_one
  have h1 := hf (2/3) (by norm_num)
  have h2 := hf (-(1/3)) (by norm_num)
  constructor <;> apply Prod.ext <;> norm_num [max_def,h0,h1,h2]

theorem no_average (F : Forward ℝ) (hf : ∀ w ≤ 1, F.C w = 0)
    (L : State ℝ →ₗ[ℝ] E) (hinj : Function.Injective L) :
    ¬ AveragedIn L (T M V (witness F)) := by
  intro ha
  obtain ⟨h₁,h₂⟩ := two_differences F hf
  have he : ((-1,2) : State ℝ) - (-1,0) = (0,2) := by ext <;> norm_num
  have h := ha.strict hinj (1,0) (0,0) (by rw [h₁]; norm_num [Prod.ext_iff])
  have k := ha.strict hinj (-1,2) (-1,0) (by rw [h₂,he]; norm_num [Prod.ext_iff])
  rw [h₁,map_neg,norm_neg,show ((1,0) : State ℝ) - (0,0) = (1,0) by ext <;> norm_num] at h
  rw [h₂,map_neg,norm_neg,he] at k
  exact (lt_asymm h k)

theorem hinge_zero (w : ℝ) (hw : w ≤ 1) : hinge.C w = 0 :=
  max_eq_right (sub_nonpos.mpr hw)

theorem not_averaged (L : State ℝ →ₗ[ℝ] E) (hinj : Function.Injective L) :
    ¬ AveragedIn L (T M V (witness hinge)) := no_average hinge hinge_zero L hinj

theorem pure_not_averaged (L : State ℝ →ₗ[ℝ] E) (hinj : Function.Injective L) :
    ¬ AveragedIn L (T M V (witness zeroForward)) :=
  no_average zeroForward (fun _ _ => rfl) L hinj

end SplittingStability
