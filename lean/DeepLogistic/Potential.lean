import DeepLogistic.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
At depth M = k+1 the potential is exp(x^M+b) / x^(2k).
We compute its one-step change using exact difference quotients. No
global Lipschitz constant or restriction on the positive step is needed.
-/
noncomputable section
open Filter Topology Real

namespace DeepLogistic
namespace Scalar

variable {k : ℕ} {η b x : ℝ}

def tail (k : ℕ) (b x : ℝ) := exp (-(x ^ (k + 1) + b))
def scale (k : ℕ) (b x : ℝ) := x ^ (k + k) * tail k b x
def potential (k : ℕ) (b x : ℝ) := (scale k b x)⁻¹
def coeff (k : ℕ) (η b x : ℝ) := η / (1 + tail k b x)
def relative (k : ℕ) (η b x : ℝ) := coeff k η b x * scale k b x / x ^ (k + 1)
def jump (k : ℕ) (η b x : ℝ) := step k η b x ^ (k + 1) - x ^ (k + 1)
def powerSlope (m : ℕ) (u : ℝ) := ((1 + u) ^ m - 1) / u
def expSlope (d : ℝ) := (exp d - 1) / d

theorem tail_pos (k : ℕ) (b x : ℝ) : 0 < tail k b x := exp_pos _
theorem scale_pos (hx : 0 < x) : 0 < scale k b x :=
  mul_pos (pow_pos hx _) (tail_pos _ _ _)
theorem coeff_pos (hη : 0 < η) : 0 < coeff k η b x :=
  div_pos hη (add_pos one_pos (tail_pos _ _ _))
theorem relative_pos (hη : 0 < η) (hx : 0 < x) : 0 < relative k η b x :=
  div_pos (mul_pos (coeff_pos hη) (scale_pos hx)) (pow_pos hx _)
theorem jump_pos (hη : 0 < η) (hx : 0 < x) : 0 < jump k η b x :=
  sub_pos.mpr (pow_lt_pow_left₀ (step_gt hη hx) hx.le (Nat.succ_ne_zero k))

theorem step_factor (hx : 0 < x) : step k η b x = x * (1 + relative k η b x) := by
  unfold step relative coeff scale tail
  rw [pow_add, exp_neg]
  field_simp
  ring

theorem jump_factor (hη : 0 < η) (hx : 0 < x) :
    jump k η b x =
      coeff k η b x * scale k b x * powerSlope (k+1) (relative k η b x) := by
  have hu := relative_pos (k := k) (b := b) hη hx
  have he : coeff k η b x * scale k b x = relative k η b x * x ^ (k + 1) :=
    (div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')).symm
  rw [jump, step_factor hx, mul_pow, he, powerSlope]
  field_simp

theorem scale_step (hx : 0 < x) :
    scale k b (step k η b x) =
      scale k b x * (1 + relative k η b x) ^ (k+k) / exp (jump k η b x) := by
  unfold scale tail
  have ht : -(step k η b x ^ (k + 1) + b) = -(x ^ (k + 1) + b) - jump k η b x := by
    unfold jump
    ring
  rw [ht, Real.exp_sub, step_factor hx, mul_pow]
  ring

/-- Exact increment in a form without vanishing denominators in the limit. -/
theorem potential_diff (hη : 0 < η) (hx : 0 < x) :
    potential k b (step k η b x) - potential k b x =
      coeff k η b x *
        (expSlope (jump k η b x) * powerSlope (k+1) (relative k η b x) -
          powerSlope (k+k) (relative k η b x) / x ^ (k+1)) /
        (1 + relative k η b x) ^ (k+k) := by
  have hu := relative_pos (k := k) (b := b) hη hx
  have hd := jump_pos (k := k) (b := b) hη hx
  have hs := scale_pos (k := k) (b := b) hx
  have hu' : (1 + relative k η b x) ^ (k+k) ≠ 0 := by positivity
  have H₁ : exp (jump k η b x) - 1 = expSlope (jump k η b x) *
      (coeff k η b x * scale k b x * powerSlope (k+1) (relative k η b x)) := by
    rw [← jump_factor hη hx, expSlope, div_mul_cancel₀ _ hd.ne']
  have H₂ : (1 + relative k η b x) ^ (k+k) - 1 =
      powerSlope (k+k) (relative k η b x) * (coeff k η b x * scale k b x / x^(k+1)) :=
    (div_mul_cancel₀ _ hu.ne').symm
  calc
    _ = ((exp (jump k η b x) - 1) - ((1 + relative k η b x) ^ (k+k) - 1)) /
          (scale k b x * (1 + relative k η b x) ^ (k+k)) := by
      rw [potential, potential, scale_step hx, inv_div]
      field_simp
      ring
    _ = _ := by
      rw [H₁, H₂]
      field_simp

theorem powerSlope_zero (m : ℕ) :
    Tendsto (powerSlope m) (𝓝[≠] 0) (𝓝 (m : ℝ)) := by
  unfold powerSlope
  simpa [smul_eq_mul, div_eq_inv_mul, Function.comp_def]
    using (hasDerivAt_pow m (1 : ℝ)).tendsto_slope_zero

theorem expSlope_zero : Tendsto expSlope (𝓝[≠] 0) (𝓝 1) := by
  unfold expSlope
  simpa [smul_eq_mul, div_eq_inv_mul] using (Real.hasDerivAt_exp 0).tendsto_slope_zero

theorem tail_zero (k : ℕ) (b : ℝ) : Tendsto (tail k b) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_atTop_add_const_right _ b (tendsto_pow_atTop (Nat.succ_ne_zero k)))

theorem scale_zero (k : ℕ) (b : ℝ) : Tendsto (scale k b) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ (k + k) * exp (-x) * exp (-b)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + k)).mul_const (exp (-b))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (scale_pos hx).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    unfold scale tail
    rw [neg_add, exp_add, ← mul_assoc]
    have hp : x ≤ x ^ (k + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hx)
    have : 0 ≤ x := by linarith
    gcongr

theorem coeff_limit (k : ℕ) (η b : ℝ) : Tendsto (coeff k η b) atTop (𝓝 η) := by
  have h := (tendsto_const_nhds (x := η)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (tail_zero k b)) (by norm_num)
  simpa [coeff] using h

theorem relative_zero (hη : 0 < η) :
    Tendsto (relative k η b) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((coeff_limit k η b).mul (scale_zero k b)).div_atTop
      (tendsto_pow_atTop (Nat.succ_ne_zero k))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (relative_pos hη hx).ne'

theorem jump_zero (hη : 0 < η) :
    Tendsto (jump k η b) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := ((coeff_limit k η b).mul (scale_zero k b)).mul
      ((powerSlope_zero (k+1)).comp (relative_zero (k := k) (b := b) hη))
    simp only [mul_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (jump_factor hη hx).symm
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (jump_pos hη hx).ne'

theorem potential_diff_limit (hη : 0 < η) :
    Tendsto (fun x => potential k b (step k η b x) - potential k b x)
      atTop (𝓝 (η * ((k+1 : ℕ) : ℝ))) := by
  have hu := relative_zero (k := k) (b := b) hη
  have hd := expSlope_zero.comp (jump_zero (k := k) (b := b) hη)
  have h₁ := hd.mul ((powerSlope_zero (k+1)).comp hu)
  have h₂ := ((powerSlope_zero (k+k)).comp hu).div_atTop
    (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero k))
  have h₃ := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_nhdsWithin_iff.mp hu).1).pow (k+k)
  have h := ((coeff_limit k η b).mul (h₁.sub h₂)).div h₃ (by simp)
  simp only [one_mul, sub_zero, add_zero, one_pow, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (potential_diff hη hx).symm

/-- Stolz–Cesàro for the denominator n. -/
private theorem slope_limit {a : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => a (n+1) - a n) atTop (𝓝 c)) :
    Tendsto (fun n => a n / n) atTop (𝓝 c) := by
  have h₀ := (tendsto_const_nhds (x := a 0)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc := h.cesaro.add h₀
  rw [add_zero] at hc
  refine hc.congr fun n => ?_
  rw [Finset.sum_range_sub]
  ring

theorem potential_limit (hη : 0 < η) :
    Tendsto (fun n => potential k b (weight k η b n) / n)
      atTop (𝓝 (η * ((k+1 : ℕ) : ℝ))) := by
  apply slope_limit
  exact (potential_diff_limit hη).comp (weight_atTop hη)

end Scalar
end DeepLogistic
