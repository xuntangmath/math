import HigherOrderBilevel.OuterBounds

/-! Rescale a positive quadratic by its value at the point of differentiation.
The outer square root then only needs a jet at 1. -/
noncomputable section
open scoped ContDiff
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f q : X → ℝ} {x : X} {r : ℝ}

theorem first_root (hf : Smooth f) (hp : ∀ x, 0 ≤ f x) (hC : ∀ y, dn 2 f y ≤ 28)
    (hr : 1 ≤ r) (he : r^2 = 1+f x) : dn 1 f x ≤ 15*r := by
  have h : 0 < r := by linarith
  have b (v : X) (hv : ‖v‖ = 1) : -(15*r) ≤ fderiv ℝ f x v := by
    have d : Smooth (-f) := hf.neg
    have a : ∀ y, -(28*r^2) ≤ Hess (-f) y (r • v) (r • v) := by
      intro y
      have b := (abs_le.mp (hess_bound (hC y) (r • v))).2
      rw [norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs] at b
      rw [Hess,show fderiv ℝ (-f) = -fderiv ℝ f from funext fun _ => fderiv_neg, fderiv_neg]
      simpa using neg_le_neg b
    have t := tangent_ray d x (r • v) (-(28*r^2)) a
    simp only [Pi.neg_apply,fderiv_neg,ContinuousLinearMap.neg_apply,map_smul,smul_eq_mul] at t
    apply le_of_mul_le_mul_left _ h
    linarith [hp (x+r • v)]
  rw [dn_first]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have e := b (-v) (by simpa)
  rw [map_neg] at e
  rw [Real.norm_eq_abs,abs_le]; exact ⟨b v hv,by linarith⟩

theorem root_inner (hf : Smooth f) (hp : ∀ x, 0 ≤ f x) (h : Along f q)
    (b : ∀ v, |q v| ≤ 7*‖v‖^2) (hr : 1 ≤ r) (he : r^2 = 1+f x)
    (k : ℕ) (hk : 1 ≤ k) :
    dn k (fun y => (r^2)⁻¹*(1+f y)) x ≤ (28/r)^k := by
  have h2 (y : X) : dn 2 f y ≤ 28 := by
    exact (h.bound hf (by norm_num) b le_rfl y).trans (by norm_num)
  have r0 : 0 < r := by linarith
  rw [dn_scale (contDiff_const.add hf),abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left (dn_add contDiff_const hf k x)
    (by positivity : 0 ≤ (r^2)⁻¹)).trans
  rw [dn_const hk,zero_add]
  rcases eq_or_lt_of_le hk with rfl|u
  · rw [pow_one]
    have t := first_root hf hp h2 hr he
    field_simp
    linarith
  rcases eq_or_lt_of_le (show 2 ≤ k from u) with rfl|v
  · rw [div_pow]
    field_simp
    linarith [h2 x]
  rw [h.vanish hf v,mul_zero]
  positivity

def rootJet (k : ℕ) :=
  ‖iteratedFDerivWithin ℝ k Real.sqrt (Set.Ioi 0) 1‖
def rootBudget (p : ℕ) := (p.factorial:ℝ)*(∑ k ∈ range (p+1), rootJet k)*28^p

theorem root_bound (hf : Smooth f) (hp : ∀ x, 0 ≤ f x) (h : Along f q)
    (b : ∀ v, |q v| ≤ 7*‖v‖^2) {k p : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (x : X) :
    dn k (fun y => √(1+f y)) x ≤ rootBudget p := by
  let r := √(1+f x)
  have hr : 1 ≤ r := one_le_sqrt.mpr (by linarith [hp x])
  have r0 : 0 < r := by linarith
  have he : r^2 = 1+f x := sq_sqrt (by linarith [hp x])
  let g := fun y => (r^2)⁻¹*(1+f y)
  let B := ∑ i ∈ range (p+1), rootJet i
  have bp : 0 ≤ B := sum_nonneg (fun _ _ => norm_nonneg _)
  have u : Smooth g := contDiff_const.mul (contDiff_const.add hf)
  have v : Set.range g ⊆ Set.Ioi 0 := by
    rintro _ ⟨y,rfl⟩
    change 0 < (r^2)⁻¹*(1+f y)
    exact mul_pos (by positivity) (by linarith [hp y])
  have d : ContDiffOn ℝ ∞ Real.sqrt (Set.Ioi 0) :=
    contDiffOn_id.sqrt (fun y hy => ne_of_gt hy)
  have a (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i Real.sqrt (Set.Ioi 0) (g x)‖ ≤ B := by
    rw [show g x = 1 by unfold g; rw [← he,inv_mul_cancel₀ (by positivity)]]
    exact single_le_sum (f:=rootJet) (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega))
  have e : (fun y => √(1+f y)) = fun y => r*(Real.sqrt ∘ g) y := by
    funext y
    simp only [Function.comp_apply,g,sqrt_mul (by positivity : 0 ≤ (r^2)⁻¹),sqrt_inv,
      sqrt_sq r0.le]
    field_simp
  have oroot : Smooth (Real.sqrt ∘ g) := u.sqrt (fun y => ne_of_gt (v ⟨y,rfl⟩))
  rw [e,dn_scale oroot,abs_of_pos r0]
  have t := norm_iteratedFDeriv_comp_le' v isOpen_Ioi.uniqueDiffOn d u (finite_order k) x
    a (fun i hi _ => root_inner hf hp h b hr he i hi)
  apply (mul_le_mul_of_nonneg_left t r0.le).trans
  change r * (k.factorial * B * (28 / r)^k) ≤ (p.factorial:ℝ)*B*28^p
  have j : (k.factorial:ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_le hkp
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm r]
  gcongr
  · norm_num
  · exact le_self_pow₀ hr (by omega)

end HigherOrderBilevel.Initialized
