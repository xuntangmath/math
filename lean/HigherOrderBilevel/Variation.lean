import HigherOrderBilevel.Bridges

/-! Differentiate the actual reduced objective along arbitrary paths. -/
noncomputable section
open Finset Real
namespace HigherOrderBilevel.Initialized

def energy (T m : ℕ) (X : Net) := pair T m X X / T
def weight (T m : ℕ) (X : Net) := 1 / √(1 + energy T m X)
def psi (T m : ℕ) (X : Net) :=
  √(1 + energy T m X) + cap (meanP T m (endpoints X)) - 16
def work (T m : ℕ) (X V : Net) :=
  ∑ i ∈ Icc 1 T, slope m (X i 0) * V i 0
def variation (T m : ℕ) (X V : Net) :=
  weight T m X * pair T m X V + cutoff (meanP T m (endpoints X)/1000) * work T m X V
def line (X V : Net) (u : ℝ) : Net := fun i j => X i j + u*V i j

variable {T m k : ℕ} {X : Net}

@[simp] theorem line_zero (X V : Net) : line X V 0 = X := by
  funext i j; simp [line]

theorem energy_nonneg (T m : ℕ) (X : Net) : 0 ≤ energy T m X :=
  div_nonneg (pair_nonneg _ _ _) (by positivity)

theorem weight_bounds (T m : ℕ) (X : Net) : 0 < weight T m X ∧ weight T m X ≤ 1 := by
  have h := energy_nonneg T m X
  have o : 1 ≤ √(1+energy T m X) := one_le_sqrt.mpr (by linarith)
  unfold weight
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) o |>.trans (by norm_num)⟩

theorem pair_sym (T m : ℕ) (X V : Net) : pair T m X V = pair T m V X := by
  simp only [pair,mul_comm]

theorem pair_line (T m : ℕ) (X V Y : Net) (u : ℝ) :
    pair T m X (line V Y u) = pair T m X V + u * pair T m X Y := by
  have jump_lin (i j : ℕ) : jump (line V Y u) i j = jump V i j + u * jump Y i j := by
    unfold jump line; ring
  simp only [pair,jump_lin,show ∀ i, line V Y u i 0 = V i 0 + u * Y i 0 from
    fun _ => rfl,mul_add,mul_left_comm _ u,sum_add_distrib,← mul_sum]
  ring

theorem energy_deriv (T m : ℕ) (X V : Net) :
    HasDerivAt (fun u => energy T m (line X V u)) (2 * pair T m X V / T) 0 := by
  have e : (fun u => energy T m (line X V u)) = fun u : ℝ =>
      (pair T m X X + u*(2*pair T m X V) + u^2 * pair T m V V) / T := by
    funext u
    rw [energy,pair_line,pair_sym _ _ (line X V u) X,pair_sym _ _ (line X V u) V,
      pair_line,pair_line,pair_sym _ _ V X]
    ring
  rw [e]
  have d := hasDerivAt_id' (0:ℝ)
  simpa using ((((d.mul_const (2*pair T m X V)).const_add (pair T m X X)).add
    ((d.pow 2).mul_const (pair T m V V))).div_const (T:ℝ))

theorem mean_deriv (T : ℕ) (hm : 0 < m) (X V : Net) :
    HasDerivAt (fun u => meanP T m (endpoints (line X V u))) (work T m X V / T) 0 := by
  unfold meanP work
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  have d := (((hasDerivAt_id' (0:ℝ)).mul_const (V i 0)).const_add (X i 0))
  have e := (potential_deriv (by positivity : (0:ℝ)<m) (X i 0 + 0*V i 0)).comp 0 d
  simpa [Function.comp_def,line,endpoints] using e

theorem psi_deriv (T : ℕ) (hm : 0 < m) (X V : Net) :
    HasDerivAt (fun u => psi T m (line X V u)) (variation T m X V / T) 0 := by
  have ep := energy_nonneg T m X
  have h := ((energy_deriv T m X V).const_add 1).sqrt (by rw [line_zero]; positivity)
  have e := (cap_deriv (meanP T m (endpoints (line X V 0)))).comp 0 (mean_deriv T hm X V)
  convert ((h.add e).sub_const 16) using 1
  simp only [variation,weight,line_zero]
  ring

theorem variation_hat (hm : 0 < m) (h : Linked T m X) (hk : k ∈ Icc 1 T) :
    variation T m X (hat m k) =
      residual T m (weight T m X) (endpoints X) k := by
  rw [variation, pair_hat hm h hk,work]
  simp only [hat_start]
  rw [sum_spike,if_pos hk]
  rfl

theorem hat_mass (hm : 0 < m) (hk : k ∈ Icc 1 T) : mass T m (hat m k) ≤ 9 := by
  have hk' := mem_Icc.mp hk
  refine (mass_bound hm T _ (hat_free hm hk).2.2.1).trans ?_
  rw [pair_hat hm (hat_linked hm T k) hk]
  norm_num [spike,show k-1 ≠ k by omega]

end HigherOrderBilevel.Initialized
