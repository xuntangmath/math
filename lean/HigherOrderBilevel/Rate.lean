import HigherOrderBilevel.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Separate the initialized query count from every fixed polylogarithmic
multiple of the proposed expression, with the two parameters varied jointly. -/
noncomputable section
open Real Filter
namespace HigherOrderBilevel.Initialized

def lengthT (n m : ℕ) := (n*m)^2*m^2
def target (n m : ℕ) : ℝ := 1/(1000000*n*m)
def proposed (κ ε : ℝ) := κ ^ (13/6:ℝ) * ε ^ (-(5/3:ℝ))

theorem proposed_scale {C n m : ℝ} (hc : 0 < C) (hn : 0 < n) (hm : 0 < m) :
    proposed (C*m^2) (1/(1000000*n*m)) * n^(1/3:ℝ) =
      (C^(13/6:ℝ)* (1000000:ℝ)^(5/3:ℝ)) * (n^2*m^6) := by
  unfold proposed
  rw [one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    Real.mul_rpow hc.le (by positivity),Real.mul_rpow (by positivity) hm.le,
    Real.mul_rpow (by positivity) hn.le,← Real.rpow_natCast_mul hm.le]
  have a : n^(5/3:ℝ)*n^(1/3:ℝ) = n^2 := by
    rw [← Real.rpow_add hn]; norm_num
  have b : m^((↑(2:ℕ):ℝ)*(13/6))*m^(5/3:ℝ) = m^6 := by
    rw [← Real.rpow_add hm]; norm_num
  rw [← a,← b]; ring

theorem count_lb {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (n:ℝ)^2 * (m:ℝ)^6 / 2 ≤ cost (lengthT n m) m := by
  have hT : 2 ≤ lengthT n m := by
    have : (2*2)^2*2^2 ≤ lengthT n m := by unfold lengthT; gcongr
    omega
  have d : lengthT n m ≤ 2*(lengthT n m-1) := by omega
  have e : n^2*m^6 ≤ 2*cost (lengthT n m) m := by
    calc
      n^2*m^6 = lengthT n m*m*m := by unfold lengthT; ring
      _ ≤ 2*(lengthT n m-1)*m*(m+1) := by gcongr; omega
      _ = _ := by unfold cost; ring
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ)]
  exact_mod_cast e

theorem dominates_logs {C : ℝ} (hc : 0 < C) (B : ℝ) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      B * (log n)^r * proposed (C*m^2) (target n m) < cost (lengthT n m) m := by
  let A := C^(13/6:ℝ)*(1000000:ℝ)^(5/3:ℝ)
  have little := ((isLittleO_log_rpow_rpow_atTop r (show (0:ℝ)<1/3 by norm_num)).const_mul_left
    (B*A)).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [little.bound (by norm_num : (0:ℝ)<1/4),eventually_ge_atTop 2] with n h hn
  intro m hm
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have u : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  simp only [Function.comp_apply,Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos u] at h
  have b : B*A*(log n)^r < 1/2 * (n:ℝ)^(1/3:ℝ) := by linarith [(le_abs_self _).trans h]
  apply lt_of_lt_of_le _ (count_lb hn hm)
  apply lt_of_mul_lt_mul_right _ u.le
  rw [mul_assoc, target, proposed_scale hc np mp]
  have e := mul_lt_mul_of_pos_right b (by positivity : 0 < (n:ℝ)^2 * (m:ℝ)^6)
  unfold A at e
  linarith

theorem target_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ((n*m:ℕ):ℝ)*m^2/(1000000 * (lengthT n m:ℝ)) = target n m := by
  unfold lengthT target
  push_cast
  field_simp

end HigherOrderBilevel.Initialized
