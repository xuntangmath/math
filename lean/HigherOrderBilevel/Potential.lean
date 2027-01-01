import HigherOrderBilevel.Model
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The scalar functions in the exactly initialized construction. -/
noncomputable section
open scoped ContDiff
open Finset Real
namespace HigherOrderBilevel.Initialized

def cutoff (x : ℝ) := 1 - smoothTransition (x-2) - smoothTransition (-x-2)
def clip (x : ℝ) := ∫ t in (0:ℝ)..x, cutoff t

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  (contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).sub
    (smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const))

theorem cutoff_bounds (x : ℝ) : 0 ≤ cutoff x ∧ cutoff x ≤ 1 := by
  unfold cutoff
  rcases le_total x 0 with h|h
  · rw [smoothTransition.zero_of_nonpos (show x-2 ≤ 0 by linarith)]
    constructor <;> linarith [smoothTransition.nonneg (-x-2),smoothTransition.le_one (-x-2)]
  · rw [smoothTransition.zero_of_nonpos (show -x-2 ≤ 0 by linarith)]
    constructor <;> linarith [smoothTransition.nonneg (x-2),smoothTransition.le_one (x-2)]

theorem cutoff_eq {x : ℝ} (hx : |x| ≤ 2) : cutoff x = 1 := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  unfold cutoff
  rw [smoothTransition.zero_of_nonpos (show x-2 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show -x-2 ≤ 0 by linarith)]
  ring

theorem clip_deriv (x : ℝ) : HasDerivAt clip (cutoff x) x := by
  have c := cutoff_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem clip_smooth : ContDiff ℝ ∞ clip :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (clip_deriv x).differentiableAt,by
    rw [show deriv clip = cutoff from funext fun x => (clip_deriv x).deriv]
    exact cutoff_smooth⟩

theorem clip_eq {x : ℝ} (hx : |x| ≤ 2) : clip x = x := by
  have e : clip x = ∫ _ in (0:ℝ)..x, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rcases Set.mem_uIcc.mp ht with ht|ht <;> apply cutoff_eq <;> rw [abs_le] <;>
      constructor <;> linarith [ht.1,ht.2,(abs_le.mp hx).1,(abs_le.mp hx).2]
  simpa using e

theorem clip_mono : Monotone clip := by
  apply monotone_of_deriv_nonneg (fun x => (clip_deriv x).differentiableAt)
  intro x
  rw [(clip_deriv x).deriv]
  exact (cutoff_bounds x).1

def poly (x : ℝ) := 3*x^4 - 8*x^3 + 16
def force (x : ℝ) := 12*x^2*(x-2)
def potential (m x : ℝ) := poly (m*clip (x/m))
def slope (m x : ℝ) := force (m*clip (x/m)) * cutoff (x/m)
def cap (x : ℝ) := 1000*clip (x/1000)

theorem poly_deriv (x : ℝ) : HasDerivAt poly (force x) x := by
  have d := hasDerivAt_id' x
  convert ((((d.pow 4).const_mul 3).sub ((d.pow 3).const_mul 8)).add_const 16) using 1
  unfold force
  norm_num
  ring

theorem scale_deriv {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun t => m*clip (t/m)) (cutoff (x/m)) x := by
  have h := ((clip_deriv (x/m)).comp x ((hasDerivAt_id' x).div_const m)).const_mul m
  convert h using 1
  field_simp

theorem potential_deriv {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (potential m) (slope m x) x :=
  (poly_deriv _).comp x (scale_deriv hm x)

theorem cap_deriv (x : ℝ) : HasDerivAt cap (cutoff (x/1000)) x :=
  scale_deriv (by norm_num) x

theorem scale_eq {m x : ℝ} (hm : 2 ≤ m) (hx : |x| ≤ 3) :
    m*clip (x/m) = x ∧ cutoff (x/m) = 1 := by
  have mp : 0 < m := by linarith
  have h : |x/m| ≤ 2 := by
    rw [abs_div, abs_of_pos mp,div_le_iff₀ mp]
    linarith
  exact ⟨by rw [clip_eq h]; field_simp,cutoff_eq h⟩

theorem slope_eq {m x : ℝ} (hm : 2 ≤ m) (hx : |x| ≤ 3) : slope m x = force x := by
  rw [slope, (scale_eq hm hx).1, (scale_eq hm hx).2, mul_one]

theorem slope_sign {m : ℝ} (hm : 2 ≤ m) (x : ℝ) :
    (x ≤ 2 → slope m x ≤ 0) ∧ (2 ≤ x → 0 ≤ slope m x) := by
  have mp : 0 < m := by linarith
  have h := (scale_eq hm (x:=2) (by norm_num)).1
  unfold slope force
  constructor
  · intro hx
    have v : m * clip (x/m) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (clip_mono (div_le_div_of_nonneg_right hx mp.le)) mp.le).trans h.le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr v)) (cutoff_bounds _).1
  · intro hx
    have v : 2 ≤ m * clip (x/m) :=
      h.ge.trans (mul_le_mul_of_nonneg_left (clip_mono (div_le_div_of_nonneg_right hx mp.le)) mp.le)
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr v)) (cutoff_bounds _).1

theorem work_bound {m : ℝ} (hm : 2 ≤ m) (x : ℝ) : -192 ≤ x*slope m x := by
  rcases le_or_gt x 0 with h|h
  · exact le_trans (by norm_num : (-192:ℝ) ≤ 0)
      (mul_nonneg_of_nonpos_of_nonpos h ((slope_sign hm x).1 (by linarith)))
  rcases le_or_gt 2 x with k|k
  · exact le_trans (by norm_num : (-192:ℝ) ≤ 0) (mul_nonneg h.le ((slope_sign hm x).2 k))
  rw [slope_eq hm (by rw [abs_of_pos h];linarith),force]
  have ht : x * (12*x^2*(2-x)) ≤ 2 * (12*(2:ℝ)^2 * 2) := by
    have hs : 0 ≤ 2-x := by linarith
    gcongr; linarith
  linarith

theorem potential_zero {m : ℝ} (hm : 2 ≤ m) : potential m 0 = 16 ∧ slope m 0 = 0 := by
  rw [potential,(scale_eq hm (by norm_num : |(0:ℝ)| ≤ 3)).1,slope_eq hm (by norm_num)]
  norm_num [poly,force]

theorem potential_bounds {m : ℝ} (hm : 2 ≤ m) {x : ℝ} (hx : |x| ≤ 3) :
    |potential m x| ≤ 475 := by
  rw [potential,(scale_eq hm hx).1,poly]
  refine (abs_add_le _ _).trans ?_
  apply (add_le_add_left (abs_sub _ _) _).trans
  simp only [abs_mul,abs_pow]
  calc
    _ ≤ |(3:ℝ)| * 3^4 + |(8:ℝ)| * 3^3 + |(16:ℝ)| := by gcongr
    _ = _ := by norm_num

end HigherOrderBilevel.Initialized
