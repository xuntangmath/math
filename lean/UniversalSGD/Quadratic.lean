import UniversalSGD.Experiment
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FunProp

/-!
# A smooth unbounded problem and its two-experiment lower bound
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace UniversalSGD

def objective (d x : ℝ) : ℝ := x ^ 2 / 2 - d * x

/-- The oracle uses this same formula with z in place of d. -/
def grad (d x : ℝ) : ℝ := x - d

theorem objective_deriv (d x : ℝ) : HasDerivAt (objective d) (grad d x) x := by
  have h := (((hasDerivAt_id' x).fun_pow 2).div_const 2).sub
    ((hasDerivAt_id' x).const_mul d)
  convert h using 1
  unfold grad
  norm_num

theorem unit_smooth (d x y : ℝ) : |grad d x - grad d y| = 1 * |x - y| := by
  simp [grad]

theorem convex_objective (d : ℝ) : ConvexOn ℝ Set.univ (objective d) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  calc
    objective d (a * x + b * y) =
        a * objective d x + b * objective d y - a * b * (x - y) ^ 2 / 2 := by
      rw [show b = 1 - a by linarith]
      unfold objective
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

theorem gap_eq (d x : ℝ) : objective d x - objective d d = (x - d) ^ 2 / 2 := by
  unfold objective
  ring

theorem unique_minimizer (d x : ℝ) : objective d x ≤ objective d d ↔ x = d := by
  rw [← sub_nonpos, gap_eq]
  constructor
  · intro h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (x - d)]))
  · rintro rfl
    simp

theorem minimizer (d x : ℝ) : objective d d ≤ objective d x := by
  rw [← sub_nonneg, gap_eq]
  positivity

theorem initial_distance {d : ℝ} (hd : 0 < d) : dist (0 : ℝ) d = d := by
  simp [Real.dist_eq, abs_of_pos hd]

/-- A stronger oracle certificate than a second-moment upper bound. Both
function values and gradients are unbiased, and the variance is exact. -/
structure IsOracle (P : Law) (d σ : ℝ) : Prop where
  value : ∀ x, P.avg (fun z => objective z x) = objective d x
  gradient : ∀ x, P.avg (fun z => grad z x) = grad d x
  variance : ∀ x, P.avg (fun z => (grad z x - grad d x) ^ 2) = σ ^ 2

theorem recover_sample (x z : ℝ) : x - grad z x = z := by simp [grad]

/-- Given a sample list and a seed, simulate any adaptive sequence of queries.
The history contains the past gradient replies, most recent first. -/
def replies {Ω : Type*} (query : Ω → List ℝ → ℝ) (ω : Ω) :
    List ℝ → List ℝ → List ℝ
  | history, [] => history
  | history, z :: zs => replies query ω (grad z (query ω history) :: history) zs

/-- Random coins can all be drawn at the start. A map from lists to output
laws includes this adaptive algorithm as a special case. -/
def adaptiveRule {Ω : Type*} [MeasurableSpace Ω] (seed : ProbabilityMeasure Ω)
    (query output : Ω → List ℝ → ℝ)
    (h : ∀ zs, AEMeasurable (fun ω => output ω (replies query ω [] zs)) seed) : Rule :=
  fun zs => seed.map (h zs)

def loss (d x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (objective d x - objective d d)

def conditionalRisk (A : Rule) (d : ℝ) (zs : List ℝ) : ℝ≥0∞ :=
  ∫⁻ x, loss d x ∂(A zs : Measure ℝ)

/-- Expected objective gap over both oracle samples and internal randomization. -/
def risk (A : Rule) (k : ℕ) (P : Law) (d : ℝ) : ℝ≥0∞ :=
  P.iid k (conditionalRisk A d)

theorem loss_pair (d r x : ℝ) :
    ENNReal.ofReal ((r - d) ^ 2 / 4) ≤ loss d x + loss r x := by
  apply le_trans _ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  rw [gap_eq, gap_eq]
  nlinarith [sq_nonneg (2 * x - d - r)]

theorem conditional_pair (A : Rule) (d r : ℝ) (zs : List ℝ) :
    ENNReal.ofReal ((r - d) ^ 2 / 4) ≤
      conditionalRisk A d zs + conditionalRisk A r zs := by
  have hm : Measurable (loss d) := by
    unfold loss objective
    fun_prop
  unfold conditionalRisk
  rw [← lintegral_add_left hm]
  simpa using (lintegral_mono (μ := (A zs : Measure ℝ))
    (f := fun _ => ENNReal.ofReal ((r - d) ^ 2 / 4))
    (g := fun x => loss d x + loss r x) (fun x => loss_pair d r x))

/-- Two-point risk inequality with the exact probability of k shared draws.
P is the law at the far optimum r. The law at d mixes P with Q. -/
theorem risk_pair (A : Rule) (k : ℕ) (P Q : Law) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (d r : ℝ) :
    ENNReal.ofReal (p ^ k) * ENNReal.ofReal ((r - d) ^ 2 / 4) ≤
    risk A k (.mix p hp P Q) d + ENNReal.ofReal (p ^ k) * risk A k P r := by
  have h := P.iid_pair k _ _ _ (conditional_pair A d r)
  refine le_trans (mul_le_mul_right h (ENNReal.ofReal (p ^ k))) ?_
  rw [mul_add]
  exact add_le_add (P.iid_common Q hp k _) le_rfl

/-- A necessary condition on any two finite proposed risk bounds. -/
theorem tradeoff (A : Rule) (k : ℕ) (P Q : Law) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (d r B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : risk A k (.mix p hp P Q) d ≤ ENNReal.ofReal B)
    (hr : risk A k P r ≤ ENNReal.ofReal C) :
    p ^ k * ((r - d) ^ 2 / 4) ≤ B + p ^ k * C := by
  have hpk := pow_nonneg hp.1 k
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hB (mul_nonneg hpk hC))).mp
  rw [ENNReal.ofReal_mul hpk, ENNReal.ofReal_add hB (mul_nonneg hpk hC),
      ENNReal.ofReal_mul hpk]
  exact (risk_pair A k P Q hp d r).trans (add_le_add hd (mul_le_mul_right hr _))

end UniversalSGD
