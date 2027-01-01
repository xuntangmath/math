import SinkhornMarkov.Model
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Optimal transport and policy evaluation

For a valid kernel the discounted Bellman evaluation map is a contraction.
We define the Markov transport distance by infimizing its fixed point over
all transition couplings, and exhibit an optimizer and a quantitative gap.
-/

noncomputable section
open Finset
open scoped NNReal
namespace SinkhornMarkov

def bellman (I : Instance) (P : Kernel) (v : Plan) : Plan := fun s =>
  I.cost s + (1/2) * ∑ t, P s t * v t

theorem contraction (I : Instance) {P : Kernel} (h : Valid P) :
    ContractingWith (1/2 : ℝ≥0) (bellman I P) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  apply (dist_pi_le_iff (by positivity)).mpr
  intro s
  simp only [bellman, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub,
    ← sum_sub_distrib, abs_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [abs_of_pos (show (0 : ℝ) < 1/2 by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ t, |P s t * (u t - v t)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, P s t * dist u v := by
      apply sum_le_sum
      intro t _
      rw [abs_mul, abs_of_nonneg ((h s).nonneg t), ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist u v t) ((h s).nonneg t)
    _ = _ := by rw [← sum_mul, (h s).total, one_mul]

def value (I : Instance) (P : Kernel) : Plan := Classical.epsilon (Function.IsFixedPt (bellman I P))

theorem value_fixed (I : Instance) {P : Kernel} (h : Valid P) : Function.IsFixedPt (bellman I P) (value I P) := by
  exact Classical.epsilon_spec ⟨_, (contraction I h).fixedPoint_isFixedPt⟩

theorem value_unique (I : Instance) {P : Kernel} (h : Valid P) {v : Plan}
    (hv : Function.IsFixedPt (bellman I P) v) : value I P = v :=
  (contraction I h).fixedPoint_unique' (value_fixed I h) hv

/-- The unregularized distance in the stationary Markov formulation. -/
def distance (I : Instance) (a : State) : ℝ := sInf {x | ∃ P : Kernel, Valid P ∧ value I P a = x}

def diagonalMean (I : Instance) : ℝ := (I.cost (false, false) + I.cost (true, true)) / 2

def optimum (I : Instance) (s : State) : ℝ := I.cost s + diagonalMean I

lemma expect_optimum (I : Instance) {f : Plan} (hf : Feasible f) :
    ∑ t, f t * optimum I t = 2 * diagonalMean I + penalty I.cost * f costly := by
  have h₀ := hf.margin false false
  have h₁ := hf.margin false true
  simp [mass, cell] at h₀ h₁
  have ho : f (false, true) = f (true, false) := hf.offdiag.symm
  have h00 : f (false, false) = 1/2 - f (true, false) := by linarith
  have h11 : f (true, true) = 1/2 - f (true, false) := by linarith
  rw [sum_four, h00, h11, ho]
  unfold optimum diagonalMean penalty costly bridge
  ring

/-- The one-step policy loss at the exact optimal value. -/
theorem greedy_gap (I : Instance) {P : Kernel} (h : Valid P) (s : State) :
    bellman I P (optimum I) s - optimum I s = (1/2) * penalty I.cost * P s costly := by
  rw [bellman, expect_optimum I (h s), optimum]
  ring

/-- Uniform expensive mass yields a lower bound on the discounted value gap.
Take the minimum of the gaps at the four possible continuation states. -/
theorem value_gap (I : Instance) {P : Kernel} (h : Valid P) {δ : ℝ} (hb : ∀ s, δ ≤ P s costly)
    (a : State) : (1/2) * δ ≤ value I P a - optimum I a := by
  let gap := fun s => value I P s - optimum I s
  obtain ⟨s, _, hmin⟩ := exists_min_image univ gap univ_nonempty
  have hlow : (∑ t, P s t * (optimum I t + gap s)) ≤ ∑ t, P s t * value I P t := by
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ ((h s).nonneg t)
    have hi : gap s ≤ value I P t - optimum I t := hmin t (mem_univ t)
    linarith
  simp only [mul_add, sum_add_distrib, ← sum_mul, (h s).total, one_mul,
    expect_optimum I (h s)] at hlow
  have he : I.cost s + (1/2) * ∑ t, P s t * value I P t = value I P s :=
    congrFun (value_fixed I h).eq s
  refine le_trans ?_ (hmin a (mem_univ a))
  have hs : gap s = value I P s - (I.cost s + diagonalMean I) := rfl
  linarith [hb s, mul_le_mul_of_nonneg_right I.gap ((h s).nonneg costly)]

theorem synchronous_optimal (I : Instance) :
    value I (fun _ => synchronous) = optimum I := by
  apply value_unique I (fun _ => synchronous_feasible)
  funext s
  apply sub_eq_zero.mp
  rw [greedy_gap I (fun _ => synchronous_feasible)]
  simp [synchronous, costly]

theorem distance_eq (I : Instance) (a : State) :
    distance I a = I.cost a + diagonalMean I := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨fun _ => synchronous, fun _ => synchronous_feasible, congrFun (synchronous_optimal I) a⟩
  · rintro _ ⟨P, h, rfl⟩
    have hgap := value_gap I h (δ := 0) (fun s => (h s).nonneg costly) a
    unfold optimum at hgap
    linarith

end SinkhornMarkov
