import DeepLogistic.Model
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FinCases

/-!
A second obstruction, specific to a threshold uniform over the parameters.
Two disjoint three-layer paths have opposite large scores. Their sum is an
arbitrarily large positive logit, yet the next full GD step can flip its sign.
-/
noncomputable section
open Filter Topology Real Finset
open scoped Gradient ContDiff RealInnerProductSpace

namespace DeepLogistic.TwoPaths

abbrev Params := WithLp 2 (Weights 3 × Weights 3)

def output (w : Params) : ℝ := score 0 w.fst + score 0 w.snd

def loss (w : Params) : ℝ := log (1 + exp (-output w))

def derivative (w : Params) : Params := WithLp.toLp 2 (partials w.fst, partials w.snd)

def gd (η : ℝ) (w : Params) : Params := w - η • ∇ loss w

theorem homogeneous (r : ℝ) (w : Params) : output (r • w) = r ^ 3 * output w := by
  simp [output, score, Finset.prod_mul_distrib, mul_add]

theorem smooth : ContDiff ℝ ∞ output := by
  exact ((smooth_score 0).comp (WithLp.fstL 2 ℝ (Weights 3) (Weights 3)).contDiff).add
    ((smooth_score 0).comp (WithLp.sndL 2 ℝ (Weights 3) (Weights 3)).contDiff)

theorem output_gradient (w : Params) : HasGradientAt output (derivative w) w := by
  let p := WithLp.fstL 2 ℝ (Weights 3) (Weights 3)
  let q := WithLp.sndL 2 ℝ (Weights 3) (Weights 3)
  have hl := (score_gradient 0 (p w)).hasFDerivAt.comp w p.hasFDerivAt
  have hr := (score_gradient 0 (q w)).hasFDerivAt.comp w q.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hl.add hr).congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  rfl

/-- Global near-homogeneity bounds with p = 0 and q(r) = 2 r³. -/
theorem bounds (w : Params) :
    ⟪∇ output w, w⟫ = 3 * output w ∧
    ‖∇ output w‖ ≤ 6 * ‖w‖^2 ∧ |output w| ≤ 2 * ‖w‖^3 := by
  have h (v : Weights 3) (hv : ‖v‖ ≤ ‖w‖) :
      ⟪partials v, v⟫ = 3 * score 0 v ∧
      ‖partials v‖ ≤ 3 * ‖w‖^2 ∧ |score 0 v| ≤ ‖w‖^3 := by
    have he := euler_error 0 v
    have hb := near_homogeneous (by decide : 0 < 3) 0 v
    rw [(score_gradient 0 v).gradient] at he hb
    norm_num at he hb
    exact ⟨sub_eq_zero.mp he, hb.2.1.trans (by gcongr), hb.2.2.trans (by gcongr)⟩
  obtain ⟨h₁, g₁, f₁⟩ := h w.fst (WithLp.norm_fst_le _ w)
  obtain ⟨h₂, g₂, f₂⟩ := h w.snd (WithLp.norm_snd_le _ w)
  rw [(output_gradient w).gradient, output, WithLp.prod_inner_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_add]
    exact congrArg₂ (· + ·) h₁ h₂
  · rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    change ‖partials w.fst‖^2 + ‖partials w.snd‖^2 ≤ _
    have hsq := add_le_add (pow_le_pow_left₀ (norm_nonneg _) g₁ 2)
      (pow_le_pow_left₀ (norm_nonneg _) g₂ 2)
    exact hsq.trans (by nlinarith [sq_nonneg (‖w‖^2)])
  · exact (abs_add_le _ _).trans (by linarith)

theorem update (η : ℝ) (w : Params) :
    gd η w = w + (η / (1 + exp (output w))) • derivative w := by
  have h : HasGradientAt loss ((-1 / (1 + exp (output w))) • derivative w) w :=
    logistic_gradient (output_gradient w)
  rw [gd, h.gradient, smul_smul, neg_div, mul_neg, neg_smul, sub_neg_eq_add, ← mul_div_assoc,
    mul_one]

def triple (a b c : ℝ) : Weights 3 := WithLp.toLp 2 ![a, b, c]

private theorem partials_triple (a b c : ℝ) :
    partials (triple a b c) = triple (b*c) (a*c) (a*b) := by
  have h₀ : univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h₁ : univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h₂ : univ.erase (2 : Fin 3) = {0, 1} := by decide
  ext i
  fin_cases i
  · change (∏ j ∈ univ.erase (0 : Fin 3), triple a b c j) = b * c
    rw [h₀, prod_insert (by decide), prod_singleton]
    rfl
  · change (∏ j ∈ univ.erase (1 : Fin 3), triple a b c j) = a * c
    rw [h₁, prod_insert (by decide), prod_singleton]
    rfl
  · change (∏ j ∈ univ.erase (2 : Fin 3), triple a b c j) = a * b
    rw [h₂, prod_insert (by decide), prod_singleton]
    rfl

private theorem triple_step (a b c h : ℝ) :
    score 0 (triple a b c + h • partials (triple a b c)) =
      (a + h * (b*c)) * (b + h * (a*c)) * (c + h * (a*b)) := by
  rw [partials_triple]
  simp [score, Fin.prod_univ_three, triple]

/-- The two path products are q - r² and r². The loss is independent of r. -/
def start (q r : ℝ) : Params :=
  WithLp.toLp 2 (triple (r^2 - q) (-1) 1, triple r r 1)

theorem initial_output (q r : ℝ) : output (start q r) = q := by
  simp [output, start, score, triple, Fin.prod_univ_three]
  ring

def nextScore (q h r : ℝ) :=
  -(r^2 - q - h) * (1 - h * (r^2 - q))^2 + r^2 * (1 + h)^2 * (1 + h*r^2)

theorem output_gd (η q r : ℝ) :
    output (gd η (start q r)) = nextScore q (η / (1 + exp q)) r := by
  rw [update, initial_output]
  simp only [output, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
    derivative, WithLp.toLp_fst, WithLp.toLp_snd, start, triple_step, nextScore]
  ring

/-- For fixed q and h the negative term has degree six, the positive term
has degree four. Normalizing before taking the limit keeps this explicit. -/
theorem nextScore_limit (q h : ℝ) :
    Tendsto (fun r => nextScore q h r / r^6) atTop (𝓝 (-(h^2))) := by
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide))
  have hone := tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℝ))
  have h₁ := (hone.sub (hz.const_mul (q+h))).neg
  have h₂ := (hz.sub ((hone.sub (hz.const_mul q)).const_mul h)).pow 2
  have h₃ := ((hz.add_const h).mul hz).const_mul ((1+h)^2)
  have ht := (h₁.mul h₂).add h₃
  simp only [mul_zero, sub_zero, one_mul, mul_one, zero_sub, neg_sq, zero_add, add_zero,
    neg_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold nextScore
  field_simp
  ring

/-- No positive scalar loss threshold, even one depending on η and this
fixed network and dataset, guarantees one-step descent for every start. -/
theorem no_uniform_threshold {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ w : Params, loss w < δ ∧ loss w < log 2 ∧ log 2 < loss (gd η w) := by
  obtain ⟨q, hq, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hδ))).exists
  let h := η / (1 + exp q)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨r, hr, hflip⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((nextScore_limit q h).eventually (gt_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos hh))))).exists
  have hneg : output (gd η (start q r)) < 0 := by
    rw [output_gd]
    simpa using (div_lt_iff₀ (by positivity : 0 < r^6)).mp hflip
  refine ⟨start q r, ?_, ?_, ?_⟩
  · rw [loss, initial_output]
    have hs : exp (-q) < δ := hsmall
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_lt (by linarith)
  · rw [loss, initial_output]
    exact Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq)])
  · rw [loss]
    exact Real.log_lt_log (by positivity) (by linarith [Real.one_lt_exp_iff.mpr (neg_pos.mpr hneg)])

end DeepLogistic.TwoPaths
