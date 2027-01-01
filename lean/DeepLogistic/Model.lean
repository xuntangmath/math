import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
One positive observation at input 1. Each of the M scalar linear layers has
its own trainable weight. The output shift b is fixed. All gradients are
Euclidean gradients on the full parameter space, including off the diagonal.
-/
noncomputable section
open Real Finset
open scoped Gradient RealInnerProductSpace ContDiff

namespace DeepLogistic

abbrev Weights (M : ℕ) := EuclideanSpace ℝ (Fin M)

variable {M : ℕ}

def score (b : ℝ) (w : Weights M) : ℝ := (∏ i, w i) + b

def risk (b : ℝ) (w : Weights M) : ℝ := log (1 + exp (-score b w))

def partials (w : Weights M) : Weights M :=
  WithLp.toLp 2 fun i => ∏ j ∈ univ.erase i, w j

theorem smooth_score (b : ℝ) : ContDiff ℝ ∞ (score (M := M) b) := by
  exact (contDiff_prod (t := univ) (f := fun i (w : Weights M) => w i)
    fun i _ => (EuclideanSpace.proj i : Weights M →L[ℝ] ℝ).contDiff).add contDiff_const

private def productD (s : Finset (Fin M)) (w : Weights M) : Weights M →L[ℝ] ℝ :=
  ∑ i ∈ s, (∏ j ∈ s.erase i, w j) • EuclideanSpace.proj i

private theorem hasProductD (s : Finset (Fin M)) (w : Weights M) :
    HasFDerivAt (fun v : Weights M => ∏ i ∈ s, v i) (productD s w) w :=
  HasFDerivAt.finset_prod (u := s)
    (g := fun i (v : Weights M) => v i)
    (g' := fun i => (EuclideanSpace.proj i : Weights M →L[ℝ] ℝ)) (x := w)
    fun i _ => (EuclideanSpace.proj i : Weights M →L[ℝ] ℝ).hasFDerivAt

theorem score_gradient (b : ℝ) (w : Weights M) :
    HasGradientAt (score b) (partials w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasProductD univ w).add_const b).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, partials, productD,
    ContinuousLinearMap.sum_apply, mul_comm, RCLike.inner_apply]

theorem logistic_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g w : E} (hf : HasGradientAt f g w) :
    HasGradientAt (fun v => log (1 + exp (-f v))) ((-1 / (1 + exp (f w))) • g) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := hf.hasFDerivAt.neg.exp.const_add 1
  refine (h.log (by dsimp; positivity)).congr_fderiv ?_
  rw [map_smul, smul_neg, ← neg_smul, smul_smul]
  congr 1
  rw [Pi.neg_apply, exp_neg]
  field_simp
  ring

theorem risk_gradient (b : ℝ) (w : Weights M) :
    HasGradientAt (risk b) ((-1 / (1 + exp (score b w))) • partials w) w :=
  logistic_gradient (score_gradient b w)

theorem homogeneous_part (b c : ℝ) (w : Weights M) :
    score b (c • w) - b = c ^ M * (score b w - b) := by
  simp [score, Finset.prod_mul_distrib]

theorem euler_error (b : ℝ) (w : Weights M) :
    ⟪∇ (score b) w, w⟫ - (M : ℝ) * score b w = -(M : ℝ) * b := by
  rw [(score_gradient b w).gradient, PiLp.inner_apply]
  have h (i : Fin M) : ⟪partials w i, w i⟫ = ∏ j, w j := by
    simpa [partials, RCLike.inner_apply, mul_comm] using
      (univ.mul_prod_erase (fun j => w j) (mem_univ i))
  simp_rw [h]
  simp [score, mul_add]

private theorem product_bound (w : Weights M) (s : Finset (Fin M)) :
    |∏ i ∈ s, w i| ≤ ‖w‖ ^ s.card := by
  rw [abs_prod, ← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _)
    (fun i _ => by simpa using PiLp.norm_apply_le w i)

private theorem projection_bound (i : Fin M) :
    ‖(EuclideanSpace.proj i : Weights M →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact PiLp.norm_apply_le x i

private theorem productD_bound (s : Finset (Fin M)) (w : Weights M) :
    ‖productD s w‖ ≤ s.card * ‖w‖ ^ (s.card - 1) := by
  unfold productD
  rw [← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ ?_)
  intro i hi
  refine (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (projection_bound i)).trans ?_)
  rw [Real.norm_eq_abs, ← card_erase_of_mem hi]
  exact product_bound w _

private def row (w : Weights M) (i : Fin M) : Weights M →L[ℝ] (Weights M →L[ℝ] ℝ) :=
  (productD (univ.erase i) w).smulRight (EuclideanSpace.proj i : Weights M →L[ℝ] ℝ)

private theorem row_bound (w : Weights M) (i : Fin M) :
    ‖row w i‖ ≤ ((M-1 : ℕ) : ℝ) * ‖w‖ ^ (M-2) := by
  apply (row w i).opNorm_le_bound (by positivity)
  intro v
  rw [row, ContinuousLinearMap.smulRight_apply]
  refine (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (projection_bound i)).trans ?_)
  refine ((productD (univ.erase i) w).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa [card_erase_of_mem, Nat.sub_sub] using productD_bound (univ.erase i) w

private theorem productD_deriv (w : Weights M) :
    HasFDerivAt (productD univ) (∑ i, row w i) w := by
  refine HasFDerivAt.fun_sum (𝕜 := ℝ) (x := w) (u := univ) (A' := row w)
    (A := fun i (v : Weights M) => (∏ j ∈ univ.erase i, v j) •
      (EuclideanSpace.proj i : Weights M →L[ℝ] ℝ)) ?_
  intro i _
  exact (hasProductD (univ.erase i) w).smul_const (F := Weights M →L[ℝ] ℝ)
    (EuclideanSpace.proj i)

/-- A polynomial Hessian bound of the order in the GD smoothness hypothesis. -/
theorem hessian_bound (b : ℝ) (w : Weights M) :
    ‖fderiv ℝ (fderiv ℝ (score b)) w‖ ≤
      M * (((M-1 : ℕ) : ℝ) * ‖w‖ ^ (M-2)) := by
  have hd : fderiv ℝ (score b : Weights M → ℝ) = productD univ :=
    funext fun v => ((hasProductD univ v).add_const b).fderiv
  rw [hd, (productD_deriv w).fderiv]
  have h := (norm_sum_le univ (row w)).trans
    (sum_le_card_nsmul univ (fun i => ‖row w i‖) _ (fun i _ => row_bound w i))
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- Definition 1, conditions A1–A3, with p(r) = M|b|r and q(r) = r^M + |b|.
The displayed bounds are global, including parameters with zero entries. -/
theorem near_homogeneous (hM : 0 < M) (b : ℝ) (w : Weights M) :
    |⟪∇ (score b) w, w⟫ - (M : ℝ) * score b w| ≤ M * |b| ∧
    ‖∇ (score b) w‖ ≤ M * ‖w‖ ^ (M - 1) ∧
    |score b w| ≤ ‖w‖ ^ M + |b| := by
  refine ⟨by simp [euler_error, abs_mul], ?_, ?_⟩
  · rw [(score_gradient b w).gradient, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    calc
      _ ≤ ∑ _i : Fin M, (‖w‖ ^ (M - 1)) ^ 2 := by
        refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa [partials, abs_prod, card_erase_of_mem] using product_bound w (univ.erase i)
      _ = (M : ℝ) * (‖w‖ ^ (M - 1)) ^ 2 := by simp
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · exact (abs_add_le _ _).trans (add_le_add_left
      (by simpa using product_bound w univ) _)

def diagonal (M : ℕ) (x : ℝ) : Weights M := WithLp.toLp 2 fun _ => x

@[simp] theorem score_diagonal (b x : ℝ) :
    score b (diagonal M x) = x ^ M + b := by simp [score, diagonal]

theorem norm_diagonal {x : ℝ} (hx : 0 ≤ x) :
    ‖diagonal M x‖ = √(M : ℝ) * x := by
  simp [EuclideanSpace.norm_eq, diagonal, Real.sqrt_mul, Real.sqrt_sq hx]

/-- The scalar dynamics will be derived from the vector update. -/
def step (k : ℕ) (η b x : ℝ) := x + η * x ^ k / (1 + exp (x ^ (k + 1) + b))

def train (M : ℕ) (η b : ℝ) : ℕ → Weights M
  | 0 => diagonal M 1
  | n + 1 => train M η b n - η • ∇ (risk b) (train M η b n)

def weight (k : ℕ) (η b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => step k η b (weight k η b n)

/-- k = M - 1. Equal initialization is maintained by ordinary GD. -/
theorem train_eq (k : ℕ) (η b : ℝ) (n : ℕ) :
    train (k + 1) η b n = diagonal (k + 1) (weight k η b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [train, ih, (risk_gradient b _).gradient, score_diagonal, weight]
    ext i
    simp [partials, diagonal, card_erase_of_mem, step]
    ring

end DeepLogistic
