import DeepLogistic.Dynamics

/-! A logistic inverse-loss margin with a polynomial offset. On one
observation the inverse loss returns the signed score exactly. -/
noncomputable section
open Filter Topology Real

namespace DeepLogistic

def inverseLoss (L : ℝ) : ℝ := -log (exp L - 1)

def margin {M : ℕ} (b : ℝ) (w : Weights M) := score b w / ‖w‖ ^ M

/-- Subtract the fixed shift and a lower-order polynomial in the norm. -/
def modified {M : ℕ} (b A : ℝ) (w : Weights M) :=
  (inverseLoss (risk b w) - b - A * ‖w‖ ^ (M - 1)) / ‖w‖ ^ M

variable {k : ℕ} {η b A x : ℝ}

theorem inverseLoss_risk {M : ℕ} (b : ℝ) (w : Weights M) :
    inverseLoss (risk b w) = score b w := by
  rw [inverseLoss, risk, Real.exp_log (by positivity), add_sub_cancel_left, log_exp, neg_neg]

theorem modified_diagonal (hx : 0 < x) :
    modified b A (diagonal (k+1) x) =
      1 / (√((k+1 : ℕ) : ℝ)) ^ (k+1) - A / (√((k+1 : ℕ) : ℝ) * x) := by
  rw [modified, inverseLoss_risk, score_diagonal, add_sub_cancel_right, norm_diagonal hx.le,
    Nat.add_sub_cancel, sub_div, mul_pow, mul_pow]
  field_simp
  ring

theorem modified_strictMono (hη : 0 < η) (hA : 0 < A) :
    StrictMono (fun n => modified b A (train (k+1) η b n)) := by
  intro m n hmn
  have hm := weight_pos (k := k) (b := b) hη m
  have hn := weight_pos (k := k) (b := b) hη n
  simp only [train_eq, train_eq, modified_diagonal hm, modified_diagonal hn]
  have h := weight_strictMono (k := k) (b := b) hη hmn
  gcongr

theorem modified_limit (hη : 0 < η) :
    Tendsto (fun n => modified b A (train (k+1) η b n))
      atTop (𝓝 (1 / (√((k+1 : ℕ) : ℝ)) ^ (k+1))) := by
  have hx := weight_atTop (k := k) (b := b) hη
  have hn := hx.const_mul_atTop (show 0 < √((k+1 : ℕ) : ℝ) by positivity)
  have ht := (tendsto_const_nhds (x := 1 / (√((k+1 : ℕ) : ℝ)) ^ (k+1))).sub
    ((tendsto_const_nhds (x := A)).div_atTop hn)
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  rw [train_eq, modified_diagonal (weight_pos hη n)]

theorem margin_limit (hη : 0 < η) :
    Tendsto (fun n => margin b (train (k+1) η b n))
      atTop (𝓝 (1 / (√((k+1 : ℕ) : ℝ)) ^ (k+1))) := by
  have hx := weight_atTop (k := k) (b := b) hη
  have hn := hx.const_mul_atTop (show 0 < √((k+1 : ℕ) : ℝ) by positivity)
  have hpow := (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero k)).comp hn
  have ht := (tendsto_const_nhds (x := 1 / (√((k+1 : ℕ) : ℝ)) ^ (k+1))).add
    ((tendsto_const_nhds (x := b)).div_atTop hpow)
  rw [add_zero] at ht
  refine ht.congr fun n => ?_
  have hp := weight_pos (k := k) (b := b) hη n
  simp only [Function.comp_apply, margin, train_eq, score_diagonal, norm_diagonal hp.le,
    add_div, mul_pow]
  field_simp

theorem modified_le_margin {M : ℕ} (w : Weights M) (hb : 0 ≤ b) (hA : 0 ≤ A) :
    modified b A w ≤ margin b w := by
  rw [modified, inverseLoss_risk, margin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ hb)

end DeepLogistic
