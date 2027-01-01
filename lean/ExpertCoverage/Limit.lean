import ExpertCoverage.Separation
/-!
# Exact asymptotics and an explicit specialization

For the unsplit algorithm the normalized expected loss equals the
probability of selecting the suboptimal action. Both converge to one.
-/
noncomputable section
namespace ExpertCoverage
open State Filter Topology

theorem scaled_risk {N : ℕ} (hN : 0 < N) (A : Data N → Policy) :
    Real.sqrt N * risk (size N) A =
      prob (size N) (fun D => A D start = true) := by
  rw [risk_identity, gap, ← sqrt_budget (size_pow N), ← mul_assoc,
    mul_one_div_cancel (by positivity : Real.sqrt N ≠ 0), one_mul]

theorem loss_limit (P : Penalty) {cb : ℝ} (hb : 0 < cb)
    (A : (N : ℕ) → Data N → Policy)
    (ha : ∀ N, IsVILCB P (size N) (logParam cb (1 / N) N) (A N)) :
    Tendsto (fun N : ℕ => Real.sqrt N * risk (size N) (A N)) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => prob (size N) (fun D => A N D start = true)) atTop (𝓝 1) := by
  have he : (fun N : ℕ => Real.sqrt N * risk (size N) (A N)) =ᶠ[atTop]
      fun N : ℕ => prob (size N) (fun D => A N D start = true) := by
    filter_upwards [eventually_gt_atTop 0] with N hN using scaled_risk hN (A N)
  suffices hh : Tendsto (fun N : ℕ => Real.sqrt N * risk (size N) (A N)) atTop (𝓝 1) from
    ⟨hh, hh.congr' he⟩
  apply tendsto_order.2
  constructor
  · intro a ha'
    let ε := (1-a)/2
    have hε : 0 < ε := by unfold ε; linarith
    filter_upwards [separation P hb (K := 1) zero_le_one hε 1 0,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with N hl hn
    have hd : 1 / (N:ℝ) < 1 := by rw [div_lt_iff₀ (by linarith : 0 < (N:ℝ))]; linarith
    have hr := (hl.2.2.2.2 (1 / N) (by rw [pow_one]) hd _ (ha N)).1
    rw [div_le_iff₀' (Real.sqrt_pos_of_pos (by linarith : 0 < (N : ℝ)))] at hr
    exact lt_of_lt_of_le (by unfold ε; linarith) hr
  · intro a ha'
    filter_upwards [eventually_gt_atTop 0, size_tendsto.eventually_ge_atTop 2] with N hn hx
    rw [scaled_risk hn]
    apply lt_of_le_of_lt _ ha'
    unfold prob
    apply le_trans _ (avg_const (size N) N 1).le
    apply avg_mono hx
    intro D
    dsimp only
    split <;> norm_num

/-- Equation (28) with c_b = 144, δ = 1/N and one more than the rounded
iteration threshold in Theorem 1 of Li et al. -/
def publishedRun (N : ℕ) (D : Data N) : Policy :=
  greedy (iterate li (size N) (logParam 144 (1 / N) N) D (⌈2 * Real.log (2 * (N:ℝ))⌉₊ + 1))

theorem published_failure :
    Tendsto (fun N : ℕ => Real.sqrt N * risk (size N) (publishedRun N)) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => prob (size N) (fun D => publishedRun N D start = true)) atTop (𝓝 1) := by
  apply loss_limit li (cb := 144) (by norm_num)
  intro N
  exact fixed_run li _ _ N _ (Nat.succ_pos _)

end ExpertCoverage
