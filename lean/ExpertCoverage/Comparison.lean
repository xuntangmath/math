import ExpertCoverage.Counts
/-!
# A strict reversal of the true action ordering

With a sufficiently high continuation value for the winning state, the
expert's empirical variance forces a large penalty. With a low continuation
value the unpenalized backup already loses. The safe action only pays the
linear term in the Bernstein radius. The comparison is uniform in time.
-/
noncomputable section
namespace ExpertCoverage
open State
namespace Scale
variable {x w L : ℝ} {N : ℕ} {D : Data N}

theorem safe_bonus (h : Scale x w L N) (P : Penalty) (hd : Typical x w D) :
    P.radius L (visits D start true) 0 N < gap x := by
  have hx := h.xpos
  have hl := h.Lpos
  have hm := h.safe_pos hd
  have hlin : 4 * L / visits D start true ≤ gap x / 2 := by
    calc
      _ ≤ 4 * (x^2 / 32) / (x^6 / 4) := by
        have hL : L ≤ x^2 / 32 := by linarith only [h.upper]
        gcongr
        exact h.safe_count hd
      _ = _ := by unfold gap; field_simp; norm_num
  have hs : 5 / (N : ℝ) < gap x / 2 := by
    rw [h.hN, gap]
    field_simp
    linarith only [h.powers.1]
  exact lt_of_le_of_lt (P.deterministic N hl hm) (by linarith only [hlin, hs])

theorem expert_bonus (h : Scale x w L N) (P : Penalty) (hd : Typical x w D)
    {V : State → ℝ} (h0 : V lose = 0) (hv : 1 ≤ V win) :
    16 * w * gap x ≤ P.radius L (visits D start false) (variance D start false V) N := by
  have hx := h.xpos
  have hm := h.expert_pos hd
  obtain ⟨hp, hp', _⟩ := h.fraction_bounds hd
  have hvar : 1/16 ≤ variance D start false V := by
    rw [expert_variance D hm h0]
    calc
      (1:ℝ)/16 = (1/4) * (1/4) * 1^2 := by norm_num
      _ ≤ _ := by
        have : (1:ℝ)/4 ≤ 1 - fraction D := by linarith
        gcongr
  apply le_trans _ (P.stochastic _ N h.Lpos hm)
  refine le_min (Real.le_sqrt_of_sq_le ?_) (by linarith [h.small])
  calc
    (16 * w * gap x)^2 = (64 * w)^2 / x^8 * (1/16) := by unfold gap; ring
    _ ≤ L / visits D start false * variance D start false V := by
      have hl := h.Lpos
      have hcount := (h.expert_count hd).2
      have hL := h.lower
      gcongr

theorem safe_score (h : Scale x w L N) (P : Penalty) (hd : Typical x w D)
    {V : State → ℝ} (h0 : V lose = 0) :
    1 / 2 - 2 * gap x < backup P x L D V start true := by
  rw [backup, reward, safe_emp D (h.safe_pos hd) h0, safe_variance D (h.safe_pos hd) h0]
  exact lt_max_of_lt_left (by linarith only [h.safe_bonus P hd])

theorem expert_score (h : Scale x w L N) (P : Penalty) (hd : Typical x w D)
    {V : State → ℝ} (h0 : V lose = 0) (hV : V win ≤ 2) :
    backup P x L D V start false ≤ 1 / 2 - 2 * gap x := by
  obtain ⟨hg, hg'⟩ := gap_bounds h.hx
  obtain ⟨hp, hp', he⟩ := h.fraction_bounds hd
  have hp0 : 0 ≤ fraction D := by linarith
  rw [backup, reward, expert_emp D (h.expert_pos hd) h0]
  refine max_le ?_ (by linarith)
  rcases le_total 1 (V win) with hv | hv
  · have hpen := h.expert_bonus P hd h0 hv
    have hmax := mul_le_mul_of_nonneg_left hV hp0
    have hwg := mul_le_mul_of_nonneg_right h.hw hg.le
    linarith only [he, hwg, hmax, hpen, hg]
  · have hmax := mul_le_mul_of_nonneg_left hv hp0
    have hb := P.nonneg L (visits D start false) (variance D start false V) N
    linarith only [hp', hg', hmax, hb]

theorem reversal (h : Scale x w L N) (P : Penalty) (hd : Typical x w D) (t : ℕ) :
    iterate P x L D (t + 1) start false < iterate P x L D (t + 1) start true := by
  obtain ⟨hu, h0⟩ := invariant P h.hx L D t
  exact (h.expert_score P hd h0 (hu win).2).trans_lt (h.safe_score P hd h0)

/-- Every positive iteration count and every tie-breaking rule fail
on the same event. No accuracy assumption on the iterates is needed. -/
theorem wrong_action (h : Scale x w L N) (P : Penalty) (hd : Typical x w D)
    {t : ℕ} (ht : 0 < t) {π : Policy} (hπ : Greedy (iterate P x L D t) π) :
    π start = true := by
  cases t with
  | zero => exact (lt_irrefl _ ht).elim
  | succ t =>
    have hg := hπ start true
    cases ha : π start with
    | true => rfl
    | false =>
      rw [ha] at hg
      exact ((h.reversal P hd t).not_ge hg).elim

end Scale
end ExpertCoverage
