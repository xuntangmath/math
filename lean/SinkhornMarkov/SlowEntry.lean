import SinkhornMarkov.Iteration

/-!
# A lower bound independent of the sweep counts and learning rates

The entry (false,true) is cheapest in both its row and its column. The
exponential tilt can only help it relative to its diagonal neighbor.
Its reciprocal increases by at most two per round.
-/

noncomputable section
open Real
namespace SinkhornMarkov

theorem plans_margin (I : Instance) (η : ℕ → ℝ) (n : ℕ) :
    ∃ d, ∀ i, mass (plans I η n) d i = 1 / 2 := by
  cases n with
  | zero => exact ⟨false, product_feasible.margin false⟩
  | succ n => exact ⟨side n, normalize_margin (tilt_pos I (plans_pos I η n) _) _⟩

theorem plans_prob (I : Instance) (η : ℕ → ℝ) (n : ℕ) : Prob (plans I η n) := by
  obtain ⟨_, hd⟩ := plans_margin I η n
  exact prob_of_margin (fun t => (plans_pos I η n t).le) hd

lemma plans_le_half (I : Instance) (η : ℕ → ℝ) (n : ℕ) (t : State) :
    plans I η n t ≤ 1 / 2 := by
  obtain ⟨d, hd⟩ := plans_margin I η n
  exact (le_mass (plans_prob I η n).nonneg d t).trans (hd _).le

def ratio (I : Instance) (d : Bool) (η : ℝ) :=
  exp (-η * ((1/2) * (I.cost (neighbor d) - I.cost bridge)))

lemma ratio_le_one (I : Instance) (d : Bool) {η : ℝ} (hη : 0 < η) :
    ratio I d η ≤ 1 := by
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (I.cheap d))))

lemma bridge_step (I : Instance) (η : ℝ) (f : Plan) (d : Bool) :
    normalize d (tilt I η f) bridge =
      f bridge / (f bridge + f (neighbor d) * ratio I d η) * (1/2) := by
  have hr : ratio I d η * exp (-η * (1/2 * I.cost bridge)) =
      exp (-η * (1/2 * I.cost (neighbor d))) := by
    rw [ratio, ← exp_add]
    congr 1
    ring
  have hs (g : Plan) : mass g d (pin d bridge) = g bridge + g (neighbor d) := by
    cases d <;> simp [mass, pin, bridge, cell, neighbor, add_comm]
  have H : mass (tilt I η f) d (pin d bridge) =
      (f bridge + f (neighbor d) * ratio I d η) * exp (-η * (1/2 * I.cost bridge)) := by
    rw [hs, add_mul, mul_assoc, hr]
    rfl
  rw [normalize, H, tilt, mul_div_mul_right _ _ (exp_pos _).ne']

/-- The index n counts updates, starting from zero. -/
theorem slow_entry (I : Instance) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (n : ℕ) :
    1 / (2 * ((n : ℝ) + 2)) ≤ plans I η n bridge := by
  induction n with
  | zero => norm_num [plans, productPlan]
  | succ n ih =>
    rw [plans, bridge_step]
    have ha := plans_pos I η n bridge
    have hb := plans_pos I η n (neighbor (side n))
    have hq : 0 < ratio I (side n) (η n) := exp_pos _
    have hc := (mul_le_of_le_one_right hb.le (ratio_le_one I (side n) (hη n))).trans
      (plans_le_half I η n _)
    have hi := (div_le_iff₀ (by positivity)).mp ih
    push_cast
    field_simp
    linarith

theorem slow_before (I : Instance) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) {k K : ℕ} (hk : k < K) :
    1 / (2 * ((K : ℝ) + 1)) ≤ plans I η k bridge := by
  have h : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
  apply le_trans _ (slow_entry I hη k)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- A fixed lower bound on all step sizes prevents this cell from vanishing
on the instance with four distinct costs. -/
theorem persistent_entry {η : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hη : ∀ k, r ≤ η k)
    (n : ℕ) : (1 - exp (-r / 20)) / 4 ≤ plans strict η n bridge := by
  let q := exp (-r / 20)
  have hq : 0 < q := exp_pos _
  have hlt : q < 1 := exp_lt_one_iff.mpr (by linarith)
  change (1 - q) / 4 ≤ _
  induction n with
  | zero => change (1 - q) / 4 ≤ 1/4; linarith
  | succ n ih =>
    rw [plans, bridge_step]
    have ha := plans_pos strict η n bridge
    have hb := plans_pos strict η n (neighbor (side n))
    have hp : 0 < ratio strict (side n) (η n) := exp_pos _
    have hratio : ratio strict (side n) (η n) ≤ q := by
      apply exp_le_exp.mpr
      have aux := mul_le_mul (hη n) (strict_margin (side n)) (by norm_num) (hr.le.trans (hη n))
      linarith
    have hc := mul_le_mul (plans_le_half strict η n (neighbor (side n))) hratio
      hp.le (by norm_num)
    have hd := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hlt.le)
    have he := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + q by linarith)
    field_simp
    nlinarith [sq_nonneg (1-q)]

end SinkhornMarkov
