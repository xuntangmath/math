import SinkhornMarkov.Model

/-!
# Algorithm 3, specialized to two fair marginals

Clip rows, clip columns, then add the rank-one correction. For zero residual
the correction is zero, in agreement with the totalized real division in Lean.
-/

noncomputable section
open Finset
namespace SinkhornMarkov

def factor (x : ℝ) : ℝ := min ((1/2) / x) 1

def clip (d : Bool) (f : Plan) : Plan :=
  fun t => factor (mass f d (pin d t)) * f t

def deficit (g : Plan) (d i : Bool) : ℝ := 1/2 - mass g d i

def fill (g : Plan) : Plan := fun t =>
  g t + deficit g false t.1 * deficit g true t.2 / (∑ i, deficit g false i)

def rounded (f : Plan) : Plan := fill (clip true (clip false f))

lemma factor_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ factor x :=
  le_min (div_nonneg (by norm_num) hx) zero_le_one

lemma clip_nonneg {f : Plan} (h : ∀ t, 0 ≤ f t) (d : Bool) :
    ∀ t, 0 ≤ clip d f t :=
  fun t => mul_nonneg (factor_nonneg (mass_nonneg h _ _)) (h t)

lemma clip_le {f : Plan} (h : ∀ t, 0 ≤ f t) (d : Bool) (t : State) :
    clip d f t ≤ f t := by
  exact mul_le_of_le_one_left (h t) (min_le_right _ _)

lemma clip_mass_le {f : Plan} (h : ∀ t, 0 ≤ f t) (d i : Bool) :
    mass (clip d f) d i ≤ 1/2 := by
  have hp (j : Bool) : pin d (cell d i j) = i := by cases d <;> rfl
  have he : mass (clip d f) d i = factor (mass f d i) * mass f d i := by
    simp only [mass, clip, hp, mul_sum]
  rw [he]
  rcases (mass_nonneg h d i).eq_or_lt with hz | hp'
  · rw [← hz, mul_zero]
    norm_num
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp'.le).trans
      (div_mul_cancel₀ _ hp'.ne').le

lemma clip_retain {f : Plan} (h : ∀ t, 0 ≤ f t) (ht : ∑ t, f t ≤ 1)
    (d : Bool) (t : State) : (1/2) * f t ≤ clip d f t := by
  rcases (h t).eq_or_lt with hz | hp
  · simp [clip, ← hz]
  have hpos := hp.trans_le (le_mass h d t)
  have hub := (mass_le_sum h d (pin d t)).trans ht
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact le_min ((le_div_iff₀ hpos).mpr (by linarith)) (by norm_num)

lemma clips_deficit {f : Plan} (h : ∀ t, 0 ≤ f t) :
    ∀ d i, 0 ≤ deficit (clip true (clip false f)) d i := by
  intro d i
  apply sub_nonneg.mpr
  cases d with
  | false =>
    apply le_trans _ (clip_mass_le h false i)
    exact sum_le_sum fun _ _ => clip_le (clip_nonneg h false) true _
  | true => exact clip_mass_le (clip_nonneg h false) true i

lemma deficit_sum (g : Plan) (d : Bool) : ∑ i, deficit g d i = 1 - ∑ t, g t := by
  simp only [deficit, sum_sub_distrib, mass_total]
  norm_num

lemma fill_mass (g : Plan) (d i : Bool) :
    mass (fill g) d i = mass g d i +
      deficit g d i * (∑ j, deficit g (!d) j) / (∑ j, deficit g false j) := by
  cases d <;> simp only [mass, fill, Fintype.sum_bool, cell, Bool.false_eq_true,
    if_false, if_true, Bool.not_false, Bool.not_true] <;> ring

theorem fill_feasible {g : Plan} (hg : ∀ t, 0 ≤ g t)
    (hd : ∀ d i, 0 ≤ deficit g d i) : Feasible (fill g) := by
  have hn : ∀ t, 0 ≤ fill g t := fun t => add_nonneg (hg t)
    (div_nonneg (mul_nonneg (hd _ _) (hd _ _)) (sum_nonneg fun _ _ => hd _ _))
  have hm : ∀ d i, mass (fill g) d i = 1/2 := by
    intro d i
    rw [fill_mass, deficit_sum, deficit_sum]
    by_cases hz : 1 - ∑ t, g t = 0
    · have hi : deficit g d i ≤ ∑ j, deficit g d j :=
        single_le_sum (f := deficit g d) (fun j _ => hd d j) (mem_univ i)
      rw [deficit_sum, hz] at hi
      have he := le_antisymm hi (hd d i)
      rw [he, zero_mul, zero_div, add_zero]
      exact (sub_eq_zero.mp he).symm
    · rw [mul_div_cancel_right₀ _ hz, deficit]
      ring
  exact ⟨prob_of_margin hn (hm false), hm⟩

theorem rounded_feasible {f : Plan} (hf : Prob f) : Feasible (rounded f) :=
  fill_feasible (clip_nonneg (clip_nonneg hf.nonneg false) true) (clips_deficit hf.nonneg)

lemma clip_retain_small {f : Plan} (h : ∀ t, 0 ≤ f t) (d : Bool) (t : State)
    (hm : mass f d (pin d t) ≤ 3/4) : (2/3) * f t ≤ clip d f t := by
  rcases (h t).eq_or_lt with hz | hp
  · simp [clip, ← hz]
  have hpos := hp.trans_le (le_mass h d t)
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact le_min ((le_div_iff₀ hpos).mpr (by linarith)) (by norm_num)

/-- A row heavier than 3/4 loses at least 1/4 of the total mass in the
first clipping. In particular every subsequent column weighs at most 3/4. -/
lemma clipped_total {f : Plan} (hf : Prob f) {i : Bool} (hi : 3/4 < mass f false i) :
    ∑ t, clip false f t ≤ 3/4 := by
  have split_rows (g : Plan) : ∑ t, g t = mass g false i + mass g false (!i) := by
    rw [← mass_total g false, Fintype.sum_bool]
    cases i <;> simp [add_comm]
  have ht := hf.total
  rw [split_rows] at ht ⊢
  have hs : mass (clip false f) false (!i) ≤ mass f false (!i) :=
    sum_le_sum fun _ _ => clip_le hf.nonneg false _
  linarith [clip_mass_le hf.nonneg false i]

/-- Each clipping retains at least half the cell. At least one of the two
retains two thirds, and the rank-one correction can only add mass. -/
theorem rounded_retain {f : Plan} (hf : Prob f) (t : State) :
    f t / 3 ≤ rounded f t := by
  have h₁ := clip_retain hf.nonneg hf.total.le false t
  have ht : ∑ u, clip false f u ≤ 1 :=
    (sum_le_sum fun u _ => clip_le hf.nonneg false u).trans hf.total.le
  have h₂ := clip_retain (clip_nonneg hf.nonneg false) ht true t
  have hd := clips_deficit hf.nonneg
  unfold rounded fill
  refine le_add_of_le_of_nonneg ?_
    (div_nonneg (mul_nonneg (hd _ _) (hd _ _)) (sum_nonneg fun _ _ => hd _ _))
  rcases le_or_gt (mass f false (pin false t)) (3/4) with h | h
  · linarith [clip_retain_small hf.nonneg false t h]
  · have hm := (mass_le_sum (clip_nonneg hf.nonneg false) true (pin true t)).trans
      (clipped_total hf h)
    linarith [clip_retain_small (clip_nonneg hf.nonneg false) true t hm]

end SinkhornMarkov
