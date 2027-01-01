import HigherOrderBilevel.Potential

/-! The scalar correction and uniform bounds used for the response. -/
noncomputable section
open Real
namespace HigherOrderBilevel.Initialized

theorem cutoff_flat {t : ℝ} (ht : 3 ≤ |t|) : cutoff t = 0 := by
  unfold cutoff
  rcases le_abs.mp ht with h|h
  · rw [smoothTransition.one_of_one_le (show 1 ≤ t-2 by linarith),
        smoothTransition.zero_of_nonpos (show -t-2 ≤ 0 by linarith)]
    ring
  · rw [smoothTransition.zero_of_nonpos (show t-2 ≤ 0 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ -t-2 by linarith)]
    ring

theorem clip_small (x : ℝ) : |clip x| ≤ |x| := by
  have h : Antitone (fun t => clip t - t) := by
    apply antitone_of_deriv_nonpos
    · exact fun t => ((clip_deriv t).sub (hasDerivAt_id' t)).differentiableAt
    intro t
    change deriv (clip - fun r => r) t ≤ 0
    rw [((clip_deriv t).sub (hasDerivAt_id' t)).deriv]
    linarith [(cutoff_bounds t).2]
  have e := clip_eq (by norm_num : |(0:ℝ)| ≤ 2)
  rcases le_total 0 x with a|a
  · have b : clip x - x ≤ clip 0 - 0 := h a
    rw [abs_of_nonneg a,abs_of_nonneg (by linarith [clip_mono a] : 0 ≤ clip x)]
    linarith
  · have b : clip 0 - 0 ≤ clip x - x := h a
    rw [abs_of_nonpos a,abs_of_nonpos (by linarith [clip_mono a] : clip x ≤ 0)]
    linarith

theorem clip_bound (x : ℝ) : |clip x| ≤ 3 := by
  rcases le_or_gt |x| 3 with h|h
  · exact (clip_small x).trans h
  rcases lt_abs.mp h with a|a
  · obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope _ _ a clip_smooth.continuous.continuousOn
      (fun t _ => clip_deriv t)
    rw [cutoff_flat (le_abs.mpr (.inl ht.1.le)),eq_div_iff (by linarith)] at e
    have b : clip x = clip 3 := by linarith
    rw [b]; exact (clip_small _).trans (by norm_num)
  · obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope _ _ (show x < -3 by linarith)
      clip_smooth.continuous.continuousOn (fun t _ => clip_deriv t)
    rw [cutoff_flat (le_abs.mpr (.inr (by linarith [ht.2]))),eq_div_iff (by linarith)] at e
    have b : clip x = clip (-3) := by linarith
    rw [b]; exact (clip_small _).trans (by norm_num)

def squash (D s : ℝ) := D * clip (s / D)
def correction (D a s : ℝ) := (s^2 + a^2)/2 - squash D s * a

theorem squash_id {D a : ℝ} (hd : 3016 ≤ D) (ha : |a| ≤ 3016) : squash D a = a := by
  have hp : 0 < D := by linarith
  have e : |a/D| ≤ 2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  rw [squash,clip_eq e,mul_div_cancel₀ _ hp.ne']

theorem correction_nonneg {D : ℝ} (hd : 3016 ≤ D) (a s : ℝ) : 0 ≤ correction D a s := by
  have hp : 0 < D := by linarith
  have h : |squash D s| ≤ |s| := by
    rw [squash,abs_mul,abs_of_pos hp]
    have e := clip_small (s/D)
    rw [abs_div,abs_of_pos hp,le_div_iff₀ hp] at e
    linarith
  have e := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at e
  unfold correction
  nlinarith [sq_nonneg (squash D s-a)]

theorem correction_zero {D a : ℝ} (hd : 3016 ≤ D) (ha : |a| ≤ 3016) :
    correction D a a = 0 := by
  rw [correction,squash_id hd ha]; ring

theorem cap_bound (x : ℝ) : |cap x - 16| ≤ 3016 := by
  rw [cap]
  have e := abs_le.mp (clip_bound (x/1000))
  rw [abs_le]; constructor <;> linarith

end HigherOrderBilevel.Initialized
