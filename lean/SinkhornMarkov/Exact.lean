import SinkhornMarkov.Iteration

/-!
# Comparison with an exact inner solve

On each policy encountered here the soft equation has a fixed point, and
the policy obtained from any such point already results from a single sweep.
-/

noncomputable section
open Real
namespace SinkhornMarkov

lemma soft_shift (I : Instance) {f : Plan} (hf : ∀ t, 0 < f t) (d : Bool)
    {η : ℝ} (hη : 0 < η) {u v : Table} {b : ℝ}
    (hb : ∀ t, mean u t = mean v t + 2*b) (s : State) (i : Bool) :
    soft I d η (fun _ => f) u s i = soft I d η (fun _ => f) v s i + b := by
  have he : weights I η (fun _ => f) u s =
      fun t => exp (-η * b) * weights I η (fun _ => f) v s t := by
    funext t
    simp only [weights, hb]
    rw [show -η * (I.cost s + 1/2 * (mean v t + 2*b)) =
      -η * b + -η * (I.cost s + 1/2 * mean v t) by ring, exp_add]
    ring
  have hp : ∀ t, 0 < weights I η (fun _ => f) v s t := fun t => mul_pos (hf t) (exp_pos _)
  have hpos := div_pos (mass_pos hp d i) (by norm_num : (0:ℝ) < 1/2)
  rw [soft, soft, he, mass_smul, mul_div_assoc, log_mul (exp_pos _).ne' hpos.ne', log_exp]
  field_simp
  ring

theorem exact_exists (I : Instance) {f : Plan} (hf : ∀ t, 0 < f t) (d : Bool)
    {η : ℝ} (hη : 0 < η) : ∃ u, soft I d η (fun _ => f) u = u := by
  let v : Table := fun s _ => I.cost s
  obtain ⟨a, ha⟩ := soft_separated I hf d hη v
  let b := (a true + a false) / 2
  let u : Table := fun s i => I.cost s + a i + b
  have hb (t : State) : mean u t = mean v t + 2*b := by
    unfold mean u v b
    ring
  refine ⟨u, ?_⟩
  funext s i
  rw [soft_shift I hf d hη hb, ha]

theorem exact_matches_sweeps (I : Instance) {f : Plan} (hf : ∀ t, 0 < f t) (d : Bool)
    {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m) (v : Table)
    {u : Table} (hu : soft I d η (fun _ => f) u = u) :
    update I d η (fun _ => f) u =
      update I d η (fun _ => f) ((soft I d η (fun _ => f))^[m] v) := by
  have hs := soft_separated I hf d hη u
  rw [hu] at hs
  rw [update_eq I hs, update_eq I (sweeps_separated I hf d hη hm v)]

end SinkhornMarkov
