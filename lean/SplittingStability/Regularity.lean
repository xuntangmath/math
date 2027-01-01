import SplittingStability.Energy

/-! Asymptotic regularity without a one-step averagedness bound. -/
noncomputable section
open RealInnerProductSpace Filter Topology
namespace SplittingStability

variable {H : Type*} [NormedAddCommGroup H]

theorem vanishing_sq {a : ℕ → H} {b : ℕ → ℝ}
    (hle : ∀ n, ‖a n‖^2 ≤ b n) (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have h := squeeze_zero (f := fun n => ‖a n‖^2) (fun _ => sq_nonneg _) hle hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

private theorem limit_drop {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun n => a n - a (n+1)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using ha.sub (ha.comp (tendsto_add_atTop_nat 1))

/-- On a bounded orbit, asymptotically constant increments with a limiting
norm must vanish. Compare a block of m steps with m times its first step. -/
theorem increments [NormedSpace ℝ H] {r d : ℕ → H} {B l : ℝ} (hr : ∀ n, ‖r n‖ ≤ B)
    (hs : ∀ n, r (n+1) = r n - d n)
    (hd : Tendsto (fun n => d n - d (n+1)) atTop (𝓝 0))
    (hl : Tendsto (fun n => ‖d n‖) atTop (𝓝 l)) : Tendsto d atTop (𝓝 0) := by
  have block (m : ℕ) :
      Tendsto (fun n => m • d n - (r n - r (n+m))) atTop (𝓝 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := (ih.comp (tendsto_add_atTop_nat 1)).add (hd.const_smul m)
      simp only [Function.comp_apply, smul_zero, add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      dsimp
      rw [show n + 1 + m = n + m.succ by omega, hs n, succ_nsmul, smul_sub]
      abel
  have bound (m : ℕ) : (m : ℝ) * l ≤ 2 * B := by
    have h := ((hl.const_mul (m : ℝ)).sub (block m).norm)
    rw [norm_zero, sub_zero] at h
    refine le_of_tendsto h (Eventually.of_forall fun n => ?_)
    have h₁ := (le_abs_self _).trans (abs_norm_sub_norm_le (m • d n) (r n - r (n+m)))
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul_of_nonneg (Nat.cast_nonneg _), Nat.cast_smul_eq_nsmul] at h₁
    linarith only [h₁, norm_sub_le (r n) (r (n+m)), hr n, hr (n+m)]
  have hl₀ : l = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto hl (Eventually.of_forall fun n => norm_nonneg _))
    by_contra! hp
    obtain ⟨m,hm⟩ := exists_nat_gt (2 * B / l)
    exact (not_lt_of_ge (bound m)) ((div_lt_iff₀ hp).mp hm)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hl₀ ▸ hl)

variable [InnerProductSpace ℝ H]

theorem inner_small {a b : ℕ → H} {B : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ n, ‖b n‖ ≤ B) :
    Tendsto (fun n => ⟪a n, b n⟫) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun n => ‖a n‖ * B)
  · intro n
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  · simpa using ha.norm.mul_const B

namespace Problem
variable (P : Problem H) (z : State H)

theorem fejer {v : State H} (hv : P.step v = v) :
    Antitone (fun n => energy (P.run z n) v) := by
  apply antitone_nat_of_succ_le
  intro n
  dsimp only
  rw [P.run_succ]
  simpa only [hv] using P.nonexp (P.run z n) v

theorem energy_limit {v : State H} (hv : P.step v = v) :
    ∃ l, Tendsto (fun n => energy (P.run z n) v) atTop (𝓝 l) :=
  ⟨_, tendsto_atTop_ciInf (P.fejer z hv) ⟨0, by rintro _ ⟨n,rfl⟩; exact energy_nonneg _ _⟩⟩

theorem bounded {v : State H} (hv : P.step v = v) :
    ∃ B : ℝ, ∀ n, ‖(P.run z n).1‖ ≤ B ∧ ‖(P.run z n).2‖ ≤ B := by
  refine ⟨energy z v + 1 + ‖v.1‖ + ‖v.2‖, fun n => ?_⟩
  have h : energy (P.run z n) v ≤ energy z v := P.fejer z hv (Nat.zero_le n)
  unfold energy at h ⊢
  have aux (a b : H) : ‖a‖ ≤ ‖a-b‖^2 + 1 + ‖b‖ := by
    linarith only [(le_abs_self _).trans (abs_norm_sub_norm_le a b), sq_nonneg (‖a-b‖ - 1),
      norm_nonneg (a-b)]
  constructor
  · linarith only [aux (P.run z n).1 v.1, h, sq_nonneg ‖(P.run z n).2-v.2‖, norm_nonneg v.2]
  · linarith only [aux (P.run z n).2 v.2, h, sq_nonneg ‖(P.run z n).1-v.1‖, norm_nonneg v.1]

theorem g_and_u {v : State H} (hv : P.step v = v) :
    Tendsto (fun n => P.g (P.run z n)) atTop (𝓝 0) ∧
    Tendsto (fun n => P.u (P.run z n)) atTop (𝓝 (P.u v)) := by
  obtain ⟨_,hl⟩ := P.energy_limit z hv
  have h := (limit_drop hl).const_mul 14
  rw [mul_zero] at h
  have hle (n : ℕ) : ‖P.g (P.run z n)‖^2 + ‖P.u (P.run z n) - P.u v‖^2 ≤
      14 * (energy (P.run z n) v - energy (P.run z (n+1)) v) := by
    rw [P.run_succ]
    simpa only [hv, ((P.fixed_iff v).mp hv).2, sub_zero] using P.dec (P.run z n) v
  constructor
  · exact vanishing_sq (fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans (hle n)) h
  · rw [← tendsto_sub_nhds_zero_iff]
    exact vanishing_sq (fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans (hle n)) h

def speed (s : State H) := ‖P.d s‖^2 + ‖P.g s‖^2

theorem speed_eq (s : State H) : energy s (P.step s) = P.speed s := by
  simp [energy, step, speed]

theorem speed_limit : ∃ l, Tendsto (fun n => P.speed (P.run z n)) atTop (𝓝 l) := by
  have h : Antitone (fun n => P.speed (P.run z n)) := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [P.run_succ, ← P.speed_eq]
    exact P.nonexp _ _
  refine ⟨_, tendsto_atTop_ciInf h ⟨0, ?_⟩⟩
  rintro _ ⟨n,rfl⟩
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem d_change {v : State H} (hv : P.step v = v) :
    Tendsto (fun n => P.d (P.run z n) - P.d (P.run z (n+1))) atTop (𝓝 0) := by
  obtain ⟨_,hl⟩ := P.speed_limit z
  obtain ⟨B,hB⟩ := P.bounded z hv
  have hg := (P.g_and_u z hv).1
  have hgg : Tendsto (fun n => P.g (P.run z n) - P.g (P.run z (n+1))) atTop (𝓝 0) := by
    simpa only [sub_zero, Function.comp_def] using hg.sub (hg.comp (tendsto_add_atTop_nat 1))
  have hip := inner_small hgg (b := fun n => (P.run z n).1 - (P.run z (n+1)).1)
    (B := B+B) (fun n => (norm_sub_le _ _).trans (add_le_add (hB n).1 (hB (n+1)).1))
  have hlim := ((((limit_drop hl).const_mul 120).add ((hgg.norm.pow 2).const_mul 4000)).add
    ((hg.norm.pow 2).const_mul 240)).add (hip.const_mul 80)
  norm_num only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hlim
  refine vanishing_sq (fun n => ?_) hlim
  have h := P.second (P.run z n) (P.run z (n+1))
  have he (k : ℕ) : energy (P.run z k) (P.run z (k+1)) = P.speed (P.run z k) := by
    rw [run_succ, speed_eq]
  rw [he n, ← P.run_succ z (n+1), ← P.run_succ z n, he (n+1)] at h
  rw [show (P.run z n).2 - (P.run z (n+1)).2 = P.g (P.run z n) by
    rw [P.run_succ]; simp [step]] at h
  exact h

theorem regularity {v : State H} (hv : P.step v = v) :
    Tendsto (fun n => P.d (P.run z n)) atTop (𝓝 0) ∧
    Tendsto (fun n => P.g (P.run z n)) atTop (𝓝 0) := by
  have hg := (P.g_and_u z hv).1
  obtain ⟨B,hB⟩ := P.bounded z hv
  obtain ⟨l,hl⟩ := P.speed_limit z
  refine ⟨increments (r := fun n => (P.run z n).1) (fun n => (hB n).1) ?_
    (P.d_change z hv) (l := Real.sqrt l) ?_, hg⟩
  · intro n
    dsimp only
    rw [P.run_succ]
    rfl
  · have h := (hl.sub (hg.norm.pow 2)).sqrt
    simpa only [speed, add_sub_cancel_right, norm_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, Real.sqrt_sq (norm_nonneg _)] using h

end Problem
end SplittingStability
