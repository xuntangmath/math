import SplittingStability.Regularity
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Weak limits, including nonseparable spaces. Compactness is applied to
ultrafilters, so no metrizability or subsequence extraction is needed. -/
noncomputable section
open RealInnerProductSpace Filter Topology
namespace SplittingStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Weak (f : ℕ → H) (l : Filter ℕ) (x : H) : Prop :=
  ∀ a : H, Tendsto (fun n => ⟪f n, a⟫) l (𝓝 ⟪x, a⟫)

namespace Weak
variable {f g : ℕ → H} {x y : H} {l : Filter ℕ}

theorem of_strong (hf : Tendsto f l (𝓝 x)) : Weak f l x :=
  fun _ => hf.inner tendsto_const_nhds

theorem const (v : H) : Weak (fun _ => v) l v := of_strong tendsto_const_nhds

theorem add (hf : Weak f l x) (hg : Weak g l y) :
    Weak (fun n => f n + g n) l (x+y) := by
  intro a
  simp only [inner_add_left]
  exact (hf a).add (hg a)

theorem sub (hf : Weak f l x) (hg : Weak g l y) :
    Weak (fun n => f n - g n) l (x-y) := by
  intro a
  simp only [inner_sub_left]
  exact (hf a).sub (hg a)

theorem smul (c : ℝ) (hf : Weak f l x) :
    Weak (fun n => c • f n) l (c • x) := by
  intro a
  simp only [real_inner_smul_left]
  exact (hf a).const_mul c

theorem cong (hf : Weak f l x) (he : ∀ n, f n = g n) : Weak g l x :=
  fun a => Tendsto.congr (fun n => congrArg (fun v => ⟪v,a⟫) (he n)) (hf a)

theorem via_ultra (h : ∀ U : Ultrafilter ℕ, U.toFilter ≤ atTop → Weak f U x) :
    Weak f atTop x := by
  intro a
  exact (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => h U hU a

/-- Weak compactness of a closed Hilbert ball by Riesz and Banach-Alaoglu. -/
theorem exists_limit [CompleteSpace H] (U : Ultrafilter ℕ) {B : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ B) : ∃ x, Weak f U x := by
  let j : H → WeakDual ℝ H := fun v => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H v)
  have hu : (↑(U.map (j ∘ f)) : Filter (WeakDual ℝ H)) ≤
      𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) B) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    apply Eventually.of_forall
    intro n
    change InnerProductSpace.toDual ℝ H (f n) ∈ Metric.closedBall (0 : StrongDual ℝ H) B
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hf n
  obtain ⟨p, _, hp⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ H) B) _ hu
  rw [Ultrafilter.coe_map] at hp
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual p), fun a => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous a).tendsto p).comp
    (show Tendsto (j ∘ f) U (𝓝 p) from hp)

end Weak

theorem Resolvent.bound (A : Resolvent H) (w : H) : ‖A.J w‖ ≤ ‖w‖ + ‖A.J 0‖ := by
  have ha := A.mono w 0
  rw [show w - A.J w - (0 - A.J 0) = w - (A.J w - A.J 0) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq] at ha
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (A.J w - A.J 0) w)
  have hc : ‖A.J w - A.J 0‖ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  linarith only [hc, (le_abs_self _).trans (abs_norm_sub_norm_le (A.J w) (A.J 0))]

theorem Problem.x_bounded (P : Problem H) (z : State H) {v : State H} (hv : P.step v = v) :
    ∃ B, ∀ n, ‖P.x (P.run z n)‖ ≤ B := by
  obtain ⟨B,hB⟩ := P.bounded z hv
  refine ⟨5 * B + B + ‖P.A.J 0‖, fun n => ?_⟩
  apply (P.A.bound _).trans
  apply add_le_add_left
  unfold w₁
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  norm_num
  linarith only [(hB n).1, (hB n).2]

def WeakState (s : ℕ → State H) (l : Filter ℕ) (v : State H) :=
  Weak (fun n => (s n).1) l v.1 ∧ Weak (fun n => (s n).2) l v.2

private theorem energy_diff {s : ℕ → State H} {l : Filter ℕ} {v : State H}
    (h : WeakState s l v) (a b : State H) :
    Tendsto (fun n => energy (s n) a - energy (s n) b) l (𝓝 (energy v a - energy v b)) := by
  have eq (z : State H) : energy z a - energy z b =
      ‖a.1‖^2 + ‖a.2‖^2 - (‖b.1‖^2 + ‖b.2‖^2) -
      2 * (⟪z.1, a.1-b.1⟫ + ⟪z.2, a.2-b.2⟫) := by
    simp only [energy, norm_sub_sq_real, inner_sub_right]
    ring
  simp only [eq]
  exact tendsto_const_nhds.sub (((h.1 _).add (h.2 _)).const_mul 2)

/-- Opial's uniqueness argument in the two-component product geometry. -/
theorem Problem.unique_weak (P : Problem H) (z : State H) {a b : State H}
    {l L : Filter ℕ} [l.NeBot] [L.NeBot] (hl : l ≤ atTop) (hL : L ≤ atTop)
    (ha : P.step a = a) (hb : P.step b = b)
    (wa : WeakState (P.run z) l a) (wb : WeakState (P.run z) L b) : a = b := by
  obtain ⟨_,ea⟩ := P.energy_limit z ha
  obtain ⟨_,eb⟩ := P.energy_limit z hb
  have he := (tendsto_nhds_unique (energy_diff wa a b) ((ea.sub eb).mono_left hl)).trans
    (tendsto_nhds_unique ((ea.sub eb).mono_left hL) (energy_diff wb a b))
  simp only [energy, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sub_zero, zero_sub] at he
  have h₁ : ‖a.1 - b.1‖ = 0 := by
    nlinarith only [he, sq_nonneg ‖a.2-b.2‖, sq_nonneg ‖b.1-a.1‖, sq_nonneg ‖b.2-a.2‖]
  have h₂ : ‖a.2 - b.2‖ = 0 := by
    nlinarith only [he, sq_nonneg ‖a.1-b.1‖, sq_nonneg ‖b.1-a.1‖, sq_nonneg ‖b.2-a.2‖]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp h₁)) (sub_eq_zero.mp (norm_eq_zero.mp h₂))

end SplittingStability
