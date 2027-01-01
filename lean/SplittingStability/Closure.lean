import SplittingStability.Weak

/-!
Pass to limits by testing each graph at the limiting resolvent input.
We first add all inequalities, so no passage to the limit in a product
of two weakly convergent factors is needed.
-/
noncomputable section
open RealInnerProductSpace Filter Topology
namespace SplittingStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem trial (A : Resolvent H) (i j q : H) :
    ‖A.J j - q‖^2 ≤ ⟪A.J i - q, i - j - (A.J i - q)⟫ +
      ⟪(A.J i - q) - (i - j - (A.J i - q)), A.J j - q⟫ := by
  have h := A.mono i j
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm] at h ⊢
  linarith only [h]

private theorem trial_forward (F : Forward H) (k q u₀ : H) :
    ‖F.C k - F.C q‖^2 ≤ ⟪k-q,F.C k-u₀⟫ + ⟪k-q,u₀-F.C q⟫ := by
  rw [← inner_add_right, sub_add_sub_cancel]
  exact F.coco k q

namespace Problem
variable (P : Problem H)

def i₂ (z : State H) := w₂ z + P.x z
def i₃ (z : State H) := w₃ z + P.x z + P.y z - P.u z

def offset (x i q j : H) := (x - q) - (i - j - (x - q))

/-- A comparison at a candidate consensus q, state v and forward value f.
No graph membership is assumed for these candidates. -/
theorem test (z v : State H) (q f : H) :
    ‖P.A.J (w₁ v) - q‖^2 + ‖P.B.J (w₂ v + q) - q‖^2 +
    ‖P.D.J (w₃ v + q + q - f) - q‖^2 + ‖P.u z - P.F.C q‖^2 ≤
      7 * drop (z.1-v.1) (z.2-v.2) (P.d z) (P.g z) +
      (14/3 : ℝ) * ⟪P.g z, P.u z - f⟫ +
      ⟪offset (P.x z) (w₁ z) q (w₁ v), P.A.J (w₁ v) - q⟫ +
      ⟪offset (P.y z) (P.i₂ z) q (w₂ v + q), P.B.J (w₂ v + q) - q⟫ +
      ⟪offset (P.t z) (P.i₃ z) q (w₃ v + q + q - f), P.D.J (w₃ v + q + q - f) - q⟫ +
      ⟪P.k z - q, f - P.F.C q⟫ := by
  have hx : P.x z - q = P.t z - q - (2 : ℝ) • P.d z + (4 : ℝ) • P.g z := by
    rw [P.x_eq z]; module
  have hy : P.y z - q = P.t z - q + P.d z + (5 : ℝ) • P.g z := by
    rw [P.y_eq z]; module
  have he := balance (z.1-v.1) (z.2-v.2) _ _ _ (P.u z - f) _ _ hx hy
  have ha := trial P.A (w₁ z) (w₁ v) q
  have hb := trial P.B (P.i₂ z) (w₂ v + q) q
  have hc := trial P.D (P.i₃ z) (w₃ v + q + q - f) q
  have hf := trial_forward P.F (P.k z) q f
  have h₁ : (-5 : ℝ) • (z.1-v.1) + (z.2-v.2) = w₁ z - w₁ v := by unfold w₁; module
  have h₂ : (4 : ℝ) • (z.1-v.1) + (2 : ℝ) • (z.2-v.2) + (P.x z - q) =
      P.i₂ z - (w₂ v + q) := by unfold i₂ w₂; module
  have h₃ : (z.1-v.1) - (3 : ℝ) • (z.2-v.2) + (P.x z-q) + (P.y z-q) - (P.u z-f) =
      P.i₃ z - (w₃ v + q + q - f) := by unfold i₃ w₃; module
  rw [work, h₁, h₂, h₃] at he
  have hk : ⟪P.k z - q, P.u z - f⟫ = ⟪P.t z - q, P.u z - f⟫ +
      (14/3 : ℝ) * ⟪P.g z, P.u z - f⟫ := by
    rw [P.k_eq, add_sub_right_comm, inner_add_left, real_inner_smul_left]
  unfold offset
  linarith! only [ha, hb, hc, hf, he, hk, sq_nonneg ‖P.g z‖]

private theorem drop_limit (z : State H) {s : State H} (hs : P.step s = s) (v : State H) :
    Tendsto (fun n => drop ((P.run z n).1-v.1) ((P.run z n).2-v.2)
      (P.d (P.run z n)) (P.g (P.run z n))) atTop (𝓝 0) := by
  obtain ⟨hd,hg⟩ := P.regularity z hs
  obtain ⟨B,hB⟩ := P.bounded z hs
  have h₁ := inner_small hd (b := fun n => (P.run z n).1-v.1) (B := B+‖v.1‖)
    (fun n => (norm_sub_le _ _).trans (add_le_add (hB n).1 le_rfl))
  have h₂ := inner_small hg (b := fun n => (P.run z n).2-v.2) (B := B+‖v.2‖)
    (fun n => (norm_sub_le _ _).trans (add_le_add (hB n).2 le_rfl))
  have h := (((h₁.add h₂).const_mul 2).sub (hd.norm.pow 2)).sub (hg.norm.pow 2)
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [drop, norm_sub_sq_real _ (P.d _), norm_sub_sq_real _ (P.g _),
    real_inner_comm (P.d _), real_inner_comm (P.g _)]
  ring

theorem shadows (z : State H) {s : State H} (hs : P.step s = s)
    {l : Filter ℕ} (hl : l ≤ atTop) {q : H} (hx : Weak (fun n => P.x (P.run z n)) l q) :
    Weak (fun n => P.y (P.run z n)) l q ∧ Weak (fun n => P.t (P.run z n)) l q ∧
    Weak (fun n => P.k (P.run z n)) l q := by
  obtain ⟨hd,hg⟩ := P.regularity z hs
  have wd := Weak.of_strong (hd.mono_left hl)
  have wg := Weak.of_strong (hg.mono_left hl)
  have ht : Weak (fun n => P.t (P.run z n)) l q := by
    have h := (hx.add (wd.smul 2)).sub (wg.smul 4)
    simp only [smul_zero, add_zero, sub_zero] at h
    apply h.cong
    intro n
    rw [x_eq]
    abel
  refine ⟨?_,ht,?_⟩
  · have h := (ht.add wd).add (wg.smul 5)
    simp only [smul_zero, add_zero] at h
    exact h.cong fun n => (P.y_eq _).symm
  · have h := ht.add (wg.smul (14/3))
    simp only [smul_zero, add_zero] at h
    exact h.cong fun n => (P.k_eq _).symm

private theorem offset_limit {l : Filter ℕ} {x i : ℕ → H} {q j : H}
    (hx : Weak x l q) (hi : Weak i l j) (a : H) :
    Tendsto (fun n => ⟪offset (x n) (i n) q j, a⟫) l (𝓝 0) := by
  have h := ((hx.sub (Weak.const q)).sub ((hi.sub (Weak.const j)).sub (hx.sub (Weak.const q)))) a
  simpa only [sub_self, inner_zero_left, offset] using h

set_option maxHeartbeats 800000 in
theorem closed (z : State H) {s : State H} (hs : P.step s = s)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {q : H} {v : State H}
    (hw : WeakState (P.run z) l v) (hx : Weak (fun n => P.x (P.run z n)) l q) :
    P.step v = v ∧ P.t v = q := by
  obtain ⟨hy,ht,hk⟩ := P.shadows z hs hl hx
  obtain ⟨hg,hu⟩ := P.g_and_u z hs
  have h₁ : Weak (fun n => w₁ (P.run z n)) l (w₁ v) :=
    (hw.1.smul (-5)).add hw.2
  have h₂ : Weak (fun n => P.i₂ (P.run z n)) l (w₂ v + q) :=
    ((hw.1.smul 4).add (hw.2.smul 2)).add hx
  have h₃ : Weak (fun n => P.i₃ (P.run z n)) l (w₃ v + q + q - P.u s) :=
    (((hw.1.sub (hw.2.smul 3)).add hx).add hy).sub (Weak.of_strong (hu.mono_left hl))
  have h₄ := (hk.sub (Weak.const q)) (P.u s - P.F.C q)
  rw [sub_self, inner_zero_left] at h₄
  have hgu : Tendsto (fun n => ⟪P.g (P.run z n), P.u (P.run z n) - P.u s⟫) l (𝓝 0) := by
    simpa only [inner_zero_left] using
      (hg.inner (𝕜 := ℝ) (hu.sub_const (P.u s))).mono_left hl
  have hr := ((((((P.drop_limit z hs v).mono_left hl).const_mul 7).add
    (hgu.const_mul (14/3))).add (offset_limit hx h₁ (P.A.J (w₁ v) - q))).add
    (offset_limit hy h₂ (P.B.J (w₂ v + q) - q))).add
    (offset_limit ht h₃ (P.D.J (w₃ v + q + q - P.u s) - q))
  have hr' := hr.add h₄
  simp only [mul_zero, add_zero] at hr'
  have hsq := (hu.mono_left hl).sub_const (P.F.C q)
  let X := P.A.J (w₁ v) - q
  let Y := P.B.J (w₂ v + q) - q
  let T := P.D.J (w₃ v + q + q - P.u s) - q
  have he : ‖X‖^2 + ‖Y‖^2 + ‖T‖^2 + ‖P.u s - P.F.C q‖^2 ≤ 0 :=
    le_of_tendsto_of_tendsto
      (tendsto_const_nhds.add (hsq.norm.pow 2)) hr' (Eventually.of_forall fun n =>
        P.test (P.run z n) v q (P.u s))
  have zeros : X = 0 ∧ Y = 0 ∧ T = 0 ∧ P.u s - P.F.C q = 0 := by
    simp only [← norm_eq_zero (E := H)]
    constructor
    · nlinarith [sq_nonneg ‖Y‖, sq_nonneg ‖T‖, sq_nonneg ‖P.u s-P.F.C q‖]
    refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg ‖X‖, sq_nonneg ‖Y‖, sq_nonneg ‖T‖,
      sq_nonneg ‖P.u s-P.F.C q‖]
  obtain ⟨hX,hY,hT,hU⟩ := zeros
  have ax : P.x v = q := sub_eq_zero.mp hX
  have ay : P.y v = q := by rw [y, ax]; exact sub_eq_zero.mp hY
  have ak : P.k v = q := by rw [k, mix, ax, ay]; module
  have at' : P.t v = q := by
    rw [t, ax, ay, u, ak, ← sub_eq_zero.mp hU]
    exact sub_eq_zero.mp hT
  exact ⟨P.fixed_of_consensus ax ay at', at'⟩

end Problem
end SplittingStability
