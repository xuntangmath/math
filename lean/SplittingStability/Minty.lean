import SplittingStability.Model
import Mathlib.Analysis.LocallyConvex.Separation

/-!
Minty surjectivity from geometric separation, so the main theorem can start
from graphs maximal under inclusion. No full-domain hypothesis on a resolvent
is needed. We use the convex hull of triples (p,q,⟨p,q⟩). The symmetric
two-point inequality is affine in each triple separately.
-/
noncomputable section
open RealInnerProductSpace
namespace SplittingStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def GraphMono (A : H → H → Prop) :=
  ∀ ⦃x a y b⦄, A x a → A y b → 0 ≤ ⟪x-y,a-b⟫

structure Maximal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  graph : H → H → Prop
  mono : GraphMono graph
  maximal : ∀ B : H → H → Prop, GraphMono B → (∀ x a, graph x a → B x a) →
    ∀ x a, B x a → graph x a

namespace Maximal

theorem contains (A : Maximal H) (x a : H)
    (h : ∀ y b, A.graph y b → 0 ≤ ⟪x-y,a-b⟫) : A.graph x a := by
  let B := fun y b => A.graph y b ∨ (y = x ∧ b = a)
  have hm : GraphMono B := by
    intro y b z c hy hz
    rcases hy with hy|⟨rfl,rfl⟩ <;> rcases hz with hz|⟨rfl,rfl⟩
    · exact A.mono hy hz
    · rw [← neg_sub z y, ← neg_sub c b, inner_neg_left, inner_neg_right, neg_neg]
      exact h _ _ hy
    · exact h _ _ hz
    · simp
  exact A.maximal B hm (fun _ _ hy => Or.inl hy) x a (Or.inr ⟨rfl,rfl⟩)

theorem nonempty (A : Maximal H) : ∃ x a, A.graph x a := by
  by_contra! hn
  exact hn 0 0 (A.contains 0 0 (fun y b hy => (hn y b hy).elim))

end Maximal

namespace Minty
private abbrev Point (H : Type*) := (H × H) × ℝ

private def compatible (x y : Point H) : Prop :=
  ⟪x.1.1,y.1.2⟫ + ⟪y.1.1,x.1.2⟫ ≤ x.2 + y.2

private theorem symm {x y : Point H} (h : compatible x y) : compatible y x := by
  unfold compatible at h ⊢
  linarith

private theorem halfspace (y : Point H) : Convex ℝ {x | compatible x y} := by
  intro x hx z hz a b ha hb hab
  simp only [Set.mem_setOf_eq, compatible, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right] at hx hz ⊢
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hz hb,
    congrArg (fun t => t * y.2) hab]

private def liftGraph (A : H → H → Prop) : Set (Point H) :=
  {z | A z.1.1 z.1.2 ∧ z.2 = ⟪z.1.1,z.1.2⟫}

private theorem hull {A : H → H → Prop} (hA : GraphMono A) {x y : Point H}
    (hx : x ∈ convexHull ℝ (liftGraph A)) (hy : y ∈ convexHull ℝ (liftGraph A)) :
    compatible x y := by
  refine (convexHull_min (t := {z | compatible z y}) ?_ (halfspace y)) hx
  intro p hp
  apply symm
  refine (convexHull_min (t := {z | compatible z p}) ?_ (halfspace p)) hy
  intro q hq
  have h := hA hq.1 hp.1
  simp only [inner_sub_left,inner_sub_right] at h
  change compatible q p
  rw [compatible,hp.2,hq.2]
  linarith

private def project : Point H →ₗ[ℝ] H × ℝ where
  toFun x := (x.1.1 - x.1.2,x.2)
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add]; abel
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_sub]
    · rfl

private def below (H : Type*) [NormedAddCommGroup H] :=
  {z : H × ℝ | 4*z.2 + ‖z.1‖^2 < 0}

private theorem below_iff (z : H × ℝ) :
    z ∈ below H ↔ ∀ x : H, z.2 + ⟪x,z.1⟫ < ‖x‖^2 := by
  change 4*z.2 + ‖z.1‖^2 < 0 ↔ _
  constructor
  · intro h x
    have hs := sq_nonneg ‖(2 : ℝ) • x - z.1‖
    rw [norm_sub_sq_real, norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      real_inner_smul_left] at hs
    linarith
  · intro h
    specialize h ((1/2 : ℝ) • z.1)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
    linarith

private theorem convex_below : Convex ℝ (below H) := by
  apply convex_iff_forall_pos.mpr
  intro z hz w hw a b ha hb hab
  apply (below_iff _).mpr
  intro x
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    inner_add_right,real_inner_smul_right]
  linarith only [mul_lt_mul_of_pos_left ((below_iff _).mp hz x) ha,
    mul_lt_mul_of_pos_left ((below_iff _).mp hw x) hb, congrArg (fun t => t * ‖x‖^2) hab]

private theorem disjoint {A : H → H → Prop} (hA : GraphMono A) :
    Disjoint (below H) (project '' convexHull ℝ (liftGraph A)) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨x,hx,rfl⟩
  have h := hull hA hx hx
  unfold compatible at h
  change 4 * x.2 + ‖x.1.1 - x.1.2‖^2 < 0 at hz
  rw [norm_sub_sq_real] at hz
  have hp := sq_nonneg ‖x.1.1 + x.1.2‖
  rw [norm_add_sq_real] at hp
  linarith

variable [CompleteSpace H]

/-- Separate a projected graph hull from the strict hypograph of -‖·‖²/4. -/
private theorem separator {A : H → H → Prop} (hA : GraphMono A)
    (hne : ∃ p q, A p q) :
    ∃ x : H, ∀ p q, A p q → ‖x‖^2 ≤ ⟪x,p-q⟫ + ⟪p,q⟫ := by
  have ho : IsOpen (below H) :=
    isOpen_lt ((continuous_const.mul continuous_snd).add (continuous_fst.norm.pow 2)) continuous_const
  obtain ⟨f,u,hf,hg⟩ := geometric_hahn_banach_open convex_below ho
    ((convex_convexHull ℝ (liftGraph A)).linear_image project) (disjoint hA)
  have hg' (p q : H) (hp : A p q) : u ≤ f (p-q,⟪p,q⟫) :=
    hg _ ⟨((p,q),⟪p,q⟫),subset_convexHull ℝ (liftGraph A) ⟨hp,rfl⟩,rfl⟩
  let c := f (0,1)
  have decomp (d : H) (s : ℝ) : f (d,s) = f (d,0) + s*c := by
    conv_lhs => rw [show (d,s) = (d,(0:ℝ)) + s • ((0 : H),(1:ℝ)) by simp]
    rw [map_add,map_smul,smul_eq_mul]
  have hc : 0 < c := by
    obtain ⟨p,q,hpq⟩ := hne
    let s := min ⟪p,q⟫ (-(‖p-q‖^2) - 1)
    have hs : (p-q,s) ∈ below H := by
      change 4*s + ‖p-q‖^2 < 0
      linarith only [show s ≤ -(‖p-q‖^2) - 1 from min_le_right _ _,sq_nonneg ‖p-q‖]
    have he := (hf _ hs).trans_le (hg' p q hpq)
    rw [decomp _ s, decomp _ ⟪p,q⟫] at he
    by_contra! h
    linarith only [he,mul_le_mul_of_nonpos_right (show s ≤ ⟪p,q⟫ from min_le_left _ _) h]
  let g := f.comp (ContinuousLinearMap.inl ℝ H ℝ)
  let x := (InnerProductSpace.toDual ℝ H).symm (c⁻¹ • g)
  have form (d : H) (s : ℝ) : f (d,s) = c * (⟪x,d⟫ + s) := by
    have hx : ⟪x,d⟫ = c⁻¹ * f (d,0) := by
      unfold x
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    rw [decomp, hx, mul_add, ← mul_assoc, mul_inv_cancel₀ hc.ne',one_mul,mul_comm c s]
  refine ⟨x, fun p q hp => ?_⟩
  by_contra! hn
  let s := ⟪x,p-q⟫ + ⟪p,q⟫ - 2 * ‖x‖^2
  have hs : ((2 : ℝ) • x,s) ∈ below H := by
    change 4*s + ‖(2 : ℝ) • x‖^2 < 0
    rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    unfold s
    linarith
  have he := (hf _ hs).trans_le (hg' p q hp)
  rw [form, form, real_inner_smul_right, real_inner_self_eq_norm_sq] at he
  unfold s at he
  linarith

/-- Minty's range theorem at unit stepsize. -/
theorem surjective (A : Maximal H) (w : H) : ∃ x, A.graph x (w-x) := by
  let B := fun x b => A.graph x (b+w)
  have hm : GraphMono B := by
    intro x a y b ha hb
    have h := A.mono ha hb
    rwa [add_sub_add_right_eq_sub] at h
  obtain ⟨p,q,hpq⟩ := A.nonempty
  have hne : ∃ p q, B p q := ⟨p,q-w,by unfold B; simpa using hpq⟩
  obtain ⟨x,hx⟩ := separator hm hne
  refine ⟨x,A.contains x (w-x) ?_⟩
  intro y b hy
  have h := hx y (b-w) (by unfold B; simpa using hy)
  simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm] at h ⊢
  linarith

end Minty

def Maximal.resolvent [CompleteSpace H] (A : Maximal H) : Resolvent H where
  J w := Classical.choose (Minty.surjective A w)
  mono w v := A.mono (Classical.choose_spec (Minty.surjective A w))
    (Classical.choose_spec (Minty.surjective A v))

theorem Maximal.graph_iff [CompleteSpace H] (A : Maximal H) (x a : H) :
    A.graph x a ↔ A.resolvent.J (x+a) = x := by
  have h : A.graph (A.resolvent.J (x+a)) (x+a-A.resolvent.J (x+a)) :=
    Classical.choose_spec (Minty.surjective A (x+a))
  constructor
  · intro hx
    have he := A.mono h hx
    rw [show x+a-A.resolvent.J (x+a)-a = -(A.resolvent.J (x+a)-x) by abel,
      inner_neg_right,real_inner_self_eq_norm_sq] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  · intro hx
    rwa [hx,add_sub_cancel_left] at h

/-- Conversely every oracle in the convergence theorem comes from an actual
maximal monotone graph, in particular each of the explicit test oracles. -/
def Resolvent.asMaximal (A : Resolvent H) : Maximal H where
  graph x a := A.J (x+a) = x
  mono := by
    intro x a y b hx hy
    have h := A.mono (x+a) (y+b)
    rw [hx,hy,add_sub_cancel_left,add_sub_cancel_left] at h
    exact h
  maximal := by
    intro B hm hb x a hx
    let y := A.J (x+a)
    have hy : B y (x+a-y) := hb _ _ (by rw [add_sub_cancel])
    have h := hm hy hx
    rw [show x+a-y-a = -(y-x) by abel, inner_neg_right,real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖y-x‖ = 0))

theorem Resolvent.roundtrip [CompleteSpace H] (A : Resolvent H) :
    A.asMaximal.resolvent = A := by
  have eq : A.asMaximal.resolvent.J = A.J := by
    funext w
    have h := (A.asMaximal.graph_iff (A.J w) (w - A.J w)).mp
      (show A.J (A.J w + (w - A.J w)) = A.J w by rw [add_sub_cancel])
    rwa [add_sub_cancel] at h
  suffices ∀ B : Resolvent H, B.J = A.J → B = A from this _ eq
  rintro ⟨J,h⟩ he
  cases A
  congr

end SplittingStability
