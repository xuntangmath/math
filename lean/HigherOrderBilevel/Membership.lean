import HigherOrderBilevel.RootBound
import HigherOrderBilevel.Strong

/-! The initialized class, with one common Lipschitz budget and gap 17. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T n m p : ℕ} {W : Family E} {D L B : ℝ}

def LipDerivative (f : DataFn E) (k : ℕ) (M : ℝ) :=
  ∀ x y, ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f x‖ ≤ M*‖y-x‖

theorem lip_of_dn {f : DataFn E} (hf : Smooth f) (k : ℕ) {M : ℝ}
    (h : ∀ x, dn (k+1) f x ≤ M) : LipDerivative f k M := by
  intro x y
  apply (convex_univ : Convex ℝ (Set.univ : Set (Point E))).norm_image_sub_le_of_norm_fderiv_le
    (f:=iteratedFDeriv ℝ k f) (fun z _ => hf.differentiable_iteratedFDeriv (m:=k)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)) z) _ (Set.mem_univ x) (Set.mem_univ y)
  intro z _
  rw [norm_fderiv_iteratedFDeriv]
  exact h z

def composite (f : DataFn E) (y : E → E × ℝ) (x : E) := f (x,y x)

/-- A subclass of Definition 2.1 with known lower solution at the origin.
All constants L₀ through Lₚ₊₁ are M and the condition budget is κ.
The product maximum norm in LipDerivative only strengthens those bounds.
Strong convexity uses the squared Euclidean lower norm. -/
structure Class (p : ℕ) (M κ : ℝ) (f g : DataFn E) (y : E → E × ℝ) : Prop where
  budgets : 1 ≤ M ∧ 1 ≤ κ
  upper : Smooth f
  lower : Smooth g
  upper_bounds : ∀ k ≤ p, LipDerivative f k M
  lower_bounds : ∀ k, 1 ≤ k → k ≤ p+1 → LipDerivative g k M
  strong : Strong g (M/κ)
  response : ∀ x z, g (x,y x) ≤ g (x,z) ∧ (g (x,z) = g (x,y x) → z = y x)
  initial : y 0 = 0
  smooth : Smooth (composite f y)
  gap : ∀ x, composite f y 0 - composite f y x ≤ 17

theorem root_smooth (T m : ℕ) (W : Family E) (L : ℝ) :
    Smooth (fun x => √(1+outerEnergy T m W L x)) :=
  (contDiff_const.add (outer_smooth _ _ _ _)).sqrt (fun x => by
    have := outer_nonneg T m W L x; positivity)

theorem F_smooth (T m : ℕ) (W : Family E) (L D : ℝ) : Smooth (F T m W L D) :=
  ((root_smooth T m W L).comp (vecP E).contDiff).add ((squash_smooth D).comp (realP E).contDiff)

theorem Ortho.F_bound (w : Ortho T m W) (hm : 0 < m) (ht : 0 < T)
    (he : (T:ℝ) = L^2*m^2) (b : BoundedJets (squash D) p B) {k : ℕ}
    (hk : 1 ≤ k) (hp : k ≤ p) (z : Point E) : dn k (F T m W L D) z ≤ rootBudget p+B := by
  let f := fun x => √(1+outerEnergy T m W L x)
  have u : Smooth f := root_smooth _ _ _ _
  have v := squash_smooth D
  apply (dn_add (u.comp (vecP E).contDiff) (v.comp (realP E).contDiff) k z).trans
  apply add_le_add
  · exact (dn_comp u _ vec_le k z).trans (root_bound (outer_smooth _ _ _ _)
      (outer_nonneg _ _ _ _) (outer_along _ _ _ _) (w.outer_bound hm ht he) hk hp _)
  exact (dn_comp v _ real_le k z).trans (b _ hp _)

def scaleL (n m : ℕ) := ((n*m:ℕ):ℝ)
def cond (C : ℝ) (m : ℕ) := C*m^2

/-- All constants are chosen before the size, dimension or algorithm. -/
theorem uniform_class (p : ℕ) (hp : 3 ≤ p) :
    ∃ M C D δ : ℝ, 1 ≤ M ∧ 1 ≤ C ∧ 3016 ≤ D ∧ 0 < δ ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {n m : ℕ} {W : Family E}, 2 ≤ n → m = n^p → Ortho (lengthT n m) m W →
        let T := lengthT n m
        let L := scaleL n m
        Class p M (cond C m) (F T m W L D) (G T m W L D δ) (Y T m W L) := by
  obtain ⟨D,hd⟩ := safe_exists
  have dp : 0 < D := by linarith [hd.1]
  obtain ⟨B,hB,b⟩ := squash_bound dp (p+2)
  obtain ⟨A,hA,a⟩ := response_constants (p+2) (by omega)
  have ap : 0 ≤ A := by linarith
  have bp : 0 ≤ B := by linarith
  let R := extraBound 2 A B
  let S := extraBound (p+2) A B
  have rp : 0 ≤ R := by unfold R extraBound; positivity
  have sp : 0 ≤ S := by unfold S extraBound; positivity
  obtain ⟨δ,hs⟩ := small_exists R rp
  have δp := hs.1
  let M := max (rootBudget (p+2)+B) (16+δ*S)
  have hM : 1 ≤ M := le_trans (by nlinarith : 1 ≤ 16+δ*S) (le_max_right _ _)
  have mp : 0 < M := by linarith
  let C := M/(δ/4)
  have hc : 1 ≤ C := by rw [show C=M/(δ/4) from rfl,le_div_iff₀ (by positivity)]; linarith [hs.2.1]
  refine ⟨M,C,D,δ,hM,hc,hd.1,δp,?_⟩
  intro E _ _ n m W hn he w T L
  have np : 0 < n := by omega
  have hm : 2 ≤ m := he.symm ▸ (hn.trans (Nat.le_self_pow (by omega) n))
  have m0 : 0 < m := by omega
  have ht : 0 < T := by unfold T lengthT; positivity
  have eq : (T:ℝ) = L^2*m^2 := by unfold T lengthT L scaleL; push_cast; rfl
  have hκ : 1 ≤ cond C m := one_le_mul_of_one_le_of_one_le hc
    (one_le_pow₀ (by exact_mod_cast m0))
  obtain ⟨u,v⟩ := a E w m0 np
  have sm : Smooth (alpha T m W L) := alpha_smooth _ _ _ _
  have e (z : Point E) : dn 2 (extra D (alpha T m W L)) z ≤ R := by
    have b2 : BoundedJets (squash D) 2 B := fun k hk => b k (by omega)
    simpa only [one_pow,mul_one] using extra_bound sm u b2 ap bp le_rfl le_rfl le_rfl z
  have μ : M / cond C m = δ/4/(m:ℝ)^2 := by unfold cond C; field_simp
  have strong : Strong (G T m W L D δ) (M/cond C m) := by rw [μ]; exact w.strong m0 hd hs e
  have gf := w.G_smooth L D δ
  have ff := F_smooth T m W L D
  refine ⟨⟨hM,hκ⟩,ff,gf,?_,?_,strong,?_,exact_initialization ht hm W L,?_,w.gap ht hm hd.1 L⟩
  · intro k hk
    exact lip_of_dn ff k fun z => (w.F_bound m0 ht eq b (by omega : 1 ≤ k+1) (by omega) z).trans
      (le_max_left _ _)
  · intro k hk k1
    apply lip_of_dn gf k
    intro z
    have h : (n:ℝ)^(k+1) ≤ (m:ℝ)^2 := by
      rw [he,Nat.cast_pow,← pow_mul]
      apply pow_le_pow_right₀ (by exact_mod_cast np)
      omega
    have g := extra_bound sm v b ap bp (by exact_mod_cast np)
      (by omega : 2 ≤ k+1) (by omega) z
    exact (w.G_bound (by omega) m0 δp z sp g h).trans (le_max_right _ _)
  · intro x z
    have y (u : E) (s : ℝ) := w.minimum (L:=L) m0 hd.1 δp.le x u s
    exact ⟨y z.1 z.2, strong.unique (by rw [μ]; positivity) gf x _ y z⟩
  · change Smooth (hyper T m W L D)
    rw [w.reduction m0 hd.1]
    exact reduced_smooth _ _ _ _

end HigherOrderBilevel.Initialized
