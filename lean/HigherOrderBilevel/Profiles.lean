import HigherOrderBilevel.Differentials

/-! Dimension-free constants for the clipped one-dimensional profiles. -/
noncomputable section
open scoped ContDiff Topology
open Filter Real
namespace HigherOrderBilevel.Initialized
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem clip_flat {t : ℝ} (ht : 3 ≤ |t|) :
    clip t = if 0 < t then clip 3 else clip (-3) := by
  rcases lt_trichotomy 3 |t| with a|a|a
  · rcases lt_abs.mp a with h|h
    · rw [if_pos (by linarith)]
      obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope _ _ h clip_smooth.continuous.continuousOn
        (fun x _ => clip_deriv x)
      rw [cutoff_flat (le_abs.mpr (.inl hx.1.le)),eq_div_iff (by linarith)] at e
      linarith
    rw [if_neg (by linarith)]
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope _ _ (show t < -3 by linarith)
      clip_smooth.continuous.continuousOn (fun x _ => clip_deriv x)
    rw [cutoff_flat (le_abs.mpr (.inr (by linarith [hx.2]))),eq_div_iff (by linarith)] at e
    linarith
  · split_ifs with e
    · rw [abs_of_pos e] at a; rw [← a]
    rw [abs_of_nonpos (le_of_not_gt e)] at a; rw [show t = -3 by linarith]
  · linarith

theorem clip_near {t : ℝ} (ht : 3 < |t|) : clip =ᶠ[𝓝 t] (fun _ => clip t) := by
  rcases lt_abs.mp ht with h|h
  · filter_upwards [lt_mem_nhds h] with s hs
    change 3 < s at hs
    rw [clip_flat (le_abs.mpr (.inl hs.le)),clip_flat ht.le,if_pos (by linarith),if_pos (by linarith)]
  filter_upwards [gt_mem_nhds (show t < -3 by linarith)] with s hs
  change s < -3 at hs
  rw [clip_flat (le_abs.mpr (.inr (by linarith : 3 ≤ -s))),clip_flat ht.le,
    if_neg (by linarith),if_neg (by linarith)]

theorem dn_flat {k : ℕ} (hk : 0 < k) {f : X → ℝ} {x : X} {a : ℝ}
    (h : f =ᶠ[𝓝 x] (fun _ => a)) : dn k f x = 0 := by
  unfold dn
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
  exact dn_const hk a x

def BoundedJets (f : X → ℝ) (p : ℕ) (B : ℝ) :=
  ∀ k ≤ p, ∀ x, dn k f x ≤ B

theorem tail_bound {f : ℝ → ℝ} (hf : Smooth f) {r : ℝ} (hr : 0 < r)
    (h : ∀ x, r ≤ |x| → f x = if 0 < x then f r else f (-r)) (p : ℕ) :
    ∃ B, 1 ≤ B ∧ BoundedJets f p B := by
  have one (k : ℕ) : ∃ B, ∀ x, dn k f x ≤ B := by
    obtain ⟨B,b⟩ := (isCompact_Icc (a:=-r) (b:=r)).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (finite_order k)).continuousOn
    refine ⟨B, fun x => ?_⟩
    rcases le_or_gt |x| r with e|e
    · exact b x (abs_le.mp e)
    have np : 0 ≤ B := (norm_nonneg _).trans (b r ⟨by linarith,le_rfl⟩)
    by_cases hk : k=0
    · subst k
      simp only [dn,norm_iteratedFDeriv_zero] at b ⊢
      rw [h x e.le]
      split_ifs <;> exact b _ ⟨by linarith,by linarith⟩
    apply le_trans _ np
    rcases lt_abs.mp e with a|a
    · apply le_of_eq
      apply dn_flat (a:=f r) (by omega)
      filter_upwards [lt_mem_nhds a] with y hy
      change r < y at hy
      rw [h _ (le_abs.mpr (.inl hy.le)),if_pos (by linarith)]
    apply le_of_eq
    apply dn_flat (a:=f (-r)) (by omega)
    filter_upwards [gt_mem_nhds (show x < -r by linarith)] with y hy
    change y < -r at hy
    rw [h y (le_abs.mpr (.inr (by linarith))),if_neg (by linarith)]
  induction p with
  | zero =>
    obtain ⟨B,b⟩ := one 0
    exact ⟨max 1 B,le_max_left _ _,fun k hk x => by
      have : k=0 := by omega
      subst k; exact (b x).trans (le_max_right _ _)⟩
  | succ p ih =>
    obtain ⟨A,a,u⟩ := ih
    obtain ⟨B,b⟩ := one (p+1)
    refine ⟨max A B,a.trans (le_max_left _ _),fun k hk x => ?_⟩
    rcases eq_or_lt_of_le hk with rfl|e
    · exact (b x).trans (le_max_right _ _)
    exact (u _ (by omega) x).trans (le_max_left _ _)

theorem squash_smooth (D : ℝ) : Smooth (squash D) := by
  unfold squash
  exact contDiff_const.mul (clip_smooth.comp (contDiff_id.div_const _))

theorem squash_bound {D : ℝ} (hd : 0 < D) (p : ℕ) :
    ∃ B, 1 ≤ B ∧ BoundedJets (squash D) p B := by
  apply tail_bound (squash_smooth D) (show 0 < 3*D by positivity)
  intro x hx
  have e : ∀ y : ℝ, 3*D ≤ |y| → squash D y = D * (if 0 < y then clip 3 else clip (-3)) := by
    intro y hy
    have h : 3 ≤ |y/D| := by rwa [abs_div,abs_of_pos hd,le_div_iff₀ hd]
    simp only [squash,clip_flat h,div_pos_iff_of_pos_right hd]
  rw [e x hx,e (3*D) (le_abs_self _),e (-(3*D)) (by rw [abs_neg]; apply le_abs_self),
    if_pos (by positivity : (0:ℝ)<3*D),if_neg (by linarith : ¬(0:ℝ)< -(3*D))]
  split <;> rfl

def shape (j : ℕ) (x : ℝ) := clip x ^ j
theorem shape_smooth (j : ℕ) : Smooth (shape j) := clip_smooth.pow _
theorem shape_bound (j p : ℕ) : ∃ B, 1 ≤ B ∧ BoundedJets (shape j) p B := by
  apply tail_bound (shape_smooth j) (by norm_num : (0:ℝ)<3)
  intro x hx
  unfold shape
  rw [clip_flat hx]
  split <;> rfl

def profile (m x : ℝ) := poly (m*clip x)
theorem profile_smooth (m : ℝ) : Smooth (profile m) := by
  have c := clip_smooth
  unfold Smooth profile poly; fun_prop

theorem profile_bound (p : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ m : ℝ, 1 ≤ m → ∀ k ≤ p, 0 < k → ∀ x, dn k (profile m) x ≤ B*m^4 := by
  obtain ⟨A,a,u⟩ := shape_bound 4 p
  obtain ⟨B,b,v⟩ := shape_bound 3 p
  refine ⟨3*A+8*B,by linarith,fun m hm k hk kp x => ?_⟩
  let f := fun y => 3*m^4 * shape 4 y
  let g := fun y => 8*m^3 * shape 3 y
  have sf : Smooth f := contDiff_const.mul (shape_smooth 4)
  have sg : Smooth g := contDiff_const.mul (shape_smooth 3)
  rw [show profile m = fun y => (f y - g y) + 16 by funext y; unfold f g shape profile poly; ring]
  apply (dn_add (sf.sub sg) contDiff_const _ _).trans
  rw [dn_const kp,add_zero]
  apply (dn_sub sf sg _ _).trans
  unfold f g
  have h : 0 < m := by linarith
  rw [dn_scale (shape_smooth 4),dn_scale (shape_smooth 3),abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  have r := mul_le_mul_of_nonneg_left (u k hk x) (by positivity : 0 ≤ 3*m^4)
  have s := mul_le_mul_of_nonneg_left (v k hk x) (by positivity : 0 ≤ 8*m^3)
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (show 3 ≤ 4 by decide)) (by linarith : 0 ≤ B)]

end HigherOrderBilevel.Initialized
