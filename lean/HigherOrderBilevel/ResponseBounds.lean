import HigherOrderBilevel.Average

/-! Bounds on the clipped mean. We use a coarse n^k bound at high orders
and a constant bound through the second order. -/
noncomputable section
open scoped ContDiff Topology RealInnerProductSpace
open Filter Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n m T p : ℕ} {W : Family E} {B C : ℝ}

theorem alpha_smooth (T m : ℕ) (W : Family E) (L : ℝ) : Smooth (alpha T m W L) :=
  ((squash_smooth 1000).comp (avg_smooth T m W L)).sub contDiff_const

def JetBound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ) (A s : ℝ) (f : X → ℝ) := ∀ k ≤ p, ∀ x, dn k f x ≤ A*s^k

def responseBound (p : ℕ) (B C : ℝ) := 3016 + (p.factorial:ℝ)*C*(3001+B)^p

theorem Ortho.alpha_bound (w : Ortho (lengthT n m) m W) (hm : 0 < m) (hn : 0 < n)
    (hp : 2 ≤ p) (h : ProfileBudget p B) (hc : 1 ≤ C) (c : BoundedJets cap p C)
    {a : ℕ} (ha : a ≤ p) {s : ℝ} (hs : 1 ≤ s) (hsn : a ≤ 2 ∨ n ≤ s) :
    JetBound a (responseBound p B C) s (alpha (lengthT n m) m W ((n*m:ℕ):ℝ)) := by
  let H := avg (lengthT n m) m W ((n*m:ℕ):ℝ)
  have hh : Smooth H := avg_smooth _ _ _ _
  have ht : Smooth cap := squash_smooth 1000
  have hb := h.1
  have hb' : 0 < B := by linarith
  have hc' : 0 < C := by linarith
  have hs' : 0 < s := by linarith
  have b2 (x : E) : dn 2 H x ≤ B := by
    simpa [H] using w.avg_bound hm hn h le_rfl hp x
  intro k hk x
  have lb : 3016 ≤ responseBound p B C := le_add_of_nonneg_right (by positivity)
  have bp : 0 < responseBound p B C := by linarith
  change dn k (fun y => (cap ∘ H) y - 16) x ≤ _
  rcases eq_or_ne k 0 with rfl|kp
  · rw [dn,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
    exact (cap_bound _).trans lb
  apply (dn_sub (ht.comp hh) contDiff_const _ _).trans
  rw [dn_const (Nat.pos_of_ne_zero kp),add_zero]
  rcases le_or_gt (H x) 3000 with hx|hx
  · have hj (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
        dn i H x ≤ ((3001+B)*s)^i := by
      rcases eq_or_lt_of_le hi with rfl|hip
      · have u := first_small hh (avg_nonneg _ _ _ _) hb'.le b2 x
        rw [pow_one]
        nlinarith
      apply (w.avg_bound hm hn h hip (by omega) x).trans
      rw [mul_pow]
      have d : B ≤ (3001+B)^i := by
        exact le_trans (by linarith : B ≤ 3001+B) (le_self_pow₀ (by linarith) (by omega))
      apply mul_le_mul d _ (by positivity) (by positivity)
      rcases hsn with l|l
      · rw [show i-2 = 0 by omega,pow_zero]
        exact one_le_pow₀ hs
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) l _).trans (pow_le_pow_right₀ hs (by omega))
    apply (norm_iteratedFDeriv_comp_le ht hh (finite_order k) x
      (fun i hi => c i (by omega) _) hj).trans
    rw [mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have f : (k.factorial:ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_le (by omega : k ≤ p)
    unfold responseBound
    apply le_add_of_nonneg_of_le (by norm_num)
    gcongr
    · linarith
    · omega
  · have e := clip_near (t:=H x/1000) (lt_abs.mpr (.inl (by linarith)))
    have z := e.comp_tendsto (show Tendsto (fun y => H y/1000) (𝓝 x) (𝓝 (H x/1000)) from
      (hh.continuous.div_const _).continuousAt)
    have b : (cap ∘ H) =ᶠ[𝓝 x] (fun _ => cap (H x)) := by
      filter_upwards [z] with y hy
      exact congrArg (fun r => (1000:ℝ)*r) hy
    rw [dn_flat (Nat.pos_of_ne_zero kp) b]
    positivity

theorem response_constants (p : ℕ) (hp : 2 ≤ p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {n m : ℕ} {W : Family E}, Ortho (lengthT n m) m W → 0 < m → 0 < n →
      JetBound 2 A 1 (alpha (lengthT n m) m W ((n*m:ℕ):ℝ)) ∧
      JetBound p A n (alpha (lengthT n m) m W ((n*m:ℕ):ℝ)) := by
  obtain ⟨B,b⟩ := show ∃ B, ProfileBudget p B from profile_bound p
  obtain ⟨C,hc,c⟩ := squash_bound (by norm_num : (0:ℝ)<1000) p
  have hb := b.1
  refine ⟨responseBound p B C,?_,?_⟩
  · unfold responseBound
    apply le_add_of_le_of_nonneg (by norm_num)
    have := show 0 ≤ C by linarith
    have := show 0 ≤ B by linarith
    positivity
  intro E _ _ n m W w hm hn
  exact ⟨w.alpha_bound hm hn hp b hc c hp le_rfl (.inl le_rfl),
    w.alpha_bound hm hn hp b hc c le_rfl (by exact_mod_cast hn) (.inr le_rfl)⟩

end HigherOrderBilevel.Initialized
