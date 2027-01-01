import HigherOrderBilevel.Rate

/-! A fixed gap and the parameterized lower-bound statement on the explicit
family. Uniform derivative and curvature estimates are separate obligations. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset Real Filter
namespace HigherOrderBilevel.Initialized

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem coord_zero {T m : ℕ} (U : Axes E) (L : ℝ) :
    coordinates T m U L 0 = hat m 0 := by
  funext i j
  have n (a : ℕ) : nodes T U L 0 a = spike 0 a := by simp [nodes,spike]
  unfold coordinates hat
  rw [n,n]
  by_cases h : i=0 ∨ i=T
  · simp [h]
  have hi : i ≠ 0 := by omega
  simp [spike,hi]

theorem initial_value {T m : ℕ} (ht : 0 < T) (hm : 2 ≤ m) (W : Family E) (L : ℝ) :
    reduced T m (axes W 0) L 0 = √(1+1/(T:ℝ)) := by
  have h : 0 < m := by omega
  have e : energy T m (coordinates T m (axes W 0) L 0) = 1/(T:ℝ) := by
    rw [coord_zero,energy,pair_origin h (hat_linked h T 0)]
    norm_num [spike]
  have a := alpha_zero ht hm W L
  unfold alpha at a
  unfold reduced psi
  rw [e,show endpoints (coordinates T m (axes W 0) L 0) =
    nodes T (axes W 0) L 0 from funext (coordinates_start _ _ _ _ _)]
  linarith

theorem poly_nonnegative (t : ℝ) : 0 ≤ poly t := by
  have h : 0 ≤ (t-2)^2 * (2*t^2+(t+2)^2) := by positivity
  unfold poly; linarith

theorem reduced_lower (T m : ℕ) (U : Axes E) (L : ℝ) (x : E) : -15 ≤ reduced T m U L x := by
  let X := coordinates T m U L x
  have e : 1 ≤ √(1+energy T m X) := one_le_sqrt.mpr (by linarith [energy_nonneg T m X])
  have a : 0 ≤ meanP T m (endpoints X) :=
    div_nonneg (sum_nonneg (fun _ _ => poly_nonnegative _)) (by positivity)
  have b : 0 ≤ clip (meanP T m (endpoints X)/1000) := by
    have z := clip_mono (div_nonneg a (by norm_num : (0:ℝ) ≤ 1000))
    rwa [clip_eq (x:=0) (by norm_num)] at z
  change -15 ≤ psi T m X
  unfold psi cap
  linarith

theorem Ortho.gap {T m : ℕ} {W : Family E} {D : ℝ} (h : Ortho T m W) (ht : 0 < T)
    (hm : 2 ≤ m) (hd : 3016 ≤ D) (L : ℝ) (x : E) :
    hyper T m W L D 0 - hyper T m W L D x ≤ 17 := by
  rw [h.reduction (by omega) hd,initial_value ht hm]
  have tp : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have a : √(1+1/(T:ℝ)) ≤ 2 := by
    rw [sqrt_le_iff]
    constructor
    · norm_num
    · linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) tp]
  linarith [reduced_lower T m (axes W 0) (L*m^2) x]

def dimension (n m : ℕ) := 4*(lengthT n m*m*(m+1))+2

/-- For every fixed log power, the budget is eventually insufficient on
this concrete family if the condition budget is C m². The constant C is
free here. No hypothesis on a method or on oracle revelation is used. -/
theorem initialized_family {C D δ : ℝ} (hc : 0 < C) (hD : 3016 ≤ D) (hδ : 0 < δ)
    (B : ℝ) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      let T := lengthT n m
      let L := ((n*m:ℕ):ℝ)
      B * (log n)^r * proposed (C*m^2) (target n m) < cost T m ∧
      ∀ A : Tree (Space (dimension n m)) (cost T m),
      ∃ W : Family (Space (dimension n m)), Ortho T m W ∧ Y T m W L 0 = 0 ∧
        (∀ x u s, G T m W L D δ (x,Y T m W L x) ≤ G T m W L D δ (x,u,s)) ∧
        (∀ x, hyper T m W L D 0 - hyper T m W L D x ≤ 17) ∧
        ∀ x ∈ history (observe (F T m W L D) (G T m W L D δ)) A,
          target n m < ‖gradient (hyper T m W L D) x‖ := by
  filter_upwards [dominates_logs hc B r,eventually_ge_atTop 2] with n a hn
  intro m hm T L
  refine ⟨a m hm,?_⟩
  intro A
  have np : 0 < n := by omega
  have mp : 0 < m := by omega
  have tp : 0 < T := by unfold T lengthT; positivity
  have lp : 0 < L := by unfold L; positivity
  obtain ⟨W,w,y,g,b⟩ := initialized_obstruction tp hm le_rfl lp hD hδ A
  refine ⟨W,w,y,g,w.gap tp hm hD L,?_⟩
  rw [← target_eq np mp]
  exact b

end HigherOrderBilevel.Initialized
