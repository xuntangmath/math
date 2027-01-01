import HigherOrderBilevel.Locality

/-! Unbounded uniform complexity in the absence of an initial lower radius. -/
noncomputable section
open scoped RealInnerProductSpace
open Real
namespace HigherOrderBilevel
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lower objective of the restricted quadratic type (J = 0), with
constant joint Hessian. -/
def QuadraticLower (g : Objective E) : Prop :=
  ∃ (L : E →L[ℝ] E) (a : E), g = quad L a

def ratio (κ : ℝ) := 1 - 2 / √κ

theorem ratio_props {κ : ℝ} (hk : 4 < κ) :
    0 < ratio κ ∧ ratio κ < 1 ∧ (1-ratio κ)^2 = 4*(1/κ) := by
  have hp : 0 < κ := by linarith
  have hs : 0 < √κ := sqrt_pos.mpr hp
  have ht : 2 < √κ := by nlinarith [sq_sqrt hp.le]
  unfold ratio
  refine ⟨sub_pos.mpr ((div_lt_one hs).mpr ht),sub_lt_self _ (by positivity),?_⟩
  rw [sub_sub_cancel,div_pow,sq_sqrt hp.le]
  ring

theorem membership {N : ℕ} {κ b : ℝ} {U : Frame E}
    (hk : 4 < κ) (h : Valid (N+1) U) (hb : b*(ratio κ)^N = π) (p : ℕ) :
    InClass p κ (upper (U N)) (lower N U (ratio κ) b) (fun _ => response N U (ratio κ) b) := by
  obtain ⟨hr,hl,hh⟩ := ratio_props hk
  have hu := h.unit (Nat.lt_succ_self N)
  have he := (h.coord (ratio κ) b le_rfl).trans hb
  have bound (w : E) : 4*(1/κ)*‖w‖^2 ≤ ‖factor N U (ratio κ) w‖^2 := by
    rw [← hh,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hl.le) (norm_nonneg w))
      (h.factor_bounds hr.le hl.le w).1 2
  have hp : 0 < κ := by linarith
  exact ⟨by linarith,upper_smooth _,quad_smooth _ _,
    fun q _ => upper_bound hu q,
    fun _ hq _ => quad_bound _ (fun y => (h.factor_bounds hr.le hl.le y).2) hq,
    quad_strong _ bound,quad_optimal (h.inverse _ _) (by positivity) bound,
    (upper_smooth _).comp (contDiff_id.prodMk contDiff_const),hyper_gap he⟩

/-- In dimension 4N+2 the method fails on every query and its output.
The dependence on the initial radius is explicit in both directions.
The same hard instance satisfies the bounds simultaneously for every p. -/
theorem adversarial_instance {κ : ℝ} (hk : 4 < κ) {N d : ℕ} (hd : 4*N+2 ≤ d)
    (A : Method (Space d) N) :
    ∃ (f g : Objective (Space d)) (Y : Space d → Space d),
      (∀ p, InClass p κ f g Y) ∧ QuadraticLower g ∧
      (¬ ConvexOn ℝ Set.univ (Hyper f Y)) ∧
      π/(ratio κ)^N ≤ ‖Y 0‖ ∧ ‖Y 0‖ ≤ (π/(ratio κ)^N)/(1-ratio κ) ∧
      ∀ x ∈ trace (oracle f g) A, ‖gradient (Hyper f Y) x‖ = 1/2 := by
  let b := π/(ratio κ)^N
  obtain ⟨hr,hl,_⟩ := ratio_props hk
  have hb : b*(ratio κ)^N = π := div_mul_cancel₀ _ (by positivity)
  have hdim : 4*N+2 ≤ Module.finrank ℝ (Space d) := by simpa [Space] using hd
  obtain ⟨U,h,out⟩ := resist (chain_local N (ratio κ) b) hdim A
  have hu := h.unit (Nat.lt_succ_self N)
  have he := (h.coord (ratio κ) b le_rfl).trans hb
  have hh := h.radius hr hl (b:=b) (by unfold b; positivity)
  exact ⟨upper (U N),lower N U (ratio κ) b,fun _ => response N U (ratio κ) b,
    membership hk h hb,⟨_,_,rfl⟩,hyper_nonconvex hu he,hh.1,hh.2,
    fun x hx => hyper_gradient hu he (out x hx)⟩

/-- Success at *some* queried upper variable or the final returned point.
This is more permissive than requiring the method to identify a good point. -/
def UniformBudget (p : ℕ) (κ ε : ℝ) (N : ℕ) : Prop :=
  ∀ d : ℕ, ∃ A : Method (Space d) N,
    ∀ (f g : Objective (Space d)) (Y : Space d → Space d),
      InClass p κ f g Y → QuadraticLower g → (¬ ConvexOn ℝ Set.univ (Hyper f Y)) →
      ∃ x ∈ trace (oracle f g) A, ‖gradient (Hyper f Y) x‖ ≤ ε

theorem no_uniform_budget (p : ℕ) {κ ε : ℝ} (hk : 4 < κ) (he : ε < 1/2) (N : ℕ) :
    ¬ UniformBudget p κ ε N := by
  intro h
  obtain ⟨A,ha⟩ := h (4*N+2)
  obtain ⟨f,g,Y,c,q,nc,_,_,bad⟩ := adversarial_instance hk le_rfl A
  obtain ⟨x,hx,hg⟩ := ha f g Y (c p) q nc
  rw [bad x hx] at hg
  exact he.not_ge hg

/-- This includes every finite multiplier depending on the displayed
parameters, in particular any polylogarithm of κ and 1/ε. -/
theorem no_proposed_rate (p : ℕ) {κ ε : ℝ} (hk : 4 < κ) (he : ε < 1/2) (C : ℝ) :
    ¬ UniformBudget p κ ε ⌈C * κ ^ (13 / 6 : ℝ) * ε ^ (-(5 / 3 : ℝ))⌉₊ :=
  no_uniform_budget p hk he _

end HigherOrderBilevel
