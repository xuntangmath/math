import SplittingStability.Minty
import SplittingStability.Coordinates

/-!
# Unconditional stability does not imply averagedness

The method is a concrete (3.16) scheme for n = 3, m = 1 and β = 1.
See `counterexample` for the full result and `implication_false` for the
negative answer about the specified matrices. All graphs are maximal under
inclusion, and all orbits start at arbitrary points of the full product space.
-/
noncomputable section
open Filter Matrix
namespace SplittingStability
universe u v

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Inclusion (A B D : Maximal H) (F : Forward H) (q : H) : Prop :=
  ∃ a b c, A.graph q a ∧ B.graph q b ∧ D.graph q c ∧ a+b+c+F.C q = 0

def problem [CompleteSpace H] (A B D : Maximal H) (F : Forward H) : Problem H :=
  ⟨A.resolvent,B.resolvent,D.resolvent,F⟩

theorem inclusion_iff [CompleteSpace H] (A B D : Maximal H) (F : Forward H) (q : H) :
    Inclusion A B D F q ↔ (problem A B D F).Solves q := by
  simp only [Inclusion,problem,Problem.Solves,Maximal.graph_iff]
end

/-- The fixed point and solution sets correspond in both directions for all
instances. Every solvable instance has convergence from every start, including
weak convergence of the stored variables and each resolvent output. -/
def UnconditionallyStable (m : Input) (v : Update) : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A B D : Maximal H) (F : Forward H),
    (∀ q, Inclusion A B D F q ↔
      ∃ z, T m v (problem A B D F) z = z ∧ (evaluate m v (problem A B D F) z).t = q) ∧
    ((∃ q, Inclusion A B D F q) → ∀ z, Converges m v (problem A B D F) z)

theorem stability : UnconditionallyStable.{u} M V := by
  intro H _ _ _ A B D F
  refine ⟨fun q => (inclusion_iff A B D F q).trans (encoding _ q), ?_⟩
  rintro ⟨q,hq⟩ z
  exact convergence _ ⟨q,(inclusion_iff A B D F q).mp hq⟩ z

/-- All Hilbert metrics are excluded, including the canonical product norm
and its pullbacks under arbitrary invertible changes of lifted coordinates. -/
def NoHilbertAverage (S : State ℝ → State ℝ) : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : State ℝ →ₗ[ℝ] E), Function.Injective L → ¬ AveragedIn L S

/-- An actual maximal monotone triple witnesses the metric obstruction on
a solvable problem, for both the nonconstant and the zero forward map. -/
theorem obstruction :
    ∃ A B D : Maximal ℝ,
      (∀ F : Forward ℝ, (∀ w ≤ 1, F.C w = 0) →
        Inclusion A B D F 0 ∧ NoHilbertAverage.{v} (T M V (problem A B D F))) := by
  refine ⟨identityOracle.asMaximal,positivePart.asMaximal,positivePart.asMaximal,?_⟩
  intro F hf
  rw [inclusion_iff]
  simp only [problem,Resolvent.roundtrip]
  exact ⟨witness_solves F hf, fun _ _ _ L hL => no_average F hf L hL⟩

/-- A single frugal minimal-lifting scheme violates both proposed conclusions. -/
theorem counterexample :
    UnconditionallyStable.{u} M V ∧ (¬ ∃ θ : ℝ, V = θ • Mᵀ) ∧
    ∃ A B D : Maximal ℝ,
      (hinge.C 2 ≠ hinge.C 0 ∧ Inclusion A B D hinge 0 ∧
        NoHilbertAverage.{v} (T M V (problem A B D hinge))) ∧
      (Inclusion A B D zeroForward 0 ∧ NoHilbertAverage.{v} (T M V (problem A B D zeroForward))) := by
  obtain ⟨A,B,D,h⟩ := obstruction.{v}
  exact ⟨stability,not_proportional,A,B,D,⟨hinge_nonconstant,h hinge hinge_zero⟩,
    h zeroForward (fun _ _ => rfl)⟩

/-- The proportionality condition is strictly weaker than averagedness.
The same algorithm, in its nonexpansive coordinates, shows this directly. -/
theorem proportional_not_sufficient :
    UnconditionallyStable.{u} M₀ V₀ ∧ V₀ = (1/14 : ℝ) • M₀ᵀ ∧
    NoHilbertAverage.{v} (T M₀ V₀ (witness hinge)) := by
  refine ⟨?_,rfl,fun _ _ _ L hL => aligned_not_averaged hinge hinge_zero L hL⟩
  intro H _ _ _ A B D F
  refine ⟨fun q => (inclusion_iff A B D F q).trans (aligned_encoding _ q), ?_⟩
  rintro ⟨q,hq⟩ z
  exact aligned_convergence _ ⟨q,(inclusion_iff A B D F q).mp hq⟩ z

theorem implication_false :
    ¬ ∀ (m : Input) (v : Update), UnconditionallyStable.{u} m v → ∃ θ : ℝ, v = θ • mᵀ :=
  fun h => not_proportional (h M V stability)

end SplittingStability
