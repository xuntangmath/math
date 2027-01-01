import SinkhornMarkov.Model

/-!
# Algorithm 1 on the two fair chains

The tables for the two orientations are retained separately. We allow arbitrary
positive step sizes and arbitrary positive numbers of Bellman–Sinkhorn sweeps.
Round zero is the initial policy, called π₁ in the paper.
-/

noncomputable section
open Finset Real
namespace SinkhornMarkov

abbrev Table := State → Bool → ℝ

def mean (v : Table) (t : State) : ℝ := (v t true + v t false) / 2

def weights (I : Instance) (η : ℝ) (P : Kernel) (v : Table) (s : State) : Plan :=
  fun t => P s t * exp (-η * (I.cost s + (1/2) * mean v t))

/-- The reference marginal inside the logarithm is 1/2 in both orientations. -/
def soft (I : Instance) (d : Bool) (η : ℝ) (P : Kernel) (v : Table) : Table :=
  fun s i => -log (mass (weights I η P v s) d i / (1/2)) / η

def normalize (d : Bool) (g : Plan) : Plan :=
  fun t => g t / mass g d (pin d t) * (1/2)

/-- Equation (10), using the table after the finite number of sweeps. -/
def update (I : Instance) (d : Bool) (η : ℝ) (P : Kernel) (v : Table) : Kernel :=
  fun s => normalize d (weights I η P v s)

structure Memory where
  policy : Kernel
  tables : Bool → Table

def step (I : Instance) (d : Bool) (η : ℝ) (m : ℕ) (z : Memory) : Memory :=
  let v := (soft I d η z.policy)^[m] (z.tables d)
  ⟨update I d η z.policy v, fun b => if b = d then v else z.tables b⟩

def side (n : ℕ) : Bool := decide (n % 2 = 1)

def run (I : Instance) (η : ℕ → ℝ) (m : ℕ → ℕ) (v₀ : Bool → Table) : ℕ → Memory
  | 0 => ⟨fun _ => productPlan, v₀⟩
  | n+1 => step I (side n) (η n) (m n) (run I η m v₀ n)

/-- All dependence on the current state outside its cost vanishes after one sweep. -/
def Separated (I : Instance) (v : Table) : Prop := ∃ a : Bool → ℝ, ∀ s i, v s i = I.cost s + a i

lemma mass_smul (c : ℝ) (f : Plan) (d i : Bool) :
    mass (fun t => c * f t) d i = c * mass f d i := by
  simp only [mass, mul_sum]

lemma soft_separated (I : Instance) {f : Plan} (hf : ∀ t, 0 < f t) (d : Bool)
    {η : ℝ} (hη : 0 < η) (v : Table) : Separated I (soft I d η (fun _ => f) v) := by
  let g : Plan := fun t => f t * exp (-η * ((1/2) * mean v t))
  have hg : ∀ t, 0 < g t := fun t => mul_pos (hf t) (exp_pos _)
  refine ⟨fun i => -log (mass g d i / (1/2)) / η, ?_⟩
  intro s i
  have hw : weights I η (fun _ => f) v s = fun t => exp (-η * I.cost s) * g t := by
    funext t
    dsimp [weights, g]
    rw [mul_add, exp_add]
    ring
  have hpos : 0 < mass g d i / (1/2) := div_pos (mass_pos hg _ _) (by norm_num)
  rw [soft, hw, mass_smul, mul_div_assoc, log_mul (exp_pos _).ne' hpos.ne', log_exp]
  field_simp
  ring

theorem sweeps_separated (I : Instance) {f : Plan} (hf : ∀ t, 0 < f t) (d : Bool)
    {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m) (v : Table) :
    Separated I ((soft I d η (fun _ => f))^[m] v) := by
  cases m with
  | zero => exact False.elim ((lt_irrefl _) hm)
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact soft_separated I hf d hη _

def tilt (I : Instance) (η : ℝ) (f : Plan) : Plan :=
  fun t => f t * exp (-η * ((1/2) * I.cost t))

/-- A common multiplicative factor in a policy row cancels in the update. -/
theorem update_eq (I : Instance) {v : Table} (hv : Separated I v) (f : Plan) (d : Bool) (η : ℝ) :
    update I d η (fun _ => f) v = fun _ => normalize d (tilt I η f) := by
  obtain ⟨a, ha⟩ := hv
  funext s t
  let c := exp (-η * (I.cost s + (1/2) * ((a true + a false) / 2)))
  have hc : c ≠ 0 := (exp_pos _).ne'
  have hw : weights I η (fun _ => f) v s = fun u => c * tilt I η f u := by
    funext u
    dsimp [weights, tilt, c, mean]
    rw [ha, ha, show -η * (I.cost s + 1 / 2 *
        ((I.cost u + a true + (I.cost u + a false)) / 2)) =
        -η * (I.cost s + 1 / 2 * ((a true + a false) / 2)) + -η * (1 / 2 * I.cost u)
        by ring, exp_add]
    ring
  simp only [update, hw, normalize, mass_smul, mul_div_mul_left _ _ hc]

/-- An auxiliary recursion without any value tables. Equality to the executed
policy is proved below, so this recursion is not an oracle assumption. -/
def plans (I : Instance) (η : ℕ → ℝ) : ℕ → Plan
  | 0 => productPlan
  | n+1 => normalize (side n) (tilt I (η n) (plans I η n))

lemma tilt_pos (I : Instance) {f : Plan} (hf : ∀ t, 0 < f t) (η : ℝ) :
    ∀ t, 0 < tilt I η f t := fun t => mul_pos (hf t) (exp_pos _)

lemma normalize_pos {g : Plan} (hg : ∀ t, 0 < g t) (d : Bool) :
    ∀ t, 0 < normalize d g t :=
  fun t => mul_pos (div_pos (hg t) (mass_pos hg _ _)) (by norm_num)

lemma normalize_margin {g : Plan} (hg : ∀ t, 0 < g t) (d i : Bool) :
    mass (normalize d g) d i = 1/2 := by
  have hp (j : Bool) : pin d (cell d i j) = i := by cases d <;> rfl
  have hne := (mass_pos hg d i).ne'
  unfold mass at hne
  simp only [mass, normalize, hp, div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hne, one_mul]

lemma plans_pos (I : Instance) (η : ℕ → ℝ) (n : ℕ) : ∀ t, 0 < plans I η n t := by
  induction n with
  | zero => intro t; norm_num [plans, productPlan]
  | succ n ih => exact normalize_pos (tilt_pos I ih _) _

theorem run_policy (I : Instance) {η : ℕ → ℝ} {m : ℕ → ℕ} (hη : ∀ n, 0 < η n)
    (hm : ∀ n, 0 < m n) (v₀ : Bool → Table) (n : ℕ) :
    (run I η m v₀ n).policy = fun _ => plans I η n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, step, ih, plans]
    exact update_eq I (sweeps_separated I (plans_pos I η n) _ (hη n) (hm n) _) _ _ _

end SinkhornMarkov
