import SinkhornMarkov.SlowEntry
import SinkhornMarkov.Rounding

/-!
# Occupancy averaging and the two output conventions

We solve the discounted flow equation for each executed policy and then
condition the average edge occupancy on the current state. These weights
generally differ from those in a uniform average of transition matrices.
-/

noncomputable section
open Finset
namespace SinkhornMarkov

def point (a s : State) : ℝ := if s = a then 1 else 0

lemma point_total (a : State) : ∑ s, point a s = 1 := by simp [point]

/-- The normalized state occupancy from initial pair a, equation (6). -/
def Flow (P : Kernel) (a : State) (ν : Plan) : Prop :=
  ∀ t, ν t = (1/2) * point a t + (1/2) * ∑ s, ν s * P s t

def visits (P : Kernel) (a : State) : Plan := Classical.epsilon (Flow P a)

def flatVisits (f : Plan) (a : State) : Plan :=
  fun t => (1/2) * point a t + (1/2) * f t

theorem flat_flow_iff {f : Plan} (hf : Prob f) (a : State) (ν : Plan) :
    Flow (fun _ => f) a ν ↔ ν = flatVisits f a := by
  constructor
  · intro h
    have htotal := sum_congr (s₁ := univ) rfl (fun t _ => h t)
    simp only [← sum_mul, sum_add_distrib, ← mul_sum, point_total, hf.total] at htotal
    have hν : ∑ s, ν s = 1 := by linarith
    funext t
    simpa only [← sum_mul, hν, one_mul, flatVisits] using h t
  · rintro rfl
    have hν : ∑ s, flatVisits f a s = 1 := by
      simp only [flatVisits, sum_add_distrib, ← mul_sum, point_total, hf.total]
      norm_num
    intro t
    rw [← sum_mul, hν, one_mul]
    rfl

theorem visits_eq {f : Plan} (hf : Prob f) (a : State) :
    visits (fun _ => f) a = flatVisits f a := by
  apply (flat_flow_iff hf a _).mp
  exact Classical.epsilon_spec ⟨_, (flat_flow_iff hf a _).mpr rfl⟩

/-- Conditional distribution, with the independent fallback of Appendix E.2. -/
def condition (g : Plan) : Plan :=
  if (∑ t, g t) = 0 then productPlan else fun t => g t / ∑ u, g u

def average (P : ℕ → Kernel) (a : State) (K : ℕ) : Kernel :=
  fun s t => ∑ k ∈ range K, (visits (P k) a s / (K : ℝ)) * P k s t

inductive Output
  | averaged
  | last

/-- K policies means K−1 updates, as in Algorithm 1. -/
def raw (o : Output) (P : ℕ → Kernel) (a : State) (K : ℕ) : Kernel :=
  match o with
  | .averaged => fun s => condition (average P a K s)
  | .last => P (K-1)

def policies (I : Instance) (η : ℕ → ℝ) (m : ℕ → ℕ) (v₀ : Bool → Table) (k : ℕ) : Kernel :=
  (run I η m v₀ k).policy

def outputPolicy (I : Instance) (o : Output) (η : ℕ → ℝ) (m : ℕ → ℕ)
    (v₀ : Bool → Table) (a : State) (K : ℕ) : Kernel :=
  fun s => rounded (raw o (policies I η m v₀) a K s)

/-- Conditioning a positive weighted sum preserves a uniform cell lower bound. -/
lemma condition_mixture {K : ℕ} (hK : 0 < K) {w : ℕ → ℝ} (hw : ∀ k, 0 < w k)
    {f : ℕ → Plan} (hf : ∀ k, Prob (f k)) {b : ℝ} (hb : ∀ k < K, b ≤ f k bridge) :
    let g : Plan := fun t => ∑ k ∈ range K, w k * f k t
    Prob (condition g) ∧ b ≤ condition g bridge := by
  intro g
  have hsum : ∑ t, g t = ∑ k ∈ range K, w k := by
    unfold g
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [← mul_sum, (hf k).total, mul_one]
  have hpos : 0 < ∑ t, g t := by
    rw [hsum]
    exact sum_pos (fun k _ => hw k) (nonempty_range_iff.mpr hK.ne')
  rw [condition, if_neg hpos.ne']
  refine ⟨⟨fun t => div_nonneg ?_ hpos.le, ?_⟩, ?_⟩
  · exact sum_nonneg fun k _ => mul_nonneg (hw k).le ((hf k).nonneg t)
  · simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hpos.ne']
  · apply (le_div_iff₀ hpos).mpr
    rw [hsum, mul_sum]
    exact sum_le_sum fun k hk => by
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (hb k (mem_range.mp hk)) (hw k).le

theorem raw_bound (I : Instance) (o : Output) {η : ℕ → ℝ} {m : ℕ → ℕ}
    (hη : ∀ n, 0 < η n) (hm : ∀ n, 0 < m n) (v₀ : Bool → Table)
    (a s : State) {K : ℕ} (hK : 0 < K) {b : ℝ}
    (hb : ∀ k < K, b ≤ plans I η k bridge) :
    let f := raw o (policies I η m v₀) a K s
    Prob f ∧ b ≤ f bridge := by
  have hp : policies I η m v₀ = fun k _ => plans I η k :=
    funext (run_policy I hη hm v₀)
  rw [hp]
  cases o with
  | last => exact ⟨plans_prob I η _, hb _ (Nat.sub_lt hK (by decide))⟩
  | averaged =>
    have hw (k : ℕ) : 0 < visits (fun _ => plans I η k) a s / (K : ℝ) := by
      rw [visits_eq (plans_prob I η k), flatVisits]
      have ha : 0 ≤ point a s := by unfold point; split <;> norm_num
      have ht := plans_pos I η k s
      positivity
    exact condition_mixture hK hw (plans_prob I η) hb

/-- For both readouts the returned kernel has the required two marginals
and has a uniform lower bound on the costly transition. -/
theorem output_bound (I : Instance) (o : Output) {η : ℕ → ℝ} {m : ℕ → ℕ}
    (hη : ∀ n, 0 < η n) (hm : ∀ n, 0 < m n) (v₀ : Bool → Table)
    (a : State) {K : ℕ} (hK : 0 < K) {b : ℝ}
    (hb : ∀ k < K, b ≤ plans I η k bridge) :
    let P := outputPolicy I o η m v₀ a K
    Valid P ∧ ∀ s, b / 3 ≤ P s costly := by
  intro P
  have hval : Valid P := fun s => rounded_feasible (raw_bound I o hη hm v₀ a s hK hb).1
  refine ⟨hval, fun s => ?_⟩
  obtain ⟨hp, hlow⟩ := raw_bound I o hη hm v₀ a s hK hb
  rw [(hval s).offdiag]
  exact (div_le_div_of_nonneg_right hlow (by norm_num : (0:ℝ) ≤ 3)).trans
    (rounded_retain hp bridge)

end SinkhornMarkov
