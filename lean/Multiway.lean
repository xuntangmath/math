import Multiway.Discards
import Multiway.Support

/-!
# An acyclic multiway instance with linear regret for every static priority

All items can queue. Their i.i.d. weights are 2,3,3,16,16 out of 40.
The three positive-reward matches are ABC (3), BD (1), CE (1).
See `counterexample` below. The numerical lower bound is uniform in
the ranking, its menu, tie-breaking, and the horizon.
-/

namespace Multiway

/-- The benchmark in the definition of regret is both the integral
hindsight optimum and the objective of an optimal fractional LP plan. -/
theorem benchmark (q : Stock) :
    IsGreatest {z : ℕ | ∃ x : Job → ℕ, (∀ i, load x i ≤ q i) ∧ value x = z} (opt q) ∧
    IsGreatest {z : ℝ | ∃ p, Feasible (realStock q) p ∧ value p.x = z} (opt q : ℝ) := by
  constructor
  · refine ⟨⟨best q, best_fits q, rfl⟩, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact opt_integer q x hx
  · refine ⟨⟨hindsightPlan q, hindsight_feasible q, (opt_eq_value q).symm⟩, ?_⟩
    rintro z ⟨p, hp, rfl⟩
    exact opt_fractional q p hp

/-- For this explicit instance, all LP and acyclicity hypotheses hold.
The priority conclusion fails with or without ranking discards. -/
theorem counterexample :
    (∀ i, 0 < prob i) ∧ (∑ i, prob i) = 1 ∧
    GoodLP prob ∧ (∀ j, 0 < (solution prob).x j) ∧
    support.IsTree ∧ jobSupport.IsAcyclic ∧
    (∀ (P : Policy) (S : Finset Job), Greedy P S →
      ∀ t : ℕ, (t : ℝ) / 80 - 4 ≤ regret P t) ∧
    (¬ ∃ (P : Policy) (S : Finset Job) (rank : Item → Job → ℕ),
        Priority P S rank ∧ BoundedRegret P) ∧
    (¬ ∃ (P : Policy) (rank : Item → ℕ),
        BasisPriority P rank ∧ BoundedRegret P) :=
  ⟨prob_pos, prob_sum, goodLP, basic_jobs, support_tree, jobSupport_acyclic,
   fun _ _ h => linear_regret h, no_priority, no_basis_priority⟩

/-- Even changing the static order separately for every horizon fails. -/
theorem uniform_failure (K : ℝ) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ (P : Policy) (S : Finset Job), Greedy P S → K < regret P t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (80 * (K + 4))
  refine ⟨N, ?_⟩
  intro t ht P S h
  have hNt : (N : ℝ) ≤ t := by exact_mod_cast ht
  linarith [linear_regret h t]

/-- The same bound holds for any finite mixture of greedy rules, with
the seed independent of the arrival process. -/
theorem randomized_lower {σ : Type} [Fintype σ] (p : σ → ℝ)
    (hp : ∀ s, 0 ≤ p s) (htotal : ∑ s, p s = 1)
    (P : σ → Policy) (S : σ → Finset Job) (h : ∀ s, Greedy (P s) (S s)) (t : ℕ) :
    (t : ℝ) / 80 - 4 ≤ ∑ s, p s * regret (P s) t := by
  calc
    _ = ∑ s, p s * ((t : ℝ) / 80 - 4) := by rw [← Finset.sum_mul, htotal, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (linear_regret (h s) t) (hp s)

end Multiway
