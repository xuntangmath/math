import ExpertCoverage.Algorithm

/-!
# Equivalence with the raw sample formulas

Verify that grouping the five possible transition records implements
the visit count and empirical transition average over the N raw samples.
-/
noncomputable section
namespace ExpertCoverage
variable {N : ℕ}

theorem grouped_sum (D : Data N) (f : Atom → ℝ) :
    ∑ z, count D z * f z = ∑ i, f (D i) := by
  simp only [count, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem visits_records (D : Data N) (s : State) (a : Bool) :
    visits D s a = ∑ i, if row (D i) = (s, a) then (1:ℝ) else 0 := by
  rw [← grouped_sum D (fun z => if row z = (s, a) then (1:ℝ) else 0)]
  simp [visits]

theorem emp_records (D : Data N) (s : State) (a : Bool) (V : State → ℝ) :
    emp D s a V =
      if visits D s a = 0 then (∑ t, V t) / 3 else
        (∑ i, if row (D i) = (s, a) then V (dest (D i)) else 0) / visits D s a := by
  rw [← grouped_sum D (fun z => if row z = (s, a) then V (dest z) else 0)]
  simp [emp]

/-- Every sampled row has exactly its true reward as sample mean. -/
theorem reward_records (x : ℝ) (D : Data N) (s : State) (a : Bool) :
    (∑ i, if row (D i) = (s, a) then reward x (row (D i)).1 (row (D i)).2 else 0) /
      visits D s a = if visits D s a = 0 then 0 else reward x s a := by
  have he : (∑ i, if row (D i) = (s, a) then reward x (row (D i)).1 (row (D i)).2 else 0) =
      visits D s a * reward x s a := by
    rw [visits_records, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : row (D i) = (s,a) <;> simp [hi]
  rw [he]
  split
  · rename_i h
    simp [h]
  · rename_i h
    field_simp

end ExpertCoverage
