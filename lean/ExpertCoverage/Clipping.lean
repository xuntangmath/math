import ExpertCoverage.Split
import ExpertCoverage.Records

/-!
# Equivalence of strict improvement tests

The split algorithm is written with a clipped table. This file verifies
that using the raw empirical scores gives exactly the same value and
retained action at every state, including ties and unseen rows.
-/
noncomputable section
namespace ExpertCoverage.Split

private theorem ignore_clipping (u a b : ℝ) (hu : 0 ≤ u) (prev : Bool) :
    max u (max (max a 0) (max b 0)) = max u (max a b) ∧
    (if u < max (max a 0) (max b 0) then decide (max a 0 < max b 0) else prev) =
    (if u < max a b then decide (a < b) else prev) := by
  have he : max (max a 0) (max b 0) = max (max a b) 0 := by
    rw [max_assoc, max_eq_right (le_max_right b 0), max_assoc]
  rw [he]
  constructor
  · rw [← max_assoc, max_eq_left (le_max_of_le_left hu)]
  · by_cases h : u < max a b
    · rw [if_pos (h.trans_le (le_max_left ..)), if_pos h]
      by_cases h' : a < b
      · rw [max_eq_right h'.le] at h
        have hb := hu.trans_lt h
        rw [max_eq_left hb.le, decide_eq_true h', decide_eq_true (max_lt h' hb)]
      · have hh := max_le_max_left (0:ℝ) (le_of_not_gt h')
        rw [max_comm 0, max_comm 0] at hh
        rw [decide_eq_false h', decide_eq_false (not_lt_of_ge hh)]
    · rw [if_neg h, if_neg (not_lt_of_ge (max_le (le_of_not_gt h) hu))]

theorem improve_raw {m : ℕ} {x : ℝ} (P : Penalty) (hx : 2 ≤ x) (L : ℝ) (D : Data m)
    (old : Fit) (hv : ∀ s, old.V s ∈ Set.Icc (0:ℝ) 2) (s : State) :
    let Q := raw P x L D old.V
    (improve P x L D old).V s = max (old.V s) (best Q s) ∧
    (improve P x L D old).π s = if old.V s < best Q s then greedy Q s else old.π s := by
  have he := clipped_eq P hx L D (fun t => (hv t).2) s
  simp only [improve, best, greedy, ← he]
  exact ignore_clipping _ _ _ (hv s).1 _

end ExpertCoverage.Split
