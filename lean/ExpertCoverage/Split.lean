import ExpertCoverage.Comparison
/-!
# A sample-split Bernstein variant with policy retention

This section keeps the initialization, independent blocks and strict
improvement test of Rashidinejad et al., Algorithm 3. It replaces (19)
with a Bernstein penalty (e.g. Li et al.), scaled to block size.
The original penalty (19) is Hoeffding-based.
-/
noncomputable section
namespace ExpertCoverage.Split
open State
variable {m T : ℕ} {x w L : ℝ}

/-- T+1 batches have a total of (T+1)m samples. Index zero is the
most recent batch, so recursion peels off the last update first. -/
abbrev Blocks (m B : ℕ) := Fin B → Data m

structure Fit where
  V : State → ℝ
  π : Policy

def initial (D : Data m) : Fit :=
  ⟨fun _ => 0, fun s => decide (visits D s false < visits D s true)⟩

def raw (P : Penalty) (x L : ℝ) (D : Data m) (V : State → ℝ) (s : State) (a : Bool) :=
  (if visits D s a = 0 then 0 else reward x s a) +
  (1/2) * emp D s a V - P.radius L (visits D s a) (variance D s a V) m

/-- The empirical reward equals the true deterministic reward on every
observed row. An unobserved row cannot improve a nonnegative estimate. -/
theorem clipped_eq (P : Penalty) (hx : 2 ≤ x) (L : ℝ) (D : Data m) {V : State → ℝ}
    (hv : ∀ s, V s ≤ 2) (s : State) (a : Bool) :
    max (raw P x L D V s a) 0 = backup P x L D V s a := by
  by_cases h : visits D s a = 0
  · have he := emp_le_two D s a hv
    have hr := (rewards_bounded hx s a).2
    rw [raw, backup, if_pos h, h, max_eq_right (by linarith [P.unseen L (variance D s a V) m]),
      max_eq_right (by linarith [P.unseen L (variance D s a V) m])]
  · rw [raw, backup, if_neg h]

/-- Clipping before the improvement test is immaterial since old values
are nonnegative. At equal values the previous action is retained. -/
def improve (P : Penalty) (x L : ℝ) (D : Data m) (old : Fit) : Fit :=
  let Q := backup P x L D old.V
  ⟨fun s => max (old.V s) (best Q s),
    fun s => if old.V s < best Q s then greedy Q s else old.π s⟩

def run (P : Penalty) (x L : ℝ) : (T : ℕ) → Blocks m (T+1) → Fit :=
  Nat.rec (motive := fun t => Blocks m (t+1) → Fit)
    (fun D => initial (D 0)) fun _ previous D =>
      improve P x L (D 0) (previous (fun i => D i.succ))

theorem bounds (P : Penalty) (hx : 2 ≤ x) (L : ℝ) (D : Blocks m (T+1)) :
    (∀ s, (run P x L T D).V s ∈ Set.Icc (0:ℝ) 2) ∧ (run P x L T D).V lose = 0 := by
  induction T with
  | zero => norm_num [run, initial]
  | succ t ih =>
    let hist : Blocks m (t+1) := fun i => D i.succ
    obtain ⟨hu, hz⟩ := ih hist
    have hV := fun s => (hu s).2
    constructor
    · intro s
      have h := backup_bounds P hx L (D 0) hV s
      exact ⟨le_max_of_le_left (hu s).1, max_le (hu s).2 (max_le (h false).2 (h true).2)⟩
    · change max ((run P x L t hist).V lose)
        (best (backup P x L (D 0) (run P x L t hist).V) lose) = 0
      rw [hz, best, backup_lose P x L (D 0) hV hz, backup_lose P x L (D 0) hV hz,
        max_self, max_self]

/-- The first update switches to the safe action, irrespective of the
frequency initialization. Every subsequent update keeps that action. -/
theorem wrong (P : Penalty) (h : Scale x w L m) (D : Blocks m (T+1))
    (hd : ∀ i, Typical x w (D i)) (ht : 0 < T) : (run P x L T D).π start = true := by
  induction T with
  | zero => omega
  | succ t ih =>
    let hist : Blocks m (t+1) := fun i => D i.succ
    let old := run P x L t hist
    let Q := backup P x L (D 0) old.V
    obtain ⟨hu, hz⟩ := bounds P h.hx L hist
    have he : Q start false ≤ 1/2 - 2 * gap x := h.expert_score P (hd 0) hz (hu win).2
    have hs : 1/2 - 2 * gap x < Q start true := h.safe_score P (hd 0) hz
    change (if old.V start < best Q start then greedy Q start else old.π start) = true
    split
    · simp [greedy, he.trans_lt hs]
    · rename_i hle
      by_cases ht' : t = 0
      · subst t
        have hv : old.V start = 0 := rfl
        have hp : 0 < best Q start :=
          (show 0 < 1 / 2 - 2 * gap x by linarith [(gap_bounds h.hx).2]).trans
            (hs.trans_le (le_max_right ..))
        exact (hle (hv.symm ▸ hp)).elim
      · exact ih hist (fun i => hd i.succ) (Nat.pos_of_ne_zero ht')

end ExpertCoverage.Split
