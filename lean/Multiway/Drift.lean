import Multiway.Policy

/-! Upper bound for the online reward. We charge five units per
waiting B or C and four units per unit of reward. The excess change
is +2 for a triple, -1 for a pair, and zero for no match. -/

noncomputable section
namespace Multiway
open Item Job

/-- The only two forced decisions needed in the drift proof. -/
def Forced (P : Policy) : Prop :=
  ∀ w, (0 < (P.run w).stock b → P.move w d ≠ none) ∧
       (0 < (P.run w).stock c → P.move w e ≠ none)

theorem forced_of_greedy {P : Policy} {S : Finset Job} (h : Greedy P S)
    (hl : bd ∈ S) (hr : ce ∈ S) : Forced P := by
  intro w
  constructor
  · intro hw
    apply h.work w d bd hl
    refine ⟨by decide, ?_⟩
    intro k
    cases k <;> simp [column, single, load, arrive]
    omega
  · intro hw
    apply h.work w e ce hr
    refine ⟨by decide, ?_⟩
    intro k
    cases k <;> simp [column, single, load, arrive]
    omega

def charge (P : Policy) (w : History) : ℝ :=
  4 * earned P w + 5 * ((P.run w).stock b + ((P.run w).stock c : ℝ))

def credit (i : Item) : ℝ :=
  5 * (↑(if b = i then 1 else 0 : ℕ) + (↑(if c = i then 1 else 0 : ℕ) : ℝ))

def excess (o : Option Job) : ℝ :=
  4 * (↑(value (increment o)) : ℝ) -
  5 * (↑(load (increment o) b) + (↑(load (increment o) c) : ℝ))

theorem charge_step (P : Policy) (w : History) (i : Item) :
    charge P (i :: w) ≤ charge P w + credit i + excess (P.move w i) := by
  have hb := (Nat.cast_le (α := ℝ)).mpr (stock_step P w i b)
  have hc := (Nat.cast_le (α := ℝ)).mpr (stock_step P w i c)
  simp only [arrive, Nat.cast_add] at hb hc
  unfold charge earned credit excess
  simp only [value, done_step, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private theorem excess_le (o : Option Job) : excess o ≤ 2 := by
  rcases o with _ | (_|_|_) <;>
    simp [excess, increment, load, value, single] <;> norm_num

private theorem no_triple {o : Option Job} (h : o ≠ some abc) : excess o ≤ 0 := by
  rcases o with _ | (_|_|_) <;>
    simp [excess, increment, load, value, single] at * <;> norm_num

private theorem pair_cost {o : Option Job} (h : o ≠ some abc) (hn : o ≠ none) :
    excess o = -1 := by
  rcases o with _ | (_|_|_) <;>
    simp [excess, increment, load, value, single] at * <;> norm_num

private theorem needs_stock (P : Policy) (w : History) (i : Item)
    (h : P.move w i = some abc) :
    0 < (P.run w).stock b ∨ 0 < (P.run w).stock c := by
  have hb := (P.fits w i h).2 b
  have hc := (P.fits w i h).2 c
  cases i <;> simp [column, single, load, arrive] at hb hc <;> omega

/-- If either queue is occupied, an arrival of weight 16 forces a
pair. Together all possible triple-triggering arrivals have weight 8.
If both queues are empty, no single arrival can complete a triple. -/
theorem excess_drift {P : Policy} (hf : Forced P) (w : History) :
    one (fun i => excess (P.move w i)) ≤ 0 := by
  have hd : P.move w d ≠ some abc := fun h => (P.fits w d h).1 rfl
  have he : P.move w e ≠ some abc := fun h => (P.fits w e h).1 rfl
  rw [one_eq]
  by_cases hw : 0 < (P.run w).stock b ∨ 0 < (P.run w).stock c
  · have ha := excess_le (P.move w a)
    have hb := excess_le (P.move w b)
    have hc := excess_le (P.move w c)
    rcases hw with hl | hr
    · linarith only [ha, hb, hc, pair_cost hd ((hf w).1 hl), no_triple he]
    · linarith only [ha, hb, hc, no_triple hd, pair_cost he ((hf w).2 hr)]
  · have h (i : Item) : excess (P.move w i) ≤ 0 :=
      no_triple fun h => hw (needs_stock P w i h)
    linarith only [h a, h b, h c, h d, h e]

theorem charge_drift {P : Policy} (hf : Forced P) (w : History) :
    one (fun i => charge P (i :: w)) ≤ charge P w + 3/4 := by
  have h := excess_drift hf w
  have ha := charge_step P w a
  have hb := charge_step P w b
  have hc := charge_step P w c
  have hd := charge_step P w d
  have he := charge_step P w e
  simp [credit] at ha hb hc hd he
  rw [one_eq] at h ⊢
  linarith

theorem forced_upper {P : Policy} (hf : Forced P) (t : ℕ) :
    mean t (earned P) ≤ 3 * t / 16 := by
  have less (w : History) : 4 * earned P w ≤ charge P w := by
    unfold charge
    exact le_add_of_nonneg_right (by positivity)
  have lower := mean_mono t less
  rw [mean_scale] at lower
  have upper := drift (charge P) (3/4) (charge_drift hf) t
  have hz : charge P [] = 0 := by simp [charge, earned, Policy.run, value]
  linarith

end Multiway
