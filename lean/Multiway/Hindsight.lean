import Multiway.Planning

/-! Hindsight can first perform the maximum possible number of triples
and then use the two pairs. This is optimal even against fractional plans. -/

namespace Multiway
open Item Job

def triples (q : Stock) := min (q a) (min (q b) (q c))

def best (q : Stock) : Job → ℕ
  | abc => triples q
  | bd => min (q b - triples q) (q d)
  | ce => min (q c - triples q) (q e)

def opt (q : Stock) := value (best q)

theorem best_fits (q : Stock) : ∀ i, load (best q) i ≤ q i := by
  intro i
  cases i <;> simp only [load, best, triples] <;> omega

theorem opt_integer (q : Stock) (x : Job → ℕ) (hx : ∀ i, load x i ≤ q i) :
    value x ≤ opt q := by
  have ha := hx a
  have hb := hx b
  have hc := hx c
  have hd := hx d
  have he := hx e
  simp only [load] at ha hb hc hd he
  simp only [opt, value, best, triples]
  omega

noncomputable section

def realStock (q : Stock) (i : Item) : ℝ := q i

def hindsightPlan (q : Stock) : Plan ℝ where
  x j := best q j
  slack i := (q i : ℝ) - load (best q) i

theorem hindsight_feasible (q : Stock) : Feasible (realStock q) (hindsightPlan q) := by
  refine ⟨fun j => Nat.cast_nonneg _, fun i => sub_nonneg.mpr ?_, ?_⟩
  · exact Nat.cast_le.mpr (best_fits q i)
  · funext i
    cases i <;> simp [Plan.balance, hindsightPlan, load, realStock]

theorem opt_eq_value (q : Stock) : (opt q : ℝ) = value (hindsightPlan q).x := by
  simp [opt, value, hindsightPlan]

theorem opt_fractional (q : Stock) (p : Plan ℝ) (hp : Feasible (realStock q) p) :
    value p.x ≤ (opt q : ℝ) := by
  have bound (i : Item) : load p.x i ≤ (q i : ℝ) := by
    have heq : load p.x i + p.slack i = (q i : ℝ) := congrFun hp.2.2 i
    linarith [hp.2.1 i]
  have ha := bound a
  have hb := bound b
  have hc := bound c
  have hd := bound d
  have he := bound e
  simp only [load] at ha hb hc hd he
  have h : p.x abc ≤ (triples q : ℝ) := by
    simp only [triples, Nat.cast_min, le_min_iff]
    exact ⟨ha, by linarith [hp.1 bd], by linarith [hp.1 ce]⟩
  have lb : triples q ≤ q b := by unfold triples; omega
  have lc : triples q ≤ q c := by unfold triples; omega
  have bl : p.x abc + p.x bd ≤ (triples q : ℝ) + best q bd := by
    rw [best, Nat.cast_min, Nat.cast_sub lb, min_def]
    split <;> linarith
  have cr : p.x abc + p.x ce ≤ (triples q : ℝ) + best q ce := by
    rw [best, Nat.cast_min, Nat.cast_sub lc, min_def]
    split <;> linarith
  rw [opt_eq_value]
  simp only [value, hindsightPlan]
  change _ ≤ 3 * (triples q : ℝ) + (best q bd : ℝ) + (best q ce : ℝ)
  linarith

/-- Positive count imbalance between two resources. -/
def deficit (i j : Item) (w : History) : ℝ := ↑(counts w i - counts w j : ℕ)

theorem pathwise_lower (w : History) :
    (counts w a : ℝ) + counts w b + counts w c -
      deficit a b w - deficit a c w - deficit b d w - deficit c e w ≤ opt (counts w) := by
  have h (q : Stock) : q a + q b + q c ≤ opt q +
      (q a - q b) + (q a - q c) + (q b - q d) + (q c - q e) := by
    simp only [opt, value, best, triples]
    omega
  have hr := Nat.cast_le (α := ℝ) |>.mpr (h (counts w))
  simp only [Nat.cast_add] at hr
  unfold deficit
  linarith

end
end Multiway
