import HigherOrderBilevel.LowerJet

/-! The primitive first-order plus lower HVP transcript for the initialized
example. Equality of the gradient along the whole probe line suffices. -/
noncomputable section
open scoped RealInnerProductSpace ContDiff
open Finset
namespace HigherOrderBilevel.Initialized

abbrev Ask (E : Type) := Point E × E × ℝ
abbrev Differential (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Point E →L[ℝ] ℝ
abbrev Answer (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × ℝ × Differential E × Differential E × Differential E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def probe (q : Ask E) : Point E := (0,q.2)

def observe (f g : DataFn E) (q : Ask E) : Answer E :=
  (f q.1,g q.1,fderiv ℝ f q.1,fderiv ℝ g q.1,fderiv ℝ (fderiv ℝ g) q.1 (probe q))

def replies (T m : ℕ) (L D δ : ℝ) (U : Frame E) : Ask E → Answer E :=
  observe (F T m (family m U) L D) (oracleG T m (family m U) L D δ)

inductive Tree (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℕ → Type
  | stop (x : E) : Tree E 0
  | ask {t : ℕ} (q : Ask E) (next : Answer E → Tree E t) : Tree E (t+1)

def history (O : Ask E → Answer E) : {t : ℕ} → Tree E t → List E
  | _, .stop x => [x]
  | _, .ask q next => q.1.1 :: history O (next (O q))

def Vanish (q : Ask E) (U : Frame E) (k K : ℕ) : Prop :=
  ∀ i, k ≤ i → i < K →
    ⟪U i,q.1.1⟫ = 0 ∧ ⟪U i,q.1.2.1⟫ = 0 ∧ ⟪U i,q.2.1⟫ = 0

def Causal (K : ℕ) (O : Frame E → Ask E → Answer E) : Prop :=
  ∀ k < K, ∀ q U V, (∀ i ≤ k, U i = V i) → (∀ i > k, V i = 0) →
    Vanish q U k K → O U q = O V q

theorem hessian_line {g : DataFn E} (hg : ContDiff ℝ ∞ g) (q : Ask E) :
    deriv (fun t : ℝ => fderiv ℝ g (q.1+t • probe q)) 0 =
      fderiv ℝ (fderiv ℝ g) q.1 (probe q) := by
  have d : HasDerivAt (fun t : ℝ => q.1+t • probe q) (probe q) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (probe q)).const_add q.1)
  have s : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have e := ((s.differentiable (by simp) (q.1+(0:ℝ) • probe q)).hasFDerivAt.comp_hasDerivAt 0 d)
  simpa only [Function.comp_def,zero_smul,add_zero] using e.deriv

theorem prefix_line {T m k : ℕ} {U V : Frame E} {q : Ask E}
    (eq : ∀ i ≤ k, U i = V i) (cut : ∀ i > k, V i = 0) (hz : Vanish q U k (T*m*(m+1))) (t : ℝ) :
    Prefix T m k (q.1 + t • probe q) (family m U) (family m V) := by
  refine ⟨fun a _ ha => eq _ ha,?_⟩
  intro a ha hi
  obtain ⟨x,u,v⟩ := hz _ hi (rank_lt ha)
  have e : ⟪V (rank m a),q.1.1⟫ = 0 ∧ ⟪V (rank m a),q.1.2.1⟫ = 0 ∧
      ⟪V (rank m a),q.2.1⟫ = 0 := by
    rcases hi.eq_or_lt with he|he
    · rw [← eq _ he.ge]; exact ⟨x,u,v⟩
    · simp [cut _ he]
  simp [read,family,probe,inner_add_right,inner_smul_right,x,u,v,e.1,e.2.1,e.2.2]

theorem causal {T m : ℕ} (hT : 0 < T) (hm : 2 ≤ m) (L D δ : ℝ) :
    Causal (T*m*(m+1)) (replies (E:=E) T m L D δ) := by
  intro k _ q U V eq cut hz
  have linep := prefix_line eq cut hz
  have h := linep 0
  rw [zero_smul,add_zero] at h
  have f := h.upper_same hT (by omega) L D
  have g := h.lower_same hm L D δ
  have e : (fun t : ℝ => fderiv ℝ (oracleG T m (family m U) L D δ) (q.1+t • probe q)) =
      (fun t : ℝ => fderiv ℝ (oracleG T m (family m V) L D δ) (q.1+t • probe q)) :=
    funext fun t => ((linep t).lower_same hm L D δ).df
  unfold replies observe
  rw [f.val,g.val,f.df,g.df,← hessian_line (oracleG_smooth _ _ _ _ _ _) q,e,
      hessian_line (oracleG_smooth _ _ _ _ _ _) q]

end HigherOrderBilevel.Initialized
