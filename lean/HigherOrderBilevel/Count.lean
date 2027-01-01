import HigherOrderBilevel.InitializedOracle

/-! Count all actual observations, then complete every direction of the
last block and every padded block in the same fixed instance. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace HigherOrderBilevel.Initialized

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

theorem complete {k K : ℕ} {W : Frame E} (hw : Valid k W) (hk : k ≤ K)
    (S : Finset E) (hc : S.card + K ≤ Module.finrank ℝ E) :
    ∃ U : Frame E, Valid K U ∧ (∀ i < k, U i = W i) ∧
      ∀ i, k ≤ i → i < K → ∀ x ∈ S, ⟪U i,x⟫ = 0 := by
  induction K, hk using Nat.le_induction with
  | base => exact ⟨W,hw,fun _ _ => rfl,fun i a b => (a.not_gt b).elim⟩
  | succ K hk ih =>
    obtain ⟨V,hv,eq,p⟩ := ih (by omega)
    obtain ⟨U,hu,b,c,_⟩ := extend hv S (by omega)
    refine ⟨U,hu,fun i hi => (b i (by omega)).trans (eq i hi),?_⟩
    intro i hi hi' x hx
    by_cases a : i=K
    · subst i; exact c _ hx
    rw [b i (by omega)]
    exact p i hi (by omega) x hx

theorem resist_aux {O : Frame E → Ask E → Answer E}
    {N K : ℕ} (ho : Causal K O) (hn : N < K) (hd : 4*K+2 ≤ Module.finrank ℝ E)
    {t : ℕ} (A : Tree E t) {k : ℕ} (ht : k+t=N)
    (W : Frame E) (hw : Valid k W) (S : Finset E) (hc : S.card ≤ 3*k) :
    ∃ U : Frame E, Valid K U ∧ (∀ i < k, U i = W i) ∧
      (∀ i, k ≤ i → i < K → ∀ u ∈ S, ⟪U i,u⟫ = 0) ∧
      ∀ x ∈ history (O U) A, ⟪U N,x⟫ = 0 := by
  classical
  induction A generalizing k W S with
  | stop x =>
    simp only [Nat.add_zero] at ht
    subst N
    obtain ⟨U,a,b,c⟩ := complete hw (K:=K) hn.le (insert x S)
      (by have := card_insert_le x S; omega)
    refine ⟨U,a,b,fun i hi hi' u hu => c i hi hi' u (mem_insert_of_mem hu),?_⟩
    simpa [history] using c k le_rfl hn x (mem_insert_self _ _)
  | @ask t q next ih =>
    let T := insert q.1.1 (insert q.1.2.1 (insert q.2.1 S))
    have cT : T.card ≤ 3*(k+1) := by
      unfold T
      have := card_insert_le q.1.1 (insert q.1.2.1 (insert q.2.1 S))
      have := card_insert_le q.1.2.1 (insert q.2.1 S)
      have := card_insert_le q.2.1 S
      omega
    obtain ⟨V,a,b,c,e⟩ := extend hw T (by omega)
    obtain ⟨U,hU,eq,perp,out⟩ := ih (O V q) (k:=k+1) (by omega) V a T cT
    have allperp (i) (hi : k ≤ i) (hi' : i < K) (u) (hu : u ∈ T) : ⟪U i,u⟫ = 0 := by
      rcases hi.eq_or_lt with rfl|hlt
      · rw [eq _ (by omega)]; exact c _ hu
      · exact perp i hlt hi' u hu
    have xT : q.1.1 ∈ T := by simp [T]
    have heq : O U q = O V q :=
      ho k (by omega) q U V (fun i hi => eq i (Nat.lt_succ_of_le hi)) e fun i hi hi' =>
        ⟨allperp i hi hi' _ xT,allperp i hi hi' _ (by simp [T]),allperp i hi hi' _ (by simp [T])⟩
    refine ⟨U,hU,fun i hi => (eq i (by omega)).trans (b i hi),?_,?_⟩
    · intro i hi hi' u hu
      exact allperp i hi hi' u (by simp [T,hu])
    · rw [history,heq]
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact allperp N (by omega) hn _ xT
      · exact out x h

theorem resist {O : Frame E → Ask E → Answer E} {N K : ℕ} (ho : Causal K O)
    (hn : N < K) (hd : 4*K+2 ≤ Module.finrank ℝ E) (A : Tree E N) :
    ∃ U : Frame E, Valid K U ∧ ∀ x ∈ history (O U) A, ⟪U N,x⟫ = 0 := by
  obtain ⟨U,h,_,_,e⟩ := resist_aux ho hn hd A (k:=0) (by omega) (fun _ => 0)
    (by intro i hi; omega) ∅ (by simp)
  exact ⟨U,h,e⟩

def cost (T m : ℕ) := (T-1)*m*(m+1)

/-- Exact primitive oracle and true Euclidean gradients. No local-oracle
assumption, derivative-size assumption, or restriction on the queries. -/
theorem initialized_obstruction {T m d : ℕ} {L D δ : ℝ} (hT : 0 < T) (hm : 2 ≤ m)
    (hd : 4*(T*m*(m+1))+2 ≤ d) (hl : 0 < L) (hD : 3016 ≤ D) (hδ : 0 < δ)
    (A : Tree (Space d) (cost T m)) :
    ∃ W : Family (Space d), Ortho T m W ∧ Y T m W L 0 = 0 ∧
      (∀ x u s, G T m W L D δ (x,Y T m W L x) ≤ G T m W L D δ (x,u,s)) ∧
      ∀ x ∈ history (observe (F T m W L D) (G T m W L D δ)) A,
        L*m^2/(1000000*T) < ‖gradient (hyper T m W L D) x‖ := by
  have hn : cost T m < T*m*(m+1) := by
    unfold cost
    gcongr; omega
  have hdim : 4*(T*m*(m+1))+2 ≤ Module.finrank ℝ (Space d) := by simpa [Space] using hd
  obtain ⟨U,h,out⟩ := resist (causal hT hm L D δ) hn hdim A
  have w := ortho_family h
  refine ⟨family m U,w,exact_initialization hT hm _ _,w.minimum (by omega) hD hδ.le,?_⟩
  unfold replies at out
  rw [w.G_eq] at out
  intro x hx
  apply w.hyper_margin hT hm hD hl
  simpa [axes,family,rank,cost] using out x hx

end HigherOrderBilevel.Initialized
