import HigherOrderBilevel.Model

/-!
A resisting oracle. The orthogonal extension argument uses
three vectors per call, zero-based
coordinates, and a guarantee on every query as well as the final output.
-/
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace HigherOrderBilevel

abbrev Frame (E : Type) := ℕ → E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Valid (k : ℕ) (U : Frame E) : Prop :=
  ∀ i < k, ∀ j < k, ⟪U i,U j⟫ = if i = j then 1 else 0

theorem Valid.unit {k : ℕ} {U : Frame E} (h : Valid k U) {i : ℕ} (hi : i < k) :
    ‖U i‖ = 1 := by
  have e := h i hi i hi
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg (U i)]

/-- Truncating after coordinate k preserves the reply if all three input
vectors are orthogonal to coordinates k through N. -/
def Local (N : ℕ) (O : Frame E → Query E → Reply E) : Prop :=
  ∀ k < N, ∀ q U V, Valid (N+1) U → (∀ i ≤ k, U i = V i) → (∀ i > k, V i = 0) →
    (∀ i, k ≤ i → i ≤ N →
      ⟪U i,q.1⟫ = 0 ∧ ⟪U i,q.2.1⟫ = 0 ∧ ⟪U i,q.2.2⟫ = 0) →
    O U q = O V q

variable [FiniteDimensional ℝ E]

theorem escape (S : Finset E) (hS : S.card < Module.finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ u ∈ S, ⟪v,u⟫ = 0 := by
  classical
  let V := Submodule.span ℝ (↑S : Set E)
  have h : Module.finrank ℝ V ≤ S.card := by
    simpa [V] using finrank_span_le_card (R := ℝ) (↑S : Set E)
  have hne : Vᗮ ≠ ⊥ := by
    intro he
    have h' := V.finrank_add_finrank_orthogonal
    rw [he] at h'
    simp at h'
    omega
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · intro u hu
    have e := (Submodule.mem_orthogonal' V v).mp hv u (Submodule.subset_span hu)
    simp [inner_smul_left,e]

theorem extend {k : ℕ} {W : Frame E} (h : Valid k W)
    (S : Finset E) (hS : S.card + k < Module.finrank ℝ E) :
    ∃ V : Frame E, Valid (k+1) V ∧ (∀ i < k, V i = W i) ∧
      (∀ u ∈ S, ⟪V k,u⟫ = 0) ∧ (∀ i > k, V i = 0) := by
  classical
  let T := S ∪ (range k).image W
  have c : T.card < Module.finrank ℝ E := by
    apply lt_of_le_of_lt (card_union_le _ _) _
    have b : ((range k).image W).card ≤ k := card_image_le.trans (card_range k).le
    omega
  obtain ⟨v,hv,he⟩ := escape T c
  let V : Frame E := fun i => if i < k then W i else if i = k then v else 0
  have old (i) (hi : i < k) : V i = W i := if_pos hi
  have last : V k = v := by simp [V]
  have perp (j) (hj : j < k) : ⟪v,W j⟫ = 0 :=
    he _ (mem_union_right _ (mem_image_of_mem W (mem_range.mpr hj)))
  refine ⟨V,?_,old,fun u hu => by rw [last]; exact he u (mem_union_left _ hu),?_⟩
  · intro i hi j hj
    by_cases a : i = k
    · subst i
      rw [last]
      by_cases b : j = k
      · subst j; rw [last,real_inner_self_eq_norm_sq,hv]; simp
      · rw [old j (by omega),perp j (by omega),if_neg (Ne.symm b)]
    rw [old i (by omega)]
    by_cases b : j = k
    · subst j; rw [last,real_inner_comm,perp i (by omega),if_neg a]
    rw [old j (by omega),h i (by omega) j (by omega)]
  · intro i hi
    simp [V,hi.not_gt,hi.ne']

theorem resist_aux {O : Frame E → Query E → Reply E}
    {N : ℕ} (ho : Local N O) (hd : 4*N+2 ≤ Module.finrank ℝ E)
    {t : ℕ} (A : Method E t) {k : ℕ} (ht : k+t=N)
    (W : Frame E) (hw : Valid k W) (S : Finset E) (hc : S.card ≤ 3*k) :
    ∃ U : Frame E, Valid (N+1) U ∧ (∀ i < k, U i = W i) ∧
      (∀ i, k ≤ i → i ≤ N → ∀ u ∈ S, ⟪U i,u⟫ = 0) ∧
      ∀ x ∈ trace (O U) A, ⟪U N,x⟫ = 0 := by
  classical
  induction A generalizing k W S with
  | stop x =>
    simp only [Nat.add_zero] at ht
    subst N
    obtain ⟨U,a,b,c,_⟩ := extend hw (insert x S) (by have := card_insert_le x S; omega)
    refine ⟨U,a,b,?_,?_⟩
    · intro i hi hi' u hu
      rw [show i=k by omega]
      exact c _ (mem_insert_of_mem hu)
    · simpa [trace] using c x (mem_insert_self _ _)
  | @ask t q next ih =>
    let T := insert q.1 (insert q.2.1 (insert q.2.2 S))
    have cT : T.card ≤ 3*(k+1) := by
      unfold T
      have := card_insert_le q.1 (insert q.2.1 (insert q.2.2 S))
      have := card_insert_le q.2.1 (insert q.2.2 S)
      have := card_insert_le q.2.2 S
      omega
    obtain ⟨V,a,b,c,e⟩ := extend hw T (by omega)
    obtain ⟨U,hU,eq,perp,out⟩ := ih (O V q) (k:=k+1) (by omega) V a T cT
    have allperp (i) (hi : k ≤ i) (hi' : i ≤ N) (u) (hu : u ∈ T) : ⟪U i,u⟫ = 0 := by
      rcases hi.eq_or_lt with rfl|hlt
      · rw [eq _ (by omega)]; exact c _ hu
      · exact perp i hlt hi' u hu
    have xT : q.1 ∈ T := by simp [T]
    have heq : O U q = O V q :=
      ho k (by omega) q U V hU (fun i hi => eq i (Nat.lt_succ_of_le hi)) e fun i hi hi' =>
        ⟨allperp i hi hi' _ xT,allperp i hi hi' _ (by simp [T]),allperp i hi hi' _ (by simp [T])⟩
    refine ⟨U,hU,fun i hi => (eq i (by omega)).trans (b i hi),?_,?_⟩
    · intro i hi hi' u hu
      exact allperp i hi hi' u (by simp [T,hu])
    · rw [trace,heq]
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact allperp N (by omega) le_rfl _ xT
      · exact out x h

theorem resist {O : Frame E → Query E → Reply E} {N : ℕ} (ho : Local N O)
    (hd : 4*N+2 ≤ Module.finrank ℝ E) (A : Method E N) :
    ∃ U : Frame E, Valid (N+1) U ∧ ∀ x ∈ trace (O U) A, ⟪U N,x⟫ = 0 := by
  obtain ⟨U,h,_,_,e⟩ := resist_aux ho hd A (k:=0) (by omega) (fun _ => 0)
    (by intro i hi; omega) ∅ (by simp)
  exact ⟨U,h,e⟩

end HigherOrderBilevel
