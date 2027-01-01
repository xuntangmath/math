import HigherOrderBilevel.Logarithms
import HigherOrderBilevel.Nonconvex

/-!
# No uniform polylogarithmic upper bound, even with exact initialization

The oracle gives both values and both full differentials, plus the two
lower Hessian-vector products. A method succeeds if any queried x, or
one additional free output, meets the Euclidean stationarity tolerance.
-/
noncomputable section
open Real Filter
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pad {k N : ℕ} (h : k ≤ N) (a : Tree E k) :
    ∃ b : Tree E N, ∀ O, ∀ x ∈ history O a, x ∈ history O b := by
  induction h with
  | refl => exact ⟨a,fun _ _ h => h⟩
  | step _ ih =>
    obtain ⟨b,u⟩ := ih
    exact ⟨.ask 0 (fun _ => b),fun O x hx => List.mem_cons_of_mem _ (u O x hx)⟩

def Solvable (d p : ℕ) (M κ ε : ℝ) (N : ℕ) : Prop :=
  ∃ a : Tree (Space d) N,
    ∀ (f g : DataFn (Space d)) (y : Space d → Space d × ℝ),
      Class p M κ f g y → (¬ ConvexOn ℝ Set.univ (composite f y)) →
      ∃ x ∈ history (observe f g) a, ‖gradient (composite f y) x‖ ≤ ε

theorem Solvable.mono {d p k N : ℕ} {M κ ε : ℝ} (s : Solvable d p M κ ε k)
    (h : k ≤ N) : Solvable d p M κ ε N := by
  obtain ⟨a,u⟩ := s
  obtain ⟨b,v⟩ := pad h a
  refine ⟨b,fun f g y c nc => ?_⟩
  obtain ⟨x,hx,e⟩ := u f g y c nc
  exact ⟨x,v _ x hx,e⟩

theorem initialized_separation (p : ℕ) (hp : 3 ≤ p) :
    ∃ M C : ℝ, 1 ≤ M ∧ 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      let m := n^p
      let N := cost (lengthT n m) m
      (n:ℝ)^2*m^6/2 ≤ N ∧
        ¬ Solvable (dimension n m) p M (cond C m) (target n m) N := by
  obtain ⟨M,C,D,δ,hM,hC,hD,hδ,h⟩ := uniform_class p hp
  refine ⟨M,C,hM,hC,?_⟩
  intro n hn m N
  have hm : 2 ≤ m := hn.trans (Nat.le_self_pow (by omega) n)
  have np : 0 < n := by omega
  have mp : 0 < m := by omega
  have ht : 2 ≤ lengthT n m := by
    have : (2*2)^2*2^2 ≤ lengthT n m := by unfold lengthT; gcongr
    omega
  have lp : 0 < scaleL n m := by unfold scaleL; positivity
  refine ⟨count_lb hn hm,?_⟩
  rintro ⟨A,a⟩
  obtain ⟨W,w,_,_,bad⟩ := initialized_obstruction (T:=lengthT n m) (by omega) hm le_rfl lp hD hδ A
  have c := h _ hn (show m = n^p from rfl) w
  obtain ⟨x,hx,g⟩ := a _ _ _ c (w.nonconvex ht hm hD lp)
  have t := bad x hx
  unfold scaleL at t
  rw [target_eq np mp] at t
  exact t.not_ge g

/-- For every fixed finite p ≥ 3, a single set of smoothness and gap
budgets defeats all constants, log powers and joint asymptotic thresholds.
The log factor includes dimension as well as both problem parameters. -/
theorem no_polylog_upper_bound (p : ℕ) (hp : 3 ≤ p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ B : ℝ, 0 < B → ∀ (r : ℕ) (κ₀ ε₀ : ℝ), 0 < ε₀ →
      ∃ (d : ℕ) (κ ε : ℝ), κ₀ < κ ∧ 0 < ε ∧ ε < ε₀ ∧
        ¬ Solvable d p M κ ε (allowance B r d κ ε) := by
  obtain ⟨M,C,hM,hC,h⟩ := initialized_separation p hp
  refine ⟨M,hM,?_⟩
  intro B hb r κ₀ ε₀ hε
  have l := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨n,a,hn,hnk,hne⟩ := ((log_allowance hp hb hC r).and
    ((eventually_ge_atTop 2).and ((l.eventually (eventually_gt_atTop κ₀)).and
      (l.eventually (eventually_gt_atTop (1/ε₀)))))).exists
  let m := n^p
  have hl : n ≤ m := Nat.le_self_pow (by omega) n
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hm : (n:ℝ) ≤ m := by exact_mod_cast hl
  have mp : 1 ≤ (m:ℝ) := hn'.trans hm
  have b : (m:ℝ) ≤ cond C m := (le_self_pow₀ mp (by decide : (2:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hC)
  refine ⟨dimension n m,cond C m,target n m,hnk.trans_le (hm.trans b),?_,?_,
    fun s => (h n hn).2 (s.mono (a m rfl))⟩
  · unfold target
    have := show 0 < (n:ℝ) by linarith
    have := show 0 < (m:ℝ) by linarith
    positivity
  have u : (n:ℝ) ≤ 1000000*n*m := by
    exact le_trans (by linarith : (n:ℝ) ≤ 1000000*n)
      (le_mul_of_one_le_right (by positivity) mp)
  rw [target,div_lt_iff₀ (by linarith : (0:ℝ)<1000000*n*m),mul_comm]
  exact (div_lt_iff₀ hε).mp (hne.trans_le u)

end HigherOrderBilevel.Initialized
