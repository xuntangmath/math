import HigherOrderBilevel.Upper
import HigherOrderBilevel.Shift
import HigherOrderBilevel.Quadratic

/-! One query can expose at most one further direction. In particular
the two factors in the Hessian do not cost two directions. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace HigherOrderBilevel
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N k : ℕ} {U V : Frame E} {r : ℝ}

def lower (N : ℕ) (U : Frame E) (r b : ℝ) : Objective E :=
  quad (factor N U r) (b • U 0)

theorem factor_agree (eq : ∀ i ≤ k, U i = V i) (cut : ∀ i > k, V i = 0)
    {y : E} (hy : ∀ i, k ≤ i → i ≤ N → ⟪U i,y⟫ = 0) :
    factor N U r y = factor N V r y := by
  rw [factor_apply,factor_apply,shift_apply,shift_apply]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rcases lt_or_ge i k with h|h
  · rw [eq i h.le, eq (i+1) h]
  · rw [hy i h hi.le,cut (i+1) (by omega),zero_smul,smul_zero]

theorem factor_right (eq : ∀ i ≤ k, U i = V i) (cut : ∀ i > k, V i = 0)
    {u : E} (hu : ∀ i, k < i → i ≤ N → ⟪U i,u⟫ = 0) (w : E) :
    ⟪u,factor N U r w⟫ = ⟪u,factor N V r w⟫ := by
  rw [factor_apply,factor_apply,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_right,shift_apply,shift_apply,inner_sum,inner_sum]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rcases lt_or_ge i k with h|h
  · rw [eq i h.le, eq (i+1) h]
  · rw [cut (i+1) (by omega),smul_zero,inner_zero_right,inner_smul_right,
        real_inner_comm (U (i+1)) u,hu (i+1) (by omega) hi,mul_zero]

theorem Valid.factor_tail (h : Valid (N+1) U)
    {y : E} (hy : ∀ i, k ≤ i → i ≤ N → ⟪U i,y⟫ = 0)
    (i : ℕ) (hi : k < i) (hi' : i ≤ N) : ⟪U i,factor N U r y⟫ = 0 := by
  cases i with
  | zero => omega
  | succ j =>
    rw [factor_apply,inner_sub_right,inner_smul_right,h.shift_coord (by omega),
        hy j (by omega) (by omega),hy (j+1) (by omega) hi',mul_zero,sub_zero]

theorem lower_agree (h : Valid (N+1) U) (eq : ∀ i ≤ k, U i = V i)
    (cut : ∀ i > k, V i = 0) {y v : E}
    (hy : ∀ i, k ≤ i → i ≤ N → ⟪U i,y⟫ = 0)
    (hv : ∀ i, k ≤ i → i ≤ N → ⟪U i,v⟫ = 0) (x : E) (r b : ℝ) :
    lower N U r b (x,y) = lower N V r b (x,y) ∧
    fderiv ℝ (lower N U r b) (x,y) = fderiv ℝ (lower N V r b) (x,y) ∧
    fderiv ℝ (fderiv ℝ (lower N U r b)) (x,y) (0,v) =
      fderiv ℝ (fderiv ℝ (lower N V r b)) (x,y) (0,v) := by
  have ey := factor_agree (r:=r) eq cut hy
  have ev := factor_agree (r:=r) eq cut hv
  have e0 := eq 0 (by omega)
  have ht : ∀ i, k < i → i ≤ N → ⟪U i,factor N U r y - b • U 0⟫ = 0 := by
    intro i hi hi'
    rw [inner_sub_right,h.factor_tail hy i hi hi',inner_smul_right,
      h _ (by omega) _ (by omega),if_neg (by omega),mul_zero,sub_zero]
  unfold lower
  refine ⟨?_,?_,?_⟩
  · have ee : liftY (factor N U r) (x,y) = liftY (factor N V r) (x,y) := ey
    rw [quad,quad,ee,e0]
  · apply ContinuousLinearMap.ext
    intro w
    rw [quad_d,quad_d]
    dsimp only
    rw [factor_right (r:=r) eq cut ht,ey,e0]
  · rw [quad_second,quad_second]
    apply ContinuousLinearMap.ext
    intro w
    rw [hess_apply,hess_apply]
    dsimp only
    rw [factor_right (r:=r) eq cut (h.factor_tail (r:=r) hv),ev]

theorem chain_local (N : ℕ) (r b : ℝ) :
    Local N (fun U : Frame E => oracle (upper (U N)) (lower N U r b)) := by
  intro k hk q U V h eq cut perp
  have p := perp N hk.le le_rfl
  have a := upper_blind p.1 p.2.1
  have c := upper_blind (v:=V N) (x:=q.1) (y:=q.2.1)
    (by simp [cut N hk]) (by simp [cut N hk])
  obtain ⟨g,dg,ddg⟩ := lower_agree h eq cut
    (fun i hi hi' => (perp i hi hi').2.1)
    (fun i hi hi' => (perp i hi hi').2.2) q.1 r b
  simp only [oracle,a.1,a.2,c.1,c.2,g,dg,ddg]

end HigherOrderBilevel
