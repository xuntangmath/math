import HigherOrderBilevel.LineQuadratic

/-! The lower quadratic has a uniformly bounded joint Hessian despite
the m² amplification in its minimizer map. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T m : ℕ} {W : Family E}

def core (T m : ℕ) (W : Family E) : DataFn E := fun z => base T m W z.1 z.2.1
theorem Ortho.core_smooth (w : Ortho T m W) : Smooth (core T m W) := by
  have h := oracleG_smooth T m W 1 1 0
  rw [w.G_eq] at h
  rw [show G T m W 1 1 0 = core T m W by funext z; simp [G,core]] at h
  exact h

theorem Ortho.core_along (w : Ortho T m W) : Along (core T m W) (core T m W) := by
  intro z v
  have q : QLine (fun t => ‖(ray z v t).2.1‖^2) (‖v.2.1‖^2) := by
    refine ⟨2*⟪z.2.1,v.2.1⟫,‖z.2.1‖^2,fun t => ?_⟩
    change ‖z.2.1+t • v.2.1‖^2 = _
    rw [norm_add_sq_real,inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  simp only [Function.comp_def,core,base,penalty,← w.remainder_eq,remainder]
  apply QLine.div
  apply QLine.sub
  · apply QLine.add
    · apply QLine.div
      apply q.sub
      apply QLine.sum
      intro a _
      apply QLine.square
      intro t
      simp [read,ray,inner_add_right,inner_smul_right]
    apply QLine.sum
    intro a _
    apply QLine.add
    · apply QLine.div
      apply QLine.square
      intro t
      simp [rhs,read,ray,inner_add_right,inner_smul_right]
      ring
    unfold bridge
    apply QLine.div
    apply QLine.sum
    intro l _
    apply QLine.square
    intro t
    simp [weighted,read,ray,inner_add_right,inner_smul_right]
    ring
  apply QLine.div
  apply QLine.sum
  intro a _
  apply QLine.square
  intro t
  simp [rhs,read,ray,inner_add_right,inner_smul_right]
  ring

theorem Ortho.penalty_upper (w : Ortho T m W) (hm : 0 < m) (u : E) :
    penalty T m W 0 u ≤ 5*‖u‖^2 := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h2 : 1 ≤ (m:ℝ)^2 := one_le_pow₀ h1
  have e (r : ℝ) : r^2/(m:ℝ)^2 ≤ r^2 := div_le_self (sq_nonneg _) h2
  have b (a : Cell) : read W u (a,0)^2/(m:ℝ)^2 + bridge m W u a ≤ 5*blockSq m W u a := by
    have c : read W u (a,0)^2 ≤ blockSq m W u a :=
      single_le_sum (f:=fun j => read W u (a,j)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr (by omega))
    linarith [e (read W u (a,0)),bridge_upper hm W u a]
  rw [← w.parseval,mul_add,mul_sum]
  have z (a : Cell) : rhs m W 0 a = 0 := by simp [rhs,read]
  simp only [penalty,z,sub_zero]
  exact add_le_add (by linarith [e ‖off T m W u‖,sq_nonneg ‖off T m W u‖])
    (sum_le_sum fun a _ => b a)

theorem base_expand (T : ℕ) (hm : 0 < m) (W : Family E) (x u : E) :
    2*base T m W x u = penalty T m W 0 u -
      2*∑ a ∈ cells T m, read W x (a,0) * read W u (a,0) := by
  have z (a : Cell) : rhs m W 0 a = 0 := by simp [rhs,read]
  simp only [base,penalty,z,sub_zero,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    add_sub_assoc,sum_div,mul_sum,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  unfold rhs
  field_simp
  ring

theorem Ortho.core_bound (w : Ortho T m W) (hm : 0 < m) (v : Point E) :
    |core T m W v| ≤ 4*‖v‖^2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (cells T m)
    (fun i => |read W v.1 (i,0)|) (fun i => |read W v.2.1 (i,0)|)
  simp only [sq_abs,← abs_mul] at h
  have a (x : E) : √(∑ i ∈ cells T m, read W x (i,0)^2) ≤ ‖x‖ :=
    (sqrt_le_sqrt (w.bessel x (Nat.zero_le _))).trans (sqrt_sq (norm_nonneg _)).le
  have b : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have c : ‖v.2.1‖ ≤ ‖v‖ := (le_max_left _ ‖v.2.2‖).trans (le_max_right _ _)
  have d := (abs_sum_le_sum_abs _ _).trans (h.trans (mul_le_mul ((a _).trans b)
    ((a _).trans c) (by positivity) (norm_nonneg _)))
  rw [core,abs_le]
  have l := pow_le_pow_left₀ (norm_nonneg _) c 2
  have u := base_expand T hm W v.1 v.2.1
  have o := w.penalty_upper hm v.2.1
  have p := penalty_nonneg T m W 0 v.2.1
  constructor <;> linarith [(abs_le.mp d).1,(abs_le.mp d).2,sq_nonneg ‖v‖]

theorem Ortho.core_hess (w : Ortho T m W) (hm : 0 < m) (x : Point E) (v : E) (r : ℝ) :
    ‖v‖^2 ≤ 6*(m:ℝ)^2*Hess (core T m W) x (0,v,r) (0,v,r) := by
  rw [w.core_along.diagonal w.core_smooth,core,base_expand T hm]
  simpa [read] using w.coercive hm v

end HigherOrderBilevel.Initialized
