import LowRankSOS.Core

/-! # Three squares of ternary quadratic forms

The construction adapts Blekherman–Sinn–Velasco–Zhang, Example 3.2.  The integer
weights give an explicit competing triple and a polynomial descent curve.
-/

noncomputable section
namespace LowRankSOS.Ternary

/-- Coefficients in the order x², xy, y², xz, yz, z². -/
abbrev Quad := Fin 6 → ℝ
/-- Ordered by increasing z-degree, then increasing y-degree. -/
abbrev Quartic := Fin 15 → ℝ
abbrev Factors := Fin 3 → Quad

def eval₂ (a : Quad) (x y z : ℝ) : ℝ :=
  a 0*x^2 + a 1*x*y + a 2*y^2 + a 3*x*z + a 4*y*z + a 5*z^2

def eval₄ (p : Quartic) (x y z : ℝ) : ℝ :=
  p 0*x^4 + p 1*x^3*y + p 2*x^2*y^2 + p 3*x*y^3 + p 4*y^4 +
  p 5*x^3*z + p 6*x^2*y*z + p 7*x*y^2*z + p 8*y^3*z +
  p 9*x^2*z^2 + p 10*x*y*z^2 + p 11*y^2*z^2 + p 12*x*z^3 + p 13*y*z^3 + p 14*z^4

def square (a : Quad) : Quartic :=
  ![a 0^2, 2*a 0*a 1, a 1^2 + 2*a 0*a 2, 2*a 1*a 2, a 2^2,
    2*a 0*a 3, 2*(a 0*a 4 + a 1*a 3), 2*(a 1*a 4 + a 2*a 3), 2*a 2*a 4,
    a 3^2 + 2*a 0*a 5, 2*(a 3*a 4 + a 1*a 5), a 4^2 + 2*a 2*a 5,
    2*a 3*a 5, 2*a 4*a 5, a 5^2]

def sos (u : Factors) : Quartic := square (u 0) + square (u 1) + square (u 2)

def loss (p : Quartic) (u : Factors) : ℝ := sqNorm (sos u - p)

set_option maxHeartbeats 800000 in
theorem eval_square (a : Quad) (x y z : ℝ) :
    eval₄ (square a) x y z = eval₂ a x y z ^ 2 := by
  simp [eval₄, square, eval₂]
  ring

private theorem eval_add (p q : Quartic) (x y z : ℝ) :
    eval₄ (p + q) x y z = eval₄ p x y z + eval₄ q x y z := by
  simp only [eval₄, Pi.add_apply]
  ring

/-- The coefficient map evaluates to the sum of three actual polynomial squares. -/
theorem eval_sos (u : Factors) (x y z : ℝ) :
    eval₄ (sos u) x y z = ∑ i, eval₂ (u i) x y z ^ 2 := by
  rw [sos, eval_add, eval_add, eval_square, eval_square, eval_square, Fin.sum_univ_three]

set_option maxHeartbeats 1000000 in
private theorem smooth_square : ContDiff ℝ 2 square := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [square] <;> fun_prop

theorem smooth_loss (p : Quartic) : ContDiff ℝ 2 (loss p) := by
  have hs : ContDiff ℝ 2 sos :=
    ((smooth_square.comp (contDiff_apply ℝ Quad (ι := Fin 3) 0)).add
      (smooth_square.comp (contDiff_apply ℝ Quad (ι := Fin 3) 1))).add
        (smooth_square.comp (contDiff_apply ℝ Quad (ι := Fin 3) 2))
  exact smooth_sqNorm.comp (hs.sub (contDiff_const (c := p)))

/-- The candidate (2x², xy, 2y²). -/
def point : Factors := ![![2,0,0,0,0,0], ![0,1,0,0,0,0], ![0,0,2,0,0,0]]

def target : Quartic := ![4,0,1,0,4,0,0,0,0,0,0,0,0,0,1]

/-- An exact fit with the same number of squares. -/
def fit : Factors := ![![2,0,-2,0,0,0], ![0,3,0,0,0,0], ![0,0,0,0,0,1]]

theorem target_eval (x y z : ℝ) :
    eval₄ target x y z = 4*x^4 + x^2*y^2 + 4*y^4 + z^4 := by
  simp [eval₄, target]

theorem exact_fit : sos fit = target := by
  funext i
  fin_cases i <;> simp [sos, square, fit, target] <;> norm_num

theorem loss_fit : loss target fit = 0 := by
  rw [loss, exact_fit, sub_self, sqNorm_eq_zero_iff]

private theorem residual : sos point - target = -(Pi.single 14 1 : Quartic) := by
  funext i
  fin_cases i <;> simp (config := { decide := true }) [sos, square, point, target] <;> norm_num

theorem loss_point : loss target point = 1 := by
  rw [loss, residual]
  simp [sqNorm, Pi.single_apply]

/-- Coefficient of the step size in the sum-of-squares map at the candidate. -/
def linearTerm (v : Factors) : Quartic :=
  ![4*v 0 0, 4*v 0 1 + 2*v 1 0, 4*v 0 2 + 2*v 1 1 + 4*v 2 0,
    2*v 1 2 + 4*v 2 1, 4*v 2 2, 4*v 0 3, 4*v 0 4 + 2*v 1 3,
    2*v 1 4 + 4*v 2 3, 4*v 2 4, 4*v 0 5, 2*v 1 5, 4*v 2 5, 0, 0, 0]

set_option maxHeartbeats 1500000 in
private theorem expand (v : Factors) (t : ℝ) :
    sos (point + t • v) - target =
      (sos point - target) + t • linearTerm v + t^2 • sos v := by
  funext i
  fin_cases i <;> simp [sos, square, point, target, linearTerm] <;> ring

private theorem pair_residual (w : Quartic) :
    pairing (sos point - target) w = -w 14 := by
  rw [residual]
  simp [pairing, Pi.single_apply, ite_mul]

/-- Only three mixed monomials are needed to absorb all negative curvature. -/
theorem curvature (v : Factors) :
    0 ≤ sqNorm (linearTerm v) + 2 * pairing (sos point - target) (sos v) := by
  have h : ∑ i ∈ ({9, 10, 11} : Finset (Fin 15)), (linearTerm v i)^2 ≤ sqNorm (linearTerm v) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
  rw [pair_residual]
  refine le_trans ?_ (add_le_add_left h _)
  simp [linearTerm, sos, square]
  linarith only [sq_nonneg (v 0 5), sq_nonneg (v 1 5), sq_nonneg (v 2 5)]

theorem second_order : SecondOrder (loss target) point := by
  apply secondOrder_of_expansion (smooth_loss target)
  intro v
  refine ⟨_, 2 * pairing (linearTerm v) (sos v), sqNorm (sos v), curvature v, ?_⟩
  intro t
  unfold loss
  rw [expand, sqNorm_expand, pair_residual (linearTerm v)]
  simp [show linearTerm v 14 = 0 from rfl]

theorem spurious : Spurious (loss target) point :=
  spurious_of_gap (y := fit) second_order (by rw [loss_fit, loss_point]; norm_num)

end LowRankSOS.Ternary
