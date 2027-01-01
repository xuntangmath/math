import SplittingStability.Model

/-! Two independent inequalities for an arbitrary pair of evaluations. -/
noncomputable section
open RealInnerProductSpace
namespace SplittingStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def energy (z v : State H) : ℝ := ‖z.1 - v.1‖^2 + ‖z.2 - v.2‖^2
omit [InnerProductSpace ℝ H] in
theorem energy_nonneg (z v : State H) : 0 ≤ energy z v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

def drop (r h d g : H) : ℝ := ‖r‖^2 + ‖h‖^2 - (‖r-d‖^2 + ‖h-g‖^2)

def work (r h x y t u : H) : ℝ :=
  ⟪x, (-5 : ℝ) • r + h - x⟫ + ⟪y, (4 : ℝ) • r + (2 : ℝ) • h + x - y⟫ +
    ⟪t, r - (3 : ℝ) • h + x + y - u - t⟫

/-- The exact quadratic balance, before using any operator inequality. -/
theorem balance (r h x y t u d g : H)
    (hx : x = t - (2 : ℝ) • d + (4 : ℝ) • g)
    (hy : y = t + d + (5 : ℝ) • g) :
    2 * work r h x y t u + 2 * ⟪t,u⟫ + 28 * ‖g‖^2 = 14 * drop r h d g := by
  rw [hx, hy, work, drop]
  simp only [norm_sub_sq_real, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm, real_inner_self_eq_norm_sq]
  ring

theorem dissipation (r h x y t u d g : H)
    (hx : x = t - (2 : ℝ) • d + (4 : ℝ) • g)
    (hy : y = t + d + (5 : ℝ) • g)
    (hf : ‖u‖^2 ≤ ⟪t + (14/3 : ℝ) • g, u⟫) :
    2 * work r h x y t u + ‖g‖^2 + ‖u‖^2 ≤ 14 * drop r h d g := by
  have hs := sq_nonneg ‖(5 : ℝ) • g - (14/15 : ℝ) • u‖
  rw [← real_inner_self_eq_norm_sq] at hs
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right] at hs
  simp only [real_inner_comm, real_inner_self_eq_norm_sq] at hs
  rw [inner_add_left, real_inner_smul_left] at hf
  linarith only [balance r h x y t u d g hx hy, hs, hf, sq_nonneg ‖u‖, sq_nonneg ‖g‖,
    real_inner_comm u g]

/-- Weighted monotonicity uses just the first two resolvents. This is what
controls changes in the other component of the update near the boundary. -/
private theorem weighted_identity (r h x y t d g : H)
    (hx : x = t - (2 : ℝ) • d + (4 : ℝ) • g)
    (hy : y = t + d + (5 : ℝ) • g) :
    4 * ⟪x, (-5 : ℝ) • r + h - x⟫ + 5 * ⟪y, (4 : ℝ) • r + (2 : ℝ) • h + x - y⟫ =
      30 * drop r h d g - ‖d‖^2 - 16 * ⟪d,g⟫ + 2 * ⟪d,h⟫ + ⟪d,t⟫ -
        59 * ‖g‖^2 + 6 * ⟪g,h⟫ + 20 * ⟪g,r⟫ - 37 * ⟪g,t⟫ + 14 * ⟪h,t⟫ - 4 * ‖t‖^2 := by
  rw [hx, hy, drop]
  simp only [norm_sub_sq_real, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm, real_inner_self_eq_norm_sq]
  ring

private theorem square (x y : H) (c : ℝ) :
    0 ≤ ‖x‖^2 - 2 * c * ⟪x,y⟫ + c^2 * ‖y‖^2 := by
  have h := sq_nonneg ‖x - c • y‖
  rw [norm_sub_sq_real, real_inner_smul_right, ← real_inner_self_eq_norm_sq (c • y),
    real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem second_bound (r h x y t d g : H)
    (hx : x = t - (2 : ℝ) • d + (4 : ℝ) • g)
    (hy : y = t + d + (5 : ℝ) • g)
    (ha : 0 ≤ ⟪x, (-5 : ℝ) • r + h - x⟫)
    (hb : 0 ≤ ⟪y, (4 : ℝ) • r + (2 : ℝ) • h + x - y⟫) :
    ‖d‖^2 ≤ 120 * drop r h d g + 4000 * ‖g‖^2 + 240 * ‖h‖^2 + 80 * ⟪g,r⟫ := by
  have hgt := square t g (-37/2)
  have hht := square t h 7
  rw [real_inner_comm g t] at hgt
  rw [real_inner_comm h t] at hht
  linarith only [weighted_identity r h x y t d g hx hy, ha, hb, square d t 1,
    square d g (-64), square d h 8, square g h 1, hgt, hht, sq_nonneg ‖g‖,
    sq_nonneg ‖h‖, sq_nonneg ‖t‖]

namespace Problem
variable (P : Problem H) (z v : State H)

theorem ddrop : drop (z.1 - v.1) (z.2 - v.2) (P.d z - P.d v) (P.g z - P.g v) =
    energy z v - energy (P.step z) (P.step v) := by
  simp only [drop, energy, step]
  rw [show z.1 - v.1 - (P.d z - P.d v) = z.1 - P.d z - (v.1 - P.d v) by abel,
    show z.2 - v.2 - (P.g z - P.g v) = z.2 - P.g z - (v.2 - P.g v) by abel]

theorem dx : P.x z - P.x v =
    P.t z - P.t v - (2 : ℝ) • (P.d z - P.d v) + (4 : ℝ) • (P.g z - P.g v) := by
  rw [P.x_eq z, P.x_eq v]
  module
theorem dy : P.y z - P.y v =
    P.t z - P.t v + (P.d z - P.d v) + (5 : ℝ) • (P.g z - P.g v) := by
  rw [P.y_eq z, P.y_eq v]
  module

theorem first_mono : 0 ≤ ⟪P.x z - P.x v,
    (-5 : ℝ) • (z.1 - v.1) + (z.2 - v.2) - (P.x z - P.x v)⟫ := by
  convert P.A.mono (w₁ z) (w₁ v) using 2
  unfold x w₁
  module

theorem second_mono : 0 ≤ ⟪P.y z - P.y v,
    (4 : ℝ) • (z.1 - v.1) + (2 : ℝ) • (z.2 - v.2) + (P.x z - P.x v) - (P.y z - P.y v)⟫ := by
  convert P.B.mono (w₂ z + P.x z) (w₂ v + P.x v) using 2
  unfold y w₂
  module

theorem dec :
    ‖P.g z - P.g v‖^2 + ‖P.u z - P.u v‖^2 ≤
      14 * (energy z v - energy (P.step z) (P.step v)) := by
  have hm : 0 ≤ ⟪P.t z - P.t v, (z.1 - v.1) - (3 : ℝ) • (z.2 - v.2) +
      (P.x z - P.x v) + (P.y z - P.y v) - (P.u z - P.u v) - (P.t z - P.t v)⟫ := by
    convert P.D.mono (w₃ z + P.x z + P.y z - P.u z) (w₃ v + P.x v + P.y v - P.u v) using 2
    unfold t w₃
    module
  have hf : ‖P.u z - P.u v‖^2 ≤
      ⟪P.t z - P.t v + (14/3 : ℝ) • (P.g z - P.g v), P.u z - P.u v⟫ := by
    rw [show P.t z - P.t v + (14/3 : ℝ) • (P.g z - P.g v) = P.k z - P.k v by
      rw [P.k_eq z, P.k_eq v]; module]
    exact P.F.coco _ _
  have h := dissipation (z.1-v.1) (z.2-v.2) _ _ _ _ _ _ (P.dx z v) (P.dy z v) hf
  rw [work, P.ddrop] at h
  linarith only [h, hm, P.first_mono z v, P.second_mono z v]

theorem nonexp : energy (P.step z) (P.step v) ≤ energy z v := by
  linarith only [P.dec z v, sq_nonneg ‖P.g z - P.g v‖, sq_nonneg ‖P.u z - P.u v‖]

theorem second :
    ‖P.d z - P.d v‖^2 ≤ 120 * (energy z v - energy (P.step z) (P.step v)) +
      4000 * ‖P.g z - P.g v‖^2 + 240 * ‖z.2 - v.2‖^2 + 80 * ⟪P.g z - P.g v,z.1 - v.1⟫ := by
  rw [← P.ddrop]
  exact second_bound _ _ _ _ _ _ _ (P.dx z v) (P.dy z v) (P.first_mono z v) (P.second_mono z v)

end Problem
end SplittingStability
