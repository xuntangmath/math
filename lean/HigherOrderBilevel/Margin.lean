import HigherOrderBilevel.Variation

/-! Global stationarity obstruction for the reduced function, including
points arbitrarily far from the origin. -/
noncomputable section
open Finset Real
namespace HigherOrderBilevel.Initialized

variable {T m : ℕ} {X : Net}

def Admissible (T m : ℕ) (X : Net) : Prop :=
  Linked T m X ∧ Boundary T m X ∧ X 0 0 = 1 ∧ X (T+1) 0 = 0

theorem radial_free (hm : 0 < m) (h : Admissible T m X) : Free T m (X - hat m 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    simp only [Pi.sub_apply,h.1 i hi,hat_linked hm T 0 i hi]
  · intro i hi j hj
    simp only [Pi.sub_apply]
    rw [h.2.1 i hi j hj, hat_boundary T m 0 i hi j hj]
    ring
  · simp [h.2.2.1,spike]
  · simp [h.2.2.2,spike]

theorem radial_work (hm : 2 ≤ m) (T : ℕ) (X : Net) :
    -192*(T:ℝ) ≤ cutoff (meanP T m (endpoints X)/1000) * work T m X (X - hat m 0) := by
  have he : -192*(T:ℝ) ≤ work T m X (X - hat m 0) := by
    have e : (∑ _i ∈ Icc 1 T, (-192:ℝ)) = -192*(T:ℝ) := by
      rw [sum_const,nsmul_eq_mul]; simp [mul_comm]
    rw [← e,work]
    apply sum_le_sum
    intro i hi
    rw [mem_Icc] at hi
    simpa [spike,show i ≠ 0 by omega,mul_comm] using
      work_bound (show (2:ℝ) ≤ m by exact_mod_cast hm) (X i 0)
  obtain ⟨a,b⟩ := cutoff_bounds (meanP T m (endpoints X)/1000)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he a)
  linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) T)]

theorem radial_pair (hm : 0 < m) (T : ℕ) (X : Net) :
    (pair T m X X - 1)/2 ≤ pair T m X (X-hat m 0) ∧
    pair T m (X-hat m 0) (X-hat m 0) ≤ 2*(pair T m X X + 1) := by
  let Y := hat m 0
  have he : pair T m Y Y = 1 := by
    rw [pair_origin hm (hat_linked hm T 0)]
    norm_num [Y,spike]
  have id (V : Net) :
      pair T m (X-V) (X-V) = pair T m X X - 2 * pair T m X V + pair T m V V := by
    rw [pair_sub,pair_sym _ _ (X-V) X,pair_sym _ _ (X-V) V,pair_sub,pair_sub,pair_sym _ _ V X]
    ring
  have a := pair_nonneg T m (X-Y)
  rw [id,he] at a
  have b := pair_nonneg T m (line X Y 1)
  rw [pair_line,pair_sym _ _ (line X Y 1) X,pair_sym _ _ (line X Y 1) Y,
    pair_line,pair_line,pair_sym _ _ Y X,he] at b
  change _ ≤ pair T m X (X-Y) ∧ pair T m (X-Y) (X-Y) ≤ _
  rw [id,pair_sub,he]
  constructor <;> linarith

theorem radial_margin (hT : 0 < T) (hm : 2 ≤ m) (h : Admissible T m X)
    (high : 1000 ≤ √(1+energy T m X)) :
    √(mass T m (X-hat m 0))/1000000 < |variation T m X (X-hat m 0)| := by
  let V := X - hat m 0
  let z := √(1+energy T m X)
  have hz : 1000 ≤ z := high
  have hp : 0 < z := by linarith
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have ht' : (0:ℝ) < T := by linarith
  have ha : 0 < m := by omega
  have hq : pair T m X X = T * (z^2-1) := by
    unfold z
    rw [sq_sqrt (by linarith [energy_nonneg T m X]),energy]
    field_simp
    ring
  obtain ⟨a,b⟩ := radial_pair ha T X
  rw [hq] at a b
  have e : √(mass T m V) ≤ 4*T*z := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,(mass_bound ha T V (radial_free ha h).2.2.1).trans ?_⟩
    have v : pair T m V V ≤ 2*(T*(z^2-1)+1) := b
    nlinarith [mul_nonneg (show 0 ≤ (T:ℝ)^2-T by nlinarith) (sq_nonneg z),
      mul_nonneg ht'.le (sq_nonneg z)]
  have d : T*z/3 ≤ weight T m X * pair T m X V := by
    change _ ≤ 1/z * _
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hp]
    change _ ≤ pair T m X V at a
    nlinarith [mul_nonneg ht'.le (show 0 ≤ z^2-6 by nlinarith)]
  have r := radial_work hm T X
  change _ ≤ _ * work T m X V at r
  change √(mass T m V)/1000000 < |variation T m X V|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  unfold variation
  nlinarith [mul_le_mul_of_nonneg_left hz ht'.le]

/-- A feasible direction witnesses a lower bound everywhere on the hidden
hyperplane. The 'mass' overcounts its squared norm, including ghost rows. -/
theorem directional_margin (hT : 0 < T) (hm : 2 ≤ m) (h : Admissible T m X)
    (last : X T 0 = 0) :
    ∃ V : Net, Free T m V ∧ √(mass T m V)/1000000 <
      T * |deriv (fun u => psi T m (line X V u)) 0| := by
  have ht : (0:ℝ) < T := by positivity
  have ha : 0 < m := by omega
  have e (V : Net) : T * |deriv (fun u => psi T m (line X V u)) 0| =
      |variation T m X V| := by
    rw [(psi_deriv T ha X V).deriv,abs_div,abs_of_pos ht,mul_div_cancel₀ _ ht.ne']
  rcases le_or_gt 1000 (√(1+energy T m X)) with high|low
  · exact ⟨_,radial_free ha h,by rw [e]; exact radial_margin hT hm h high⟩
  obtain ⟨hr,hr'⟩ := weight_bounds T m X
  have hp : (1:ℝ)/1000 < weight T m X := by
    apply one_div_lt_one_div_of_lt _ low
    have := energy_nonneg T m X
    positivity
  obtain ⟨i,hi,v⟩ := obstruction (t:=endpoints X) hT (by exact_mod_cast hm : (2:ℝ) ≤ m)
    hr hr' h.2.2.1 h.2.2.2 last
  refine ⟨_,hat_free ha hi,?_⟩
  rw [e,variation_hat ha h.1 hi]
  have u : √(mass T m (hat m i)) ≤ 3 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith [hat_mass ha hi]⟩
  linarith

end HigherOrderBilevel.Initialized
