import HigherOrderBilevel.Membership

/-! All the natural logarithmic losses, including dimension. -/
noncomputable section
open Filter Real
namespace HigherOrderBilevel.Initialized

def logs (d : ℕ) (κ ε : ℝ) := 1 + log κ + log (1/ε) + log d
def allowance (B : ℝ) (r d : ℕ) (κ ε : ℝ) :=
  ⌈B * (logs d κ ε)^r * proposed κ ε⌉₊

theorem dim_upper {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    dimension n m ≤ 10*n^2*m^6 := by
  have e : m+1 ≤ 2*m := by omega
  have a : 1 ≤ n^2*m^6 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ 4*(lengthT n m*m*(2*m))+2 := by unfold dimension; gcongr
    _ = 8*(n^2*m^6)+2 := by unfold lengthT; ring
    _ ≤ 10*n^2*m^6 := by rw [mul_assoc 10]; omega

def logFactor (p : ℕ) (C : ℝ) := 1+log C+log 1000000+log 10+3+9*p

theorem log_bound {n m p : ℕ} {C : ℝ} (hc : 1 ≤ C) (hn : 2 ≤ n)
    (he : m=n^p) (hl : 1 ≤ log n) :
    0 ≤ logs (dimension n m) (cond C m) (target n m) ∧
    logs (dimension n m) (cond C m) (target n m) ≤ logFactor p C * log n := by
  have cp : 0 < C := by linarith
  have np : 0 < n := by omega
  have mp : 0 < m := by rw [he]; positivity
  have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast mp
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have d1 : 1 ≤ (dimension n m:ℝ) := by exact_mod_cast (by unfold dimension; omega : 1 ≤ dimension n m)
  have dp : 0 < (dimension n m:ℝ) := by linarith
  have e : 1 / target n m = 1000000 * (n:ℝ) * m := by rw [target,one_div_one_div]
  rw [logs,e,cond]
  constructor
  · have c1 := log_nonneg (show 1 ≤ C*(m:ℝ)^2 from
      one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ m1))
    have c2 := log_nonneg (show (1:ℝ) ≤ 1000000*n*m from one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) n1) m1)
    linarith [log_nonneg d1]
  have d := log_le_log dp (show (dimension n m:ℝ) ≤ 10*(n:ℝ)^2*m^6 by
    exact_mod_cast dim_upper np mp)
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow] at d
  have u : log m = p*log n := by rw [he,Nat.cast_pow,log_pow]
  rw [log_mul cp.ne' (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),u]
  rw [u] at d
  have h : 0 ≤ 1+log C+log 1000000+log 10 := by
    linarith [log_nonneg hc,log_nonneg (by norm_num : (1:ℝ) ≤ 1000000),
      log_nonneg (by norm_num : (1:ℝ) ≤ 10)]
  unfold logFactor
  push_cast at d ⊢
  linarith [le_mul_of_one_le_right h hl]

theorem log_allowance {p : ℕ} (hp : 3 ≤ p) {B C : ℝ} (hb : 0 < B) (hc : 1 ≤ C)
    (r : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m = n^p →
      allowance B r (dimension n m) (cond C m) (target n m) ≤ cost (lengthT n m) m := by
  have cp : 0 < C := by linarith
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [dominates_logs cp (B*(logFactor p C)^r) r,
    eventually_ge_atTop 2,l.eventually (eventually_ge_atTop 1)] with n a hn hl
  intro m he
  have hm : 2 ≤ m := he.symm ▸ (hn.trans (Nat.le_self_pow (by omega) n))
  have np : 0 < n := by omega
  have mp : 0 < m := by omega
  obtain ⟨z,u⟩ := log_bound hc hn he hl
  apply Nat.ceil_le.mpr
  apply le_trans _ (a m hm).le
  have b : 0 ≤ proposed (cond C m) (target n m) := by unfold proposed cond target; positivity
  apply mul_le_mul_of_nonneg_right _ b
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z u r) hb.le

end HigherOrderBilevel.Initialized
