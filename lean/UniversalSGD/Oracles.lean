import UniversalSGD.Quadratic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Two oracle laws

The shared law draws r ± 1 with equal probabilities. On a rare call the
second oracle replaces r by r + m(d-r), with a freely chosen noise amplitude.
The replacement probability 1/m makes its unconditional mean exactly d.
-/

noncomputable section
namespace UniversalSGD

def coin (c s : ℝ) : Law :=
  .mix (1 / 2) (by constructor <;> norm_num) (.atom (c + s)) (.atom (c - s))

def shared (r : ℝ) : Law := coin r 1

def commonProb (m : ℝ) := 1 - 1 / m

theorem commonProb_mem {m : ℝ} (hm : 1 ≤ m) : commonProb m ∈ Set.Icc (0 : ℝ) 1 := by
  have hm0 : 0 < m := by linarith
  exact ⟨sub_nonneg.mpr (div_le_self zero_le_one hm), sub_le_self _ (by positivity)⟩

/-- The law at the near minimizer d. Only the scalar sample is public. -/
def contaminated (m : ℝ) (hm : 1 ≤ m) (d r b : ℝ) : Law :=
  .mix (commonProb m) (commonProb_mem hm) (shared r) (coin (r + m * (d - r)) b)

theorem coin_mean (c s : ℝ) : (coin c s).avg id = c := by
  simp only [coin, Law.avg, id_eq]
  ring

theorem coin_noise (c s d x : ℝ) :
    (coin c s).avg (fun z => (grad z x - grad d x) ^ 2) = (c - d) ^ 2 + s ^ 2 := by
  simp only [coin, Law.avg, grad]
  ring

theorem oracle_of_moments {P : Law} {d σ : ℝ} (h : P.avg id = d)
    (hv : ∀ x, P.avg (fun z => (grad z x - grad d x) ^ 2) = σ ^ 2) :
    IsOracle P d σ := by
  refine ⟨?_, ?_, hv⟩
  · intro x
    rw [← h]
    clear h hv
    induction P with
    | atom z => rfl
    | mix p hp P Q hP hQ =>
      rw [Law.avg, Law.avg, hP, hQ]
      unfold objective
      ring
  · intro x
    rw [← h]
    clear h hv
    induction P with
    | atom z => rfl
    | mix p hp P Q hP hQ =>
      rw [Law.avg, Law.avg, hP, hQ]
      unfold grad
      ring

theorem shared_oracle (r : ℝ) : IsOracle (shared r) r 1 := by
  apply oracle_of_moments (coin_mean r 1)
  intro x
  simp [coin_noise]

theorem contaminated_mean {m : ℝ} (hm : 1 ≤ m) (d r b : ℝ) :
    (contaminated m hm d r b).avg id = d := by
  have hm0 : 0 < m := by linarith
  rw [contaminated, Law.avg, shared, coin_mean, coin_mean, commonProb]
  field_simp
  ring

theorem contaminated_noise {m : ℝ} (hm : 1 ≤ m) (d r b x : ℝ) :
    (contaminated m hm d r b).avg (fun z => (grad z x - grad d x) ^ 2) =
      (m - 1) * (r - d) ^ 2 + (1 - 1 / m) + b ^ 2 / m := by
  have hm0 : 0 < m := by linarith
  rw [contaminated, Law.avg, shared, coin_noise, coin_noise, commonProb]
  field_simp
  ring

def noise (m d r : ℝ) : ℝ := √(1 + (m - 1) * (r - d) ^ 2)

theorem noise_sq {m : ℝ} (hm : 1 ≤ m) (d r : ℝ) :
    noise m d r ^ 2 = 1 + (m - 1) * (r - d) ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)))

theorem one_le_noise {m : ℝ} (hm : 1 ≤ m) (d r : ℝ) : 1 ≤ noise m d r :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)))

theorem contaminated_oracle {m : ℝ} (hm : 1 ≤ m) (d r : ℝ) :
    IsOracle (contaminated m hm d r 1) d (noise m d r) := by
  apply oracle_of_moments (contaminated_mean hm d r 1)
  intro x
  rw [contaminated_noise, noise_sq hm]
  ring

/-- Adjust only the rare branch to keep the exact same variance as the
shared oracle. Here m = 2, r = 1/2, and d may be arbitrarily small. -/
def adjusted (d : ℝ) : ℝ := √(1 - 2 * (1 / 2 - d) ^ 2)

theorem adjusted_oracle {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) :
    IsOracle (contaminated 2 (by norm_num) d (1 / 2) (adjusted d)) d 1 := by
  apply oracle_of_moments (contaminated_mean _ _ _ _)
  intro x
  have hn : 0 ≤ 1 - 2 * (1 / 2 - d) ^ 2 := by nlinarith
  rw [contaminated_noise, adjusted, Real.sq_sqrt hn]
  norm_num
  ring

end UniversalSGD
