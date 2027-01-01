import HigherOrderBilevel.BaseBounds
import HigherOrderBilevel.ResponseBounds

/-! Product estimates and joint derivative bounds for the scalar correction. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p k : ℕ} {A B D s : ℝ}

theorem JetBound.mul {f g : X → ℝ} (bf : JetBound p A s f) (bg : JetBound p B s g)
    (hf : Smooth f) (hg : Smooth g) (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : 0 ≤ s) :
    JetBound p (2^p*A*B) s (fun x => f x*g x) := by
  intro k hk x
  apply (norm_iteratedFDeriv_mul_le hf hg x (finite_order k)).trans
  calc
    _ ≤ ∑ i ∈ range (k+1), (k.choose i:ℝ) * (A*B*s^k) := by
      apply sum_le_sum
      intro i hi
      have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      apply (mul_le_mul (mul_le_mul_of_nonneg_left (bf i (by omega) x) (Nat.cast_nonneg _))
        (bg (k-i) (by omega) x) (norm_nonneg _) (by positivity)).trans
      rw [show s^k = s^i*s^(k-i) from (by rw [← pow_add,Nat.add_sub_of_le h])]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      rw [← mul_assoc,← mul_assoc]
      gcongr; norm_num

def vecP (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Point E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))
def realP (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Point E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))
theorem vec_le (z : Point E) : ‖vecP E z‖ ≤ ‖z‖ :=
  (le_max_left ‖z.2.1‖ ‖z.2.2‖).trans (le_max_right _ _)
theorem real_le (z : Point E) : ‖realP E z‖ ≤ ‖z‖ :=
  (le_max_right ‖z.2.1‖ ‖z.2.2‖).trans (le_max_right _ _)

def extra (D : ℝ) (a : E → ℝ) : DataFn E := fun z => correction D (a z.2.1) z.2.2
def halfSq (z : Point E) := (1/2:ℝ)*z.2.2^2

theorem half_bound (hk : 2 ≤ k) (x : Point E) : dn k halfSq x ≤ 4 := by
  have u : Smooth (halfSq (E:=E)) := by unfold Smooth halfSq; fun_prop
  have b : Along (halfSq (E:=E)) halfSq := by
    intro z v
    simp only [Function.comp_def,halfSq]
    apply QLine.mul
    apply QLine.square
    intro t
    simp [ray]
  have a : ∀ v : Point E, |halfSq v| ≤ 1*‖v‖^2 := by
    intro v
    rw [halfSq,abs_of_nonneg (by positivity)]
    have e : ‖v.2.2‖ ≤ ‖v‖ := real_le v
    have c := pow_le_pow_left₀ (norm_nonneg _) e 2
    rw [Real.norm_eq_abs,sq_abs] at c
    linarith [sq_nonneg v.2.2]
  simpa using b.bound u zero_le_one a hk x

theorem extra_smooth {a : E → ℝ} (ha : Smooth a) (D : ℝ) : Smooth (extra D a) := by
  have c : ContDiff ℝ ∞ (fun z : Point E => a z.2.1) := ha.comp (vecP E).contDiff
  have d : ContDiff ℝ ∞ (fun z : Point E => squash D z.2.2) := (squash_smooth D).comp (realP E).contDiff
  unfold Smooth extra correction
  fun_prop

def extraBound (p : ℕ) (A B : ℝ) := 4+2^p*A*A+2^p*B*A

theorem extra_bound {a : E → ℝ} (ha : Smooth a) (ba : JetBound p A s a)
    (bq : BoundedJets (squash D) p B) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 1 ≤ s)
    (hk : 2 ≤ k) (hp : k ≤ p) (x : Point E) :
    dn k (extra D a) x ≤ extraBound p A B * s^k := by
  let f := a ∘ vecP E
  let g := squash D ∘ realP E
  have sp : 0 ≤ s := by linarith
  have hf : Smooth f := ha.comp (vecP E).contDiff
  have hg : Smooth g := (squash_smooth D).comp (realP E).contDiff
  have bf : JetBound p A s f := fun i hi y =>
    (dn_comp ha (vecP E) vec_le i y).trans (ba i hi _)
  have bg : JetBound p B s g := fun i hi y =>
    (dn_comp (squash_smooth _) (realP E) real_le i y).trans
      ((bq i hi _).trans (le_mul_of_one_le_right hB (one_le_pow₀ hs)))
  have e : extra D a = fun y => halfSq y + (1/2:ℝ)*(f y*f y) - g y*f y := by
    funext y
    change (y.2.2^2+f y^2)/2-g y*f y = 1/2*y.2.2^2+1/2*(f y*f y)-g y*f y
    ring
  have u : Smooth (halfSq (E:=E)) := by unfold Smooth halfSq; fun_prop
  have v : Smooth (fun y => (1/2:ℝ)*(f y*f y)) := contDiff_const.mul (hf.mul hf)
  rw [e]
  apply (dn_sub (u.add v) (hg.mul hf) _ _).trans
  apply (add_le_add (dn_add u v _ _) ((bg.mul bf hg hf hB hA sp) k hp x)).trans
  rw [dn_scale (hf.mul hf),abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have r := (bf.mul bf hf hf hA hA sp) k hp x
  have t := one_le_pow₀ (n:=k) hs
  have o : 0 ≤ 2^p*A*A*s^k := by positivity
  unfold extraBound
  linarith [half_bound hk x]

end HigherOrderBilevel.Initialized
