import HigherOrderBilevel.Differentials

/-! Algebraic certificates for functions that are quadratic on every line. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset Real
namespace HigherOrderBilevel.Initialized
def QLine (f : ℝ → ℝ) (a : ℝ) := ∃ b c : ℝ, ∀ t, f t = c+b*t+a*t^2

namespace QLine
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem add (u : QLine f a) (v : QLine g b) : QLine (fun t => f t + g t) (a+b) := by
  obtain ⟨r,s,h⟩ := u
  obtain ⟨r',s',k⟩ := v
  exact ⟨r+r',s+s',fun t => by dsimp only; rw [h,k]; ring⟩

theorem sub (u : QLine f a) (v : QLine g b) : QLine (fun t => f t - g t) (a-b) := by
  obtain ⟨r,s,h⟩ := u
  obtain ⟨r',s',k⟩ := v
  exact ⟨r-r',s-s',fun t => by dsimp only; rw [h,k]; ring⟩

theorem div (u : QLine f a) (c : ℝ) : QLine (fun t => f t / c) (a/c) := by
  obtain ⟨r,s,h⟩ := u
  exact ⟨r/c,s/c,fun t => by dsimp only; rw [h]; ring⟩

theorem mul (u : QLine f a) (c : ℝ) : QLine (fun t => c * f t) (c*a) := by
  obtain ⟨r,s,h⟩ := u
  exact ⟨c*r,c*s,fun t => by dsimp only; rw [h]; ring⟩

theorem sum {ι : Type} {s : Finset ι} {F : ι → ℝ → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, QLine (F i) (A i)) :
    QLine (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  classical
  choose! r c e using h
  refine ⟨∑ i ∈ s, r i,∑ i ∈ s, c i,fun t => ?_⟩
  rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i hi => e i hi t

theorem square (u : ∀ t, f t = f 0 + t*a) : QLine (fun t => f t ^ 2) (a^2) := by
  exact ⟨2*f 0*a,f 0^2,fun t => by dsimp only; rw [u t]; ring⟩

theorem product (u : ∀ t, f t = f 0 + t*a) (v : ∀ t, g t = g 0 + t*b) :
    QLine (fun t => f t * g t) (a*b) := by
  exact ⟨f 0*b+g 0*a,f 0*g 0,fun t => by dsimp only; rw [u t,v t]; ring⟩

theorem second (u : QLine f a) (t : ℝ) : deriv (deriv f) t = 2*a := by
  obtain ⟨r,s,h⟩ := u
  have eq : f = fun x => s+r*x+a*x^2 := funext h
  have e : deriv f = fun t => r+2*a*t := by
    rw [eq]
    funext x
    have j := hasDerivAt_id' x
    apply ((((j.const_mul r).const_add s).add ((j.pow 2).const_mul a)).deriv).trans
    norm_num; ring
  rw [e,(((hasDerivAt_id' t).const_mul (2*a)).const_add r).deriv,mul_one]
end QLine

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f q : X → ℝ} {M : ℝ}
def Along (f q : X → ℝ) := ∀ x v, QLine (f ∘ ray x v) (q v)

theorem Along.diagonal (h : Along f q) (hf : Smooth f) (x v : X) :
    Hess f x v v = 2*q v := by
  have e := (h x v).second 0
  rw [second_ray hf] at e
  simpa [ray] using e

theorem polarization (hf : Smooth f) (x v w : X) :
    4*Hess f x v w = Hess f x (v+w) (v+w) - Hess f x (v-w) (v-w) := by
  simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    hess_symm hf x w v]
  ring

theorem Along.constant (h : Along f q) (hf : Smooth f) : Hess f = fun _ => Hess f 0 := by
  funext x
  ext v w
  have e := polarization hf x v w
  have b := polarization hf 0 v w
  simp only [h.diagonal hf] at e b
  linarith

theorem Along.vanish (h : Along f q) (hf : Smooth f) {k : ℕ} (hk : 2 < k) (x : X) :
    dn k f x = 0 := by
  obtain ⟨a,rfl⟩ : ∃ a, k=a+1+1 := ⟨k-2,by omega⟩
  have c := h.constant hf
  unfold Hess at c
  rw [dn,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,c,
    iteratedFDeriv_const_of_ne (by omega : a ≠ 0)]
  simp

theorem Along.bound (h : Along f q) (hf : Smooth f) (hm : 0 ≤ M)
    (b : ∀ v, |q v| ≤ M*‖v‖^2) {k : ℕ} (hk : 2 ≤ k) (x : X) : dn k f x ≤ 4*M := by
  rcases eq_or_lt_of_le hk with rfl|e
  · rw [dn_second]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro w hw
    have c (a : X) (ha : ‖a‖ ≤ 2) : |q a| ≤ M*2^2 :=
      (b a).trans (by gcongr)
    have u := abs_le.mp (c (v+w) (by linarith [norm_add_le v w]))
    have t := abs_le.mp (c (v-w) (by linarith [norm_sub_le v w]))
    have p := polarization hf x v w
    rw [h.diagonal hf,h.diagonal hf] at p
    rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith
  rw [h.vanish hf e]; positivity

end HigherOrderBilevel.Initialized
