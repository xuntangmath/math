import SplittingStability.Obstruction

/-! The same example in the coordinates used for the energy proof.
Here the transpose condition holds and the method is nonexpansive.
The obstruction to averagedness persists. -/
noncomputable section
open Matrix Filter
namespace SplittingStability

def M₀ : Input := !![-5,1; 4,2; 1,-3]
def V₀ : Update := (1/14 : ℝ) • M₀ᵀ

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem aligned_evaluation (P : Problem H) (z : State H) :
    evaluate M₀ V₀ P z = ⟨P.x z, P.y z, P.t z, P.step z⟩ := by
  have h₁ : inputRow M₀ 0 z = w₁ z := by
    change (-5 : ℝ) • z.1 + (1 : ℝ) • z.2 = _
    rw [one_smul]; rfl
  have h₂ : inputRow M₀ 1 z = w₂ z := rfl
  have h₃ : inputRow M₀ 2 z = w₃ z := by
    change (1 : ℝ) • z.1 + (-3 : ℝ) • z.2 = z.1 - (3 : ℝ) • z.2
    module
  have hd : updateRow V₀ 0 (P.x z) (P.y z) (P.t z) = P.d z := by
    change ((1/14 : ℝ) * -5) • P.x z + ((1/14 : ℝ) * 4) • P.y z +
      ((1/14 : ℝ) * 1) • P.t z = _
    rw [Problem.d]; module
  have hg : updateRow V₀ 1 (P.x z) (P.y z) (P.t z) = P.g z := by
    change ((1/14 : ℝ) * 1) • P.x z + ((1/14 : ℝ) * 2) • P.y z +
      ((1/14 : ℝ) * -3) • P.t z = _
    rw [Problem.g]; module
  unfold evaluate
  rw [h₁,h₂,h₃]
  change Evaluation.mk (P.x z) (P.y z) (P.t z)
    (z.1 - updateRow V₀ 0 (P.x z) (P.y z) (P.t z),
     z.2 - updateRow V₀ 1 (P.x z) (P.y z) (P.t z)) = _
  rw [hd,hg]
  rfl

theorem aligned_step (P : Problem H) (z : State H) : T M₀ V₀ P z = P.step z := by
  rw [T,aligned_evaluation]

theorem conjugate (P : Problem H) (z : State H) :
    T M V P (encode z) = encode (T M₀ V₀ P z) := by rw [T_encode,aligned_step]

theorem aligned_nonexpansive (P : Problem H) (z v : State H) :
    energy (T M₀ V₀ P z) (T M₀ V₀ P v) ≤ energy z v := by
  rw [aligned_step,aligned_step]
  exact P.nonexp z v

theorem aligned_encoding (P : Problem H) : Encoding M₀ V₀ P := by
  intro q
  simp only [aligned_step,aligned_evaluation]
  constructor
  · exact P.fixed_of_solution
  · rintro ⟨z,hz,rfl⟩
    exact P.solution_of_fixed hz

theorem aligned_convergence [CompleteSpace H] (P : Problem H) (sol : ∃ q, P.Solves q)
    (z : State H) : Converges M₀ V₀ P z := by
  obtain ⟨v,hv,hsol,hw,hx,hy,ht⟩ := P.convergence z sol
  have he : T M₀ V₀ P = P.step := funext (aligned_step P)
  unfold Converges
  simp only [he,aligned_evaluation]
  exact ⟨v,P.t v,hv,rfl,hsol,hw,hx,hy,ht⟩

end

def decoder : State ℝ →ₗ[ℝ] State ℝ where
  toFun := decode
  map_add' x y := by
    apply Prod.ext <;> simp only [decode,Prod.fst_add,Prod.snd_add] <;> module
  map_smul' c x := by
    apply Prod.ext <;> simp only [decode,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply] <;> module

theorem decoder_injective : Function.Injective decoder :=
  (show Function.LeftInverse encode decoder from encode_decode).injective

theorem aligned_not_averaged {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Forward ℝ) (hf : ∀ w ≤ 1, F.C w = 0) (L : State ℝ →ₗ[ℝ] E)
    (hinj : Function.Injective L) : ¬ AveragedIn L (T M₀ V₀ (witness F)) := by
  rintro ⟨α,h₀,h₁,N,hn,hs⟩
  apply no_average F hf (L.comp decoder) (hinj.comp decoder_injective)
  refine ⟨α,h₀,h₁,fun x => encode (N (decode x)),?_,?_⟩
  · intro x y
    simp only [LinearMap.comp_apply,map_sub]
    change ‖L (decode (encode (N (decode x)))) - L (decode (encode (N (decode y))))‖ ≤
      ‖L (decode x) - L (decode y)‖
    simpa only [decode_encode,map_sub] using hn (decode x) (decode y)
  · intro x
    apply decoder_injective
    rw [map_add,map_smul,map_smul]
    change decode (T M V (witness F) x) =
      (1-α) • decode x + α • decode (encode (N (decode x)))
    rw [decode_encode, ← hs]
    have h := congrArg decode (conjugate (witness F) (decode x))
    simpa only [decode_encode,encode_decode] using h

/-- The original coordinates double a canonical product distance. -/
theorem canonical_expansion (F : Forward ℝ) (hf : ∀ w ≤ 1, F.C w = 0) :
    let S := T M V (witness F)
    energy (S (1,0)) (S (0,0)) = 4 * energy ((1,0) : State ℝ) (0,0) := by
  have he := (two_differences F hf).1
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at h₁ h₂
  dsimp only [energy]
  rw [h₁,h₂]
  norm_num

end SplittingStability
