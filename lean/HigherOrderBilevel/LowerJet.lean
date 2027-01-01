import HigherOrderBilevel.Visible

noncomputable section
open scoped RealInnerProductSpace ContDiff
open Finset Real
namespace HigherOrderBilevel.Initialized
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expansion used to answer queries before the whole frame has been fixed. -/
def remainder (T m : ℕ) (W : Family E) (u : E) :=
  ‖u‖^2 - ∑ a ∈ slots T m, read W u a ^ 2

def oracleG (T m : ℕ) (W : Family E) (L D δ : ℝ) : DataFn E := fun p =>
  ((remainder T m W p.2.1 / (m:ℝ)^2 +
    ∑ a ∈ cells T m,
      ((read W p.2.1 (a,0) - rhs m W p.1 a)^2 / (m:ℝ)^2 + bridge m W p.2.1 a)) -
    (∑ a ∈ cells T m, (rhs m W p.1 a)^2) / (m:ℝ)^2)/2 +
      δ/(m:ℝ)^2 * correction D (alpha T m W L p.2.1) p.2.2

variable {T m k : ℕ} {W V : Family E} {z : Point E}

theorem Ortho.remainder_eq (h : Ortho T m W) (u : E) :
    remainder T m W u = ‖off T m W u‖^2 := by
  let y := assemble T m W (read W u)
  have a : ⟪y,u⟫ = ∑ a ∈ slots T m, read W u a ^ 2 := by
    unfold y assemble
    rw [sum_inner]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_left,pow_two]; rfl
  have b : ‖y‖^2 = ∑ a ∈ slots T m, read W u a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold y assemble
    rw [sum_inner]
    apply sum_congr rfl
    intro i hi
    rw [real_inner_smul_left,pow_two]
    exact congrArg (read W u i * ·) (h.read_assemble (read W u) hi)
  change ‖u‖^2 - _ = ‖u-y‖^2
  rw [norm_sub_sq_real,real_inner_comm y u,a,b]
  ring

theorem Ortho.G_eq (h : Ortho T m W) (L D δ : ℝ) :
    oracleG T m W L D δ = G T m W L D δ := by
  funext p
  rw [oracleG,h.remainder_eq]
  rfl

theorem Prefix.lower_same (h : Prefix T m k z W V) (hm : 2 ≤ m) (L D δ : ℝ) :
    Same z (oracleG T m W L D δ) (oracleG T m V L D δ) := by
  have a (i : Cell) (hi : i ∈ cells T m) : (i,0) ∈ slots T m :=
    mem_product.mpr ⟨hi,mem_range.mpr (by omega)⟩
  have r : Same z (fun p => remainder T m W p.2.1) (fun p => remainder T m V p.2.1) := by
    unfold remainder
    apply Same.sub
    · apply Same.refl; apply DifferentiableAt.norm_sq ℝ; fun_prop
    · apply Same.sum; exact fun i hi => (h.uwire hi).sq
  have b (i : Cell) (hi : i ∈ cells T m) : Same z (fun p => bridge m W p.2.1 i)
      (fun p => bridge m V p.2.1 i) := by
    unfold bridge weighted
    apply Same.div; apply Same.sum
    intro l hl
    rw [mem_range] at hl
    have A := h.uwire (a:=(i,l+1)) (mem_product.mpr ⟨hi,mem_range.mpr (by omega)⟩)
    have B := h.uwire (a:=(i,l)) (mem_product.mpr ⟨hi,mem_range.mpr (by omega)⟩)
    exact (A.factor _).edge (B.factor _) (by unfold rank; dsimp; omega) (by unfold rank; dsimp; omega)
  have c : Same z (fun p => correction D (alpha T m W L p.2.1) p.2.2)
      (fun p => correction D (alpha T m V L p.2.1) p.2.2) := by
    have w := h.alpha_same hm L
    have s : Same z (fun p => squash D p.2.2) (fun p => squash D p.2.2) := by
      apply Same.refl
      have hc := clip_smooth.differentiable (by simp)
      unfold squash; fun_prop
    unfold correction
    refine Same.sub (Same.div (Same.add (Same.refl ?_) w.sq) _) (s.mul w)
    fun_prop
  unfold oracleG
  apply Same.add _ ((Same.const _ _).mul c)
  apply Same.div; apply Same.sub
  · apply Same.add (r.div _)
    apply Same.sum
    intro i hi
    exact (((h.uwire (a i hi)).edge ((h.xwire (a i hi)).factor (m^2:ℝ))
      (by omega) (by omega)).div _).add (b i hi)
  · apply Same.div; apply Same.sum
    intro i hi
    exact ((h.xwire (a i hi)).factor (m^2:ℝ)).sq

theorem oracleG_smooth (T m : ℕ) (W : Family E) (L D δ : ℝ) :
    ContDiff ℝ ∞ (oracleG T m W L D δ) := by
  have x (a) : ContDiff ℝ ∞ (fun p : Point E => read W p.1 a) :=
    (innerSL ℝ (W a)).contDiff.comp contDiff_fst
  have y (a) : ContDiff ℝ ∞ (fun p : Point E => read W p.2.1 a) :=
    (innerSL ℝ (W a)).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have r : ContDiff ℝ ∞ (fun p : Point E => remainder T m W p.2.1) := by
    unfold remainder
    apply ContDiff.sub
    · apply ContDiff.norm_sq ℝ; fun_prop
    · fun_prop
  have c := clip_smooth
  have n (i) : ContDiff ℝ ∞ (fun p : Point E => nodes T (axes W 0) L p.2.1 i) :=
    (nodes_smooth _ _ _ i).comp (contDiff_fst.comp contDiff_snd)
  have b : ContDiff ℝ ∞ (fun p : Point E => alpha T m W L p.2.1) := by
    unfold alpha cap meanP potential poly
    fun_prop
  unfold oracleG rhs bridge weighted correction squash
  fun_prop

end HigherOrderBilevel.Initialized
