import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Two independent buyers per block suffice for a lower bound. The first buyer is
deterministic. The second draws a fresh uniform type in every block. -/
noncomputable section
open Finset
namespace XosStatic

variable {I Ω : Type}

/-- On a finite ground set the clauses can be indexed by the bundles they support. -/
def XOS (v : Finset I → ℝ) : Prop :=
  ∃ a : Finset I → I → ℝ, (∀ S i, 0 ≤ a S i) ∧
    (∀ S T, ∑ i ∈ T, a S i ≤ v T) ∧ (∀ S, ∑ i ∈ S, a S i = v S)

theorem xos_of_support {v : Finset I → ℝ}
    (h : ∀ S, ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧
      (∀ T : Finset I, ∑ i ∈ T, a i ≤ v T) ∧ ∑ i ∈ S, a i = v S) : XOS v := by
  choose a ha using h
  exact ⟨a, fun S => (ha S).1, fun S => (ha S).2.1, fun S => (ha S).2.2⟩

theorem XOS.max {u v : Finset I → ℝ} (hu : XOS u) (hv : XOS v) :
    XOS (fun S => max (u S) (v S)) := by
  obtain ⟨a, ha, ua, ea⟩ := hu
  obtain ⟨b, hb, vb, eb⟩ := hv
  apply xos_of_support
  intro S
  rcases le_total (v S) (u S) with h|h
  · exact ⟨a S, ha S, fun T => le_max_of_le_left (ua S T), (ea S).trans (max_eq_left h).symm⟩
  · exact ⟨b S, hb S, fun T => le_max_of_le_right (vb S T), (eb S).trans (max_eq_right h).symm⟩

def Demand (v : Finset I → ℝ) (p : I → ℝ) (A T : Finset I) : Prop :=
  T ⊆ A ∧ ∀ S ⊆ A, v S - ∑ i ∈ S, p i ≤ v T - ∑ i ∈ T, p i

theorem demand_exists (v : Finset I → ℝ) (p : I → ℝ) (A : Finset I) :
    ∃ T, Demand v p A T := by
  obtain ⟨T, hT, hm⟩ := exists_max_image A.powerset (fun S => v S - ∑ i ∈ S, p i)
    ⟨∅, mem_powerset.mpr (empty_subset A)⟩
  exact ⟨T, mem_powerset.mp hT, fun S h => hm S (mem_powerset.mpr h)⟩

structure Auction (I Ω : Type) where
  first : Finset I → ℝ
  second : Ω → Finset I → ℝ

def Auction.IsXOS (G : Auction I Ω) : Prop := XOS G.first ∧ ∀ z, XOS (G.second z)

variable [Fintype Ω]

def avg (f : Ω → ℝ) : ℝ := (∑ z, f z) / (Fintype.card Ω : ℝ)

theorem avg_mono {f g : Ω → ℝ} (h : ∀ z, f z ≤ g z) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun z _ => h z) (by positivity)

theorem avg_add (f g : Ω → ℝ) : avg (fun z => f z + g z) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul (c : ℝ) (f : Ω → ℝ) : avg (fun z => c * f z) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hp.ne']

theorem avg_le [Nonempty Ω] {c : ℝ} {f : Ω → ℝ} (h : ∀ z, f z ≤ c) : avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const c)

variable [DecidableEq I]

/-- Attainable expected welfare. The first purchase precedes the type draw.
Each branch can use its own continuation, always at the original prices.
This encodes arbitrary history-dependent online tie breaking. -/
def Runs (G : Auction I Ω) (p : I → ℝ) : ℕ → Finset I → ℝ → Prop :=
  Nat.rec (motive := fun _ => Finset I → ℝ → Prop)
    (fun _ w => w = 0)
    (fun _ tail A w => ∃ (L : Finset I) (H : Ω → Finset I) (W : Ω → ℝ),
      Demand G.first p A L ∧
      (∀ z, Demand (G.second z) p (A \ L) (H z)) ∧
      (∀ z, tail ((A \ L) \ H z) (W z)) ∧
      w = avg (fun z => G.first L + G.second z (H z) + W z))

theorem runs_zero {G : Auction I Ω} {p : I → ℝ} {A : Finset I} {w : ℝ} :
    Runs G p 0 A w ↔ w = 0 := Iff.rfl

theorem runs_succ {G : Auction I Ω} {p : I → ℝ} {A : Finset I} {w : ℝ} {t : ℕ} :
    Runs G p (t+1) A w ↔ ∃ (L : Finset I) (H : Ω → Finset I) (W : Ω → ℝ),
      Demand G.first p A L ∧
      (∀ z, Demand (G.second z) p (A \ L) (H z)) ∧
      (∀ z, Runs G p t ((A \ L) \ H z) (W z)) ∧
      w = avg (fun z => G.first L + G.second z (H z) + W z) := Iff.rfl

theorem runs_exist (G : Auction I Ω) (p : I → ℝ) (t : ℕ) (A : Finset I) :
    ∃ w, Runs G p t A w := by
  induction t generalizing A with
  | zero => exact ⟨0, by rw [runs_zero]⟩
  | succ t ih =>
    obtain ⟨L, hL⟩ := demand_exists G.first p A
    choose H hH using fun z => demand_exists (G.second z) p (A \ L)
    choose W hW using fun z => ih ((A \ L) \ H z)
    exact ⟨_, by rw [runs_succ]; exact ⟨L, H, W, hL, hH, hW, rfl⟩⟩

variable [Fintype I]

def feasible (I : Type) [Fintype I] [DecidableEq I] : Finset (Finset I × Finset I) :=
  univ.filter fun P => Disjoint P.1 P.2

theorem feasible_nonempty : (feasible I).Nonempty :=
  ⟨(∅, ∅), by simp [feasible]⟩

/-- Expected maximum over all disjoint allocations in one fresh block. -/
def opt (G : Auction I Ω) : ℝ :=
  avg fun z => (feasible I).sup' feasible_nonempty fun P => G.first P.1 + G.second z P.2

theorem le_opt [Nonempty Ω] {G : Auction I Ω} {b : ℝ}
    (h : ∀ z, b ≤ G.first ∅ + G.second z univ) : b ≤ opt G := by
  calc
    b = avg (fun _ : Ω => b) := (avg_const b).symm
    _ ≤ opt G := avg_mono fun z => (h z).trans
      (le_sup' (fun P => G.first P.1 + G.second z P.2)
        (show (∅, univ) ∈ feasible I by simp [feasible]))

end XosStatic
