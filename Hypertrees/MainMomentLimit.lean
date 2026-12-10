import Hypertrees.MainFiniteReductions
import Hypertrees.FiniteLawTopology
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The limiting moment reduction from Proposition C

This module proves a conditional implication with the exact marked-moment
limit as its explicit hypothesis. It does not claim Proposition C. The
conclusion concerns actual primary homology after actual random fillings,
not merely an abstract quotient variable.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees

theorem linear_lower_choose_three (n : ℕ) : n + 1 ≤ (n + 3).choose 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hc : 1 ≤ (n + 3).choose 2 := Nat.choose_pos (by omega)
    change n + 1 + 1 ≤ (n + 3 + 1).choose (2 + 1)
    rw [Nat.choose_succ_succ]
    change n + 2 ≤ (n + 3).choose 2 + (n + 3).choose 3
    omega

theorem tendsto_choose_three : Tendsto (fun n : ℕ => n.choose 3) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  refine eventually_atTop.2 ⟨b + 3, fun n hn => ?_⟩
  exact (Nat.le_succ b).trans ((linear_lower_choose_three b).trans
    (Nat.choose_le_choose 3 hn))

namespace Hypertree

variable {p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The exact statement of the marked limit for a fixed target group.
This is a proposition to be proved by the dense and exceptional estimates. -/
def MarkedLimit (hG : IsAddPGroup p G) : Prop :=
  ∀ F : FiniteLaw G → ℝ, Continuous F →
    Tendsto (fun n => (law n).expect (fun T =>
      CochainMarkedMoments.primaryMarkedSum T.faces hG F)) atTop
      (𝓝 (F (FiniteLaw.uniform : FiniteLaw G)))

/-- Starting the dimension index beyond `u+3` makes every requested draw legal.
Only a finite initial segment of the original asymptotic sequence is skipped. -/
def tailProcessLaw (u k : ℕ) : FiniteLaw (ProcessSample (k + u + 3) u) := by
  letI : Fact (3 ≤ k + u + 3) := ⟨by omega⟩
  exact processLaw u (by
    have h := linear_lower_choose_three (k + u)
    omega)

/-- Proposition C implies the desired surjection moments for the filled homology.
The limiting-distribution step still requires the separate moment theorem. -/
theorem filled_moment_limit_of_marked (hG : IsAddPGroup p G)
    (hmarked : MarkedLimit hG) (u : ℕ) :
    Tendsto (fun k => (tailProcessLaw u k).expect (fun s =>
      (Nat.card (Surjection (PrimaryPart (FirstHomology
        (s.1.filledFaces s.2 : Set (Triangle (k + u + 3 + 1)))) p) G) : ℝ)))
      atTop (𝓝 ((Fintype.card G : ℝ) ^ u)⁻¹) := by
  let N : ℕ → ℕ := fun k => k + u + 3
  have hN : Tendsto N atTop atTop := by
    simpa only [N, Nat.add_assoc] using tendsto_add_atTop_nat (u + 3)
  have hn3 (k : ℕ) : 3 ≤ N k := by dsimp [N]; omega
  let (k : ℕ) : Fact (3 ≤ N k) := ⟨hn3 k⟩
  have hdraw (k : ℕ) : u ≤ (N k).choose 3 := by
    have h := linear_lower_choose_three (k + u)
    dsimp [N]
    omega
  let x : ℕ → ℝ := fun k => (processLaw (n := N k) u (hdraw k)).expect (fun s =>
    (Nat.card (Surjection (PrimaryPart (FirstHomology
      (s.1.filledFaces s.2 : Set (Triangle (N k + 1)))) p) G) : ℝ))
  let y : ℕ → ℝ := fun k => (law (N k)).expect (fun T =>
    CochainMarkedMoments.primaryMarkedSum T.faces hG (fun ν => ν (0 : G) ^ u))
  let s : ℕ → ℝ := fun k => (law (N k)).expect (fun T =>
    (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ))
  have hs : Tendsto s atTop (𝓝 1) := by
    have h := (hmarked (fun _ => 1) continuous_const).comp hN
    simpa only [s, Function.comp_def, primaryMarkedSum_one] using h
  have hy : Tendsto y atTop (𝓝 ((Fintype.card G : ℝ) ^ u)⁻¹) := by
    have h := (hmarked (fun ν => ν (0 : G) ^ u)
      ((FiniteLaw.continuous_apply (0 : G)).pow u)).comp hN
    simpa only [y, Function.comp_def, FiniteLaw.uniform, inv_pow] using h
  have he : Tendsto (fun k => (u.choose 2 : ℝ) / ((N k).choose 3 : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (u.choose 2 : ℝ)).comp
      (tendsto_choose_three.comp hN)
  have herr : Tendsto (fun k => (u.choose 2 : ℝ) / ((N k).choose 3 : ℝ) * s k)
      atTop (𝓝 0) := by simpa using he.mul hs
  have hbound (k : ℕ) : |x k - y k| ≤
      (u.choose 2 : ℝ) / ((N k).choose 3 : ℝ) * s k :=
    process_moment_error hG u (hdraw k)
  have habs : Tendsto (fun k => |x k - y k|) atTop (𝓝 0) :=
    squeeze_zero (fun k => abs_nonneg (x k - y k)) hbound herr
  have hdiff : Tendsto (fun k => x k - y k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [Real.norm_eq_abs] using habs
  have hx := hdiff.add hy
  simpa only [sub_add_cancel, zero_add, x, N, tailProcessLaw] using hx

end Hypertree
end Hypertrees
