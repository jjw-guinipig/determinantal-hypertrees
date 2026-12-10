import Hypertrees.Manuscript.Model
import Hypertrees.DenseProjectionGap

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

/-- Extend a cycle on d+1 vertices by its star expansion on the same vertices of a larger simplex. -/
def includeCycle {d n : ℕ} (h : d ≤ n) (z : CycleLattice (d+1)) : CycleLattice (n+1) :=
  ∑ e : Edge d, (CycleLattice.starCoordinates d z e) •
    CycleLattice.triangle 0 (Fin.castLE h e.val.1).succ (Fin.castLE h e.val.2).succ

theorem includeCycle_self {d : ℕ} (z : CycleLattice (d+1)) :
    includeCycle (le_refl d) z = z := (CycleLattice.star_expansion z).symm

def primaryCycleClass {n : ℕ} (p : ℕ) [Fact p.Prime] (T : Hypertree n)
    (z : CycleLattice (n+1)) : T.PrimaryHomology p :=
  PrimaryComponent.projection T.Homology p (QuotientAddGroup.mk' (boundarySubgroup
    (T.faces : Set (Triangle (n+1)))) z)

def killingMoment {d k : ℕ} (p : ℕ) [Fact p.Prime] (z : Fin k → CycleLattice (d+1))
    (G : Type*) [AddCommGroup G] [Fintype G] (m : ℕ) : ℝ :=
  (Hypertree.law (d+m)).expect fun T =>
    (Nat.card {φ : Surjection (T.PrimaryHomology p) G //
      ∀ i, φ.val (primaryCycleClass p T (includeCycle (show d ≤ d+m by omega) (z i))) = 0} : ℝ)

/-- Target of Proposition 3.1. The cycles and their finite supporting simplex precede the limit. -/
def FixedCycleMoments (p : ℕ) [Fact p.Prime] : Prop :=
  Odd p → ∀ (d k : ℕ) (z : Fin k → CycleLattice (d+1)),
    FullColumnRank (fun i (e : Edge (d+1)) => (↑((z i).val e.val.1 e.val.2) : ZMod p)) →
    ∀ (G : Type) [AddCommGroup G] [Fintype G], IsAddPGroup p G →
      Tendsto (killingMoment p z G) atTop (𝓝 (((Fintype.card G : ℝ)^k)⁻¹))

/-- Proposition 3.1 for the empty family of fixed cycles. -/
theorem killingMoment_empty {d p : ℕ} [Fact p.Prime] (hp : Odd p)
    (z : Fin 0 → CycleLattice (d+1)) (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : IsAddPGroup p G) : Tendsto (killingMoment p z G) atTop (𝓝 1) := by
  have h := Hypertree.unit_moment_limit_of_marked
    (fun C => Hypertree.propositionC hp C.isAddPGroup) G hG
  have hs : Tendsto (fun m : ℕ => d+m) atTop atTop := by
    simpa only [Nat.add_comm _ d] using tendsto_add_atTop_nat d
  apply (h.comp hs).congr
  intro m
  change (Hypertree.law (d+m)).expect _ = _
  unfold killingMoment
  apply congrArg (FiniteLaw.expect _)
  funext T
  let P := fun φ : Surjection (T.PrimaryHomology p) G =>
    ∀ i, φ.val (primaryCycleClass p T (includeCycle (show d ≤ d+m by omega) (z i))) = 0
  let e : {φ // P φ} ≃ Surjection (T.PrimaryHomology p) G :=
    { toFun := Subtype.val, invFun := fun φ => ⟨φ, fun i => Fin.elim0 i⟩,
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => rfl }
  exact_mod_cast Nat.card_congr e.symm

/-- The quantitative target of Lemma 3.3, with n+1 actual vertices. -/
def SmallSupportEstimate (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  1 < Fintype.card G → Odd (Fintype.card G) →
    ∃ c ρ C : ℝ, 0 < c ∧ 0 < ρ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℕ, 0 < s → (s : ℝ) ≤ ρ * ((n+1 : ℕ) : ℝ)^2 →
        CochainRealized.supportMass s n G ≤
          C * min 1 (((s : ℝ) / (n+1 : ℕ))^2) * Real.exp (-c * s)

/-- Lemma 3.3 of the reference manuscript. -/
theorem smallSupportEstimate (G : Type*) [AddCommGroup G] [Fintype G] :
    SmallSupportEstimate G := by
  intro _ hodd
  obtain ⟨ρ,hρ,C,hC,h⟩ := SupportPlacement.exists_supportMass_quadratic (G := G) hodd
  exact ⟨1/16,ρ,C,by norm_num,hρ,hC,h⟩

/-- The finite character-operator argument applies at p = 3 as well.
The hypotheses are symmetry and the convolution fixed-point identity. -/
theorem hermitian_projection_of_fixed_point {n : ℕ} [NeZero n]
    {G : Type*} [AddCommGroup G] [Fintype G] (W : FiniteCochainKernel n G)
    (hS : W.Symmetric) (hW : W = FiniteCochainKernel.square W) (χ : AddChar G ℂ) :
    (FiniteCochainKernel.characterMatrix W χ).IsHermitian ∧
      FiniteCochainKernel.characterMatrix W χ ^ 2 = FiniteCochainKernel.characterMatrix W χ :=
  ⟨FiniteCochainKernel.characterMatrix_isHermitian W hS χ,
    FiniteCochainKernel.characterMatrix_idempotent_of_entropy_zero W
      ((FiniteCochainKernel.relativeEntropy_eq_zero_iff W).mpr hW) χ⟩

end Hypertrees.Manuscript
