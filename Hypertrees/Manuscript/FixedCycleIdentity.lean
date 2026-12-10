import Hypertrees.Manuscript.FixedCycles
import Hypertrees.CochainRealizedCounts
import Hypertrees.HomologyPrimary
import Hypertrees.CharacterAssignment

open scoped Classical BigOperators Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

variable {p n k : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Fintype G]

/-- Evaluation of the descending class on any integral cycle agrees with the
surjection applied after the canonical primary projection. -/
theorem evaluate_primary_cycle (hG : IsAddPGroup p G) (T : Hypertree n)
    (φ : Surjection (T.PrimaryHomology p) G) (z : CycleLattice (n+1)) :
    CochainClass.evaluate ((FirstHomology.primarySurjectionEquiv
      (T.faces : Set (Triangle (n+1))) hG φ).val.val) z = φ.val (primaryCycleClass p T z) := by
  let ψ := φ.val.comp (PrimaryComponent.projection T.Homology p)
  change CycleLattice.evaluate (CycleLattice.ofHom
    (ψ.comp (QuotientAddGroup.mk' (boundarySubgroup (T.faces : Set (Triangle (n+1))))))) z = _
  rw [CycleLattice.evaluate_ofHom]
  rfl

/-- At each tree the killed surjections correspond exactly to descending
surjective cochain classes whose evaluations on all the specified cycles vanish. -/
theorem card_killed_eq_count (hG : IsAddPGroup p G) (T : Hypertree n)
    (z : Fin k → CycleLattice (n+1)) :
    Nat.card {φ : Surjection (T.PrimaryHomology p) G //
      ∀ i, φ.val (primaryCycleClass p T (z i)) = 0} =
    CochainRealized.count (T.faces : Set (Triangle (n+1))) (fun c : CochainClass (n+1) G =>
      c.Surjective ∧ ∀ i, CochainClass.evaluate c (z i) = 0) := by
  let e := FirstHomology.primarySurjectionEquiv (T.faces : Set (Triangle (n+1))) hG
  let P := fun φ : Surjection (T.PrimaryHomology p) G =>
    ∀ i, φ.val (primaryCycleClass p T (z i)) = 0
  let Q := fun c : {c : SurjectiveClass n G // CochainClass.Descends (T.faces : Set (Triangle (n+1))) c.val} =>
    ∀ i, CochainClass.evaluate c.val.val (z i) = 0
  have compat (φ) : P φ ↔ Q (e φ) := by
    simp only [P, Q, e, evaluate_primary_cycle]
  rw [CochainRealized.count_eq_card]
  apply Nat.card_congr
  refine (e.subtypeEquiv compat).trans ?_
  exact {
    toFun := fun c => ⟨c.val.val.val, c.val.property, c.val.val.property, c.property⟩
    invFun := fun c => ⟨⟨⟨c.val, c.property.2.1⟩, c.property.1⟩, c.property.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Exact cochain sum for the observable in Proposition 3.1, including
nonempty families, rank-deficient families, and repeated cycles. -/
theorem killingMoment_eq_descent_sum {d : ℕ} (hG : IsAddPGroup p G)
    (z : Fin k → CycleLattice (d+1)) (m : ℕ) :
    killingMoment p z G m =
      ∑ c : SurjectiveClass (d+m) G,
        if ∀ i, CochainClass.evaluate c.val (includeCycle (show d ≤ d+m by omega) (z i)) = 0
        then CochainMoments.descentProbability (BoundaryModel.law (d+m)) c.val else 0 := by
  let y := fun i => includeCycle (show d ≤ d+m by omega) (z i)
  unfold killingMoment
  simp_rw [card_killed_eq_count hG]
  rw [CochainRealized.hypertree_expectation_count]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : CochainClass (d+m+1) G => c.Surjective))
    (by simp) (fun c => if ∀ i, CochainClass.evaluate c (y i) = 0 then
      CochainMoments.descentProbability (BoundaryModel.law (d+m)) c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hs : c.Surjective <;> simp [hs, y]

/-- Unnormalized character sum of the fixed-cycle evaluations. At the
trivial character this is precisely the unmarked surjection mass. -/
def cycleFourierMass (z : Fin k → CycleLattice (n+1)) (χ : AddChar (Fin k → G) ℂ) : ℂ :=
  ∑ c : SurjectiveClass n G,
    (CochainMoments.descentProbability (BoundaryModel.law n) c.val : ℂ) *
      χ (fun i => CochainClass.evaluate c.val (z i))

/-- Finite Fourier inversion for the actual homological killing moment. -/
theorem killingMoment_fourier {d : ℕ} (hG : IsAddPGroup p G)
    (z : Fin k → CycleLattice (d+1)) (m : ℕ) :
    (killingMoment p z G m : ℂ) =
      (Fintype.card (Fin k → G) : ℂ)⁻¹ * ∑ χ : AddChar (Fin k → G) ℂ,
        cycleFourierMass (fun i => includeCycle (show d ≤ d+m by omega) (z i)) χ := by
  classical
  let y := fun i => includeCycle (show d ≤ d+m by omega) (z i)
  rw [killingMoment_eq_descent_sum hG, Complex.ofReal_sum]
  unfold cycleFourierMass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let v : Fin k → G := fun i => CochainClass.evaluate c.val (y i)
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  change ((if ∀ i, v i = 0 then _ else 0 : ℝ) : ℂ) =
    _ * (_ * (if v = 0 then _ else 0))
  have hv : v = 0 ↔ ∀ i, v i = 0 := ⟨fun h i => congrFun h i, fun h => funext h⟩
  have hc : (Fintype.card (Fin k → G) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hz : v = 0
  · rw [if_pos (hv.mp hz), if_pos hz]
    field_simp
  · simp [hz, mt hv.mpr hz]

end Hypertrees.Manuscript
