import Hypertrees.BoundaryModel
import Hypertrees.IntegralCokernel
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Actual homology and the integral boundary-matrix cokernel

The image of the integer coordinate matrix is identified with the actual
boundary lattice under the proved integral star basis. Nonzero square minors
therefore give finite homology, whose order is the absolute determinant.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.BoundaryModel

/-- The actual boundary matrix before embedding the coefficients into `ℝ`. -/
def integerMatrix (n : ℕ) : Matrix (Edge n) (Triangle (n+1)) ℤ :=
  fun e t => CycleLattice.starCoordinates n t.boundary e

theorem integerMatrix_cast (n : ℕ) :
    (integerMatrix n).map (fun z => (z : ℝ)) = matrix n := rfl

/-- Under integral star coordinates, the generated face boundaries are exactly
the image of the integer boundary matrix. Repeated faces are permitted. -/
theorem boundarySubgroup_coordinates {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → Triangle (n+1)) :
    (boundarySubgroup (Set.range a)).map (CycleLattice.starCoordinates n).toAddMonoidHom =
      (LinearMap.range (Matrix.toLin' ((integerMatrix n).submatrix id a))).toAddSubgroup := by
  rw [Matrix.range_toLin', Submodule.span_int_eq_addSubgroupClosure,
    boundarySubgroup_eq_closure_image, AddMonoidHom.map_closure]
  congr 1
  ext z
  constructor
  · rintro ⟨b, ⟨t, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(a i).boundary, ⟨a i, ⟨i, rfl⟩, rfl⟩, rfl⟩

/-- Actual integral homology is the cokernel of its integer boundary matrix. -/
def homologyCokernelEquiv {n : ℕ} (a : Edge n → Triangle (n+1)) :
    FirstHomology (Set.range a) ≃+
      integralCokernel ((integerMatrix n).submatrix id a) :=
  QuotientAddGroup.congr _ _ (CycleLattice.starCoordinates n)
    (boundarySubgroup_coordinates a)

theorem card_homology_of_det_ne_zero {n : ℕ} (a : Edge n → Triangle (n+1))
    (ha : ((integerMatrix n).submatrix id a).det ≠ 0) :
    Nat.card (FirstHomology (Set.range a)) =
      ((integerMatrix n).submatrix id a).det.natAbs := by
  exact (Nat.card_congr (homologyCokernelEquiv a).toEquiv).trans
    (card_integralCokernel _ ha)

theorem finite_homology_of_det_ne_zero {n : ℕ} (a : Edge n → Triangle (n+1))
    (ha : ((integerMatrix n).submatrix id a).det ≠ 0) :
    Finite (FirstHomology (Set.range a)) := by
  let : Finite (integralCokernel ((integerMatrix n).submatrix id a)) :=
    finite_integralCokernel _ ha
  exact Finite.of_equiv (integralCokernel ((integerMatrix n).submatrix id a))
    (homologyCokernelEquiv a).toEquiv.symm

theorem det_integerMatrix_cast {n : ℕ} (a : Edge n → Triangle (n+1)) :
    ((matrix n).submatrix id a).det =
      (((integerMatrix n).submatrix id a).det : ℝ) := by
  rw [Int.cast_det]
  rfl

theorem real_det_ne_zero_iff {n : ℕ} (a : Edge n → Triangle (n+1)) :
    ((matrix n).submatrix id a).det ≠ 0 ↔
      ((integerMatrix n).submatrix id a).det ≠ 0 := by
  rw [det_integerMatrix_cast]
  exact_mod_cast Iff.rfl

/-- The actual determinantal minor weight is the square of the homology order. -/
theorem weight_eq_homology_order_sq {n : ℕ} (a : Edge n → Triangle (n+1))
    (ha : ((integerMatrix n).submatrix id a).det ≠ 0) :
    Determinantal.weight (matrix n) a =
      (Nat.card (FirstHomology (Set.range a)) : ℝ) ^ 2 := by
  rw [Determinantal.weight, det_integerMatrix_cast, card_homology_of_det_ne_zero a ha]
  simp

/-- Every positive-mass configuration has an actual nonsingular integer
boundary presentation. -/
theorem exists_nonsingular_presentation_of_pos {n : ℕ}
    (Y : Finset (Triangle (n+1))) (hY : 0 < law n Y) :
    ∃ a : Edge n → Triangle (n+1),
      Set.range a = (Y : Set (Triangle (n+1))) ∧
        ((integerMatrix n).submatrix id a).det ≠ 0 := by
  unfold law Determinantal.subsetLaw at hY
  rw [FiniteLaw.map_apply] at hY
  have hnonneg : ∀ a ∈ (Finset.univ : Finset (Edge n → Triangle (n+1))),
      0 ≤ @ite ℝ (Determinantal.selectedColumns a = Y)
        (Classical.propDecidable (Determinantal.selectedColumns a = Y))
        (Determinantal.law (matrix n) (gram_det_pos n) a) 0 := by
    intro a _
    split_ifs
    · exact (Determinantal.law (matrix n) (gram_det_pos n)).nonneg a
    · exact le_rfl
  obtain ⟨a, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg hnonneg).mp hY
  by_cases hsel : Determinantal.selectedColumns a = Y
  · have hpos : 0 < Determinantal.law (matrix n) (gram_det_pos n) a := by
      simpa only [ite_eq_left hsel] using ha
    refine ⟨a, ?_, ?_⟩
    · ext t
      rw [← hsel]
      simp [Determinantal.selectedColumns]
    · apply (real_det_ne_zero_iff a).mp
      intro hdet
      have hz : Determinantal.law (matrix n) (gram_det_pos n) a = 0 := by
        simp [Determinantal.law_apply, Determinantal.weight, hdet]
      rw [hz] at hpos
      exact (lt_irrefl 0) hpos
  · simp [hsel] at ha

/-- Finiteness is proved for every configuration carrying positive probability,
so it is available for the primary-component and sampled-filling theorems. -/
theorem finite_homology_of_pos {n : ℕ} (Y : Finset (Triangle (n+1)))
    (hY : 0 < law n Y) : Finite (FirstHomology (Y : Set (Triangle (n+1)))) := by
  obtain ⟨a, ha, hdet⟩ := exists_nonsingular_presentation_of_pos Y hY
  rw [← ha]
  exact finite_homology_of_det_ne_zero a hdet

theorem finite_homology_probability_one (n : ℕ) :
    (law n).prob (fun Y => Finite (FirstHomology (Y : Set (Triangle (n+1))))) = 1 := by
  unfold FiniteLaw.prob
  calc
    _ = ∑ Y, law n Y := by
      apply Finset.sum_congr rfl
      intro Y _
      by_cases h : Finite (FirstHomology (Y : Set (Triangle (n+1))))
      · simp [h]
      · have hz : law n Y = 0 := le_antisymm
          (le_of_not_gt (fun hp => h (finite_homology_of_pos Y hp))) ((law n).nonneg Y)
        simp [h, hz]
    _ = 1 := (law n).total

end Hypertrees.BoundaryModel
