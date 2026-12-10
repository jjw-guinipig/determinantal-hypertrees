import Hypertrees.BoundaryCokernel
import Hypertrees.DeterminantalPointMass
import Hypertrees.HomologyPrimary
import Hypertrees.KalaiNormalizer

/-!
# The finite probability space of actual hypertrees

A hypertree is specified independently of its probability: its actual integral
triangle-boundary matrix admits a square presentation with nonzero determinant.
In the integral star coordinates this says that the boundaries form a rational
basis. We prove that these, exactly, are the positive-mass configurations of
the boundary determinantal law. Every outcome has finite integral homology.
-/

open scoped BigOperators Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees

/-- The boundary-basis characterization of a two-dimensional hypertree. -/
def IsHypertree {n : ℕ} (Y : Finset (Triangle (n + 1))) : Prop :=
  ∃ a : Edge n → Triangle (n + 1),
    Determinantal.selectedColumns a = Y ∧
      ((BoundaryModel.integerMatrix n).submatrix id a).det ≠ 0

namespace BoundaryModel

theorem nonsingular_injective {n : ℕ} (a : Edge n → Triangle (n + 1))
    (ha : ((integerMatrix n).submatrix id a).det ≠ 0) : Function.Injective a := by
  by_contra h
  have hz := Determinantal.weight_eq_zero_of_not_injective (matrix n) a h
  have hp : 0 < Determinantal.weight (matrix n) a :=
    sq_pos_of_ne_zero ((real_det_ne_zero_iff a).2 ha)
  rw [hz] at hp
  exact (lt_irrefl 0) hp

theorem range_eq_selectedColumns {n : ℕ} (a : Edge n → Triangle (n + 1)) :
    Set.range a = (Determinantal.selectedColumns a : Set (Triangle (n + 1))) := by
  ext t
  simp [Determinantal.selectedColumns]

theorem positive_iff_isHypertree {n : ℕ} (Y : Finset (Triangle (n + 1))) :
    0 < law n Y ↔ IsHypertree Y := by
  constructor
  · intro hY
    obtain ⟨a, ha, hd⟩ := exists_nonsingular_presentation_of_pos Y hY
    refine ⟨a, ?_, hd⟩
    apply Finset.coe_injective
    exact (range_eq_selectedColumns a).symm.trans ha
  · rintro ⟨a, rfl, ha⟩
    unfold law
    rw [Determinantal.point_mass_selectedColumns (matrix n) (gram_det_pos n) a
      (nonsingular_injective a ha)]
    exact div_pos (sq_pos_of_ne_zero ((real_det_ne_zero_iff a).2 ha)) (gram_det_pos n)

theorem mass_zero_of_not_isHypertree {n : ℕ} (Y : Finset (Triangle (n + 1)))
    (hY : ¬IsHypertree Y) : law n Y = 0 :=
  le_antisymm (le_of_not_gt (fun h => hY ((positive_iff_isHypertree Y).1 h)))
    ((law n).nonneg Y)

end BoundaryModel

namespace IsHypertree

theorem face_count {n : ℕ} {Y : Finset (Triangle (n + 1))} (hY : IsHypertree Y) :
    Y.card = n.choose 2 := by
  obtain ⟨a, rfl, ha⟩ := hY
  simpa only [card_edge] using Determinantal.selectedColumns_card_of_injective a
    (BoundaryModel.nonsingular_injective a ha)

theorem finite_homology {n : ℕ} {Y : Finset (Triangle (n + 1))}
    (hY : IsHypertree Y) : Finite (FirstHomology (Y : Set (Triangle (n + 1)))) :=
  BoundaryModel.finite_homology_of_pos Y ((BoundaryModel.positive_iff_isHypertree Y).2 hY)

/-- The exact torsion weight on every actual hypertree, before evaluating the normalizer. -/
theorem mass_eq_torsion_weight {n : ℕ} {Y : Finset (Triangle (n + 1))}
    (hY : IsHypertree Y) :
    BoundaryModel.law n Y =
      (Nat.card (FirstHomology (Y : Set (Triangle (n + 1)))) : ℝ) ^ 2 /
        (BoundaryModel.matrix n * (BoundaryModel.matrix n).transpose).det := by
  obtain ⟨a, rfl, ha⟩ := hY
  unfold BoundaryModel.law
  rw [Determinantal.point_mass_selectedColumns _ _ a
    (BoundaryModel.nonsingular_injective a ha),
    BoundaryModel.weight_eq_homology_order_sq a ha, BoundaryModel.range_eq_selectedColumns]

end IsHypertree

/-- The sample space contains only genuine nonsingular boundary configurations. -/
def Hypertree (n : ℕ) := {Y : Finset (Triangle (n + 1)) // IsHypertree Y}

namespace Hypertree

instance (n : ℕ) : Fintype (Hypertree n) :=
  inferInstanceAs (Fintype {Y : Finset (Triangle (n + 1)) // IsHypertree Y})

instance (n : ℕ) : DecidableEq (Hypertree n) :=
  inferInstanceAs (DecidableEq {Y : Finset (Triangle (n + 1)) // IsHypertree Y})

def faces {n : ℕ} (T : Hypertree n) : Finset (Triangle (n + 1)) := T.val

theorem card_faces {n : ℕ} (T : Hypertree n) : T.faces.card = n.choose 2 :=
  T.property.face_count

instance {n : ℕ} (T : Hypertree n) :
    Finite (FirstHomology (T.faces : Set (Triangle (n + 1)))) :=
  T.property.finite_homology

/-- The star cone is an explicit element of the hypertree sample space. -/
def cone (n : ℕ) : Hypertree n :=
  ⟨Determinantal.selectedColumns BoundaryModel.starTriangle,
    ⟨BoundaryModel.starTriangle, rfl, by
      apply (BoundaryModel.real_det_ne_zero_iff BoundaryModel.starTriangle).1
      rw [BoundaryModel.star_minor, Matrix.det_one]
      exact one_ne_zero⟩⟩

instance (n : ℕ) : Nonempty (Hypertree n) := ⟨cone n⟩

/-- Restrict the already normalized law to its proved hypertree support. -/
def law (n : ℕ) : FiniteLaw (Hypertree n) where
  mass T := BoundaryModel.law n T.faces
  nonneg T := (BoundaryModel.law n).nonneg T.faces
  total := by
    change (∑ T : {Y : Finset (Triangle (n + 1)) // IsHypertree Y},
      BoundaryModel.law n T.val) = 1
    rw [← Finset.sum_subtype (Finset.univ.filter IsHypertree)
      (by intro Y; simp) (fun Y => BoundaryModel.law n Y), Finset.sum_filter]
    calc
      _ = ∑ Y, BoundaryModel.law n Y := by
        apply Finset.sum_congr rfl
        intro Y _
        by_cases hY : IsHypertree Y
        · simp only [ite_eq_left hY]
        · simp only [ite_eq_right hY, BoundaryModel.mass_zero_of_not_isHypertree Y hY]
      _ = 1 := (BoundaryModel.law n).total

@[simp] theorem law_apply {n : ℕ} (T : Hypertree n) :
    law n T = BoundaryModel.law n T.faces := rfl

theorem law_pos {n : ℕ} (T : Hypertree n) : 0 < law n T :=
  (BoundaryModel.positive_iff_isHypertree T.faces).2 T.property

theorem law_torsion_weight {n : ℕ} (T : Hypertree n) :
    law n T = (Nat.card (FirstHomology (T.faces : Set (Triangle (n + 1)))) : ℝ) ^ 2 /
      (BoundaryModel.matrix n * (BoundaryModel.matrix n).transpose).det :=
  T.property.mass_eq_torsion_weight

/-- Forgetting the support proof recovers the original subset distribution. -/
theorem map_faces_law (n : ℕ) :
    FiniteLaw.map faces (law n) = BoundaryModel.law n := by
  classical
  apply FiniteLaw.ext
  intro Y
  rw [FiniteLaw.map_apply]
  by_cases hY : IsHypertree Y
  · rw [Finset.sum_eq_single (s := Finset.univ)
      (f := fun T : Hypertree n => @ite ℝ (T.faces = Y)
        (Classical.propDecidable (T.faces = Y)) (law n T) 0)
      (⟨Y, hY⟩ : Hypertree n)]
    · simp [faces, law_apply]
    · intro T _ hne
      have hfaces : T.faces ≠ Y := fun h => hne (Subtype.ext h)
      simp only [ite_eq_right hfaces]
    · simp
  · rw [BoundaryModel.mass_zero_of_not_isHypertree Y hY]
    apply Finset.sum_eq_zero
    intro T _
    have hfaces : T.faces ≠ Y := by
      intro h
      apply hY
      exact h ▸ T.property
    simp only [ite_eq_right hfaces]

/-- The precise probability specified in the manuscript, with `n+1` vertices. -/
theorem law_eq (n : ℕ) (T : Hypertree n) :
    law n T =
      (Nat.card (FirstHomology (T.faces : Set (Triangle (n + 1)))) : ℝ) ^ 2 /
        ((n : ℝ) + 1) ^ ((n - 1).choose 2) := by
  rw [law_torsion_weight, BoundaryModel.gram_det]

/-- Kalai's weighted enumeration follows from the normalized actual boundary law. -/
theorem sum_torsion_sq (n : ℕ) :
    (∑ T : Hypertree n,
      (Nat.card (FirstHomology (T.faces : Set (Triangle (n + 1)))) : ℝ) ^ 2) =
        ((n : ℝ) + 1) ^ ((n - 1).choose 2) := by
  have h := (law n).total
  simp_rw [law_eq] at h
  have hne : ((n : ℝ) + 1) ^ ((n - 1).choose 2) ≠ 0 := by positivity
  apply (div_eq_one_iff_eq hne).1
  simpa only [div_eq_mul_inv, Finset.sum_mul] using h

end Hypertree
end Hypertrees
