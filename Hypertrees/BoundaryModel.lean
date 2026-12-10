import Hypertrees.Homology
import Hypertrees.Determinantal

/-!
# Determinantal sampling from actual triangle boundaries

The columns here are the integer triangle boundaries expressed in the proved
integral star basis, then included in the real numbers. A star minor is the
identity, proving positivity of the Gram normalizer. The remaining equality
between determinant weights and torsion orders, including Kalai's explicit
normalizer, is not asserted in this module.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees
namespace BoundaryModel

/-- The actual triangle-to-cycle coordinate matrix. -/
def matrix (n : ℕ) : Matrix (Edge n) (Triangle (n + 1)) ℝ :=
  fun e t => (CycleLattice.starCoordinates n t.boundary e : ℝ)

/-- The triangles through the anchor, indexed by non-anchor edges. -/
def starTriangle {n : ℕ} (e : Edge n) : Triangle (n + 1) :=
  ⟨(0, e.val.1.succ, e.val.2.succ), Fin.succ_pos _, Fin.succ_lt_succ_iff.mpr e.property⟩

theorem star_minor (n : ℕ) :
    (matrix n).submatrix id starTriangle = (1 : Matrix (Edge n) (Edge n) ℝ) := by
  ext e d
  change (CycleLattice.starCoordinates n
    (CycleLattice.triangle 0 d.val.1.succ d.val.2.succ) e : ℝ) = _
  rw [CycleLattice.starCoordinates_triangle]
  by_cases h : e = d <;> simp [Matrix.one_apply, h]

/-- Positivity follows from the exhibited identity minor. -/
theorem gram_det_pos (n : ℕ) : 0 < (matrix n * (matrix n).transpose).det := by
  apply Determinantal.det_gram_pos_of_minor_ne_zero (matrix n) starTriangle
  rw [star_minor, Matrix.det_one]
  exact one_ne_zero

/-- A normalized finite distribution on subsets of the actual triangles. -/
def law (n : ℕ) : FiniteLaw (Finset (Triangle (n + 1))) :=
  Determinantal.subsetLaw (matrix n) (gram_det_pos n)

theorem face_count (n : ℕ) :
    (law n).prob (fun Y => Y.card = n.choose 2) = 1 := by
  simpa only [law, card_edge] using
    Determinantal.subsetLaw_card (matrix n) (gram_det_pos n)

/-- The determinant-ratio formula instantiated with genuine triangle boundaries. -/
theorem containment_probability (n : ℕ) (Y : Finset (Triangle (n + 1))) :
    (law n).prob (fun T => T ⊆ Y) =
      ((Determinantal.restrictColumns (matrix n) Y) *
        (Determinantal.restrictColumns (matrix n) Y).transpose).det /
      (matrix n * (matrix n).transpose).det :=
  Determinantal.subset_containment_probability (matrix n) (gram_det_pos n) Y

end BoundaryModel
end Hypertrees

#print axioms Hypertrees.BoundaryModel.star_minor
#print axioms Hypertrees.BoundaryModel.containment_probability
