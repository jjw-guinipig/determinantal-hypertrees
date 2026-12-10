import Hypertrees.CochainWeightPolynomial
import Hypertrees.CochainCoefficients

/-!
# The averaged coefficients of the actual cochain polynomial

The independent-label expansion is identified with the same full-edge
polynomial whose value at one is `q^r P_n(f)`. Consequently the nonnegative
averaged coefficients belong to the actual probability-weight polynomial.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem polynomial_of_labels (a : Edge (n+1) → G) :
    polynomial (CochainClass.mk ((Cochain.edgeEquiv (n+1) G).symm a)) =
      CochainCoefficients.determinantPolynomial a := by
  have heval (t : Triangle (n+1)) :
      CochainClass.evaluate (CochainClass.mk ((Cochain.edgeEquiv (n+1) G).symm a)) t.boundary =
        CochainCoefficients.triangleHom t a := by
    rw [CochainClass.evaluate_mk]
    change CycleLattice.evaluate (Alternating.fromEdges a).toCochain t.boundary = _
    rw [Triangle.boundary, CycleLattice.evaluate_triangle]
    exact (CochainCoefficients.triangleHom_eq_curl t a).symm
  unfold polynomial CochainCoefficients.determinantPolynomial
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1
  funext t
  unfold weight CharacterAssignment.centered
  simp only [CochainClass.mem_allowedTriangles, heval]
  by_cases h : CochainCoefficients.triangleHom t a = 0 <;>
    simp only [h, ite_true, ite_false, mul_one, mul_zero]

/-- Exact averaged coefficients, with `n+1` vertices and the paper's original
full edge-space Gram minors. -/
theorem expected_coefficient (k : ℕ) :
    (UniformCochains.law (n+1) G).expect
      (fun f => (polynomial (CochainClass.mk f)).coeff k) =
      ((n : ℝ) + 1)⁻¹ ^ k *
        ∑ S ∈ Finset.univ.powersetCard k,
          ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) S).transpose *
            Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) S).det *
              (CochainCoefficients.assignmentCount (G := G) S : ℝ) := by
  unfold UniformCochains.law
  rw [FiniteLaw.expect_map]
  simp_rw [polynomial_of_labels]
  simpa only [Nat.cast_add, Nat.cast_one] using
    CochainCoefficients.expected_coefficient (n := n+1) (G := G) k

theorem expected_coefficient_nonneg (k : ℕ) :
    0 ≤ (UniformCochains.law (n+1) G).expect
      (fun f => (polynomial (CochainClass.mk f)).coeff k) := by
  unfold UniformCochains.law
  rw [FiniteLaw.expect_map]
  simp_rw [polynomial_of_labels]
  exact CochainCoefficients.expected_coefficient_nonneg k

end Hypertrees.CochainWeightPolynomial
