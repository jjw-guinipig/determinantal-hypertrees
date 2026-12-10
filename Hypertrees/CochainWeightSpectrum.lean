import Hypertrees.CochainWeightPolynomial
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Spectrum of the actual centered cochain matrix

The full-edge matrix is symmetric, vanishes on the image of the transposed
vertex incidence map, and all its eigenvalues lie in `[-1, |G|-1]`.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

namespace WeightedGram

/-- Real weighted Gram matrices are symmetric even when some weights are negative. -/
theorem matrix_isHermitian {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (w : κ → ℝ) : (matrix J w).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (matrix J w).transpose = matrix J w
  simp only [matrix, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Nonnegative weights give a positive semidefinite weighted Gram matrix. -/
theorem matrix_posSemidef {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (w : κ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (matrix J w).PosSemidef := by
  have hd : (Matrix.diagonal w).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hw
  simpa only [matrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.mul_mul_conjTranspose_same J

end WeightedGram

namespace SpectralBounds

/-- A positive semidefinite lower scalar shift bounds every eigenvalue from below. -/
theorem eigenvalue_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a : ℝ)
    (hlower : (A - a • (1 : Matrix ι ι ℝ)).PosSemidef) (i : ι) :
    a ≤ hA.eigenvalues i := by
  let v : EuclideanSpace ℝ ι := hA.eigenvectorBasis i
  have hn : dotProduct (star (v : ι → ℝ)) (v : ι → ℝ) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact hA.eigenvectorBasis.inner_eq_one i
  have he : dotProduct (star (v : ι → ℝ)) (A.mulVec (v : ι → ℝ)) = hA.eigenvalues i := by
    simpa using (hA.eigenvalues_eq i).symm
  have h := hlower.dotProduct_mulVec_nonneg (v : ι → ℝ)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, hn, he, smul_eq_mul, mul_one] at h
  exact sub_nonneg.mp h

/-- A positive semidefinite upper scalar shift bounds every eigenvalue from above. -/
theorem eigenvalue_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : ℝ)
    (hupper : (b • (1 : Matrix ι ι ℝ) - A).PosSemidef) (i : ι) :
    hA.eigenvalues i ≤ b := by
  let v : EuclideanSpace ℝ ι := hA.eigenvectorBasis i
  have hn : dotProduct (star (v : ι → ℝ)) (v : ι → ℝ) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact hA.eigenvectorBasis.inner_eq_one i
  have he : dotProduct (star (v : ι → ℝ)) (A.mulVec (v : ι → ℝ)) = hA.eigenvalues i := by
    simpa using (hA.eigenvalues_eq i).symm
  have h := hupper.dotProduct_mulVec_nonneg (v : ι → ℝ)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, hn, he, smul_eq_mul, mul_one] at h
  exact sub_nonneg.mp h

end SpectralBounds

namespace CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem centeredMatrix_isHermitian (c : CochainClass (n+1) G) :
    (centeredMatrix c).IsHermitian := by
  unfold centeredMatrix
  exact (WeightedGram.matrix_isHermitian _ _).smul (by rfl)

/-- The centered matrix is the normalized difference of the allowed and full upper Gram matrices. -/
theorem centeredMatrix_eq (c : CochainClass (n+1) G) :
    centeredMatrix c = ((n : ℝ) + 1)⁻¹ •
      ((Fintype.card G : ℝ) •
        (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) c.allowedTriangles *
          (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1))
            c.allowedTriangles).transpose) -
        BoundaryMatrices.triangleBoundary (n+1) *
          (BoundaryMatrices.triangleBoundary (n+1)).transpose) := by
  unfold centeredMatrix weight
  rw [WeightedGram.matrix_centered_indicator]

/-- The centered upper Gram matrix vanishes on every gradient vector. -/
theorem centeredMatrix_mul_incidence_transpose (c : CochainClass (n+1) G) :
    centeredMatrix c * (BoundaryMatrices.edgeBoundary (n+1)).transpose = 0 := by
  have hzero : (BoundaryMatrices.triangleBoundary (n+1)).transpose *
      (BoundaryMatrices.edgeBoundary (n+1)).transpose = 0 := by
    rw [← Matrix.transpose_mul, BoundaryMatrices.edgeBoundary_mul_triangleBoundary,
      Matrix.transpose_zero]
  simp only [centeredMatrix, WeightedGram.matrix, Matrix.smul_mul,
    Matrix.mul_assoc, hzero, Matrix.mul_zero, smul_zero]

/-- In particular, `H_f` kills the orthogonal complement represented by vertex gradients. -/
theorem centeredMatrix_mulVec_gradient (c : CochainClass (n+1) G) (b : Fin (n+1) → ℝ) :
    (centeredMatrix c).mulVec ((BoundaryMatrices.edgeBoundary (n+1)).transpose.mulVec b) = 0 := by
  rw [Matrix.mulVec_mulVec, centeredMatrix_mul_incidence_transpose, Matrix.zero_mulVec]

/-- Adding the identity completes the allowed upper Gram matrix by a lower Gram term. -/
theorem centeredMatrix_add_one (c : CochainClass (n+1) G) :
    centeredMatrix c + 1 = ((n : ℝ) + 1)⁻¹ •
      ((Fintype.card G : ℝ) •
        (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) c.allowedTriangles *
          (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1))
            c.allowedTriangles).transpose) +
        (BoundaryMatrices.edgeBoundary (n+1)).transpose * BoundaryMatrices.edgeBoundary (n+1)) := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hh := BoundaryMatrices.complete_boundary_hodge (n := n+1)
  simp only [Nat.cast_add, Nat.cast_one] at hh
  have hI : (1 : Matrix (Edge (n+1)) (Edge (n+1)) ℝ) = ((n : ℝ) + 1)⁻¹ •
      (BoundaryMatrices.triangleBoundary (n+1) *
        (BoundaryMatrices.triangleBoundary (n+1)).transpose +
          (BoundaryMatrices.edgeBoundary (n+1)).transpose * BoundaryMatrices.edgeBoundary (n+1)) := by
    rw [hh, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [centeredMatrix_eq, hI]
  simp only [smul_add, smul_sub]
  abel

/-- Every eigenvalue is at least minus one. -/
theorem centeredMatrix_add_one_posSemidef (c : CochainClass (n+1) G) :
    (centeredMatrix c + 1).PosSemidef := by
  rw [centeredMatrix_add_one]
  apply Matrix.PosSemidef.smul _ (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)
  apply Matrix.PosSemidef.add
  · apply Matrix.PosSemidef.smul _ (Nat.cast_nonneg (Fintype.card G))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) c.allowedTriangles)
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (BoundaryMatrices.edgeBoundary (n+1))

omit [Fintype G] in
/-- The complementary upper Gram matrix is positive semidefinite. -/
theorem fullGram_sub_allowed_posSemidef (c : CochainClass (n+1) G) :
    (BoundaryMatrices.triangleBoundary (n+1) *
      (BoundaryMatrices.triangleBoundary (n+1)).transpose -
      Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) c.allowedTriangles *
        (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1))
          c.allowedTriangles).transpose).PosSemidef := by
  let J := BoundaryMatrices.triangleBoundary (n+1)
  let w : Triangle (n+1) → ℝ := fun t => 1 - (if t ∈ c.allowedTriangles then 1 else 0)
  have hw : ∀ t, 0 ≤ w t := by intro t; simp only [w]; split_ifs <;> norm_num
  have hm : WeightedGram.matrix J w = J * J.transpose -
      Determinantal.restrictColumns J c.allowedTriangles *
        (Determinantal.restrictColumns J c.allowedTriangles).transpose := by
    have heq : w = fun t => (-1 : ℝ) * ((if t ∈ c.allowedTriangles then 1 else 0) - 1) := by
      funext t
      dsimp only [w]
      ring
    rw [heq, WeightedGram.matrix_smul]
    have hind := WeightedGram.matrix_centered_indicator J c.allowedTriangles 1
    simp only [one_mul, one_smul] at hind
    rw [hind]
    simp
  rw [← hm]
  exact WeightedGram.matrix_posSemidef J w hw

/-- The upper shift is a nonnegative combination of the missing-face and lower Gram matrices. -/
theorem upper_sub_centeredMatrix (c : CochainClass (n+1) G) :
    ((Fintype.card G : ℝ) - 1) • 1 - centeredMatrix c =
      ((n : ℝ) + 1)⁻¹ •
        ((Fintype.card G : ℝ) •
          (BoundaryMatrices.triangleBoundary (n+1) *
            (BoundaryMatrices.triangleBoundary (n+1)).transpose -
            Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1))
              c.allowedTriangles *
              (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1))
                c.allowedTriangles).transpose) +
          ((Fintype.card G : ℝ) - 1) •
            ((BoundaryMatrices.edgeBoundary (n+1)).transpose *
              BoundaryMatrices.edgeBoundary (n+1))) := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hh := BoundaryMatrices.complete_boundary_hodge (n := n+1)
  simp only [Nat.cast_add, Nat.cast_one] at hh
  have hI : (1 : Matrix (Edge (n+1)) (Edge (n+1)) ℝ) = ((n : ℝ) + 1)⁻¹ •
      (BoundaryMatrices.triangleBoundary (n+1) *
        (BoundaryMatrices.triangleBoundary (n+1)).transpose +
          (BoundaryMatrices.edgeBoundary (n+1)).transpose * BoundaryMatrices.edgeBoundary (n+1)) := by
    rw [hh, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [centeredMatrix_eq, hI]
  ext e d
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Every eigenvalue is at most `|G|-1`. -/
theorem upper_sub_centeredMatrix_posSemidef (c : CochainClass (n+1) G) :
    (((Fintype.card G : ℝ) - 1) • 1 - centeredMatrix c).PosSemidef := by
  rw [upper_sub_centeredMatrix]
  apply Matrix.PosSemidef.smul _ (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)
  apply Matrix.PosSemidef.add
  · exact (fullGram_sub_allowed_posSemidef c).smul (Nat.cast_nonneg (Fintype.card G))
  · apply Matrix.PosSemidef.smul
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (BoundaryMatrices.edgeBoundary (n+1))
    · have hcard : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr inferInstance
      exact sub_nonneg.mpr (by exact_mod_cast hcard)

/-- The exact full-edge spectral interval used in the determinant estimates. -/
theorem centeredMatrix_eigenvalue_mem (c : CochainClass (n+1) G) (i : Edge (n+1)) :
    (centeredMatrix_isHermitian c).eigenvalues i ∈
      Set.Icc (-1 : ℝ) ((Fintype.card G : ℝ) - 1) := by
  constructor
  · apply SpectralBounds.eigenvalue_lower (centeredMatrix_isHermitian c) (-1)
    simpa only [neg_one_smul, sub_neg_eq_add] using centeredMatrix_add_one_posSemidef c
  · exact SpectralBounds.eigenvalue_upper (centeredMatrix_isHermitian c) _
      (upper_sub_centeredMatrix_posSemidef c) i

/-- Orthogonality to every cycle annihilates the upper boundary matrix. -/
theorem centeredMatrix_mulVec_orthogonal_cycles (c : CochainClass (n+1) G)
    (x : Edge (n+1) → ℝ)
    (hx : ∀ y : Edge (n+1) → ℝ, (BoundaryMatrices.edgeBoundary (n+1)).mulVec y = 0 →
      dotProduct y x = 0) : (centeredMatrix c).mulVec x = 0 := by
  have hcol (t : Triangle (n+1)) :
      (BoundaryMatrices.edgeBoundary (n+1)).mulVec
        (fun e => BoundaryMatrices.triangleBoundary (n+1) e t) = 0 := by
    funext i
    exact congrFun₂ (BoundaryMatrices.edgeBoundary_mul_triangleBoundary (n := n+1)) i t
  have ht : (BoundaryMatrices.triangleBoundary (n+1)).transpose.mulVec x = 0 := by
    funext t
    exact hx _ (hcol t)
  simp only [centeredMatrix, WeightedGram.matrix, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_zero, smul_zero]

/-- The manuscript's assertion `H_f|_{Z^⊥}=0`, for the actual Euclidean cycle subspace. -/
theorem centeredMatrix_eq_zero_on_cycle_orthogonal (c : CochainClass (n+1) G)
    (x : EuclideanSpace ℝ (Edge (n+1)))
    (hx : x ∈ (LinearMap.ker (BoundaryMatrices.euclideanVertexBoundary n))ᗮ) :
    (centeredMatrix c).mulVec (x : Edge (n+1) → ℝ) = 0 := by
  apply centeredMatrix_mulVec_orthogonal_cycles c
  intro y hy
  have hy' : WithLp.toLp 2 y ∈ LinearMap.ker (BoundaryMatrices.euclideanVertexBoundary n) := hy
  have hinner := (Submodule.mem_orthogonal _ _).mp hx (WithLp.toLp 2 y) hy'
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
    star_trivial, dotProduct_comm] using hinner

end CochainWeightPolynomial
end Hypertrees

#print axioms Hypertrees.CochainWeightPolynomial.centeredMatrix_eigenvalue_mem
#print axioms Hypertrees.CochainWeightPolynomial.centeredMatrix_eq_zero_on_cycle_orthogonal
