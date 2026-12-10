import Hypertrees.DenseFiniteKernel

/-!
# The zero-entropy projection obstruction

The finite-dimensional spectral argument behind the entropy gap is proved here:
a nonzero Hermitian idempotent has cubic trace at least one. This gives a strict
positive-entropy conclusion for an actual normalized finite cochain kernel
whose character matrix is nonzero but whose cubic trace is less than one.
No compactness or large-deviation assertion is assumed in these statements.
-/

open scoped BigOperators Classical ComplexConjugate ENNReal

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees
namespace HermitianProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every eigenvalue of a Hermitian idempotent is either zero or one. -/
theorem eigenvalues_zero_or_one (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hId : A ^ 2 = A) (i : ι) : hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1 := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hspec : φ D = A := by
    simpa only [φ, D, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hA.spectral_theorem.symm
  have hD : D ^ 2 = D := by
    apply φ.injective
    change φ (D ^ 2) = φ D
    rw [map_pow, hspec, hId]
  have hi := congrFun₂ hD i i
  simp only [D, Matrix.diagonal_pow, Matrix.diagonal_apply_eq] at hi
  change (hA.eigenvalues i : ℂ) ^ 2 = (hA.eigenvalues i : ℂ) at hi
  have hiR : hA.eigenvalues i ^ 2 = hA.eigenvalues i := by
    exact_mod_cast hi
  have hz : hA.eigenvalues i * (hA.eigenvalues i - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- A nonzero Hermitian idempotent has an eigenvalue equal to one. -/
theorem exists_eigenvalue_one (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hId : A ^ 2 = A) (hA0 : A ≠ 0) : ∃ i, hA.eigenvalues i = 1 := by
  by_contra h
  push Not at h
  have hall (i : ι) : hA.eigenvalues i = 0 :=
    (eigenvalues_zero_or_one A hA hId i).resolve_right (h i)
  have hdiag : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) = 0 := by
    simp only [hall, Complex.ofReal_zero, Matrix.diagonal_zero]
  apply hA0
  rw [hA.spectral_theorem]
  change (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary)
    (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) = 0
  rw [hdiag, map_zero]

/-- The cubic trace of a nonzero Hermitian idempotent is at least one. -/
theorem one_le_trace_cube (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hId : A ^ 2 = A) (hA0 : A ≠ 0) : 1 ≤ (A ^ 3).trace.re := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_one A hA hId hA0
  have hpos (j : ι) : 0 ≤ hA.eigenvalues j := by
    rcases eigenvalues_zero_or_one A hA hId j with hj | hj <;> simp [hj]
  have hsum := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hpos j) (Finset.mem_univ i)
  have hcube : A ^ 3 = A := by
    calc A ^ 3 = A ^ 2 * A := by rw [pow_succ]
         _ = A * A := by rw [hId]
         _ = A := by simpa only [pow_two] using hId
  rw [hcube, hA.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.ofReal_re]
  simpa only [hi] using hsum

/-- The subunit cubic-trace condition excludes every nonzero projection. -/
theorem eq_zero_of_trace_cube_lt_one (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hId : A ^ 2 = A) (htrace : (A ^ 3).trace.re < 1) : A = 0 := by
  by_contra hA0
  exact (not_le_of_gt htrace) (one_le_trace_cube A hA hId hA0)

end HermitianProjection

namespace FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

/-- An actual nonzero character operator and a subunit cubic trace force
strictly positive relative entropy. -/
theorem relativeEntropy_pos_of_character (W : FiniteCochainKernel n G)
    (hW : W.Symmetric) (χ : AddChar G ℂ)
    (hne : characterMatrix W χ ≠ 0)
    (htrace : (characterMatrix W χ ^ 3).trace.re < 1) :
    0 < relativeEntropy W := by
  apply bot_lt_iff_ne_bot.mpr
  intro hzero
  exact hne (HermitianProjection.eq_zero_of_trace_cube_lt_one
    (characterMatrix W χ) (characterMatrix_isHermitian W hW χ)
    (characterMatrix_idempotent_of_entropy_zero W hzero χ) htrace)

/-- The operator-norm formulation used to exclude the zero-entropy case. -/
theorem relativeEntropy_pos_of_opNorm (W : FiniteCochainKernel n G)
    (hW : W.Symmetric) (χ : AddChar G ℂ) {η : ℝ} (hη : 0 < η)
    (hnorm : η ≤ ‖matrixOperator (characterMatrix W χ)‖)
    (htrace : (characterMatrix W χ ^ 3).trace.re < 1) :
    0 < relativeEntropy W := by
  apply relativeEntropy_pos_of_character W hW χ ?_ htrace
  intro hz
  have hop : matrixOperator (characterMatrix W χ) = 0 := by
    rw [hz]
    simp [matrixOperator]
  rw [hop, norm_zero] at hnorm
  linarith

end FiniteCochainKernel
end Hypertrees
