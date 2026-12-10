import Hypertrees.DenseBlockCompression
import Hypertrees.DenseEntropyGap

/-!
# Spectral gaps survive block compression

For a compression `B = P A P`, square closeness already transfers the
operator norm and the cubic trace. No separate cut-to-operator theorem
or compactness argument is needed.
-/

open scoped BigOperators Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees
namespace MatrixEnergy

variable {n : ℕ}

def energy (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖^2

theorem nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ energy A := by
  unfold energy
  positivity

theorem norm_trace_mul_sq_le (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(A*B).trace‖^2 ≤ energy A * energy B := by
  have hnorm : ‖(A*B).trace‖ ≤ ∑ x : Fin n × Fin n, ‖A x.1 x.2‖ * ‖B x.2 x.1‖ := by
    simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      norm_mul] using norm_sum_le (Finset.univ : Finset (Fin n × Fin n))
      (fun x => A x.1 x.2 * B x.2 x.1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun x => ‖A x.1 x.2‖) (fun x => ‖B x.2 x.1‖)
  have h := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
  simp only [Fintype.sum_prod_type] at h
  rw [Finset.sum_comm (f := fun i j => ‖B j i‖^2)] at h
  exact h

open scoped Matrix.Norms.L2Operator in
theorem operator_norm_square (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ‖matrixOperator (A^2)‖ = ‖matrixOperator A‖^2 := by
  simp only [matrixOperator, Matrix.l2_opNorm_toEuclideanCLM]
  simpa only [pow_two] using (show IsSelfAdjoint A from hA).norm_mul_self

/-- Square closeness transfers the squared operator norm. -/
theorem operator_norm_sq_sub_le (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |‖matrixOperator A‖^2-‖matrixOperator B‖^2| ≤ Real.sqrt (energy (A^2-B^2)) := by
  rw [← operator_norm_square A hA, ← operator_norm_square B hB]
  have h := matrixOperator_norm_sq_le_energy (A^2-B^2)
  have hnorm : ‖matrixOperator (A^2-B^2)‖ ≤ Real.sqrt (energy (A^2-B^2)) := by
    exact (Real.le_sqrt (norm_nonneg _) (nonneg _)).mpr h
  calc
    _ ≤ ‖matrixOperator (A^2)-matrixOperator (B^2)‖ := abs_norm_sub_norm_le _ _
    _ = ‖matrixOperator (A^2-B^2)‖ := by simp only [matrixOperator, map_sub]
    _ ≤ _ := hnorm

/-- A compressed square tests the original and compressed matrices equally. -/
theorem trace_mul_compression_square (A B P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P*P=P) (hB : B=P*A*P) : (A*B^2).trace=(B^3).trace := by
  have hPB : P*B=B := by rw [hB]; simp only [← Matrix.mul_assoc, hP]
  have hBP : B*P=B := by rw [hB]; simp only [Matrix.mul_assoc, hP]
  have hPB2 : P*B^2=B^2 := by rw [pow_two, ← Matrix.mul_assoc, hPB]
  have hB2P : B^2*P=B^2 := by rw [pow_two, Matrix.mul_assoc, hBP]
  calc
    _ = (A*(B^2*P)).trace := by rw [hB2P]
    _ = (P*(A*B^2)).trace := Matrix.trace_mul_cycle' A (B^2) P
    _ = (P*A*(P*B^2)).trace := by rw [hPB2, Matrix.mul_assoc]
    _ = ((P*A*P)*B^2).trace := by simp only [Matrix.mul_assoc]
    _ = (B*B^2).trace := by rw [← hB]
    _ = _ := by rw [← pow_succ']

/-- The cubic trace error is controlled by square error, with no dimension loss. -/
theorem trace_cube_compression_sub_le (A B P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P*P=P) (hB : B=P*A*P) (hAenergy : energy A ≤ 1) :
    |(A^3).trace.re-(B^3).trace.re| ≤ Real.sqrt (energy (A^2-B^2)) := by
  have he : (A^3).trace-(B^3).trace = (A*(A^2-B^2)).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← pow_succ', trace_mul_compression_square A B P hP hB]
  have h := norm_trace_mul_sq_le A (A^2-B^2)
  have hn : ‖(A*(A^2-B^2)).trace‖ ≤ Real.sqrt (energy (A^2-B^2)) := by
    apply (Real.le_sqrt (norm_nonneg _) (nonneg _)).mpr
    exact h.trans (mul_le_of_le_one_left (nonneg _) hAenergy)
  calc
    _ = |((A^3).trace-(B^3).trace).re| := by rw [Complex.sub_re]
    _ ≤ ‖(A^3).trace-(B^3).trace‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by rw [he]; exact hn

end MatrixEnergy

namespace FiniteWeakRegularity

theorem projectionMatrix_idempotent {n : ℕ} {B : Type*} (b : Fin n → B) :
    projectionMatrix b * projectionMatrix b = projectionMatrix b := by
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective
  change matrixOperator (projectionMatrix b * projectionMatrix b) = matrixOperator (projectionMatrix b)
  simp only [matrixOperator, map_mul]
  change matrixOperator (projectionMatrix b) * matrixOperator (projectionMatrix b) =
    matrixOperator (projectionMatrix b)
  rw [matrixOperator_projection]
  exact (vertexSpace b).isIdempotentElem_starProjection

end FiniteWeakRegularity

namespace FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

/-- A concrete lower bound on the convolution defect, before converting to entropy. -/
theorem defectEnergy_ge_gap (W : FiniteCochainKernel n G) (hW : W.Symmetric)
    (χ : AddChar G ℂ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (htrace : (characterMatrix W χ ^ 3).trace.re ≤ 1-δ)
    (hnorm : η ≤ ‖matrixOperator (characterMatrix W χ)‖) :
    ApproximateProjection.gap η δ ^ 2 ≤ (Fintype.card G : ℝ)*defectEnergy W := by
  have h := ApproximateProjection.matrix_residual_lower_bound
    (characterMatrix W χ) (characterMatrix_isHermitian W hW χ) hη hδ
    (characterMatrix_energy_le_one W χ) htrace hnorm
  have hs := pow_le_pow_left₀ (le_of_lt (ApproximateProjection.gap_pos hη hδ)) h 2
  rw [Real.sq_sqrt (by positivity)] at hs
  exact hs.trans (characterMatrix_residual_energy_le W χ)

end FiniteCochainKernel
end Hypertrees
