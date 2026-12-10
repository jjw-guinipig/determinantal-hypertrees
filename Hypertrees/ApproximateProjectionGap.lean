import Hypertrees.DenseProjectionGap
import Hypertrees.DenseKernelNorm
import Mathlib.Analysis.Matrix.Order

/-!
# A dimension-independent obstruction to approximate projections

The cubic-trace gap gives a quantitative lower bound on the failure of
idempotence.  This is the finite spectral version of the compactness argument
in the manuscript; its constants do not depend on the matrix dimension.
-/

open scoped BigOperators Classical ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees
namespace ApproximateProjection

variable {ι : Type*} [Fintype ι]

theorem eigenvalue_lower_bound {x t : ℝ} (_ht : 0 ≤ t)
    (hx : |x ^ 2 - x| ≤ t) : -t ≤ x := by
  have h := (abs_le.mp hx).2
  nlinarith [sq_nonneg x]

theorem large_eigenvalue {x t : ℝ} (ht : 0 ≤ t)
    (hx : |x ^ 2 - x| ≤ t) (hlarge : 2 * t < |x|) : 1 - 2 * t ≤ x := by
  have hlow := eigenvalue_lower_bound ht hx
  have hxpos : 0 < x := by
    by_contra h
    have hn : x ≤ 0 := le_of_not_gt h
    rw [abs_of_nonpos hn] at hlarge
    linarith
  rw [abs_of_pos hxpos] at hlarge
  have hres := (abs_le.mp hx).1
  have hhalf : 1 / 2 < x := by
    by_contra h
    have hh : x ≤ 1 / 2 := le_of_not_gt h
    have hm := mul_nonneg (le_of_lt hxpos) (sub_nonneg.mpr hh)
    nlinarith
  by_cases hxone : 1 ≤ x
  · linarith
  · have hxone' : x ≤ 1 := le_of_lt (lt_of_not_ge hxone)
    have hm := mul_nonneg (sub_nonneg.mpr hxone')
      (sub_nonneg.mpr (le_of_lt hhalf))
    nlinarith

theorem trace_cube_lower_bound (x : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (htsmall : t ≤ 1 / 4)
    (hres : ∀ i, |x i ^ 2 - x i| ≤ t)
    (henergy : ∑ i, x i ^ 2 ≤ 1)
    (hlarge : ∃ i, 2 * t < |x i|) :
    1 - 7 * t ≤ ∑ i, x i ^ 3 := by
  obtain ⟨i, hi⟩ := hlarge
  have hxi : 1 - 2 * t ≤ x i := large_eigenvalue ht (hres i) hi
  have hxi0 : 0 ≤ x i := by linarith
  have hcube : 1 - 6 * t ≤ x i ^ 3 := by
    have hpow := pow_le_pow_left₀ (show 0 ≤ 1 - 2 * t by linarith) hxi 3
    have hm := mul_nonneg (sq_nonneg t) (show 0 ≤ 12 - 8 * t by linarith)
    nlinarith
  have hterm (j : ι) : 0 ≤ x j ^ 3 + t * x j ^ 2 := by
    have hj := eigenvalue_lower_bound ht (hres j)
    have hm := mul_nonneg (sq_nonneg (x j)) (show 0 ≤ x j + t by linarith)
    nlinarith
  have hs := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    hterm j) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have he := mul_le_mul_of_nonneg_left henergy ht
  have hi0 := mul_nonneg ht (sq_nonneg (x i))
  linarith

/-- The residual size required by a norm gap and a cubic-trace gap. -/
def gap (η δ : ℝ) : ℝ := min (η / 2) (min (δ / 7) (1 / 4))

theorem gap_pos {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : 0 < gap η δ := by
  unfold gap
  positivity

theorem residual_lower_bound (x : ι → ℝ) {η δ : ℝ}
    (_hη : 0 < η) (_hδ : 0 < δ)
    (henergy : ∑ i, x i ^ 2 ≤ 1)
    (htrace : ∑ i, x i ^ 3 ≤ 1 - δ)
    (hlarge : ∃ i, η ≤ |x i|) :
    gap η δ ≤ Real.sqrt (∑ i, (x i ^ 2 - x i) ^ 2) := by
  let t := Real.sqrt (∑ i, (x i ^ 2 - x i) ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = ∑ i, (x i ^ 2 - x i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_contra hn
  have hsmall : t < gap η δ := lt_of_not_ge hn
  have htη : 2 * t < η := by
    have h := hsmall.trans_le (min_le_left _ _)
    linarith
  have htδ : 7 * t < δ := by
    have h := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have htquarter : t ≤ 1 / 4 :=
    (le_of_lt hsmall).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr (i : ι) : |x i ^ 2 - x i| ≤ t := by
    have hs := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset ι)) => sq_nonneg (x j ^ 2 - x j))
      (Finset.mem_univ i)
    have habs := sq_abs (x i ^ 2 - x i)
    nlinarith [abs_nonneg (x i ^ 2 - x i)]
  have hl : ∃ i, 2 * t < |x i| := by
    obtain ⟨i, hi⟩ := hlarge
    exact ⟨i, htη.trans_le hi⟩
  have h := trace_cube_lower_bound x ht htquarter hr henergy hl
  linarith

end ApproximateProjection

namespace HermitianDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_pow_eq_sum_eigenvalues_pow (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace.re = ∑ i, hA.eigenvalues i ^ k := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  have hspec : φ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) = A := by
    simpa only [φ, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hA.spectral_theorem.symm
  calc
    _ = (φ ((Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) ^ k)).trace.re := by
      rw [map_pow, hspec]
    _ = _ := by
      rw [trace_unitary_conj, Matrix.diagonal_pow, Matrix.trace_diagonal]
      simp only [Complex.re_sum, Pi.pow_apply, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem trace_residual_sq (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ((A ^ 2 - A) ^ 2).trace.re = ∑ i, (hA.eigenvalues i ^ 2 - hA.eigenvalues i) ^ 2 := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hspec : φ D = A := by
    simpa only [φ, D, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hA.spectral_theorem.symm
  have hdiag : D ^ 2 - D = Matrix.diagonal
      (fun i => ((hA.eigenvalues i ^ 2 - hA.eigenvalues i : ℝ) : ℂ)) := by
    simp only [D, Matrix.diagonal_pow, ← Matrix.diagonal_sub,
      Complex.ofReal_sub, Complex.ofReal_pow]
    rfl
  calc
    _ = (φ ((D ^ 2 - D) ^ 2)).trace.re := by
      rw [map_pow, map_sub, map_pow, hspec]
    _ = _ := by
      rw [trace_unitary_conj, hdiag, Matrix.diagonal_pow, Matrix.trace_diagonal]
      simp only [Complex.re_sum, Pi.pow_apply, ← Complex.ofReal_pow, Complex.ofReal_re]

open scoped Matrix.Norms.L2Operator in
theorem opNorm_eq_eigenvalue_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) :
    ‖matrixOperator A‖ = ‖fun i => (hA.eigenvalues i : ℂ)‖ := by
  rw [matrixOperator, Matrix.l2_opNorm_toEuclideanCLM]
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]

theorem exists_eigenvalue_of_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) {η : ℝ} (hη : 0 < η)
    (hnorm : η ≤ ‖matrixOperator A‖) : ∃ i, η ≤ |hA.eigenvalues i| := by
  by_contra hn
  push Not at hn
  have hh : ‖fun i => (hA.eigenvalues i : ℂ)‖ < η := by
    apply (pi_norm_lt_iff hη).mpr
    intro i
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hn i
  rw [← opNorm_eq_eigenvalue_norm A hA] at hh
  linarith

theorem trace_sq_eq_energy (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (A ^ 2).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hji : A j i = conj (A i j) := (hA.apply j i).symm
  rw [hji, Complex.mul_conj']
  rw [← Complex.ofReal_pow, Complex.ofReal_re, pow_two]

end HermitianDeterminant

namespace ApproximateProjection

/-- A genuine Hermitian matrix with subunit cubic trace stays a fixed
Hilbert--Schmidt distance from being an idempotent. -/
theorem matrix_residual_lower_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (henergy : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ 1)
    (htrace : (A ^ 3).trace.re ≤ 1 - δ)
    (hnorm : η ≤ ‖matrixOperator A‖) :
    gap η δ ≤ Real.sqrt (∑ i, ∑ j, ‖(A ^ 2 - A) i j‖ ^ 2) := by
  have he : ∑ i, hA.eigenvalues i ^ 2 ≤ 1 := by
    rw [← HermitianDeterminant.trace_pow_eq_sum_eigenvalues_pow A hA 2,
      HermitianDeterminant.trace_sq_eq_energy A hA]
    exact henergy
  have ht : ∑ i, hA.eigenvalues i ^ 3 ≤ 1 - δ := by
    rw [← HermitianDeterminant.trace_pow_eq_sum_eigenvalues_pow A hA 3]
    exact htrace
  have hh := residual_lower_bound hA.eigenvalues hη hδ he ht
    (HermitianDeterminant.exists_eigenvalue_of_norm A hA hη hnorm)
  rw [← HermitianDeterminant.trace_residual_sq A hA,
    HermitianDeterminant.trace_sq_eq_energy (A ^ 2 - A) ((hA.pow 2).sub hA)] at hh
  exact hh

end ApproximateProjection
end Hypertrees
