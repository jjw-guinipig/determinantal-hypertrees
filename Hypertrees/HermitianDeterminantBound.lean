import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-!
# The deterministic analytic bound for a Hermitian determinant

The estimate is valid at every complex evaluation point, including zeros
of the determinant. It is stated exponentially to avoid a logarithm of zero.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

/-- The scalar estimate behind the determinant circle bound. -/
theorem norm_one_add_mul_real_le_exp (z : ℂ) (x : ℝ) :
    ‖1 + z * (x : ℂ)‖ ≤ Real.exp (z.re * x + ‖z‖ ^ 2 * x ^ 2 / 2) := by
  let a : ℝ := z.re * x + ‖z‖ ^ 2 * x ^ 2 / 2
  have hsq : ‖1 + z * (x : ℂ)‖ ^ 2 = 1 + 2 * a := by
    dsimp [a]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    ring
  have hexp : (Real.exp a) ^ 2 = Real.exp (2 * a) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hle := Real.add_one_le_exp (2 * a)
  have hpos := Real.exp_pos a
  change ‖1 + z * (x : ℂ)‖ ≤ Real.exp a
  nlinarith [norm_nonneg (1 + z * (x : ℂ))]

namespace HermitianDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).det = A.det := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  have h := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  simp only [Unitary.coe_star, Matrix.det_mul, Matrix.det_one] at h
  calc
    _ = ((U : Matrix ι ι ℂ).det * (star U : Matrix ι ι ℂ).det) * A.det := by ring
    _ = _ := by rw [h, one_mul]

theorem trace_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]

/-- The actual determinant at a complex parameter is the product over the
real eigenvalues of the Hermitian matrix. -/
theorem det_one_add_smul (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (z : ℂ) :
    (1 + z • A).det = ∏ i, (1 + z * (hA.eigenvalues i : ℂ)) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  have hspec : φ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) = A := by
    simpa only [φ, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hA.spectral_theorem.symm
  have hdiag : Matrix.diagonal (fun i => (1 : ℂ) + z * (hA.eigenvalues i : ℂ)) =
      1 + z • Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have heq : φ (Matrix.diagonal (fun i => (1 : ℂ) + z * (hA.eigenvalues i : ℂ))) =
      1 + z • A := by
    rw [hdiag, map_add, map_one, map_smul, hspec]
  rw [← heq]
  exact (det_unitary_conj _ _).trans Matrix.det_diagonal

theorem trace_sq_eq_sum_eigenvalues_sq (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ i, (hA.eigenvalues i : ℂ) ^ 2 := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  have hspec : φ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) = A := by
    simpa only [φ, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hA.spectral_theorem.symm
  calc
    _ = (φ ((Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) ^ 2)).trace := by
      rw [map_pow, hspec]
    _ = _ := by
      rw [trace_unitary_conj, Matrix.diagonal_pow, Matrix.trace_diagonal]
      rfl

/-- The deterministic analytic estimate used before the graphon/Laplace step. -/
theorem norm_det_one_add_smul_le (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (z : ℂ) :
    ‖(1 + z • A).det‖ ≤
      Real.exp (z.re * A.trace.re + ‖z‖ ^ 2 * (A ^ 2).trace.re / 2) := by
  rw [det_one_add_smul A hA z, norm_prod]
  calc
    _ ≤ ∏ i, Real.exp (z.re * hA.eigenvalues i + ‖z‖ ^ 2 * hA.eigenvalues i ^ 2 / 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact norm_one_add_mul_real_le_exp z (hA.eigenvalues i)
    _ = Real.exp (z.re * A.trace.re + ‖z‖ ^ 2 * (A ^ 2).trace.re / 2) := by
      rw [← Real.exp_sum]
      congr 1
      rw [hA.trace_eq_sum_eigenvalues, trace_sq_eq_sum_eigenvalues_sq A hA]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.re_sum,
        Complex.ofReal_re, ← Complex.ofReal_pow,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]

/-- The same estimate for a real symmetric matrix evaluated at a complex point. -/
theorem norm_det_one_add_smul_real_le (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (z : ℂ) :
    ‖(1 + z • A.map Complex.ofRealHom).det‖ ≤
      Real.exp (z.re * A.trace + ‖z‖ ^ 2 * (A ^ 2).trace / 2) := by
  have hcomplex : (A.map Complex.ofRealHom).IsHermitian := by
    apply hA.map
    intro x
    simp
  have htrace (B : Matrix ι ι ℝ) : (B.map Complex.ofRealHom).trace.re = B.trace := by
    rw [← AddMonoidHom.map_trace Complex.ofRealHom]
    rfl
  have htraceSq : ((A.map Complex.ofRealHom) ^ 2).trace.re = (A ^ 2).trace := by
    rw [← Matrix.map_pow]
    exact htrace _
  simpa only [htrace, htraceSq] using
    norm_det_one_add_smul_le (A.map Complex.ofRealHom) hcomplex z

/-- On the radius-two circle the first trace enters by its absolute value. -/
theorem norm_det_circle_two_le (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (z : ℂ) (hz : ‖z‖ = 2) :
    ‖(1 + z • A.map Complex.ofRealHom).det‖ ≤
      Real.exp (2 * |A.trace| + 2 * (A ^ 2).trace) := by
  apply (norm_det_one_add_smul_real_le A hA z).trans
  apply Real.exp_le_exp.mpr
  have hfirst : z.re * A.trace ≤ 2 * |A.trace| := by
    calc
      _ ≤ |z.re * A.trace| := le_abs_self _
      _ = |z.re| * |A.trace| := abs_mul _ _
      _ ≤ 2 * |A.trace| := mul_le_mul_of_nonneg_right
        (by simpa only [hz] using Complex.abs_re_le_norm z) (abs_nonneg _)
  rw [hz]
  nlinarith

end HermitianDeterminant
end Hypertrees
