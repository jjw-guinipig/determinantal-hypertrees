import Hypertrees.SupportLaplacianSpectrum
import Hypertrees.RealSpectralDeterminant

/-!
# The row-minimal support-block comparison

For the actual cochain, the cost of restricting to the support block is at
most `exp(8 |G| s / N)`. All matrix and spectral estimates are proved for
the incidence matrices; there is no assumed determinant comparison.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SupportProjection

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem support_laplacian_det_ge (f : Cochain (n+1) G)
    (hf : Cochain.RowMinimal f)
    (hs : (Cochain.supportCard f : ℝ) ≤
      ((n : ℝ) + 1)^2 / (8 * (Fintype.card G : ℝ)^2)) :
    Real.exp (-(4 * (Fintype.card G : ℝ) * Cochain.supportCard f / ((n : ℝ)+1))) ≤
      (1 - ((n : ℝ) + 1)⁻¹ • supportLaplacian f).det := by
  have hq : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0 < (n : ℝ)+1 := by positivity
  have hgap (i : Fin (n+1)) : ((n : ℝ)+1)⁻¹ *
      (supportLaplacian_posSemidef f).isHermitian.eigenvalues i ≤
        1 - 1/(2*(Fintype.card G : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (rowMinimal_eigenvalue_gap f hf hs i)
      (inv_nonneg.mpr hN.le)
    convert h using 1
    field_simp
  have h := RealSpectralDeterminant.det_one_sub_smul_ge (supportLaplacian f)
    (supportLaplacian_posSemidef f) (inv_nonneg.mpr hN.le)
    (show 0 < 1/(2*(Fintype.card G : ℝ)) by positivity) hgap
  rw [supportLaplacian_trace] at h
  convert h using 1
  congr 1
  field_simp
  ring

/-- Actual descent probability versus the support Gram determinant and zero-edge product. -/
theorem descent_le_exp_weight (f : Cochain (n+1) G)
    (hf : Cochain.RowMinimal f)
    (hs : (Cochain.supportCard f : ℝ) ≤
      ((n : ℝ) + 1)^2 / (8 * (Fintype.card G : ℝ)^2)) :
    CochainMoments.descentProbability (BoundaryModel.law n) (CochainClass.mk f) ≤
      Real.exp (8 * (Fintype.card G : ℝ) * Cochain.supportCard f / ((n : ℝ)+1)) *
        weight f := by
  let a : ℝ := 4 * (Fintype.card G : ℝ) * Cochain.supportCard f / ((n : ℝ)+1)
  have hd := support_laplacian_det_ge f hf hs
  have hsq : Real.exp (-(2*a)) ≤
      (1 - ((n : ℝ)+1)⁻¹ • supportLaplacian f).det ^ 2 := by
    have h := pow_le_pow_left₀ (Real.exp_pos (-a)).le hd 2
    have he : Real.exp (-a)^2 = Real.exp (-(2*a)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rwa [he] at h
  have hP : 0 ≤ CochainMoments.descentProbability (BoundaryModel.law n) (CochainClass.mk f) :=
    (BoundaryModel.law n).prob_nonneg _
  have h := (mul_le_mul_of_nonneg_left hsq hP).trans
    (descent_mul_support_laplacian_det_sq_le f)
  have he : Real.exp (2*a) * Real.exp (-(2*a)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = Real.exp (2*a) *
        (CochainMoments.descentProbability (BoundaryModel.law n) (CochainClass.mk f) *
          Real.exp (-(2*a))) := by rw [mul_left_comm, he, mul_one]
    _ ≤ Real.exp (2*a) * weight f := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by congr 2; dsimp only [a]; ring

end Hypertrees.SupportProjection
