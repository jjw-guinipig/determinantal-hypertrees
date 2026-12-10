import Hypertrees.RealMatrixQuadratic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A determinant lower bound from a spectral gap below one

For a positive semidefinite matrix, a uniform bound on the normalized
eigenvalues below one controls the inverse determinant by its trace.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.RealSpectralDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_unitary_conj (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (Unitary.conjStarAlgAut ℝ _ U A).det = A.det := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  have h := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  simp only [Unitary.coe_star, Matrix.det_mul, Matrix.det_one] at h
  calc
    _ = ((U : Matrix ι ι ℝ).det * (star U : Matrix ι ι ℝ).det) * A.det := by ring
    _ = _ := by rw [h, one_mul]

theorem det_one_sub_smul (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (c : ℝ) :
    (1 - c • A).det = ∏ i, (1 - c * hA.eigenvalues i) := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hA.eigenvectorUnitary
  have hspec : φ (Matrix.diagonal hA.eigenvalues) = A := by
    simpa only [φ, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hA.spectral_theorem.symm
  have hdiag : Matrix.diagonal (fun i => (1 : ℝ) - c * hA.eigenvalues i) =
      1 - c • Matrix.diagonal hA.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have heq : φ (Matrix.diagonal (fun i => (1 : ℝ) - c * hA.eigenvalues i)) =
      1 - c • A := by
    rw [hdiag, map_sub, map_one, map_smul, hspec]
  rw [← heq]
  exact (det_unitary_conj _ _).trans Matrix.det_diagonal

theorem log_one_sub_ge {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (hgap : x ≤ 1 - b) : -(x / b) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hid : 1 - (1-x)⁻¹ = -(x/(1-x)) := by field_simp; ring
  rw [hid] at h
  have hdiv : x / (1-x) ≤ x / b := div_le_div_of_nonneg_left hx hb (by linarith)
  linarith

theorem det_one_sub_smul_ge (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hgap : ∀ i, c * hA.isHermitian.eigenvalues i ≤ 1 - b) :
    Real.exp (-(c * A.trace / b)) ≤ (1 - c • A).det := by
  have hpos (i : ι) : 0 < 1 - c * hA.isHermitian.eigenvalues i := by
    have h := hgap i
    linarith
  have hsum : -(c * A.trace / b) ≤
      ∑ i, Real.log (1 - c * hA.isHermitian.eigenvalues i) := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      log_one_sub_ge (mul_nonneg hc (hA.eigenvalues_nonneg i)) hb (hgap i))
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum] at h
    simpa only [hA.isHermitian.trace_eq_sum_eigenvalues,
      RCLike.ofReal_real_eq_id, id_eq] using h
  calc
    _ ≤ Real.exp (∑ i, Real.log (1 - c * hA.isHermitian.eigenvalues i)) :=
      Real.exp_le_exp.mpr hsum
    _ = _ := by
      rw [Real.exp_sum, det_one_sub_smul]
      apply Finset.prod_congr rfl
      intro i _
      exact Real.exp_log (hpos i)

end Hypertrees.RealSpectralDeterminant
