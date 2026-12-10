import Hypertrees.Determinantal

/-!
# Invariance under a change of cycle coordinates

An invertible change of row coordinates multiplies every squared maximal
minor and the total weight by the same positive factor. Consequently the
actual normalized ordered law, and its unordered pushforward, are unchanged.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.Determinantal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype κ] in
/-- Every maximal minor is multiplied by the determinant of the coordinate change. -/
theorem weight_mul_left (U : Matrix ι ι ℝ) (M : Matrix ι κ ℝ) (a : ι → κ) :
    weight (U * M) a = U.det ^ 2 * weight M a := by
  have h : (U * M).submatrix id a = U * M.submatrix id a := rfl
  unfold weight
  rw [h, Matrix.det_mul, mul_pow]

/-- The Gram determinant changes by the same squared determinant factor. -/
theorem gram_det_mul_left (U : Matrix ι ι ℝ) (M : Matrix ι κ ℝ) :
    ((U * M) * (U * M).transpose).det =
      U.det ^ 2 * (M * M.transpose).det := by
  calc
    _ = (U * (M * M.transpose) * U.transpose).det := by
      congr 1
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
      simp only [Matrix.det_mul, Matrix.det_transpose]
      ring

/-- A nonsingular coordinate change preserves positive Gram normalization. -/
theorem gram_det_pos_mul_left (U : Matrix ι ι ℝ) (hU : U.det ≠ 0)
    (M : Matrix ι κ ℝ) (hM : 0 < (M * M.transpose).det) :
    0 < ((U * M) * (U * M).transpose).det := by
  rw [gram_det_mul_left]
  exact mul_pos (sq_pos_of_ne_zero hU) hM

/-- The normalized law on ordered column assignments is independent of row coordinates. -/
theorem law_mul_left (U : Matrix ι ι ℝ) (hU : U.det ≠ 0)
    (M : Matrix ι κ ℝ) (hM : 0 < (M * M.transpose).det) :
    law (U * M) (gram_det_pos_mul_left U hU M hM) = law M hM := by
  apply FiniteLaw.ext
  intro a
  rw [law_apply, law_apply]
  simp_rw [weight_mul_left]
  rw [← Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hU)

variable [DecidableEq κ]

/-- The induced law on unordered column sets is independent of row coordinates. -/
theorem subsetLaw_mul_left (U : Matrix ι ι ℝ) (hU : U.det ≠ 0)
    (M : Matrix ι κ ℝ) (hM : 0 < (M * M.transpose).det) :
    subsetLaw (U * M) (gram_det_pos_mul_left U hU M hM) = subsetLaw M hM := by
  unfold subsetLaw
  rw [law_mul_left U hU M hM]

end Hypertrees.Determinantal
