import Hypertrees.Cochains
import Mathlib.Algebra.Group.AddChar
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic

/-!
# The finite character-matrix trace identity

The character matrix has zero diagonal and character-valued off-diagonal
entries. Its cubic trace is the sum of character evaluations on the actual
oriented triangle boundaries. This is the finite algebraic part of the
manuscript's trace-cube identity.
-/

open scoped BigOperators

namespace Hypertrees

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- Unnormalized character matrix. The paper divides this matrix by `n`. -/
def characterMatrix (f : Cochain n G) (χ : AddChar G ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then 0 else χ (f i j)

theorem trace_cube_eq_sum (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (M ^ 3) = ∑ i, ∑ j, ∑ k, M i j * M j k * M k i := by
  rw [pow_succ', pow_two]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem characterMatrix_cycle_product (f : Cochain n G) (χ : AddChar G ℂ)
    (i j k : Fin n) :
    characterMatrix f χ i j * characterMatrix f χ j k * characterMatrix f χ k i =
      if i ≠ j ∧ j ≠ k ∧ k ≠ i then χ (Cochain.curl f i j k) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [characterMatrix]
  by_cases hjk : j = k
  · subst k
    simp [characterMatrix]
  by_cases hki : k = i
  · subst k
    simp [characterMatrix]
  have hcurl : Cochain.curl f i j k = f i j + f j k + f k i := by
    rw [Cochain.apply_reverse f i k]
    simp only [Cochain.curl, sub_eq_add_neg]
  simp [characterMatrix, hij, hjk, hki, hcurl, AddChar.map_add_eq_mul]

/-- Repeated vertices contribute zero, and every other term is a triangle
boundary character evaluation. -/
theorem characterMatrix_trace_cube (f : Cochain n G) (χ : AddChar G ℂ) :
    Matrix.trace (characterMatrix f χ ^ 3) =
      ∑ i, ∑ j, ∑ k,
        if i ≠ j ∧ j ≠ k ∧ k ≠ i then χ (Cochain.curl f i j k) else 0 := by
  rw [trace_cube_eq_sum]
  simp_rw [characterMatrix_cycle_product]

end Hypertrees

#print axioms Hypertrees.characterMatrix_trace_cube
