import Hypertrees.DenseKernelRate
import Hypertrees.DenseBlockAverage

/-!
# Uniform diagonal completion of a cochain kernel

The diagonal cells carry the uniform label law. This makes the kernel
normalized without changing any nontrivial character operator, and adds
zero local entropy on the diagonal.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

namespace FiniteLaw

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The uniform label law has zero coefficient at every nontrivial character. -/
theorem fourierCoeff_uniform_nontrivial (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    fourierCoeff (uniform : FiniteLaw G) χ = 0 := by
  simp only [fourierCoeff, uniform, ← Finset.mul_sum,
    (AddChar.sum_eq_zero_iff_ne_zero).2 hχ, mul_zero]

end FiniteLaw

namespace FiniteCochainKernel

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The normalized completion with uniform rather than deterministic diagonal cells. -/
def uniformDiagonal (f : Cochain n G) : FiniteCochainKernel n G :=
  fun i j => if i = j then FiniteLaw.uniform else FiniteLaw.pure (f i j)

theorem uniformDiagonal_symmetric (f : Cochain n G) : (uniformDiagonal f).Symmetric := by
  intro i j g
  by_cases hij : i = j
  · subst j
    simp [uniformDiagonal, FiniteLaw.uniform]
  · simp [uniformDiagonal, hij, Ne.symm hij, FiniteLaw.pure,
      Cochain.apply_reverse f i j]

/-- Nontrivial character matrices are preserved exactly by uniform completion. -/
theorem characterMatrix_uniformDiagonal (f : Cochain n G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    characterMatrix (uniformDiagonal f) χ = normalizedCharacterMatrix f χ := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [characterMatrix, uniformDiagonal, normalizedCharacterMatrix,
      Hypertrees.characterMatrix, FiniteLaw.fourierCoeff_uniform_nontrivial χ hχ]
  · simp [characterMatrix, uniformDiagonal, normalizedCharacterMatrix,
      Hypertrees.characterMatrix, hij]

/-- The completed kernel's nontrivial operators satisfy the original cochain norm bound. -/
theorem opNorm_uniformDiagonal_le (f : Cochain n G) (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ‖matrixOperator (characterMatrix (uniformDiagonal f) χ)‖ ≤ characterNorm f := by
  rw [characterMatrix_uniformDiagonal f χ hχ]
  exact opNorm_le_characterNorm f χ hχ

end FiniteCochainKernel
end Hypertrees
