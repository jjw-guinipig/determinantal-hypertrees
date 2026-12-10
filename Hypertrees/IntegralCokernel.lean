import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integral determinant and cokernel order

The finite cardinality conclusion is proved from a nonzero determinant,
using mathlib's Smith normal form theorem for integral lattices.
-/

noncomputable section

namespace Hypertrees

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def integralCokernel (M : Matrix ι ι ℤ) :=
  (ι → ℤ) ⧸ LinearMap.range (Matrix.toLin' M)

instance (M : Matrix ι ι ℤ) : AddCommGroup (integralCokernel M) :=
  inferInstanceAs (AddCommGroup ((ι → ℤ) ⧸ LinearMap.range (Matrix.toLin' M)))

theorem card_integralCokernel (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    Nat.card (integralCokernel M) = M.det.natAbs := by
  have hi : Function.Injective (Matrix.toLin' M) :=
    Matrix.mulVec_injective_of_det_ne_zero hM
  let e := LinearEquiv.ofInjective (Matrix.toLin' M) hi
  have h := Submodule.natAbs_det_equiv (LinearMap.range (Matrix.toLin' M)) e
  have he : (LinearMap.range (Matrix.toLin' M)).subtype.comp
      (AddMonoidHom.toIntLinearMap (e : (ι → ℤ) →+ LinearMap.range (Matrix.toLin' M))) =
        Matrix.toLin' M := by
    ext x i
    rfl
  rw [he, LinearMap.det_toLin'] at h
  exact h.symm

theorem finite_integralCokernel (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    Finite (integralCokernel M) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_integralCokernel M hM]
  exact Int.natAbs_ne_zero.mpr hM

end Hypertrees

#print axioms Hypertrees.card_integralCokernel
#print axioms Hypertrees.finite_integralCokernel
