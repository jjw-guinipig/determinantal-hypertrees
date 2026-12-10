import Hypertrees.DenseTraceKernel
import Hypertrees.CharacterConcentration

/-!
# The boundary-matrix trace bound in the actual analytic functional

The first trace is identified exactly. The diagonal square trace is
bounded by the kernel pairing; the already proved off-diagonal energy
contributes only a linear error in the number of vertices.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees
namespace FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

def boundaryDiagonal (f : Cochain n G) (i j : Fin n) : ℝ :=
  if i=j then 0 else convolutionFluctuation (uniformDiagonal f) i j (f i j)

theorem boundaryDiagonal_self (f : Cochain n G) (i : Fin n) : boundaryDiagonal f i i = 0 := by
  simp [boundaryDiagonal]

theorem boundaryDiagonal_symmetric (f : Cochain n G) (i j : Fin n) :
    boundaryDiagonal f i j = boundaryDiagonal f j i := by
  by_cases hij : i=j
  · subst j
    rfl
  have hcurl (k : Fin n) : Cochain.curl f j i k = -Cochain.curl f i j k := by
    unfold Cochain.curl
    rw [Cochain.apply_reverse f i j]
    abel
  simp only [boundaryDiagonal, hij, Ne.symm hij, ite_false,
    convolutionFluctuation, centeredFunction,
    square_uniformDiagonal_offdiag f i j hij,
    square_uniformDiagonal_offdiag f j i (Ne.symm hij)]
  simp only [hcurl, neg_eq_zero, and_comm]

theorem pairing_cell_eq_boundaryDiagonal (f : Cochain n G) (i j : Fin n) :
    (∑ g, uniformDiagonal f i j g * convolutionFluctuation (uniformDiagonal f) i j g) =
      boundaryDiagonal f i j := by
  by_cases hij : i=j
  · subst j
    rw [boundaryDiagonal_self]
    rw [show uniformDiagonal f i i = (FiniteLaw.uniform : FiniteLaw G) by simp [uniformDiagonal]]
    change (∑ g, (Fintype.card G : ℝ)⁻¹ *
      convolutionFluctuation (uniformDiagonal f) i i g) = 0
    rw [← Finset.mul_sum, convolutionFluctuation_sum, mul_zero]
  · simp only [boundaryDiagonal, uniformDiagonal, hij, ite_false, FiniteLaw.pure,
      ite_mul, one_mul, zero_mul]
    simp

theorem boundaryDiagonal_sq_le_pairing_cell (f : Cochain n G) (i j : Fin n) :
    boundaryDiagonal f i j ^ 2 ≤
      ∑ g, uniformDiagonal f i j g * convolutionFluctuation (uniformDiagonal f) i j g ^ 2 := by
  by_cases hij : i=j
  · subst j
    rw [boundaryDiagonal_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact Finset.sum_nonneg fun g _ => mul_nonneg ((uniformDiagonal f i i).nonneg g) (sq_nonneg _)
  · simp only [boundaryDiagonal, uniformDiagonal, hij, ite_false, FiniteLaw.pure,
      ite_mul, one_mul, zero_mul]
    simp

theorem scaled_pairing (A B : Fin n → Fin n → G → ℝ) :
    (n : ℝ)^2 * FiniteKernelEnergy.pairing A B = ∑ i, ∑ j, ∑ g, A i j g * B i j g := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [FiniteKernelEnergy.pairing, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn,
    one_pow, one_mul]

end FiniteCochainKernel

namespace CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

open FiniteCochainKernel

theorem boundaryDiagonal_edge (f : Cochain (n+1) G) (e : Edge (n+1)) :
    boundaryDiagonal f e.val.1 e.val.2 = centeredMatrix (CochainClass.mk f) e e := by
  rw [boundaryDiagonal, ite_eq_right (ne_of_lt e.property), fluctuation_uniformDiagonal_edge]

/-- The first trace is exactly the normalized kernel pairing. -/
theorem trace_eq_kernel_pairing (f : Cochain (n+1) G) :
    ((n : ℝ)+1)^2 * FiniteKernelEnergy.pairing
      (fun i j g => uniformDiagonal f i j g) (convolutionFluctuation (uniformDiagonal f)) =
        2 * (centeredMatrix (CochainClass.mk f)).trace := by
  have h := scaled_pairing (fun i j g => uniformDiagonal f i j g)
    (convolutionFluctuation (uniformDiagonal f))
  simp only [Nat.cast_add, Nat.cast_one, pairing_cell_eq_boundaryDiagonal] at h
  rw [CharacterConcentration.sum_symmetric_zero_diag (boundaryDiagonal f)
    (boundaryDiagonal_symmetric f) (boundaryDiagonal_self f)] at h
  simpa only [boundaryDiagonal_edge, Matrix.trace, Matrix.diag] using h

theorem diagonal_square_le_kernel_pairing (f : Cochain (n+1) G) :
    2 * (∑ e : Edge (n+1), centeredMatrix (CochainClass.mk f) e e ^ 2) ≤
      ((n : ℝ)+1)^2 * FiniteKernelEnergy.pairing
        (fun i j g => uniformDiagonal f i j g)
        (fun i j g => convolutionFluctuation (uniformDiagonal f) i j g ^ 2) := by
  have h := scaled_pairing (fun i j g => uniformDiagonal f i j g)
    (fun i j g => convolutionFluctuation (uniformDiagonal f) i j g ^ 2)
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [h]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n+1)))) =>
      boundaryDiagonal_sq_le_pairing_cell f i j))
  rw [CharacterConcentration.sum_symmetric_zero_diag (fun i j => boundaryDiagonal f i j ^ 2)
    (fun i j => congrArg (fun x : ℝ => x^2) (boundaryDiagonal_symmetric f i j))
    (fun i => by simp only [boundaryDiagonal_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)])] at hs
  simpa only [boundaryDiagonal_edge] using hs

/-- The exact finite counterpart of the manuscript's trace-to-Phi estimate. -/
theorem analytic_exponent_le_functional (f : Cochain (n+1) G) :
    2 * |(centeredMatrix (CochainClass.mk f)).trace| +
        2 * (centeredMatrix (CochainClass.mk f) ^ 2).trace ≤
      ((n : ℝ)+1)^2 * analyticFunctional (uniformDiagonal f) +
        12 * (Fintype.card G : ℝ)^2 * ((n : ℝ)+1) := by
  have ht := congrArg abs (trace_eq_kernel_pairing f)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  have hs := diagonal_square_le_kernel_pairing f
  have he := (abs_le.mp (centeredMatrix_trace_square_error (CochainClass.mk f))).2
  unfold analyticFunctional
  nlinarith

end CochainWeightPolynomial
end Hypertrees
