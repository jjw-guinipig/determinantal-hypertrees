import Hypertrees.CochainTraceBounds
import Hypertrees.DenseCochainCompletion
import Hypertrees.DenseEntropyComparison

/-!
# Actual boundary traces and the finite analytic kernel functional

Uniform diagonal completion gives the exact off-diagonal convolution
value needed to identify centered boundary-matrix diagonals.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees
namespace FiniteLaw

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem convolution_pure_left (a : G) (ν : FiniteLaw G) :
    convolution (pure a) ν = map (fun g => a+g) ν := by
  ext g
  rw [convolution_apply, map_apply]
  simp only [pure, ite_mul, zero_mul]
  have he (b : G) : a+b=g ↔ b=g-a := by rw [eq_sub_iff_add_eq, add_comm]
  simp_rw [he]
  simp

theorem convolution_pure_pure (a b : G) : convolution (pure a) (pure b) = pure (a+b) := by
  ext g
  rw [convolution_apply]
  simp only [pure, ite_mul, one_mul, zero_mul, sub_eq_iff_eq_add]
  simp [add_comm]

theorem convolution_uniform_right (μ : FiniteLaw G) :
    convolution μ uniform = uniform := by
  ext g
  rw [convolution_apply]
  change (∑ a, μ a * (Fintype.card G : ℝ)⁻¹) = (Fintype.card G : ℝ)⁻¹
  rw [← Finset.sum_mul, μ.total, one_mul]

theorem convolution_uniform_pure (a : G) :
    convolution uniform (pure a) = (uniform : FiniteLaw G) := by
  ext g
  rw [convolution_apply]
  have he (b : G) : g-b=a ↔ b=g-a := by
    rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm a b, eq_comm]
  simp only [pure, uniform, mul_ite, mul_one, mul_zero, he]
  simp

end FiniteLaw

namespace BoundaryMatrices

variable {n : ℕ} {G : Type*} [AddCommGroup G]

theorem allowedDegree_third_vertex (f : Cochain (n+1) G) (e : Edge (n+1)) :
    (triangleDegree (CochainClass.mk f).allowedTriangles e : ℝ) =
      ∑ k : Fin (n+1), if k ≠ e.val.1 ∧ k ≠ e.val.2 then
        (if Cochain.curl f e.val.1 e.val.2 k = 0 then 1 else 0) else 0 := by
  let F : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℝ :=
    fun i j k => if Cochain.curl f i j k = 0 then 1 else 0
  have hc : ∀ i j k, F k i j = F i j k := by
    intro i j k
    simp only [F, Cochain.curl_cycle]
  have hs : ∀ i j k, F i k j = F i j k := by
    intro i j k
    dsimp only [F]
    rw [Cochain.curl_swap_last f i j k, neg_eq_zero]
  rw [← sum_incident_triangles_even F hc hs e]
  simp only [triangleDegree, CochainClass.allowedTriangles, Finset.filter_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro t _
  simp only [CochainClass.evaluate_mk, Triangle.boundary, CycleLattice.evaluate_triangle]
  change (if Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0 ∧
    triangleBoundary (n+1) e t ≠ 0 then (1 : ℝ) else 0) = _
  rcases boundary_entry_cases e t with h | h | h <;> simp [F, h]

end BoundaryMatrices

namespace FiniteCochainKernel

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem square_uniformDiagonal_offdiag [NeZero n] (f : Cochain n G)
    (i j : Fin n) (hij : i ≠ j) :
    square (uniformDiagonal f) i j (f i j) = (n : ℝ)⁻¹ *
      (2 * (Fintype.card G : ℝ)⁻¹ +
        ∑ k, if k ≠ i ∧ k ≠ j then (if Cochain.curl f i j k = 0 then 1 else 0) else 0) := by
  rw [square_apply]
  congr 1
  have he (k : Fin n) :
      (uniformDiagonal f i k).convolution (uniformDiagonal f k j) (f i j) =
        (if k=i then (Fintype.card G : ℝ)⁻¹ else 0) +
        (if k=j then (Fintype.card G : ℝ)⁻¹ else 0) +
        (if k≠i ∧ k≠j then (if Cochain.curl f i j k=0 then 1 else 0) else 0) := by
    by_cases hki : k=i
    · subst k
      rw [show uniformDiagonal f i i = FiniteLaw.uniform by simp [uniformDiagonal],
        show uniformDiagonal f i j = FiniteLaw.pure (f i j) by simp [uniformDiagonal, hij],
        FiniteLaw.convolution_uniform_pure]
      simp [FiniteLaw.uniform, hij]
    · by_cases hkj : k=j
      · subst k
        rw [show uniformDiagonal f j j = FiniteLaw.uniform by simp [uniformDiagonal],
          FiniteLaw.convolution_uniform_right]
        simp [FiniteLaw.uniform, hki]
      · have hcurl : f i k + f k j = f i j ↔ Cochain.curl f i j k = 0 := by
          rw [Cochain.apply_reverse f j k]
          unfold Cochain.curl
          rw [← sub_eq_add_neg, sub_eq_iff_eq_add, sub_eq_zero, eq_comm]
        have hc' : f i j = f i k + f k j ↔ Cochain.curl f i j k = 0 := eq_comm.trans hcurl
        rw [show uniformDiagonal f i k = FiniteLaw.pure (f i k) by
            simp [uniformDiagonal, Ne.symm hki],
          show uniformDiagonal f k j = FiniteLaw.pure (f k j) by
            simp [uniformDiagonal, hkj], FiniteLaw.convolution_pure_pure]
        simp only [FiniteLaw.pure, hc', hki, hkj, ite_false, ne_eq,
          not_false_eq_true, and_self, ite_true, zero_add]
  simp_rw [he, Finset.sum_add_distrib]
  simp [two_mul]

theorem fluctuation_uniformDiagonal_edge (f : Cochain (n+1) G) (e : Edge (n+1)) :
    convolutionFluctuation (uniformDiagonal f) e.val.1 e.val.2 (f e.val.1 e.val.2) =
      CochainWeightPolynomial.centeredMatrix (CochainClass.mk f) e e := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [convolutionFluctuation, centeredFunction,
    square_uniformDiagonal_offdiag f _ _ (ne_of_lt e.property),
    ← BoundaryMatrices.allowedDegree_third_vertex f e,
    CochainWeightPolynomial.centeredMatrix_diag]
  push_cast
  field_simp
  ring

end FiniteCochainKernel
end Hypertrees
