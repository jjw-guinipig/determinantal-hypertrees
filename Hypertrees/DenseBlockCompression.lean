import Hypertrees.DenseBlockAverage
import Hypertrees.DenseKernelNorm

/-!
# Character operators under block averaging

The character matrix of the averaged kernel is the compression `P A P`,
where `P` is the actual orthogonal projection onto block-constant vectors.
In particular, block averaging cannot increase a character operator norm.
-/

open scoped BigOperators Classical ComplexConjugate
open WithLp

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.FiniteWeakRegularity

variable {n : ℕ} {B : Type*}

def vertexSpace (b : Fin n → B) : Submodule ℂ (EuclideanSpace ℂ (Fin n)) where
  carrier := {v | ∀ i j, b i = b j → v i = v j}
  zero_mem' := by
    change ∀ i j, b i = b j → (0 : EuclideanSpace ℂ (Fin n)) i = 0
    intros
    rfl
  add_mem' := by
    intro x y hx hy i j hij
    simp only [PiLp.add_apply, hx i j hij, hy i j hij]
  smul_mem' := by
    intro a x hx i j hij
    simp only [PiLp.smul_apply, hx i j hij]

def vertexProjection (b : Fin n → B) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (vertexSpace b).starProjection

theorem fiber_eq_of_same_block (b : Fin n → B) {i j : Fin n}
    (hij : b i = b j) : fiber b i = fiber b j := by
  simp only [fiber, hij]

theorem projection_apply_average (b : Fin n → B) (v : EuclideanSpace ℂ (Fin n))
    (i : Fin n) :
    vertexProjection b v i = (∑ j ∈ fiber b i, v j) / ((fiber b i).card : ℂ) := by
  let e : EuclideanSpace ℂ (Fin n) := toLp 2 (fun j => if j ∈ fiber b i then 1 else 0)
  have he : e ∈ vertexSpace b := by
    intro j k hjk
    simp only [e, fiber, Finset.mem_filter, Finset.mem_univ,
      true_and, hjk]
  have ho := (vertexSpace b).starProjection_inner_eq_zero v e he
  have hor : inner ℂ e (v - vertexProjection b v) = 0 := inner_eq_zero_symm.mp ho
  have hsum : (∑ j ∈ fiber b i, (v j - vertexProjection b v j)) = 0 := by
    simpa only [e, PiLp.inner_apply, RCLike.inner_apply', PiLp.toLp_apply,
      PiLp.sub_apply, apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter, Finset.filter_univ_mem] using hor
  have hp : (∑ j ∈ fiber b i, vertexProjection b v j) =
      ((fiber b i).card : ℂ) * vertexProjection b v i := by
    have hv := (vertexSpace b).starProjection_apply_mem v
    change vertexProjection b v ∈ vertexSpace b at hv
    calc
      _ = ∑ _j ∈ fiber b i, vertexProjection b v i := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hv j i (Finset.mem_filter.mp hj).2
      _ = _ := by simp
  rw [Finset.sum_sub_distrib, hp, sub_eq_zero] at hsum
  apply (eq_div_iff (show ((fiber b i).card : ℂ) ≠ 0 by
    exact_mod_cast (fiber_card_pos b i).ne')).2
  simpa only [mul_comm] using hsum.symm

def projectionMatrix (b : Fin n → B) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if b i = b j then ((fiber b i).card : ℂ)⁻¹ else 0

theorem projectionMatrix_apply_right (b : Fin n → B) (i j : Fin n) :
    projectionMatrix b i j = if b i = b j then ((fiber b j).card : ℂ)⁻¹ else 0 := by
  by_cases hij : b i = b j
  · simp only [projectionMatrix, hij, ite_true, fiber_eq_of_same_block b hij]
  · simp only [projectionMatrix, hij, ite_false]

theorem matrixOperator_projection (b : Fin n → B) :
    matrixOperator (projectionMatrix b) = vertexProjection b := by
  ext v i
  rw [projection_apply_average]
  simp only [matrixOperator, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, projectionMatrix, ite_mul, zero_mul]
  rw [div_eq_mul_inv, ← Finset.sum_filter]
  have he : Finset.univ.filter (fun j : Fin n => b i = b j) = fiber b i := by
    ext j
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [he, ← Finset.mul_sum, mul_comm]

theorem projection_norm_le_one (b : Fin n → B) :
    ‖matrixOperator (projectionMatrix b)‖ ≤ 1 := by
  rw [matrixOperator_projection]
  exact (vertexSpace b).starProjection_norm_le

theorem projection_mul_apply (b : Fin n → B) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (projectionMatrix b * A) i j =
      (∑ k ∈ fiber b i, A k j) / ((fiber b i).card : ℂ) := by
  simp only [Matrix.mul_apply, projectionMatrix, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun k : Fin n => b i = b k) = fiber b i := by
    ext k
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [he, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

theorem mul_projection_apply (b : Fin n → B) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (A * projectionMatrix b) i j =
      (∑ k ∈ fiber b j, A i k) / ((fiber b j).card : ℂ) := by
  simp only [Matrix.mul_apply, projectionMatrix_apply_right, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  change (∑ k ∈ fiber b j, A i k * _) = _
  rw [← Finset.sum_mul, div_eq_mul_inv]

theorem compression_apply (b : Fin n → B) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (projectionMatrix b * A * projectionMatrix b) i j =
      (∑ x ∈ fiber b i, ∑ y ∈ fiber b j, A x y) /
        (((fiber b i).card : ℂ) * ((fiber b j).card : ℂ)) := by
  rw [Matrix.mul_assoc, projection_mul_apply]
  simp_rw [mul_projection_apply]
  rw [← Finset.sum_div]
  field_simp

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem characterMatrix_averagedKernel (b : Fin n → B) (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    FiniteCochainKernel.characterMatrix (averagedKernel b W) χ =
      projectionMatrix b * FiniteCochainKernel.characterMatrix W χ * projectionMatrix b := by
  ext i j
  rw [compression_apply]
  have hav (g : G) : averagedKernel b W i j g =
      (∑ x ∈ fiber b i, ∑ y ∈ fiber b j, W x y g) /
        (((fiber b i).card : ℝ) * ((fiber b j).card : ℝ)) :=
    project_apply_eq_average b (vector W) i j g
  simp only [FiniteCochainKernel.characterMatrix, FiniteLaw.fourierCoeff, hav,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_div,
    mul_div_assoc, div_mul_eq_mul_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

/-- Block averaging contracts every genuine character operator. -/
theorem characterOperator_averagedKernel_norm_le (b : Fin n → B)
    (W : FiniteCochainKernel n G) (χ : AddChar G ℂ) :
    ‖matrixOperator (FiniteCochainKernel.characterMatrix (averagedKernel b W) χ)‖ ≤
      ‖matrixOperator (FiniteCochainKernel.characterMatrix W χ)‖ := by
  rw [characterMatrix_averagedKernel]
  simp only [matrixOperator, map_mul]
  have hp : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (projectionMatrix b)‖ ≤ 1 :=
    projection_norm_le_one b
  calc
    _ ≤ (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (projectionMatrix b)‖ *
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
            (FiniteCochainKernel.characterMatrix W χ)‖) *
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (projectionMatrix b)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
            (FiniteCochainKernel.characterMatrix W χ)‖) * 1 := by gcongr
    _ = _ := by simp

end Hypertrees.FiniteWeakRegularity
