import Hypertrees.DenseCompressionGap
import Hypertrees.DenseConvolutionCounting
import Hypertrees.RegularTraceGap
import Hypertrees.CharacterNormConcentration

/-!
# A quantitative defect gap after finite weak regularity

The squared Fourier matrices are close because convolution is continuous
in the finite cut metric. Block compression then transfers the norm and
cubic trace gaps needed for the entropy argument.
-/

open scoped BigOperators Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.FiniteCochainKernel

open FiniteWeakRegularity

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

theorem characterMatrix_difference_energy_le (W V : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    MatrixEnergy.energy (characterMatrix W χ-characterMatrix V χ) ≤
      (Fintype.card G : ℝ)*FiniteKernelEnergy.energy (fun i j g => W i j g-V i j g) := by
  have hterm (i j : Fin n) :
      ‖(characterMatrix W χ-characterMatrix V χ) i j‖^2 ≤
        (n : ℝ)⁻¹^2 * ((Fintype.card G : ℝ)*∑ g, (W i j g-V i j g)^2) := by
    simp only [Matrix.sub_apply, characterMatrix, ← mul_sub, norm_mul,
      norm_inv, Complex.norm_natCast, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (FiniteLaw.norm_fourierCoeff_sub_sq_le (W i j) (V i j) χ) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hterm i j))
  simp only [← Finset.mul_sum] at hsum
  simpa only [MatrixEnergy.energy, FiniteKernelEnergy.energy, mul_left_comm] using hsum

/-- The Fourier square error, with constants independent of the number of vertices. -/
theorem characterMatrix_square_difference_energy_le (W V : FiniteCochainKernel n G)
    {θ : ℝ} (hθ : 0 ≤ θ) (h : CoordinateCutClose W V θ) (χ : AddChar G ℂ) :
    MatrixEnergy.energy (characterMatrix W χ^2-characterMatrix V χ^2) ≤
      10*(Fintype.card G : ℝ)^4*θ := by
  rw [← characterMatrix_square, ← characterMatrix_square]
  have he := characterMatrix_difference_energy_le (square W) (square V) χ
  have hc := mul_le_mul_of_nonneg_left (energy_square_sub_le W V hθ h)
    (show (0 : ℝ) ≤ Fintype.card G from Nat.cast_nonneg _)
  exact he.trans (by nlinarith [hc])

theorem averagedKernel_operator_norm_sq_sub_le {B : Type*} (b : Fin n → B)
    (W : FiniteCochainKernel n G) (hW : W.Symmetric) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : CoordinateCutClose W (averagedKernel b W) θ) (χ : AddChar G ℂ) :
    |‖matrixOperator (characterMatrix W χ)‖^2-
      ‖matrixOperator (characterMatrix (averagedKernel b W) χ)‖^2| ≤
        Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) := by
  exact (MatrixEnergy.operator_norm_sq_sub_le _ _ (characterMatrix_isHermitian W hW χ)
    (characterMatrix_isHermitian _ (averagedKernel_symmetric b W hW) χ)).trans
      (Real.sqrt_le_sqrt (characterMatrix_square_difference_energy_le W _ hθ h χ))

theorem averagedKernel_trace_cube_sub_le {B : Type*} (b : Fin n → B)
    (W : FiniteCochainKernel n G) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : CoordinateCutClose W (averagedKernel b W) θ) (χ : AddChar G ℂ) :
    |(characterMatrix W χ^3).trace.re-(characterMatrix (averagedKernel b W) χ^3).trace.re| ≤
      Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) := by
  exact (MatrixEnergy.trace_cube_compression_sub_le _ _ (projectionMatrix b)
    (projectionMatrix_idempotent b) (characterMatrix_averagedKernel b W χ)
    (characterMatrix_energy_le_one W χ)).trans
      (Real.sqrt_le_sqrt (characterMatrix_square_difference_energy_le W _ hθ h χ))

/-- Both spectral gaps survive coarse averaging at a sufficiently fine cut scale. -/
theorem averagedKernel_defect_gap {B : Type*} (b : Fin n → B)
    (W : FiniteCochainKernel n G) (hW : W.Symmetric)
    {θ η δ : ℝ} (hθ : 0 ≤ θ) (hη : 0 < η) (hδ : 0 < δ)
    (h : CoordinateCutClose W (averagedKernel b W) θ)
    (hsmallη : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/2)
    (hsmallδ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ δ/2)
    (χ : AddChar G ℂ)
    (hnorm : η ≤ ‖matrixOperator (characterMatrix W χ)‖)
    (htrace : (characterMatrix W χ^3).trace.re ≤ 1-δ) :
    ApproximateProjection.gap (η/2) (δ/2)^2 ≤
      (Fintype.card G : ℝ)*defectEnergy (averagedKernel b W) := by
  have hop := (abs_le.mp (averagedKernel_operator_norm_sq_sub_le b W hW hθ h χ)).2
  have ht := (abs_le.mp (averagedKernel_trace_cube_sub_le b W hθ h χ)).1
  have hnorm' : η/2 ≤ ‖matrixOperator (characterMatrix (averagedKernel b W) χ)‖ := by
    have hs := pow_le_pow_left₀ (le_of_lt hη) hnorm 2
    nlinarith [norm_nonneg (matrixOperator (characterMatrix (averagedKernel b W) χ))]
  have htrace' : (characterMatrix (averagedKernel b W) χ^3).trace.re ≤ 1-δ/2 := by linarith
  exact defectEnergy_ge_gap _ (averagedKernel_symmetric b W hW) χ
    (by positivity) (by positivity) htrace' hnorm'

/-- The positive coarse defect threshold for a regular cochain far from uniformity. -/
def regularDefectGap (G : Type*) [AddCommGroup G] [Fintype G] (η ρ : ℝ) : ℝ :=
  ApproximateProjection.gap (η/4) (RegularTraceGap.characterGap G*ρ)^2 /
    (Fintype.card G : ℝ)

omit [NeZero n] in
theorem regularDefectGap_pos {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    0 < regularDefectGap G η ρ := by
  unfold regularDefectGap
  apply div_pos
  · exact sq_pos_of_pos (ApproximateProjection.gap_pos (by positivity)
      (mul_pos RegularTraceGap.characterGap_pos hρ))
  · positivity

/-- The actual regular cochain retains a positive convolution defect after averaging. -/
theorem regular_averagedKernel_defect_gap {p : ℕ} [Fact p.Prime]
    (hG : IsAddPGroup p G) {B : Type*} (b : Fin n → B)
    {ρ η θ : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hθ : 0 ≤ θ)
    {f : Cochain n G} (hf : Cochain.Regular p ρ f) (hnorm : η ≤ characterNorm f)
    (h : CoordinateCutClose (uniformDiagonal f) (averagedKernel b (uniformDiagonal f)) θ)
    (hsmallη : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/8)
    (hsmallρ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ RegularTraceGap.characterGap G*ρ) :
    regularDefectGap G η ρ ≤ defectEnergy (averagedKernel b (uniformDiagonal f)) := by
  obtain ⟨χ,hχ,hχnorm⟩ := CharacterConcentration.exists_large_character f
    (show 0 ≤ η/2 by positivity) (by linarith)
  have hκ : 0 < RegularTraceGap.characterGap G := RegularTraceGap.characterGap_pos
  have ht := RegularTraceGap.regular_kernel_trace_cube_le
    (Nat.pos_of_ne_zero (NeZero.ne n)) hG hf χ hχ
  have hop : η/2 ≤ ‖matrixOperator (characterMatrix (uniformDiagonal f) χ)‖ := by
    rw [characterMatrix_uniformDiagonal f χ hχ]
    exact hχnorm.le
  have hd := averagedKernel_defect_gap b (uniformDiagonal f) (uniformDiagonal_symmetric f)
    hθ (show 0 < η/2 by positivity) (show 0 < 2*RegularTraceGap.characterGap G*ρ by positivity)
    h (by nlinarith [hsmallη]) (by nlinarith [hsmallρ]) χ hop ht
  apply (div_le_iff₀ (show (0 : ℝ) < Fintype.card G by positivity)).mpr
  convert hd using 1 <;> ring_nf

end Hypertrees.FiniteCochainKernel
