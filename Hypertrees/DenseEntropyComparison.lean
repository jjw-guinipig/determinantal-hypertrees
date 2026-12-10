import Hypertrees.DenseConvolution

/-!
# The deterministic analytic entropy comparison

For an actual normalized finite cochain kernel W, put V = |G|(W*W)-1.
The manuscript's functional Phi satisfies
`Phi(W) <= 4 (|G| omega + |G|² omega²) I(W)`.
This file proves that comparison from the actual convolution, Fourier,
operator-norm, and entropy inequalities.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

namespace FiniteKernelEnergy

variable {n : ℕ} {G : Type*} [Fintype G]

/-- The mean bilinear pairing, summed over the group coordinate. -/
def pairing (A B : Fin n → Fin n → G → ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, ∑ g, A i j g * B i j g

/-- Squared L² energy in the uniform vertex-pair measure. -/
def energy (A : Fin n → Fin n → G → ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, ∑ g, (A i j g)^2

theorem energy_nonneg (A : Fin n → Fin n → G → ℝ) : 0 ≤ energy A := by
  unfold energy
  positivity

theorem energy_const_mul (A : Fin n → Fin n → G → ℝ) (c : ℝ) :
    energy (fun i j g => c * A i j g) = c ^ 2 * energy A := by
  simp only [energy, mul_pow, ← Finset.mul_sum]
  ring

/-- Cauchy--Schwarz with the exact vertex-pair normalization. -/
theorem pairing_sq_le (A B : Fin n → Fin n → G → ℝ) :
    pairing A B ^ 2 ≤ energy A * energy B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n × (Fin n × G)))
    (fun x => A x.1 x.2.1 x.2.2) (fun x => B x.1 x.2.1 x.2.2)
  simp only [Fintype.sum_prod_type] at h
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg ((n : ℝ)⁻¹ ^ 2))
  unfold pairing energy
  nlinarith

/-- An energy contraction turns Cauchy--Schwarz into a linear energy bound. -/
theorem abs_pairing_le_of_energy_le (A B : Fin n → Fin n → G → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hB : energy B ≤ c ^ 2 * energy A) :
    |pairing A B| ≤ c * energy A := by
  have h := pairing_sq_le A B
  have hm := mul_le_mul_of_nonneg_left hB (energy_nonneg A)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc (energy_nonneg A))).mp
  rw [sq_abs]
  nlinarith

end FiniteKernelEnergy

namespace FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

/-- The centered kernel `X = W - 1/|G|`. -/
def centeredFunction (W : FiniteCochainKernel n G) : Fin n → Fin n → G → ℝ :=
  fun i j g => W i j g - (Fintype.card G : ℝ)⁻¹

/-- The convolution fluctuation `V = |G|(W*W)-1`. -/
def convolutionFluctuation (W : FiniteCochainKernel n G) : Fin n → Fin n → G → ℝ :=
  fun i j g => (Fintype.card G : ℝ) * centeredFunction (square W) i j g

/-- The analytic trace functional from the manuscript. -/
def analyticFunctional (W : FiniteCochainKernel n G) : ℝ :=
  |FiniteKernelEnergy.pairing (fun i j g => W i j g) (convolutionFluctuation W)| +
    FiniteKernelEnergy.pairing (fun i j g => W i j g)
      (fun i j g => convolutionFluctuation W i j g ^ 2)

omit [NeZero n] [AddCommGroup G] in
@[simp] theorem centeredFunction_energy (W : FiniteCochainKernel n G) :
    FiniteKernelEnergy.energy (centeredFunction W) = centeredEnergy W := rfl

theorem convolutionFluctuation_energy (W : FiniteCochainKernel n G) :
    FiniteKernelEnergy.energy (convolutionFluctuation W) =
      (Fintype.card G : ℝ)^2 * centeredEnergy (square W) := by
  exact FiniteKernelEnergy.energy_const_mul (centeredFunction (square W)) _

theorem convolutionFluctuation_sum (W : FiniteCochainKernel n G) (i j : Fin n) :
    ∑ g, convolutionFluctuation W i j g = 0 := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [convolutionFluctuation, centeredFunction, ← Finset.mul_sum,
    Finset.sum_sub_distrib, FiniteLaw.total, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hq, sub_self, mul_zero]

/-- The zero-sum fluctuation pairs equally with `W` and its centered part. -/
theorem pairing_convolutionFluctuation_eq (W : FiniteCochainKernel n G) :
    FiniteKernelEnergy.pairing (fun i j g => W i j g) (convolutionFluctuation W) =
      FiniteKernelEnergy.pairing (centeredFunction W) (convolutionFluctuation W) := by
  unfold FiniteKernelEnergy.pairing
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [centeredFunction, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    convolutionFluctuation_sum, mul_zero, sub_zero]

/-- Since each mass of `W` is at most one, the weighted square term is bounded
by the full convolution-fluctuation energy. -/
theorem pairing_fluctuation_sq_le (W : FiniteCochainKernel n G) :
    FiniteKernelEnergy.pairing (fun i j g => W i j g)
        (fun i j g => convolutionFluctuation W i j g ^ 2) ≤
      FiniteKernelEnergy.energy (convolutionFluctuation W) := by
  apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg ((n : ℝ)⁻¹))
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro g _
  exact (mul_le_mul_of_nonneg_right ((W i j).mass_le_one g) (sq_nonneg _)).trans_eq (one_mul _)

/-- The first analytic term is controlled by `|G| omega` times the centered energy. -/
theorem abs_pairing_fluctuation_le (W : FiniteCochainKernel n G)
    {ω : ℝ} (hω : 0 ≤ ω)
    (hbound : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖matrixOperator (characterMatrix W χ)‖ ≤ ω) :
    |FiniteKernelEnergy.pairing (fun i j g => W i j g) (convolutionFluctuation W)| ≤
      (Fintype.card G : ℝ) * ω * centeredEnergy W := by
  rw [pairing_convolutionFluctuation_eq]
  apply FiniteKernelEnergy.abs_pairing_le_of_energy_le _ _ (mul_nonneg (by positivity) hω)
  rw [convolutionFluctuation_energy, centeredFunction_energy, mul_pow]
  have h := mul_le_mul_of_nonneg_left (centeredEnergy_square_le W hω hbound)
    (sq_nonneg (Fintype.card G : ℝ))
  nlinarith

/-- The finite-kernel entropy comparison with the manuscript's constants. -/
theorem analyticFunctional_le_rate (W : FiniteCochainKernel n G)
    {ω : ℝ} (hω : 0 ≤ ω)
    (hbound : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖matrixOperator (characterMatrix W χ)‖ ≤ ω) :
    analyticFunctional W ≤
      4 * ((Fintype.card G : ℝ) * ω + (Fintype.card G : ℝ)^2 * ω^2) * rate W := by
  have hfirst := abs_pairing_fluctuation_le W hω hbound
  have hsecond := pairing_fluctuation_sq_le W
  rw [convolutionFluctuation_energy] at hsecond
  have hconv := mul_le_mul_of_nonneg_left (centeredEnergy_square_le W hω hbound)
    (sq_nonneg (Fintype.card G : ℝ))
  have hc : 0 ≤ (Fintype.card G : ℝ) * ω + (Fintype.card G : ℝ)^2 * ω^2 := by positivity
  have hent := mul_le_mul_of_nonneg_left (centeredEnergy_le_four_rate W) hc
  unfold analyticFunctional
  nlinarith

/-- A small actual character norm gives the pointwise variational inequality
`Phi <= I`, before the separate large-deviation step. -/
theorem analyticFunctional_le_rate_of_small_norm (W : FiniteCochainKernel n G)
    {ω : ℝ} (hω : 0 ≤ ω)
    (hbound : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖matrixOperator (characterMatrix W χ)‖ ≤ ω)
    (hsmall : 4 * ((Fintype.card G : ℝ) * ω + (Fintype.card G : ℝ)^2 * ω^2) ≤ 1) :
    analyticFunctional W ≤ rate W := by
  exact (analyticFunctional_le_rate W hω hbound).trans
    ((mul_le_mul_of_nonneg_right hsmall (rate_nonneg W)).trans_eq (one_mul _))

end FiniteCochainKernel
end Hypertrees
