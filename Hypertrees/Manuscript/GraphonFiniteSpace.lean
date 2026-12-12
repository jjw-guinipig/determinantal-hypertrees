import Hypertrees.Manuscript.GraphonSmoothedEntropy
import Hypertrees.Manuscript.GraphonTrace
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite probability spaces as measurable cochain kernels

The measure is the actual uniform probability measure on the vertices.
The identities identify the continuum integrals with the existing normalized
finite quantities. They do not postulate a cut topology or an empirical LDP.
-/

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

namespace Hypertrees.Manuscript.Graphon.FiniteSpace

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Uniform probability measure on a nonempty finite vertex space. -/
def vertexMeasure (n : ℕ) : Measure (Fin n) :=
  ProbabilityTheory.uniformOn Set.univ

instance [NeZero n] : IsProbabilityMeasure (vertexMeasure n) := by
  unfold vertexMeasure
  infer_instance

theorem integral_vertex [NeZero n] (f : Fin n → ℝ) :
    (∫ i, f i ∂vertexMeasure n) = (n : ℝ)⁻¹ * ∑ i, f i := by
  rw [integral_fintype Integrable.of_finite]
  simp [vertexMeasure, measureReal_def, ProbabilityTheory.uniformOn_univ,
    ← Finset.mul_sum]

theorem integral_vertex_complex [NeZero n] (f : Fin n → ℂ) :
    (∫ i, f i ∂vertexMeasure n) = (n : ℂ)⁻¹ * ∑ i, f i := by
  rw [integral_fintype Integrable.of_finite]
  simp [vertexMeasure, measureReal_def, ProbabilityTheory.uniformOn_univ,
    Complex.real_smul, ← Finset.mul_sum]

theorem integral_vertex_prod [NeZero n] (f : Fin n × Fin n → ℝ) :
    (∫ xy, f xy ∂(vertexMeasure n).prod (vertexMeasure n)) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, f (i,j) := by
  rw [integral_prod f Integrable.of_finite]
  simp_rw [integral_vertex]
  rw [← Finset.mul_sum]
  ring

/-- An actual finite kernel, regarded as a measurable probability-valued kernel. -/
def ofFinite (W : FiniteCochainKernel n G) : Kernel (Fin n) G where
  law xy := W xy.1 xy.2
  measurable_mass _ := measurable_of_countable _

private theorem kernel_ext {U V : Kernel (Fin n) G} (h : U.law = V.law) : U = V := by
  cases U
  cases V
  cases h
  rfl

@[simp] theorem ofFinite_law (W : FiniteCochainKernel n G) (i j : Fin n) :
    (ofFinite W).law (i,j) = W i j := rfl

theorem symmetric_ofFinite [NeZero n] (W : FiniteCochainKernel n G)
    (hW : W.Symmetric) : Symmetric (vertexMeasure n) (ofFinite W) :=
  ae_of_all _ fun xy g => hW xy.1 xy.2 g

theorem square_ofFinite [NeZero n] (W : FiniteCochainKernel n G) :
    square (vertexMeasure n) (ofFinite W) = ofFinite (FiniteCochainKernel.square W) := by
  apply kernel_ext
  funext xy
  apply FiniteLaw.ext
  intro g
  change (∫ z, (W xy.1 z).convolution (W z xy.2) g ∂vertexMeasure n) =
    (n : ℝ)⁻¹ * ∑ z, (W xy.1 z).convolution (W z xy.2) g
  exact integral_vertex _

theorem rate_ofFinite [NeZero n] (W : FiniteCochainKernel n G) :
    rate (vertexMeasure n) (ofFinite W) = FiniteCochainKernel.rate W := by
  unfold rate FiniteCochainKernel.rate
  rw [integral_vertex_prod]
  simp only [ofFinite]
  ring

theorem residualEnergy_ofFinite [NeZero n] (W : FiniteCochainKernel n G) :
    residualEnergy (vertexMeasure n) (ofFinite W) =
      FiniteCochainKernel.defectEnergy W := by
  unfold residualEnergy FiniteCochainKernel.defectEnergy
  rw [square_ofFinite, integral_vertex_prod]
  rfl

theorem smoothedEntropy_ofFinite [NeZero n] (W : FiniteCochainKernel n G) (a : ℝ) :
    smoothedEntropy (vertexMeasure n) (ofFinite W) a =
      FiniteCochainKernel.smoothedEntropy W a := by
  unfold smoothedEntropy FiniteCochainKernel.smoothedEntropy
  rw [square_ofFinite, integral_vertex_prod]
  rfl

theorem smoothedLogFunctional_ofFinite [NeZero n]
    (W : FiniteCochainKernel n G) {a : ℝ} (ha : 0 < a) :
    smoothedLogFunctional (vertexMeasure n) (ofFinite W) a =
      FiniteCochainKernel.smoothedLogFunctional W a := by
  rw [smoothedLogFunctional_eq _ _ ha,
    FiniteCochainKernel.smoothedLogFunctional_eq _ ha,
    rate_ofFinite, smoothedEntropy_ofFinite]

theorem energy_ofFinite [NeZero n] (W : FiniteCochainKernel n G) (χ : AddChar G ℂ) :
    energy (vertexMeasure n) (ofFinite W) χ =
      ∑ i, ∑ j, ‖FiniteCochainKernel.characterMatrix W χ i j‖ ^ 2 := by
  unfold energy
  rw [integral_vertex_prod]
  simp only [character, ofFinite, FiniteCochainKernel.characterMatrix,
    norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]

theorem cubicTrace_ofFinite [NeZero n] (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    cubicTrace (vertexMeasure n) (ofFinite W) χ =
      (FiniteCochainKernel.characterMatrix W χ ^ 3).trace.re := by
  unfold cubicTrace
  simp_rw [← character_square (vertexMeasure n) (ofFinite W) χ]
  rw [square_ofFinite, integral_vertex_prod]
  have hp : FiniteCochainKernel.characterMatrix W χ ^ 3 =
      FiniteCochainKernel.characterMatrix (FiniteCochainKernel.square W) χ *
        FiniteCochainKernel.characterMatrix W χ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ,
      ← FiniteCochainKernel.characterMatrix_square]
  rw [hp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hn : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  simp only [character, ofFinite, FiniteCochainKernel.characterMatrix, hn,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, zero_add]
  ring

end Hypertrees.Manuscript.Graphon.FiniteSpace
