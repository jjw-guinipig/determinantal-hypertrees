import Hypertrees.DenseProjectionGap
import Hypertrees.EntropyQuadratic

/-!
# The finite kernel rate function and the cochain embedding

The rate is one half the mean entropy relative to uniform labels. The
quadratic estimate has exactly the manuscript's factor four. A cochain is
embedded as a normalized kernel by filling diagonal blocks with label zero;
the resulting character operator differs from the already formalized
zero-diagonal cochain operator by precisely `I/n`.
-/

open scoped BigOperators Classical ComplexConjugate ENNReal

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees
namespace FiniteLaw

variable {G : Type*} [AddCommGroup G] [Fintype G]

@[simp] theorem fourierCoeff_pure (g : G) (χ : AddChar G ℂ) :
    fourierCoeff (pure g) χ = χ g := by
  simp [fourierCoeff, pure, apply_ite]

omit [AddCommGroup G] in
@[simp] theorem uniformEntropy_pure (g : G) :
    uniformEntropy (pure g) = Real.log (Fintype.card G) := by
  simp [uniformEntropy, pure]

/-- The nontrivial Fourier coefficient is the Fourier transform of deviation
from the uniform mass function. -/
theorem fourierCoeff_eq_centered (μ : FiniteLaw G) (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    fourierCoeff μ χ =
      ∑ g, ((μ g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * χ g := by
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [(AddChar.sum_eq_zero_iff_ne_zero).2 hχ, mul_zero, sub_zero]
  rfl

/-- Finite Cauchy--Schwarz bounds the Fourier coefficient by the deviation
energy, with the exact factor `|G|`. -/
theorem norm_fourierCoeff_sq_le_centered_energy (μ : FiniteLaw G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ‖fourierCoeff μ χ‖ ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ g, (μ g - (Fintype.card G : ℝ)⁻¹)^2 := by
  have hn : ‖fourierCoeff μ χ‖ ≤ ∑ g, |μ g - (Fintype.card G : ℝ)⁻¹| := by
    rw [fourierCoeff_eq_centered μ χ hχ]
    simpa only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
      Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset G)
        (fun g => ((μ g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * χ g)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun _ => (1 : ℝ)) (fun g => |μ g - (Fintype.card G : ℝ)⁻¹|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs

end FiniteLaw

namespace FiniteCochainKernel

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The normalized finite rate function. -/
def rate (W : FiniteCochainKernel n G) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 / 2 * ∑ i, ∑ j, FiniteLaw.uniformEntropy (W i j)

/-- Squared `L²` distance from the uniform kernel. -/
def centeredEnergy (W : FiniteCochainKernel n G) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, ∑ g, (W i j g - (Fintype.card G : ℝ)⁻¹)^2

theorem rate_nonneg (W : FiniteCochainKernel n G) : 0 ≤ rate W := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => FiniteLaw.uniformEntropy_nonneg (W i j))

omit [AddCommGroup G] in
theorem centeredEnergy_nonneg (W : FiniteCochainKernel n G) : 0 ≤ centeredEnergy W := by
  unfold centeredEnergy
  positivity

/-- The exact quadratic entropy comparison used in the dense proof. -/
theorem centeredEnergy_le_four_rate (W : FiniteCochainKernel n G) :
    centeredEnergy W ≤ 4 * rate W := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      FiniteLaw.sum_sq_sub_uniform_le_two_entropy (W i j)))
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg ((n : ℝ)⁻¹))
  simp only [← Finset.mul_sum] at hm
  unfold centeredEnergy rate
  nlinarith

/-- The entropy rate vanishes exactly at the uniform kernel. -/
theorem rate_eq_zero_iff [NeZero n] (W : FiniteCochainKernel n G) :
    rate W = 0 ↔ ∀ i j, W i j = FiniteLaw.uniform := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ ^ 2 / 2 := by positivity
  rw [rate, mul_eq_zero, or_iff_right hpos.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      Finset.sum_nonneg fun j _ => FiniteLaw.uniformEntropy_nonneg (W i j))]
  simp only [Finset.mem_univ, forall_const]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => FiniteLaw.uniformEntropy_nonneg (W _ j))]
  simp only [Finset.mem_univ, forall_const, FiniteLaw.uniformEntropy_eq_zero_iff]

/-- A cochain's normalized completion; its diagonal cells have label zero. -/
def ofCochain (f : Cochain n G) : FiniteCochainKernel n G :=
  fun i j => FiniteLaw.pure (f i j)

theorem ofCochain_symmetric (f : Cochain n G) : (ofCochain f).Symmetric := by
  intro i j g
  simp only [ofCochain, FiniteLaw.pure, Cochain.apply_reverse f i j,
    neg_inj]

theorem characterMatrix_ofCochain (f : Cochain n G) (χ : AddChar G ℂ) :
    characterMatrix (ofCochain f) χ =
      normalizedCharacterMatrix f χ + (n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [characterMatrix, ofCochain, normalizedCharacterMatrix, Hypertrees.characterMatrix]
  · simp [characterMatrix, ofCochain, normalizedCharacterMatrix,
      Hypertrees.characterMatrix, hij]

/-- Filling diagonal blocks has precisely the expected `1/n` operator error. -/
theorem opNorm_ofCochain_le (f : Cochain n G) (χ : AddChar G ℂ) :
    ‖matrixOperator (characterMatrix (ofCochain f) χ)‖ ≤
      ‖matrixOperator (normalizedCharacterMatrix f χ)‖ + (n : ℝ)⁻¹ := by
  rw [characterMatrix_ofCochain]
  unfold matrixOperator
  rw [map_add, map_smul, map_one]
  apply (norm_add_le _ _).trans
  have hn : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by simp
  rw [norm_smul, hn]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n))) (by positivity)).trans_eq (mul_one _)

/-- Deterministic labels have maximal local entropy. -/
theorem rate_ofCochain [NeZero n] (f : Cochain n G) :
    rate (ofCochain f) = Real.log (Fintype.card G) / 2 := by
  simp only [rate, ofCochain, FiniteLaw.uniformEntropy_pure,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

end FiniteCochainKernel
end Hypertrees
