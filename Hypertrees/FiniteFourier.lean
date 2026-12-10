import Hypertrees.FiniteLaw
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FieldSimp

/-!
# Finite Fourier control of total variation

Fourier coefficients use the manuscript's positive-character convention.
The inversion and TV estimate are proved from character orthogonality.
No operator-norm estimate is assumed or asserted in this module.
-/

open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Hypertrees.FiniteLaw

variable {G : Type*} [AddCommGroup G] [Fintype G]

def fourierCoeff (μ : FiniteLaw G) (χ : AddChar G ℂ) : ℂ :=
  ∑ g, (μ g : ℂ) * χ g

@[simp] theorem fourierCoeff_zero (μ : FiniteLaw G) : fourierCoeff μ 0 = 1 := by
  simp [fourierCoeff, ← Complex.ofReal_sum, μ.total]

/-- Fourier inversion with the group order kept as a multiplicative factor. -/
theorem fourier_inversion_mul (μ : FiniteLaw G) (g : G) :
    ∑ χ : AddChar G ℂ, fourierCoeff μ χ * χ (-g) =
      (Fintype.card G : ℂ) * (μ g : ℂ) := by
  unfold fourierCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← AddChar.map_add_eq_mul, ← Finset.mul_sum]
  simp_rw [AddChar.sum_apply_eq_ite, add_neg_eq_zero]
  simp [mul_comm]

theorem fourier_inversion_nontrivial (μ : FiniteLaw G) (g : G) :
    ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), fourierCoeff μ χ * χ (-g) =
      (Fintype.card G : ℂ) * (μ g : ℂ) - 1 := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (AddChar G ℂ))
    (fun χ => fourierCoeff μ χ * χ (-g)) (Finset.mem_univ 0)
  simp only [fourierCoeff_zero, AddChar.zero_apply, mul_one] at h
  rw [fourier_inversion_mul] at h
  exact eq_sub_iff_add_eq.mpr h

/-- Pointwise deviation from uniformity is bounded by the nontrivial Fourier
coefficients, with the exact `1/|G|` normalization. -/
theorem abs_mass_sub_uniform_le_fourier (μ : FiniteLaw G) (g : G) :
    |μ g - (Fintype.card G : ℝ)⁻¹| ≤
      (Fintype.card G : ℝ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖fourierCoeff μ χ‖ := by
  have hq : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := G)
  have hid : (μ g : ℂ) - (Fintype.card G : ℂ)⁻¹ =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), fourierCoeff μ χ * χ (-g) := by
    rw [fourier_inversion_nontrivial]
    field_simp
  have hsum := norm_sum_le (Finset.univ.erase (0 : AddChar G ℂ))
    (fun χ => fourierCoeff μ χ * χ (-g))
  simp only [norm_mul, AddChar.norm_apply, mul_one] at hsum
  have h := mul_le_mul_of_nonneg_left hsum (norm_nonneg ((Fintype.card G : ℂ)⁻¹))
  rw [← norm_mul, ← hid] at h
  have hcast : (μ g : ℂ) - (Fintype.card G : ℂ)⁻¹ =
      ((μ g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
  simpa using h

/-- The exact finite Fourier bound used before estimating character operators. -/
theorem tv_uniform_le_fourier (μ : FiniteLaw G) :
    tv μ uniform ≤
      (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖fourierCoeff μ χ‖) / 2 := by
  have h := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset G)) =>
    abs_mass_sub_uniform_le_fourier μ g
  have hq : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := G)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hq, one_mul] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

end Hypertrees.FiniteLaw

#print axioms Hypertrees.FiniteLaw.fourier_inversion_mul
#print axioms Hypertrees.FiniteLaw.tv_uniform_le_fourier
