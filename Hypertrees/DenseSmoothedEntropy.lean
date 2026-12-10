import Hypertrees.DenseEntropyGap
import Hypertrees.DensePhiCounting

/-!
# A quantitative smoothed entropy inequality

Adding a positive constant to the convolution law is normalized explicitly.
Pinsker's quadratic bound then controls the actual smoothed logarithmic
functional, with errors that are uniform in the number of vertices.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

namespace FiniteLaw

variable {G : Type*} [Fintype G] [Nonempty G]

/-- The normalized law after adding the same positive mass to every label. -/
def smoothedLaw (ν : FiniteLaw G) {a : ℝ} (ha : 0 < a) : FiniteLaw G where
  mass g := (ν g + a) / (1 + (Fintype.card G : ℝ)*a)
  nonneg g := div_nonneg (by linarith [ν.nonneg g]) (by positivity)
  total := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ν.total]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact div_self (by positivity)

theorem smoothedLaw_pos (ν : FiniteLaw G) {a : ℝ} (ha : 0 < a) (g : G) :
    0 < smoothedLaw ν ha g := by
  exact div_pos (by linarith [ν.nonneg g]) (by positivity)

/-- The real entropy relative to the unnormalized positive denominator. -/
def smoothedRelativeEntropy (μ ν : FiniteLaw G) (a : ℝ) : ℝ :=
  ∑ g, μ g * Real.log (μ g / (ν g + a))

/-- The corresponding log likelihood relative to uniform labels. -/
def smoothedCrossEntropy (μ ν : FiniteLaw G) (a : ℝ) : ℝ :=
  ∑ g, μ g * Real.log ((Fintype.card G : ℝ) * (ν g + a))

/-- Normalizing the smoothed law adds exactly one logarithmic mass correction. -/
theorem logRatio_smoothedLaw (μ ν : FiniteLaw G) {a : ℝ} (ha : 0 < a) :
    (∑ g, μ g * Real.log (μ g / smoothedLaw ν ha g)) =
      smoothedRelativeEntropy μ ν a + Real.log (1 + (Fintype.card G : ℝ)*a) := by
  have hp (g : G) : μ g * Real.log (μ g / smoothedLaw ν ha g) =
      μ g * Real.log (μ g / (ν g + a)) +
      μ g * Real.log (1 + (Fintype.card G : ℝ)*a) := by
    by_cases hm : μ g = 0
    · simp only [hm, zero_mul, zero_add]
    · have hν : ν g + a ≠ 0 := ne_of_gt (by linarith [ν.nonneg g])
      have hd : 1 + (Fintype.card G : ℝ)*a ≠ 0 := by positivity
      change μ g * Real.log (μ g / ((ν g + a) / (1 + (Fintype.card G : ℝ)*a))) = _
      rw [Real.log_div hm (div_ne_zero hν hd), Real.log_div hν hd, Real.log_div hm hν]
      ring
  simp only [hp, Finset.sum_add_distrib, ← Finset.sum_mul, μ.total, one_mul,
    smoothedRelativeEntropy]

/-- Smoothing changes each coordinate by at most `|G| a`. -/
theorem abs_smoothedLaw_sub_le (ν : FiniteLaw G) {a : ℝ} (ha : 0 < a) (g : G) :
    |smoothedLaw ν ha g - ν g| ≤ (Fintype.card G : ℝ)*a := by
  let q : ℝ := Fintype.card G
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hd : 0 < 1+q*a := by positivity
  have he : smoothedLaw ν ha g - ν g = a * (1-q*ν g) / (1+q*a) := by
    change (ν g+a)/(1+q*a)-ν g = _
    field_simp
    ring
  have hn : |1-q*ν g| ≤ q := by
    apply abs_le.mpr
    constructor <;> nlinarith [ν.nonneg g, ν.mass_le_one g]
  rw [he, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hd]
  calc
    _ ≤ a*q/(1+q*a) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn ha.le) hd.le
    _ ≤ a*q := (div_le_iff₀ hd).2 (by
      have hh : 1 ≤ 1+q*a := by nlinarith
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ a*q)
      simpa only [mul_one] using hh')
    _ = _ := mul_comm a q

/-- A uniform smoothed Pinsker bound, including the explicit smoothing loss. -/
theorem smoothedRelativeEntropy_ge (μ ν : FiniteLaw G) {a : ℝ} (ha : 0 < a) :
    (∑ g, (μ g-ν g)^2)/4 - (Fintype.card G : ℝ)^3*a^2/2 -
      (Fintype.card G : ℝ)*a ≤ smoothedRelativeEntropy μ ν a := by
  let νa := smoothedLaw ν ha
  have hdom : Dominated μ νa := by
    intro g hg
    exact False.elim ((smoothedLaw_pos ν ha g).ne' hg)
  have hKL := sum_sq_sub_le_two_logRatio μ νa hdom
  rw [logRatio_smoothedLaw μ ν ha] at hKL
  have hs : (∑ g, (μ g-ν g)^2) ≤
      2 * (∑ g, (μ g-νa g)^2) + 2*(Fintype.card G : ℝ)^3*a^2 := by
    calc
      _ ≤ ∑ g, (2*(μ g-νa g)^2 + 2*((Fintype.card G : ℝ)*a)^2) := by
        apply Finset.sum_le_sum
        intro g _
        have h := abs_smoothedLaw_sub_le ν ha g
        have hsq : (νa g-ν g)^2 ≤ ((Fintype.card G : ℝ)*a)^2 := by
          rw [← sq_abs (νa g-ν g)]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        nlinarith [sq_nonneg ((μ g-νa g)-(νa g-ν g))]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring
  have hlog : Real.log (1 + (Fintype.card G : ℝ)*a) ≤ (Fintype.card G : ℝ)*a := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos
      (by positivity : 0 < 1 + (Fintype.card G : ℝ)*a)
  nlinarith

/-- Entropy minus the smoothed log likelihood is the smoothed relative entropy. -/
theorem uniformEntropy_sub_smoothedCrossEntropy (μ ν : FiniteLaw G) {a : ℝ} (ha : 0 < a) :
    uniformEntropy μ - smoothedCrossEntropy μ ν a = smoothedRelativeEntropy μ ν a := by
  unfold uniformEntropy smoothedCrossEntropy smoothedRelativeEntropy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hμ : μ g = 0
  · simp only [hμ, zero_mul, sub_zero]
  · have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
    have hν : ν g+a ≠ 0 := ne_of_gt (by linarith [ν.nonneg g])
    rw [Real.log_mul hq hμ, Real.log_mul hq hν, Real.log_div hμ hν]
    ring

end FiniteLaw

namespace FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

/-- Smoothed relative entropy for the actual finite kernel and its convolution. -/
def smoothedEntropy (W : FiniteCochainKernel n G) (a : ℝ) : ℝ :=
  (n : ℝ)⁻¹^2 * ∑ i, ∑ j, (W i j).smoothedRelativeEntropy (square W i j) a

/-- Smoothed logarithmic determinant functional, with uniform-reference factor `q`. -/
def smoothedLogFunctional (W : FiniteCochainKernel n G) (a : ℝ) : ℝ :=
  FiniteKernelEnergy.pairing (fun i j g => W i j g)
    (fun i j g => Real.log ((Fintype.card G : ℝ) * (square W i j g + a)))

/-- The normalized entropy identity uses exactly the paper's one-half rate convention. -/
theorem smoothedLogFunctional_eq (W : FiniteCochainKernel n G) {a : ℝ} (ha : 0 < a) :
    smoothedLogFunctional W a = 2*rate W - smoothedEntropy W a := by
  have hp (i j : Fin n) := FiniteLaw.uniformEntropy_sub_smoothedCrossEntropy
    (W i j) (square W i j) ha
  unfold smoothedEntropy
  simp_rw [← hp, Finset.sum_sub_distrib]
  unfold smoothedLogFunctional FiniteKernelEnergy.pairing rate FiniteLaw.smoothedCrossEntropy
  ring

/-- The kernel smoothing loss is independent of the number of vertices. -/
theorem smoothedEntropy_ge_defect (W : FiniteCochainKernel n G) {a : ℝ} (ha : 0 < a) :
    defectEnergy W / 4 - (Fintype.card G : ℝ)^3*a^2/2 -
      (Fintype.card G : ℝ)*a ≤ smoothedEntropy W a := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum : (∑ i, ∑ j, ((∑ g, (W i j g-square W i j g)^2)/4 -
      (Fintype.card G : ℝ)^3*a^2/2 - (Fintype.card G : ℝ)*a)) ≤
      ∑ i, ∑ j, (W i j).smoothedRelativeEntropy (square W i j) a := by
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      FiniteLaw.smoothedRelativeEntropy_ge (W i j) (square W i j) ha))
  have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg ((n : ℝ)⁻¹))
  have hconst (c : ℝ) : (n : ℝ)⁻¹^2 * ((n : ℝ)*((n : ℝ)*c)) = c := by field_simp
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub] at h
  simp only [← mul_div_assoc, hconst] at h
  simpa only [defectEnergy, smoothedEntropy, mul_div_assoc] using h

end FiniteCochainKernel
end Hypertrees
