import Hypertrees.Manuscript.GraphonOperator

/-!
# The analytic entropy comparison on measurable graphons

The finite Fourier Parseval identity, the actual `L²` character operators,
and the local Pinsker inequality give the manuscript's continuum bound
`Phi(W) ≤ 4 (q omega + q² omega²) I(W)`.
-/

open MeasureTheory
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Hypertrees.Manuscript.Graphon

namespace CoordinateEnergy

variable {A G : Type*} [MeasurableSpace A] [Fintype G]
variable (ν : Measure A)

def energy (F : A → G → ℝ) : ℝ := ∑ g, ∫ x, (F x g)^2 ∂ν

def pairing (F H : A → G → ℝ) : ℝ := ∑ g, ∫ x, F x g * H x g ∂ν

theorem energy_nonneg (F : A → G → ℝ) : 0 ≤ energy ν F :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem energy_eq_integral (F : A → G → ℝ) (hF : ∀ g, MemLp (fun x => F x g) 2 ν) :
    energy ν F = ∫ x, ∑ g, (F x g)^2 ∂ν :=
  (integral_finsetSum Finset.univ fun g _ => (hF g).integrable_sq).symm

theorem pairing_eq_integral (F H : A → G → ℝ)
    (hF : ∀ g, MemLp (fun x => F x g) 2 ν)
    (hH : ∀ g, MemLp (fun x => H x g) 2 ν) :
    pairing ν F H = ∫ x, ∑ g, F x g * H x g ∂ν :=
  (integral_finsetSum Finset.univ fun g _ => (hF g).integrable_mul (hH g)).symm

theorem energy_const_mul (F : A → G → ℝ) (c : ℝ) :
    energy ν (fun x g => c * F x g) = c^2 * energy ν F := by
  simp only [energy, mul_pow, integral_const_mul, ← Finset.mul_sum]

theorem pairing_sq_le (F H : A → G → ℝ)
    (hF : ∀ g, MemLp (fun x => F x g) 2 ν)
    (hH : ∀ g, MemLp (fun x => H x g) 2 ν) :
    pairing ν F H ^ 2 ≤ energy ν F * energy ν H := by
  have hpoint (g : G) : |∫ x, F x g * H x g ∂ν| ≤
      Real.sqrt (∫ x, (F x g)^2 ∂ν) * Real.sqrt (∫ x, (H x g)^2 ∂ν) := by
    have hf : MemLp (fun x => |F x g|) (ENNReal.ofReal 2) ν := by
      simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using (hF g).norm
    have hh : MemLp (fun x => |H x g|) (ENNReal.ofReal 2) ν := by
      simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using (hH g).norm
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all ν fun x => abs_nonneg (F x g))
      (ae_of_all ν fun x => abs_nonneg (H x g)) hf hh
    simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
    have hab := abs_integral_le_integral_abs (μ := ν) (f := fun x => F x g * H x g)
    simp only [abs_mul] at hab
    exact hab.trans h
  have hsum : |pairing ν F H| ≤ ∑ g,
      Real.sqrt (∫ x, (F x g)^2 ∂ν) * Real.sqrt (∫ x, (H x g)^2 ∂ν) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => hpoint g)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun g => Real.sqrt (∫ x, (F x g)^2 ∂ν))
    (fun g => Real.sqrt (∫ x, (H x g)^2 ∂ν))
  simp only [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (F x _)),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (H x _))] at hc
  have hp : pairing ν F H ^ 2 ≤
      (∑ g, Real.sqrt (∫ x, (F x g)^2 ∂ν) * Real.sqrt (∫ x, (H x g)^2 ∂ν))^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hsum 2)
  exact hp.trans hc

theorem abs_pairing_le_of_energy_le (F H : A → G → ℝ)
    (hF : ∀ g, MemLp (fun x => F x g) 2 ν)
    (hH : ∀ g, MemLp (fun x => H x g) 2 ν)
    {c : ℝ} (hc : 0 ≤ c) (hbound : energy ν H ≤ c^2 * energy ν F) :
    |pairing ν F H| ≤ c * energy ν F := by
  have h := pairing_sq_le ν F H hF hH
  have hm := mul_le_mul_of_nonneg_left hbound (energy_nonneg ν F)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc (energy_nonneg ν F))).mp
  rw [sq_abs]
  nlinarith

end CoordinateEnergy

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def centeredFunction (W : Kernel Ω G) (xy : Ω × Ω) (g : G) : ℝ :=
  W.law xy g - (Fintype.card G : ℝ)⁻¹

def centeredEnergy (W : Kernel Ω G) : ℝ :=
  ∫ xy, FiniteLaw.centeredDensity (W.law xy) ∂μ.prod μ

theorem centeredFunction_abs_le_one (W : Kernel Ω G) (xy : Ω × Ω) (g : G) :
    |centeredFunction W xy g| ≤ 1 := by
  have hq : 1 ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card G by have := Fintype.card_pos (α := G); omega)
  have hi : (Fintype.card G : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  unfold centeredFunction
  apply abs_le.mpr
  constructor <;> linarith [(W.law xy).nonneg g, (W.law xy).mass_le_one g,
    inv_nonneg.mpr (show (0:ℝ) ≤ Fintype.card G by positivity)]

theorem centeredFunction_memLp (W : Kernel Ω G) (g : G) :
    MemLp (fun xy => centeredFunction W xy g) 2 (μ.prod μ) :=
  MemLp.of_bound ((W.measurable_mass g).sub measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun xy => by
      rw [Real.norm_eq_abs]
      exact centeredFunction_abs_le_one W xy g)

theorem centeredEnergy_eq (W : Kernel Ω G) :
    centeredEnergy μ W = CoordinateEnergy.energy (μ.prod μ) (centeredFunction W) :=
  (CoordinateEnergy.energy_eq_integral (μ.prod μ) _ (centeredFunction_memLp μ W)).symm

theorem centeredEnergy_nonneg (W : Kernel Ω G) : 0 ≤ centeredEnergy μ W := by
  rw [centeredEnergy_eq]
  exact CoordinateEnergy.energy_nonneg _ _

theorem centeredDensity_integrable (W : Kernel Ω G) :
    Integrable (fun xy => FiniteLaw.centeredDensity (W.law xy)) (μ.prod μ) :=
  integrable_finsetSum Finset.univ fun g _ => (centeredFunction_memLp μ W g).integrable_sq

theorem centeredEnergy_le_four_rate (W : Kernel Ω G) :
    centeredEnergy μ W ≤ 4 * rate μ W := by
  have h := integral_mono (centeredDensity_integrable μ W)
    ((uniformEntropy_integrable μ W).const_mul 2)
    (fun xy => FiniteLaw.centeredDensity_le_two_entropy (W.law xy))
  rw [integral_const_mul] at h
  unfold centeredEnergy rate
  linarith

private theorem centered_parseval (P : FiniteLaw G) :
    (∑ χ : AddChar G ℂ, if χ = 0 then 0 else ‖P.fourierCoeff χ‖^2) =
      (Fintype.card G : ℝ) * FiniteLaw.centeredDensity P := by
  have h := FiniteFourier.sum_norm_transform_sq
    (fun g => ((P g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ))
  have ht (χ : AddChar G ℂ) :
      ‖FiniteFourier.transform (fun g => ((P g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)) χ‖^2 =
        if χ = 0 then 0 else ‖P.fourierCoeff χ‖^2 := by
    by_cases hχ : χ = 0
    · subst χ
      rw [FiniteLaw.transform_centered_zero]
      simp only [norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), ite_true]
    · rw [FiniteLaw.transform_centered_eq_fourier P χ hχ, ite_eq_right hχ]
  simpa only [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs, FiniteLaw.centeredDensity] using h

theorem sum_nontrivial_character_energy (W : Kernel Ω G) :
    (∑ χ : AddChar G ℂ, if χ = 0 then 0 else energy μ W χ) =
      (Fintype.card G : ℝ) * centeredEnergy μ W := by
  have heq (χ : AddChar G ℂ) : (if χ = 0 then 0 else energy μ W χ) =
      ∫ xy, if χ = 0 then 0 else ‖character W χ xy‖^2 ∂μ.prod μ := by
    by_cases hχ : χ = 0 <;> simp only [hχ, ite_true, ite_false, integral_zero, energy]
  simp_rw [heq]
  rw [← integral_finsetSum Finset.univ (fun χ _ => by
    by_cases hχ : χ = 0
    · simp only [hχ, ite_true]; exact integrable_zero _ _ _
    · simp only [hχ, ite_false]; exact character_square_integrable μ W χ)]
  simp only [character, centered_parseval, integral_const_mul, centeredEnergy]

theorem centeredEnergy_square_le (W : Kernel Ω G) {r : ℝ} (_hr : 0 ≤ r)
    (hbound : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖characterOperator μ W χ‖ ≤ r) :
    centeredEnergy μ (square μ W) ≤ r^2 * centeredEnergy μ W := by
  have hpoint (χ : AddChar G ℂ) :
      (if χ = 0 then 0 else energy μ (square μ W) χ) ≤
        r^2 * (if χ = 0 then 0 else energy μ W χ) := by
    by_cases hχ : χ = 0
    · simp only [hχ, ite_true, mul_zero, le_refl]
    · simp only [hχ, ite_false]
      exact (energy_square_le_opNorm μ W χ).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound χ hχ) 2)
          (energy_nonneg μ W χ))
  have hsum := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (AddChar G ℂ))) => hpoint χ
  rw [← Finset.mul_sum, sum_nontrivial_character_energy, sum_nontrivial_character_energy] at hsum
  have hq : (0:ℝ) < Fintype.card G := by positivity
  apply (mul_le_mul_iff_right₀ hq).mp
  nlinarith

def convolutionFluctuation (W : Kernel Ω G) (xy : Ω × Ω) (g : G) : ℝ :=
  (Fintype.card G : ℝ) * centeredFunction (square μ W) xy g

def analyticFunctional (W : Kernel Ω G) : ℝ :=
  |CoordinateEnergy.pairing (μ.prod μ) (fun xy g => W.law xy g) (convolutionFluctuation μ W)| +
    CoordinateEnergy.pairing (μ.prod μ) (fun xy g => W.law xy g)
      (fun xy g => (convolutionFluctuation μ W xy g)^2)

theorem convolutionFluctuation_memLp (W : Kernel Ω G) (g : G) :
    MemLp (fun xy => convolutionFluctuation μ W xy g) 2 (μ.prod μ) :=
  (centeredFunction_memLp μ (square μ W) g).const_mul _

theorem convolutionFluctuation_energy (W : Kernel Ω G) :
    CoordinateEnergy.energy (μ.prod μ) (convolutionFluctuation μ W) =
      (Fintype.card G : ℝ)^2 * centeredEnergy μ (square μ W) := by
  rw [centeredEnergy_eq]
  exact CoordinateEnergy.energy_const_mul _ _ _

theorem convolutionFluctuation_sum (W : Kernel Ω G) (xy : Ω × Ω) :
    ∑ g, convolutionFluctuation μ W xy g = 0 := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [convolutionFluctuation, centeredFunction, ← Finset.mul_sum,
    Finset.sum_sub_distrib, FiniteLaw.total, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_inv_cancel₀ hq, sub_self, mul_zero]

omit [AddCommGroup G] in
private theorem mass_memLp (W : Kernel Ω G) (g : G) :
    MemLp (fun xy => W.law xy g) 2 (μ.prod μ) :=
  MemLp.of_bound (W.measurable_mass g).aestronglyMeasurable 1
    (ae_of_all _ fun xy => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((W.law xy).nonneg g)]
      exact (W.law xy).mass_le_one g)

theorem pairing_convolutionFluctuation_eq (W : Kernel Ω G) :
    CoordinateEnergy.pairing (μ.prod μ) (fun xy g => W.law xy g) (convolutionFluctuation μ W) =
      CoordinateEnergy.pairing (μ.prod μ) (centeredFunction W) (convolutionFluctuation μ W) := by
  rw [CoordinateEnergy.pairing_eq_integral _ _ _ (mass_memLp μ W)
    (convolutionFluctuation_memLp μ W),
    CoordinateEnergy.pairing_eq_integral _ _ _ (centeredFunction_memLp μ W)
      (convolutionFluctuation_memLp μ W)]
  apply integral_congr_ae
  apply ae_of_all
  intro xy
  simp only [centeredFunction, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    convolutionFluctuation_sum, mul_zero, sub_zero]

theorem pairing_fluctuation_sq_le (W : Kernel Ω G) :
    CoordinateEnergy.pairing (μ.prod μ) (fun xy g => W.law xy g)
        (fun xy g => (convolutionFluctuation μ W xy g)^2) ≤
      CoordinateEnergy.energy (μ.prod μ) (convolutionFluctuation μ W) := by
  apply Finset.sum_le_sum
  intro g _
  have hsq := (convolutionFluctuation_memLp μ W g).integrable_sq
  have hprod : Integrable (fun xy => W.law xy g * (convolutionFluctuation μ W xy g)^2)
      (μ.prod μ) := hsq.bdd_mul (W.measurable_mass g).aestronglyMeasurable
        (ae_of_all _ fun xy => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((W.law xy).nonneg g)]
          exact (W.law xy).mass_le_one g)
  apply integral_mono hprod hsq
  intro xy
  exact (mul_le_mul_of_nonneg_right ((W.law xy).mass_le_one g) (sq_nonneg _)).trans_eq (one_mul _)

/-- The manuscript's analytic estimate, using the actual integral operators. -/
theorem analyticFunctional_le_rate (W : Kernel Ω G) {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖characterOperator μ W χ‖ ≤ r) :
    analyticFunctional μ W ≤
      4 * ((Fintype.card G : ℝ) * r + (Fintype.card G : ℝ)^2 * r^2) * rate μ W := by
  have hconv := centeredEnergy_square_le μ W hr hbound
  have hfirst : |CoordinateEnergy.pairing (μ.prod μ) (fun xy g => W.law xy g)
      (convolutionFluctuation μ W)| ≤
      (Fintype.card G : ℝ) * r * centeredEnergy μ W := by
    rw [pairing_convolutionFluctuation_eq, centeredEnergy_eq]
    apply CoordinateEnergy.abs_pairing_le_of_energy_le _ _ _
      (centeredFunction_memLp μ W) (convolutionFluctuation_memLp μ W) (by positivity)
    rw [convolutionFluctuation_energy, ← centeredEnergy_eq, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hconv (sq_nonneg (Fintype.card G : ℝ))]
  have hsecond := pairing_fluctuation_sq_le μ W
  rw [convolutionFluctuation_energy] at hsecond
  have hc : 0 ≤ (Fintype.card G : ℝ) * r + (Fintype.card G : ℝ)^2 * r^2 := by positivity
  have hent := mul_le_mul_of_nonneg_left (centeredEnergy_le_four_rate μ W) hc
  have hm := mul_le_mul_of_nonneg_left hconv (sq_nonneg (Fintype.card G : ℝ))
  unfold analyticFunctional
  nlinarith

theorem analyticFunctional_le_rate_of_small_norm (W : Kernel Ω G) {r : ℝ} (hr : 0 ≤ r)
    (hbound : omega μ W ≤ r)
    (hsmall : 4 * ((Fintype.card G : ℝ) * r + (Fintype.card G : ℝ)^2 * r^2) ≤ 1) :
    analyticFunctional μ W ≤ rate μ W := by
  have h := analyticFunctional_le_rate μ W hr
    (fun χ hχ => (characterOperator_norm_le_omega μ W χ hχ).trans hbound)
  exact h.trans ((mul_le_mul_of_nonneg_right hsmall (rate_nonneg μ W)).trans_eq (one_mul _))

end Hypertrees.Manuscript.Graphon
