import Hypertrees.Manuscript.GraphonOperatorCut

/-!
# One smoothing parameter on a spectral far family

The actual character operator and cubic trace bounds force a positive
convolution residual. The integrated smoothed entropy inequality therefore
selects one parameter for the whole family of measurable kernels.
-/

open MeasureTheory
open scoped Classical BigOperators unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]

def farResidualGap (G : Type*) [Fintype G] (η τ : ℝ) : ℝ :=
  (η^2*τ/3)^2 / (Fintype.card G : ℝ)

theorem farResidualGap_pos {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    0 < farResidualGap G η τ := by
  unfold farResidualGap
  have hq : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  positivity

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem residualEnergy_ge_farResidualGap (W : Kernel Ω G) (hW : Symmetric μ W)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hlarge : η ≤ omega μ W)
    (htrace : ∀ χ : AddChar G ℂ, χ ≠ 0 → cubicTrace μ W χ ≤ 1-τ) :
    farResidualGap G η τ ≤ residualEnergy μ W := by
  obtain ⟨χ, hχ, hnorm⟩ := exists_large_characterOperator μ W hη hlarge
  have hE : η^2 ≤ energy μ W χ :=
    (pow_le_pow_left₀ hη.le hnorm 2).trans (characterOperator_norm_sq_le_energy μ W χ)
  exact residualEnergy_ge_of_cubicTrace μ W hW χ hτ hE (htrace χ hχ)

/-- A single positive smoothing parameter works for the entire actual far family. -/
theorem exists_uniform_far_smoothing {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ a : ℝ, 0 < a ∧ ∀ W : Kernel Ω G, Symmetric μ W →
      η ≤ omega μ W →
      (∀ χ : AddChar G ℂ, χ ≠ 0 → cubicTrace μ W χ ≤ 1-τ) →
      smoothedLogFunctional μ W a / 2 ≤ rate μ W - farResidualGap G η τ / 16 := by
  obtain ⟨a, ha, hbound⟩ := exists_uniform_smoothing_of_residual_gap μ (G := G)
    (farResidualGap_pos (G := G) hη hτ)
  refine ⟨a, ha, ?_⟩
  intro W hW hlarge htrace
  exact hbound W (residualEnergy_ge_farResidualGap μ W hW hη hτ hlarge htrace)

end Hypertrees.Manuscript.Graphon
