import Hypertrees.Manuscript.GraphonRelabel
import Hypertrees.Manuscript.GraphonStepOperator
import Hypertrees.Manuscript.GraphonGridCut
import Hypertrees.Manuscript.GraphonCutFunction
import Hypertrees.DenseCoarseGap

/-!
# Cut continuity of actual character operator norms

The finite Hermitian square estimate passes to measurable graphons by
actual equal-grid `L¹` approximation and exact step-operator identities.
Relabeling invariance descends the resulting continuous norm to the actual
cut quotient.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators unitInterval Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem characterOperator_norm_sq_sub_le_cut (U V : Kernel I G)
    (hU : Symmetric volume U) (hV : Symmetric volume V) (χ : AddChar G ℂ) :
    |‖characterOperator volume U χ‖^2-‖characterOperator volume V χ‖^2| ≤
      Real.sqrt (10*(Fintype.card G : ℝ)^4*Cut.distance volume U V) := by
  have hp (k : ℕ) :
      |‖characterOperator volume (Step.ofFinite (Step.gridKernel (k+1) U)) χ‖^2-
        ‖characterOperator volume (Step.ofFinite (Step.gridKernel (k+1) V)) χ‖^2| ≤
          Real.sqrt (10*(Fintype.card G : ℝ)^4*Cut.distance volume U V) := by
    rw [Step.characterOperator_norm_ofFinite, Step.characterOperator_norm_ofFinite]
    exact (MatrixEnergy.operator_norm_sq_sub_le _ _
      (FiniteCochainKernel.characterMatrix_isHermitian _ (Step.gridKernel_symmetric U hU) χ)
      (FiniteCochainKernel.characterMatrix_isHermitian _ (Step.gridKernel_symmetric V hV) χ)).trans
      (Real.sqrt_le_sqrt (FiniteCochainKernel.characterMatrix_square_difference_energy_le _ _
        (Cut.distance_nonneg volume U V) (Step.gridKernel_coordinateCutClose U V) χ))
  have ht := (((characterOperator_grid_tendsto U χ).norm.pow 2).sub
    ((characterOperator_grid_tendsto V χ).norm.pow 2)).abs
  exact le_of_tendsto ht (Eventually.of_forall hp)

theorem characterOperator_norm_sq_cut_modulus {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : Kernel I G), Symmetric volume U → Symmetric volume V →
      Cut.distance volume U V < δ → ∀ χ : AddChar G ℂ,
        |‖characterOperator volume U χ‖^2-‖characterOperator volume V χ‖^2| < ε := by
  have hc : 0 < 10*(Fintype.card G : ℝ)^4 := by positivity
  refine ⟨ε^2/(10*(Fintype.card G : ℝ)^4), div_pos (sq_pos_of_pos hε) hc, ?_⟩
  intro U V hU hV hd χ
  apply (characterOperator_norm_sq_sub_le_cut U V hU hV χ).trans_lt
  apply (Real.sqrt_lt (mul_nonneg hc.le (Cut.distance_nonneg volume U V)) hε.le).mpr
  have h := (lt_div_iff₀ hc).mp hd
  nlinarith

theorem continuous_characterOperator_norm_sq_representative (χ : AddChar G ℂ) :
    Continuous (fun W : Cut.Representative (G := G) (volume : Measure I) =>
      ‖characterOperator volume W.val χ‖^2) := by
  apply Cut.continuous_of_labeled_modulus volume
    (fun W : Kernel I G => ‖characterOperator volume W χ‖^2)
  · intro e W
    rw [characterOperator_norm_pullback]
  · intro U hU ε hε
    obtain ⟨δ,hδ,hnear⟩ := characterOperator_norm_sq_cut_modulus (G := G) hε
    exact ⟨δ,hδ,fun V hV hd => hnear U V hU hV hd χ⟩

theorem continuous_characterOperator_norm_representative (χ : AddChar G ℂ) :
    Continuous (fun W : Cut.Representative (G := G) (volume : Measure I) =>
      ‖characterOperator volume W.val χ‖) := by
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    (continuous_characterOperator_norm_sq_representative χ).sqrt

theorem continuous_omega_representative :
    Continuous (fun W : Cut.Representative (G := G) (volume : Measure I) => omega volume W.val) := by
  have hn (χ : AddChar G ℂ) : Continuous
      (fun W : Cut.Representative (G := G) (volume : Measure I) =>
        ‖characterOperator volume W.val χ‖₊) :=
    (continuous_characterOperator_norm_representative χ).subtype_mk (fun _ => norm_nonneg _)
  have hsup : Continuous (fun W : Cut.Representative (G := G) (volume : Measure I) =>
      Finset.univ.sup (fun χ : AddChar G ℂ =>
        if χ = 0 then (0 : ℝ≥0) else ‖characterOperator volume W.val χ‖₊)) := by
    have hh : Continuous (Finset.univ.sup (fun χ : AddChar G ℂ =>
        fun W : Cut.Representative (G := G) (volume : Measure I) =>
          if χ = 0 then (0 : ℝ≥0) else ‖characterOperator volume W.val χ‖₊)) := by
      apply Continuous.finset_sup
      intro χ _
      by_cases hχ : χ = 0
      · simp only [hχ, ite_true]; exact continuous_const
      · simp only [hχ, ite_false]; exact hn χ
    convert hh using 1
    funext W
    simp only [Finset.sup_apply]
  exact NNReal.continuous_coe.comp hsup

/-- The genuine maximal character norm on the cut metric quotient. -/
def omegaQ : Cut.Space (G := G) (volume : Measure I) → ℝ :=
  Cut.descend volume (omega volume) continuous_omega_representative

@[simp] theorem omegaQ_mk (W : Kernel I G) (hW : Symmetric volume W) :
    omegaQ (Cut.mk volume W hW) = omega volume W := rfl

theorem continuous_omegaQ : Continuous (omegaQ (G := G)) :=
  Cut.continuous_descend volume _ continuous_omega_representative

theorem omegaQ_nonneg (W : Cut.Space (G := G) (volume : Measure I)) : 0 ≤ omegaQ W := by
  obtain ⟨V,rfl⟩ := SeparationQuotient.surjective_mk W
  exact omega_nonneg volume V.val

@[simp] theorem omegaQ_uniformDiagonal {n : ℕ} [NeZero n] (f : Cochain n G) :
    omegaQ (Cut.mk volume (Step.ofFinite (FiniteCochainKernel.uniformDiagonal f))
      (Step.symmetric_ofFinite _ (FiniteCochainKernel.uniformDiagonal_symmetric f))) =
      characterNorm f := by
  rw [omegaQ_mk, Step.omega_uniformDiagonal]

theorem exists_large_characterOperator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Kernel Ω G)
    {η : ℝ} (hη : 0 < η) (hlarge : η ≤ omega μ W) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ η ≤ ‖characterOperator μ W χ‖ := by
  obtain ⟨χ,_,hχ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun χ : AddChar G ℂ => if χ = 0 then (0 : ℝ≥0) else ‖characterOperator μ W χ‖₊)
  have heq : omega μ W = (if χ = 0 then 0 else ‖characterOperator μ W χ‖₊ : ℝ≥0) :=
    congrArg NNReal.toReal hχ
  by_cases hz : χ = 0
  · simp only [hz, ite_true, NNReal.coe_zero] at heq
    linarith
  · refine ⟨χ,hz,?_⟩
    rw [heq, ite_eq_right hz] at hlarge
    exact hlarge

end Hypertrees.Manuscript.Graphon
