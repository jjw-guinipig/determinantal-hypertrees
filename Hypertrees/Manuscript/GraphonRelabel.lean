import Hypertrees.Manuscript.GraphonOperatorL1

/-! Relabeling invariance of the actual convolution and character operators. -/

open MeasureTheory
open scoped Classical ENNReal NNReal BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem square_pullback (e : Cut.Relabel μ) (W : Kernel Ω G) :
    square μ (Cut.pullback μ e W) = Cut.pullback μ e (square μ W) := by
  cases hS : square μ (Cut.pullback μ e W) with
  | mk law measurable_mass =>
    have hLaw : law = (Cut.pullback μ e (square μ W)).law := by
      funext xy
      apply FiniteLaw.ext
      intro g
      have he := congrArg (fun K : Kernel Ω G => K.law xy g) hS
      rw [← he]
      change (∫ z, (W.law (e.equiv xy.1,e.equiv z)).convolution
        (W.law (e.equiv z,e.equiv xy.2)) g ∂μ) =
        ∫ z, (W.law (e.equiv xy.1,z)).convolution (W.law (z,e.equiv xy.2)) g ∂μ
      exact e.preserving.integral_comp e.equiv.measurableEmbedding
        (fun z => (W.law (e.equiv xy.1,z)).convolution (W.law (z,e.equiv xy.2)) g)
    cases hLaw
    rfl

theorem operatorAction_pullback (e : Cut.Relabel μ) (W : Kernel Ω G)
    (χ : AddChar G ℂ) (f : Lp ℂ 2 μ) (x : Ω) :
    operatorAction μ (Cut.pullback μ e W) χ f x =
      operatorAction μ W χ
        (Lp.compMeasurePreserving e.equiv.symm (e.symm μ).preserving f) (e.equiv x) := by
  let g := Lp.compMeasurePreserving e.equiv.symm (e.symm μ).preserving f
  have hg : ∀ᵐ y ∂μ, g (e.equiv y) = f y := by
    have h := (Lp.coeFn_compMeasurePreserving f (e.symm μ).preserving).comp_tendsto
      e.preserving.quasiMeasurePreserving.tendsto_ae
    change (fun y => g (e.equiv y)) =ᵐ[μ] (fun y => f (e.equiv.symm (e.equiv y))) at h
    filter_upwards [h] with y hy
    simpa only [MeasurableEquiv.symm_apply_apply] using hy
  change (∫ y, character W χ (e.equiv x,e.equiv y)*f y ∂μ) =
    ∫ y, character W χ (e.equiv x,y)*g y ∂μ
  calc
    _ = ∫ y, character W χ (e.equiv x,e.equiv y)*g (e.equiv y) ∂μ :=
      integral_congr_ae (hg.mono fun y hy => by dsimp; rw [hy])
    _ = _ := e.preserving.integral_comp e.equiv.measurableEmbedding
      (fun y => character W χ (e.equiv x,y)*g y)

theorem characterOperator_pullback_conjugate (e : Cut.Relabel μ) (W : Kernel Ω G)
    (χ : AddChar G ℂ) (f : Lp ℂ 2 μ) :
    characterOperator μ (Cut.pullback μ e W) χ f =
      Lp.compMeasurePreserving e.equiv e.preserving
        (characterOperator μ W χ
          (Lp.compMeasurePreserving e.equiv.symm (e.symm μ).preserving f)) := by
  let g := Lp.compMeasurePreserving e.equiv.symm (e.symm μ).preserving f
  apply Lp.ext
  filter_upwards [characterOperator_apply_ae μ (Cut.pullback μ e W) χ f,
    Lp.coeFn_compMeasurePreserving (characterOperator μ W χ g) e.preserving,
    (characterOperator_apply_ae μ W χ g).comp_tendsto
      e.preserving.quasiMeasurePreserving.tendsto_ae] with x h₁ h₂ h₃
  rw [h₁, h₂]
  dsimp only [Function.comp_apply] at h₃ ⊢
  rw [h₃]
  exact operatorAction_pullback μ e W χ f x

private theorem characterOperator_norm_pullback_le (e : Cut.Relabel μ) (W : Kernel Ω G)
    (χ : AddChar G ℂ) :
    ‖characterOperator μ (Cut.pullback μ e W) χ‖ ≤ ‖characterOperator μ W χ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [characterOperator_pullback_conjugate, Lp.norm_compMeasurePreserving]
  exact ((characterOperator μ W χ).le_opNorm _).trans_eq (by rw [Lp.norm_compMeasurePreserving])

theorem characterOperator_norm_pullback (e : Cut.Relabel μ) (W : Kernel Ω G)
    (χ : AddChar G ℂ) :
    ‖characterOperator μ (Cut.pullback μ e W) χ‖ = ‖characterOperator μ W χ‖ := by
  apply le_antisymm (characterOperator_norm_pullback_le μ e W χ)
  simpa only [Cut.pullback_symm] using
    characterOperator_norm_pullback_le μ (e.symm μ) (Cut.pullback μ e W) χ

theorem omega_pullback (e : Cut.Relabel μ) (W : Kernel Ω G) :
    omega μ (Cut.pullback μ e W) = omega μ W := by
  unfold omega
  congr 1
  apply Finset.sup_congr rfl
  intro χ _
  split_ifs
  · rfl
  · exact NNReal.eq (characterOperator_norm_pullback μ e W χ)

theorem cubicTrace_pullback (e : Cut.Relabel μ) (W : Kernel Ω G) (χ : AddChar G ℂ) :
    cubicTrace μ (Cut.pullback μ e W) χ = cubicTrace μ W χ := by
  unfold cubicTrace
  simp_rw [← character_square, square_pullback]
  exact (e.preserving.prod e.preserving).integral_comp
    (e.equiv.prodCongr e.equiv).measurableEmbedding
    (fun xy => (character (square μ W) χ xy * character W χ (xy.2,xy.1)).re)

end Hypertrees.Manuscript.Graphon
