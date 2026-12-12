import Hypertrees.Manuscript.GraphonCutMetric

/-! Descent of actual relabeling-invariant continuous scalar functionals. -/

open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.Cut

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem continuous_of_labeled_modulus (F : Kernel Ω G → ℝ)
    (hinv : ∀ (e : Relabel μ) W, F (pullback μ e W) = F W)
    (hmod : ∀ U : Kernel Ω G, Symmetric μ U → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ V : Kernel Ω G, Symmetric μ V →
        distance μ U V < δ → |F U-F V| < ε) :
    Continuous (fun W : Representative (G := G) μ => F W.val) := by
  apply Metric.continuous_iff.mpr
  intro U ε hε
  obtain ⟨δ, hδ, hnear⟩ := hmod U.val U.property ε hε
  refine ⟨δ, hδ, ?_⟩
  intro V hV
  have hd : delta μ U.val V.val < δ := by
    change delta μ V.val U.val < δ at hV
    rwa [delta_comm]
  have hex : ∃ e : Relabel μ, distance μ U.val (pullback μ e V.val) < δ := by
    by_contra! h
    exact (not_le_of_gt hd) ((le_delta_iff μ U.val V.val δ).mpr h)
  obtain ⟨e,he⟩ := hex
  have hh := hnear (pullback μ e V.val) (symmetric_pullback μ V.val V.property e) he
  rw [hinv] at hh
  simpa only [Real.dist_eq, abs_sub_comm] using hh

/-- Canonical scalar descent from actual continuous representatives. -/
def descend (F : Kernel Ω G → ℝ)
    (hF : Continuous (fun W : Representative (G := G) μ => F W.val)) : Space (G := G) μ → ℝ :=
  SeparationQuotient.lift
    (fun W : Representative (G := G) μ => F W.val)
    (fun _ _ h => (h.map hF).eq)

@[simp] theorem descend_mk (F : Kernel Ω G → ℝ)
    (hF : Continuous (fun W : Representative (G := G) μ => F W.val))
    (W : Kernel Ω G) (hW : Symmetric μ W) :
    descend μ F hF (mk μ W hW) = F W := rfl

theorem continuous_descend (F : Kernel Ω G → ℝ)
    (hF : Continuous (fun W : Representative (G := G) μ => F W.val)) :
    Continuous (descend μ F hF) := SeparationQuotient.continuous_lift hF

end Hypertrees.Manuscript.Graphon.Cut
