import Hypertrees.Manuscript.GraphonTraceContinuity
import Hypertrees.Manuscript.GraphonFarSmoothing
import Hypertrees.Manuscript.GraphonLaplace
import Hypertrees.RegularTraceGap

/-! The actual closed far-character family in the compact cut quotient. -/

open MeasureTheory Set
open scoped Classical unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon

variable {G : Type*} [AddCommGroup G] [Fintype G]

def farSet (η τ : ℝ) : Set (CutGraphon G) :=
  {W | η ≤ omegaQ W ∧ ∀ χ : AddChar G ℂ, χ ≠ 0 → cubicTraceQ χ W ≤ 1-τ}

theorem farSet_isClosed (η τ : ℝ) : IsClosed (farSet (G := G) η τ) := by
  have ht : IsClosed {W : CutGraphon G |
      ∀ χ : AddChar G ℂ, χ ≠ 0 → cubicTraceQ χ W ≤ 1-τ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun χ => isClosed_iInter fun _hχ =>
      isClosed_le (continuous_cubicTraceQ χ) continuous_const
  exact (isClosed_le continuous_const continuous_omegaQ).inter ht

theorem farSet_isCompact (η τ : ℝ) : IsCompact (farSet (G := G) η τ) :=
  (farSet_isClosed η τ).isCompact

@[simp] theorem mk_mem_farSet_iff (W : Kernel I G) (hW : Symmetric volume W) (η τ : ℝ) :
    Cut.mk volume W hW ∈ farSet (G := G) η τ ↔
      η ≤ omega volume W ∧
        ∀ χ : AddChar G ℂ, χ ≠ 0 → cubicTrace volume W χ ≤ 1-τ := Iff.rfl

theorem residualEnergy_ge_of_mem_farSet (W : Kernel I G) (hW : Symmetric volume W)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hmem : Cut.mk volume W hW ∈ farSet (G := G) η τ) :
    farResidualGap G η τ ≤ residualEnergy volume W :=
  residualEnergy_ge_farResidualGap volume W hW hη hτ hmem.1 hmem.2

theorem empirical_mem_farSet {n p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G)
    {ρ η : ℝ} (hρ : 0 < ρ) (f : Cochain (n+1) G)
    (hf : Cochain.Regular p ρ f) (hnorm : η ≤ characterNorm f) :
    empirical f ∈ farSet (G := G) η (RegularTraceGap.characterGap G*ρ) := by
  constructor
  · exact hnorm.trans_eq (omegaQ_uniformDiagonal f).symm
  · intro χ hχ
    change cubicTraceQ χ (Cut.mk volume
      (Step.ofFinite (FiniteCochainKernel.uniformDiagonal f))
      (Step.symmetric_ofFinite _ (FiniteCochainKernel.uniformDiagonal_symmetric f))) ≤ _
    rw [cubicTraceQ_ofFinite _ (FiniteCochainKernel.uniformDiagonal_symmetric f) χ]
    have ht := RegularTraceGap.regular_kernel_trace_cube_le
      (Nat.succ_pos n) hG hf χ hχ
    have hpos := mul_pos (RegularTraceGap.characterGap_pos (G := G)) hρ
    linarith

end Hypertrees.Manuscript.Graphon
