import Hypertrees.Manuscript.GraphonWeakCompact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Completeness of the graphon cut quotient

A rapidly Cauchy subsequence is relabeled coherently so that its successive
labeled cut distances are summable. The weak Hilbert-space realization
theorem supplies an actual measurable limit, and hence a limit in the cut
quotient. This proves completeness rather than completing the space by fiat.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.Cut

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem exists_relabel_lt (U V : Kernel Ω G) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Relabel μ, distance μ U (pullback μ e V) < delta μ U V + ε := by
  have hs : (Set.range fun e : Relabel μ => distance μ U (pullback μ e V)).Nonempty :=
    ⟨_, Relabel.refl μ, rfl⟩
  have hlt : sInf (Set.range fun e : Relabel μ => distance μ U (pullback μ e V)) <
      delta μ U V + ε := by change delta μ U V < _; linarith
  obtain ⟨_, ⟨e,rfl⟩, he⟩ := exists_lt_of_csInf_lt hs hlt
  exact ⟨e,he⟩

/-- Symmetric representatives with the labeled cut distance. -/
structure LabeledRepresentative where
  kernel : Kernel Ω G
  symmetric : Symmetric μ kernel

instance : PseudoMetricSpace (LabeledRepresentative (G := G) μ) where
  dist U V := distance μ U.kernel V.kernel
  dist_self U := distance_self μ U.kernel
  dist_comm U V := distance_comm μ U.kernel V.kernel
  dist_triangle U V W := distance_triangle μ U.kernel V.kernel W.kernel

def cumulativeRelabel (e : ℕ → Relabel μ) : ℕ → Relabel μ
  | 0 => Relabel.refl μ
  | n + 1 => (cumulativeRelabel e n).trans μ (e n)

/-- The pseudometric space of actual symmetric representatives is complete
for the cut distance modulo relabeling. -/
instance representativeComplete : CompleteSpace (Representative (G := G) μ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨f,hf,hbound⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun n => (1 / (2 : ℝ))^n) (fun n => by positivity)
  have he : ∀ n : ℕ, ∃ e : Relabel μ,
      distance μ (u (f n)).val (pullback μ e (u (f (n+1))).val) <
        delta μ (u (f n)).val (u (f (n+1))).val + (1 / (2 : ℝ))^n :=
    fun n => exists_relabel_lt μ _ _ (by positivity)
  choose e he using he
  let U : ℕ → LabeledRepresentative (G := G) μ := fun n =>
    ⟨pullback μ (cumulativeRelabel μ e n) (u (f n)).val,
      symmetric_pullback μ _ (u (f n)).property _⟩
  have hstep : ∀ n, dist (U n) (U (n+1)) ≤ 2 * (1 / (2 : ℝ))^n := by
    intro n
    change distance μ (pullback μ (cumulativeRelabel μ e n) (u (f n)).val)
      (pullback μ ((cumulativeRelabel μ e n).trans μ (e n)) (u (f (n+1))).val) ≤ _
    rw [← pullback_trans, distance_pullback]
    have hδ : delta μ (u (f n)).val (u (f (n+1))).val < (1 / (2 : ℝ))^n := by
      change dist (u (f n)) (u (f (n+1))) < _
      rw [dist_comm]
      exact hbound n (f (n+1)) (hf.monotone (Nat.le_succ n))
    linarith [he n]
  have hUc : CauchySeq U := cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) hstep
  have hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      distance μ (U m).kernel (U n).kernel < ε := Metric.cauchySeq_iff.mp hUc
  obtain ⟨V,hV,hlim⟩ := WeakCompact.exists_cut_limit μ (fun n => (U n).kernel)
    (fun n => (U n).symmetric) hC
  refine ⟨⟨V,hV⟩, tendsto_nhds_of_cauchySeq_of_subseq hu hf.tendsto_atTop ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hlim ε hε
  refine ⟨N, fun n hn => ?_⟩
  change delta μ (u (f n)).val V < ε
  rw [← delta_pullback_left μ (u (f n)).val V (cumulativeRelabel μ e n)]
  exact (delta_le_distance μ _ _).trans_lt (hN n hn)

/-- The actual zero-cut-distance quotient is complete. -/
theorem space_complete : CompleteSpace (Space (G := G) μ) := inferInstance

end Hypertrees.Manuscript.Graphon.Cut
