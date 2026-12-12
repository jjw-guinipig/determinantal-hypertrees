import Hypertrees.Manuscript.GraphonCutMetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak compactness and realization of normalized symmetric kernels

Probability-valued kernels form a weakly compact subset of a finite product
of real Hilbert spaces. Positivity, total mass and orientation symmetry are
expressed by closed conditions on integrals. Riesz representation then gives
an actual measurable normalized kernel for every weak limit.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators InnerProductSpace Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.WeakCompact

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

abbrev H := Lp ℝ 2 (μ.prod μ)
abbrev Vector := G → WeakDual ℝ (H μ)

def test (S : Set (Ω × Ω)) (hS : MeasurableSet S) : H μ :=
  indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℝ)

def mass (F : WeakDual ℝ (H μ)) (S : Set (Ω × Ω)) (hS : MeasurableSet S) : ℝ :=
  F (test μ S hS)

def density (F : WeakDual ℝ (H μ)) : H μ :=
  (InnerProductSpace.toDual ℝ (H μ)).symm F.toStrongDual

theorem density_integrable (F : WeakDual ℝ (H μ)) :
    Integrable (density μ F) (μ.prod μ) :=
  MemLp.integrable (by norm_num) (Lp.memLp _)

theorem mass_eq_integral (F : WeakDual ℝ (H μ))
    (S : Set (Ω × Ω)) (hS : MeasurableSet S) :
    mass μ F S hS = ∫ xy in S, density μ F xy ∂μ.prod μ := by
  change F.toStrongDual (test μ S hS) = _
  rw [← InnerProductSpace.toDual_symm_apply]
  rw [real_inner_comm]
  exact L2.inner_indicatorConstLp_one hS (measure_ne_top _ _) _

omit [AddCommGroup G] [Fintype G] in
theorem continuous_mass (g : G) (S : Set (Ω × Ω)) (hS : MeasurableSet S) :
    Continuous (fun F : Vector (G := G) μ => mass μ (F g) S hS) :=
  (WeakDual.eval_continuous (test μ S hS)).comp (continuous_apply g)

def Laws (F : Vector (G := G) μ) : Prop :=
  (∀ g S hS, 0 ≤ mass μ (F g) S hS) ∧
  (∀ S hS, ∑ g, mass μ (F g) S hS = (μ.prod μ).real S) ∧
  (∀ g S hS, mass μ (F g) S hS =
    mass μ (F (-g)) (Prod.swap ⁻¹' S) (hS.preimage measurable_swap))

private theorem isClosed_forall {X : Type*} {ι : Sort*} [TopologicalSpace X]
    (P : X → ι → Prop) (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  have he : {x | ∀ i, P x i} = ⋂ i, {x | P x i} := by ext; simp
  rw [he]
  exact isClosed_iInter h

theorem laws_isClosed : IsClosed {F : Vector (G := G) μ | Laws μ F} := by
  simp only [Laws, Set.ofPred_and]
  apply IsClosed.inter
  · apply isClosed_forall
    intro g
    apply isClosed_forall
    intro S
    apply isClosed_forall
    intro hS
    exact isClosed_le continuous_const (continuous_mass μ g S hS)
  · apply IsClosed.inter
    · apply isClosed_forall
      intro S
      apply isClosed_forall
      intro hS
      exact isClosed_eq (continuous_finsetSum _ fun g _ => continuous_mass μ g S hS)
        continuous_const
    · apply isClosed_forall
      intro g
      apply isClosed_forall
      intro S
      apply isClosed_forall
      intro hS
      exact isClosed_eq (continuous_mass μ g S hS)
        (continuous_mass μ (-g) _ _)

def boundedLaws : Set (Vector (G := G) μ) :=
  {F | ∀ g, F g ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1} ∩
    {F | Laws μ F}

theorem boundedLaws_isCompact : IsCompact (boundedLaws (G := G) μ) :=
  (isCompact_pi_infinite (fun _ : G => WeakDual.isCompact_closedBall
    (0 : StrongDual ℝ (H μ)) 1)).inter_right (laws_isClosed μ)

theorem density_nonneg (F : Vector (G := G) μ) (hF : Laws μ F) (g : G) :
    ∀ᵐ xy ∂μ.prod μ, 0 ≤ density μ (F g) xy := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (density_integrable μ _)
  intro S hS _
  rw [← mass_eq_integral]
  exact hF.1 g S hS

theorem density_total (F : Vector (G := G) μ) (hF : Laws μ F) :
    ∀ᵐ xy ∂μ.prod μ, ∑ g, density μ (F g) xy = 1 := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq
    (fun xy => ∑ g, density μ (F g) xy) (fun _ => (1 : ℝ))
    (integrable_finsetSum _ fun g _ => density_integrable μ (F g)) (integrable_const _)
  intro S hS _
  rw [integral_finsetSum _ (fun g _ => (density_integrable μ (F g)).integrableOn)]
  simp_rw [← mass_eq_integral μ _ S hS]
  simpa using hF.2.1 S hS

theorem density_symmetric (F : Vector (G := G) μ) (hF : Laws μ F) (g : G) :
    ∀ᵐ xy ∂μ.prod μ, density μ (F g) xy = density μ (F (-g)) (xy.2,xy.1) := by
  have hswap : MeasurePreserving (Prod.swap : Ω × Ω → Ω × Ω) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  apply Integrable.ae_eq_of_forall_setIntegral_eq
    (density μ (F g)) (fun xy => density μ (F (-g)) (xy.2,xy.1))
    (density_integrable μ _)
    ((hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr
      (density_integrable μ _))
  intro S hS _
  rw [← mass_eq_integral μ _ S hS, hF.2.2 g S hS, mass_eq_integral]
  have he := hswap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun xy => density μ (F (-g)) xy) (Prod.swap ⁻¹' S)
  simpa only [Set.preimage_preimage, Function.comp_def, Prod.swap_swap,
    Set.preimage_id', Prod.swap] using he.symm

private def good (F : Vector (G := G) μ) (xy : Ω × Ω) : Prop :=
  (∀ g, 0 ≤ density μ (F g) xy) ∧ ∑ g, density μ (F g) xy = 1

omit [AddCommGroup G] [IsProbabilityMeasure μ] in
private theorem good_measurable (F : Vector (G := G) μ) : MeasurableSet {xy | good μ F xy} := by
  simp only [good, Set.ofPred_and]
  apply MeasurableSet.inter
  · have he : {xy | ∀ g, 0 ≤ density μ (F g) xy} =
        ⋂ g, {xy | 0 ≤ density μ (F g) xy} := by ext; simp
    rw [he]
    apply MeasurableSet.iInter
    intro g
    exact measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable
  · exact measurableSet_eq_fun
      (Finset.measurable_fun_sum _ fun g _ => (Lp.stronglyMeasurable _).measurable)
      measurable_const

/-- A normalized measurable representative of a weak probability-law vector. -/
def realize (F : Vector (G := G) μ) : Kernel Ω G where
  law xy := if h : good μ F xy then
    { mass := fun g => density μ (F g) xy, nonneg := h.1, total := h.2 }
    else FiniteLaw.uniform
  measurable_mass g := by
    have he : (fun xy =>
      (if h : good μ F xy then
        ({ mass := fun g => density μ (F g) xy, nonneg := h.1, total := h.2 } : FiniteLaw G)
        else FiniteLaw.uniform) g) =
        {xy | good μ F xy}.piecewise (fun xy => density μ (F g) xy)
          (fun _ => FiniteLaw.uniform g) := by
      funext xy
      by_cases h : good μ F xy <;> simp [h, Set.piecewise]
    rw [he]
    exact Measurable.piecewise (good_measurable μ F)
      (Lp.stronglyMeasurable _).measurable measurable_const

theorem realize_ae (F : Vector (G := G) μ) (hF : Laws μ F) :
    ∀ᵐ xy ∂μ.prod μ, ∀ g, (realize μ F).law xy g = density μ (F g) xy := by
  have hnonneg : ∀ᵐ xy ∂μ.prod μ, ∀ g, 0 ≤ density μ (F g) xy :=
    ae_all_iff.mpr fun g => density_nonneg μ F hF g
  filter_upwards [hnonneg, density_total μ F hF] with xy hn ht
  intro g
  have hg : good μ F xy := ⟨hn,ht⟩
  simp [realize, hg]

theorem realize_symmetric (F : Vector (G := G) μ) (hF : Laws μ F) :
    Symmetric μ (realize μ F) := by
  have hswap : MeasurePreserving (Prod.swap : Ω × Ω → Ω × Ω) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hsym : ∀ᵐ xy ∂μ.prod μ, ∀ g,
      density μ (F g) xy = density μ (F (-g)) (xy.2,xy.1) :=
    ae_all_iff.mpr fun g => density_symmetric μ F hF g
  filter_upwards [realize_ae μ F hF,
    hswap.quasiMeasurePreserving.ae (realize_ae μ F hF), hsym] with xy h₁ h₂ h₃
  intro g
  exact (h₁ g).trans ((h₃ g).trans (h₂ (-g)).symm)

theorem rectangleMass_realize (F : Vector (G := G) μ) (hF : Laws μ F)
    (g : G) (S T : Set Ω) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Cut.rectangleMass μ (realize μ F) g S T = mass μ (F g) (S ×ˢ T) (hS.prod hT) := by
  rw [mass_eq_integral]
  apply integral_congr_ae
  exact (ae_restrict_of_ae (realize_ae μ F hF)).mono fun xy hxy => hxy g

omit [AddCommGroup G] in
theorem mass_memLp (W : Kernel Ω G) (g : G) :
    MemLp (fun xy => W.law xy g) 2 (μ.prod μ) := by
  apply MemLp.of_bound (W.measurable_mass g).aestronglyMeasurable 1
  exact ae_of_all _ fun xy => by
    rw [Real.norm_eq_abs, abs_of_nonneg (W.law xy |>.nonneg g)]
    exact W.law xy |>.mass_le_one g

def massL2 (W : Kernel Ω G) (g : G) : H μ :=
  (mass_memLp μ W g).toLp (fun xy => W.law xy g)

def toWeak (W : Kernel Ω G) : Vector (G := G) μ := fun g =>
  StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ (H μ)) (massL2 μ W g))

theorem density_toWeak (W : Kernel Ω G) (g : G) :
    density μ (toWeak μ W g) = massL2 μ W g := by
  exact (InnerProductSpace.toDual ℝ (H μ)).symm_apply_apply _

theorem mass_toWeak (W : Kernel Ω G) (g : G) (S : Set (Ω × Ω)) (hS : MeasurableSet S) :
    mass μ (toWeak μ W g) S hS = ∫ xy in S, W.law xy g ∂μ.prod μ := by
  rw [mass_eq_integral, density_toWeak]
  apply integral_congr_ae
  exact ae_restrict_of_ae (MemLp.coeFn_toLp (mass_memLp μ W g))

theorem massL2_norm_le_one (W : Kernel Ω G) (g : G) : ‖massL2 μ W g‖ ≤ 1 := by
  have hbound : ∀ᵐ xy ∂μ.prod μ, ‖massL2 μ W g xy‖ ≤ 1 := by
    filter_upwards [MemLp.coeFn_toLp (mass_memLp μ W g)] with xy hxy
    change ‖(mass_memLp μ W g).toLp (fun xy => W.law xy g) xy‖ ≤ 1
    rw [hxy, Real.norm_eq_abs, abs_of_nonneg (W.law xy |>.nonneg g)]
    exact W.law xy |>.mass_le_one g
  have h := Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hbound
  simpa [measureUnivNNReal] using h

theorem toWeak_laws (W : Kernel Ω G) (hW : Symmetric μ W) : Laws μ (toWeak μ W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g S hS
    rw [mass_toWeak]
    exact integral_nonneg fun xy => W.law xy |>.nonneg g
  · intro S hS
    simp_rw [mass_toWeak]
    rw [← integral_finsetSum _ (fun g _ => (Cut.mass_integrable μ W g).integrableOn)]
    simp only [FiniteLaw.total]
    simp
  · intro g S hS
    rw [mass_toWeak, mass_toWeak]
    have hswap : MeasurePreserving (Prod.swap : Ω × Ω → Ω × Ω) (μ.prod μ) (μ.prod μ) :=
      Measure.measurePreserving_swap
    rw [← hswap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      (fun xy => W.law xy (-g)) (Prod.swap ⁻¹' S)]
    simp only [Set.preimage_preimage, Prod.swap_swap,
      Set.preimage_id']
    apply integral_congr_ae
    exact (ae_restrict_of_ae hW).mono fun xy hxy => hxy g

theorem toWeak_mem (W : Kernel Ω G) (hW : Symmetric μ W) :
    toWeak μ W ∈ boundedLaws μ := by
  refine ⟨?_, toWeak_laws μ W hW⟩
  intro g
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  change ‖(InnerProductSpace.toDual ℝ (H μ)) (massL2 μ W g)‖ ≤ 1
  rw [(InnerProductSpace.toDual ℝ (H μ)).norm_map]
  exact massL2_norm_le_one μ W g

/-- Every sequence of symmetric normalized kernels has a weak cluster point
which is itself represented by a normalized symmetric measurable kernel. -/
theorem exists_weak_cluster (W : ℕ → Kernel Ω G) (hW : ∀ n, Symmetric μ (W n)) :
    ∃ F ∈ boundedLaws (G := G) μ, MapClusterPt F atTop (fun n => toWeak μ (W n)) := by
  apply (boundedLaws_isCompact μ).exists_clusterPt
    (f := Filter.map (fun n => toWeak μ (W n)) atTop)
  apply le_principal_iff.mpr
  change ∀ᶠ n : ℕ in atTop, toWeak μ (W n) ∈ boundedLaws μ
  exact Filter.Eventually.of_forall fun n => toWeak_mem μ (W n) (hW n)

/-- A labeled cut-Cauchy sequence has an actual normalized symmetric measurable
limit. The weak cluster point is upgraded to cut convergence by the Cauchy bound. -/
theorem exists_cut_limit (W : ℕ → Kernel Ω G) (hW : ∀ n, Symmetric μ (W n))
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      Cut.distance μ (W m) (W n) < ε) :
    ∃ V : Kernel Ω G, Symmetric μ V ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Cut.distance μ (W n) V < ε := by
  obtain ⟨F, hF, hc⟩ := exists_weak_cluster μ W hW
  refine ⟨realize μ F, realize_symmetric μ F hF.2, ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hC (ε/2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  have hd : Cut.distance μ (W m) (realize μ F) ≤ ε/2 := by
    rw [Cut.distance_le_iff]
    intro g S T hS hT
    rw [rectangleMass_realize μ F hF.2 g S T hS hT]
    have hclosed : IsClosed {F : Vector (G := G) μ |
        |Cut.rectangleMass μ (W m) g S T - mass μ (F g) (S ×ˢ T) (hS.prod hT)| ≤ ε/2} :=
      isClosed_le (continuous_const.sub (continuous_mass μ g _ _)).abs continuous_const
    apply hclosed.mem_of_mapClusterPt hc
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [mass_toWeak]
    exact (Cut.rectangleMass_sub_le_distance μ (W m) (W n) g hS hT).trans
      (hN m hm n hn).le
  exact hd.trans_lt (half_lt_self hε)

end Hypertrees.Manuscript.Graphon.WeakCompact
