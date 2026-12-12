import Hypertrees.Manuscript.GraphonEntropyComparison
import Hypertrees.Manuscript.GraphonStepDensity

/-! Actual `L¹` estimates for probability-valued measurable kernels. -/

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Hypertrees.Manuscript.Graphon

variable {A Ω G : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
variable [AddCommGroup G] [Fintype G]

def l1Density (P Q : FiniteLaw G) : ℝ := ∑ g, |P g-Q g|

omit [AddCommGroup G] in
theorem l1Density_nonneg (P Q : FiniteLaw G) : 0 ≤ l1Density P Q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [AddCommGroup G] in
theorem l1Density_le_two (P Q : FiniteLaw G) : l1Density P Q ≤ 2 := by
  have h := FiniteLaw.tv_le_one P Q
  unfold FiniteLaw.tv at h
  simpa only [one_mul, l1Density] using (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp h

omit [AddCommGroup G] in
theorem l1Density_measurable (P Q : A → FiniteLaw G)
    (hP : ∀ g, Measurable (fun x => P x g)) (hQ : ∀ g, Measurable (fun x => Q x g)) :
    Measurable (fun x => l1Density (P x) (Q x)) := by
  apply Finset.measurable_fun_sum
  intro g _
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hP g).sub (hQ g)).norm

omit [AddCommGroup G] in
theorem l1Density_integrable (ν : Measure A) [IsFiniteMeasure ν]
    (P Q : A → FiniteLaw G)
    (hP : ∀ g, Measurable (fun x => P x g)) (hQ : ∀ g, Measurable (fun x => Q x g)) :
    Integrable (fun x => l1Density (P x) (Q x)) ν := by
  apply Integrable.mono' (integrable_const (2:ℝ)) (l1Density_measurable P Q hP hQ).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (l1Density_nonneg _ _)]
    exact l1Density_le_two _ _

theorem convolution_eq_map_prod (P Q : FiniteLaw G) :
    P.convolution Q = (P.prod Q).map (fun ab => ab.1+ab.2) := by
  apply FiniteLaw.ext
  intro g
  rw [FiniteLaw.convolution_apply, FiniteLaw.map_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [show ∀ b : G, a+b=g ↔ b=g-a from fun b => by
    rw [eq_sub_iff_add_eq]
    constructor <;> intro h <;> simpa only [add_comm] using h]
  simp only [FiniteLaw.prod_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem l1Density_convolution_le (P P' Q Q' : FiniteLaw G) :
    l1Density (P.convolution Q) (P'.convolution Q') ≤
      l1Density P P' + l1Density Q Q' := by
  have h := (FiniteLaw.tv_map_le (fun ab : G×G => ab.1+ab.2) (P.prod Q) (P'.prod Q')).trans
    (FiniteLaw.tv_prod_le P P' Q Q')
  rw [← convolution_eq_map_prod, ← convolution_eq_map_prod] at h
  unfold FiniteLaw.tv at h
  unfold l1Density
  linarith

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def l1Distance (U V : Kernel Ω G) : ℝ := ∫ xy, l1Density (U.law xy) (V.law xy) ∂μ.prod μ

omit [IsProbabilityMeasure μ] in
theorem l1Distance_nonneg (U V : Kernel Ω G) : 0 ≤ l1Distance μ U V :=
  integral_nonneg fun _ => l1Density_nonneg _ _

theorem l1Distance_le_two (U V : Kernel Ω G) : l1Distance μ U V ≤ 2 := by
  exact (integral_mono (l1Density_integrable _ _ _ U.measurable_mass V.measurable_mass)
    (integrable_const (2:ℝ)) (fun _ => l1Density_le_two _ _)).trans_eq (by simp)

omit [AddCommGroup G] [IsProbabilityMeasure μ] in
theorem l1Distance_comm (U V : Kernel Ω G) : l1Distance μ U V = l1Distance μ V U := by
  simp only [l1Distance, l1Density, abs_sub_comm]

omit [AddCommGroup G] in
theorem coordinate_abs_integrable (U V : Kernel Ω G) (g : G) :
    Integrable (fun xy => |U.law xy g-V.law xy g|) (μ.prod μ) :=
  ((Cut.mass_integrable μ U g).sub (Cut.mass_integrable μ V g)).abs

theorem coordinate_abs_integral_le (U V : Kernel Ω G) (g : G) :
    (∫ xy, |U.law xy g-V.law xy g| ∂μ.prod μ) ≤ l1Distance μ U V := by
  apply integral_mono (coordinate_abs_integrable μ U V g)
    (l1Density_integrable _ _ _ U.measurable_mass V.measurable_mass)
  intro xy
  change |U.law xy g-V.law xy g| ≤ ∑ a, |U.law xy a-V.law xy a|
  exact Finset.single_le_sum (f := fun a => |U.law xy a-V.law xy a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ g)

theorem cutDistance_le_l1Distance (U V : Kernel Ω G) :
    Cut.distance μ U V ≤ l1Distance μ U V := by
  rw [Cut.distance_le_iff]
  intro g S T hS hT
  unfold Cut.rectangleMass
  rw [← integral_sub (Cut.mass_integrable μ U g).integrableOn (Cut.mass_integrable μ V g).integrableOn]
  exact abs_integral_le_integral_abs.trans
    ((setIntegral_le_integral (coordinate_abs_integrable μ U V g)
      (ae_of_all _ fun _ => abs_nonneg _)).trans (coordinate_abs_integral_le μ U V g))

private def pathLaw (W : Kernel Ω G) (xyz : (Ω×Ω)×Ω) : FiniteLaw G :=
  (W.law (xyz.1.1,xyz.2)).convolution (W.law (xyz.2,xyz.1.2))

private theorem pathLaw_measurable (W : Kernel Ω G) (g : G) :
    Measurable (fun xyz => pathLaw W xyz g) := by
  unfold pathLaw
  simp only [FiniteLaw.convolution_apply]
  apply Finset.measurable_fun_sum
  intro a _
  exact ((W.measurable_mass a).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    ((W.measurable_mass (g-a)).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

private theorem pathLaw_integrable (W : Kernel Ω G) (xy : Ω×Ω) (g : G) :
    Integrable (fun z => pathLaw W (xy,z) g) μ := by
  apply Integrable.mono' (integrable_const (1:ℝ))
    (((pathLaw_measurable W g).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  exact ae_of_all _ fun z => by
    change ‖pathLaw W (xy,z) g‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg ((pathLaw W (xy,z)).nonneg g)]
    exact (pathLaw W (xy,z)).mass_le_one g

theorem l1Distance_square_le (U V : Kernel Ω G) :
    l1Distance μ (square μ U) (square μ V) ≤ 2 * l1Distance μ U V := by
  let F : Ω×Ω → ℝ := fun xy => l1Density (U.law xy) (V.law xy)
  have hF : Integrable F (μ.prod μ) := l1Density_integrable _ _ _ U.measurable_mass V.measurable_mass
  let P : (Ω×Ω)×Ω → ℝ := fun xyz => l1Density (pathLaw U xyz) (pathLaw V xyz)
  have hP : Integrable P ((μ.prod μ).prod μ) :=
    l1Density_integrable _ _ _ (pathLaw_measurable U) (pathLaw_measurable V)
  have hpoint (xy : Ω×Ω) :
      l1Density ((square μ U).law xy) ((square μ V).law xy) ≤
        (∫ z, F (xy.1,z) ∂μ) + ∫ z, F (z,xy.2) ∂μ := by
    have hplocal : Integrable (fun z => P (xy,z)) μ :=
      l1Density_integrable _ _ _
        (fun g => (pathLaw_measurable U g).comp (measurable_const.prodMk measurable_id))
        (fun g => (pathLaw_measurable V g).comp (measurable_const.prodMk measurable_id))
    have hl : Integrable (fun z => F (xy.1,z)) μ :=
      l1Density_integrable _ _ _
        (fun g => (U.measurable_mass g).comp (measurable_const.prodMk measurable_id))
        (fun g => (V.measurable_mass g).comp (measurable_const.prodMk measurable_id))
    have hr : Integrable (fun z => F (z,xy.2)) μ :=
      l1Density_integrable _ _ _
        (fun g => (U.measurable_mass g).comp (measurable_id.prodMk measurable_const))
        (fun g => (V.measurable_mass g).comp (measurable_id.prodMk measurable_const))
    calc
      _ ≤ ∑ g, ∫ z, |pathLaw U (xy,z) g-pathLaw V (xy,z) g| ∂μ := by
        apply Finset.sum_le_sum
        intro g _
        change |(∫ z, pathLaw U (xy,z) g ∂μ)-(∫ z, pathLaw V (xy,z) g ∂μ)| ≤ _
        rw [← integral_sub (pathLaw_integrable μ U xy g) (pathLaw_integrable μ V xy g)]
        exact abs_integral_le_integral_abs
      _ = ∫ z, P (xy,z) ∂μ :=
        (integral_finsetSum Finset.univ fun g _ =>
          ((pathLaw_integrable μ U xy g).sub (pathLaw_integrable μ V xy g)).abs).symm
      _ ≤ ∫ z, F (xy.1,z)+F (z,xy.2) ∂μ :=
        integral_mono hplocal (hl.add hr) fun z => l1Density_convolution_le _ _ _ _
      _ = _ := integral_add hl hr
  have hL : Integrable (fun xy : Ω×Ω => ∫ z, F (xy.1,z) ∂μ) (μ.prod μ) :=
    hF.integral_prod_left.comp_fst μ
  have hR : Integrable (fun xy : Ω×Ω => ∫ z, F (z,xy.2) ∂μ) (μ.prod μ) :=
    hF.integral_prod_right.comp_snd μ
  have h := integral_mono
    (l1Density_integrable _ _ _ (square μ U).measurable_mass (square μ V).measurable_mass)
    (hL.add hR) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hL hR, integral_prod _ hL, integral_prod_symm _ hR] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [← integral_prod F hF, ← integral_prod_symm F hF] at h
  change l1Distance μ (square μ U) (square μ V) ≤ l1Distance μ U V + l1Distance μ U V at h
  linarith

theorem grid_l1Distance_tendsto (W : Kernel I G) :
    Tendsto (fun k => l1Distance volume W (Step.ofFinite (Step.gridKernel (k+1) W)))
      atTop (𝓝 0) := by
  simpa only [l1Distance, l1Density, Real.norm_eq_abs] using Step.gridKernel_l1_tendsto W

end Hypertrees.Manuscript.Graphon
