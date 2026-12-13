import Hypertrees.Manuscript.GraphonCutAnalyticEnvelope
import Hypertrees.Manuscript.GraphonCutFarMass
import Hypertrees.Manuscript.GraphonRegularityBridge

/-!
# The regular-mass conclusion through the compact cut graphon route

Both analytic inputs are obtained from the upper Laplace theorem on the
actual compact quotient of measurable symmetric probability kernels.
The small-character input uses the continuous integral functional `phiQ`;
the far-character input uses a continuous smoothing of the logarithmic
weight and the continuum residual gap. The final coefficient estimate is
the route-independent quantitative assembly.
-/

open Filter
open scoped BigOperators Classical Topology

noncomputable section

namespace Hypertrees.Manuscript.Graphon

open CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The quantitative regular-mass estimate through the original
compact-cut/upper-Laplace graphon route. The constant is uniform in `ρ`. -/
theorem regular_mass_fourth_via_cut_laplace {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 → ∀ᶠ n : ℕ in atTop,
      |regularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 := by
  apply QuantitativeEstimates.regular_mass_fourth_of_envelope_and_far hq
  · intro δ hδ
    exact GraphonCutAnalyticEnvelope.analyticEnvelope_at_radius_eventually_le hδ
  · intro ρ hρ _
    refine ⟨GraphonCutFarMass.gap G (analyticRadius G) ρ / 64,
      div_pos (GraphonCutFarMass.gap_pos analyticRadius_pos hρ) (by norm_num), ?_⟩
    simpa only [neg_div] using
      GraphonCutFarMass.farRegularMass_eventually_le hG hρ analyticRadius_pos

/-- The same unconditional conclusion for the manuscript's literal
triangle-distribution regularity, using the proved regularity sandwich. -/
theorem triangle_regular_mass_fourth_via_cut_laplace
    {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 → ∀ᶠ n : ℕ in atTop,
      |triangleRegularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 :=
  triangle_regular_mass_fourth_of_regular_mass p
    (regular_mass_fourth_via_cut_laplace hG hq)

/-- The regular-mass limit supplied by the compact-cut quantitative estimate. -/
theorem regularMass_tendsto_one_via_cut_laplace
    {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 < ρ)
    (hρsmall : ρ ≤ 1/8) (hq : 2 ≤ Fintype.card G) :
    Tendsto (fun n => regularMass p ρ n G) atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := regular_mass_fourth_via_cut_laplace hG hq
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    (by simpa only [Real.dist_eq] using hC ρ hρ hρsmall)
  simpa [div_pow, div_eq_mul_inv] using
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4).const_mul C)

/-- The same limit in the surjective-class normalization of the moment formula. -/
theorem regularWeight_mass_tendsto_one_via_cut_laplace
    {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 < ρ)
    (hρsmall : ρ ≤ 1/8) (hq : 2 ≤ Fintype.card G) :
    Tendsto (fun n => ∑ c : SurjectiveClass n G,
      CochainConcentration.regularWeight p ρ n c) atTop (𝓝 1) := by
  simp_rw [CochainConcentration.sum_regularWeight_eq hG hρ.le]
  exact regularMass_tendsto_one_via_cut_laplace hG hρ hρsmall hq

/-- Every positive character threshold has vanishing regular weight, via upper Laplace. -/
theorem regularWeight_far_tendsto_zero_via_cut_laplace
    {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    Tendsto (fun n => ∑ c : SurjectiveClass n G,
      if η ≤ CochainClass.characterNorm c.val then
        CochainConcentration.regularWeight p ρ n c else 0) atTop (𝓝 0) := by
  simp_rw [CochainConcentration.sum_far_regularWeight_eq hG hρ.le η]
  have hβ : 0 < GraphonCutFarMass.gap G η ρ / 64 :=
    div_pos (GraphonCutFarMass.gap_pos hη hρ) (by norm_num)
  apply squeeze_zero' (Eventually.of_forall (fun n => farRegularMass_nonneg p ρ η n))
    (GraphonCutFarMass.farRegularMass_eventually_le hG hρ hη)
  simpa only [neg_div] using gaussian_tendsto_zero hβ

end Hypertrees.Manuscript.Graphon
