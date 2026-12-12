import Hypertrees.Manuscript.GraphonL1

/-!
# Continuous local functions of two probability laws

A continuous function on the product of finite probability simplexes has a
uniform integral modulus in the coordinate L1 distance. This supplies the
actual approximation step for graphon functionals depending on `W` and `W*W`.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.Manuscript.Graphon

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem continuous_pair_bounded {F : FiniteLaw G × FiniteLaw G → ℝ}
    (hF : Continuous F) : ∃ B : ℝ, 0 < B ∧ ∀ z, |F z| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set (FiniteLaw G × FiniteLaw G))).exists_bound_of_continuousOn
    (f := F) hF.continuousOn
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro z
  have h := hB z (Set.mem_univ z)
  rw [Real.norm_eq_abs] at h
  exact h.trans (by have := le_max_left B 0; linarith)

private theorem pair_dist_le_l1 (P Q P' Q' : FiniteLaw G) :
    dist (P,Q) (P',Q') ≤ l1Density P P' + l1Density Q Q' := by
  have hP := FiniteLaw.dist_le_two_tv P P'
  have hQ := FiniteLaw.dist_le_two_tv Q Q'
  simp only [FiniteLaw.tv] at hP hQ
  change max (dist P P') (dist Q Q') ≤ _
  apply max_le
  · change dist P P' ≤ (∑ g, |P g - P' g|) + (∑ g, |Q g - Q' g|)
    have hn := l1Density_nonneg Q Q'
    unfold l1Density at hn
    linarith
  · change dist Q Q' ≤ (∑ g, |P g - P' g|) + (∑ g, |Q g - Q' g|)
    have hn := l1Density_nonneg P P'
    unfold l1Density at hn
    linarith

/-- A continuous local function has an affine coordinate-L1 modulus. -/
theorem continuous_pair_affine_l1_bound {F : FiniteLaw G × FiniteLaw G → ℝ}
    (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P Q P' Q' : FiniteLaw G,
      |F (P,Q) - F (P',Q')| ≤ ε + C * (l1Density P P' + l1Density Q Q') := by
  obtain ⟨B, hB, hbound⟩ := continuous_pair_bounded hF
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) ε hε
  let C := 2 * B / δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro P Q P' Q'
  by_cases hsmall : l1Density P P' + l1Density Q Q' < δ
  · have hd := (pair_dist_le_l1 P Q P' Q').trans_lt hsmall
    have h := hmod hd
    rw [Real.dist_eq] at h
    have hnonneg := mul_nonneg hC.le (add_nonneg (l1Density_nonneg P P') (l1Density_nonneg Q Q'))
    linarith
  · have hlarge := le_of_not_gt hsmall
    have habs : |F (P,Q) - F (P',Q')| ≤ 2*B :=
      (abs_sub _ _).trans (by linarith [hbound (P,Q), hbound (P',Q')])
    have hm := mul_le_mul_of_nonneg_left hlarge hC.le
    have he : C * δ = 2*B := by dsimp [C]; field_simp
    rw [he] at hm
    linarith

variable {A : Type*} [MeasurableSpace A]

/-- Compactness bounds a measurable local test function uniformly. -/
theorem continuous_pair_integrable (ν : Measure A) [IsFiniteMeasure ν]
    {F : FiniteLaw G × FiniteLaw G → ℝ} (hF : Continuous F)
    (P Q : A → FiniteLaw G) (hm : Measurable (fun x => F (P x,Q x))) :
    Integrable (fun x => F (P x,Q x)) ν := by
  obtain ⟨B, _, hB⟩ := continuous_pair_bounded hF
  apply Integrable.mono' (integrable_const B) hm.aestronglyMeasurable
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hB (P x,Q x)

/-- Integration preserves the uniform L1 modulus on pairs of probability laws. -/
theorem continuous_pair_integral_l1_modulus (ν : Measure A) [IsProbabilityMeasure ν]
    {F : FiniteLaw G × FiniteLaw G → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q P' Q' : A → FiniteLaw G,
      (∀ g, Measurable fun x => P x g) →
      (∀ g, Measurable fun x => Q x g) →
      (∀ g, Measurable fun x => P' x g) →
      (∀ g, Measurable fun x => Q' x g) →
      Measurable (fun x => F (P x,Q x)) →
      Measurable (fun x => F (P' x,Q' x)) →
      (∫ x, l1Density (P x) (P' x) ∂ν) +
        (∫ x, l1Density (Q x) (Q' x) ∂ν) < δ →
      |(∫ x, F (P x,Q x) ∂ν) - (∫ x, F (P' x,Q' x) ∂ν)| < ε := by
  obtain ⟨C, hC, hpoint⟩ := continuous_pair_affine_l1_bound hF (show 0 < ε/2 by positivity)
  refine ⟨ε/(2*C), by positivity, ?_⟩
  intro P Q P' Q' hP hQ hP' hQ' hm hm' hsmall
  have hi := continuous_pair_integrable ν hF P Q hm
  have hi' := continuous_pair_integrable ν hF P' Q' hm'
  have hD := l1Density_integrable ν P P' hP hP'
  have hE := l1Density_integrable ν Q Q' hQ hQ'
  have h := integral_mono ((hi.sub hi').abs)
    ((integrable_const (ε/2)).add ((hD.add hE).const_mul C))
    (fun x => hpoint (P x) (Q x) (P' x) (Q' x))
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add (f := fun _ => ε/2)
    (g := fun x => C * (l1Density (P x) (P' x) + l1Density (Q x) (Q' x)))
    (integrable_const _) ((hD.add hE).const_mul C), integral_const_mul,
    integral_add (f := fun x => l1Density (P x) (P' x))
      (g := fun x => l1Density (Q x) (Q' x)) hD hE] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hc := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hsmall
  rw [← integral_sub hi hi']
  exact abs_integral_le_integral_abs.trans h |>.trans_lt (by nlinarith)

end Hypertrees.Manuscript.Graphon
