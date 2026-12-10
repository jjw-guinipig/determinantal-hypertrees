import Hypertrees.WeightedConcentration
import Hypertrees.CochainBoundaryFourier
import Hypertrees.HypertreeMarkedMoments
import Hypertrees.MainMomentLimit
import Hypertrees.Regularity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The continuous marked limit from the dense and exceptional weight estimates

All weights and laws in this file are those of the actual determinantal
hypertree model. The final theorem is a conditional reduction of Proposition C:
the three scalar asymptotic estimates remain explicit hypotheses.
-/

open scoped BigOperators Classical Topology
open Filter

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.CochainConcentration

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem exists_pos_descending (μ : FiniteLaw (Finset (Triangle (n+1))))
    (c : CochainClass (n+1) G) (hc : 0 < CochainMoments.descentProbability μ c) :
    ∃ Y, 0 < μ Y ∧ Y ⊆ c.allowedTriangles := by
  unfold CochainMoments.descentProbability FiniteLaw.prob at hc
  have hnonneg (Y : Finset (Triangle (n+1))) (_ : Y ∈ Finset.univ) :
      0 ≤ @ite ℝ (Y ⊆ c.allowedTriangles) (Classical.propDecidable _) (μ Y) 0 := by
    split_ifs
    · exact μ.nonneg Y
    · rfl
  obtain ⟨Y, _, hY⟩ := (Finset.sum_pos_iff_of_nonneg hnonneg).mp (by simpa using hc)
  by_cases hdesc : Y ⊆ c.allowedTriangles
  · exact ⟨Y, by simpa only [hdesc, ↓reduceIte] using hY, hdesc⟩
  · simp [hdesc] at hY

/-- Positive descent probability supplies an actual initial face set, so the
class law inherits the proved missing-triangle Fourier estimate. -/
theorem classLaw_tv_uniform_le (μ : FiniteLaw (Finset (Triangle (n+1))))
    (hn : 5 ≤ n) (hcard : ∀ Y, 0 < μ Y → Y.card = n.choose 2)
    (c : CochainClass (n+1) G) (hc : 0 < CochainMoments.descentProbability μ c) :
    FiniteLaw.tv (CochainMarkedMoments.classLaw μ c) FiniteLaw.uniform ≤
      3 / ((n : ℝ) + 1) +
        ((Fintype.card G - 1 : ℕ) : ℝ) * CochainClass.characterNorm c := by
  obtain ⟨Y, hY, hdesc⟩ := exists_pos_descending μ c hc
  have hr := Hypertree.face_count_lt_triangles (n := n) (show 3 ≤ n by omega)
  let : Nonempty (MissingTriangle Y) := CochainMarkedMoments.missing_nonempty_of_card_lt Y
    (by rw [hcard Y hY]; exact hr)
  rw [CochainMarkedMoments.classLaw_eq_missingLaw μ hcard hr Y c hY hdesc]
  exact CochainBoundaryLaw.missing_tv_uniform_le Y hn (hcard Y hY) c hdesc

theorem determinantal_classLaw_tv_uniform_le (hn : 5 ≤ n)
    (c : CochainClass (n+1) G)
    (hc : 0 < CochainMoments.descentProbability (BoundaryModel.law n) c) :
    FiniteLaw.tv (CochainMarkedMoments.classLaw (BoundaryModel.law n) c) FiniteLaw.uniform ≤
      3 / ((n : ℝ) + 1) +
        ((Fintype.card G - 1 : ℕ) : ℝ) * CochainClass.characterNorm c :=
  classLaw_tv_uniform_le (BoundaryModel.law n) hn
    (fun Y hY => ((BoundaryModel.positive_iff_isHypertree Y).1 hY).face_count) c hc

/-- The regular contribution, indexed by the actual surjective cochain classes. -/
def regularWeight (p : ℕ) (ρ : ℝ) (n : ℕ) (c : SurjectiveClass n G) : ℝ :=
  if CochainClass.Regular p ρ c.val then
    CochainMoments.descentProbability (BoundaryModel.law n) c.val else 0

/-- The complementary contribution among surjective cochain classes. -/
def exceptionalWeight (p : ℕ) (ρ : ℝ) (n : ℕ) (c : SurjectiveClass n G) : ℝ :=
  if CochainClass.Regular p ρ c.val then 0
  else CochainMoments.descentProbability (BoundaryModel.law n) c.val

omit [Fintype G] in
theorem regularWeight_nonneg (p : ℕ) (ρ : ℝ) (n : ℕ) (c : SurjectiveClass n G) :
    0 ≤ regularWeight p ρ n c := by
  unfold regularWeight
  split_ifs
  · exact (BoundaryModel.law n).prob_nonneg _
  · rfl

omit [Fintype G] in
theorem exceptionalWeight_nonneg (p : ℕ) (ρ : ℝ) (n : ℕ) (c : SurjectiveClass n G) :
    0 ≤ exceptionalWeight p ρ n c := by
  unfold exceptionalWeight
  split_ifs
  · rfl
  · exact (BoundaryModel.law n).prob_nonneg _

omit [Fintype G] in
theorem regular_add_exceptional (p : ℕ) (ρ : ℝ) (n : ℕ) (c : SurjectiveClass n G) :
    regularWeight p ρ n c + exceptionalWeight p ρ n c =
      CochainMoments.descentProbability (BoundaryModel.law n) c.val := by
  unfold regularWeight exceptionalWeight
  split_ifs <;> simp

/-- The dense continuous-test conclusion from total regular weight and its
concentration at small character norm. The scalar weight estimates are hypotheses. -/
theorem regular_test_limit_of_weight_estimates (p : ℕ) (ρ : ℝ)
    (hmass : Tendsto (fun n => ∑ c : SurjectiveClass n G, regularWeight p ρ n c)
      atTop (𝓝 1))
    (hfar : ∀ η : ℝ, 0 < η → Tendsto
      (fun n => ∑ c : SurjectiveClass n G,
        if η ≤ CochainClass.characterNorm c.val then regularWeight p ρ n c else 0)
      atTop (𝓝 0))
    (F : FiniteLaw G → ℝ) (hF : Continuous F) :
    Tendsto (fun n => ∑ c : SurjectiveClass n G,
      regularWeight p ρ n c * F (CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val))
      atTop (𝓝 (F FiniteLaw.uniform)) := by
  have ha : Tendsto (fun n : ℕ => 3 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_one, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 : ℝ)
  apply FiniteLaw.tendsto_weighted_test_of_diagnostic
    (fun n c => regularWeight p ρ n c) (regularWeight_nonneg p ρ)
    (fun n c => CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val)
    FiniteLaw.uniform (fun _ c => CochainClass.characterNorm c.val)
    (fun n => 3 / ((n : ℝ) + 1))
    (C := ((Fintype.card G - 1 : ℕ) : ℝ)) (by positivity) ha hmass
    ?_ hfar F hF
  filter_upwards [eventually_ge_atTop 5] with n hn
  intro c hc
  have hpos : 0 < CochainMoments.descentProbability (BoundaryModel.law n) c.val := by
    unfold regularWeight at hc
    split_ifs at hc
    · exact hc
    · simp at hc
  exact determinantal_classLaw_tv_uniform_le hn c.val hpos

/-- Conditional Proposition C for the actual primary homology of determinantal
hypertrees. The outstanding dense/far/exceptional estimates are stated explicitly. -/
theorem marked_limit_of_weight_estimates (p : ℕ) [Fact p.Prime]
    (hG : IsAddPGroup p G) (ρ : ℝ)
    (hmass : Tendsto (fun n => ∑ c : SurjectiveClass n G, regularWeight p ρ n c)
      atTop (𝓝 1))
    (hfar : ∀ η : ℝ, 0 < η → Tendsto
      (fun n => ∑ c : SurjectiveClass n G,
        if η ≤ CochainClass.characterNorm c.val then regularWeight p ρ n c else 0)
      atTop (𝓝 0))
    (hexceptional : Tendsto
      (fun n => ∑ c : SurjectiveClass n G, exceptionalWeight p ρ n c) atTop (𝓝 0)) :
    Hypertree.MarkedLimit hG := by
  intro F hF
  have hregular := regular_test_limit_of_weight_estimates p ρ hmass hfar F hF
  have hexcept := FiniteLaw.tendsto_weighted_test_zero_of_mass_zero
    (fun n c => exceptionalWeight p ρ n c) (exceptionalWeight_nonneg p ρ)
    (fun n c => CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val)
    hexceptional F hF
  have hsum : Tendsto
      (fun n => ∑ c : SurjectiveClass n G,
        CochainMoments.descentProbability (BoundaryModel.law n) c.val *
          F (CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val))
      atTop (𝓝 (F FiniteLaw.uniform)) := by
    have heq (n : ℕ) :
        (∑ c : SurjectiveClass n G,
          regularWeight p ρ n c * F (CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val)) +
        (∑ c : SurjectiveClass n G,
          exceptionalWeight p ρ n c * F (CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val)) =
        ∑ c : SurjectiveClass n G,
          CochainMoments.descentProbability (BoundaryModel.law n) c.val *
            F (CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      rw [← add_mul, regular_add_exceptional]
    simpa only [heq, add_zero] using hregular.add hexcept
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (Hypertree.primary_marked_moment_eq_cochain_sum hn hG F).symm

end Hypertrees.CochainConcentration

#print axioms Hypertrees.CochainConcentration.determinantal_classLaw_tv_uniform_le
#print axioms Hypertrees.CochainConcentration.regular_test_limit_of_weight_estimates
#print axioms Hypertrees.CochainConcentration.marked_limit_of_weight_estimates
