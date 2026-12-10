import Hypertrees.DenseFarMass
import Hypertrees.CharacterRegularity
import Hypertrees.CochainConcentration

/-!
# The actual dense cochain contribution

The small-character mass tends to one and is eventually regular. The
remaining regular mass is far from that fixed positive radius and tends
to zero. Regularity implies actual surjectivity on the cycle lattice,
so these are precisely the sums in the marked moment reduction.
-/

open scoped BigOperators Classical Topology
open Filter

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.CochainClass

variable {n p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Fintype G]

/-- Regularity supplies surjectivity on the genuine integral cycle lattice. -/
theorem surjective_of_regular (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c : CochainClass (n+1) G) (hc : Regular p ρ c) : Surjective c := by
  induction c using Quotient.inductionOn with
  | h f => exact Cochain.regular_evaluate_surjective hG hρ hc

end Hypertrees.CochainClass

namespace Hypertrees.CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime]

/-- Total regular descent weight over all cochain classes. -/
def regularMass (p : ℕ) (ρ : ℝ) (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  ∑ c : CochainClass (n+1) G, if CochainClass.Regular p ρ c then
    CochainMoments.descentProbability (BoundaryModel.law n) c else 0

omit [DecidableEq G] [Fact p.Prime] in
/-- When the small-norm set is regular, its mass sandwiches the full regular mass. -/
theorem regularMass_sandwich {ρ ω : ℝ}
    (hsub : smallCharacterSet n G ω ⊆ {c | CochainClass.Regular p ρ c}) :
    (∑ c : CochainClass (n+1) G, if c ∈ smallCharacterSet n G ω then
      CochainMoments.descentProbability (BoundaryModel.law n) c else 0) ≤ regularMass p ρ n G ∧
    regularMass p ρ n G ≤
      (∑ c : CochainClass (n+1) G, if c ∈ smallCharacterSet n G ω then
        CochainMoments.descentProbability (BoundaryModel.law n) c else 0) + farRegularMass p ρ ω n G := by
  constructor
  · apply Finset.sum_le_sum
    intro c _
    by_cases hU : c ∈ smallCharacterSet n G ω
    · have hR : CochainClass.Regular p ρ c := hsub hU
      simp only [hU, hR, ite_true, le_refl]
    · simp only [hU, ite_false]
      split_ifs
      · exact (BoundaryModel.law n).prob_nonneg _
      · rfl
  · unfold regularMass farRegularMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    have hP := (BoundaryModel.law n).prob_nonneg (fun Y => Y ⊆ c.allowedTriangles)
    change 0 ≤ CochainMoments.descentProbability (BoundaryModel.law n) c at hP
    by_cases hR : CochainClass.Regular p ρ c
    · by_cases hU : c ∈ smallCharacterSet n G ω
      · simp only [hR, hU, ite_true]
        split_ifs <;> linarith
      · have hnorm : ω ≤ CochainClass.characterNorm c := by
          change ¬CochainClass.characterNorm c ≤ ω at hU
          exact (lt_of_not_ge hU).le
        have hF : c ∈ farRegularSet p ρ ω n G := ⟨hR, hnorm⟩
        simp only [hR, hU, hF, ite_true, ite_false, zero_add, le_refl]
    · simp only [hR, ite_false]
      split_ifs <;> linarith

omit [DecidableEq G] [Fact p.Prime] in
theorem analyticRadius_le_sixteenth : analyticRadius G ≤ 1/16 := by
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold analyticRadius
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)).2
  nlinarith

omit [DecidableEq G] in
/-- The explicit small-character radius is regular after a fixed finite size. -/
theorem smallCharacterSet_subset_regular {ρ : ℝ} (hρ : ρ ≤ 1/8) (hn : 3 ≤ n) :
    smallCharacterSet n G (analyticRadius G) ⊆ {c | CochainClass.Regular p ρ c} := by
  have hN : (4 : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast (show 4 ≤ n+1 by omega)
  have hinv : 1/((n : ℝ)+1) ≤ 1/4 :=
    (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)).2 (by nlinarith)
  apply CochainClass.smallNorm_subset_regular p ρ (analyticRadius G) (Nat.succ_pos n)
  simp only [Nat.cast_succ]
  linarith [analyticRadius_le_sixteenth (G := G)]

/-- The total actual regular mass tends to one for every fixed sufficiently
small positive regularity threshold. -/
theorem regularMass_tendsto_one (hG : IsAddPGroup p G) {ρ : ℝ}
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/8) (hq : 2 ≤ Fintype.card G) :
    Tendsto (fun n => regularMass p ρ n G) atTop (𝓝 1) := by
  have hU := smallCharacter_mass_at_radius (G := G) hq
  have hfar := farRegularMass_tendsto_zero hG hρ (analyticRadius_pos (G := G))
  have hupper := hU.add hfar
  simp only [add_zero] at hupper
  have hsandwich : ∀ᶠ n : ℕ in atTop,
      (∑ c : CochainClass (n+1) G, if c ∈ smallCharacterSet n G (analyticRadius G) then
        CochainMoments.descentProbability (BoundaryModel.law n) c else 0) ≤ regularMass p ρ n G ∧
      regularMass p ρ n G ≤
        (∑ c : CochainClass (n+1) G, if c ∈ smallCharacterSet n G (analyticRadius G) then
          CochainMoments.descentProbability (BoundaryModel.law n) c else 0) +
          farRegularMass p ρ (analyticRadius G) n G := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact regularMass_sandwich (smallCharacterSet_subset_regular hρsmall hn)
  exact hU.squeeze' hupper (hsandwich.mono fun _ h => h.1) (hsandwich.mono fun _ h => h.2)

end Hypertrees.CochainWeightPolynomial

namespace Hypertrees.CochainConcentration

open CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime]

omit [DecidableEq G] in
/-- Regular sums over all classes equal the surjective-class sums used in the moment formula. -/
theorem sum_regularWeight_eq (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∑ c : SurjectiveClass n G, regularWeight p ρ n c) = regularMass p ρ n G := by
  unfold regularWeight
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : CochainClass (n+1) G => c.Surjective))
    (by simp) (fun c => if CochainClass.Regular p ρ c then
      CochainMoments.descentProbability (BoundaryModel.law n) c else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hS : c.Surjective
  · simp only [hS, ite_true]
  · have hR : ¬CochainClass.Regular p ρ c := fun h => hS (c.surjective_of_regular hG hρ h)
    simp only [hS, hR, ite_false]

omit [DecidableEq G] in
/-- The same identity applies to the far-character regular contribution. -/
theorem sum_far_regularWeight_eq (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 ≤ ρ) (η : ℝ) :
    (∑ c : SurjectiveClass n G, if η ≤ CochainClass.characterNorm c.val then
      regularWeight p ρ n c else 0) = farRegularMass p ρ η n G := by
  unfold regularWeight
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : CochainClass (n+1) G => c.Surjective))
    (by simp) (fun c => if η ≤ CochainClass.characterNorm c then
      (if CochainClass.Regular p ρ c then
        CochainMoments.descentProbability (BoundaryModel.law n) c else 0) else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hS : c.Surjective
  · simp only [hS, ite_true, farRegularSet, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  · have hR : ¬CochainClass.Regular p ρ c := fun h => hS (c.surjective_of_regular hG hρ h)
    simp [hS, hR, farRegularSet]

/-- The mass hypothesis in the dense moment reduction is now proved for the actual model. -/
theorem regularWeight_mass_tendsto_one (hG : IsAddPGroup p G) {ρ : ℝ}
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/8) (hq : 2 ≤ Fintype.card G) :
    Tendsto (fun n => ∑ c : SurjectiveClass n G, regularWeight p ρ n c) atTop (𝓝 1) := by
  simp_rw [sum_regularWeight_eq hG hρ.le]
  exact regularMass_tendsto_one hG hρ hρsmall hq

/-- The far-weight hypothesis is also proved for the actual model at every positive threshold. -/
theorem regularWeight_far_tendsto_zero (hG : IsAddPGroup p G) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    Tendsto (fun n => ∑ c : SurjectiveClass n G, if η ≤ CochainClass.characterNorm c.val then
      regularWeight p ρ n c else 0) atTop (𝓝 0) := by
  simp_rw [sum_far_regularWeight_eq hG hρ.le η]
  exact farRegularMass_tendsto_zero hG hρ hη

/-- The dense continuous-test contribution, with no analytic weight hypotheses remaining. -/
theorem regular_test_limit (hG : IsAddPGroup p G) {ρ : ℝ}
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/8) (hq : 2 ≤ Fintype.card G)
    (F : FiniteLaw G → ℝ) (hF : Continuous F) :
    Tendsto (fun n => ∑ c : SurjectiveClass n G,
      regularWeight p ρ n c * F (CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val))
      atTop (𝓝 (F FiniteLaw.uniform)) := by
  exact regular_test_limit_of_weight_estimates p ρ
    (regularWeight_mass_tendsto_one hG hρ hρsmall hq)
    (fun _ hη => regularWeight_far_tendsto_zero hG hρ hη) F hF

end Hypertrees.CochainConcentration
