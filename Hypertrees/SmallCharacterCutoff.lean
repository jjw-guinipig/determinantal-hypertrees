import Hypertrees.CoefficientCutoffBridge
import Hypertrees.BinomialPrefixBound
import Hypertrees.CharacterNormConcentration

/-!
# The discarded low coefficients for the actual small-character event

The event is defined using the gauge-invariant character norm.  Its actual
uniform-cochain probability has an exponential tail.  A weighted binomial
generating function makes that tail dominate the entire low-degree error.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section
set_option maxRecDepth 2048

namespace Hypertrees.CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

def smallCharacterSet (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] (ε : ℝ) :
    Set (CochainClass (n+1) G) := {c | c.characterNorm ≤ ε}

def characterTailRate (ε : ℝ) : ℝ := ε^2/1024

theorem characterTailRate_pos {ε : ℝ} (hε : 0 < ε) : 0 < characterTailRate ε := by
  unfold characterTailRate
  positivity

theorem group_card_sub_one_nonneg (G : Type*) [AddCommGroup G] [Fintype G] :
    0 ≤ (Fintype.card G : ℝ)-1 := by
  have h : (1 : ℝ) ≤ Fintype.card G := by
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  linarith

def smallCharacterCutoff (G : Type*) [Fintype G] (ε : ℝ) : ℝ :=
  min (CochainCoefficients.coefficientCutoff G)
    (BinomialPrefixBound.cutoff (characterTailRate ε) ((Fintype.card G : ℝ)-1))

theorem smallCharacterCutoff_pos {ε : ℝ} (hε : 0 < ε) :
    0 < smallCharacterCutoff G ε := by
  apply lt_min (CochainCoefficients.coefficientCutoff_pos G)
  exact BinomialPrefixBound.cutoff_pos (characterTailRate_pos hε) (group_card_sub_one_nonneg G)

def smallCharacterDegreeCutoff (n : ℕ) (G : Type*) [Fintype G] (ε : ℝ) : ℕ :=
  ⌊smallCharacterCutoff G ε * ((n : ℝ)+1)^2⌋₊

theorem smallCharacterDegreeCutoff_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (smallCharacterDegreeCutoff n G ε : ℝ) ≤ smallCharacterCutoff G ε * ((n : ℝ)+1)^2 :=
  Nat.floor_le (mul_nonneg (smallCharacterCutoff_pos hε).le (sq_nonneg _))

theorem smallCharacter_low_coefficients_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ k ∈ Finset.Ico 1 (smallCharacterDegreeCutoff n G ε+1),
      meanCoefficient n k G) atTop (𝓝 0) := by
  apply low_coefficient_error_tendsto_zero
  apply Eventually.of_forall
  intro n
  exact (smallCharacterDegreeCutoff_le n hε).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))

theorem gaussian_tendsto_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => Real.exp (-β*((n : ℝ)+1)^2)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => ((n : ℝ)+1)^2) atTop atTop :=
    hN.atTop_pow₀ (by norm_num)
  have hβN : Tendsto (fun n : ℕ => β*((n : ℝ)+1)^2) atTop atTop :=
    hsq.const_mul_atTop hβ
  simpa only [Function.comp_def,neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hβN

theorem eventually_smallCharacter_complement_prob_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).prob (fun f => CochainClass.mk f ∉ smallCharacterSet n G ε) ≤
        Real.exp (-characterTailRate ε * ((n : ℝ)+1)^2) := by
  have h := (tendsto_add_atTop_nat 1).eventually
    (CharacterConcentration.eventually_prob_characterNorm_gt_le (G := G) hε)
  simpa only [smallCharacterSet,Set.mem_ofPred_eq,CochainClass.characterNorm_mk,not_le,
    characterTailRate,Nat.cast_add,Nat.cast_one] using h

theorem spectral_binomialPrefix_le_exp (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    BinomialPrefixBound.binomialPrefix (Fintype.card (Edge (n+1)))
      (smallCharacterDegreeCutoff n G ε) ((Fintype.card G : ℝ)-1) ≤
        Real.exp ((characterTailRate ε/2)*((n : ℝ)+1)^2) := by
  apply BinomialPrefixBound.prefix_le_quadratic_exp _ _ (characterTailRate_pos hε)
    (group_card_sub_one_nonneg G)
  · have h : Fintype.card (Edge (n+1)) ≤ (n+1)^2 := by
      rw [card_edge]
      exact Nat.choose_le_pow _ _
    exact_mod_cast h
  · exact (smallCharacterDegreeCutoff_le n hε).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- The discarded event pays for the complete low-degree binomial envelope. -/
theorem eventually_discarded_low_error_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).prob (fun f => CochainClass.mk f ∉ smallCharacterSet n G ε) *
        BinomialPrefixBound.binomialPrefix (Fintype.card (Edge (n+1)))
          (smallCharacterDegreeCutoff n G ε) ((Fintype.card G : ℝ)-1) ≤
        Real.exp (-(characterTailRate ε/2)*((n : ℝ)+1)^2) := by
  filter_upwards [eventually_smallCharacter_complement_prob_le (G := G) hε] with n hn
  calc
    _ ≤ Real.exp (-characterTailRate ε*((n : ℝ)+1)^2) *
        Real.exp ((characterTailRate ε/2)*((n : ℝ)+1)^2) :=
      mul_le_mul hn (spectral_binomialPrefix_le_exp n hε)
        (BinomialPrefixBound.prefix_nonneg _ _ (group_card_sub_one_nonneg G)) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem discarded_low_error_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n =>
      (UniformCochains.law (n+1) G).prob (fun f => CochainClass.mk f ∉ smallCharacterSet n G ε) *
        BinomialPrefixBound.binomialPrefix (Fintype.card (Edge (n+1)))
          (smallCharacterDegreeCutoff n G ε) ((Fintype.card G : ℝ)-1)) atTop (𝓝 0) := by
  apply squeeze_zero'
    (Eventually.of_forall (fun n => mul_nonneg (FiniteLaw.prob_nonneg _ _)
      (BinomialPrefixBound.prefix_nonneg _ _ (group_card_sub_one_nonneg G))))
    (eventually_discarded_low_error_le hε)
  exact gaussian_tendsto_zero (div_pos (characterTailRate_pos hε) (by norm_num))

end Hypertrees.CochainWeightPolynomial

#print axioms Hypertrees.CochainWeightPolynomial.discarded_low_error_tendsto_zero
