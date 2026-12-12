import Hypertrees.Manuscript.GraphonLaplace
import Hypertrees.Manuscript.GraphonOperatorCut
import Hypertrees.Manuscript.GraphonPhiContinuity
import Hypertrees.DenseAnalyticEnvelope

/-!
# The small-character envelope through the actual compact cut space

The continuous potential is the manuscript's integral functional `phiQ`.
On a closed small-operator-norm set it is bounded by the entropy rate.
The empirical upper Laplace bound on the proved compact graphon quotient
therefore controls the actual determinant envelope, including its explicit
linear-dimensional correction.
-/

open MeasureTheory Filter
open scoped Classical BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon

variable {G : Type*} [AddCommGroup G] [Fintype G]

@[simp] theorem omegaQ_empirical {n : ℕ} (f : Cochain (n+1) G) :
    omegaQ (empirical f) = characterNorm f := omegaQ_uniformDiagonal f

@[simp] theorem phiQ_empirical {n : ℕ} (f : Cochain (n+1) G) :
    phiQ (empirical f) =
      FiniteCochainKernel.analyticFunctional (FiniteCochainKernel.uniformDiagonal f) :=
  phiQ_ofFinite _ (FiniteCochainKernel.uniformDiagonal_symmetric f)

/-- The continuum entropy comparison descends to the actual cut quotient. -/
theorem phiQ_le_rateQ_of_small_norm {ω : ℝ} (hω : 0 ≤ ω)
    (hsmall : 4 * ((Fintype.card G : ℝ) * ω +
      (Fintype.card G : ℝ)^2 * ω^2) ≤ 1)
    (W : CutGraphon G) (hW : omegaQ W ≤ ω) :
    phiQ W ≤ rateQ W := by
  obtain ⟨V, rfl⟩ := SeparationQuotient.surjective_mk W
  exact analyticFunctional_le_rate_of_small_norm volume V.val hω hW hsmall

end Hypertrees.Manuscript.Graphon

namespace Hypertrees.Manuscript.GraphonCutAnalyticEnvelope

open Graphon CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The restricted empirical analytic expectation has subquadratic growth,
by the upper Laplace theorem on the actual compact cut graphon quotient. -/
theorem restrictedPhiExpectation_eventually_le {ω : ℝ}
    (hω : 0 ≤ ω) (hsmall : 4 * ((Fintype.card G : ℝ) * ω +
      (Fintype.card G : ℝ)^2 * ω^2) ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, CochainTypes.restrictedPhiExpectation (n+1) G ω ≤
      Real.exp (δ * ((n : ℝ)+1)^2) := by
  have hK : IsClosed {W : CutGraphon G | omegaQ W ≤ ω} :=
    isClosed_le continuous_omegaQ continuous_const
  have h := empirical_laplace_upper {W : CutGraphon G | omegaQ W ≤ ω} hK
    phiQ continuous_phiQ 0
    (fun W hW => by simpa only [add_zero] using phiQ_le_rateQ_of_small_norm hω hsmall W hW)
    hδ
  filter_upwards [h] with n hn
  simpa only [CochainTypes.restrictedPhiExpectation, Set.mem_ofPred_eq,
    omegaQ_empirical, phiQ_empirical, Nat.cast_add, Nat.cast_one, zero_add] using hn

/-- The actual determinant envelope has subquadratic growth through the
original compact-cut/upper-Laplace graphon route. -/
theorem analyticEnvelope_eventually_le {ω : ℝ}
    (hω : 0 ≤ ω) (hsmall : 4 * ((Fintype.card G : ℝ) * ω +
      (Fintype.card G : ℝ)^2 * ω^2) ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, analyticEnvelope (smallCharacterSet n G ω) ≤
      Real.exp (δ * ((n : ℝ)+1)^2) := by
  let C : ℝ := 12 * (Fintype.card G : ℝ)^2
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (δ/2))
  filter_upwards [restrictedPhiExpectation_eventually_le hω hsmall (half_pos hδ),
    eventually_ge_atTop M] with n hn hMn
  have hMreal : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
  have hC : C < (M : ℝ) * (δ/2) := (div_lt_iff₀ (half_pos hδ)).mp hM
  have hlinear : C * ((n : ℝ)+1) ≤ (δ/2) * ((n : ℝ)+1)^2 := by
    have hbound : C ≤ (δ/2) * ((n : ℝ)+1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hbound
      (by positivity : 0 ≤ (n : ℝ)+1)
    nlinarith
  calc
    _ ≤ Real.exp (C * ((n : ℝ)+1)) *
        CochainTypes.restrictedPhiExpectation (n+1) G ω :=
      analyticEnvelope_le_phi ω
    _ ≤ Real.exp (C * ((n : ℝ)+1)) * Real.exp ((δ/2) * ((n : ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = Real.exp (C * ((n : ℝ)+1) + (δ/2) * ((n : ℝ)+1)^2) :=
      (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The explicit radius required by the regular-mass assembly is admissible. -/
theorem analyticEnvelope_at_radius_eventually_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      analyticEnvelope (smallCharacterSet n G (analyticRadius G)) ≤
        Real.exp (δ * ((n : ℝ)+1)^2) :=
  analyticEnvelope_eventually_le analyticRadius_pos.le analyticRadius_small hδ

end Hypertrees.Manuscript.GraphonCutAnalyticEnvelope
