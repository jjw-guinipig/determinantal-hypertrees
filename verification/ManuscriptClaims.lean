import Hypertrees

/-!
The paper audit asks the elaborator for each full statement with no
unproved mathematical input. An unresolved claim causes a nonzero exit.
The checks cover the main results, equal weights, quantitative estimates,
the original compact-cut/upper-Laplace route, and the earlier quantitative
measurable-kernel alternative. Generic lemmas retain their stated inputs;
the actual cut-space and empirical-law results below have none left open.
-/

namespace Hypertrees.Manuscript

example (p : ℕ) [Fact p.Prime] : FixedCycleMoments p := fixedCycleMoments p
example (p u : ℕ) [Fact p.Prime] : TheoremAQuotient p u := theoremAQuotient p u
example (p u : ℕ) [Fact p.Prime] : TheoremABoundary p u := theoremABoundary p u
example (p u : ℕ) [Fact p.Prime] : CorollaryB p u := corollaryB p u

example {p : ℕ} [Fact p.Prime] (hp : Odd p) (u : ℕ) :
    ConditionalUniformity p (weightedMissing (equalWeights u)) ∧
      QuotientLaw p (weightedMissing (equalWeights u)) := uniformMissing_statistics hp u

#print axioms uniformMissing_statistics
#print axioms fixedCycleMoments
#print axioms theoremAQuotient
#print axioms theoremABoundary
#print axioms corollaryB

end Hypertrees.Manuscript

namespace Hypertrees.QuantitativeEstimates

open scoped BigOperators Classical Topology
open Filter CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

-- Lemma 4.1. The cochain polynomial uses n+1 vertices.
example : ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |∑ k ∈ Finset.Icc 1 ⌊α * ((n : ℝ) + 1)^2⌋₊, meanCoefficient n k G| ≤
      C / ((n : ℝ) + 1)^4 := lemma41

-- Lemma 3.2. One constant works for every fixed regularity threshold in (0, 1/8].
example {p : ℕ} [Fact p.Prime] [DecidableEq G] (hG : IsAddPGroup p G)
    (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 → ∀ᶠ n : ℕ in atTop,
      |regularMass p ρ n G - 1| ≤ C / ((n : ℝ) + 1)^4 :=
  regular_mass_fourth hG hq

#print axioms lemma41
#print axioms regular_mass_fourth

end Hypertrees.QuantitativeEstimates

namespace Hypertrees.Manuscript

open scoped BigOperators Classical Topology ENNReal
open Filter MeasureTheory

-- Rates for the actual number of surjections from the primary homology.
example {p : ℕ} [Fact p.Prime] (hp : Odd p) (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : IsAddPGroup p G) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |(Hypertree.law n).expect (fun T => (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ)) - 1| ≤
        C * ((n : ℝ) + 1)^(δ-2) := surjection_moment_rate hp hG hδ hδ'

example {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |(Hypertree.law n).expect (fun T =>
        (Nat.card (Surjection (T.PrimaryHomology p) (ZMod p)) : ℝ)) - 1| ≤
        C / ((n : ℝ) + 1)^2 := scalar_surjection_moment_rate hp

-- Continuum projection obstruction in §4.1, under the stated topological inputs.
example {Ω G A : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
    [TopologicalSpace A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : A → Graphon.Kernel Ω G) (K : Set A) (hK : IsCompact K)
    (hlsc : LowerSemicontinuousOn (fun a => Graphon.defect μ (F a)) K)
    (hmode : ∀ a ∈ K, ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
      ¬ (∀ᵐ xy ∂μ.prod μ, Graphon.character (F a) χ xy = 0))
    (hsym : ∀ a ∈ K, Graphon.Symmetric μ (F a))
    (htrace : ∀ a ∈ K, ∀ χ : AddChar G ℂ, χ ≠ 0 → Graphon.cubicTrace μ (F a) χ < 1) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ a ∈ K, c ≤ Graphon.defect μ (F a) :=
  Graphon.far_character_gap μ F K hK hlsc hmode hsym htrace

#print axioms surjection_moment_rate
#print axioms scalar_surjection_moment_rate
#print axioms Graphon.far_character_gap

-- Quantitative measurable-kernel alternative: no compactness or LDP input.
example {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Graphon.Kernel Ω G)
    (hW : Graphon.Symmetric μ W) (χ : AddChar G ℂ) {η τ : ℝ}
    (hτ : 0 < τ) (hE : η^2 ≤ Graphon.energy μ W χ)
    (hT : Graphon.cubicTrace μ W χ ≤ 1-τ) :
    (η^2*τ/3)^2 / (Fintype.card G : ℝ) ≤ Graphon.residualEnergy μ W :=
  Graphon.residualEnergy_ge_of_cubicTrace μ W hW χ hτ hE hT

-- Actual cochain far mass; the exponent is positive for every ρ,η > 0.
example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, CochainWeightPolynomial.farRegularMass p ρ η n G ≤
      Real.exp (-GraphonFarMass.gap G η ρ/32*((n : ℝ)+1)^2) :=
  GraphonFarMass.farRegularMass_eventually_le hG hρ hη

-- The kernel far bound and the existing finite small-character envelope.
example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 → ∀ᶠ n : ℕ in atTop,
      |CochainWeightPolynomial.regularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 :=
  Graphon.regular_mass_fourth_via_kernel_gap hG hq

-- The manuscript's triangle-distribution regularity, with the same constant.
example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 → ∀ᶠ n : ℕ in atTop,
      |triangleRegularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 :=
  Graphon.triangle_regular_mass_fourth_via_kernel_gap hG hq

#print axioms Graphon.residualEnergy_ge_of_cubicTrace
#print axioms GraphonFarMass.farRegularMass_eventually_le
#print axioms Graphon.regular_mass_fourth_via_kernel_gap
#print axioms Graphon.triangle_regular_mass_fourth_via_kernel_gap

-- Actual compact quotient of symmetric probability kernels on the unit interval.
example {G : Type*} [AddCommGroup G] [Fintype G] :
    CompactSpace (Graphon.CutGraphon G) := inferInstance

example {G : Type*} [AddCommGroup G] [Fintype G] :
    LowerSemicontinuous (Graphon.rateQ (G := G)) := Graphon.lowerSemicontinuous_rateQ

-- Upper Laplace bound for the actual empirical law; no LDP premise.
example {G : Type*} [AddCommGroup G] [Fintype G]
    (K : Set (Graphon.CutGraphon G)) (hK : IsClosed K)
    (Ψ : Graphon.CutGraphon G → ℝ) (hΨ : Continuous Ψ)
    (b : ℝ) (hbound : ∀ W ∈ K, Ψ W ≤ Graphon.rateQ W + b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).expect (fun f =>
        if Graphon.empirical f ∈ K then
          Real.exp (((n : ℝ)+1)^2 * Ψ (Graphon.empirical f)) else 0) ≤
        Real.exp ((b+ε)*((n : ℝ)+1)^2) :=
  Graphon.empirical_laplace_upper K hK Ψ hΨ b hbound hε

-- The continuum small-character comparison uses the actual L² integral operators.
example {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Graphon.Kernel Ω G)
    {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖Graphon.characterOperator μ W χ‖ ≤ r) :
    Graphon.analyticFunctional μ W ≤
      4 * ((Fintype.card G : ℝ)*r + (Fintype.card G : ℝ)^2*r^2) * Graphon.rate μ W :=
  Graphon.analyticFunctional_le_rate μ W hr hbound

-- Both analytic branches now pass through the actual compact-cut upper Laplace bound.
example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, CochainWeightPolynomial.farRegularMass p ρ η n G ≤
      Real.exp (-GraphonCutFarMass.gap G η ρ/64*((n : ℝ)+1)^2) :=
  GraphonCutFarMass.farRegularMass_eventually_le hG hρ hη

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 → ∀ᶠ n : ℕ in atTop,
      |CochainWeightPolynomial.regularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 :=
  Graphon.regular_mass_fourth_via_cut_laplace hG hq

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 → ∀ᶠ n : ℕ in atTop,
      |triangleRegularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 :=
  Graphon.triangle_regular_mass_fourth_via_cut_laplace hG hq

#print axioms Graphon.regular_mass_fourth_via_cut_laplace
#print axioms Graphon.triangle_regular_mass_fourth_via_cut_laplace

end Hypertrees.Manuscript
