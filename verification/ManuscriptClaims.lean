import Hypertrees

/-!
The paper audit asks the elaborator for each full statement with no
unproved mathematical input. An unresolved claim causes a nonzero exit.
The checks cover the main results, equal weights, quantitative estimates,
and the continuum cubic obstruction under its stated hypotheses.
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

end Hypertrees.Manuscript
