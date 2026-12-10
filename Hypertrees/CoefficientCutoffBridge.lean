import Hypertrees.CoefficientQuadraticCutoff
import Hypertrees.DeterminantCutoff

/-! # The proved coefficient lemma in the determinant-cutoff notation -/

open scoped BigOperators Classical Topology
open Filter

noncomputable section
set_option maxRecDepth 2048

namespace Hypertrees.CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The first term in the determinant-cutoff error tends to zero, for every
cutoff below the explicitly established quadratic scale. -/
theorem low_coefficient_error_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤
      CochainCoefficients.coefficientCutoff G * ((n : ℝ)+1)^2) :
    Tendsto (fun n => ∑ k ∈ Finset.Ico 1 (K n+1), meanCoefficient n k G)
      atTop (𝓝 0) := by
  have hsets (n : ℕ) : Finset.Ico 1 (K n+1) = Finset.Icc 1 (K n) := by
    ext k
    simp only [Finset.mem_Ico,Finset.mem_Icc]
    omega
  simpa only [hsets,meanCoefficient] using
    expected_coefficient_sum_cutoff_tendsto_zero (G := G) K hK

end Hypertrees.CochainWeightPolynomial

#print axioms Hypertrees.CochainWeightPolynomial.low_coefficient_error_tendsto_zero
