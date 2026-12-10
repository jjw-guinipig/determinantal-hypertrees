import Hypertrees.CoefficientNormalizedBound
import Hypertrees.CoefficientExponential
import Hypertrees.CoefficientCutoffSummation

/-!
# The quadratic coefficient cutoff

The connected-family bound is summed up to a positive constant times the
square of the vertex count.  The actual component factorization then gives
the same vanishing positive-degree sum for the full averaged determinant
polynomial.  No asymptotic counting estimate is an input to this theorem.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section
set_option maxRecDepth 2048

namespace Hypertrees.CochainCoefficients

variable {G : Type*} [AddCommGroup G] [Fintype G]

def coefficientCutoff (G : Type*) [Fintype G] : ℝ :=
  (CoefficientCutoffSummation.scale (coefficientConstant G))^2

theorem coefficientCutoff_pos (G : Type*) [Fintype G] : 0 < coefficientCutoff G := by
  unfold coefficientCutoff
  exact sq_pos_of_pos (CoefficientCutoffSummation.scale_pos (one_le_coefficientConstant G))

/-- The connected contribution vanishes up to any cutoff on this quadratic scale. -/
theorem connectedCoefficient_sum_cutoff_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ coefficientCutoff G * (n : ℝ)^2) :
    Tendsto (fun n => ∑ k ∈ Finset.range (K n+1), connectedCoefficient n k G)
      atTop (𝓝 0) := by
  apply CoefficientCutoffSummation.tendsto_sum_cutoff
    (fun n k => connectedCoefficient n k G) connectedCoefficient_nonneg
    (connectedCoefficient_tendsto_zero (G := G)) (one_le_coefficientConstant G)
    ?_ K hK
  intro n k hn hk _hkn
  exact connectedCoefficient_le_normalized n k hn (by omega)

theorem positive_coefficient_sum_le_exp_sub_one (n K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k)) ≤
      Real.exp (∑ k ∈ Finset.range (K+1), connectedCoefficient n k G) - 1 := by
  have h := sum_expected_coefficients_le_exp_connected (G := G) (n := n) K
  have hrange : Finset.range (K+1) = insert 0 (Finset.Icc 1 K) := by
    ext k
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [hrange,Finset.sum_insert (by simp),expected_coefficient_zero] at h
  rw [← hrange] at h
  linarith

/-- The full coefficient sum, including every disconnected family, tends to zero. -/
theorem expected_coefficient_sum_cutoff_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ coefficientCutoff G * (n : ℝ)^2) :
    Tendsto (fun n => ∑ k ∈ Finset.Icc 1 (K n),
      (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
        (fun a => (determinantPolynomial a).coeff k)) atTop (𝓝 0) := by
  have hc := connectedCoefficient_sum_cutoff_tendsto_zero (G := G) K hK
  have he : Tendsto (fun n => Real.exp
      (∑ k ∈ Finset.range (K n+1), connectedCoefficient n k G) - 1) atTop (𝓝 0) := by
    simpa only [Real.exp_zero,sub_self,Function.comp_apply] using
      (Real.continuous_exp.continuousAt.tendsto.comp hc).sub_const 1
  apply squeeze_zero
    (fun n => Finset.sum_nonneg (fun k _ => expected_coefficient_nonneg (G := G) k))
    (fun n => positive_coefficient_sum_le_exp_sub_one n (K n)) he

/-- The coefficient lemma with an explicit positive quadratic cutoff. -/
theorem quadratic_coefficient_sum_tendsto_zero :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 ⌊coefficientCutoff G * (n : ℝ)^2⌋₊,
      (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
        (fun a => (determinantPolynomial a).coeff k)) atTop (𝓝 0) := by
  apply expected_coefficient_sum_cutoff_tendsto_zero (G := G)
    (fun n : ℕ => ⌊coefficientCutoff G * (n : ℝ)^2⌋₊)
  apply Eventually.of_forall
  intro n
  exact Nat.floor_le (mul_nonneg (coefficientCutoff_pos G).le (sq_nonneg (n : ℝ)))

end Hypertrees.CochainCoefficients

namespace Hypertrees.CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The paper's cochain polynomial, with any eventual smaller cutoff. -/
theorem expected_coefficient_sum_cutoff_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤
      CochainCoefficients.coefficientCutoff G * ((n : ℝ)+1)^2) :
    Tendsto (fun n => ∑ k ∈ Finset.Icc 1 (K n),
      (UniformCochains.law (n+1) G).expect
        (fun f => (polynomial (CochainClass.mk f)).coeff k)) atTop (𝓝 0) := by
  let L : ℕ → ℕ := fun n => K (n-1)
  have hL : ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤
      CochainCoefficients.coefficientCutoff G * (n : ℝ)^2 := by
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually hK,eventually_ge_atTop (1 : ℕ)]
      with n hn hn1
    have hncast : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hn1
    simpa only [L,hncast] using hn
  have h := (CochainCoefficients.expected_coefficient_sum_cutoff_tendsto_zero
    (G := G) L hL).comp (tendsto_add_atTop_nat 1)
  apply h.congr
  intro n
  dsimp only [Function.comp_apply,L]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k _hk
  unfold UniformCochains.law
  rw [FiniteLaw.expect_map]
  simp_rw [polynomial_of_labels]

theorem quadratic_coefficient_sum_tendsto_zero_of_le (α : ℝ) (hα : 0 ≤ α)
    (hαmax : α ≤ CochainCoefficients.coefficientCutoff G) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 ⌊α*((n : ℝ)+1)^2⌋₊,
      (UniformCochains.law (n+1) G).expect
        (fun f => (polynomial (CochainClass.mk f)).coeff k)) atTop (𝓝 0) := by
  apply expected_coefficient_sum_cutoff_tendsto_zero (G := G)
    (fun n : ℕ => ⌊α*((n : ℝ)+1)^2⌋₊)
  apply Eventually.of_forall
  intro n
  exact (Nat.floor_le (mul_nonneg hα (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hαmax (sq_nonneg _))

/-- The actual cochain determinant polynomial has a vanishing quadratic
positive-degree truncation under the actual uniform cochain law. -/
theorem quadratic_coefficient_sum_tendsto_zero :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1
      ⌊CochainCoefficients.coefficientCutoff G * ((n : ℝ)+1)^2⌋₊,
        (UniformCochains.law (n+1) G).expect
          (fun f => (polynomial (CochainClass.mk f)).coeff k)) atTop (𝓝 0) := by
  have h := (CochainCoefficients.quadratic_coefficient_sum_tendsto_zero (G := G)).comp
    (tendsto_add_atTop_nat 1)
  apply h.congr
  intro n
  dsimp only [Function.comp_apply]
  simp only [Nat.cast_add,Nat.cast_one]
  apply Finset.sum_congr rfl
  intro k _hk
  unfold UniformCochains.law
  rw [FiniteLaw.expect_map]
  simp_rw [polynomial_of_labels]

end Hypertrees.CochainWeightPolynomial

#print axioms Hypertrees.CochainCoefficients.quadratic_coefficient_sum_tendsto_zero
#print axioms Hypertrees.CochainWeightPolynomial.quadratic_coefficient_sum_tendsto_zero
