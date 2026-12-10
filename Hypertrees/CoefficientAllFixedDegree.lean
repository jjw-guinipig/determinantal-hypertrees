import Hypertrees.CoefficientFixedDegree
import Hypertrees.CoefficientComponentVertices

/-!
# Vanishing of every fixed positive averaged coefficient

The previous connected estimate extends to arbitrary face families. Actual
connected components give `4 v ≤ 3 k`; counting their possible support vertices
proves an explicit `O_{G,k}(1/n)` bound. The final theorem is about the original
averaged determinant polynomial, not an auxiliary counting sequence.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- All nonzero actual face-family contributions at degree `k`. -/
def contributingFamilies (n k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    Finset (Finset (Triangle n)) :=
  Finset.univ.filter fun S => S.card = k ∧ familyWeight (G := G) S ≠ 0

theorem contributingFamilies_subset_powersetCard (n k : ℕ) :
    contributingFamilies n k G ⊆ (Finset.univ : Finset (Triangle n)).powersetCard k := by
  intro S hS
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S,(Finset.mem_filter.mp hS).2.1⟩

theorem expected_coefficient_eq_sum_familyWeight (k : ℕ) :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k) =
      ∑ S ∈ (Finset.univ : Finset (Triangle n)).powersetCard k, familyWeight (G := G) S := by
  rw [expected_coefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  simp only [familyWeight,triangleGram,hcard]
  ring

theorem expected_coefficient_eq_sum_contributing (k : ℕ) :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k) =
      ∑ S ∈ contributingFamilies n k G, familyWeight (G := G) S := by
  rw [expected_coefficient_eq_sum_familyWeight]
  symm
  apply Finset.sum_subset (contributingFamilies_subset_powersetCard n k)
  intro S hS hnot
  by_contra hnz
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S,
    (Finset.mem_powersetCard.mp hS).2,hnz⟩)

theorem contributingFamilies_vertices (k : ℕ) (S : Finset (Triangle n))
    (hS : S ∈ contributingFamilies n k G) :
    (familyVertices S).card ≤ 3*k/4 := by
  obtain ⟨hcard,hw⟩ := (Finset.mem_filter.mp hS).2
  have hv := nonzero_summand_vertices_bound (G := G) S hw
  omega

theorem card_contributingFamilies_le (n k : ℕ) :
    (contributingFamilies n k G).card ≤
      (3*k/4+1) * (n+1)^(3*k/4) * 2^((3*k/4)^3) := by
  have hsub : contributingFamilies n k G ⊆ smallVertexFamilies n (3*k/4) := by
    intro S hS
    simpa only [smallVertexFamilies,Finset.mem_filter,Finset.mem_univ,true_and]
      using contributingFamilies_vertices k S hS
  exact (Finset.card_le_card hsub).trans (card_smallVertexFamilies_le n (3*k/4))

/-- An explicit finite bound for the actual full coefficient, including disconnected families. -/
theorem expected_coefficient_le_vertex_count (k : ℕ) :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k) ≤
      ((3*k/4+1) * (n+1)^(3*k/4) * 2^((3*k/4)^3) : ℕ) *
        (3 * (Fintype.card G : ℝ) / n)^k := by
  rw [expected_coefficient_eq_sum_contributing]
  calc
    _ ≤ ∑ S ∈ contributingFamilies n k G,
        (3 * (Fintype.card G : ℝ) / n)^k := by
      apply Finset.sum_le_sum
      intro S hS
      have hcard : S.card = k := (Finset.mem_filter.mp hS).2.1
      simpa only [familyWeight,triangleGram,hcard] using coefficient_summand_le (G := G) S
    _ = ((contributingFamilies n k G).card : ℝ) *
        (3 * (Fintype.card G : ℝ) / n)^k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_contributingFamilies_le (G := G) n k) (by positivity)

/-- A fixed-degree constant for the full averaged coefficient. -/
def allFixedDegreeConstant (k : ℕ) (G : Type*) [Fintype G] : ℝ :=
  (3*k/4+1 : ℕ) * (2 : ℝ)^((3*k/4)^3) *
    (3 * (Fintype.card G : ℝ))^k * (2 : ℝ)^(3*k/4)

theorem expected_coefficient_le_inv (k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k) ≤
      allFixedDegreeConstant k G * (n : ℝ)⁻¹ := by
  let m := 3*k/4
  have hmk : m+1 ≤ k := by dsimp [m]; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hp : ((n : ℝ)+1)^m * n ≤ (2 : ℝ)^m * (n : ℝ)^k := by
    calc
      _ ≤ (2 * (n : ℝ))^m * n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) m) (le_of_lt hnpos)
      _ = (2 : ℝ)^m * (n : ℝ)^(m+1) := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hmk) (by positivity)
  have hratio : ((n : ℝ)+1)^m / (n : ℝ)^k ≤ (2 : ℝ)^m / n :=
    (div_le_div_iff₀ (pow_pos hnpos _) hnpos).mpr hp
  let C : ℝ := (3*k/4+1 : ℕ) * (2 : ℝ)^(m^3) * (3 * (Fintype.card G : ℝ))^k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ C * (((n : ℝ)+1)^m / (n : ℝ)^k) := by
      convert expected_coefficient_le_vertex_count (G := G) (n := n) k using 1
      dsimp [C,m]
      push_cast
      rw [div_pow]
      ring
    _ ≤ C * ((2 : ℝ)^m / n) := mul_le_mul_of_nonneg_left hratio hC
    _ = _ := by dsimp [allFixedDegreeConstant,C,m]; ring

/-- Every fixed positive coefficient of the actual averaged polynomial tends to zero. -/
theorem expected_coefficient_tendsto_zero (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k)) atTop (𝓝 0) := by
  have hlimit : Tendsto (fun n : ℕ => allFixedDegreeConstant k G * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)))
  apply squeeze_zero'
    (Eventually.of_forall (fun n => expected_coefficient_nonneg (G := G) (n := n) k))
    _ hlimit
  exact eventually_atTop.mpr ⟨1,fun n hn => expected_coefficient_le_inv k hn hk⟩

/-- Finite positive-degree truncations vanish. The cutoff is fixed here. -/
theorem sum_expected_coefficients_tendsto_zero (K : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 K,
      (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
        (fun a => (determinantPolynomial a).coeff k)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.Icc 1 K) (fun k hk =>
    expected_coefficient_tendsto_zero (G := G) k (Finset.mem_Icc.mp hk).1)
  simpa only [Finset.sum_const_zero] using h

end Hypertrees.CochainCoefficients

namespace Hypertrees.CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Fixed-degree vanishing for the same actual polynomial whose value at one
is the determinantal cochain probability weight. -/
theorem expected_coefficient_tendsto_zero (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (UniformCochains.law (n+1) G).expect
      (fun f => (polynomial (CochainClass.mk f)).coeff k)) atTop (𝓝 0) := by
  have h := (CochainCoefficients.expected_coefficient_tendsto_zero (G := G) k hk).comp
    (tendsto_add_atTop_nat 1)
  apply h.congr
  intro n
  dsimp only [Function.comp_apply]
  unfold UniformCochains.law
  rw [FiniteLaw.expect_map]
  simp_rw [polynomial_of_labels]

theorem sum_expected_coefficients_tendsto_zero (K : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 K,
      (UniformCochains.law (n+1) G).expect
        (fun f => (polynomial (CochainClass.mk f)).coeff k)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.Icc 1 K) (fun k hk =>
    expected_coefficient_tendsto_zero (G := G) k (Finset.mem_Icc.mp hk).1)
  simpa only [Finset.sum_const_zero] using h

end Hypertrees.CochainWeightPolynomial

#print axioms Hypertrees.CochainCoefficients.expected_coefficient_tendsto_zero
#print axioms Hypertrees.CochainCoefficients.sum_expected_coefficients_tendsto_zero
#print axioms Hypertrees.CochainWeightPolynomial.expected_coefficient_tendsto_zero
