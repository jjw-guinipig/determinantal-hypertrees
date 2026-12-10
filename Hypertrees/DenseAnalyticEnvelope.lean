import Hypertrees.DensePhiLaplace
import Hypertrees.DenseTraceFunctional
import Hypertrees.SmallCharacterMass
import Hypertrees.FiniteTypePrefactor

/-!
# The actual small-character analytic envelope

The centered boundary Gram trace estimate is combined with the finite
partition and method-of-types bound. This is the envelope of the actual
cochain determinant polynomial, not a separate kernel model.
-/

open scoped BigOperators Classical Topology
open Filter

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.CochainWeightPolynomial

open CochainTypes FiniteCochainKernel

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- The actual trace envelope is bounded by the finite-kernel expectation,
with its explicit linear-dimensional trace correction. -/
theorem analyticEnvelope_le_phi (ω : ℝ) :
    analyticEnvelope (smallCharacterSet n G ω) ≤
      Real.exp (12 * (Fintype.card G : ℝ)^2 * ((n : ℝ)+1)) *
        restrictedPhiExpectation (n+1) G ω := by
  unfold analyticEnvelope restrictedPhiExpectation
  rw [← FiniteLaw.expect_const_mul]
  apply FiniteLaw.expect_mono
  intro f
  by_cases hf : characterNorm f ≤ ω
  · simp only [smallCharacterSet, Set.mem_ofPred_eq, CochainClass.characterNorm_mk,
      hf, ite_true]
    have h := analytic_exponent_le_functional f
    calc
      _ ≤ Real.exp (((n : ℝ)+1)^2 * analyticFunctional (uniformDiagonal f) +
          12 * (Fintype.card G : ℝ)^2 * ((n : ℝ)+1)) := Real.exp_le_exp.mpr h
      _ = _ := by rw [Real.exp_add, mul_comm]; simp only [Nat.cast_add, Nat.cast_one]
  · simp only [smallCharacterSet, Set.mem_ofPred_eq, CochainClass.characterNorm_mk,
      hf, ite_false, mul_zero, le_refl]

/-- Finite bound for the actual envelope, with the explicit type-count prefactor. -/
theorem analyticEnvelope_le_finite_types {ω θ : ℝ}
    (hω : 0 ≤ ω) (hsmall : 4 * ((Fintype.card G : ℝ) * ω +
      (Fintype.card G : ℝ)^2 * ω^2) ≤ 1)
    (hθ : 0 < θ) {m : ℕ} (hm : 1 < (m : ℝ) * θ^2) :
    analyticEnvelope (smallCharacterSet n G ω) ≤
      Real.exp (countingConstant G * θ * ((n : ℝ)+1)^2 +
        12 * (Fintype.card G : ℝ)^2 * ((n : ℝ)+1)) *
      (4^m : ℕ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^((4^m)*(4^m)*Fintype.card G) := by
  have hp := restrictedPhiExpectation_le (n := n+1) (G := G) hω hsmall hθ hm
  calc
    _ ≤ Real.exp (12 * (Fintype.card G : ℝ)^2 * ((n : ℝ)+1)) *
        restrictedPhiExpectation (n+1) G ω := analyticEnvelope_le_phi ω
    _ ≤ Real.exp (12 * (Fintype.card G : ℝ)^2 * ((n : ℝ)+1)) *
        (Real.exp (countingConstant G * θ * ((n+1 : ℕ) : ℝ)^2) *
        (4^m : ℕ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^((4^m)*(4^m)*Fintype.card G)) :=
      mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    _ = _ := by
      rw [Real.exp_add]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

/-- An explicit positive radius on which the entropy comparison is strict. -/
def analyticRadius (G : Type*) [Fintype G] : ℝ :=
  1 / (16 * (Fintype.card G : ℝ))

omit [DecidableEq G] in
theorem analyticRadius_pos : 0 < analyticRadius G := by
  unfold analyticRadius
  positivity

omit [DecidableEq G] in
theorem analyticRadius_small :
    4 * ((Fintype.card G : ℝ) * analyticRadius G +
      (Fintype.card G : ℝ)^2 * analyticRadius G^2) ≤ 1 := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  unfold analyticRadius
  field_simp
  nlinarith [sq_nonneg (Fintype.card G : ℝ)]

omit [DecidableEq G] in
/-- The finite counting constant is positive for every coefficient group. -/
theorem countingConstant_pos : 0 < countingConstant G := by
  unfold countingConstant
  positivity

omit [DecidableEq G] in
/-- A prescribed positive error is realized by a fixed finite regularity scale. -/
theorem exists_counting_scale {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ m : ℕ,
      1 < (m : ℝ)*θ^2 ∧ countingConstant G * θ = ζ := by
  let θ := ζ / countingConstant G
  have hθ : 0 < θ := div_pos hζ countingConstant_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / θ^2)
  refine ⟨θ, hθ, m, (div_lt_iff₀ (sq_pos_of_pos hθ)).mp hm, ?_⟩
  have hc : countingConstant G ≠ 0 := ne_of_gt countingConstant_pos
  dsimp [θ]
  field_simp

/-- The actual analytic envelope has subquadratic exponential growth.
Every probabilistic and entropy input is discharged by finite estimates. -/
theorem analyticEnvelope_eventually_le {ω : ℝ}
    (hω : 0 ≤ ω) (hsmall : 4 * ((Fintype.card G : ℝ) * ω +
      (Fintype.card G : ℝ)^2 * ω^2) ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, analyticEnvelope (smallCharacterSet n G ω) ≤
      Real.exp (δ*((n : ℝ)+1)^2) := by
  obtain ⟨θ, hθ, m, hm, hscale⟩ := exists_counting_scale (G := G) (half_pos hδ)
  let K : ℕ := 4^m
  let L : ℕ := K*K*Fintype.card G
  let C : ℝ := 12*(Fintype.card G : ℝ)^2 + K + 2*L
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (δ/2))
  filter_upwards [eventually_ge_atTop M] with n hn
  have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC : C < (M : ℝ)*(δ/2) := (div_lt_iff₀ (half_pos hδ)).mp hM
  have hlin : C*((n : ℝ)+1) ≤ (δ/2)*((n : ℝ)+1)^2 := by
    have hbound : C ≤ (δ/2)*((n : ℝ)+1) := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hbound
      (by positivity : 0 ≤ (n : ℝ)+1)
    nlinarith
  have hfinite := analyticEnvelope_le_finite_types (n := n) (G := G) hω hsmall hθ hm
  have htype := FiniteTypePrefactor.bound_linear K L (n+1)
  calc
    _ ≤ Real.exp (countingConstant G * θ * ((n : ℝ)+1)^2 +
        12*(Fintype.card G : ℝ)^2*((n : ℝ)+1)) *
        ((K : ℝ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^L) := by
      simpa only [K, L, Nat.cast_pow, mul_assoc] using hfinite
    _ ≤ Real.exp (countingConstant G * θ * ((n : ℝ)+1)^2 +
        12*(Fintype.card G : ℝ)^2*((n : ℝ)+1)) *
        Real.exp (((K : ℝ)+2*L)*((n : ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [Nat.cast_add, Nat.cast_one] using htype
    _ = Real.exp ((δ/2)*((n : ℝ)+1)^2 + C*((n : ℝ)+1)) := by
      rw [← Real.exp_add, hscale]
      congr 1
      dsimp [C]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The coefficient-cutoff conclusion now holds with no analytic-envelope hypothesis. -/
theorem smallCharacter_mass_tendsto_one_of_small_norm {ω : ℝ} (hω : 0 < ω)
    (hq : 2 ≤ Fintype.card G)
    (hsmall : 4 * ((Fintype.card G : ℝ) * ω +
      (Fintype.card G : ℝ)^2 * ω^2) ≤ 1) :
    Tendsto (fun n => ∑ c : CochainClass (n+1) G,
      if c ∈ smallCharacterSet n G ω then
        CochainMoments.descentProbability (BoundaryModel.law n) c else 0) atTop (𝓝 1) := by
  exact smallCharacter_mass_tendsto_one hω hq
    (fun _ hδ => analyticEnvelope_eventually_le hω.le hsmall hδ)

/-- The total determinant weight of classes within the explicit radius
`1/(16|G|)` tends to one. -/
theorem smallCharacter_mass_at_radius (hq : 2 ≤ Fintype.card G) :
    Tendsto (fun n => ∑ c : CochainClass (n+1) G,
      if c ∈ smallCharacterSet n G (analyticRadius G) then
        CochainMoments.descentProbability (BoundaryModel.law n) c else 0) atTop (𝓝 1) := by
  exact smallCharacter_mass_tendsto_one_of_small_norm analyticRadius_pos hq analyticRadius_small

end Hypertrees.CochainWeightPolynomial
