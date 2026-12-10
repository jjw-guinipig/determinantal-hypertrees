import Hypertrees.DensePhiCounting
import Hypertrees.DenseCoarseEntropy
import Hypertrees.DenseBlockCompression

/-!
# A finite Laplace bound for the analytic functional

Finite weak regularity selects a bounded vertex partition. The counting lemma
transfers the analytic functional to that partition, the character operator
contracts under averaging, and the exact empirical type cost pays for its
entropy. All partitions are included before averaging over actual cochains.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

namespace FiniteCochainKernel

open FiniteWeakRegularity

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- Finite weak regularity with an exact, uniformly bounded set of named blocks. -/
theorem exists_cut_close_fixed_partition (W : FiniteCochainKernel n G)
    {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 < (m : ℝ) * θ^2) :
    ∃ a : Fin n → Fin (4^m), CoordinateCutClose W (averagedKernel a W) θ := by
  obtain ⟨k, hk, b, hb⟩ := exists_cut_close_partition W hθ hm
  let e : Fin k → Fin (4^m) := Fin.castLE hk
  have he : Function.Injective e := Fin.castLE_injective hk
  refine ⟨e ∘ b, ?_⟩
  have h := (cutClose_comp_injective b e he (vector W) θ).2 hb
  intro g S T
  have hh := h S T g
  rw [inner_cutTest] at hh
  simpa only [Fintype.card_fin, WithLp.ofLp_sub, Pi.sub_apply, vector,
    PiLp.toLp_apply, averagedKernel] using hh

end FiniteCochainKernel

namespace CochainTypes

open FiniteWeakRegularity FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Every small-character cochain admits a bounded partition that pays for its
analytic functional, up to the prescribed cut-counting error. -/
theorem exists_partition_analytic_le (f : Cochain n G) {ω θ : ℝ}
    (hω : 0 ≤ ω) (hsmall : 4 * ((Fintype.card G : ℝ) * ω +
      (Fintype.card G : ℝ)^2 * ω^2) ≤ 1)
    (hf : characterNorm f ≤ ω) (hθ : 0 < θ) {m : ℕ} (hm : 1 < (m : ℝ) * θ^2) :
    ∃ a : Fin n → Fin (4^m),
      (n : ℝ)^2 * analyticFunctional (uniformDiagonal f) ≤
        partitionRate a f + countingConstant G * θ * (n : ℝ)^2 := by
  obtain ⟨a, ha⟩ := exists_cut_close_fixed_partition (uniformDiagonal f) hθ hm
  let W := averagedKernel a (uniformDiagonal f)
  have hbound (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
      ‖matrixOperator (FiniteCochainKernel.characterMatrix W χ)‖ ≤ ω := by
    exact (characterOperator_averagedKernel_norm_le a (uniformDiagonal f) χ).trans
      ((opNorm_uniformDiagonal_le f χ hχ).trans hf)
  have hphi := analyticFunctional_le_rate_of_small_norm W hω hbound hsmall
  have hcount := abs_analyticFunctional_sub_le (uniformDiagonal f) W ha
  have hdiff := (le_abs_self (analyticFunctional (uniformDiagonal f) - analyticFunctional W)).trans hcount
  have hcost := rate_averaged_uniformDiagonal_le a f
  refine ⟨a, ?_⟩
  calc
    _ ≤ (n : ℝ)^2 * (analyticFunctional W + countingConstant G * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ (n : ℝ)^2 * rate W + countingConstant G * θ * (n : ℝ)^2 := by
      have hh := mul_le_mul_of_nonneg_left hphi (sq_nonneg (n : ℝ))
      nlinarith
    _ ≤ _ := by linarith

/-- The actual finite cochain expectation of the restricted analytic weight. -/
def restrictedPhiExpectation (n : ℕ) [NeZero n] (G : Type*) [AddCommGroup G]
    [Fintype G] (ω : ℝ) : ℝ :=
  (UniformCochains.law n G).expect (fun f =>
    if characterNorm f ≤ ω then Real.exp ((n : ℝ)^2 * analyticFunctional (uniformDiagonal f)) else 0)

/-- An explicit finite bound, whose prefactor is subexponential on the `n²` scale. -/
theorem restrictedPhiExpectation_le {ω θ : ℝ}
    (hω : 0 ≤ ω) (hsmall : 4 * ((Fintype.card G : ℝ) * ω +
      (Fintype.card G : ℝ)^2 * ω^2) ≤ 1)
    (hθ : 0 < θ) {m : ℕ} (hm : 1 < (m : ℝ) * θ^2) :
    restrictedPhiExpectation n G ω ≤
      Real.exp (countingConstant G * θ * (n : ℝ)^2) *
        (4^m : ℕ)^n * ((n.choose 2 : ℝ) + 1)^((4^m)*(4^m)*Fintype.card G) := by
  have hp (f : Cochain n G) :
      (if characterNorm f ≤ ω then
        Real.exp ((n : ℝ)^2 * analyticFunctional (uniformDiagonal f)) else 0) ≤
      Real.exp (countingConstant G * θ * (n : ℝ)^2) *
        ∑ a : Fin n → Fin (4^m), Real.exp (partitionRate a f) := by
    by_cases hf : characterNorm f ≤ ω
    · rw [ite_eq_left hf]
      obtain ⟨a, ha⟩ := exists_partition_analytic_le f hω hsmall hf hθ hm
      have hterm : Real.exp (partitionRate a f) ≤
          ∑ b : Fin n → Fin (4^m), Real.exp (partitionRate b f) :=
        Finset.single_le_sum (fun b _ => (Real.exp_pos _).le) (Finset.mem_univ a)
      calc
        _ ≤ Real.exp (partitionRate a f + countingConstant G * θ * (n : ℝ)^2) :=
          Real.exp_le_exp.mpr ha
        _ = Real.exp (countingConstant G * θ * (n : ℝ)^2) *
            Real.exp (partitionRate a f) := by rw [Real.exp_add, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
    · rw [ite_eq_right hf]
      positivity
  have hexpect : restrictedPhiExpectation n G ω ≤
      Real.exp (countingConstant G * θ * (n : ℝ)^2) *
        (UniformCochains.law n G).expect
          (fun f => ∑ a : Fin n → Fin (4^m), Real.exp (partitionRate a f)) := by
    unfold restrictedPhiExpectation FiniteLaw.expect
    calc
      _ ≤ ∑ f, UniformCochains.law n G f *
          (Real.exp (countingConstant G * θ * (n : ℝ)^2) *
            ∑ a : Fin n → Fin (4^m), Real.exp (partitionRate a f)) :=
        Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hp f)
          ((UniformCochains.law n G).nonneg f))
      _ = _ := by rw [Finset.mul_sum]; congr 1; ext f; ring
  have htype := expect_sum_exp_partitionRate_le (G := G) n (4^m)
  calc
    _ ≤ _ := hexpect.trans (mul_le_mul_of_nonneg_left htype (Real.exp_pos _).le)
    _ = _ := by simp only [Nat.cast_pow, mul_assoc]

end CochainTypes
end Hypertrees
