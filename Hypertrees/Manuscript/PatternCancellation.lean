import Hypertrees.CharacterOperator
import Hypertrees.Sampling
import Hypertrees.FiniteKernel

/-! Finite estimates for the fixed-cycle Fourier argument in Proposition 3.1. -/

open scoped BigOperators Classical ComplexConjugate
open WithLp
noncomputable section

namespace Hypertrees.Manuscript

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

private theorem cube_vector_norm (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ Real.sqrt n := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Nat.cast_nonneg n)]
  change (∑ i, ‖v i‖ ^ 2) ≤ (n : ℝ)
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => pow_le_pow_left₀ (norm_nonneg (v i)) (hv i) 2)

/-- Freeze the images of all vertices except the endpoints of a distinguished edge.
The factors still incident to those endpoints give the two bounded functions. -/
theorem distinguished_edge_bound (hn : 0 < n) (f : Cochain n G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0)
    (L R : Fin n → ℂ) (hL : ∀ i, ‖L i‖ ≤ 1) (hR : ∀ i, ‖R i‖ ≤ 1) :
    ‖(n : ℂ)⁻¹ * ∑ i, ∑ j, L i * normalizedCharacterMatrix f χ i j * R j‖ ≤
      characterNorm f := by
  let A := normalizedCharacterMatrix f χ
  let x : EuclideanSpace ℂ (Fin n) := toLp 2 (fun i => conj (L i))
  let y : EuclideanSpace ℂ (Fin n) := toLp 2 R
  have hx : ‖x‖ ≤ Real.sqrt n := cube_vector_norm _ (fun i => by simpa using hL i)
  have hy : ‖y‖ ≤ Real.sqrt n := cube_vector_norm R hR
  have hinner : inner ℂ x (matrixOperator A y) = ∑ i, ∑ j, L i * A i j * R j := by
    simp [x, y, matrixOperator, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply,
      RCLike.inner_apply', Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
  have hb : ‖inner ℂ x (matrixOperator A y)‖ ≤ (n : ℝ) * characterNorm f := by
    calc
      _ ≤ ‖x‖ * ‖(matrixOperator A) y‖ := norm_inner_le_norm _ _
      _ ≤ Real.sqrt n * (characterNorm f * Real.sqrt n) :=
        mul_le_mul hx (((matrixOperator A).le_opNorm y).trans
          (mul_le_mul (opNorm_le_characterNorm f χ hχ) hy (norm_nonneg _) (characterNorm_nonneg f)))
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        calc
          Real.sqrt n * (characterNorm f * Real.sqrt n) = (Real.sqrt n)^2 * characterNorm f := by ring
          _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  change ‖(n : ℂ)⁻¹ * ∑ i, ∑ j, L i * A i j * R j‖ ≤ _
  rw [← hinner, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * characterNorm f) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
    _ = _ := by field_simp

variable {Ω : Type*} [Fintype Ω]

def complexMean (μ : FiniteLaw Ω) (F : Ω → ℂ) : ℂ := ∑ ω, (μ ω : ℂ) * F ω

/-- Averaging over the other vertices preserves the same operator-norm bound. -/
theorem frozen_pattern_bound (hn : 0 < n) (f : Cochain n G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) (μ : FiniteLaw Ω)
    (L R : Ω → Fin n → ℂ) (hL : ∀ ω i, ‖L ω i‖ ≤ 1) (hR : ∀ ω i, ‖R ω i‖ ≤ 1) :
    ‖complexMean μ (fun ω => (n:ℂ)⁻¹ * ∑ i, ∑ j,
      L ω i * normalizedCharacterMatrix f χ i j * R ω j)‖ ≤ characterNorm f := by
  unfold complexMean
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ ω, μ ω * characterNorm f := by
      apply Finset.sum_le_sum
      intro ω _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (μ.nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (distinguished_edge_bound hn f χ hχ _ _ (hL ω) (hR ω)) (μ.nonneg ω)
    _ = _ := by rw [← Finset.sum_mul, μ.total, one_mul]

/-- Total variation comparison for a complex character test of modulus at most one. -/
theorem complexMean_error (μ ν : FiniteLaw Ω) (F : Ω → ℂ) (hF : ∀ ω, ‖F ω‖ ≤ 1) :
    ‖complexMean μ F - complexMean ν F‖ ≤ 2 * FiniteLaw.tv μ ν := by
  unfold complexMean FiniteLaw.tv
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ ω, |μ ω - ν ω| := by
      apply Finset.sum_le_sum
      intro ω _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hF ω)
    _ = _ := by ring

/-- Passing from independent vertex images to injective embeddings costs O_d(1/n),
uniformly in every fixed-pattern character test. -/
theorem injection_mean_error [Nonempty (Fin n)] (d : ℕ) (hd : d ≤ Fintype.card (Fin n))
    (F : (Fin d → Fin n) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖complexMean (FiniteLaw.withoutReplacement d hd) F -
      complexMean (FiniteLaw.iid FiniteLaw.uniform d) F‖ ≤ 2 * ((d.choose 2 : ℝ) / n) := by
  apply (complexMean_error _ _ F hF).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Fintype.card_fin] using (FiniteLaw.tv_withoutReplacement_iid_le (α := Fin n) d hd)

/-- Disintegrate an IID vertex map over all coordinates except the first. -/
private theorem iid_mean_tail {α : Type*} [Fintype α] (μ : FiniteLaw α) (k : ℕ)
    (F : (Fin (k+1) → α) → ℂ) :
    complexMean (μ.iid (k+1)) F =
      complexMean (μ.iid k) (fun t => ∑ i, (μ i : ℂ) * F (Fin.cons i t)) := by
  classical
  unfold complexMean
  let E := Fin.consEquiv (fun _ : Fin (k+1) => α)
  rw [← E.sum_comp (fun z => ((μ.iid (k+1)) z : ℂ) * F z), Fintype.sum_prod_type]
  change (∑ i, ∑ t, ((μ.iid (k+1)) (Fin.cons i t) : ℂ) * F (Fin.cons i t)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [FiniteLaw.iid_succ_apply, mul_comm, mul_left_comm, mul_assoc]

/-- A fixed pattern with a nontrivial distinguished edge. L and R are the products
of its remaining character factors incident to the two endpoints, after freezing
the other d vertices; factors away from both endpoints can be incorporated in L.
The zero-diagonal extension agrees with the original test on every injection. -/
theorem injective_pattern_bound {d : ℕ} [Nonempty (Fin n)] (hn : 0 < n)
    (hd : d+2 ≤ Fintype.card (Fin n)) (f : Cochain n G) (χ : AddChar G ℂ) (hχ : χ ≠ 0)
    (F : (Fin (d+2) → Fin n) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (L R : (Fin d → Fin n) → Fin n → ℂ) (hL : ∀ t i, ‖L t i‖ ≤ 1) (hR : ∀ t i, ‖R t i‖ ≤ 1)
    (hfactor : ∀ i j t, F (Fin.cons i (Fin.cons j t)) =
      L t i * characterMatrix f χ i j * R t j) :
    ‖complexMean (FiniteLaw.withoutReplacement (d+2) hd) F‖ ≤
      characterNorm f + 2 * (((d+2).choose 2 : ℝ) / n) := by
  classical
  let μ : FiniteLaw (Fin n) := FiniteLaw.uniform
  have heq : complexMean (μ.iid (d+2)) F =
      complexMean (μ.iid d) (fun t => (n:ℂ)⁻¹ * ∑ i, ∑ j,
        L t i * normalizedCharacterMatrix f χ i j * R t j) := by
    rw [iid_mean_tail μ (d+1), iid_mean_tail μ d]
    apply congrArg (complexMean (μ.iid d))
    funext t
    simp_rw [hfactor, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [μ, FiniteLaw.uniform, normalizedCharacterMatrix, mul_comm, mul_left_comm, mul_assoc]
  have hI : ‖complexMean (μ.iid (d+2)) F‖ ≤ characterNorm f := by
    rw [heq]
    exact frozen_pattern_bound hn f χ hχ _ L R hL hR
  have hE := injection_mean_error (d+2) hd F hF
  have ht := norm_add_le (complexMean (FiniteLaw.withoutReplacement (d+2) hd) F -
    complexMean (μ.iid (d+2)) F) (complexMean (μ.iid (d+2)) F)
  rw [sub_add_cancel] at ht
  change ‖_ - complexMean (μ.iid (d+2)) F‖ ≤ _ at hE
  linarith

end Hypertrees.Manuscript
