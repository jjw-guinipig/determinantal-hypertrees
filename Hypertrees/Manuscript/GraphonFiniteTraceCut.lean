import Hypertrees.DensePhiCounting
import Hypertrees.DenseFiniteKernel

/-! Cubic Fourier traces are uniformly continuous in the finite coordinate
cut metric. The expansion is a decorated triangle sum. No symmetry or
block-compression hypothesis is required. -/

open scoped Classical BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.FiniteCochainKernel

open FiniteCutCounting

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

private theorem sum_three_comm {A B : Type*} [Fintype A] [Fintype B]
    (F : A → A → A → B → B → B → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, F i j k a b c) =
      ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, F i j k a b c := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (A × A × A)))
    (t := (Finset.univ : Finset (B × B × B)))
    (f := fun ijk abc => F ijk.1 ijk.2.1 ijk.2.2 abc.1 abc.2.1 abc.2.2)
  simpa only [Fintype.sum_prod_type] using h

omit [NeZero n] in
theorem trace_cube_eq_decorated_triangles (W : FiniteCochainKernel n G) (χ : AddChar G ℂ) :
    (characterMatrix W χ ^ 3).trace.re = (n : ℝ)⁻¹^3 *
      ∑ a : G, ∑ b : G, ∑ c : G, (χ a * χ b * χ c).re *
        triangle (fun i j => W j i a) (fun i k => W i k c) (fun k j => W k j b) := by
  let M := characterMatrix W χ
  have hp (i j k : Fin n) : (M i k * M k j * M j i).re =
      (n : ℝ)⁻¹^3 * ∑ a : G, ∑ b : G, ∑ c : G,
        (χ a * χ b * χ c).re * (W j i a * W i k c * W k j b) := by
    have hn : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    simp only [M, characterMatrix, FiniteLaw.fourierCoeff, hn,
      Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have ht : (M^3).trace.re = ∑ i, ∑ j, ∑ k, (M i k * M k j * M j i).re := by
    rw [show (3 : ℕ) = 2+1 from rfl, pow_succ, pow_two]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  change (M^3).trace.re = _
  rw [ht]
  simp_rw [hp]
  simp only [← Finset.mul_sum]
  rw [sum_three_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [triangle, Finset.mul_sum]

/-- Arbitrary finite kernels have a cubic trace difference bounded by the
three-edge colored counting error. -/
theorem abs_trace_cube_sub_le_cut (W V : FiniteCochainKernel n G) {θ : ℝ}
    (h : CoordinateCutClose W V θ) (χ : AddChar G ℂ) :
    |(characterMatrix W χ^3).trace.re - (characterMatrix V χ^3).trace.re| ≤
      3 * (Fintype.card G : ℝ)^3 * θ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have htranspose (g : G) : CutBound (fun i j => W j i g - V j i g) (θ*(n : ℝ)^2) := by
    intro S T
    rw [Finset.sum_comm]
    exact h g T S
  have hterm (a b c : G) :
      |(χ a * χ b * χ c).re *
        (triangle (fun i j => W j i a) (fun i k => W i k c) (fun k j => W k j b) -
         triangle (fun i j => V j i a) (fun i k => V i k c) (fun k j => V k j b))| ≤
          3*(n : ℝ)*(θ*(n : ℝ)^2) := by
    have hχ : |(χ a * χ b * χ c).re| ≤ 1 := by
      simpa only [norm_mul, AddChar.norm_apply, mul_one] using
        Complex.abs_re_le_norm (χ a * χ b * χ c)
    have hc := abs_triangle_sub_le
      (fun i j => W j i a) (fun i k => W i k c) (fun k j => W k j b)
      (fun i j => V j i a) (fun i k => V i k c) (fun k j => V k j b)
      (fun i j => bounded_mass W a j i) (bounded_mass W c) (bounded_mass W b)
      (fun i j => bounded_mass V a j i) (bounded_mass V c) (bounded_mass V b)
      (htranspose a) (h c) (h b)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχ).trans (by simpa using hc)
  rw [trace_cube_eq_decorated_triangles, trace_cube_eq_decorated_triangles,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹^3)]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ (n : ℝ)⁻¹^3 * ∑ a : G, ∑ b : G, ∑ c : G,
        |(χ a * χ b * χ c).re *
          (triangle (fun i j => W j i a) (fun i k => W i k c) (fun k j => W k j b) -
           triangle (fun i j => V j i a) (fun i k => V i k c) (fun k j => V k j b))| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹^3 * ∑ _a : G, ∑ _b : G, ∑ _c : G,
        3*(n : ℝ)*(θ*(n : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => hterm a b c
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

end Hypertrees.FiniteCochainKernel
