import Hypertrees.CharacterOperator
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Int.Interval

/-!
# A concrete finite net for Hermitian quadratic forms

The grid has at most `(32 * n + 1) ^ (2 * n)` points. Its points have norm
at most two, and it approximates every complex unit vector within `1/8`.
The construction is explicit coordinate rounding; no covering-number
estimate is assumed.
-/

open scoped BigOperators Classical ComplexConjugate
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees
namespace FiniteOperatorNet

abbrev Digit (n : ℕ) := ↥(Finset.Icc (-((16 * n : ℕ) : ℤ)) ((16 * n : ℕ) : ℤ))

abbrev Code (n : ℕ) := Fin n → Digit n × Digit n

def point {n : ℕ} (a : Code n) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun i => ((a i).1.val : ℂ) / (16 * n : ℂ) +
    (((a i).2.val : ℂ) / (16 * n : ℂ)) * Complex.I)

def grid (n : ℕ) : Finset (EuclideanSpace ℂ (Fin n)) :=
  (Finset.univ.image (point (n := n))).filter (fun x => ‖x‖ ≤ 2)

theorem card_digit (n : ℕ) : Fintype.card (Digit n) = 32 * n + 1 := by
  simp only [Digit, Fintype.card_coe, Int.card_Icc]
  norm_num
  omega

theorem card_grid_le (n : ℕ) : (grid n).card ≤ (32 * n + 1) ^ (2 * n) := by
  calc
    _ ≤ (Finset.univ.image (point (n := n))).card := Finset.card_filter_le _ _
    _ ≤ Fintype.card (Code n) := (Finset.card_image_le).trans_eq (Finset.card_univ)
    _ = (32 * n + 1) ^ (2 * n) := by
      simp only [Code, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, card_digit]
      rw [pow_mul]
      simp [sq]

theorem norm_le_two_of_mem_grid {n : ℕ} {x : EuclideanSpace ℂ (Fin n)}
    (hx : x ∈ grid n) : ‖x‖ ≤ 2 := (Finset.mem_filter.mp hx).2

private theorem floor_mem {n : ℕ} {x : ℝ} (hx : |x| ≤ 1) :
    ⌊(16 * n : ℝ) * x⌋ ∈ Finset.Icc (-((16 * n : ℕ) : ℤ)) ((16 * n : ℕ) : ℤ) := by
  have hlo : -(16 * n : ℝ) ≤ (16 * n : ℝ) * x := by
    have := (abs_le.mp hx).1
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 16 * n by positivity) (show 0 ≤ x + 1 by linarith)]
  have hhi : (16 * n : ℝ) * x ≤ 16 * n := by
    have := (abs_le.mp hx).2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 16 * n by positivity) (show 0 ≤ 1 - x by linarith)]
  apply Finset.mem_Icc.mpr
  constructor
  · have hcast : (-(16 * n : ℝ)) = (((-((16 * n : ℕ) : ℤ) : ℤ) : ℝ)) := by norm_cast
    rw [hcast] at hlo
    simpa only [Int.floor_intCast] using Int.floor_mono hlo
  · have hf : ⌊(16 * n : ℝ)⌋ = ((16 * n : ℕ) : ℤ) := by
      rw [show (16 * n : ℝ) = ((16 * n : ℕ) : ℝ) by norm_cast, Int.floor_natCast]
    exact (Int.floor_mono hhi).trans_eq hf

private theorem floor_error {n : ℕ} (hn : 0 < n) (x : ℝ) :
    |x - (⌊(16 * n : ℝ) * x⌋ : ℝ) / (16 * n : ℝ)| ≤ 1 / (16 * n : ℝ) := by
  have hd : 0 < (16 * n : ℝ) := by positivity
  have h1 := Int.floor_le ((16 * n : ℝ) * x)
  have h2 := Int.lt_floor_add_one ((16 * n : ℝ) * x)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).2 (by nlinarith)))]
  apply (le_div_iff₀ hd).2
  have heq : (x - (⌊(16 * n : ℝ) * x⌋ : ℝ) / (16 * n : ℝ)) * (16 * n : ℝ) =
      (16 * n : ℝ) * x - ⌊(16 * n : ℝ) * x⌋ := by field_simp
  rw [heq]
  linarith

/-- Every unit vector has a grid point within `1/8`. -/
theorem exists_close {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℂ (Fin n))
    (hx : ‖x‖ = 1) : ∃ y ∈ grid n, ‖x - y‖ ≤ (1 : ℝ) / 8 := by
  have hr (i : Fin n) : |(x i).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((PiLp.norm_apply_le x i).trans_eq hx)
  have hi (i : Fin n) : |(x i).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans ((PiLp.norm_apply_le x i).trans_eq hx)
  let a : Code n := fun i =>
    (⟨⌊(16 * n : ℝ) * (x i).re⌋, floor_mem (hr i)⟩,
     ⟨⌊(16 * n : ℝ) * (x i).im⌋, floor_mem (hi i)⟩)
  let y := point a
  have hc (i : Fin n) : ‖(x - y) i‖ ≤ 2 / (16 * n : ℝ) := by
    have hreal := floor_error hn (x i).re
    have himag := floor_error hn (x i).im
    have hyre : (y i).re = (⌊(16 * n : ℝ) * (x i).re⌋ : ℝ) / (16 * n : ℝ) := by
      simp [y, point, a, Complex.div_re, Complex.div_im]
      field_simp
    have hyim : (y i).im = (⌊(16 * n : ℝ) * (x i).im⌋ : ℝ) / (16 * n : ℝ) := by
      simp [y, point, a, Complex.div_re, Complex.div_im]
      field_simp
    have h := Complex.norm_le_abs_re_add_abs_im ((x - y) i)
    simp only [PiLp.sub_apply, Complex.sub_re, Complex.sub_im, hyre, hyim] at h
    simp only [PiLp.sub_apply]
    calc
      _ ≤ |(x i).re - (⌊(16 * n : ℝ) * (x i).re⌋ : ℝ) / (16 * n : ℝ)| +
          |(x i).im - (⌊(16 * n : ℝ) * (x i).im⌋ : ℝ) / (16 * n : ℝ)| := h
      _ ≤ 1 / (16 * n : ℝ) + 1 / (16 * n : ℝ) := add_le_add hreal himag
      _ = _ := by ring
  have herr : ‖x - y‖ ≤ (1 : ℝ) / 8 := by
    have hsq : ‖x - y‖ ^ 2 ≤ ∑ _i : Fin n, (2 / (16 * n : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hbd : (∑ _i : Fin n, (2 / (16 * n : ℝ)) ^ 2) ≤ (1 / 8 : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      nlinarith
    nlinarith [norm_nonneg (x - y)]
  refine ⟨y, ?_, herr⟩
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · have h := norm_le_norm_add_norm_sub x y
    rw [hx] at h
    linarith

/-- The quadratic form changes at most linearly with the vector. -/
theorem quadratic_difference_le {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (x y : EuclideanSpace ℂ (Fin n)) :
    |(inner ℂ x (T x)).re - (inner ℂ y (T y)).re| ≤
      ‖T‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hid : inner ℂ x (T x) - inner ℂ y (T y) =
      inner ℂ (x - y) (T x) + inner ℂ y (T (x - y)) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  calc
    _ ≤ ‖inner ℂ x (T x) - inner ℂ y (T y)‖ :=
      Complex.abs_re_le_norm _
    _ = ‖inner ℂ (x - y) (T x) + inner ℂ y (T (x - y))‖ := by rw [hid]
    _ ≤ ‖inner ℂ (x - y) (T x)‖ + ‖inner ℂ y (T (x - y))‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ * ‖T x‖ + ‖y‖ * ‖T (x - y)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖x - y‖ * (‖T‖ * ‖x‖) + ‖y‖ * (‖T‖ * ‖x - y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (T.le_opNorm (x - y)) (norm_nonneg _))
    _ = _ := by ring

/-- Bounds on the finite grid control the actual operator norm. -/
theorem norm_le_twice_grid_bound {n : ℕ} (hn : 0 < n)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hT : (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).IsSymmetric)
    {b : ℝ} (hb : 0 ≤ b)
    (hgrid : ∀ y ∈ grid n, |(inner ℂ y (T y)).re| ≤ b) : ‖T‖ ≤ 2 * b := by
  have hunit (x : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1) :
      |(inner ℂ x (T x)).re| ≤ b + (3 / 8 : ℝ) * ‖T‖ := by
    obtain ⟨y, hy, hxy⟩ := exists_close hn x hx
    have hy2 := norm_le_two_of_mem_grid hy
    have hd := quadratic_difference_le T x y
    have hd' : |(inner ℂ x (T x)).re - (inner ℂ y (T y)).re| ≤
        (3 / 8 : ℝ) * ‖T‖ := by
      calc
        _ ≤ ‖T‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := hd
        _ ≤ ‖T‖ * 3 * (1 / 8 : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg T)
          · exact hxy
          · exact norm_nonneg _
          · positivity
        _ = _ := by ring
    have habs := abs_add_le ((inner ℂ x (T x)).re - (inner ℂ y (T y)).re)
      ((inner ℂ y (T y)).re)
    simp only [sub_add_cancel] at habs
    linarith [hgrid y hy]
  have hray (x : EuclideanSpace ℂ (Fin n)) :
      |T.rayleighQuotient x| ≤ b + (3 / 8 : ℝ) * ‖T‖ := by
    by_cases hx : x = 0
    · simp only [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      positivity
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let c : ℂ := (‖x‖⁻¹ : ℝ)
    have hc : c ≠ 0 := by simp [c, hnx]
    have hnorm : ‖c • x‖ = 1 := by
      simp [c, norm_smul, hnx]
    have h := hunit (c • x) hnorm
    rw [← T.rayleigh_smul x hc]
    simpa only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, hnorm, one_pow, div_one,
      inner_re_symm (𝕜 := ℂ) (T (c • x)) (c • x), RCLike.re_eq_complex_re] using h
  have h : ‖T‖ ≤ b + (3 / 8 : ℝ) * ‖T‖ := by
    calc
      ‖T‖ = ⨆ x, |T.rayleighQuotient x| := T.norm_eq_iSup_rayleighQuotient hT
      _ ≤ b + (3 / 8 : ℝ) * ‖T‖ := ciSup_le hray
  nlinarith [norm_nonneg T]

/-- A large Hermitian matrix norm is witnessed by a point of the finite grid. -/
theorem exists_large_quadratic {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {ε : ℝ} (hε : 0 ≤ ε) (hlarge : ε < ‖matrixOperator A‖) :
    ∃ y ∈ grid n, ε / 2 < |(inner ℂ y (matrixOperator A y)).re| := by
  by_contra! h
  have hsym : ((matrixOperator A) :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hbound := norm_le_twice_grid_bound hn (matrixOperator A) hsym (by positivity) h
  linarith

end FiniteOperatorNet
end Hypertrees
