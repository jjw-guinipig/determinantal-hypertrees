import Hypertrees.DenseConvolutionCounting
import Hypertrees.DenseSmoothedEntropy

/-!
# The smoothed logarithmic functional on an actual block average

The coarse convolution is block-constant, so the projection preserves its
logarithmic pairing exactly. Only convolution continuity remains. This
avoids approximating the logarithm by an unbounded family of graph counts.
-/

open scoped BigOperators Classical
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

namespace FiniteWeakRegularity

variable {n : ℕ} [NeZero n] {G B : Type*} [AddCommGroup G] [Fintype G]

/-- Convolution of a block-constant kernel remains block-constant. -/
theorem square_averagedKernel_eq_of_same_blocks (b : Fin n → B)
    (W : FiniteCochainKernel n G) {i j i' j' : Fin n}
    (hi : b i = b i') (hj : b j = b j') :
    FiniteCochainKernel.square (averagedKernel b W) i j =
      FiniteCochainKernel.square (averagedKernel b W) i' j' := by
  apply FiniteLaw.ext
  intro g
  simp only [FiniteCochainKernel.square_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [averagedKernel_eq_of_same_blocks b W hi (show b t = b t from rfl),
    averagedKernel_eq_of_same_blocks b W (show b t = b t from rfl) hj]

/-- The projection preserves the pairing with the coarse convolution logarithm. -/
theorem pairing_log_square_averagedKernel (b : Fin n → B)
    (W : FiniteCochainKernel n G) (a : ℝ) :
    FiniteKernelEnergy.pairing (fun i j g => W i j g)
      (fun i j g => Real.log ((Fintype.card G : ℝ)*
        (FiniteCochainKernel.square (averagedKernel b W) i j g+a))) =
    FiniteCochainKernel.smoothedLogFunctional (averagedKernel b W) a := by
  let F : Fin n → Fin n → G → ℝ := fun i j g => Real.log ((Fintype.card G : ℝ)*
    (FiniteCochainKernel.square (averagedKernel b W) i j g+a))
  let z : Space (Fin n) G := toLp 2 (fun p => F p.1.1 p.1.2 p.2)
  have hz : z ∈ blockSpace b := by
    intro i j i' j' g hi hj
    change F i j g = F i' j' g
    exact congrArg (fun μ : FiniteLaw G => Real.log ((Fintype.card G : ℝ)*(μ g+a)))
      (square_averagedKernel_eq_of_same_blocks b W hi hj)
  have ho := (blockSpace (C := G) b).starProjection_inner_eq_zero (vector W) z hz
  change inner ℝ (vector W - project b (vector W)) z = 0 at ho
  rw [inner_sub_left] at ho
  have he := sub_eq_zero.mp ho
  have hs : (∑ i, ∑ j, ∑ g, W i j g * F i j g) =
      ∑ i, ∑ j, ∑ g, averagedKernel b W i j g * F i j g := by
    simpa only [PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type,
      vector, z, averagedKernel] using he
  exact congrArg (fun x => (n : ℝ)⁻¹^2*x) hs

end FiniteWeakRegularity

namespace FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G B : Type*} [AddCommGroup G] [Fintype G]

/-- One-sided Lipschitz control of the logarithm after positive smoothing. -/
theorem log_sub_le_smoothing_bound {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) :
    Real.log (x+a) - Real.log (y+a) ≤ a⁻¹*|x-y| := by
  have hxa : 0 < x+a := by linarith
  have hya : 0 < y+a := by linarith
  by_cases hxy : x ≤ y
  · have hlog := Real.log_le_log hxa (by linarith : x+a ≤ y+a)
    have hright : 0 ≤ a⁻¹*|x-y| := by positivity
    linarith
  · have hnum : 0 ≤ x-y := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hxa hya)
    rw [Real.log_div hxa.ne' hya.ne'] at hlog
    have hr : (x+a)/(y+a)-1 = (x-y)/(y+a) := by field_simp; ring
    rw [hr] at hlog
    calc
      _ ≤ (x-y)/(y+a) := hlog
      _ ≤ (x-y)/a := (div_le_div_iff₀ hya ha).2 (by nlinarith)
      _ = _ := by rw [abs_of_nonneg hnum]; ring

/-- Two-sided logarithmic continuity; the factor `q` cancels exactly. -/
theorem abs_log_q_sub_le {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) :
    |Real.log ((Fintype.card G : ℝ)*(x+a)) -
      Real.log ((Fintype.card G : ℝ)*(y+a))| ≤ a⁻¹*|x-y| := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [Real.log_mul hq (by linarith : x+a ≠ 0),
    Real.log_mul hq (by linarith : y+a ≠ 0), add_sub_add_left_eq_sub]
  have h1 := log_sub_le_smoothing_bound hx hy ha
  have h2 := log_sub_le_smoothing_bound hy hx ha
  rw [abs_sub_comm y x] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

omit [NeZero n] [AddCommGroup G] in
/-- Absolute values pass through the pairing against a nonnegative probability kernel. -/
theorem abs_pairing_mass_le (W : FiniteCochainKernel n G) (F : Fin n → Fin n → G → ℝ) :
    |FiniteKernelEnergy.pairing (fun i j g => W i j g) F| ≤
      FiniteKernelEnergy.pairing (fun i j g => W i j g) (fun i j g => |F i j g|) := by
  unfold FiniteKernelEnergy.pairing
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, ∑ g, |W i j g * F i j g| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _))
    _ = _ := by simp only [abs_mul, abs_of_nonneg ((W _ _).nonneg _)]

/-- Quantitative coarse approximation of the actual smoothed determinant functional. -/
theorem abs_smoothedLogFunctional_sub_averaged_le (b : Fin n → B)
    (W : FiniteCochainKernel n G) {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 < a)
    (h : CoordinateCutClose W (FiniteWeakRegularity.averagedKernel b W) θ) :
    |smoothedLogFunctional W a -
      smoothedLogFunctional (FiniteWeakRegularity.averagedKernel b W) a| ≤
        a⁻¹ * Real.sqrt (10*(Fintype.card G : ℝ)^3*θ) := by
  let V := FiniteWeakRegularity.averagedKernel b W
  let F : Fin n → Fin n → G → ℝ := fun i j g =>
    Real.log ((Fintype.card G : ℝ)*(square W i j g+a)) -
      Real.log ((Fintype.card G : ℝ)*(square V i j g+a))
  have he : smoothedLogFunctional W a - smoothedLogFunctional V a =
      FiniteKernelEnergy.pairing (fun i j g => W i j g) F := by
    rw [← FiniteWeakRegularity.pairing_log_square_averagedKernel b W a]
    simp only [smoothedLogFunctional, FiniteKernelEnergy.pairing, F,
      mul_sub, Finset.sum_sub_distrib]
    ring
  have hf (i j : Fin n) (g : G) : |F i j g| ≤
      a⁻¹ * |square W i j g-square V i j g| :=
    abs_log_q_sub_le ((square W i j).nonneg g) ((square V i j).nonneg g) ha
  rw [he]
  calc
    _ ≤ FiniteKernelEnergy.pairing (fun i j g => W i j g) (fun i j g => |F i j g|) :=
      abs_pairing_mass_le W F
    _ ≤ a⁻¹ * FiniteKernelEnergy.pairing (fun i j g => W i j g)
        (fun i j g => |square W i j g-square V i j g|) := by
      have hh : (∑ i, ∑ j, ∑ g, W i j g * |F i j g|) ≤
          ∑ i, ∑ j, ∑ g, W i j g * (a⁻¹ * |square W i j g-square V i j g|) := by
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hf i j g) ((W i j).nonneg g))))
      have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg ((n : ℝ)⁻¹))
      simp only [mul_left_comm (W _ _ _) a⁻¹, ← Finset.mul_sum] at hh'
      simpa only [FiniteKernelEnergy.pairing, mul_left_comm ((n : ℝ)⁻¹^2) a⁻¹] using hh'
    _ ≤ _ := mul_le_mul_of_nonneg_left (pairing_abs_square_sub_le W W V hθ h) (inv_nonneg.mpr ha.le)

end FiniteCochainKernel
end Hypertrees
