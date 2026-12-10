import Hypertrees.DenseCutCounting
import Hypertrees.DenseEntropyComparison

/-!
# The analytic functional is cut-continuous on finite cochain kernels

The two terms are combinations of labelled triangle and diamond densities.
Their finite counting bounds are uniform in the number of vertices and in
all block sizes.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees


namespace FiniteCochainKernel

open FiniteCutCounting

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

/-- The labelled triangle density. -/
def triangleDensity (W : FiniteCochainKernel n G) : ℝ :=
  FiniteKernelEnergy.pairing (fun i j g => W i j g) (fun i j g => square W i j g)

/-- The labelled diamond density. -/
def diamondDensity (W : FiniteCochainKernel n G) : ℝ :=
  FiniteKernelEnergy.pairing (fun i j g => W i j g) (fun i j g => (square W i j g)^2)

omit [NeZero n] [AddCommGroup G] in
/-- Kernel masses lie in the bounded interval required by the counting lemma. -/
theorem bounded_mass (W : FiniteCochainKernel n G) (g : G) :
    Bounded (fun i j => W i j g) := fun i j => ⟨(W i j).nonneg g, (W i j).mass_le_one g⟩

/-- Expanding the convolution gives the actual labelled triangle sum. -/
theorem triangleDensity_eq_sum (W : FiniteCochainKernel n G) :
    triangleDensity W = (n : ℝ)⁻¹^3 *
      ∑ g : G, ∑ a : G, triangle (fun i j => W i j g)
        (fun i k => W i k a) (fun k j => W k j (g-a)) := by
  have hp (i j : Fin n) (g : G) :
      W i j g * square W i j g = (n : ℝ)⁻¹ *
        ∑ k, ∑ a, W i j g * W i k a * W k j (g-a) := by
    simp only [square_apply, FiniteLaw.convolution_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hs : (∑ i, ∑ j, ∑ g : G, ∑ k, ∑ a : G,
      W i j g * W i k a * W k j (g-a)) =
      ∑ g : G, ∑ a : G, triangle (fun i j => W i j g)
        (fun i k => W i k a) (fun k j => W k j (g-a)) := by
    simp_rw [Finset.sum_comm (f := fun j g => ∑ k, ∑ a : G,
      W _ j g * W _ k a * W k j (g-a))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    simp_rw [Finset.sum_comm (f := fun k a => W _ _ g * W _ k a * W k _ (g-a))]
    simp_rw [Finset.sum_comm (f := fun j a => ∑ k, W _ j g * W _ k a * W k j (g-a))]
    rw [Finset.sum_comm]
    rfl
  simp only [triangleDensity, FiniteKernelEnergy.pairing, hp, ← Finset.mul_sum]
  rw [hs]
  ring

/-- The convolution square expands into the five-edge diamond. -/
theorem diamondDensity_eq_sum (W : FiniteCochainKernel n G) :
    diamondDensity W = (n : ℝ)⁻¹^4 *
      ∑ g : G, ∑ a : G, ∑ b : G, diamond (fun i j => W i j g)
        (fun i k => W i k a) (fun k j => W k j (g-a))
        (fun i l => W i l b) (fun l j => W l j (g-b)) := by
  have hp (i j : Fin n) (g : G) :
      W i j g * (square W i j g)^2 = (n : ℝ)⁻¹^2 *
        ∑ k, ∑ a, ∑ l, ∑ b,
          W i j g * W i k a * W k j (g-a) * W i l b * W l j (g-b) := by
    simp only [square_apply, FiniteLaw.convolution_apply, pow_two,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hs : (∑ i, ∑ j, ∑ g : G, ∑ k, ∑ a : G, ∑ l, ∑ b : G,
      W i j g * W i k a * W k j (g-a) * W i l b * W l j (g-b)) =
      ∑ g : G, ∑ a : G, ∑ b : G, diamond (fun i j => W i j g)
        (fun i k => W i k a) (fun k j => W k j (g-a))
        (fun i l => W i l b) (fun l j => W l j (g-b)) := by
    simp_rw [Finset.sum_comm (f := fun j g => ∑ k, ∑ a : G, ∑ l, ∑ b : G,
      W _ j g * W _ k a * W k j (g-a) * W _ l b * W l j (g-b))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    simp_rw [Finset.sum_comm (f := fun k a => ∑ l, ∑ b : G,
      W _ _ g * W _ k a * W k _ (g-a) * W _ l b * W l _ (g-b))]
    simp_rw [Finset.sum_comm (f := fun j a => ∑ k, ∑ l, ∑ b : G,
      W _ j g * W _ k a * W k j (g-a) * W _ l b * W l j (g-b))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [Finset.sum_comm (f := fun l b =>
      W _ _ g * W _ _ a * W _ _ (g-a) * W _ l b * W l _ (g-b))]
    simp_rw [Finset.sum_comm (f := fun k b => ∑ l,
      W _ _ g * W _ k a * W k _ (g-a) * W _ l b * W l _ (g-b))]
    simp_rw [Finset.sum_comm (f := fun j b => ∑ k, ∑ l,
      W _ j g * W _ k a * W k j (g-a) * W _ l b * W l j (g-b))]
    rw [Finset.sum_comm]
    rfl
  simp only [diamondDensity, FiniteKernelEnergy.pairing, hp, ← Finset.mul_sum]
  rw [hs]
  ring

omit [AddCommGroup G] in
/-- The mean of the total mass is one with the uniform vertex normalization. -/
theorem pairing_one (W : FiniteCochainKernel n G) :
    FiniteKernelEnergy.pairing (fun i j g => W i j g) (fun _ _ _ => 1) = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [FiniteKernelEnergy.pairing, mul_one, FiniteLaw.total,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The fluctuation is exactly `q(W*W)-1`. -/
theorem convolutionFluctuation_eq (W : FiniteCochainKernel n G) (i j : Fin n) (g : G) :
    convolutionFluctuation W i j g = (Fintype.card G : ℝ) * square W i j g - 1 := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp [convolutionFluctuation, centeredFunction, mul_sub, hq]

/-- The analytic functional is a polynomial in labelled triangle and diamond
densities, apart from one absolute value. -/
theorem analyticFunctional_eq_densities (W : FiniteCochainKernel n G) :
    analyticFunctional W = |(Fintype.card G : ℝ) * triangleDensity W - 1| +
      (Fintype.card G : ℝ)^2 * diamondDensity W -
      2 * (Fintype.card G : ℝ) * triangleDensity W + 1 := by
  have hmass := pairing_one W
  have hfirst : FiniteKernelEnergy.pairing (fun i j g => W i j g)
      (convolutionFluctuation W) = (Fintype.card G : ℝ) * triangleDensity W - 1 := by
    rw [← hmass]
    simp only [FiniteKernelEnergy.pairing, convolutionFluctuation_eq, triangleDensity,
      mul_sub, mul_one, Finset.sum_sub_distrib]
    congr 1
    simp only [mul_left_comm (W _ _ _), ← Finset.mul_sum]
    ring
  have hsecond : FiniteKernelEnergy.pairing (fun i j g => W i j g)
      (fun i j g => convolutionFluctuation W i j g ^ 2) =
      (Fintype.card G : ℝ)^2 * diamondDensity W -
      2 * (Fintype.card G : ℝ) * triangleDensity W + 1 := by
    rw [← hmass]
    simp only [FiniteKernelEnergy.pairing, convolutionFluctuation_eq, triangleDensity,
      diamondDensity, sub_sq, mul_pow, one_pow, mul_one,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hh (i j : Fin n) (g : G) : W i j g * ((Fintype.card G : ℝ)^2 * (square W i j g)^2) =
        (Fintype.card G : ℝ)^2 * (W i j g * (square W i j g)^2) := by ring
    have hh' (i j : Fin n) (g : G) : W i j g * (2 * ((Fintype.card G : ℝ) * square W i j g)) =
        (2 * (Fintype.card G : ℝ)) * (W i j g * square W i j g) := by ring
    simp_rw [hh, hh', ← Finset.mul_sum]
    ring
  rw [analyticFunctional, hfirst, hsecond]
  ring

/-- Coordinatewise normalized cut distance, without an infimum over relabellings. -/
def CoordinateCutClose (W V : FiniteCochainKernel n G) (ε : ℝ) : Prop :=
  ∀ g : G, CutBound (fun i j => W i j g - V i j g) (ε * (n : ℝ)^2)

/-- The triangle density has a dimension-independent finite cut bound. -/
theorem abs_triangleDensity_sub_le (W V : FiniteCochainKernel n G) {ε : ℝ}
    (h : CoordinateCutClose W V ε) :
    |triangleDensity W - triangleDensity V| ≤ 3 * (Fintype.card G : ℝ)^2 * ε := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [triangleDensity_eq_sum, triangleDensity_eq_sum, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹^3)]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ (n : ℝ)⁻¹^3 * ∑ g : G, ∑ a : G,
        |triangle (fun i j => W i j g) (fun i k => W i k a) (fun k j => W k j (g-a)) -
        triangle (fun i j => V i j g) (fun i k => V i k a) (fun k j => V k j (g-a))| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun g _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (n : ℝ)⁻¹^3 * ∑ _g : G, ∑ _a : G, 3 * (n : ℝ) * (ε * (n : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro a _
      simpa only [Fintype.card_fin] using
        abs_triangle_sub_le _ _ _ _ _ _ (bounded_mass W g) (bounded_mass W a)
          (bounded_mass W (g-a)) (bounded_mass V g) (bounded_mass V a)
          (bounded_mass V (g-a)) (h g) (h a) (h (g-a))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

/-- The corresponding five-edge density has the same uniformity in block sizes. -/
theorem abs_diamondDensity_sub_le (W V : FiniteCochainKernel n G) {ε : ℝ}
    (h : CoordinateCutClose W V ε) :
    |diamondDensity W - diamondDensity V| ≤ 5 * (Fintype.card G : ℝ)^3 * ε := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [diamondDensity_eq_sum, diamondDensity_eq_sum, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹^4)]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ (n : ℝ)⁻¹^4 * ∑ g : G, ∑ a : G, ∑ b : G,
        |diamond (fun i j => W i j g) (fun i k => W i k a) (fun k j => W k j (g-a))
          (fun i l => W i l b) (fun l j => W l j (g-b)) -
        diamond (fun i j => V i j g) (fun i k => V i k a) (fun k j => V k j (g-a))
          (fun i l => V i l b) (fun l j => V l j (g-b))| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun g _ => ?_))
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (n : ℝ)⁻¹^4 * ∑ _g : G, ∑ _a : G, ∑ _b : G,
        5 * (n : ℝ)^2 * (ε * (n : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simpa only [Fintype.card_fin] using
        abs_diamond_sub_le _ _ _ _ _ _ _ _ _ _
          (bounded_mass W g) (bounded_mass W a) (bounded_mass W (g-a))
          (bounded_mass W b) (bounded_mass W (g-b))
          (bounded_mass V g) (bounded_mass V a) (bounded_mass V (g-a))
          (bounded_mass V b) (bounded_mass V (g-b))
          (h g) (h a) (h (g-a)) (h b) (h (g-b))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

/-- An explicit finite cut-continuity constant for the analytic functional. -/
def countingConstant (G : Type*) [Fintype G] : ℝ :=
  9 * (Fintype.card G : ℝ)^3 + 5 * (Fintype.card G : ℝ)^5

/-- The actual analytic functional is uniformly controlled by coordinate cut distance. -/
theorem abs_analyticFunctional_sub_le (W V : FiniteCochainKernel n G) {ε : ℝ}
    (h : CoordinateCutClose W V ε) :
    |analyticFunctional W - analyticFunctional V| ≤ countingConstant G * ε := by
  let q : ℝ := Fintype.card G
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hT := abs_triangleDensity_sub_le W V h
  have hD := abs_diamondDensity_sub_le W V h
  have h1 : abs (abs (q * triangleDensity W - 1) - abs (q * triangleDensity V - 1)) ≤
      q * |triangleDensity W - triangleDensity V| := by
    calc
      _ ≤ |(q * triangleDensity W - 1) - (q * triangleDensity V - 1)| :=
        abs_abs_sub_abs_le_abs_sub _ _
      _ = _ := by rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hq]
  have he : analyticFunctional W - analyticFunctional V =
      (|q * triangleDensity W - 1| - |q * triangleDensity V - 1|) +
      q^2 * (diamondDensity W - diamondDensity V) -
      (2*q) * (triangleDensity W - triangleDensity V) := by
    rw [analyticFunctional_eq_densities, analyticFunctional_eq_densities]
    dsimp [q]
    ring
  rw [he]
  calc
    _ ≤ abs (abs (q * triangleDensity W - 1) - abs (q * triangleDensity V - 1)) +
      |q^2 * (diamondDensity W - diamondDensity V)| +
      |(2*q) * (triangleDensity W - triangleDensity V)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_three (|q * triangleDensity W - 1| - |q * triangleDensity V - 1|)
          (q^2 * (diamondDensity W - diamondDensity V))
          (-((2*q) * (triangleDensity W - triangleDensity V)))
    _ ≤ q * |triangleDensity W - triangleDensity V| +
      q^2 * |diamondDensity W - diamondDensity V| +
      (2*q) * |triangleDensity W - triangleDensity V| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg q),
        abs_of_nonneg (mul_nonneg (by norm_num) hq)]
      linarith
    _ ≤ q * (3*q^2*ε) + q^2 * (5*q^3*ε) + (2*q) * (3*q^2*ε) := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hT hq)
          (mul_le_mul_of_nonneg_left hD (sq_nonneg q)))
        (mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) hq))
    _ = _ := by dsimp [countingConstant, q]; ring

end FiniteCochainKernel
end Hypertrees
