import Hypertrees.DensePhiCounting

/-!
# Convolution continuity from finite cut counting

The square of the convolution difference is a combination of four-cycle
counts. The five-edge counting lemma with a constant central edge controls
these counts, including mixed kernels, without any operator topology.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.FiniteCochainKernel

open FiniteCutCounting

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

/-- The mean inner product of two convolution squares. -/
def mixedSquareDensity (W V : FiniteCochainKernel n G) : ℝ :=
  FiniteKernelEnergy.pairing (fun i j g => square W i j g) (fun i j g => square V i j g)

theorem mixedSquareDensity_comm (W V : FiniteCochainKernel n G) :
    mixedSquareDensity W V = mixedSquareDensity V W := by
  simp only [mixedSquareDensity, FiniteKernelEnergy.pairing, mul_comm]

/-- The mixed square pairing is the actual labelled four-cycle sum. -/
theorem mixedSquareDensity_eq_sum (W V : FiniteCochainKernel n G) :
    mixedSquareDensity W V = (n : ℝ)⁻¹^4 *
      ∑ g : G, ∑ a : G, ∑ b : G, diamond (fun _ _ => 1)
        (fun i k => W i k a) (fun k j => W k j (g-a))
        (fun i l => V i l b) (fun l j => V l j (g-b)) := by
  have hp (i j : Fin n) (g : G) :
      square W i j g * square V i j g = (n : ℝ)⁻¹^2 *
        ∑ k, ∑ a, ∑ l, ∑ b,
          W i k a * W k j (g-a) * V i l b * V l j (g-b) := by
    simp only [square_apply, FiniteLaw.convolution_apply]
    calc
      _ = (n : ℝ)⁻¹^2 *
          ((∑ k, ∑ a, W i k a * W k j (g-a)) *
            (∑ l, ∑ b, V i l b * V l j (g-b))) := by ring
      _ = _ := by
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
  have hs : (∑ i, ∑ j, ∑ g : G, ∑ k, ∑ a : G, ∑ l, ∑ b : G,
      W i k a * W k j (g-a) * V i l b * V l j (g-b)) =
      ∑ g : G, ∑ a : G, ∑ b : G, diamond (fun _ _ => 1)
        (fun i k => W i k a) (fun k j => W k j (g-a))
        (fun i l => V i l b) (fun l j => V l j (g-b)) := by
    simp_rw [Finset.sum_comm (f := fun j g => ∑ k, ∑ a : G, ∑ l, ∑ b : G,
      W _ k a * W k j (g-a) * V _ l b * V l j (g-b))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    simp_rw [Finset.sum_comm (f := fun k a => ∑ l, ∑ b : G,
      W _ k a * W k _ (g-a) * V _ l b * V l _ (g-b))]
    simp_rw [Finset.sum_comm (f := fun j a => ∑ k, ∑ l, ∑ b : G,
      W _ k a * W k j (g-a) * V _ l b * V l j (g-b))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [Finset.sum_comm (f := fun l b =>
      W _ _ a * W _ _ (g-a) * V _ l b * V l _ (g-b))]
    simp_rw [Finset.sum_comm (f := fun k b => ∑ l,
      W _ k a * W k _ (g-a) * V _ l b * V l _ (g-b))]
    simp_rw [Finset.sum_comm (f := fun j b => ∑ k, ∑ l,
      W _ k a * W k j (g-a) * V _ l b * V l j (g-b))]
    rw [Finset.sum_comm]
    simp only [diamond, one_mul]
  simp only [mixedSquareDensity, FiniteKernelEnergy.pairing, hp, ← Finset.mul_sum]
  rw [hs]
  ring

/-- Mixed four-cycle counts satisfy the same dimension-independent cut estimate. -/
theorem abs_mixedSquareDensity_sub_left_le (W V U : FiniteCochainKernel n G) {ε : ℝ}
    (hε : 0 ≤ ε) (h : CoordinateCutClose W V ε) :
    |mixedSquareDensity W U - mixedSquareDensity V U| ≤
      5 * (Fintype.card G : ℝ)^3 * ε := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hzero (A : Fin n → Fin n → ℝ) :
      CutBound (fun i j => A i j - A i j) (ε*(n : ℝ)^2) := by
    intro S T
    simp only [sub_self, Finset.sum_const_zero, abs_zero]
    positivity
  have hone : Bounded (fun _ _ : Fin n => (1 : ℝ)) := fun _ _ => ⟨by norm_num, le_rfl⟩
  rw [mixedSquareDensity_eq_sum, mixedSquareDensity_eq_sum, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹^4)]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ (n : ℝ)⁻¹^4 * ∑ g : G, ∑ a : G, ∑ b : G,
        |diamond (fun _ _ => 1) (fun i k => W i k a) (fun k j => W k j (g-a))
          (fun i l => U i l b) (fun l j => U l j (g-b)) -
        diamond (fun _ _ => 1) (fun i k => V i k a) (fun k j => V k j (g-a))
          (fun i l => U i l b) (fun l j => U l j (g-b))| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun g _ => ?_))
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (n : ℝ)⁻¹^4 * ∑ _g : G, ∑ _a : G, ∑ _b : G,
        5 * (n : ℝ)^2 * (ε*(n : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simpa only [Fintype.card_fin] using
        abs_diamond_sub_le _ _ _ _ _ _ _ _ _ _ hone
          (bounded_mass W a) (bounded_mass W (g-a)) (bounded_mass U b) (bounded_mass U (g-b))
          hone (bounded_mass V a) (bounded_mass V (g-a)) (bounded_mass U b)
          (bounded_mass U (g-b)) (hzero _) (h a) (h (g-a)) (hzero _) (hzero _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

/-- Squared convolution differences are mixed four-cycle differences. -/
theorem energy_square_sub_eq (W V : FiniteCochainKernel n G) :
    FiniteKernelEnergy.energy (fun i j g => square W i j g - square V i j g) =
      (mixedSquareDensity W W - mixedSquareDensity V W) +
      (mixedSquareDensity V V - mixedSquareDensity W V) := by
  have hp (i j : Fin n) (g : G) : (square W i j g - square V i j g)^2 =
      (square W i j g * square W i j g - square V i j g * square W i j g) +
      (square V i j g * square V i j g - square W i j g * square V i j g) := by ring
  simp only [FiniteKernelEnergy.energy, hp, mixedSquareDensity,
    FiniteKernelEnergy.pairing, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Convolution maps finite coordinate cut distance to squared `L²` distance. -/
theorem energy_square_sub_le (W V : FiniteCochainKernel n G) {ε : ℝ}
    (hε : 0 ≤ ε) (h : CoordinateCutClose W V ε) :
    FiniteKernelEnergy.energy (fun i j g => square W i j g - square V i j g) ≤
      10 * (Fintype.card G : ℝ)^3 * ε := by
  rw [energy_square_sub_eq]
  have h1 := abs_mixedSquareDensity_sub_left_le W V W hε h
  have h2 := abs_mixedSquareDensity_sub_left_le W V V hε h
  have h3 := (le_abs_self (mixedSquareDensity W W - mixedSquareDensity V W)).trans h1
  have h4 := neg_le_abs (mixedSquareDensity W V - mixedSquareDensity V V)
  linarith

omit [AddCommGroup G] in
/-- A normalized probability kernel has mean squared mass at most one. -/
theorem energy_mass_le_one (W : FiniteCochainKernel n G) :
    FiniteKernelEnergy.energy (fun i j g => W i j g) ≤ 1 := by
  have hm := pairing_one W
  rw [← hm]
  unfold FiniteKernelEnergy.energy FiniteKernelEnergy.pairing
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro g _
  simpa only [pow_two] using mul_le_mul_of_nonneg_left ((W i j).mass_le_one g) ((W i j).nonneg g)

/-- The weighted mean convolution difference is uniformly small. -/
theorem pairing_abs_square_sub_le (A W V : FiniteCochainKernel n G) {ε : ℝ}
    (hε : 0 ≤ ε) (h : CoordinateCutClose W V ε) :
    FiniteKernelEnergy.pairing (fun i j g => A i j g)
      (fun i j g => |square W i j g - square V i j g|) ≤
        Real.sqrt (10 * (Fintype.card G : ℝ)^3 * ε) := by
  let D := fun i j g => square W i j g - square V i j g
  have he : FiniteKernelEnergy.energy (fun i j g => |D i j g|) =
      FiniteKernelEnergy.energy D := by simp only [FiniteKernelEnergy.energy, sq_abs]
  have hc := FiniteKernelEnergy.pairing_sq_le (fun i j g => A i j g) (fun i j g => |D i j g|)
  rw [he] at hc
  have hm := mul_le_mul_of_nonneg_right (energy_mass_le_one A) (FiniteKernelEnergy.energy_nonneg D)
  have hd := energy_square_sub_le W V hε h
  have hh : FiniteKernelEnergy.pairing (fun i j g => A i j g) (fun i j g => |D i j g|)^2 ≤
      10 * (Fintype.card G : ℝ)^3 * ε := by nlinarith
  have hnonneg : 0 ≤ FiniteKernelEnergy.pairing (fun i j g => A i j g)
      (fun i j g => |D i j g|) := by
    unfold FiniteKernelEnergy.pairing
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun g _ => mul_nonneg ((A i j).nonneg g) (abs_nonneg _))
  apply (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  exact hh

end Hypertrees.FiniteCochainKernel
