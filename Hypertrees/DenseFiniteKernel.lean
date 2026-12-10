import Hypertrees.EntropyFiniteLaw
import Hypertrees.CharacterOperator
import Hypertrees.HermitianDeterminantBound

/-!
# Finite normalized cochain kernels and their convolution

These are the step kernels used in the graphon argument: each ordered pair of
vertices carries an actual probability law on the coefficient group.  The
convolution averages over the intermediate vertex. Fourier transformation
turns it into matrix multiplication. The extended relative entropy vanishes
exactly for an idempotent kernel.
-/

open scoped BigOperators Classical ComplexConjugate ENNReal

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

namespace FiniteLaw

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The law of the sum of two independent group-valued random variables. -/
def convolution (μ ν : FiniteLaw G) : FiniteLaw G :=
  map (fun x : G × G => x.1 + x.2) (prod μ ν)

/-- The usual finite sum formula for convolution of actual group laws. -/
theorem convolution_apply (μ ν : FiniteLaw G) (g : G) :
    convolution μ ν g = ∑ a, μ a * ν (g-a) := by
  change (∑ x : G × G, if x.1 + x.2 = g then μ x.1 * ν x.2 else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← eq_sub_iff_add_eq']
  simp


/-- Fourier transformation sends convolution of actual laws to multiplication. -/
theorem fourierCoeff_convolution (μ ν : FiniteLaw G) (χ : AddChar G ℂ) :
    fourierCoeff (convolution μ ν) χ = fourierCoeff μ χ * fourierCoeff ν χ := by
  unfold convolution fourierCoeff
  simp only [map_apply, Complex.ofReal_sum,
    apply_ite, Complex.ofReal_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp_rw [AddChar.map_add_eq_mul]
  simp only [FiniteLaw.prod, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

end FiniteLaw

/-- A normalized finite cochain kernel. Symmetry is imposed separately. -/
abbrev FiniteCochainKernel (n : ℕ) (G : Type*) [Fintype G] :=
  Fin n → Fin n → FiniteLaw G

namespace FiniteCochainKernel

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The orientation symmetry of a cochain graphon. -/
def Symmetric (W : FiniteCochainKernel n G) : Prop :=
  ∀ i j g, W i j g = W j i (-g)

/-- Fourier coefficient matrix, normalized to act on the uniform vertex space. -/
def characterMatrix (W : FiniteCochainKernel n G) (χ : AddChar G ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (n : ℂ)⁻¹ * FiniteLaw.fourierCoeff (W i j) χ

/-- Convolution averages the two-step group-label law over its middle vertex. -/
def square [NeZero n] (W : FiniteCochainKernel n G) : FiniteCochainKernel n G :=
  fun i j => {
    mass g := (n : ℝ)⁻¹ * ∑ t, (W i t).convolution (W t j) g
    nonneg g := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ => ((W i t).convolution (W t j)).nonneg g)
    total := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [FiniteLaw.total, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)
  }

@[simp] theorem square_apply [NeZero n] (W : FiniteCochainKernel n G)
    (i j : Fin n) (g : G) :
    square W i j g = (n : ℝ)⁻¹ * ∑ t, (W i t).convolution (W t j) g := rfl

/-- This is the finite step-kernel version of `Tχ(W*W)=Tχ(W)^2`. -/
theorem characterMatrix_square [NeZero n] (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    characterMatrix (square W) χ = characterMatrix W χ ^ 2 := by
  have h (i j : Fin n) :
      FiniteLaw.fourierCoeff (square W i j) χ =
        (n : ℂ)⁻¹ * ∑ t,
          FiniteLaw.fourierCoeff (W i t) χ * FiniteLaw.fourierCoeff (W t j) χ := by
    change (∑ g : G, (((n : ℝ)⁻¹ *
      ∑ t, (W i t).convolution (W t j) g : ℝ) : ℂ) * χ g) = _
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    exact FiniteLaw.fourierCoeff_convolution (W i t) (W t j) χ
  ext i j
  rw [pow_two]
  simp only [characterMatrix, h, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The natural finite relative entropy, averaged over vertex pairs. -/
def relativeEntropy [NeZero n] (W : FiniteCochainKernel n G) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ ^ 2 * ∑ i, ∑ j, FiniteLaw.relativeEntropy (W i j) (square W i j)

/-- Zero relative entropy is precisely convolution idempotence. -/
theorem relativeEntropy_eq_zero_iff [NeZero n] (W : FiniteCochainKernel n G) :
    relativeEntropy W = 0 ↔ W = square W := by
  have hn : ((n : ℝ≥0∞)⁻¹ ^ 2) ≠ 0 := by simp
  rw [relativeEntropy, mul_eq_zero, or_iff_right hn]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const,
    FiniteLaw.relativeEntropy_eq_zero_iff]
  exact ⟨fun h => funext fun i => funext fun j => h i j,
    fun h i j => congrFun (congrFun h i) j⟩

/-- Consequently every character matrix of a zero-entropy kernel is idempotent. -/
theorem characterMatrix_idempotent_of_entropy_zero [NeZero n]
    (W : FiniteCochainKernel n G) (hW : relativeEntropy W = 0) (χ : AddChar G ℂ) :
    characterMatrix W χ ^ 2 = characterMatrix W χ := by
  rw [← characterMatrix_square]
  exact congrArg (fun V => characterMatrix V χ) ((relativeEntropy_eq_zero_iff W).mp hW).symm

/-- Symmetry of the group labels gives an actual Hermitian character matrix. -/
theorem characterMatrix_isHermitian (W : FiniteCochainKernel n G)
    (hW : W.Symmetric) (χ : AddChar G ℂ) :
    (characterMatrix W χ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj ((n : ℂ)⁻¹ * ∑ g, (W j i g : ℂ) * χ g) =
    (n : ℂ)⁻¹ * ∑ g, (W i j g : ℂ) * χ g
  simp only [map_mul, map_inv₀,
    map_natCast, map_sum, Complex.conj_ofReal]
  have hs : (∑ g : G, (W j i g : ℂ) * conj (χ g)) =
      ∑ g : G, (W i j g : ℂ) * χ g := by
    calc
      _ = ∑ g : G, (W j i (-g) : ℂ) * conj (χ (-g)) :=
        (Equiv.sum_comp (Equiv.neg G) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        rw [← hW i j g, AddChar.map_neg_eq_conj]
        simp
  rw [hs]

end FiniteCochainKernel
end Hypertrees
