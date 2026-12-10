import Hypertrees.TriangleFourier

/-!
# Operator-norm control of the triangle boundary law

The norm is the genuine continuous-linear-map norm on finite-dimensional
Euclidean space. The trace estimate is proved through column vectors and
Cauchy--Schwarz; no spectral or trace estimate is supplied as a hypothesis.
-/

open scoped BigOperators Classical ComplexConjugate Matrix
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

variable {n : ℕ}

/-- The linear operator represented in the standard orthonormal basis. -/
def matrixOperator (A : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A

private def matrixColumn (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    EuclideanSpace ℂ (Fin n) := toLp 2 (fun j => A j i)

private theorem trace_cube_eq_column_inner (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) :
    Matrix.trace (A ^ 3) =
      ∑ i, inner ℂ (matrixColumn A i) (matrixOperator A (matrixColumn A i)) := by
  rw [trace_cube_eq_sum]
  simp only [matrixColumn, matrixOperator, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply,
    RCLike.inner_apply', Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hstar : conj (A j i) = A i j := hA.apply i j
  rw [hstar]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The finite-dimensional inequality `|Tr A³| ≤ ‖A‖op ‖A‖HS²`
for an actual Hermitian matrix. -/
theorem norm_trace_cube_le_opNorm_mul_sum (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) :
    ‖Matrix.trace (A ^ 3)‖ ≤
      ‖matrixOperator A‖ * ∑ i, ∑ j, ‖A j i‖^2 := by
  rw [trace_cube_eq_column_inner A hA]
  calc
    _ ≤ ∑ i, ‖inner ℂ (matrixColumn A i)
        (matrixOperator A (matrixColumn A i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖matrixOperator A‖ * ‖matrixColumn A i‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖matrixColumn A i‖ * ‖matrixOperator A (matrixColumn A i)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖matrixColumn A i‖ * (‖matrixOperator A‖ * ‖matrixColumn A i‖) :=
          mul_le_mul_of_nonneg_left ((matrixOperator A).le_opNorm _)
            (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by simp only [matrixColumn, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem normalizedCharacterMatrix_isHermitian (f : Cochain n G) (χ : AddChar G ℂ) :
    (normalizedCharacterMatrix f χ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [normalizedCharacterMatrix, characterMatrix]
  · simp [normalizedCharacterMatrix, characterMatrix, hij, Ne.symm hij,
      Cochain.apply_reverse f i j, AddChar.map_neg_eq_conj]

/-- The squared Hilbert--Schmidt norm of the normalized matrix is at most one. -/
theorem normalizedCharacterMatrix_sum_norm_sq_le_one (f : Cochain n G)
    (χ : AddChar G ℂ) (hn : 0 < n) :
    (∑ i, ∑ j, ‖normalizedCharacterMatrix f χ j i‖^2) ≤ 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (i j : Fin n) :
      ‖normalizedCharacterMatrix f χ j i‖ ≤ (n : ℝ)⁻¹ := by
    by_cases hij : j = i
    · simp [normalizedCharacterMatrix, characterMatrix, hij]
    · simp [normalizedCharacterMatrix, characterMatrix, hij, AddChar.norm_apply]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((n : ℝ)⁻¹)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _) (he i j) 2
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- The trace bound used in the manuscript, now for the concrete character matrix. -/
theorem normalizedCharacterMatrix_norm_trace_cube_le (f : Cochain n G)
    (χ : AddChar G ℂ) (hn : 0 < n) :
    ‖Matrix.trace (normalizedCharacterMatrix f χ ^ 3)‖ ≤
      ‖matrixOperator (normalizedCharacterMatrix f χ)‖ := by
  calc
    _ ≤ ‖matrixOperator (normalizedCharacterMatrix f χ)‖ *
        ∑ i, ∑ j, ‖normalizedCharacterMatrix f χ j i‖^2 :=
      norm_trace_cube_le_opNorm_mul_sum _ (normalizedCharacterMatrix_isHermitian f χ)
    _ ≤ ‖matrixOperator (normalizedCharacterMatrix f χ)‖ * 1 :=
      mul_le_mul_of_nonneg_left (normalizedCharacterMatrix_sum_norm_sq_le_one f χ hn)
        (norm_nonneg _)
    _ = _ := mul_one _

/-- The exact finite normalization before replacing its factor by a constant. -/
theorem triangle_factor_mul_fourierCoeff_norm_le (f : Cochain n G)
    (hn : 3 ≤ n) (χ : AddChar G ℂ) :
    (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)^2) *
        ‖FiniteLaw.fourierCoeff (Cochain.allTriangleLaw f hn) χ‖ ≤
      ‖matrixOperator (normalizedCharacterMatrix f χ)‖ := by
  have h := normalizedCharacterMatrix_norm_trace_cube_le f χ (by omega)
  rw [normalizedCharacterMatrix_trace_cube f hn χ] at h
  have hc : (((n : ℂ) - 1) * ((n : ℂ) - 2) / (n : ℂ)^2) =
      ((((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)^2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)^2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  simpa only [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] using h

/-- For `n ≥ 6`, the finite-size correction costs at most a factor of two. -/
theorem triangle_fourierCoeff_norm_le_two_opNorm (f : Cochain n G)
    (hn : 6 ≤ n) (χ : AddChar G ℂ) :
    ‖FiniteLaw.fourierCoeff (Cochain.allTriangleLaw f (by omega)) χ‖ ≤
      2 * ‖matrixOperator (normalizedCharacterMatrix f χ)‖ := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ)^2 := sq_pos_of_pos (by linarith)
  have hhalf : (1 : ℝ) / 2 ≤
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)^2 := by
    apply (le_div_iff₀ hnpos).2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
      (show (0 : ℝ) ≤ (n : ℝ) - 6 by linarith)]
  have h := triangle_factor_mul_fourierCoeff_norm_le f (by omega) χ
  have hmul := mul_le_mul_of_nonneg_right hhalf
    (norm_nonneg (FiniteLaw.fourierCoeff (Cochain.allTriangleLaw f (by omega)) χ))
  nlinarith

/-- The maximum over the nontrivial finite character operators, with value
zero for the trivial coefficient group. This is the finite-matrix `ω(f)`. -/
def characterNorm (f : Cochain n G) : ℝ :=
  (((Finset.univ.erase (0 : AddChar G ℂ)).sup
    (fun χ => ‖matrixOperator (normalizedCharacterMatrix f χ)‖₊) : NNReal) : ℝ)

theorem characterNorm_nonneg (f : Cochain n G) : 0 ≤ characterNorm f :=
  NNReal.coe_nonneg _

theorem opNorm_le_characterNorm (f : Cochain n G) (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ‖matrixOperator (normalizedCharacterMatrix f χ)‖ ≤ characterNorm f := by
  exact_mod_cast (Finset.le_sup (f := fun ψ : AddChar G ℂ =>
    ‖matrixOperator (normalizedCharacterMatrix f ψ)‖₊)
      (show χ ∈ Finset.univ.erase (0 : AddChar G ℂ) by simp [hχ]))

/-- The TV conclusion of the finite character estimate, with an explicit
constant depending only on the coefficient group. -/
theorem triangle_tv_uniform_le_characterNorm (f : Cochain n G) (hn : 6 ≤ n) :
    FiniteLaw.tv (Cochain.allTriangleLaw f (by omega)) FiniteLaw.uniform ≤
      ((Fintype.card G - 1 : ℕ) : ℝ) * characterNorm f := by
  have hsum :
      (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖FiniteLaw.fourierCoeff (Cochain.allTriangleLaw f (by omega)) χ‖) ≤
      ((Fintype.card G - 1 : ℕ) : ℝ) * (2 * characterNorm f) := by
    calc
      _ ≤ ∑ _χ ∈ Finset.univ.erase (0 : AddChar G ℂ), 2 * characterNorm f := by
        apply Finset.sum_le_sum
        intro χ hχ
        exact (triangle_fourierCoeff_norm_le_two_opNorm f hn χ).trans
          (mul_le_mul_of_nonneg_left
            (opNorm_le_characterNorm f χ (Finset.mem_erase.mp hχ).1) (by norm_num))
      _ = _ := by simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, AddChar.card_eq, nsmul_eq_mul]
  have h := FiniteLaw.tv_uniform_le_fourier (Cochain.allTriangleLaw f (by omega))
  linarith

private def gaugeDiagonal (b : Fin n → G) (χ : AddChar G ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => χ (b i))

private theorem gaugeDiagonal_unitary (b : Fin n → G) (χ : AddChar G ℂ) :
    gaugeDiagonal b χ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  apply Unitary.mem_iff.mpr
  constructor
  · change (Matrix.diagonal (fun i => χ (b i)))ᴴ * Matrix.diagonal (fun i => χ (b i)) = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    change conj (χ (b i)) * χ (b i) = 1
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    simp
  · change Matrix.diagonal (fun i => χ (b i)) * (Matrix.diagonal (fun i => χ (b i)))ᴴ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    change χ (b i) * conj (χ (b i)) = 1
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    simp

/-- Coboundary changes are conjugation by a diagonal unitary matrix. -/
theorem normalizedCharacterMatrix_gauge (f : Cochain n G) (b : Fin n → G)
    (χ : AddChar G ℂ) :
    normalizedCharacterMatrix (Cochain.gauge f b) χ =
      (Matrix.diagonal (fun i => χ (b i)))ᴴ * normalizedCharacterMatrix f χ *
        Matrix.diagonal (fun i => χ (b i)) := by
  ext i j
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    simp [normalizedCharacterMatrix, characterMatrix]
  · simp only [normalizedCharacterMatrix, characterMatrix, hij, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, Cochain.gauge_apply, sub_eq_add_neg,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, Pi.star_apply, Complex.star_def]
    ring

open scoped Matrix.Norms.L2Operator in
theorem characterOperatorNorm_gauge (f : Cochain n G) (b : Fin n → G)
    (χ : AddChar G ℂ) :
    ‖matrixOperator (normalizedCharacterMatrix (Cochain.gauge f b) χ)‖ =
      ‖matrixOperator (normalizedCharacterMatrix f χ)‖ := by
  simp only [matrixOperator, Matrix.l2_opNorm_toEuclideanCLM]
  rw [normalizedCharacterMatrix_gauge]
  change ‖star (gaugeDiagonal b χ) * normalizedCharacterMatrix f χ * gaugeDiagonal b χ‖ = _
  rw [CStarRing.norm_mul_mem_unitary _ (gaugeDiagonal_unitary b χ),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (gaugeDiagonal_unitary b χ))]

/-- The finite character norm depends only on the cochain class. -/
theorem characterNorm_gauge (f : Cochain n G) (b : Fin n → G) :
    characterNorm (Cochain.gauge f b) = characterNorm f := by
  have h (χ : AddChar G ℂ) :
      ‖matrixOperator (normalizedCharacterMatrix (Cochain.gauge f b) χ)‖₊ =
        ‖matrixOperator (normalizedCharacterMatrix f χ)‖₊ :=
    NNReal.eq (characterOperatorNorm_gauge f b χ)
  simp only [characterNorm, h]

namespace CochainClass

/-- The all-triangle boundary law is independent of the representative. -/
def allTriangleLaw (hn : 3 ≤ n) : CochainClass n G → FiniteLaw G :=
  Quotient.lift (fun f => Cochain.allTriangleLaw f hn) (by
    rintro f g ⟨b, rfl⟩
    exact (Cochain.allTriangleLaw_gauge f hn b).symm)

/-- The character-operator maximum on the actual quotient by coboundaries. -/
def characterNorm : CochainClass n G → ℝ :=
  Quotient.lift Hypertrees.characterNorm (by
    rintro f g ⟨b, rfl⟩
    exact (Hypertrees.characterNorm_gauge f b).symm)

@[simp] theorem allTriangleLaw_mk (f : Cochain n G) (hn : 3 ≤ n) :
    allTriangleLaw hn (mk f) = Cochain.allTriangleLaw f hn := rfl

@[simp] theorem characterNorm_mk (f : Cochain n G) :
    characterNorm (mk f) = Hypertrees.characterNorm f := rfl

theorem tv_uniform_le_characterNorm (c : CochainClass n G) (hn : 6 ≤ n) :
    FiniteLaw.tv (allTriangleLaw (by omega) c) FiniteLaw.uniform ≤
      ((Fintype.card G - 1 : ℕ) : ℝ) * characterNorm c := by
  refine Quotient.inductionOn c ?_
  intro f
  exact triangle_tv_uniform_le_characterNorm f hn

end CochainClass

end Hypertrees

#print axioms Hypertrees.normalizedCharacterMatrix_trace_cube
#print axioms Hypertrees.norm_trace_cube_le_opNorm_mul_sum
#print axioms Hypertrees.triangle_tv_uniform_le_characterNorm
#print axioms Hypertrees.characterNorm_gauge
#print axioms Hypertrees.CochainClass.tv_uniform_le_characterNorm
