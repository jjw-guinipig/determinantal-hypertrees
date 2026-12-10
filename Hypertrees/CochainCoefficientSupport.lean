import Hypertrees.CochainCoefficients
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Star.Real

/-!
# Finite support bounds for the averaged determinant coefficients

A face set with a singly incident edge has no admissible nontrivial character
assignment. The Gram determinant of its triangle boundaries is at most
`3 ^ S.card`, giving the elementary summand bound in the coefficient estimate.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem firstEdge_ne_lastEdge (t : Triangle n) : firstEdge t ≠ lastEdge t := by
  intro h
  have he := congrArg (fun e : Edge n => e.val.1) h
  exact (ne_of_lt t.property.1) he

theorem firstEdge_ne_outerEdge (t : Triangle n) : firstEdge t ≠ outerEdge t := by
  intro h
  have he := congrArg (fun e : Edge n => e.val.2) h
  exact (ne_of_lt t.property.2) he

theorem lastEdge_ne_outerEdge (t : Triangle n) : lastEdge t ≠ outerEdge t := by
  intro h
  have he := congrArg (fun e : Edge n => e.val.1) h
  exact (ne_of_lt t.property.1) he.symm

@[simp] theorem boundaryCoefficient_firstEdge (t : Triangle n) :
    boundaryCoefficient t (firstEdge t) = 1 := by
  simp [boundaryCoefficient_eq, firstEdge_ne_lastEdge, firstEdge_ne_outerEdge]

@[simp] theorem boundaryCoefficient_lastEdge (t : Triangle n) :
    boundaryCoefficient t (lastEdge t) = 1 := by
  simp [boundaryCoefficient_eq, Ne.symm (firstEdge_ne_lastEdge t), lastEdge_ne_outerEdge]

@[simp] theorem boundaryCoefficient_outerEdge (t : Triangle n) :
    boundaryCoefficient t (outerEdge t) = -1 := by
  simp [boundaryCoefficient_eq, Ne.symm (firstEdge_ne_outerEdge t),
    Ne.symm (lastEdge_ne_outerEdge t)]

/-- Incidence of an unoriented edge in an increasing triangle. -/
def ContainsEdge (t : Triangle n) (e : Edge n) : Prop :=
  e = firstEdge t ∨ e = lastEdge t ∨ e = outerEdge t

theorem boundaryCoefficient_eq_zero_of_not_contains {t : Triangle n} {e : Edge n}
    (h : ¬ ContainsEdge t e) : boundaryCoefficient t e = 0 := by
  simp only [ContainsEdge, not_or] at h
  simp [boundaryCoefficient_eq, h.1, h.2.1, h.2.2]

theorem boundaryCoefficient_eq_one_or_neg_one {t : Triangle n} {e : Edge n}
    (h : ContainsEdge t e) : boundaryCoefficient t e = 1 ∨ boundaryCoefficient t e = -1 := by
  rcases h with h | h | h <;> subst e <;> simp

/-- A singly incident edge rules out every admissible nontrivial character assignment. -/
theorem assignmentCount_eq_zero_of_unique_edge (S : Finset (Triangle n))
    (t₀ : S) (e : Edge n) (ht₀ : ContainsEdge t₀.val e)
    (hunique : ∀ t : S, t ≠ t₀ → ¬ ContainsEdge t.val e) :
    assignmentCount (G := G) S = 0 := by
  classical
  let : DecidableEq S := Classical.decEq S
  unfold assignmentCount CharacterAssignment.count
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun χ => ?_⟩
  have hconstraint := (combined_eq_zero_iff_edges S χ.val).mp χ.property e
  have hprod (g : G) :
      (∏ t : S, ((χ.val t).val g) ^ boundaryCoefficient t.val e) =
        ((χ.val t₀).val g) ^ boundaryCoefficient t₀.val e := by
    apply Finset.prod_eq_single t₀
    · intro t _ ht
      rw [boundaryCoefficient_eq_zero_of_not_contains (hunique t ht), zpow_zero]
    · simp
  apply (χ.val t₀).property
  ext g
  have hg := hconstraint g
  rw [hprod] at hg
  rcases boundaryCoefficient_eq_one_or_neg_one ht₀ with h | h
  · simpa only [h, zpow_one, AddChar.zero_apply] using hg
  · simpa only [h, zpow_neg_one, inv_eq_one, AddChar.zero_apply] using hg

/-- The unweighted arithmetic-geometric mean inequality in the form needed for a Gram matrix. -/
theorem prod_le_pow_of_sum_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (c : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = (Fintype.card ι : ℝ) * c) :
    ∏ i, a i ≤ c ^ Fintype.card ι := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp
  have hcpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
  have hmean := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ)) a
    (by intro i _; norm_num) (by simpa using hcpos) (fun i _ => ha i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hmean
  rw [hsum, mul_div_cancel_left₀ c (ne_of_gt hcpos)] at hmean
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => ha i)) _) hmean (Fintype.card ι)
  simpa only [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun i _ => ha i)) hcard]
    using hpow

/-- A positive semidefinite matrix with average diagonal entry `c` has determinant at most `c^k`. -/
theorem posSemidef_det_le_pow_of_trace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (hpsd : M.PosSemidef) (c : ℝ)
    (htrace : M.trace = (Fintype.card κ : ℝ) * c) :
    M.det ≤ c ^ Fintype.card κ := by
  rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
  apply prod_le_pow_of_sum_eq _ c hpsd.eigenvalues_nonneg
  simpa using hpsd.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace

/-- The determinant bound specialized to Gram matrices. -/
theorem gram_det_le_pow_of_trace {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (c : ℝ)
    (htrace : (J.transpose * J).trace = (Fintype.card κ : ℝ) * c) :
    (J.transpose * J).det ≤ c ^ Fintype.card κ := by
  apply posSemidef_det_le_pow_of_trace _ _ c htrace
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self J

/-- The actual real boundary matrix has the signed integral incidence coefficients. -/
theorem triangleBoundary_entry (e : Edge n) (t : Triangle n) :
    BoundaryMatrices.triangleBoundary n e t = (boundaryCoefficient t e : ℝ) :=
  BoundaryMatrices.triangleBoundary_eq_integral e t

theorem triangleBoundary_entry_sq (e : Edge n) (t : Triangle n) :
    (BoundaryMatrices.triangleBoundary n e t) ^ 2 =
      (if e = firstEdge t then (1 : ℝ) else 0) +
        (if e = lastEdge t then 1 else 0) + (if e = outerEdge t then 1 else 0) := by
  by_cases h₁ : e = firstEdge t
  · subst e
    simp [triangleBoundary_entry, firstEdge_ne_lastEdge, firstEdge_ne_outerEdge]
  by_cases h₂ : e = lastEdge t
  · subst e
    simp [triangleBoundary_entry, Ne.symm (firstEdge_ne_lastEdge t), lastEdge_ne_outerEdge]
  by_cases h₃ : e = outerEdge t
  · subst e
    simp [triangleBoundary_entry, Ne.symm (firstEdge_ne_outerEdge t),
      Ne.symm (lastEdge_ne_outerEdge t)]
  simp [triangleBoundary_entry, boundaryCoefficient_eq, h₁, h₂, h₃]

/-- A triangle boundary has squared Euclidean length three. -/
theorem triangleBoundary_column_sq_sum (t : Triangle n) :
    (∑ e : Edge n, (BoundaryMatrices.triangleBoundary n e t) ^ 2) = 3 := by
  simp_rw [triangleBoundary_entry_sq]
  norm_num [Finset.sum_add_distrib]

/-- Every principal triangle Gram matrix has trace three times its size. -/
theorem triangleGram_trace (S : Finset (Triangle n)) :
    ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
      Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).trace =
        (S.card : ℝ) * 3 := by
  have hdiag (t : S) :
      ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
        Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S) t t = 3 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Determinantal.restrictColumns,
      Matrix.submatrix_apply, ← pow_two] using triangleBoundary_column_sq_sum t.val
  simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]

/-- Hadamard's bound for an arbitrary set of actual triangle boundaries. -/
theorem triangleGram_det_le (S : Finset (Triangle n)) :
    ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
      Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det ≤
        (3 : ℝ) ^ S.card := by
  simpa only [Fintype.card_coe] using gram_det_le_pow_of_trace
    (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S) 3
    (by simpa only [Fintype.card_coe] using triangleGram_trace S)

/-- A nonzero Gram determinant forces independence of the boundary columns. -/
theorem triangleBoundary_independent_of_gram_det_ne_zero (S : Finset (Triangle n))
    (hdet : ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
      Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det ≠ 0) :
    LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val) := by
  let J := Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S
  have hinj : Function.Injective (J.transpose * J).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  change LinearIndependent ℝ J.col
  apply Matrix.mulVec_injective_iff.mp
  intro a b hab
  apply hinj
  simpa only [← Matrix.mulVec_mulVec] using congrArg J.transpose.mulVec hab

/-- Every edge of a nonzero coefficient summand is shared by at least two selected faces. -/
theorem nonzero_summand_has_second_face (S : Finset (Triangle n))
    (h : (n : ℝ)⁻¹ ^ S.card *
      ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
        Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det *
          (assignmentCount (G := G) S : ℝ) ≠ 0)
    (t₀ : S) (e : Edge n) (ht₀ : ContainsEdge t₀.val e) :
    ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e := by
  by_contra hn
  push Not at hn
  have hzero := assignmentCount_eq_zero_of_unique_edge (G := G) S t₀ e ht₀ hn
  simp [hzero] at h

/-- A contributing face set has independent boundary columns. -/
theorem nonzero_summand_boundary_independent (S : Finset (Triangle n))
    (h : (n : ℝ)⁻¹ ^ S.card *
      ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
        Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det *
          (assignmentCount (G := G) S : ℝ) ≠ 0) :
    LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val) := by
  exact triangleBoundary_independent_of_gram_det_ne_zero S
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2

/-- Each face-set contribution is bounded by `(3|G|/n)^|S|`. -/
theorem coefficient_summand_le (S : Finset (Triangle n)) :
    (n : ℝ)⁻¹ ^ S.card *
      ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
        Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det *
          (assignmentCount (G := G) S : ℝ) ≤
      (3 * (Fintype.card G : ℝ) / (n : ℝ)) ^ S.card := by
  have hcount : (assignmentCount (G := G) S : ℝ) ≤
      (Fintype.card G : ℝ) ^ S.card := by
    have hnat : assignmentCount (G := G) S ≤ (Fintype.card G) ^ S.card :=
      (assignmentCount_le S).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    exact_mod_cast hnat
  calc
    _ = (n : ℝ)⁻¹ ^ S.card *
      (((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
        Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det *
          (assignmentCount (G := G) S : ℝ)) := by ring
    _ ≤ (n : ℝ)⁻¹ ^ S.card * ((3 : ℝ) ^ S.card * (Fintype.card G : ℝ) ^ S.card) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (triangleGram_det_le S) hcount (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring

/-- The empty support is the constant term, with its unique empty character assignment. -/
@[simp] theorem assignmentCount_empty : assignmentCount (G := G) (∅ : Finset (Triangle n)) = 1 := by
  have h := expect_centered_product (G := G) (∅ : Finset (Triangle n))
  simp only [Finset.prod_empty, FiniteLaw.expect_const] at h
  exact_mod_cast h.symm

/-- The averaged determinant polynomial has constant coefficient one. -/
theorem expected_coefficient_zero :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff 0) = 1 := by
  rw [expected_coefficient]
  simp [assignmentCount_empty]

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.assignmentCount_eq_zero_of_unique_edge
#print axioms Hypertrees.CochainCoefficients.triangleGram_det_le
#print axioms Hypertrees.CochainCoefficients.coefficient_summand_le
