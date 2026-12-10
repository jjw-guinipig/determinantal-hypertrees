import Hypertrees.CochainAnalyticBound
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# Finite trace identities for the cochain determinant matrix

These identities use the actual edge and triangle incidence coefficients.
They separate the diagonal contribution from the lower-order off-diagonal
contribution needed in the analytic determinant bound.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

namespace CochainCoefficients

/-- Two distinct edges determine at most one triangle. -/
theorem triangle_eq_of_two_edges (t s : Triangle n) (e d : Edge n) (hed : e ≠ d)
    (hte : ContainsEdge t e) (htd : ContainsEdge t d)
    (hse : ContainsEdge s e) (hsd : ContainsEdge s d) : t = s := by
  have edgeeq (a b : Edge n) :
      a = b ↔ a.val.1 = b.val.1 ∧ a.val.2 = b.val.2 :=
    Subtype.ext_iff.trans Prod.ext_iff
  have ht₁ := t.property.1
  have ht₂ := t.property.2
  have hs₁ := s.property.1
  have hs₂ := s.property.2
  simp only [ContainsEdge] at hte htd hse hsd
  simp only [edgeeq] at hte htd hse hsd
  simp only [firstEdge, lastEdge, outerEdge] at hte htd hse hsd
  simp only [Ne, edgeeq] at hed
  apply Subtype.ext
  simp only [Prod.ext_iff]
  rcases hte with hte | hte | hte <;>
    rcases htd with htd | htd | htd <;>
      rcases hse with hse | hse | hse <;>
        rcases hsd with hsd | hsd | hsd <;> omega

theorem triangleBoundary_ne_zero_iff_contains (e : Edge n) (t : Triangle n) :
    BoundaryMatrices.triangleBoundary n e t ≠ 0 ↔ ContainsEdge t e := by
  constructor
  · intro h
    by_contra hn
    have hz := boundaryCoefficient_eq_zero_of_not_contains hn
    simp [triangleBoundary_entry, hz] at h
  · intro h
    rw [triangleBoundary_entry]
    rcases boundaryCoefficient_eq_one_or_neg_one h with he | he <;> simp [he]

/-- Each triangle contributes six ordered pairs of distinct boundary edges. -/
theorem triangle_offDiagonal_incidence_sum (t : Triangle n) :
    (∑ e : Edge n, ∑ d : Edge n, if e = d then (0 : ℝ) else
      (BoundaryMatrices.triangleBoundary n e t) ^ 2 *
        (BoundaryMatrices.triangleBoundary n d t) ^ 2) = 6 := by
  let a : Edge n → ℝ := fun e => (BoundaryMatrices.triangleBoundary n e t) ^ 2
  have hsum : ∑ e, a e = 3 := triangleBoundary_column_sq_sum t
  have ha (e : Edge n) : (a e) ^ 2 = a e := by
    rcases BoundaryMatrices.boundary_entry_cases e t with h | h | h <;> simp [a, h]
  have hrow (e : Edge n) : (∑ d : Edge n, if e = d then (0 : ℝ) else a e * a d) =
      a e * 3 - a e := by
    have hterm (d : Edge n) : (if e = d then (0 : ℝ) else a e * a d) =
        a e * a d - (if e = d then (a e) ^ 2 else 0) := by
      by_cases h : e = d
      · subst d; simp [pow_two]
      · simp [h]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ha]
  change (∑ e : Edge n, ∑ d : Edge n, if e = d then (0 : ℝ) else a e * a d) = 6
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  norm_num

end CochainCoefficients

namespace CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The exact trace expressed by the allowed and total face counts. -/
theorem centeredMatrix_trace_faces (c : CochainClass (n+1) G) :
    (centeredMatrix c).trace =
      (3 * (Fintype.card G : ℝ) * (c.allowedTriangles.card : ℝ) -
        3 * ((n+1).choose 3 : ℝ)) / ((n : ℝ) + 1) := by
  have hallowed :
      (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) c.allowedTriangles *
        (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1))
          c.allowedTriangles).transpose).trace = (c.allowedTriangles.card : ℝ) * 3 := by
    rw [Matrix.trace_mul_comm]
    exact CochainCoefficients.triangleGram_trace _
  have hfull :
      (BoundaryMatrices.triangleBoundary (n+1) *
        (BoundaryMatrices.triangleBoundary (n+1)).transpose).trace =
          ((n+1).choose 3 : ℝ) * 3 := by
    rw [Matrix.trace_mul_comm]
    have hdiag (t : Triangle (n+1)) :
        ((BoundaryMatrices.triangleBoundary (n+1)).transpose *
          BoundaryMatrices.triangleBoundary (n+1)) t t = 3 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] using
        CochainCoefficients.triangleBoundary_column_sq_sum t
    simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
      card_triangle, nsmul_eq_mul]
  rw [centeredMatrix_eq, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    hallowed, hfull]
  simp only [smul_eq_mul]
  ring

/-- The exact trace as a sum of the degree expressions appearing in the entropy argument. -/
theorem centeredMatrix_trace_degrees (c : CochainClass (n+1) G) :
    (centeredMatrix c).trace =
      ∑ e : Edge (n+1),
        ((Fintype.card G : ℝ) *
          (BoundaryMatrices.triangleDegree c.allowedTriangles e : ℝ) -
            ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
  simp only [Matrix.trace, Matrix.diag, centeredMatrix_diag]

theorem centeredMatrix_entry_sum (c : CochainClass (n+1) G) (e d : Edge (n+1)) :
    centeredMatrix c e d = ((n : ℝ) + 1)⁻¹ *
      ∑ t : Triangle (n+1), BoundaryMatrices.triangleBoundary (n+1) e t *
        weight c t * BoundaryMatrices.triangleBoundary (n+1) d t := by
  simp only [centeredMatrix, WeightedGram.matrix, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  congr 2
  ext t
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Distinct edge pairs receive a contribution from at most one face, so no cross term survives. -/
theorem centeredMatrix_offDiagonal_sq (c : CochainClass (n+1) G)
    (e d : Edge (n+1)) (hed : e ≠ d) :
    (centeredMatrix c e d) ^ 2 = ((n : ℝ) + 1)⁻¹ ^ 2 *
      ∑ t : Triangle (n+1), (weight c t) ^ 2 *
        (BoundaryMatrices.triangleBoundary (n+1) e t) ^ 2 *
          (BoundaryMatrices.triangleBoundary (n+1) d t) ^ 2 := by
  let a : Triangle (n+1) → ℝ := fun t =>
    BoundaryMatrices.triangleBoundary (n+1) e t * weight c t *
      BoundaryMatrices.triangleBoundary (n+1) d t
  have hcross (t s : Triangle (n+1)) (hts : t ≠ s) : a t * a s = 0 := by
    by_contra h
    have hte : BoundaryMatrices.triangleBoundary (n+1) e t ≠ 0 := by
      intro hz; simp [a, hz] at h
    have htd : BoundaryMatrices.triangleBoundary (n+1) d t ≠ 0 := by
      intro hz; simp [a, hz] at h
    have hse : BoundaryMatrices.triangleBoundary (n+1) e s ≠ 0 := by
      intro hz; simp [a, hz] at h
    have hsd : BoundaryMatrices.triangleBoundary (n+1) d s ≠ 0 := by
      intro hz; simp [a, hz] at h
    exact hts (CochainCoefficients.triangle_eq_of_two_edges t s e d hed
      (CochainCoefficients.triangleBoundary_ne_zero_iff_contains e t |>.mp hte)
      (CochainCoefficients.triangleBoundary_ne_zero_iff_contains d t |>.mp htd)
      (CochainCoefficients.triangleBoundary_ne_zero_iff_contains e s |>.mp hse)
      (CochainCoefficients.triangleBoundary_ne_zero_iff_contains d s |>.mp hsd))
  have hsq : (∑ t, a t) ^ 2 = ∑ t, (a t) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single t]
    · rw [pow_two]
    · intro s _ hst
      exact hcross t s hst.symm
    · simp
  rw [centeredMatrix_entry_sum, mul_pow]
  change _ * (∑ t, a t) ^ 2 = _
  rw [hsq]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [a]
  ring

theorem weight_sq_le (c : CochainClass (n+1) G) (t : Triangle (n+1)) :
    (weight c t) ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 := by
  have hcard : 1 ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty G))
  unfold weight
  split_ifs <;> nlinarith

/-- Exact off-diagonal Frobenius energy: every face contributes its six ordered edge pairs. -/
theorem centeredMatrix_offDiagonal_energy (c : CochainClass (n+1) G) :
    (∑ e : Edge (n+1), ∑ d : Edge (n+1),
      if e = d then (0 : ℝ) else (centeredMatrix c e d) ^ 2) =
        6 * ((n : ℝ) + 1)⁻¹ ^ 2 * ∑ t : Triangle (n+1), (weight c t) ^ 2 := by
  have hterm (e d : Edge (n+1)) :
      (if e = d then (0 : ℝ) else (centeredMatrix c e d) ^ 2) =
      ((n : ℝ) + 1)⁻¹ ^ 2 * ∑ t : Triangle (n+1), (weight c t) ^ 2 *
        (if e = d then 0 else (BoundaryMatrices.triangleBoundary (n+1) e t) ^ 2 *
          (BoundaryMatrices.triangleBoundary (n+1) d t) ^ 2) := by
    by_cases h : e = d
    · simp [h]
    · rw [ite_eq_right h, centeredMatrix_offDiagonal_sq c e d h]
      simp only [h, ite_false, mul_assoc]
  simp_rw [hterm, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext e
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hsum := CochainCoefficients.triangle_offDiagonal_incidence_sum t
  calc
    _ = ((n : ℝ) + 1)⁻¹ ^ 2 * (weight c t) ^ 2 *
        (∑ e : Edge (n+1), ∑ d : Edge (n+1), if e = d then (0 : ℝ) else
          (BoundaryMatrices.triangleBoundary (n+1) e t) ^ 2 *
            (BoundaryMatrices.triangleBoundary (n+1) d t) ^ 2) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [hsum]; ring

/-- An explicit linear bound for the off-diagonal error in `Tr(H_f²)`. -/
theorem centeredMatrix_offDiagonal_energy_le (c : CochainClass (n+1) G) :
    (∑ e : Edge (n+1), ∑ d : Edge (n+1),
      if e = d then (0 : ℝ) else (centeredMatrix c e d) ^ 2) ≤
        6 * (Fintype.card G : ℝ) ^ 2 * ((n : ℝ) + 1) := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [centeredMatrix_offDiagonal_energy]
  have hsum : (∑ t : Triangle (n+1), (weight c t) ^ 2) ≤
      ((n+1).choose 3 : ℝ) * (Fintype.card G : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _t : Triangle (n+1), (Fintype.card G : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun t _ => weight_sq_le c t)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, card_triangle, nsmul_eq_mul]
  have hchoose : ((n+1).choose 3 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast Nat.choose_le_pow (n+1) 3
  calc
    _ ≤ 6 * ((n : ℝ) + 1)⁻¹ ^ 2 *
        (((n+1).choose 3 : ℝ) * (Fintype.card G : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 6 * ((n : ℝ) + 1)⁻¹ ^ 2 *
        (((n : ℝ) + 1) ^ 3 * (Fintype.card G : ℝ) ^ 2) := by
      gcongr
    _ = _ := by field_simp

/-- The exact decomposition of the square trace into diagonal energy and a face sum. -/
theorem centeredMatrix_trace_square (c : CochainClass (n+1) G) :
    (centeredMatrix c ^ 2).trace =
      (∑ e : Edge (n+1), (centeredMatrix c e e) ^ 2) +
        6 * ((n : ℝ) + 1)⁻¹ ^ 2 * ∑ t : Triangle (n+1), (weight c t) ^ 2 := by
  have hsym (e d : Edge (n+1)) : centeredMatrix c d e = centeredMatrix c e d :=
    (centeredMatrix_isHermitian c).isSymm.apply e d
  have hsplit (e : Edge (n+1)) :
      (∑ d : Edge (n+1), (centeredMatrix c e d) ^ 2) =
      (centeredMatrix c e e) ^ 2 +
        ∑ d : Edge (n+1), if e = d then (0 : ℝ) else (centeredMatrix c e d) ^ 2 := by
    have hterm (d : Edge (n+1)) : (centeredMatrix c e d) ^ 2 =
        (if e = d then (centeredMatrix c e e) ^ 2 else 0) +
          (if e = d then 0 else (centeredMatrix c e d) ^ 2) := by
      by_cases h : e = d <;> simp [h]
    conv_lhs => arg 2; ext d; rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = ∑ e : Edge (n+1), ∑ d : Edge (n+1), (centeredMatrix c e d) ^ 2 := by
      simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, hsym]
    _ = _ := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, centeredMatrix_offDiagonal_energy]

/-- The error from discarding off-diagonal entries in the square trace is at most `6q²N`. -/
theorem centeredMatrix_trace_square_error (c : CochainClass (n+1) G) :
    |(centeredMatrix c ^ 2).trace -
      (∑ e : Edge (n+1), (centeredMatrix c e e) ^ 2)| ≤
        6 * (Fintype.card G : ℝ) ^ 2 * ((n : ℝ) + 1) := by
  rw [centeredMatrix_trace_square, add_sub_cancel_left,
    abs_of_nonneg (by positivity)]
  rw [← centeredMatrix_offDiagonal_energy]
  exact centeredMatrix_offDiagonal_energy_le c

/-- The square trace with its diagonal written directly in terms of allowed-face degrees. -/
theorem centeredMatrix_trace_square_degrees (c : CochainClass (n+1) G) :
    (centeredMatrix c ^ 2).trace =
      (∑ e : Edge (n+1),
        (((Fintype.card G : ℝ) * (BoundaryMatrices.triangleDegree c.allowedTriangles e : ℝ) -
          ((n : ℝ) - 1)) / ((n : ℝ) + 1)) ^ 2) +
        6 * ((n : ℝ) + 1)⁻¹ ^ 2 * ∑ t : Triangle (n+1), (weight c t) ^ 2 := by
  simpa only [centeredMatrix_diag] using centeredMatrix_trace_square c

/-- The finite diagonal correction in the first trace is exactly the cycle-vertex count. -/
theorem centeredMatrix_trace_centered_degrees (c : CochainClass (n+1) G) :
    (centeredMatrix c).trace =
      (∑ e : Edge (n+1),
        ((Fintype.card G : ℝ) * (BoundaryMatrices.triangleDegree c.allowedTriangles e : ℝ) /
          ((n : ℝ) + 1) - 1)) + (n : ℝ) := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hdiag (e : Edge (n+1)) : centeredMatrix c e e =
      ((Fintype.card G : ℝ) * (BoundaryMatrices.triangleDegree c.allowedTriangles e : ℝ) /
        ((n : ℝ) + 1) - 1) + 2 / ((n : ℝ) + 1) := by
    rw [centeredMatrix_diag]
    field_simp
    ring
  simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, card_edge, nsmul_eq_mul]
  congr 1
  rw [Nat.cast_choose_two]
  push_cast
  field_simp
  ring

end CochainWeightPolynomial
end Hypertrees

#print axioms Hypertrees.CochainWeightPolynomial.centeredMatrix_trace_centered_degrees
#print axioms Hypertrees.CochainWeightPolynomial.centeredMatrix_offDiagonal_energy
#print axioms Hypertrees.CochainWeightPolynomial.centeredMatrix_trace_square_error
