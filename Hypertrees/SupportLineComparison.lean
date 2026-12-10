import Hypertrees.SupportGramComparison
import Hypertrees.SupportIncidence

/-!
# The actual support Gram matrix and the weighted support line graph

Two distinct support edges determine at most one triangle. If that triangle
is allowed and has only two support edges, its two outgoing labels agree.
These incidence facts connect the exact two-face Gram Laplacian to the
weighted line Laplacian used in the forest determinant estimate.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SupportGramComparison

open SupportGram CochainCoefficients SupportLaplacian SparseMatrixTree

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Distinct edges determine their containing triangle uniquely. -/
theorem triangle_eq_of_two_edges {s t : Triangle n} {e d : Edge n}
    (hed : e ≠ d) (hse : ContainsEdge s e) (hsd : ContainsEdge s d)
    (hte : ContainsEdge t e) (htd : ContainsEdge t d) : s = t := by
  rcases hte with he | he | he <;> rcases htd with hd | hd | hd
  · exact False.elim (hed (he.trans hd.symm))
  · exact eq_of_contains_first_last s t (he ▸ hse) (hd ▸ hsd)
  · exact eq_of_contains_first_outer s t (he ▸ hse) (hd ▸ hsd)
  · exact eq_of_contains_first_last s t (hd ▸ hsd) (he ▸ hse)
  · exact False.elim (hed (he.trans hd.symm))
  · exact eq_of_contains_last_outer s t (he ▸ hse) (hd ▸ hsd)
  · exact eq_of_contains_first_outer s t (hd ▸ hsd) (he ▸ hse)
  · exact eq_of_contains_last_outer s t (hd ▸ hsd) (he ▸ hse)
  · exact False.elim (hed (he.trans hd.symm))

theorem orientedBoundary_ne_zero_iff_contains (f : Cochain n G)
    (e : SupportEdge f) (t : AllowedTriangle f) :
    orientedBoundary f e t ≠ 0 ↔ ContainsEdge t.val e.val := by
  constructor
  · intro h
    have hb : BoundaryMatrices.triangleBoundary n e.val t.val ≠ 0 :=
      fun hz => h (by simp [orientedBoundary, boundary, hz])
    simpa only [triangleEdges, Finset.mem_insert, Finset.mem_singleton, ContainsEdge]
      using mem_triangleEdges_of_boundary_ne_zero e.val t.val hb
  · intro h
    rcases boundaryCoefficient_eq_one_or_neg_one h with h | h <;>
      simp [orientedBoundary, boundary, triangleBoundary_entry, h, orientation_ne_zero]

theorem orientedBoundary_sq_le_one (f : Cochain n G)
    (e : SupportEdge f) (t : AllowedTriangle f) : (orientedBoundary f e t)^2 ≤ 1 := by
  by_cases hc : ContainsEdge t.val e.val
  · rcases boundaryCoefficient_eq_one_or_neg_one hc with h | h <;>
      simp [orientedBoundary, boundary, triangleBoundary_entry, h]
  · have hz := boundaryCoefficient_eq_zero_of_not_contains hc
    simp [orientedBoundary, boundary, triangleBoundary_entry, hz]

omit [Fintype G] in
theorem sameOutgoing_first_last (f : Cochain n G) (t : Triangle n)
    (hc : Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0)
    (hfirst : f t.val.1 t.val.2.1 ≠ 0) (houter : f t.val.1 t.val.2.2 = 0) :
    SameOutgoing f (firstEdge t) (lastEdge t) := by
  refine ⟨t.val.2.1, ?_, ?_⟩
  · simpa [outgoing, firstEdge, ne_of_gt t.property.1] using neg_ne_zero.mpr hfirst
  · simp only [Cochain.curl, houter, sub_zero] at hc
    have hlabel : -f t.val.1 t.val.2.1 = f t.val.2.1 t.val.2.2 :=
      neg_eq_iff_add_eq_zero.mpr hc
    simpa [outgoing, firstEdge, lastEdge, ne_of_gt t.property.1] using hlabel

omit [Fintype G] in
theorem sameOutgoing_first_outer (f : Cochain n G) (t : Triangle n)
    (hc : Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0)
    (hfirst : f t.val.1 t.val.2.1 ≠ 0) (hlast : f t.val.2.1 t.val.2.2 = 0) :
    SameOutgoing f (firstEdge t) (outerEdge t) := by
  refine ⟨t.val.1, ?_, ?_⟩
  · simpa [outgoing, firstEdge] using hfirst
  · simp only [Cochain.curl, hlast, add_zero, sub_eq_zero] at hc
    simpa [outgoing, firstEdge, outerEdge] using hc

omit [Fintype G] in
theorem sameOutgoing_last_outer (f : Cochain n G) (t : Triangle n)
    (hc : Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0)
    (hlast : f t.val.2.1 t.val.2.2 ≠ 0) (hfirst : f t.val.1 t.val.2.1 = 0) :
    SameOutgoing f (lastEdge t) (outerEdge t) := by
  refine ⟨t.val.2.2, ?_, ?_⟩
  · simpa [outgoing, lastEdge, ne_of_gt t.property.2] using neg_ne_zero.mpr hlast
  · simp only [Cochain.curl, hfirst, zero_add, sub_eq_zero] at hc
    simpa [outgoing, lastEdge, outerEdge, ne_of_gt t.property.2,
      ne_of_gt (lt_trans t.property.1 t.property.2)] using congrArg Neg.neg hc

omit [Fintype G] in
/-- A small allowed triangle joining two support edges produces equal
outgoing labels at their common endpoint. -/
theorem small_pair_sameOutgoing (f : Cochain n G) (t : AllowedTriangle f)
    (ht : Small f t) (e d : SupportEdge f) (hed : e ≠ d)
    (he : ContainsEdge t.val e.val) (hd : ContainsEdge t.val d.val) :
    SameOutgoing f e.val d.val := by
  have hed' : e.val ≠ d.val := fun h => hed (Subtype.ext h)
  have hfirst (h : e.val = firstEdge t.val) : f t.val.val.1 t.val.val.2.1 ≠ 0 := by
    simpa [h, firstEdge] using e.property
  have hlast (h : e.val = lastEdge t.val) : f t.val.val.2.1 t.val.val.2.2 ≠ 0 := by
    simpa [h, lastEdge] using e.property
  have houter (h : e.val = outerEdge t.val) : f t.val.val.1 t.val.val.2.2 ≠ 0 := by
    simpa [h, outerEdge] using e.property
  have hfirst' (h : d.val = firstEdge t.val) : f t.val.val.1 t.val.val.2.1 ≠ 0 := by
    simpa [h, firstEdge] using d.property
  have hlast' (h : d.val = lastEdge t.val) : f t.val.val.2.1 t.val.val.2.2 ≠ 0 := by
    simpa [h, lastEdge] using d.property
  have houter' (h : d.val = outerEdge t.val) : f t.val.val.1 t.val.val.2.2 ≠ 0 := by
    simpa [h, outerEdge] using d.property
  rcases he with he | he | he <;> rcases hd with hd | hd | hd
  · exact False.elim (hed' (he.trans hd.symm))
  · rw [he, hd]
    exact sameOutgoing_first_last f t.val t.property (hfirst he)
      ((ht.resolve_left (hfirst he)).resolve_left (hlast' hd))
  · rw [he, hd]
    exact sameOutgoing_first_outer f t.val t.property (hfirst he)
      ((ht.resolve_left (hfirst he)).resolve_right (houter' hd))
  · rw [he, hd, sameOutgoing_symm]
    exact sameOutgoing_first_last f t.val t.property (hfirst' hd)
      ((ht.resolve_left (hfirst' hd)).resolve_left (hlast he))
  · exact False.elim (hed' (he.trans hd.symm))
  · rw [he, hd]
    exact sameOutgoing_last_outer f t.val t.property (hlast he)
      (ht.resolve_right (not_or.mpr ⟨hlast he, houter' hd⟩))
  · rw [he, hd, sameOutgoing_symm]
    exact sameOutgoing_first_outer f t.val t.property (hfirst' hd)
      ((ht.resolve_left (hfirst' hd)).resolve_right (houter he))
  · rw [he, hd, sameOutgoing_symm]
    exact sameOutgoing_last_outer f t.val t.property (hlast' hd)
      (ht.resolve_right (not_or.mpr ⟨hlast' hd, houter he⟩))
  · exact False.elim (hed' (he.trans hd.symm))

theorem incident_of_contains_two (t : Triangle n) {e d : Edge n}
    (hed : e ≠ d) (he : ContainsEdge t e) (hd : ContainsEdge t d) : Incident e d := by
  refine ⟨hed, ?_⟩
  rcases he with he | he | he <;> rcases hd with hd | hd | hd <;>
    simp [he, hd, firstEdge, lastEdge, outerEdge]

/-- The exact two-face weights are dominated by the manuscript's weighted
support-line edges; the positive parameter provides additional slack. -/
theorem twoFaceWeight_le_line (f : Cochain n G) {lam : ℝ} (hlam : 0 ≤ lam)
    (e d : SupportEdge f) : twoFaceWeight f e d ≤ weight f lam e d := by
  by_cases hed : e = d
  · subst d
    simp [twoFaceWeight, SparseGramComparison.weights]
  let a : {t : AllowedTriangle f // Small f t} → ℝ :=
    fun t => -(orientedBoundary f e t.val * orientedBoundary f d t.val)
  have heq : twoFaceWeight f e d = ∑ t, a t := by
    simp only [twoFaceWeight, SparseGramComparison.weights, hed, ite_false,
      SparseGramComparison.partGram, Matrix.mul_apply, Matrix.transpose_apply,
      SparseGramComparison.part, Matrix.submatrix_apply, id_eq, a,
      Finset.sum_neg_distrib]
  have hcontains (t : {t : AllowedTriangle f // Small f t}) (ha : a t ≠ 0) :
      ContainsEdge t.val.val e.val ∧ ContainsEdge t.val.val d.val := by
    have hprod : orientedBoundary f e t.val * orientedBoundary f d t.val ≠ 0 :=
      fun h => ha (by simp [a, h])
    exact ⟨(orientedBoundary_ne_zero_iff_contains f e t.val).mp (mul_ne_zero_iff.mp hprod).1,
      (orientedBoundary_ne_zero_iff_contains f d t.val).mp (mul_ne_zero_iff.mp hprod).2⟩
  by_cases hex : ∃ t, a t ≠ 0
  · obtain ⟨t,ht⟩ := hex
    obtain ⟨hte,htd⟩ := hcontains t ht
    have hzero (s) (hst : s ≠ t) : a s = 0 := by
      by_contra hs
      obtain ⟨hse,hsd⟩ := hcontains s hs
      have hv : s.val.val = t.val.val := triangle_eq_of_two_edges
        (fun h => hed (Subtype.ext h)) hse hsd hte htd
      exact hst (Subtype.ext (Subtype.ext hv))
    have hsum : ∑ s, a s = a t := by
      apply Finset.sum_eq_single t
      · intro s _ hst
        exact hzero s hst
      · simp
    have hinc := incident_of_contains_two t.val.val (fun h => hed (Subtype.ext h)) hte htd
    have hlabel := small_pair_sameOutgoing f t.val t.property e d hed hte htd
    have ha : a t ≤ 1 := by
      have he := orientedBoundary_sq_le_one f e t.val
      have hd := orientedBoundary_sq_le_one f d t.val
      have hs := sq_nonneg (orientedBoundary f e t.val + orientedBoundary f d t.val)
      dsimp only [a]
      nlinarith
    rw [heq, hsum, weight, ite_eq_left hinc, ite_eq_left hlabel]
    linarith
  · push Not at hex
    rw [heq, Finset.sum_eq_zero (fun t _ => hex t)]
    exact weight_nonneg f hlam e d

/-- Monotonicity of weighted Laplacian energy. -/
theorem laplacian_energy_mono {E : Type*} [Fintype E] [DecidableEq E]
    (w v : E → E → ℝ) (hw : ∀ i j, w i j = w j i) (hv : ∀ i j, v i j = v j i)
    (h : ∀ i j, w i j ≤ v i j) (x : E → ℝ) :
    x ⬝ᵥ (laplacian w).mulVec x ≤ x ⬝ᵥ (laplacian v).mulVec x := by
  rw [laplacian_energy w hw, laplacian_energy v hv]
  gcongr with i _ j _
  exact h i j

/-- The manuscript's support Gram comparison with its actual line graph. -/
theorem support_gram_energy_le_line (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : SupportEdge f → ℝ) :
    x ⬝ᵥ (signMatrix f * gram f * signMatrix f).mulVec x ≤
      x ⬝ᵥ (SupportLaplacian.matrix f lam).mulVec x +
        3*∑ e : SupportEdge f, (fullDegree f e : ℝ)*(x e)^2 := by
  have h₁ := support_gram_energy_le hodd f x
  have h₂ : x ⬝ᵥ (laplacian (twoFaceWeight f)).mulVec x ≤
      x ⬝ᵥ (SupportLaplacian.matrix f lam).mulVec x :=
    laplacian_energy_mono (twoFaceWeight f) (weight f lam)
      (SparseGramComparison.weights_symm (orientedBoundary f) (Small f))
      (weight_symm f lam) (twoFaceWeight_le_line f hlam) x
  linarith only [h₁, h₂]

end Hypertrees.SupportGramComparison
