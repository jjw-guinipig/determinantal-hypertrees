import Hypertrees.SparseGramComparison
import Hypertrees.CochainCoefficientLowDegree

/-!
# The support Gram matrix split by two-edge and three-edge faces

The signs are chosen from the actual nonzero coefficient labels. The
resulting matrix is a diagonal sign conjugate of `Q_f` and has exactly the
same determinant. Its allowed faces with at most two support edges form a
nonnegative weighted Laplacian; the other faces give the diagonal error
with constant three.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SupportGramComparison

open SupportGram CochainCoefficients SparseMatrixTree

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem labelSign_sq (g : G) (hg : g ≠ 0) : (labelSign g)^2 = 1 := by
  unfold labelSign
  simp only [hg, ite_false]
  split_ifs <;> norm_num

def orientation (f : Cochain n G) (e : SupportEdge f) : ℝ :=
  labelSign (f e.val.val.1 e.val.val.2)

@[simp] theorem orientation_sq (f : Cochain n G) (e : SupportEdge f) :
    (orientation f e)^2 = 1 := labelSign_sq _ e.property

theorem orientation_ne_zero (f : Cochain n G) (e : SupportEdge f) :
    orientation f e ≠ 0 := labelSign_ne_zero e.property

/-- Reorient the support rows by the label sign. -/
def orientedBoundary (f : Cochain n G) :
    Matrix (SupportEdge f) (AllowedTriangle f) ℝ :=
  fun e t => orientation f e * boundary f e t

def signMatrix (f : Cochain n G) : Matrix (SupportEdge f) (SupportEdge f) ℝ :=
  Matrix.diagonal (orientation f)

theorem orientedBoundary_eq (f : Cochain n G) :
    orientedBoundary f = signMatrix f * boundary f := by
  ext e t
  simp [signMatrix, Matrix.diagonal_mul, orientedBoundary]

theorem orientedGram_eq (f : Cochain n G) :
    orientedBoundary f*(orientedBoundary f).transpose =
      signMatrix f * gram f * signMatrix f := by
  rw [orientedBoundary_eq, Matrix.transpose_mul]
  simp only [signMatrix, Matrix.diagonal_transpose, gram, Matrix.mul_assoc]

/-- The sign conjugation changes neither the actual support determinant nor its zeros. -/
theorem orientedGram_det (f : Cochain n G) :
    (orientedBoundary f*(orientedBoundary f).transpose).det = (gram f).det := by
  rw [orientedGram_eq, Matrix.det_mul, Matrix.det_mul]
  have hs : (signMatrix f).det * (signMatrix f).det = 1 := by
    simp only [signMatrix, Matrix.det_diagonal]
    rw [← Finset.prod_mul_distrib]
    simp only [← pow_two, orientation_sq, Finset.prod_const_one]
  calc
    _ = (gram f).det * ((signMatrix f).det*(signMatrix f).det) := by ring
    _ = _ := by rw [hs, mul_one]

/-- At least one edge of the allowed triangle has zero coefficient. -/
def Small (f : Cochain n G) (t : AllowedTriangle f) : Prop :=
  f t.val.val.1 t.val.val.2.1 = 0 ∨
  f t.val.val.2.1 t.val.val.2.2 = 0 ∨
  f t.val.val.1 t.val.val.2.2 = 0

theorem small_column_sum_zero (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (t : AllowedTriangle f) (ht : Small f t) :
    (∑ e : SupportEdge f, orientedBoundary f e t) = 0 := by
  let h : Cochain n ℝ := mapOdd f labelSign labelSign_zero (labelSign_neg hodd)
  have hb := transpose_mulVec_of_cochain f h
    (fun i j hf => by change labelSign (f i j) = 0; rw [hf, labelSign_zero]) t
  have hc : Cochain.curl h t.val.val.1 t.val.val.2.1 t.val.val.2.2 = 0 :=
    mapOdd_curl_eq_zero f labelSign labelSign_zero (labelSign_neg hodd)
      _ _ _ t.property ht
  rw [hc] at hb
  convert hb using 1
  change (∑ e : SupportEdge f, orientation f e * boundary f e t) =
    ∑ e : SupportEdge f, boundary f e t * h e.val.val.1 e.val.val.2
  apply Finset.sum_congr rfl
  intro e _
  change orientation f e*boundary f e t = boundary f e t*orientation f e
  ring

theorem column_sq_sum_le_three (f : Cochain n G) (t : AllowedTriangle f) :
    (∑ e : SupportEdge f, (orientedBoundary f e t)^2) ≤ 3 := by
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun e : Edge n => f e.val.1 e.val.2 ≠ 0)
    (fun e => (BoundaryMatrices.triangleBoundary n e t.val)^2)
  have hn : 0 ≤ ∑ e : {e : Edge n // ¬ f e.val.1 e.val.2 ≠ 0},
      (BoundaryMatrices.triangleBoundary n e.val t.val)^2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  have ht := triangleBoundary_column_sq_sum t.val
  have heq : (∑ e : SupportEdge f, (orientedBoundary f e t)^2) =
      ∑ e : SupportEdge f, (BoundaryMatrices.triangleBoundary n e.val t.val)^2 := by
    simp only [orientedBoundary, mul_pow, orientation_sq, one_mul, boundary]
  rw [heq]
  linarith

def triangleEdges (t : Triangle n) : Finset (Edge n) :=
  {firstEdge t, lastEdge t, outerEdge t}

theorem triangleEdges_card (t : Triangle n) : (triangleEdges t).card = 3 := by
  simp [triangleEdges, firstEdge_ne_lastEdge, firstEdge_ne_outerEdge, lastEdge_ne_outerEdge]

theorem mem_triangleEdges_of_boundary_ne_zero (e : Edge n) (t : Triangle n)
    (h : BoundaryMatrices.triangleBoundary n e t ≠ 0) : e ∈ triangleEdges t := by
  have hc : ContainsEdge t e := by
    by_contra hn
    have hz := boundaryCoefficient_eq_zero_of_not_contains hn
    exact h (by rw [triangleBoundary_entry, hz, Int.cast_zero])
  simpa only [triangleEdges, ContainsEdge, Finset.mem_insert, Finset.mem_singleton] using hc

/-- The actual small allowed columns have at most two support coordinates. -/
theorem small_column_card_le_two (f : Cochain n G) (t : AllowedTriangle f)
    (ht : Small f t) :
    (Finset.univ.filter fun e : SupportEdge f => orientedBoundary f e t ≠ 0).card ≤ 2 := by
  obtain ⟨z,hz,hzero⟩ : ∃ z : Edge n, z ∈ triangleEdges t.val ∧ f z.val.1 z.val.2 = 0 := by
    rcases ht with ht | ht | ht
    · exact ⟨firstEdge t.val, by simp [triangleEdges], ht⟩
    · exact ⟨lastEdge t.val, by simp [triangleEdges], ht⟩
    · exact ⟨outerEdge t.val, by simp [triangleEdges], ht⟩
  let S : Finset (SupportEdge f) := Finset.univ.filter fun e => orientedBoundary f e t ≠ 0
  have hsub : S.image Subtype.val ⊆ (triangleEdges t.val).erase z := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_erase.mpr
    refine ⟨?_, ?_⟩
    · intro he
      apply d.property
      simpa [he] using hzero
    · apply mem_triangleEdges_of_boundary_ne_zero
      have hn : orientedBoundary f d t ≠ 0 := (Finset.mem_filter.mp hd).2
      exact fun hz => hn (by simp [orientedBoundary, boundary, hz])
  have hcard : S.card = (S.image Subtype.val).card :=
    (Finset.card_image_of_injective S Subtype.val_injective).symm
  calc
    _ = (S.image Subtype.val).card := hcard
    _ ≤ ((triangleEdges t.val).erase z).card := Finset.card_le_card hsub
    _ = 2 := by
      have h := Finset.card_erase_add_one hz
      rw [triangleEdges_card] at h
      omega

theorem small_offDiagonal_nonpos (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (t : AllowedTriangle f) (ht : Small f t) (e d : SupportEdge f) (hed : e ≠ d) :
    orientedBoundary f e t*orientedBoundary f d t ≤ 0 :=
  SparseGramComparison.product_nonpos_of_sum_zero_card_le_two
    (fun e => orientedBoundary f e t) (small_column_sum_zero hodd f t ht)
    (small_column_card_le_two f t ht) hed

/-- The exact weights supplied by allowed two-edge faces. -/
def twoFaceWeight (f : Cochain n G) : SupportEdge f → SupportEdge f → ℝ :=
  SparseGramComparison.weights (orientedBoundary f) (Small f)

theorem twoFaceWeight_nonneg (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (e d : SupportEdge f) : 0 ≤ twoFaceWeight f e d :=
  SparseGramComparison.weights_nonneg (orientedBoundary f) (Small f)
    (small_offDiagonal_nonpos hodd f) e d

/-- Number of allowed full-support triangles through a support edge. -/
def fullDegree (f : Cochain n G) (e : SupportEdge f) : ℕ :=
  SparseGramComparison.degree (orientedBoundary f) (Small f) e

/-- The actual reoriented support Gram matrix is bounded by the Laplacian
of its two-edge faces plus three times the full-face incidence diagonal. -/
theorem support_gram_energy_le (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (x : SupportEdge f → ℝ) :
    x ⬝ᵥ (signMatrix f * gram f * signMatrix f).mulVec x ≤
      x ⬝ᵥ (laplacian (twoFaceWeight f)).mulVec x +
        3*∑ e : SupportEdge f, (fullDegree f e : ℝ)*(x e)^2 := by
  rw [← orientedGram_eq]
  exact SparseGramComparison.gram_energy_le_laplacian_diagonal (orientedBoundary f)
    (Small f) (small_column_sum_zero hodd f)
    (fun t _ => column_sq_sum_le_three f t) x

end Hypertrees.SupportGramComparison
