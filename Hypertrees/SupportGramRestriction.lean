import Hypertrees.InducedBoundary
import Hypertrees.MatrixHadamardFischer

/-!
# The low-vertex principal block of the actual support Gram matrix

Restricting the cochain to low vertices preserves all off-diagonal Gram
entries. The omitted vertices contribute exactly the diagonal of high-row
label-difference counts.
-/

open scoped BigOperators Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseHighLow

open SupportGram

variable {n : ℕ} {G : Type*} [AddCommGroup G]

theorem gram_apply_all (f : Cochain n G) (e d : SupportEdge f) :
    gram f e d = ∑ t : Triangle n,
      if Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0 then
        BoundaryMatrices.triangleBoundary n e.val t * BoundaryMatrices.triangleBoundary n d.val t
      else 0 := by
  change (∑ t : AllowedTriangle f,
    BoundaryMatrices.triangleBoundary n e.val t.val *
      BoundaryMatrices.triangleBoundary n d.val t.val) = _
  have h := Finset.sum_subtype (F := inferInstance)
    (p := fun t : Triangle n => Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0)
    (Finset.univ.filter fun t : Triangle n => Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0)
    (by simp) (fun t => BoundaryMatrices.triangleBoundary n e.val t *
      BoundaryMatrices.triangleBoundary n d.val t)
  calc
    _ = ∑ t ∈ Finset.univ.filter
        (fun t : Triangle n => Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0),
        BoundaryMatrices.triangleBoundary n e.val t *
          BoundaryMatrices.triangleBoundary n d.val t := h.symm
    _ = _ := by rw [Finset.sum_filter]

theorem gram_offdiag_restrict (f : Cochain n G) (O : Finset (Fin n))
    (e d : SupportEdge (restrictTo f O)) (hed : e ≠ d) :
    gram f (supportEmbedding f O e) (supportEmbedding f O d) = gram (restrictTo f O) e d := by
  rw [gram_apply_all, gram_apply_all]
  rw [sum_triangles_induced O _ (by
    intro t ht
    split_ifs
    · exact boundary_product_zero_outside O e.val d.val
        (fun h => hed (Subtype.ext h)) t ht
    · rfl)]
  apply Finset.sum_congr rfl
  intro t _
  change (if Cochain.curl f (triangleEmbedding O t).val.1 (triangleEmbedding O t).val.2.1
      (triangleEmbedding O t).val.2.2 = 0 then
    BoundaryMatrices.triangleBoundary n (edgeEmbedding O e.val) (triangleEmbedding O t) *
      BoundaryMatrices.triangleBoundary n (edgeEmbedding O d.val) (triangleEmbedding O t)
    else 0) = _
  simp only [curl_triangleEmbedding, boundary_embedding]

/-- Diagonal Gram entries counted by the third vertex. -/
theorem gram_diag_third_vertex (f : Cochain n G) (e : SupportEdge f) :
    gram f e e = ∑ k : Fin n,
      if k ≠ e.val.val.1 ∧ k ≠ e.val.val.2 then
        (if Cochain.curl f e.val.val.1 e.val.val.2 k = 0 then 1 else 0) else 0 := by
  rw [gram_apply_all]
  let F : Fin n → Fin n → Fin n → ℝ :=
    fun i j k => if Cochain.curl f i j k = 0 then 1 else 0
  have hcycle : ∀ i j k, F k i j = F i j k := by
    intro i j k
    simp only [F, Cochain.curl_cycle]
  have hswap : ∀ i j k, F i k j = F i j k := by
    intro i j k
    dsimp only [F]
    rw [Cochain.curl_swap_last, neg_eq_zero]
  rw [← BoundaryMatrices.sum_incident_triangles_even F hcycle hswap e.val]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [F]
  split_ifs <;> simp [pow_two]

theorem curl_eq_zero_iff_high_difference (f : Cochain n G) (u v i : Fin n) :
    Cochain.curl f u v i = 0 ↔ f i v - f i u = f u v := by
  have he : Cochain.curl f u v i = f u v - (f i v - f i u) := by
    rw [Cochain.curl, Cochain.apply_reverse f i v, Cochain.apply_reverse f i u]
    abel
  rw [he, sub_eq_zero, eq_comm]

theorem gram_diag_low_block (f : Cochain n G) (H : Finset (Fin n))
    (e : SupportEdge (restrictTo f (lowVertices H))) :
    gram f (supportEmbedding f (lowVertices H) e) (supportEmbedding f (lowVertices H) e) =
      gram (restrictTo f (lowVertices H)) e e +
        boundaryDiagonal f H e.val ((restrictTo f (lowVertices H)) e.val.val.1 e.val.val.2) := by
  let O := lowVertices H
  let F : Fin n → ℝ := fun k =>
    if k ≠ orderedVertices O e.val.val.1 ∧ k ≠ orderedVertices O e.val.val.2 then
      (if Cochain.curl f (orderedVertices O e.val.val.1)
        (orderedVertices O e.val.val.2) k = 0 then 1 else 0) else 0
  have hlow : (∑ k ∈ O, F k) = gram (restrictTo f O) e e := by
    rw [← sum_orderedVertices, gram_diag_third_vertex]
    apply Finset.sum_congr rfl
    intro k _
    simp only [F, (orderedVertices O).injective.ne_iff, Cochain.curl, restrictTo_apply]
  have hhigh : (∑ k ∈ H, F k) =
      boundaryDiagonal f H e.val ((restrictTo f O) e.val.val.1 e.val.val.2) := by
    unfold boundaryDiagonal
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hne (v : Fin O.card) : k ≠ orderedVertices O v := by
      intro he
      have hl := orderedVertices_mem O v
      change orderedVertices O v ∈ Hᶜ at hl
      rw [← he, Finset.mem_compl] at hl
      exact hl hk
    have hboth : k ≠ orderedVertices O e.val.val.1 ∧ k ≠ orderedVertices O e.val.val.2 :=
      ⟨hne _, hne _⟩
    simp only [F, ite_eq_left hboth, curl_eq_zero_iff_high_difference,
      restrictTo_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rfl
  rw [gram_diag_third_vertex]
  change (∑ k, F k) = _
  rw [← Finset.sum_compl_add_sum H F]
  exact congrArg₂ (fun x y : ℝ => x+y) hlow hhigh

/-- The actual low support block equals `Q_g + diag(a_e(g_e))`. -/
theorem gram_low_block (f : Cochain n G) (H : Finset (Fin n)) :
    (gram f).submatrix (supportEmbedding f (lowVertices H)) (supportEmbedding f (lowVertices H)) =
      gram (restrictTo f (lowVertices H)) + Matrix.diagonal
        (fun e : SupportEdge (restrictTo f (lowVertices H)) =>
          boundaryDiagonal f H e.val ((restrictTo f (lowVertices H)) e.val.val.1 e.val.val.2)) := by
  ext e d
  by_cases hed : e = d
  · subst d
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply_eq]
    exact gram_diag_low_block f H e
  · simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hed,
      add_zero]
    exact gram_offdiag_restrict f (lowVertices H) e d hed

end Hypertrees.SparseHighLow
