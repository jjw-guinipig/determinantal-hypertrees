import Hypertrees.SupportGramRestriction
import Hypertrees.SupportPlacementExtension

/-!
# Determinants under the low-vertex restriction and zero padding

The actual support Gram determinant satisfies the high/low principal-block
bound. Deleting vertices with zero outgoing rows preserves it exactly.
-/

open scoped BigOperators Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseHighLow

open SupportGram

variable {n : ℕ} {G : Type*} [AddCommGroup G]

theorem gram_det_le_low_block_product (f : Cochain n G) (H : Finset (Fin n)) :
    (gram f).det ≤
      (gram (restrictTo f (lowVertices H)) + Matrix.diagonal
        (fun e : SupportEdge (restrictTo f (lowVertices H)) =>
          boundaryDiagonal f H e.val ((restrictTo f (lowVertices H)) e.val.val.1 e.val.val.2))).det *
        ∏ e : {e : SupportEdge f // e.val.val.1 ∈ H ∨ e.val.val.2 ∈ H},
          gram f e.val e.val := by
  have h := MatrixHadamardFischer.det_le_embedding_mul_prod
    (gram f) (gram_posSemidef f) (supportEmbedding f (lowVertices H))
  rw [gram_low_block] at h
  have hp : (∏ e : {e : SupportEdge f //
      e ∉ Set.range (supportEmbedding f (lowVertices H))}, gram f e.val e.val) =
      ∏ e : {e : SupportEdge f // e.val.val.1 ∈ H ∨ e.val.val.2 ∈ H},
        gram f e.val e.val := by
    let e := Equiv.subtypeEquivRight (not_mem_range_low_support f H)
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [hp] at h
  exact h

theorem supportEmbedding_surjective_of_rows_zero (f : Cochain n G) (O : Finset (Fin n))
    (hzero : ∀ i, i ∉ O → ∀ j, f i j = 0) :
    Function.Surjective (supportEmbedding f O) := by
  intro e
  apply (mem_range_supportEmbedding f O e).mpr
  constructor
  · by_contra h
    exact e.property (hzero e.val.val.1 h e.val.val.2)
  · by_contra h
    have hz := hzero e.val.val.2 h e.val.val.1
    rw [Cochain.apply_reverse] at hz
    exact e.property (neg_eq_zero.mp hz)

theorem boundaryDiagonal_support_eq_zero (f : Cochain n G) (H : Finset (Fin n))
    (hzero : ∀ i ∈ H, ∀ j, f i j = 0)
    (e : SupportEdge (restrictTo f (lowVertices H))) :
    boundaryDiagonal f H e.val ((restrictTo f (lowVertices H)) e.val.val.1 e.val.val.2) = 0 := by
  unfold boundaryDiagonal
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [hzero i hi, sub_self, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have he : (restrictTo f (lowVertices H)) e.val.val.1 e.val.val.2 ≠ 0 := e.property
  simp only [Ne.symm he, ite_false]

theorem gram_low_block_of_rows_zero (f : Cochain n G) (H : Finset (Fin n))
    (hzero : ∀ i ∈ H, ∀ j, f i j = 0) :
    (gram f).submatrix (supportEmbedding f (lowVertices H)) (supportEmbedding f (lowVertices H)) =
      gram (restrictTo f (lowVertices H)) := by
  rw [gram_low_block]
  simp only [boundaryDiagonal_support_eq_zero f H hzero, Matrix.diagonal_zero, add_zero]

theorem gram_det_low_eq_of_rows_zero (f : Cochain n G) (H : Finset (Fin n))
    (hzero : ∀ i ∈ H, ∀ j, f i j = 0) :
    (gram f).det = (gram (restrictTo f (lowVertices H))).det := by
  have hz : ∀ i, i ∉ lowVertices H → ∀ j, f i j = 0 := by
    intro i hi j
    apply hzero i _ j
    simpa only [lowVertices, Finset.mem_compl, not_not] using hi
  let e : SupportEdge (restrictTo f (lowVertices H)) ≃ SupportEdge f :=
    Equiv.ofBijective (supportEmbedding f (lowVertices H))
      ⟨(supportEmbedding f (lowVertices H)).injective,
        supportEmbedding_surjective_of_rows_zero f (lowVertices H) hz⟩
  have hdet := Matrix.det_submatrix_equiv_self e (gram f)
  change ((gram f).submatrix (supportEmbedding f (lowVertices H))
    (supportEmbedding f (lowVertices H))).det = (gram f).det at hdet
  rw [gram_low_block_of_rows_zero f H hzero] at hdet
  exact hdet.symm

/-- Removing isolated vertices and relabeling in increasing order preserves the Gram determinant. -/
theorem gram_det_restrict_eq_of_rows_zero (f : Cochain n G) (O : Finset (Fin n))
    (hzero : ∀ i, i ∉ O → ∀ j, f i j = 0) :
    (gram f).det = (gram (restrictTo f O)).det := by
  have h := gram_det_low_eq_of_rows_zero f Oᶜ
    (fun i hi j => hzero i (Finset.mem_compl.mp hi) j)
  have he : lowVertices Oᶜ = O := by ext i; simp [lowVertices]
  exact h.trans (congrArg (fun O : Finset (Fin n) => (gram (restrictTo f O)).det) he)

end Hypertrees.SparseHighLow

namespace Hypertrees.SupportPlacement

open SupportGram SupportSplit SparseHighLow

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem gram_det_restrict (f : Cochain n G) (O : Finset (Fin n))
    (hf : active f ⊆ O) : (gram f).det = (gram (restrictTo f O)).det :=
  gram_det_restrict_eq_of_rows_zero f O
    (fun i hi j => cochain_zero_outside f O hf i j hi)

theorem gram_det_extendFrom (O : Finset (Fin n)) (g : Cochain O.card G) :
    (gram (extendFrom O g)).det = (gram g).det := by
  exact (gram_det_restrict (extendFrom O g) O (active_extendFrom_subset O g)).trans
    (congrArg (fun g : Cochain O.card G => (gram g).det) (restrict_extendFrom O g))

end Hypertrees.SupportPlacement
