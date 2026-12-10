import Hypertrees.SparseHighLowPartition
import Hypertrees.InducedBoundary
import Hypertrees.SupportSplitVertices

/-!
# Restriction and zero extension of sparse support placements

For an ordered vertex subset, zero extension is an actual equivalence between
cochains on that subset and ambient cochains supported there.  It preserves
the support cardinality.  Sparse cochains are automatically row minimal once
there are at least twice as many other vertices as support edges.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SupportPlacement

open Cochain SupportGram SupportSplit SparseHighLow

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Extend by zero across all edges incident to the complement. -/
def extendFrom (O : Finset (Fin n)) (g : Cochain O.card G) : Cochain n G :=
  recombine O g (fun _ _ => 0) 0

@[simp] theorem extendFrom_inside (O : Finset (Fin n)) (g : Cochain O.card G)
    (i j : Fin O.card) :
    extendFrom O g (orderedVertices O i) (orderedVertices O j) = g i j :=
  recombine_high O g _ _ i j

@[simp] theorem restrict_extendFrom (O : Finset (Fin n)) (g : Cochain O.card G) :
    restrictTo (extendFrom O g) O = g := by
  ext i j
  exact extendFrom_inside O g i j

theorem extendFrom_zero_outside (O : Finset (Fin n)) (g : Cochain O.card G)
    (i j : Fin n) (hi : i ∉ O) : extendFrom O g i j = 0 := by
  obtain ⟨i,rfl⟩ := (partitionVertices O).surjective i
  obtain ⟨j,rfl⟩ := (partitionVertices O).surjective j
  cases i with
  | inl i => exact False.elim (hi (orderedVertices_mem O i))
  | inr i =>
    cases j with
    | inl j =>
      rw [Cochain.apply_reverse]
      simp only [extendFrom,partitionVertices_inl,partitionVertices_inr,
        recombine_cross,neg_zero]
    | inr j =>
      simp only [extendFrom,partitionVertices_inr,recombine_low,Cochain.zero_apply]

theorem active_extendFrom_subset (O : Finset (Fin n)) (g : Cochain O.card G) :
    active (extendFrom O g) ⊆ O := by
  intro i hi
  by_contra hio
  obtain ⟨j,hj⟩ := (mem_active _ _).mp hi
  exact hj (extendFrom_zero_outside O g i j hio)

theorem cochain_zero_outside (f : Cochain n G) (O : Finset (Fin n))
    (hf : active f ⊆ O) (i j : Fin n) (hi : i ∉ O) : f i j = 0 := by
  by_contra h
  exact hi (hf ((mem_active f i).mpr ⟨j,h⟩))

theorem extendFrom_restrict (f : Cochain n G) (O : Finset (Fin n))
    (hf : active f ⊆ O) : extendFrom O (restrictTo f O) = f := by
  ext i j
  obtain ⟨i,rfl⟩ := (partitionVertices O).surjective i
  obtain ⟨j,rfl⟩ := (partitionVertices O).surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact extendFrom_inside O _ i j
    | inr j =>
      simp only [partitionVertices_inl,partitionVertices_inr]
      rw [Cochain.apply_reverse f]
      have hj : orderedVertices (lowVertices O) j ∉ O := by
        simpa only [lowVertices,Finset.mem_compl] using orderedVertices_mem (lowVertices O) j
      rw [cochain_zero_outside f O hf _ _ hj]
      simp only [extendFrom,recombine_cross,neg_zero]
  | inr i =>
    simp only [partitionVertices_inr]
    have hi : orderedVertices (lowVertices O) i ∉ O := by
      simpa only [lowVertices,Finset.mem_compl] using orderedVertices_mem (lowVertices O) i
    rw [cochain_zero_outside f O hf _ _ hi,extendFrom_zero_outside _ _ _ _ hi]

/-- Every ambient support edge is induced if all active vertices lie in `O`. -/
theorem supportEmbedding_surjective (f : Cochain n G) (O : Finset (Fin n))
    (hf : active f ⊆ O) : Function.Surjective (supportEmbedding f O) := by
  intro e
  apply (mem_range_supportEmbedding f O e).mpr
  constructor
  · exact hf ((mem_active f _).mpr ⟨e.val.val.2,e.property⟩)
  · apply hf
    apply (mem_active f _).mpr
    refine ⟨e.val.val.1,?_⟩
    simpa only [Cochain.apply_reverse f e.val.val.1 e.val.val.2,neg_ne_zero] using e.property

def supportEquiv (f : Cochain n G) (O : Finset (Fin n)) (hf : active f ⊆ O) :
    SupportEdge (restrictTo f O) ≃ SupportEdge f :=
  Equiv.ofBijective (supportEmbedding f O)
    ⟨(supportEmbedding f O).injective,supportEmbedding_surjective f O hf⟩

theorem supportCard_restrict (f : Cochain n G) (O : Finset (Fin n))
    (hf : active f ⊆ O) : supportCard (restrictTo f O) = supportCard f := by
  rw [← card_supportEdge,← card_supportEdge]
  exact Fintype.card_congr (supportEquiv f O hf)

@[simp] theorem supportCard_extendFrom (O : Finset (Fin n)) (g : Cochain O.card G) :
    supportCard (extendFrom O g) = supportCard g := by
  have h := supportCard_restrict (extendFrom O g) O (active_extendFrom_subset O g)
  simpa only [restrict_extendFrom] using h.symm

/-- No choices of support graph type are needed: restriction and extension are inverse. -/
def supportedEquiv (O : Finset (Fin n)) :
    {f : Cochain n G // active f ⊆ O} ≃ Cochain O.card G where
  toFun f := restrictTo f.val O
  invFun g := ⟨extendFrom O g,active_extendFrom_subset O g⟩
  left_inv f := Subtype.ext (extendFrom_restrict f.val O f.property)
  right_inv g := restrict_extendFrom O g

omit [Fintype G] in
theorem rowMultiplicity_nonzero_le_degree (f : Cochain n G) (i : Fin n)
    (c : G) (hc : c ≠ 0) : rowMultiplicity f i c ≤ rowDegree f i := by
  apply Finset.card_le_card
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hj,hjc⟩
  exact Finset.mem_filter.mpr ⟨hj,by rw [hjc]; exact hc⟩

omit [Fintype G] in
/-- Padding by sufficiently many zero vertices makes every sparse placement row minimal. -/
theorem rowMinimal_of_two_support_le (f : Cochain n G)
    (hsize : 2*supportCard f ≤ n-1) : RowMinimal f := by
  intro i c
  by_cases hc : c=0
  · subst c
    rfl
  · have hcdeg := rowMultiplicity_nonzero_le_degree f i c hc
    have hdeg := SupportProjection.rowDegree_le_supportCard f i
    have hsum := rowMultiplicity_zero_add_rowDegree f i
    omega

end Hypertrees.SupportPlacement
