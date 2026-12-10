import Hypertrees.SparseMatrixTree
import Mathlib.Order.Extension.Well
import Mathlib.Data.Finset.Sort

/-!
# Parent-first permutations of the vertices of a rooted forest

The enumeration is chosen from the forest alone. It therefore does not
depend on the locations or group labels subsequently assigned to its edges.
-/

open scoped Classical

noncomputable section

namespace Hypertrees.SparseMatrixTree

variable {V R : Type*} [Fintype V]

/-- Every rooted parent forest admits a permutation in which each nonroot
parent appears strictly before its child. -/
theorem exists_parentFirstOrder (p : Parent V R) (hp : IsForest p) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i j, p (e i) = Sum.inl (e j) → j < i := by
  letI : WellFounded (parentRelation p) := hp
  letI : LinearOrder V := WellFounded.wellOrderExtension (parentRelation p)
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  refine ⟨e.toEquiv, ?_⟩
  intro i j hij
  apply e.lt_iff_lt.mp
  have hr : parentRelation p (e j) (e i) := hij
  exact Prod.Lex.left _ _ (WellFounded.rank_lt_of_rel hr)

/-- A fixed parent-first enumeration, determined before any placement is chosen. -/
def parentFirstOrder (p : Parent V R) (hp : IsForest p) : Fin (Fintype.card V) ≃ V :=
  (exists_parentFirstOrder p hp).choose

theorem parentFirstOrder_lt (p : Parent V R) (hp : IsForest p)
    (i j : Fin (Fintype.card V))
    (h : p (parentFirstOrder p hp i) = Sum.inl (parentFirstOrder p hp j)) : j < i :=
  (exists_parentFirstOrder p hp).choose_spec i j h

/-- The index of an ordinary parent is already in the available prefix. -/
theorem parentFirstOrder_parent_index (p : Parent V R) (hp : IsForest p)
    (i : Fin (Fintype.card V)) (v : V)
    (h : p (parentFirstOrder p hp i) = Sum.inl v) :
    (parentFirstOrder p hp).symm v < i := by
  apply parentFirstOrder_lt p hp i ((parentFirstOrder p hp).symm v)
  simpa only [Equiv.apply_symm_apply] using h

/-- Reindexing all edge labels by the parent-first order is a bijection. -/
def placementReindex (p : Parent V R) (hp : IsForest p) (X : Type*) :
    (V → X) ≃ (Fin (Fintype.card V) → X) :=
  Equiv.arrowCongr (parentFirstOrder p hp).symm (Equiv.refl X)

@[simp] theorem placementReindex_apply (p : Parent V R) (hp : IsForest p)
    {X : Type*} (x : V → X) (i : Fin (Fintype.card V)) :
    placementReindex p hp X x i = x (parentFirstOrder p hp i) := rfl

/-- The finite labeled version is an actual permutation, not an additional
ordering of the eventual geometric placements. -/
theorem exists_parentFirstPerm {k : ℕ} (p : Parent (Fin k) R) (hp : IsForest p) :
    ∃ e : Equiv.Perm (Fin k), ∀ i j, p (e i) = Sum.inl (e j) → j < i := by
  obtain ⟨e,he⟩ := exists_parentFirstOrder p hp
  let c : Fin k ≃o Fin (Fintype.card (Fin k)) :=
    Fin.castOrderIso (Fintype.card_fin k).symm
  refine ⟨c.toEquiv.trans e, ?_⟩
  intro i j hij
  exact c.lt_iff_lt.mp (he (c i) (c j) hij)

def parentFirstPerm {k : ℕ} (p : Parent (Fin k) R) (hp : IsForest p) :
    Equiv.Perm (Fin k) := (exists_parentFirstPerm p hp).choose

theorem parentFirstPerm_lt {k : ℕ} (p : Parent (Fin k) R) (hp : IsForest p)
    (i j : Fin k) (h : p (parentFirstPerm p hp i) = Sum.inl (parentFirstPerm p hp j)) :
    j < i := (exists_parentFirstPerm p hp).choose_spec i j h

/-- Relabel ordinary vertices and keep the distinguished roots fixed. -/
def reindexParent {W : Type*} (p : Parent V R) (e : W ≃ V) : Parent W R :=
  fun i => Sum.map e.symm id (p (e i))

theorem reindexParent_inl_iff {W : Type*} (p : Parent V R) (e : W ≃ V) (i j : W) :
    reindexParent p e i = Sum.inl j ↔ p (e i) = Sum.inl (e j) := by
  unfold reindexParent
  cases h : p (e i) with
  | inl v => simp [← e.symm.injective.eq_iff]
  | inr r => simp

theorem reindexParent_parentFirst {k : ℕ} (p : Parent (Fin k) R) (hp : IsForest p)
    (i j : Fin k)
    (h : reindexParent p (parentFirstPerm p hp) i = Sum.inl j) : j < i := by
  exact parentFirstPerm_lt p hp i j ((reindexParent_inl_iff _ _ i j).mp h)

end Hypertrees.SparseMatrixTree
