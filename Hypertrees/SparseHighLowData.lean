import Hypertrees.SupportIncidence
import Hypertrees.SupportSplitCounting
import Hypertrees.SparseForestCharge
import Mathlib.Data.Finset.Sort

/-!
# The actual high/low partition of a sparse cochain

All low vertices are enumerated in the ambient increasing order. Restricting
the cochain therefore preserves the conventions for edge and triangle
orientations. The diagonal correction records the actual high-row label
differences.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseHighLow

open Cochain SupportGram SparseForestCharge

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def lowVertices (H : Finset (Fin n)) : Finset (Fin n) := Hᶜ

def orderedVertices (O : Finset (Fin n)) : Fin O.card ↪o Fin n :=
  O.orderEmbOfFin rfl

@[simp] theorem orderedVertices_mem (O : Finset (Fin n)) (i : Fin O.card) :
    orderedVertices O i ∈ O := O.orderEmbOfFin_mem rfl i

def restrictTo (f : Cochain n G) (O : Finset (Fin n)) : Cochain O.card G where
  val i j := f (orderedVertices O i) (orderedVertices O j)
  diagonal i := f.diagonal _
  skew i j := f.skew _ _

@[simp] theorem restrictTo_apply (f : Cochain n G) (O : Finset (Fin n))
    (i j : Fin O.card) :
    restrictTo f O i j = f (orderedVertices O i) (orderedVertices O j) := rfl

def boundaryDiagonal (f : Cochain n G) (H : Finset (Fin n))
    (e : Edge (lowVertices H).card) (c : G) : ℝ :=
  (H.filter (fun i =>
    f i (orderedVertices (lowVertices H) e.val.2) -
      f i (orderedVertices (lowVertices H) e.val.1) = c)).card

theorem boundaryDiagonal_nonneg (f : Cochain n G) (H : Finset (Fin n))
    (e : Edge (lowVertices H).card) (c : G) : 0 ≤ boundaryDiagonal f H e c := by
  unfold boundaryDiagonal
  positivity

def highVertices (f : Cochain n G) (τ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => τ*n < (rowDegree f i : ℝ))

@[simp] theorem mem_highVertices (f : Cochain n G) (τ : ℝ) (i : Fin n) :
    i ∈ highVertices f τ ↔ τ*n < (rowDegree f i : ℝ) := by
  simp [highVertices]

theorem card_high_add_low (H : Finset (Fin n)) :
    H.card + (lowVertices H).card = n := by
  simpa only [lowVertices,Finset.card_univ,Fintype.card_fin] using H.card_add_card_compl

theorem sum_rowDegree (f : Cochain n G) :
    (∑ i : Fin n, rowDegree f i) = 2*supportCard f := by
  calc
    _ = ∑ i : Fin n, ∑ e : SupportEdge f,
        if e.val.val.1 = i ∨ e.val.val.2 = i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← SupportLaplacian.atVertex_card]
      simp only [SupportLaplacian.atVertex,Finset.card_filter]
    _ = ∑ e : SupportEdge f, ∑ i : Fin n,
        if e.val.val.1 = i ∨ e.val.val.2 = i then 1 else 0 := Finset.sum_comm
    _ = ∑ _e : SupportEdge f, 2 := by
      apply Finset.sum_congr rfl
      intro e _
      have hne : e.val.val.1 ≠ e.val.val.2 := ne_of_lt e.val.property
      have hsplit (i : Fin n) :
          (if e.val.val.1 = i ∨ e.val.val.2 = i then (1 : ℕ) else 0) =
            (if i = e.val.val.1 then 1 else 0) + (if i = e.val.val.2 then 1 else 0) := by
        by_cases hi : i = e.val.val.1 <;> by_cases hj : i = e.val.val.2 <;>
          simp_all only [eq_comm,or_true,or_false,ite_true,ite_false,zero_add,add_zero]
      simp_rw [hsplit,Finset.sum_add_distrib]
      simp
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,SupportSplit.card_supportEdge,
      smul_eq_mul,mul_comm]

theorem high_card_mul_le (f : Cochain n G) (τ : ℝ) :
    (highVertices f τ).card * (τ*n) ≤ 2*(supportCard f : ℝ) := by
  calc
    _ = ∑ _i ∈ highVertices f τ, τ*n := by simp
    _ ≤ ∑ i ∈ highVertices f τ, (rowDegree f i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (mem_highVertices f τ i |>.mp hi).le
    _ ≤ ∑ i : Fin n, (rowDegree f i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Nat.cast_nonneg _)
    _ = _ := by exact_mod_cast sum_rowDegree f

theorem high_card_le (f : Cochain n G) {τ : ℝ} (hτ : 0 < τ) (hn : 0 < n) :
    ((highVertices f τ).card : ℝ) ≤ 2*supportCard f/(τ*n) := by
  apply (le_div_iff₀ (mul_pos hτ (Nat.cast_pos.mpr hn))).mpr
  exact high_card_mul_le f τ

theorem low_card_ge_five_sixths (f : Cochain n G) {τ : ℝ}
    (hτ : 0 < τ) (hn : 0 < n) (hs : (supportCard f : ℝ) ≤ τ*n^2/12) :
    5*(n : ℝ)/6 ≤ (lowVertices (highVertices f τ)).card := by
  have hc : ((highVertices f τ).card : ℝ) + (lowVertices (highVertices f τ)).card = n :=
    by exact_mod_cast card_high_add_low (highVertices f τ)
  have hd := high_card_mul_le f τ
  have hnτ : 0 < τ*(n : ℝ) := mul_pos hτ (Nat.cast_pos.mpr hn)
  have hh : ((highVertices f τ).card : ℝ) ≤ (n : ℝ)/6 := by
    nlinarith only [hs,hd,hnτ]
  linarith only [hc,hh]

theorem restrict_rowDegree_le (f : Cochain n G) (O : Finset (Fin n)) (i : Fin O.card) :
    rowDegree (restrictTo f O) i ≤ rowDegree f (orderedVertices O i) := by
  unfold rowDegree
  apply Finset.card_le_card_of_injOn (orderedVertices O)
  · intro j hj
    change j ∈ rowSupport (restrictTo f O) i at hj
    change orderedVertices O j ∈ rowSupport f (orderedVertices O i)
    rw [mem_rowSupport] at hj ⊢
    exact ⟨fun heq => hj.1 ((orderedVertices O).injective heq),hj.2⟩
  · exact fun _ _ _ _ h => (orderedVertices O).injective h

theorem low_rowDegree_le (f : Cochain n G) {τ : ℝ}
    (i : Fin (lowVertices (highVertices f τ)).card) :
    (rowDegree (restrictTo f (lowVertices (highVertices f τ))) i : ℝ) ≤ τ*n := by
  apply le_trans (Nat.cast_le.mpr (restrict_rowDegree_le f _ i))
  have hi := orderedVertices_mem (lowVertices (highVertices f τ)) i
  simpa only [lowVertices,Finset.mem_compl,mem_highVertices,not_lt] using hi

theorem low_maxDegree_le (f : Cochain n G) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((supportGraph (restrictTo f (lowVertices (highVertices f τ)))).maxDegree : ℝ) ≤ τ*n := by
  cases isEmpty_or_nonempty (Fin (lowVertices (highVertices f τ)).card)
  · simp only [SimpleGraph.maxDegree_of_subsingleton,Nat.cast_zero]
    positivity
  · obtain ⟨i,hi⟩ := (supportGraph (restrictTo f (lowVertices (highVertices f τ)))).exists_maximal_degree_vertex
    rw [hi,supportGraph_degree]
    exact low_rowDegree_le f i

end Hypertrees.SparseHighLow
