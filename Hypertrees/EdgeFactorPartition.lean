import Hypertrees.SparseLowProduct
import Hypertrees.SparseHighRowDegree
import Hypertrees.SupportRestrictionDeterminant

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.SparseHighLow

open SupportProjection
variable {n : ℕ}

theorem prod_subtype_indicator {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] [Fintype {x // P x}] (w : X → ℝ) :
    (∏ x : {x // P x}, w x.val) = ∏ x, if P x then w x else 1 := by
  rw [← Finset.prod_filter]
  exact (Finset.prod_subtype _ (by simp) w).symm

theorem edge_sum_partition (H : Finset (Fin n)) (F : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, F j i = F i j) (hz : ∀ i, F i i = 0) :
    (∑ e : Edge n, F e.val.1 e.val.2) =
      (∑ e : Edge H.card, F (orderedVertices H e.val.1) (orderedVertices H e.val.2)) +
      (∑ i : Fin H.card, ∑ u : Fin (lowVertices H).card,
        F (orderedVertices H i) (orderedVertices (lowVertices H) u)) +
      ∑ e : Edge (lowVertices H).card, F (orderedVertices (lowVertices H) e.val.1)
        (orderedVertices (lowVertices H) e.val.2) := by
  have h := sum_symmetric_pairs F hsym hz
  have hu (O : Finset (Fin n)) := sum_symmetric_pairs
    (fun i j => F (orderedVertices O i) (orderedVertices O j)) (fun i j => hsym _ _) (fun i => hz _)
  rw [sum_partitionVertices H] at h
  simp_rw [sum_partitionVertices H (F _), Finset.sum_add_distrib] at h
  rw [hu H, hu (lowVertices H)] at h
  have he : (∑ u : Fin (lowVertices H).card, ∑ i : Fin H.card,
      F (orderedVertices (lowVertices H) u) (orderedVertices H i)) =
      ∑ i : Fin H.card, ∑ u : Fin (lowVertices H).card, F (orderedVertices H i) (orderedVertices (lowVertices H) u) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => hsym _ _))
  rw [he] at h
  linarith only [h]

theorem edge_prod_partition (H : Finset (Fin n)) (w : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, w j i = w i j) (hp : ∀ i j, 0 < w i j) :
    (∏ e : Edge n, w e.val.1 e.val.2) =
      (∏ e : Edge H.card, w (orderedVertices H e.val.1) (orderedVertices H e.val.2)) *
      (∏ i : Fin H.card, ∏ u : Fin (lowVertices H).card,
        w (orderedVertices H i) (orderedVertices (lowVertices H) u)) *
      ∏ e : Edge (lowVertices H).card, w (orderedVertices (lowVertices H) e.val.1)
        (orderedVertices (lowVertices H) e.val.2) := by
  let F := fun i j => if i = j then (0 : ℝ) else Real.log (w i j)
  have hs : ∀ i j, F j i = F i j := by intro i j; simp only [F,@eq_comm _ j i,hsym i j]
  have h := congrArg Real.exp (edge_sum_partition H F hs (by simp [F]))
  have hsame (O : Finset (Fin n)) (e : Edge O.card) :
      orderedVertices O e.val.1 ≠ orderedVertices O e.val.2 :=
    (orderedVertices O).injective.ne e.property.ne
  simpa only [Real.exp_add,Real.exp_sum,F,if_neg (Subtype.property (_ : Edge n)).ne,
    if_neg (hsame _ _),if_neg (Ne.symm (low_high_ne _ _ _)),Real.exp_log (hp _ _)] using h

end Hypertrees.SparseHighLow
