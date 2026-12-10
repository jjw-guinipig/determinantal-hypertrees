import Hypertrees.SparseMarkingBijection

/-!
# Product formula for all marked cochains

Increasing edge labels are coordinates of the actual cochain space.
The sum over every marked base therefore factors into the independent
choice of zero or one nonzero label at each complete-graph edge.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem weighted_markingProduct_eq (a : Edge n → G → ℝ) (z : ℝ) (f : Cochain n G) :
    z^(Cochain.supportCard f) * markingProduct a f =
      ∏ e : Edge n, if f e.val.1 e.val.2 = 0 then 1 else z*a e (f e.val.1 e.val.2) := by
  rw [← SupportSplit.card_supportEdge]
  have hp : (∏ d : SupportEdge f, z*a d.val (f d.val.val.1 d.val.val.2)) =
      z^(Fintype.card (SupportEdge f)) * markingProduct a f := by
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,markingProduct]
  rw [← hp]
  rw [← Finset.prod_subtype (Finset.univ.filter (fun e : Edge n => f e.val.1 e.val.2 ≠ 0))
    (by intro e; simp) (fun e => z*a e (f e.val.1 e.val.2))]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  split_ifs <;> simp_all

/-- Exact edgewise product formula for all marked cochains. -/
theorem sum_weighted_markingProduct (a : Edge n → G → ℝ) (z : ℝ) :
    (∑ f : Cochain n G, z^(Cochain.supportCard f) * markingProduct a f) =
      ∏ e : Edge n, (1+z*∑ c ∈ Finset.univ.erase (0 : G), a e c) := by
  simp_rw [weighted_markingProduct_eq]
  have hcoord : (∑ f : Cochain n G, ∏ e : Edge n,
      if f e.val.1 e.val.2 = 0 then 1 else z*a e (f e.val.1 e.val.2)) =
      ∑ x : Edge n → G, ∏ e : Edge n, if x e = 0 then 1 else z*a e (x e) := by
    exact (Cochain.edgeEquiv n G).sum_comp
      (fun x => ∏ e : Edge n, if x e = 0 then 1 else z*a e (x e))
  rw [hcoord,← Fintype.prod_sum (fun (e : Edge n) (c : G) =>
    if c = 0 then (1 : ℝ) else z*a e c)]
  apply Finset.prod_congr rfl
  intro e _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : G))]
  simp only [ite_true]
  have hz : (∑ c ∈ Finset.univ.erase (0 : G), if c = 0 then 1 else z*a e c) =
      z*∑ c ∈ Finset.univ.erase (0 : G), a e c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    simp [(Finset.mem_erase.mp hc).1]
  rw [hz,add_comm]

/-- Marked weights with the exact exponential normalization from the
fixed-support-size forest estimate. -/
theorem sum_normalized_markingProduct (a : Edge n → G → ℝ) (d : ℝ) :
    (∑ f : Cochain n G, (Real.exp 1)^Cochain.supportCard f /
      d^Cochain.supportCard f * markingProduct a f) =
      ∏ e : Edge n, (1+(Real.exp 1/d)*∑ c ∈ Finset.univ.erase (0 : G), a e c) := by
  simp_rw [← div_pow]
  exact sum_weighted_markingProduct a (Real.exp 1/d)

end Hypertrees.SparsePlacementKernel
