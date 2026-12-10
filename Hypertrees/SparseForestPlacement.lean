import Hypertrees.SparsePlacementKernel

/-!
# Summing parent-first forest placements

The local factors below are evaluated on the graph formed by the actual
prefix of endpoint/label choices. Summing them gives the parent-assignment
forest bound, including the exact auxiliary-root ratio and the labeling
factorial. No product estimate for placements is assumed.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SparseMatrixTree SparseForestCounting

variable {n k r : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Evaluate a parent assignment on the available prefix. Ordinary parents
which have not been placed yet contribute zero. -/
def kernel (p : Parent (Fin k) (Fin r ⊕ Unit))
    (roots : Fin r → Choice n G) (S : SimpleGraph (Fin n)) (lam δ : ℝ)
    (j : ℕ) (x : Fin j → Choice n G) (a : Choice n G) : ℝ :=
  if hj : j < k then
    if (graph S x).maxDegree ≤ δ*(n : ℝ) then
      match p ⟨j,hj⟩ with
      | Sum.inl v => if hv : v.val < j then ordinaryCost (graph S x) lam (x ⟨v.val,hv⟩) a else 0
      | Sum.inr (Sum.inl v) => ordinaryCost (graph S x) lam (roots v) a
      | Sum.inr (Sum.inr _) => auxiliaryCost (graph S x) lam a
    else 0
  else 0

theorem kernel_nonneg (p : Parent (Fin k) (Fin r ⊕ Unit))
    (roots : Fin r → Choice n G) (S : SimpleGraph (Fin n)) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (j : ℕ) (x : Fin j → Choice n G) (a : Choice n G) :
    0 ≤ kernel p roots S lam δ j x a := by
  unfold kernel
  split_ifs with hj hd
  · cases hp : p ⟨j,hj⟩ with
    | inl v =>
      dsimp only
      split_ifs
      · exact ordinaryCost_nonneg _ hlam _ _
      · exact le_rfl
    | inr v =>
      cases v with
      | inl v => exact ordinaryCost_nonneg _ hlam _ _
      | inr v => exact auxiliaryCost_nonneg _ hlam _
  · exact le_rfl
  · exact le_rfl

/-- Exact local cost of a prescribed parent type. -/
def stepBound (p : Parent (Fin k) (Fin r ⊕ Unit)) (lam δ : ℝ) (j : ℕ) : ℝ :=
  if hj : j < k then
    commonCost n G lam δ * rootWeight (rootRatio n G lam) (p ⟨j,hj⟩)
  else 0

theorem stepBound_nonneg (p : Parent (Fin k) (Fin r ⊕ Unit)) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (j : ℕ) : 0 ≤ stepBound (n := n) (G := G) p lam δ j := by
  unfold stepBound
  split_ifs
  · exact mul_nonneg (commonCost_nonneg hlam hδ) (rootWeight_nonneg (rootRatio_nonneg hlam) _)
  · exact le_rfl

/-- The local bound is proved from the actual endpoint/label sums, including
the degree cutoff on the graph already constructed. -/
theorem sum_kernel_le (p : Parent (Fin k) (Fin r ⊕ Unit))
    (roots : Fin r → Choice n G) (S : SimpleGraph (Fin n)) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (j : ℕ) (x : Fin j → Choice n G) :
    (∑ a : Choice n G, kernel p roots S lam δ j x a) ≤
      stepBound (n := n) (G := G) p lam δ j := by
  by_cases hj : j < k
  · by_cases hd : ((graph S x).maxDegree : ℝ) ≤ δ*n
    · simp only [kernel, stepBound, hj, hd, dite_true, ite_true]
      cases hp : p ⟨j,hj⟩ with
      | inl v =>
        simp only [rootWeight, mul_one]
        by_cases hv : v.val < j
        · simpa only [hv, dite_true] using sum_ordinaryCost_le (graph S x) (x ⟨v.val,hv⟩) hlam hd
        · simp only [hv, dite_false, Finset.sum_const_zero]
          exact commonCost_nonneg hlam.le hδ
      | inr v =>
        cases v with
        | inl v =>
          simp only [rootWeight, mul_one]
          exact sum_ordinaryCost_le (graph S x) (roots v) hlam hd
        | inr v =>
          simp only [rootWeight]
          simpa only [mul_comm] using sum_auxiliaryCost_le (G := G) (graph S x) hlam hd
    · simp only [kernel, hj, hd, dite_true, ite_false, Finset.sum_const_zero]
      exact stepBound_nonneg p hlam.le hδ j
  · simp [kernel, stepBound, hj]

/-- Finite sum over all ordered endpoint and group-label placements. -/
def orderedPartition (p : Parent (Fin k) (Fin r ⊕ Unit))
    (roots : Fin r → Choice n G) (S : SimpleGraph (Fin n)) (lam δ : ℝ) : ℝ :=
  ∑ x : Fin k → Choice n G, SparseSequentialSum.weight (kernel p roots S lam δ) k x

theorem prod_stepBound (p : Parent (Fin k) (Fin r ⊕ Unit)) (lam δ : ℝ) :
    (∏ j ∈ Finset.range k, stepBound (n := n) (G := G) p lam δ j) =
      (commonCost n G lam δ)^k * ∏ i : Fin k, rootWeight (rootRatio n G lam) (p i) := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [stepBound, Fin.is_lt, dite_true, Fin.eta, Finset.prod_mul_distrib]
  simp

/-- The actual sequential placement sum for a fixed parent assignment. -/
theorem orderedPartition_le (p : Parent (Fin k) (Fin r ⊕ Unit))
    (roots : Fin r → Choice n G) (S : SimpleGraph (Fin n)) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 ≤ δ) :
    orderedPartition p roots S lam δ ≤
      (commonCost n G lam δ)^k * ∏ i : Fin k, rootWeight (rootRatio n G lam) (p i) := by
  have h := SparseSequentialSum.sum_weight_le_product (kernel p roots S lam δ)
    (kernel_nonneg p roots S hlam.le) (stepBound (n := n) (G := G) p lam δ)
    (stepBound_nonneg p hlam.le hδ) k (fun j _ x => sum_kernel_le p roots S hlam hδ j x)
  simpa only [orderedPartition, prod_stepBound] using h

theorem rootWeight_reindexParent (p : Parent (Fin k) (Fin r ⊕ Unit))
    (e : Equiv.Perm (Fin k)) (β : ℝ) (i : Fin k) :
    rootWeight β (reindexParent p e i) = rootWeight β (p (e i)) := by
  unfold reindexParent
  cases hp : p (e i) with
  | inl v => rfl
  | inr v => rfl

/-- Summation over genuine forests, each with its parent-first permutation
chosen before any endpoint or label is placed. -/
def forestPartition (roots : Fin r → Choice n G) (S : SimpleGraph (Fin n)) (lam δ : ℝ) : ℝ :=
  ∑ p : Parent (Fin k) (Fin r ⊕ Unit), if hp : IsForest p then
    orderedPartition (reindexParent p (parentFirstPerm p hp)) roots S lam δ else 0

theorem forestPartition_le (roots : Fin r → Choice n G) (S : SimpleGraph (Fin n))
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ) :
    forestPartition (k := k) roots S lam δ ≤
      (commonCost n G lam δ)^k * forestCount k r (rootRatio n G lam) := by
  rw [forestPartition, forestCount, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with hp
  · calc
      _ ≤ (commonCost n G lam δ)^k *
          ∏ i : Fin k, rootWeight (rootRatio n G lam)
            (reindexParent p (parentFirstPerm p hp) i) :=
        orderedPartition_le _ roots S hlam hδ
      _ = _ := by
        simp_rw [rootWeight_reindexParent]
        congr 1
        exact Equiv.prod_comp (parentFirstPerm p hp)
          (fun i => rootWeight (rootRatio n G lam) (p i))
  · simp

/-- The factorial-normalized forest placement bound from the manuscript,
now obtained from actual current-graph kernels and finite summation. -/
theorem forestPartition_div_factorial_le (roots : Fin r → Choice n G)
    (S : SimpleGraph (Fin n)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ) :
    forestPartition (k := k) roots S lam δ / k.factorial ≤
      (Real.exp 1 * commonCost n G lam δ)^k *
        Real.exp ((r : ℝ)+rootRatio n G lam) := by
  exact (div_le_div_of_nonneg_right (forestPartition_le roots S hlam hδ) (by positivity)).trans
    (cost_normalized_forestCount_le k r (rootRatio_nonneg hlam.le) (commonCost_nonneg hlam.le hδ))

end Hypertrees.SparsePlacementKernel
