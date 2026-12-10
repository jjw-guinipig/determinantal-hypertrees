import Hypertrees.SparseOrientedForestWeight

/-!
# The actual cochain-extension determinant sum

This closes the forest placement counting argument for a fixed marked
cochain and a fixed number of additional edges. The `k!` division comes
from the proved enumeration fibers; the upper bound comes from the actual
current-graph placement kernels, not from an assumed counting estimate.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram SupportGramComparison SparseForestCharge SparseMatrixTree

variable {n k r : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

abbrev LabeledExtension (base : Cochain n G) (k : ℕ) :=
  Σ f : Extensions base k, Fin k ≃ Unmarked base f.val

/-- Reorder edge names by a fixed permutation, retaining the orientation
choices in their new time order. This is a bijection of the finite source. -/
def reorderOrientedExtension (base : Cochain n G) (o : Equiv.Perm (Fin k)) :
    OrientedExtension base k ≃ OrientedExtension base k where
  toFun a := ⟨a.1,o.trans a.2.1,a.2.2⟩
  invFun a := ⟨a.1,o.symm.trans a.2.1,a.2.2⟩
  left_inv := by
    rintro ⟨f,e,a⟩
    have h : o.symm.trans (o.trans e) = e := by ext i; simp
    simp only [h]
  right_inv := by
    rintro ⟨f,e,a⟩
    have h : o.trans (o.symm.trans e) = e := by ext i; simp
    simp only [h]

theorem sum_reordered_extensions_le (base : Cochain n G) (o : Equiv.Perm (Fin k))
    (W : (Fin k → Choice n G) → ℝ) (hW : ∀ x, 0 ≤ W x) :
    (∑ a : OrientedExtension base k,
      W (extensionCode base (reorderOrientedExtension base o a))) ≤
      ∑ x : Fin k → Choice n G, W x := by
  apply Finset.sum_le_sum_of_injOn
    (fun a => extensionCode base (reorderOrientedExtension base o a))
    ((extensionCode_injective base).comp (reorderOrientedExtension base o).injective).injOn
    (by simp)
  · intro _ _
    exact le_rfl
  · intro x _ _
    exact hW x

/-- The actual principal Gram determinant with the final support-degree cutoff. -/
def cutoffDet (base f : Cochain n G) (δ : ℝ) : ℝ :=
  if ((supportGraph f).maxDegree : ℝ) ≤ δ*n then
    (principalGram f (marked base f)).det else 0

/-- Every labeled actual cochain contributes at most its encoded forest
weights, with the forest order chosen before the placement. -/
theorem cutoffDet_le_oriented_forests (hodd : Odd (Fintype.card G))
    (base f : Cochain n G) (hf : Extends base f) (e : Fin k ≃ Unmarked base f)
    (roots : Fin r ≃ SupportEdge base) {lam δ : ℝ} (hlam : 0 < lam) :
    cutoffDet base f δ ≤ ∑ p : Parent (Fin k) (Fin r ⊕ Unit),
      if hp : IsForest p then
        ∑ flips : Fin k → Bool, SparseSequentialSum.weight
          (kernel (reindexParent p (parentFirstPerm p hp))
            (rootChoices base roots) (supportGraph base) lam δ) k
          (fun i => encode f (((parentFirstPerm p hp).trans e) i).val (flips i))
      else 0 := by
  by_cases hd : ((supportGraph f).maxDegree : ℝ) ≤ δ*n
  · rw [cutoffDet,if_pos hd]
    apply (support_det_le_extension_forests hodd base f hf e roots hlam).trans
    apply Finset.sum_le_sum
    intro p _
    split_ifs with hp
    · have h := forest_term_le_oriented_weights base f hf ((parentFirstPerm p hp).trans e) roots
        (reindexParent p (parentFirstPerm p hp))
        (reindexParent_parentFirst p hp) hlam hd
      rw [prod_extensionWeights_reindex] at h
      exact h
    · exact le_rfl
  · rw [cutoffDet,if_neg hd]
    apply Finset.sum_nonneg
    intro p _
    split_ifs
    · exact Finset.sum_nonneg fun flips _ => SparseSequentialSum.weight_nonneg _
        (kernel_nonneg _ _ _ hlam.le) _ _
    · exact le_rfl

/-- Multiplying by `k!` counts all enumerations. The faithful oriented code
then embeds the complete sum into the actual forest placement partition. -/
theorem factorial_mul_extension_sum_le_partition (hodd : Odd (Fintype.card G))
    (base : Cochain n G) (roots : Fin r ≃ SupportEdge base) {lam δ : ℝ} (hlam : 0 < lam) :
    (k.factorial : ℝ) * (∑ f : Extensions base k, cutoffDet base f.val δ) ≤
      forestPartition (k := k) (rootChoices base roots) (supportGraph base) lam δ := by
  have hlabel : (∑ a : LabeledExtension base k, cutoffDet base a.1.val δ) =
      (k.factorial : ℝ) * (∑ f : Extensions base k, cutoffDet base f.val δ) := by
    rw [Fintype.sum_sigma]
    exact sum_labeled_extensions base (fun f => cutoffDet base f.val δ)
  rw [← hlabel]
  calc
    _ ≤ ∑ a : LabeledExtension base k, ∑ p : Parent (Fin k) (Fin r ⊕ Unit),
        if hp : IsForest p then
          ∑ flips : Fin k → Bool, SparseSequentialSum.weight
            (kernel (reindexParent p (parentFirstPerm p hp))
              (rootChoices base roots) (supportGraph base) lam δ) k
            (fun i => encode a.1.val (((parentFirstPerm p hp).trans a.2) i).val (flips i))
        else 0 := by
      apply Finset.sum_le_sum
      intro a _
      exact cutoffDet_le_oriented_forests hodd base a.1.val a.1.property.1 a.2 roots hlam
    _ ≤ _ := by
      rw [Finset.sum_comm,forestPartition]
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : IsForest p
      · simp only [hp,dite_true]
        let W : (Fin k → Choice n G) → ℝ :=
          SparseSequentialSum.weight
            (kernel (reindexParent p (parentFirstPerm p hp))
              (rootChoices base roots) (supportGraph base) lam δ) k
        have hW : ∀ x, 0 ≤ W x := fun x =>
          SparseSequentialSum.weight_nonneg _ (kernel_nonneg _ _ _ hlam.le) _ x
        have h := sum_reordered_extensions_le base (parentFirstPerm p hp) W hW
        simp only [Fintype.sum_sigma,Fintype.sum_prod_type] at h
        dsimp only [reorderOrientedExtension,Equiv.coe_fn_mk,W] at h
        unfold extensionCode at h
        simpa only [Fintype.sum_sigma,orderedPartition] using h
      · simp only [hp,dite_false,Finset.sum_const_zero]
        exact le_rfl

/-- The unnormalized determinant sum over actual degree-bounded cochain
extensions. This is the fixed-marking, fixed-support-size forest estimate. -/
theorem extension_sum_le_forest_partition (hodd : Odd (Fintype.card G))
    (base : Cochain n G) (roots : Fin r ≃ SupportEdge base) {lam δ : ℝ} (hlam : 0 < lam) :
    (∑ f : Extensions base k, cutoffDet base f.val δ) ≤
      forestPartition (k := k) (rootChoices base roots) (supportGraph base) lam δ / k.factorial := by
  apply (le_div_iff₀ (show (0 : ℝ) < k.factorial by exact_mod_cast Nat.factorial_pos k)).mpr
  simpa only [mul_comm] using factorial_mul_extension_sum_le_partition hodd base roots hlam

/-- The manuscript's exponential forest bound for a fixed marking and exactly
`k` additional support edges, now stated for actual cochains and their Gram matrices. -/
theorem extension_sum_le (hodd : Odd (Fintype.card G))
    (base : Cochain n G) (roots : Fin r ≃ SupportEdge base)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ) :
    (∑ f : Extensions base k, cutoffDet base f.val δ) ≤
      (Real.exp 1 * commonCost n G lam δ)^k *
        Real.exp ((r : ℝ)+rootRatio n G lam) := by
  exact (extension_sum_le_forest_partition hodd base roots hlam).trans
    (forestPartition_div_factorial_le (rootChoices base roots) (supportGraph base) hlam hδ)

end Hypertrees.SparsePlacementKernel
