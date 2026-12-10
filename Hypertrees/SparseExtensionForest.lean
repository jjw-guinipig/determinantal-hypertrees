import Hypertrees.SparseExtensionGeometry

/-!
# The forest expansion indexed by actual extension labels

The rooted Laplacian is transported along the enumeration of additional
edges and the fixed enumeration of marked edges. Its weights are exactly
the line weights of the original cochain, with auxiliary weight `2*lam`.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseMatrixTree

variable {V W R T : Type*} [Fintype V] [Fintype W] [Fintype R] [Fintype T]
  [DecidableEq V] [DecidableEq W]

theorem rootedLaplacian_reindex (w : V → V ⊕ R → ℝ) (e : W ≃ V) (roots : T ≃ R) :
    rootedLaplacian (fun i a => w (e i) ((Equiv.sumCongr e roots) a)) =
      (rootedLaplacian w).submatrix e e := by
  ext i j
  unfold rootedLaplacian
  rw [(Equiv.sumCongr e roots).sum_comp]
  simp only [Equiv.sumCongr_apply,Sum.map_inl,Matrix.submatrix_apply,e.injective.eq_iff]

end Hypertrees.SparseMatrixTree

namespace Hypertrees.SparsePlacementKernel

open SupportGram SupportLaplacian SupportGramComparison SparseForestCharge SparseMatrixTree

variable {n k r : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def extensionWeights (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base) (lam : ℝ) :
    Fin k → Fin k ⊕ (Fin r ⊕ Unit) → ℝ := fun i a =>
  match a with
  | Sum.inl j => SupportLaplacian.weight f lam (e i).val (e j).val
  | Sum.inr (Sum.inl j) => SupportLaplacian.weight f lam (e i).val (rootEdge base f hf (roots j))
  | Sum.inr (Sum.inr _) => 2*lam

theorem extensionWeights_nonneg (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : Fin k) (a : Fin k ⊕ (Fin r ⊕ Unit)) :
    0 ≤ extensionWeights base f hf e roots lam i a := by
  cases a with
  | inl j => exact weight_nonneg f hlam _ _
  | inr a =>
    cases a with
    | inl j => exact weight_nonneg f hlam _ _
    | inr a => exact mul_nonneg (by norm_num) hlam

def extensionRootEquiv (base f : Cochain n G) (hf : Extends base f)
    (roots : Fin r ≃ SupportEdge base) :
    Fin r ⊕ Unit ≃ Roots (fun e : SupportEdge f => ¬ marked base f e) :=
  Equiv.sumCongr (roots.trans (rootEquiv base f hf)) (Equiv.refl Unit)

theorem extensionWeights_eq_reindex (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base) (lam : ℝ) :
    extensionWeights base f hf e roots lam = fun i a =>
      principalWeights (SupportLaplacian.weight f lam) (fun d => ¬ marked base f d) (2*lam)
        (e i) ((Equiv.sumCongr e (extensionRootEquiv base f hf roots)) a) := by
  funext i a
  cases a with
  | inl j => rfl
  | inr a => cases a <;> rfl

/-- Enumerating actual roots and edges does not alter the principal determinant. -/
theorem extensionWeights_det (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base) (lam : ℝ) :
    (rootedLaplacian (extensionWeights base f hf e roots lam)).det =
      (principalMatrix f (marked base f) lam).det := by
  rw [extensionWeights_eq_reindex,rootedLaplacian_reindex,
    rootedLaplacian_principalWeights,Matrix.det_submatrix_equiv_self]
  rfl

theorem extension_det_forest_sum (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base) (lam : ℝ) :
    (principalMatrix f (marked base f) lam).det =
      ∑ p : Parent (Fin k) (Fin r ⊕ Unit), if IsForest p then
        ∏ i : Fin k, extensionWeights base f hf e roots lam i (p i) else 0 := by
  rw [← extensionWeights_det base f hf e roots lam,determinant_eq_forest_sum]

/-- Relabeling the forest and its actual edge enumeration together preserves
every parent factor. -/
theorem extensionWeights_reindex (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base) (lam : ℝ)
    (p : Parent (Fin k) (Fin r ⊕ Unit)) (o : Equiv.Perm (Fin k)) (i : Fin k) :
    extensionWeights base f hf (o.trans e) roots lam i (reindexParent p o i) =
      extensionWeights base f hf e roots lam (o i) (p (o i)) := by
  unfold reindexParent
  cases h : p (o i) with
  | inl j => simp [extensionWeights]
  | inr a => cases a <;> rfl

theorem prod_extensionWeights_reindex (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base) (lam : ℝ)
    (p : Parent (Fin k) (Fin r ⊕ Unit)) (o : Equiv.Perm (Fin k)) :
    (∏ i : Fin k, extensionWeights base f hf (o.trans e) roots lam i (reindexParent p o i)) =
      ∏ i : Fin k, extensionWeights base f hf e roots lam i (p i) := by
  simp_rw [extensionWeights_reindex]
  exact Equiv.prod_comp o (fun i => extensionWeights base f hf e roots lam i (p i))

def triangleError (base f : Cochain n G) (lam : ℝ) : ℝ :=
  Real.exp ((6/lam)*∑ e : Unmarked base f, (fullDegree f e.val : ℝ)*supportReciprocal f e.val)

theorem triangleError_pos (base f : Cochain n G) (lam : ℝ) : 0 < triangleError base f lam :=
  Real.exp_pos _

/-- The actual Gram determinant is reduced to the indexed rooted forests,
with its proved full-triangle error factor. -/
theorem support_det_le_extension_forests (hodd : Odd (Fintype.card G))
    (base f : Cochain n G) (hf : Extends base f) (e : Fin k ≃ Unmarked base f)
    (roots : Fin r ≃ SupportEdge base) {lam : ℝ} (hlam : 0 < lam) :
    (principalGram f (marked base f)).det ≤
      ∑ p : Parent (Fin k) (Fin r ⊕ Unit), if IsForest p then
        (∏ i : Fin k, extensionWeights base f hf e roots lam i (p i)) *
          triangleError base f lam else 0 := by
  have h := support_det_le_line_det_exp hodd f (marked base f) hlam
  have he : Real.exp ((6/lam)*∑ d : Unmarked base f,
      (fullDegree f d.val : ℝ)/((Cochain.rowDegree f d.val.val.val.1 : ℝ)+
        Cochain.rowDegree f d.val.val.val.2)) = triangleError base f lam := by
    simp only [triangleError,supportReciprocal,mul_one_div]
  rw [he,extension_det_forest_sum base f hf e roots lam,Finset.sum_mul] at h
  simpa only [ite_mul,zero_mul] using h

end Hypertrees.SparsePlacementKernel
