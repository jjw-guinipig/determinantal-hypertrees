import Hypertrees.SupportGram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# A weighted rooted-forest determinant formula

Each nonroot vertex chooses either another nonroot vertex or a root.
The parent relation is well founded precisely for rooted forests. The
determinant of a chosen parent matrix is proved to be one for a forest
and zero otherwise. Multilinearity then gives the full weighted forest
formula, with a finite set of distinguished roots.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

noncomputable section

namespace Hypertrees.SparseMatrixTree

variable {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]

/-- Parents lie among the nonroot vertices or the distinguished roots. -/
abbrev Parent (V R : Type*) := V → V ⊕ R

/-- Following a parent strictly decreases along a rooted forest. -/
def parentRelation (p : Parent V R) (j i : V) : Prop := p i = Sum.inl j

def IsForest (p : Parent V R) : Prop := WellFounded (parentRelation p)

/-- The row associated with `i → parent(i)`, after deleting root columns. -/
def parentMatrix (p : Parent V R) : Matrix V V ℝ :=
  fun i j => (if i = j then 1 else 0) - if p i = Sum.inl j then 1 else 0

omit [Fintype R] in
theorem parentMatrix_mulVec (p : Parent V R) (x : V → ℝ) (i : V) :
    (parentMatrix p).mulVec x i =
      x i - match p i with | Sum.inl j => x j | Sum.inr _ => 0 := by
  simp only [Matrix.mulVec, dotProduct, parentMatrix, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  cases h : p i with
  | inl j => simp
  | inr r => simp

omit [Fintype V] [Fintype R] in
theorem acc_parent_iff (p : Parent V R) {i j : V} (h : p i = Sum.inl j) :
    Acc (parentRelation p) i ↔ Acc (parentRelation p) j := by
  constructor
  · exact fun hi => hi.inv h
  · intro hj
    constructor
    intro k hk
    have he : k = j := Sum.inl.inj (hk.symm.trans h)
    simpa [he] using hj

omit [Fintype V] [Fintype R] in
theorem acc_of_root (p : Parent V R) {i : V} {r : R} (h : p i = Sum.inr r) :
    Acc (parentRelation p) i := by
  constructor
  intro j hj
  change p i = Sum.inl j at hj
  rw [h] at hj
  contradiction

omit [Fintype R] in
/-- A nonforest has an explicit nonzero kernel vector: one on the vertices
whose parent chains never reach a root, and zero elsewhere. -/
theorem parentMatrix_det_eq_zero (p : Parent V R) (hp : ¬ IsForest p) :
    (parentMatrix p).det = 0 := by
  let x : V → ℝ := fun i => if Acc (parentRelation p) i then 0 else 1
  have hx : x ≠ 0 := by
    intro hx
    apply hp
    constructor
    intro i
    by_contra hi
    have h := congrFun hx i
    simp [x, hi] at h
  have hker : (parentMatrix p).mulVec x = 0 := by
    funext i
    rw [parentMatrix_mulVec]
    cases hi : p i with
    | inl j =>
      have hacc := acc_parent_iff p hi
      simp [x, hacc]
    | inr r => simp [x, acc_of_root p hi]
  exact (Matrix.exists_mulVec_eq_zero_iff (M := parentMatrix p)).mp ⟨x, hx, hker⟩

omit [Fintype V] [Fintype R] in
theorem parentMatrix_entry_ne_zero (p : Parent V R) {i j : V}
    (h : parentMatrix p i j ≠ 0) : i = j ∨ p i = Sum.inl j := by
  by_contra hc
  simp only [not_or] at hc
  exact h (by simp [parentMatrix, hc.1, hc.2])

omit [Fintype V] [Fintype R] in
theorem forest_permutation_eq_one (p : Parent V R) (hp : IsForest p)
    (σ : Equiv.Perm V)
    (h : ∀ i, i = σ i ∨ p i = Sum.inl (σ i)) : σ = 1 := by
  have hfix : ∀ i, σ i = i := by
    intro i
    apply hp.induction i
    intro j ih
    rcases h j with hj | hj
    · exact hj.symm
    · have hh : σ (σ j) = σ j := ih (σ j) hj
      exact σ.injective hh
  exact Equiv.ext hfix

omit [Fintype R] in
/-- Every rooted forest parent matrix has determinant one. -/
theorem parentMatrix_det_eq_one (p : Parent V R) (hp : IsForest p) :
    (parentMatrix p).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm V)]
  · have hdiag (i : V) : parentMatrix p i i = 1 := by
      have hi : p i ≠ Sum.inl i := hp.irrefl.irrefl i
      simp [parentMatrix, hi]
    simp [hdiag]
  · intro σ _ hσ
    have hprod : (∏ i : V, parentMatrix p i (σ i)) = 0 := by
      by_contra hne
      have hall : ∀ i, i = σ i ∨ p i = Sum.inl (σ i) := by
        intro i
        apply parentMatrix_entry_ne_zero p
        exact (Finset.prod_ne_zero_iff.mp hne) i (Finset.mem_univ i)
      exact hσ (forest_permutation_eq_one p hp σ hall)
    simp [hprod]
  · simp

omit [Fintype R] in
theorem parentMatrix_det (p : Parent V R) :
    (parentMatrix p).det = if IsForest p then 1 else 0 := by
  split_ifs with hp
  · exact parentMatrix_det_eq_one p hp
  · exact parentMatrix_det_eq_zero p hp

/-- The root-deleted weighted Laplacian, allowing directed edge weights. -/
def rootedLaplacian (w : V → V ⊕ R → ℝ) : Matrix V V ℝ :=
  fun i j => (if i = j then ∑ a : V ⊕ R, w i a else 0) - w i (Sum.inl j)

theorem rootedLaplacian_eq_row_sum (w : V → V ⊕ R → ℝ) :
    rootedLaplacian w = fun i => ∑ a : V ⊕ R,
      w i a • (fun j => (if i = j then 1 else 0) - if a = Sum.inl j then 1 else 0) := by
  ext i j
  simp only [rootedLaplacian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- The weighted all-roots forest formula, proved directly from determinant
multilinearity and the parent matrices above. -/
theorem determinant_eq_forest_sum (w : V → V ⊕ R → ℝ) :
    (rootedLaplacian w).det =
      ∑ p : Parent V R, if IsForest p then ∏ i : V, w i (p i) else 0 := by
  rw [rootedLaplacian_eq_row_sum]
  change Matrix.detRowAlternating.toMultilinearMap
    (fun i => ∑ a : V ⊕ R,
      w i a • (fun j => (if i = j then 1 else 0) - if a = Sum.inl j then 1 else 0)) = _
  rw [Matrix.detRowAlternating.toMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hs : (fun i => w i (p i) •
      (fun j => (if i = j then (1 : ℝ) else 0) - if p i = Sum.inl j then 1 else 0)) =
      Matrix.diagonal (fun i => w i (p i)) * parentMatrix p := by
    ext i j
    simp [Matrix.diagonal_mul, parentMatrix]
  change Matrix.det _ = _
  rw [hs, Matrix.det_mul, Matrix.det_diagonal, parentMatrix_det]
  split_ifs <;> simp

/-- Dropping the forest condition gives the unrestricted parent-assignment bound. -/
theorem forest_sum_le_all_parent_assignments (w : V → V ⊕ R → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) :
    (∑ p : Parent V R, if IsForest p then ∏ i : V, w i (p i) else 0) ≤
      ∏ i : V, ∑ a : V ⊕ R, w i a := by
  rw [Finset.prod_univ_sum]
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg (fun i _ => hw i (p i))

omit [Fintype V] [Fintype R] in
theorem isForest_all_roots (r : V → R) : IsForest (fun i => Sum.inr (r i)) := by
  constructor
  intro i
  exact acc_of_root _ rfl

theorem rootedLaplacian_det_nonneg (w : V → V ⊕ R → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) : 0 ≤ (rootedLaplacian w).det := by
  rw [determinant_eq_forest_sum]
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hw i (p i)
  · exact le_rfl

theorem root_product_le_det (w : V → V ⊕ R → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (r : V → R) :
    (∏ i : V, w i (Sum.inr (r i))) ≤ (rootedLaplacian w).det := by
  rw [determinant_eq_forest_sum]
  have h := Finset.single_le_sum
    (f := fun p : Parent V R => if IsForest p then ∏ i : V, w i (p i) else 0)
    (s := Finset.univ)
    (fun p _ => by split_ifs; exact Finset.prod_nonneg fun i _ => hw i (p i); exact le_rfl)
    (Finset.mem_univ (fun i => Sum.inr (r i)))
  simpa only [isForest_all_roots, ite_true] using h

section Principal

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Weighted Laplacian on all vertices, before deleting marked rows and columns. -/
def laplacian (w : E → E → ℝ) : Matrix E E ℝ :=
  fun i j => (if i = j then ∑ e : E, w i e else 0) - w i j

/-- Marked vertices and one auxiliary root. -/
abbrev Roots (U : E → Prop) := {e : E // ¬ U e} ⊕ Unit

/-- Parent weights for the principal minor and the auxiliary killing rate `κ`. -/
def principalWeights (w : E → E → ℝ) (U : E → Prop) (κ : ℝ) :
    {e // U e} → {e // U e} ⊕ Roots U → ℝ := fun i a =>
  match a with
  | Sum.inl j => w i.val j.val
  | Sum.inr (Sum.inl r) => w i.val r.val
  | Sum.inr (Sum.inr _) => κ

theorem sum_principalWeights (w : E → E → ℝ) (U : E → Prop) [DecidablePred U] (κ : ℝ) (i : {e // U e}) :
    (∑ a : {e // U e} ⊕ Roots U, principalWeights w U κ i a) =
      (∑ e : E, w i.val e) + κ := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [principalWeights, Finset.univ_unique, Finset.sum_singleton]
  rw [← add_assoc]
  exact congrArg (fun x : ℝ => x + κ)
    (Fintype.sum_subtype_add_sum_subtype U (fun e => w i.val e))

/-- The forest matrix is precisely the principal Laplacian block plus `κ I`. -/
theorem rootedLaplacian_principalWeights (w : E → E → ℝ) (U : E → Prop) [DecidablePred U] (κ : ℝ) :
    rootedLaplacian (principalWeights w U κ) =
      (laplacian w).submatrix (fun i : {e // U e} => i.val) (fun i : {e // U e} => i.val) +
        κ • (1 : Matrix {e // U e} {e // U e} ℝ) := by
  ext i j
  simp only [rootedLaplacian]
  rw [sum_principalWeights]
  simp only [principalWeights, Matrix.add_apply, Matrix.submatrix_apply, laplacian,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    simp [hij, hv]

/-- The all-minors formula used in the sparse proof: vertices outside `U`
are marked roots, together with one auxiliary root of weight `κ`. -/
theorem principal_laplacian_det_eq_forest_sum (w : E → E → ℝ)
    (U : E → Prop) [DecidablePred U] (κ : ℝ) :
    ((laplacian w).submatrix (fun i : {e // U e} => i.val) (fun i : {e // U e} => i.val) +
      κ • (1 : Matrix {e // U e} {e // U e} ℝ)).det =
      ∑ p : Parent {e // U e} (Roots U),
        if IsForest p then ∏ i : {e // U e}, principalWeights w U κ i (p i) else 0 := by
  exact (congrArg Matrix.det (rootedLaplacian_principalWeights w U κ)).symm.trans
    (determinant_eq_forest_sum (principalWeights w U κ))

theorem principalWeights_nonneg (w : E → E → ℝ) (U : E → Prop) {κ : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hκ : 0 ≤ κ) :
    ∀ i a, 0 ≤ principalWeights w U κ i a := by
  intro i a
  rcases a with j | r
  · exact hw _ _
  · rcases r with r | u
    · exact hw _ _
    · exact hκ

/-- The all-star forest proves positivity of the actual principal matrix used
for the inverse-diagonal estimate. -/
theorem principal_laplacian_det_pos (w : E → E → ℝ) (U : E → Prop) [DecidablePred U] {κ : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hκ : 0 < κ) :
    0 < ((laplacian w).submatrix
      (fun i : {e // U e} => i.val) (fun i : {e // U e} => i.val) +
      κ • (1 : Matrix {e // U e} {e // U e} ℝ)).det := by
  have heq := congrArg Matrix.det (rootedLaplacian_principalWeights w U κ)
  have h := root_product_le_det (principalWeights w U κ)
    (principalWeights_nonneg w U hw hκ.le) (fun _ => Sum.inr ())
  have hp : 0 < ∏ i : {e // U e}, principalWeights w U κ i (Sum.inr (Sum.inr ())) := by
    apply Finset.prod_pos
    intro i _
    exact hκ
  exact (hp.trans_le h).trans_eq heq

end Principal

end Hypertrees.SparseMatrixTree
