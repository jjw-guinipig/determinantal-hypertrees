import Hypertrees.SparseMatrixTree
import Hypertrees.SparseForestCharge

/-!
# The support line Laplacian and its forest expansion

The vertices of this Laplacian are the actual support edges. Incident
support edges have weight `lam`, with an additional unit when their
outgoing labels at the common endpoint agree. The principal matrix with
marked edges removed is identified with the weighted rooted-forest
matrix proved in `SparseMatrixTree`.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseMatrixTree

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem laplacian_mulVec (w : E → E → ℝ) (x : E → ℝ) (i : E) :
    (laplacian w).mulVec x i =
      (∑ j : E, w i j) * x i - ∑ j : E, w i j * x j := by
  simp [Matrix.mulVec, dotProduct, laplacian, sub_mul, Finset.sum_sub_distrib]

theorem laplacian_isHermitian (w : E → E → ℝ) (hsym : ∀ i j, w i j = w j i) :
    (laplacian w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  by_cases hij : i = j
  · subst j
    rfl
  · simp [Matrix.transpose_apply, laplacian, hij, Ne.symm hij, hsym]

/-- The quadratic form of a weighted Laplacian is its undirected edge energy. -/
theorem laplacian_energy (w : E → E → ℝ) (hsym : ∀ i j, w i j = w j i)
    (x : E → ℝ) :
    x ⬝ᵥ (laplacian w).mulVec x =
      (∑ i : E, ∑ j : E, w i j * (x i-x j)^2) / 2 := by
  have hleft : x ⬝ᵥ (laplacian w).mulVec x =
      (∑ i : E, ∑ j : E, w i j * x i^2) -
      (∑ i : E, ∑ j : E, w i j * x i * x j) := by
    simp only [dotProduct, laplacian_mulVec, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> ring
  have hswap : (∑ i : E, ∑ j : E, w i j * x j^2) =
      ∑ i : E, ∑ j : E, w i j * x i^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym]
  have hexpand : (∑ i : E, ∑ j : E, w i j * (x i-x j)^2) =
      (∑ i : E, ∑ j : E, w i j*x i^2) +
      (∑ i : E, ∑ j : E, w i j*x j^2) -
      2*(∑ i : E, ∑ j : E, w i j*x i*x j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hleft, hexpand, hswap]
  ring

theorem laplacian_posSemidef (w : E → E → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j) :
    (laplacian w).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (laplacian_isHermitian w hsym)
  intro x
  rw [star_trivial, laplacian_energy w hsym]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)) (by norm_num)

end Hypertrees.SparseMatrixTree

namespace Hypertrees.SupportLaplacian

open SupportGram SparseMatrixTree

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- Distinct unoriented edges meeting at an endpoint. -/
def Incident (e d : Edge n) : Prop := e ≠ d ∧
  (e.val.1 = d.val.1 ∨ e.val.1 = d.val.2 ∨
    e.val.2 = d.val.1 ∨ e.val.2 = d.val.2)

theorem incident_symm (e d : Edge n) : Incident e d ↔ Incident d e := by
  simp only [Incident, ne_eq, eq_comm]
  tauto

/-- Label seen from an endpoint, zero away from the edge. -/
def outgoing (f : Cochain n G) (e : Edge n) (i : Fin n) : G :=
  if i = e.val.1 then f e.val.1 e.val.2 else
    if i = e.val.2 then -f e.val.1 e.val.2 else 0

/-- Equality of the nonzero labels seen from the common endpoint. -/
def SameOutgoing (f : Cochain n G) (e d : Edge n) : Prop :=
  ∃ i : Fin n, outgoing f e i ≠ 0 ∧ outgoing f e i = outgoing f d i

theorem sameOutgoing_symm (f : Cochain n G) (e d : Edge n) :
    SameOutgoing f e d ↔ SameOutgoing f d e := by
  constructor <;> rintro ⟨i,hi,h⟩
  · exact ⟨i, h ▸ hi, h.symm⟩
  · exact ⟨i, h ▸ hi, h.symm⟩

/-- The line-graph weights in the forest lemma. -/
def weight (f : Cochain n G) (lam : ℝ) (e d : SupportEdge f) : ℝ :=
  if Incident e.val d.val then lam + if SameOutgoing f e.val d.val then 1 else 0 else 0

theorem weight_symm (f : Cochain n G) (lam : ℝ) (e d : SupportEdge f) :
    weight f lam e d = weight f lam d e := by
  simp only [weight, incident_symm e.val d.val, sameOutgoing_symm f e.val d.val]

theorem weight_nonneg (f : Cochain n G) {lam : ℝ} (hlam : 0 ≤ lam)
    (e d : SupportEdge f) : 0 ≤ weight f lam e d := by
  unfold weight
  split_ifs <;> linarith

theorem weight_ge_of_incident (f : Cochain n G) {lam : ℝ} (e d : SupportEdge f)
    (h : Incident e.val d.val) : lam ≤ weight f lam e d := by
  simp only [weight, h, ite_true]
  split_ifs <;> linarith

@[simp] theorem weight_self (f : Cochain n G) (lam : ℝ) (e : SupportEdge f) :
    weight f lam e e = 0 := by simp [weight, Incident]

def matrix (f : Cochain n G) [DecidableEq (SupportEdge f)] (lam : ℝ) : Matrix (SupportEdge f) (SupportEdge f) ℝ :=
  laplacian (weight f lam)

theorem matrix_posSemidef (f : Cochain n G) [DecidableEq (SupportEdge f)] {lam : ℝ} (hlam : 0 ≤ lam) :
    (matrix f lam).PosSemidef :=
  laplacian_posSemidef (weight f lam) (weight_symm f lam) (weight_nonneg f hlam)

/-- The actual principal matrix after marking support edges. -/
def principalMatrix (f : Cochain n G) [DecidableEq (SupportEdge f)] (marked : SupportEdge f → Prop) [DecidablePred marked] (lam : ℝ) :
    Matrix {e : SupportEdge f // ¬ marked e} {e : SupportEdge f // ¬ marked e} ℝ :=
  (matrix f lam).submatrix (fun e => e.val) (fun e => e.val) + (2*lam) • 1

/-- The complete rooted-forest expansion for the actual support line matrix. -/
theorem principalMatrix_det_forest_sum (f : Cochain n G) [DecidableEq (SupportEdge f)]
    (marked : SupportEdge f → Prop) [DecidablePred marked] (lam : ℝ) :
    (principalMatrix f marked lam).det =
      ∑ p : Parent {e : SupportEdge f // ¬ marked e} (Roots (fun e => ¬ marked e)),
        if IsForest p then
          ∏ e : {e : SupportEdge f // ¬ marked e},
            principalWeights (weight f lam) (fun e => ¬ marked e) (2*lam) e (p e)
        else 0 := by
  simpa only [principalMatrix, matrix] using
    principal_laplacian_det_eq_forest_sum (weight f lam) (fun e => ¬ marked e) (2*lam)

/-- Positive auxiliary-root weight makes the actual principal matrix nonsingular. -/
theorem principalMatrix_det_pos (f : Cochain n G) [DecidableEq (SupportEdge f)]
    (marked : SupportEdge f → Prop) [DecidablePred marked] {lam : ℝ} (hlam : 0 < lam) :
    0 < (principalMatrix f marked lam).det := by
  simpa only [principalMatrix, matrix] using
    principal_laplacian_det_pos (weight f lam) (fun e => ¬ marked e)
      (weight_nonneg f hlam.le) (show 0 < 2*lam by positivity)

end Hypertrees.SupportLaplacian
