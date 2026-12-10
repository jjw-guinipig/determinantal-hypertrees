import Hypertrees.DescentHadamard
import Hypertrees.CochainCoefficientSupport
import Hypertrees.HypertreeLaw
import Hypertrees.FiniteKernel

open scoped BigOperators Classical
noncomputable section

namespace Hypertrees.Manuscript

/-- Removing one face from the complete simplex subtracts exactly its normalized
rank-one boundary matrix. Sylvester's determinant identity then gives its
inclusion probability under the determinantal tree law. -/
theorem tree_face_probability {n : ℕ} (t : Triangle (n+1)) :
    (Hypertree.law n).prob (fun T => t ∈ T.faces) = 3 / ((n : ℝ)+1) := by
  classical
  let J := BoundaryMatrices.triangleBoundary (n+1)
  let b := fun e => J e t
  let a : ℝ := ((n : ℝ)+1)⁻¹
  let Y := (Finset.univ : Finset (Triangle (n+1))).erase t
  have hw (s : Triangle (n+1)) :
      ((if s ∈ Y then (1 : ℝ) else 0) - 1) = if s = t then -1 else 0 := by
    by_cases hs : s = t <;> simp [Y, hs]
  have hm : a • WeightedGram.matrix J (fun s => (if s ∈ Y then 1 else 0)-1) =
      Matrix.replicateCol Unit (fun e => -a * b e) * Matrix.replicateRow Unit b := by
    ext i j
    change a * (∑ s, (J * Matrix.diagonal (fun s => (if s ∈ Y then (1 : ℝ) else 0)-1)) i s * J j s) = _
    simp only [Matrix.mul_diagonal, hw, mul_ite, ite_mul, zero_mul, mul_zero]
    simp [Matrix.mul_apply, b] <;> ring
  have hsq : (∑ e, b e ^ 2) = 3 := CochainCoefficients.triangleBoundary_column_sq_sum t
  have hdot : dotProduct (fun e => -a * b e) b = -a * 3 := by
    unfold dotProduct
    simp_rw [mul_assoc, ← pow_two, ← Finset.mul_sum, hsq]
  have hdot' : dotProduct b (fun e => -a * b e) = -a * 3 := by
    calc
      _ = dotProduct (fun e => -a * b e) b := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := hdot
  have hd : (BoundaryMatrices.completedMatrix Y).det = 1 - 3 * a := by
    rw [BoundaryMatrices.completedMatrix_eq_centered]
    change (1 + a • WeightedGram.matrix J _).det = _
    rw [hm, Matrix.det_one_add_replicateCol_mul_replicateRow]
    first | rw [hdot] | rw [hdot']
    ring
  have hmiss : (Hypertree.law n).prob (fun T => t ∉ T.faces) = 1 - 3*a := by
    have h := BoundaryMatrices.containment_eq_completed_det Y
    rw [← Hypertree.map_faces_law, FiniteLaw.prob_map] at h
    refine (FiniteLaw.prob_congr _ ?_).trans (h.trans hd)
    intro T
    constructor
    · intro ht s hs
      exact Finset.mem_erase.mpr ⟨fun he => ht (he ▸ hs), Finset.mem_univ _⟩
    · exact fun hsub ht => (Finset.mem_erase.mp (hsub ht)).1 rfl
  have h := FiniteLaw.prob_not_add_prob (Hypertree.law n) (fun T => t ∈ T.faces)
  rw [hmiss] at h
  rw [div_eq_mul_inv]
  change _ = 3 * a
  linarith

/-- A tree-independent ordered family of u proposals hits the tree with
probability at most 3u/(n+1), with no restriction on the law of the proposals. -/
theorem tree_hit_bound {n u : ℕ} (ν : FiniteLaw (Fin u → Triangle (n+1))) :
    (Hypertree.law n).expect (fun T => ν.prob (fun x => ∃ i, x i ∈ T.faces)) ≤
      (u : ℝ) * (3 / ((n : ℝ)+1)) := by
  classical
  let μ := Hypertree.law n
  have swap : μ.expect (fun T => ν.prob (fun x => ∃ i, x i ∈ T.faces)) =
      ν.expect (fun x => μ.prob (fun T => ∃ i, x i ∈ T.faces)) := by
    unfold FiniteLaw.expect FiniteLaw.prob
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> ring
  rw [swap, ← ν.expect_const ((u : ℝ) * (3 / ((n : ℝ)+1)))]
  apply ν.expect_mono
  intro x
  apply (μ.prob_exists_le_sum (fun i T => x i ∈ T.faces)).trans
  simp [μ, tree_face_probability, nsmul_eq_mul]

end Hypertrees.Manuscript
