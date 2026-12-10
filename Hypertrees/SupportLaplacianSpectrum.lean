import Hypertrees.SupportBlockWeight
import Hypertrees.RealMatrixQuadratic

/-!
# The support graph Laplacian and its row-minimal spectral gap

The matrix is the actual incidence Laplacian. Its adjacency matrix has
squared Frobenius norm twice the support size, and row minimality bounds
its diagonal degrees.
-/

open scoped BigOperators Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SupportProjection

variable {n : ℕ} {G : Type*} [AddCommGroup G]

def supportAdjacency (f : Cochain n G) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if f i j ≠ 0 then 1 else 0

def maskedGradient (f : Cochain n G) (x : Fin n → ℝ) : Cochain n ℝ where
  val i j := if f i j ≠ 0 then x j - x i else 0
  diagonal i := by simp
  skew i j := by
    rw [Cochain.apply_reverse]
    by_cases h : f i j = 0 <;> simp [h]

theorem supportLaplacian_mulVec (f : Cochain n G) (x : Fin n → ℝ) (i : Fin n) :
    (supportLaplacian f).mulVec x i =
      ∑ j, if f i j ≠ 0 then x i - x j else 0 := by
  have he : (supportProjection f).mulVec
      ((BoundaryMatrices.edgeBoundary n).transpose.mulVec x) =
        BoundaryMatrices.edgeValues (maskedGradient f x) := by
    ext e
    simp only [supportProjection, Matrix.mulVec_diagonal,
      BoundaryMatrices.transpose_edgeBoundary_mulVec,
      BoundaryMatrices.edgeValues, maskedGradient]
    split_ifs <;> simp
  rw [supportLaplacian, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he,
    BoundaryMatrices.edgeBoundary_mulVec, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [maskedGradient]
  split_ifs <;> simp

theorem rowDegree_eq_sum (f : Cochain n G) (i : Fin n) :
    (Cochain.rowDegree f i : ℝ) = ∑ j, supportAdjacency f i j := by
  unfold Cochain.rowDegree Cochain.rowSupport
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp [supportAdjacency]

theorem supportLaplacian_eq_degree_sub_adjacency (f : Cochain n G) :
    supportLaplacian f =
      Matrix.diagonal (fun i => (Cochain.rowDegree f i : ℝ)) - supportAdjacency f := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  ext i
  rw [supportLaplacian_mulVec, Matrix.sub_mulVec]
  change _ = (Matrix.diagonal (fun i => (Cochain.rowDegree f i : ℝ))).mulVec x i -
    (supportAdjacency f).mulVec x i
  rw [Matrix.mulVec_diagonal, rowDegree_eq_sum, Finset.sum_mul,
    Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [supportAdjacency]
  split_ifs <;> simp

theorem supportAdjacency_sum (f : Cochain n G) :
    (∑ i, ∑ j, supportAdjacency f i j) = 2 * (Cochain.supportCard f : ℝ) := by
  let a : Fin n → Fin n → ℝ := fun i j =>
    if i < j ∧ f i j ≠ 0 then 1 else 0
  have hcard : (Cochain.supportCard f : ℝ) = ∑ i, ∑ j, a i j := by
    simp only [Cochain.supportCard, Cochain.support, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Fintype.sum_prod_type, a]
  have hentry (i j : Fin n) : supportAdjacency f i j = a i j + a j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [a, supportAdjacency, h, not_lt_of_gt h, Cochain.apply_reverse f i j]
    · subst j
      simp [a, supportAdjacency]
    · simp [a, supportAdjacency, h, not_lt_of_gt h, Cochain.apply_reverse f i j]
  simp_rw [hentry, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a j i), ← hcard]
  ring

theorem supportAdjacency_energy (f : Cochain n G) :
    (∑ i, ∑ j, supportAdjacency f i j ^ 2) = 2 * (Cochain.supportCard f : ℝ) := by
  have hentry (i j : Fin n) : supportAdjacency f i j ^ 2 = supportAdjacency f i j := by
    unfold supportAdjacency
    split_ifs <;> norm_num
  simp_rw [hentry]
  exact supportAdjacency_sum f

theorem supportLaplacian_posSemidef (f : Cochain n G) :
    (supportLaplacian f).PosSemidef := by
  have hQ : (supportProjection f).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro e
    change 0 ≤ (if f e.val.1 e.val.2 ≠ 0 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  simpa only [supportLaplacian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hQ.mul_mul_conjTranspose_same (BoundaryMatrices.edgeBoundary n)

theorem supportLaplacian_trace (f : Cochain n G) :
    (supportLaplacian f).trace = 2 * (Cochain.supportCard f : ℝ) := by
  rw [supportLaplacian_eq_degree_sub_adjacency, Matrix.trace_sub, Matrix.trace_diagonal]
  have ha : (supportAdjacency f).trace = 0 := by simp [Matrix.trace, supportAdjacency]
  rw [ha, sub_zero]
  simp_rw [rowDegree_eq_sum]
  exact supportAdjacency_sum f

theorem supportLaplacian_eigenvalue_le (f : Cochain n G) {d : ℝ}
    (hd : ∀ i, (Cochain.rowDegree f i : ℝ) ≤ d) (i : Fin n) :
    (supportLaplacian_posSemidef f).isHermitian.eigenvalues i ≤
      d + Real.sqrt (2 * (Cochain.supportCard f : ℝ)) := by
  apply RealMatrixQuadratic.eigenvalue_le_diag_add_energy _ _
    (supportLaplacian_posSemidef f).isHermitian _
    (supportLaplacian_eq_degree_sub_adjacency f) hd (Real.sqrt_nonneg _)
  rw [supportAdjacency_energy, Real.sq_sqrt (by positivity :
    0 ≤ 2 * (Cochain.supportCard f : ℝ))]

theorem rowMinimal_eigenvalue_gap [Fintype G] (f : Cochain (n+1) G)
    (hf : Cochain.RowMinimal f)
    (hs : (Cochain.supportCard f : ℝ) ≤
      ((n : ℝ) + 1)^2 / (8 * (Fintype.card G : ℝ)^2)) (i : Fin (n+1)) :
    (supportLaplacian_posSemidef f).isHermitian.eigenvalues i ≤
      (1 - 1 / (2 * (Fintype.card G : ℝ))) * ((n : ℝ) + 1) := by
  let q : ℝ := Fintype.card G
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqone : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hd (j : Fin (n+1)) : (Cochain.rowDegree f j : ℝ) ≤ (q-1)*(n:ℝ)/q := by
    apply (le_div_iff₀ hq).mpr
    have h := hf.degree_bound j
    simp only [Nat.add_sub_cancel] at h
    have h' : (Fintype.card G : ℝ) * (Cochain.rowDegree f j : ℝ) ≤
        ((Fintype.card G - 1 : ℕ) : ℝ)*(n:ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (Nat.succ_le_iff.mpr Fintype.card_pos), Nat.cast_one] at h'
    change q * (Cochain.rowDegree f j : ℝ) ≤ (q-1)*(n:ℝ) at h' 
    linarith
  have hroot : Real.sqrt (2 * (Cochain.supportCard f : ℝ)) ≤
      ((n : ℝ) + 1) / (2*q) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hm := (le_div_iff₀ (show 0 < 8*q^2 by positivity)).mp hs
    have he : (((n : ℝ) + 1)/(2*q))^2 * (4*q^2) = ((n : ℝ)+1)^2 := by
      field_simp
      ring
    have hfactor : 0 < 4*q^2 := by positivity
    nlinarith
  have h := (supportLaplacian_eigenvalue_le f hd i).trans (add_le_add le_rfl hroot)
  apply h.trans
  apply (le_of_mul_le_mul_right _ hq)
  field_simp
  nlinarith

end Hypertrees.SupportProjection
