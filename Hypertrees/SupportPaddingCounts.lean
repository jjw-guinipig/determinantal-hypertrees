import Hypertrees.SupportLaplacianSpectrum
import Hypertrees.SupportIncidence
import Hypertrees.DenseTraceKernel

/-!
# Zero-edge boundary defects

For a zero edge, a missing allowed incidence is exactly a difference
between two outgoing labels. Summing these differences gives the sharp
first-order loss `2 N s`, with a quadratic support-size error.
-/

open scoped BigOperators Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SupportProjection

variable {n : ℕ} {G : Type*} [AddCommGroup G]

theorem rowDegree_le_supportCard (f : Cochain n G) (i : Fin n) :
    Cochain.rowDegree f i ≤ Cochain.supportCard f := by
  rw [← SupportLaplacian.atVertex_card, ← card_supportEdge]
  exact Finset.card_le_univ _

theorem sum_rowDegree (f : Cochain n G) :
    (∑ i, (Cochain.rowDegree f i : ℝ)) = 2*(Cochain.supportCard f : ℝ) := by
  simp_rw [rowDegree_eq_sum]
  exact supportAdjacency_sum f

theorem sum_rowDegree_sq_le (f : Cochain n G) :
    (∑ i, (Cochain.rowDegree f i : ℝ)^2) ≤ 2*(Cochain.supportCard f : ℝ)^2 := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (rowDegree_le_supportCard f i) :
        (Cochain.rowDegree f i : ℝ) ≤ Cochain.supportCard f)
      (Nat.cast_nonneg (Cochain.rowDegree f i)))
  simp only [← pow_two, ← Finset.sum_mul, sum_rowDegree] at h
  nlinarith

theorem sum_symmetric_pairs (F : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, F j i = F i j) (hdiag : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) = 2 * ∑ e : Edge n, F e.val.1 e.val.2 := by
  let a : Fin n → Fin n → ℝ := fun i j => if i < j then F i j else 0
  have hentry (i j : Fin n) : F i j = a i j + a j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [a, h, not_lt_of_gt h]
    · subst j
      simp [a, hdiag]
    · simp [a, h, not_lt_of_gt h, hsym]
  have hedge : (∑ e : Edge n, F e.val.1 e.val.2) = ∑ i, ∑ j, a i j := by
    have h := Finset.sum_subtype (F := inferInstance)
      (p := fun e : Fin n × Fin n => e.1 < e.2)
      (Finset.univ.filter fun e => e.1 < e.2) (by simp) (fun e => F e.1 e.2)
    calc
      _ = ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2), F e.1 e.2 := h.symm
      _ = _ := by rw [Finset.sum_filter, Fintype.sum_prod_type]
  calc
    (∑ i, ∑ j, F i j) = (∑ i, ∑ j, a i j) + (∑ i, ∑ j, a j i) := by
      simp_rw [hentry, Finset.sum_add_distrib]
    _ = 2 * ∑ e : Edge n, F e.val.1 e.val.2 := by
      rw [Finset.sum_comm (f := fun i j => a j i), hedge]
      ring

/-- Number of vertices where the two outgoing label rows differ. -/
def pairDifference (f : Cochain n G) (i j : Fin n) : ℝ :=
  ∑ k, if f i k ≠ f j k then 1 else 0

def zeroPairDifference (f : Cochain n G) (i j : Fin n) : ℝ :=
  if f i j = 0 then pairDifference f i j else 0

def zeroDefectSum (f : Cochain n G) : ℝ :=
  ∑ e : {e : Edge n // f e.val.1 e.val.2 = 0}, pairDifference f e.val.val.1 e.val.val.2

theorem pairDifference_nonneg (f : Cochain n G) (i j : Fin n) :
    0 ≤ pairDifference f i j := by
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem pairDifference_symm (f : Cochain n G) (i j : Fin n) :
    pairDifference f j i = pairDifference f i j := by
  simp only [pairDifference, ne_comm]

theorem pairDifference_self (f : Cochain n G) (i : Fin n) : pairDifference f i i = 0 := by
  simp [pairDifference]

theorem pairDifference_le_degrees (f : Cochain n G) (i j : Fin n) :
    pairDifference f i j ≤ (Cochain.rowDegree f i : ℝ) + Cochain.rowDegree f j := by
  rw [rowDegree_eq_sum, rowDegree_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  dsimp only [supportAdjacency]
  by_cases hi : f i k = 0 <;> by_cases hj : f j k = 0 <;>
    by_cases he : f i k = f j k <;> simp_all

theorem pairDifference_le_two_support (f : Cochain n G) (i j : Fin n) :
    pairDifference f i j ≤ 2*(Cochain.supportCard f : ℝ) := by
  have hi : (Cochain.rowDegree f i : ℝ) ≤ Cochain.supportCard f :=
    Nat.cast_le.mpr (rowDegree_le_supportCard f i)
  have hj : (Cochain.rowDegree f j : ℝ) ≤ Cochain.supportCard f :=
    Nat.cast_le.mpr (rowDegree_le_supportCard f j)
  linarith [pairDifference_le_degrees f i j]

theorem sum_zeroPairDifference (f : Cochain n G) :
    (∑ i, ∑ j, zeroPairDifference f i j) = 2 * zeroDefectSum f := by
  rw [sum_symmetric_pairs _ (by
    intro i j
    simp only [zeroPairDifference, Cochain.apply_reverse f i j, neg_eq_zero,
      pairDifference_symm]) (by intro i; simp [zeroPairDifference, pairDifference_self])]
  congr 1
  have h := Finset.sum_subtype (F := inferInstance)
    (p := fun e : Edge n => f e.val.1 e.val.2 = 0)
    (Finset.univ.filter fun e : Edge n => f e.val.1 e.val.2 = 0)
    (by simp) (fun e => pairDifference f e.val.1 e.val.2)
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e : Edge n => f e.val.1 e.val.2 = 0),
        pairDifference f e.val.1 e.val.2 := by rw [Finset.sum_filter]; rfl
    _ = zeroDefectSum f := h

theorem zeroPairDifference_le_degrees (f : Cochain n G) (i j : Fin n) :
    zeroPairDifference f i j ≤ (Cochain.rowDegree f i : ℝ) + Cochain.rowDegree f j := by
  unfold zeroPairDifference
  split_ifs
  · exact pairDifference_le_degrees f i j
  · positivity

theorem zeroPairDifference_ge (f : Cochain n G) (i j : Fin n) :
    (Cochain.rowDegree f i : ℝ) + Cochain.rowDegree f j -
      2 * (∑ k, supportAdjacency f i k * supportAdjacency f j k) -
      supportAdjacency f i j *
        ((Cochain.rowDegree f i : ℝ) + Cochain.rowDegree f j) ≤
      zeroPairDifference f i j := by
  have hentry (k : Fin n) : supportAdjacency f i k + supportAdjacency f j k -
      2 * (supportAdjacency f i k * supportAdjacency f j k) -
      supportAdjacency f i j * (supportAdjacency f i k + supportAdjacency f j k) ≤
        if f i j = 0 then (if f i k ≠ f j k then 1 else 0) else 0 := by
    by_cases hij : f i j = 0 <;> by_cases hi : f i k = 0 <;>
      by_cases hj : f j k = 0 <;> by_cases he : f i k = f j k <;>
      simp_all [supportAdjacency]
    norm_num
  have h := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hentry k)
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← rowDegree_eq_sum, Finset.sum_ite_irrel, pairDifference,
    zeroPairDifference, Finset.sum_const_zero] using h

theorem supportAdjacency_symm (f : Cochain n G) (i j : Fin n) :
    supportAdjacency f j i = supportAdjacency f i j := by
  simp [supportAdjacency, Cochain.apply_reverse f i j]

theorem sum_supportAdjacency_col (f : Cochain n G) (j : Fin n) :
    (∑ i, supportAdjacency f i j) = (Cochain.rowDegree f j : ℝ) := by
  simp_rw [supportAdjacency_symm f j]
  exact (rowDegree_eq_sum f j).symm

theorem sum_common_neighbors (f : Cochain n G) :
    (∑ i, ∑ j, ∑ k, supportAdjacency f i k * supportAdjacency f j k) =
      ∑ k, (Cochain.rowDegree f k : ℝ)^2 := by
  calc
    _ = ∑ i, ∑ k, supportAdjacency f i k * (∑ j, supportAdjacency f j k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ k, (∑ i, supportAdjacency f i k) * (∑ j, supportAdjacency f j k) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [sum_supportAdjacency_col, pow_two]

theorem sum_adjacency_degree_pair (f : Cochain n G) :
    (∑ i, ∑ j, supportAdjacency f i j *
      ((Cochain.rowDegree f i : ℝ) + Cochain.rowDegree f j)) =
        2 * ∑ i, (Cochain.rowDegree f i : ℝ)^2 := by
  simp only [mul_add, Finset.sum_add_distrib]
  have hleft : (∑ i, ∑ j, supportAdjacency f i j * (Cochain.rowDegree f i : ℝ)) =
      ∑ i, (Cochain.rowDegree f i : ℝ)^2 := by
    simp only [← Finset.sum_mul, ← rowDegree_eq_sum, pow_two]
  have hright : (∑ i, ∑ j, supportAdjacency f i j * (Cochain.rowDegree f j : ℝ)) =
      ∑ j, (Cochain.rowDegree f j : ℝ)^2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_supportAdjacency_col, pow_two]
  rw [hleft, hright]
  ring

theorem sum_degree_pair (f : Cochain n G) :
    (∑ i : Fin n, ∑ j : Fin n,
      ((Cochain.rowDegree f i : ℝ) + Cochain.rowDegree f j)) =
        4 * (n : ℝ) * Cochain.supportCard f := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_rowDegree]
  ring

theorem zeroDefectSum_le (f : Cochain n G) :
    zeroDefectSum f ≤ 2 * (n : ℝ) * Cochain.supportCard f := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => zeroPairDifference_le_degrees f i j))
  rw [sum_zeroPairDifference, sum_degree_pair] at h
  linarith

theorem zeroDefectSum_ge (f : Cochain n G) :
    2 * (n : ℝ) * Cochain.supportCard f - 4 * (Cochain.supportCard f : ℝ)^2 ≤
      zeroDefectSum f := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => zeroPairDifference_ge f i j))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [sum_degree_pair, sum_common_neighbors, sum_adjacency_degree_pair,
    sum_zeroPairDifference] at h
  linarith [sum_rowDegree_sq_le f]

theorem pairDifference_eq_degree_defect (f : Cochain (n+1) G) (e : Edge (n+1))
    (he : f e.val.1 e.val.2 = 0) :
    (BoundaryMatrices.triangleDegree (CochainClass.mk f).allowedTriangles e : ℝ) + 2 =
      ((n : ℝ)+1) - pairDifference f e.val.1 e.val.2 := by
  have hij : e.val.1 ≠ e.val.2 := ne_of_lt e.property
  have hentry (k : Fin (n+1)) :
      (if k ≠ e.val.1 ∧ k ≠ e.val.2 then
        (if Cochain.curl f e.val.1 e.val.2 k = 0 then (1 : ℝ) else 0) else 0) +
      (if f e.val.1 k ≠ f e.val.2 k then (1 : ℝ) else 0) =
      1 - (if k = e.val.1 then (1 : ℝ) else 0) -
        (if k = e.val.2 then (1 : ℝ) else 0) := by
    by_cases hki : k = e.val.1
    · subst k
      simp [he, Cochain.apply_reverse f e.val.1 e.val.2, hij]
    · by_cases hkj : k = e.val.2
      · subst k
        simp [he, hij.symm]
      · by_cases h : f e.val.1 k = f e.val.2 k
        · simp [hki, hkj, Cochain.curl, he, h]
        · have hr : f e.val.2 k ≠ f e.val.1 k := Ne.symm h
          simp [hki, hkj, Cochain.curl, he, sub_eq_zero, h, hr]
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hentry k)
  rw [Finset.sum_add_distrib, ← BoundaryMatrices.allowedDegree_third_vertex] at hsum
  change _ + pairDifference f e.val.1 e.val.2 = _ at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Nat.cast_add, Nat.cast_one] at hsum
  linarith

end Hypertrees.SupportProjection
