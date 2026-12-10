import Hypertrees.SparseHighLowPartition
import Hypertrees.SparseRowTypes
import Hypertrees.SparseForestEstimate

/-!
# Forbidden incidences on low zero edges

The zero-edge loss is split exactly into the restricted cochain's loss and
the unequal high-row pairs. Bounded low degree controls the quadratic error
by the degree cutoff times the support size, rather than by its square.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseHighLow

open Cochain SupportGram SupportProjection SparsePlacementKernel

variable {n h m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def rowDiagonal (x : Fin h → Fin m → G) (e : Edge m) (c : G) : ℝ :=
  ∑ i : Fin h, if x i e.val.2-x i e.val.1 = c then 1 else 0

def crossMismatch (x : Fin h → Fin m → G) (e : Edge m) : ℝ :=
  ∑ i : Fin h, if x i e.val.1 ≠ x i e.val.2 then 1 else 0

def crossMass (x : Fin h → Fin m → G) : ℝ := ∑ e : Edge m, crossMismatch x e

theorem rowDiagonal_nonneg (x : Fin h → Fin m → G) (e : Edge m) (c : G) :
    0 ≤ rowDiagonal x e c := by
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem crossMismatch_nonneg (x : Fin h → Fin m → G) (e : Edge m) :
    0 ≤ crossMismatch x e := by
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem crossMismatch_le (x : Fin h → Fin m → G) (e : Edge m) :
    crossMismatch x e ≤ h := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin h)))
    (fun i _ => show (if x i e.val.1 ≠ x i e.val.2 then (1 : ℝ) else 0) ≤ 1 by
      split_ifs <;> norm_num)
  simpa only [crossMismatch,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using hs

theorem diagonalMass_rowDiagonal (x : Fin h → Fin m → G) :
    diagonalMass (rowDiagonal x) = crossMass x := by
  unfold diagonalMass crossMass rowDiagonal crossMismatch
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : x i e.val.2-x i e.val.1 = 0
  · have heq : x i e.val.1 = x i e.val.2 := (sub_eq_zero.mp hz).symm
    simp [hz,heq]
  · have heq : x i e.val.1 ≠ x i e.val.2 := fun heq => hz (sub_eq_zero.mpr heq.symm)
    simp [hz,heq]

theorem boundaryDiagonal_eq_rowDiagonal (f : Cochain n G) (H : Finset (Fin n)) :
    boundaryDiagonal f H = rowDiagonal (crossLabels f H) := by
  funext e c
  have he := (H.orderIsoOfFin rfl).toEquiv.sum_comp
    (fun i : H => if f i.val (orderedVertices (lowVertices H) e.val.2)-
      f i.val (orderedVertices (lowVertices H) e.val.1)=c then (1 : ℝ) else 0)
  have hs := Finset.sum_coe_sort H
    (fun i => if f i (orderedVertices (lowVertices H) e.val.2)-
      f i (orderedVertices (lowVertices H) e.val.1)=c then (1 : ℝ) else 0)
  have he' := he.trans hs
  simp only [boundaryDiagonal,rowDiagonal,crossLabels,orderedVertices,
    Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact he'.symm

theorem rowUnequal_sum_eq_two_crossMass (x : Fin h → Fin m → G) :
    (∑ i : Fin h, (SparseRowTypes.unequalCount (x i) : ℝ)) = 2*crossMass x := by
  have hrow (i : Fin h) : (SparseRowTypes.unequalCount (x i) : ℝ) =
      2 * ∑ e : Edge m, if x i e.val.1 ≠ x i e.val.2 then 1 else 0 := by
    simp only [SparseRowTypes.unequalCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_symmetric_pairs
    · intro u v; simp only [ne_comm]
    · intro u; simp
  simp_rw [hrow]
  rw [← Finset.mul_sum,Finset.sum_comm]
  rfl

def lowDefectSum (f : Cochain n G) (H : Finset (Fin n)) : ℝ :=
  ∑ e : {e : Edge (lowVertices H).card // restrictTo f (lowVertices H) e.val.1 e.val.2 = 0},
    pairDifference f (orderedVertices (lowVertices H) e.val.val.1)
      (orderedVertices (lowVertices H) e.val.val.2)

theorem pairDifference_partition (f : Cochain n G) (H : Finset (Fin n))
    (u v : Fin (lowVertices H).card) :
    pairDifference f (orderedVertices (lowVertices H) u) (orderedVertices (lowVertices H) v) =
      pairDifference (restrictTo f (lowVertices H)) u v +
        ∑ i : Fin H.card, if crossLabels f H i u ≠ crossLabels f H i v then 1 else 0 := by
  unfold pairDifference
  rw [sum_partitionVertices H]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [crossLabels,Cochain.apply_reverse f (orderedVertices H i),ne_eq,neg_inj]

theorem lowDefectSum_eq (f : Cochain n G) (H : Finset (Fin n)) :
    lowDefectSum f H = zeroDefectSum (restrictTo f (lowVertices H)) +
      ∑ e : {e : Edge (lowVertices H).card // restrictTo f (lowVertices H) e.val.1 e.val.2 = 0},
        crossMismatch (crossLabels f H) e.val := by
  unfold lowDefectSum
  simp_rw [pairDifference_partition,Finset.sum_add_distrib]
  rfl

theorem zero_crossMismatch_ge (g : Cochain m G) (x : Fin h → Fin m → G) :
    crossMass x - (h : ℝ)*supportCard g ≤
      ∑ e : {e : Edge m // g e.val.1 e.val.2 = 0}, crossMismatch x e.val := by
  have he := Fintype.sum_subtype_add_sum_subtype
    (fun e : Edge m => g e.val.1 e.val.2 = 0) (crossMismatch x)
  change (∑ e : {e : Edge m // g e.val.1 e.val.2 = 0}, crossMismatch x e.val) +
    (∑ e : SupportEdge g, crossMismatch x e.val) = crossMass x at he
  have hle := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset (SupportEdge g))) =>
    crossMismatch_le x e.val)
  simp only [Finset.sum_const,Finset.card_univ,SupportSplit.card_supportEdge,nsmul_eq_mul] at hle
  nlinarith only [he,hle]

/-- The low-degree refinement of the zero-edge incidence estimate. -/
theorem zeroDefectSum_ge_degree (g : Cochain m G) {D : ℝ}
    (hdeg : ∀ i, (rowDegree g i : ℝ) ≤ D) :
    2*(m : ℝ)*supportCard g - 4*D*supportCard g ≤ zeroDefectSum g := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => zeroPairDifference_ge g i j))
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at h
  rw [sum_degree_pair,sum_common_neighbors,sum_adjacency_degree_pair,sum_zeroPairDifference] at h
  have hsq := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hdeg i) (Nat.cast_nonneg (rowDegree g i)))
  simp only [← pow_two,← Finset.mul_sum,SupportProjection.sum_rowDegree] at hsq
  nlinarith only [h,hsq]

theorem lowDefectSum_ge (f : Cochain n G) (H : Finset (Fin n)) {D : ℝ}
    (hdeg : ∀ i, (rowDegree (restrictTo f (lowVertices H)) i : ℝ) ≤ D) :
    2*((lowVertices H).card : ℝ)*supportCard (restrictTo f (lowVertices H)) +
      crossMass (crossLabels f H) -
        (4*D+(H.card : ℝ))*supportCard (restrictTo f (lowVertices H)) ≤ lowDefectSum f H := by
  rw [lowDefectSum_eq]
  have h₁ := zeroDefectSum_ge_degree (restrictTo f (lowVertices H)) hdeg
  have h₂ := zero_crossMismatch_ge (restrictTo f (lowVertices H)) (crossLabels f H)
  nlinarith only [h₁,h₂]

theorem lowDefectSum_ge_high (f : Cochain n G) (τ : ℝ) :
    let H := highVertices f τ
    let t : ℝ := supportCard (restrictTo f (lowVertices H))
    2*n*t + crossMass (crossLabels f H) - (3*(H.card : ℝ)+4*τ*n)*t ≤ lowDefectSum f H := by
  dsimp only
  have he : ((highVertices f τ).card : ℝ) + (lowVertices (highVertices f τ)).card = n :=
    by exact_mod_cast card_high_add_low (highVertices f τ)
  have h := lowDefectSum_ge f (highVertices f τ) (fun i => low_rowDegree_le f i)
  nlinarith only [he,h]

end Hypertrees.SparseHighLow
