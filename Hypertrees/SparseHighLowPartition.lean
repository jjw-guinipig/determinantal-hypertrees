import Hypertrees.SparseHighLowData
import Hypertrees.SupportPaddingCounts

/-!
# Exact coordinates for the high/low partition

A cochain is determined by its two restrictions and the high-to-low row
labels. The decomposition is an actual equivalence, so later summation over
these data requires no independence or counting assumption.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseHighLow

open Cochain SupportProjection

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def partitionVertices (H : Finset (Fin n)) :
    (Fin H.card ⊕ Fin (lowVertices H).card) ≃ Fin n :=
  (Equiv.sumCongr (H.orderIsoOfFin rfl).toEquiv
    (((lowVertices H).orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight (fun i => by simp only [lowVertices,Finset.mem_compl])))).trans
        (Equiv.sumCompl (fun i => i ∈ H))

@[simp] theorem partitionVertices_inl (H : Finset (Fin n)) (i : Fin H.card) :
    partitionVertices H (.inl i) = orderedVertices H i := rfl

@[simp] theorem partitionVertices_inr (H : Finset (Fin n)) (i : Fin (lowVertices H).card) :
    partitionVertices H (.inr i) = orderedVertices (lowVertices H) i := rfl

@[simp] theorem partitionVertices_symm_high (H : Finset (Fin n)) (i : Fin H.card) :
    (partitionVertices H).symm (orderedVertices H i) = .inl i :=
  (partitionVertices H).symm_apply_apply (.inl i)

@[simp] theorem partitionVertices_symm_low (H : Finset (Fin n)) (i : Fin (lowVertices H).card) :
    (partitionVertices H).symm (orderedVertices (lowVertices H) i) = .inr i :=
  (partitionVertices H).symm_apply_apply (.inr i)

theorem sum_partitionVertices (H : Finset (Fin n)) {R : Type*} [AddCommMonoid R]
    (F : Fin n → R) :
    (∑ i : Fin n, F i) = (∑ i : Fin H.card, F (orderedVertices H i)) +
      ∑ i : Fin (lowVertices H).card, F (orderedVertices (lowVertices H) i) := by
  simpa only [Fintype.sum_sum_type,partitionVertices_inl,partitionVertices_inr] using
    ((partitionVertices H).sum_comp F).symm

theorem prod_partitionVertices (H : Finset (Fin n)) {R : Type*} [CommMonoid R]
    (F : Fin n → R) :
    (∏ i : Fin n, F i) = (∏ i : Fin H.card, F (orderedVertices H i)) *
      ∏ i : Fin (lowVertices H).card, F (orderedVertices (lowVertices H) i) := by
  simpa only [Fintype.prod_sum_type,partitionVertices_inl,partitionVertices_inr] using
    ((partitionVertices H).prod_comp F).symm

def crossLabels (f : Cochain n G) (H : Finset (Fin n))
    (i : Fin H.card) (u : Fin (lowVertices H).card) : G :=
  f (orderedVertices H i) (orderedVertices (lowVertices H) u)

def blockValue {h m : ℕ} (fH : Cochain h G) (x : Fin h → Fin m → G) (fO : Cochain m G) :
    (Fin h ⊕ Fin m) → (Fin h ⊕ Fin m) → G
  | .inl i,.inl j => fH i j
  | .inl i,.inr u => x i u
  | .inr u,.inl i => -x i u
  | .inr u,.inr v => fO u v

theorem blockValue_self {h m : ℕ} (fH : Cochain h G) (x : Fin h → Fin m → G)
    (fO : Cochain m G) (i : Fin h ⊕ Fin m) : blockValue fH x fO i i = 0 := by
  cases i <;> simp [blockValue]

theorem blockValue_reverse {h m : ℕ} (fH : Cochain h G) (x : Fin h → Fin m → G)
    (fO : Cochain m G) (i j : Fin h ⊕ Fin m) :
    blockValue fH x fO j i = -blockValue fH x fO i j := by
  cases i <;> cases j
  · exact fH.skew _ _
  · rfl
  · simp only [blockValue,neg_neg]
  · exact fO.skew _ _

def recombine (H : Finset (Fin n)) (fH : Cochain H.card G)
    (x : Fin H.card → Fin (lowVertices H).card → G) (fO : Cochain (lowVertices H).card G) :
    Cochain n G where
  val i j := blockValue fH x fO ((partitionVertices H).symm i) ((partitionVertices H).symm j)
  diagonal i := blockValue_self _ _ _ _
  skew i j := blockValue_reverse _ _ _ _ _

@[simp] theorem recombine_high (H : Finset (Fin n)) (fH : Cochain H.card G)
    (x : Fin H.card → Fin (lowVertices H).card → G) (fO : Cochain (lowVertices H).card G)
    (i j : Fin H.card) :
    recombine H fH x fO (orderedVertices H i) (orderedVertices H j) = fH i j := by
  simp only [recombine,partitionVertices_symm_high,blockValue]

@[simp] theorem recombine_low (H : Finset (Fin n)) (fH : Cochain H.card G)
    (x : Fin H.card → Fin (lowVertices H).card → G) (fO : Cochain (lowVertices H).card G)
    (i j : Fin (lowVertices H).card) :
    recombine H fH x fO (orderedVertices (lowVertices H) i) (orderedVertices (lowVertices H) j) =
      fO i j := by
  simp only [recombine,partitionVertices_symm_low,blockValue]

@[simp] theorem recombine_cross (H : Finset (Fin n)) (fH : Cochain H.card G)
    (x : Fin H.card → Fin (lowVertices H).card → G) (fO : Cochain (lowVertices H).card G)
    (i : Fin H.card) (j : Fin (lowVertices H).card) :
    recombine H fH x fO (orderedVertices H i) (orderedVertices (lowVertices H) j) = x i j := by
  simp only [recombine,partitionVertices_symm_high,partitionVertices_symm_low,blockValue]

theorem recombine_restrictions (f : Cochain n G) (H : Finset (Fin n)) :
    recombine H (restrictTo f H) (crossLabels f H) (restrictTo f (lowVertices H)) = f := by
  ext i j
  obtain ⟨i,rfl⟩ := (partitionVertices H).surjective i
  obtain ⟨j,rfl⟩ := (partitionVertices H).surjective j
  cases i <;> cases j
  · simp only [partitionVertices_inl,recombine_high,restrictTo_apply]
  · simp only [partitionVertices_inl,partitionVertices_inr,recombine_cross,crossLabels]
  · rw [Cochain.apply_reverse]
    simp only [partitionVertices_inl,partitionVertices_inr,recombine_cross,crossLabels]
    exact (Cochain.apply_reverse f _ _).symm
  · simp only [partitionVertices_inr,recombine_low,restrictTo_apply]

/-- Exact block coordinates for every cochain. -/
def cochainPartitionEquiv (H : Finset (Fin n)) :
    Cochain n G ≃ Cochain H.card G ×
      (Fin H.card → Fin (lowVertices H).card → G) × Cochain (lowVertices H).card G where
  toFun f := (restrictTo f H,crossLabels f H,restrictTo f (lowVertices H))
  invFun a := recombine H a.1 a.2.1 a.2.2
  left_inv f := recombine_restrictions f H
  right_inv a := by
    apply Prod.ext
    · ext i j
      exact recombine_high H a.1 a.2.1 a.2.2 i j
    · apply Prod.ext
      · funext i j
        exact recombine_cross H a.1 a.2.1 a.2.2 i j
      · ext i j
        exact recombine_low H a.1 a.2.1 a.2.2 i j

theorem sum_cochain_partition (H : Finset (Fin n)) (W : Cochain n G → ℝ) :
    (∑ f : Cochain n G, W f) =
      ∑ fH : Cochain H.card G, ∑ x : Fin H.card → Fin (lowVertices H).card → G,
        ∑ fO : Cochain (lowVertices H).card G, W (recombine H fH x fO) := by
  simpa only [Fintype.sum_prod_type,cochainPartitionEquiv,Equiv.coe_fn_symm_mk] using
    (((cochainPartitionEquiv (G := G) H).symm).sum_comp W).symm

end Hypertrees.SparseHighLow
