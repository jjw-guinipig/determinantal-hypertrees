import Hypertrees.CoefficientAllFixedDegree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential

/-!
# The exponential bound from actual face components

Every family is recovered uniquely from its edge-connected components, and
the exact coefficient weight is their product. Dropping disjointness of these
components bounds the truncated coefficient sum by the exponential of the
truncated connected contribution. The cutoff in the final inequality is an
arbitrary integer, so this step also applies to growing cutoffs.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem componentFamily_edges_disjoint (S : Finset (Triangle n))
    (C D : (faceGraph S).ConnectedComponent) (hCD : C ≠ D) :
    Disjoint (familyEdges (componentFamily S C)) (familyEdges (componentFamily S D)) := by
  apply Finset.disjoint_left.mpr
  intro e heC heD
  obtain ⟨t,ht,hte⟩ := (mem_familyEdges _ e).mp heC
  obtain ⟨u,hu,hue⟩ := (mem_familyEdges _ e).mp heD
  obtain ⟨a,rfl⟩ := (mem_componentFamily S C t).mp ht
  obtain ⟨b,rfl⟩ := (mem_componentFamily S D u).mp hu
  have ha : (faceGraph S).connectedComponentMk a.val = C := a.property
  have hb : (faceGraph S).connectedComponentMk b.val = D := b.property
  have hab : (faceGraph S).connectedComponentMk a.val =
      (faceGraph S).connectedComponentMk b.val := by
    by_cases heq : a.val = b.val
    · exact congrArg (faceGraph S).connectedComponentMk heq
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (faceGraph S).Adj a.val b.val from ⟨heq,e,hte,hue⟩)
  exact hCD (ha.symm.trans (hab.trans hb))

/-- The finite set of original triangle families making up the actual components. -/
def componentFamilies (S : Finset (Triangle n)) : Finset (Finset (Triangle n)) :=
  Finset.univ.image (componentFamily S)

theorem mem_componentFamilies (S A : Finset (Triangle n)) :
    A ∈ componentFamilies S ↔ ∃ C : (faceGraph S).ConnectedComponent, componentFamily S C = A := by
  simp [componentFamilies]

theorem componentFamilies_pairwise (S : Finset (Triangle n)) :
    (componentFamilies S : Set (Finset (Triangle n))).Pairwise
      (fun A B => Disjoint (familyEdges A) (familyEdges B)) := by
  intro A hA B hB hAB
  obtain ⟨C,rfl⟩ := (mem_componentFamilies S A).mp hA
  obtain ⟨D,rfl⟩ := (mem_componentFamilies S B).mp hB
  exact componentFamily_edges_disjoint S C D (fun h => hAB (h ▸ rfl))

theorem biUnion_componentFamilies (S : Finset (Triangle n)) :
    (componentFamilies S).biUnion id = S := by
  ext t
  constructor
  · intro ht
    obtain ⟨A,hA,htA⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨C,rfl⟩ := (mem_componentFamilies S A).mp hA
    exact componentFamily_subset S C htA
  · intro ht
    let a : S := ⟨t,ht⟩
    let C := (faceGraph S).connectedComponentMk a
    refine Finset.mem_biUnion.mpr ⟨componentFamily S C,?_,?_⟩
    · exact (mem_componentFamilies S _).mpr ⟨C,rfl⟩
    · exact (mem_componentFamily S C t).mpr
        ⟨⟨a,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,rfl⟩

theorem componentFamilies_injective : Function.Injective
    (componentFamilies : Finset (Triangle n) → Finset (Finset (Triangle n))) := by
  intro S T h
  rw [← biUnion_componentFamilies S,← biUnion_componentFamilies T,h]

theorem familyWeight_biUnion (A : Finset (Finset (Triangle n)))
    (hA : (A : Set (Finset (Triangle n))).Pairwise
      (fun S T => Disjoint (familyEdges S) (familyEdges T))) :
    familyWeight (G := G) (A.biUnion id) = ∏ S ∈ A, familyWeight (G := G) S := by
  revert hA
  induction A using Finset.induction_on with
  | empty => intro _; simp
  | @insert S A hSA ih =>
    intro hA
    have hpair : (A : Set (Finset (Triangle n))).Pairwise
        (fun S T => Disjoint (familyEdges S) (familyEdges T)) := by
      intro B hB C hC hBC
      exact hA (Finset.mem_insert_of_mem hB) (Finset.mem_insert_of_mem hC) hBC
    have hd : Disjoint (familyEdges S) (familyEdges (A.biUnion id)) := by
      apply Finset.disjoint_left.mpr
      intro e heS heA
      obtain ⟨t,ht,hte⟩ := (mem_familyEdges _ e).mp heA
      obtain ⟨B,hB,htB⟩ := Finset.mem_biUnion.mp ht
      have hSB : S ≠ B := fun h => hSA (h.symm ▸ hB)
      exact Finset.disjoint_left.mp
        (hA (Finset.mem_insert_self S A) (Finset.mem_insert_of_mem hB) hSB)
        heS ((mem_familyEdges B e).mpr ⟨t,htB,hte⟩)
    rw [Finset.biUnion_insert,id_eq,Finset.prod_insert hSA,familyWeight_union S _ hd,ih hpair]

theorem familyWeight_eq_prod_components (S : Finset (Triangle n)) :
    familyWeight (G := G) S = ∏ A ∈ componentFamilies S, familyWeight (G := G) A := by
  rw [← familyWeight_biUnion (componentFamilies S) (componentFamilies_pairwise S),
    biUnion_componentFamilies]

def familiesLE (n K : ℕ) : Finset (Finset (Triangle n)) :=
  Finset.univ.filter fun S => S.card ≤ K

def connectedFamiliesLE (n K : ℕ) : Finset (Finset (Triangle n)) :=
  Finset.univ.filter fun S => (faceGraph S).Connected ∧ S.card ≤ K

theorem components_subset_connectedFamiliesLE (K : ℕ) (S : Finset (Triangle n))
    (hS : S ∈ familiesLE n K) : componentFamilies S ⊆ connectedFamiliesLE n K := by
  intro A hA
  obtain ⟨C,rfl⟩ := (mem_componentFamilies S A).mp hA
  have hcard : S.card ≤ K := (Finset.mem_filter.mp hS).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,componentFamily_connected S C,
    (Finset.card_le_card (componentFamily_subset S C)).trans hcard⟩

/-- The hard-core component constraint can be dropped because all exact weights are nonnegative. -/
theorem sum_familyWeight_le_exp_connected (K : ℕ) :
    (∑ S ∈ familiesLE n K, familyWeight (G := G) S) ≤
      Real.exp (∑ S ∈ connectedFamiliesLE n K, familyWeight (G := G) S) := by
  calc
    _ = ∑ S ∈ familiesLE n K, ∏ A ∈ componentFamilies S, familyWeight (G := G) A := by
      apply Finset.sum_congr rfl
      intro S _
      exact familyWeight_eq_prod_components S
    _ = ∑ C ∈ (familiesLE n K).image componentFamilies, ∏ A ∈ C, familyWeight (G := G) A := by
      rw [Finset.sum_image]
      intro S _ T _ hST
      exact componentFamilies_injective hST
    _ ≤ ∑ C ∈ (connectedFamiliesLE n K).powerset, ∏ A ∈ C, familyWeight (G := G) A := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro C hC
        obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hC
        exact Finset.mem_powerset.mpr (components_subset_connectedFamiliesLE K S hS)
      · intro C _ _
        exact Finset.prod_nonneg fun A _ => familyWeight_nonneg A
    _ = ∏ A ∈ connectedFamiliesLE n K, (1 + familyWeight (G := G) A) :=
      (Finset.prod_one_add _).symm
    _ ≤ _ := Real.prod_one_add_le_exp_sum _ (fun A => familyWeight_nonneg A)

theorem expected_coefficient_sum_eq_familiesLE (K : ℕ) :
    (∑ k ∈ Finset.range (K+1), (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k)) =
      ∑ S ∈ familiesLE n K, familyWeight (G := G) S := by
  simp_rw [expected_coefficient_eq_sum_familyWeight]
  have hf (k : ℕ) :
      (Finset.univ : Finset (Triangle n)).powersetCard k =
        Finset.univ.filter (fun S : Finset (Triangle n) => S.card = k) := by
    ext S
    simp
  simp_rw [hf]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  ext S
  simp [familiesLE,Finset.mem_range]

theorem connectedCoefficient_eq_filter (k : ℕ) :
    connectedCoefficient n k G =
      ∑ S ∈ (Finset.univ : Finset (Finset (Triangle n))).filter
        (fun S => (faceGraph S).Connected ∧ S.card = k), familyWeight (G := G) S := by
  unfold connectedCoefficient
  apply Finset.sum_subset
  · intro S hS
    obtain ⟨hcard,hconn,_⟩ := (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hconn,hcard⟩
  · intro S hS hnot
    obtain ⟨hconn,hcard⟩ := (Finset.mem_filter.mp hS).2
    by_contra hnz
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcard,hconn,hnz⟩)

theorem connected_sum_eq_connectedFamiliesLE (K : ℕ) :
    (∑ k ∈ Finset.range (K+1), connectedCoefficient n k G) =
      ∑ S ∈ connectedFamiliesLE n K, familyWeight (G := G) S := by
  simp_rw [connectedCoefficient_eq_filter]
  have hf (k : ℕ) :
      (Finset.univ : Finset (Finset (Triangle n))).filter
        (fun S => (faceGraph S).Connected ∧ S.card = k) =
      ((Finset.univ : Finset (Finset (Triangle n))).filter
        (fun S => (faceGraph S).Connected)).filter (fun S => S.card = k) := by
    ext S
    simp
  simp_rw [hf]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  ext S
  simp [connectedFamiliesLE,Finset.mem_range]

/-- The exponential component bound, valid for every finite degree cutoff. -/
theorem sum_expected_coefficients_le_exp_connected (K : ℕ) :
    (∑ k ∈ Finset.range (K+1), (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k)) ≤
      Real.exp (∑ k ∈ Finset.range (K+1), connectedCoefficient n k G) := by
  rw [expected_coefficient_sum_eq_familiesLE,connected_sum_eq_connectedFamiliesLE]
  exact sum_familyWeight_le_exp_connected K

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.familyWeight_eq_prod_components
#print axioms Hypertrees.CochainCoefficients.sum_expected_coefficients_le_exp_connected
