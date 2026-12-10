import Hypertrees.CoefficientLeafDeletion
import Hypertrees.CoefficientFixedDegree
import Hypertrees.ConnectedSetCounting
import Hypertrees.FaceGraphDegree
import Hypertrees.TriangleEdgeBound
import Hypertrees.TriangleCounting

/-!
# The uniform count of connected coefficient families

A contributing family is encoded by a connected core and the deleted
triangles.  The core has at most `3k/2` edges; every deleted triangle is
supported on those same edges.  Plane-tree enumeration bounds the cores,
and the triangle edge bound controls the available deleted faces.
-/

open scoped BigOperators Classical
open SimpleGraph

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ}

def connectedCores (n k b : ℕ) : Finset (Finset (Triangle n)) :=
  (ConnectedSetCounting.connectedSets (ambientFaceGraph n) (k-b)).filter
    (fun A => 2 * (familyEdges A).card ≤ 3*k)

@[simp] theorem mem_connectedCores (n k b : ℕ) (A : Finset (Triangle n)) :
    A ∈ connectedCores n k b ↔
      A.card = k-b ∧ (faceGraph A).Connected ∧ 2*(familyEdges A).card ≤ 3*k := by
  simp only [connectedCores,Finset.mem_filter,ConnectedSetCounting.mem_connectedSets,
    ← faceGraph_eq_induce,and_assoc]

theorem card_connectedCores_le (n k b : ℕ) :
    (connectedCores n k b).card ≤ n^3 * (36*n)^(k-b-1) := by
  calc
    _ ≤ (ConnectedSetCounting.connectedSets (ambientFaceGraph n) (k-b)).card :=
      Finset.card_filter_le _ _
    _ ≤ Fintype.card (Triangle n) * (4*(9*n))^(k-b-1) :=
      ConnectedSetCounting.card_connectedSets_le _ _ ambientFaceGraph_degree_le _
    _ ≤ n^3 * (36*n)^(k-b-1) := by
      rw [card_triangle,show 4*(9*n) = 36*n by omega]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow n 3)

def extensions (A : Finset (Triangle n)) (b : ℕ) : Finset (Finset (Triangle n)) :=
  ((TriangleEdgeBound.triangles (familyEdges A)).powersetCard b).image (fun R => A ∪ R)

theorem card_extensions_le (A : Finset (Triangle n)) (b : ℕ) :
    (extensions A b).card ≤ (TriangleEdgeBound.triangles (familyEdges A)).card.choose b := by
  exact Finset.card_image_le.trans_eq (Finset.card_powersetCard _ _)

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem contributingConnected_subset_extensions (n k b : ℕ) (hb : b ≤ k/28) :
    contributingConnected n k G ⊆
      (connectedCores n k b).biUnion (fun A => extensions A b) := by
  intro S hS
  obtain ⟨hcard,hconn,hweight⟩ := (Finset.mem_filter.mp hS).2
  have hcount : assignmentCount (G := G) S ≠ 0 := by
    intro hz
    simp [familyWeight,hz] at hweight
  obtain ⟨R,hRS,hRcard,hcover,hconnA⟩ := exists_connected_deletion_of_card_le S
    hconn hcount b (by simpa only [hcard] using hb)
  let A := S \ R
  have hAcard : A.card = k-b := by
    rw [Finset.card_sdiff_of_subset hRS,hcard,hRcard]
  have hAedge : 2*(familyEdges A).card ≤ 3*k := by
    rw [hcover]
    simpa only [hcard] using twice_card_edges_le_three_card_faces S hcount
  have hAmem : A ∈ connectedCores n k b :=
    (mem_connectedCores n k b A).mpr ⟨hAcard,hconnA,hAedge⟩
  have hRtri : R ⊆ TriangleEdgeBound.triangles (familyEdges A) := by
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hcover]
    exact Finset.subset_biUnion_of_mem triangleEdges (hRS ht)
  have hunion : A ∪ R = S := Finset.sdiff_union_of_subset hRS
  apply Finset.mem_biUnion.mpr
  refine ⟨A,hAmem,Finset.mem_image.mpr ⟨R,?_,hunion⟩⟩
  exact Finset.mem_powersetCard.mpr ⟨hRtri,hRcard⟩

theorem card_contributingConnected_le_extension_sum (n k b : ℕ) (hb : b ≤ k/28) :
    (contributingConnected n k G).card ≤
      ∑ A ∈ connectedCores n k b,
        (TriangleEdgeBound.triangles (familyEdges A)).card.choose b := by
  calc
    _ ≤ ((connectedCores n k b).biUnion (fun A => extensions A b)).card :=
      Finset.card_le_card (contributingConnected_subset_extensions n k b hb)
    _ ≤ ∑ A ∈ connectedCores n k b, (extensions A b).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun A _ => card_extensions_le A b)

theorem core_triangle_count_le (n k b : ℕ) (A : Finset (Triangle n))
    (hA : A ∈ connectedCores n k b) :
    ((TriangleEdgeBound.triangles (familyEdges A)).card : ℝ) ≤
      (3*k : ℝ) * Real.sqrt (3*k : ℝ) := by
  have he : (2*(familyEdges A).card : ℝ) ≤ 3*k := by
    exact_mod_cast ((mem_connectedCores n k b A).mp hA).2.2
  exact (TriangleEdgeBound.card_triangles_le (familyEdges A)).trans
    (mul_le_mul he (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (by positivity))

theorem core_extension_count_le (n k b : ℕ) (A : Finset (Triangle n))
    (hA : A ∈ connectedCores n k b) :
    (((TriangleEdgeBound.triangles (familyEdges A)).card.choose b : ℕ) : ℝ) ≤
      ((3*k : ℝ) * Real.sqrt (3*k : ℝ))^b / b.factorial := by
  calc
    _ ≤ (((TriangleEdgeBound.triangles (familyEdges A)).card : ℝ)^b) / b.factorial :=
      Nat.choose_le_pow_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (core_triangle_count_le n k b A hA) b) (by positivity)

/-- The actual finite connected-family bound, uniform in `n` and `k`. -/
theorem card_contributingConnected_le_core_bound (n k b : ℕ) (hb : b ≤ k/28) :
    ((contributingConnected n k G).card : ℝ) ≤
      (n : ℝ)^3 * (36*n : ℝ)^(k-b-1) *
        (((3*k : ℝ) * Real.sqrt (3*k : ℝ))^b / b.factorial) := by
  calc
    _ ≤ ∑ A ∈ connectedCores n k b,
        (((TriangleEdgeBound.triangles (familyEdges A)).card.choose b : ℕ) : ℝ) := by
      exact_mod_cast card_contributingConnected_le_extension_sum (G := G) n k b hb
    _ ≤ ∑ _A ∈ connectedCores n k b,
        (((3*k : ℝ) * Real.sqrt (3*k : ℝ))^b / b.factorial) :=
      Finset.sum_le_sum (fun A hA => core_extension_count_le n k b A hA)
    _ = ((connectedCores n k b).card : ℝ) *
        (((3*k : ℝ) * Real.sqrt (3*k : ℝ))^b / b.factorial) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_connectedCores_le n k b) (by positivity)

/-- The coefficient estimate before its elementary scalar simplification. -/
theorem connectedCoefficient_le_core_bound (n k b : ℕ) (hb : b ≤ k/28) :
    connectedCoefficient n k G ≤
      (n : ℝ)^3 * (36*n : ℝ)^(k-b-1) *
        (((3*k : ℝ) * Real.sqrt (3*k : ℝ))^b / b.factorial) *
          (3*(Fintype.card G : ℝ)/n)^k := by
  calc
    _ ≤ ∑ _S ∈ contributingConnected n k G,
        (3*(Fintype.card G : ℝ)/n)^k := by
      apply Finset.sum_le_sum
      intro S hS
      have hcard : S.card = k := (Finset.mem_filter.mp hS).2.1
      simpa only [familyWeight,triangleGram,hcard] using coefficient_summand_le (G := G) S
    _ = ((contributingConnected n k G).card : ℝ) *
        (3*(Fintype.card G : ℝ)/n)^k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (card_contributingConnected_le_core_bound n k b hb) (by positivity)

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.connectedCoefficient_le_core_bound
