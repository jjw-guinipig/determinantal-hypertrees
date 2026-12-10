import Hypertrees.CoefficientComponents
import Hypertrees.CoefficientCycleRank
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Algebra.Order.Field

/-!
# Vanishing of each fixed-degree connected contribution

This is the fixed-degree estimate in the coefficient lemma. It counts actual
triangle families using their support vertices, rather than postulating a
bound for a scalar sequence. It does not assert a uniform estimate when the
degree grows with the vertex count.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ}

/-- Triangles all of whose vertices belong to a prescribed vertex set. -/
def trianglesOn (V : Finset (Fin n)) : Finset (Triangle n) :=
  Finset.univ.filter fun t => triangleVertices t ⊆ V

@[simp] theorem mem_trianglesOn (V : Finset (Fin n)) (t : Triangle n) :
    t ∈ trianglesOn V ↔ triangleVertices t ⊆ V := by simp [trianglesOn]

theorem card_trianglesOn_le_cube (V : Finset (Fin n)) :
    (trianglesOn V).card ≤ V.card ^ 3 := by
  let f : trianglesOn V → V × V × V := fun t =>
    ⟨⟨t.val.val.1,(mem_trianglesOn V t.val).mp t.property (by simp [triangleVertices])⟩,
     ⟨t.val.val.2.1,(mem_trianglesOn V t.val).mp t.property (by simp [triangleVertices])⟩,
     ⟨t.val.val.2.2,(mem_trianglesOn V t.val).mp t.property (by simp [triangleVertices])⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have h₁ := congrArg (fun x : V × V × V => x.1.val) hab
    have h₂ := congrArg (fun x : V × V × V => x.2.1.val) hab
    have h₃ := congrArg (fun x : V × V × V => x.2.2.val) hab
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  simpa only [Fintype.card_coe, Fintype.card_prod, pow_succ, pow_zero, mul_one,one_mul,
    Nat.mul_assoc] using Fintype.card_le_of_injective f hf

theorem subset_trianglesOn_familyVertices (S : Finset (Triangle n)) :
    S ⊆ trianglesOn (familyVertices S) := by
  intro t ht
  rw [mem_trianglesOn]
  exact Finset.subset_biUnion_of_mem triangleVertices ht

/-- All vertex sets of size at most `m`. -/
def smallVertexSets (n m : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun V => V.card ≤ m

theorem smallVertexSets_eq_biUnion (n m : ℕ) :
    smallVertexSets n m = (Finset.range (m+1)).biUnion fun k =>
      (Finset.univ : Finset (Fin n)).powersetCard k := by
  ext V
  simp only [smallVertexSets, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · intro h
    exact ⟨V.card,by omega,rfl⟩
  · rintro ⟨k,hk,hV⟩
    omega

theorem card_smallVertexSets_le (n m : ℕ) :
    (smallVertexSets n m).card ≤ (m+1) * (n+1)^m := by
  rw [smallVertexSets_eq_biUnion]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1),
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (m+1), n.choose k := by simp
    _ ≤ ∑ k ∈ Finset.range (m+1), (n+1)^m := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
      exact (Nat.choose_le_pow n k).trans
        ((Nat.pow_le_pow_left (Nat.le_succ n) k).trans (Nat.pow_le_pow_right (by omega) hkm))
    _ = _ := by simp

/-- Families with at most `m` support vertices. -/
def smallVertexFamilies (n m : ℕ) : Finset (Finset (Triangle n)) :=
  Finset.univ.filter fun S => (familyVertices S).card ≤ m

theorem card_smallVertexFamilies_le (n m : ℕ) :
    (smallVertexFamilies n m).card ≤ (m+1) * (n+1)^m * 2^(m^3) := by
  have hsub : smallVertexFamilies n m ⊆
      (smallVertexSets n m).biUnion fun V => (trianglesOn V).powerset := by
    intro S hS
    refine Finset.mem_biUnion.mpr ⟨familyVertices S,?_,?_⟩
    · simpa [smallVertexSets,smallVertexFamilies] using hS
    · exact Finset.mem_powerset.mpr (subset_trianglesOn_familyVertices S)
  calc
    _ ≤ ((smallVertexSets n m).biUnion fun V => (trianglesOn V).powerset).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ V ∈ smallVertexSets n m, (trianglesOn V).powerset.card := Finset.card_biUnion_le
    _ ≤ ∑ V ∈ smallVertexSets n m, 2^(m^3) := by
      apply Finset.sum_le_sum
      intro V hV
      rw [Finset.card_powerset]
      have hVm : V.card ≤ m := by simpa [smallVertexSets] using hV
      exact Nat.pow_le_pow_right (by omega)
        ((card_trianglesOn_le_cube V).trans (Nat.pow_le_pow_left hVm 3))
    _ = (smallVertexSets n m).card * 2^(m^3) := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_smallVertexSets_le n m)

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Connected families that actually contribute at degree `k`. -/
def contributingConnected (n k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    Finset (Finset (Triangle n)) :=
  Finset.univ.filter fun S => S.card = k ∧ (faceGraph S).Connected ∧ familyWeight (G := G) S ≠ 0

/-- The exact sum of the connected degree-`k` coefficient contributions. -/
def connectedCoefficient (n k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  ∑ S ∈ contributingConnected n k G, familyWeight (G := G) S

theorem contributingConnected_vertices (k : ℕ) (S : Finset (Triangle n))
    (hS : S ∈ contributingConnected n k G) :
    (familyVertices S).card ≤ 1 + k / 2 := by
  obtain ⟨hcard,hconn,hweight⟩ := by simpa [contributingConnected] using hS
  have hcount : assignmentCount (G := G) S ≠ 0 := by
    intro hzero
    simp [familyWeight,hzero] at hweight
  have hlin := nonzero_summand_boundary_independent (G := G) S hweight
  simpa only [hcard] using connected_contributing_vertices_le_half S hconn hcount hlin

theorem card_contributingConnected_le (n k : ℕ) :
    (contributingConnected n k G).card ≤
      (2+k/2) * (n+1)^(1+k/2) * 2^((1+k/2)^3) := by
  have hsub : contributingConnected n k G ⊆ smallVertexFamilies n (1+k/2) := by
    intro S hS
    simpa only [smallVertexFamilies,Finset.mem_filter,Finset.mem_univ,true_and]
      using contributingConnected_vertices k S hS
  have h := (Finset.card_le_card hsub).trans (card_smallVertexFamilies_le n (1+k/2))
  simpa only [Nat.add_right_comm 1 (k/2) 1,show 1+1 = 2 by rfl] using h

theorem connectedCoefficient_nonneg (n k : ℕ) : 0 ≤ connectedCoefficient n k G := by
  exact Finset.sum_nonneg fun S _ => familyWeight_nonneg S

/-- A concrete bound for each connected contribution, uniform in the number of vertices. -/
theorem connectedCoefficient_le (n k : ℕ) :
    connectedCoefficient n k G ≤
      ((2+k/2) * (n+1)^(1+k/2) * 2^((1+k/2)^3) : ℕ) *
        (3 * (Fintype.card G : ℝ) / n)^k := by
  calc
    _ ≤ ∑ S ∈ contributingConnected n k G,
        (3 * (Fintype.card G : ℝ) / n)^k := by
      apply Finset.sum_le_sum
      intro S hS
      have hcard : S.card = k := (Finset.mem_filter.mp hS).2.1
      simpa only [familyWeight,triangleGram,hcard] using coefficient_summand_le (G := G) S
    _ = ((contributingConnected n k G).card : ℝ) *
        (3 * (Fintype.card G : ℝ) / n)^k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_contributingConnected_le (G := G) n k)
      (by positivity)

theorem connectedCoefficient_eq_zero_of_lt_four (n k : ℕ) (hk : k < 4) :
    connectedCoefficient n k G = 0 := by
  have hempty : contributingConnected n k G = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hcard,hconn,hweight⟩ := (Finset.mem_filter.mp hS).2
    obtain ⟨t⟩ := hconn.nonempty
    have hfour := nonzero_summand_four_le_card (G := G) S ⟨t.val,t.property⟩ hweight
    omega
  simp [connectedCoefficient,hempty]

/-- A fixed-degree constant; its size is irrelevant for fixed `k` and is not
used as a bound when `k` grows with `n`. -/
def fixedDegreeConstant (k : ℕ) (G : Type*) [Fintype G] : ℝ :=
  (2+k/2 : ℕ) * (2 : ℝ)^((1+k/2)^3) *
    (3 * (Fintype.card G : ℝ))^k * (2 : ℝ)^(1+k/2)

/-- Each fixed connected degree at least four has an explicit `O(1/n)` bound. -/
theorem connectedCoefficient_le_inv (n k : ℕ) (hn : 1 ≤ n) (hk : 4 ≤ k) :
    connectedCoefficient n k G ≤ fixedDegreeConstant k G * (n : ℝ)⁻¹ := by
  let m := 1+k/2
  have hmk : m+1 ≤ k := by dsimp [m]; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hp : ((n : ℝ)+1)^m * n ≤ (2 : ℝ)^m * (n : ℝ)^k := by
    calc
      _ ≤ (2 * (n : ℝ))^m * n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) m) (le_of_lt hnpos)
      _ = (2 : ℝ)^m * (n : ℝ)^(m+1) := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hmk) (by positivity)
  have hratio : ((n : ℝ)+1)^m / (n : ℝ)^k ≤ (2 : ℝ)^m / n :=
    (div_le_div_iff₀ (pow_pos hnpos _) hnpos).mpr hp
  let C : ℝ := (2+k/2 : ℕ) * (2 : ℝ)^(m^3) * (3 * (Fintype.card G : ℝ))^k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ C * (((n : ℝ)+1)^m / (n : ℝ)^k) := by
      convert connectedCoefficient_le (G := G) n k using 1
      dsimp [C,m]
      push_cast
      rw [div_pow]
      ring
    _ ≤ C * ((2 : ℝ)^m / n) := mul_le_mul_of_nonneg_left hratio hC
    _ = _ := by dsimp [fixedDegreeConstant,C,m]; ring

/-- The actual connected coefficient contribution vanishes at every fixed degree. -/
theorem connectedCoefficient_tendsto_zero (k : ℕ) :
    Tendsto (fun n : ℕ => connectedCoefficient n k G) atTop (𝓝 0) := by
  by_cases hk : k < 4
  · simpa only [connectedCoefficient_eq_zero_of_lt_four (G := G) _ _ hk] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hlimit : Tendsto (fun n : ℕ => fixedDegreeConstant k G * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)))
  apply squeeze_zero' (Eventually.of_forall (fun n => connectedCoefficient_nonneg (G := G) n k))
    _ hlimit
  exact eventually_atTop.mpr ⟨1,fun n hn => connectedCoefficient_le_inv n k hn (by omega)⟩

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.connectedCoefficient_le
#print axioms Hypertrees.CochainCoefficients.connectedCoefficient_tendsto_zero
