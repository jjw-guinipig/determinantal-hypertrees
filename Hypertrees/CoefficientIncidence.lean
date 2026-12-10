import Hypertrees.CochainCoefficientLowDegree
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Incidence constraints on contributing face families

The coefficient expansion uses actual increasing triangles. This file proves
the incidence double count and the minimum-degree property of their actual
face adjacency graph. Neither estimate is a hypothesis about an abstract
counting sequence.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ}

/-- The three unoriented edges of an increasing triangle. -/
def triangleEdges (t : Triangle n) : Finset (Edge n) :=
  {firstEdge t, lastEdge t, outerEdge t}

@[simp] theorem mem_triangleEdges (t : Triangle n) (e : Edge n) :
    e ∈ triangleEdges t ↔ ContainsEdge t e := by
  simp [triangleEdges, ContainsEdge]

@[simp] theorem card_triangleEdges (t : Triangle n) : (triangleEdges t).card = 3 := by
  simp [triangleEdges, firstEdge_ne_lastEdge, firstEdge_ne_outerEdge, lastEdge_ne_outerEdge]

/-- The actual edge support of a finite family of triangles. -/
def familyEdges (S : Finset (Triangle n)) : Finset (Edge n) :=
  S.biUnion triangleEdges

@[simp] theorem mem_familyEdges (S : Finset (Triangle n)) (e : Edge n) :
    e ∈ familyEdges S ↔ ∃ t ∈ S, ContainsEdge t e := by
  simp [familyEdges]

/-- The number of selected faces through an edge. -/
def faceDegree (S : Finset (Triangle n)) (e : Edge n) : ℕ :=
  (S.filter fun t => ContainsEdge t e).card

theorem faceDegree_eq_sum (S : Finset (Triangle n)) (e : Edge n) :
    faceDegree S e = ∑ t ∈ S, if ContainsEdge t e then 1 else 0 := by
  simp [faceDegree, Finset.sum_boole]

theorem faceDegree_zero_of_not_mem {S : Finset (Triangle n)} {e : Edge n}
    (he : e ∉ familyEdges S) : faceDegree S e = 0 := by
  rw [faceDegree_eq_sum]
  apply Finset.sum_eq_zero
  intro t ht
  have h : ¬ContainsEdge t e := fun h => he ((mem_familyEdges S e).mpr ⟨t, ht, h⟩)
  simp [h]

/-- Counting face-edge incidences by either coordinate gives exactly three per face. -/
theorem sum_faceDegree (S : Finset (Triangle n)) :
    ∑ e : Edge n, faceDegree S e = 3 * S.card := by
  simp_rw [faceDegree_eq_sum]
  rw [Finset.sum_comm]
  have ht (t : Triangle n) :
      (∑ e : Edge n, if ContainsEdge t e then 1 else 0) = 3 := by
    calc
      _ = (triangleEdges t).card := by simp [← mem_triangleEdges]
      _ = 3 := card_triangleEdges t
  simp_rw [ht]
  simp [Nat.mul_comm]

theorem sum_faceDegree_on_support (S : Finset (Triangle n)) :
    ∑ e ∈ familyEdges S, faceDegree S e = 3 * S.card := by
  rw [← sum_faceDegree]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  exact faceDegree_zero_of_not_mem he

/-- Shared edges have incidence degree at least two. -/
theorem two_le_faceDegree_of_shared
    (S : Finset (Triangle n))
    (hshare : ∀ t₀ : S, ∀ e : Edge n, ContainsEdge t₀.val e →
      ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e)
    (e : Edge n) (he : e ∈ familyEdges S) : 2 ≤ faceDegree S e := by
  obtain ⟨t, ht, hte⟩ := (mem_familyEdges S e).mp he
  obtain ⟨u, hut, hue⟩ := hshare ⟨t, ht⟩ e hte
  have hut' : u.val ≠ t := fun heq => hut (Subtype.ext heq)
  have hsubset : ({t, u.val} : Finset (Triangle n)) ⊆ S.filter (fun x => ContainsEdge x e) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [ht, hte]
    · simp [u.property, hue]
  have hcard := Finset.card_le_card hsubset
  simpa [faceDegree, Ne.symm hut'] using hcard

theorem twice_card_edges_le_of_shared (S : Finset (Triangle n))
    (hshare : ∀ t₀ : S, ∀ e : Edge n, ContainsEdge t₀.val e →
      ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e) :
    2 * (familyEdges S).card ≤ 3 * S.card := by
  calc
    2 * (familyEdges S).card = ∑ e ∈ familyEdges S, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ familyEdges S, faceDegree S e := by
      exact Finset.sum_le_sum fun e he => two_le_faceDegree_of_shared S hshare e he
    _ = 3 * S.card := sum_faceDegree_on_support S

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Nonzero admissible-character count forces degree at least two on every used edge. -/
theorem two_le_faceDegree_of_assignmentCount_ne_zero
    (S : Finset (Triangle n)) (h : assignmentCount (G := G) S ≠ 0)
    (e : Edge n) (he : e ∈ familyEdges S) : 2 ≤ faceDegree S e :=
  two_le_faceDegree_of_shared S (assignmentCount_ne_zero_has_second_face S h) e he

/-- The first connected-family counting inequality: `2 ℓ ≤ 3 k`.
Connectivity is not needed for this incidence bound. -/
theorem twice_card_edges_le_three_card_faces
    (S : Finset (Triangle n)) (h : assignmentCount (G := G) S ≠ 0) :
    2 * (familyEdges S).card ≤ 3 * S.card := by
  calc
    2 * (familyEdges S).card ≤ 3 * S.card :=
      twice_card_edges_le_of_shared S (assignmentCount_ne_zero_has_second_face S h)

/-- Two selected faces are adjacent when they share an edge. -/
def faceGraph (S : Finset (Triangle n)) : SimpleGraph S where
  Adj a b := a ≠ b ∧ ∃ e : Edge n, ContainsEdge a.val e ∧ ContainsEdge b.val e
  symm := ⟨by rintro a b ⟨hab, e, hae, hbe⟩; exact ⟨Ne.symm hab, e, hbe, hae⟩⟩
  loopless := ⟨by intro a ha; exact ha.1 rfl⟩

theorem faceGraph_adj_iff (S : Finset (Triangle n)) (a b : S) :
    (faceGraph S).Adj a b ↔
      a ≠ b ∧ ∃ e : Edge n, ContainsEdge a.val e ∧ ContainsEdge b.val e := Iff.rfl

/-- Every face of a contributing family has three distinct neighboring faces.
Distinctness uses the simplicial fact that two edges determine a triangle. -/
theorem faceGraph_three_neighbors
    (S : Finset (Triangle n)) (h : assignmentCount (G := G) S ≠ 0) (t : S) :
    ∃ a b c : S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (faceGraph S).Adj t a ∧ (faceGraph S).Adj t b ∧ (faceGraph S).Adj t c := by
  obtain ⟨a, hat, ha⟩ := assignmentCount_ne_zero_has_second_face S h t
    (firstEdge t.val) (Or.inl rfl)
  obtain ⟨b, hbt, hb⟩ := assignmentCount_ne_zero_has_second_face S h t
    (lastEdge t.val) (Or.inr (Or.inl rfl))
  obtain ⟨c, hct, hc⟩ := assignmentCount_ne_zero_has_second_face S h t
    (outerEdge t.val) (Or.inr (Or.inr rfl))
  have hab : a ≠ b := by
    intro heq
    subst b
    exact hat (Subtype.ext (eq_of_contains_first_last a.val t.val ha hb))
  have hac : a ≠ c := by
    intro heq
    subst c
    exact hat (Subtype.ext (eq_of_contains_first_outer a.val t.val ha hc))
  have hbc : b ≠ c := by
    intro heq
    subst c
    exact hbt (Subtype.ext (eq_of_contains_last_outer b.val t.val hb hc))
  exact ⟨a, b, c, hab, hac, hbc,
    ⟨Ne.symm hat, firstEdge t.val, Or.inl rfl, ha⟩,
    ⟨Ne.symm hbt, lastEdge t.val, Or.inr (Or.inl rfl), hb⟩,
    ⟨Ne.symm hct, outerEdge t.val, Or.inr (Or.inr rfl), hc⟩⟩

theorem three_le_faceGraph_degree
    (S : Finset (Triangle n)) (h : assignmentCount (G := G) S ≠ 0) (t : S) :
    3 ≤ (faceGraph S).degree t := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := faceGraph_three_neighbors S h t
  have hs : ({a,b,c} : Finset S) ⊆ (faceGraph S).neighborFinset t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa using (by assumption : (faceGraph S).Adj t _)
  have hc := Finset.card_le_card hs
  simpa [hab, hac, hbc, SimpleGraph.card_neighborFinset_eq_degree] using hc

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.twice_card_edges_le_three_card_faces
#print axioms Hypertrees.CochainCoefficients.three_le_faceGraph_degree
