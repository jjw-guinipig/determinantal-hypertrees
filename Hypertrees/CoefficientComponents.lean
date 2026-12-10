import Hypertrees.CoefficientIncidence

/-!
# Multiplicativity of actual coefficient contributions

Two triangle families with disjoint edge supports have independent character
constraints and orthogonal boundary columns. Both factors in the exact
coefficient expansion therefore multiply under their union.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem disjoint_faces_of_disjoint_edges (S T : Finset (Triangle n))
    (h : Disjoint (familyEdges S) (familyEdges T)) : Disjoint S T := by
  apply Finset.disjoint_left.mpr
  intro t htS htT
  exact Finset.disjoint_left.mp h
    ((mem_familyEdges S _).mpr ⟨t, htS, Or.inl rfl⟩)
    ((mem_familyEdges T _).mpr ⟨t, htT, Or.inl rfl⟩)

/-- The edge constraint associated with a character assignment. -/
def edgeConstraint (S : Finset (Triangle n))
    (χ : S → CharacterAssignment.NontrivialCharacter G) (e : Edge n) (g : G) : ℂ :=
  ∏ t : S, ((χ t).val g) ^ boundaryCoefficient t.val e

omit [Fintype G] in
theorem edgeConstraint_of_unused (S : Finset (Triangle n))
    (χ : S → CharacterAssignment.NontrivialCharacter G) (e : Edge n)
    (he : e ∉ familyEdges S) (g : G) : edgeConstraint S χ e g = 1 := by
  apply Finset.prod_eq_one
  intro t _
  have hnot : ¬ContainsEdge t.val e :=
    fun ht => he ((mem_familyEdges S e).mpr ⟨t.val, t.property, ht⟩)
  rw [boundaryCoefficient_eq_zero_of_not_contains hnot, zpow_zero]

omit [Fintype G] in
theorem edgeConstraint_union (S T : Finset (Triangle n)) (h : Disjoint S T)
    (χ : S → CharacterAssignment.NontrivialCharacter G)
    (ψ : T → CharacterAssignment.NontrivialCharacter G) (e : Edge n) (g : G) :
    edgeConstraint (S ∪ T) (Equiv.piFinsetUnion (fun _ =>
      CharacterAssignment.NontrivialCharacter G) h (χ,ψ)) e g =
      edgeConstraint S χ e g * edgeConstraint T ψ e g := by
  unfold edgeConstraint
  calc
    _ = ∏ x : S ⊕ T, Sum.elim
        (fun t : S => ((χ t).val g) ^ boundaryCoefficient t.val e)
        (fun t : T => ((ψ t).val g) ^ boundaryCoefficient t.val e) x := by
      apply Fintype.prod_equiv (Equiv.Finset.union S T h).symm
      intro t
      obtain ⟨x, rfl⟩ := (Equiv.Finset.union S T h).surjective t
      cases x with
      | inl a =>
        simp only [Equiv.Finset.union_inl]
        rw [Equiv.piFinsetUnion_left _ h a.property]
        rw [Equiv.Finset.union_symm_left h a.property]
        rfl
      | inr a =>
        simp only [Equiv.Finset.union_inr]
        rw [Equiv.piFinsetUnion_right _ h a.property]
        rw [Equiv.Finset.union_symm_right h a.property]
        rfl
    _ = _ := Fintype.prod_sum_type _

omit [Fintype G] in
theorem combined_union_eq_zero_iff (S T : Finset (Triangle n))
    (hedge : Disjoint (familyEdges S) (familyEdges T))
    (χ : S → CharacterAssignment.NontrivialCharacter G)
    (ψ : T → CharacterAssignment.NontrivialCharacter G) :
    CharacterAssignment.combined (fun t : (S ∪ T : Finset (Triangle n)) =>
      (triangleHom t.val : (Edge n → G) →+ G))
        (Equiv.piFinsetUnion (fun _ => CharacterAssignment.NontrivialCharacter G)
          (disjoint_faces_of_disjoint_edges S T hedge) (χ,ψ)) = 0 ↔
    CharacterAssignment.combined (fun t : S =>
      (triangleHom t.val : (Edge n → G) →+ G)) χ = 0 ∧
    CharacterAssignment.combined (fun t : T =>
      (triangleHom t.val : (Edge n → G) →+ G)) ψ = 0 := by
  simp only [combined_eq_zero_iff_edges]
  change (∀ e g, edgeConstraint (S ∪ T) _ e g = 1) ↔
    (∀ e g, edgeConstraint S χ e g = 1) ∧ (∀ e g, edgeConstraint T ψ e g = 1)
  simp_rw [edgeConstraint_union]
  constructor
  · intro h
    constructor
    · intro e g
      by_cases he : e ∈ familyEdges S
      · have heT : e ∉ familyEdges T := Finset.disjoint_left.mp hedge he
        simpa only [edgeConstraint_of_unused T ψ e heT g, mul_one] using h e g
      · exact edgeConstraint_of_unused S χ e he g
    · intro e g
      by_cases he : e ∈ familyEdges T
      · have heS : e ∉ familyEdges S := Finset.disjoint_right.mp hedge he
        simpa only [edgeConstraint_of_unused S χ e heS g, one_mul] using h e g
      · exact edgeConstraint_of_unused T ψ e he g
  · rintro ⟨hS,hT⟩ e g
    rw [hS e g, hT e g, one_mul]

/-- Admissible assignments split as a product across disjoint edge supports. -/
theorem assignmentCount_union (S T : Finset (Triangle n))
    (h : Disjoint (familyEdges S) (familyEdges T)) :
    assignmentCount (G := G) (S ∪ T) =
      assignmentCount (G := G) S * assignmentCount (G := G) T := by
  let e := Equiv.piFinsetUnion (fun _ : Triangle n =>
    CharacterAssignment.NontrivialCharacter G) (disjoint_faces_of_disjoint_edges S T h)
  let p := fun x : (S → CharacterAssignment.NontrivialCharacter G) ×
      (T → CharacterAssignment.NontrivialCharacter G) =>
    CharacterAssignment.combined (fun t : S =>
      (triangleHom t.val : (Edge n → G) →+ G)) x.1 = 0 ∧
    CharacterAssignment.combined (fun t : T =>
      (triangleHom t.val : (Edge n → G) →+ G)) x.2 = 0
  let q := fun x : (S ∪ T : Finset (Triangle n)) → CharacterAssignment.NontrivialCharacter G =>
    CharacterAssignment.combined (fun t : (S ∪ T : Finset (Triangle n)) =>
      (triangleHom t.val : (Edge n → G) →+ G)) x = 0
  have he : ∀ x, p x ↔ q (e x) := by
    rintro ⟨χ,ψ⟩
    exact (combined_union_eq_zero_iff S T h χ ψ).symm
  let ee : {x // p x} ≃ {x // q x} := Equiv.subtypeEquiv e he
  let ee2 : {x // p x} ≃
      {χ : S → CharacterAssignment.NontrivialCharacter G //
        CharacterAssignment.combined (fun t : S =>
          (triangleHom t.val : (Edge n → G) →+ G)) χ = 0} ×
      {ψ : T → CharacterAssignment.NontrivialCharacter G //
        CharacterAssignment.combined (fun t : T =>
          (triangleHom t.val : (Edge n → G) →+ G)) ψ = 0} :=
    { toFun := fun x => ⟨⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩⟩
      invFun := fun x => ⟨(x.1.val,x.2.val),⟨x.1.property,x.2.property⟩⟩
      left_inv := by rintro ⟨⟨χ,ψ⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨χ,hχ⟩,⟨ψ,hψ⟩⟩; rfl }
  unfold assignmentCount CharacterAssignment.count
  simp only [← Nat.card_eq_fintype_card]
  calc
    _ = Nat.card {x // p x} := (Nat.card_congr ee).symm
    _ = _ := (Nat.card_congr ee2).trans (Nat.card_prod _ _)

/-- The Gram matrix of the actual selected triangle boundaries. -/
def triangleGram (S : Finset (Triangle n)) : Matrix S S ℝ :=
  (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
    Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S

theorem triangleGram_apply (S : Finset (Triangle n)) (a b : S) :
    triangleGram S a b = ∑ e : Edge n,
      BoundaryMatrices.triangleBoundary n e a.val * BoundaryMatrices.triangleBoundary n e b.val :=
  rfl

theorem boundary_inner_eq_zero_of_disjoint_edges
    (S T : Finset (Triangle n)) (h : Disjoint (familyEdges S) (familyEdges T))
    (a : S) (b : T) :
    (∑ e : Edge n, BoundaryMatrices.triangleBoundary n e a.val *
      BoundaryMatrices.triangleBoundary n e b.val) = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  by_cases ha : ContainsEdge a.val e
  · have hb : ¬ContainsEdge b.val e := by
      intro hb
      exact Finset.disjoint_left.mp h
        ((mem_familyEdges S e).mpr ⟨a.val,a.property,ha⟩)
        ((mem_familyEdges T e).mpr ⟨b.val,b.property,hb⟩)
    rw [triangleBoundary_entry e b.val, boundaryCoefficient_eq_zero_of_not_contains hb]
    simp
  · rw [triangleBoundary_entry e a.val, boundaryCoefficient_eq_zero_of_not_contains ha]
    simp

theorem triangleGram_union_reindex (S T : Finset (Triangle n))
    (h : Disjoint (familyEdges S) (familyEdges T)) :
    (triangleGram (S ∪ T)).submatrix
      (Equiv.Finset.union S T (disjoint_faces_of_disjoint_edges S T h))
      (Equiv.Finset.union S T (disjoint_faces_of_disjoint_edges S T h)) =
      Matrix.fromBlocks (triangleGram S) 0 0 (triangleGram T) := by
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact boundary_inner_eq_zero_of_disjoint_edges S T h a b
  | inr a =>
    cases b with
    | inl b => exact boundary_inner_eq_zero_of_disjoint_edges T S h.symm a b
    | inr b => rfl

/-- The boundary Gram determinant factors over disjoint edge supports. -/
theorem triangleGram_det_union (S T : Finset (Triangle n))
    (h : Disjoint (familyEdges S) (familyEdges T)) :
    (triangleGram (S ∪ T)).det = (triangleGram S).det * (triangleGram T).det := by
  rw [← Matrix.det_submatrix_equiv_self
    (Equiv.Finset.union S T (disjoint_faces_of_disjoint_edges S T h))]
  rw [triangleGram_union_reindex S T h, Matrix.det_fromBlocks_zero₂₁]

/-- The exact summand of the averaged determinant coefficient. -/
def familyWeight (S : Finset (Triangle n)) : ℝ :=
  (n : ℝ)⁻¹ ^ S.card * (triangleGram S).det * (assignmentCount (G := G) S : ℝ)

theorem familyWeight_nonneg (S : Finset (Triangle n)) : 0 ≤ familyWeight (G := G) S := by
  exact mul_nonneg (mul_nonneg (by positivity)
    (WeightedGram.gram_minor_nonneg _ S)) (Nat.cast_nonneg _)

@[simp] theorem familyWeight_empty : familyWeight (G := G) (∅ : Finset (Triangle n)) = 1 := by
  simp [familyWeight, triangleGram, assignmentCount_empty]

/-- Each exact face-family contribution multiplies over edge-disjoint components. -/
theorem familyWeight_union (S T : Finset (Triangle n))
    (h : Disjoint (familyEdges S) (familyEdges T)) :
    familyWeight (G := G) (S ∪ T) = familyWeight (G := G) S * familyWeight (G := G) T := by
  simp only [familyWeight, Finset.card_union_of_disjoint (disjoint_faces_of_disjoint_edges S T h),
    pow_add, triangleGram_det_union S T h, assignmentCount_union S T h, Nat.cast_mul]
  ring

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.assignmentCount_union
#print axioms Hypertrees.CochainCoefficients.triangleGram_det_union
#print axioms Hypertrees.CochainCoefficients.familyWeight_union
