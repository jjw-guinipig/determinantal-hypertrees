import Hypertrees.WeightedGramExpansion
import Hypertrees.CharacterAssignment
import Hypertrees.BoundaryMatrices

/-!
# Exact averaged coefficients for cochain determinant polynomials

Independent uniform edge labels form the finite product group `Edge n → G`.
The three oriented edges of each actual triangle give an additive boundary
constraint. The exact coefficient formula counts its nontrivial-character
assignments, and in particular every averaged coefficient is nonnegative.
-/

open scoped BigOperators Classical
open Polynomial

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The three oriented increasing edges of a triangle. -/
def firstEdge (t : Triangle n) : Edge n := ⟨(t.val.1, t.val.2.1), t.property.1⟩
def lastEdge (t : Triangle n) : Edge n := ⟨(t.val.2.1, t.val.2.2), t.property.2⟩
def outerEdge (t : Triangle n) : Edge n :=
  ⟨(t.val.1, t.val.2.2), lt_trans t.property.1 t.property.2⟩

/-- Boundary evaluation on the independent edge labels. -/
def triangleHom (t : Triangle n) : (Edge n → G) →+ G :=
  Pi.evalAddMonoidHom (fun _ : Edge n => G) (firstEdge t) +
    Pi.evalAddMonoidHom (fun _ : Edge n => G) (lastEdge t) -
      Pi.evalAddMonoidHom (fun _ : Edge n => G) (outerEdge t)

omit [Fintype G] in
@[simp] theorem triangleHom_apply (t : Triangle n) (a : Edge n → G) :
    triangleHom t a = a (firstEdge t) + a (lastEdge t) - a (outerEdge t) := rfl

omit [Fintype G] in
/-- The homomorphism is precisely the simplicial coboundary of the edge cochain. -/
theorem triangleHom_eq_curl (t : Triangle n) (a : Edge n → G) :
    triangleHom t a = Cochain.curl (Alternating.fromEdges a).toCochain
      t.val.1 t.val.2.1 t.val.2.2 := by
  simp [triangleHom_apply, Cochain.curl, Alternating.fromEdges, Alternating.toCochain,
    t.property.1, t.property.2, lt_trans t.property.1 t.property.2,
    firstEdge, lastEdge, outerEdge]

/-- The signed integral incidence coefficient of an edge in a triangle boundary. -/
def boundaryCoefficient (t : Triangle n) (e : Edge n) : ℤ :=
  t.boundary.val e.val.1 e.val.2

private theorem edge_eq_iff (e d : Edge n) :
    e = d ↔ e.val.1 = d.val.1 ∧ e.val.2 = d.val.2 :=
  Subtype.ext_iff.trans Prod.ext_iff

theorem boundaryCoefficient_eq (t : Triangle n) (e : Edge n) :
    boundaryCoefficient t e =
      (if e = firstEdge t then 1 else 0) +
        (if e = lastEdge t then 1 else 0) - (if e = outerEdge t then 1 else 0) := by
  simp only [edge_eq_iff]
  have h₁ : ¬(e.val.1 = t.val.2.1 ∧ e.val.2 = t.val.1) := by
    rintro ⟨hi, hj⟩
    have he := e.property
    rw [hi, hj] at he
    exact lt_asymm t.property.1 he
  have h₂ : ¬(e.val.1 = t.val.2.2 ∧ e.val.2 = t.val.2.1) := by
    rintro ⟨hi, hj⟩
    have he := e.property
    rw [hi, hj] at he
    exact lt_asymm t.property.2 he
  have h₃ : ¬(e.val.1 = t.val.2.2 ∧ e.val.2 = t.val.1) := by
    rintro ⟨hi, hj⟩
    have he := e.property
    rw [hi, hj] at he
    exact lt_asymm (lt_trans t.property.1 t.property.2) he
  simp only [boundaryCoefficient, Triangle.boundary, CycleLattice.triangle_apply,
    CycleLattice.edgeChain_apply, h₁, h₂, h₃, firstEdge, lastEdge, outerEdge]
  simp only [ite_false, sub_zero]
  rfl

omit [Fintype G] in
/-- Restricting the boundary homomorphism to one edge gives its integral incidence coefficient. -/
theorem triangleHom_single (t : Triangle n) (e : Edge n) (g : G) :
    triangleHom t (Pi.single e g) = boundaryCoefficient t e • g := by
  rw [triangleHom_apply, boundaryCoefficient_eq]
  simp [Pi.single_apply, add_zsmul, ite_smul, eq_comm, sub_eq_add_neg]

omit [Fintype G] in
/-- Triviality of the combined character is exactly the manuscript's constraint at every edge. -/
theorem combined_eq_zero_iff_edges (S : Finset (Triangle n))
    (χ : S → CharacterAssignment.NontrivialCharacter G) :
    CharacterAssignment.combined (fun t : S =>
      (triangleHom t.val : (Edge n → G) →+ G)) χ = 0 ↔
      ∀ e : Edge n, ∀ g : G,
        (∏ t : S, ((χ t).val g) ^ boundaryCoefficient t.val e) = 1 := by
  rw [CharacterAssignment.eq_zero_iff_single]
  simp only [CharacterAssignment.combined_apply, triangleHom_single, AddChar.map_zsmul_eq_zpow]

/-- The number of character assignments on a given set of actual faces. -/
def assignmentCount (S : Finset (Triangle n)) : ℕ :=
  CharacterAssignment.count (fun t : S => (triangleHom t.val : (Edge n → G) →+ G))

/-- At most `(|G|-1)^|S|` nontrivial character assignments are available. -/
theorem assignmentCount_le (S : Finset (Triangle n)) :
    assignmentCount (G := G) S ≤ (Fintype.card G - 1) ^ S.card := by
  simpa only [assignmentCount, Fintype.card_coe] using
    CharacterAssignment.count_le (fun t : S => (triangleHom t.val : (Edge n → G) →+ G))

/-- The normalized centered determinant polynomial of an actual edge cochain. -/
def determinantPolynomial (a : Edge n → G) : ℝ[X] :=
  WeightedGram.polynomial (BoundaryMatrices.triangleBoundary n)
    (fun t => (n : ℝ)⁻¹ * CharacterAssignment.centered (triangleHom t a))

/-- Character orthogonality for each actual face set. -/
theorem expect_centered_product (S : Finset (Triangle n)) :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => ∏ t ∈ S, CharacterAssignment.centered (triangleHom t a)) =
      (assignmentCount (G := G) S : ℝ) := by
  have h := CharacterAssignment.uniform_expect_centered_product
    (fun t : S => (triangleHom t.val : (Edge n → G) →+ G))
  change _ = (CharacterAssignment.count (fun t : S =>
    (triangleHom t.val : (Edge n → G) →+ G)) : ℝ)
  rw [← h]
  congr 1
  funext a
  symm
  exact Finset.prod_attach S (fun t => CharacterAssignment.centered (triangleHom t a))

/-- The exact coefficient identity in the manuscript, with the genuine triangle boundary matrix. -/
theorem expected_coefficient (k : ℕ) :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k) =
      (n : ℝ)⁻¹ ^ k *
        ∑ S ∈ Finset.univ.powersetCard k,
          ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
            Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det *
              (assignmentCount (G := G) S : ℝ) := by
  unfold determinantPolynomial
  rw [WeightedGram.expect_polynomial_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hprod (a : Edge n → G) :
      (∏ t ∈ S, (n : ℝ)⁻¹ * CharacterAssignment.centered (triangleHom t a)) =
        (n : ℝ)⁻¹ ^ k * ∏ t ∈ S, CharacterAssignment.centered (triangleHom t a) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  simp_rw [hprod]
  rw [FiniteLaw.expect_const_mul, expect_centered_product]
  ring

/-- All averaged coefficients are nonnegative. -/
theorem expected_coefficient_nonneg (k : ℕ) :
    0 ≤ (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k) := by
  rw [expected_coefficient]
  apply mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) k)
  apply Finset.sum_nonneg
  intro S _
  exact mul_nonneg (WeightedGram.gram_minor_nonneg _ S) (Nat.cast_nonneg _)

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.expected_coefficient
#print axioms Hypertrees.CochainCoefficients.expected_coefficient_nonneg
