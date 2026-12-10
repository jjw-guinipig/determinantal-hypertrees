import Hypertrees.CochainCoefficientSupport
import Hypertrees.CochainCoefficientBridge

/-!
# Vanishing of the first three averaged cochain coefficients

Any two edges determine their triangle. Consequently a nonempty family of
triangles in which every edge is shared contains at least four faces. A
nontrivial admissible character assignment has this sharing property, so the
first three coefficients in the actual averaged determinant polynomial vanish.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ}

/-- A triangle containing the first and last edges of another triangle equals it. -/
theorem eq_of_contains_first_last (s t : Triangle n)
    (h₁ : ContainsEdge s (firstEdge t)) (h₂ : ContainsEdge s (lastEdge t)) : s = t := by
  have hs := s.property
  have ht := t.property
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
  all_goals
    have h₁a := congrArg (fun e : Edge n => e.val.1) h₁
    have h₁b := congrArg (fun e : Edge n => e.val.2) h₁
    have h₂a := congrArg (fun e : Edge n => e.val.1) h₂
    have h₂b := congrArg (fun e : Edge n => e.val.2) h₂
    dsimp only [firstEdge, lastEdge, outerEdge] at h₁a h₁b h₂a h₂b
    apply Subtype.ext
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- A triangle containing the first and outer edges of another triangle equals it. -/
theorem eq_of_contains_first_outer (s t : Triangle n)
    (h₁ : ContainsEdge s (firstEdge t)) (h₂ : ContainsEdge s (outerEdge t)) : s = t := by
  have hs := s.property
  have ht := t.property
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
  all_goals
    have h₁a := congrArg (fun e : Edge n => e.val.1) h₁
    have h₁b := congrArg (fun e : Edge n => e.val.2) h₁
    have h₂a := congrArg (fun e : Edge n => e.val.1) h₂
    have h₂b := congrArg (fun e : Edge n => e.val.2) h₂
    dsimp only [firstEdge, lastEdge, outerEdge] at h₁a h₁b h₂a h₂b
    apply Subtype.ext
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- A triangle containing the last and outer edges of another triangle equals it. -/
theorem eq_of_contains_last_outer (s t : Triangle n)
    (h₁ : ContainsEdge s (lastEdge t)) (h₂ : ContainsEdge s (outerEdge t)) : s = t := by
  have hs := s.property
  have ht := t.property
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
  all_goals
    have h₁a := congrArg (fun e : Edge n => e.val.1) h₁
    have h₁b := congrArg (fun e : Edge n => e.val.2) h₁
    have h₂a := congrArg (fun e : Edge n => e.val.1) h₂
    have h₂b := congrArg (fun e : Edge n => e.val.2) h₂
    dsimp only [firstEdge, lastEdge, outerEdge] at h₁a h₁b h₂a h₂b
    apply Subtype.ext
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- If every edge of a nonempty face family is shared, it contains at least four faces. -/
theorem four_le_card_of_no_unique_edge (S : Finset (Triangle n)) (hne : S.Nonempty)
    (hshare : ∀ t₀ : S, ∀ e : Edge n, ContainsEdge t₀.val e →
      ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e) : 4 ≤ S.card := by
  obtain ⟨t, ht⟩ := hne
  let t₀ : S := ⟨t, ht⟩
  obtain ⟨a, ha₀, ha⟩ := hshare t₀ (firstEdge t₀.val) (Or.inl rfl)
  obtain ⟨b, hb₀, hb⟩ := hshare t₀ (lastEdge t₀.val) (Or.inr (Or.inl rfl))
  obtain ⟨c, hc₀, hc⟩ := hshare t₀ (outerEdge t₀.val) (Or.inr (Or.inr rfl))
  have hab : a ≠ b := by
    intro h
    subst b
    exact ha₀ (Subtype.ext (eq_of_contains_first_last a.val t₀.val ha hb))
  have hac : a ≠ c := by
    intro h
    subst c
    exact ha₀ (Subtype.ext (eq_of_contains_first_outer a.val t₀.val ha hc))
  have hbc : b ≠ c := by
    intro h
    subst c
    exact hb₀ (Subtype.ext (eq_of_contains_last_outer b.val t₀.val hb hc))
  have hcard : ({t₀, a, b, c} : Finset S).card = 4 := by
    simp [hab, hac, hbc, Ne.symm ha₀, Ne.symm hb₀, Ne.symm hc₀]
  simpa only [hcard, Fintype.card_coe] using
    Finset.card_le_univ ({t₀, a, b, c} : Finset S)

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Nonzero assignment count forces every edge to have a second incident face. -/
theorem assignmentCount_ne_zero_has_second_face (S : Finset (Triangle n))
    (h : assignmentCount (G := G) S ≠ 0)
    (t₀ : S) (e : Edge n) (ht₀ : ContainsEdge t₀.val e) :
    ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e := by
  by_contra hn
  push Not at hn
  exact h (assignmentCount_eq_zero_of_unique_edge (G := G) S t₀ e ht₀ hn)

/-- Every nonempty face family with an admissible nontrivial assignment has at least four faces. -/
theorem four_le_card_of_assignmentCount_ne_zero (S : Finset (Triangle n))
    (hne : S.Nonempty) (h : assignmentCount (G := G) S ≠ 0) : 4 ≤ S.card :=
  four_le_card_of_no_unique_edge S hne (assignmentCount_ne_zero_has_second_face S h)

/-- The empty family is the only possible contribution below degree four. -/
theorem assignmentCount_eq_zero_of_card_pos_lt_four (S : Finset (Triangle n))
    (hpos : 0 < S.card) (hlt : S.card < 4) : assignmentCount (G := G) S = 0 := by
  by_contra h
  have hfour := four_le_card_of_assignmentCount_ne_zero S (Finset.card_pos.mp hpos) h
  omega

/-- A nonempty face family contributing to an averaged coefficient has at least four faces. -/
theorem nonzero_summand_four_le_card (S : Finset (Triangle n)) (hne : S.Nonempty)
    (h : (n : ℝ)⁻¹ ^ S.card *
      ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
        Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det *
          (assignmentCount (G := G) S : ℝ) ≠ 0) : 4 ≤ S.card := by
  apply four_le_card_of_assignmentCount_ne_zero (G := G) S hne
  intro hz
  simp [hz] at h

/-- Exact vanishing of the degree-one, degree-two, and degree-three averaged coefficients. -/
theorem expected_coefficient_eq_zero_of_pos_lt_four (k : ℕ) (hpos : 0 < k) (hlt : k < 4) :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff k) = 0 := by
  rw [expected_coefficient]
  have hsum : (∑ S ∈ Finset.univ.powersetCard k,
      ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
        Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det *
          (assignmentCount (G := G) S : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [assignmentCount_eq_zero_of_card_pos_lt_four S (by omega) (by omega)]
    simp
  rw [hsum, mul_zero]

theorem expected_coefficient_one :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff 1) = 0 :=
  expected_coefficient_eq_zero_of_pos_lt_four 1 (by decide) (by decide)

theorem expected_coefficient_two :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff 2) = 0 :=
  expected_coefficient_eq_zero_of_pos_lt_four 2 (by decide) (by decide)

theorem expected_coefficient_three :
    (FiniteLaw.uniform : FiniteLaw (Edge n → G)).expect
      (fun a => (determinantPolynomial a).coeff 3) = 0 :=
  expected_coefficient_eq_zero_of_pos_lt_four 3 (by decide) (by decide)

end Hypertrees.CochainCoefficients

namespace Hypertrees.CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The vanishing coefficients belong to the same actual cochain polynomial
whose value at one is the determinantal probability weight. -/
theorem expected_coefficient_eq_zero_of_pos_lt_four (k : ℕ) (hpos : 0 < k) (hlt : k < 4) :
    (UniformCochains.law (n+1) G).expect
      (fun f => (polynomial (CochainClass.mk f)).coeff k) = 0 := by
  unfold UniformCochains.law
  rw [FiniteLaw.expect_map]
  simp_rw [polynomial_of_labels]
  exact CochainCoefficients.expected_coefficient_eq_zero_of_pos_lt_four k hpos hlt

theorem expected_coefficient_one :
    (UniformCochains.law (n+1) G).expect
      (fun f => (polynomial (CochainClass.mk f)).coeff 1) = 0 :=
  expected_coefficient_eq_zero_of_pos_lt_four 1 (by decide) (by decide)

theorem expected_coefficient_two :
    (UniformCochains.law (n+1) G).expect
      (fun f => (polynomial (CochainClass.mk f)).coeff 2) = 0 :=
  expected_coefficient_eq_zero_of_pos_lt_four 2 (by decide) (by decide)

theorem expected_coefficient_three :
    (UniformCochains.law (n+1) G).expect
      (fun f => (polynomial (CochainClass.mk f)).coeff 3) = 0 :=
  expected_coefficient_eq_zero_of_pos_lt_four 3 (by decide) (by decide)

end Hypertrees.CochainWeightPolynomial
