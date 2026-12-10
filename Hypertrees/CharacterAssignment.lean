import Hypertrees.FiniteFourier
import Hypertrees.SparseMomentReduction

/-!
# Character assignments and nonnegative centered moments

For additive constraints on a uniform finite abelian group, the expectation
of a product of centered zero indicators counts nontrivial character
assignments whose combined character is trivial. Orthogonality is proved
by the actual finite-character theory, not supplied as a hypothesis.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CharacterAssignment

variable {A G ι : Type*} [AddCommGroup A] [Fintype A]
  [AddCommGroup G] [Fintype G] [Fintype ι]

/-- A character other than the trivial character. -/
abbrev NontrivialCharacter (G : Type*) [AddCommGroup G] :=
  {χ : AddChar G ℂ // χ ≠ 0}

/-- The centered zero indicator of a finite-group element. -/
def centered (g : G) : ℝ := (if g = 0 then (Fintype.card G : ℝ) else 0) - 1

/-- The sum of nontrivial characters is the centered zero indicator. -/
theorem sum_nontrivial (g : G) :
    (∑ χ : NontrivialCharacter G, χ.val g) = (centered g : ℂ) := by
  have hsub := Finset.sum_subtype (F := inferInstance)
    (p := fun χ : AddChar G ℂ => χ ≠ 0) (Finset.univ.erase 0)
    (by intro χ; simp) (fun χ => χ g)
  rw [← hsub]
  have h := Finset.sum_erase_add (Finset.univ : Finset (AddChar G ℂ))
    (fun χ => χ g) (Finset.mem_univ 0)
  rw [AddChar.zero_apply, AddChar.sum_apply_eq_ite] at h
  by_cases hg : g = 0
  · simp only [hg, ite_true] at h
    simp only [centered, hg, ite_true, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one]
    exact eq_sub_iff_add_eq.mpr h
  · simp only [hg, ite_false] at h
    simp only [centered, hg, ite_false, zero_sub, Complex.ofReal_neg, Complex.ofReal_one]
    simpa only [zero_sub] using (eq_sub_iff_add_eq.mpr h)

/-- The character of the whole label group induced by a character assignment. -/
def combined (ψ : ι → A →+ G) (χ : ι → NontrivialCharacter G) : AddChar A ℂ :=
  ∑ i, (χ i).val.compAddMonoidHom (ψ i)

omit [Fintype A] [Fintype G] in
@[simp] theorem combined_apply (ψ : ι → A →+ G)
    (χ : ι → NontrivialCharacter G) (x : A) :
    combined ψ χ x = ∏ i, (χ i).val (ψ i x) := by
  simp only [combined, AddChar.sum_apply, AddChar.compAddMonoidHom_apply]

omit [Fintype A] in
/-- Multiplying the nontrivial-character expansions sums all assignments exactly once. -/
theorem product_expansion (ψ : ι → A →+ G) (x : A) :
    ((∏ i, centered (ψ i x) : ℝ) : ℂ) =
      ∑ χ : ι → NontrivialCharacter G, combined ψ χ x := by
  simp only [Complex.ofReal_prod, ← sum_nontrivial, combined_apply, Fintype.prod_sum]

/-- The number of nontrivial character assignments satisfying all label constraints. -/
def count (ψ : ι → A →+ G) : ℕ :=
  Fintype.card {χ : ι → NontrivialCharacter G // combined ψ χ = 0}

/-- There are exactly `|G|-1` nontrivial characters. -/
theorem card_nontrivial : Fintype.card (NontrivialCharacter G) = Fintype.card G - 1 := by
  simp [NontrivialCharacter, Fintype.card_subtype, Finset.filter_ne', AddChar.card_eq]

omit [Fintype A] in
/-- The constraint count is bounded by the number of all nontrivial assignments. -/
theorem count_le (ψ : ι → A →+ G) :
    count ψ ≤ (Fintype.card G - 1) ^ Fintype.card ι := by
  calc
    _ ≤ Fintype.card (ι → NontrivialCharacter G) := Fintype.card_subtype_le _
    _ = _ := by rw [Fintype.card_fun, card_nontrivial]

/-- Character orthogonality evaluates the unnormalized sum of centered products. -/
theorem sum_centered_product (ψ : ι → A →+ G) :
    (∑ x : A, ∏ i, centered (ψ i x) : ℝ) =
      (Fintype.card A : ℝ) * count ψ := by
  have hc : ((∑ x : A, ∏ i, centered (ψ i x) : ℝ) : ℂ) =
      (Fintype.card A : ℂ) * (count ψ : ℂ) := by
    simp only [Complex.ofReal_sum, product_expansion]
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_eq_ite]
    rw [← Finset.sum_filter]
    simp [count, Fintype.card_subtype, mul_comm]
  exact_mod_cast hc

/-- Under the actual uniform probability law, the centered product moment is the assignment count. -/
theorem uniform_expect_centered_product (ψ : ι → A →+ G) :
    (FiniteLaw.uniform : FiniteLaw A).expect (fun x => ∏ i, centered (ψ i x)) = count ψ := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := A)
  simp only [FiniteLaw.expect, FiniteLaw.uniform, ← Finset.mul_sum]
  rw [sum_centered_product]
  field_simp

/-- In particular, every such centered product has nonnegative expectation. -/
theorem uniform_expect_centered_product_nonneg (ψ : ι → A →+ G) :
    0 ≤ (FiniteLaw.uniform : FiniteLaw A).expect (fun x => ∏ i, centered (ψ i x)) := by
  rw [uniform_expect_centered_product]
  exact Nat.cast_nonneg _

omit [Fintype A] in
/-- Characters turn finite sums into products. -/
theorem apply_sum (χ : AddChar A ℂ) {E : Type*} (s : Finset E) (x : E → A) :
    χ (∑ e ∈ s, x e) = ∏ e ∈ s, χ (x e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he hs =>
      rw [Finset.sum_insert he, Finset.prod_insert he, AddChar.map_add_eq_mul, hs]

omit [Fintype G] in
/-- A character on a finite product is trivial exactly when it is trivial in every coordinate. -/
theorem eq_zero_iff_single {E : Type*} [Fintype E] [DecidableEq E]
    (χ : AddChar (E → G) ℂ) :
    χ = 0 ↔ ∀ e : E, ∀ g : G, χ (Pi.single e g) = 1 := by
  constructor
  · intro h
    simp [h]
  · intro h
    ext a
    calc
      χ a = χ (∑ e : E, Pi.single e (a e)) := congrArg χ (Finset.univ_sum_single a).symm
      _ = ∏ e : E, χ (Pi.single e (a e)) := apply_sum χ _ _
      _ = 1 := by simp only [h, Finset.prod_const_one]
      _ = (0 : AddChar (E → G) ℂ) a := rfl

end Hypertrees.CharacterAssignment

#print axioms Hypertrees.CharacterAssignment.uniform_expect_centered_product
