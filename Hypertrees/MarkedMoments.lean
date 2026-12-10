import Hypertrees.FiniteLaw
import Hypertrees.Sampling
import Hypertrees.QuotientRelations
import Mathlib.Data.Fintype.Pi

/-!
# The finite marked-moment identity

This module identifies the expected number of surjections after quotienting
by random relations with a sum of vanishing-event probabilities. It also
proves the factor multiplying the sampling error: the number of original
surjections. Thus a replacement-error bound cannot be used without its
surjection weight.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

variable {A G I : Type*} [AddCommGroup A] [AddCommGroup G]
variable [Fintype A] [Fintype G] [Fintype I]
variable [DecidableEq I]

local instance markedMomentsFiniteHom : Finite (A →+ G) :=
  Finite.of_injective (fun f : A →+ G => (f : A → G)) DFunLike.coe_injective

local instance markedMomentsFintypeSurjection : Fintype (Surjection A G) := Fintype.ofFinite _

/-- A moment written in terms of the marked relations in the original group. -/
def markedMoment (μ : FiniteLaw (I → A)) : ℝ :=
  ∑ φ : Surjection A G, μ.prob (fun x => ∀ i, φ.val (x i) = 0)

/-- The expected number of surjections from the quotient by the sampled relations. -/
def quotientMoment (μ : FiniteLaw (I → A)) : ℝ :=
  ∑ x, μ x * (Nat.card (Surjection (A ⧸ relationSubgroup x) G) : ℝ)

omit [DecidableEq I] in
theorem card_surjections_quotient_eq_sum (x : I → A) :
    (Nat.card (Surjection (A ⧸ relationSubgroup x) G) : ℝ) =
      ∑ φ : Surjection A G, if ∀ i, φ.val (x i) = 0 then 1 else 0 := by
  rw [card_surjections_quotient, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- This is an exact finite identity, before any limiting argument. -/
theorem quotientMoment_eq_markedMoment (μ : FiniteLaw (I → A)) :
    quotientMoment (G := G) μ = markedMoment (G := G) μ := by
  unfold quotientMoment markedMoment
  simp_rw [card_surjections_quotient_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  unfold FiniteLaw.prob
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

/-- Total variation controls the error for each surjection; summing produces
the full surjection count, which is essential in the paper's averaging step. -/
theorem markedMoment_error_le (μ ν : FiniteLaw (I → A)) :
    |markedMoment (G := G) μ - markedMoment (G := G) ν| ≤
      (Nat.card (Surjection A G) : ℝ) * μ.tv ν := by
  unfold markedMoment
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ φ : Surjection A G,
        (μ.prob (fun x => ∀ i, φ.val (x i) = 0) -
         ν.prob (fun x => ∀ i, φ.val (x i) = 0))|
      ≤ ∑ φ : Surjection A G,
        |μ.prob (fun x => ∀ i, φ.val (x i) = 0) -
         ν.prob (fun x => ∀ i, φ.val (x i) = 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Surjection A G, μ.tv ν :=
      Finset.sum_le_sum fun φ _ => μ.abs_prob_sub_le_tv ν _
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem quotientMoment_error_le (μ ν : FiniteLaw (I → A)) :
    |quotientMoment (G := G) μ - quotientMoment (G := G) ν| ≤
      (Nat.card (Surjection A G) : ℝ) * μ.tv ν := by
  simpa only [quotientMoment_eq_markedMoment] using markedMoment_error_le (G := G) μ ν

set_option maxHeartbeats 800000 in
/-- With independent sampled relations, the marked moment is the sum of the
`u`th powers of the zero masses of their images. -/
theorem quotientMoment_iid (ν : FiniteLaw A) (u : ℕ) :
    quotientMoment (A := A) (G := G) (I := Fin u) (ν.iid u) =
      ∑ φ : Surjection A G, (FiniteLaw.map φ.val ν (0 : G)) ^ u := by
  rw [quotientMoment_eq_markedMoment]
  unfold markedMoment
  apply Finset.sum_congr rfl
  intro φ _
  exact FiniteLaw.prob_iid_forall_image_eq ν φ.val 0 u

end Hypertrees

#print axioms Hypertrees.quotientMoment_eq_markedMoment
#print axioms Hypertrees.quotientMoment_error_le
#print axioms Hypertrees.quotientMoment_iid
