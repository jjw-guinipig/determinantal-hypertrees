import Hypertrees.HomologyPrimary
import Hypertrees.BoundaryCokernel
import Hypertrees.SparseMomentReduction

/-!
# Exact finite cochain expressions for surjection moments

The cochains and homology groups in this file are the concrete objects of
`Homology.lean`. The interchange of two finite sums turns the actual number
of surjections into a sum of containment probabilities. Primary homology is
handled on the positive-mass support, where its finiteness has been proved.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

namespace CochainClass

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- Triangles on which the cochain class has zero boundary value. -/
def allowedTriangles (c : CochainClass (n+1) G) : Finset (Triangle (n+1)) :=
  Finset.univ.filter (fun t => evaluate c t.boundary = 0)

@[simp] theorem mem_allowedTriangles (c : CochainClass (n+1) G)
    (t : Triangle (n+1)) :
    t ∈ allowedTriangles c ↔ evaluate c t.boundary = 0 := by
  simp [allowedTriangles]

theorem descends_iff_subset_allowed (Y : Finset (Triangle (n+1)))
    (c : CochainClass (n+1) G) :
    Descends (Y : Set (Triangle (n+1))) c ↔ Y ⊆ allowedTriangles c := by
  constructor
  · intro h t ht
    exact (mem_allowedTriangles c t).2 (h ⟨t, ht⟩)
  · intro h t
    exact (mem_allowedTriangles c t.val).1 (h t.property)

end CochainClass

/-- The finite set called `\mathcal G` in the paper. -/
abbrev SurjectiveClass (n : ℕ) (G : Type*) [AddCommGroup G] :=
  {c : CochainClass (n+1) G // CochainClass.Surjective c}

namespace CochainMoments

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The exact containment probability `P_n(f)`, for any law on face sets. -/
def descentProbability (μ : FiniteLaw (Finset (Triangle (n+1))))
    (c : CochainClass (n+1) G) : ℝ :=
  μ.prob (fun Y => Y ⊆ c.allowedTriangles)

theorem card_surjections_eq_sum (Y : Finset (Triangle (n+1))) :
    (Nat.card (Surjection (FirstHomology (Y : Set (Triangle (n+1)))) G) : ℝ) =
      ∑ c : SurjectiveClass n G, if Y ⊆ c.val.allowedTriangles then 1 else 0 := by
  rw [FirstHomology.card_surjections, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [CochainClass.descends_iff_subset_allowed]

/-- Finite Fubini gives the unmarked moment identity without an asymptotic
assumption or a replacement of the homology group by a proxy. -/
theorem surjection_moment_eq_sum (μ : FiniteLaw (Finset (Triangle (n+1)))) :
    μ.expect (fun Y =>
      (Nat.card (Surjection (FirstHomology (Y : Set (Triangle (n+1)))) G) : ℝ)) =
      ∑ c : SurjectiveClass n G, descentProbability μ c.val := by
  unfold FiniteLaw.expect descentProbability
  simp_rw [card_surjections_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  unfold FiniteLaw.prob
  apply Finset.sum_congr rfl
  intro Y _
  split_ifs <;> simp

/-- On a law supported on finite first homology, the same formula computes
the actual `p`-primary surjection moment. Zero-mass configurations impose no
finiteness assumption. -/
theorem primary_surjection_moment_eq_sum
    (μ : FiniteLaw (Finset (Triangle (n+1))))
    (hfinite : ∀ Y, 0 < μ Y → Finite (FirstHomology (Y : Set (Triangle (n+1)))))
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) :
    μ.expect (fun Y => (Nat.card (Surjection
      (PrimaryPart (FirstHomology (Y : Set (Triangle (n+1)))) p) G) : ℝ)) =
      ∑ c : SurjectiveClass n G, descentProbability μ c.val := by
  calc
    _ = μ.expect (fun Y =>
        (Nat.card (Surjection (FirstHomology (Y : Set (Triangle (n+1)))) G) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro Y _
      by_cases hY : 0 < μ Y
      · let := hfinite Y hY
        congr 1
        exact congrArg (fun k : ℕ => (k : ℝ))
          (PrimaryComponent.card_surjections
            (H := FirstHomology (Y : Set (Triangle (n+1)))) hG).symm
      · have hz : μ Y = 0 := le_antisymm (le_of_not_gt hY) (μ.nonneg Y)
        simp [hz]
    _ = _ := surjection_moment_eq_sum μ

/-- The manuscript's exact moment formula for the actual determinantal
triangle-boundary distribution. -/
theorem determinantal_primary_moment_eq_sum
    (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) :
    (BoundaryModel.law n).expect (fun Y => (Nat.card (Surjection
      (PrimaryPart (FirstHomology (Y : Set (Triangle (n+1)))) p) G) : ℝ)) =
      ∑ c : SurjectiveClass n G, descentProbability (BoundaryModel.law n) c.val :=
  primary_surjection_moment_eq_sum (BoundaryModel.law n)
    BoundaryModel.finite_homology_of_pos hG

omit [Fintype G] in
/-- The same `P_n(f)` is the determinant ratio of the allowed columns. -/
theorem determinantal_descent_probability (n : ℕ)
    (c : CochainClass (n+1) G) :
    descentProbability (BoundaryModel.law n) c =
      ((Determinantal.restrictColumns (BoundaryModel.matrix n) c.allowedTriangles) *
        (Determinantal.restrictColumns (BoundaryModel.matrix n)
          c.allowedTriangles).transpose).det /
      (BoundaryModel.matrix n * (BoundaryModel.matrix n).transpose).det :=
  BoundaryModel.containment_probability n c.allowedTriangles

end CochainMoments
end Hypertrees
