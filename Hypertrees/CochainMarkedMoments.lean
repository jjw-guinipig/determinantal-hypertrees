import Hypertrees.CochainBoundaryLaw

/-!
# The finite marked cochain identity

The statistic is the genuine law of a uniformly oriented missing triangle
under a surjection from integral homology. Fixed face cardinality makes the
law attached to a descending cochain class independent of the initial face
set. Finite Fubini then gives the marked cochain sum of §3.1.
-/

open scoped BigOperators Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.CochainMarkedMoments

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

instance fintypeHomologySurjection (Y : Finset (Triangle (n+1))) :
    Fintype (Surjection (FirstHomology (Y : Set (Triangle (n+1)))) G) :=
  Fintype.ofEquiv
    {c : SurjectiveClass n G // CochainClass.Descends (Y : Set (Triangle (n+1))) c.val}
    (FirstHomology.surjectionEquiv (Y : Set (Triangle (n+1)))).symm

/-- The actual conditional image law, with an immaterial point-mass fallback
when a face set leaves no missing triangle. -/
def imageLaw (Y : Finset (Triangle (n+1)))
    (φ : FirstHomology (Y : Set (Triangle (n+1))) →+ G) : FiniteLaw G :=
  if h : Nonempty (MissingTriangle Y) then
    letI := h
    BoundarySampling.singleLaw Y φ
  else FiniteLaw.pure 0

omit [Fintype G] in
theorem class_evaluate_boundary (Y : Finset (Triangle (n+1)))
    (φ : Surjection (FirstHomology (Y : Set (Triangle (n+1)))) G)
    (t : Triangle (n+1)) :
    CochainClass.evaluate
      ((FirstHomology.surjectionEquiv (Y : Set (Triangle (n+1)))) φ).val.val t.boundary =
        φ.val (FirstHomology.boundaryClass (Y : Set (Triangle (n+1))) t) := by
  change CycleLattice.evaluate (CycleLattice.ofHom
    (φ.val.comp (QuotientAddGroup.mk' (boundarySubgroup (Y : Set (Triangle (n+1)))))))
      t.boundary = _
  rw [CycleLattice.evaluate_ofHom]
  rfl

theorem imageLaw_eq_classLaw (Y : Finset (Triangle (n+1)))
    (φ : Surjection (FirstHomology (Y : Set (Triangle (n+1)))) G) :
    imageLaw Y φ.val = CochainBoundaryLaw.missingLaw Y
      ((FirstHomology.surjectionEquiv (Y : Set (Triangle (n+1)))) φ).val.val := by
  unfold imageLaw CochainBoundaryLaw.missingLaw
  split_ifs with h
  · unfold BoundarySampling.singleLaw CochainBoundaryLaw.directMissingLaw
    congr 1
    funext x
    cases hb : x.2 <;>
      simp [BoundarySampling.orientedImage, BoundarySampling.orientedBoundaryClass,
        CochainBoundaryLaw.orientedValue, hb, class_evaluate_boundary]
  · rfl

/-- The marked sum over the actual surjections from the homology group. -/
def markedSum (Y : Finset (Triangle (n+1))) (F : FiniteLaw G → ℝ) : ℝ :=
  ∑ φ : Surjection (FirstHomology (Y : Set (Triangle (n+1)))) G, F (imageLaw Y φ.val)

theorem markedSum_eq_classSum (Y : Finset (Triangle (n+1))) (F : FiniteLaw G → ℝ) :
    markedSum Y F =
      ∑ c : SurjectiveClass n G,
        if Y ⊆ c.val.allowedTriangles then F (CochainBoundaryLaw.missingLaw Y c.val) else 0 := by
  unfold markedSum
  simp_rw [imageLaw_eq_classLaw]
  rw [(FirstHomology.surjectionEquiv (Y : Set (Triangle (n+1)))).sum_comp
    (fun c => F (CochainBoundaryLaw.missingLaw Y c.val.val))]
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun c : SurjectiveClass n G =>
      CochainClass.Descends (Y : Set (Triangle (n+1))) c.val)) (by simp)
    (fun c => F (CochainBoundaryLaw.missingLaw Y c.val))]
  simp [Finset.sum_filter, CochainClass.descends_iff_subset_allowed]

/-- A face set smaller than the full triangle population leaves a missing triangle. -/
theorem missing_nonempty_of_card_lt (Y : Finset (Triangle (n+1)))
    (hY : Y.card < Fintype.card (Triangle (n+1))) : Nonempty (MissingTriangle Y) := by
  apply Fintype.card_pos_iff.mp
  change 0 < Fintype.card {t : Triangle (n+1) // t ∉ Y}
  have h := FiniteLaw.card_removed_add Y
  omega

/-- The law attached to a cochain class with positive descent probability.
A zero-probability class is assigned a harmless point mass. -/
def classLaw (μ : FiniteLaw (Finset (Triangle (n+1))))
    (c : CochainClass (n+1) G) : FiniteLaw G :=
  if h : ∃ Y, 0 < μ Y ∧ Y ⊆ c.allowedTriangles then
    CochainBoundaryLaw.missingLaw (Classical.choose h) c
  else FiniteLaw.pure 0

theorem classLaw_eq_missingLaw (μ : FiniteLaw (Finset (Triangle (n+1))))
    {r : ℕ} (hcard : ∀ Y, 0 < μ Y → Y.card = r)
    (hr : r < Fintype.card (Triangle (n+1)))
    (Y : Finset (Triangle (n+1))) (c : CochainClass (n+1) G)
    (hY : 0 < μ Y) (hc : Y ⊆ c.allowedTriangles) :
    classLaw μ c = CochainBoundaryLaw.missingLaw Y c := by
  have he : ∃ Z, 0 < μ Z ∧ Z ⊆ c.allowedTriangles := ⟨Y, hY, hc⟩
  rw [classLaw, dite_eq_left he]
  let Z := Classical.choose he
  have hZ := Classical.choose_spec he
  let := missing_nonempty_of_card_lt Y (by rw [hcard Y hY]; exact hr)
  let := missing_nonempty_of_card_lt Z (by rw [hcard Z hZ.1]; exact hr)
  exact CochainBoundaryLaw.missingLaw_eq_of_card_eq Z Y c hZ.2 hc
    ((hcard Z hZ.1).trans (hcard Y hY).symm)

/-- The finite marked cochain identity. No continuity assumption is needed
for this finite step; continuity enters only in the unproved limit estimates. -/
theorem marked_moment_eq_sum (μ : FiniteLaw (Finset (Triangle (n+1))))
    {r : ℕ} (hcard : ∀ Y, 0 < μ Y → Y.card = r)
    (hr : r < Fintype.card (Triangle (n+1))) (F : FiniteLaw G → ℝ) :
    μ.expect (fun Y => markedSum Y F) =
      ∑ c : SurjectiveClass n G,
        CochainMoments.descentProbability μ c.val * F (classLaw μ c.val) := by
  unfold FiniteLaw.expect
  simp_rw [markedSum_eq_classSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  unfold CochainMoments.descentProbability FiniteLaw.prob
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro Y _
  by_cases hc : Y ⊆ c.val.allowedTriangles
  · by_cases hY : 0 < μ Y
    · rw [classLaw_eq_missingLaw μ hcard hr Y c.val hY hc]
      simp [hc]
    · have hz : μ Y = 0 := le_antisymm (le_of_not_gt hY) (μ.nonneg Y)
      simp [hz]
  · simp [hc]

/-- Restricting the right hand side to positive descent probabilities gives
exactly the summation convention used in the manuscript. -/
theorem marked_moment_eq_sum_positive (μ : FiniteLaw (Finset (Triangle (n+1))))
    {r : ℕ} (hcard : ∀ Y, 0 < μ Y → Y.card = r)
    (hr : r < Fintype.card (Triangle (n+1))) (F : FiniteLaw G → ℝ) :
    μ.expect (fun Y => markedSum Y F) =
      ∑ c : SurjectiveClass n G,
        if 0 < CochainMoments.descentProbability μ c.val then
          CochainMoments.descentProbability μ c.val * F (classLaw μ c.val) else 0 := by
  rw [marked_moment_eq_sum μ hcard hr F]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : 0 < CochainMoments.descentProbability μ c.val
  · simp [h]
  · have hz : CochainMoments.descentProbability μ c.val = 0 :=
      le_antisymm (le_of_not_gt h) (μ.prob_nonneg _)
    simp [hz]

/-- The observed law under a surjection of the actual primary homology group.
The projection is the proved canonical primary projection. -/
def primaryImageLaw (Y : Finset (Triangle (n+1)))
    [Finite (FirstHomology (Y : Set (Triangle (n+1))))]
    {p : ℕ} [Fact p.Prime]
    (φ : PrimaryPart (FirstHomology (Y : Set (Triangle (n+1)))) p →+ G) : FiniteLaw G :=
  imageLaw Y (φ.comp (PrimaryComponent.projection
    (FirstHomology (Y : Set (Triangle (n+1)))) p))

instance fintypePrimaryHomologySurjection (Y : Finset (Triangle (n+1)))
    [Finite (FirstHomology (Y : Set (Triangle (n+1))))] (p : ℕ) :
    Fintype (Surjection (PrimaryPart (FirstHomology (Y : Set (Triangle (n+1)))) p) G) := by
  let : Finite (PrimaryPart (FirstHomology (Y : Set (Triangle (n+1)))) p →+ G) :=
    Finite.of_injective (fun f => (f :
      PrimaryPart (FirstHomology (Y : Set (Triangle (n+1)))) p → G)) DFunLike.coe_injective
  exact Fintype.ofFinite _

/-- The marked sum over primary homology, without using integral homology as
an unproved surrogate. -/
def primaryMarkedSum (Y : Finset (Triangle (n+1)))
    [Finite (FirstHomology (Y : Set (Triangle (n+1))))]
    {p : ℕ} [Fact p.Prime] (_hG : IsAddPGroup p G) (F : FiniteLaw G → ℝ) : ℝ :=
  ∑ φ : Surjection (PrimaryPart (FirstHomology (Y : Set (Triangle (n+1)))) p) G,
    F (primaryImageLaw Y φ.val)

theorem primaryMarkedSum_eq_markedSum (Y : Finset (Triangle (n+1)))
    [Finite (FirstHomology (Y : Set (Triangle (n+1))))]
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) (F : FiniteLaw G → ℝ) :
    primaryMarkedSum Y hG F = markedSum Y F := by
  let e := PrimaryComponent.surjectionEquiv
    (H := FirstHomology (Y : Set (Triangle (n+1)))) hG
  have hs := e.sum_comp (fun φ => F (primaryImageLaw Y φ.val))
  change (∑ φ : Surjection (PrimaryPart (FirstHomology (Y : Set (Triangle (n+1)))) p) G,
    F (primaryImageLaw Y φ.val)) = _
  calc
    _ = ∑ φ : Surjection (FirstHomology (Y : Set (Triangle (n+1)))) G,
        F (primaryImageLaw Y (e φ).val) := hs.symm
    _ = markedSum Y F := by
      apply Finset.sum_congr rfl
      intro φ _
      apply congrArg F
      apply congrArg (imageLaw Y)
      exact (PrimaryComponent.homEquiv hG).left_inv φ.val

end Hypertrees.CochainMarkedMoments
