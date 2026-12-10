import Hypertrees.FillingProcess
import Hypertrees.HypertreeMarkedMoments
import Hypertrees.MarkedTV

/-!
# The finite reductions behind both main results

All quantities below belong to the actual hypertree and filling probability
spaces. The replacement error retains the expected number of original
surjections. The marked-TV bound uses the original primary homology, with
no substitution of a fixed proxy group.
-/

open scoped BigOperators Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Hypertree

variable {n : ℕ} [Fact (3 ≤ n)]
variable {p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem primaryImageLaw_eq_map (T : Hypertree n) (φ : T.PrimaryHomology p →+ G) :
    CochainMarkedMoments.primaryImageLaw T.faces φ =
      FiniteLaw.map φ (T.singlePrimaryLaw p) := by
  unfold CochainMarkedMoments.primaryImageLaw CochainMarkedMoments.imageLaw
  rw [dite_eq_left (inferInstance : Nonempty (MissingTriangle T.faces))]
  exact (BoundarySampling.singleLaw_comp T.faces
    (PrimaryComponent.projection T.Homology p) φ).symm

omit [Fact (3 ≤ n)] in
theorem primaryMarkedSum_one (T : Hypertree n) (hG : IsAddPGroup p G) :
    CochainMarkedMoments.primaryMarkedSum T.faces hG (fun _ => 1) =
      (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) := by
  simp [CochainMarkedMoments.primaryMarkedSum, Nat.card_eq_fintype_card]

theorem primaryMarkedSum_zero_pow (T : Hypertree n) (hG : IsAddPGroup p G) (u : ℕ) :
    CochainMarkedMoments.primaryMarkedSum T.faces hG (fun ν => ν (0 : G) ^ u) =
      quotientMoment (G := G) (FiniteLaw.iid (T.singlePrimaryLaw p) u) := by
  rw [quotientMoment_iid]
  unfold CochainMarkedMoments.primaryMarkedSum
  simp_rw [primaryImageLaw_eq_map]

theorem conditional_moment_error (T : Hypertree n) (hG : IsAddPGroup p G)
    (u : ℕ) (hu : u ≤ n.choose 3) :
    |quotientMoment (G := G) (T.primaryLaw p u hu) -
      CochainMarkedMoments.primaryMarkedSum T.faces hG (fun ν => ν (0 : G) ^ u)| ≤
      (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) *
        ((u.choose 2 : ℝ) / (n.choose 3 : ℝ)) := by
  rw [primaryMarkedSum_zero_pow]
  have h := quotientMoment_error_le (G := G) (T.primaryLaw p u hu)
    (FiniteLaw.iid (T.singlePrimaryLaw p) u)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [primaryLaw_eq_jointLaw]
  simpa only [missing_count T, singlePrimaryLaw] using BoundarySampling.joint_tv_iid_le
    T.faces (PrimaryComponent.projection T.Homology p) u (by rw [missing_count T]; exact hu)

/-- Averaged replacement error for the actual filled primary homology moment. -/
theorem process_moment_error (hG : IsAddPGroup p G) (u : ℕ) (hu : u ≤ n.choose 3) :
    |(processLaw u hu).expect (fun s => (Nat.card (Surjection
      (PrimaryPart (FirstHomology
        (s.1.filledFaces s.2 : Set (Triangle (n + 1)))) p) G) : ℝ)) -
      (law n).expect (fun T =>
        CochainMarkedMoments.primaryMarkedSum T.faces hG (fun ν => ν (0 : G) ^ u))| ≤
      ((u.choose 2 : ℝ) / (n.choose 3 : ℝ)) *
        (law n).expect (fun T => (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ)) := by
  rw [process_moment_eq]
  apply FiniteLaw.expect_error_le
  intro T
  simpa only [mul_comm] using conditional_moment_error T hG u hu

/-- The finite joint-TV reduction, averaged over the actual initial hypertree. -/
theorem expected_primary_tv_bound (u : ℕ) (hu : u ≤ n.choose 3) :
    (law n).expect (fun T => FiniteLaw.tv (T.primaryLaw p u hu)
      (FiniteLaw.iid (FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)) u)) ≤
      (u.choose 2 : ℝ) / (n.choose 3 : ℝ) +
        (u : ℝ) * (law n).expect (fun T =>
          FiniteLaw.tv (T.singlePrimaryLaw p) FiniteLaw.uniform) := by
  calc
    _ ≤ (law n).expect (fun T => (u.choose 2 : ℝ) / (n.choose 3 : ℝ) +
        (u : ℝ) * FiniteLaw.tv (T.singlePrimaryLaw p) FiniteLaw.uniform) :=
      FiniteLaw.expect_mono (law n) (fun T => primary_tv_bound T p u hu)
    _ = _ := by rw [FiniteLaw.expect_add, FiniteLaw.expect_const,
        FiniteLaw.expect_const_mul]

theorem primaryMarkedSum_tv (T : Hypertree n) (hG : IsAddPGroup p G) :
    CochainMarkedMoments.primaryMarkedSum T.faces hG
      (fun ν => ν.tv (FiniteLaw.uniform : FiniteLaw G)) =
        markedTV (G := G) (T.singlePrimaryLaw p) := by
  unfold CochainMarkedMoments.primaryMarkedSum markedTV
  simp_rw [primaryImageLaw_eq_map]

/-- Marked moments control TV on each fixed actual isomorphism class. -/
theorem expected_class_tv_bound (hG : IsAddPGroup p G) :
    (law n).expect (fun T => if Nonempty (T.PrimaryHomology p ≃+ G) then
      FiniteLaw.tv (T.singlePrimaryLaw p) FiniteLaw.uniform else 0) ≤
      (law n).expect (fun T => CochainMarkedMoments.primaryMarkedSum T.faces hG
        (fun ν => ν.tv (FiniteLaw.uniform : FiniteLaw G))) := by
  simp_rw [primaryMarkedSum_tv]
  exact expect_class_indicator_tv_le_markedTV (law n)
    (fun T => T.PrimaryHomology p) (fun T => T.singlePrimaryLaw p)

end Hypertrees.Hypertree
