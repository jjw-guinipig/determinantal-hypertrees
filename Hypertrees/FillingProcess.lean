import Hypertrees.HypertreeLaw
import Hypertrees.BoundarySampling
import Hypertrees.FiniteKernel

/-!
# The actual random filling process

The initial state is a genuine hypertree. Conditional on it, we draw distinct
missing triangles and independent orientations. The dependent sample space
keeps the original hypertree together with these draws. Its filled first
homology and its primary relations are connected by an actual group
isomorphism, not by a definition of one group in terms of the other.
-/

open scoped BigOperators Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees

/-- Transport a surjection along an actual isomorphism of its source. -/
def surjectionDomainEquiv {A B G : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup G] (e : A ≃+ B) : Surjection A G ≃ Surjection B G where
  toFun φ := ⟨φ.val.comp e.symm.toAddMonoidHom, φ.property.comp e.symm.surjective⟩
  invFun φ := ⟨φ.val.comp e.toAddMonoidHom, φ.property.comp e.surjective⟩
  left_inv φ := by
    apply Subtype.ext
    ext a
    simp
  right_inv φ := by
    apply Subtype.ext
    ext b
    simp

namespace Hypertree

variable {n : ℕ}

abbrev Homology (T : Hypertree n) :=
  FirstHomology (T.faces : Set (Triangle (n + 1)))

abbrev PrimaryHomology (T : Hypertree n) (p : ℕ) := PrimaryPart T.Homology p

instance primaryFintype (T : Hypertree n) (p : ℕ) : Fintype (T.PrimaryHomology p) :=
  Fintype.ofFinite _

theorem missing_count (T : Hypertree n) :
    Fintype.card (MissingTriangle T.faces) = n.choose 3 := by
  simpa only [Nat.add_sub_cancel] using MissingTriangle.card (by omega : 1 ≤ n + 1)
    T.faces (by simpa using T.card_faces)

instance missingNonempty [Fact (3 ≤ n)] (T : Hypertree n) :
    Nonempty (MissingTriangle T.faces) := by
  apply Fintype.card_pos_iff.mp
  rw [missing_count]
  exact Nat.choose_pos Fact.out

/-- Ordered draws with their independent orientation choices. -/
def FillingSample (T : Hypertree n) (u : ℕ) :=
  (Fin u → MissingTriangle T.faces) × (Fin u → Bool)

instance (T : Hypertree n) (u : ℕ) : Fintype (T.FillingSample u) :=
  inferInstanceAs (Fintype ((Fin u → MissingTriangle T.faces) × (Fin u → Bool)))

/-- The conditional sampling distribution, with no repeated missing triangle. -/
def samplingLaw [Fact (3 ≤ n)] (T : Hypertree n) (u : ℕ) (hu : u ≤ n.choose 3) :
    FiniteLaw (T.FillingSample u) :=
  FiniteLaw.prod (FiniteLaw.withoutReplacement u (by rw [missing_count T]; exact hu))
    (FiniteLaw.iid (FiniteLaw.uniform : FiniteLaw Bool) u)

/-- The filled complex is the union with the actual sampled triangles. -/
def filledFaces (T : Hypertree n) {u : ℕ} (s : T.FillingSample u) :
    Finset (Triangle (n + 1)) :=
  T.faces ∪ Finset.univ.image (fun i => (s.1 i).val)

theorem filledFaces_coe (T : Hypertree n) {u : ℕ} (s : T.FillingSample u) :
    (T.filledFaces s : Set (Triangle (n + 1))) =
      (T.faces : Set (Triangle (n + 1))) ∪ Set.range (fun i => (s.1 i).val) := by
  ext t
  simp [filledFaces]

/-- The sampled classes are in the original primary homology group. -/
def primaryClasses (T : Hypertree n) (p : ℕ) [Fact p.Prime] {u : ℕ}
    (s : T.FillingSample u) : Fin u → T.PrimaryHomology p := fun i =>
  PrimaryComponent.projection T.Homology p
    (BoundarySampling.orientedBoundaryClass
      (T.faces : Set (Triangle (n + 1))) (s.1 i).val (s.2 i))

/-- Actual primary homology of the filled complex is the quotient by these classes. -/
def primaryFillingEquiv (T : Hypertree n) (p : ℕ) [Fact p.Prime] {u : ℕ}
    (s : T.FillingSample u) :
    PrimaryPart (FirstHomology (T.filledFaces s : Set (Triangle (n + 1)))) p ≃+
      (T.PrimaryHomology p ⧸ relationSubgroup (T.primaryClasses p s)) := by
  rw [filledFaces_coe]
  exact BoundarySampling.primaryFillingOrientedEquiv
    (T.faces : Set (Triangle (n + 1))) p (fun i => (s.1 i).val) s.2

/-- The conditional law of the primary boundary relations. -/
def primaryLaw [Fact (3 ≤ n)] (T : Hypertree n) (p : ℕ) [Fact p.Prime]
    (u : ℕ) (hu : u ≤ n.choose 3) : FiniteLaw (Fin u → T.PrimaryHomology p) :=
  FiniteLaw.map (T.primaryClasses p) (T.samplingLaw u hu)

theorem primaryLaw_eq_jointLaw [Fact (3 ≤ n)] (T : Hypertree n)
    (p : ℕ) [Fact p.Prime] (u : ℕ) (hu : u ≤ n.choose 3) :
    T.primaryLaw p u hu = BoundarySampling.jointLaw T.faces
      (PrimaryComponent.projection T.Homology p) u (by rw [missing_count T]; exact hu) := rfl

def singlePrimaryLaw [Fact (3 ≤ n)] (T : Hypertree n) (p : ℕ) [Fact p.Prime] :
    FiniteLaw (T.PrimaryHomology p) :=
  BoundarySampling.singleLaw T.faces (PrimaryComponent.projection T.Homology p)

theorem primary_tv_bound [Fact (3 ≤ n)] (T : Hypertree n)
    (p : ℕ) [Fact p.Prime] (u : ℕ) (hu : u ≤ n.choose 3) :
    FiniteLaw.tv (T.primaryLaw p u hu)
        (FiniteLaw.iid (FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)) u) ≤
      (u.choose 2 : ℝ) / (n.choose 3 : ℝ) +
        (u : ℝ) * FiniteLaw.tv (T.singlePrimaryLaw p) FiniteLaw.uniform := by
  rw [primaryLaw_eq_jointLaw]
  simpa only [missing_count T, singlePrimaryLaw] using BoundarySampling.joint_tv_uniform_le T.faces
    (PrimaryComponent.projection T.Homology p) u (by rw [missing_count T]; exact hu)

/-- The full probability space, including the original random hypertree. -/
def ProcessSample (n u : ℕ) := (T : Hypertree n) × T.FillingSample u

instance (n u : ℕ) : Fintype (ProcessSample n u) :=
  inferInstanceAs (Fintype ((T : Hypertree n) × T.FillingSample u))

def processLaw [Fact (3 ≤ n)] (u : ℕ) (hu : u ≤ n.choose 3) :
    FiniteLaw (ProcessSample n u) :=
  FiniteLaw.sigma (law n) (fun T => T.samplingLaw u hu)

theorem process_initial_law [Fact (3 ≤ n)] (u : ℕ) (hu : u ≤ n.choose 3) :
    FiniteLaw.map Sigma.fst (processLaw u hu) = law n :=
  FiniteLaw.map_fst_sigma _ _

/-- The filled homology moment is the average of the exact conditional quotient moments. -/
theorem process_moment_eq [Fact (3 ≤ n)] (p : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Fintype G] (u : ℕ) (hu : u ≤ n.choose 3) :
    (processLaw u hu).expect (fun s => (Nat.card (Surjection
      (PrimaryPart (FirstHomology
        (s.1.filledFaces s.2 : Set (Triangle (n + 1)))) p) G) : ℝ)) =
      (law n).expect (fun T => quotientMoment (G := G) (T.primaryLaw p u hu)) := by
  rw [processLaw, FiniteLaw.expect_sigma]
  apply Finset.sum_congr rfl
  intro T _
  congr 1
  unfold primaryLaw quotientMoment
  change _ = (FiniteLaw.map (T.primaryClasses p) (T.samplingLaw u hu)).expect _
  rw [FiniteLaw.expect_map]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply congrArg (fun k : ℕ => (k : ℝ))
  exact Nat.card_congr
    (surjectionDomainEquiv (T.primaryFillingEquiv p s))

end Hypertree
end Hypertrees
