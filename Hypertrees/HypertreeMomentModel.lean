import Hypertrees.MainMomentLimit
import Hypertrees.PGroupMomentDeterminacy

/-! The actual filled primary homology as a finite random group model.
The encoding only changes the carrier type. Its moments and isomorphism
probabilities are exactly those of the original homology groups. -/

noncomputable section
open scoped Classical BigOperators Topology
open Filter
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Hypertree

open PGroupMoment

variable {p : ℕ} [Fact p.Prime]

abbrev FilledPrimary {n u : ℕ} (s : ProcessSample n u) (p : ℕ) :=
  PrimaryPart (FirstHomology (s.1.filledFaces s.2 : Set (Triangle (n+1)))) p

instance filledPrimaryFintype {n u : ℕ} (s : ProcessSample n u) :
    Fintype (FilledPrimary s p) :=
  Fintype.ofEquiv (s.1.PrimaryHomology p ⧸ relationSubgroup (s.1.primaryClasses p s.2))
    (s.1.primaryFillingEquiv p s.2).symm.toEquiv

def filledPrimaryCode {n u : ℕ} (s : ProcessSample n u) : FinitePGroupCode p :=
  codeOf (FilledPrimary s p) (PrimaryComponent.isAddPGroup _ p)

def filledPrimaryCodeEquiv {n u : ℕ} (s : ProcessSample n u) :
    FilledPrimary s p ≃+ (filledPrimaryCode (p := p) s).Carrier :=
  codeEquiv (FilledPrimary s p) (PrimaryComponent.isAddPGroup _ p)

def filledModel (p : ℕ) [Fact p.Prime] (u k : ℕ) : FiniteModel p where
  Sample := ProcessSample (k+u+3) u
  finiteSample := inferInstance
  law := tailProcessLaw u k
  value := filledPrimaryCode

theorem filledModel_surMoment (u k : ℕ) (G : Type*) [AddCommGroup G] :
    (filledModel p u k).surMoment G = (tailProcessLaw u k).expect
      (fun s => (Nat.card (Surjection (FilledPrimary s p) G) : ℝ)) := by
  unfold FiniteModel.surMoment FiniteModel.expectation
  change (tailProcessLaw u k).expect _ = _
  congr 1
  funext s
  change (Nat.card (Surjection (filledPrimaryCode (p := p) s).Carrier G) : ℝ)=_
  exact_mod_cast (Nat.card_congr (surjectionDomainEquiv (G := G)
    (filledPrimaryCodeEquiv (p := p) s))).symm

theorem filledModel_isoProb (u k : ℕ) (H : FinitePGroupCode p) :
    (filledModel p u k).isoProb H = (tailProcessLaw u k).prob
      (fun s => Nonempty (FilledPrimary s p ≃+ H.Carrier)) := by
  unfold FiniteModel.isoProb
  change (tailProcessLaw u k).prob _ = _
  congr 1
  funext s
  apply propext
  constructor
  · rintro ⟨e⟩
    exact ⟨(filledPrimaryCodeEquiv s).trans e⟩
  · rintro ⟨e⟩
    exact ⟨(filledPrimaryCodeEquiv s).symm.trans e⟩

theorem filledModel_moment_limit_of_marked
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup) (u : ℕ)
    (C : FinitePGroupCode p) :
    Tendsto (fun k => (filledModel p u k).surMoment C.Carrier) atTop
      (𝓝 ((Fintype.card C.Carrier : ℝ)^u)⁻¹) := by
  simpa only [filledModel_surMoment] using
    filled_moment_limit_of_marked C.isAddPGroup (hmarked C) u

/-- Transfer any independently computed reference-model limit to actual
filled primary homology. The only remaining random-hypertree input is C. -/
theorem filled_isoProb_limit_of_reference
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup) (u : ℕ)
    (N : ℕ → FiniteModel p)
    (hN : ∀ C : FinitePGroupCode p, Tendsto (fun k => (N k).surMoment C.Carrier)
      atTop (𝓝 ((Fintype.card C.Carrier : ℝ)^u)⁻¹))
    (H : FinitePGroupCode p) (L : ℝ)
    (hL : Tendsto (fun k => (N k).isoProb H) atTop (𝓝 L)) :
    Tendsto (fun k => (tailProcessLaw u k).prob
      (fun s => Nonempty (FilledPrimary s p ≃+ H.Carrier))) atTop (𝓝 L) := by
  have ha (C : FinitePGroupCode p) : ((Fintype.card C.Carrier : ℝ)^u)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    apply one_le_pow₀
    exact_mod_cast (Fintype.card_pos (α := C.Carrier))
  have h := isoProb_tendsto_of_same_moments (filledModel p u) N
    (fun C => ((Fintype.card C.Carrier : ℝ)^u)⁻¹) ha
    (filledModel_moment_limit_of_marked hmarked u) hN H L hL
  simpa only [filledModel_isoProb] using h

end Hypertrees.Hypertree
