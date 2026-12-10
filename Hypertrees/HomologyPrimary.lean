import Hypertrees.Homology
import Hypertrees.PrimaryComponent

/-!
# Primary homology, cochain descent, and additional faces

These statements use the actual primary subgroup of the concrete integral
homology group. Finiteness of that homology group is an explicit hypothesis;
establishing it from the hypertree condition is a separate step.
-/

noncomputable section

namespace Hypertrees.FirstHomology

variable {n p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G]

/-- The primary component of the integral boundary class of a triangle. -/
def primaryBoundaryClass (Y : Set (Triangle n)) [Finite (FirstHomology Y)]
    (t : Triangle n) : PrimaryPart (FirstHomology Y) p :=
  PrimaryComponent.projection (FirstHomology Y) p (boundaryClass Y t)

/-- The primary homology after adjoining faces is the quotient of the original
primary homology by their actual projected boundary classes. -/
def primaryFillingEquiv (Y S : Set (Triangle n)) [Finite (FirstHomology Y)] :
    PrimaryPart (FirstHomology (Y ∪ S)) p ≃+
      (PrimaryPart (FirstHomology Y) p ⧸
        relationSubgroup (fun t : S => primaryBoundaryClass (p := p) Y t.val)) :=
  (PrimaryComponent.equiv (fillingEquiv Y S)).trans
    (PrimaryComponent.quotientRelationsEquiv (fun t : S => boundaryClass Y t.val))

/-- Restriction to primary homology, followed by concrete cochain descent. -/
def primaryHomEquiv (Y : Set (Triangle (n+1))) [Finite (FirstHomology Y)]
    (hG : IsAddPGroup p G) :
    (PrimaryPart (FirstHomology Y) p →+ G) ≃
      {c : CochainClass (n+1) G // CochainClass.Descends Y c} :=
  (PrimaryComponent.homEquiv hG).symm.trans (homEquiv Y)

/-- The exact p-primary surjection/cochain correspondence in the manuscript. -/
def primarySurjectionEquiv (Y : Set (Triangle (n+1))) [Finite (FirstHomology Y)]
    (hG : IsAddPGroup p G) :
    Surjection (PrimaryPart (FirstHomology Y) p) G ≃
      {c : {c : CochainClass (n+1) G // CochainClass.Surjective c} //
        CochainClass.Descends Y c.val} :=
  (PrimaryComponent.surjectionEquiv hG).symm.trans (surjectionEquiv Y)

theorem card_primary_surjections (Y : Set (Triangle (n+1))) [Finite (FirstHomology Y)]
    (hG : IsAddPGroup p G) :
    Nat.card (Surjection (PrimaryPart (FirstHomology Y) p) G) =
      Nat.card {c : {c : CochainClass (n+1) G // CochainClass.Surjective c} //
        CochainClass.Descends Y c.val} :=
  Nat.card_congr (primarySurjectionEquiv Y hG)

end Hypertrees.FirstHomology
