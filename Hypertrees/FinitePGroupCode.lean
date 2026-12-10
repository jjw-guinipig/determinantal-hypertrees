import Hypertrees.PrimaryComponent
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Fintype.EquivFin

/-!
# Small representatives for finite abelian primary groups

A code carries an abelian group structure on `Fin m`. This gives a single
small type of representatives without quantifying over a universe of types.
Different codes may be isomorphic; finite-cover tightness does not require
choosing one canonical representative of every isomorphism class.
-/

noncomputable section

namespace Hypertrees

/-- A finite abelian `p`-group represented on a finite ordinal. -/
structure FinitePGroupCode (p : ℕ) where
  card : ℕ
  group : AddCommGroup (Fin card)
  isP : letI := group; IsAddPGroup p (Fin card)

namespace FinitePGroupCode

variable {p : ℕ}

def Carrier (C : FinitePGroupCode p) := Fin C.card

instance (C : FinitePGroupCode p) : AddCommGroup C.Carrier := C.group

instance (C : FinitePGroupCode p) : Fintype C.Carrier := inferInstanceAs (Fintype (Fin C.card))

theorem isAddPGroup (C : FinitePGroupCode p) : IsAddPGroup p C.Carrier := C.isP

/-- Every finite abelian `p`-group, in any universe, has one of these small
representatives. No classification theorem for finite abelian groups is used. -/
theorem exists_equiv (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : IsAddPGroup p G) :
    ∃ C : FinitePGroupCode p, Nonempty (G ≃+ C.Carrier) := by
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let : AddCommGroup (Fin (Fintype.card G)) := e.addCommGroup
  let : Add (Fin (Fintype.card G)) := e.add
  let a : G ≃+ Fin (Fintype.card G) := e.addEquiv.symm
  let C : FinitePGroupCode p :=
    { card := Fintype.card G, group := inferInstance, isP := hG.of_equiv a }
  exact ⟨C, ⟨a⟩⟩

end FinitePGroupCode
end Hypertrees

#print axioms Hypertrees.FinitePGroupCode.exists_equiv
