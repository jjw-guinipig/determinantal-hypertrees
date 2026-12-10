import Hypertrees.CohenLenstraFromMarked

/-! The limiting law is stated for every actual finite abelian target,
independently of the finite-code carrier used by the moment theorem. -/

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

def additiveAutEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    (A ≃+ A) ≃ (B ≃+ B) where
  toFun f := e.symm.trans (f.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

namespace Hypertree

open PGroupMoment

variable {p : ℕ} [Fact p.Prime]

theorem filled_clLaw_arbitrary_of_marked
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup)
    (u : ℕ) (H : Type*) [AddCommGroup H] [Fintype H] (hH : IsAddPGroup p H) :
    Tendsto (fun k => (tailProcessLaw u k).prob
      (fun s => Nonempty (FilledPrimary s p ≃+ H))) atTop
        (𝓝 (clConstant (p : ℝ) u /
          ((Nat.card H : ℝ)^u*Nat.card (H ≃+ H)))) := by
  let C := codeOf H hH
  let e : H ≃+ C.Carrier := codeEquiv H hH
  have hc := filled_clLaw_of_marked hmarked u C
  have hcard : Nat.card C.Carrier=Nat.card H := Nat.card_congr e.symm.toEquiv
  have haut : Nat.card (C.Carrier ≃+ C.Carrier)=Nat.card (H ≃+ H) :=
    Nat.card_congr (additiveAutEquiv e).symm
  rw [hcard,haut] at hc
  apply hc.congr
  intro k
  apply congrArg (FiniteLaw.prob (tailProcessLaw u k))
  funext s
  apply propext
  constructor
  · rintro ⟨f⟩
    exact ⟨f.trans e.symm⟩
  · rintro ⟨f⟩
    exact ⟨f.trans e⟩

end Hypertree
end Hypertrees
