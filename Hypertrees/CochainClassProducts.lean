import Hypertrees.CochainMoments
import Hypertrees.Regularity
import Mathlib.Algebra.Group.Pi.Hom

/-! Product-valued cochain classes and their attained support minima.
These are the actual maps used by the exceptional-class bootstrap. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.CochainClass

variable {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def postcompose (φ : G →+ H) (c : CochainClass (n+1) G) : CochainClass (n+1) H :=
  (homEquiv n H).symm (φ.comp (evaluate c))

@[simp] theorem evaluate_postcompose (φ : G →+ H) (c : CochainClass (n+1) G) :
    evaluate (postcompose φ c)=φ.comp (evaluate c) :=
  (homEquiv n H).apply_symm_apply _

@[simp] theorem postcompose_mk (φ : G →+ H) (f : Cochain (n+1) G) :
    postcompose φ (mk f)=mk (Cochain.map φ f) := by
  apply (homEquiv n H).injective
  exact (evaluate_postcompose φ (mk f)).trans (CycleLattice.evaluate_map φ f).symm

theorem postcompose_minSupport_le (φ : G →+ H) (c : CochainClass (n+1) G) :
    minSupport (postcompose φ c) ≤ minSupport c := by
  induction c using Quotient.inductionOn with
  | h f =>
    change minSupport (postcompose φ (mk f)) ≤ minSupport (mk f)
    simpa only [postcompose_mk,minSupport_mk] using Cochain.minSupport_map_le φ f

theorem postcompose_descends {Y : Set (Triangle (n+1))} (φ : G →+ H)
    {c : CochainClass (n+1) G} (hc : Descends Y c) : Descends Y (postcompose φ c) := by
  intro t
  simp only [evaluate_postcompose,AddMonoidHom.comp_apply,hc t,map_zero]

theorem regular_iff_postcompose (p : ℕ) (ρ : ℝ) (c : CochainClass (n+1) G) :
    Regular p ρ c ↔ ∀ π : G →+ ZMod p, Function.Surjective π →
      ρ*((n+1 : ℕ) : ℝ)^2 < (minSupport (postcompose π c) : ℝ) := by
  induction c using Quotient.inductionOn with
  | h f =>
    change Cochain.Regular p ρ f ↔ ∀ π : G →+ ZMod p, Function.Surjective π →
      ρ*((n+1 : ℕ) : ℝ)^2 < (minSupport (postcompose π (mk f)) : ℝ)
    simp only [Cochain.Regular,postcompose_mk,minSupport_mk]

def combine {ι : Type*} (c : ι → CochainClass (n+1) G) :
    CochainClass (n+1) (ι → G) :=
  (homEquiv n (ι → G)).symm (AddMonoidHom.pi fun i => evaluate (c i))

@[simp] theorem evaluate_combine {ι : Type*} (c : ι → CochainClass (n+1) G)
    (z : CycleLattice (n+1)) (i : ι) : evaluate (combine c) z i=evaluate (c i) z := by
  have h := (homEquiv n (ι → G)).apply_symm_apply
    (AddMonoidHom.pi fun i => evaluate (c i))
  exact congrFun (congrArg (fun φ => φ z) h) i

@[simp] theorem postcompose_combine {ι : Type*} (c : ι → CochainClass (n+1) G) (i : ι) :
    postcompose (Pi.evalAddMonoidHom (fun _ : ι => G) i) (combine c)=c i := by
  apply (homEquiv n G).injective
  ext z
  change evaluate (postcompose (Pi.evalAddMonoidHom (fun _ : ι => G) i) (combine c)) z=_
  rw [evaluate_postcompose]
  exact evaluate_combine c z i

def combineEquiv (ι : Type*) :
    (ι → CochainClass (n+1) G) ≃ CochainClass (n+1) (ι → G) where
  toFun := combine
  invFun c i := postcompose (Pi.evalAddMonoidHom (fun _ : ι => G) i) c
  left_inv c := by funext i; exact postcompose_combine c i
  right_inv c := by
    apply (homEquiv n (ι → G)).injective
    ext z i
    change evaluate (combine (fun i => postcompose
      (Pi.evalAddMonoidHom (fun _ : ι => G) i) c)) z i=evaluate c z i
    simp only [evaluate_combine,evaluate_postcompose,AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply]

theorem evaluate_tuple {ι : Type*} (f : ι → Cochain (n+1) G)
    (z : CycleLattice (n+1)) (i : ι) :
    CycleLattice.evaluate (Cochain.tuple f) z i=CycleLattice.evaluate (f i) z := by
  have hm : Cochain.map (Pi.evalAddMonoidHom (fun _ : ι => G) i) (Cochain.tuple f)=f i := by
    ext a b
    rfl
  have h := congrArg (fun φ : CycleLattice (n+1) →+ G => φ z)
    (CycleLattice.evaluate_map (Pi.evalAddMonoidHom (fun _ : ι => G) i) (Cochain.tuple f))
  rw [hm] at h
  exact h.symm

@[simp] theorem combine_mk {ι : Type*} (f : ι → Cochain (n+1) G) :
    combine (fun i => mk (f i))=mk (Cochain.tuple f) := by
  apply (homEquiv n (ι → G)).injective
  ext z i
  exact (evaluate_combine _ z i).trans (evaluate_tuple f z i).symm

theorem minSupport_combine_le {ι : Type*} [Fintype ι]
    (c : ι → CochainClass (n+1) G) : minSupport (combine c) ≤ ∑ i, minSupport (c i) := by
  let f : ι → Cochain (n+1) G := fun i => (c i).out
  have hf (i : ι) : mk (f i)=c i := Quotient.out_eq _
  have heq : combine c=mk (Cochain.tuple f) := by
    rw [← combine_mk]
    congr 1
    funext i
    exact (hf i).symm
  rw [heq,minSupport_mk]
  calc
    _ ≤ ∑ i, Cochain.minSupport (f i) := Cochain.minSupport_tuple_le f
    _ = _ := by apply Finset.sum_congr rfl; intro i _; rw [← hf i]; rfl

theorem descends_combine_iff {ι : Type*} (Y : Set (Triangle (n+1)))
    (c : ι → CochainClass (n+1) G) : Descends Y (combine c) ↔ ∀ i, Descends Y (c i) := by
  constructor
  · intro h i t
    have he := congrFun (h t) i
    simpa only [evaluate_combine,Pi.zero_apply] using he
  · intro h t
    funext i
    exact (evaluate_combine c t.val.boundary i).trans (h i t)

def descendingCombineEquiv (ι : Type*) (Y : Set (Triangle (n+1))) :
    (ι → {c : CochainClass (n+1) G // Descends Y c}) ≃
      {c : CochainClass (n+1) (ι → G) // Descends Y c} where
  toFun c := ⟨combine (fun i => (c i).val),(descends_combine_iff Y _).mpr
    (fun i => (c i).property)⟩
  invFun c i := ⟨postcompose (Pi.evalAddMonoidHom (fun _ : ι => G) i) c.val,
    postcompose_descends _ c.property⟩
  left_inv c := by funext i; apply Subtype.ext; exact postcompose_combine _ i
  right_inv c := by apply Subtype.ext; exact (combineEquiv (n := n) (G := G) ι).apply_symm_apply c.val

end Hypertrees.CochainClass
