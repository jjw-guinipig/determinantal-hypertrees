import Hypertrees.FiniteLaw
import Hypertrees.QuotientRelations
import Hypertrees.SparseMomentReduction
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Extracting classwise total variation from marked sums

The sum is over actual surjective additive homomorphisms. When the source and
target are isomorphic, every summand is the original total-variation distance,
and the number of summands is the number of target automorphisms. No marked
moment convergence is assumed in these finite identities and inequalities.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]
variable [Fintype A] [Fintype G]

local instance markedTVFiniteHom : Finite (A →+ G) :=
  Finite.of_injective (fun f : A →+ G => (f : A → G)) DFunLike.coe_injective

local instance markedTVFintypeSurjection : Fintype (Surjection A G) := Fintype.ofFinite _

/-- The nonnegative marked test corresponding to total variation on the target. -/
def markedTV (ν : FiniteLaw A) : ℝ :=
  ∑ φ : Surjection A G,
    FiniteLaw.tv (FiniteLaw.map φ.val ν) (FiniteLaw.uniform : FiniteLaw G)

theorem markedTV_nonneg (ν : FiniteLaw A) : 0 ≤ markedTV (G := G) ν :=
  Finset.sum_nonneg fun _ _ => FiniteLaw.tv_nonneg _ _

theorem tv_map_addEquiv_uniform (e : A ≃+ G) (ν : FiniteLaw A) :
    FiniteLaw.tv (FiniteLaw.map e ν) (FiniteLaw.uniform : FiniteLaw G) =
      FiniteLaw.tv ν (FiniteLaw.uniform : FiniteLaw A) := by
  change FiniteLaw.tv (FiniteLaw.map e.toEquiv ν) (FiniteLaw.uniform : FiniteLaw G) = _
  rw [← FiniteLaw.map_uniform_equiv e.toEquiv]
  exact FiniteLaw.tv_map_equiv e.toEquiv ν FiniteLaw.uniform

/-- Selecting one isomorphism term already bounds the original error. -/
theorem tv_le_markedTV_of_equiv (e : A ≃+ G) (ν : FiniteLaw A) :
    FiniteLaw.tv ν (FiniteLaw.uniform : FiniteLaw A) ≤ markedTV (G := G) ν := by
  let φ : Surjection A G := ⟨e.toAddMonoidHom, e.surjective⟩
  have h := Finset.single_le_sum
    (f := fun ψ : Surjection A G =>
      FiniteLaw.tv (FiniteLaw.map ψ.val ν) (FiniteLaw.uniform : FiniteLaw G))
    (fun _ _ => FiniteLaw.tv_nonneg _ _)
    (Finset.mem_univ φ)
  change FiniteLaw.tv (FiniteLaw.map e ν) (FiniteLaw.uniform : FiniteLaw G) ≤
    markedTV (G := G) ν at h
  rw [tv_map_addEquiv_uniform] at h
  exact h

/-- Every surjection between isomorphic finite groups is an additive equivalence. -/
def surjectionToEquiv (e : A ≃+ G) (φ : Surjection A G) : A ≃+ G :=
  AddEquiv.ofBijective φ.val
    ⟨(Finite.injective_iff_surjective_of_equiv e.toEquiv).2 φ.property, φ.property⟩

omit [Fintype G] in
@[simp] theorem surjectionToEquiv_apply (e : A ≃+ G) (φ : Surjection A G) (a : A) :
    surjectionToEquiv e φ a = φ.val a := rfl

/-- Fixing one isomorphism identifies all surjections with target automorphisms. -/
def surjectionAutEquiv (e : A ≃+ G) : Surjection A G ≃ (G ≃+ G) where
  toFun φ := e.symm.trans (surjectionToEquiv e φ)
  invFun ψ := ⟨(e.trans ψ).toAddMonoidHom, (e.trans ψ).surjective⟩
  left_inv φ := by
    apply Subtype.ext
    ext a
    simp
  right_inv ψ := by
    ext g
    simp

theorem markedTV_eq_surjection_card_mul (e : A ≃+ G) (ν : FiniteLaw A) :
    markedTV (G := G) ν = (Nat.card (Surjection A G) : ℝ) *
      FiniteLaw.tv ν (FiniteLaw.uniform : FiniteLaw A) := by
  unfold markedTV
  have h (φ : Surjection A G) :
      FiniteLaw.tv (FiniteLaw.map φ.val ν) (FiniteLaw.uniform : FiniteLaw G) =
        FiniteLaw.tv ν (FiniteLaw.uniform : FiniteLaw A) :=
    tv_map_addEquiv_uniform (surjectionToEquiv e φ) ν
  simp_rw [h]
  simp [Nat.card_eq_fintype_card]

/-- The exact automorphism factor in the classwise marked-TV extraction. -/
theorem markedTV_eq_aut_card_mul (e : A ≃+ G) (ν : FiniteLaw A) :
    markedTV (G := G) ν = (Nat.card (G ≃+ G) : ℝ) *
      FiniteLaw.tv ν (FiniteLaw.uniform : FiniteLaw A) := by
  rw [markedTV_eq_surjection_card_mul e ν, Nat.card_congr (surjectionAutEquiv e)]

/-- The pointwise inequality used after restricting to a fixed isomorphism class. -/
theorem class_indicator_tv_le_markedTV (ν : FiniteLaw A) :
    (if Nonempty (A ≃+ G) then FiniteLaw.tv ν (FiniteLaw.uniform : FiniteLaw A) else 0) ≤
      markedTV (G := G) ν := by
  by_cases h : Nonempty (A ≃+ G)
  · rw [ite_eq_left h]
    obtain ⟨e⟩ := h
    exact tv_le_markedTV_of_equiv e ν
  · rw [ite_eq_right h]
    exact markedTV_nonneg ν

/-- The stronger class restriction retains the exact automorphism factor. -/
theorem aut_card_mul_class_indicator_tv_le_markedTV (ν : FiniteLaw A) :
    (Nat.card (G ≃+ G) : ℝ) *
      (if Nonempty (A ≃+ G) then FiniteLaw.tv ν (FiniteLaw.uniform : FiniteLaw A) else 0) ≤
      markedTV (G := G) ν := by
  by_cases h : Nonempty (A ≃+ G)
  · rw [ite_eq_left h]
    obtain ⟨e⟩ := h
    exact le_of_eq (markedTV_eq_aut_card_mul e ν).symm
  · rw [ite_eq_right h, mul_zero]
    exact markedTV_nonneg ν

/-- Averaging the pointwise estimate permits source groups to vary with the outcome. -/
theorem expect_class_indicator_tv_le_markedTV
    {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (B : Ω → Type*) [∀ ω, AddCommGroup (B ω)] [∀ ω, Fintype (B ω)]
    (ν : (ω : Ω) → FiniteLaw (B ω)) :
    μ.expect (fun ω => if Nonempty (B ω ≃+ G) then
      FiniteLaw.tv (ν ω) (FiniteLaw.uniform : FiniteLaw (B ω)) else 0) ≤
      μ.expect (fun ω => markedTV (G := G) (ν ω)) :=
  FiniteLaw.expect_mono μ fun ω => class_indicator_tv_le_markedTV (G := G) (ν ω)

end Hypertrees

#print axioms Hypertrees.tv_le_markedTV_of_equiv
#print axioms Hypertrees.surjectionAutEquiv
#print axioms Hypertrees.markedTV_eq_aut_card_mul
#print axioms Hypertrees.class_indicator_tv_le_markedTV
#print axioms Hypertrees.aut_card_mul_class_indicator_tv_le_markedTV
#print axioms Hypertrees.expect_class_indicator_tv_le_markedTV
