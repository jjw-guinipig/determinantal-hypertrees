import Hypertrees.PGroupMomentCokernelMass
import Hypertrees.PGroupMomentEulerProduct
import Hypertrees.PGroupMomentDeterminacy

/-! # A finite matrix reference model for the Cohen--Lenstra law

At index n the model is the actual cokernel of a uniform additive map
`(Z/p^(n+1))^(n+u) → (Z/p^(n+1))^n`. Its moments and each fixed-group mass
are computed by finite counting, then passed to the limit.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter
attribute [local instance] Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {p : ℕ} [Fact p.Prime]

abbrev ReferenceMatrix (p u n : ℕ) :=
  FreeGroup p (n + 1) (n + u) →+ FreeGroup p (n + 1) n

abbrev ReferenceCokernel {u n : ℕ} (f : ReferenceMatrix p u n) :=
  FreeGroup p (n + 1) n ⧸ f.range

def referenceCode {u n : ℕ} (f : ReferenceMatrix p u n) : FinitePGroupCode p :=
  codeOf (ReferenceCokernel f) ((freeGroup_isAddPGroup (n + 1) n).to_quotient f.range)

def referenceCodeEquiv {u n : ℕ} (f : ReferenceMatrix p u n) :
    ReferenceCokernel f ≃+ (referenceCode f).Carrier :=
  codeEquiv (ReferenceCokernel f) ((freeGroup_isAddPGroup (n + 1) n).to_quotient f.range)

def referenceModel (p : ℕ) [Fact p.Prime] (u n : ℕ) : FiniteModel p where
  Sample := ReferenceMatrix p u n
  finiteSample := Fintype.ofFinite _
  law := FiniteLaw.uniform
  value := referenceCode

theorem referenceModel_surMoment (u n : ℕ) (G : Type*) [AddCommGroup G] :
    (referenceModel p u n).surMoment G =
      (FiniteLaw.uniform : FiniteLaw (ReferenceMatrix p u n)).expect
        (fun f => (Nat.card (Surjection (ReferenceCokernel f) G) : ℝ)) := by
  unfold FiniteModel.surMoment FiniteModel.expectation
  change (FiniteLaw.uniform : FiniteLaw (ReferenceMatrix p u n)).expect _ = _
  congr 1
  funext f
  change (Nat.card (Surjection (referenceCode f).Carrier G) : ℝ) = _
  exact_mod_cast (Nat.card_congr (surjectionDomainEquiv (G := G) (referenceCodeEquiv f))).symm

theorem referenceModel_isoProb (u n : ℕ) (H : FinitePGroupCode p) :
    (referenceModel p u n).isoProb H =
      (FiniteLaw.uniform : FiniteLaw (ReferenceMatrix p u n)).prob
        (fun f => Nonempty (ReferenceCokernel f ≃+ H.Carrier)) := by
  unfold FiniteModel.isoProb
  change (FiniteLaw.uniform : FiniteLaw (ReferenceMatrix p u n)).prob _ = _
  congr 1
  funext f
  apply propext
  constructor
  · rintro ⟨e⟩
    exact ⟨(referenceCodeEquiv f).trans e⟩
  · rintro ⟨e⟩
    exact ⟨(referenceCodeEquiv f).symm.trans e⟩

theorem exists_killed (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    ∃ e : ℕ, ∀ x : G, p ^ e • x = 0 := by
  obtain ⟨e, he⟩ := hG.exists_card_eq
  refine ⟨e, ?_⟩
  intro x
  rw [← he]
  exact card_nsmul_eq_zero'

theorem killed_mono {G : Type*} [AddCommGroup G] {e n : ℕ}
    (hk : ∀ x : G, p ^ e • x = 0) (hen : e ≤ n) : ∀ x : G, p ^ n • x = 0 := by
  intro x
  have hn : e + (n - e) = n := by omega
  rw [← hn, pow_add, mul_nsmul, hk, nsmul_zero]

theorem referenceModel_surMoment_limit (u : ℕ) (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) :
    Tendsto (fun n => (referenceModel p u n).surMoment G) atTop
      (𝓝 (((Nat.card G : ℝ) ^ u)⁻¹)) := by
  obtain ⟨e, he⟩ := exists_killed G hG
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlim : Tendsto (fun n => ((Nat.card G : ℝ) ^ u)⁻¹ *
      generatingFactor (p : ℝ) (primeRank (p := p) G) n) atTop
        (𝓝 (((Nat.card G : ℝ) ^ u)⁻¹)) := by
    simpa only [mul_one] using
      (generatingFactor_tendsto_one (p : ℝ) hp (primeRank (p := p) G)).const_mul
        (((Nat.card G : ℝ) ^ u)⁻¹)
  have heq : ∀ᶠ n in atTop, (referenceModel p u n).surMoment G =
      ((Nat.card G : ℝ) ^ u)⁻¹ * generatingFactor (p : ℝ) (primeRank (p := p) G) n := by
    filter_upwards [Filter.eventually_ge_atTop (max e (primeRank (p := p) G))] with n hn
    have hen : e ≤ n := (le_max_left _ _).trans hn
    have hrn : primeRank (p := p) G ≤ n := (le_max_right _ _).trans hn
    rw [referenceModel_surMoment, uniform_cokernel_moment (n + 1) (n + u)
      (freeGroup_killed (n + 1) n),
      card_surjection_free (n + 1) n G hG (killed_mono he (by omega)) hrn, pow_add]
    have hg : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
    field_simp
  exact (tendsto_congr' heq).mpr hlim

def clMass (p : ℕ) (u : ℕ) (H : FinitePGroupCode p) : ℝ :=
  clConstant (p : ℝ) u / ((Nat.card H.Carrier : ℝ) ^ u * Nat.card (H.Carrier ≃+ H.Carrier))

theorem referenceModel_isoProb_limit (u : ℕ) (H : FinitePGroupCode p) :
    Tendsto (fun n => (referenceModel p u n).isoProb H) atTop (𝓝 (clMass p u H)) := by
  obtain ⟨e, he⟩ := exists_killed H.Carrier H.isAddPGroup
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlim := ((generatingFactor_tendsto_one (p : ℝ) hp (primeRank (p := p) H.Carrier)).mul
    (generatingFactor_rectangular_tendsto (p : ℝ) hp u)).div_const
      ((Nat.card H.Carrier : ℝ) ^ u * Nat.card (H.Carrier ≃+ H.Carrier))
  simp only [one_mul] at hlim
  apply (tendsto_congr' (show ∀ᶠ n in atTop, (referenceModel p u n).isoProb H =
      generatingFactor (p : ℝ) (primeRank (p := p) H.Carrier) n *
        generatingFactor (p : ℝ) n (n + u) /
          ((Nat.card H.Carrier : ℝ) ^ u * Nat.card (H.Carrier ≃+ H.Carrier)) from ?_)).mpr hlim
  filter_upwards [Filter.eventually_ge_atTop (max e (primeRank (p := p) H.Carrier))] with n hn
  rw [referenceModel_isoProb]
  exact uniform_cokernel_isoProb n n u H.Carrier H.isAddPGroup
    (killed_mono he ((le_max_left _ _).trans hn)) ((le_max_right _ _).trans hn)

theorem clMass_pos (u : ℕ) (H : FinitePGroupCode p) : 0 < clMass p u H := by
  unfold clMass
  apply div_pos (clConstant_pos (p : ℝ) (by exact_mod_cast (Fact.out : p.Prime).one_lt) u)
  have hh : 0 < (Nat.card H.Carrier : ℝ) := by exact_mod_cast (Nat.card_pos (α := H.Carrier))
  haveI : Nonempty (H.Carrier ≃+ H.Carrier) := ⟨AddEquiv.refl _⟩
  have ht : 0 < (Nat.card (H.Carrier ≃+ H.Carrier) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := H.Carrier ≃+ H.Carrier))
  positivity

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.referenceModel_surMoment_limit
#print axioms Hypertrees.PGroupMoment.referenceModel_isoProb_limit
