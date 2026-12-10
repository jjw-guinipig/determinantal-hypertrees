import Hypertrees.QuotientRelations
import Mathlib.GroupTheory.Torsion
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Restricting homomorphisms to the primary component

For finite abelian `H`, the primary component is mathlib's actual subgroup of
elements killed by a power of `p`. A retraction is constructed by multiplying
by the prime-to-`p` part of `|H|`, then inverting that multiplication inside the
primary component. No splitting or projection is assumed.
-/

noncomputable section

namespace Hypertrees

abbrev PrimaryPart (H : Type*) [AddCommGroup H] (p : ℕ) :=
  ↥(AddCommGroup.primaryComponent H p)

namespace PrimaryComponent

variable {p : ℕ} {H G : Type*} [AddCommGroup H] [AddCommGroup G]

theorem isAddPGroup (H : Type*) [AddCommGroup H] (p : ℕ) :
    IsAddPGroup p (PrimaryPart H p) := by
  intro x
  obtain ⟨k, hk⟩ := x.property
  refine ⟨k, Subtype.ext ?_⟩
  exact hk

/-- The prime-to-`p` part of the finite group order. -/
def cofactor (H : Type*) [AddCommGroup H] (p : ℕ) : ℕ :=
  Nat.card H / p ^ (Nat.card H).factorization p

theorem coprime_cofactor (H : Type*) [AddCommGroup H] [Finite H]
    (p : ℕ) [Fact p.Prime] : p.Coprime (cofactor H p) :=
  Nat.coprime_ordCompl Fact.out Nat.card_pos.ne'

/-- Multiplication by the cofactor lands in the actual primary subgroup. -/
def scaleToPrimary (H : Type*) [AddCommGroup H] (p : ℕ) :
    H →+ PrimaryPart H p where
  toFun h := ⟨cofactor H p • h, by
    refine ⟨(Nat.card H).factorization p, ?_⟩
    rw [← mul_nsmul, Nat.mul_comm]
    change (p ^ (Nat.card H).factorization p *
      (Nat.card H / p ^ (Nat.card H).factorization p)) • h = 0
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact card_nsmul_eq_zero'⟩
  map_zero' := by apply Subtype.ext; exact nsmul_zero _
  map_add' h k := by apply Subtype.ext; exact nsmul_add h k _

/-- Multiplication by the cofactor is an automorphism of the primary subgroup. -/
def scaleEquiv (H : Type*) [AddCommGroup H] [Finite H]
    (p : ℕ) [Fact p.Prime] : PrimaryPart H p ≃+ PrimaryPart H p :=
  AddEquiv.ofBijective (nsmulAddMonoidHom (cofactor H p))
    ((isAddPGroup H p).nsmulEquiv (coprime_cofactor H p)).bijective

@[simp] theorem scaleEquiv_apply [Finite H] [Fact p.Prime] (x : PrimaryPart H p) :
    scaleEquiv H p x = cofactor H p • x := rfl

theorem scaleToPrimary_subtype [Finite H] [Fact p.Prime] (x : PrimaryPart H p) :
    scaleToPrimary H p x.val = scaleEquiv H p x := rfl

/-- The explicitly constructed projection `H → H_p`. -/
def projection (H : Type*) [AddCommGroup H] [Finite H]
    (p : ℕ) [Fact p.Prime] : H →+ PrimaryPart H p :=
  (scaleEquiv H p).symm.toAddMonoidHom.comp (scaleToPrimary H p)

@[simp] theorem projection_subtype [Finite H] [Fact p.Prime] (x : PrimaryPart H p) :
    projection H p x.val = x := by
  change (scaleEquiv H p).symm (scaleToPrimary H p x.val) = x
  rw [scaleToPrimary_subtype, AddEquiv.symm_apply_apply]

theorem projection_surjective [Finite H] [Fact p.Prime] :
    Function.Surjective (projection H p) :=
  fun x => ⟨x.val, projection_subtype x⟩

theorem cofactor_smul_projection [Finite H] [Fact p.Prime] (h : H) :
    cofactor H p • (projection H p h).val = cofactor H p • h := by
  exact congrArg Subtype.val ((scaleEquiv H p).apply_symm_apply (scaleToPrimary H p h))

/-- Every homomorphism to a `p`-group factors through the constructed projection. -/
theorem hom_projection [Finite H] [Fact p.Prime] (hG : IsAddPGroup p G)
    (φ : H →+ G) (h : H) :
    φ (projection H p h).val = φ h := by
  apply (hG.nsmulEquiv (coprime_cofactor H p)).injective
  change cofactor H p • φ (projection H p h).val = cofactor H p • φ h
  rw [← map_nsmul, ← map_nsmul, cofactor_smul_projection]

/-- Restriction to `H_p` is a bijection, with extension by the actual projection
as its inverse. The target need not itself be finite. -/
def homEquiv [Finite H] [Fact p.Prime] (hG : IsAddPGroup p G) :
    (H →+ G) ≃ (PrimaryPart H p →+ G) where
  toFun φ := φ.comp (AddCommGroup.primaryComponent H p).subtype
  invFun ψ := ψ.comp (projection H p)
  left_inv φ := by
    ext h
    exact hom_projection hG φ h
  right_inv ψ := by
    ext x
    change ψ (projection H p x.val) = ψ x
    rw [projection_subtype]

theorem restriction_surjective_iff [Finite H] [Fact p.Prime]
    (hG : IsAddPGroup p G) (φ : H →+ G) :
    Function.Surjective φ ↔
      Function.Surjective (φ.comp (AddCommGroup.primaryComponent H p).subtype) := by
  constructor
  · intro hφ y
    obtain ⟨h, hh⟩ := hφ y
    refine ⟨projection H p h, ?_⟩
    exact (hom_projection hG φ h).trans hh
  · intro hφ y
    obtain ⟨h, hh⟩ := hφ y
    exact ⟨h.val, hh⟩

/-- The restriction equivalence preserves surjectivity exactly. -/
def surjectionEquiv [Finite H] [Fact p.Prime] (hG : IsAddPGroup p G) :
    Surjection H G ≃ Surjection (PrimaryPart H p) G :=
  (homEquiv hG).subtypeEquiv (restriction_surjective_iff hG)

theorem card_hom [Finite H] [Fact p.Prime] (hG : IsAddPGroup p G) :
    Nat.card (H →+ G) = Nat.card (PrimaryPart H p →+ G) :=
  Nat.card_congr (homEquiv hG)

theorem card_surjections [Finite H] [Fact p.Prime] (hG : IsAddPGroup p G) :
    Nat.card (Surjection H G) = Nat.card (Surjection (PrimaryPart H p) G) :=
  Nat.card_congr (surjectionEquiv hG)

section Functoriality

variable {K : Type*} [AddCommGroup K]

/-- Any homomorphism restricts to the actual primary components. -/
def map (φ : H →+ K) : PrimaryPart H p →+ PrimaryPart K p where
  toFun x := ⟨φ x.val, by
    obtain ⟨k, hk⟩ := x.property
    refine ⟨k, ?_⟩
    rw [← map_nsmul, hk, map_zero]⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x.val y.val)

@[simp] theorem map_val (φ : H →+ K) (x : PrimaryPart H p) :
    (map φ x).val = φ x.val := rfl

/-- The constructed primary projection is natural for maps of finite groups. -/
theorem map_projection [Finite H] [Finite K] [Fact p.Prime]
    (φ : H →+ K) (h : H) :
    map φ (projection H p h) = projection K p (φ h) := by
  calc
    map φ (projection H p h) =
        projection K p (map φ (projection H p h)).val :=
      (projection_subtype _).symm
    _ = projection K p (φ h) :=
      hom_projection (isAddPGroup K p) ((projection K p).comp φ) h

/-- Primary projections preserve every subgroup, proved by naturality. -/
theorem projection_mem [Finite H] [Fact p.Prime] (S : AddSubgroup H)
    {h : H} (hh : h ∈ S) : (projection H p h).val ∈ S := by
  have heq := congrArg Subtype.val (map_projection (p := p) S.subtype (⟨h, hh⟩ : S))
  change ((projection S p ⟨h, hh⟩).val : H) = (projection H p h).val at heq
  rw [← heq]
  exact (projection S p ⟨h, hh⟩).val.property

/-- The primary part of a subgroup is exactly its image under primary projection. -/
theorem map_projection_subgroup [Finite H] [Fact p.Prime] (S : AddSubgroup H) :
    S.map (projection H p) = S.comap (AddCommGroup.primaryComponent H p).subtype := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact projection_mem S hh
  · intro hx
    exact ⟨x.val, hx, projection_subtype x⟩

def equiv (e : H ≃+ K) : PrimaryPart H p ≃+ PrimaryPart K p where
  toFun := map e.toAddMonoidHom
  invFun := map e.symm.toAddMonoidHom
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' := (map e.toAddMonoidHom).map_add

end Functoriality

section Quotients

variable [Finite H] [Fact p.Prime]

theorem map_quotient_surjective (S : AddSubgroup H) :
    Function.Surjective (map (p := p) (QuotientAddGroup.mk' S)) := by
  intro y
  obtain ⟨h, hh⟩ := QuotientAddGroup.mk'_surjective S y.val
  refine ⟨projection H p h, ?_⟩
  rw [map_projection, hh, projection_subtype]

theorem ker_map_quotient (S : AddSubgroup H) :
    (map (p := p) (QuotientAddGroup.mk' S)).ker = S.map (projection H p) := by
  rw [map_projection_subgroup]
  ext x
  change (map (QuotientAddGroup.mk' S) x = 0) ↔ x.val ∈ S
  rw [Subtype.ext_iff]
  exact QuotientAddGroup.eq_zero_iff x.val

/-- Passing to the primary component commutes with quotienting by a subgroup,
with that subgroup replaced by its actual primary projection. -/
def quotientEquiv (S : AddSubgroup H) :
    (PrimaryPart H p ⧸ S.map (projection H p)) ≃+ PrimaryPart (H ⧸ S) p :=
  QuotientAddGroup.liftEquiv _ (map_quotient_surjective S) (ker_map_quotient S).symm

theorem map_relationSubgroup {I : Type*} (x : I → H) :
    (relationSubgroup x).map (projection H p) =
      relationSubgroup (fun i => projection H p (x i)) := by
  unfold relationSubgroup
  rw [AddMonoidHom.map_closure]
  congr 1
  exact (Set.range_comp' (projection H p) x).symm

/-- The quotient by arbitrary relations has primary part obtained by imposing
the projected relations directly in `H_p`. -/
def quotientRelationsEquiv {I : Type*} (x : I → H) :
    PrimaryPart (H ⧸ relationSubgroup x) p ≃+
      (PrimaryPart H p ⧸ relationSubgroup (fun i => projection H p (x i))) := by
  rw [← map_relationSubgroup]
  exact (quotientEquiv (relationSubgroup x)).symm

end Quotients

end PrimaryComponent
end Hypertrees
