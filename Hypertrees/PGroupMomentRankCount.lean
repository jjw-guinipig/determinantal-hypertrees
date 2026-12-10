import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Hypertrees.HomImage

/-!
# A quadratic bound for the number of subspaces

Counting ordered bases of each subspace gives
`#Grass(d,V) ≤ q^(d*(dim V + 1 - d))`. Summing over dimensions gives
`#Submodule K V ≤ (dim V + 1) * q^((dim V + 1)^2/4)`.

Only this upper bound, rather than a Gaussian-binomial formula, is needed
for moment determinacy when all limiting surjection moments are at most one.
-/

noncomputable section
open scoped BigOperators
open Finset Module

namespace Hypertrees.PGroupMoment

variable (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

def Grassmann (d : ℕ) := {S : Submodule K V // finrank K S = d}

instance (d : ℕ) : Fintype (Grassmann K V d) := by
  unfold Grassmann
  infer_instance

private def basisTuple {d : ℕ}
    (a : (S : Grassmann K V d) × {v : Fin d → S.1 // LinearIndependent K v}) :
    Fin d → V := fun i => a.2.1 i

private theorem span_basisTuple {d : ℕ}
    (a : (S : Grassmann K V d) × {v : Fin d → S.1 // LinearIndependent K v}) :
    Submodule.span K (Set.range (basisTuple K V a)) = a.1.1 := by
  have hspan := a.2.2.span_eq_top_of_card_eq_finrank'
    (by simp [a.1.2] : Fintype.card (Fin d) = finrank K a.1.1)
  have h := congrArg (Submodule.map a.1.1.subtype) hspan
  simp only [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h
  exact h

private theorem basisTuple_injective {d : ℕ} : Function.Injective (basisTuple K V (d := d)) := by
  rintro ⟨S, v⟩ ⟨T, w⟩ h
  have hST : S = T := by
    apply Subtype.ext
    rw [← span_basisTuple K V ⟨S, v⟩, ← span_basisTuple K V ⟨T, w⟩, h]
  cases hST
  have hvw : v = w := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun h i
  cases hvw
  rfl

theorem grassmann_card_mul_le (d : ℕ) :
    Nat.card (Grassmann K V d) *
      (∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ i.val)) ≤
        Fintype.card K ^ (finrank K V * d) := by
  classical
  have h := Nat.card_le_card_of_injective (basisTuple K V (d := d))
    (basisTuple_injective K V)
  have hcard (S : Grassmann K V d) :
      Nat.card {v : Fin d → S.1 // LinearIndependent K v} =
        ∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ i.val) := by
    simpa [S.2] using (card_linearIndependent (K := K) (V := S.1) (k := d)
      (by rw [S.2]))
  rw [Nat.card_sigma] at h
  simp_rw [hcard] at h
  simpa [Nat.card_fun, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K) (V := V), ← pow_mul] using h

private theorem pow_dim_sub_pow_ge (q d : ℕ) (hq : 2 ≤ q) (i : Fin d) :
    q ^ (d - 1) ≤ q ^ d - q ^ i.val := by
  have hiLt := i.isLt
  have hd : 1 ≤ d := by omega
  have hi : q ^ i.val ≤ q ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have heq : q ^ d = q ^ (d - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hmul : q ^ (d - 1) * 2 ≤ q ^ (d - 1) * q := Nat.mul_le_mul_left _ hq
  omega

theorem grassmann_card_le_power (d : ℕ) (hd : d ≤ finrank K V) :
    Nat.card (Grassmann K V d) ≤
      Fintype.card K ^ (d * (finrank K V + 1 - d)) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hprod : Fintype.card K ^ ((d - 1) * d) ≤
      ∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ i.val) := by
    calc
      _ = ∏ _i : Fin d, Fintype.card K ^ (d - 1) := by simp [← pow_mul]
      _ ≤ _ := Finset.prod_le_prod fun i _ => pow_dim_sub_pow_ge _ d hq i
  have hexp : (d - 1) * d + d * (finrank K V + 1 - d) = finrank K V * d := by
    by_cases hzero : d = 0
    · simp [hzero]
    · have h₁ := Nat.sub_add_cancel (by omega : 1 ≤ d)
      have h₂ := Nat.sub_add_cancel (by omega : d ≤ finrank K V + 1)
      nlinarith
  have hbound := (Nat.mul_le_mul_left (Nat.card (Grassmann K V d)) hprod).trans
    (grassmann_card_mul_le K V d)
  have hpow : 0 < Fintype.card K ^ ((d - 1) * d) := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card K ^ ((d - 1) * d)) _ hpow
  calc
    _ ≤ Fintype.card K ^ (finrank K V * d) := hbound
    _ = _ := by rw [← hexp, pow_add]; ring

private def dimensionEquiv :
    Submodule K V ≃ ((d : Fin (finrank K V + 1)) × Grassmann K V d.val) where
  toFun S := ⟨⟨finrank K S, Nat.lt_succ_of_le S.finrank_le⟩, ⟨S, rfl⟩⟩
  invFun a := a.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨d, hd⟩, ⟨S, hS⟩⟩
    cases hS
    rfl

theorem quadratic_dimension_le (n d : ℕ) (hd : d ≤ n + 1) :
    d * (n + 1 - d) ≤ (n + 1) ^ 2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr
  have h := Nat.sub_add_cancel hd
  nlinarith [sq_nonneg ((n + 1 : ℤ) - 2 * d)]

/-- Actual subspaces of a finite vector space satisfy the subquadratic
moment bound needed by the rank interpolation argument. -/
theorem submodule_card_le :
    Nat.card (Submodule K V) ≤
      (finrank K V + 1) * Fintype.card K ^ ((finrank K V + 1) ^ 2 / 4) := by
  classical
  rw [Nat.card_congr (dimensionEquiv K V), Nat.card_sigma]
  calc
    _ ≤ ∑ _d : Fin (finrank K V + 1),
        Fintype.card K ^ ((finrank K V + 1) ^ 2 / 4) := by
      apply sum_le_sum
      intro d _
      exact (grassmann_card_le_power K V d.val (by omega)).trans
        (Nat.pow_le_pow_right (by exact Fintype.card_pos)
          (quadratic_dimension_le _ _ (by omega)))
    _ = _ := by simp

theorem elementary_subgroup_card_le (p k : ℕ) [Fact p.Prime] :
    Nat.card (AddSubgroup (Fin k → ZMod p)) ≤
      (k + 1) * p ^ ((k + 1) ^ 2 / 4) := by
  rw [Nat.card_congr (AddSubgroup.toZModSubmodule p).toEquiv]
  simpa using submodule_card_le (ZMod p) (Fin k → ZMod p)

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.submodule_card_le
#print axioms Hypertrees.PGroupMoment.elementary_subgroup_card_le
