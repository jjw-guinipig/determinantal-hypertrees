import Hypertrees.HypertreeLaw
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Rational acyclicity and the boundary-basis definition

The complete graph's rational cycle coordinates are the scalar extension of
the proved integral star basis. In those coordinates the first rational
homology is the cokernel of the triangle boundary map, and the second is its
kernel. We identify vanishing of both with the independently defined
hypertree predicate.
-/

open scoped BigOperators Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees
namespace BoundaryModel

/-- The same actual integer triangle boundaries with rational coefficients. -/
def rationalMatrix (n : ℕ) : Matrix (Edge n) (Triangle (n + 1)) ℚ :=
  fun e t => (integerMatrix n e t : ℚ)

theorem rational_det_cast {n : ℕ} (a : Edge n → Triangle (n + 1)) :
    ((rationalMatrix n).submatrix id a).det =
      (((integerMatrix n).submatrix id a).det : ℚ) := by
  rw [Int.cast_det]
  rfl

theorem nonsingular_iff_rational_bijective {n : ℕ}
    (a : Edge n → Triangle (n + 1)) :
    ((integerMatrix n).submatrix id a).det ≠ 0 ↔
      Function.Bijective ((rationalMatrix n).submatrix id a).mulVec := by
  have hd : ((integerMatrix n).submatrix id a).det ≠ 0 ↔
      ((rationalMatrix n).submatrix id a).det ≠ 0 := by
    rw [rational_det_cast]
    exact_mod_cast Iff.rfl
  rw [hd]
  constructor
  · intro h
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    exact ⟨Matrix.mulVec_injective_iff_isUnit.2 hu,
      Matrix.mulVec_surjective_iff_isUnit.2 hu⟩
  · intro h
    exact isUnit_iff_ne_zero.1
      ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 h.2))

/-- The boundary map from the actual rational face-chain group to cycle coordinates. -/
def rationalBoundary {n : ℕ} (Y : Finset (Triangle (n + 1))) :
    (Y → ℚ) →ₗ[ℚ] (Edge n → ℚ) :=
  Matrix.toLin' ((rationalMatrix n).submatrix id Subtype.val)

private def enumeration {n : ℕ} {Y : Finset (Triangle (n + 1))}
    (a : Edge n → Triangle (n + 1)) (ha : Function.Injective a)
    (hY : Determinantal.selectedColumns a = Y) : Edge n ≃ Y :=
  Equiv.ofBijective (fun i => ⟨a i, by
    rw [← hY]
    simp [Determinantal.selectedColumns]⟩) ⟨by
      intro i j h
      exact ha (congrArg Subtype.val h), by
      intro t
      have ht : t.val ∈ Determinantal.selectedColumns a := by rw [hY]; exact t.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 ht
      exact ⟨i, Subtype.ext hi⟩⟩

theorem rationalBoundary_reindex {n : ℕ} (Y : Finset (Triangle (n + 1)))
    (e : Edge n ≃ Y) (x : Y → ℚ) :
    rationalBoundary Y x =
      ((rationalMatrix n).submatrix id (fun i => (e i).val)).mulVec (fun i => x (e i)) := by
  funext j
  exact (e.sum_comp (fun t : Y => rationalMatrix n j t.val * x t)).symm

theorem rationalBoundary_bijective_iff {n : ℕ} (Y : Finset (Triangle (n + 1)))
    (e : Edge n ≃ Y) :
    Function.Bijective (rationalBoundary Y) ↔
      Function.Bijective ((rationalMatrix n).submatrix id (fun i => (e i).val)).mulVec := by
  have hp : Function.Bijective (fun x : Y → ℚ => fun i => x (e i)) := by
    constructor
    · intro x y h
      funext t
      obtain ⟨i, rfl⟩ := e.surjective t
      exact congrFun h i
    · intro x
      exact ⟨fun t => x (e.symm t), by funext i; simp⟩
  have hf : (rationalBoundary Y : (Y → ℚ) → (Edge n → ℚ)) =
      ((rationalMatrix n).submatrix id (fun i => (e i).val)).mulVec ∘
        (fun x : Y → ℚ => fun i => x (e i)) := by
    funext x
    exact rationalBoundary_reindex Y e x
  rw [hf]
  exact hp.of_comp_iff _

end BoundaryModel

/-- Rationally acyclic means zero kernel and full image of the actual face boundary map. -/
def RationallyAcyclic {n : ℕ} (Y : Finset (Triangle (n + 1))) : Prop :=
  LinearMap.ker (BoundaryModel.rationalBoundary Y) = ⊥ ∧
    LinearMap.range (BoundaryModel.rationalBoundary Y) = ⊤

theorem isHypertree_iff_rationallyAcyclic {n : ℕ} (Y : Finset (Triangle (n + 1))) :
    IsHypertree Y ↔ RationallyAcyclic Y := by
  constructor
  · rintro ⟨a, hY, ha⟩
    let e := BoundaryModel.enumeration a (BoundaryModel.nonsingular_injective a ha) hY
    have hb : Function.Bijective (BoundaryModel.rationalBoundary Y) :=
      (BoundaryModel.rationalBoundary_bijective_iff Y e).2
        ((BoundaryModel.nonsingular_iff_rational_bijective a).1 ha)
    exact ⟨LinearMap.ker_eq_bot.2 hb.1, LinearMap.range_eq_top.2 hb.2⟩
  · intro hY
    have hb : Function.Bijective (BoundaryModel.rationalBoundary Y) :=
      ⟨LinearMap.ker_eq_bot.1 hY.1, LinearMap.range_eq_top.1 hY.2⟩
    let l := LinearEquiv.ofBijective (BoundaryModel.rationalBoundary Y) hb
    have hc : Fintype.card (Edge n) = Fintype.card Y := by
      simpa using l.finrank_eq.symm
    let e : Edge n ≃ Y := Fintype.equivOfCardEq hc
    refine ⟨fun i => (e i).val, ?_, ?_⟩
    · ext t
      simp only [Determinantal.selectedColumns, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro ht
        obtain ⟨i, hi⟩ := e.surjective ⟨t, ht⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    · exact (BoundaryModel.nonsingular_iff_rational_bijective _).2
        ((BoundaryModel.rationalBoundary_bijective_iff Y e).1 hb)

end Hypertrees
