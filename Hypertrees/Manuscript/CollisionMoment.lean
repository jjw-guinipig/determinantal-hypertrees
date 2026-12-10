import Hypertrees.Manuscript.Collision
import Hypertrees.Manuscript.FixedCycleIdentity
import Hypertrees.Manuscript.MomentReduction
import Hypertrees.DeterminantCutoff

open scoped BigOperators Classical
noncomputable section

namespace Hypertrees.Manuscript

variable {p n u : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Fintype G]

def faceCycle (t : OrientedFace n) : CycleLattice n :=
  if t.2 then t.1.boundary else -t.1.boundary

theorem primaryCycleClass_face (T : Hypertree n) (x : FaceTuple (n+1) u) (i : Fin u) :
    primaryCycleClass p T (faceCycle (x i)) = classes p T x i := by
  cases h : (x i).2 <;>
    simp [primaryCycleClass, faceCycle, classes, BoundarySampling.orientedBoundaryClass,
      FirstHomology.boundaryClass, h] <;> rfl

def projectedTuple (T : Hypertree n) (φ : Surjection (T.PrimaryHomology p) G)
    (x : FaceTuple (n+1) u) : Fin u → G := fun i => φ.val (classes p T x i)

theorem equal_projected_iff_kills (T : Hypertree n) (φ : Surjection (T.PrimaryHomology p) G)
    (x y : FaceTuple (n+1) u) :
    projectedTuple T φ x = projectedTuple T φ y ↔
      ∀ i, φ.val (primaryCycleClass p T (faceCycle (x i) - faceCycle (y i))) = 0 := by
  have he (i) : primaryCycleClass p T (faceCycle (x i) - faceCycle (y i)) =
      classes p T x i - classes p T y i := by
    change PrimaryComponent.projection T.Homology p ((QuotientAddGroup.mk' (boundarySubgroup (T.faces : Set (Triangle (n+1))))) (_ - _)) = _
    rw [map_sub]
    refine (map_sub (PrimaryComponent.projection T.Homology p) _ _).trans ?_
    exact congrArg₂ (· - ·) (primaryCycleClass_face T x i) (primaryCycleClass_face T y i)
  simp only [he, map_sub, sub_eq_zero]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

def killedAtTree (T : Hypertree n) (z : Fin u → CycleLattice (n+1)) (G : Type*)
    [AddCommGroup G] : ℝ :=
  Nat.card {φ : Surjection (T.PrimaryHomology p) G // ∀ i, φ.val (primaryCycleClass p T (z i)) = 0}

def collisionAtTree (T : Hypertree n) (ν : FiniteLaw (FaceTuple (n+1) u))
    (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  ∑ φ : Surjection (T.PrimaryHomology p) G, ∑ a : Fin u → G,
    (FiniteLaw.map (projectedTuple T φ) ν a - (FiniteLaw.uniform : FiniteLaw (Fin u → G)) a)^2

/-- Exact collision identity for the actual primary homology and any independent
tuple law. Each pair is tested on its signed integral difference cycles. -/
theorem collisionAtTree_eq_killed (T : Hypertree n) (ν : FiniteLaw (FaceTuple (n+1) u)) :
    collisionAtTree (p := p) T ν G =
      (FiniteLaw.prod ν ν).expect (fun xy => killedAtTree (p := p) T
        (fun i => faceCycle (xy.1 i) - faceCycle (xy.2 i)) G) -
        (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) * (Fintype.card (Fin u → G) : ℝ)⁻¹ := by
  classical
  let μ := FiniteLaw.prod ν ν
  let P := fun (φ : Surjection (T.PrimaryHomology p) G) (xy : FaceTuple (n+1) u × FaceTuple (n+1) u) =>
    projectedTuple T φ xy.1 = projectedTuple T φ xy.2
  have hcount (xy) : killedAtTree (p := p) T (fun i => faceCycle (xy.1 i) - faceCycle (xy.2 i)) G =
      ∑ φ, if P φ xy then (1:ℝ) else 0 := by
    unfold killedAtTree
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    simp only [Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero, P, equal_projected_iff_kills]
  unfold collisionAtTree
  simp_rw [collision_excess, ← collision_probability ν, hcount]
  rw [Finset.sum_sub_distrib, FiniteLaw.expect_finset_sum]
  simp only [FiniteLaw.expect_indicator, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card, P]
  congr 1
  apply Finset.sum_congr rfl
  intro φ _
  symm
  classical
  rw [← FiniteLaw.expect_indicator]
  congr 1
  funext xy
  by_cases h : projectedTuple T φ xy.1 = projectedTuple T φ xy.2 <;> simp [h]

/-- Exact first-moment identity for the quotient by an independently sampled tuple. -/
theorem independent_quotientMoment (ν : FiniteLaw (FaceTuple (n+1) u)) :
    quotientMoment p (fun _ : Hypertree n => ν) G =
      ν.expect (fun x => (Hypertree.law n).expect (fun T =>
        killedAtTree (p := p) T (fun i => faceCycle (x i)) G)) := by
  rw [quotientMoment_eq_killing]
  unfold FiniteLaw.expect killedAtTree
  simp_rw [primaryCycleClass_face, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro T _
  ring

end Hypertrees.Manuscript
