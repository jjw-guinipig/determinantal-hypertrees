import Hypertrees.CochainMoments
import Hypertrees.FiniteRemoval
import Hypertrees.BoundarySampling

/-!
# Boundary laws attached to cochain classes

An independent uniform orientation is part of each law. Removing a fixed
number of triangles on which a class vanishes gives the same missing-boundary
law, irrespective of which such triangles are present.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

namespace FiniteLaw

theorem uniform_prod {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    (uniform : FiniteLaw (α × β)) = prod (uniform : FiniteLaw α) uniform := by
  ext x
  simp [uniform, prod, Fintype.card_prod, Nat.cast_mul, mul_comm]

end FiniteLaw

namespace CochainBoundaryLaw

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The value on either orientation of a triangle. -/
def orientedValue (c : CochainClass (n+1) G) (x : Triangle (n+1) × Bool) : G :=
  if x.2 then CochainClass.evaluate c x.1.boundary
    else -CochainClass.evaluate c x.1.boundary

def allLaw [Nonempty (Triangle (n+1))] (c : CochainClass (n+1) G) : FiniteLaw G :=
  FiniteLaw.map (orientedValue c) FiniteLaw.uniform

/-- Both orientations of each present face. -/
def presentOriented (Y : Finset (Triangle (n+1))) : Finset (Triangle (n+1) × Bool) :=
  Y.product Finset.univ

def missingEquiv (Y : Finset (Triangle (n+1))) :
    MissingTriangle Y × Bool ≃ {x : Triangle (n+1) × Bool // x ∉ presentOriented Y} where
  toFun x := ⟨(x.1.val, x.2), by simp [presentOriented, x.1.property]⟩
  invFun x := (⟨x.val.1, by simpa [presentOriented] using x.property⟩, x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

instance orientedMissingNonempty (Y : Finset (Triangle (n+1)))
    [Nonempty (MissingTriangle Y)] :
    Nonempty {x : Triangle (n+1) × Bool // x ∉ presentOriented Y} :=
  ⟨missingEquiv Y (Classical.choice inferInstance, true)⟩

def directMissingLaw (Y : Finset (Triangle (n+1))) [Nonempty (MissingTriangle Y)]
    (c : CochainClass (n+1) G) : FiniteLaw G :=
  FiniteLaw.map (fun x : MissingTriangle Y × Bool => orientedValue c (x.1.val, x.2))
    (FiniteLaw.prod FiniteLaw.uniform FiniteLaw.uniform)

/-- The fallback at an empty population is only used on configurations that
cannot occur in the hypertree applications with sufficiently many vertices. -/
def missingLaw (Y : Finset (Triangle (n+1))) (c : CochainClass (n+1) G) : FiniteLaw G :=
  if h : Nonempty (MissingTriangle Y) then @directMissingLaw n G _ _ Y h c
    else FiniteLaw.pure 0

@[simp] theorem missingLaw_of_nonempty (Y : Finset (Triangle (n+1)))
    [Nonempty (MissingTriangle Y)] (c : CochainClass (n+1) G) :
    missingLaw Y c = directMissingLaw Y c := by
  unfold missingLaw
  rw [dite_eq_left (inferInstance : Nonempty (MissingTriangle Y))]

theorem directMissingLaw_eq_removed (Y : Finset (Triangle (n+1)))
    [Nonempty (MissingTriangle Y)] (c : CochainClass (n+1) G) :
    directMissingLaw Y c = FiniteLaw.removedLaw (presentOriented Y) (orientedValue c) := by
  let e := missingEquiv Y
  let g : {x : Triangle (n+1) × Bool // x ∉ presentOriented Y} → G :=
    fun a => orientedValue c a.val
  have he : FiniteLaw.map e (FiniteLaw.uniform : FiniteLaw (MissingTriangle Y × Bool)) =
      FiniteLaw.uniform := FiniteLaw.map_uniform_equiv e
  calc
    directMissingLaw Y c =
        FiniteLaw.map (fun x : MissingTriangle Y × Bool => g (e x))
          (FiniteLaw.uniform : FiniteLaw (MissingTriangle Y × Bool)) := by
      change FiniteLaw.map _ (FiniteLaw.prod FiniteLaw.uniform FiniteLaw.uniform) = _
      rw [FiniteLaw.uniform_prod]
      rfl
    _ = FiniteLaw.map g (FiniteLaw.map e FiniteLaw.uniform) :=
      (FiniteLaw.map_map e g FiniteLaw.uniform).symm
    _ = FiniteLaw.removedLaw (presentOriented Y) (orientedValue c) :=
      congrArg (FiniteLaw.map g) he

omit [Fintype G] in
theorem orientedValue_eq_zero_of_present (Y : Finset (Triangle (n+1)))
    (c : CochainClass (n+1) G) (hc : Y ⊆ c.allowedTriangles)
    (x : Triangle (n+1) × Bool) (hx : x ∈ presentOriented Y) : orientedValue c x = 0 := by
  have ht : x.1 ∈ Y := (Finset.mem_product.mp hx).1
  have hz := (CochainClass.mem_allowedTriangles c x.1).1 (hc ht)
  simp [orientedValue, hz]

/-- Missing-boundary laws depend only on the cochain class and the number of
present zero-valued triangles. This is the independence assertion in §3.1. -/
theorem missingLaw_eq_of_card_eq (Y Z : Finset (Triangle (n+1)))
    [Nonempty (MissingTriangle Y)] [Nonempty (MissingTriangle Z)]
    (c : CochainClass (n+1) G) (hY : Y ⊆ c.allowedTriangles)
    (hZ : Z ⊆ c.allowedTriangles) (hcard : Y.card = Z.card) :
    missingLaw Y c = missingLaw Z c := by
  let : Nonempty (Triangle (n+1)) := ⟨(Classical.choice
    (inferInstance : Nonempty (MissingTriangle Y))).val⟩
  rw [missingLaw_of_nonempty, missingLaw_of_nonempty,
    directMissingLaw_eq_removed, directMissingLaw_eq_removed]
  apply FiniteLaw.removedLaw_eq_of_card_eq (presentOriented Y) (presentOriented Z)
    (orientedValue c) 0
    (orientedValue_eq_zero_of_present Y c hY)
    (orientedValue_eq_zero_of_present Z c hZ)
  simp [presentOriented, hcard]

/-- The TV difference is bounded by the proportion of present triangles. -/
theorem tv_all_missing_le (Y : Finset (Triangle (n+1)))
    [Nonempty (Triangle (n+1))] [Nonempty (MissingTriangle Y)]
    (c : CochainClass (n+1) G) (hY : Y ⊆ c.allowedTriangles) :
    FiniteLaw.tv (allLaw c) (missingLaw Y c) ≤
      (Y.card : ℝ) / Fintype.card (Triangle (n+1)) := by
  rw [allLaw, missingLaw_of_nonempty, directMissingLaw_eq_removed]
  have h := FiniteLaw.tv_removed_le (presentOriented Y) (orientedValue c) 0
    (orientedValue_eq_zero_of_present Y c hY)
  have hs : (presentOriented Y).card = Y.card * 2 := by simp [presentOriented]
  have hc : Fintype.card (Triangle (n+1) × Bool) =
      Fintype.card (Triangle (n+1)) * 2 := by simp
  rw [hs, hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h
  convert h using 1
  field_simp

/-- The precise `3/N` error with `N = n+1` vertices and the hypertree face count. -/
theorem tv_all_missing_le_three_div (Y : Finset (Triangle (n+1)))
    [Nonempty (Triangle (n+1))] [Nonempty (MissingTriangle Y)]
    (hn : 2 ≤ n) (hcard : Y.card = n.choose 2)
    (c : CochainClass (n+1) G) (hY : Y ⊆ c.allowedTriangles) :
    FiniteLaw.tv (allLaw c) (missingLaw Y c) ≤ 3 / ((n : ℝ) + 1) := by
  have h := tv_all_missing_le Y c hY
  rw [hcard, card_triangle] at h
  have hr := present_triangle_fraction (n+1) (by omega)
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using h.trans_eq hr

end CochainBoundaryLaw
end Hypertrees
