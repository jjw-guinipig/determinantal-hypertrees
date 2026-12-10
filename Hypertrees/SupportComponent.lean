import Hypertrees.SupportConnectedObstruction
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Restriction to an actual support component and extension of its kernel. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.SupportSplit

open SupportGram SupportGramComparison SparseForestCharge SimpleGraph

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem zero_of_component_separation (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent) {i j : Fin n}
    (hi : i ∈ C) (hj : j ∉ C) : f i j=0 := by
  by_contra h
  exact hj (C.mem_supp_of_adj_mem_supp hi h)

theorem zero_of_component_separation' (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent) {i j : Fin n}
    (hi : i ∉ C) (hj : j ∈ C) : f i j=0 := by
  rw [Cochain.apply_reverse f j i,zero_of_component_separation f C hj hi,neg_zero]

def componentCochain (f : Cochain n G) (C : (supportGraph f).ConnectedComponent) :
    Cochain n G where
  val i j := if i ∈ C then f i j else 0
  diagonal i := by simp
  skew i j := by
    by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
    · simp [hi,hj,Cochain.apply_reverse f i j]
    · simp [hi,hj,zero_of_component_separation f C hi hj]
    · simp [hi,hj,zero_of_component_separation f C hj hi]
    · simp [hi,hj]

theorem component_apply (f : Cochain n G) (C : (supportGraph f).ConnectedComponent)
    (i j : Fin n) : componentCochain f C i j=if i ∈ C then f i j else 0 := rfl

theorem component_nonzero (f : Cochain n G) (C : (supportGraph f).ConnectedComponent)
    (i j : Fin n) : componentCochain f C i j ≠ 0 ↔ i ∈ C ∧ f i j ≠ 0 := by
  simp only [component_apply]
  split_ifs <;> simp_all

theorem component_allowed (f : Cochain n G) (C : (supportGraph f).ConnectedComponent)
    (i j k : Fin n) (h : Cochain.curl f i j k=0) :
    Cochain.curl (componentCochain f C) i j k=0 := by
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> by_cases hk : k ∈ C
  all_goals
    simp only [Cochain.curl,component_apply,hi,hj,hk,ite_true,ite_false] at h ⊢
  · exact h
  · simpa [zero_of_component_separation f C hi hk,
      zero_of_component_separation f C hj hk] using h
  · simpa [zero_of_component_separation f C hi hj,
      zero_of_component_separation' f C hj hk] using h
  · simp [zero_of_component_separation f C hi hj,
      zero_of_component_separation f C hi hk]
  · simpa [zero_of_component_separation' f C hi hj,
      zero_of_component_separation' f C hi hk] using h
  · simp [zero_of_component_separation f C hj hk]
  · simp
  · simp

/-- A singular restricted support remains singular when the allowed faces
are restricted further and the kernel vector is extended by zero. -/
theorem gram_singular_of_support_restriction (f g : Cochain n G)
    (hsupp : ∀ i j, g i j ≠ 0 → f i j ≠ 0)
    (hallowed : ∀ t : AllowedTriangle f,
      Cochain.curl g t.val.val.1 t.val.val.2.1 t.val.val.2.2=0)
    (hdet : (gram g).det=0) : (gram f).det=0 := by
  obtain ⟨x,hx,hgx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have htranspose : (boundary g).transpose.mulVec x=0 := by
    have h := (Matrix.self_mul_conjTranspose_mulVec_eq_zero (boundary g) x).mp
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,gram] using hgx)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let y : SupportEdge f → ℝ := fun e => extend g x e.val
  have hy : y ≠ 0 := by
    intro hy
    apply hx
    funext e
    let d : SupportEdge f := ⟨e.val,hsupp _ _ e.property⟩
    have h := congrFun hy d
    change extend g x e.val=0 at h
    rw [extend,dif_pos e.property] at h
    exact h
  have hext : extend f y=extend g x := by
    funext e
    by_cases hf : f e.val.1 e.val.2 ≠ 0
    · simp [extend,hf,y]
    · have hg : ¬ g e.val.1 e.val.2 ≠ 0 := fun h => hf (hsupp _ _ h)
      simp [extend,hf,hg]
  have hftranspose : (boundary f).transpose.mulVec y=0 := by
    funext t
    rw [transpose_mulVec,hext]
    have h := congrFun htranspose (⟨t.val,hallowed t⟩ : AllowedTriangle g)
    simpa only [transpose_mulVec,Pi.zero_apply] using h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨y,hy,?_⟩
  rw [gram,← Matrix.mulVec_mulVec,hftranspose,Matrix.mulVec_zero]

theorem gram_singular_of_component (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (hdet : (gram (componentCochain f C)).det=0) : (gram f).det=0 :=
  gram_singular_of_support_restriction f (componentCochain f C)
    (fun i j h => ((component_nonzero f C i j).mp h).2)
    (fun t => component_allowed f C _ _ _ t.property) hdet

end Hypertrees.SupportSplit
