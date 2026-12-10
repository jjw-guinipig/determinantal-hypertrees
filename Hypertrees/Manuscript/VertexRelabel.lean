import Hypertrees.Manuscript.FixedCycleIdentity
import Hypertrees.SupportConnectedObstruction
import Hypertrees.BoundaryCokernel

open scoped Classical BigOperators
noncomputable section

namespace Hypertrees.Manuscript

open SupportSplit

variable {N : ℕ}

/-- Apply a vertex permutation to both indices of an integral cycle. -/
def permuteCycle (π : Equiv.Perm (Fin N)) : CycleLattice N →+ CycleLattice N where
  toFun z := ⟨fun i j => z.val (π.symm i) (π.symm j),
    ⟨fun i => z.property.1.1 _, fun i j => z.property.1.2 _ _⟩,
    fun i => (π.symm.sum_comp (fun j => z.val (π.symm i) j)).trans (z.property.2 _)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem permuteCycle_inverse (π : Equiv.Perm (Fin N)) (z : CycleLattice N) :
    permuteCycle π.symm (permuteCycle π z) = z := by
  apply Subtype.ext
  funext i j
  change z.val (π.symm (π i)) (π.symm (π j)) = _
  simp

def cyclePerm (π : Equiv.Perm (Fin N)) : CycleLattice N ≃+ CycleLattice N where
  toFun := permuteCycle π
  invFun := permuteCycle π.symm
  left_inv := permuteCycle_inverse π
  right_inv := permuteCycle_inverse π.symm
  map_add' := (permuteCycle π).map_add

@[simp] theorem permuteCycle_triangle (π : Equiv.Perm (Fin N)) (a b c : Fin N) :
    permuteCycle π (CycleLattice.triangle a b c) = CycleLattice.triangle (π a) (π b) (π c) := by
  apply Subtype.ext
  funext i j
  change (CycleLattice.triangle a b c).val (π.symm i) (π.symm j) = _
  simp only [CycleLattice.triangle_apply, CycleLattice.edgeChain_apply, Equiv.symm_apply_eq]

private theorem sorted_triangle (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ t : Triangle N, triangleVertexSet t = {a,b,c} ∧
      (t.boundary = CycleLattice.triangle a b c ∨ t.boundary = -CycleLattice.triangle a b c) := by
  have make (i j k : Fin N) (hij : i < j) (hjk : j < k)
      (hs : ({i,j,k} : Finset (Fin N)) = {a,b,c})
      (h : CycleLattice.triangle i j k = CycleLattice.triangle a b c ∨
        CycleLattice.triangle i j k = -CycleLattice.triangle a b c) :
      ∃ t : Triangle N, triangleVertexSet t = {a,b,c} ∧
        (t.boundary = CycleLattice.triangle a b c ∨ t.boundary = -CycleLattice.triangle a b c) :=
    ⟨⟨(i,j,k),hij,hjk⟩,hs,h⟩
  rcases lt_or_gt_of_ne hab with h | h
  · by_cases h' : b < c
    · exact make a b c h h' rfl (Or.inl rfl)
    · by_cases h'' : a < c
      · apply make a c b h'' (by omega) (by ext; simp [or_comm, or_assoc, or_left_comm])
        exact Or.inr (CycleLattice.triangle_swap_right a b c)
      · apply make c a b (by omega) h (by ext; simp [or_comm, or_assoc, or_left_comm])
        left
        apply Subtype.ext
        funext i j
        simp only [CycleLattice.triangle_apply, CycleLattice.edgeChain_apply] <;> abel
  · by_cases h' : a < c
    · apply make b a c h h' (by ext; simp [or_comm, or_assoc, or_left_comm])
      right
      apply Subtype.ext
      funext i j
      change (CycleLattice.triangle b a c).val i j = -(CycleLattice.triangle a b c).val i j
      simp only [CycleLattice.triangle_apply, CycleLattice.edgeChain_apply] <;> abel
    · by_cases h'' : b < c
      · apply make b c a h'' (by omega) (by ext; simp [or_comm, or_assoc, or_left_comm])
        left
        apply Subtype.ext
        funext i j
        simp only [CycleLattice.triangle_apply, CycleLattice.edgeChain_apply] <;> abel
      · apply make c b a (by omega) h (by ext; simp [or_comm, or_assoc, or_left_comm])
        right
        apply Subtype.ext
        funext i j
        change (CycleLattice.triangle c b a).val i j = -(CycleLattice.triangle a b c).val i j
        simp only [CycleLattice.triangle_apply, CycleLattice.edgeChain_apply] <;> abel

private theorem exists_permuted_face (π : Equiv.Perm (Fin N)) (t : Triangle N) :
    ∃ s : Triangle N, triangleVertexSet s = (triangleVertexSet t).map π.toEmbedding ∧
      (s.boundary = permuteCycle π t.boundary ∨ s.boundary = -permuteCycle π t.boundary) := by
  simpa [triangleVertexSet, Triangle.boundary] using
    sorted_triangle (π t.val.1) (π t.val.2.1) (π t.val.2.2)
      (π.injective.ne t.property.1.ne)
      (π.injective.ne (lt_trans t.property.1 t.property.2).ne) (π.injective.ne t.property.2.ne)

def permutedFace (π : Equiv.Perm (Fin N)) (t : Triangle N) : Triangle N :=
  (exists_permuted_face π t).choose

theorem permutedFace_vertices (π : Equiv.Perm (Fin N)) (t : Triangle N) :
    triangleVertexSet (permutedFace π t) = (triangleVertexSet t).map π.toEmbedding :=
  (exists_permuted_face π t).choose_spec.1

theorem permutedFace_inverse (π : Equiv.Perm (Fin N)) (t : Triangle N) :
    permutedFace π.symm (permutedFace π t) = t := by
  apply triangleVertexSet_injective
  rw [permutedFace_vertices, permutedFace_vertices]
  ext i
  simp

def facePerm (π : Equiv.Perm (Fin N)) : Equiv.Perm (Triangle N) where
  toFun := permutedFace π
  invFun := permutedFace π.symm
  left_inv := permutedFace_inverse π
  right_inv := permutedFace_inverse π.symm

def orientationSign (π : Equiv.Perm (Fin N)) (t : Triangle N) : ℤ :=
  if (facePerm π t).boundary = permuteCycle π t.boundary then 1 else -1

theorem facePerm_boundary (π : Equiv.Perm (Fin N)) (t : Triangle N) :
    (facePerm π t).boundary = orientationSign π t • permuteCycle π t.boundary := by
  rcases (exists_permuted_face π t).choose_spec.2 with h | h
  · change (facePerm π t).boundary = permuteCycle π t.boundary at h
    simp [orientationSign, h]
  · change (facePerm π t).boundary = -permuteCycle π t.boundary at h
    by_cases he : (facePerm π t).boundary = permuteCycle π t.boundary <;>
      simp [orientationSign, he, h]

/-- Labeled embeddings are applied to the star expansion. This also defines
the pulled-back test on the noninjective vertex maps used for IID comparison. -/
def placeCycle {d : ℕ} (x : Fin (d+1) → Fin N) (z : CycleLattice (d+1)) : CycleLattice N :=
  ∑ e : Edge d, CycleLattice.starCoordinates d z e •
    CycleLattice.triangle (x 0) (x e.val.1.succ) (x e.val.2.succ)

@[simp] theorem permute_placeCycle {d : ℕ} (π : Equiv.Perm (Fin N)) (x : Fin (d+1) → Fin N)
    (z : CycleLattice (d+1)) : permuteCycle π (placeCycle x z) = placeCycle (π ∘ x) z := by
  simp [placeCycle, Function.comp_def, map_sum, map_zsmul]

end Hypertrees.Manuscript
