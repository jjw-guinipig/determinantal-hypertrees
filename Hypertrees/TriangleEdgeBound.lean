import Hypertrees.CoefficientIncidence
import Hypertrees.DenseKernelNorm

/-!
# Triangles contained in a prescribed edge set

The count is bounded by the three-halves power of the edge count using the
actual adjacency matrix, its cubic trace and Hilbert--Schmidt norm. The
coarse constant is sufficient for the coefficient enumeration.
-/

open scoped BigOperators Classical ComplexConjugate

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Hypertrees
namespace TriangleEdgeBound

variable {n : ℕ}

/-- Both orientations of every increasing edge. -/
def darts (E : Finset (Edge n)) : Finset (Fin n × Fin n) :=
  E.image Subtype.val ∪ E.image (fun e => (e.val.2, e.val.1))

theorem mem_darts_iff (E : Finset (Edge n)) (i j : Fin n) :
    (i,j) ∈ darts E ↔ ∃ e ∈ E,
      (i = e.val.1 ∧ j = e.val.2) ∨ (i = e.val.2 ∧ j = e.val.1) := by
  simp only [darts, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, Or.inl ⟨congrArg Prod.fst h |>.symm, congrArg Prod.snd h |>.symm⟩⟩
    · exact ⟨e, he, Or.inr ⟨h.1.symm, h.2.symm⟩⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, Prod.ext h.1.symm h.2.symm⟩
    · exact Or.inr ⟨e, he, h.1.symm, h.2.symm⟩

theorem mem_darts_swap (E : Finset (Edge n)) (i j : Fin n) :
    (i,j) ∈ darts E ↔ (j,i) ∈ darts E := by
  simp only [mem_darts_iff]
  constructor <;> rintro ⟨e, he, h | h⟩
  · exact ⟨e,he,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,he,Or.inl ⟨h.2,h.1⟩⟩
  · exact ⟨e,he,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,he,Or.inl ⟨h.2,h.1⟩⟩

theorem card_darts (E : Finset (Edge n)) : (darts E).card = 2 * E.card := by
  have hd : Disjoint (E.image Subtype.val) (E.image (fun e => (e.val.2,e.val.1))) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨e,he,hpe⟩ := Finset.mem_image.mp hp
    obtain ⟨f,hf,hpf⟩ := Finset.mem_image.mp hq
    have h := hpe.trans hpf.symm
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have he' := e.property
    have hf' := f.property
    dsimp at h1 h2
    omega
  have hi : Function.Injective (fun e : Edge n => (e.val.2,e.val.1)) := by
    intro e f h
    apply Subtype.ext
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h2 h1
  rw [darts, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ hi]
  omega

def adjacency (E : Finset (Edge n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (i,j) ∈ darts E then 1 else 0

theorem adjacency_isHermitian (E : Finset (Edge n)) : (adjacency E).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [adjacency, mem_darts_swap E j i]

theorem adjacency_energy (E : Finset (Edge n)) :
    (∑ i, ∑ j, ‖adjacency E i j‖^2) = (2 * E.card : ℝ) := by
  have he (i j : Fin n) : ‖adjacency E i j‖^2 =
      if (i,j) ∈ darts E then (1 : ℝ) else 0 := by
    split_ifs with h <;> simp [adjacency, h]
  simp_rw [he]
  have hsum : (∑ p : Fin n × Fin n, if p ∈ darts E then (1 : ℝ) else 0) =
      ((darts E).card : ℝ) := by simp
  rw [Fintype.sum_prod_type, card_darts] at hsum
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsum

/-- The increasing triangles all of whose edges lie in E. -/
def triangles (E : Finset (Edge n)) : Finset (Triangle n) :=
  Finset.univ.filter (fun t => CochainCoefficients.triangleEdges t ⊆ E)

def closedTriples (E : Finset (Edge n)) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t => (t.1,t.2.1) ∈ darts E ∧
    (t.2.1,t.2.2) ∈ darts E ∧ (t.2.2,t.1) ∈ darts E)

theorem card_triangles_le_closedTriples (E : Finset (Edge n)) :
    (triangles E).card ≤ (closedTriples E).card := by
  have hinj := Finset.card_image_of_injective (triangles E)
    (Subtype.val_injective : Function.Injective (fun t : Triangle n => t.val))
  rw [← hinj]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  have hE := (Finset.mem_filter.mp hs).2
  have h1 : CochainCoefficients.firstEdge s ∈ E := hE (by simp [CochainCoefficients.triangleEdges])
  have h2 : CochainCoefficients.lastEdge s ∈ E := hE (by simp [CochainCoefficients.triangleEdges])
  have h3 : CochainCoefficients.outerEdge s ∈ E := hE (by simp [CochainCoefficients.triangleEdges])
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · exact (mem_darts_iff _ _ _).2 ⟨_,h1,Or.inl ⟨rfl,rfl⟩⟩
  · exact (mem_darts_iff _ _ _).2 ⟨_,h2,Or.inl ⟨rfl,rfl⟩⟩
  · exact (mem_darts_iff _ _ _).2 ⟨_,h3,Or.inr ⟨rfl,rfl⟩⟩

theorem trace_cube_adjacency (E : Finset (Edge n)) :
    Matrix.trace (adjacency E ^ 3) = ((closedTriples E).card : ℂ) := by
  rw [trace_cube_eq_sum]
  have he (i j k : Fin n) : adjacency E i j * adjacency E j k * adjacency E k i =
      if (i,j) ∈ darts E ∧ (j,k) ∈ darts E ∧ (k,i) ∈ darts E then (1 : ℂ) else 0 := by
    by_cases h1 : (i,j) ∈ darts E <;> by_cases h2 : (j,k) ∈ darts E <;>
      by_cases h3 : (k,i) ∈ darts E <;> simp [adjacency,h1,h2,h3]
  simp_rw [he]
  have hs : (∑ t : Fin n × Fin n × Fin n,
      if (t.1,t.2.1) ∈ darts E ∧ (t.2.1,t.2.2) ∈ darts E ∧ (t.2.2,t.1) ∈ darts E
        then (1 : ℂ) else 0) = ((closedTriples E).card : ℂ) := by
    simp [closedTriples, Finset.sum_boole]
  simpa only [Fintype.sum_prod_type] using hs

/-- The number of triangles is at most `(2e) sqrt(2e)`. -/
theorem card_triangles_le (E : Finset (Edge n)) :
    ((triangles E).card : ℝ) ≤ (2 * E.card : ℝ) * Real.sqrt (2 * E.card : ℝ) := by
  have hcard : ((triangles E).card : ℝ) ≤ (closedTriples E).card := by
    exact_mod_cast card_triangles_le_closedTriples E
  have htrace := norm_trace_cube_le_opNorm_mul_sum (adjacency E) (adjacency_isHermitian E)
  rw [trace_cube_adjacency, Complex.norm_natCast] at htrace
  have henergy : (∑ i, ∑ j, ‖adjacency E j i‖^2) = (2 * E.card : ℝ) := by
    rw [Finset.sum_comm]
    exact adjacency_energy E
  rw [henergy] at htrace
  have hop := matrixOperator_norm_sq_le_energy (adjacency E)
  rw [adjacency_energy] at hop
  have hsqrt : ‖matrixOperator (adjacency E)‖ ≤ Real.sqrt (2 * E.card : ℝ) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * E.card by positivity)
    nlinarith [Real.sqrt_nonneg (2 * E.card : ℝ), norm_nonneg (matrixOperator (adjacency E))]
  calc
    _ ≤ ((closedTriples E).card : ℝ) := hcard
    _ ≤ ‖matrixOperator (adjacency E)‖ * (2 * E.card : ℝ) := htrace
    _ ≤ Real.sqrt (2 * E.card : ℝ) * (2 * E.card : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    _ = _ := by ring

end TriangleEdgeBound
end Hypertrees
