import Hypertrees.SupportConnectedObstruction
import Mathlib.Algebra.Field.ZMod

open scoped BigOperators Classical
noncomputable section

namespace Hypertrees.Manuscript

abbrev OrientedFace (n : ℕ) := Triangle n × Bool
abbrev FaceTuple (n u : ℕ) := Fin u → OrientedFace n

/-- A column in the full edge coordinates. Boolean true means vertex order. -/
def boundaryColumn (p : ℕ) {n : ℕ} (t : OrientedFace n) (e : Edge n) : ZMod p :=
  let a : ZMod p := (t.1.boundary.val e.val.1 e.val.2 : ℤ)
  if t.2 then a else -a

def differenceColumns (p : ℕ) {n u : ℕ} (x y : FaceTuple n u)
    (i : Fin u) (e : Edge n) : ZMod p :=
  boundaryColumn p (x i) e - boundaryColumn p (y i) e

/-- Trivial kernel of the matrix with these columns over the residue field. -/
def FullColumnRank {ι E R : Type*} [Fintype ι] [Field R] (M : ι → E → R) : Prop :=
  ∀ c : ι → R, (∀ e, ∑ i, c i * M i e = 0) → c = 0

theorem fullColumnRank_of_pivots {ι E R : Type*} [Fintype ι] [Field R]
    (M : ι → E → R) (h : ∀ i, ∃ e, M i e ≠ 0 ∧ ∀ j, j ≠ i → M j e = 0) :
    FullColumnRank M := by
  classical
  intro c hc
  funext i
  obtain ⟨e, hi, hj⟩ := h i
  have hs : ∑ j, c j * M j e = c i * M i e := Finset.sum_eq_single i
    (fun j _ hji => by rw [hj j hji, mul_zero]) (by simp)
  exact (mul_eq_zero.mp (hs.symm.trans (hc e))).resolve_right hi

theorem not_fullColumnRank_of_zero_column {ι E R : Type*} [Fintype ι] [Field R]
    (M : ι → E → R) (i : ι) (hi : ∀ e, M i e = 0) : ¬ FullColumnRank M := by
  classical
  let c : ι → R := fun j => if j = i then 1 else 0
  intro h
  have hc : c = 0 := h c (fun e => by simp [c, ite_mul, hi])
  have hz := congrFun hc i
  simpa [c] using hz

theorem not_full_difference_of_match {n u p : ℕ} [Fact p.Prime]
    {x y : FaceTuple n u} {i : Fin u} (h : x i = y i) :
    ¬ FullColumnRank (differenceColumns p x y) :=
  not_fullColumnRank_of_zero_column _ i (fun e => by simp [differenceColumns, h])

open SupportSplit

private theorem column_zero_of_missing_endpoint {n : ℕ} (p : ℕ)
    (s : OrientedFace n) (e : Edge n) (h :
      e.val.1 ∉ triangleVertexSet s.1 ∨ e.val.2 ∉ triangleVertexSet s.1) :
    boundaryColumn p s e = 0 := by
  rcases h with h | h <;>
    simp only [triangleVertexSet, Finset.mem_insert, Finset.mem_singleton,
      not_or] at h <;>
    rcases h with ⟨h₁, h₂, h₃⟩ <;>
    simp [boundaryColumn, Triangle.boundary, CycleLattice.triangle_apply,
      CycleLattice.edgeChain_apply, h₁, h₂, h₃]

/-- An edge through a private vertex is a pivot, in either orientation. -/
theorem pivot_through_vertex {n p : ℕ} [Fact p.Prime]
    (t : OrientedFace n) (v : Fin n) (hv : v ∈ triangleVertexSet t.1) :
    ∃ e : Edge n, boundaryColumn p t e ≠ 0 ∧
      ∀ s : OrientedFace n, v ∉ triangleVertexSet s.1 → boundaryColumn p s e = 0 := by
  have hab := t.1.property.1.ne
  have hbc := t.1.property.2.ne
  have hac := (lt_trans t.1.property.1 t.1.property.2).ne
  let ab : Edge n := ⟨(t.1.val.1, t.1.val.2.1), t.1.property.1⟩
  let bc : Edge n := ⟨(t.1.val.2.1, t.1.val.2.2), t.1.property.2⟩
  have ha : boundaryColumn p t ab ≠ 0 := by
    cases hb : t.2 <;>
      simp [boundaryColumn, ab, Triangle.boundary, hab, hbc, hac,
        hab.symm, hbc.symm, hac.symm, hb]
  have hc : boundaryColumn p t bc ≠ 0 := by
    cases hb : t.2 <;>
      simp [boundaryColumn, bc, Triangle.boundary, hab, hbc, hac,
        hab.symm, hbc.symm, hac.symm, hb]
  simp only [triangleVertexSet, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨ab, ha, fun s h => column_zero_of_missing_endpoint p s ab (Or.inl h)⟩
  · exact ⟨ab, ha, fun s h => column_zero_of_missing_endpoint p s ab (Or.inr h)⟩
  · exact ⟨bc, hc, fun s h => column_zero_of_missing_endpoint p s bc (Or.inr h)⟩

/-- A vertex private to each left face among both tuples supplies both rank tests. -/
theorem ranks_of_private_vertices {n u p : ℕ} [Fact p.Prime] (x y : FaceTuple n u)
    (h : ∀ i, ∃ v ∈ triangleVertexSet (x i).1,
      (∀ j, j ≠ i → v ∉ triangleVertexSet (x j).1) ∧
      (∀ j, v ∉ triangleVertexSet (y j).1)) :
    FullColumnRank (fun i => boundaryColumn p (x i)) ∧
      FullColumnRank (differenceColumns p x y) := by
  have hpiv (i : Fin u) : ∃ e, boundaryColumn p (x i) e ≠ 0 ∧
      (∀ j, j ≠ i → boundaryColumn p (x j) e = 0) ∧
      (∀ j, boundaryColumn p (y j) e = 0) := by
    obtain ⟨v, hv, hx, hy⟩ := h i
    obtain ⟨e, he, hz⟩ := pivot_through_vertex (p := p) (x i) v hv
    exact ⟨e, he, fun j hji => hz _ (hx j hji), fun j => hz _ (hy j)⟩
  constructor
  · apply fullColumnRank_of_pivots
    intro i
    obtain ⟨e, he, hx, _⟩ := hpiv i
    exact ⟨e, he, hx⟩
  · apply fullColumnRank_of_pivots
    intro i
    obtain ⟨e, he, hx, hy⟩ := hpiv i
    exact ⟨e, by simpa [differenceColumns, hy] using he,
      fun j hj => by simp [differenceColumns, hx j hj, hy]⟩

end Hypertrees.Manuscript
