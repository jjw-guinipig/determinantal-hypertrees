import Hypertrees.Manuscript.BoundaryRank
import Hypertrees.InducedBoundary
import Hypertrees.FiniteKernel

open scoped BigOperators Classical
noncomputable section

namespace Hypertrees.Manuscript

open SparseHighLow SupportSplit

variable {n m : ℕ}

theorem contained_probability_le (μ : FiniteLaw (Triangle n)) (U : Finset (Fin n))
    {a : ℝ} (ha : ∀ t, μ t ≤ a) :
    μ.prob (TriangleIn U) ≤ (U.card.choose 3 : ℝ) * a := by
  classical
  let F := fun t : Triangle n => if TriangleIn U t then μ t else 0
  change (∑ t, F t) ≤ _
  rw [sum_triangles_induced U F (fun t h => by simp [F, h])]
  calc
    _ ≤ ∑ _t : Triangle U.card, a := Finset.sum_le_sum fun t _ => by
      simpa [F, triangleEmbedding_in] using ha (triangleEmbedding U t)
    _ = _ := by simp [card_triangle]

def allVertices (x : Fin m → Triangle n) : Finset (Fin n) :=
  Finset.univ.biUnion fun j => triangleVertexSet (x j)

theorem allVertices_card (x : Fin m → Triangle n) : (allVertices x).card ≤ 3*m := by
  classical
  have hc (t : Triangle n) : (triangleVertexSet t).card = 3 := by
    have hab := t.property.1.ne
    have hbc := t.property.2.ne
    have hac := (lt_trans t.property.1 t.property.2).ne
    simp [triangleVertexSet, hab, hbc, hac]
  calc
    _ ≤ ∑ j, (triangleVertexSet (x j)).card := Finset.card_biUnion_le
    _ = _ := by simp [hc, Nat.mul_comm]

/-- The chosen face is covered by the vertices of all the other positions. -/
def CoveredAt {r : ℕ} (x : Fin r → Triangle n) (i : Fin r) : Prop :=
  ∀ v ∈ triangleVertexSet (x i), ∃ j, j ≠ i ∧ v ∈ triangleVertexSet (x j)

private theorem covered_cons (t : Triangle n) (x : Fin m → Triangle n) :
    CoveredAt (Fin.cons t x) 0 ↔ TriangleIn (allVertices x) t := by
  classical
  have h (v : Fin n) :
      (∃ j : Fin (m+1), j ≠ 0 ∧ v ∈ triangleVertexSet ((Fin.cons t x : Fin (m+1) → Triangle n) j)) ↔
      v ∈ allVertices x := by
    constructor
    · rintro ⟨j, hj, hv⟩
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ j => exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa using hv⟩
    · intro hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      exact ⟨j.succ, Fin.succ_ne_zero j, by simpa using hj⟩
  change (∀ v ∈ triangleVertexSet t, ∃ j, j ≠ 0 ∧ v ∈ triangleVertexSet ((Fin.cons t x : Fin (m+1) → Triangle n) j)) ↔ _
  simp only [h]
  constructor
  · intro hall
    exact ⟨hall _ (by simp [triangleVertexSet]), hall _ (by simp [triangleVertexSet]),
      hall _ (by simp [triangleVertexSet])⟩
  · intro hall v hv
    simp only [triangleVertexSet, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2

private theorem covered_reindex {r : ℕ} (e : Equiv.Perm (Fin r))
    (x : Fin r → Triangle n) (i : Fin r) :
    CoveredAt (fun j => x (e j)) i ↔ CoveredAt x (e i) := by
  constructor
  · intro h v hv
    obtain ⟨j, hj, hvj⟩ := h v hv
    exact ⟨e j, fun he => hj (e.injective he), hvj⟩
  · intro h v hv
    obtain ⟨j, hj, hvj⟩ := h v hv
    refine ⟨e.symm j, ?_, by simpa using hvj⟩
    intro he
    exact hj (by simpa using congrArg e he)

/-- Expose the head only after the full tail has been fixed. -/
private theorem covered_head_le (μ : FiniteLaw (Triangle n)) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : ∀ t, μ t ≤ a) :
    (μ.iid (m+1)).prob (fun x => CoveredAt x 0) ≤ ((3*m).choose 3 : ℝ) * a := by
  classical
  let ν := μ.iid m
  change (FiniteLaw.map _ (FiniteLaw.prod μ ν)).prob _ ≤ _
  rw [FiniteLaw.prob_map]
  unfold FiniteLaw.prob
  simp only [Fintype.sum_prod_type, FiniteLaw.prod_apply, covered_cons]
  rw [Finset.sum_comm]
  have hf (t : Triangle n) (x : Fin m → Triangle n) :
      (if TriangleIn (allVertices x) t then μ t * ν x else 0) =
      ν x * (if TriangleIn (allVertices x) t then μ t else 0) := by
    split_ifs <;> ring
  simp_rw [hf, ← Finset.mul_sum]
  change ν.expect (fun x => μ.prob (TriangleIn (allVertices x))) ≤ _
  rw [← ν.expect_const (((3*m).choose 3 : ℝ) * a)]
  apply FiniteLaw.expect_mono
  intro x
  apply (contained_probability_le μ _ ha).trans
  apply mul_le_mul_of_nonneg_right _ ha₀
  exact_mod_cast Nat.choose_le_choose 3 (allVertices_card x)

private theorem iid_reindex {α : Type*} [Fintype α] {r : ℕ} (μ : FiniteLaw α)
    (e : Equiv.Perm (Fin r)) :
    FiniteLaw.map (fun x : Fin r → α => fun j => x (e j)) (μ.iid r) = μ.iid r := by
  let E := Equiv.arrowCongr e.symm (Equiv.refl α)
  change FiniteLaw.map E _ = _
  apply FiniteLaw.ext
  intro x
  rw [FiniteLaw.map_equiv_apply, FiniteLaw.iid_apply, FiniteLaw.iid_apply]
  exact e.symm.prod_comp (fun j => μ (x j))

/-- For r=m+1 independent proposals the chance some face has no private vertex
is at most r times choose(3(r-1),3) times the largest proposal mass. -/
theorem private_vertex_failure_le (μ : FiniteLaw (Triangle n)) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : ∀ t, μ t ≤ a) :
    (μ.iid (m+1)).prob (fun x => ∃ i, CoveredAt x i) ≤
      ((m+1 : ℕ) : ℝ) * ((3*m).choose 3 : ℝ) * a := by
  classical
  apply ((μ.iid (m+1)).prob_exists_le_sum (fun i x => CoveredAt x i)).trans
  have hi (i : Fin (m+1)) :
      (μ.iid (m+1)).prob (fun x => CoveredAt x i) ≤ ((3*m).choose 3 : ℝ) * a := by
    let e := Equiv.swap (0 : Fin (m+1)) i
    have h₀ : e 0 = i := Equiv.swap_apply_left _ _
    have he := FiniteLaw.prob_map (fun x : Fin (m+1) → Triangle n => fun j => x (e j))
      (μ.iid (m+1)) (fun x => CoveredAt x 0)
    rw [iid_reindex] at he
    simp only [covered_reindex, h₀] at he
    rw [← he]
    exact covered_head_le μ ha₀ ha
  simpa [mul_assoc] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m+1))))
    (fun i _ => hi i)

end Hypertrees.Manuscript
