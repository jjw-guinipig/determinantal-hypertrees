import Hypertrees.SparseInverseDiagonal

/-!
# Incident support edges and the inverse-diagonal constant

The incident-edge count is identified with the sum of the two endpoint
support degrees minus two. This connects the principal weighted-Laplacian
estimate to the exact `2/(lam*(d_i+d_j))` bound in the manuscript.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SupportLaplacian

open SupportGram SparseInverseDiagonal

variable {n : ℕ} {G : Type*} [AddCommGroup G]

def atVertex (f : Cochain n G) (i : Fin n) : Finset (SupportEdge f) :=
  Finset.univ.filter fun e => e.val.val.1 = i ∨ e.val.val.2 = i

@[simp] theorem mem_atVertex (f : Cochain n G) (i : Fin n) (e : SupportEdge f) :
    e ∈ atVertex f i ↔ e.val.val.1 = i ∨ e.val.val.2 = i := by
  simp [atVertex]

def otherEndpoint (i : Fin n) (e : Edge n) : Fin n :=
  if e.val.1 = i then e.val.2 else e.val.1

theorem otherEndpoint_mem (f : Cochain n G) (i : Fin n) (e : SupportEdge f)
    (he : e ∈ atVertex f i) : otherEndpoint i e.val ∈ Cochain.rowSupport f i := by
  rw [mem_atVertex] at he
  rw [Cochain.mem_rowSupport]
  rcases he with he | he
  · have hne : e.val.val.2 ≠ i := by
      rw [← he]
      exact ne_of_gt e.val.property
    simp only [otherEndpoint, he, ite_true]
    exact ⟨hne, by simpa only [he] using e.property⟩
  · have hne : e.val.val.1 ≠ i := by
      rw [← he]
      exact ne_of_lt e.val.property
    simp only [otherEndpoint, hne, ite_false]
    refine ⟨hne, ?_⟩
    simpa only [← he, Cochain.apply_reverse f e.val.val.1 e.val.val.2,
      neg_ne_zero] using e.property

theorem otherEndpoint_inj_on (f : Cochain n G) (i : Fin n)
    (e d : SupportEdge f) (he : e ∈ atVertex f i) (hd : d ∈ atVertex f i)
    (h : otherEndpoint i e.val = otherEndpoint i d.val) : e = d := by
  rw [mem_atVertex] at he hd
  have heord := e.val.property
  have hdord := d.val.property
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  all_goals
    rcases he with he | he <;> rcases hd with hd | hd <;>
      simp only [otherEndpoint] at h <;> split_ifs at h <;> omega

theorem atVertex_card (f : Cochain n G) (i : Fin n) :
    (atVertex f i).card = Cochain.rowDegree f i := by
  unfold Cochain.rowDegree
  apply Finset.card_bij (fun e _ => otherEndpoint i e.val)
  · exact otherEndpoint_mem f i
  · intro e he d hd h
    exact otherEndpoint_inj_on f i e d he hd h
  · intro j hj
    obtain ⟨hji, hf⟩ := (Cochain.mem_rowSupport f i j).mp hj
    by_cases hij : i < j
    · let e : SupportEdge f := ⟨⟨(i,j), hij⟩, hf⟩
      refine ⟨e, ?_, ?_⟩
      · simp [e]
      · simp [otherEndpoint, e]
    · have hji' : j < i := lt_of_le_of_ne (le_of_not_gt hij) hji
      let e : SupportEdge f := ⟨⟨(j,i), hji'⟩, by
        simpa only [Cochain.apply_reverse f i j, neg_ne_zero] using hf⟩
      refine ⟨e, ?_, ?_⟩
      · simp [e]
      · simp [otherEndpoint, e, hji]

theorem atVertex_inter (f : Cochain n G) (e : SupportEdge f) :
    atVertex f e.val.val.1 ∩ atVertex f e.val.val.2 = {e} := by
  ext d
  simp only [Finset.mem_inter, mem_atVertex, Finset.mem_singleton]
  constructor
  · rintro ⟨h₁,h₂⟩
    have he := e.val.property
    have hd := d.val.property
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    all_goals rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- Other support edges incident with either endpoint. -/
def incidentNeighbors (f : Cochain n G) (e : SupportEdge f) : Finset (SupportEdge f) :=
  (atVertex f e.val.val.1 ∪ atVertex f e.val.val.2).erase e

@[simp] theorem self_not_mem_incidentNeighbors (f : Cochain n G) (e : SupportEdge f) :
    e ∉ incidentNeighbors f e := Finset.notMem_erase _ _

theorem mem_incidentNeighbors (f : Cochain n G) (e d : SupportEdge f) :
    d ∈ incidentNeighbors f e ↔ Incident e.val d.val := by
  simp only [incidentNeighbors, Finset.mem_erase, Finset.mem_union, mem_atVertex, Incident]
  have hne : d ≠ e ↔ e.val ≠ d.val := by
    constructor
    · intro h he
      exact h (Subtype.ext he.symm)
    · intro h he
      exact h (congrArg Subtype.val he.symm)
  rw [hne]
  simp only [eq_comm]
  tauto

/-- The exact incidence identity, without truncated subtraction. -/
theorem incidentNeighbors_card (f : Cochain n G) (e : SupportEdge f) :
    (incidentNeighbors f e).card + 2 =
      Cochain.rowDegree f e.val.val.1 + Cochain.rowDegree f e.val.val.2 := by
  have he : e ∈ atVertex f e.val.val.1 ∪ atVertex f e.val.val.2 := by simp
  have h₁ := Finset.card_erase_add_one he
  have h₂ := Finset.card_union_add_card_inter
    (atVertex f e.val.val.1) (atVertex f e.val.val.2)
  rw [atVertex_inter, Finset.card_singleton, atVertex_card, atVertex_card] at h₂
  change (incidentNeighbors f e).card + 1 = _ at h₁
  omega

/-- The inverse-diagonal estimate on the actual marked support line matrix. -/
theorem principalMatrix_inverse_diagonal (f : Cochain n G)
    [DecidableEq (SupportEdge f)] (marked : SupportEdge f → Prop) [DecidablePred marked]
    {lam : ℝ} (hlam : 0 < lam) (e : {e : SupportEdge f // ¬ marked e}) :
    (principalMatrix f marked lam)⁻¹ e e ≤
      2/(lam*((Cochain.rowDegree f e.val.val.val.1 : ℝ) +
        Cochain.rowDegree f e.val.val.val.2)) := by
  have h := principal_inverse_diagonal_le (weight f lam) (weight_symm f lam)
    (weight_nonneg f hlam.le) (fun e => ¬ marked e) hlam e
    (incidentNeighbors f e.val) (self_not_mem_incidentNeighbors f e.val)
    (fun d hd => weight_ge_of_incident f e.val d ((mem_incidentNeighbors f e.val d).mp hd))
  have hc : ((incidentNeighbors f e.val).card : ℝ)+2 =
      (Cochain.rowDegree f e.val.val.val.1 : ℝ) + Cochain.rowDegree f e.val.val.val.2 := by
    exact_mod_cast incidentNeighbors_card f e.val
  simpa only [principalMatrix, matrix, hc] using h

end Hypertrees.SupportLaplacian
