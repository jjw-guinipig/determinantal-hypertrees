import Hypertrees.SparseTriangleCharge
import Hypertrees.SupportLineComparison
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Triangle charging along an actual edge insertion process

The triangles created by one edge are indexed injectively by its common
neighbors in the previous graph. This gives a weighted potential estimate
which telescopes along an arbitrary insertion sequence.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseDynamicTriangles

open CochainCoefficients SupportGramComparison SparseForestCharge

variable {n : ℕ}

/-- Increasing triples which form triangles in a support graph. -/
def triangles (S : SimpleGraph (Fin n)) : Finset (Triangle n) :=
  Finset.univ.filter fun t => S.Adj t.val.1 t.val.2.1 ∧
    S.Adj t.val.2.1 t.val.2.2 ∧ S.Adj t.val.1 t.val.2.2

@[simp] theorem mem_triangles (S : SimpleGraph (Fin n)) (t : Triangle n) :
    t ∈ triangles S ↔ S.Adj t.val.1 t.val.2.1 ∧
      S.Adj t.val.2.1 t.val.2.2 ∧ S.Adj t.val.1 t.val.2.2 := by
  simp [triangles]

theorem triangles_mono {S F : SimpleGraph (Fin n)} (hSF : S ≤ F) :
    triangles S ⊆ triangles F := by
  intro t ht
  rcases (mem_triangles S t).mp ht with ⟨h₁,h₂,h₃⟩
  exact (mem_triangles F t).mpr ⟨hSF h₁,hSF h₂,hSF h₃⟩

/-- Insert one actual unoriented edge into a support graph. -/
def insertEdge (S : SimpleGraph (Fin n)) (e : Edge n) : SimpleGraph (Fin n) :=
  S ⊔ SimpleGraph.edge e.val.1 e.val.2

theorem le_insertEdge (S : SimpleGraph (Fin n)) (e : Edge n) : S ≤ insertEdge S e := le_sup_left

theorem edge_adj_iff_eq (e d : Edge n) :
    (SimpleGraph.edge e.val.1 e.val.2).Adj d.val.1 d.val.2 ↔ d = e := by
  rw [SimpleGraph.edge_adj]
  constructor
  · rintro ⟨h,_⟩
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · have he := e.property
      have hd := d.property
      omega
  · rintro rfl
    exact ⟨Or.inl ⟨rfl,rfl⟩,ne_of_lt d.property⟩

theorem mem_triangles_insertEdge (S : SimpleGraph (Fin n)) (e : Edge n) (t : Triangle n) :
    t ∈ triangles (insertEdge S e) ↔
      (S.Adj t.val.1 t.val.2.1 ∨ firstEdge t = e) ∧
      (S.Adj t.val.2.1 t.val.2.2 ∨ lastEdge t = e) ∧
      (S.Adj t.val.1 t.val.2.2 ∨ outerEdge t = e) := by
  simp only [mem_triangles, insertEdge, SimpleGraph.sup_adj]
  rw [show (SimpleGraph.edge e.val.1 e.val.2).Adj t.val.1 t.val.2.1 ↔ firstEdge t = e from
      edge_adj_iff_eq e (firstEdge t),
    show (SimpleGraph.edge e.val.1 e.val.2).Adj t.val.2.1 t.val.2.2 ↔ lastEdge t = e from
      edge_adj_iff_eq e (lastEdge t),
    show (SimpleGraph.edge e.val.1 e.val.2).Adj t.val.1 t.val.2.2 ↔ outerEdge t = e from
      edge_adj_iff_eq e (outerEdge t)]

/-- The added edge belongs to every newly created triangle. -/
theorem contains_of_new_triangle (S : SimpleGraph (Fin n)) (e : Edge n) (t : Triangle n)
    (ht : t ∈ triangles (insertEdge S e)) (hold : t ∉ triangles S) : ContainsEdge t e := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_triangles_insertEdge S e t).mp ht
  by_contra hn
  simp only [ContainsEdge, not_or] at hn
  apply hold
  exact (mem_triangles S t).mpr ⟨h₁.resolve_right (Ne.symm hn.1),
    h₂.resolve_right (Ne.symm hn.2.1), h₃.resolve_right (Ne.symm hn.2.2)⟩

/-- The vertex of a triangle opposite a specified edge. -/
def opposite (e : Edge n) (t : Triangle n) : Fin n :=
  if e = firstEdge t then t.val.2.2 else if e = lastEdge t then t.val.1 else t.val.2.1

@[simp] theorem opposite_first (t : Triangle n) : opposite (firstEdge t) t = t.val.2.2 := by
  simp [opposite]

@[simp] theorem opposite_last (t : Triangle n) : opposite (lastEdge t) t = t.val.1 := by
  simp [opposite, Ne.symm (firstEdge_ne_lastEdge t)]

@[simp] theorem opposite_outer (t : Triangle n) : opposite (outerEdge t) t = t.val.2.1 := by
  simp [opposite, Ne.symm (firstEdge_ne_outerEdge t), Ne.symm (lastEdge_ne_outerEdge t)]

/-- All other edges of a newly created triangle were already present. -/
theorem opposite_mem_common (S : SimpleGraph (Fin n)) (e : Edge n) (t : Triangle n)
    (ht : t ∈ triangles (insertEdge S e)) (he : ContainsEdge t e) :
    opposite e t ∈ common S e.val.1 e.val.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_triangles_insertEdge S e t).mp ht
  rcases he with he | he | he
  · subst e
    rw [opposite_first, mem_common]
    exact ⟨h₃.resolve_right (Ne.symm (firstEdge_ne_outerEdge t)),
      h₂.resolve_right (Ne.symm (firstEdge_ne_lastEdge t))⟩
  · subst e
    rw [opposite_last, mem_common]
    exact ⟨(h₁.resolve_right (firstEdge_ne_lastEdge t)).symm,
      (h₃.resolve_right (Ne.symm (lastEdge_ne_outerEdge t))).symm⟩
  · subst e
    rw [opposite_outer, mem_common]
    exact ⟨h₁.resolve_right (firstEdge_ne_outerEdge t),
      (h₂.resolve_right (lastEdge_ne_outerEdge t)).symm⟩

/-- An edge and its opposite vertex determine the increasing triangle. -/
theorem opposite_injective (e : Edge n) {s t : Triangle n}
    (hs : ContainsEdge s e) (ht : ContainsEdge t e) (hw : opposite e s = opposite e t) : s = t := by
  have hsord := s.property
  have htord := t.property
  rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht
  all_goals
    have he := hs.symm.trans ht
    have he₁ := congrArg (fun d : Edge n => d.val.1) he
    have he₂ := congrArg (fun d : Edge n => d.val.2) he
    dsimp only [firstEdge, lastEdge, outerEdge] at he₁ he₂
  · have hs' : opposite e s = s.val.2.2 := by rw [hs, opposite_first]
    have ht' : opposite e t = t.val.2.2 := by rw [ht, opposite_first]
    rw [hs',ht'] at hw
    exact Subtype.ext (Prod.ext he₁ (Prod.ext he₂ hw))
  · have hs' : opposite e s = s.val.2.2 := by rw [hs, opposite_first]
    have ht' : opposite e t = t.val.1 := by rw [ht, opposite_last]
    rw [hs',ht'] at hw
    exfalso
    omega
  · have hs' : opposite e s = s.val.2.2 := by rw [hs, opposite_first]
    have ht' : opposite e t = t.val.2.1 := by rw [ht, opposite_outer]
    rw [hs',ht'] at hw
    exfalso
    omega
  · have hs' : opposite e s = s.val.1 := by rw [hs, opposite_last]
    have ht' : opposite e t = t.val.2.2 := by rw [ht, opposite_first]
    rw [hs',ht'] at hw
    exfalso
    omega
  · have hs' : opposite e s = s.val.1 := by rw [hs, opposite_last]
    have ht' : opposite e t = t.val.1 := by rw [ht, opposite_last]
    rw [hs',ht'] at hw
    exact Subtype.ext (Prod.ext hw (Prod.ext he₁ he₂))
  · have hs' : opposite e s = s.val.1 := by rw [hs, opposite_last]
    have ht' : opposite e t = t.val.2.1 := by rw [ht, opposite_outer]
    rw [hs',ht'] at hw
    exfalso
    omega
  · have hs' : opposite e s = s.val.2.1 := by rw [hs, opposite_outer]
    have ht' : opposite e t = t.val.2.2 := by rw [ht, opposite_first]
    rw [hs',ht'] at hw
    exfalso
    omega
  · have hs' : opposite e s = s.val.2.1 := by rw [hs, opposite_outer]
    have ht' : opposite e t = t.val.1 := by rw [ht, opposite_last]
    rw [hs',ht'] at hw
    exfalso
    omega
  · have hs' : opposite e s = s.val.2.1 := by rw [hs, opposite_outer]
    have ht' : opposite e t = t.val.2.1 := by rw [ht, opposite_outer]
    rw [hs',ht'] at hw
    exact Subtype.ext (Prod.ext he₁ (Prod.ext hw he₂))

/-- The final-degree triangle weight is independent of which edge was inserted last. -/
theorem triangleWeight_opposite (F : SimpleGraph (Fin n)) (e : Edge n) (t : Triangle n)
    (he : ContainsEdge t e) :
    triangleWeight F t.val.1 t.val.2.1 t.val.2.2 =
      triangleWeight F e.val.1 e.val.2 (opposite e t) := by
  rcases he with he | he | he <;> subst e
  · rw [opposite_first]
    rfl
  · rw [opposite_last]
    simp only [triangleWeight, lastEdge]
    rw [add_comm (F.degree t.val.2.1 : ℝ) (F.degree t.val.1 : ℝ),
      add_comm (F.degree t.val.2.2 : ℝ) (F.degree t.val.1 : ℝ)]
    ring
  · rw [opposite_outer]
    simp only [triangleWeight, outerEdge]
    rw [add_comm (F.degree t.val.2.2 : ℝ) (F.degree t.val.2.1 : ℝ)]
    ring

/-- The weighted contribution of the triangles present in a current graph. -/
def potential (S : SimpleGraph (Fin n)) (τ : Triangle n → ℝ) : ℝ :=
  ∑ t ∈ triangles S, τ t

/-- Every newly completed triangle is charged once to its opposite vertex. -/
theorem new_triangles_weight_le (S F : SimpleGraph (Fin n)) (hSF : S ≤ F)
    (e : Edge n) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    (∑ t ∈ triangles (insertEdge S e) \ triangles S, τ t) ≤
      charge S e.val.1 e.val.2 := by
  let T := triangles (insertEdge S e) \ triangles S
  have hcontains (t) (ht : t ∈ T) : ContainsEdge t e :=
    contains_of_new_triangle S e t (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2
  have hinj : Set.InjOn (opposite e) (↑T : Set (Triangle n)) := by
    intro s hs t ht hst
    exact opposite_injective e (hcontains s hs) (hcontains t ht) hst
  have himage : T.image (opposite e) ⊆ common S e.val.1 e.val.2 := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    exact opposite_mem_common S e t (Finset.mem_sdiff.mp ht).1 (hcontains t ht)
  have hsum : (∑ t ∈ T, τ t) ≤
      ∑ w ∈ common S e.val.1 e.val.2, triangleWeight F e.val.1 e.val.2 w := by
    apply Finset.sum_le_sum_of_injOn (opposite e) hinj himage
    · intro t ht
      exact (hτ t).trans_eq (triangleWeight_opposite F e t (hcontains t ht))
    · intro w _ _
      exact triangleWeight_nonneg F _ _ w
  have hcharge := insertionCharge_le S F hSF e.val.1 e.val.2
  rw [insertionCharge, ite_eq_right (ne_of_lt e.property)] at hcharge
  exact hsum.trans hcharge

/-- A genuine edge insertion increases the weighted triangle potential by at
most the current-neighbor charge. -/
theorem potential_insert_le (S F : SimpleGraph (Fin n)) (hSF : S ≤ F)
    (e : Edge n) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    potential (insertEdge S e) τ ≤ potential S τ + charge S e.val.1 e.val.2 := by
  have hsum := Finset.sum_sdiff (f := τ) (triangles_mono (le_insertEdge S e))
  have h := new_triangles_weight_le S F hSF e τ hτ
  unfold potential
  linarith only [hsum,h]

/-- The actual graph after successively adjoining the specified support edges. -/
def process (S : SimpleGraph (Fin n)) (edges : ℕ → Edge n) : ℕ → SimpleGraph (Fin n)
  | 0 => S
  | k+1 => insertEdge (process S edges k) (edges k)

@[simp] theorem process_zero (S : SimpleGraph (Fin n)) (edges : ℕ → Edge n) :
    process S edges 0 = S := rfl

@[simp] theorem process_succ (S : SimpleGraph (Fin n)) (edges : ℕ → Edge n) (k : ℕ) :
    process S edges (k+1) = insertEdge (process S edges k) (edges k) := rfl

/-- Global charging follows by telescoping actual single-edge insertions. -/
theorem potential_process_le (S F : SimpleGraph (Fin n)) (edges : ℕ → Edge n)
    (k : ℕ) (hSF : ∀ j < k, process S edges j ≤ F) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    potential (process S edges k) τ ≤ potential S τ +
      ∑ j ∈ Finset.range k,
        charge (process S edges j) (edges j).val.1 (edges j).val.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj => hSF j (by omega))
    have hstep := potential_insert_le (process S edges k) F (hSF k (by omega)) (edges k) τ hτ
    rw [process_succ, Finset.sum_range_succ]
    linarith only [hprev,hstep]

/-- If the initial graph contributes no weighted triangle, all final weight
is paid for by the insertion charges. -/
theorem potential_process_le_of_initial_zero (S F : SimpleGraph (Fin n))
    (edges : ℕ → Edge n) (k : ℕ) (hSF : ∀ j < k, process S edges j ≤ F)
    (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2)
    (hzero : ∀ t ∈ triangles S, τ t = 0) :
    potential (process S edges k) τ ≤
      ∑ j ∈ Finset.range k,
        charge (process S edges j) (edges j).val.1 (edges j).val.2 := by
  have hz : potential S τ = 0 := Finset.sum_eq_zero hzero
  simpa only [hz, zero_add] using potential_process_le S F edges k hSF τ hτ

/-- Every edge of a present triangle is present in the current graph. -/
theorem adj_of_contains (S : SimpleGraph (Fin n)) (t : Triangle n)
    (ht : t ∈ triangles S) (e : Edge n) (he : ContainsEdge t e) :
    S.Adj e.val.1 e.val.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_triangles S t).mp ht
  rcases he with he | he | he <;> subst e
  · exact h₁
  · exact h₂
  · exact h₃

/-- The graph process is increasing, so final containment controls every prefix. -/
theorem process_monotone (S : SimpleGraph (Fin n)) (edges : ℕ → Edge n) :
    Monotone (process S edges) := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_insertEdge (process S edges k) (edges k)

end Hypertrees.SparseDynamicTriangles
