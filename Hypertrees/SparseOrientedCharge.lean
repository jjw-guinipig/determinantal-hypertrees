import Hypertrees.SupportDynamicCharge

/-!
# Charging with a chosen endpoint at every insertion

The final triangle weight is symmetric in the inserted edge's endpoints.
Consequently every insertion can be charged from either endpoint. This is
the form used when a forest child is placed from its parent's common vertex.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseForestCharge

variable {V : Type*} [Fintype V]

theorem triangleWeight_swap (F : SimpleGraph V) (i j w : V) :
    triangleWeight F i j w = triangleWeight F j i w := by
  unfold triangleWeight
  rw [add_comm (F.degree j : ℝ) (F.degree i : ℝ)]
  ring

theorem insertionCharge_swap (S F : SimpleGraph V) (i j : V) :
    insertionCharge S F i j = insertionCharge S F j i := by
  by_cases hij : i = j
  · subst j
    rfl
  simp only [insertionCharge, hij, Ne.symm hij, ite_false]
  have hc : common S i j = common S j i := Finset.inter_comm _ _
  rw [hc]
  apply Finset.sum_congr rfl
  intro w _
  exact triangleWeight_swap F i j w

end Hypertrees.SparseForestCharge

namespace Hypertrees.SparseDynamicTriangles

open CochainCoefficients SupportGramComparison SparseForestCharge

variable {n : ℕ}

/-- The chosen initial endpoint of an otherwise unoriented edge. -/
def source (e : Edge n) (flip : Bool) : Fin n :=
  if flip then e.val.2 else e.val.1

/-- The endpoint summed over after the initial endpoint is fixed. -/
def target (e : Edge n) (flip : Bool) : Fin n :=
  if flip then e.val.1 else e.val.2

theorem source_ne_target (e : Edge n) (flip : Bool) : source e flip ≠ target e flip := by
  cases flip <;> simp [source, target, ne_of_lt e.property, ne_of_gt e.property]

/-- The charge made from the selected endpoint; the graph insertion is unchanged. -/
def orientedCharge (S : SimpleGraph (Fin n)) (e : Edge n) (flip : Bool) : ℝ :=
  charge S (source e flip) (target e flip)

theorem orientedCharge_nonneg (S : SimpleGraph (Fin n)) (e : Edge n) (flip : Bool) :
    0 ≤ orientedCharge S e flip := charge_nonneg _ _ _

/-- The actual new-triangle sum is bounded by its symmetric final-degree charge. -/
theorem new_triangles_weight_le_insertionCharge (S F : SimpleGraph (Fin n))
    (e : Edge n) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    (∑ t ∈ triangles (insertEdge S e) \ triangles S, τ t) ≤
      insertionCharge S F e.val.1 e.val.2 := by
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
  rw [insertionCharge, ite_eq_right (ne_of_lt e.property)]
  apply Finset.sum_le_sum_of_injOn (opposite e) hinj himage
  · intro t ht
    exact (hτ t).trans_eq (triangleWeight_opposite F e t (hcontains t ht))
  · intro w _ _
    exact triangleWeight_nonneg F _ _ w

/-- Either endpoint can be the source of the last-edge triangle charge. -/
theorem new_triangles_weight_le_oriented (S F : SimpleGraph (Fin n)) (hSF : S ≤ F)
    (e : Edge n) (flip : Bool) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    (∑ t ∈ triangles (insertEdge S e) \ triangles S, τ t) ≤ orientedCharge S e flip := by
  have h := new_triangles_weight_le_insertionCharge S F e τ hτ
  cases flip with
  | false => exact h.trans (insertionCharge_le S F hSF _ _)
  | true =>
    rw [insertionCharge_swap S F e.val.1 e.val.2] at h
    exact h.trans (insertionCharge_le S F hSF _ _)

theorem potential_insert_le_oriented (S F : SimpleGraph (Fin n)) (hSF : S ≤ F)
    (e : Edge n) (flip : Bool) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    potential (insertEdge S e) τ ≤ potential S τ + orientedCharge S e flip := by
  have hsum := Finset.sum_sdiff (f := τ) (triangles_mono (le_insertEdge S e))
  have h := new_triangles_weight_le_oriented S F hSF e flip τ hτ
  unfold potential
  linarith only [hsum,h]

/-- Endpoint choices may depend on the entire placement and vary at every step. -/
theorem potential_process_le_oriented (S F : SimpleGraph (Fin n))
    (edges : ℕ → Edge n) (flips : ℕ → Bool) (k : ℕ)
    (hSF : ∀ j < k, process S edges j ≤ F) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    potential (process S edges k) τ ≤ potential S τ +
      ∑ j ∈ Finset.range k, orientedCharge (process S edges j) (edges j) (flips j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj => hSF j (by omega))
    have hstep := potential_insert_le_oriented (process S edges k) F (hSF k (by omega))
      (edges k) (flips k) τ hτ
    rw [process_succ, Finset.sum_range_succ]
    linarith only [hprev,hstep]

theorem potential_process_le_oriented_of_initial_zero (S F : SimpleGraph (Fin n))
    (edges : ℕ → Edge n) (flips : ℕ → Bool) (k : ℕ)
    (hSF : ∀ j < k, process S edges j ≤ F) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2)
    (hzero : ∀ t ∈ triangles S, τ t = 0) :
    potential (process S edges k) τ ≤
      ∑ j ∈ Finset.range k, orientedCharge (process S edges j) (edges j) (flips j) := by
  have hz : potential S τ = 0 := Finset.sum_eq_zero hzero
  simpa only [hz, zero_add] using
    potential_process_le_oriented S F edges flips k hSF τ hτ

end Hypertrees.SparseDynamicTriangles

namespace Hypertrees.SupportGramComparison

open SupportGram CochainCoefficients SupportLaplacian SparseForestCharge SparseDynamicTriangles

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The actual determinant error can be charged from the parent endpoint of
each forest edge, independently of the increasing orientation of `Edge n`. -/
theorem fullDegree_reciprocal_sum_le_oriented_process_charge (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] (S : SimpleGraph (Fin n))
    (hmarked : ∀ e : SupportEdge f, S.Adj e.val.val.1 e.val.val.2 → marked e)
    (edges : ℕ → Edge n) (flips : ℕ → Bool) (k : ℕ)
    (hcover : process S edges k = supportGraph f) :
    (∑ e : {e : SupportEdge f // ¬ marked e},
      (fullDegree f e.val : ℝ)*supportReciprocal f e.val) ≤
      ∑ j ∈ Finset.range k, orientedCharge (process S edges j) (edges j) (flips j) := by
  have hprefix : ∀ j < k, process S edges j ≤ supportGraph f := by
    intro j hj
    rw [← hcover]
    exact process_monotone S edges (by omega)
  have h := potential_process_le_oriented_of_initial_zero S (supportGraph f) edges flips k
    hprefix (trianglePotentialWeight f marked) (trianglePotentialWeight_le f marked)
    (trianglePotentialWeight_eq_zero_on_marked f marked S hmarked)
  rw [hcover] at h
  exact (fullDegree_reciprocal_sum_le_potential f marked).trans h

/-- Actual support determinant with the freely oriented sequential exponent
required by parent-first placement. -/
theorem support_det_le_line_det_oriented_process_exp (hodd : Odd (Fintype.card G))
    (f : Cochain n G) (marked : SupportEdge f → Prop) [DecidablePred marked]
    (S : SimpleGraph (Fin n))
    (hmarked : ∀ e : SupportEdge f, S.Adj e.val.val.1 e.val.val.2 → marked e)
    (edges : ℕ → Edge n) (flips : ℕ → Bool) (k : ℕ)
    (hcover : process S edges k = supportGraph f) {lam : ℝ} (hlam : 0 < lam) :
    (principalGram f marked).det ≤ (principalMatrix f marked lam).det *
      Real.exp ((6/lam)*∑ j ∈ Finset.range k,
        orientedCharge (process S edges j) (edges j) (flips j)) := by
  have hcharge := fullDegree_reciprocal_sum_le_oriented_process_charge
    f marked S hmarked edges flips k hcover
  simp only [supportReciprocal, div_eq_mul_inv, one_mul] at hcharge
  have hdet := support_det_le_line_det_exp hodd f marked hlam
  simp only [div_eq_mul_inv] at hdet
  apply hdet.trans
  apply mul_le_mul_of_nonneg_left _ (principalMatrix_det_pos f marked hlam).le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hcharge (by positivity)

end Hypertrees.SupportGramComparison
