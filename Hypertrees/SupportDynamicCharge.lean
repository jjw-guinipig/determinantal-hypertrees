import Hypertrees.SparseDynamicTriangles
import Hypertrees.SupportForestDeterminant

/-!
# Charging the actual cochain determinant along support insertions

The full-face degree sum in the support determinant is written as a sum of
nonnegative triangle weights. Only unmarked edges contribute, so the initial
marked graph has zero potential. The actual edge-insertion theorem then
bounds the entire determinant exponent by the sequential current charges.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SupportGramComparison

open SupportGram CochainCoefficients SupportLaplacian SparseForestCharge SparseDynamicTriangles

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

abbrev FullTriangle (f : Cochain n G) := {t : AllowedTriangle f // ¬ Small f t}

/-- Reciprocal of the sum of the actual final support degrees at an edge. -/
def supportReciprocal (f : Cochain n G) (e : SupportEdge f) : ℝ :=
  1/((Cochain.rowDegree f e.val.val.1 : ℝ) + Cochain.rowDegree f e.val.val.2)

omit [Fintype G] in
theorem supportReciprocal_nonneg (f : Cochain n G) (e : SupportEdge f) :
    0 ≤ supportReciprocal f e := by
  unfold supportReciprocal
  positivity

/-- Weight of a triangle from its unmarked support edges. -/
def trianglePotentialWeight (f : Cochain n G) (marked : SupportEdge f → Prop)
    [DecidablePred marked] (t : Triangle n) : ℝ :=
  ∑ e : {e : SupportEdge f // ¬ marked e},
    if ContainsEdge t e.val.val then supportReciprocal f e.val else 0

omit [Fintype G] in
theorem trianglePotentialWeight_nonneg (f : Cochain n G) (marked : SupportEdge f → Prop)
    [DecidablePred marked] (t : Triangle n) : 0 ≤ trianglePotentialWeight f marked t := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact supportReciprocal_nonneg f e.val
  · exact le_rfl

/-- Full-face degree is the actual finite triangle-incidence count. -/
theorem fullDegree_eq_sum (f : Cochain n G) (e : SupportEdge f) :
    (fullDegree f e : ℝ) = ∑ t : FullTriangle f,
      if ContainsEdge t.val.val e.val then (1 : ℝ) else 0 := by
  simp only [fullDegree, SparseGramComparison.degree, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter,
    orientedBoundary_ne_zero_iff_contains]
  simp only [apply_ite, Nat.cast_one, Nat.cast_zero]

/-- Double counting exchanges the edge-incidence degree sum with full-face weights. -/
theorem fullDegree_reciprocal_sum (f : Cochain n G) (marked : SupportEdge f → Prop)
    [DecidablePred marked] :
    (∑ e : {e : SupportEdge f // ¬ marked e},
      (fullDegree f e.val : ℝ)*supportReciprocal f e.val) =
      ∑ t : FullTriangle f, trianglePotentialWeight f marked t.val.val := by
  simp_rw [fullDegree_eq_sum, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  rfl

omit [Fintype G] in
theorem fullTriangle_mem_support_triangles (f : Cochain n G) (t : FullTriangle f) :
    t.val.val ∈ triangles (supportGraph f) := by
  have ht := t.property
  simp only [Small, not_or] at ht
  exact (mem_triangles _ _).mpr ⟨ht.1,ht.2.1,ht.2.2⟩

/-- Dropping the allowed-face restriction increases the nonnegative triangle sum. -/
theorem fullDegree_reciprocal_sum_le_potential (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] :
    (∑ e : {e : SupportEdge f // ¬ marked e},
      (fullDegree f e.val : ℝ)*supportReciprocal f e.val) ≤
      potential (supportGraph f) (trianglePotentialWeight f marked) := by
  rw [fullDegree_reciprocal_sum]
  apply Finset.sum_le_sum_of_injOn (fun t : FullTriangle f => t.val.val)
  · intro s _ t _ h
    exact Subtype.ext (Subtype.ext h)
  · intro t ht
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    exact fullTriangle_mem_support_triangles f s
  · intro t _
    exact le_rfl
  · intro t _ _
    exact trianglePotentialWeight_nonneg f marked t

/-- The three-edge triangle weight dominates the actual unmarked-edge weight. -/
theorem trianglePotentialWeight_le (f : Cochain n G) (marked : SupportEdge f → Prop)
    [DecidablePred marked] (t : Triangle n) :
    trianglePotentialWeight f marked t ≤
      triangleWeight (supportGraph f) t.val.1 t.val.2.1 t.val.2.2 := by
  let U : Finset {e : SupportEdge f // ¬ marked e} :=
    Finset.univ.filter fun e => ContainsEdge t e.val.val
  have heq : trianglePotentialWeight f marked t = ∑ e ∈ U, supportReciprocal f e.val := by
    simp only [U, Finset.sum_filter, trianglePotentialWeight]
  have hinj : Set.InjOn (fun e : {e : SupportEdge f // ¬ marked e} => e.val.val)
      (↑U : Set {e : SupportEdge f // ¬ marked e}) := by
    intro e _ d _ h
    exact Subtype.ext (Subtype.ext h)
  have hsub : U.image (fun e => e.val.val) ⊆ triangleEdges t := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    have hc := (Finset.mem_filter.mp hd).2
    simpa only [ContainsEdge, triangleEdges, Finset.mem_insert, Finset.mem_singleton] using hc
  rw [heq]
  calc
    _ ≤ ∑ e ∈ triangleEdges t,
        (1 : ℝ)/(((supportGraph f).degree e.val.1 : ℝ)+(supportGraph f).degree e.val.2) := by
      apply Finset.sum_le_sum_of_injOn
        (f := fun e : {e : SupportEdge f // ¬ marked e} => supportReciprocal f e.val)
        (g := fun e : Edge n => (1 : ℝ)/(((supportGraph f).degree e.val.1 : ℝ)+
          (supportGraph f).degree e.val.2)) (s := U) (t := triangleEdges t)
        (fun e : {e : SupportEdge f // ¬ marked e} => e.val.val) hinj hsub
      · intro e _
        simp only [supportReciprocal, supportGraph_degree]
        exact le_rfl
      · intro e _ _
        positivity
    _ = _ := by
      have hf : firstEdge t ∉ ({lastEdge t, outerEdge t} : Finset (Edge n)) := by
        simp [firstEdge_ne_lastEdge, firstEdge_ne_outerEdge]
      rw [triangleEdges, Finset.sum_insert hf, Finset.sum_pair (lastEdge_ne_outerEdge t)]
      simp only [firstEdge, lastEdge, outerEdge, triangleWeight, supportGraph_degree]
      ring

omit [Fintype G] in
/-- A graph consisting only of marked support edges has zero initial potential. -/
theorem trianglePotentialWeight_eq_zero_on_marked (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] (S : SimpleGraph (Fin n))
    (hmarked : ∀ e : SupportEdge f, S.Adj e.val.val.1 e.val.val.2 → marked e)
    (t : Triangle n) (ht : t ∈ triangles S) : trianglePotentialWeight f marked t = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  have hn : ¬ ContainsEdge t e.val.val := fun he =>
    e.property (hmarked e.val (adj_of_contains S t ht e.val.val he))
  simp [hn]

/-- The actual full-degree error is bounded by the charges of any support
insertion sequence starting with marked edges. -/
theorem fullDegree_reciprocal_sum_le_process_charge (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] (S : SimpleGraph (Fin n))
    (hmarked : ∀ e : SupportEdge f, S.Adj e.val.val.1 e.val.val.2 → marked e)
    (edges : ℕ → Edge n) (k : ℕ) (hcover : process S edges k = supportGraph f) :
    (∑ e : {e : SupportEdge f // ¬ marked e},
      (fullDegree f e.val : ℝ)*supportReciprocal f e.val) ≤
      ∑ j ∈ Finset.range k,
        charge (process S edges j) (edges j).val.1 (edges j).val.2 := by
  have hprefix : ∀ j < k, process S edges j ≤ supportGraph f := by
    intro j hj
    rw [← hcover]
    exact process_monotone S edges (by omega)
  have h := potential_process_le_of_initial_zero S (supportGraph f) edges k hprefix
    (trianglePotentialWeight f marked) (trianglePotentialWeight_le f marked)
    (trianglePotentialWeight_eq_zero_on_marked f marked S hmarked)
  rw [hcover] at h
  exact (fullDegree_reciprocal_sum_le_potential f marked).trans h

/-- The support determinant bound now has exactly the sequential charges
needed for parent-first weighted forest placement. -/
theorem support_det_le_line_det_process_exp (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] (S : SimpleGraph (Fin n))
    (hmarked : ∀ e : SupportEdge f, S.Adj e.val.val.1 e.val.val.2 → marked e)
    (edges : ℕ → Edge n) (k : ℕ) (hcover : process S edges k = supportGraph f)
    {lam : ℝ} (hlam : 0 < lam) :
    (principalGram f marked).det ≤ (principalMatrix f marked lam).det *
      Real.exp ((6/lam)*∑ j ∈ Finset.range k,
        charge (process S edges j) (edges j).val.1 (edges j).val.2) := by
  have hcharge := fullDegree_reciprocal_sum_le_process_charge f marked S hmarked edges k hcover
  simp only [supportReciprocal, div_eq_mul_inv, one_mul] at hcharge
  have hdet := support_det_le_line_det_exp hodd f marked hlam
  simp only [div_eq_mul_inv] at hdet
  apply hdet.trans
  apply mul_le_mul_of_nonneg_left _ (principalMatrix_det_pos f marked hlam).le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hcharge (by positivity)

end Hypertrees.SupportGramComparison
