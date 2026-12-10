import Hypertrees.SparseForestPlacement

/-!
# Charging the determinant on the actual finite placement space

This identifies the graph prefixes in the forest summation with the graph
prefixes that pay for the support determinant's triangle error.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SparseForestCharge SparseDynamicTriangles SparseSequentialSum

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem initial_le_graph (S : SimpleGraph (Fin n)) {k : ℕ} (x : Fin k → Choice n G) :
    S ≤ graph S x := le_sup_left

theorem choice_edge_le_graph (S : SimpleGraph (Fin n)) {k : ℕ}
    (x : Fin k → Choice n G) (i : Fin k) :
    SimpleGraph.edge (x i).1 (x i).2.1 ≤ graph S x :=
  (le_iSup (fun j => SimpleGraph.edge (x j).1 (x j).2.1) i).trans le_sup_right

theorem graph_prefix_le (S : SimpleGraph (Fin n)) {k : ℕ}
    (x : Fin k → Choice n G) (j : Fin k) : graph S (initialSegment x j) ≤ graph S x := by
  apply sup_le (initial_le_graph S x)
  apply iSup_le
  intro i
  exact choice_edge_le_graph S x ⟨i.val,lt_trans i.is_lt j.is_lt⟩

theorem graph_succ (S : SimpleGraph (Fin n)) {k : ℕ} (x : Fin (k+1) → Choice n G) :
    graph S x = graph S (Fin.init x) ⊔
      SimpleGraph.edge (x (Fin.last k)).1 (x (Fin.last k)).2.1 := by
  apply le_antisymm
  · apply sup_le ((initial_le_graph S (Fin.init x)).trans le_sup_left)
    apply iSup_le
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_sup_right
    · exact (choice_edge_le_graph S (Fin.init x) j).trans le_sup_left
  · apply sup_le
    · apply sup_le (initial_le_graph S x)
      apply iSup_le
      intro i
      exact choice_edge_le_graph S x i.castSucc
    · exact choice_edge_le_graph S x (Fin.last k)

theorem graph_empty (S : SimpleGraph (Fin n)) (x : Fin 0 → Choice n G) : graph S x = S := by
  simp [graph]

/-- Inserting an ordered pair, including the harmless diagonal case, is paid
for by the charge from its first endpoint. -/
theorem potential_sup_edge_le (S F : SimpleGraph (Fin n)) (hSF : S ≤ F)
    (i j : Fin n) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    potential (S ⊔ SimpleGraph.edge i j) τ ≤ potential S τ + charge S i j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact potential_insert_le_oriented S F hSF ⟨(i,j),hij⟩ false τ hτ
  · subst j
    simp [charge]
  · have h := potential_insert_le_oriented S F hSF ⟨(j,i),hij⟩ true τ hτ
    simpa only [insertEdge, orientedCharge, source, target, Bool.true_eq_false,
      Bool.false_eq_true, ite_true, SimpleGraph.edge_comm] using h

/-- The sum uses precisely the prefixes occurring in `SparseSequentialSum.weight`. -/
theorem potential_graph_le (S F : SimpleGraph (Fin n)) {k : ℕ}
    (x : Fin k → Choice n G) (hSF : graph S x ≤ F) (τ : Triangle n → ℝ)
    (hτ : ∀ t, τ t ≤ triangleWeight F t.val.1 t.val.2.1 t.val.2.2) :
    potential (graph S x) τ ≤ potential S τ +
      ∑ j : Fin k, charge (graph S (initialSegment x j)) (x j).1 (x j).2.1 := by
  induction k with
  | zero => simp [graph_empty]
  | succ k ih =>
    have hprefix : graph S (Fin.init x) ≤ F :=
      (graph_prefix_le S x (Fin.last k)).trans hSF
    have hprev := ih (Fin.init x) hprefix
    have hstep := potential_sup_edge_le (graph S (Fin.init x)) F hprefix
      (x (Fin.last k)).1 (x (Fin.last k)).2.1 τ hτ
    rw [graph_succ, Fin.sum_univ_castSucc]
    change potential (graph S (Fin.init x) ⊔ SimpleGraph.edge
      (x (Fin.last k)).1 (x (Fin.last k)).2.1) τ ≤
        potential S τ + ((∑ j : Fin k,
          charge (graph S (initialSegment (Fin.init x) j)) (Fin.init x j).1 (Fin.init x j).2.1) +
          charge (graph S (Fin.init x)) (x (Fin.last k)).1 (x (Fin.last k)).2.1)
    linarith only [hprev,hstep]

theorem maxDegree_mono {S F : SimpleGraph (Fin n)} (hSF : S ≤ F) : S.maxDegree ≤ F.maxDegree := by
  apply S.maxDegree_le_of_forall_degree_le
  intro v
  exact (SimpleGraph.degree_le_of_le (v := v) hSF).trans (F.degree_le_maxDegree v)

/-- Every initialSegment of a degree-bounded final placement passes the local cutoff. -/
theorem graph_prefix_degree_le (S : SimpleGraph (Fin n)) {k : ℕ}
    (x : Fin k → Choice n G) {δ : ℝ}
    (hdegree : ((graph S x).maxDegree : ℝ) ≤ δ*n) (j : Fin k) :
    ((graph S (initialSegment x j)).maxDegree : ℝ) ≤ δ*n := by
  exact (Nat.cast_le.mpr (maxDegree_mono (graph_prefix_le S x j))).trans hdegree

end Hypertrees.SparsePlacementKernel

namespace Hypertrees.SupportGramComparison

open SupportGram SupportLaplacian SparseForestCharge SparseDynamicTriangles
  SparsePlacementKernel SparseSequentialSum

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The full-degree determinant error is paid by the very same finite
placement prefixes whose weighted sums were bounded above. -/
theorem fullDegree_reciprocal_sum_le_placement_charge (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] (S : SimpleGraph (Fin n))
    (hmarked : ∀ e : SupportEdge f, S.Adj e.val.val.1 e.val.val.2 → marked e)
    {k : ℕ} (x : Fin k → Choice n G) (hcover : graph S x = supportGraph f) :
    (∑ e : {e : SupportEdge f // ¬ marked e},
      (fullDegree f e.val : ℝ)*supportReciprocal f e.val) ≤
      ∑ j : Fin k, charge (graph S (initialSegment x j)) (x j).1 (x j).2.1 := by
  have h := potential_graph_le S (supportGraph f) x hcover.le
    (trianglePotentialWeight f marked) (trianglePotentialWeight_le f marked)
  have hz : potential S (trianglePotentialWeight f marked) = 0 :=
    Finset.sum_eq_zero (trianglePotentialWeight_eq_zero_on_marked f marked S hmarked)
  rw [hcover,hz,zero_add] at h
  exact (fullDegree_reciprocal_sum_le_potential f marked).trans h

/-- The actual support determinant, in the same finite placement notation
used by the forest partition bound. -/
theorem support_det_le_line_det_placement_exp (hodd : Odd (Fintype.card G))
    (f : Cochain n G) (marked : SupportEdge f → Prop) [DecidablePred marked]
    (S : SimpleGraph (Fin n))
    (hmarked : ∀ e : SupportEdge f, S.Adj e.val.val.1 e.val.val.2 → marked e)
    {k : ℕ} (x : Fin k → Choice n G) (hcover : graph S x = supportGraph f)
    {lam : ℝ} (hlam : 0 < lam) :
    (principalGram f marked).det ≤ (principalMatrix f marked lam).det *
      Real.exp ((6/lam)*∑ j : Fin k, charge (graph S (initialSegment x j)) (x j).1 (x j).2.1) := by
  have hcharge := fullDegree_reciprocal_sum_le_placement_charge f marked S hmarked x hcover
  simp only [supportReciprocal, div_eq_mul_inv, one_mul] at hcharge
  have hdet := support_det_le_line_det_exp hodd f marked hlam
  simp only [div_eq_mul_inv] at hdet
  apply hdet.trans
  apply mul_le_mul_of_nonneg_left _ (principalMatrix_det_pos f marked hlam).le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcharge (by positivity))

end Hypertrees.SupportGramComparison
