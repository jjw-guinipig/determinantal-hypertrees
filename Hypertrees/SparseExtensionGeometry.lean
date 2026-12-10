import Hypertrees.SparsePlacementEncoding

/-!
# The graphs and marked roots of actual cochain extensions

The abstract initial graph in the placement sum is the support of the
fixed marked cochain. Enumerating the actual additional edges covers the
final support graph, for every orientation choice.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram SparseForestCharge SparseDynamicTriangles SparseMatrixTree

variable {n k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem extends_supportGraph_le (base f : Cochain n G) (hf : Extends base f) :
    supportGraph base ≤ supportGraph f := by
  intro i j hij
  change base i j ≠ 0 at hij
  change f i j ≠ 0
  rw [hf i j hij]
  exact hij

theorem marked_on_base_graph (base f : Cochain n G) (e : SupportEdge f)
    (he : (supportGraph base).Adj e.val.val.1 e.val.val.2) : marked base f e := he

theorem supportGraph_le_of_edges (f : Cochain n G) (S : SimpleGraph (Fin n))
    (h : ∀ e : SupportEdge f, S.Adj e.val.val.1 e.val.val.2) : supportGraph f ≤ S := by
  intro i j hij
  have hf : f i j ≠ 0 := hij
  have hne : i ≠ j := by
    rintro rfl
    exact hf (f.apply_self i)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h ⟨⟨(i,j),hlt⟩,hf⟩
  · exact (h ⟨⟨(j,i),hgt⟩,by simpa only [Cochain.apply_reverse f i j,neg_ne_zero] using hf⟩).symm

/-- Every actual oriented additional edge remains in the final support graph. -/
theorem graph_encoded_le (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k → SupportEdge f) (flips : Fin k → Bool) :
    graph (supportGraph base) (fun i => encode f (e i) (flips i)) ≤ supportGraph f := by
  apply sup_le (extends_supportGraph_le base f hf)
  apply iSup_le
  intro i
  rw [encode_graph_edge]
  apply (SimpleGraph.edge_le_iff _).mpr
  exact Or.inr (e i).property

/-- Marked edges together with an enumeration of all additional edges give
exactly the final support graph. -/
theorem graph_encoded_cover (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (flips : Fin k → Bool) :
    graph (supportGraph base) (fun i => encode f (e i).val (flips i)) = supportGraph f := by
  apply le_antisymm (graph_encoded_le base f hf (fun i => (e i).val) flips)
  apply supportGraph_le_of_edges
  intro d
  by_cases hm : marked base f d
  · exact initial_le_graph (supportGraph base) _ hm
  · let z : Unmarked base f := ⟨d,hm⟩
    let i := e.symm z
    have he : (e i).val = d := congrArg Subtype.val (e.apply_symm_apply z)
    have h := choice_edge_le_graph (supportGraph base)
      (fun i => encode f (e i).val (flips i)) i
    rw [encode_graph_edge,he] at h
    exact h (by simp [SimpleGraph.edge_adj,ne_of_lt d.val.property])

/-- A marked base edge is canonically the same edge in every extension. -/
def rootEdge (base f : Cochain n G) (hf : Extends base f) (d : SupportEdge base) : SupportEdge f :=
  ⟨d.val, by rw [hf _ _ d.property]; exact d.property⟩

@[simp] theorem rootEdge_val (base f : Cochain n G) (hf : Extends base f) (d : SupportEdge base) :
    (rootEdge base f hf d).val = d.val := rfl

/-- The double complement is the root type in the principal matrix-tree formula. -/
def rootEquiv (base f : Cochain n G) (hf : Extends base f) :
    SupportEdge base ≃ {e : SupportEdge f // ¬ ¬ marked base f e} where
  toFun d := ⟨rootEdge base f hf d,not_not.mpr d.property⟩
  invFun e := ⟨e.val.val,not_not.mp e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem encode_rootEdge (base f : Cochain n G) (hf : Extends base f)
    (d : SupportEdge base) (flip : Bool) :
    encode f (rootEdge base f hf d) flip = encode base d flip := by
  cases flip <;> simp only [encode_false,encode_true,rootEdge]
  · rw [hf _ _ d.property]
  · rw [hf _ _ d.property]

/-- The root labels in every extension are therefore the fixed input labels
of the actual forest partition. -/
def rootChoices (base : Cochain n G) {r : ℕ} (roots : Fin r ≃ SupportEdge base) :
    Fin r → Choice n G := fun i => encode base (roots i) false

end Hypertrees.SparsePlacementKernel
