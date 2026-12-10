import Hypertrees.SupportUnicyclic
import Hypertrees.SupportSplitVertices
import Hypertrees.SparseForestCharge

/-! The odd-order singularity obstruction for connected support. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.SupportSplit

open SupportGram SupportGramComparison SparseForestCharge SimpleGraph

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def originalEdgeMap (f : Cochain n G) (e : SupportEdge f) : (supportGraph f).edgeSet :=
  ⟨s(e.val.val.1,e.val.val.2),e.property⟩

theorem originalEdgeMap_bijective (f : Cochain n G) :
    Function.Bijective (originalEdgeMap f) := by
  constructor
  · intro e d h
    have heq := congrArg Subtype.val h
    simp only [originalEdgeMap,Sym2.eq_iff] at heq
    rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    · have he := e.val.property
      have hd := d.val.property
      omega
  · rintro ⟨s,hs⟩
    induction s using Sym2.inductionOn with
    | hf i j =>
      change f i j ≠ 0 at hs
      have hne : i ≠ j := by intro h; exact hs (h ▸ Cochain.apply_self f j)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨⟨⟨(i,j),hlt⟩,hs⟩,rfl⟩
      · refine ⟨⟨⟨(j,i),hgt⟩,?_⟩,?_⟩
        · simpa only [Cochain.apply_reverse f i j,neg_ne_zero] using hs
        · apply Subtype.ext
          exact Sym2.eq_swap

theorem original_edge_card (f : Cochain n G) :
    Nat.card (supportGraph f).edgeSet=Cochain.supportCard f := by
  rw [← Nat.card_congr (Equiv.ofBijective (originalEdgeMap f)
    (originalEdgeMap_bijective f)),Nat.card_eq_fintype_card,card_supportEdge]

def activeGraph (f : Cochain n G) : SimpleGraph (active f) :=
  (supportGraph f).induce (↑(active f) : Set (Fin n))

theorem active_edge_card (f : Cochain n G) :
    Nat.card (activeGraph f).edgeSet=Cochain.supportCard f := by
  have hsub : (supportGraph f).support ⊆ (↑(active f) : Set (Fin n)) := by
    intro i hi
    exact (mem_active f i).mpr ((supportGraph f).mem_support.mp hi)
  have h := (supportGraph f).card_edgeFinset_induce_of_support_subset hsub
  simp only [← SimpleGraph.card_edgeSet,← Nat.card_eq_fintype_card,
    original_edge_card] at h
  convert h using 1
  rfl

def triangleVertexSet (t : Triangle n) : Finset (Fin n) :=
  {t.val.1,t.val.2.1,t.val.2.2}

theorem triangleVertexSet_injective : Function.Injective (@triangleVertexSet n) := by
  intro t u h
  have h1 : t.val.1 ∈ triangleVertexSet u := by rw [← h]; simp [triangleVertexSet]
  have h2 : u.val.1 ∈ triangleVertexSet t := by rw [h]; simp [triangleVertexSet]
  have h3 : t.val.2.2 ∈ triangleVertexSet u := by rw [← h]; simp [triangleVertexSet]
  have h4 : u.val.2.2 ∈ triangleVertexSet t := by rw [h]; simp [triangleVertexSet]
  have ht := t.property
  have hu := u.property
  simp only [triangleVertexSet,Finset.mem_insert,Finset.mem_singleton] at h1 h2 h3 h4
  have ha : t.val.1=u.val.1 := by
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
  have hc : t.val.2.2=u.val.2.2 := by
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> omega
  have hm : t.val.2.1 ∈ triangleVertexSet u := by rw [← h]; simp [triangleVertexSet]
  simp only [triangleVertexSet,Finset.mem_insert,Finset.mem_singleton] at hm
  have hb : t.val.2.1=u.val.2.1 := by rcases hm with hm | hm | hm <;> omega
  exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))

def fullFirst (f : Cochain n G) (t : FullTriangle f) : active f :=
  ⟨t.val.val.val.1,(mem_active f _).mpr
    ⟨t.val.val.val.2.1,fun h => t.property (Or.inl h)⟩⟩

def fullMiddle (f : Cochain n G) (t : FullTriangle f) : active f :=
  ⟨t.val.val.val.2.1,(mem_active f _).mpr
    ⟨t.val.val.val.2.2,fun h => t.property (Or.inr (Or.inl h))⟩⟩

def fullLast (f : Cochain n G) (t : FullTriangle f) : active f :=
  ⟨t.val.val.val.2.2,(mem_active f _).mpr
    ⟨t.val.val.val.1,by
      simpa only [Cochain.apply_reverse f t.val.val.val.1 t.val.val.val.2.2,neg_ne_zero]
        using (fun h => t.property (Or.inr (Or.inr h)))⟩⟩

def fullClique (f : Cochain n G) (t : FullTriangle f) : Finset (active f) :=
  {fullFirst f t,fullMiddle f t,fullLast f t}

theorem fullClique_isNClique (f : Cochain n G) (t : FullTriangle f) :
    (activeGraph f).IsNClique 3 (fullClique f t) := by
  apply SimpleGraph.is3Clique_triple_iff.mpr
  exact ⟨fun h => t.property (Or.inl h),fun h => t.property (Or.inr (Or.inr h)),
    fun h => t.property (Or.inr (Or.inl h))⟩

theorem fullClique_injective (f : Cochain n G) : Function.Injective (fullClique f) := by
  intro t u h
  have hm := congrArg (Finset.image (Subtype.val : active f → Fin n)) h
  have ht : triangleVertexSet t.val.val=triangleVertexSet u.val.val := by
    simpa only [fullClique,Finset.image_insert,Finset.image_singleton,
      fullFirst,fullMiddle,fullLast,triangleVertexSet] using hm
  exact Subtype.ext (Subtype.ext (triangleVertexSet_injective ht))

theorem fullTriangle_card_le_one (f : Cochain n G) (hc : (activeGraph f).Connected)
    (hsize : Cochain.supportCard f ≤ (active f).card) :
    Fintype.card (FullTriangle f) ≤ 1 := by
  have he : Nat.card (activeGraph f).edgeSet ≤ Nat.card (active f) := by
    rw [active_edge_card,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact hsize
  have hi : Subsingleton (FullTriangle f) := ⟨fun t u =>
    fullClique_injective f (SupportUnicyclic.triangle_unique_of_edges_le_vertices
      hc he (fullClique_isNClique f t) (fullClique_isNClique f u))⟩
  letI := hi
  exact Fintype.card_le_one_iff_subsingleton.mpr hi

/-- A nonempty connected tree or unicyclic support cannot have positive Gram determinant. -/
theorem gram_singular_of_connected_sparse (hodd : Odd (Fintype.card G))
    (f : Cochain n G) (hc : (activeGraph f).Connected)
    (hsize : Cochain.supportCard f ≤ (active f).card)
    (hs : 0 < Cochain.supportCard f) : (gram f).det=0 := by
  apply gram_singular_of_component_count hodd f
  have ht := fullTriangle_card_le_one f hc hsize
  have he := card_vertices_le_support_add_components f
  by_cases hex : Nonempty (FullTriangle f)
  · obtain ⟨t⟩ := hex
    have hv := full_triangle_add_three_le_vertices f t
    omega
  · have ht0 : Fintype.card (FullTriangle f)=0 := by
      rw [Fintype.card_eq_zero_iff]
      exact not_nonempty_iff.mp hex
    rw [ht0]
    have hedge : Nonempty (SupportEdge f) := by
      apply Fintype.card_pos_iff.mp
      simpa only [card_supportEdge] using hs
    obtain ⟨e⟩ := hedge
    letI : Nonempty (graph f).ConnectedComponent := ⟨edgeComponent f e⟩
    exact Fintype.card_pos

end Hypertrees.SupportSplit
