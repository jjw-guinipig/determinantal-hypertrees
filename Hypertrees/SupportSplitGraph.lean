import Hypertrees.SupportLineComparison
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The actual support graph with vertices split by outgoing labels

Every split vertex is a realized nonzero outgoing label. An original
support edge joins the two label-vertices at its endpoints. Small allowed
triangles connect support edges in the same split component.
-/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.SupportSplit

open SupportGram SupportLaplacian SupportGramComparison

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

abbrev Vertex (f : Cochain n G) :=
  {x : Fin n × G // x.2 ≠ 0 ∧ ∃ j, f x.1 j=x.2}

def graph (f : Cochain n G) : SimpleGraph (Vertex f) where
  Adj x y := f x.val.1 y.val.1=x.val.2 ∧ f y.val.1 x.val.1=y.val.2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => x.property.1 (h.1.symm.trans (Cochain.apply_self f x.val.1))⟩

def firstVertex (f : Cochain n G) (e : SupportEdge f) : Vertex f :=
  ⟨(e.val.val.1,f e.val.val.1 e.val.val.2),e.property,⟨e.val.val.2,rfl⟩⟩

def lastVertex (f : Cochain n G) (e : SupportEdge f) : Vertex f :=
  ⟨(e.val.val.2,f e.val.val.2 e.val.val.1),
    by simpa only [Cochain.apply_reverse f e.val.val.1 e.val.val.2,neg_ne_zero] using e.property,
    ⟨e.val.val.1,rfl⟩⟩

theorem edge_adj (f : Cochain n G) (e : SupportEdge f) :
    (graph f).Adj (firstVertex f e) (lastVertex f e) := ⟨rfl,rfl⟩

def edgeComponent (f : Cochain n G) (e : SupportEdge f) : (graph f).ConnectedComponent :=
  (graph f).connectedComponentMk (firstVertex f e)

theorem edgeComponent_last (f : Cochain n G) (e : SupportEdge f) :
    edgeComponent f e=(graph f).connectedComponentMk (lastVertex f e) :=
  SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (edge_adj f e)

theorem outgoing_endpoint (f : Cochain n G) (e : Edge n) (i : Fin n)
    (hi : outgoing f e i ≠ 0) : i=e.val.1 ∨ i=e.val.2 := by
  by_cases hfirst : i=e.val.1
  · exact Or.inl hfirst
  · by_cases hlast : i=e.val.2
    · exact Or.inr hlast
    · exact False.elim (hi (by simp [outgoing,hfirst,hlast]))

def endpointVertex (f : Cochain n G) (e : SupportEdge f) (i : Fin n)
    (hi : outgoing f e.val i ≠ 0) : Vertex f :=
  ⟨(i,outgoing f e.val i),hi,by
    rcases outgoing_endpoint f e.val i hi with rfl | rfl
    · exact ⟨e.val.val.2,by simp [outgoing]⟩
    · refine ⟨e.val.val.1,?_⟩
      simp [outgoing,ne_of_gt e.val.property,Cochain.apply_reverse f e.val.val.1 e.val.val.2]⟩

theorem edgeComponent_endpoint (f : Cochain n G) (e : SupportEdge f) (i : Fin n)
    (hi : outgoing f e.val i ≠ 0) :
    edgeComponent f e=(graph f).connectedComponentMk (endpointVertex f e i hi) := by
  rcases outgoing_endpoint f e.val i hi with rfl | rfl
  · unfold edgeComponent
    congr 1
    apply Subtype.ext
    simp [firstVertex,endpointVertex,outgoing]
  · rw [edgeComponent_last]
    congr 1
    apply Subtype.ext
    simp [lastVertex,endpointVertex,outgoing,ne_of_gt e.val.property,
      Cochain.apply_reverse f e.val.val.1 e.val.val.2]

/-- Equal outgoing labels identify the actual split components of the two edges. -/
theorem edgeComponent_eq_of_sameOutgoing (f : Cochain n G) (e d : SupportEdge f)
    (h : SameOutgoing f e.val d.val) : edgeComponent f e=edgeComponent f d := by
  obtain ⟨i,hi,hlabel⟩ := h
  have hd : outgoing f d.val i ≠ 0 := hlabel ▸ hi
  rw [edgeComponent_endpoint f e i hi,edgeComponent_endpoint f d i hd]
  congr 1
  apply Subtype.ext
  exact Prod.ext rfl hlabel

/-- Every split component contains an original support edge. -/
theorem edgeComponent_surjective (f : Cochain n G) : Function.Surjective (edgeComponent f) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    obtain ⟨j,hj⟩ := v.property.2
    have hf : f v.val.1 j ≠ 0 := by rw [hj]; exact v.property.1
    have hne : v.val.1 ≠ j := by
      intro he
      exact hf (he ▸ Cochain.apply_self f j)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let e : SupportEdge f := ⟨⟨(v.val.1,j),hlt⟩,hf⟩
      refine ⟨e,?_⟩
      unfold edgeComponent
      congr 1
      apply Subtype.ext
      exact Prod.ext rfl hj
    · let e : SupportEdge f := ⟨⟨(j,v.val.1),hgt⟩,
        by simpa only [Cochain.apply_reverse f v.val.1 j,neg_ne_zero] using hf⟩
      refine ⟨e,?_⟩
      rw [edgeComponent_last]
      congr 1
      apply Subtype.ext
      exact Prod.ext rfl hj

noncomputable instance componentFintype (f : Cochain n G) : Fintype (graph f).ConnectedComponent :=
  Fintype.ofFinite _

abbrev FullTriangle (f : Cochain n G) := {t : AllowedTriangle f // ¬ Small f t}

/-- Constants on split components annihilate every small allowed face. -/
theorem small_column_component_sum_zero (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (t : AllowedTriangle f) (ht : Small f t) (b : (graph f).ConnectedComponent → ℝ) :
    (∑ e : SupportEdge f, orientedBoundary f e t*b (edgeComponent f e))=0 := by
  by_cases hex : ∃ e : SupportEdge f, orientedBoundary f e t ≠ 0
  · obtain ⟨d,hd⟩ := hex
    have heq (e : SupportEdge f) : orientedBoundary f e t*b (edgeComponent f e) =
        orientedBoundary f e t*b (edgeComponent f d) := by
      by_cases he : orientedBoundary f e t=0
      · simp [he]
      by_cases hed : e=d
      · rw [hed]
      have hlabel := small_pair_sameOutgoing f t ht e d hed
        ((orientedBoundary_ne_zero_iff_contains f e t).mp he)
        ((orientedBoundary_ne_zero_iff_contains f d t).mp hd)
      rw [edgeComponent_eq_of_sameOutgoing f e d hlabel]
    simp_rw [heq]
    rw [← Finset.sum_mul,small_column_sum_zero hodd f t ht,zero_mul]
  · push Not at hex
    simp only [hex,zero_mul,Finset.sum_const_zero]

def fullRelationMap (f : Cochain n G) :
    ((graph f).ConnectedComponent → ℝ) →ₗ[ℝ] (FullTriangle f → ℝ) where
  toFun b t := ∑ e : SupportEdge f, orientedBoundary f e t.val*b (edgeComponent f e)
  map_add' b c := by
    ext t
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a b := by
    ext t
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_left_comm]

/-- Too few full faces cannot kill the independent split-component relations. -/
theorem gram_singular_of_component_count (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (hcount : Fintype.card (FullTriangle f) < Fintype.card (graph f).ConnectedComponent) :
    (gram f).det=0 := by
  have hdim : Module.finrank ℝ (FullTriangle f → ℝ) <
      Module.finrank ℝ ((graph f).ConnectedComponent → ℝ) := by
    simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one] using hcount
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := fullRelationMap f) hdim
  obtain ⟨b,hb,hbne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hbzero : fullRelationMap f b=0 := hb
  let x : SupportEdge f → ℝ := fun e => b (edgeComponent f e)
  have hx : x ≠ 0 := by
    intro hx
    apply hbne
    funext c
    obtain ⟨e,rfl⟩ := edgeComponent_surjective f c
    exact congrFun hx e
  have htranspose : (orientedBoundary f).transpose.mulVec x=0 := by
    funext t
    change (∑ e : SupportEdge f, orientedBoundary f e t*b (edgeComponent f e))=0
    by_cases ht : Small f t
    · exact small_column_component_sum_zero hodd f t ht b
    · exact congrFun hbzero (⟨t,ht⟩ : FullTriangle f)
  rw [← orientedGram_det f]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,hx,?_⟩
  rw [← Matrix.mulVec_mulVec,htranspose,Matrix.mulVec_zero]

end Hypertrees.SupportSplit
