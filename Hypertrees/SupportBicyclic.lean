import Hypertrees.SupportVertexBound

/-! The two-vertex saving for nonzero support Gram determinants. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section

namespace Hypertrees.SupportUnicyclic
open SimpleGraph
variable {V : Type*} [Fintype V] {S : SimpleGraph V}

/-- Remove an edge of t while preserving both other triangles and connectivity. -/
theorem edges_of_three_cliques (hc : S.Connected) {t u v : Finset V}
    (ht : S.IsNClique 3 t) (hu : S.IsNClique 3 u) (hv : S.IsNClique 3 v)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) :
    Nat.card V + 2 ≤ Nat.card S.edgeSet := by
  have outside (w : Finset V) (hw : S.IsNClique 3 w) (hne : t ≠ w) :
      ∃ a ∈ t, a ∉ w := by
    apply Finset.not_subset.mp
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by rw [ht.card_eq, hw.card_eq]))
  obtain ⟨a, hat, hau⟩ := outside u hu htu
  obtain ⟨b, hbt, hbv⟩ := outside v hv htv
  have remove (x y z : V) (hxy : S.Adj x y) (hxz : S.Adj x z) (hyz : S.Adj y z)
      (hx : x ∉ u) (hy : x ∉ v ∨ y ∉ v) : Nat.card V + 2 ≤ Nat.card S.edgeSet := by
    let D := S.deleteEdges {s(x,y)}
    have hD : D.Connected := hc.preconnected.connected_deleteEdges_of_not_isBridge
      (not_bridge_of_triangle hxy hxz hyz)
    have hu' : D.IsNClique 3 u := clique_delete_of_vertex_not_mem hu hx
    have hv' : D.IsNClique 3 v := by
      rcases hy with h | h
      · exact clique_delete_of_vertex_not_mem hv h
      · have he : s(y,x) = s(x,y) := Sym2.eq_swap
        simpa only [D, he] using (clique_delete_of_vertex_not_mem (b := x) hv h)
    have hcount := card_vertices_add_one_le_edges_of_two_triangles hD hu' hv' huv
    have hdel : Nat.card D.edgeSet + 1 = Nat.card S.edgeSet := delete_card_add_one hxy
    omega
  by_cases hab : a = b
  · subst b
    obtain ⟨y,z,hay,haz,hyz⟩ := triangle_at_vertex ht hat
    exact remove a y z hay haz hyz hau (Or.inl hbv)
  · have hex : ∃ z ∈ t, z ∉ ({a,b} : Finset V) := by
      apply Finset.not_subset.mp
      intro h
      have hle := Finset.card_le_card h
      have h2 : ({a,b} : Finset V).card = 2 := by simp [hab]
      rw [ht.card_eq, h2] at hle
      omega
    obtain ⟨z,hzt,hz⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact remove a b z (ht.isClique hat hbt hab) (ht.isClique hat hzt (Ne.symm hz.1))
      (ht.isClique hbt hzt (Ne.symm hz.2)) hau (Or.inr hbv)

end Hypertrees.SupportUnicyclic

namespace Hypertrees.SupportSplit
open SupportGram SparseForestCharge SimpleGraph
variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

private theorem full_card_le_two (f : Cochain n G) (hc : (activeGraph f).Connected)
    (hs : Cochain.supportCard f ≤ (active f).card + 1) :
    Fintype.card (FullTriangle f) ≤ 2 := by
  classical
  by_contra hn
  have h3 : 3 ≤ Fintype.card (FullTriangle f) := by omega
  let inc : Fin 3 ↪ Fin (Fintype.card (FullTriangle f)) :=
    ⟨Fin.castLE h3, Fin.castLE_injective h3⟩
  let g := inc.trans (Fintype.equivFin (FullTriangle f)).symm.toEmbedding
  let C := fun i : Fin 3 => fullClique f (g i)
  have hC : Function.Injective C := (fullClique_injective f).comp g.injective
  have h := SupportUnicyclic.edges_of_three_cliques hc
    (fullClique_isNClique f (g 0)) (fullClique_isNClique f (g 1)) (fullClique_isNClique f (g 2))
    (fun e => (by decide : (0 : Fin 3) ≠ 1) (hC e))
    (fun e => (by decide : (0 : Fin 3) ≠ 2) (hC e))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (hC e))
  rw [active_edge_card, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  omega

private theorem split_count_on (f : Cochain n G) (U : Finset (Fin n))
    (hU : ∀ i ∈ U, 2 ≤ (labels f i).card) :
    (active f).card + U.card ≤ Fintype.card (Vertex f) := by
  have hsum : (∑ i : Fin n, if i ∈ active f then 1 else 0) +
      (∑ i : Fin n, if i ∈ U then 1 else 0) ≤ ∑ i : Fin n, (labels f i).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i ∈ U
    · have hi := hU i h
      split_ifs <;> omega
    · by_cases ha : i ∈ active f
      · simpa [h, ha] using label_card_pos_of_active f ha
      · simp [h, ha]
  have hfilter (A : Finset (Fin n)) : Finset.univ.filter (fun i => i ∈ A) = A := by ext; simp
  simpa only [Finset.sum_boole, hfilter, Nat.cast_id, ← card_vertices_eq_sum_labels] using hsum

private theorem distinct_full_split_four (f : Cochain n G) (t u : FullTriangle f) (htu : t ≠ u) :
    (active f).card + 4 ≤ Fintype.card (Vertex f) := by
  let V (t : FullTriangle f) := triangleVertexSet t.val.val
  have hcard (t : FullTriangle f) : (V t).card = 3 := by
    have h := t.val.val.property
    simp [V, triangleVertexSet, h.1.ne, h.2.ne, (h.1.trans h.2).ne]
  have hdiff : ¬ V u ⊆ V t := by
    intro h
    have he := Finset.eq_of_subset_of_card_le h (by rw [hcard,hcard])
    exact htu (Subtype.ext (Subtype.ext (triangleVertexSet_injective he.symm)))
  obtain ⟨v, hv, hvt⟩ := Finset.not_subset.mp hdiff
  have splits (a : FullTriangle f) (i : Fin n) (hi : i ∈ V a) : 2 ≤ (labels f i).card := by
    obtain ⟨h₁,h₂,h₃⟩ := triangle_splits f a
    simp only [V, triangleVertexSet, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have hx := split_count_on f (insert v (V t)) (fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact splits u _ hv
    · exact splits t i hi)
  simpa [hvt, hcard] using hx

theorem gram_singular_of_connected_bicyclic (hodd : Odd (Fintype.card G))
    (f : Cochain n G) (hc : (activeGraph f).Connected)
    (hsize : Cochain.supportCard f ≤ (active f).card + 1)
    (hs : 0 < Cochain.supportCard f) : (gram f).det = 0 := by
  apply gram_singular_of_component_count hodd f
  have ht := full_card_le_two f hc hsize
  have he := card_vertices_le_support_add_components f
  rcases isEmpty_or_nonempty (FullTriangle f) with hempty | hnon
  · letI := hempty
    have h0 : Fintype.card (FullTriangle f) = 0 := Fintype.card_eq_zero_iff.mpr hempty
    have hE : Nonempty (SupportEdge f) := Fintype.card_pos_iff.mp (by simpa only [card_supportEdge] using hs)
    obtain ⟨e⟩ := hE
    letI : Nonempty (graph f).ConnectedComponent := ⟨edgeComponent f e⟩
    rw [h0]
    exact Fintype.card_pos
  · obtain ⟨t⟩ : Nonempty (FullTriangle f) := hnon
    by_cases hx : ∃ u : FullTriangle f, t ≠ u
    · obtain ⟨u, htu⟩ := hx
      have hv := distinct_full_split_four f t u htu
      omega
    · have ht1 : Fintype.card (FullTriangle f) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
        ⟨fun a b => (not_ne_iff.mp (fun h => hx ⟨a, h⟩)).symm.trans
          (not_ne_iff.mp (fun h => hx ⟨b, h⟩))⟩
      have hv := full_triangle_add_three_le_vertices f t
      omega

theorem component_two_vertex_saving (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (hdet : (gram f).det ≠ 0) (C : (supportGraph f).ConnectedComponent)
    (hp : 0 < Nat.card C.toSimpleGraph.edgeSet) :
    Nat.card C + 2 ≤ Nat.card C.toSimpleGraph.edgeSet := by
  by_contra h
  have hsize : Cochain.supportCard (componentCochain f C) ≤
      (active (componentCochain f C)).card + 1 := by
    rw [support_component_card f C hp, active_component_card f C hp]
    omega
  have hs : 0 < Cochain.supportCard (componentCochain f C) := by rwa [support_component_card f C hp]
  have hc : (activeGraph (componentCochain f C)).Connected :=
    SimpleGraph.Connected.map (componentActiveIso f C hp).symm.toHom
      (componentActiveIso f C hp).symm.surjective C.connected_toSimpleGraph
  exact hdet (gram_singular_of_component f C
    (gram_singular_of_connected_bicyclic hodd _ hc hsize hs))

theorem active_add_two_le_support (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (hdet : (gram f).det ≠ 0) (hs : 0 < Cochain.supportCard f) :
    (active f).card + 2 ≤ Cochain.supportCard f := by
  obtain ⟨e⟩ : Nonempty (SupportEdge f) := Fintype.card_pos_iff.mp (by simpa only [card_supportEdge] using hs)
  let D := (supportGraph f).connectedComponentMk e.val.val.1
  have hd : 0 < Nat.card D.toSimpleGraph.edgeSet := component_edge_card_pos_of_active f D
    (i := e.val.val.1) rfl ((mem_active f _).mpr ⟨e.val.val.2,e.property⟩)
  let wt : (supportGraph f).ConnectedComponent → ℕ := fun C => if C = D then 2 else 0
  have hle (C : (supportGraph f).ConnectedComponent) :
      componentActiveCount f C + wt C ≤ Nat.card C.toSimpleGraph.edgeSet := by
    by_cases hp : 0 < Nat.card C.toSimpleGraph.edgeSet
    · have h := component_two_vertex_saving hodd f hdet C hp
      have hC := componentActiveCount_le f C
      change componentActiveCount f C + (if C = D then 2 else 0) ≤ Nat.card C.toSimpleGraph.edgeSet
      split_ifs <;> omega
    · have hn : C ≠ D := by intro he; subst C; exact hp hd
      have he : Nat.card C.toSimpleGraph.edgeSet = 0 := by omega
      simp [wt, hn, componentActiveCount_zero_of_no_edges f C he, he]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun C _ => hle C)
  have hem : (∑ C : (supportGraph f).ConnectedComponent, Nat.card C.toSimpleGraph.edgeSet) =
      Cochain.supportCard f := by
    rw [← original_edge_card f]
    simp only [Nat.card_coe_set_eq, SimpleGraph.sum_connectedComponent_ncard_edgeSet]
  rw [Finset.sum_add_distrib, ← active_card_eq_sum_components, hem] at hsum
  simpa [wt] using hsum

end Hypertrees.SupportSplit
