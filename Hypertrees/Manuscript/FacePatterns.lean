import Hypertrees.Manuscript.FixedCycleLimit
import Hypertrees.Manuscript.PrivateVertices
import Hypertrees.Manuscript.CollisionMoment

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

open SupportSplit SparseHighLow

variable {n d r u : ℕ}

private def mapFace {D N : ℕ} (x : Fin D ↪o Fin N) (t : Triangle D) : Triangle N :=
  ⟨(x t.val.1,x t.val.2.1,x t.val.2.2),x.strictMono t.property.1,x.strictMono t.property.2⟩

def mapOriented {D N : ℕ} (x : Fin D ↪o Fin N) (t : OrientedFace D) : OrientedFace N :=
  (mapFace x t.1,t.2)

private theorem lift_contained {N D : ℕ} (O : Finset (Fin N)) (hO : O.card = D)
    (s : OrientedFace N) (hs : TriangleIn O s.1) :
    ∃ t : OrientedFace D, mapOriented (O.orderEmbOfFin hO) t = s := by
  subst D
  obtain ⟨t, ht⟩ := (containedTriangleMap_bijective O).surjective ⟨s.1, hs⟩
  exact ⟨(t,s.2),Prod.ext (congrArg Subtype.val ht) rfl⟩

private theorem tuple_contained {N : ℕ} (x : FaceTuple N u) (i : Fin u) :
    TriangleIn (allVertices (fun j => (x j).1)) (x i).1 := by
  have hv (v) (h : v ∈ triangleVertexSet (x i).1) :
      v ∈ allVertices (fun j => (x j).1) := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  exact ⟨hv _ (by simp [triangleVertexSet]),hv _ (by simp [triangleVertexSet]),
    hv _ (by simp [triangleVertexSet])⟩

/-- Both tuples lift from a single simplex on 6u+1 vertices. The padding
includes u=0 and allows one fixed finite type of patterns. -/
theorem common_face_pattern (hN : 6*u ≤ n) (x y : FaceTuple (n+1) u) :
    ∃ (j : Fin (6*u+1) ↪o Fin (n+1)) (s t : FaceTuple (6*u+1) u),
      (∀ i, mapOriented j (s i) = x i) ∧ (∀ i, mapOriented j (t i) = y i) := by
  let A := allVertices (fun i => (x i).1)
  let B := allVertices (fun i => (y i).1)
  let S := A ∪ B
  have hs : S.card ≤ 6*u := by
    have ha := allVertices_card (fun i => (x i).1)
    have hb := allVertices_card (fun i => (y i).1)
    have hu := Finset.card_union_le A B
    change A.card ≤ _ at ha
    change B.card ≤ _ at hb
    dsimp only [S]
    omega
  have hroom : 6*u+1-S.card ≤ Sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨P,hP,hcard⟩ := Finset.exists_subset_card_eq hroom
  have hdis : Disjoint S P := Finset.disjoint_left.mpr
    (fun a ha hp => (Finset.mem_compl.mp (hP hp)) ha)
  let O := S ∪ P
  have hO : O.card = 6*u+1 := by rw [Finset.card_union_of_disjoint hdis,hcard]; omega
  have lift (v : OrientedFace (n+1)) (hv : TriangleIn S v.1) :
      ∃ t, mapOriented (O.orderEmbOfFin hO) t = v :=
    lift_contained O hO v ⟨Finset.mem_union_left _ hv.1,Finset.mem_union_left _ hv.2.1,
      Finset.mem_union_left _ hv.2.2⟩
  have hx (i) := tuple_contained x i
  have hy (i) := tuple_contained y i
  have lx (i) := lift (x i) ⟨Finset.mem_union_left _ (hx i).1,Finset.mem_union_left _ (hx i).2.1,
    Finset.mem_union_left _ (hx i).2.2⟩
  have ly (i) := lift (y i) ⟨Finset.mem_union_right _ (hy i).1,Finset.mem_union_right _ (hy i).2.1,
    Finset.mem_union_right _ (hy i).2.2⟩
  exact ⟨_,fun i => (lx i).choose,fun i => (ly i).choose,fun i => (lx i).choose_spec,
    fun i => (ly i).choose_spec⟩

theorem place_faceCycle (x : Fin (d+1) ↪o Fin (n+1)) (t : OrientedFace (d+1)) :
    placeCycle x (faceCycle t) = faceCycle (mapOriented x t) := by
  rw [← placeHom_eq]
  cases ht : t.2 <;> simp [faceCycle,ht,mapOriented,mapFace,Triangle.boundary]

variable {p : ℕ} [Fact p.Prime]

private def residueCoordinate (e : Edge (n+1)) : CycleLattice (n+1) →+ ZMod p where
  toFun z := (z.val e.val.1 e.val.2 : ZMod p)
  map_zero' := by simp
  map_add' a b := Int.cast_add _ _

/-- A residue-field relation among the edge columns survives every vertex
map. Test one ambient edge coordinate by pulling its functional back. -/
theorem fullRank_of_placed (x : Fin (d+1) → Fin (n+1)) (z : Fin r → CycleLattice (d+1))
    (h : FullColumnRank (fun i e => (cycleEntries (fun j => placeCycle x (z j)) i e : ZMod p))) :
    FullColumnRank (fun i e => (cycleEntries z i e : ZMod p)) := by
  intro a ha
  apply h a
  intro e
  let g := (residueCoordinate (p := p) e).comp (placeHom x)
  let f := CycleLattice.ofHom g
  have hpair : edgePairing f = g := (edgePairing_eq_evaluate f).trans (CycleLattice.evaluate_ofHom g)
  have eval (i) : (cycleEntries (fun j => placeCycle x (z j)) i e : ZMod p) =
      ∑ b : Edge (d+1), (cycleEntries z i b : ZMod p) * f b.val.1 b.val.2 := by
    change (((placeCycle x (z i)).val e.val.1 e.val.2 : ℤ) : ZMod p) = _
    rw [← placeHom_eq]
    change g (z i) = _
    conv_lhs => rw [← hpair]
    simp [edgePairing,cycleEntries,zsmul_eq_mul]
  simp_rw [eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  simp_rw [← mul_assoc,← Finset.sum_mul,ha b,zero_mul]

variable {G : Type*} [AddCommGroup G] [Fintype G]

def patternMoment (p : ℕ) [Fact p.Prime] (z : Fin r → CycleLattice (n+1))
    (G : Type*) [AddCommGroup G] : ℝ :=
  (Hypertree.law n).expect (fun T => killedAtTree (p := p) T z G)

private theorem patternMoment_sum (hG : IsAddPGroup p G) (z : Fin r → CycleLattice (n+1)) :
    patternMoment p z G =
      ∑ c : SurjectiveClass n G, if ∀ i, CochainClass.evaluate c.val (z i) = 0 then
        CochainMoments.descentProbability (BoundaryModel.law n) c.val else 0 := by
  unfold patternMoment killedAtTree
  simp_rw [card_killed_eq_count hG]
  rw [CochainRealized.hypertree_expectation_count]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : CochainClass (n+1) G => c.Surjective))
    (by simp) (fun c => if ∀ i, CochainClass.evaluate c (z i) = 0 then
      CochainMoments.descentProbability (BoundaryModel.law n) c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c.Surjective <;> simp [h]

theorem patternMoment_relabel (hG : IsAddPGroup p G) (π : Equiv.Perm (Fin (n+1)))
    (z : Fin r → CycleLattice (n+1)) :
    patternMoment p (fun i => permuteCycle π (z i)) G = patternMoment p z G := by
  rw [patternMoment_sum hG,patternMoment_sum hG]
  let F := fun c : SurjectiveClass n G => if ∀ i, CochainClass.evaluate c.val
    (permuteCycle π (z i)) = 0 then CochainMoments.descentProbability (BoundaryModel.law n) c.val else 0
  change (∑ c, F c) = _
  rw [← Equiv.sum_comp (surjectiveClassPerm (G := G) π) F]
  apply Finset.sum_congr rfl
  intro c _
  change (if ∀ i, CochainClass.evaluate (classPerm π c.val) (permuteCycle π (z i)) = 0 then
    CochainMoments.descentProbability _ (classPerm π c.val) else 0) = _
  simp only [evaluate_classPerm,permuteCycle_inverse,descentWeight_relabel]

theorem patternMoment_place (hG : IsAddPGroup p G) (z : Fin r → CycleLattice (d+1))
    (x : Fin (d+1) → Fin (d+n+1)) (hx : Function.Injective x) :
    patternMoment p (fun i => placeCycle x (z i)) G = killingMoment p z G n := by
  let h : d ≤ d+n := by omega
  have hb : Function.Injective (basePlacement h) := fun i j he => Fin.ext (congrArg (fun v : Fin (d+n+1) => v.val) he)
  obtain ⟨π,hπ⟩ := match_placements _ (basePlacement h) x hb hx
  have he : π ∘ basePlacement h = x := funext hπ
  have hm := patternMoment_relabel hG π (fun i => placeCycle (basePlacement h) (z i))
  rw [show (fun i => placeCycle x (z i)) = (fun i => permuteCycle π (placeCycle (basePlacement h) (z i))) by
    funext i; rw [permute_placeCycle, he], hm]
  rfl

/-- Simultaneous fixed-cycle limits over any finite family of full-rank
patterns, uniformly in the placement of every member of the family. -/
theorem uniform_pattern_limit {I : Type*} [Fintype I] (hp : Odd p) (hG : IsAddPGroup p G)
    (Z : I → Fin r → CycleLattice (d+1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t, ∀ x : Fin (d+1) → Fin (n+1), Function.Injective x →
      FullColumnRank (fun i e => (cycleEntries (fun j => placeCycle x (Z t j)) i e : ZMod p)) →
      |patternMoment p (fun i => placeCycle x (Z t i)) G - ((Fintype.card G : ℝ)^r)⁻¹| ≤ ε := by
  let P := fun t m => FullColumnRank (fun i e => (cycleEntries (Z t) i e : ZMod p)) →
    |killingMoment p (Z t) G m - ((Fintype.card G : ℝ)^r)⁻¹| ≤ ε
  have each (t) : ∀ᶠ m : ℕ in atTop, P t m := by
    by_cases hf : FullColumnRank (fun i e => (cycleEntries (Z t) i e : ZMod p))
    · have hlim := fixed_cycle_limit hp (Z t) hf hG
      filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with m hm
      exact fun _ => (by simpa only [Real.dist_eq] using hm : |killingMoment p (Z t) G m - _| < ε).le
    · exact Filter.Eventually.of_forall (fun _ h => (hf h).elim)
  have fin (S : Finset I) : ∀ᶠ m : ℕ in atTop, ∀ t ∈ S, P t m := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S _ ih =>
      filter_upwards [each i, ih] with m hi hs
      simpa [Finset.forall_mem_insert] using And.intro hi hs
  have hall : ∀ᶠ m : ℕ in atTop, ∀ t, P t m := by simpa using fin Finset.univ
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp hall
  apply Filter.eventually_atTop.mpr
  refine ⟨d+M, ?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = d+m := ⟨n-d,by omega⟩
  intro t x hx h
  rw [patternMoment_place hG _ _ hx]
  exact hM m (by omega) t (fullRank_of_placed x _ h)

end Hypertrees.Manuscript
