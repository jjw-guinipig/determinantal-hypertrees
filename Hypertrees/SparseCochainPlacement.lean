import Hypertrees.SparsePlacementCharge

/-!
# Encoding actual cochain edges as oriented placement choices

The two orientations represent the same support edge. Ordinary parent
weights are paid by a child orientation at their common endpoint, while
both auxiliary-root orientations each carry weight `lam`.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram SupportLaplacian SparseDynamicTriangles SparseForestCharge

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The actual oriented edge label of a cochain. -/
def encode (f : Cochain n G) (e : SupportEdge f) (flip : Bool) : Choice n G :=
  (source e.val flip, target e.val flip, f (source e.val flip) (target e.val flip))

@[simp] theorem encode_false (f : Cochain n G) (e : SupportEdge f) :
    encode f e false = (e.val.val.1,e.val.val.2,f e.val.val.1 e.val.val.2) := rfl

@[simp] theorem encode_true (f : Cochain n G) (e : SupportEdge f) :
    encode f e true = (e.val.val.2,e.val.val.1,-f e.val.val.1 e.val.val.2) := by
  change (e.val.val.2,e.val.val.1,f e.val.val.2 e.val.val.1) = _
  rw [Cochain.apply_reverse f e.val.val.1 e.val.val.2]

theorem encode_label_ne_zero (f : Cochain n G) (e : SupportEdge f) (flip : Bool) :
    (encode f e flip).2.2 ≠ 0 := by
  cases flip <;> simp [e.property]

theorem encode_endpoints_ne (f : Cochain n G) (e : SupportEdge f) (flip : Bool) :
    (encode f e flip).1 ≠ (encode f e flip).2.1 := source_ne_target e.val flip

theorem encode_graph_edge (f : Cochain n G) (e : SupportEdge f) (flip : Bool) :
    SimpleGraph.edge (encode f e flip).1 (encode f e flip).2.1 =
      SimpleGraph.edge e.val.val.1 e.val.val.2 := by
  cases flip
  · rfl
  · exact SimpleGraph.edge_comm _ _

theorem encode_injective (f : Cochain n G) (e : SupportEdge f) :
    Function.Injective (encode f e) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · have he := congrArg Prod.fst h
    exact False.elim ((ne_of_lt e.val.property) he)
  · have he := congrArg Prod.fst h
    exact False.elim ((ne_of_gt e.val.property) he)
  · rfl

/-- An oriented code remembers both the increasing edge and its original
cochain label, even when the codes come from different cochains. -/
theorem encode_eq_imp (f g : Cochain n G) (e : SupportEdge f) (d : SupportEdge g)
    (a b : Bool) (h : encode f e a = encode g d b) :
    e.val = d.val ∧ a = b ∧ f e.val.val.1 e.val.val.2 = g d.val.val.1 d.val.val.2 := by
  have h₁ := congrArg (fun x : Choice n G => x.1) h
  have h₂ := congrArg (fun x : Choice n G => x.2.1) h
  have hc := congrArg (fun x : Choice n G => x.2.2) h
  have he := e.val.property
  have hd := d.val.property
  cases a <;> cases b
  · exact ⟨Subtype.ext (Prod.ext h₁ h₂),rfl,hc⟩
  · change e.val.val.1 = d.val.val.2 at h₁
    change e.val.val.2 = d.val.val.1 at h₂
    omega
  · change e.val.val.2 = d.val.val.1 at h₁
    change e.val.val.1 = d.val.val.2 at h₂
    omega
  · simp only [encode_true] at hc
    exact ⟨Subtype.ext (Prod.ext h₂ h₁),rfl,neg_injective hc⟩

/-- The line weight before the triangle-charge exponential is attached. -/
def ordinaryBase (lam : ℝ) (b a : Choice n G) : ℝ :=
  if a.2.2 = 0 then 0 else
    (if a.1 = b.1 then lam + if a.2.2 = b.2.2 then 1 else 0 else 0) +
      (if a.1 = b.2.1 then lam + if a.2.2 = -b.2.2 then 1 else 0 else 0)

theorem ordinaryCost_eq_base (S : SimpleGraph (Fin n)) (lam : ℝ) (b a : Choice n G) :
    ordinaryCost S lam b a = ordinaryBase lam b a * chargeFactor S lam a := by
  unfold ordinaryCost ordinaryBase
  split_ifs <;> simp

theorem ordinaryBase_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (b a : Choice n G) :
    0 ≤ ordinaryBase lam b a := by
  unfold ordinaryBase
  split_ifs <;> positivity

/-- Reversing the parent's stored orientation leaves its outgoing labels unchanged. -/
theorem ordinaryBase_parent_flip (f : Cochain n G) (d : SupportEdge f)
    (lam : ℝ) (flip : Bool) (a : Choice n G) :
    ordinaryBase lam (encode f d flip) a = ordinaryBase lam (encode f d false) a := by
  cases flip
  · rfl
  · simp only [encode_true, encode_false, ordinaryBase, neg_neg]
    split_ifs <;> ring

theorem outgoing_ne_zero_endpoint (f : Cochain n G) (e : Edge n) (i : Fin n)
    (hi : outgoing f e i ≠ 0) : i = e.val.1 ∨ i = e.val.2 := by
  by_contra hn
  simp only [not_or] at hn
  exact hi (by simp [outgoing, hn.1,hn.2])

/-- One of the two orientations has its initial endpoint at a prescribed endpoint. -/
theorem exists_encode_source (f : Cochain n G) (e : SupportEdge f) (i : Fin n)
    (hi : i = e.val.val.1 ∨ i = e.val.val.2) :
    ∃ flip : Bool, (encode f e flip).1 = i := by
  rcases hi with hi | hi
  · exact ⟨false,hi.symm⟩
  · exact ⟨true,hi.symm⟩

theorem encode_label_outgoing (f : Cochain n G) (e : SupportEdge f) (flip : Bool) :
    (encode f e flip).2.2 = outgoing f e.val (encode f e flip).1 := by
  cases flip <;> simp [outgoing, ne_of_gt e.val.property]

/-- A child's chosen common endpoint pays the line weight determined by
the labels seen outwards from that endpoint. -/
theorem ordinaryBase_ge_at_endpoint (f : Cochain n G) (e d : SupportEdge f)
    {lam : ℝ} (hlam : 0 ≤ lam) (flip : Bool)
    (hi : (encode f e flip).1 = d.val.val.1 ∨ (encode f e flip).1 = d.val.val.2) :
    lam + (if outgoing f e.val (encode f e flip).1 =
      outgoing f d.val (encode f e flip).1 then 1 else 0) ≤
        ordinaryBase lam (encode f d false) (encode f e flip) := by
  have hn := encode_label_ne_zero f e flip
  have he := encode_label_outgoing f e flip
  simp only [ordinaryBase, encode_false, hn, ite_false]
  rw [← he]
  rcases hi with hi | hi
  · have hne : (encode f e flip).1 ≠ d.val.val.2 := by
      rw [hi]
      exact ne_of_lt d.val.property
    simp [hi,hne,outgoing,ne_of_lt d.val.property]
  · have hne : (encode f e flip).1 ≠ d.val.val.1 := by
      rw [hi]
      exact ne_of_gt d.val.property
    simp [hi,hne,outgoing,ne_of_gt d.val.property]

/-- The actual line-graph weight is covered by the sum of the two oriented
child weights. This does not assume distinctness for the ambient choices. -/
theorem lineWeight_le_sum_orientations (f : Cochain n G) (e d : SupportEdge f)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    SupportLaplacian.weight f lam e d ≤
      ∑ flip : Bool, ordinaryBase lam (encode f d false) (encode f e flip) := by
  by_cases hinc : Incident e.val d.val
  · by_cases hs : SameOutgoing f e.val d.val
    · simp only [SupportLaplacian.weight,hinc,hs,ite_true]
      obtain ⟨i,hi,heq⟩ := hs
      obtain ⟨flip,hflip⟩ := exists_encode_source f e i (outgoing_ne_zero_endpoint f e.val i hi)
      have hd : outgoing f d.val i ≠ 0 := heq ▸ hi
      have hcommon := outgoing_ne_zero_endpoint f d.val i hd
      have hbase := ordinaryBase_ge_at_endpoint f e d hlam flip (hflip ▸ hcommon)
      have hlabels : outgoing f e.val (encode f e flip).1 =
          outgoing f d.val (encode f e flip).1 := by rw [hflip]; exact heq
      have hterm := Finset.single_le_sum
        (f := fun b : Bool => ordinaryBase lam (encode f d false) (encode f e b))
        (fun b _ => ordinaryBase_nonneg hlam _ _) (Finset.mem_univ flip)
      have hb : lam + 1 ≤ ordinaryBase lam (encode f d false) (encode f e flip) := by
        simpa only [hlabels,ite_true] using hbase
      exact hb.trans hterm
    · have hshare := hinc.2
      have hcommon : ∃ i, (i = e.val.val.1 ∨ i = e.val.val.2) ∧
          (i = d.val.val.1 ∨ i = d.val.val.2) := by
        rcases hshare with h | h | h | h
        · exact ⟨e.val.val.1,Or.inl rfl,Or.inl h⟩
        · exact ⟨e.val.val.1,Or.inl rfl,Or.inr h⟩
        · exact ⟨e.val.val.2,Or.inr rfl,Or.inl h⟩
        · exact ⟨e.val.val.2,Or.inr rfl,Or.inr h⟩
      obtain ⟨i,hi,hd⟩ := hcommon
      obtain ⟨flip,hflip⟩ := exists_encode_source f e i hi
      have hbase := ordinaryBase_ge_at_endpoint f e d hlam flip (hflip ▸ hd)
      have hl : lam ≤ ordinaryBase lam (encode f d false) (encode f e flip) := by
        split_ifs at hbase <;> linarith
      have hterm := Finset.single_le_sum
        (f := fun b : Bool => ordinaryBase lam (encode f d false) (encode f e b))
        (fun b _ => ordinaryBase_nonneg hlam _ _) (Finset.mem_univ flip)
      simp only [SupportLaplacian.weight, hinc,hs,ite_true,ite_false,add_zero]
      exact hl.trans hterm
  · simp only [SupportLaplacian.weight,hinc,ite_false]
    exact Finset.sum_nonneg fun flip _ => ordinaryBase_nonneg hlam _ _

end Hypertrees.SparsePlacementKernel
