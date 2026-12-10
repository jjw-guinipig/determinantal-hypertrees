import Hypertrees.SparseCochainPlacement
import Hypertrees.UniformCochains
import Mathlib.Data.Fintype.Perm

/-!
# Faithful finite encoding of cochain extensions

The marked cochain is fixed. All its extensions with `k` additional
support edges are enumerated by their `k!` edge labelings. Recording the
oriented endpoint/group-label choices loses no cochain or labeling data.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram SparseForestCharge

variable {n k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- An extension keeps each of the already marked nonzero edge labels. -/
def Extends (base f : Cochain n G) : Prop :=
  ∀ i j, base i j ≠ 0 → f i j = base i j

/-- The actual additional support edges of an extension. -/
def marked (base f : Cochain n G) (e : SupportEdge f) : Prop :=
  base e.val.val.1 e.val.val.2 ≠ 0

abbrev Unmarked (base f : Cochain n G) :=
  {e : SupportEdge f // ¬ marked base f e}

def Extensions (base : Cochain n G) (k : ℕ) :=
  {f : Cochain n G // Extends base f ∧ Fintype.card (Unmarked base f) = k}

instance (base : Cochain n G) (k : ℕ) : Fintype (Extensions base k) :=
  inferInstanceAs (Fintype {f : Cochain n G // Extends base f ∧
    Fintype.card (Unmarked base f) = k})

/-- A cochain extension, one enumeration of its added edges, and an
independent choice of the two orientations of every added edge. -/
abbrev OrientedExtension (base : Cochain n G) (k : ℕ) :=
  Σ f : Extensions base k, (Fin k ≃ Unmarked base f.val) × (Fin k → Bool)

def extensionCode (base : Cochain n G) (a : OrientedExtension base k) : Fin k → Choice n G :=
  fun i => encode a.1.val (a.2.1 i).val (a.2.2 i)

/-- Two codes with equal marked data determine the same full cochain. -/
theorem cochain_eq_of_code_eq (base f g : Cochain n G)
    (hf : Extends base f) (hg : Extends base g)
    (e : Fin k ≃ Unmarked base f) (d : Fin k ≃ Unmarked base g)
    (a b : Fin k → Bool)
    (hcode : (fun i => encode f (e i).val (a i)) = fun i => encode g (d i).val (b i)) :
    f = g := by
  have hnonzero (u v : Cochain n G)
      (eu : Fin k ≃ Unmarked base u) (ev : Fin k ≃ Unmarked base v)
      (au av : Fin k → Bool)
      (hc : (fun i => encode u (eu i).val (au i)) = fun i => encode v (ev i).val (av i))
      (edge : Edge n) (hb : base edge.val.1 edge.val.2 = 0)
      (hu : u edge.val.1 edge.val.2 ≠ 0) :
      u edge.val.1 edge.val.2 = v edge.val.1 edge.val.2 := by
    let z : Unmarked base u := ⟨⟨edge,hu⟩,by simpa only [marked,not_not] using hb⟩
    let i := eu.symm z
    have h := encode_eq_imp u v (eu i).val (ev i).val (au i) (av i) (congrFun hc i)
    have he : (eu i).val.val = edge := congrArg (fun t : Unmarked base u => t.val.val)
      (eu.apply_symm_apply z)
    have hd : (ev i).val.val = edge := h.1.symm.trans he
    simpa only [he,hd] using h.2.2
  apply (Cochain.edgeEquiv n G).injective
  funext edge
  change f edge.val.1 edge.val.2 = g edge.val.1 edge.val.2
  by_cases hb : base edge.val.1 edge.val.2 = 0
  · by_cases hfedge : f edge.val.1 edge.val.2 = 0
    · by_cases hgedge : g edge.val.1 edge.val.2 = 0
      · exact hfedge.trans hgedge.symm
      · exact (hnonzero g f d e b a hcode.symm edge hb hgedge).symm
    · exact hnonzero f g e d a b hcode edge hb hfedge
  · exact (hf _ _ hb).trans (hg _ _ hb).symm

/-- The finite placement encoding is injective, so summing over all ambient
placements is a valid upper bound with no unproved multiplicity assertion. -/
theorem extensionCode_injective (base : Cochain n G) :
    Function.Injective (extensionCode (k := k) base) := by
  rintro ⟨f,e,a⟩ ⟨g,d,b⟩ h
  have hfg : f = g := Subtype.ext
    (cochain_eq_of_code_eq base f.val g.val f.property.1 g.property.1 e d a b h)
  subst g
  have he : e = d := by
    apply Equiv.ext
    intro i
    have hi := encode_eq_imp f.val f.val (e i).val (d i).val (a i) (b i) (congrFun h i)
    exact Subtype.ext (Subtype.ext hi.1)
  have ha : a = b := by
    funext i
    exact (encode_eq_imp f.val f.val (e i).val (d i).val (a i) (b i) (congrFun h i)).2.1
  subst d
  subst b
  rfl

/-- The labeling factor is exactly `k!` for every actual extension. -/
theorem card_extension_enumerations (base : Cochain n G) (f : Extensions base k) :
    Fintype.card (Fin k ≃ Unmarked base f.val) = k.factorial := by
  let e : Fin k ≃ Unmarked base f.val := (Fintype.equivFinOfCardEq f.property.2).symm
  simpa only [Fintype.card_fin] using Fintype.card_equiv e

theorem sum_extension_enumerations (base : Cochain n G) (f : Extensions base k) (a : ℝ) :
    (∑ _e : Fin k ≃ Unmarked base f.val, a) = k.factorial*a := by
  simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,card_extension_enumerations]

/-- Exact removal of the redundant edge labels, before any estimate is made. -/
theorem sum_labeled_extensions (base : Cochain n G) (F : Extensions base k → ℝ) :
    (∑ f : Extensions base k, ∑ _e : Fin k ≃ Unmarked base f.val, F f) =
      k.factorial * ∑ f : Extensions base k, F f := by
  simp_rw [sum_extension_enumerations]
  rw [Finset.mul_sum]

/-- Any nonnegative placement weight can be summed over genuine encoded
extensions and bounded by the ambient finite placement sum. -/
theorem sum_encoded_extensions_le (base : Cochain n G)
    (W : (Fin k → Choice n G) → ℝ) (hW : ∀ x, 0 ≤ W x) :
    (∑ a : OrientedExtension base k, W (extensionCode base a)) ≤
      ∑ x : Fin k → Choice n G, W x := by
  exact Finset.sum_le_sum_of_injOn (extensionCode base)
    (extensionCode_injective base).injOn (by simp)
    (fun _ _ => le_rfl) (fun x _ _ => hW x)

end Hypertrees.SparsePlacementKernel
