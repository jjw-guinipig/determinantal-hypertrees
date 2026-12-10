import Hypertrees.SparseExtensionSum
import Hypertrees.SparseMarkedExpansion
import Hypertrees.SupportSplitCounting

/-!
# Markings are exactly fixed cochain extensions

Restricting a cochain to a subset of its support produces the marked base
cochain. Conversely, a base and an extension recover the marked support.
This is a finite bijection, and it preserves the diagonal marking product
and the complementary principal Gram minor.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram SupportGramComparison SparseForestCharge

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem extends_of_edge_labels (base f : Cochain n G)
    (h : ∀ e : Edge n, base e.val.1 e.val.2 ≠ 0 →
      f e.val.1 e.val.2 = base e.val.1 e.val.2) : Extends base f := by
  intro i j hb
  rcases lt_trichotomy i j with hij | hij | hij
  · exact h ⟨(i,j),hij⟩ hb
  · subst j
    exact False.elim (hb (base.apply_self i))
  · have hr := h ⟨(j,i),hij⟩ (by simpa only [Cochain.apply_reverse base i j,neg_ne_zero] using hb)
    apply neg_injective
    simpa only [Cochain.apply_reverse f i j,Cochain.apply_reverse base i j] using hr

/-- The cochain whose nonzero labels are exactly the marked support entries. -/
def mask (f : Cochain n G) (R : Finset (SupportEdge f)) : Cochain n G :=
  (Cochain.edgeEquiv n G).symm (fun e =>
    if e ∈ R.image Subtype.val then f e.val.1 e.val.2 else 0)

theorem mask_apply_edge (f : Cochain n G) (R : Finset (SupportEdge f)) (e : Edge n) :
    mask f R e.val.1 e.val.2 = if e ∈ R.image Subtype.val then f e.val.1 e.val.2 else 0 := by
  exact congrFun ((Cochain.edgeEquiv n G).apply_symm_apply
    (fun e => if e ∈ R.image Subtype.val then f e.val.1 e.val.2 else 0)) e

theorem mem_image_support_val (f : Cochain n G) (R : Finset (SupportEdge f)) (e : SupportEdge f) :
    e.val ∈ R.image Subtype.val ↔ e ∈ R := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    exact (Subtype.ext he : d = e) ▸ hd
  · intro h
    exact Finset.mem_image.mpr ⟨e,h,rfl⟩

theorem mask_apply_supported (f : Cochain n G) (R : Finset (SupportEdge f)) (e : SupportEdge f) :
    mask f R e.val.val.1 e.val.val.2 = if e ∈ R then f e.val.val.1 e.val.val.2 else 0 := by
  simpa only [mem_image_support_val] using mask_apply_edge f R e.val

theorem mask_ne_zero_iff (f : Cochain n G) (R : Finset (SupportEdge f)) (e : Edge n) :
    mask f R e.val.1 e.val.2 ≠ 0 ↔ e ∈ R.image Subtype.val := by
  rw [mask_apply_edge]
  by_cases he : e ∈ R.image Subtype.val
  · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    simp only [he,ite_true,iff_true]
    exact d.property
  · simp [he]

theorem mask_marked_iff (f : Cochain n G) (R : Finset (SupportEdge f)) (e : SupportEdge f) :
    marked (mask f R) f e ↔ e ∈ R := by
  exact (mask_ne_zero_iff f R e.val).trans (mem_image_support_val f R e)

theorem mask_extends (f : Cochain n G) (R : Finset (SupportEdge f)) : Extends (mask f R) f := by
  apply extends_of_edge_labels
  intro e he
  rw [mask_apply_edge,ite_eq_left ((mask_ne_zero_iff f R e).mp he)]

def selected (base f : Cochain n G) : Finset (SupportEdge f) :=
  Finset.univ.filter (marked base f)

@[simp] theorem mem_selected (base f : Cochain n G) (e : SupportEdge f) :
    e ∈ selected base f ↔ marked base f e := by simp [selected]

@[simp] theorem selected_mask (f : Cochain n G) (R : Finset (SupportEdge f)) :
    selected (mask f R) f = R := by
  ext e
  rw [mem_selected,mask_marked_iff]

/-- Restriction to the base support restores the fixed base labels. -/
theorem mask_selected (base f : Cochain n G) (hf : Extends base f) :
    mask f (selected base f) = base := by
  apply (Cochain.edgeEquiv n G).injective
  funext edge
  change mask f (selected base f) edge.val.1 edge.val.2 = base edge.val.1 edge.val.2
  rw [mask_apply_edge]
  by_cases hb : base edge.val.1 edge.val.2 ≠ 0
  · have hfe : f edge.val.1 edge.val.2 ≠ 0 := by rw [hf _ _ hb]; exact hb
    let d : SupportEdge f := ⟨edge,hfe⟩
    have hd : d ∈ selected base f := (mem_selected _ _ _).mpr hb
    have he : edge ∈ (selected base f).image Subtype.val := Finset.mem_image.mpr ⟨d,hd,rfl⟩
    rw [ite_eq_left he,hf _ _ hb]
  · have he : edge ∉ (selected base f).image Subtype.val := by
      intro hm
      obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp hm
      have hbd := (mem_selected base f d).mp hd
      unfold marked at hbd
      exact hb (by simpa only [hde] using hbd)
    simp only [he,ite_false]
    exact (not_ne_iff.mp hb).symm

abbrev MarkingPair (n : ℕ) (G : Type*) [AddCommGroup G] :=
  Σ f : Cochain n G, Finset (SupportEdge f)

abbrev ExtensionPair (n : ℕ) (G : Type*) [AddCommGroup G] :=
  {a : Cochain n G × Cochain n G // Extends a.1 a.2}

/-- The complete finite correspondence between diagonal markings and base extensions. -/
def markingEquiv : MarkingPair n G ≃ ExtensionPair n G where
  toFun a := ⟨(mask a.1 a.2,a.1),mask_extends a.1 a.2⟩
  invFun a := ⟨a.val.2,selected a.val.1 a.val.2⟩
  left_inv := by
    rintro ⟨f,R⟩
    change (⟨f,selected (mask f R) f⟩ : MarkingPair n G) = ⟨f,R⟩
    rw [selected_mask]
  right_inv := by
    intro a
    apply Subtype.ext
    exact Prod.ext (mask_selected a.val.1 a.val.2 a.property) rfl

/-- The supported entries of a masked cochain are the original marked entries. -/
def maskSupportMap (f : Cochain n G) (R : Finset (SupportEdge f)) : R → SupportEdge (mask f R) :=
  fun e => ⟨e.val.val,by rw [mask_apply_supported,ite_eq_left e.property]; exact e.val.property⟩

theorem maskSupportMap_bijective (f : Cochain n G) (R : Finset (SupportEdge f)) :
    Function.Bijective (maskSupportMap f R) := by
  constructor
  · intro e d h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : SupportEdge (mask f R) => x.val) h
  · intro e
    obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp ((mask_ne_zero_iff f R e.val).mp e.property)
    exact ⟨⟨d,hd⟩,Subtype.ext hde⟩

def maskSupportEquiv (f : Cochain n G) (R : Finset (SupportEdge f)) : R ≃ SupportEdge (mask f R) :=
  Equiv.ofBijective (maskSupportMap f R) (maskSupportMap_bijective f R)

def markingProduct (a : Edge n → G → ℝ) (base : Cochain n G) : ℝ :=
  ∏ e : SupportEdge base, a e.val (base e.val.val.1 e.val.val.2)

theorem markingProduct_mask (a : Edge n → G → ℝ) (f : Cochain n G) (R : Finset (SupportEdge f)) :
    markingProduct a (mask f R) = ∏ e ∈ R, a e.val (f e.val.val.1 e.val.val.2) := by
  unfold markingProduct
  rw [← Equiv.prod_comp (maskSupportEquiv f R)]
  change (∏ e : R, a e.val.val (mask f R e.val.val.val.1 e.val.val.val.2)) = _
  have he (e : R) : mask f R e.val.val.val.1 e.val.val.val.2 = f e.val.val.val.1 e.val.val.val.2 := by
    rw [mask_apply_supported,ite_eq_left e.property]
  simp_rw [he]
  exact (Finset.prod_subtype R (fun _ => Iff.rfl)
    (fun e : SupportEdge f => a e.val (f e.val.val.1 e.val.val.2))).symm

theorem principalGram_mask_det (f : Cochain n G) (R : Finset (SupportEdge f)) :
    (principalGram f (marked (mask f R) f)).det =
      (principalGram f (fun e => e ∈ R)).det := by
  let e : {d : SupportEdge f // d ∉ R} ≃ {d : SupportEdge f // ¬ marked (mask f R) f d} :=
    Equiv.subtypeEquivRight (fun d => not_congr (mask_marked_iff f R d).symm)
  have hM : (principalGram f (marked (mask f R) f)).submatrix e e =
      principalGram f (fun e => e ∈ R) := rfl
  have h := Matrix.det_submatrix_equiv_self e (principalGram f (marked (mask f R) f))
  rw [hM] at h
  exact h.symm

theorem markingProduct_nonneg (a : Edge n → G → ℝ)
    (ha : ∀ e c, c ≠ 0 → 0 ≤ a e c) (base : Cochain n G) : 0 ≤ markingProduct a base :=
  Finset.prod_nonneg fun e _ => ha e.val _ e.property

end Hypertrees.SparsePlacementKernel
