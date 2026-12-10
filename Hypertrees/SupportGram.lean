import Hypertrees.DescentHadamard
import Hypertrees.CochainRowMinimal
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

/-!
# The actual support Gram matrix and the odd-order cancellation

The rows are the increasing nonzero edges of the cochain and the columns
are its allowed triangles. A nonlinear odd real function of the labels
annihilates every allowed face with at most two support edges. For an odd
finite coefficient group such a function can be chosen nonzero on every
nonzero label. This gives an actual kernel vector, rather than a rank
condition postulated for the matrix.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SupportGram

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- Increasing support edges, with their original orientations. -/
abbrev SupportEdge (f : Cochain n G) :=
  {e : Edge n // f e.val.1 e.val.2 ≠ 0}

/-- Actual allowed increasing triangles. -/
abbrev AllowedTriangle (f : Cochain n G) :=
  {t : Triangle n // Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0}

/-- The restriction `J[S,Y_f]` appearing in the paper. -/
def boundary (f : Cochain n G) : Matrix (SupportEdge f) (AllowedTriangle f) ℝ :=
  fun e t => BoundaryMatrices.triangleBoundary n e.val t.val

/-- The support Gram matrix `Q_f`. -/
def gram (f : Cochain n G) : Matrix (SupportEdge f) (SupportEdge f) ℝ :=
  boundary f * (boundary f).transpose

theorem gram_posSemidef (f : Cochain n G) : (gram f).PosSemidef := by
  simpa only [gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (boundary f)

theorem gram_det_nonneg (f : Cochain n G) : 0 ≤ (gram f).det :=
  (gram_posSemidef f).det_nonneg

/-- Extend a vector on the support by zero to the complete edge space. -/
def extend (f : Cochain n G) (x : SupportEdge f → ℝ) : Edge n → ℝ :=
  fun e => if he : f e.val.1 e.val.2 ≠ 0 then x ⟨e, he⟩ else 0

theorem transpose_mulVec (f : Cochain n G) (x : SupportEdge f → ℝ)
    (t : AllowedTriangle f) :
    (boundary f).transpose.mulVec x t =
      (BoundaryMatrices.triangleBoundary n).transpose.mulVec (extend f x) t.val := by
  change (∑ e : SupportEdge f, BoundaryMatrices.triangleBoundary n e.val t.val * x e) =
    ∑ e : Edge n, BoundaryMatrices.triangleBoundary n e t.val * extend f x e
  have h := Finset.sum_subtype (F := inferInstance)
    (p := fun e : Edge n => f e.val.1 e.val.2 ≠ 0)
    (Finset.univ.filter fun e : Edge n => f e.val.1 e.val.2 ≠ 0)
    (by intro e; simp)
    (fun e => BoundaryMatrices.triangleBoundary n e t.val * extend f x e)
  calc
    _ = ∑ e : SupportEdge f,
        BoundaryMatrices.triangleBoundary n e.val t.val * extend f x e.val := by
      apply Finset.sum_congr rfl
      intro e _
      simp [extend, e.property]
    _ = ∑ e ∈ Finset.univ.filter (fun e : Edge n => f e.val.1 e.val.2 ≠ 0),
        BoundaryMatrices.triangleBoundary n e t.val * extend f x e := h.symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : f e.val.1 e.val.2 ≠ 0 <;> simp [extend, he]

/-- A real cochain supported inside `f` evaluates restricted boundaries by its curl. -/
theorem transpose_mulVec_of_cochain (f : Cochain n G) (h : Cochain n ℝ)
    (hsupp : ∀ i j, f i j = 0 → h i j = 0) (t : AllowedTriangle f) :
    (boundary f).transpose.mulVec (fun e => h e.val.val.1 e.val.val.2) t =
      Cochain.curl h t.val.val.1 t.val.val.2.1 t.val.val.2.2 := by
  rw [transpose_mulVec]
  have hext : extend f (fun e => h e.val.val.1 e.val.val.2) =
      BoundaryMatrices.edgeValues h := by
    funext e
    by_cases he : f e.val.1 e.val.2 ≠ 0
    · simp [extend, he, BoundaryMatrices.edgeValues]
    · simp [extend, he, BoundaryMatrices.edgeValues, hsupp _ _ (not_not.mp he)]
  rw [hext, BoundaryMatrices.transpose_boundary_mulVec]

/-- Every allowed triangle meeting the support in exactly one edge is impossible. -/
theorem allowed_not_single_support (f : Cochain n G) (i j k : Fin n)
    (ha : Cochain.curl f i j k = 0) :
    (f i j ≠ 0 → f j k = 0 → f i k = 0 → False) ∧
    (f j k ≠ 0 → f i j = 0 → f i k = 0 → False) ∧
    (f i k ≠ 0 → f i j = 0 → f j k = 0 → False) := by
  unfold Cochain.curl at ha
  constructor
  · intro hij hjk hik
    exact hij (by simpa [hjk, hik] using ha)
  constructor
  · intro hjk hij hik
    exact hjk (by simpa [hij, hik] using ha)
  · intro hik hij hjk
    exact hik (by simpa [hij, hjk] using ha)

/-- Postcomposition by an odd function, with no additivity assumption. -/
def mapOdd (f : Cochain n G) (a : G → ℝ) (ha0 : a 0 = 0)
    (haneg : ∀ g, a (-g) = -a g) : Cochain n ℝ where
  val i j := a (f i j)
  diagonal i := by rw [Cochain.apply_self, ha0]
  skew i j := by rw [Cochain.apply_reverse, haneg]

/-- Odd postcomposition preserves an allowed face whenever one label is zero. -/
theorem mapOdd_curl_eq_zero (f : Cochain n G) (a : G → ℝ) (ha0 : a 0 = 0)
    (haneg : ∀ g, a (-g) = -a g) (i j k : Fin n)
    (ha : Cochain.curl f i j k = 0)
    (hz : f i j = 0 ∨ f j k = 0 ∨ f i k = 0) :
    Cochain.curl (mapOdd f a ha0 haneg) i j k = 0 := by
  change a (f i j) + a (f j k) - a (f i k) = 0
  unfold Cochain.curl at ha
  rcases hz with hz | hz | hz
  · have he : f j k = f i k := by simpa [hz, sub_eq_zero] using ha
    simp [hz, he, ha0]
  · have he : f i j = f i k := by simpa [hz, sub_eq_zero] using ha
    simp [hz, he, ha0]
  · have he : f j k = -f i j := by
      apply eq_neg_of_add_eq_zero_left
      simpa [hz, add_comm] using ha
    simp [hz, he, ha0, haneg]

/-- No allowed triangle has three support edges. -/
def NoFullAllowed (f : Cochain n G) : Prop :=
  ∀ t : AllowedTriangle f,
    f t.val.val.1 t.val.val.2.1 = 0 ∨
    f t.val.val.2.1 t.val.val.2.2 = 0 ∨
    f t.val.val.1 t.val.val.2.2 = 0

/-- A nonzero odd-label vector lies in the actual kernel when all allowed
faces have at most two support edges. -/
theorem gram_singular_of_odd_map (f : Cochain n G) (hf : f ≠ 0)
    (hfull : NoFullAllowed f) (a : G → ℝ) (ha0 : a 0 = 0)
    (haneg : ∀ g, a (-g) = -a g) (ha : ∀ g, g ≠ 0 → a g ≠ 0) :
    (gram f).det = 0 := by
  let x : SupportEdge f → ℝ := fun e => a (f e.val.val.1 e.val.val.2)
  have hx : x ≠ 0 := by
    have hcard : 0 < Cochain.supportCard f := by
      exact Nat.pos_of_ne_zero (mt (Cochain.supportCard_eq_zero_iff f).mp hf)
    obtain ⟨⟨i,j⟩, hij⟩ := Finset.card_pos.mp hcard
    obtain ⟨hlt, hne⟩ := (Cochain.mem_support f i j).mp hij
    intro hx
    have hxe := congrFun hx (⟨⟨(i,j), hlt⟩, hne⟩ : SupportEdge f)
    exact ha _ hne hxe
  have htranspose : (boundary f).transpose.mulVec x = 0 := by
    funext t
    change (boundary f).transpose.mulVec
      (fun e => (mapOdd f a ha0 haneg) e.val.val.1 e.val.val.2) t = 0
    rw [transpose_mulVec_of_cochain f (mapOdd f a ha0 haneg)
      (fun i j hij => by change a (f i j) = 0; rw [hij, ha0])]
    exact mapOdd_curl_eq_zero f a ha0 haneg _ _ _ t.property (hfull t)
  apply (Matrix.exists_mulVec_eq_zero_iff (M := gram f)).mp
  refine ⟨x, hx, ?_⟩
  rw [gram, ← Matrix.mulVec_mulVec, htranspose, Matrix.mulVec_zero]

variable [Fintype G]

/-- Odd cardinality rules out a nonzero label equal to its own negative. -/
theorem neg_ne_self_of_odd (hodd : Odd (Fintype.card G)) {g : G} (hg : g ≠ 0) :
    -g ≠ g := by
  have hcop : (Nat.card G).Coprime 2 := by
    simpa only [Nat.card_eq_fintype_card] using hodd.coprime_two_right
  intro h
  have he : 2 • g = 2 • (0 : G) := by
    rw [two_nsmul, nsmul_zero]
    calc
      g + g = -g + g := congrArg (fun x => x + g) h.symm
      _ = 0 := neg_add_cancel g
  exact hg (hcop.nsmul_right_bijective.injective he)

/-- Choose an orientation of each nonzero pair `{g,-g}`. -/
def labelSign (g : G) : ℝ :=
  if g = 0 then 0 else
    if Fintype.equivFin G g < Fintype.equivFin G (-g) then 1 else -1

@[simp] theorem labelSign_zero : labelSign (0 : G) = 0 := by simp [labelSign]

theorem labelSign_ne_zero {g : G} (hg : g ≠ 0) : labelSign g ≠ 0 := by
  simp only [labelSign, ite_eq_right hg]
  split_ifs <;> norm_num

theorem labelSign_neg (hodd : Odd (Fintype.card G)) (g : G) :
    labelSign (-g) = -labelSign g := by
  by_cases hg : g = 0
  · simp [hg]
  have hne : Fintype.equivFin G g ≠ Fintype.equivFin G (-g) := by
    intro h
    exact neg_ne_self_of_odd hodd hg ((Fintype.equivFin G).injective h).symm
  unfold labelSign
  simp only [hg, neg_eq_zero, ite_false, neg_neg]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

/-- The odd-order cancellation needed in the sparse-support argument,
with an explicit kernel vector in the actual Gram matrix. -/
theorem gram_singular_of_no_full_allowed (hodd : Odd (Fintype.card G))
    (f : Cochain n G) (hf : f ≠ 0) (hfull : NoFullAllowed f) :
    (gram f).det = 0 :=
  gram_singular_of_odd_map f hf hfull labelSign labelSign_zero
    (labelSign_neg hodd) (fun _ hg => labelSign_ne_zero hg)

end Hypertrees.SupportGram
