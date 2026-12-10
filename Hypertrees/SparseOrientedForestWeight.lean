import Hypertrees.SparseExtensionForest

/-!
# Paying actual forest terms by oriented cochain placements

For an ordinary parent at least one orientation pays its line weight.
The two orientations of an auxiliary-root child pay its `2*lam` weight.
The full triangle error is paid for every orientation, by the actual
prefix graphs. Summing the orientations therefore covers each forest term.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram SupportGramComparison SparseForestCharge SparseMatrixTree SparseSequentialSum

variable {n k r : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def orientedFactor (base f : Cochain n G) (e : Fin k ≃ Unmarked base f)
    (roots : Fin r ≃ SupportEdge base) (lam : ℝ)
    (p : Parent (Fin k) (Fin r ⊕ Unit)) (i : Fin k) (flip : Bool) : ℝ :=
  match p i with
  | Sum.inl j => ordinaryBase lam (encode f (e j).val false) (encode f (e i).val flip)
  | Sum.inr (Sum.inl j) => ordinaryBase lam (rootChoices base roots j) (encode f (e i).val flip)
  | Sum.inr (Sum.inr _) => lam

theorem orientedFactor_nonneg (base f : Cochain n G) (e : Fin k ≃ Unmarked base f)
    (roots : Fin r ≃ SupportEdge base) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : Parent (Fin k) (Fin r ⊕ Unit)) (i : Fin k) (flip : Bool) :
    0 ≤ orientedFactor base f e roots lam p i flip := by
  unfold orientedFactor
  cases h : p i with
  | inl j => exact ordinaryBase_nonneg hlam _ _
  | inr a =>
    cases a with
    | inl j => exact ordinaryBase_nonneg hlam _ _
    | inr a => exact hlam

/-- Each actual parent factor is bounded by the sum of its two orientation factors. -/
theorem extensionWeight_le_sum_orientedFactor (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base) {lam : ℝ}
    (hlam : 0 ≤ lam) (p : Parent (Fin k) (Fin r ⊕ Unit)) (i : Fin k) :
    extensionWeights base f hf e roots lam i (p i) ≤
      ∑ flip : Bool, orientedFactor base f e roots lam p i flip := by
  cases h : p i with
  | inl j =>
    simpa only [h,extensionWeights,orientedFactor] using
      lineWeight_le_sum_orientations f (e i).val (e j).val hlam
  | inr a =>
    cases a with
    | inl j =>
      have hb := lineWeight_le_sum_orientations f (e i).val (rootEdge base f hf (roots j)) hlam
      simpa only [h,extensionWeights,orientedFactor,encode_rootEdge,rootChoices] using hb
    | inr a =>
      simp only [h,extensionWeights,orientedFactor,Finset.sum_const,Fintype.card_bool,
        Finset.card_univ,nsmul_eq_mul,Nat.cast_ofNat]
      exact le_rfl

theorem kernel_encoded_prefix (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base)
    (p : Parent (Fin k) (Fin r ⊕ Unit))
    (hparent : ∀ i j, p i = Sum.inl j → j < i)
    {lam δ : ℝ} (hdegree : ((supportGraph f).maxDegree : ℝ) ≤ δ*n)
    (flips : Fin k → Bool) (i : Fin k) :
    kernel p (rootChoices base roots) (supportGraph base) lam δ i.val
      (initialSegment (fun j => encode f (e j).val (flips j)) i)
      (encode f (e i).val (flips i)) =
      orientedFactor base f e roots lam p i (flips i) *
        chargeFactor (graph (supportGraph base)
          (initialSegment (fun j => encode f (e j).val (flips j)) i)) lam
          (encode f (e i).val (flips i)) := by
  let x : Fin k → Choice n G := fun j => encode f (e j).val (flips j)
  have hd : ((graph (supportGraph base) (initialSegment x i)).maxDegree : ℝ) ≤ δ*n := by
    apply graph_prefix_degree_le
    rw [graph_encoded_cover base f hf e flips]
    exact hdegree
  change kernel p (rootChoices base roots) (supportGraph base) lam δ i.val
    (initialSegment x i) (x i) = _
  simp only [kernel,i.is_lt,dite_true,Fin.eta,hd,ite_true]
  cases hp : p i with
  | inl j =>
    have hj : j.val < i.val := hparent i j hp
    simp only [hj,dite_true]
    have hx : initialSegment x i ⟨j.val,hj⟩ = x j := rfl
    rw [hx,ordinaryCost_eq_base]
    change ordinaryBase lam (encode f (e j).val (flips j)) (encode f (e i).val (flips i)) * _ = _
    rw [ordinaryBase_parent_flip]
    simp only [orientedFactor,hp]
    rfl
  | inr a =>
    cases a with
    | inl j =>
      dsimp only
      rw [ordinaryCost_eq_base]
      simp only [orientedFactor,hp]
      rfl
    | inr a =>
      have hn : (x i).2.2 ≠ 0 := encode_label_ne_zero f (e i).val (flips i)
      simp only [auxiliaryCost,hn,ite_false,orientedFactor,hp]
      rfl

/-- The actual sequential weight factors into independent orientation
coefficients and the current-graph charge exponentials. -/
theorem weight_encoded (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base)
    (p : Parent (Fin k) (Fin r ⊕ Unit))
    (hparent : ∀ i j, p i = Sum.inl j → j < i)
    {lam δ : ℝ} (hdegree : ((supportGraph f).maxDegree : ℝ) ≤ δ*n)
    (flips : Fin k → Bool) :
    SparseSequentialSum.weight (kernel p (rootChoices base roots) (supportGraph base) lam δ)
      k (fun j => encode f (e j).val (flips j)) =
      (∏ i : Fin k, orientedFactor base f e roots lam p i (flips i)) *
        ∏ i : Fin k, chargeFactor (graph (supportGraph base)
          (initialSegment (fun j => encode f (e j).val (flips j)) i)) lam
          (encode f (e i).val (flips i)) := by
  rw [weight_eq_prod]
  simp_rw [kernel_encoded_prefix base f hf e roots p hparent hdegree flips]
  rw [Finset.prod_mul_distrib]

/-- The determinant error is bounded for every orientation choice, before
any orientation sum or counting estimate is taken. -/
theorem triangleError_le_prod_chargeFactor (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) {lam : ℝ} (hlam : 0 < lam) (flips : Fin k → Bool) :
    triangleError base f lam ≤ ∏ i : Fin k,
      chargeFactor (graph (supportGraph base)
        (initialSegment (fun j => encode f (e j).val (flips j)) i)) lam
        (encode f (e i).val (flips i)) := by
  have h := fullDegree_reciprocal_sum_le_placement_charge f (marked base f) (supportGraph base)
    (marked_on_base_graph base f) (fun j => encode f (e j).val (flips j))
    (graph_encoded_cover base f hf e flips)
  unfold triangleError chargeFactor
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (6/lam)*∑ i : Fin k,
        charge (graph (supportGraph base)
          (initialSegment (fun j => encode f (e j).val (flips j)) i))
          (encode f (e i).val (flips i)).1 (encode f (e i).val (flips i)).2.1 :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- A complete actual forest term, including its determinant error, is
bounded by the sum over oriented encodings of this same cochain. -/
theorem forest_term_le_oriented_weights (base f : Cochain n G) (hf : Extends base f)
    (e : Fin k ≃ Unmarked base f) (roots : Fin r ≃ SupportEdge base)
    (p : Parent (Fin k) (Fin r ⊕ Unit))
    (hparent : ∀ i j, p i = Sum.inl j → j < i)
    {lam δ : ℝ} (hlam : 0 < lam) (hdegree : ((supportGraph f).maxDegree : ℝ) ≤ δ*n) :
    (∏ i : Fin k, extensionWeights base f hf e roots lam i (p i)) * triangleError base f lam ≤
      ∑ flips : Fin k → Bool,
        SparseSequentialSum.weight (kernel p (rootChoices base roots) (supportGraph base) lam δ)
          k (fun j => encode f (e j).val (flips j)) := by
  have hprod : (∏ i : Fin k, extensionWeights base f hf e roots lam i (p i)) ≤
      ∏ i : Fin k, ∑ flip : Bool, orientedFactor base f e roots lam p i flip := by
    exact Finset.prod_le_prod₀ (fun i _ => extensionWeights_nonneg base f hf e roots hlam.le i (p i))
      (fun i _ => extensionWeight_le_sum_orientedFactor base f hf e roots hlam.le p i)
  calc
    _ ≤ (∏ i : Fin k, ∑ flip : Bool, orientedFactor base f e roots lam p i flip) *
        triangleError base f lam :=
      mul_le_mul_of_nonneg_right hprod (triangleError_pos base f lam).le
    _ = ∑ flips : Fin k → Bool,
        (∏ i : Fin k, orientedFactor base f e roots lam p i (flips i)) * triangleError base f lam := by
      rw [Fintype.prod_sum,Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro flips _
      rw [weight_encoded base f hf e roots p hparent hdegree flips]
      exact mul_le_mul_of_nonneg_left (triangleError_le_prod_chargeFactor base f hf e hlam flips)
        (Finset.prod_nonneg fun i _ => orientedFactor_nonneg base f e roots hlam.le p i (flips i))

end Hypertrees.SparsePlacementKernel
