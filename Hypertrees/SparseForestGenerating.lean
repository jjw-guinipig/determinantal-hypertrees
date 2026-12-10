import Hypertrees.SparseMarkingProduct
import Hypertrees.SparseExtensionGenerating

/-!
# Global marked determinant generating function

The diagonal expansion is transported through the exact marking/base
bijection. All additional support sizes are summed geometrically, and all
base cochains are summed by their exact edge-coordinate product formula.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram SupportGramComparison SparseForestCharge

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def extensionPairSigmaEquiv : ExtensionPair n G ≃ Σ base : Cochain n G, AllExtensions base where
  toFun a := ⟨a.val.1,⟨a.val.2,a.property⟩⟩
  invFun a := ⟨(a.1,a.2.val),a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact reindexing of the complete marking sum by the base cochain. -/
theorem marking_sum_to_extensions (F : Cochain n G → Cochain n G → ℝ) :
    (∑ f : Cochain n G, ∑ R : Finset (SupportEdge f), F (mask f R) f) =
      ∑ base : Cochain n G, ∑ f : AllExtensions base, F base f.val := by
  have h₁ := (markingEquiv (n := n) (G := G)).sum_comp
    (fun a : ExtensionPair n G => F a.val.1 a.val.2)
  have h₂ := (extensionPairSigmaEquiv (n := n) (G := G)).sum_comp
    (fun a : Σ base : Cochain n G, AllExtensions base => F a.1 a.2.val)
  simpa only [Fintype.sum_sigma,markingEquiv,extensionPairSigmaEquiv,Equiv.coe_fn_mk] using h₁.trans h₂

/-- The actual perturbed Gram determinant sum with the final-degree cutoff. -/
def normalizedSum (a : Edge n → G → ℝ) (δ d : ℝ) : ℝ :=
  ∑ f : Cochain n G, if ((supportGraph f).maxDegree : ℝ) ≤ δ*n then
    (gram f + Matrix.diagonal (fun e : SupportEdge f => a e.val (f e.val.val.1 e.val.val.2))).det /
      d^(Cochain.supportCard f) else 0

/-- Exact global diagonal expansion, grouped by the fixed marked base. -/
theorem normalizedSum_eq_extensions (a : Edge n → G → ℝ) (δ d : ℝ) :
    normalizedSum a δ d = ∑ base : Cochain n G, markingProduct a base *
      ∑ f : AllExtensions base, cutoffDet base f.val δ / d^(Cochain.supportCard f.val) := by
  unfold normalizedSum
  calc
    _ = ∑ f : Cochain n G, ∑ R : Finset (SupportEdge f),
        markingProduct a (mask f R) * cutoffDet (mask f R) f δ / d^(Cochain.supportCard f) := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hd : ((supportGraph f).maxDegree : ℝ) ≤ δ*n
      · simp only [hd,ite_true,cutoffDet,markingProduct_mask,principalGram_mask_det]
        rw [support_det_add_diagonal,Finset.sum_div]
      · simp only [hd,ite_false,cutoffDet,mul_zero,zero_div,Finset.sum_const_zero]
    _ = ∑ base : Cochain n G, ∑ f : AllExtensions base,
        markingProduct a base * cutoffDet base f.val δ / d^(Cochain.supportCard f.val) :=
      marking_sum_to_extensions (fun base f =>
        markingProduct a base * cutoffDet base f δ / d^(Cochain.supportCard f))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro base _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring

/-- Global finite forest generating-function estimate. All cochains,
markings, and support sizes are actual finite sums. -/
theorem normalizedSum_le_product (hodd : Odd (Fintype.card G))
    (a : Edge n → G → ℝ) (ha : ∀ e c, c ≠ 0 → 0 ≤ a e c)
    {lam δ d : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hγ : Real.exp 1*commonCost n G lam δ/d < 1) :
    normalizedSum a δ d ≤
      (Real.exp (rootRatio n G lam) / (1-Real.exp 1*commonCost n G lam δ/d)) *
        ∏ e : Edge n, (1+(Real.exp 1/d)*∑ c ∈ Finset.univ.erase (0 : G), a e c) := by
  rw [normalizedSum_eq_extensions]
  calc
    _ ≤ ∑ base : Cochain n G,
        (Real.exp (rootRatio n G lam) / (1-Real.exp 1*commonCost n G lam δ/d)) *
          ((Real.exp 1/d)^Cochain.supportCard base * markingProduct a base) := by
      apply Finset.sum_le_sum
      intro base _
      let roots : Fin (Cochain.supportCard base) ≃ SupportEdge base :=
        (Fintype.equivFinOfCardEq (SupportSplit.card_supportEdge base)).symm
      have h := normalized_extension_sum_le hodd base roots hlam hδ hd hγ
      have hm := mul_le_mul_of_nonneg_left h (markingProduct_nonneg a ha base)
      apply hm.trans_eq
      have he : Real.exp (Cochain.supportCard base : ℝ) =
          (Real.exp 1)^Cochain.supportCard base := by
        simpa only [mul_one] using Real.exp_nat_mul 1 (Cochain.supportCard base)
      rw [Real.exp_add,he,div_pow]
      ring
    _ = _ := by
      rw [← Finset.mul_sum,sum_weighted_markingProduct]

end Hypertrees.SparsePlacementKernel
