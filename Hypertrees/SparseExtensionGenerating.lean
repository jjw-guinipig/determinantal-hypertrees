import Hypertrees.SparseMarkingBijection
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing all additional support sizes

The full finite extension space is partitioned by the cardinality of its
actual unmarked support. The fixed-size determinant estimate is then summed
as a finite geometric series, with normalization retained explicitly.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SupportGram SupportGramComparison SparseForestCharge

variable {n r : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

abbrev AllExtensions (base : Cochain n G) := {f : Cochain n G // Extends base f}

def markedSupportEquiv (base f : Cochain n G) (hf : Extends base f) :
    SupportEdge base ≃ {e : SupportEdge f // marked base f e} where
  toFun e := ⟨rootEdge base f hf e,e.property⟩
  invFun e := ⟨e.val.val,e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_support_extension (base f : Cochain n G) (hf : Extends base f) :
    Fintype.card (SupportEdge f) = Fintype.card (SupportEdge base) +
      Fintype.card (Unmarked base f) := by
  have h := Fintype.card_congr (Equiv.sumCompl (marked base f))
  rw [Fintype.card_sum,← Fintype.card_congr (markedSupportEquiv base f hf)] at h
  exact h.symm

theorem supportCard_extension (base f : Cochain n G) (hf : Extends base f) :
    Cochain.supportCard f = Cochain.supportCard base + Fintype.card (Unmarked base f) := by
  simpa only [SupportSplit.card_supportEdge] using card_support_extension base f hf

theorem card_unmarked_le_edges (base f : Cochain n G) :
    Fintype.card (Unmarked base f) ≤ Fintype.card (Edge n) := by
  apply Fintype.card_le_of_injective (fun e : Unmarked base f => e.val.val)
  intro e d h
  exact Subtype.ext (Subtype.ext h)

def forgetExtensionSize (base : Cochain n G) :
    (Σ k : Fin (Fintype.card (Edge n)+1), Extensions base k.val) → AllExtensions base :=
  fun a => ⟨a.2.val,a.2.property.1⟩

theorem forgetExtensionSize_bijective (base : Cochain n G) :
    Function.Bijective (forgetExtensionSize base) := by
  constructor
  · rintro ⟨i,f⟩ ⟨j,g⟩ h
    have hfg : f.val = g.val := congrArg (fun a : AllExtensions base => a.val) h
    have hij : i = j := Fin.ext (f.property.2.symm.trans ((congrArg
      (fun f => Fintype.card (Unmarked base f)) hfg).trans g.property.2))
    subst j
    have hfg' : f = g := Subtype.ext hfg
    subst g
    rfl
  · intro f
    exact ⟨⟨⟨Fintype.card (Unmarked base f.val),
      Nat.lt_succ_of_le (card_unmarked_le_edges base f.val)⟩,⟨f.val,f.property,rfl⟩⟩,rfl⟩

def extensionSizeEquiv (base : Cochain n G) :
    (Σ k : Fin (Fintype.card (Edge n)+1), Extensions base k.val) ≃ AllExtensions base :=
  Equiv.ofBijective (forgetExtensionSize base) (forgetExtensionSize_bijective base)

/-- Exact partition of all actual extensions by additional support size. -/
theorem sum_extensions_by_size (base : Cochain n G) (W : Cochain n G → ℝ) :
    (∑ f : AllExtensions base, W f.val) =
      ∑ k : Fin (Fintype.card (Edge n)+1), ∑ f : Extensions base k.val, W f.val := by
  have h := (extensionSizeEquiv base).sum_comp (fun f : AllExtensions base => W f.val)
  simpa only [Fintype.sum_sigma,extensionSizeEquiv,Equiv.ofBijective_apply,
    forgetExtensionSize] using h.symm

/-- Finite geometric estimate valid without passage to an infinite sum. -/
theorem geometric_sum_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, γ^k) ≤ 1/(1-γ) := by
  have hs := (hasSum_geometric_of_lt_one hγ hγ1).summable
  have h := hs.sum_le_tsum (Finset.range N) (fun k _ => pow_nonneg hγ k)
  rw [(hasSum_geometric_of_lt_one hγ hγ1).tsum_eq] at h
  simpa only [one_div] using h

/-- The sum over every support size retains the exact geometric parameter. -/
theorem normalized_extension_sum_le_finite (hodd : Odd (Fintype.card G))
    (base : Cochain n G) (roots : Fin r ≃ SupportEdge base)
    {lam δ d : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ) (hd : 0 < d) :
    (∑ f : AllExtensions base, cutoffDet base f.val δ / d^(Cochain.supportCard f.val)) ≤
      (Real.exp ((r : ℝ)+rootRatio n G lam) / d^r) *
        ∑ k ∈ Finset.range (Fintype.card (Edge n)+1),
          (Real.exp 1*commonCost n G lam δ/d)^k := by
  have hr : Cochain.supportCard base = r := by
    rw [← SupportSplit.card_supportEdge]
    exact (Fintype.card_congr roots).symm.trans (Fintype.card_fin r)
  rw [sum_extensions_by_size base (fun f => cutoffDet base f δ / d^(Cochain.supportCard f))]
  calc
    _ = ∑ k : Fin (Fintype.card (Edge n)+1),
        (∑ f : Extensions base k.val, cutoffDet base f.val δ) / d^(r+k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro f _
      rw [supportCard_extension base f.val f.property.1,hr,f.property.2]
    _ ≤ ∑ k : Fin (Fintype.card (Edge n)+1),
        ((Real.exp 1*commonCost n G lam δ)^k.val * Real.exp ((r : ℝ)+rootRatio n G lam)) /
          d^(r+k.val) := by
      apply Finset.sum_le_sum
      intro k _
      exact div_le_div_of_nonneg_right (extension_sum_le hodd base roots hlam hδ)
        (pow_nonneg hd.le _)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add,div_pow]
      ring

/-- The complete fixed-marking extension sum after geometric summation. -/
theorem normalized_extension_sum_le (hodd : Odd (Fintype.card G))
    (base : Cochain n G) (roots : Fin r ≃ SupportEdge base)
    {lam δ d : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hγ : Real.exp 1*commonCost n G lam δ/d < 1) :
    (∑ f : AllExtensions base, cutoffDet base f.val δ / d^(Cochain.supportCard f.val)) ≤
      (Real.exp ((r : ℝ)+rootRatio n G lam) / d^r) /
        (1-Real.exp 1*commonCost n G lam δ/d) := by
  have hγ0 : 0 ≤ Real.exp 1*commonCost n G lam δ/d :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (commonCost_nonneg hlam.le hδ)) hd.le
  apply (normalized_extension_sum_le_finite hodd base roots hlam hδ hd).trans
  have h := mul_le_mul_of_nonneg_left
    (geometric_sum_le hγ0 hγ (Fintype.card (Edge n)+1))
    (div_nonneg (Real.exp_pos ((r : ℝ)+rootRatio n G lam)).le (pow_nonneg hd.le r))
  simpa only [mul_one_div] using h

end Hypertrees.SparsePlacementKernel
