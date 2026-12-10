import Hypertrees.SparseHighRowDegree

/-!
# The low zero-edge product

The actual triangle-degree factors on low zero edges are controlled by the
forbidden-incidence sum. Together with the high/low defect estimate this
gives the exponential loss that offsets the forest normalization.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.SparseHighLow

open Cochain SupportProjection

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem allowedPair_zero_eq (f : Cochain n G) (i j : Fin n) (hij : i ≠ j)
    (hf : f i j=0) : allowedPair f i j+2 = (n : ℝ)-pairDifference f i j := by
  have hentry (k : Fin n) :
      (if k ≠ i ∧ k ≠ j then (if Cochain.curl f i j k=0 then (1 : ℝ) else 0) else 0) +
        (if f i k ≠ f j k then (1 : ℝ) else 0) =
          1-(if k=i then (1 : ℝ) else 0)-(if k=j then 1 else 0) := by
    by_cases hki : k=i
    · subst k
      simp [hf,Cochain.apply_reverse f i j,hij]
    · by_cases hkj : k=j
      · subst k
        simp [hf,hij.symm]
      · by_cases h : f i k=f j k
        · simp [hki,hkj,Cochain.curl,hf,h]
        · have hr : f j k ≠ f i k := Ne.symm h
          simp [hki,hkj,Cochain.curl,hf,sub_eq_zero,h,hr]
  have hs := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hentry k)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  change allowedPair f i j + pairDifference f i j = (n : ℝ)-1-1 at hs
  linarith

def lowZeroProduct (f : Cochain n G) (H : Finset (Fin n)) : ℝ :=
  ∏ e : {e : Edge (lowVertices H).card // restrictTo f (lowVertices H) e.val.1 e.val.2=0},
    pairWeight f (orderedVertices (lowVertices H) e.val.val.1)
      (orderedVertices (lowVertices H) e.val.val.2)

theorem lowZeroProduct_nonneg (f : Cochain n G) (H : Finset (Fin n)) (hn : 0 < n) :
    0 ≤ lowZeroProduct f H :=
  Finset.prod_nonneg (fun e _ => (pairWeight_pos f hn _ _).le)

theorem lowZeroProduct_le_exp_defect (f : Cochain n G) (H : Finset (Fin n)) (hn : 0 < n) :
    lowZeroProduct f H ≤ Real.exp (-lowDefectSum f H/n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    _ ≤ ∏ e : {e : Edge (lowVertices H).card // restrictTo f (lowVertices H) e.val.1 e.val.2=0},
        Real.exp (-pairDifference f (orderedVertices (lowVertices H) e.val.val.1)
          (orderedVertices (lowVertices H) e.val.val.2)/n) := by
      apply Finset.prod_le_prod₀ (fun e _ => (pairWeight_pos f hn _ _).le)
      intro e _
      have he := allowedPair_zero_eq f
        (orderedVertices (lowVertices H) e.val.val.1)
        (orderedVertices (lowVertices H) e.val.val.2)
        ((orderedVertices (lowVertices H)).injective.ne (ne_of_lt e.val.property)) e.property
      unfold pairWeight
      rw [he,sub_div,div_self hnR.ne']
      have hx := Real.add_one_le_exp (-pairDifference f
        (orderedVertices (lowVertices H) e.val.val.1)
        (orderedVertices (lowVertices H) e.val.val.2)/(n : ℝ))
      simpa only [neg_div,sub_eq_add_neg,add_comm] using hx
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div,Finset.sum_neg_distrib]
      rfl

/-- The precise low zero-edge loss, with the high-set size exposed. -/
theorem lowZeroProduct_le (f : Cochain n G) (τ : ℝ) (hn : 0 < n) :
    let H := highVertices f τ
    let t : ℝ := supportCard (restrictTo f (lowVertices H))
    lowZeroProduct f H ≤ Real.exp (-2*t-crossMass (crossLabels f H)/n+
      (3*(H.card : ℝ)/n+4*τ)*t) := by
  dsimp only
  apply (lowZeroProduct_le_exp_defect f (highVertices f τ) hn).trans
  apply Real.exp_le_exp.mpr
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd := lowDefectSum_ge_high f τ
  dsimp only at hd
  have hdiv := div_le_div_of_nonneg_right hd hnR.le
  have he : -(2*n*(supportCard (restrictTo f (lowVertices (highVertices f τ))) : ℝ)+
      crossMass (crossLabels f (highVertices f τ))-
        (3*((highVertices f τ).card : ℝ)+4*τ*n)*
          supportCard (restrictTo f (lowVertices (highVertices f τ))))/n =
      -2*(supportCard (restrictTo f (lowVertices (highVertices f τ))) : ℝ)-
        crossMass (crossLabels f (highVertices f τ))/n+
        (3*((highVertices f τ).card : ℝ)/n+4*τ)*
          supportCard (restrictTo f (lowVertices (highVertices f τ))) := by
    field_simp
    ring
  rw [← he]
  simpa only [neg_div] using neg_le_neg hdiv

end Hypertrees.SparseHighLow
