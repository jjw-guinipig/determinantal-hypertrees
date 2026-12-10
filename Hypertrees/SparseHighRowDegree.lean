import Hypertrees.SparseHighLowSupport
import Hypertrees.SparseRowLog

/-!
# Actual triangle degrees along the high rows

The diagonal factors in the auxiliary support weight are bounded using the
actual cross-row label counts and the actual low support degrees. The row
logarithmic estimate then yields a product of empirical row likelihoods.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseHighLow

open Cochain SupportProjection SparseRowTypes

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def allowedPair (f : Cochain n G) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, if k ≠ i ∧ k ≠ j then
    (if Cochain.curl f i j k = 0 then 1 else 0) else 0

def pairWeight (f : Cochain n G) (i j : Fin n) : ℝ := (allowedPair f i j+2)/n

theorem allowedPair_nonneg (f : Cochain n G) (i j : Fin n) : 0 ≤ allowedPair f i j := by
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem curl_swap_first (f : Cochain n G) (i j k : Fin n) :
    Cochain.curl f j i k = -Cochain.curl f i j k := by
  unfold Cochain.curl
  rw [Cochain.apply_reverse f i j]
  abel

theorem allowedPair_symm (f : Cochain n G) (i j : Fin n) :
    allowedPair f j i = allowedPair f i j := by
  simp only [allowedPair,curl_swap_first f i j,neg_eq_zero,and_comm]

theorem pairWeight_symm (f : Cochain n G) (i j : Fin n) :
    pairWeight f j i = pairWeight f i j := by rw [pairWeight,pairWeight,allowedPair_symm]

theorem allowedPair_le (f : Cochain n G) (i j : Fin n) (hij : i ≠ j) :
    allowedPair f i j + 2 ≤ n := by
  have hpoint (k : Fin n) :
      (if k ≠ i ∧ k ≠ j then (if Cochain.curl f i j k = 0 then (1 : ℝ) else 0) else 0) ≤
        1 - (if k=i then (1 : ℝ) else 0) - (if k=j then 1 else 0) := by
    by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all
    split_ifs <;> norm_num
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpoint k)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  change allowedPair f i j ≤ (n : ℝ)-1-1 at hs
  linarith

theorem pairWeight_pos (f : Cochain n G) (hn : 0 < n) (i j : Fin n) :
    0 < pairWeight f i j := div_pos (by linarith [allowedPair_nonneg f i j])
      (Nat.cast_pos.mpr hn)

theorem pairWeight_le_one (f : Cochain n G) (hn : 0 < n) (i j : Fin n) (hij : i ≠ j) :
    pairWeight f i j ≤ 1 := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
  simpa only [one_mul] using allowedPair_le f i j hij

theorem pairWeight_eq_degree (f : Cochain (n+1) G) (e : Edge (n+1)) :
    pairWeight f e.val.1 e.val.2 =
      ((BoundaryMatrices.triangleDegree (CochainClass.mk f).allowedTriangles e : ℝ)+2)/
        ((n : ℝ)+1) := by
  rw [BoundaryMatrices.allowedDegree_third_vertex]
  simp only [pairWeight,allowedPair,Nat.cast_add,Nat.cast_one]

/-- A high-low edge sees a matching row label or a low supported edge. -/
theorem high_allowedPair_le (f : Cochain n G) (H : Finset (Fin n))
    (i : Fin H.card) (u : Fin (lowVertices H).card) :
    allowedPair f (orderedVertices H i) (orderedVertices (lowVertices H) u)+2 ≤
      (labelCount (crossLabels f H i) (crossLabels f H i u) : ℝ) + H.card +
        rowDegree (restrictTo f (lowVertices H)) u := by
  let g := restrictTo f (lowVertices H)
  let x := crossLabels f H i
  let A : Fin n → ℝ := fun k =>
    if k ≠ orderedVertices H i ∧ k ≠ orderedVertices (lowVertices H) u then
      (if Cochain.curl f (orderedVertices H i) (orderedVertices (lowVertices H) u) k=0 then 1 else 0)
    else 0
  have hhigh (j : Fin H.card) : A (orderedVertices H j) ≤
      1-(if j=i then (1 : ℝ) else 0) := by
    by_cases hj : j=i
    · subst j; simp [A]
    · simp only [hj,ite_false,sub_zero]
      dsimp only [A]
      split_ifs <;> norm_num
  have hlow (v : Fin (lowVertices H).card) : A (orderedVertices (lowVertices H) v) ≤
      (if x v=x u then (1 : ℝ) else 0) + supportAdjacency g u v - (if v=u then 1 else 0) := by
    by_cases hv : v=u
    · subst v
      simp [A,supportAdjacency]
    · by_cases hg : g u v=0
      · have hc : Cochain.curl f (orderedVertices H i) (orderedVertices (lowVertices H) u)
          (orderedVertices (lowVertices H) v) = x u-x v := by
          change x u+g u v-x v = x u-x v
          rw [hg,add_zero]
        by_cases hx : x v=x u
        · simp only [hx,ite_true,supportAdjacency,hg,ne_eq,not_true_eq_false,ite_false,hv,sub_zero,add_zero]
          dsimp only [A]
          split_ifs <;> norm_num
        · have hcurl : Cochain.curl f (orderedVertices H i) (orderedVertices (lowVertices H) u)
            (orderedVertices (lowVertices H) v) ≠ 0 := by
            rw [hc,sub_ne_zero]
            exact Ne.symm hx
          simp [A,hcurl,hx,supportAdjacency,hg,hv]
      · simp only [supportAdjacency,hg,ne_eq,not_false_eq_true,ite_true,hv,ite_false,sub_zero]
        dsimp only [A]
        split_ifs <;> norm_num
  have hH := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hhigh j)
  have hO := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hlow v)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hH
  have hxcount : (∑ v : Fin (lowVertices H).card, if x v=x u then (1 : ℝ) else 0) =
      labelCount x (x u) := by
    simp only [labelCount,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hxcount,← rowDegree_eq_sum,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hO
  have hsplit := sum_partitionVertices H A
  change allowedPair f (orderedVertices H i) (orderedVertices (lowVertices H) u) = _ at hsplit
  change (∑ j : Fin H.card, A (orderedVertices H j)) ≤ (H.card : ℝ)-1 at hH
  change (∑ v : Fin (lowVertices H).card, A (orderedVertices (lowVertices H) v)) ≤
    (labelCount (crossLabels f H i) (crossLabels f H i u) : ℝ)+
      rowDegree (restrictTo f (lowVertices H)) u-1 at hO
  linarith only [hH,hO,hsplit]

/-- The actual high-row scalar product is controlled by its empirical
likelihood and the square-root error. -/
theorem high_row_product_le (f : Cochain n G) (H : Finset (Fin n))
    (hm : 0 < (lowVertices H).card) (i : Fin H.card) :
    (∏ u : Fin (lowVertices H).card,
      pairWeight f (orderedVertices H i) (orderedVertices (lowVertices H) u)) ≤
        likelihood (crossLabels f H i) * Real.exp (2*Real.sqrt
          ((Fintype.card G : ℝ)*((lowVertices H).card*(H.card : ℝ)+
            2*supportCard (restrictTo f (lowVertices H))))) := by
  let x := crossLabels f H i
  let g := restrictTo f (lowVertices H)
  let v : Fin (lowVertices H).card → ℝ := fun u =>
    allowedPair f (orderedVertices H i) (orderedVertices (lowVertices H) u)+2
  have hmR : (0 : ℝ) < (lowVertices H).card := Nat.cast_pos.mpr hm
  have hmb : ((lowVertices H).card : ℝ) ≤ n := by
    exact_mod_cast (Nat.le.intro (by simpa only [add_comm] using card_high_add_low H))
  have hn : 0 < n := Nat.cast_pos.mp (hmR.trans_le hmb)
  have hv (u) : 0 < v u := by
    dsimp only [v]
    have hnonneg := allowedPair_nonneg f (orderedVertices H i) (orderedVertices (lowVertices H) u)
    linarith only [hnonneg]
  have hf (u) : 0 < frequency x (x u) :=
    div_pos (Nat.cast_pos.mpr (labelCount_sample_pos x u)) hmR
  have hlog := row_log_loss_le x hm (H.card : ℝ) (n : ℝ) (Nat.cast_nonneg _) hmb
    (fun u => (rowDegree g u : ℝ)) v (fun _ => Nat.cast_nonneg _) hv (high_allowedPair_le f H i)
  rw [SupportProjection.sum_rowDegree] at hlog
  have he : (∏ u : Fin (lowVertices H).card,
      pairWeight f (orderedVertices H i) (orderedVertices (lowVertices H) u)) =
      likelihood x * Real.exp (∑ u : Fin (lowVertices H).card,
        Real.log (v u/((n : ℝ)*frequency x (x u)))) := by
    rw [Real.exp_sum,likelihood,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro u _
    rw [Real.exp_log (div_pos (hv u) (mul_pos (Nat.cast_pos.mpr hn) (hf u)))]
    change v u/(n : ℝ) = frequency x (x u)*(v u/((n : ℝ)*frequency x (x u)))
    field_simp [ne_of_gt (hf u)]
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (likelihood_nonneg x)

end Hypertrees.SparseHighLow
