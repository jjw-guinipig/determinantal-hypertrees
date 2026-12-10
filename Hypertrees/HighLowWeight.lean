import Hypertrees.EdgeFactorPartition
import Hypertrees.SupportBlockWeight

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.SparseHighLow

open SupportGram SupportProjection
variable {n m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def perturbedDet (g : Cochain m G) (a : Edge m → G → ℝ) : ℝ :=
  (gram g + Matrix.diagonal (fun e : SupportEdge g => a e.val (g e.val.val.1 e.val.val.2))).det

theorem perturbedDet_nonneg (g : Cochain m G) (a : Edge m → G → ℝ)
    (ha : ∀ e c, 0 ≤ a e c) : 0 ≤ perturbedDet g a :=
  ((gram_posSemidef g).add (Matrix.PosSemidef.diagonal (fun _ => ha _ _))).det_nonneg

private abbrev touches {N : ℕ} (H : Finset (Fin N)) (e : Edge N) : Prop :=
  e.val.1 ∈ H ∨ e.val.2 ∈ H

private theorem supportCard_split (f : Cochain n G) (H : Finset (Fin n)) :
    Cochain.supportCard f = Cochain.supportCard (restrictTo f (lowVertices H)) +
      Fintype.card {e : SupportEdge f // touches H e.val} := by
  let E := supportEmbedding f (lowVertices H)
  let eqv := Equiv.subtypeEquivRight (not_mem_range_low_support f H)
  have hcard := Fintype.card_congr eqv
  rw [Fintype.card_subtype_compl, Fintype.card_range, SupportProjection.card_supportEdge,
    SupportProjection.card_supportEdge] at hcard
  have hle := Fintype.card_le_of_injective _ E.injective
  rw [SupportProjection.card_supportEdge,SupportProjection.card_supportEdge] at hle
  change (Cochain.supportCard f - Cochain.supportCard (restrictTo f (lowVertices H))) = Fintype.card {e : SupportEdge f // touches H e.val} at hcard
  omega

private def outerFactor (f : Cochain n G) (H : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if i ∈ H ∨ j ∈ H ∨ f i j = 0 then pairWeight f i j else 1

private theorem outer_prod (f : Cochain n G) (H : Finset (Fin n)) :
    (∏ e : {e : SupportEdge f // touches H e.val}, pairWeight f e.val.val.val.1 e.val.val.val.2) *
    (∏ e : {e : Edge n // f e.val.1 e.val.2 = 0}, pairWeight f e.val.val.1 e.val.val.2) =
    ∏ e : Edge n, outerFactor f H e.val.1 e.val.2 := by
  rw [prod_subtype_indicator (fun e : SupportEdge f => touches H e.val)
    (fun e => pairWeight f e.val.val.1 e.val.val.2)]
  change (∏ e : {e : Edge n // f e.val.1 e.val.2 ≠ 0},
    (fun e : Edge n => if touches H e then pairWeight f e.val.1 e.val.2 else 1) e.val) * _ = _
  rw [prod_subtype_indicator (fun e : Edge n => f e.val.1 e.val.2 ≠ 0)
      (fun e => if touches H e then pairWeight f e.val.1 e.val.2 else 1),
    prod_subtype_indicator (fun e : Edge n => f e.val.1 e.val.2 = 0)
      (fun e => pairWeight f e.val.1 e.val.2), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hu : e.val.1 ∈ H <;> by_cases hv : e.val.2 ∈ H <;> by_cases hc : f e.val.1 e.val.2 = 0 <;>
    simp [hu,hv,hc,touches,outerFactor]

private theorem outer_prod_le (f : Cochain n G) (H : Finset (Fin n)) (hn : 0 < n) :
    (∏ e : Edge n, outerFactor f H e.val.1 e.val.2) ≤
      (∏ i : Fin H.card, ∏ u : Fin (lowVertices H).card,
        pairWeight f (orderedVertices H i) (orderedVertices (lowVertices H) u)) * lowZeroProduct f H := by
  let O := lowVertices H
  have hp (i j) : 0 < outerFactor f H i j := by
    unfold outerFactor; split <;> first | exact pairWeight_pos _ hn _ _ | norm_num
  have hsym (i j) : outerFactor f H j i = outerFactor f H i j := by
    simp only [outerFactor,Cochain.apply_reverse f j i,neg_eq_zero,pairWeight_symm f i j]
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;> simp [hi,hj]
  rw [edge_prod_partition H _ hsym hp]
  have hhigh : (∏ e : Edge H.card, outerFactor f H (orderedVertices H e.val.1) (orderedVertices H e.val.2)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · exact fun e _ => (hp _ _).le
    · intro e _
      simpa only [outerFactor,orderedVertices_mem,true_or,ite_true] using
        pairWeight_le_one f hn ((orderedVertices H) e.val.1) ((orderedVertices H) e.val.2)
          ((orderedVertices H).injective.ne e.property.ne)
  have hlow (u : Fin O.card) : orderedVertices O u ∉ H := Finset.mem_compl.mp (orderedVertices_mem O u)
  have he : (∏ e : Edge O.card, outerFactor f H (orderedVertices O e.val.1) (orderedVertices O e.val.2)) =
      lowZeroProduct f H := by
    unfold lowZeroProduct
    rw [prod_subtype_indicator (fun e : Edge O.card => restrictTo f O e.val.1 e.val.2 = 0)
      (fun e => pairWeight f (orderedVertices O e.val.1) (orderedVertices O e.val.2))]
    simp only [outerFactor, hlow, false_or, restrictTo_apply]
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (lowZeroProduct_nonneg f H hn)
  simp only [outerFactor,orderedVertices_mem,true_or,ite_true] at *
  exact mul_le_of_le_one_left
    (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => (pairWeight_pos _ hn _ _).le))) hhigh

/-- Separate the determinant on supported low edges and both scalar edge products. -/
theorem weight_le_low_det (f : Cochain (n+1) G) (H : Finset (Fin (n+1))) :
    let g := restrictTo f (lowVertices H)
    weight f ≤ perturbedDet g (boundaryDiagonal f H) / ((n : ℝ)+1)^Cochain.supportCard g *
      ((∏ i : Fin H.card, ∏ u : Fin (lowVertices H).card,
          pairWeight f (orderedVertices H i) (orderedVertices (lowVertices H) u)) * lowZeroProduct f H) := by
  let g := restrictTo f (lowVertices H)
  let N : ℝ := (n : ℝ)+1
  let E := {e : SupportEdge f // touches H e.val}
  let D := perturbedDet g (boundaryDiagonal f H)
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 ≤ D := perturbedDet_nonneg _ _ (boundaryDiagonal_nonneg _ _)
  have hn : 0 < n+1 := by omega
  have hd := gram_det_le_low_block_product f H
  change _ ≤ D * ∏ e : E, gram f e.val e.val at hd
  have hg : (∏ e : E, N⁻¹ * gram f e.val e.val) ≤
      ∏ e : E, pairWeight f e.val.val.val.1 e.val.val.val.2 := by
    apply Finset.prod_le_prod₀
    · intro e _; exact mul_nonneg (inv_nonneg.mpr hN.le) (gram_posSemidef f).diag_nonneg
    · intro e _
      rw [gram_diag_third_vertex]
      change N⁻¹ * allowedPair f _ _ ≤ (allowedPair f _ _+2)/((n+1 : ℕ) : ℝ)
      simp only [Nat.cast_add,Nat.cast_one]
      change N⁻¹ * _ ≤ (_+2)/N
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hN.le)
  let Z := ∏ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0}, pairWeight f e.val.val.1 e.val.val.2
  have hZ : 0 ≤ Z := Finset.prod_nonneg (fun e _ => (pairWeight_pos _ hn _ _).le)
  have hW : weight f = N⁻¹^Cochain.supportCard f * (gram f).det * Z := by
    unfold weight
    simp only [Z,pairWeight_eq_degree,N]
  dsimp only
  rw [hW]
  have hcard : Cochain.supportCard f = Cochain.supportCard g + Fintype.card E := supportCard_split f H
  calc
    _ ≤ N⁻¹^Cochain.supportCard f * (D * ∏ e : E, gram f e.val e.val) * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (pow_nonneg (inv_nonneg.mpr hN.le) _)) hZ
    _ = D / N^Cochain.supportCard g * ((∏ e : E, N⁻¹ * gram f e.val e.val) * Z) := by
      rw [hcard,pow_add,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,inv_pow,inv_pow]; ring
    _ ≤ D / N^Cochain.supportCard g * ((∏ e : E, pairWeight f e.val.val.val.1 e.val.val.val.2) * Z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hZ) (div_nonneg hD (pow_nonneg hN.le _))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hD (pow_nonneg hN.le _))
      rw [show (∏ e : E, pairWeight f e.val.val.val.1 e.val.val.val.2)*Z = _ from outer_prod f H]
      exact outer_prod_le f H hn

end Hypertrees.SparseHighLow
