import Hypertrees.HighLowWeight
import Hypertrees.SparseErrorAbsorption
import Hypertrees.SparseForestEstimate

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
namespace Hypertrees.SparseHighLow

open SupportProjection SparseRowTypes SparsePlacementKernel SparseForestCharge
variable {n h m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def rowLikelihood (x : Fin h → Fin m → G) : ℝ := ∏ i, likelihood (x i)

theorem rowLikelihood_nonneg (x : Fin h → Fin m → G) : 0 ≤ rowLikelihood x :=
  Finset.prod_nonneg (fun i _ => likelihood_nonneg (x i))

def countLog (q b h : ℝ) := Real.log q*h^2+((q+1)*h+1)*Real.log (b+1)

def forestLog (ε : ℝ) (x : Fin h → Fin m → G) : ℝ := ε*m+crossMass x/(2*(m : ℝ))

def forestTerm (δ : ℝ) (x : Fin h → Fin m → G) (g : Cochain m G) : ℝ :=
  if ((supportGraph g).maxDegree : ℝ) ≤ δ*m then perturbedDet g (rowDiagonal x) /
    (6*(m : ℝ))^g.supportCard else 0

theorem forestTerm_nonneg (δ : ℝ) (x : Fin h → Fin m → G) (g : Cochain m G) :
    0 ≤ forestTerm δ x g := by
  unfold forestTerm
  split
  · exact div_nonneg (perturbedDet_nonneg _ _ (rowDiagonal_nonneg x)) (by positivity)
  · exact le_rfl

theorem sum_forestTerm (δ : ℝ) (x : Fin h → Fin m → G) :
    (∑ g : Cochain m G, forestTerm δ x g) = normalizedSum (rowDiagonal x) δ (6*(m : ℝ)) := rfl

theorem exponent_bound {q b s h m t B ε τ : ℝ} (hm : 0 < m) (hmb : m ≤ b)
    (hlarge : 5*b/6 ≤ m) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hs : s ≤ t+2*h^2+2*B/m) (he : SparseError.error q ε τ b s h m t ≤ s/24) :
    t*Real.log (6*m/b) + 2*h*Real.sqrt (q*(m*h+2*t)) +
      (-2*t-B/b+(3*h/b+4*τ)*t) ≤ -s/8-countLog q b h-(ε*m+B/(2*m)) := by
  have hb := hm.trans_le hmb
  have ht' := mul_le_mul_of_nonneg_right (SparseError.log_six_ratio_sub_two hm hmb) ht
  have hfrac : B/(3*m)+B/(2*m) ≤ B/b := by
    field_simp
    nlinarith only [mul_nonneg hB (show 0 ≤ 6*m-5*b by linarith)]
  unfold SparseError.error at he
  unfold countLog
  have hsplit : 2*B/m/6 = B/(3*m) := by ring
  have hs' : s/6 ≤ t/6+h^2/3+B/(3*m) := by
    calc
      _ ≤ (t+2*h^2+2*B/m)/6 := by linarith only [hs]
      _ = _ := by ring
  linear_combination he + ht' + hs' + hfrac

theorem highRows_le (f : Cochain n G) (H : Finset (Fin n)) (hm : 0 < (lowVertices H).card) :
    let g := restrictTo f (lowVertices H)
    (∏ i : Fin H.card, ∏ u : Fin (lowVertices H).card,
      pairWeight f (orderedVertices H i) (orderedVertices (lowVertices H) u)) ≤
    rowLikelihood (crossLabels f H) * Real.exp (2*H.card*Real.sqrt
      ((Fintype.card G : ℝ)*((lowVertices H).card*(H.card : ℝ)+2*g.supportCard))) := by
  dsimp only
  have hp := Finset.prod_le_prod₀
    (s := (Finset.univ : Finset (Fin H.card)))
    (fun i _ => Finset.prod_nonneg (fun u _ => (pairWeight_pos f
      (show 0 < n by have := card_high_add_low H; omega) _ _).le))
    (fun i _ => high_row_product_le f H hm i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_nat_mul] at hp
  convert hp using 2 <;> first | rfl | congr 1 <;> ring

/-- A pointwise domination by a normalized forest term. Its exponential factor
pays for the high-set, internal-label, and empirical row counts. -/
theorem weight_envelope (f : Cochain (n+1) G) (hr : Cochain.RowMinimal f) (τ ε δ : ℝ)
    (H : Finset (Fin (n+1))) (hH : H = highVertices f τ)
    (hm5 : 5*((n : ℝ)+1)/6 ≤ (lowVertices H).card)
    (hd : ((supportGraph (restrictTo f (lowVertices H))).maxDegree : ℝ) ≤ δ*(lowVertices H).card)
    (he : SparseError.error (Fintype.card G) ε τ ((n : ℝ)+1) f.supportCard H.card (lowVertices H).card
      (restrictTo f (lowVertices H)).supportCard ≤ (f.supportCard : ℝ)/24) :
    let x := crossLabels f H
    let g := restrictTo f (lowVertices H)
    weight f ≤ (forestTerm δ x g * rowLikelihood x) * Real.exp (-(f.supportCard : ℝ)/8 -
      countLog (Fintype.card G) ((n : ℝ)+1) H.card - forestLog ε x) := by
  let b : ℝ := (n : ℝ)+1
  let m : ℝ := (lowVertices H).card
  let h : ℝ := H.card
  let q : ℝ := Fintype.card G
  let g := restrictTo f (lowVertices H)
  let t := g.supportCard
  let x := crossLabels f H
  let B := crossMass x
  let D := perturbedDet g (rowDiagonal x)
  let R := 2*h*Real.sqrt (q*(m*h+2*t))
  let Z := -2*(t : ℝ)-B/b+(3*h/b+4*τ)*t
  have hb : 0 < b := by dsimp [b]; positivity
  have hm : 0 < m := by change 5*b/6 ≤ m at hm5; linarith
  have hm' : 0 < (lowVertices H).card := Nat.cast_pos.mp hm
  have hmb : m ≤ b := by
    have hc := card_high_add_low H
    dsimp [m,b]
    exact_mod_cast (show (lowVertices H).card ≤ n+1 by omega)
  have hD : 0 ≤ D := perturbedDet_nonneg _ _ (rowDiagonal_nonneg _)
  have hW := weight_le_low_det f H
  dsimp only at hW
  rw [boundaryDiagonal_eq_rowDiagonal] at hW
  have hrows := highRows_le f H hm'
  have hz := lowZeroProduct_le f τ (by omega)
  rw [← hH] at hz
  simp only [Nat.cast_add,Nat.cast_one] at hz
  change lowZeroProduct f H ≤ Real.exp Z at hz
  change _ ≤ rowLikelihood x * Real.exp R at hrows
  have hprod := mul_le_mul hrows hz (lowZeroProduct_nonneg f H (by omega))
    (mul_nonneg (rowLikelihood_nonneg _) (Real.exp_pos _).le)
  have hstep := hW.trans (mul_le_mul_of_nonneg_left hprod (div_nonneg hD (pow_nonneg hb.le t)))
  have hex := exponent_bound (q := q) (s := f.supportCard) (t := t) (h := h) (B := B) hm hmb hm5
    (Finset.sum_nonneg (fun e _ => crossMismatch_nonneg x e)) (by positivity)
    (supportCard_le_low_and_cross f hr H hm') he
  have hratio : (6*m/b)^t = Real.exp ((t : ℝ)*Real.log (6*m/b)) := by
    rw [Real.exp_nat_mul,Real.exp_log (div_pos (by positivity) hb)]
  have hfactor : D/b^t = (D/(6*m)^t) * (6*m/b)^t := by rw [div_pow]; field_simp
  dsimp only
  rw [forestTerm, if_pos hd]
  change weight f ≤ (D/(6*m)^t * rowLikelihood x) * Real.exp (-(f.supportCard : ℝ)/8 -
    countLog q b h - (ε*m+B/(2*m)))
  calc
    _ ≤ D/b^t * ((rowLikelihood x * Real.exp R) * Real.exp Z) := hstep
    _ = (D/(6*m)^t * rowLikelihood x) * Real.exp ((t : ℝ)*Real.log (6*m/b)+R+Z) := by
      rw [hfactor,hratio, Real.exp_add ((t : ℝ)*Real.log (6*m/b)+R),Real.exp_add ((t : ℝ)*Real.log (6*m/b))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
      (mul_nonneg (div_nonneg hD (by positivity)) (rowLikelihood_nonneg _))

end Hypertrees.SparseHighLow
