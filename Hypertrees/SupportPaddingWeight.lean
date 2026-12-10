import Hypertrees.SupportPaddingCounts
import Hypertrees.RealSpectralDeterminant

/-!
# The padding estimate with an explicit remainder

The zero-edge product is `exp(-2s + error)`, where the actual logarithmic
remainder has absolute value at most `8 s²/N` for `s ≤ N/8`.
-/

open scoped BigOperators Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SupportProjection

variable {n : ℕ} {G : Type*} [AddCommGroup G]

theorem log_one_sub_bounds {x : ℝ} (_hx : 0 ≤ x) (hxsmall : x ≤ 1/4) :
    -x - 2*x^2 ≤ Real.log (1-x) ∧ Real.log (1-x) ≤ -x := by
  have hpos : 0 < 1-x := by linarith
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos hpos)
    apply le_of_mul_le_mul_right _ hpos
    have he : (1-(1-x)⁻¹)*(1-x) = -x := by field_simp; ring
    rw [he]
    have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)
    nlinarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

/-- The actual sum of logarithms of the zero-edge factors. -/
def zeroLogSum (f : Cochain (n+1) G) : ℝ :=
  ∑ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0},
    Real.log (((BoundaryMatrices.triangleDegree (CochainClass.mk f).allowedTriangles e.val : ℝ)+2) /
      ((n : ℝ)+1))

/-- The error after extracting the first-order exponent `-2s`. -/
def paddingError (f : Cochain (n+1) G) : ℝ :=
  zeroLogSum f + 2*(Cochain.supportCard f : ℝ)

theorem zeroFactor_eq_one_sub (f : Cochain (n+1) G)
    (e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0}) :
    ((BoundaryMatrices.triangleDegree (CochainClass.mk f).allowedTriangles e.val : ℝ)+2) /
      ((n : ℝ)+1) =
        1 - pairDifference f e.val.val.1 e.val.val.2 / ((n : ℝ)+1) := by
  rw [pairDifference_eq_degree_defect f e.val e.property, sub_div,
    div_self (by positivity : (n : ℝ)+1 ≠ 0)]

theorem sum_pairDifference_sq_le (f : Cochain (n+1) G) :
    (∑ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0},
      pairDifference f e.val.val.1 e.val.val.2 ^ 2) ≤
        4 * ((n : ℝ)+1) * (Cochain.supportCard f : ℝ)^2 := by
  have h := Finset.sum_le_sum (fun (e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0})
      (_ : e ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (pairDifference_le_two_support f e.val.val.1 e.val.val.2)
      (pairDifference_nonneg f e.val.val.1 e.val.val.2))
  simp only [← pow_two, ← Finset.mul_sum] at h
  have hd := mul_le_mul_of_nonneg_left (zeroDefectSum_le f)
    (show 0 ≤ 2*(Cochain.supportCard f : ℝ) by positivity)
  simp only [Nat.cast_add, Nat.cast_one] at hd
  change _ ≤ 2*(Cochain.supportCard f : ℝ)*zeroDefectSum f at h
  nlinarith

theorem zeroLogSum_bounds (f : Cochain (n+1) G)
    (hs : (Cochain.supportCard f : ℝ) ≤ ((n : ℝ)+1)/8) :
    -2*(Cochain.supportCard f : ℝ) -
        8*(Cochain.supportCard f : ℝ)^2/((n : ℝ)+1) ≤ zeroLogSum f ∧
      zeroLogSum f ≤ -2*(Cochain.supportCard f : ℝ) +
        4*(Cochain.supportCard f : ℝ)^2/((n : ℝ)+1) := by
  let N : ℝ := (n : ℝ)+1
  let s : ℝ := Cochain.supportCard f
  have hN : 0 < N := by positivity
  have hcell (e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0}) :=
    log_one_sub_bounds
      (div_nonneg (pairDifference_nonneg f e.val.val.1 e.val.val.2) hN.le)
      (show pairDifference f e.val.val.1 e.val.val.2/N ≤ 1/4 by
        apply (div_le_iff₀ hN).mpr
        have hb := pairDifference_le_two_support f e.val.val.1 e.val.val.2
        change s ≤ N/8 at hs
        change _ ≤ 2*s at hb
        linarith)
  have hlow := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => (hcell e).1)
  have hupp := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => (hcell e).2)
  have hlog : (∑ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0},
      Real.log (1-pairDifference f e.val.val.1 e.val.val.2/N)) = zeroLogSum f := by
    unfold zeroLogSum
    apply Finset.sum_congr rfl
    intro e _
    rw [zeroFactor_eq_one_sub]
  rw [hlog] at hlow hupp
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, div_pow] at hlow hupp
  have hDupper : zeroDefectSum f/N ≤ 2*s := by
    apply (div_le_iff₀ hN).mpr
    have h := zeroDefectSum_le f
    simp only [Nat.cast_add, Nat.cast_one] at h
    change _ ≤ 2*N*s at h
    nlinarith
  have hDlower : 2*s-4*s^2/N ≤ zeroDefectSum f/N := by
    apply (le_div_iff₀ hN).mpr
    have h := zeroDefectSum_ge f
    simp only [Nat.cast_add, Nat.cast_one] at h
    change 2*N*s-4*s^2 ≤ _ at h
    field_simp
    nlinarith
  have hQ : (∑ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0},
      pairDifference f e.val.val.1 e.val.val.2^2) / N^2 ≤ 4*s^2/N := by
    apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
    have h := sum_pairDifference_sq_le f
    change _ ≤ 4*N*s^2 at h
    field_simp
    nlinarith
  change -2*s-8*s^2/N ≤ zeroLogSum f ∧ zeroLogSum f ≤ -2*s+4*s^2/N
  change -(zeroDefectSum f/N) -
    2*((∑ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0},
      pairDifference f e.val.val.1 e.val.val.2^2)/N^2) ≤ zeroLogSum f at hlow
  change zeroLogSum f ≤ -(zeroDefectSum f/N) at hupp
  constructor
  · calc
      -2*s-8*s^2/N = -2*s-2*(4*s^2/N) := by ring
      _ ≤ -(zeroDefectSum f/N) -
          2*((∑ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0},
            pairDifference f e.val.val.1 e.val.val.2^2)/N^2) := by linarith
      _ ≤ zeroLogSum f := hlow
  · linarith

theorem paddingError_abs_le (f : Cochain (n+1) G)
    (hs : (Cochain.supportCard f : ℝ) ≤ ((n : ℝ)+1)/8) :
    |paddingError f| ≤ 8*(Cochain.supportCard f : ℝ)^2/((n : ℝ)+1) := by
  obtain ⟨hl,hu⟩ := zeroLogSum_bounds f hs
  unfold paddingError
  rw [abs_le]
  constructor
  · linarith
  · have h : 4*(Cochain.supportCard f : ℝ)^2/((n : ℝ)+1) ≤
        8*(Cochain.supportCard f : ℝ)^2/((n : ℝ)+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (Cochain.supportCard f : ℝ)]
    linarith

theorem weight_eq_exp_paddingError (f : Cochain (n+1) G) :
    weight f = ((n : ℝ)+1)⁻¹ ^ Cochain.supportCard f * (SupportGram.gram f).det *
      Real.exp (-2*(Cochain.supportCard f : ℝ) + paddingError f) := by
  have he : -2*(Cochain.supportCard f : ℝ)+paddingError f = zeroLogSum f := by
    unfold paddingError
    ring
  rw [he, zeroLogSum, Real.exp_sum]
  unfold weight
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  exact (Real.exp_log (by positivity)).symm

end Hypertrees.SupportProjection
