import Hypertrees.WeightedPlacement

open scoped BigOperators Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Hypertrees.SupportPlacement

open SupportProjection SupportGram
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem rowWeight_upper {s n : ℕ} (hs : (s : ℝ) ≤ ((n : ℝ)+1)/8) :
    rowWeight G s n ≤ (((n : ℝ)+1)⁻¹ ^ s * Real.exp (-2*(s : ℝ)+8*s^2/((n : ℝ)+1))) *
      gramSum G s (n+1) := by
  unfold rowWeight gramSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  by_cases h : Cochain.supportCard f = s ∧ Cochain.RowMinimal f
  · simp only [h,ite_true,gramAt,h.1]
    rw [weight_eq_exp_paddingError, h.1]
    have he := (abs_le.mp (paddingError_abs_le f (by rwa [h.1]))).2
    rw [h.1] at he
    have hle : Real.exp (-2*(s : ℝ) + paddingError f) ≤ Real.exp (-2*(s : ℝ)+8*s^2/((n : ℝ)+1)) :=
      Real.exp_le_exp.mpr (by linarith only [he])
    have hnn : 0 ≤ ((n : ℝ)+1)⁻¹ ^ s * (gram f).det :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) _) (gram_det_nonneg f)
    calc
      _ ≤ ((((n : ℝ)+1)⁻¹ ^ s) * (gram f).det) * Real.exp (-2*(s : ℝ)+8*s^2/((n : ℝ)+1)) := mul_le_mul_of_nonneg_left hle hnn
      _ = _ := by ring
  · rw [if_neg h]; exact mul_nonneg (by positivity) (gramAt_nonneg s f)

theorem rowWeight_lower {s n : ℕ} (hs : (s : ℝ) ≤ ((n : ℝ)+1)/8) (ht : 2*s ≤ n) :
    (((n : ℝ)+1)⁻¹ ^ s * Real.exp (-2*(s : ℝ)-8*s^2/((n : ℝ)+1))) *
      gramSum G s (n+1) ≤ rowWeight G s n := by
  unfold rowWeight gramSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  by_cases h : Cochain.supportCard f = s
  · have hr := rowMinimal_of_two_support_le f (by simpa only [h, Nat.add_sub_cancel] using ht)
    simp only [gramAt,h,hr,and_self,ite_true]
    rw [weight_eq_exp_paddingError,h]
    have he := (abs_le.mp (paddingError_abs_le f (by rwa [h]))).1
    rw [h] at he
    calc
      _ = (((n : ℝ)+1)⁻¹ ^ s * (gram f).det) * Real.exp (-2*(s : ℝ)-8*s^2/((n : ℝ)+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (mul_nonneg (by positivity) (gram_det_nonneg _))
  · simp [gramAt,h]

private theorem rowWeight_placement_with_gap {n b s d : ℕ}
    (hd : d ≤ s) (hbn : b ≤ n) (hsmall : 8*s ≤ b+1)
    (hp : ((b+1).choose (s-d) : ℝ) * gramSum G s (n+1) ≤
      ((n+1).choose (s-d) : ℝ) * gramSum G s (b+1)) :
    rowWeight G s n ≤ (((b : ℝ)+1)/((n : ℝ)+1))^d *
      Real.exp (18*(s : ℝ)^2/((b : ℝ)+1)) * rowWeight G s b := by
  let N : ℝ := (n : ℝ)+1
  let B : ℝ := (b : ℝ)+1
  let v := s-d
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBN : B ≤ N := by dsimp [B,N]; exact_mod_cast Nat.succ_le_succ hbn
  have hb8 : 8*(s : ℝ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
  have hnv : v+d=s := by dsimp [v]; omega
  have hv : 2*v ≤ b+1 := by dsimp [v]; omega
  have hc := choose_le_exp_ratio (n := n+1) (b := b+1) (v := v) (by omega) hv
  simp only [Nat.cast_add,Nat.cast_one] at hc
  change _ ≤ (N/B)^v * Real.exp (2*(v : ℝ)^2/B) * _ at hc
  have hbc : 0 < ((b+1).choose v : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hg : gramSum G s (n+1) ≤ ((N/B)^v * Real.exp (2*(v : ℝ)^2/B)) * gramSum G s (b+1) := by
    apply le_of_mul_le_mul_left _ hbc
    calc
      _ ≤ _ := hp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (gramSum_nonneg s (b+1))
      _ = _ := by ring
  have hu := rowWeight_upper (G := G) (n := n) (s := s) (by change _ ≤ N/8; linarith)
  have hl := rowWeight_lower (G := G) (n := b) (s := s) (by change _ ≤ B/8; linarith) (by omega)
  have hpow : N⁻¹ ^ s * (N/B)^v = (B/N)^d * B⁻¹ ^ s := by
    have hn : N ≠ 0 := hN.ne'
    have hb : B ≠ 0 := hB.ne'
    rw [← hnv]
    simp only [pow_add, div_pow, inv_pow]
    field_simp <;> ring
  have her : 2*(v : ℝ)^2/B ≤ 2*(s : ℝ)^2/B := by
    apply div_le_div_of_nonneg_right _ hB.le
    have hv' : (v : ℝ) ≤ s := by exact_mod_cast (show v ≤ s by omega)
    nlinarith [sq_nonneg ((s : ℝ)-v), mul_nonneg (sub_nonneg.mpr hv') (show (0 : ℝ) ≤ v by positivity)]
  have hfrac := div_le_div_of_nonneg_left (show 0 ≤ 8*(s : ℝ)^2 by positivity) hB hBN
  have hE : (-2*(s : ℝ)+8*s^2/N)+(2*(v : ℝ)^2/B) ≤ 18*s^2/B+(-2*s-8*s^2/B) := by
    linear_combination hfrac + her
  calc
    _ ≤ _ := hu
    _ ≤ (N⁻¹^s*Real.exp (-2*(s : ℝ)+8*s^2/N))*
        (((N/B)^v*Real.exp (2*(v : ℝ)^2/B))*gramSum G s (b+1)) :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hN.le) _) (Real.exp_pos _).le)
    _ = ((B/N)^d*B⁻¹^s)*Real.exp ((-2*(s : ℝ)+8*s^2/N)+2*(v : ℝ)^2/B)*gramSum G s (b+1) := by
      rw [← hpow,Real.exp_add (-2*(s : ℝ)+8*s^2/N)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE)
      (mul_nonneg (pow_nonneg (div_nonneg hB.le hN.le) d) (pow_nonneg (inv_nonneg.mpr hB.le) _))) (gramSum_nonneg s (b+1))
    _ = ((B/N)^d*Real.exp (18*(s : ℝ)^2/B))*
        ((B⁻¹^s*Real.exp (-2*(s : ℝ)-8*s^2/B))*gramSum G s (b+1)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (mul_nonneg (pow_nonneg (div_nonneg hB.le hN.le) d) (Real.exp_pos _).le)

/-- The historical one-power estimate. -/
theorem rowWeight_placement (hodd : Odd (Fintype.card G)) {n b s : ℕ}
    (hs : 0 < s) (hbn : b ≤ n) (hsmall : 8*s ≤ b+1) :
    rowWeight G s n ≤ (((b : ℝ)+1)/((n : ℝ)+1)) *
      Real.exp (18*(s : ℝ)^2/((b : ℝ)+1)) * rowWeight G s b := by
  simpa only [pow_one] using rowWeight_placement_with_gap (G := G) (n := n) (b := b)
    (d := 1) hs hbn hsmall (gramSum_placement hodd hs (by omega) (by omega))

/-- The quadratic placement factor, including single-edge supports. -/
theorem rowWeight_placement_two (hodd : Odd (Fintype.card G)) {n b s : ℕ}
    (hs : 0 < s) (hbn : b ≤ n) (hsmall : 8*s ≤ b+1) :
    rowWeight G s n ≤ (((b : ℝ)+1)/((n : ℝ)+1))^2 *
      Real.exp (18*(s : ℝ)^2/((b : ℝ)+1)) * rowWeight G s b := by
  by_cases htwo : 2 ≤ s
  · exact rowWeight_placement_with_gap htwo hbn hsmall
      (gramSum_placement_two hodd hs (by omega) (by omega))
  · have hone : s = 1 := by omega
    subst s
    have h8 : (8:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 8 ≤ n+1 by omega)
    have hu := rowWeight_upper (G := G) (n := n) (s := 1) (by push_cast; linarith)
    rw [gramSum_one_zero hodd, mul_zero] at hu
    exact hu.trans (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (rowWeight_nonneg _ _))

end Hypertrees.SupportPlacement
