import Hypertrees.SparseRowTypes
import Mathlib.Analysis.Real.Sqrt

/-! Row logarithmic losses, with an explicit harmless factor two. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.SparseRowTypes

theorem log_one_add_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1+y) ≤ 2*Real.sqrt y := by
  have h1 : 0 < 1+y := by linarith
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1)
  rw [Real.log_sqrt h1.le] at hs
  have hsq := Real.sq_sqrt hy
  have hsq1 := Real.sq_sqrt h1.le
  have hsn := Real.sqrt_nonneg y
  have hsn1 := Real.sqrt_nonneg (1+y)
  have hb : Real.sqrt (1+y) ≤ 1+Real.sqrt y := by nlinarith
  linarith

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]

theorem labelCount_sample_pos (x : Fin m → G) (i : Fin m) : 0 < labelCount x (x i) := by
  apply Finset.card_pos.mpr
  exact ⟨i,by simp [labelCount]⟩

theorem sum_sampled (x : Fin m → G) (w : G → ℝ) :
    (∑ i : Fin m, w (x i)) = ∑ c : G, (labelCount x c : ℝ)*w c := by
  have hc (c : G) : (labelCount x c : ℝ)*w c =
      ∑ i : Fin m, if x i=c then w c else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const]
    simp only [labelCount,nsmul_eq_mul]
  simp_rw [hc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem sum_inv_sampled_count_le (x : Fin m → G) :
    (∑ i : Fin m, (labelCount x (x i) : ℝ)⁻¹) ≤ Fintype.card G := by
  rw [sum_sampled x (fun c => (labelCount x c : ℝ)⁻¹)]
  calc
    _ ≤ ∑ _ : G, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      by_cases h : labelCount x c=0
      · simp [h]
      · rw [mul_inv_cancel₀ (by exact_mod_cast h)]
    _ = _ := by simp

theorem sum_sqrt_div_count_le (x : Fin m → G) (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin m, Real.sqrt (a i/(labelCount x (x i) : ℝ))) ≤
      Real.sqrt ((Fintype.card G : ℝ)*(∑ i : Fin m, a i)) := by
  have hCS := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin m)) ha
    (fun i => inv_nonneg.mpr (Nat.cast_nonneg (labelCount x (x i))))
  simp_rw [← Real.sqrt_mul (ha _),← div_eq_mul_inv] at hCS
  calc
    _ ≤ Real.sqrt (∑ i : Fin m, a i)*
        Real.sqrt (∑ i : Fin m, (labelCount x (x i) : ℝ)⁻¹) := hCS
    _ ≤ Real.sqrt (∑ i : Fin m, a i)*Real.sqrt (Fintype.card G) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_inv_sampled_count_le x))
        (Real.sqrt_nonneg _)
    _ = _ := by rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => ha i),mul_comm]

/-- The row estimate used after the actual triangle-count upper bound.
Here `v i` is `t_{iu}+2` and `d i` is the low support degree. -/
theorem row_log_loss_le (x : Fin m → G) (hm : 0 < m)
    (h b : ℝ) (hh : 0 ≤ h) (hmb : (m : ℝ) ≤ b)
    (d v : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) (hv : ∀ i, 0 < v i)
    (hbound : ∀ i, v i ≤ (labelCount x (x i) : ℝ)+h+d i) :
    (∑ i : Fin m, Real.log (v i/(b*frequency x (x i)))) ≤
      2*Real.sqrt ((Fintype.card G : ℝ)*((m : ℝ)*h+∑ i : Fin m, d i)) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpoint (i : Fin m) : Real.log (v i/(b*frequency x (x i))) ≤
      2*Real.sqrt ((h+d i)/(labelCount x (x i) : ℝ)) := by
    have hc : (0 : ℝ) < labelCount x (x i) := Nat.cast_pos.mpr (labelCount_sample_pos x i)
    have hf : 0 < frequency x (x i) := div_pos hc hmR
    have hb : 0 < b := hmR.trans_le hmb
    have hden : (labelCount x (x i) : ℝ) ≤ b*frequency x (x i) := by
      calc
        _ = (m : ℝ)*frequency x (x i) := by unfold frequency; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hmb hf.le
    have hratio : v i/(b*frequency x (x i)) ≤
        1+(h+d i)/(labelCount x (x i) : ℝ) := by
      calc
        _ ≤ v i/(labelCount x (x i) : ℝ) := div_le_div_of_nonneg_left (hv i).le hc hden
        _ ≤ ((labelCount x (x i) : ℝ)+h+d i)/(labelCount x (x i) : ℝ) :=
          div_le_div_of_nonneg_right (hbound i) hc.le
        _ = _ := by field_simp; ring
    calc
      _ ≤ Real.log (1+(h+d i)/(labelCount x (x i) : ℝ)) :=
        Real.log_le_log (div_pos (hv i) (mul_pos hb hf)) hratio
      _ ≤ _ := log_one_add_le_two_sqrt (div_nonneg (add_nonneg hh (hd i)) hc.le)
  calc
    _ ≤ ∑ i : Fin m, 2*Real.sqrt ((h+d i)/(labelCount x (x i) : ℝ)) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = 2*(∑ i : Fin m, Real.sqrt ((h+d i)/(labelCount x (x i) : ℝ))) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 2*Real.sqrt ((Fintype.card G : ℝ)*(∑ i : Fin m, (h+d i))) :=
      mul_le_mul_of_nonneg_left (sum_sqrt_div_count_le x (fun i => h+d i)
        (fun i => add_nonneg hh (hd i))) (by norm_num)
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]

end Hypertrees.SparseRowTypes
