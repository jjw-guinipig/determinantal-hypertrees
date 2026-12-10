import Hypertrees.SparseFixedSize

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
namespace Hypertrees.SupportPlacement

open SparseHighLow CochainRealized
variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem scaled_row_bound {M K : ℕ} (hM : 1 ≤ M) {ρ : ℝ} (hρ : 0 < ρ)
    (hdec : ∀ n s : ℕ, K ≤ n+1 → 1 ≤ s → (n : ℝ)+1 ≤ M*s → (s : ℝ) ≤ ρ*((n : ℝ)+1)^2 →
      rowWeight G s n ≤ Real.exp (-(s : ℝ)/8)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s → rowWeight G s (M*s-1) ≤ C*Real.exp (-(s : ℝ)/8) := by
  obtain ⟨L,hL⟩ := exists_nat_ge (max (K : ℝ) (1/ρ))
  let a := fun s : ℕ => rowWeight G s (M*s-1)*Real.exp ((s : ℝ)/8)
  let C := 1+∑ s ∈ Finset.range L, a s
  have ha (s : ℕ) : 0 ≤ a s := mul_nonneg (rowWeight_nonneg _ _) (Real.exp_pos _).le
  have hC : 1 ≤ C := by dsimp only [C]; linarith [Finset.sum_nonneg (s := Finset.range L) (fun s _ => ha s)]
  refine ⟨C,hC,?_⟩
  intro s hs
  by_cases hLs : L ≤ s
  · have hsM : s ≤ M*s := by simpa using Nat.mul_le_mul_right s hM
    have hpos : 1 ≤ M*s := hs.trans hsM
    have he : (M*s-1)+1=M*s := by omega
    have heR : ((M*s-1 : ℕ) : ℝ)+1 = (M : ℝ)*s := by exact_mod_cast he
    have hKM : K ≤ M*s := by
      have hkL : (K : ℝ) ≤ L := (le_max_left _ _).trans hL
      exact ((Nat.cast_le.mp hkL).trans hLs).trans hsM
    have hrec : 1/ρ ≤ (M : ℝ)*s :=
      ((le_max_right _ _).trans hL).trans (by exact_mod_cast hLs.trans hsM)
    have hscale := (div_le_iff₀ hρ).mp hrec
    have hsmall : (s : ℝ) ≤ ρ*((M : ℝ)*s)^2 := by
      have hnon : 0 ≤ (M : ℝ)*s := by positivity
      have hsR : (s : ℝ) ≤ (M : ℝ)*s := by exact_mod_cast hsM
      nlinarith only [hsR,mul_nonneg hnon (sub_nonneg.mpr hscale)]
    have hd := hdec (M*s-1) s (by rwa [he]) hs heR.le (by rwa [heR])
    exact hd.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC)
  · have hm := Finset.single_le_sum (f := a) (fun s _ => ha s) (Finset.mem_range.mpr (lt_of_not_ge hLs))
    have hle : a s ≤ C := by dsimp [C]; linarith
    rw [show -(s : ℝ)/8 = -((s : ℝ)/8) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr hle

/-- Uniform support-size estimate, including bounded placements. -/
theorem exists_supportMass_quadratic (hodd : Odd (Fintype.card G)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (s : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2 →
      supportMass s n G ≤ C * min 1 (((s : ℝ)/(n+1 : ℕ))^2)*Real.exp (-(1/16 : ℝ)*s) := by
  let q := Fintype.card G
  let M := 512+256*q
  have hM8 : 8 ≤ M := by dsimp [M]; omega
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨η,hη,K,hdec⟩ := exists_rowWeight_decay (G := G) hodd hM
  obtain ⟨C,hC,hscaled⟩ := scaled_row_bound (G := G) (M := M) (by omega) hη hdec
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  let ρ := min η (1/(8*(q : ℝ)^2))
  have hρ : 0 < ρ := lt_min hη (div_pos zero_lt_one (by dsimp [q]; positivity))
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  refine ⟨ρ,hρ,C*(M:ℝ)^2,mul_pos (by linarith) (pow_pos hM 2),?_⟩
  filter_upwards [eventually_ge_atTop (max K M)] with n hn
  intro s hs hsmall
  let N : ℝ := (n : ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hKN : K ≤ n+1 := by omega
  have hMN : (M : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show M ≤ n+1 by omega)
  simp only [Nat.cast_add,Nat.cast_one] at hsmall ⊢
  change (s : ℝ) ≤ ρ*N^2 at hsmall
  have hcut : (s : ℝ) ≤ N^2/(8*(q : ℝ)^2) := by
    apply hsmall.trans
    have h := mul_le_mul_of_nonneg_right (min_le_right η (1/(8*(q : ℝ)^2))) (sq_nonneg N)
    convert h using 1 <;> ring
  have hP := supportMass_le_rowWeight (G := G) s n hcut
  change supportMass s n G ≤ Real.exp (8*(q : ℝ)*s/N)*rowWeight G s n at hP
  have hbudget : 8*(q : ℝ)+18 ≤ (M : ℝ)/16 := by
    dsimp [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hloss : 8*(q : ℝ)*s/N + 18*(s : ℝ)/(M : ℝ) ≤ (s : ℝ)/16 := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 8*(q : ℝ)*s by positivity) hM hMN
    have h2 : (8*(q : ℝ)*s+18*s)/(M : ℝ) ≤ (s : ℝ)/16 := by
      apply (div_le_iff₀ hM).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hbudget hsR.le]
    linarith only [h1,h2, add_div (8*(q : ℝ)*s) (18*s) (M : ℝ)]
  by_cases hfit : n+1 ≤ M*s
  · have hfitR : N ≤ (M : ℝ)*s := by dsimp [N]; exact_mod_cast hfit
    have hsmall' := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left η _) (sq_nonneg N))
    have hW := hdec n s hKN hs hfitR hsmall'
    have hcoef : 1 ≤ (C*(M:ℝ)^2) * min 1 (((s : ℝ)/N)^2) := by
      have h1 : 1 ≤ ((M : ℝ)*s)/N := (one_le_div hN).mpr hfitR
      rcases le_total (1:ℝ) (((s:ℝ)/N)^2) with h | h
      · rw [min_eq_left h, mul_one]
        exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hM1)
      · rw [min_eq_right h]
        have hsq : 1 ≤ (((M : ℝ)*s)/N)^2 := one_le_pow₀ h1
        have hx := one_le_mul_of_one_le_of_one_le hC hsq
        convert hx using 1 <;> ring
    have hE : 8*(q : ℝ)*s/N+(-(s : ℝ)/8) ≤ -(1/16 : ℝ)*s := by
      linarith only [hloss, div_nonneg (show 0 ≤ 18*(s : ℝ) by positivity) hM.le]
    calc
      _ ≤ _ := hP
      _ ≤ Real.exp (8*(q : ℝ)*s/N)*Real.exp (-(s : ℝ)/8) := mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
      _ ≤ Real.exp (-(1/16 : ℝ)*s) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hE
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hcoef
  · let b := M*s-1
    have hBs : 8*s ≤ M*s := Nat.mul_le_mul_right _ hM8
    have he : b+1=M*s := by dsimp [b]; omega
    have heR : (b : ℝ)+1=(M : ℝ)*s := by exact_mod_cast he
    have hpad := rowWeight_placement_two (G := G) hodd (n := n) (b := b) hs (by omega) (by omega)
    rw [heR] at hpad
    have hratio : 18*(s : ℝ)^2/((M : ℝ)*s)=18*s/M := by field_simp
    rw [hratio] at hpad
    have hC0 : 0 ≤ C := by linarith
    have hf := le_trans hpad (mul_le_mul_of_nonneg_left (hscaled s hs) (by positivity))
    have he' := hP.trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
    have hsM : s ≤ M*s := by simpa using Nat.mul_le_mul_right s (show 1 ≤ M by omega)
    have hsN : (s : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show s ≤ n+1 by omega)
    have hfrac : 0 ≤ (s:ℝ)/N := div_nonneg hsR.le hN.le
    have hfrac1 : (s:ℝ)/N ≤ 1 := (div_le_one hN).mpr hsN
    have hmin : min 1 (((s:ℝ)/N)^2) = ((s:ℝ)/N)^2 := min_eq_right (by
      nlinarith only [mul_nonneg hfrac (sub_nonneg.mpr hfrac1), hfrac1])
    change supportMass s n G ≤ C*(M:ℝ)^2 * min 1 (((s:ℝ)/N)^2) * Real.exp (-(1/16:ℝ)*s)
    rw [hmin]
    calc
      _ ≤ _ := he'
      _ = (C*(M:ℝ)^2)*(((s : ℝ)/N)^2) * Real.exp (8*(q : ℝ)*s/N+18*s/M+(-(s : ℝ)/8)) := by
        dsimp only [N]; simp only [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hloss]))
        (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (sq_nonneg _))

/-- Compatibility with the qualitative small-support summation used by the old endpoints. -/
theorem exists_supportMass_decay (hodd : Odd (Fintype.card G)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (s : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2 →
      supportMass s n G ≤ C*((s : ℝ)/(n+1 : ℕ))*Real.exp (-(1/16 : ℝ)*s) := by
  obtain ⟨ρ,hρ,C,hC,h⟩ := exists_supportMass_quadratic (G := G) hodd
  refine ⟨ρ,hρ,C,hC.le,?_⟩
  filter_upwards [h] with n hn
  intro s hs hcut
  apply (hn s hs hcut).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hC.le
  let x := (s:ℝ)/(n+1:ℕ)
  change min 1 (x^2) ≤ x
  by_cases hx : 1 ≤ x
  · exact (min_le_left _ _).trans hx
  · have h0 : 0 ≤ x := by dsimp [x]; positivity
    exact (min_le_right _ _).trans (by nlinarith [mul_nonneg h0 (sub_nonneg.mpr (le_of_not_ge hx))])

theorem positiveSmallMass_tendsto (hodd : Odd (Fintype.card G)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (fun n => positiveSmallMass ρ n G) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,C,hC,h⟩ := exists_supportMass_decay hodd
  exact ⟨ρ,hρ,positiveSmallMass_tendsto_of_supportMass (by norm_num : 0 < (1/16 : ℝ)) hC G h⟩

end Hypertrees.SupportPlacement
