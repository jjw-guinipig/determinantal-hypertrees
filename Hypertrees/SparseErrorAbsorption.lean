import Hypertrees.SparseRowLog
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Uniform absorption of the high/low error terms in the sparse estimate. -/

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.SparseError

theorem square_high_bound {a ρ b s h : ℝ}
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hb : 0 < b) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hsmall : s ≤ ρ*b^2) (hhigh : b*h ≤ a*s) : h^2 ≤ a^2*ρ*s := by
  have hsq := pow_le_pow_left₀ (mul_nonneg hb.le hh) hhigh 2
  have hss := mul_le_mul_of_nonneg_right hsmall hs
  have hss' := mul_le_mul_of_nonneg_left hss (sq_nonneg a)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hb)).mp
  nlinarith only [hsq,hss']

theorem high_low_bound {a ρ b s h t : ℝ}
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hb : 0 < b) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hsmall : s ≤ ρ*b^2) (hhigh : b*h ≤ a*s) (ht : t ≤ s) :
    (h/b)*t ≤ a*ρ*s := by
  have hts := mul_le_mul_of_nonneg_left ht hh
  have hhss := mul_le_mul_of_nonneg_right hhigh hs
  have hss := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall hs) ha
  have hprod : (h*t)*b ≤ (a*ρ*s*b)*b := by
    have htprod := mul_le_mul_of_nonneg_right hts hb.le
    nlinarith only [htprod,hhss,hss]
  have hht := (mul_le_mul_iff_left₀ hb).mp hprod
  have hd := (div_le_iff₀ hb).mpr hht
  simpa only [div_mul_eq_mul_div] using hd

theorem high_sqrt_bound {q a ρ b s h m t : ℝ}
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hb : 0 < b)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hm : 0 ≤ m) (ht0 : 0 ≤ t)
    (hsmall : s ≤ ρ*b^2) (hhigh : b*h ≤ a*s) (hmb : m ≤ b) (ht : t ≤ s) :
    2*h*Real.sqrt (q*(m*h+2*t)) ≤
      (2*a*Real.sqrt (q*(a+2)))*Real.sqrt ρ*s := by
  have hh2 := square_high_bound ha hρ hb hs hh hsmall hhigh
  have hmh := (mul_le_mul_of_nonneg_right hmb hh).trans hhigh
  have hinner : m*h+2*t ≤ (a+2)*s := by nlinarith only [hmh,ht]
  have hX : q*(m*h+2*t) ≤ (q*(a+2))*s := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hinner hq
  have hX0 : 0 ≤ q*(m*h+2*t) := by positivity
  have hprod := mul_le_mul hh2 hX hX0 (by positivity : 0 ≤ a^2*ρ*s)
  have hK0 : 0 ≤ q*(a+2) := by positivity
  have hleft : 0 ≤ 2*h*Real.sqrt (q*(m*h+2*t)) := by positivity
  have hright : 0 ≤ (2*a*Real.sqrt (q*(a+2)))*Real.sqrt ρ*s := by positivity
  apply (sq_le_sq₀ hleft hright).mp
  calc
    _ = 4*(h^2*(q*(m*h+2*t))) := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hX0]
      ring
    _ ≤ 4*((a^2*ρ*s)*((q*(a+2))*s)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := by
      simp only [mul_pow,Real.sq_sqrt hK0,Real.sq_sqrt hρ]
      ring

theorem row_type_bound {q a M b s h : ℝ}
    (hq : 0 ≤ q) (hb : 0 < b) (hh : 0 ≤ h)
    (hhigh : b*h ≤ a*s) (hbs : b ≤ M*s) :
    ((q+1)*h+1)*Real.log (b+1) ≤
      ((q+1)*a+M)*(Real.log (b+1)/b)*s := by
  have hl : 0 ≤ Real.log (b+1) := Real.log_nonneg (by linarith)
  have hbnd : (q+1)*h+1 ≤ (((q+1)*a+M)*s)/b := by
    apply (le_div_iff₀ hb).mpr
    have hp := mul_le_mul_of_nonneg_left hhigh (show 0 ≤ q+1 by linarith)
    nlinarith only [hp,hbs]
  calc
    _ ≤ ((((q+1)*a+M)*s)/b)*Real.log (b+1) := mul_le_mul_of_nonneg_right hbnd hl
    _ = _ := by ring

def error (q ε τ b s h m t : ℝ) : ℝ :=
  (1/3+Real.log q)*h^2+ε*m+(3*h/b+4*τ)*t+
    2*h*Real.sqrt (q*(m*h+2*t))+((q+1)*h+1)*Real.log (b+1)

theorem error_le_coefficients {q a M ρ ε τ b s h m t : ℝ}
    (hq : 1 ≤ q) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hb : 0 < b) (hs : 0 ≤ s) (hh : 0 ≤ h) (hm : 0 ≤ m) (ht0 : 0 ≤ t)
    (hsmall : s ≤ ρ*b^2) (hhigh : b*h ≤ a*s) (hbs : b ≤ M*s)
    (hmb : m ≤ b) (ht : t ≤ s) :
    error q ε τ b s h m t ≤
      (((1/3+Real.log q)*a^2+3*a)*ρ +
        (2*a*Real.sqrt (q*(a+2)))*Real.sqrt ρ +
        ((q+1)*a+M)*(Real.log (b+1)/b)+ε*M+4*τ)*s := by
  have hc : 0 ≤ 1/3+Real.log q := by linarith [Real.log_nonneg hq]
  have hsquare := mul_le_mul_of_nonneg_left (square_high_bound ha hρ hb hs hh hsmall hhigh) hc
  have hmix := high_low_bound ha hρ hb hs hh hsmall hhigh ht
  have hsqrt := high_sqrt_bound (by linarith : 0 ≤ q) ha hρ hb hs hh hm ht0 hsmall hhigh hmb ht
  have hrow := row_type_bound (by linarith : 0 ≤ q) hb hh hhigh hbs
  have heps := mul_le_mul_of_nonneg_left (hmb.trans hbs) hε
  have htau := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*τ)
  unfold error
  have hmix' : (3*h/b)*t ≤ 3*(a*ρ*s) := by
    have hp := mul_le_mul_of_nonneg_left hmix (by norm_num : (0 : ℝ) ≤ 3)
    convert hp using 1 <;> ring
  nlinarith only [hsquare,hmix',hsqrt,hrow,heps,htau]

theorem log_six_lt : Real.log 6 < (11 : ℝ)/6 := by
  have ht := Real.sum_le_exp_of_nonneg (x := (11 : ℝ)/6) (by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

theorem log_six_ratio_sub_two {m b : ℝ} (hm : 0 < m) (hmb : m ≤ b) :
    Real.log (6*m/b)-2 ≤ -(1 : ℝ)/6 := by
  have hb := hm.trans_le hmb
  have hratio : 6*m/b ≤ (6 : ℝ) := (div_le_iff₀ hb).mpr (by linarith)
  have hl := Real.log_le_log (div_pos (by positivity) hb) hratio
  linarith [log_six_lt]

theorem tendsto_log_one_add_div :
    Tendsto (fun b : ℝ => Real.log (b+1)/b) atTop (𝓝 0) := by
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num : (1 : ℝ) ≠ 0)
  have hshift : Tendsto (fun b : ℝ => b+1) atTop atTop :=
    tendsto_atTop_mono (fun b => by change b ≤ b+1; linarith) tendsto_id
  simpa only [Function.comp_def,pow_one,one_mul,add_neg_cancel_right] using ht.comp hshift

theorem exists_small_coefficients {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b₀ : ℝ, 1 ≤ b₀ ∧
      ∀ b : ℝ, b₀ ≤ b →
        A*ρ+B*Real.sqrt ρ+C*(Real.log (b+1)/b) ≤ (1 : ℝ)/48 := by
  let u : ℝ := 1/(192*(A+1))
  let v : ℝ := 1/(192*(B+1))
  let ρ : ℝ := min u (v^2)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hρ : 0 < ρ := lt_min hu (sq_pos_of_pos hv)
  have hρu : ρ ≤ u := min_le_left _ _
  have hρv : ρ ≤ v^2 := min_le_right _ _
  have hAu : (A+1)*u=(1 : ℝ)/192 := by dsimp [u]; field_simp
  have hBv : (B+1)*v=(1 : ℝ)/192 := by dsimp [v]; field_simp
  have hAρ : A*ρ ≤ (1 : ℝ)/192 := by
    have h := mul_le_mul_of_nonneg_left hρu (show 0 ≤ A+1 by linarith)
    rw [hAu] at h
    nlinarith only [h,hρ]
  have hBρ : B*Real.sqrt ρ ≤ (1 : ℝ)/192 := by
    have hsqrt := (Real.sqrt_le_left hv.le).mpr hρv
    have h := mul_le_mul_of_nonneg_left hsqrt hB
    nlinarith only [h,hBv,hv]
  have hlimit := tendsto_log_one_add_div.const_mul C
  have hevent : ∀ᶠ b : ℝ in atTop, C*(Real.log (b+1)/b) < (1 : ℝ)/96 :=
    (tendsto_order.mp (by simpa only [mul_zero] using hlimit)).2 _ (by norm_num)
  obtain ⟨b₁,hb₁⟩ := eventually_atTop.mp hevent
  refine ⟨ρ,hρ,max 1 b₁,le_max_left _ _,?_⟩
  intro b hb
  have hC := hb₁ b ((le_max_right _ _).trans hb)
  linarith

/-- All high/low errors fit in `s/24` after one fixed choice of density and
size cutoffs. Every variable is the actual scalar appearing in the partition. -/
theorem error_absorption {q M ε τ : ℝ} (hq : 1 ≤ q) (hM : 0 < M)
    (hε : 0 ≤ ε) (hτ : 0 < τ) (hbudget : ε*M+4*τ ≤ (1 : ℝ)/48) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b₀ : ℝ, 1 ≤ b₀ ∧
      ∀ b s h m t : ℝ, b₀ ≤ b → 1 ≤ s → 0 ≤ h → 0 ≤ m → 0 ≤ t →
        b ≤ M*s → s ≤ ρ*b^2 → h ≤ 2*s/(τ*b) → m ≤ b → t ≤ s →
        error q ε τ b s h m t ≤ s/24 := by
  let a : ℝ := 2/τ
  let A : ℝ := (1/3+Real.log q)*a^2+3*a
  let B : ℝ := 2*a*Real.sqrt (q*(a+2))
  let C : ℝ := (q+1)*a+M
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ 1/3+Real.log q := by linarith [Real.log_nonneg hq]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨ρ,hρ,b₀,hb₀,hcoef⟩ := exists_small_coefficients (C := C) hA hB
  refine ⟨ρ,hρ,b₀,hb₀,?_⟩
  intro b s h m t hb hs hh hm ht0 hbs hsmall hhigh hmb ht
  have hbpos : 0 < b := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hbh : b*h ≤ a*s := by
    have hx := (le_div_iff₀ (mul_pos hτ hbpos)).mp hhigh
    have ht : b*h*τ ≤ 2*s := by nlinarith only [hx]
    have hy := (le_div_iff₀ hτ).mpr ht
    simpa only [a,div_mul_eq_mul_div] using hy
  have hmain := error_le_coefficients hq ha hρ.le hε hτ.le hbpos hs0 hh hm ht0
    hsmall hbh hbs hmb ht
  change error q ε τ b s h m t ≤
    (A*ρ+B*Real.sqrt ρ+C*(Real.log (b+1)/b)+ε*M+4*τ)*s at hmain
  have hc := hcoef b hb
  have hbnd : A*ρ+B*Real.sqrt ρ+C*(Real.log (b+1)/b)+ε*M+4*τ ≤ (1 : ℝ)/24 := by
    linarith
  calc
    _ ≤ (A*ρ+B*Real.sqrt ρ+C*(Real.log (b+1)/b)+ε*M+4*τ)*s := hmain
    _ ≤ ((1 : ℝ)/24)*s := mul_le_mul_of_nonneg_right hbnd hs0
    _ = _ := by ring

theorem exp_decay_of_error {E s : ℝ} (hE : E ≤ s/24) :
    Real.exp (-s/6+E) ≤ Real.exp (-s/8) := by
  apply Real.exp_le_exp.mpr
  linarith

end Hypertrees.SparseError
