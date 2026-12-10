import Hypertrees.SparseForestGenerating
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Choosing the parameters of the forest estimate

The gap `2*exp(1) < 6` permits a positive line weight. The maximum-degree
cutoff is then chosen so the support-size series is geometric. Its fixed
prefactor is absorbed into `exp(eps*n)` uniformly over the diagonal weights.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

variable {G : Type*} [AddCommGroup G] [Fintype G]

def forestRate (G : Type*) [Fintype G] (lam : ℝ) : ℝ := rootRatio 1 G lam

def forestRatio (G : Type*) [Fintype G] (lam δ : ℝ) : ℝ :=
  Real.exp 1 * commonCost 1 G lam δ / 6

theorem rootRatio_scale (n : ℕ) (lam : ℝ) : rootRatio n G lam = n*forestRate G lam := by
  unfold forestRate rootRatio
  ring

theorem commonCost_scale (n : ℕ) (lam δ : ℝ) :
    commonCost n G lam δ = n*commonCost 1 G lam δ := by
  unfold commonCost
  simp only [Nat.cast_one,mul_one]
  ring

theorem forestRatio_eq (n : ℕ) (hn : 0 < n) (lam δ : ℝ) :
    Real.exp 1*commonCost n G lam δ/(6*n) = forestRatio G lam δ := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  rw [commonCost_scale]
  unfold forestRatio
  field_simp

theorem forestRatio_nonneg {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) :
    0 ≤ forestRatio G lam δ := by
  unfold forestRatio
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (commonCost_nonneg hlam hδ)) (by norm_num)

/-- Explicit positive choices leave a strict geometric gap and make the
auxiliary-root exponential rate smaller than the prescribed error. -/
theorem exists_forest_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ lam δ : ℝ, 0 < lam ∧ 0 < δ ∧ forestRate G lam ≤ ε/4 ∧ forestRatio G lam δ < 1 := by
  let q : ℝ := Fintype.card G
  let E : ℝ := Real.exp 1
  have hq1 : 1 ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card G))
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) hq1
  have hE : 0 < E := Real.exp_pos 1
  have hE3 : E < 3 := Real.exp_one_lt_three
  let lam : ℝ := min ((3-E)/(2*E*q)) (ε/(4*q))
  have hlam : 0 < lam := lt_min (div_pos (by linarith) (by positivity)) (div_pos hε (by positivity))
  have hl₁ : lam*(2*E*q) ≤ 3-E :=
    (le_div_iff₀ (show (0 : ℝ) < 2*E*q by positivity)).mp (min_le_left _ _)
  have hl₂ : lam*(4*q) ≤ ε :=
    (le_div_iff₀ (show (0 : ℝ) < 4*q by positivity)).mp (min_le_right _ _)
  have hA : 0 ≤ (q-1)*lam := mul_nonneg (sub_nonneg.mpr hq1) hlam.le
  let C : ℝ := 2*(1+(q-1)*lam)
  have hC : 0 < C := by dsimp [C]; nlinarith
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith
  have hEC : E*C < 6 := by
    have hElam : 0 ≤ E*lam := mul_nonneg hE.le hlam.le
    dsimp [C]
    nlinarith only [hl₁,hE3,hElam]
  have hrate : forestRate G lam ≤ ε/4 := by
    simp only [forestRate,rootRatio,Nat.cast_one,one_mul]
    change ((q-1)*lam) / C ≤ ε/4
    calc
      _ ≤ (q-1)*lam := (div_le_iff₀ hC).mpr (le_mul_of_one_le_right hA hC1)
      _ ≤ q*lam := by nlinarith only [hlam.le]
      _ ≤ ε/4 := by nlinarith only [hl₂]
  let t : ℝ := Real.exp (18/lam)-1
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hEC0 : 0 < E*C := mul_pos hE hC
  let δ : ℝ := (6-E*C)/(2*(E*C)*t)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hEC) (by positivity)
  have hscale : E*C*(1+δ*t) = (E*C+6)/2 := by
    dsimp [δ]
    field_simp
    ring
  have hratio : forestRatio G lam δ < 1 := by
    change E*(2*(1+(q-1)*lam)*1*(1+δ*(Real.exp (18/lam)-1)))/6 < 1
    change E*(C*1*(1+δ*t))/6 < 1
    rw [mul_one,← mul_assoc,hscale]
    linarith only [hEC]
  exact ⟨lam,δ,hlam,hδ,hrate,hratio⟩

/-- The fixed geometric prefactor is absorbed for every sufficiently large
number of vertices; the threshold is independent of all diagonal weights. -/
theorem forest_prefactor_eventually_le {ε lam δ : ℝ} (hε : 0 < ε)
    (hrate : forestRate G lam ≤ ε/4) (hratio : forestRatio G lam δ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      Real.exp (rootRatio n G lam) / (1-forestRatio G lam δ) ≤ Real.exp (ε*n) := by
  let K : ℝ := 1/(1-forestRatio G lam δ)
  have hK : 0 < K := one_div_pos.mpr (sub_pos.mpr hratio)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*Real.log K/ε)
  refine ⟨max N 1,le_max_right _ _,?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hn
  have hlog : Real.log K < ε*(n : ℝ)/2 := by
    have hx := (div_lt_iff₀ hε).mp hN
    have hy := mul_le_mul_of_nonneg_right hNn hε.le
    nlinarith only [hx,hy]
  have hb := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [rootRatio_scale]
  have he : Real.exp ((n : ℝ)*forestRate G lam) / (1-forestRatio G lam δ) =
      Real.exp ((n : ℝ)*forestRate G lam+Real.log K) := by
    rw [Real.exp_add,Real.exp_log hK]
    simp only [K,div_eq_mul_inv,one_mul]
  rw [he]
  apply Real.exp_le_exp.mpr
  have hnε : 0 ≤ ε*(n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
  nlinarith only [hb,hlog,hnε]

end Hypertrees.SparsePlacementKernel
