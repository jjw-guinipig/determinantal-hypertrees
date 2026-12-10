import Hypertrees.FiniteLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Scalar and probabilistic estimates for the exceptional contribution

These are the finite inequalities used in the last proof of Section 3.
The manuscript's dense and sparse cochain estimates are not assumed to have
been proved: this module isolates the subsequent valid moment reduction.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees
namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω]

def expect (μ : FiniteLaw Ω) (f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

theorem expect_nonneg (μ : FiniteLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ μ.expect f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hf ω)

theorem expect_mono (μ : FiniteLaw Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

@[simp] theorem expect_const (μ : FiniteLaw Ω) (c : ℝ) : μ.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, μ.total]

theorem expect_add (μ : FiniteLaw Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_const_mul (μ : FiniteLaw Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  simp [expect, mul_left_comm, ← Finset.mul_sum]

theorem expect_sub (μ : FiniteLaw Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω - g ω) = μ.expect f - μ.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem abs_expect_le (μ : FiniteLaw Ω) (f : Ω → ℝ) :
    |μ.expect f| ≤ μ.expect (fun ω => |f ω|) := by
  unfold expect
  have h := Finset.abs_sum_le_sum_abs (fun ω => μ ω * f ω) Finset.univ
  simpa only [abs_mul, abs_of_nonneg (μ.nonneg _)] using h

/-- Averaging a pointwise error retains its weight; in the sampling
application that weight is the number of surjections. -/
theorem expect_error_le (μ : FiniteLaw Ω) (f g s : Ω → ℝ) (ε : ℝ)
    (h : ∀ ω, |f ω - g ω| ≤ ε * s ω) :
    |μ.expect f - μ.expect g| ≤ ε * μ.expect s := by
  rw [← expect_sub]
  calc
    _ ≤ μ.expect (fun ω => |f ω - g ω|) := abs_expect_le _ _
    _ ≤ μ.expect (fun ω => ε * s ω) := expect_mono μ h
    _ = _ := expect_const_mul μ ε s

@[simp] theorem expect_indicator (μ : FiniteLaw Ω) (P : Ω → Prop) :
    μ.expect (fun ω => if P ω then 1 else 0) = μ.prob P := by
  unfold expect prob
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P ω <;> simp [h]

/-- The squared Cauchy--Schwarz bound for restricting a moment to an event. -/
theorem expect_on_event_sq_le (μ : FiniteLaw Ω) (f : Ω → ℝ) (P : Ω → Prop) :
    (μ.expect (fun ω => if P ω then f ω else 0)) ^ 2 ≤
      μ.expect (fun ω => f ω ^ 2) * μ.prob P := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (R := ℝ) (Finset.univ : Finset Ω)
    (f := fun ω => μ ω * f ω ^ 2)
    (g := fun ω => if P ω then μ ω else 0)
    (r := fun ω => μ ω * (if P ω then f ω else 0))
    (fun ω _ => mul_nonneg (μ.nonneg ω) (sq_nonneg (f ω)))
    (fun ω _ => by split_ifs; exact μ.nonneg ω; exact le_rfl)
    (fun ω _ => by by_cases h : P ω <;> simp [h]; ring_nf; rfl)
  exact h

theorem expect_on_event_le_sqrt (μ : FiniteLaw Ω) (f : Ω → ℝ) (P : Ω → Prop) :
    μ.expect (fun ω => if P ω then f ω else 0) ≤
      Real.sqrt (μ.expect (fun ω => f ω ^ 2)) * Real.sqrt (μ.prob P) := by
  calc
    _ ≤ Real.sqrt (μ.expect (fun ω => f ω ^ 2) * μ.prob P) :=
      Real.le_sqrt_of_sq_le (expect_on_event_sq_le μ f P)
    _ = _ := Real.sqrt_mul (expect_nonneg μ fun _ => sq_nonneg _) _

/-- An integer count greater than one is detected by every positive moment. -/
theorem prob_count_gt_one_le_moment (μ : FiniteLaw Ω) (L : Ω → ℕ)
    (hL : ∀ ω, 1 ≤ L ω) {k : ℕ} (hk : 0 < k) :
    μ.prob (fun ω => 1 < L ω) ≤ μ.expect (fun ω => (L ω : ℝ) ^ k - 1) := by
  rw [← expect_indicator]
  apply expect_mono
  intro ω
  have hpow : L ω ≤ L ω ^ k := Nat.le_self_pow hk.ne' (L ω)
  have hpowR : (L ω : ℝ) ≤ (L ω : ℝ) ^ k := by exact_mod_cast hpow
  split_ifs with h
  · have htwo : (2 : ℝ) ≤ L ω := by exact_mod_cast h
    linarith
  · have hone : (1 : ℝ) ≤ L ω := by exact_mod_cast hL ω
    linarith

end FiniteLaw

/-- The deterministic moment bootstrap from the final proof of Section 3.
The hypothesis is its explicit tuple-counting bound. -/
theorem moment_bootstrap {D L R C : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hC : 0 ≤ C) {k : ℕ} (hk : 0 < k)
    (hcount : D ^ k - R ≤ C * L * D ^ (k - 1)) :
    D ^ k ≤ 2 * R + (2 * C * L) ^ k := by
  by_cases hsmall : D ≤ 2 * C * L
  · have h := pow_le_pow_left₀ hD hsmall k
    linarith
  · have hhalf : C * L ≤ D / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hhalf (pow_nonneg hD (k - 1))
    have hpow : D * D ^ (k - 1) = D ^ k := by
      rw [← pow_succ']
      congr 1
      omega
    have hbig : 0 ≤ (2 * C * L) ^ k := by positivity
    nlinarith

end Hypertrees

#print axioms Hypertrees.FiniteLaw.expect_on_event_sq_le
#print axioms Hypertrees.FiniteLaw.prob_count_gt_one_le_moment
#print axioms Hypertrees.moment_bootstrap
