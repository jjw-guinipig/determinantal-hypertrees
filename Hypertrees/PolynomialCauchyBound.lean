import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Cauchy's coefficient estimate for actual polynomials

This specializes the analytic derivative estimate to polynomial coefficients;
the factorial cancellation and the radius power are explicit.
-/

open scoped Polynomial

namespace Hypertrees.PolynomialCauchy

theorem iteratedDeriv_eval (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => p.eval z) = fun z => (Polynomial.derivative^[k] p).eval z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

theorem iteratedDeriv_eval_zero (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => p.eval z) 0 = k.factorial • p.coeff k := by
  rw [iteratedDeriv_eval]
  change (Polynomial.derivative^[k] p).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

/-- A radius-`R` bound on a polynomial bounds its `k`th coefficient by `C/R^k`. -/
theorem norm_coeff_le (p : ℂ[X]) (k : ℕ) {R C : ℝ} (hR : 0 < R)
    (hC : ∀ z : ℂ, ‖z‖ = R → ‖p.eval z‖ ≤ C) :
    ‖p.coeff k‖ ≤ C / R ^ k := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) k hR p.differentiable.diffContOnCl
    (by intro z hz; exact hC z (by simpa [Metric.mem_sphere, dist_zero_right] using hz))
  rw [iteratedDeriv_eval_zero, RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul,
    mul_div_assoc] at h
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < k.factorial)).mp h

/-- The same bound for real coefficients evaluated in the complex plane. -/
theorem abs_real_coeff_le (p : ℝ[X]) (k : ℕ) {R C : ℝ} (hR : 0 < R)
    (hC : ∀ z : ℂ, ‖z‖ = R → ‖p.eval₂ Complex.ofRealHom z‖ ≤ C) :
    |p.coeff k| ≤ C / R ^ k := by
  have h := norm_coeff_le (p.map Complex.ofRealHom) k hR
    (by intro z hz; simpa only [Polynomial.eval_map] using hC z hz)
  rw [Polynomial.coeff_map] at h
  change ‖(p.coeff k : ℂ)‖ ≤ C / R ^ k at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

end Hypertrees.PolynomialCauchy
