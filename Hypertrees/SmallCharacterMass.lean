import Hypertrees.SmallCharacterCutoff

/-!
# Small-character mass from the remaining analytic envelope estimate

The coefficient lemma and the discarded-event estimate in this file's
dependencies are proved for the actual model.  The only remaining analytic
input is the stated subquadratic growth of the actual envelope on the
small-character event; no low-coefficient or concentration hypothesis remains.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section
set_option maxRecDepth 2048

namespace Hypertrees.CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem analytic_tail_tendsto_zero {ε : ℝ} (hε : 0 < ε)
    (hEnvelope : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      analyticEnvelope (smallCharacterSet n G ε) ≤ Real.exp (δ*((n : ℝ)+1)^2)) :
    Tendsto (fun n => analyticEnvelope (smallCharacterSet n G ε) /
      (2 : ℝ)^(smallCharacterDegreeCutoff n G ε)) atTop (𝓝 0) := by
  let α := smallCharacterCutoff G ε
  let δ := α * Real.log 2 / 2
  have hα : 0 < α := smallCharacterCutoff_pos hε
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlimit : Tendsto (fun n : ℕ => 2*Real.exp (-δ*((n : ℝ)+1)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (gaussian_tendsto_zero hδ).const_mul 2
  apply squeeze_zero'
    (Eventually.of_forall (fun n => div_nonneg (analyticEnvelope_nonneg _) (by positivity)))
    ?_ hlimit
  filter_upwards [hEnvelope δ hδ] with n hn
  let K := smallCharacterDegreeCutoff n G ε
  have hfloor : α*((n : ℝ)+1)^2 ≤ (K : ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have hpow : (2 : ℝ)^K = Real.exp ((K : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp : δ*((n : ℝ)+1)^2 - (K : ℝ)*Real.log 2 ≤
      Real.log 2 - δ*((n : ℝ)+1)^2 := by
    have h := mul_le_mul_of_nonneg_right hfloor hlog.le
    dsimp [δ]
    nlinarith
  calc
    _ ≤ Real.exp (δ*((n : ℝ)+1)^2) / (2 : ℝ)^K :=
      div_le_div_of_nonneg_right hn (by positivity)
    _ = Real.exp (δ*((n : ℝ)+1)^2 - (K : ℝ)*Real.log 2) := by
      rw [hpow,Real.exp_sub]
    _ ≤ Real.exp (Real.log 2 - δ*((n : ℝ)+1)^2) := Real.exp_le_exp.mpr hexp
    _ = 2*Real.exp (-δ*((n : ℝ)+1)^2) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp only [neg_mul]

/-- The actual small-character determinantal mass tends to one once its
analytic envelope has subquadratic exponential growth. -/
theorem smallCharacter_mass_tendsto_one {ε : ℝ} (hε : 0 < ε)
    (hq : 2 ≤ Fintype.card G)
    (hEnvelope : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      analyticEnvelope (smallCharacterSet n G ε) ≤ Real.exp (δ*((n : ℝ)+1)^2)) :
    Tendsto (fun n => ∑ c : CochainClass (n+1) G,
      if c ∈ smallCharacterSet n G ε then
        CochainMoments.descentProbability (BoundaryModel.law n) c else 0) atTop (𝓝 1) := by
  let mass := fun n => ∑ c : CochainClass (n+1) G,
    if c ∈ smallCharacterSet n G ε then
      CochainMoments.descentProbability (BoundaryModel.law n) c else 0
  have hlow := smallCharacter_low_coefficients_tendsto_zero (G := G) hε
  have hbad := discarded_low_error_tendsto_zero (G := G) hε
  have htail := analytic_tail_tendsto_zero (G := G) hε hEnvelope
  have herr : Tendsto (fun n => |mass n - 1|) atTop (𝓝 0) := by
    have hupper := (hlow.add hbad).add htail
    simp only [add_zero] at hupper
    apply squeeze_zero (fun n => abs_nonneg (mass n-1)) ?_ hupper
    intro n
    exact restricted_weight_error (smallCharacterSet n G ε) hq
      (smallCharacterDegreeCutoff n G ε)
  have hsub : Tendsto (fun n => mass n-1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using herr
  simpa only [sub_add_cancel,zero_add] using hsub.add_const 1

end Hypertrees.CochainWeightPolynomial

#print axioms Hypertrees.CochainWeightPolynomial.smallCharacter_mass_tendsto_one
