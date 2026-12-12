import Hypertrees.Manuscript.GraphonFarSet
import Hypertrees.Manuscript.GraphonSmoothedLogContinuity
import Hypertrees.DenseFarMass

/-!
# Far-character decay through the actual compact cut space and upper Laplace bound

Regular cochains belong to a closed spectral far family in the genuine
compact cut quotient. One positive smoothing parameter gives an entropy
gap on that family. The actual empirical upper Laplace bound, followed by
the determinant smoothing estimate, proves exponential far-mass decay.

The imported finite far-mass module supplies the existing mass definitions;
none of its finite defect-gap or far-mass estimates is used in this proof.
-/

open MeasureTheory Set Filter
open scoped Classical unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.Manuscript.GraphonCutFarMass

open Graphon CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

def gap (G : Type*) [AddCommGroup G] [Fintype G] (η ρ : ℝ) : ℝ :=
  farResidualGap G η (RegularTraceGap.characterGap G*ρ)

theorem gap_pos {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) : 0 < gap G η ρ :=
  farResidualGap_pos hη (mul_pos RegularTraceGap.characterGap_pos hρ)

theorem exists_smoothing_rate_gap {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∀ W ∈ farSet (G := G) η (RegularTraceGap.characterGap G*ρ),
      smoothedLogQ a ha W / 2 ≤ rateQ W-gap G η ρ/16 := by
  obtain ⟨a, ha, hb⟩ := exists_uniform_far_smoothing (volume : Measure I) (G := G)
    hη (mul_pos (RegularTraceGap.characterGap_pos (G := G)) hρ)
  refine ⟨a, ha, ?_⟩
  intro W hW
  obtain ⟨V, rfl⟩ := SeparationQuotient.surjective_mk W
  change η ≤ omega volume V.val ∧
    (∀ χ : AddChar G ℂ, χ ≠ 0 → cubicTrace volume V.val χ ≤
      1-RegularTraceGap.characterGap G*ρ) at hW
  change smoothedLogFunctional volume V.val a / 2 ≤ rate volume V.val
    - gap G η ρ/16
  exact hb V.val V.property hW.1 hW.2

section Mass

variable {p : ℕ} [Fact p.Prime] [DecidableEq G]

omit [DecidableEq G] in
/-- The actual determinant weights are bounded by the restricted empirical Laplace expectation. -/
theorem farRegularMass_le_laplace (hG : IsAddPGroup p G)
    {ρ η a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) {n : ℕ}
    (hna : 2/((n : ℝ)+1) ≤ a) :
    farRegularMass p ρ η n G ≤
      Real.exp (|Real.log ((Fintype.card G : ℝ)*a)|/2*((n : ℝ)+1)) *
        (UniformCochains.law (n+1) G).expect (fun f =>
          if empirical f ∈ farSet (G := G) η (RegularTraceGap.characterGap G*ρ) then
            Real.exp (((n : ℝ)+1)^2 * (smoothedLogQ a ha (empirical f)/2)) else 0) := by
  let E := Real.exp (|Real.log ((Fintype.card G : ℝ)*a)|/2*((n : ℝ)+1))
  have hp (f : Cochain (n+1) G) :
      (if CochainClass.mk f ∈ farRegularSet p ρ η n G then
        (polynomial (CochainClass.mk f)).eval 1 else 0) ≤
      E * (if empirical f ∈ farSet (G := G) η (RegularTraceGap.characterGap G*ρ) then
        Real.exp (((n : ℝ)+1)^2 * (smoothedLogQ a ha (empirical f)/2)) else 0) := by
    by_cases hf : CochainClass.mk f ∈ farRegularSet p ρ η n G
    · have hmem := empirical_mem_farSet hG hρ f hf.1 hf.2
      rw [ite_eq_left hf, ite_eq_left hmem]
      have hdet := eval_one_le_smoothedLog f ha hna
      calc
        _ ≤ Real.exp (((n : ℝ)+1)^2/2 *
            FiniteCochainKernel.smoothedLogFunctional (FiniteCochainKernel.uniformDiagonal f) a +
            ((n : ℝ)+1)/2 * |Real.log ((Fintype.card G : ℝ)*a)|) := hdet
        _ = _ := by
          have hs : smoothedLogQ a ha (empirical f) =
              FiniteCochainKernel.smoothedLogFunctional (FiniteCochainKernel.uniformDiagonal f) a :=
            smoothedLogQ_ofFinite a ha _ (FiniteCochainKernel.uniformDiagonal_symmetric f)
          rw [hs]
          dsimp [E]
          rw [← Real.exp_add]
          congr 1
          ring
    · rw [ite_eq_right hf]
      dsimp [E]
      split_ifs <;> positivity
  unfold farRegularMass
  rw [class_weight_eq_expect]
  have h := (UniformCochains.law (n+1) G).expect_mono hp
  rw [FiniteLaw.expect_const_mul] at h
  exact h

/-- The end-to-end compact-cut-space/Laplace estimate for every positive pair of thresholds. -/
theorem farRegularMass_eventually_le (hG : IsAddPGroup p G) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, farRegularMass p ρ η n G ≤
      Real.exp (-gap G η ρ/64*((n : ℝ)+1)^2) := by
  obtain ⟨a, ha, hb⟩ := exists_smoothing_rate_gap (G := G) hη hρ
  let d := gap G η ρ
  have hd : 0 < d := gap_pos hη hρ
  have hLap := empirical_laplace_upper
    (farSet (G := G) η (RegularTraceGap.characterGap G*ρ))
    (farSet_isClosed η (RegularTraceGap.characterGap G*ρ))
    (fun W => smoothedLogQ a ha W / 2) ((continuous_smoothedLogQ a ha).div_const 2)
    (-d/16) (fun W hW => by simpa only [sub_eq_add_neg, neg_div] using hb W hW)
    (show 0 < d/32 by positivity)
  let C : ℝ := |Real.log ((Fintype.card G : ℝ)*a)|/2
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2/a) (C/(d/64)))
  filter_upwards [hLap, eventually_ge_atTop M] with n hn hMle
  have hMN : (M : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast Nat.le_succ_of_le hMle
  have hNa : 2/a ≤ (n : ℝ)+1 := ((le_max_left _ _).trans hM.le).trans hMN
  have hNC : C/(d/64) ≤ (n : ℝ)+1 := ((le_max_right _ _).trans hM.le).trans hMN
  have hna : 2/((n : ℝ)+1) ≤ a := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    have hh := (div_le_iff₀ ha).mp hNa
    nlinarith
  have hlin : C*((n : ℝ)+1) ≤ (d/64)*((n : ℝ)+1)^2 := by
    have hh := (div_le_iff₀ (by positivity : 0 < d/64)).mp hNC
    have hh' := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n : ℝ)+1)
    nlinarith
  calc
    _ ≤ Real.exp (C*((n : ℝ)+1)) *
        (UniformCochains.law (n+1) G).expect (fun f =>
          if empirical f ∈ farSet (G := G) η (RegularTraceGap.characterGap G*ρ) then
            Real.exp (((n : ℝ)+1)^2 * (smoothedLogQ a ha (empirical f)/2)) else 0) :=
      farRegularMass_le_laplace hG hρ ha hna
    _ ≤ Real.exp (C*((n : ℝ)+1)) * Real.exp ((-d/16+d/32)*((n : ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change _ ≤ -d/64*((n : ℝ)+1)^2
      nlinarith

end Mass

end Hypertrees.Manuscript.GraphonCutFarMass
