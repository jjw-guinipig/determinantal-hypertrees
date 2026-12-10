import Hypertrees.DenseFarParameters
import Hypertrees.DenseAnalyticEnvelope
import Hypertrees.DenseHadamardLog

/-!
# Exponential decay of the actual regular far-character weight

The finite weak-regularity partition pays for its empirical edge entropy.
Regularity supplies a positive coarse convolution defect. Smoothing and
cut counting preserve a fixed part of that gap in the actual Hadamard
weight, uniformly in the number of vertices.
-/

open scoped BigOperators Classical Topology
open Filter

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.CochainTypes

open FiniteCochainKernel FiniteWeakRegularity

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime]

/-- Every actual regular cochain with large character norm has a bounded
partition whose type cost exceeds half the smoothed log functional. -/
theorem exists_partition_far_log_le (hG : IsAddPGroup p G) {ρ η a θ : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (ha : 0 < a) (hθ : 0 < θ)
    (hηθ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/8)
    (hρθ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ RegularTraceGap.characterGap G*ρ)
    (hsmooth : (Fintype.card G : ℝ)^3*a^2/2 + (Fintype.card G : ℝ)*a ≤ regularDefectGap G η ρ/16)
    (hlog : a⁻¹*Real.sqrt (10*(Fintype.card G : ℝ)^3*θ) ≤ regularDefectGap G η ρ/16)
    {m : ℕ} (hm : 1 < (m : ℝ)*θ^2) (f : Cochain n G)
    (hf : Cochain.Regular p ρ f) (hnorm : η ≤ characterNorm f) :
    ∃ b : Fin n → Fin (4^m), (n : ℝ)^2/2 * smoothedLogFunctional (uniformDiagonal f) a ≤
      partitionRate b f - regularDefectGap G η ρ/16 * (n : ℝ)^2 := by
  obtain ⟨b, hb⟩ := exists_cut_close_fixed_partition (uniformDiagonal f) hθ hm
  let V := averagedKernel b (uniformDiagonal f)
  have hdef := regular_averagedKernel_defect_gap hG b hρ hη hθ.le hf hnorm hb hηθ hρθ
  have hent := smoothedEntropy_ge_defect V ha
  have hgap : 3*regularDefectGap G η ρ/16 ≤ smoothedEntropy V a := by nlinarith
  have happrox := abs_smoothedLogFunctional_sub_averaged_le b (uniformDiagonal f) hθ.le ha hb
  have hdiff := (le_abs_self (smoothedLogFunctional (uniformDiagonal f) a -
    smoothedLogFunctional V a)).trans (happrox.trans hlog)
  have hidentity := smoothedLogFunctional_eq V ha
  have hh : smoothedLogFunctional (uniformDiagonal f) a/2 ≤
      rate V - regularDefectGap G η ρ/16 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hh (sq_nonneg (n : ℝ))
  have hcost := rate_averaged_uniformDiagonal_le b f
  refine ⟨b, ?_⟩
  nlinarith

end Hypertrees.CochainTypes

namespace Hypertrees.CochainWeightPolynomial

open FiniteCochainKernel CochainTypes

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime]

/-- The actual set of regular cochain classes with character norm at least `η`. -/
def farRegularSet (p : ℕ) (ρ η : ℝ) (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    Set (CochainClass (n+1) G) :=
  {c | CochainClass.Regular p ρ c ∧ η ≤ CochainClass.characterNorm c}

/-- Total determinantal descent weight of those classes. -/
def farRegularMass (p : ℕ) (ρ η : ℝ) (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  ∑ c : CochainClass (n+1) G, if c ∈ farRegularSet p ρ η n G then
    CochainMoments.descentProbability (BoundaryModel.law n) c else 0

omit [DecidableEq G] [Fact p.Prime] in
theorem farRegularMass_nonneg (p : ℕ) (ρ η : ℝ) (n : ℕ) : 0 ≤ farRegularMass p ρ η n G := by
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact (BoundaryModel.law n).prob_nonneg _
  · rfl

/-- The exact finite far-weight estimate before its fixed prefactor is absorbed. -/
theorem farRegularMass_le_finite_types (hG : IsAddPGroup p G) {ρ η a θ : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (ha : 0 < a) (hθ : 0 < θ)
    (hηθ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/8)
    (hρθ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ RegularTraceGap.characterGap G*ρ)
    (hsmooth : (Fintype.card G : ℝ)^3*a^2/2 + (Fintype.card G : ℝ)*a ≤ regularDefectGap G η ρ/16)
    (hlog : a⁻¹*Real.sqrt (10*(Fintype.card G : ℝ)^3*θ) ≤ regularDefectGap G η ρ/16)
    {m : ℕ} (hm : 1 < (m : ℝ)*θ^2) (hna : 2/((n : ℝ)+1) ≤ a) :
    farRegularMass p ρ η n G ≤
      Real.exp (-regularDefectGap G η ρ/16*((n : ℝ)+1)^2 +
        |Real.log ((Fintype.card G : ℝ)*a)|/2*((n : ℝ)+1)) *
        (4^m : ℕ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^((4^m)*(4^m)*Fintype.card G) := by
  let E := Real.exp (-regularDefectGap G η ρ/16*((n : ℝ)+1)^2 +
    |Real.log ((Fintype.card G : ℝ)*a)|/2*((n : ℝ)+1))
  have hp (f : Cochain (n+1) G) :
      (if CochainClass.mk f ∈ farRegularSet p ρ η n G then
        (polynomial (CochainClass.mk f)).eval 1 else 0) ≤
      E * ∑ b : Fin (n+1) → Fin (4^m), Real.exp (partitionRate b f) := by
    by_cases hf : CochainClass.mk f ∈ farRegularSet p ρ η n G
    · rw [ite_eq_left hf]
      have hfreg : Cochain.Regular p ρ f := hf.1
      have hfnorm : η ≤ characterNorm f := hf.2
      obtain ⟨b, hb⟩ := exists_partition_far_log_le hG hρ hη ha hθ hηθ hρθ hsmooth hlog hm f hfreg hfnorm
      have hdet := eval_one_le_smoothedLog f ha hna
      have hterm : Real.exp (partitionRate b f) ≤
          ∑ c : Fin (n+1) → Fin (4^m), Real.exp (partitionRate c f) :=
        Finset.single_le_sum (fun c _ => (Real.exp_pos _).le) (Finset.mem_univ b)
      calc
        _ ≤ Real.exp (((n : ℝ)+1)^2/2 * smoothedLogFunctional (uniformDiagonal f) a +
            ((n : ℝ)+1)/2 * |Real.log ((Fintype.card G : ℝ)*a)|) := hdet
        _ ≤ Real.exp (partitionRate b f - regularDefectGap G η ρ/16*((n : ℝ)+1)^2 +
            |Real.log ((Fintype.card G : ℝ)*a)|/2*((n : ℝ)+1)) := by
          apply Real.exp_le_exp.mpr
          simp only [Nat.cast_add, Nat.cast_one] at hb
          nlinarith
        _ = E * Real.exp (partitionRate b f) := by dsimp [E]; rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
    · rw [ite_eq_right hf]
      dsimp [E]
      positivity
  unfold farRegularMass
  rw [class_weight_eq_expect]
  have hexpect := (UniformCochains.law (n+1) G).expect_mono hp
  rw [FiniteLaw.expect_const_mul] at hexpect
  have htype := expect_sum_exp_partitionRate_le (G := G) (n+1) (4^m)
  calc
    _ ≤ E * (UniformCochains.law (n+1) G).expect
        (fun f => ∑ b : Fin (n+1) → Fin (4^m), Real.exp (partitionRate b f)) := hexpect
    _ ≤ E * ((4^m : ℕ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^((4^m)*(4^m)*Fintype.card G)) := by
      exact mul_le_mul_of_nonneg_left htype (Real.exp_pos _).le
    _ = _ := by dsimp [E]; ring

/-- The actual regular far-character mass decays exponentially in the square
of the vertex count, with a proved positive dimension-independent rate. -/
theorem farRegularMass_eventually_le (hG : IsAddPGroup p G) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, farRegularMass p ρ η n G ≤
      Real.exp (-regularDefectGap G η ρ/32*((n : ℝ)+1)^2) := by
  obtain ⟨a, θ, ha, hθ, hηθ, hρθ, hsmooth, hlog⟩ := exists_far_scales (G := G) hη hρ
  obtain ⟨m, hm'⟩ := exists_nat_gt (1/θ^2)
  have hm : 1 < (m : ℝ)*θ^2 := (div_lt_iff₀ (sq_pos_of_pos hθ)).mp hm'
  let K : ℕ := 4^m
  let L : ℕ := K*K*Fintype.card G
  let d := regularDefectGap G η ρ
  let C : ℝ := |Real.log ((Fintype.card G : ℝ)*a)|/2 + K + 2*L
  have hd : 0 < d := regularDefectGap_pos hη hρ
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2/a) (C/(d/32)))
  filter_upwards [eventually_ge_atTop M] with n hn
  have hMN : (M : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast (Nat.le_succ_of_le hn)
  have hNa : 2/a ≤ (n : ℝ)+1 := ((le_max_left _ _).trans hM.le).trans hMN
  have hNC : C/(d/32) ≤ (n : ℝ)+1 := ((le_max_right _ _).trans hM.le).trans hMN
  have hna : 2/((n : ℝ)+1) ≤ a := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).2
    have hh := (div_le_iff₀ ha).mp hNa
    nlinarith
  have hlin : C*((n : ℝ)+1) ≤ (d/32)*((n : ℝ)+1)^2 := by
    have hh := (div_le_iff₀ (by positivity : 0 < d/32)).mp hNC
    have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n : ℝ)+1)
    nlinarith
  have hfinite := farRegularMass_le_finite_types hG hρ hη ha hθ hηθ hρθ hsmooth hlog hm hna
  have htype := FiniteTypePrefactor.bound_linear K L (n+1)
  calc
    _ ≤ Real.exp (-d/16*((n : ℝ)+1)^2 +
        |Real.log ((Fintype.card G : ℝ)*a)|/2*((n : ℝ)+1)) *
        ((K : ℝ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^L) := by
      simpa only [d, K, L, Nat.cast_pow, mul_assoc] using hfinite
    _ ≤ Real.exp (-d/16*((n : ℝ)+1)^2 +
        |Real.log ((Fintype.card G : ℝ)*a)|/2*((n : ℝ)+1)) *
        Real.exp (((K : ℝ)+2*L)*((n : ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [Nat.cast_add, Nat.cast_one] using htype
    _ = Real.exp (-d/16*((n : ℝ)+1)^2 + C*((n : ℝ)+1)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [C]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by change _ ≤ -d/32*((n : ℝ)+1)^2; nlinarith)

/-- The regular far-character contribution tends to zero for every positive threshold. -/
theorem farRegularMass_tendsto_zero (hG : IsAddPGroup p G) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    Tendsto (fun n => farRegularMass p ρ η n G) atTop (𝓝 0) := by
  have hβ : 0 < regularDefectGap G η ρ/32 := div_pos (regularDefectGap_pos hη hρ) (by norm_num)
  apply squeeze_zero' (Eventually.of_forall (fun n => farRegularMass_nonneg p ρ η n))
    (farRegularMass_eventually_le hG hρ hη)
  simpa only [neg_div] using gaussian_tendsto_zero hβ

end Hypertrees.CochainWeightPolynomial
