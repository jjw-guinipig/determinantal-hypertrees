import Hypertrees.Manuscript.GraphonFiniteSpace
import Hypertrees.Manuscript.GraphonQuantitativeGap
import Hypertrees.DenseFarMass

/-!
# Far-character decay through the measurable graphon residual gap

This proof instantiates the continuum convolution-residual inequality on
uniform finite probability spaces. Finite cut approximation transfers the
operator and trace bounds, and finite type counting pays for the coarse
entropy. The old finite defect-gap and far-mass theorems are not used.

This is a quantitative alternative to the compact-cut-space/LDP argument;
it does not formalize that topological argument.
-/

open scoped BigOperators Classical Topology
open Filter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.Manuscript.GraphonFarMass

open FiniteCochainKernel FiniteWeakRegularity CochainTypes CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The continuum residual gap after the finite cut approximation. -/
def gap (G : Type*) [AddCommGroup G] [Fintype G] (η ρ : ℝ) : ℝ :=
  η^4 * (RegularTraceGap.characterGap G)^2 * ρ^2 /
    (2304 * (Fintype.card G : ℝ))

theorem gap_pos {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    0 < gap G η ρ := by
  unfold gap
  have hκ : 0 < RegularTraceGap.characterGap G := RegularTraceGap.characterGap_pos
  positivity

/-- Positive smoothing and cut scales preserving the spectral gap while
making both logarithmic approximation errors a fixed fraction of the defect gap. -/
theorem exists_scales {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ a θ : ℝ, 0 < a ∧ 0 < θ ∧
      Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/8 ∧
      Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ RegularTraceGap.characterGap G*ρ ∧
      (Fintype.card G : ℝ)^3*a^2/2 + (Fintype.card G : ℝ)*a ≤ gap G η ρ/16 ∧
      a⁻¹*Real.sqrt (10*(Fintype.card G : ℝ)^3*θ) ≤ gap G η ρ/16 := by
  let q : ℝ := Fintype.card G
  let d := gap G η ρ
  let S := q^3+q
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hqpos : 0 < q := by linarith
  have hd : 0 < d := gap_pos hη hρ
  have hS : 0 < S := by dsimp [S]; positivity
  let a := min 1 (d/(16*S))
  have ha : 0 < a := lt_min (by norm_num) (div_pos hd (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have haS : a*S ≤ d/16 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16*S)).mp (min_le_right 1 (d/(16*S)))
    change a*(16*S) ≤ d at hh
    nlinarith
  have hloss : q^3*a^2/2 + q*a ≤ d/16 := by
    have hsq : a^2 ≤ a := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hsq (pow_nonneg hqpos.le 3)
    have hp : 0 ≤ q^3*a^2 := by positivity
    dsimp [S] at haS
    nlinarith
  let u := min (η^2/8) (min (RegularTraceGap.characterGap G*ρ) (a*d/16))
  have hu : 0 < u := lt_min (by positivity)
    (lt_min (mul_pos RegularTraceGap.characterGap_pos hρ) (by positivity))
  let θ := u^2/(10*q^4)
  have hθ : 0 < θ := div_pos (sq_pos_of_pos hu) (by positivity)
  have he : 10*q^4*θ = u^2 := by dsimp [θ]; field_simp
  have hroot : Real.sqrt (10*q^4*θ) = u := by rw [he, Real.sqrt_sq hu.le]
  have huη : u ≤ η^2/8 := min_le_left _ _
  have huρ : u ≤ RegularTraceGap.characterGap G*ρ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hua : u ≤ a*d/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hqpow : q^3 ≤ q^4 := pow_le_pow_right₀ hq (by norm_num)
  have hsqrt : Real.sqrt (10*q^3*θ) ≤ u := by
    rw [← hroot]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqpow (by norm_num)) hθ.le
  have hlog : a⁻¹*Real.sqrt (10*q^3*θ) ≤ d/16 := by
    calc
      _ ≤ a⁻¹*u := mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr ha.le)
      _ ≤ a⁻¹*(a*d/16) := mul_le_mul_of_nonneg_left hua (inv_nonneg.mpr ha.le)
      _ = _ := by field_simp
  exact ⟨a, θ, ha, hθ, hroot.le.trans huη, hroot.le.trans huρ, hloss, hlog⟩

section Coarse

variable {n : ℕ} [NeZero n] {p : ℕ} [Fact p.Prime]

/-- A regular cochain far from uniformity has a positive residual after
coarse averaging, by the genuine measurable-kernel inequality. -/
theorem averaged_residual_gap (hG : IsAddPGroup p G)
    {B : Type*} (b : Fin n → B) {ρ η θ : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hθ : 0 ≤ θ)
    {f : Cochain n G} (hf : Cochain.Regular p ρ f) (hnorm : η ≤ characterNorm f)
    (h : CoordinateCutClose (uniformDiagonal f) (averagedKernel b (uniformDiagonal f)) θ)
    (hsmallη : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/8)
    (hsmallρ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ RegularTraceGap.characterGap G*ρ) :
    gap G η ρ ≤ Graphon.residualEnergy (Graphon.FiniteSpace.vertexMeasure n)
      (Graphon.FiniteSpace.ofFinite (averagedKernel b (uniformDiagonal f))) := by
  obtain ⟨χ, hχ, hχnorm⟩ := CharacterConcentration.exists_large_character f
    (show 0 ≤ η/2 by positivity) (by linarith)
  let V := averagedKernel b (uniformDiagonal f)
  have hκ : 0 < RegularTraceGap.characterGap G := RegularTraceGap.characterGap_pos
  have ht := RegularTraceGap.regular_kernel_trace_cube_le
    (Nat.pos_of_ne_zero (NeZero.ne n)) hG hf χ hχ
  have hop : η/2 ≤ ‖matrixOperator (FiniteCochainKernel.characterMatrix (uniformDiagonal f) χ)‖ := by
    rw [characterMatrix_uniformDiagonal f χ hχ]
    exact hχnorm.le
  have hnormdiff := (abs_le.mp (averagedKernel_operator_norm_sq_sub_le b
    (uniformDiagonal f) (uniformDiagonal_symmetric f) hθ h χ)).2
  have htracediff := (abs_le.mp (averagedKernel_trace_cube_sub_le b
    (uniformDiagonal f) hθ h χ)).1
  have henergy : (η/4)^2 ≤ Graphon.energy (Graphon.FiniteSpace.vertexMeasure n)
      (Graphon.FiniteSpace.ofFinite V) χ := by
    rw [Graphon.FiniteSpace.energy_ofFinite]
    apply le_trans _ (matrixOperator_norm_sq_le_energy (FiniteCochainKernel.characterMatrix V χ))
    have hs := pow_le_pow_left₀ (show 0 ≤ η/2 by positivity) hop 2
    dsimp [V]
    nlinarith [sq_nonneg η]
  have htrace : Graphon.cubicTrace (Graphon.FiniteSpace.vertexMeasure n)
      (Graphon.FiniteSpace.ofFinite V) χ ≤ 1 - RegularTraceGap.characterGap G*ρ := by
    rw [Graphon.FiniteSpace.cubicTrace_ofFinite]
    dsimp [V]
    linarith
  have hV : FiniteCochainKernel.Symmetric V := averagedKernel_symmetric b _ (uniformDiagonal_symmetric f)
  have hr := Graphon.residualEnergy_ge_of_cubicTrace
    (Graphon.FiniteSpace.vertexMeasure n) (Graphon.FiniteSpace.ofFinite V)
    (Graphon.FiniteSpace.symmetric_ofFinite V hV) χ (mul_pos hκ hρ) henergy htrace
  have hid : gap G η ρ = ((η/4)^2*(RegularTraceGap.characterGap G*ρ)/3)^2 /
      (Fintype.card G : ℝ) := by
    unfold gap
    field_simp
    ring
  rw [hid]
  exact hr

variable [DecidableEq G]

/-- Every actual regular cochain with large character norm has a bounded
partition whose type cost exceeds half the smoothed log functional. -/
theorem exists_partition_far_log_le (hG : IsAddPGroup p G) {ρ η a θ : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (ha : 0 < a) (hθ : 0 < θ)
    (hηθ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/8)
    (hρθ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ RegularTraceGap.characterGap G*ρ)
    (hsmooth : (Fintype.card G : ℝ)^3*a^2/2 + (Fintype.card G : ℝ)*a ≤ gap G η ρ/16)
    (hlog : a⁻¹*Real.sqrt (10*(Fintype.card G : ℝ)^3*θ) ≤ gap G η ρ/16)
    {m : ℕ} (hm : 1 < (m : ℝ)*θ^2) (f : Cochain n G)
    (hf : Cochain.Regular p ρ f) (hnorm : η ≤ characterNorm f) :
    ∃ b : Fin n → Fin (4^m), (n : ℝ)^2/2 * smoothedLogFunctional (uniformDiagonal f) a ≤
      partitionRate b f - gap G η ρ/16 * (n : ℝ)^2 := by
  obtain ⟨b, hb⟩ := exists_cut_close_fixed_partition (uniformDiagonal f) hθ hm
  let V := averagedKernel b (uniformDiagonal f)
  have hdef := averaged_residual_gap hG b hρ hη hθ.le hf hnorm hb hηθ hρθ
  have hent := Graphon.smoothedEntropy_ge_residual
    (Graphon.FiniteSpace.vertexMeasure n) (Graphon.FiniteSpace.ofFinite V) ha
  rw [Graphon.FiniteSpace.smoothedEntropy_ofFinite] at hent
  have hgap : 3*gap G η ρ/16 ≤ smoothedEntropy V a := by nlinarith
  have happrox := abs_smoothedLogFunctional_sub_averaged_le b (uniformDiagonal f) hθ.le ha hb
  have hdiff := (le_abs_self (smoothedLogFunctional (uniformDiagonal f) a -
    smoothedLogFunctional V a)).trans (happrox.trans hlog)
  have hidentity := smoothedLogFunctional_eq V ha
  have hh : smoothedLogFunctional (uniformDiagonal f) a/2 ≤
      rate V - gap G η ρ/16 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hh (sq_nonneg (n : ℝ))
  have hcost := rate_averaged_uniformDiagonal_le b f
  refine ⟨b, ?_⟩
  nlinarith


end Coarse

section Counting

variable {n : ℕ} [DecidableEq G] {p : ℕ} [Fact p.Prime]

/-- The exact finite far-weight estimate before its fixed prefactor is absorbed. -/
theorem farRegularMass_le_finite_types (hG : IsAddPGroup p G) {ρ η a θ : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (ha : 0 < a) (hθ : 0 < θ)
    (hηθ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/8)
    (hρθ : Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ RegularTraceGap.characterGap G*ρ)
    (hsmooth : (Fintype.card G : ℝ)^3*a^2/2 + (Fintype.card G : ℝ)*a ≤ gap G η ρ/16)
    (hlog : a⁻¹*Real.sqrt (10*(Fintype.card G : ℝ)^3*θ) ≤ gap G η ρ/16)
    {m : ℕ} (hm : 1 < (m : ℝ)*θ^2) (hna : 2/((n : ℝ)+1) ≤ a) :
    farRegularMass p ρ η n G ≤
      Real.exp (-gap G η ρ/16*((n : ℝ)+1)^2 +
        |Real.log ((Fintype.card G : ℝ)*a)|/2*((n : ℝ)+1)) *
        (4^m : ℕ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^((4^m)*(4^m)*Fintype.card G) := by
  let E := Real.exp (-gap G η ρ/16*((n : ℝ)+1)^2 +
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
        _ ≤ Real.exp (partitionRate b f - gap G η ρ/16*((n : ℝ)+1)^2 +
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
      Real.exp (-gap G η ρ/32*((n : ℝ)+1)^2) := by
  obtain ⟨a, θ, ha, hθ, hηθ, hρθ, hsmooth, hlog⟩ := exists_scales (G := G) hη hρ
  obtain ⟨m, hm'⟩ := exists_nat_gt (1/θ^2)
  have hm : 1 < (m : ℝ)*θ^2 := (div_lt_iff₀ (sq_pos_of_pos hθ)).mp hm'
  let K : ℕ := 4^m
  let L : ℕ := K*K*Fintype.card G
  let d := gap G η ρ
  let C : ℝ := |Real.log ((Fintype.card G : ℝ)*a)|/2 + K + 2*L
  have hd : 0 < d := gap_pos hη hρ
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
  have hβ : 0 < gap G η ρ/32 := div_pos (gap_pos hη hρ) (by norm_num)
  apply squeeze_zero' (Eventually.of_forall (fun n => farRegularMass_nonneg p ρ η n))
    (farRegularMass_eventually_le hG hρ hη)
  simpa only [neg_div] using gaussian_tendsto_zero hβ

end Counting

end Hypertrees.Manuscript.GraphonFarMass
