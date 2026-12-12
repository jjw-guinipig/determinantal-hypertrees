import Hypertrees.DenseRegularMass

/-!
Quantitative coefficient and regular-mass bounds (Lemmas 4.1 and 3.2).
The native cochain model with index n has n+1 vertices.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

namespace Hypertrees.QuantitativeEstimates

open CochainCoefficients CoefficientCutoffSummation CochainWeightPolynomial FiniteCochainKernel

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem familyEdges_le_pairs {n : ℕ} (S : Finset (Triangle n)) :
    (familyEdges S).card ≤ (familyVertices S).card.choose 2 := by
  let V := familyVertices S
  let index := (V.orderIsoOfFin rfl).symm
  let restrictEdge (e : familyEdges S) : Edge V.card :=
    ⟨(index (leftVertex S e), index (rightVertex S e)),
      index.strictMono (show leftVertex S e < rightVertex S e from e.val.property)⟩
  have hinj : Function.Injective restrictEdge := by
    intro a b h
    have hl : leftVertex S a = leftVertex S b :=
      index.injective (congrArg (fun e : Edge V.card => e.val.1) h)
    have hr : rightVertex S a = rightVertex S b :=
      index.injective (congrArg (fun e : Edge V.card => e.val.2) h)
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val hl) (congrArg Subtype.val hr)))
  simpa only [Fintype.card_coe, card_edge, V] using Fintype.card_le_of_injective restrictEdge hinj

private theorem small_degree_impossible {k v : ℕ} (hk : 4 ≤ k) (hv : v ≤ 5)
    (hcount : k + v ≤ v.choose 2 + 1) (hinc : 2*v ≤ k + 2) : False := by
  interval_cases v <;> norm_num [Nat.choose] at hcount <;> omega

private theorem no_small_connected (n k : ℕ) (hk : k < 10) :
    connectedCoefficient n k G = 0 := by
  by_cases h₄ : k < 4
  · exact connectedCoefficient_eq_zero_of_lt_four n k h₄
  have hempty : contributingConnected n k G = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hcard, hconn, hwt⟩ := (Finset.mem_filter.mp hS).2
    have hr := connected_cycle_rank_bound S hconn (nonzero_summand_boundary_independent (G := G) S hwt)
    have hpairs := familyEdges_le_pairs S
    have hv := contributingConnected_vertices (G := G) k S hS
    let v := (familyVertices S).card
    have hv5 : v ≤ 5 := by dsimp [v]; omega
    have hc : k + v ≤ v.choose 2 + 1 := by
      calc
        k + v = S.card + v := congrArg (fun j : ℕ => j + v) hcard.symm
        _ ≤ (familyEdges S).card + 1 := hr
        _ ≤ v.choose 2 + 1 := Nat.add_le_add_right hpairs 1
    have hvk : 2 * v ≤ k + 2 := by dsimp [v]; omega
    exact small_degree_impossible (k := k) (v := v) (by omega) hv5 hc hvk
  simp [connectedCoefficient, hempty]

private theorem fixed_degree_fourth (n k : ℕ) (hn : 1 ≤ n) :
    connectedCoefficient n k G ≤ fixedDegreeConstant k G / (n : ℝ)^4 := by
  by_cases hk : k < 10
  · rw [no_small_connected n k hk]
    unfold fixedDegreeConstant
    positivity
  let m := 1 + k/2
  have hmk : m + 4 ≤ k := by dsimp [m]; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hp : ((n : ℝ)+1)^m * (n : ℝ)^4 ≤ (2 : ℝ)^m * (n : ℝ)^k := by
    calc
      _ ≤ (2*(n : ℝ))^m * (n : ℝ)^4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) m) (by positivity)
      _ = (2 : ℝ)^m * (n : ℝ)^(m+4) := by rw [mul_pow, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hmk) (by positivity)
  have hratio := (div_le_div_iff₀ (pow_pos hpos k) (pow_pos hpos 4)).mpr hp
  let A : ℝ := (2+k/2 : ℕ) * (2 : ℝ)^(m^3) * (3*(Fintype.card G : ℝ))^k
  calc
    _ ≤ A * (((n : ℝ)+1)^m / (n : ℝ)^k) := by
      convert connectedCoefficient_le (G := G) n k using 1
      dsimp [A,m]
      push_cast
      rw [div_pow]
      ring
    _ ≤ A * ((2 : ℝ)^m / (n : ℝ)^4) :=
      mul_le_mul_of_nonneg_left hratio (by dsimp [A]; positivity)
    _ = _ := by dsimp [fixedDegreeConstant,A,m]; ring

private theorem large_degree_fourth {C : ℝ} (hC : 1 ≤ C) {n k : ℕ} (hn : 1 ≤ n)
    (hk : 336 ≤ k) (hs : Real.sqrt (k : ℝ) / (n : ℝ) ≤ scale C) :
    (n : ℝ)^2 * C^k * (Real.sqrt (k : ℝ)/(n : ℝ))^(k/28) ≤
      ((2*C)^56 / (n : ℝ)^4) * ((k : ℝ)^3 * (1/2 : ℝ)^k) := by
  let x := Real.sqrt (k : ℝ)/(n : ℝ)
  have hx : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := hs.trans (scale_le_one hC)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hle : x^(k/28-6) ≤ (scale C)^(k/56) := by
    calc
      _ ≤ x^(k/56) := pow_le_pow_of_le_one hx hx1 (by omega)
      _ ≤ _ := pow_le_pow_left₀ hx hs _
  have hx6 : (n : ℝ)^2 * x^6 = (k : ℝ)^3 / (n : ℝ)^4 := by
    dsimp [x]
    rw [div_pow, show (Real.sqrt (k : ℝ))^6 = (k : ℝ)^3 by
      rw [show (6:ℕ)=2*3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]]
    field_simp
  have hdecomp : k/28 = 6 + (k/28-6) := by omega
  have hpow : x^(k/28) = x^6*x^(k/28-6) :=
    (congrArg (fun j : ℕ => x^j) hdecomp).trans (pow_add _ _ _)
  calc
    _ = ((n : ℝ)^2 * x^6) * (C^k * x^(k/28-6)) := by
      change (n : ℝ)^2 * C^k * x^(k/28) = _
      rw [hpow]
      ring
    _ ≤ ((n : ℝ)^2 * x^6) * (C^k * (scale C)^(k/56)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
    _ ≤ ((n : ℝ)^2 * x^6) * ((2*C)^56 * (1/2 : ℝ)^k) :=
      mul_le_mul_of_nonneg_left (block_geometric_bound hC k) (by positivity)
    _ = _ := by rw [hx6]; ring

private def tailWeight (k : ℕ) : ℝ := (k : ℝ)^3 * (1/2 : ℝ)^k

private def coefficientBudget (G : Type*) [Fintype G] : ℝ :=
  (∑ k ∈ Finset.range 336, fixedDegreeConstant k G) +
    (2 * coefficientConstant G)^56 * ∑' k, tailWeight k

private theorem connected_sum_fourth {n K : ℕ} (hn : 1 ≤ n)
    (hK : (K : ℝ) ≤ coefficientCutoff G * (n : ℝ)^2) :
    ∑ k ∈ Finset.range (K+1), connectedCoefficient n k G ≤ coefficientBudget G / (n : ℝ)^4 := by
  let C := coefficientConstant G
  let D := (2*C)^56
  have hC : 1 ≤ C := one_le_coefficientConstant G
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : Summable tailWeight :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (by norm_num : ‖(1/2 : ℝ)‖ < 1)
  have ht0 (k : ℕ) : 0 ≤ tailWeight k := by unfold tailWeight; positivity
  let a := fun k => fixedDegreeConstant k G
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a,fixedDegreeConstant]; positivity
  have point (k : ℕ) (hk : k ∈ Finset.range (K+1)) :
      connectedCoefficient n k G ≤ ((if k < 336 then a k else 0) + D*tailWeight k)/(n : ℝ)^4 := by
    by_cases hsmall : k < 336
    · rw [if_pos hsmall]
      exact (fixed_degree_fourth n k hn).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hD (ht0 k))) (by positivity))
    · rw [if_neg hsmall, zero_add]
      have hkn : (k : ℝ) ≤ (scale C)^2 * (n : ℝ)^2 :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans hK
      have hs : Real.sqrt (k : ℝ)/(n : ℝ) ≤ scale C := by
        apply (div_le_iff₀ hnR).2
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (scale_pos hC).le hnR.le)).mp
        rw [Real.sq_sqrt (by positivity), mul_pow]
        exact hkn
      calc
        _ ≤ _ := connectedCoefficient_le_normalized (G := G) n k hn (by omega)
        _ ≤ _ := large_degree_fourth hC hn (by omega) hs
        _ = _ := by dsimp [tailWeight,D,C]; ring
  have hsum : (∑ k ∈ (Finset.range (K+1)).filter (fun k => k < 336), a k)
      ≤ ∑ k ∈ Finset.range 336, a k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    · exact fun k _ _ => ha k
  calc
    _ ≤ _ := Finset.sum_le_sum point
    _ = ((∑ k ∈ (Finset.range (K+1)).filter (fun k => k < 336), a k) +
        D * ∑ k ∈ Finset.range (K+1), tailWeight k) / (n : ℝ)^4 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add hsum (mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun k _ => ht0 k)) hD))
      (by positivity)

private theorem exp_increment_le {x B : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) :
    Real.exp x - 1 ≤ Real.exp B * x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) hx
  linarith

/-- Lemma 4.1, uniformly over every smaller cutoff. The denominator is the fourth
power of the actual vertex count, and the sum uses the actual cochain polynomial. -/
theorem coefficient_sum_fourth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n K : ℕ,
      (K : ℝ) ≤ coefficientCutoff G * ((n : ℝ)+1)^2 →
      (∑ k ∈ Finset.Icc 1 K, meanCoefficient n k G) ≤ C / ((n : ℝ)+1)^4 := by
  let B := coefficientBudget G
  have hB : 0 ≤ B := by
    dsimp [B,coefficientBudget]
    apply add_nonneg
    · exact Finset.sum_nonneg (fun k _ => by unfold fixedDegreeConstant; positivity)
    · exact mul_nonneg (by positivity) (tsum_nonneg (fun k => by unfold tailWeight; positivity))
  refine ⟨Real.exp B * B, mul_nonneg (Real.exp_pos _).le hB, ?_⟩
  intro n K hK
  let x := ∑ k ∈ Finset.range (K+1), connectedCoefficient (n+1) k G
  have hx : 0 ≤ x := Finset.sum_nonneg (fun k _ => connectedCoefficient_nonneg _ _)
  have hx4 : x ≤ B / ((n : ℝ)+1)^4 := by
    have hb := connected_sum_fourth (G := G) (n := n+1) (K := K) (by omega)
    simpa only [Nat.cast_succ] using hb (by simpa only [Nat.cast_succ] using hK)
  have hxB : x ≤ B := hx4.trans <| (div_le_iff₀ (by positivity)).mpr <| by
    have hp : (1 : ℝ) ≤ ((n : ℝ)+1)^4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ)+1)
    simpa using mul_le_mul_of_nonneg_left hp hB
  calc
    _ = ∑ k ∈ Finset.Icc 1 K, (FiniteLaw.uniform : FiniteLaw (Edge (n+1) → G)).expect
        (fun a => (determinantPolynomial a).coeff k) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold meanCoefficient UniformCochains.law
      rw [FiniteLaw.expect_map]
      simp_rw [polynomial_of_labels]
    _ ≤ Real.exp x - 1 := positive_coefficient_sum_le_exp_sub_one _ _
    _ ≤ Real.exp B * x := exp_increment_le hx hxB
    _ ≤ Real.exp B * (B / ((n : ℝ)+1)^4) :=
      mul_le_mul_of_nonneg_left hx4 (Real.exp_pos _).le
    _ = _ := by ring

/-- The absolute error in Lemma 4.1 at a fixed positive quadratic cutoff. -/
theorem lemma41 :
    ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |∑ k ∈ Finset.Icc 1 ⌊α*((n : ℝ)+1)^2⌋₊, meanCoefficient n k G| ≤
        C / ((n : ℝ)+1)^4 := by
  obtain ⟨C,hC,h⟩ := coefficient_sum_fourth (G := G)
  refine ⟨coefficientCutoff G, coefficientCutoff_pos G, C, hC, ?_⟩
  intro n
  have hpos (k : ℕ) : 0 ≤ meanCoefficient n k G :=
    CochainWeightPolynomial.expected_coefficient_nonneg k
  rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ => hpos k))]
  exact h n _ (Nat.floor_le (mul_nonneg (coefficientCutoff_pos G).le (sq_nonneg _)))

private theorem gaussian_fourth {b N : ℝ} (hb : 0 < b) (hN : 0 < N) :
    Real.exp (-b*N^2) ≤ (4/b^2)/N^4 := by
  let t := b*N^2/2
  have ht : 0 < t := by dsimp [t]; positivity
  have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hs := pow_le_pow_left₀ ht.le he 2
  have hpow : (Real.exp t)^2 = Real.exp (b*N^2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  rw [hpow] at hs
  rw [show -b*N^2 = -(b*N^2) by ring, Real.exp_neg]
  have hi : 1 / Real.exp (b*N^2) ≤ 1 / t^2 :=
    (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos ht)).mpr (by simpa using hs)
  calc
    _ = 1 / Real.exp (b*N^2) := by ring
    _ ≤ 1/t^2 := hi
    _ = _ := by dsimp [t]; field_simp <;> ring

private theorem gaussian_eventually_unit_fourth {g : ℝ} (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-g*((n : ℝ)+1)^2) ≤ 1/((n : ℝ)+1)^4 := by
  let b := g / 2
  have hb : 0 < b := half_pos hg
  have hlim := gaussian_tendsto_zero hb
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < b^2/4 by positivity))]
    with n hn
  let N := (n : ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hsmall : Real.exp (-b*N^2) ≤ b^2/4 := le_of_lt hn
  calc
    _ = Real.exp (-b*N^2) * Real.exp (-b*N^2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [b,N]
      ring
    _ ≤ ((4/b^2)/N^4) * (b^2/4) :=
      mul_le_mul (gaussian_fourth hb hN) hsmall (Real.exp_pos _).le (by positivity)
    _ = _ := by dsimp [N]; field_simp <;> ring

private theorem envelope_gaussian_of_envelope {ε : ℝ} (hε : 0 < ε)
    (hEnvelope : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      analyticEnvelope (smallCharacterSet n G ε) ≤
        Real.exp (δ * ((n : ℝ) + 1)^2)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      analyticEnvelope (smallCharacterSet n G ε) / (2 : ℝ)^(smallCharacterDegreeCutoff n G ε)
        ≤ 2 * Real.exp (-d*((n : ℝ)+1)^2) := by
  let α := smallCharacterCutoff G ε
  let d := α * Real.log 2 / 2
  have hα : 0 < α := smallCharacterCutoff_pos hε
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  filter_upwards [hEnvelope d hd] with n hn
  let K := smallCharacterDegreeCutoff n G ε
  have hfloor : α*((n : ℝ)+1)^2 ≤ (K : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hpow : (2 : ℝ)^K = Real.exp ((K : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp : d*((n : ℝ)+1)^2 - (K : ℝ)*Real.log 2 ≤ Real.log 2 - d*((n : ℝ)+1)^2 := by
    have h := mul_le_mul_of_nonneg_right hfloor hlog.le
    dsimp [d]
    nlinarith
  calc
    _ ≤ Real.exp (d*((n : ℝ)+1)^2) / (2 : ℝ)^K := div_le_div_of_nonneg_right hn (by positivity)
    _ = Real.exp (d*((n : ℝ)+1)^2 - (K : ℝ)*Real.log 2) := by rw [hpow,Real.exp_sub]
    _ ≤ Real.exp (Real.log 2 - d*((n : ℝ)+1)^2) := Real.exp_le_exp.mpr hexp
    _ = _ := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp only [neg_mul]

/-- The quantitative regular-mass conclusion from the two analytic inputs.
The constant is uniform over fixed regularity thresholds; the eventual index
may depend on the threshold. This theorem does not choose an analytic route. -/
theorem regular_mass_fourth_of_envelope_and_far {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hq : 2 ≤ Fintype.card G)
    (hEnvelope : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      analyticEnvelope (smallCharacterSet n G (analyticRadius G)) ≤
        Real.exp (δ * ((n : ℝ) + 1)^2))
    (hFar : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 →
      ∃ g : ℝ, 0 < g ∧ ∀ᶠ n : ℕ in atTop,
        farRegularMass p ρ (analyticRadius G) n G ≤
          Real.exp (-g * ((n : ℝ) + 1)^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 → ∀ᶠ n : ℕ in atTop,
      |regularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 := by
  let ε := analyticRadius G
  have hε : 0 < ε := analyticRadius_pos
  let b := characterTailRate ε / 2
  have hb : 0 < b := half_pos (characterTailRate_pos hε)
  obtain ⟨C,hC,hcoeff⟩ := coefficient_sum_fourth (G := G)
  obtain ⟨d,hd,henv⟩ := envelope_gaussian_of_envelope (G := G) hε hEnvelope
  refine ⟨C + 4/b^2 + 2*(4/d^2) + 1, by positivity, ?_⟩
  intro ρ hρ hρsmall
  obtain ⟨g, hg, hfar⟩ := hFar ρ hρ hρsmall
  filter_upwards [eventually_ge_atTop (3 : ℕ), henv,
    eventually_discarded_low_error_le (G := G) hε,
    hfar, gaussian_eventually_unit_fourth hg]
    with n hn he hbad hfar hunit
  let N := (n : ℝ)+1
  let K := smallCharacterDegreeCutoff n G ε
  let U := smallCharacterSet n G ε
  let m := ∑ c : CochainClass (n+1) G, if c ∈ U then
    CochainMoments.descentProbability (BoundaryModel.law n) c else 0
  have hN : 0 < N := by dsimp [N]; positivity
  have hcut : (K : ℝ) ≤ coefficientCutoff G * N^2 :=
    (smallCharacterDegreeCutoff_le n hε).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hI : Finset.Ico 1 (K+1) = Finset.Icc 1 K := by
    ext k
    simp only [Finset.mem_Ico,Finset.mem_Icc]
    omega
  have hc : (∑ k ∈ Finset.Ico 1 (K+1), meanCoefficient n k G) ≤ C / N^4 := by
    rw [hI]
    exact hcoeff n K hcut
  have he' := he.trans (mul_le_mul_of_nonneg_left (gaussian_fourth hd hN) (by norm_num : (0:ℝ) ≤ 2))
  have hb' := hbad.trans (gaussian_fourth hb hN)
  have hf : farRegularMass p ρ ε n G ≤ 1/N^4 := by
    apply le_trans hfar
    simpa only [N] using hunit
  have herr := restricted_weight_error U hq K
  change |m-1| ≤ (∑ k ∈ Finset.Ico 1 (K+1), meanCoefficient n k G) + _ + _ at herr
  change _ * BinomialPrefixBound.binomialPrefix _ K _ ≤ _ at hb'
  have herr' : |m-1| ≤ C/N^4 + (4/b^2)/N^4 + 2*((4/d^2)/N^4) :=
    herr.trans (add_le_add (add_le_add hc hb') he')
  obtain ⟨hlo,hhi⟩ := regularMass_sandwich (p := p) (G := G)
    (smallCharacterSet_subset_regular (G := G) hρsmall hn)
  change m ≤ regularMass p ρ n G at hlo
  change regularMass p ρ n G ≤ m + farRegularMass p ρ ε n G at hhi
  have hf0 : 0 ≤ 1/N^4 := by positivity
  change |regularMass p ρ n G - 1| ≤ (C + 4/b^2 + 2*(4/d^2) + 1)/N^4
  let E : ℝ := C/N^4 + (4/b^2)/N^4 + 2*((4/d^2)/N^4)
  change |m - 1| ≤ E at herr'
  calc
    |regularMass p ρ n G - 1| ≤ E + 1/N^4 := by
      apply abs_le.mpr
      constructor
      · calc
          -(E + 1/N^4) ≤ -E := neg_le_neg (le_add_of_nonneg_right hf0)
          _ ≤ m - 1 := (abs_le.mp herr').1
          _ ≤ regularMass p ρ n G - 1 := sub_le_sub_right hlo 1
      · calc
          regularMass p ρ n G - 1 ≤ (m + farRegularMass p ρ ε n G) - 1 :=
            sub_le_sub_right hhi 1
          _ = (m - 1) + farRegularMass p ρ ε n G := by ring
          _ ≤ E + 1/N^4 := add_le_add (abs_le.mp herr').2 hf
    _ = (C + 4/b^2 + 2*(4/d^2) + 1)/N^4 := by
      simp only [E, add_div, mul_div_assoc]

/-- Lemma 3.2 via the existing finite-cochain analytic estimates. -/
theorem regular_mass_fourth {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 → ∀ᶠ n : ℕ in atTop,
      |regularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 := by
  apply regular_mass_fourth_of_envelope_and_far (p := p) hq
  · intro δ hδ
    exact analyticEnvelope_eventually_le
      (analyticRadius_pos (G := G)).le analyticRadius_small hδ
  · intro ρ hρ _hρsmall
    refine ⟨regularDefectGap G (analyticRadius G) ρ / 32,
      div_pos (regularDefectGap_pos (analyticRadius_pos (G := G)) hρ) (by norm_num), ?_⟩
    simpa only [neg_div] using
      (farRegularMass_eventually_le hG hρ (analyticRadius_pos (G := G)))

end Hypertrees.QuantitativeEstimates

#print axioms Hypertrees.QuantitativeEstimates.lemma41
#print axioms Hypertrees.QuantitativeEstimates.regular_mass_fourth
