import Hypertrees.QuantitativeEstimates
import Hypertrees.MainTheorems
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Error bounds for the unmarked surjection moment at the end of the proof
of Proposition 3.1. The tree with index n has n+1 vertices. -/

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

open CochainClass CochainRealized CochainConcentration CochainWeightPolynomial

variable {p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G]

def unmarkedMoment (p : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ) : ℝ :=
  (Hypertree.law n).expect fun T => (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ)

private theorem moment_split (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {n : ℕ} (hn : 3 ≤ n) :
    unmarkedMoment p G n = regularMass p ρ n G +
      (Hypertree.law n).expect (fun T => (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ)) := by
  classical
  have h := Hypertree.primary_marked_moment_eq_cochain_sum hn hG (fun _ => (1 : ℝ))
  simp only [Hypertree.primaryMarkedSum_one, mul_one] at h
  calc
    _ = ∑ c : SurjectiveClass n G,
          CochainMoments.descentProbability (BoundaryModel.law n) c.val := h
    _ = ∑ c : SurjectiveClass n G,
          (regularWeight p ρ n c + exceptionalWeight p ρ n c) :=
      Finset.sum_congr rfl fun c _ => (regular_add_exceptional p ρ n c).symm
    _ = (∑ c : SurjectiveClass n G, regularWeight p ρ n c) +
          ∑ c : SurjectiveClass n G, exceptionalWeight p ρ n c := by rw [Finset.sum_add_distrib]
    _ = _ := congrArg₂ (fun x y : ℝ => x+y) (sum_regularWeight_eq (n := n) hG hρ)
      (expect_exceptionalCount (p := p) (G := G) ρ n).symm

private theorem small_mass_rate (hp : Odd p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      positiveSmallMass ρ n (ZMod p) ≤ A / ((n : ℝ)+1)^2 := by
  have hodd : Odd (Fintype.card (ZMod p)) := by simpa only [ZMod.card] using hp
  obtain ⟨τ,hτ,C,hC,hbound⟩ := SupportPlacement.exists_supportMass_quadratic hodd
  let ρ : ℝ := min τ (1/8)
  let w := fun s : ℕ => (s : ℝ)^2 * Real.exp (-(1/16 : ℝ)*s)
  have hw : Summable w := Real.summable_pow_mul_exp_neg_nat_mul 2 (by norm_num : 0 < (1/16 : ℝ))
  have hw0 (s : ℕ) : 0 ≤ w s := by dsimp [w]; positivity
  refine ⟨ρ,lt_min hτ (by norm_num),min_le_right _ _, C * ∑' s, w s,
    mul_nonneg hC.le (tsum_nonneg hw0), ?_⟩
  filter_upwards [hbound] with n hn
  apply (positiveSmallMass_mono (min_le_left τ (1/8)) n (ZMod p)).trans
  rw [positiveSmallMass_eq_support_sum]
  let S := (Finset.univ : Finset (CochainClass (n+1) (ZMod p))).image minSupport
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  calc
    _ ≤ ∑ s ∈ S, (C/N^2) * w s := by
      apply Finset.sum_le_sum
      intro s _
      split_ifs with hs
      · apply (hn s hs.1 hs.2).trans
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (((s:ℝ)/(n+1:ℕ))^2)) hC.le)
          (Real.exp_pos (-(1/16:ℝ)*s)).le
        apply h.trans_eq
        simp only [N, w, Nat.cast_add, Nat.cast_one, div_pow]
        ring
      · exact mul_nonneg (div_nonneg hC.le (sq_nonneg N)) (hw0 s)
    _ = (C/N^2) * ∑ s ∈ S, w s := (Finset.mul_sum _ _ _).symm
    _ ≤ (C/N^2) * ∑' s, w s := mul_le_mul_of_nonneg_left
      (hw.sum_le_tsum S fun s _ => hw0 s) (div_nonneg hC.le (sq_nonneg N))
    _ = _ := by dsimp [N]; ring

private theorem scalar_exceptional {n : ℕ} (Y : Set (Triangle (n+1))) (ρ : ℝ) :
    exceptionalCount Y p ρ (ZMod p) ≤ positiveSmallCount (G := ZMod p) Y
      (ρ*((n+1 : ℕ) : ℝ)^2) := by
  classical
  unfold exceptionalCount positiveSmallCount
  apply count_mono
  intro c hc
  obtain ⟨hs,hr⟩ := hc
  change ¬Regular p ρ c at hr
  rw [regular_iff_postcompose] at hr
  push Not at hr
  obtain ⟨π,hπ,hsmall⟩ := hr
  let e := AddEquiv.ofBijective π
    ⟨(Finite.injective_iff_surjective_of_equiv (Equiv.refl (ZMod p))).2 hπ,hπ⟩
  have hinv : postcompose e.symm.toAddMonoidHom (postcompose π c) = c := by
    apply (homEquiv n (ZMod p)).injective
    ext z
    change evaluate (postcompose e.symm.toAddMonoidHom (postcompose π c)) z = evaluate c z
    simp only [evaluate_postcompose, AddMonoidHom.comp_apply]
    exact e.symm_apply_apply _
  have hle := postcompose_minSupport_le e.symm.toAddMonoidHom (postcompose π c)
  rw [hinv] at hle
  constructor
  · apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨z,hz'⟩ := hs (1 : ZMod p)
    rw [(minSupport_eq_zero_iff c).mp hz, evaluate_mk] at hz'
    simpa [CycleLattice.evaluate, Cochain.curl] using hz'
  · exact (Nat.cast_le.mpr hle).trans hsmall

private theorem abs_sum_error {x y R B : ℝ} (hx : |x - 1| ≤ R)
    (hy : 0 ≤ y) (hb : y ≤ B) : |x + y - 1| ≤ R + B := by
  rw [show x + y - 1 = (x - 1) + y by ring]
  exact (abs_add_le _ _).trans (add_le_add hx ((abs_of_nonneg hy).le.trans hb))

private theorem moment_error (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {n : ℕ} (hn : 3 ≤ n) {R B : ℝ}
    (hr : |regularMass p ρ n G - 1| ≤ R)
    (he : (Hypertree.law n).expect (fun T => (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ)) ≤ B) :
    |unmarkedMoment p G n - 1| ≤ R+B := by
  rw [moment_split (n := n) hG hρ hn]
  let E := (Hypertree.law n).expect (fun T => (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ))
  have hE : 0 ≤ E := (Hypertree.law n).expect_nonneg fun _ => Nat.cast_nonneg _
  exact abs_sum_error hr hE he

private theorem fourth_le_second {N C : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) :
    C/N^4 ≤ C/N^2 :=
  div_le_div_of_nonneg_left hC (sq_pos_of_pos (zero_lt_one.trans_le hN))
    (pow_le_pow_right₀ hN (by decide : 2 ≤ 4))

private theorem scalar_exceptional_expectation (ρ : ℝ) (n : ℕ) :
    (Hypertree.law n).expect (fun T =>
      (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ (ZMod p) : ℝ)) ≤
      positiveSmallMass ρ n (ZMod p) := by
  rw [← expect_positiveSmallCount ρ n (ZMod p)]
  apply (Hypertree.law n).expect_mono
  intro T
  exact Nat.cast_le.mpr (scalar_exceptional (p := p) (n := n)
    (T.faces : Set (Triangle (n+1))) ρ)

set_option maxHeartbeats 1600000 in
/-- The unmarked scalar-target moment has error O_p((n+1)⁻²). -/
theorem scalar_surjection_moment_rate (hp : Odd p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |unmarkedMoment p (ZMod p) n - 1| ≤ C / ((n : ℝ)+1)^2 := by
  classical
  obtain ⟨ρ,hρ,hρ',A,hA,hS⟩ := small_mass_rate hp
  have hG := residue_isAddPGroup p
  have hq : 2 ≤ Fintype.card (ZMod p) := by simpa only [ZMod.card] using (Fact.out : p.Prime).two_le
  obtain ⟨B,hB,hR⟩ := QuantitativeEstimates.regular_mass_fourth (p := p) (G := ZMod p) hG hq
  refine ⟨B+A,add_nonneg hB hA,?_⟩
  filter_upwards [hS,hR ρ hρ hρ', eventually_ge_atTop (3:ℕ)] with n hs hr hn
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hreg := hr.trans (fourth_le_second hN hB)
  have hexc := (scalar_exceptional_expectation (p := p) ρ n).trans hs
  rw [add_div]
  exact moment_error (n := n) hG hρ.le hn hreg hexc

private theorem residue_power_bounded (hp : Odd p) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, residueMoment p k n ≤ B := by
  let G' := Fin k → ZMod p
  let B : ℝ := Fintype.card (AddSubgroup G')
  have h := Hypertree.hom_moment_limit_of_marked
    (p := p) (fun C => Hypertree.propositionC hp C.isAddPGroup) G' (residueTuple_isAddPGroup p k)
  refine ⟨B+1,by dsimp [B]; positivity,?_⟩
  filter_upwards [(tendsto_order.mp h).2 (B+1) (by change B < B+1; linarith)] with n hn
  apply le_trans _ hn.le
  apply (Hypertree.law n).expect_mono
  intro T
  apply le_of_eq
  change (Nat.card (T.Homology →+ ZMod p) : ℝ)^k = (Nat.card (T.PrimaryHomology p →+ G') : ℝ)
  rw [← Nat.cast_pow, ← ExceptionalCounting.homPi_card (p := p) T.Homology k,
    PrimaryComponent.card_hom (H := T.Homology) (residueTuple_isAddPGroup p k)]

/-- Split at X = t. On the upper tail, X ≤ X^(l+1)/S whenever S ≤ t^l. -/
private theorem truncated_expectation {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (P : Ω → Prop) (X : Ω → ℝ) (hX : ∀ x, 0 ≤ X x)
    {t S : ℝ} (ht : 0 ≤ t) (hS : 0 < S) (l : ℕ) (hscale : S ≤ t^l) :
    μ.expect (fun x => if P x then X x else 0) ≤
      t * μ.prob P + (1/S) * μ.expect (fun x => (X x)^(l+1)) := by
  classical
  rw [← FiniteLaw.expect_indicator, ← FiniteLaw.expect_const_mul, ← FiniteLaw.expect_const_mul,
    ← FiniteLaw.expect_add]
  apply μ.expect_mono
  intro x
  by_cases h : P x
  · simp only [h,ite_true,mul_one]
    by_cases hx : X x ≤ t
    · exact hx.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg (hX x) _)))
    · have hpow := hscale.trans (pow_le_pow_left₀ ht (le_of_not_ge hx) l)
      have htail : X x ≤ (X x)^(l+1)/S := (le_div_iff₀ hS).mpr (by
        simpa only [pow_succ,mul_comm] using mul_le_mul_of_nonneg_right hpow (hX x))
      calc
        _ ≤ (1/S)*(X x)^(l+1) := htail.trans_eq (by ring)
        _ ≤ _ := le_add_of_nonneg_left ht
  · simp only [h,ite_false,mul_zero,zero_add]
    exact mul_nonneg (by positivity) (pow_nonneg (hX x) _)

/-- A nonzero small residue class contributes at least one to the positive count. -/
private theorem small_event_prob {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) :
    (Hypertree.law n).prob (fun T => 1 < smallCount (G := ZMod p)
      (T.faces : Set (Triangle (n+1))) (ρ*((n+1 : ℕ) : ℝ)^2)) ≤
      positiveSmallMass ρ n (ZMod p) := by
  rw [← FiniteLaw.expect_indicator, ← expect_positiveSmallCount ρ n (ZMod p)]
  apply (Hypertree.law n).expect_mono
  intro T
  have heq := smallCount_eq_one_add (G := ZMod p) (T.faces : Set (Triangle (n+1)))
    (mul_nonneg hρ (sq_nonneg ((n+1 : ℕ) : ℝ)))
  split_ifs with h
  · have hb : 1 ≤ positiveSmallCount (G := ZMod p)
        (T.faces : Set (Triangle (n+1))) (ρ*((n+1 : ℕ) : ℝ)^2) := by omega
    exact_mod_cast hb
  · exact Nat.cast_nonneg _

private theorem exceptional_count_real_le (hG : IsAddPGroup p G)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℕ} (hd : Nat.card G = p^d) {n : ℕ}
    (T : Hypertree n) :
    (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ) ≤
      @ite ℝ (1 < smallCount (G := ZMod p) (T.faces : Set (Triangle (n+1)))
        (ρ*((n+1 : ℕ) : ℝ)^2)) (Classical.propDecidable _)
        ((residueCount (T.faces : Set (Triangle (n+1))) p : ℝ)^d) 0 := by
  have hi := exceptionalCount_le_indicator (T.faces : Set (Triangle (n+1))) hG hρ hd
  split_ifs with h
  · simp only [ite_eq_left h] at hi
    exact_mod_cast hi
  · simp only [ite_eq_right h] at hi
    exact_mod_cast hi

private theorem truncation_from_bounds {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (P : Ω → Prop) (X F : Ω → ℝ) (htail : ∀ x, 0 ≤ X x)
    {t S Q B : ℝ} (l : ℕ) (ht : 0 ≤ t) (hS : 0 < S) (hscale : S ≤ t^l)
    (hpoint : ∀ x, F x ≤ @ite ℝ (P x) (Classical.propDecidable _) (X x) 0)
    (hprob : μ.prob P ≤ Q) (hmom : μ.expect (fun x => X x^(l+1)) = B) :
    μ.expect F ≤ t*Q + (1/S)*B := by
  have hmono : μ.expect F ≤
      μ.expect (fun x => @ite ℝ (P x) (Classical.propDecidable _) (X x) 0) :=
    μ.expect_mono hpoint
  refine hmono.trans ((truncated_expectation μ P X htail ht hS l hscale).trans ?_)
  rw [hmom]
  exact add_le_add (mul_le_mul_of_nonneg_left hprob ht) le_rfl

/-- Truncate the residue count on the exceptional event at the level t. -/
private theorem exceptional_truncation (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {d : ℕ} (hd : Nat.card G = p^d) (n l : ℕ) {t S : ℝ}
    (ht : 0 ≤ t) (hS : 0 < S) (hscale : S ≤ t^l) :
    (Hypertree.law n).expect (fun T =>
      (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ)) ≤
      t * positiveSmallMass ρ n (ZMod p) + (1/S) * residueMoment p (d*(l+1)) n := by
  let P : Hypertree n → Prop := fun T => 1 < smallCount (G := ZMod p)
    (T.faces : Set (Triangle (n+1))) (ρ*((n+1 : ℕ) : ℝ)^2)
  let D : Hypertree n → ℕ := fun T => residueCount (T.faces : Set (Triangle (n+1))) p
  let X : Hypertree n → ℝ := fun T => (D T : ℝ)^d
  let F : Hypertree n → ℝ := fun T =>
    (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ)
  let μ := Hypertree.law n
  have htail : ∀ T, 0 ≤ X T := fun T => pow_nonneg (Nat.cast_nonneg (D T)) d
  have hpoint : ∀ T, F T ≤ @ite ℝ (P T) (Classical.propDecidable _) (X T) 0 :=
    fun T => exceptional_count_real_le hG hρ hd T
  have hprob : μ.prob P ≤ positiveSmallMass ρ n (ZMod p) :=
    small_event_prob (p := p) hρ n
  have hmom : μ.expect (fun T => (X T)^(l+1)) = residueMoment p (d*(l+1)) n := by
    change μ.expect (fun T => ((D T : ℝ)^d)^(l+1)) =
      μ.expect (fun T => (D T : ℝ)^(d*(l+1)))
    exact congrArg μ.expect (funext fun T => (pow_mul (D T : ℝ) d (l+1)).symm)
  exact truncation_from_bounds μ P X F htail l ht hS hscale hpoint hprob hmom

private theorem cutoff_power {N δ : ℝ} {l : ℕ} (hN : 1 ≤ N) (hδl : 2 ≤ δ*(l : ℝ)) :
    N^2 ≤ (N^δ)^l := by
  have hN0 := zero_lt_one.trans_le hN
  calc
    N^2 = N^(2 : ℝ) := (Real.rpow_natCast N 2).symm
    _ ≤ N^(δ*(l : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN hδl
    _ = (N^δ)^l := by rw [Real.rpow_mul hN0.le, Real.rpow_natCast]

private theorem combine_rate_bounds {N δ C A B : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) :
    C/N^2 + (N^δ*(A/N^2) + (1/N^2)*B) ≤ (C+A+B)*N^(δ-2) := by
  have hN0 := zero_lt_one.trans_le hN
  have ht : 1 ≤ N^δ := Real.one_le_rpow hN hδ
  have hCB : C+B ≤ N^δ*(C+B) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (add_nonneg hC hB)
  rw [Real.rpow_sub hN0, Real.rpow_two]
  calc
    _ = ((C+B) + N^δ*A)/N^2 := by ring
    _ ≤ (N^δ*(C+B) + N^δ*A)/N^2 :=
      div_le_div_of_nonneg_right (add_le_add hCB le_rfl) (sq_nonneg N)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- For every fixed finite abelian p-group, the unmarked moment has error
O_{G,δ}((n+1)^(δ-2)) for 0 < δ < 1. -/
theorem surjection_moment_rate (hp : Odd p) (hG : IsAddPGroup p G)
    {δ : ℝ} (hδ : 0 < δ) (_hδ' : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |unmarkedMoment p G n - 1| ≤ C * ((n : ℝ)+1)^(δ-2) := by
  classical
  rcases subsingleton_or_nontrivial G with htr | hnt
  · letI := htr
    refine ⟨0, le_rfl, Eventually.of_forall fun n => ?_⟩
    have h (T : Hypertree n) : (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) = 1 := by
      letI := uniqueSurjectionTrivial (T.PrimaryHomology p) G
      simp
    simp only [unmarkedMoment, h, FiniteLaw.expect_const,sub_self, abs_zero,zero_mul,le_refl]
  letI := hnt
  obtain ⟨d,_,hd⟩ := hG.nontrivial_iff_card.mp hnt
  obtain ⟨l,hl⟩ := exists_nat_ge (2/δ)
  have hδl : 2 ≤ δ*(l:ℝ) := by simpa [mul_comm] using (div_le_iff₀ hδ).mp hl
  obtain ⟨ρ,hρ,hρ',A,hA,hsmall⟩ := small_mass_rate hp
  obtain ⟨B,hB,hbound⟩ := residue_power_bounded hp (d*(l+1))
  obtain ⟨C,hC,hregular⟩ := QuantitativeEstimates.regular_mass_fourth hG
    (show 2 ≤ Fintype.card G from Fintype.one_lt_card)
  refine ⟨C+A+B,add_nonneg (add_nonneg hC hA) hB,?_⟩
  filter_upwards [hsmall,hbound,hregular ρ hρ hρ',eventually_ge_atTop (3:ℕ)] with n hs hb hr hn
  let N : ℝ := (n : ℝ) + 1
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ht : 0 ≤ N^δ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) δ).le
  have hS : 0 < N^2 := sq_pos_of_pos (zero_lt_one.trans_le hN)
  have hex := exceptional_truncation hG hρ.le hd n l ht hS (cutoff_power hN hδl)
  have hE := hex.trans (add_le_add (mul_le_mul_of_nonneg_left hs ht)
    (mul_le_mul_of_nonneg_left hb (div_nonneg zero_le_one hS.le)))
  exact (moment_error (n := n) hG hρ.le hn (hr.trans (fourth_le_second hN hC)) hE).trans
    (combine_rate_bounds hN hδ.le hC hB)

end Hypertrees.Manuscript
