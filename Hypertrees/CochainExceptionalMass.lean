import Hypertrees.CochainExceptionalCounts
import Hypertrees.CochainSmallMoments
import Hypertrees.Manuscript.GraphonCutRegularMass

/-! The exceptional-moment bootstrap for actual random hypertrees.
The sole asymptotic input left here is the explicitly stated small-support
mass bound; the regular contribution is the proved dense estimate. -/

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

namespace Hypertrees.CochainRealized

open CochainClass CochainConcentration CochainWeightPolynomial

variable {p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem expect_exceptionalCount (ρ : ℝ) (n : ℕ) :
    (Hypertree.law n).expect (fun T =>
      (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ)) =
      ∑ c : SurjectiveClass n G, exceptionalWeight p ρ n c := by
  unfold exceptionalCount
  rw [hypertree_expectation_count]
  unfold exceptionalWeight
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun c : CochainClass (n+1) G => c.Surjective)) (by simp)
    (fun c => if Regular p ρ c then 0 else
      CochainMoments.descentProbability (BoundaryModel.law n) c)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hS : Surjective c <;> by_cases hR : Regular p ρ c <;> simp [hS,hR]

def residueMoment (p : ℕ) (k n : ℕ) : ℝ :=
  (Hypertree.law n).expect (fun T =>
    (residueCount (T.faces : Set (Triangle (n+1))) p : ℝ)^k)

theorem residueMoment_le (ρ : ℝ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    residueMoment p k n ≤ 2*regularMass p ρ n (Fin k → ZMod p) +
      (2*(p : ℝ)^k)^k*smallMoment p ρ k n := by
  have h := (Hypertree.law n).expect_mono (fun T =>
    residue_moment_pointwise (p := p) (T.faces : Set (Triangle (n+1))) ρ hk)
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul,
    expect_regularCount] at h
  exact h

theorem exceptionalMass_le_sqrt (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {d : ℕ} (hdpos : 0 < d) (hd : Nat.card G=p^d) (n : ℕ) :
    (∑ c : SurjectiveClass n G, exceptionalWeight p ρ n c) ≤
      Real.sqrt (2*regularMass p ρ n (Fin (2*d) → ZMod p) +
        (2*(p : ℝ)^(2*d))^(2*d)*smallMoment p ρ (2*d) n) *
      Real.sqrt (smallMoment p ρ (2*d) n-1) := by
  let L : Hypertree n → ℕ := fun T => smallCount (G := ZMod p)
    (T.faces : Set (Triangle (n+1))) (ρ*((n+1 : ℕ) : ℝ)^2)
  let D : Hypertree n → ℕ := fun T => residueCount (T.faces : Set (Triangle (n+1))) p
  have hL (T : Hypertree n) : 1 ≤ L T :=
    one_le_smallCount _ (mul_nonneg hρ (sq_nonneg _))
  have hk : 0 < 2*d := by omega
  have hprob := FiniteLaw.prob_count_gt_one_le_moment (Hypertree.law n) L hL hk
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at hprob
  change (Hypertree.law n).prob (fun T => 1 < L T) ≤ smallMoment p ρ (2*d) n-1 at hprob
  have hpoint (T : Hypertree n) :
      (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ) ≤
      if 1 < L T then (D T : ℝ)^d else 0 := by
    have h := exceptionalCount_le_indicator (T.faces : Set (Triangle (n+1))) hG hρ hd
    by_cases hT : 1 < L T
    · simp only [hT,ite_true]
      change exceptionalCount _ _ _ _ ≤ if 1 < L T then D T^d else 0 at h
      rw [ite_eq_left hT] at h
      exact_mod_cast h
    · simp only [hT,ite_false]
      change exceptionalCount _ _ _ _ ≤ if 1 < L T then D T^d else 0 at h
      rw [ite_eq_right hT] at h
      exact_mod_cast h
  have hCS := FiniteLaw.expect_on_event_le_sqrt (Hypertree.law n)
    (fun T => (D T : ℝ)^d) (fun T => 1 < L T)
  have heq : (Hypertree.law n).expect (fun T => ((D T : ℝ)^d)^2)=
      residueMoment p (2*d) n := by
    unfold residueMoment
    congr 1
    funext T
    rw [← pow_mul,Nat.mul_comm]
  rw [heq] at hCS
  calc
    _ = (Hypertree.law n).expect (fun T =>
        (exceptionalCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ)) :=
      by
        exact (expect_exceptionalCount (p := p) (G := G) ρ n).symm
    _ ≤ (Hypertree.law n).expect (fun T => if 1 < L T then (D T : ℝ)^d else 0) :=
      by
        exact (Hypertree.law n).expect_mono hpoint
    _ ≤ Real.sqrt (residueMoment p (2*d) n)*
        Real.sqrt ((Hypertree.law n).prob (fun T => 1 < L T)) := by
      convert hCS using 1
      apply congrArg (FiniteLaw.expect (Hypertree.law n))
      funext T
      by_cases h : 1 < L T <;> simp [h]
    _ ≤ _ := by
      exact mul_le_mul (Real.sqrt_le_sqrt (residueMoment_le (p := p) ρ hk n))
        (Real.sqrt_le_sqrt hprob) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem exceptionalMass_tendsto_zero_of_small (hG : IsAddPGroup p G)
    {ρ : ℝ} (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/8)
    {d : ℕ} (hdpos : 0 < d) (hd : Nat.card G=p^d)
    (hsmall : Tendsto (fun n => positiveSmallMass ((2*d : ℕ)*ρ) n
      (Fin (2*d) → ZMod p)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ c : SurjectiveClass n G, exceptionalWeight p ρ n c)
      atTop (𝓝 0) := by
  have hk : 0 < 2*d := by omega
  have hq : 2 ≤ Fintype.card (Fin (2*d) → ZMod p) := by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    have hp := (Fact.out : p.Prime).two_le
    have hpow := Nat.le_self_pow hk.ne' p
    omega
  have hR := Manuscript.Graphon.regularMass_tendsto_one_via_cut_laplace
    (residueTuple_isAddPGroup p (2*d)) hρ hρsmall hq
  have hL := smallMoment_tendsto_one hρ.le (2*d) hsmall
  have hu := ((hR.const_mul 2).add (hL.const_mul ((2*(p : ℝ)^(2*d))^(2*d)))).sqrt.mul
    (hL.sub (tendsto_const_nhds (x := (1 : ℝ)))).sqrt
  simp only [mul_one,sub_self,Real.sqrt_zero,mul_zero] at hu
  exact squeeze_zero (fun n => Finset.sum_nonneg fun c _ => exceptionalWeight_nonneg p ρ n c)
    (fun n => exceptionalMass_le_sqrt hG hρ.le hdpos hd n) hu

end Hypertrees.CochainRealized
