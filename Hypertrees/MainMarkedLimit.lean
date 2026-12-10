import Hypertrees.MainMomentLimit
import Hypertrees.FinitePGroupCode
import Hypertrees.LimitReductions

/-!
# The marked total-variation limit for the actual filling process

The two hypotheses are explicit: the marked-moment limit for every finite
abelian `p`-group, and tightness of the original primary homology up to
isomorphism. Neither hypothesis is asserted here. The conclusion concerns
the actual joint law of randomly oriented missing-triangle boundary classes.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees

namespace FiniteLaw

/-- A finite cover may contain overlapping classes, including distinct codes
for isomorphic groups. Overcounting is harmless for a nonnegative error. -/
theorem expect_le_finite_cover_add_tail
    {Ω I : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (P : Ω → I → Prop) (f : Ω → ℝ) (S : Finset I)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    μ.expect f ≤
      (∑ i ∈ S, μ.expect (fun ω => if P ω i then f ω else 0)) +
        μ.prob (fun ω => ∀ i ∈ S, ¬ P ω i) := by
  have hpoint (ω : Ω) : f ω ≤
      (∑ i ∈ S, if P ω i then f ω else 0) +
        (if ∀ i ∈ S, ¬ P ω i then 1 else 0) := by
    by_cases h : ∃ i ∈ S, P ω i
    · obtain ⟨i, hi, hPi⟩ := h
      have ht : ¬ (∀ i ∈ S, ¬ P ω i) := fun ht => ht i hi hPi
      simp only [ite_eq_right ht, add_zero]
      have hs := Finset.single_le_sum
        (fun j (_ : j ∈ S) => show 0 ≤ (if P ω j then f ω else 0) by
          split_ifs <;> simp [hf0 ω]) hi
      simpa only [ite_eq_left hPi] using hs
    · have ht : ∀ i ∈ S, ¬ P ω i := by
        intro i hi hPi
        exact h ⟨i, hi, hPi⟩
      have hs : (∑ i ∈ S, if P ω i then f ω else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [ht i hi]
      simpa only [hs, ite_eq_left ht, zero_add] using hf1 ω
  calc
    μ.expect f ≤ μ.expect (fun ω =>
        (∑ i ∈ S, if P ω i then f ω else 0) +
          (if ∀ i ∈ S, ¬ P ω i then 1 else 0)) := μ.expect_mono hpoint
    _ = _ := by
      rw [expect_add]
      congr 1
      · unfold expect
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      · unfold expect prob
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h : ∀ i ∈ S, ¬ P ω i <;> simp [h]

/-- Vanishing contributions on each representative and finite-cover
tightness imply that the whole bounded error tends to zero. -/
theorem tendsto_expect_zero_of_coverwise_of_tight
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {I : Type*}
    (μ : (n : ℕ) → FiniteLaw (Ω n)) (P : (n : ℕ) → Ω n → I → Prop)
    (f : (n : ℕ) → Ω n → ℝ)
    (hf0 : ∀ n ω, 0 ≤ f n ω) (hf1 : ∀ n ω, f n ω ≤ 1)
    (hclass : ∀ i, Tendsto
      (fun n => (μ n).expect (fun ω => if P n ω i then f n ω else 0))
      atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ S : Finset I,
      ∀ᶠ n in atTop, (μ n).prob (fun ω => ∀ i ∈ S, ¬ P n ω i) < ε) :
    Tendsto (fun n => (μ n).expect (f n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_lt_of_le ha (expect_nonneg (μ n) (hf0 n))
  · intro ε hε
    obtain ⟨S, htail⟩ := htight (ε / 2) (half_pos hε)
    have hsum : Tendsto
        (fun n => ∑ i ∈ S, (μ n).expect (fun ω => if P n ω i then f n ω else 0))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum S (fun i _ => hclass i)
    have hsmall := (tendsto_order.mp hsum).2 (ε / 2) (half_pos hε)
    filter_upwards [htail, hsmall] with n hn hsn
    have hbound := expect_le_finite_cover_add_tail
      (μ n) (P n) (f n) S (hf0 n) (hf1 n)
    linarith

end FiniteLaw

namespace Hypertree

variable {p : ℕ} [Fact p.Prime]

/-- Tightness of the actual original primary homology, up to additive
isomorphism. The finite cover consists of small finite-group codes; it need
not contain unique representatives. -/
def PrimaryHomologyTight (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset (FinitePGroupCode p),
    ∀ᶠ n in atTop, (law n).prob (fun T =>
      ∀ C ∈ S, ¬ Nonempty (T.PrimaryHomology p ≃+ C.Carrier)) < ε

/-- Expected one-triangle TV after omitting the finite initial segment in
which there need not be a missing triangle. -/
def tailSinglePrimaryTV (p : ℕ) [Fact p.Prime] (k : ℕ) : ℝ := by
  letI : Fact (3 ≤ k + 3) := ⟨by omega⟩
  exact (law (k + 3)).expect (fun T =>
    FiniteLaw.tv (T.singlePrimaryLaw p) FiniteLaw.uniform)

/-- The actual expected joint TV for `u` draws, with the finite initial
segment omitted so that every draw is legal. -/
def tailJointPrimaryTV (p : ℕ) [Fact p.Prime] (u k : ℕ) : ℝ := by
  letI : Fact (3 ≤ k + u + 3) := ⟨by omega⟩
  have hu : u ≤ (k + u + 3).choose 3 := by
    have h := linear_lower_choose_three (k + u)
    omega
  exact (law (k + u + 3)).expect (fun T =>
    FiniteLaw.tv (T.primaryLaw p u hu)
      (FiniteLaw.iid (FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)) u))

/-- The continuous TV test in Proposition C controls each fixed actual
isomorphism class of initial homology. -/
theorem class_primary_tv_limit_of_marked
    (C : FinitePGroupCode p) (hmarked : MarkedLimit C.isAddPGroup) :
    Tendsto (fun k =>
      letI : Fact (3 ≤ k + 3) := ⟨by omega⟩
      (law (k + 3)).expect (fun T =>
        if Nonempty (T.PrimaryHomology p ≃+ C.Carrier) then
          FiniteLaw.tv (T.singlePrimaryLaw p) FiniteLaw.uniform else 0))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun k : ℕ => k + 3) atTop atTop := tendsto_add_atTop_nat 3
  have htest := (hmarked (fun ν => ν.tv (FiniteLaw.uniform : FiniteLaw C.Carrier))
    (FiniteLaw.continuous_tv _)).comp hN
  have hzero : Tendsto (fun k => (law (k + 3)).expect (fun T =>
      CochainMarkedMoments.primaryMarkedSum T.faces C.isAddPGroup
        (fun ν => ν.tv (FiniteLaw.uniform : FiniteLaw C.Carrier))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, FiniteLaw.tv_self] using htest
  refine squeeze_zero ?_ ?_ hzero
  · intro k
    apply FiniteLaw.expect_nonneg
    intro T
    split_ifs
    · exact FiniteLaw.tv_nonneg _ _
    · exact le_rfl
  · intro k
    let : Fact (3 ≤ k + 3) := ⟨by omega⟩
    exact expected_class_tv_bound C.isAddPGroup

/-- The one-triangle conclusion uses precisely the marked limits and
tightness. No limiting distribution or dense-cochain estimate is assumed
to have been proved by this theorem. -/
theorem single_primary_tv_limit_of_marked_of_tight
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup)
    (htight : PrimaryHomologyTight p) :
    Tendsto (tailSinglePrimaryTV p) atTop (𝓝 0) := by
  let (k : ℕ) : Fact (3 ≤ k + 3) := ⟨by omega⟩
  apply FiniteLaw.tendsto_expect_zero_of_coverwise_of_tight
    (fun k => law (k + 3))
    (fun k T (C : FinitePGroupCode p) => Nonempty (T.PrimaryHomology p ≃+ C.Carrier))
    (fun k T => FiniteLaw.tv (T.singlePrimaryLaw p) FiniteLaw.uniform)
  · exact fun _ _ => FiniteLaw.tv_nonneg _ _
  · exact fun _ _ => FiniteLaw.tv_le_one _ _
  · exact fun C => class_primary_tv_limit_of_marked C (hmarked C)
  · intro ε hε
    obtain ⟨S, hS⟩ := htight ε hε
    refine ⟨S, ?_⟩
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hS
    exact eventually_atTop.2 ⟨n₀, fun k hk => hn₀ (k + 3) (by omega)⟩

set_option maxHeartbeats 800000 in
/-- Theorem B's analytic reduction for the actual sampling model. The
marked limit for every finite target and isomorphism-class tightness remain
explicit hypotheses. -/
theorem joint_primary_tv_limit_of_marked_of_tight
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup)
    (htight : PrimaryHomologyTight p) (u : ℕ) :
    Tendsto (tailJointPrimaryTV p u) atTop (𝓝 0) := by
  have hsingle := single_primary_tv_limit_of_marked_of_tight hmarked htight
  have hshift : Tendsto (fun k => tailSinglePrimaryTV p (k + u))
      atTop (𝓝 0) := hsingle.comp (tendsto_add_atTop_nat u)
  have hN : Tendsto (fun k : ℕ => k + u + 3) atTop atTop := by
    simpa only [Nat.add_assoc] using tendsto_add_atTop_nat (u + 3)
  have he : Tendsto (fun k => (u.choose 2 : ℝ) / ((k + u + 3).choose 3 : ℝ))
      atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (u.choose 2 : ℝ)).comp
      (tendsto_choose_three.comp hN)
  have hb : Tendsto (fun k => (u.choose 2 : ℝ) / ((k + u + 3).choose 3 : ℝ) +
      (u : ℝ) * tailSinglePrimaryTV p (k + u)) atTop (𝓝 0) := by
    simpa using he.add (hshift.const_mul (u : ℝ))
  apply squeeze_zero _ _ hb
  · intro k
    exact FiniteLaw.expect_nonneg _ (fun _ => FiniteLaw.tv_nonneg _ _)
  · intro k
    let : Fact (3 ≤ k + u + 3) := ⟨by omega⟩
    have hu : u ≤ (k + u + 3).choose 3 := by
      have h := linear_lower_choose_three (k + u)
      omega
    exact expected_primary_tv_bound u hu

end Hypertree

end Hypertrees

#print axioms Hypertrees.Hypertree.joint_primary_tv_limit_of_marked_of_tight
