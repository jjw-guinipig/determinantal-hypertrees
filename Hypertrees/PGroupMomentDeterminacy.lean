import Hypertrees.PGroupMomentFiniteLaw

/-! # Determinacy from bounded limiting surjection moments

Two sequences of finite random abelian primary groups with the same limiting
surjection moments, all at most one, have asymptotically the same probability
of every fixed isomorphism class. The proof uses actual Hom-count polynomial
tests and the rank interpolation estimate; no moment theorem is assumed.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

universe u v
variable {p : ℕ} [Fact p.Prime]

def truncatedTest (f : FinitePGroupCode p → ℝ) (r R : ℕ) :
    FinitePGroupCode p → ℝ :=
  fun X => (rankTest (p : ℝ) R r).eval (rankGrid X) * f X

theorem truncatedTest_mem {f : FinitePGroupCode p → ℝ} (hf : f ∈ homTests)
    (r R : ℕ) : truncatedTest f r R ∈ homTests := by
  exact mul_mem_homTests (eval_mem_homTests _ rankGrid_mem_homTests) hf

theorem truncatedTest_isoProb_error (M : FiniteModel.{u} p) (H : FinitePGroupCode p)
    (f : FinitePGroupCode p → ℝ)
    (hf : ∀ X, (if primeRank (p := p) X.Carrier = primeRank (p := p) H.Carrier
        then f X else 0) = if Nonempty (X.Carrier ≃+ H.Carrier) then 1 else 0)
    (C : ℝ) (hC : 0 ≤ C) (d R : ℕ) (hR : primeRank (p := p) H.Carrier ≤ R)
    (hgrowth : ∀ X, |f X| ≤ C * rankGrid X ^ d) :
    |M.expectation (truncatedTest f (primeRank (p := p) H.Carrier) R) - M.isoProb H| ≤
      (C * 2 ^ R / (p : ℝ) ^ nodeExponent R (primeRank (p := p) H.Carrier)) *
        M.expectation (rankGrid ^ (R + d)) := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h := expect_rankTest_weight_error M.law
    (fun ω => primeRank (p := p) (M.value ω).Carrier) (fun ω => f (M.value ω))
    (p : ℝ) hp R (primeRank (p := p) H.Carrier) d hR hC (fun ω => hgrowth _)
  simpa only [hf, FiniteLaw.expect_indicator, FiniteModel.expectation,
    FiniteModel.isoProb, truncatedTest, rankGrid, Pi.pow_apply] using h

theorem isoProb_difference_tendsto_zero_of_hom
    (M : ℕ → FiniteModel.{u} p) (N : ℕ → FiniteModel.{v} p)
    (hhom : ∀ C : FinitePGroupCode p,
      Tendsto (fun n => (M n).homMoment C.Carrier - (N n).homMoment C.Carrier)
        atTop (𝓝 0))
    (hM : ∀ k, ∀ᶠ n in atTop, (M n).expectation (rankGrid ^ k) ≤
      2 * rankMomentBound (p : ℝ) k)
    (hN : ∀ k, ∀ᶠ n in atTop, (N n).expectation (rankGrid ^ k) ≤
      2 * rankMomentBound (p : ℝ) k)
    (H : FinitePGroupCode p) :
    Tendsto (fun n => (M n).isoProb H - (N n).isoProb H) atTop (𝓝 0) := by
  obtain ⟨f, hf, hindicator⟩ := exists_isomorphism_indicator_test H
  obtain ⟨C, hC, d, hgrowth⟩ := homTest_growth hf
  let r := primeRank (p := p) H.Carrier
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have htail : Tendsto (fun R => 4 * C * rankError (p : ℝ) r d R) atTop (𝓝 0) := by
    simpa using (rankError_tendsto_zero (p : ℝ) hp r d).const_mul (4 * C)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := (tendsto_order.mp htail).2 (ε / 2) (by linarith)
  obtain ⟨R, hR, hsmallR⟩ := ((Filter.eventually_ge_atTop r).and hsmall).exists
  have htest := homTest_difference_tendsto_zero M N hhom (truncatedTest_mem hf r R)
  have htestε := Metric.tendsto_nhds.mp htest (ε / 2) (by linarith)
  filter_upwards [htestε, hM (R + d), hN (R + d)] with n hn hMn hNn
  have hcoef : 0 ≤ C * 2 ^ R / (p : ℝ) ^ nodeExponent R r := by positivity
  have heM : |(M n).expectation (truncatedTest f r R) - (M n).isoProb H| ≤
      2 * C * rankError (p : ℝ) r d R := by
    calc
      _ ≤ (C * 2 ^ R / (p : ℝ) ^ nodeExponent R r) *
          (M n).expectation (rankGrid ^ (R + d)) :=
        truncatedTest_isoProb_error (M n) H f hindicator C hC d R hR hgrowth
      _ ≤ (C * 2 ^ R / (p : ℝ) ^ nodeExponent R r) *
          (2 * rankMomentBound (p : ℝ) (R + d)) :=
        mul_le_mul_of_nonneg_left hMn hcoef
      _ = _ := by unfold rankError; ring
  have heN : |(N n).expectation (truncatedTest f r R) - (N n).isoProb H| ≤
      2 * C * rankError (p : ℝ) r d R := by
    calc
      _ ≤ (C * 2 ^ R / (p : ℝ) ^ nodeExponent R r) *
          (N n).expectation (rankGrid ^ (R + d)) :=
        truncatedTest_isoProb_error (N n) H f hindicator C hC d R hR hgrowth
      _ ≤ (C * 2 ^ R / (p : ℝ) ^ nodeExponent R r) *
          (2 * rankMomentBound (p : ℝ) (R + d)) :=
        mul_le_mul_of_nonneg_left hNn hcoef
      _ = _ := by unfold rankError; ring
  have htriangle : |(M n).isoProb H - (N n).isoProb H| ≤
      |(M n).expectation (truncatedTest f r R) - (N n).expectation (truncatedTest f r R)| +
      |(M n).expectation (truncatedTest f r R) - (M n).isoProb H| +
      |(N n).expectation (truncatedTest f r R) - (N n).isoProb H| := by
    calc
      _ = |((M n).isoProb H - (M n).expectation (truncatedTest f r R)) +
          ((M n).expectation (truncatedTest f r R) - (N n).expectation (truncatedTest f r R)) +
          ((N n).expectation (truncatedTest f r R) - (N n).isoProb H)| := by congr 1; ring
      _ ≤ _ := by
        have h₁ := abs_add_le
          ((M n).isoProb H - (M n).expectation (truncatedTest f r R) +
            ((M n).expectation (truncatedTest f r R) - (N n).expectation (truncatedTest f r R)))
          ((N n).expectation (truncatedTest f r R) - (N n).isoProb H)
        have h₂ := abs_add_le
          ((M n).isoProb H - (M n).expectation (truncatedTest f r R))
          ((M n).expectation (truncatedTest f r R) - (N n).expectation (truncatedTest f r R))
        rw [abs_sub_comm ((M n).isoProb H)] at h₂
        linarith
  simp only [Real.dist_eq, sub_zero] at hn ⊢
  linarith

/-- The actual finite-law moment criterion needed for the paper: no separate
moment-determinacy or distribution-identification hypothesis is present. -/
theorem isoProb_difference_tendsto_zero
    (M : ℕ → FiniteModel.{u} p) (N : ℕ → FiniteModel.{v} p)
    (a : FinitePGroupCode p → ℝ) (ha : ∀ C, a C ≤ 1)
    (hM : ∀ C, Tendsto (fun n => (M n).surMoment C.Carrier) atTop (𝓝 (a C)))
    (hN : ∀ C, Tendsto (fun n => (N n).surMoment C.Carrier) atTop (𝓝 (a C)))
    (H : FinitePGroupCode p) :
    Tendsto (fun n => (M n).isoProb H - (N n).isoProb H) atTop (𝓝 0) := by
  apply isoProb_difference_tendsto_zero_of_hom M N ?_
    (eventually_rank_moment_le M a hM ha) (eventually_rank_moment_le N a hN ha) H
  intro C
  simpa using (homMoment_tendsto_of_surMoment M a hM C.Carrier C.isAddPGroup).sub
    (homMoment_tendsto_of_surMoment N a hN C.Carrier C.isAddPGroup)

theorem isoProb_tendsto_of_same_moments
    (M : ℕ → FiniteModel.{u} p) (N : ℕ → FiniteModel.{v} p)
    (a : FinitePGroupCode p → ℝ) (ha : ∀ C, a C ≤ 1)
    (hM : ∀ C, Tendsto (fun n => (M n).surMoment C.Carrier) atTop (𝓝 (a C)))
    (hN : ∀ C, Tendsto (fun n => (N n).surMoment C.Carrier) atTop (𝓝 (a C)))
    (H : FinitePGroupCode p) (L : ℝ)
    (hL : Tendsto (fun n => (N n).isoProb H) atTop (𝓝 L)) :
    Tendsto (fun n => (M n).isoProb H) atTop (𝓝 L) := by
  have h := (isoProb_difference_tendsto_zero M N a ha hM hN H).add hL
  simpa only [sub_add_cancel, zero_add] using h

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.isoProb_difference_tendsto_zero
#print axioms Hypertrees.PGroupMoment.isoProb_tendsto_of_same_moments
