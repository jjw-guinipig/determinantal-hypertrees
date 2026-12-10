import Hypertrees.Manuscript.Model

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

/-- The column relations in B and B' have to agree for their difference to vanish.
In particular, two independent copies of one kernel event force a difference defect. -/
theorem rank_failure_le {n u p : ℕ} [Fact p.Prime] (ν : FiniteLaw (FaceTuple n u)) :
    ν.prob (fun x => ¬ FullColumnRank (fun i => boundaryColumn p (x i))) ≤
      (Fintype.card {c : Fin u → ZMod p // c ≠ 0} : ℝ) *
      Real.sqrt ((FiniteLaw.prod ν ν).prob (fun xy => ¬ FullColumnRank
        (differenceColumns p xy.1 xy.2))) := by
  classical
  let C := {c : Fin u → ZMod p // c ≠ 0}
  let P := fun (c : C) (x : FaceTuple n u) => ∀ e, ∑ i, c.val i * boundaryColumn p (x i) e = 0
  let b := (FiniteLaw.prod ν ν).prob (fun xy => ¬ FullColumnRank (differenceColumns p xy.1 xy.2))
  have hc (c : C) : ν.prob (P c) ≤ Real.sqrt b := by
    have hs : (ν.prob (P c))^2 ≤ b := by
      rw [pow_two, ← FiniteLaw.prob_prod_and]
      apply FiniteLaw.prob_mono
      intro xy hh hfull
      apply c.property
      apply hfull
      intro e
      simp only [differenceColumns, mul_sub, Finset.sum_sub_distrib, hh.1 e, hh.2 e, sub_self]
    calc
      _ = Real.sqrt ((ν.prob (P c))^2) := (Real.sqrt_sq (ν.prob_nonneg (P c))).symm
      _ ≤ _ := Real.sqrt_le_sqrt hs
  calc
    _ ≤ ν.prob (fun x => ∃ c : C, P c x) := by
      apply ν.prob_mono
      intro x hx
      unfold FullColumnRank at hx
      push_neg at hx
      obtain ⟨c, h, hn⟩ := hx
      exact ⟨⟨c, hn⟩, h⟩
    _ ≤ ∑ c : C, ν.prob (P c) := ν.prob_exists_le_sum P
    _ ≤ ∑ _c : C, Real.sqrt b := Finset.sum_le_sum fun c _ => hc c
    _ = _ := by simp [C, b, nsmul_eq_mul]

/-- For fixed u and p, asymptotic full rank of the difference implies full
rank of the original. No assumption on the sampling kernel is needed. -/
theorem quotient_rank_of_difference_rank {u p : ℕ} [Fact p.Prime] (K : SamplingScheme u)
    (h : Tendsto (fun k => differenceRankProb p (K k)) atTop (𝓝 1)) :
    Tendsto (fun k => quotientRankProb p (K k)) atTop (𝓝 1) := by
  let c : ℝ := Fintype.card {v : Fin u → ZMod p // v ≠ 0}
  have hb := (tendsto_const_nhds (x := (1:ℝ))).sub h
  have hs : Tendsto (fun k => c * Real.sqrt (1-differenceRankProb p (K k))) atTop (𝓝 0) := by
    simpa using hb.sqrt.const_mul c
  have he (k) : 1 - quotientRankProb p (K k) ≤ c * Real.sqrt (1-differenceRankProb p (K k)) := by
    let ν := tupleMarginal (K k)
    have h₁ := ν.prob_not_add_prob (fun x => FullColumnRank (fun i => boundaryColumn p (x i)))
    have h₂ := (FiniteLaw.prod ν ν).prob_not_add_prob (fun xy => FullColumnRank
      (differenceColumns p xy.1 xy.2))
    change 1 - ν.prob _ ≤ c * Real.sqrt (1 - (FiniteLaw.prod ν ν).prob _)
    rw [← eq_sub_of_add_eq h₁, ← eq_sub_of_add_eq h₂]
    exact rank_failure_le ν
  have hz : Tendsto (fun k => 1 - quotientRankProb p (K k)) atTop (𝓝 0) := squeeze_zero (fun k => sub_nonneg.mpr ((tupleMarginal (K k)).prob_le_one _)) he hs
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hz

end Hypertrees.Manuscript
