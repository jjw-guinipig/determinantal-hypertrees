import Hypertrees

/-! A prescribed oriented triangle obeys Theorem A(a) but not Theorem A(b). -/

open scoped BigOperators Classical Topology
open Filter Hypertrees Hypertrees.Manuscript

noncomputable section

namespace OneTriangle

abbrev Faces := (k : ℕ) → OrientedFace (treeIndex 1 k + 1)

def prescribed (s : Faces) : SamplingScheme 1 :=
  fun k _ => FiniteLaw.pure (fun _ => s k)

private theorem prob_pure {α : Type*} [Fintype α] (a : α) (P : α → Prop) :
    (FiniteLaw.pure a).prob P = if P a then 1 else 0 := by
  unfold FiniteLaw.prob
  rw [Finset.sum_eq_single a]
  · simp [FiniteLaw.pure]
  · intro b _ hb
    by_cases h : P b <;> simp [h, FiniteLaw.pure, hb]
  · simp

private theorem prod_pure {α : Type*} [Fintype α] (a : α) :
    (FiniteLaw.pure a).prod (FiniteLaw.pure a) = FiniteLaw.pure (a,a) := by
  ext ⟨b,c⟩
  rw [FiniteLaw.prod_apply]
  by_cases hb : b = a <;> by_cases hc : c = a <;> simp [FiniteLaw.pure, hb, hc]

private theorem marginal (s : Faces) (k : ℕ) :
    tupleMarginal (prescribed s k) = FiniteLaw.pure (fun _ => s k) :=
  marginal_const _

private theorem independent (s : Faces) : AsymptoticallyIndependent (prescribed s) := by
  simp only [AsymptoticallyIndependent, independenceError, marginal]
  change Tendsto (fun k => (Hypertree.law (treeIndex 1 k)).expect
    (fun _ => FiniteLaw.tv (FiniteLaw.pure (fun _ : Fin 1 => s k))
      (FiniteLaw.pure (fun _ : Fin 1 => s k)))) atTop (𝓝 0)
  simp only [FiniteLaw.tv_self, FiniteLaw.expect_const]
  exact tendsto_const_nhds

private theorem quotient_rank (p : ℕ) [Fact p.Prime] (s : Faces) (k : ℕ) :
    quotientRankProb p (prescribed s k) = 1 := by
  have hr : FullColumnRank (fun _ : Fin 1 => boundaryColumn p (s k)) := by
    apply fullColumnRank_of_pivots
    intro i
    let t := s k
    obtain ⟨e, he, _⟩ := pivot_through_vertex (p := p) t t.1.val.1
      (by simp [Hypertrees.SupportSplit.triangleVertexSet])
    exact ⟨e, he, fun j hj => (hj (Subsingleton.elim j i)).elim⟩
  simp [quotientRankProb, marginal, prob_pure, hr]

private theorem difference_rank (p : ℕ) [Fact p.Prime] (s : Faces) (k : ℕ) :
    differenceRankProb p (prescribed s k) = 0 := by
  let x : FaceTuple (treeIndex 1 k + 1) 1 := fun _ => s k
  have h := not_full_difference_of_match (p := p) (x := x) (y := x) (i := 0) rfl
  rw [differenceRankProb, marginal, prod_pure, prob_pure]
  exact ite_eq_right h

theorem quotient_and_boundary (p : ℕ) [Fact p.Prime] (hp : Odd p) (s : Faces) :
    QuotientLaw p (prescribed s) ∧ ¬ ConditionalUniformity p (prescribed s) := by
  have hi := independent s
  refine ⟨(theoremAQuotient p 1 hp (prescribed s) hi).2 ?_, ?_⟩
  · simpa only [quotient_rank] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · intro h
    have h₁ := (theoremABoundary p 1 hp (prescribed s) hi).1 h
    simp only [difference_rank] at h₁
    have h₀ : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique h₀ h₁)

/-- info: 'OneTriangle.quotient_and_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quotient_and_boundary

end OneTriangle
