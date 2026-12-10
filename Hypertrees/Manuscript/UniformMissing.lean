import Hypertrees.Manuscript.QuotientConverse

open scoped Classical BigOperators Topology NNReal
open Filter
noncomputable section

namespace Hypertrees.Manuscript

/-- Each missing face has the same positive weight, and every chosen face
retains its increasing-vertex orientation. -/
def equalWeights (u : ℕ) : FaceWeights u := fun _ _ => 1

private theorem equal_proposal (u k : ℕ) (t : Triangle (treeIndex u k+1)) :
    proposalLaw (equalWeights u) k t = 1/(((treeIndex u k+1).choose 3 : ℕ):ℝ) := by
  have hcard : (treeIndex u k+1).choose 3 ≠ 0 :=
    (Nat.choose_pos (show 3 ≤ treeIndex u k+1 by unfold treeIndex; omega)).ne'
  simp [proposalLaw,nextFace,drawStep,equalWeights,Finset.sum_const,card_triangle,hcard,one_div]

private theorem iid_hit {A : Type*} [Fintype A] (ν : FiniteLaw A) (u : ℕ) (t : A) :
    (ν.iid u).prob (fun x => ∃ i, x i = t) = 1-(1-ν t)^u := by
  have ht := ν.prob_not_add_prob (fun a => a=t)
  rw [FiniteLaw.prob_eq] at ht
  have hc := (ν.iid u).prob_not_add_prob (fun x => ∃ i, x i=t)
  simp only [not_exists] at hc
  rw [FiniteLaw.prob_iid_forall ν (fun a => a ≠ t) u,eq_sub_of_add_eq ht] at hc
  linarith

theorem equalWeights_diffuse (u : ℕ) : DiffuseInclusion (weightedMissing (equalWeights u)) := by
  cases u with
  | zero =>
    intro ε hε
    exact Eventually.of_forall (fun _ _ => by simpa [FiniteLaw.prob] using hε)
  | succ u =>
    let r := u+1
    let w := equalWeights r
    let b := fun k : ℕ => 1/(((treeIndex r k+1).choose 3 : ℕ):ℝ)
    have hi : Tendsto (fun k => treeIndex r k+1) atTop atTop := tendsto_atTop.2
      (fun a => eventually_atTop.2 ⟨a,fun k hk => by unfold treeIndex; omega⟩)
    have hlim : Tendsto b atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_choose_three.comp hi)
    have hN : Tendsto (fun k => 3/((treeIndex r k:ℝ)+1)) atTop (𝓝 0) := by
      simpa [Function.comp_def,div_eq_mul_inv] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3:ℝ)).comp (treeIndex_tendsto r)
    have hmax (k) : largestProposal w k ≤ b k := by
      unfold largestProposal
      apply Finset.sup'_le
      intro t _
      exact (equal_proposal r k t).le
    have hhit : Tendsto (fun k => 1-(1-b k)^r) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
        (((tendsto_const_nhds (x := (1:ℝ))).sub hlim).pow r)
    let c : ℝ := (r:ℝ)*((3*u).choose 3:ℝ)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hbound : Tendsto (fun k => (1-(1-b k)^r) + c*b k + (r:ℝ)*(3/((treeIndex r k:ℝ)+1)))
        atTop (𝓝 0) := by simpa using (hhit.add (hlim.const_mul c)).add (hN.const_mul (r:ℝ))
    intro ε hε
    filter_upwards [(tendsto_order.mp hbound).2 ε hε] with k hk
    intro t
    let P := fun x : FaceTuple (treeIndex r k+1) r => ∃ i, (x i).1=t
    have he : (orientedProposals w k).prob P = 1-(1-b k)^r := by
      unfold orientedProposals
      rw [FiniteLaw.prob_map]
      change ((proposalLaw w k).iid r).prob (fun x => ∃ i, x i=t) = _
      rw [iid_hit,equal_proposal]
    have htv := (FiniteLaw.abs_prob_sub_le_tv (tupleMarginal (weightedMissing w k))
      (orientedProposals w k) P).trans (weighted_iid_bound w k)
    rw [he] at htv
    have hsmall := mul_le_mul_of_nonneg_left (hmax k) hc
    change c * largestProposal w k ≤ c*b k at hsmall
    change |(tupleMarginal (weightedMissing w k)).prob P - (1-(1-b k)^r)| ≤
      c*largestProposal w k + (r:ℝ)*(3/((treeIndex r k:ℝ)+1)) at htv
    change (tupleMarginal (weightedMissing w k)).prob P < ε
    linarith [(abs_le.mp htv).2]

theorem uniformMissing_statistics {p : ℕ} [Fact p.Prime] (hp : Odd p) (u : ℕ) :
    ConditionalUniformity p (weightedMissing (equalWeights u)) ∧
      QuotientLaw p (weightedMissing (equalWeights u)) :=
  let h := corollaryB p u hp (equalWeights u)
  ⟨h.1.mpr (equalWeights_diffuse u),h.2 (equalWeights_diffuse u)⟩

end Hypertrees.Manuscript
