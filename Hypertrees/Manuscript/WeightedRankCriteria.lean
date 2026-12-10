import Hypertrees.Manuscript.WeightedDiffuse
import Hypertrees.Manuscript.CheckpointBridge

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

private def splitTuple (r : ℕ) (α : Type*) :
    (Fin (r+r) → α) ≃ ((Fin r → α) × (Fin r → α)) where
  toFun x := (fun i => x (Fin.castAdd r i), fun j => x (Fin.natAdd r j))
  invFun xy := Fin.addCases xy.1 xy.2
  left_inv x := funext (Fin.addCases_castAdd_natAdd x)
  right_inv xy := by ext i <;> simp only [Fin.addCases_left, Fin.addCases_right]

private theorem iid_split {α : Type*} [Fintype α] (ν : FiniteLaw α) (r : ℕ) :
    FiniteLaw.map (splitTuple r α) (ν.iid (r+r)) = FiniteLaw.prod (ν.iid r) (ν.iid r) := by
  apply FiniteLaw.ext
  rintro ⟨x,y⟩
  rw [FiniteLaw.map_equiv_apply, FiniteLaw.prod_apply, FiniteLaw.iid_apply, FiniteLaw.iid_apply,
    FiniteLaw.iid_apply, Fin.prod_univ_add]
  simp only [splitTuple, Equiv.coe_fn_symm_mk, Fin.addCases_left, Fin.addCases_right]

private theorem map_pair {α β : Type*} [Fintype α] [Fintype β]
    (ν : FiniteLaw α) (f : α → β) :
    FiniteLaw.map (Prod.map f f) (FiniteLaw.prod ν ν) =
      FiniteLaw.prod (FiniteLaw.map f ν) (FiniteLaw.map f ν) := by
  apply FiniteLaw.ext
  rintro ⟨a,b⟩
  rw [← FiniteLaw.prob_eq, FiniteLaw.prob_map, FiniteLaw.prod_apply]
  calc
    _ = (FiniteLaw.prod ν ν).prob (fun xy => f xy.1 = a ∧ f xy.2 = b) := by
      apply FiniteLaw.prob_congr
      intro xy
      exact Prod.ext_iff
    _ = _ := by
      rw [FiniteLaw.prob_prod_and ν ν (fun x => f x = a) (fun y => f y = b)]
      rw [← FiniteLaw.prob_eq (FiniteLaw.map f ν) a, ← FiniteLaw.prob_eq (FiniteLaw.map f ν) b,
        FiniteLaw.prob_map, FiniteLaw.prob_map]

private theorem ranks_from_uncovered {n r p : ℕ} [Fact p.Prime]
    (x : Fin (r+r) → Triangle n) (h : ¬ ∃ i, CoveredAt x i) :
    let xy := splitTuple r _ x
    FullColumnRank (fun i => boundaryColumn p (orientTuple xy.1 i)) ∧
      FullColumnRank (differenceColumns p (orientTuple xy.1) (orientTuple xy.2)) := by
  apply ranks_of_private_vertices
  intro i
  have hi : ¬ CoveredAt x (Fin.castAdd r i) := fun hh => h ⟨_, hh⟩
  unfold CoveredAt at hi
  push_neg at hi
  obtain ⟨v, hv, hother⟩ := hi
  refine ⟨v, hv, fun j hj => hother _ ?_, fun j => hother _ ?_⟩
  · intro he
    exact hj (Fin.ext (congrArg (fun v : Fin (r+r) => v.val) he))
  · intro he
    have hv' := congrArg Fin.val he
    change r + j.val = i.val at hv'
    omega

/-- The two IID samples are the restrictions of one sample on 2r indices.
A private vertex in each left column supplies the two pivots at once. -/
private theorem iid_bad_rank_le {n u p : ℕ} [Fact p.Prime] (ν : FiniteLaw (Triangle n))
    {a : ℝ} (ha : 0 ≤ a) (hatom : ∀ t, ν t ≤ a) :
    let r := u+1
    let η := FiniteLaw.map orientTuple (ν.iid r)
    (FiniteLaw.prod η η).prob (fun xy =>
      ¬ (FullColumnRank (fun i => boundaryColumn p (xy.1 i)) ∧
        FullColumnRank (differenceColumns p xy.1 xy.2))) ≤
      (((u+1)+(u+1) : ℕ) : ℝ) * ((3*(u+1+u)).choose 3 : ℝ) * a := by
  let r := u+1
  change (FiniteLaw.prod (FiniteLaw.map orientTuple (ν.iid r)) _).prob _ ≤ _
  rw [← map_pair, ← iid_split, FiniteLaw.map_map, FiniteLaw.prob_map]
  refine (FiniteLaw.prob_mono (Q := fun x => ∃ i, CoveredAt x i) _ ?_).trans ?_
  · intro x hx
    by_contra hn
    exact hx (ranks_from_uncovered x hn)
  · exact private_vertex_failure_le ν ha hatom

private theorem prob_prod_left' {α : Type*} [Fintype α] (ν : FiniteLaw α) (P : α → Prop) :
    (FiniteLaw.prod ν ν).prob (fun xy => P xy.1) = ν.prob P := by
  have h := FiniteLaw.prob_prod_and ν ν P (fun _ => True)
  simpa [FiniteLaw.prob, ν.total] using h

theorem weighted_rank_limits {p u : ℕ} [Fact p.Prime] (w : FaceWeights (u+1))
    (h : DiffuseInclusion (weightedMissing w)) :
    Tendsto (fun k => quotientRankProb p (weightedMissing w k)) atTop (𝓝 1) ∧
    Tendsto (fun k => differenceRankProb p (weightedMissing w k)) atTop (𝓝 1) := by
  let K := weightedMissing w
  let M := fun k => tupleMarginal (K k)
  let N := orientedProposals w
  let b := fun k => (((u+1)+(u+1) : ℕ) : ℝ) * ((3*(u+1+u)).choose 3 : ℝ) * largestProposal w k
  let err := fun k => 2 * FiniteLaw.tv (M k) (N k) + b k
  have he : Tendsto err atTop (𝓝 0) := by
    have hb := (proposal_tendsto_zero w h).const_mul
      ((((u+1)+(u+1) : ℕ) : ℝ) * ((3*(u+1+u)).choose 3 : ℝ))
    simpa only [mul_zero, zero_add] using ((weighted_iid_limit w h).const_mul 2).add hb
  let P := fun k (x : FaceTuple (treeIndex (u+1) k+1) (u+1)) =>
    FullColumnRank (fun i => boundaryColumn p (x i))
  let Q := fun k (xy : FaceTuple (treeIndex (u+1) k+1) (u+1) × FaceTuple (treeIndex (u+1) k+1) (u+1)) =>
    FullColumnRank (differenceColumns p xy.1 xy.2)
  let bad := fun k xy => ¬ (P k xy.1 ∧ Q k xy)
  have hbad (k) : (FiniteLaw.prod (M k) (M k)).prob (bad k) ≤ err k := by
    have hi := iid_bad_rank_le (p := p) (u := u) (proposalLaw w k)
      (largest_nonneg w k) (atom_le_largest w k)
    have htv := (FiniteLaw.abs_prob_sub_le_tv (FiniteLaw.prod (M k) (M k))
      (FiniteLaw.prod (N k) (N k)) (bad k)).trans (FiniteLaw.tv_prod_le _ _ _ _)
    change (FiniteLaw.prod (N k) (N k)).prob (bad k) ≤ b k at hi
    unfold err
    linarith [(abs_le.mp htv).2]
  have hp (k) : 1 - quotientRankProb p (K k) ≤ err k := by
    have hnot := FiniteLaw.prob_not_add_prob (M k) (P k)
    have hl : (M k).prob (fun x => ¬ P k x) ≤ err k := by
      rw [← prob_prod_left' (M k)]
      exact ((FiniteLaw.prod (M k) (M k)).prob_mono (fun xy h₀ hh => h₀ hh.1)).trans (hbad k)
    change 1 - (M k).prob (P k) ≤ _
    linarith
  have hq (k) : 1 - differenceRankProb p (K k) ≤ err k := by
    have hn := FiniteLaw.prob_not_add_prob (FiniteLaw.prod (M k) (M k)) (Q k)
    have hl : (FiniteLaw.prod (M k) (M k)).prob (fun xy => ¬ Q k xy) ≤ err k :=
      ((FiniteLaw.prod (M k) (M k)).prob_mono (fun xy h₀ hh => h₀ hh.2)).trans (hbad k)
    change 1 - (FiniteLaw.prod (M k) (M k)).prob (Q k) ≤ _
    linarith
  have finish (f : ℕ → ℝ) (h₁ : ∀ k, f k ≤ 1) (hf : ∀ k, 1 - f k ≤ err k) :
      Tendsto f atTop (𝓝 1) := by
    have hz := squeeze_zero (fun k => sub_nonneg.mpr (h₁ k)) hf he
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub hz
  exact ⟨finish _ (fun k => (M k).prob_le_one _) hp,
    finish _ (fun k => (FiniteLaw.prod (M k) (M k)).prob_le_one _) hq⟩

/-- For all weights and all u the applications chapter reduces Corollary B to
the two general homological equivalences. All sampling estimates are internal. -/
theorem corollaryB_of_theoremA {p : ℕ} [Fact p.Prime] (u : ℕ)
    (hQ : TheoremAQuotient p u) (hB : TheoremABoundary p u) : CorollaryB p u := by
  intro hp w
  have hI := weighted_asymptotically_independent w
  have hA := hQ hp (weightedMissing w) hI
  have hE := hB hp (weightedMissing w) hI
  cases u with
  | zero =>
    have he := scheme_zero_eq (weightedMissing w)
    refine ⟨⟨fun h => diffuse_of_difference_rank _ (hE.mp h), fun _ => ?_⟩, fun _ => ?_⟩
    · rw [he]
      exact uniformFair_boundary hp 0
    · rw [he]
      exact uniformFair_quotient hp 0
  | succ u =>
    exact ⟨⟨fun h => diffuse_of_difference_rank _ (hE.mp h),
      fun h => hE.mpr (weighted_rank_limits (p := p) w h).2⟩,
      fun h => hA.mpr (weighted_rank_limits (p := p) w h).1⟩

theorem corollaryB_zero (p : ℕ) [Fact p.Prime] : CorollaryB p 0 :=
  corollaryB_of_theoremA 0 (theoremA_zero p).1 (theoremA_zero p).2

end Hypertrees.Manuscript
