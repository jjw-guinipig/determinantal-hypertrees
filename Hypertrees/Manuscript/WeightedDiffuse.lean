import Hypertrees.Manuscript.WeightedIndependence
import Hypertrees.Manuscript.PrivateVertices

open scoped BigOperators Classical Topology NNReal
open Filter
noncomputable section

namespace Hypertrees.Manuscript

variable {u n : ℕ}

private instance proposalNonempty (u k : ℕ) : Nonempty (Triangle (treeIndex u k + 1)) := by
  apply Fintype.card_pos_iff.mp
  rw [card_triangle]
  exact Nat.choose_pos (by unfold treeIndex; omega)

def proposalLaw (w : FaceWeights u) (k : ℕ) : FiniteLaw (Triangle (treeIndex u k + 1)) :=
  nextFace (w k)

def largestProposal (w : FaceWeights u) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t => proposalLaw w k t)

theorem atom_le_largest (w : FaceWeights u) (k : ℕ) (t : Triangle (treeIndex u k + 1)) :
    proposalLaw w k t ≤ largestProposal w k := Finset.le_sup' _ (Finset.mem_univ t)

theorem largest_nonneg (w : FaceWeights u) (k : ℕ) : 0 ≤ largestProposal w k :=
  let t := Classical.choice (proposalNonempty u k)
  ((proposalLaw w k).nonneg t).trans (atom_le_largest w k t)

private theorem first_draw {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ≥0)
    (S : Finset α) (h : u+1 ≤ S.card) (t : α) :
    (weightedDraw w (u+1) S h).prob (fun x => x 0 = t) =
      drawStep w S (Finset.card_pos.mp (by omega)) t := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (u+1) => α)
  unfold FiniteLaw.prob
  conv_lhs => rw [← Equiv.sum_comp e _, Fintype.sum_prod_type]
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have he (a : α) : u ≤ (S.erase a).card := by
    by_cases hm : a ∈ S
    · rw [Finset.card_erase_of_mem hm]; omega
    · simpa [hm] using (show u ≤ S.card by omega)
  trans ∑ a, ∑ z : Fin u → α, if a = t then drawStep w S hS a *
    weightedDraw w u (S.erase a) (he a) z else 0
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro z _
    have hz : (e (a,z)) 0 = a := rfl
    by_cases ha : a = t
    · rw [if_pos (hz.trans ha), if_pos ha]
      rfl
    · rw [if_neg (fun h => ha (hz.symm.trans h)), if_neg ha]
  simp_rw [← Finset.ite_sum_zero, ← Finset.mul_sum, (weightedDraw _ _ _ _).total, mul_one]
  simp

/-- The first draw gives the lower inclusion bound, also when the remaining weights vanish. -/
theorem proposal_le_inclusion (w : FaceWeights (u+1)) (k : ℕ)
    (t : Triangle (treeIndex (u+1) k + 1)) :
    (1 - 3 / ((treeIndex (u+1) k : ℝ)+1)) * proposalLaw w k t ≤
      (tupleMarginal (weightedMissing w k)).prob (fun x => ∃ i, (x i).1 = t) := by
  classical
  let μ := Hypertree.law (treeIndex (u+1) k)
  have hprob : μ.prob (fun T => t ∉ T.faces) = 1 - 3 / ((treeIndex (u+1) k : ℝ)+1) := by
    have h := FiniteLaw.prob_not_add_prob μ (fun T => t ∈ T.faces)
    rw [tree_face_probability] at h
    linarith
  rw [← hprob, mul_comm, ← FiniteLaw.expect_indicator, ← FiniteLaw.expect_const_mul,
    tupleMarginal, FiniteLaw.prob_map, FiniteLaw.prob_sigma]
  apply μ.expect_mono
  intro T
  by_cases ht : t ∈ T.faces
  · simpa [ht] using (weightedMissing w k T).prob_nonneg (fun x => ∃ i, (x i).1 = t)
  · simp only [ht, not_false_eq_true, ite_true, mul_one]
    apply le_trans _ ((weightedMissing w k T).prob_mono
      (P := fun x => (x 0).1 = t) (fun _ h => ⟨0, h⟩))
    unfold weightedMissing
    rw [FiniteLaw.prob_map, first_draw]
    have hu : proposalLaw w k = drawStep (w k) Finset.univ Finset.univ_nonempty := by
      unfold proposalLaw nextFace
      congr 1 <;> apply Subsingleton.elim
    rw [hu]
    exact drawStep_mono (w k) (Finset.subset_univ T.facesᶜ) (Finset.mem_compl.mpr ht)

theorem proposal_tendsto_zero (w : FaceWeights (u+1)) (h : DiffuseInclusion (weightedMissing w)) :
    Tendsto (largestProposal w) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun k => hb.trans_le (largest_nonneg w k))
  · intro b hb
    filter_upwards [h (b/2) (by linarith), Filter.eventually_ge_atTop 6] with k hk hk6
    apply (Finset.sup'_lt_iff _).mpr
    intro t _
    have hN : (6 : ℝ) ≤ (treeIndex (u+1) k : ℝ)+1 := by
      exact_mod_cast (show 6 ≤ treeIndex (u+1) k + 1 by unfold treeIndex; omega)
    have hhalf : 3 / ((treeIndex (u+1) k : ℝ)+1) ≤ 1/2 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
    have hle := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-3/((treeIndex (u+1) k : ℝ)+1)
      by linarith) ((proposalLaw w k).nonneg t)
    linarith [(proposal_le_inclusion w k t).trans_lt (hk t)]

def orientTuple {r : ℕ} (x : Fin r → Triangle n) : FaceTuple n r := fun i => (x i, true)

def orientedProposals (w : FaceWeights u) (k : ℕ) : FiniteLaw (FaceTuple (treeIndex u k+1) u) :=
  FiniteLaw.map orientTuple ((proposalLaw w k).iid u)

/-- Every repeated face is covered by the other proposals. -/
theorem covered_of_repeat {r : ℕ} (x : Fin r → Triangle n) (h : ¬ Function.Injective x) :
    ∃ i, CoveredAt x i := by
  classical
  by_contra hn
  apply h
  intro i j he
  by_contra hij
  exact hn ⟨i, fun v hv => ⟨j, Ne.symm hij, he ▸ hv⟩⟩

/-- A diffuse missing-face sample is close to oriented IID draws from the
original weights. The constants depend only on the fixed number of proposals. -/
theorem weighted_iid_bound (w : FaceWeights (u+1)) (k : ℕ) :
    FiniteLaw.tv (tupleMarginal (weightedMissing w k)) (orientedProposals w k) ≤
      ((u+1 : ℕ) : ℝ) * ((3*u).choose 3 : ℝ) * largestProposal w k +
      ((u+1 : ℕ) : ℝ) * (3 / ((treeIndex (u+1) k : ℝ)+1)) := by
  let μ := Hypertree.law (treeIndex (u+1) k)
  let ν := (proposalLaw w k).iid (u+1)
  let b := ((u+1 : ℕ) : ℝ) * ((3*u).choose 3 : ℝ) * largestProposal w k
  have hb : ν.prob (fun x => ¬ Function.Injective x) ≤ b :=
    (ν.prob_mono (fun x => covered_of_repeat x)).trans
      (private_vertex_failure_le _ (largest_nonneg w k) (atom_le_largest w k))
  apply (marginal_tv_le _ _).trans
  have he (T : Hypertree (treeIndex (u+1) k)) : FiniteLaw.tv (weightedMissing w k T)
      (orientedProposals w k) ≤ b + ν.prob (fun x => ∃ i, x i ∈ T.faces) := by
    apply (FiniteLaw.tv_map_le orientTuple _ ν).trans
    apply (weightedDraw_iid_error (w k) _ T.facesᶜ (missing_capacity _ _ T)).trans
    have h := ν.prob_or_le (fun x => ¬ Function.Injective x) (fun x => ∃ i, x i ∈ T.faces)
    simp only [Finset.mem_compl, not_not]
    convert h.trans (add_le_add hb le_rfl) using 3
    all_goals rfl
  have h := μ.expect_mono he
  rw [FiniteLaw.expect_add, FiniteLaw.expect_const] at h
  exact h.trans (add_le_add le_rfl (tree_hit_bound ν))

theorem weighted_iid_limit (w : FaceWeights (u+1)) (h : DiffuseInclusion (weightedMissing w)) :
    Tendsto (fun k => FiniteLaw.tv (tupleMarginal (weightedMissing w k)) (orientedProposals w k))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun k : ℕ => 3 / ((treeIndex (u+1) k : ℝ)+1)) atTop (𝓝 0) := by
    have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 : ℝ)
    have hidx : Tendsto (treeIndex (u+1)) atTop atTop :=
      tendsto_atTop.mpr (fun b => Filter.eventually_atTop.mpr ⟨b, fun k hk => by unfold treeIndex; omega⟩)
    simpa [Function.comp_def, div_eq_mul_inv] using hbase.comp hidx
  apply squeeze_zero (fun _ => FiniteLaw.tv_nonneg _ _) (weighted_iid_bound w)
  simpa only [mul_zero, zero_add] using
    ((proposal_tendsto_zero w h).const_mul (((u+1 : ℕ) : ℝ) * ((3*u).choose 3 : ℝ))).add
      (hN.const_mul ((u+1 : ℕ) : ℝ))

end Hypertrees.Manuscript
