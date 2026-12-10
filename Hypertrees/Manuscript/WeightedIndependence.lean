import Hypertrees.Manuscript.WeightedRestriction
import Hypertrees.Manuscript.TriangleMarginal
import Hypertrees.DeterminantCutoff

open scoped BigOperators Classical Topology NNReal
open Filter
noncomputable section

namespace Hypertrees.Manuscript

variable {n u : ℕ}

private theorem marginal_mass (K : Kernel n u) (x : FaceTuple (n+1) u) :
    tupleMarginal K x = (Hypertree.law n).expect (fun T => K T x) := by
  unfold tupleMarginal
  rw [← FiniteLaw.prob_eq, FiniteLaw.prob_map, FiniteLaw.prob_sigma]
  simp only [FiniteLaw.prob_eq]

theorem marginal_tv_le (K : Kernel n u) (ν : FiniteLaw (FaceTuple (n+1) u)) :
    FiniteLaw.tv (tupleMarginal K) ν ≤ (Hypertree.law n).expect (fun T => FiniteLaw.tv (K T) ν) := by
  let μ := Hypertree.law n
  have h (x : FaceTuple (n+1) u) :
      |tupleMarginal K x - ν x| ≤ μ.expect (fun T => |K T x - ν x|) := by
    have he : tupleMarginal K x - ν x = μ.expect (fun T => K T x - ν x) := by
      rw [FiniteLaw.expect_sub, FiniteLaw.expect_const, marginal_mass]
    rw [he]
    exact μ.abs_expect_le _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← FiniteLaw.expect_finset_sum] at hs
  unfold FiniteLaw.tv
  calc
    _ ≤ μ.expect (fun T => ∑ x, |K T x - ν x|) / 2 := by linarith
    _ = _ := by
      unfold FiniteLaw.expect
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro T _
      ring

/-- The actual marginal is within the same mean TV distance as any independent reference. -/
theorem independenceError_le_twice (K : Kernel n u) (ν : FiniteLaw (FaceTuple (n+1) u)) :
    independenceError K ≤ 2 * (Hypertree.law n).expect (fun T => FiniteLaw.tv (K T) ν) := by
  let μ := Hypertree.law n
  have h := μ.expect_mono (fun T => FiniteLaw.tv_triangle (K T) ν (tupleMarginal K))
  rw [FiniteLaw.expect_add, FiniteLaw.expect_const, FiniteLaw.tv_comm ν] at h
  unfold independenceError
  linarith [marginal_tv_le K ν]

theorem full_capacity (u k : ℕ) :
    u ≤ (Finset.univ : Finset (Triangle (treeIndex u k + 1))).card :=
  (missing_capacity u k (Hypertree.cone _)).trans (Finset.card_le_card (Finset.subset_univ _))

/-- The paper's 6u/N bound at every admissible size N. It is uniform over all
nonnegative weight vectors, including the zero vector. -/
theorem weighted_independence_error (w : FaceWeights u) (k : ℕ) :
    independenceError (weightedMissing w k) ≤ 2 * ((u : ℝ) * (3 / ((treeIndex u k : ℝ)+1))) := by
  let ν := weightedDraw (w k) u Finset.univ (full_capacity u k)
  let orient := fun z : Fin u → Triangle (treeIndex u k + 1) => fun i => (z i, true)
  apply (independenceError_le_twice _ (FiniteLaw.map orient ν)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine ((Hypertree.law _).expect_mono (g := fun T => ν.prob (fun x => ∃ i, x i ∈ T.faces)) ?_).trans
    (tree_hit_bound ν)
  intro T
  apply (FiniteLaw.tv_map_le orient _ ν).trans
  simpa only [Finset.mem_compl, not_not] using
    weightedDraw_restriction (w k) u (Finset.subset_univ T.facesᶜ) (missing_capacity u k T)
      (full_capacity u k)

/-- Asymptotic independence for the concrete weighted missing-face kernel of Corollary B. -/
theorem weighted_asymptotically_independent (w : FaceWeights u) :
    AsymptoticallyIndependent (weightedMissing w) := by
  have h : Tendsto (fun n : ℕ => 3 / ((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_one, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 : ℝ)
  have hi : Tendsto (treeIndex u) atTop atTop := by
    exact tendsto_atTop.mpr (fun b => Filter.eventually_atTop.mpr ⟨b, fun k hk => by
      change b ≤ k + u + 3
      omega⟩)
  have hlim := ((h.comp hi).const_mul (u : ℝ)).const_mul (2 : ℝ)
  apply squeeze_zero (fun k => (Hypertree.law _).expect_nonneg (fun T => FiniteLaw.tv_nonneg _ _))
    (weighted_independence_error w)
  simpa only [Function.comp_apply, mul_zero] using hlim

end Hypertrees.Manuscript
