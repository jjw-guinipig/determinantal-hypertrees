import Hypertrees.Manuscript.CollisionMoment
import Hypertrees.Manuscript.IndependentReduction

open scoped Classical BigOperators Topology
open Filter
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript

variable {p u : ℕ} [Fact p.Prime]

/-- Only the uniform estimate for full-rank face patterns is needed here.
On the complementary event we use the actual unmarked surjection moment. -/
theorem quotientLaw_of_full_rank_pattern_estimate (hp : Odd p) (K : SamplingScheme u)
    (hI : AsymptoticallyIndependent K)
    (hR : Tendsto (fun k => quotientRankProb p (K k)) atTop (𝓝 1))
    (hpat : ∀ C : FinitePGroupCode p, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop, ∀ x : FaceTuple (treeIndex u k+1) u,
        FullColumnRank (fun i => boundaryColumn p (x i)) →
        |(Hypertree.law (treeIndex u k)).expect (fun T =>
          killedAtTree (p := p) T (fun i => faceCycle (x i)) C.Carrier) -
          ((Fintype.card C.Carrier : ℝ)^u)⁻¹| ≤ ε) : QuotientLaw p K := by
  apply (independent_reduction K hI).1.mpr
  apply quotientLaw_of_moments
  intro C
  let g : ℝ := ((Fintype.card C.Carrier : ℝ)^u)⁻¹
  let ν := fun k => tupleMarginal (K k)
  let M := fun k (x : FaceTuple (treeIndex u k+1) u) =>
    (Hypertree.law (treeIndex u k)).expect (fun T =>
      killedAtTree (p := p) T (fun i => faceCycle (x i)) C.Carrier)
  let U := fun n => (Hypertree.law n).expect (fun T =>
    (Nat.card (Surjection (T.PrimaryHomology p) C.Carrier) : ℝ))
  have hi : Tendsto (treeIndex u) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact Filter.eventually_atTop.mpr ⟨b, fun k hk => by unfold treeIndex; omega⟩
  have hU : Tendsto (fun k => U (treeIndex u k)) atTop (𝓝 1) :=
    (Hypertree.unit_moment_limit_of_marked (fun A => Hypertree.propositionC hp A.isAddPGroup)
      C.Carrier C.isAddPGroup).comp hi
  have hb : Tendsto (fun k => 1-quotientRankProb p (K k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hR
  have hg₀ : 0 ≤ g := by dsimp [g]; positivity
  have hg₁ : g ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by exact_mod_cast (Fintype.card_pos (α := C.Carrier)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hpat C (ε/2) (by linarith), (tendsto_order.mp hU).2 2 (by norm_num),
    (tendsto_order.mp hb).2 (ε/4) (by linarith)] with k hk hu hr
  rw [Real.dist_eq, independent_quotientMoment]
  let good := fun x : FaceTuple (treeIndex u k+1) u => FullColumnRank (fun i => boundaryColumn p (x i))
  have hpnt (x) : |M k x-g| ≤ ε/2 + 2 * (if ¬ good x then (1:ℝ) else 0) := by
    by_cases hf : good x
    · simpa only [hf, not_true_eq_false, if_false, mul_zero, add_zero] using (show |M k x - g| ≤ ε/2 from hk x hf)
    · have hnon : 0 ≤ M k x := (Hypertree.law _).expect_nonneg (fun _ => Nat.cast_nonneg _)
      have hle : M k x ≤ U (treeIndex u k) := by
        apply FiniteLaw.expect_mono
        intro T
        unfold killedAtTree
        exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      simp only [hf, not_false_eq_true, ite_true, mul_one]
      apply abs_le.mpr
      constructor <;> linarith
  have hmean : |(ν k).expect (M k)-g| ≤ (ν k).expect (fun x => |M k x-g|) := by
    have he : (ν k).expect (M k) - g = (ν k).expect (fun x => M k x-g) := by
      rw [FiniteLaw.expect_sub, FiniteLaw.expect_const]
    rw [he]
    exact (ν k).abs_expect_le _
  have hsum := (ν k).expect_mono hpnt
  rw [FiniteLaw.expect_add, FiniteLaw.expect_const, FiniteLaw.expect_const_mul] at hsum
  have he : ((ν k).expect (fun x => if ¬ good x then (1:ℝ) else 0)) =
      (ν k).prob (fun x => ¬good x) := by
    rw [← FiniteLaw.expect_indicator]
    apply congrArg (ν k).expect
    funext x
    by_cases h : good x <;> simp [h]
  rw [he] at hsum
  have hnot := (ν k).prob_not_add_prob good
  change 1 - (ν k).prob good < ε/4 at hr
  change |(ν k).expect (M k) - g| < ε
  linarith

end Hypertrees.Manuscript
