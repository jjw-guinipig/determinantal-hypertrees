import Hypertrees.Manuscript.Model

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

open Hypertree

def forgetMissing {n u : ℕ} (T : Hypertree n) (s : T.FillingSample u) : FaceTuple (n+1) u :=
  fun i => ((s.1 i).val, s.2 i)

private theorem drawsFit (k u : ℕ) : u ≤ (treeIndex u k).choose 3 := by
  unfold treeIndex
  have h := linear_lower_choose_three (k + u)
  omega

/-- The historical sampler, interpreted as a kernel on all oriented faces. -/
def uniformFair (u : ℕ) : SamplingScheme u := fun k T => by
  letI : Fact (3 ≤ treeIndex u k) := ⟨by unfold treeIndex; omega⟩
  exact FiniteLaw.map (forgetMissing T) (T.samplingLaw u (drawsFit k u))

theorem uniformFair_quotient {p : ℕ} [Fact p.Prime] (hp : Odd p) (u : ℕ) :
    QuotientLaw p (uniformFair u) := by
  intro G _ _ hG
  apply (Hypertree.theoremA hp u G hG).congr
  intro k
  letI : Fact (3 ≤ treeIndex u k) := ⟨by unfold treeIndex; omega⟩
  unfold Hypertree.tailProcessLaw Hypertree.processLaw classMass uniformFair
  erw [FiniteLaw.prob_sigma]
  apply congrArg (FiniteLaw.expect _)
  funext T
  rw [FiniteLaw.prob_map]
  apply FiniteLaw.prob_congr
  intro s
  have he := T.filledFaces_coe s
  change Nonempty (PrimaryPart (FirstHomology (T.filledFaces s : Set (Triangle (treeIndex u k+1)))) p ≃+ G) ↔ _
  rw [he]
  rfl

theorem uniformFair_boundary {p : ℕ} [Fact p.Prime] (hp : Odd p) (u : ℕ) :
    ConditionalUniformity p (uniformFair u) := by
  apply (Hypertree.theoremB hp u).congr
  intro k
  letI : Fact (3 ≤ treeIndex u k) := ⟨by unfold treeIndex; omega⟩
  unfold tailJointPrimaryTV boundaryTV uniformFair
  apply congrArg (FiniteLaw.expect _)
  funext T
  rw [FiniteLaw.map_map] <;> rfl

/-- On a singleton state space the normalized mass function is unique. -/
private theorem law_unique {α : Type*} [Fintype α] [Unique α] (μ ν : FiniteLaw α) :
    μ = ν := by
  apply FiniteLaw.ext
  intro a
  have hμ := μ.total
  have hν := ν.total
  simp only [Fintype.sum_unique] at hμ hν
  rw [Subsingleton.elim a (default : α)]
  exact hμ.trans hν.symm

theorem scheme_zero_eq (K : SamplingScheme 0) : K = uniformFair 0 := by
  funext k T
  letI : Unique (FaceTuple (treeIndex 0 k + 1) 0) :=
    { default := Fin.elim0, uniq := fun _ => Subsingleton.elim _ _ }
  exact law_unique _ _

private theorem empty_full {E R : Type*} [Field R] (M : Fin 0 → E → R) :
    FullColumnRank M := fun c _ => funext fun i => Fin.elim0 i

/-- Both rank criteria of the present paper hold at u = 0 for every sampling scheme. -/
theorem theoremA_zero (p : ℕ) [Fact p.Prime] :
    TheoremAQuotient p 0 ∧ TheoremABoundary p 0 := by
  constructor
  · intro hp K _
    constructor
    · intro _
      have h (k : ℕ) : quotientRankProb p (K k) = 1 := by
        simp only [quotientRankProb, FiniteLaw.prob, empty_full, if_true, FiniteLaw.total]
      simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · intro _
      rw [scheme_zero_eq K]
      exact uniformFair_quotient hp 0
  · intro hp K _
    constructor
    · intro _
      have h (k : ℕ) : differenceRankProb p (K k) = 1 := by
        simp only [differenceRankProb, FiniteLaw.prob, empty_full, if_true, FiniteLaw.total]
      simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · intro _
      rw [scheme_zero_eq K]
      exact uniformFair_boundary hp 0

end Hypertrees.Manuscript
