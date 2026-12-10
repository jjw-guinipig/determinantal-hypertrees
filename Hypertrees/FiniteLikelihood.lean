import Hypertrees.FiniteTypes

/-!
# Empirical profiles maximize finite label likelihoods

This is the Gibbs inequality comparison needed to bound a coarse kernel's
entropy by the actual independent-edge type cost. Empty blocks are handled
explicitly; no positivity assumption is imposed on unobserved labels.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.FiniteLaw

variable {G : Type*} [Fintype G] [Nonempty G]

/-- Cross entropy in the uniform-reference convention used by the paper. -/
def uniformCrossEntropy (μ ν : FiniteLaw G) : ℝ :=
  ∑ g, μ g * Real.log ((Fintype.card G : ℝ) * ν g)

/-- The difference from empirical entropy is exactly relative entropy. -/
theorem uniformEntropy_sub_crossEntropy (μ ν : FiniteLaw G) (hdom : Dominated μ ν) :
    uniformEntropy μ - uniformCrossEntropy μ ν =
      ∑ g, μ g * Real.log (μ g / ν g) := by
  rw [uniformEntropy, uniformCrossEntropy, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hμ : μ g = 0
  · simp [hμ]
  · have hν : ν g ≠ 0 := fun h => hμ (hdom g h)
    have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
    rw [Real.log_mul hq hμ, Real.log_mul hq hν, Real.log_div hμ hν]
    ring

/-- Empirical entropy bounds every dominated log likelihood. -/
theorem uniformCrossEntropy_le (μ ν : FiniteLaw G) (hdom : Dominated μ ν) :
    uniformCrossEntropy μ ν ≤ uniformEntropy μ := by
  have h := logRatio_sum_nonneg μ ν hdom
  rw [← uniformEntropy_sub_crossEntropy μ ν hdom] at h
  linarith

/-- A positive reference law has nonpositive mean log likelihood under uniform labels. -/
theorem uniformCrossEntropy_uniform_le_zero (ν : FiniteLaw G) (hν : ∀ g, 0 < ν g) :
    uniformCrossEntropy uniform ν ≤ 0 := by
  have hd : Dominated uniform ν := by
    intro g hg
    exact False.elim ((hν g).ne' hg)
  have h := uniformCrossEntropy_le uniform ν hd
  have hzero : uniformEntropy (uniform : FiniteLaw G) = 0 :=
    (uniformEntropy_eq_zero_iff uniform).2 rfl
  simpa only [hzero] using h

end Hypertrees.FiniteLaw

namespace Hypertrees.FiniteTypes

variable {ι B G : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype B] [DecidableEq B] [Fintype G] [DecidableEq G] [Nonempty G]

omit [DecidableEq ι] [Fintype B] [Nonempty G] in
/-- A zero target mass cannot occur among positively weighted observed labels. -/
theorem blockCount_eq_zero_of_target_zero (b : ι → B) (x : ι → G)
    (ν : B → FiniteLaw G) (hν : ∀ i, 0 < ν (b i) (x i))
    (a : B) (g : G) (hg : ν a g = 0) : blockCount b x a g = 0 := by
  unfold blockCount
  apply Finset.sum_eq_zero
  intro i _
  have hn : ¬(b i = a ∧ x i = g) := by
    rintro ⟨hi, hxi⟩
    have hp := hν i
    rw [hi, hxi, hg] at hp
    exact (lt_irrefl 0) hp
  simp only [hn, ite_false]

omit [DecidableEq ι] [Fintype B] in
/-- Every nonempty block's empirical law is dominated by a target that is
positive on all observed labels. -/
theorem blockProfile_dominated (b : ι → B) (x : ι → G)
    (ν : B → FiniteLaw G) (hν : ∀ i, 0 < ν (b i) (x i))
    (a : B) (ha : 0 < blockSize b a) :
    FiniteLaw.Dominated (blockProfile b x a) (ν a) := by
  intro g hg
  have hc := blockCount_eq_zero_of_target_zero b x ν hν a g hg
  simp only [blockProfile, dite_eq_left ha, hc, zero_div]

omit [DecidableEq ι] in
/-- The profile entropy dominates the actual log likelihood for any target
block laws positive on the observations. -/
theorem sum_log_le_profileRate (b : ι → B) (x : ι → G)
    (ν : B → FiniteLaw G) (hν : ∀ i, 0 < ν (b i) (x i)) :
    (∑ i, Real.log ((Fintype.card G : ℝ) * ν (b i) (x i))) ≤
      profileRate b (blockProfile b x) := by
  rw [sum_eq_profile b x (blockProfile b x) (has_blockProfile b x)
    (fun a g => Real.log ((Fintype.card G : ℝ) * ν a g))]
  unfold profileRate
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : 0 < blockSize b a
  · exact mul_le_mul_of_nonneg_left
      (FiniteLaw.uniformCrossEntropy_le (blockProfile b x a) (ν a)
        (blockProfile_dominated b x ν hν a ha)) ha.le
  · have hz : blockSize b a = 0 := le_antisymm (le_of_not_gt ha) (blockSize_nonneg b a)
    simp only [hz, zero_mul, le_refl]

end Hypertrees.FiniteTypes
