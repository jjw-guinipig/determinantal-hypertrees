import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# A fixed smoothing parameter on a compact graphon family

The entropy defect is the increasing limit of smoothed entropy gaps.  This
module proves the compactness step that selects one smoothing parameter
uniformly on a compact family.  No large-deviation estimate is assumed or
proved here.

The hypotheses concern the actual topology and actual smoothed functionals
at the call site.  In particular, applying these lemmas to cochain graphons
still requires their compact cut quotient and cut semicontinuity.
-/

open Set
open scoped Classical ENNReal

noncomputable section

namespace Hypertrees.Manuscript.Graphon

variable {X : Type*} [TopologicalSpace X]

/-- An increasing sequence of lower semicontinuous functions which is
eventually positive at every point of a compact set has one uniformly
positive member.  Both the index and the positive lower bound are uniform
over the compact set. -/
theorem uniform_positive_of_monotone_lsc
    (K : Set X) (hK : IsCompact K) (F : ℕ → X → ℝ)
    (hlsc : ∀ k, LowerSemicontinuous (F k))
    (hmono : ∀ x, Monotone (fun k => F k x))
    (hpos : ∀ x ∈ K, ∃ k, 0 < F k x) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ F k x := by
  let U : ℕ → Set X := fun k => (F k) ⁻¹' Ioi 0
  have hU : ∀ k, IsOpen (U k) := fun k => (hlsc k).isOpen_preimage 0
  have hcover : K ⊆ ⋃ k, U k := by
    intro x hx
    obtain ⟨k, hk⟩ := hpos x hx
    exact mem_iUnion.mpr ⟨k, hk⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro x hx
      change 0 < F i x at hx
      change 0 < F (max i j) x
      exact lt_of_lt_of_le hx (hmono x (le_max_left i j))
    · intro x hx
      change 0 < F j x at hx
      change 0 < F (max i j) x
      exact lt_of_lt_of_le hx (hmono x (le_max_right i j))
  obtain ⟨k, hk⟩ := hK.elim_directed_cover U hU hcover hdir
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
      hne hK ((hlsc k).lowerSemicontinuousOn K)
    refine ⟨k, F k x, hk hx, ?_⟩
    exact isMinOn_iff.mp hmin
  · exact ⟨k, 1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

/-- Extended-valued limits cause no difficulty: positivity of the supremum
of the clipped smoothed gaps supplies the pointwise hypothesis of the
compactness lemma, including infinite limiting defect. -/
theorem uniform_positive_of_iSup
    (K : Set X) (hK : IsCompact K) (F : ℕ → X → ℝ)
    (hlsc : ∀ k, LowerSemicontinuous (F k))
    (hmono : ∀ x, Monotone (fun k => F k x))
    (D : X → ℝ≥0∞)
    (hD : ∀ x ∈ K, 0 < D x)
    (hlim : ∀ x ∈ K, D x = ⨆ k, ENNReal.ofReal (F k x)) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ F k x := by
  apply uniform_positive_of_monotone_lsc K hK F hlsc hmono
  intro x hx
  by_contra! hnot
  have hzero : (⨆ k, ENNReal.ofReal (F k x)) = 0 := by
    apply le_antisymm
    · apply iSup_le
      intro k
      exact le_of_eq (ENNReal.ofReal_eq_zero.mpr (hnot k))
    · exact bot_le
  have hxpos := hD x hx
  rw [hlim x hx, hzero] at hxpos
  exact (lt_irrefl (0 : ℝ≥0∞)) hxpos

omit [TopologicalSpace X] in
/-- A positive smoothed entropy gap gives the strict upper bound on the
Laplace exponent needed for the weighted far-character mass. -/
theorem laplace_rate_le_of_entropy_gap
    (I S : X → ℝ) (K : Set X) {c : ℝ}
    (hgap : ∀ x ∈ K, c ≤ 2 * I x - S x) :
    ∀ x ∈ K, S x / 2 - I x ≤ -(c / 2) := by
  intro x hx
  linarith [hgap x hx]

end Hypertrees.Manuscript.Graphon

#print axioms Hypertrees.Manuscript.Graphon.uniform_positive_of_monotone_lsc
#print axioms Hypertrees.Manuscript.Graphon.uniform_positive_of_iSup
#print axioms Hypertrees.Manuscript.Graphon.laplace_rate_le_of_entropy_gap
