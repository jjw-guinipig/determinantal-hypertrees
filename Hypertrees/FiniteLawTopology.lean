import Hypertrees.FiniteLaw
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FunProp

/-!
# The compact topology on finite probability laws

We give `FiniteLaw α` the metric induced by its finite vector of masses.
The inequalities `dist ≤ 2 TV` and `TV ≤ |α| dist / 2` prove that this is
exactly the total-variation topology used in the manuscript. The simplex is
compact, so every genuinely continuous test function is uniformly continuous
and bounded; no Lipschitz hypothesis on test functions is imposed.
-/

open scoped BigOperators Classical Topology
open Filter Set

noncomputable section

namespace Hypertrees.FiniteLaw

variable {α : Type*} [Fintype α]

private theorem mass_injective : Function.Injective (mass : FiniteLaw α → α → ℝ) := by
  intro μ ν h
  exact ext (fun a => congrFun h a)

instance instMetricSpace : MetricSpace (FiniteLaw α) :=
  MetricSpace.induced mass mass_injective inferInstance

@[simp] theorem dist_eq_mass_dist (μ ν : FiniteLaw α) :
    dist μ ν = dist μ.mass ν.mass := rfl

@[fun_prop] theorem continuous_mass : Continuous (mass : FiniteLaw α → α → ℝ) := by
  have h : Isometry (mass : FiniteLaw α → α → ℝ) := fun _ _ => rfl
  exact h.continuous

@[fun_prop] theorem continuous_apply (a : α) : Continuous (fun μ : FiniteLaw α => μ a) :=
  (_root_.continuous_apply a).comp continuous_mass

@[fun_prop] theorem continuous_tv (ν : FiniteLaw α) :
    Continuous (fun μ : FiniteLaw α => tv μ ν) := by
  unfold tv
  fun_prop

theorem abs_mass_sub_le_two_tv (μ ν : FiniteLaw α) (a : α) :
    |μ a - ν a| ≤ 2 * tv μ ν := by
  have h := Finset.single_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset α)) => abs_nonneg (μ b - ν b))
    (Finset.mem_univ a)
  unfold tv
  linarith

theorem dist_le_two_tv (μ ν : FiniteLaw α) : dist μ ν ≤ 2 * tv μ ν := by
  rw [dist_eq_mass_dist]
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) (tv_nonneg μ ν))).2
  intro a
  simpa only [Real.dist_eq] using abs_mass_sub_le_two_tv μ ν a

theorem tv_le_card_mul_dist (μ ν : FiniteLaw α) :
    tv μ ν ≤ (Fintype.card α : ℝ) / 2 * dist μ ν := by
  have h : (∑ a, |μ a - ν a|) ≤ ∑ _a : α, dist μ ν := by
    apply Finset.sum_le_sum
    intro a _
    simpa only [dist_eq_mass_dist, Real.dist_eq] using dist_le_pi_dist μ.mass ν.mass a
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold tv
  linarith

/-- The installed finite-coordinate topology is precisely convergence in TV. -/
theorem tendsto_iff_tv_tendsto_zero {I : Type*} {l : Filter I}
    {μ : I → FiniteLaw α} {ν : FiniteLaw α} :
    Tendsto μ l (𝓝 ν) ↔ Tendsto (fun i => tv (μ i) ν) l (𝓝 0) := by
  constructor
  · intro h
    have hd := tendsto_iff_dist_tendsto_zero.mp h
    apply squeeze_zero (fun i => tv_nonneg (μ i) ν)
      (fun i => tv_le_card_mul_dist (μ i) ν)
    simpa using (tendsto_const_nhds.mul hd :
      Tendsto (fun i => (Fintype.card α : ℝ) / 2 * dist (μ i) ν) l
        (𝓝 ((Fintype.card α : ℝ) / 2 * 0)))
  · intro h
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun i => dist_le_two_tv (μ i) ν)
    simpa using (tendsto_const_nhds.mul h :
      Tendsto (fun i => 2 * tv (μ i) ν) l (𝓝 ((2 : ℝ) * 0)))

/-- The usual closed probability simplex in finite coordinate space. -/
def simplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {m | (∀ a, 0 ≤ m a) ∧ ∑ a, m a = 1}

theorem isClosed_simplexSet : IsClosed (simplexSet α) := by
  have hnonneg : IsClosed {m : α → ℝ | ∀ a, 0 ≤ m a} := by
    simpa only [Set.iInter_ofPred] using
      (isClosed_iInter fun a : α => isClosed_le continuous_const (_root_.continuous_apply a))
  have hsum : Continuous (fun m : α → ℝ => ∑ a, m a) := by fun_prop
  exact hnonneg.inter (isClosed_eq hsum continuous_const)

theorem isCompact_simplexSet : IsCompact (simplexSet α) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ : α => (0 : ℝ)) (fun _ => 1))).of_isClosed_subset
    isClosed_simplexSet
  intro m hm
  refine ⟨hm.1, ?_⟩
  intro a
  calc
    m a ≤ ∑ b, m b := Finset.single_le_sum (fun b _ => hm.1 b) (Finset.mem_univ a)
    _ = 1 := hm.2

/-- The structure fields of a finite law are exactly membership in the simplex. -/
def simplexEquiv : FiniteLaw α ≃ simplexSet α where
  toFun μ := ⟨μ.mass, μ.nonneg, μ.total⟩
  invFun m := ⟨m.val, m.property.1, m.property.2⟩
  left_inv μ := by cases μ; rfl
  right_inv m := by cases m; rfl

def simplexIsometryEquiv : FiniteLaw α ≃ᵢ simplexSet α where
  toEquiv := simplexEquiv
  isometry_toFun := by intro μ ν; rfl

instance instCompactSpace : CompactSpace (FiniteLaw α) := by
  let : CompactSpace (simplexSet α) := isCompact_iff_compactSpace.mp isCompact_simplexSet
  exact simplexIsometryEquiv.toHomeomorph.symm.compactSpace

/-- Every continuous test function on the probability simplex is uniformly continuous. -/
theorem uniformContinuous_of_continuous {F : FiniteLaw α → ℝ} (hF : Continuous F) :
    UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF

/-- Uniform continuity expressed in the manuscript's total-variation distance. -/
theorem continuous_tv_modulus {F : FiniteLaw α → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ ν : FiniteLaw α,
      tv μ ν < δ → |F μ - F ν| < ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (uniformContinuous_of_continuous hF) ε hε
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro μ ν htv
  have hd : dist μ ν < δ := (dist_le_two_tv μ ν).trans_lt (by linarith)
  simpa only [Real.dist_eq] using hu hd

/-- A continuous test function has a positive uniform bound on its absolute value. -/
theorem continuous_bounded {F : FiniteLaw α → ℝ} (hF : Continuous F) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ, |F μ| ≤ B := by
  obtain ⟨B, hB⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (FiniteLaw α))).exists_bound_of_continuousOn
      (f := F) hF.continuousOn
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro μ
  have h := hB μ (Set.mem_univ μ)
  rw [Real.norm_eq_abs] at h
  exact h.trans (by have := le_max_left B 0; linarith)

end Hypertrees.FiniteLaw

#print axioms Hypertrees.FiniteLaw.instCompactSpace
#print axioms Hypertrees.FiniteLaw.tendsto_iff_tv_tendsto_zero
#print axioms Hypertrees.FiniteLaw.continuous_tv_modulus
