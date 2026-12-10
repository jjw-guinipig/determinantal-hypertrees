import Hypertrees.FiniteLawTopology
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Relative entropy of actual finite laws

The extended-real definition treats a positive mass over a zero reference mass
as infinite.  Its finite formula and its equality case are proved, rather than
assumed.  The uniform-reference specialization is the local entropy density in
the manuscript's graphon rate function.
-/

open scoped BigOperators Classical ENNReal

noncomputable section

namespace Hypertrees.FiniteLaw

variable {α : Type*} [Fintype α]

/-- Absolute continuity for finite probability mass functions. -/
def Dominated (μ ν : FiniteLaw α) : Prop := ∀ a, ν a = 0 → μ a = 0

/-- The finite Kullback--Leibler divergence, including its infinite case. -/
def relativeEntropy (μ ν : FiniteLaw α) : ℝ≥0∞ :=
  if Dominated μ ν then
    ENNReal.ofReal (∑ a, ν a * InformationTheory.klFun (μ a / ν a))
  else ⊤

private theorem entropy_summand_nonneg (μ ν : FiniteLaw α) (a : α) :
    0 ≤ ν a * InformationTheory.klFun (μ a / ν a) :=
  mul_nonneg (ν.nonneg a)
    (InformationTheory.klFun_nonneg (div_nonneg (μ.nonneg a) (ν.nonneg a)))

private theorem entropy_summand_eq (μ ν : FiniteLaw α) (h : Dominated μ ν) (a : α) :
    ν a * InformationTheory.klFun (μ a / ν a) =
      μ a * Real.log (μ a / ν a) + ν a - μ a := by
  by_cases ha : ν a = 0
  · simp [ha, h a ha]
  · unfold InformationTheory.klFun
    field_simp

/-- In the absolutely continuous case this is exactly the usual log-ratio sum. -/
theorem relativeEntropy_of_dominated (μ ν : FiniteLaw α) (h : Dominated μ ν) :
    relativeEntropy μ ν = ENNReal.ofReal (∑ a, μ a * Real.log (μ a / ν a)) := by
  unfold relativeEntropy
  rw [ite_eq_left h]
  congr 1
  simp_rw [entropy_summand_eq μ ν h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, μ.total, ν.total]
  ring

/-- Gibbs' inequality for the finite log-ratio formula. -/
theorem logRatio_sum_nonneg (μ ν : FiniteLaw α) (h : Dominated μ ν) :
    0 ≤ ∑ a, μ a * Real.log (μ a / ν a) := by
  have hn := Finset.sum_nonneg (fun a (_ : a ∈ (Finset.univ : Finset α)) =>
    entropy_summand_nonneg μ ν a)
  simp_rw [entropy_summand_eq μ ν h] at hn
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, μ.total, ν.total,
    add_sub_cancel_right] using hn

/-- The equality case is exact, including laws with vanishing coordinates. -/
theorem relativeEntropy_eq_zero_iff (μ ν : FiniteLaw α) :
    relativeEntropy μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    have hac : Dominated μ ν := by
      by_contra hac
      simp [relativeEntropy, hac] at h
    rw [relativeEntropy, ite_eq_left hac, ENNReal.ofReal_eq_zero] at h
    have hzero : (∑ a, ν a * InformationTheory.klFun (μ a / ν a)) = 0 :=
      le_antisymm h (Finset.sum_nonneg fun a _ => entropy_summand_nonneg μ ν a)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ (Finset.univ : Finset α)) => entropy_summand_nonneg μ ν a)).mp hzero
    apply ext
    intro a
    by_cases ha : ν a = 0
    · exact (hac a ha).trans ha.symm
    · have hf : InformationTheory.klFun (μ a / ν a) = 0 :=
        (mul_eq_zero.mp (hall a (Finset.mem_univ a))).resolve_left ha
      have hr := (InformationTheory.klFun_eq_zero_iff
        (div_nonneg (μ.nonneg a) (ν.nonneg a))).mp hf
      exact (div_eq_one_iff_eq ha).mp hr
  · rintro rfl
    have hself : Dominated μ μ := fun _ h => h
    unfold relativeEntropy
    rw [ite_eq_left hself]
    have he (a : α) : μ a * InformationTheory.klFun (μ a / μ a) = 0 := by
      by_cases ha : μ a = 0
      · simp [ha]
      · simp [ha, InformationTheory.klFun_one]
    simp [he]

@[simp] theorem relativeEntropy_self (μ : FiniteLaw α) : relativeEntropy μ μ = 0 :=
  (relativeEntropy_eq_zero_iff μ μ).2 rfl

/-- Entropy relative to the uniform law, as a real finite sum. -/
def uniformEntropy (μ : FiniteLaw α) : ℝ :=
  ∑ a, μ a * Real.log ((Fintype.card α : ℝ) * μ a)

variable [Nonempty α]

theorem dominated_uniform (μ : FiniteLaw α) : Dominated μ uniform := by
  intro a ha
  have hp : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ := by positivity
  change (Fintype.card α : ℝ)⁻¹ = 0 at ha
  exact False.elim (hp.ne' ha)

theorem relativeEntropy_uniform (μ : FiniteLaw α) :
    relativeEntropy μ uniform = ENNReal.ofReal (uniformEntropy μ) := by
  rw [relativeEntropy_of_dominated μ uniform (dominated_uniform μ)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  change μ a / (Fintype.card α : ℝ)⁻¹ = (Fintype.card α : ℝ) * μ a
  rw [div_inv_eq_mul, mul_comm]

theorem uniformEntropy_nonneg (μ : FiniteLaw α) : 0 ≤ uniformEntropy μ := by
  convert logRatio_sum_nonneg μ uniform (dominated_uniform μ) using 1
  unfold uniformEntropy
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  change (Fintype.card α : ℝ) * μ a = μ a / (Fintype.card α : ℝ)⁻¹
  rw [div_inv_eq_mul, mul_comm]

theorem uniformEntropy_eq_zero_iff (μ : FiniteLaw α) :
    uniformEntropy μ = 0 ↔ μ = uniform := by
  rw [← relativeEntropy_eq_zero_iff μ uniform, relativeEntropy_uniform,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun h => h.le, fun h => le_antisymm h (uniformEntropy_nonneg μ)⟩

/-- The local entropy density is continuous even at zero masses. -/
theorem continuous_uniformEntropy : Continuous (uniformEntropy : FiniteLaw α → ℝ) := by
  have hq : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have hterm (μ : FiniteLaw α) (a : α) :
      μ a * Real.log ((Fintype.card α : ℝ) * μ a) =
        μ a * Real.log (Fintype.card α) + μ a * Real.log (μ a) := by
    by_cases ha : μ a = 0
    · simp [ha]
    · rw [Real.log_mul hq ha, mul_add]
  unfold uniformEntropy
  simp_rw [hterm]
  apply continuous_finsetSum
  intro a _
  exact ((continuous_apply a).mul continuous_const).add
    (Real.continuous_mul_log.comp (continuous_apply a))

end Hypertrees.FiniteLaw
