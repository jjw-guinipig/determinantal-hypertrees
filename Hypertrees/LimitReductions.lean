import Hypertrees.SparseMomentReduction
import Hypertrees.Sampling
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Tightness reductions for bounded conditional errors

The sample space may vary with `n`, and the class index type need not be finite.
These are logical limit reductions. They do not assert the marked-moment
identity or the limiting distribution of hypertree homology.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section

namespace Hypertrees.FiniteLaw

universe u v

theorem sum_class_expect {Ω : Type u} [Fintype Ω] {I : Type v}
    (μ : FiniteLaw Ω) (tag : Ω → I) (f : Ω → ℝ) (S : Finset I) :
    (∑ i ∈ S, μ.expect (fun ω => if tag ω = i then f ω else 0)) =
      μ.expect (fun ω => if tag ω ∈ S then f ω else 0) := by
  unfold expect
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_ite_eq S (tag ω) (fun _ => f ω)

/-- A bounded error is controlled by its contribution on finitely many classes and the tail mass. -/
theorem expect_le_finite_classes_add_tail {Ω : Type u} [Fintype Ω] {I : Type v}
    (μ : FiniteLaw Ω) (tag : Ω → I) (f : Ω → ℝ) (S : Finset I)
    (hf : ∀ ω, f ω ≤ 1) :
    μ.expect f ≤ (∑ i ∈ S, μ.expect (fun ω => if tag ω = i then f ω else 0)) +
      μ.prob (fun ω => tag ω ∉ S) := by
  calc
    μ.expect f ≤ μ.expect (fun ω =>
        (if tag ω ∈ S then f ω else 0) + (if tag ω ∉ S then 1 else 0)) := by
      apply expect_mono
      intro ω
      by_cases h : tag ω ∈ S
      · simp [h]
      · simpa [h] using hf ω
    _ = _ := by
      have hind : μ.expect (fun ω => if tag ω ∉ S then 1 else 0) =
          μ.prob (fun ω => tag ω ∉ S) := by
        unfold expect prob
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h : tag ω ∈ S <;> simp [h]
      rw [expect_add, hind, sum_class_expect]

/-- Tight class laws upgrade vanishing classwise contributions to a vanishing total error. -/
theorem tendsto_expect_zero_of_classwise_of_tight
    {Ω : ℕ → Type u} [∀ n, Fintype (Ω n)] {I : Type v}
    (μ : (n : ℕ) → FiniteLaw (Ω n)) (tag : (n : ℕ) → Ω n → I)
    (f : (n : ℕ) → Ω n → ℝ)
    (hf0 : ∀ n ω, 0 ≤ f n ω) (hf1 : ∀ n ω, f n ω ≤ 1)
    (hclass : ∀ i, Tendsto
      (fun n => (μ n).expect (fun ω => if tag n ω = i then f n ω else 0))
      atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ S : Finset I,
      ∀ᶠ n in atTop, (μ n).prob (fun ω => tag n ω ∉ S) < ε) :
    Tendsto (fun n => (μ n).expect (f n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_lt_of_le ha (expect_nonneg (μ n) (hf0 n))
  · intro ε hε
    obtain ⟨S, htail⟩ := htight (ε / 2) (half_pos hε)
    have hsum : Tendsto
        (fun n => ∑ i ∈ S, (μ n).expect (fun ω => if tag n ω = i then f n ω else 0))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum S (fun i _ => hclass i)
    have hsmall := (tendsto_order.mp hsum).2 (ε / 2) (half_pos hε)
    filter_upwards [htail, hsmall] with n hn hsn
    have hbound := expect_le_finite_classes_add_tail (μ n) (tag n) (f n) S (hf1 n)
    linarith

theorem sum_class_prob {Ω : Type u} [Fintype Ω] {I : Type v}
    (μ : FiniteLaw Ω) (tag : Ω → I) (S : Finset I) :
    (∑ i ∈ S, μ.prob (fun ω => tag ω = i)) = μ.prob (fun ω => tag ω ∈ S) := by
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_ite_eq]
  by_cases h : tag ω ∈ S <;> simp [h]

theorem prob_outside_finset {Ω : Type u} [Fintype Ω] {I : Type v}
    (μ : FiniteLaw Ω) (tag : Ω → I) (S : Finset I) :
    μ.prob (fun ω => tag ω ∉ S) = 1 - ∑ i ∈ S, μ.prob (fun ω => tag ω = i) := by
  rw [sum_class_prob]
  linarith [prob_not_add_prob μ (fun ω => tag ω ∈ S)]

/-- Pointwise convergence to a probability mass function gives eventual tightness on classes. -/
theorem eventually_tight_of_pointwise_prob
    {Ω : ℕ → Type u} [∀ n, Fintype (Ω n)] {I : Type v}
    (μ : (n : ℕ) → FiniteLaw (Ω n)) (tag : (n : ℕ) → Ω n → I)
    (mass : I → ℝ) (hmass : HasSum mass 1)
    (hprob : ∀ i, Tendsto (fun n => (μ n).prob (fun ω => tag n ω = i))
      atTop (𝓝 (mass i))) :
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset I,
      ∀ᶠ n in atTop, (μ n).prob (fun ω => tag n ω ∉ S) < ε := by
  intro ε hε
  have htotal : Tendsto (fun S : Finset I => ∑ i ∈ S, mass i) atTop (𝓝 1) := hmass
  have hcut := (tendsto_order.mp htotal).1 (1 - ε) (by linarith)
  obtain ⟨S, hS⟩ := hcut.exists
  have hfinite : Tendsto (fun n => ∑ i ∈ S, (μ n).prob (fun ω => tag n ω = i))
      atTop (𝓝 (∑ i ∈ S, mass i)) := tendsto_finsetSum S (fun i _ => hprob i)
  have hevent := (tendsto_order.mp hfinite).1 (1 - ε) hS
  refine ⟨S, ?_⟩
  filter_upwards [hevent] with n hn
  rw [prob_outside_finset]
  linarith

/-- The combination used after the limiting distribution and classwise error are known. -/
theorem tendsto_expect_zero_of_classwise_of_distribution
    {Ω : ℕ → Type u} [∀ n, Fintype (Ω n)] {I : Type v}
    (μ : (n : ℕ) → FiniteLaw (Ω n)) (tag : (n : ℕ) → Ω n → I)
    (f : (n : ℕ) → Ω n → ℝ)
    (hf0 : ∀ n ω, 0 ≤ f n ω) (hf1 : ∀ n ω, f n ω ≤ 1)
    (hclass : ∀ i, Tendsto
      (fun n => (μ n).expect (fun ω => if tag n ω = i then f n ω else 0))
      atTop (𝓝 0))
    (mass : I → ℝ) (hmass : HasSum mass 1)
    (hprob : ∀ i, Tendsto (fun n => (μ n).prob (fun ω => tag n ω = i))
      atTop (𝓝 (mass i))) :
    Tendsto (fun n => (μ n).expect (f n)) atTop (𝓝 0) :=
  tendsto_expect_zero_of_classwise_of_tight μ tag f hf0 hf1 hclass
    (eventually_tight_of_pointwise_prob μ tag mass hmass hprob)

/-- Expectations under the normalized finite conditional law. -/
theorem expect_condition {Ω : Type u} [Fintype Ω]
    (μ : FiniteLaw Ω) (P : Ω → Prop) (hP : 0 < μ.prob P) (f : Ω → ℝ) :
    (condition μ P hP).expect f =
      μ.expect (fun ω => if P ω then f ω else 0) / μ.prob P := by
  unfold expect
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  rw [condition_apply]
  by_cases h : P ω <;> simp [h]
  ring

/-- A positive limiting conditioning probability preserves a vanishing restricted expectation. -/
theorem tendsto_normalized_class_error_zero
    {Ω : ℕ → Type u} [∀ n, Fintype (Ω n)]
    (μ : (n : ℕ) → FiniteLaw (Ω n)) (P : (n : ℕ) → Ω n → Prop)
    (f : (n : ℕ) → Ω n → ℝ) {q : ℝ} (hq : 0 < q)
    (herror : Tendsto
      (fun n => (μ n).expect (fun ω => if P n ω then f n ω else 0)) atTop (𝓝 0))
    (hprob : Tendsto (fun n => (μ n).prob (P n)) atTop (𝓝 q)) :
    (∀ᶠ n in atTop, 0 < (μ n).prob (P n)) ∧
      Tendsto (fun n => (μ n).expect (fun ω => if P n ω then f n ω else 0) /
        (μ n).prob (P n)) atTop (𝓝 0) := by
  constructor
  · exact (tendsto_order.mp hprob).1 0 hq
  · simpa only [Pi.div_def, zero_div] using herror.div hprob hq.ne'

theorem tendsto_expect_condition_zero
    {Ω : ℕ → Type u} [∀ n, Fintype (Ω n)]
    (μ : (n : ℕ) → FiniteLaw (Ω n)) (P : (n : ℕ) → Ω n → Prop)
    (hP : ∀ n, 0 < (μ n).prob (P n)) (f : (n : ℕ) → Ω n → ℝ)
    {q : ℝ} (hq : 0 < q)
    (herror : Tendsto
      (fun n => (μ n).expect (fun ω => if P n ω then f n ω else 0)) atTop (𝓝 0))
    (hprob : Tendsto (fun n => (μ n).prob (P n)) atTop (𝓝 q)) :
    Tendsto (fun n => (condition (μ n) (P n) (hP n)).expect (f n)) atTop (𝓝 0) := by
  simp_rw [expect_condition]
  exact (tendsto_normalized_class_error_zero μ P f hq herror hprob).2

end Hypertrees.FiniteLaw

#print axioms Hypertrees.FiniteLaw.expect_le_finite_classes_add_tail
#print axioms Hypertrees.FiniteLaw.tendsto_expect_zero_of_classwise_of_tight
#print axioms Hypertrees.FiniteLaw.eventually_tight_of_pointwise_prob
#print axioms Hypertrees.FiniteLaw.tendsto_expect_zero_of_classwise_of_distribution
#print axioms Hypertrees.FiniteLaw.tendsto_normalized_class_error_zero
#print axioms Hypertrees.FiniteLaw.tendsto_expect_condition_zero
