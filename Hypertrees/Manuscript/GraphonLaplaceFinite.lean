import Hypertrees.DensePhiLaplace
import Hypertrees.FiniteTypePrefactor
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact upper Laplace bounds from actual finite cochain types

The probability law and entropy costs in this file are the actual uniform
cochain law and unordered-edge profile costs. The topological hypotheses
are separated from those finite estimates: a compact set, a lower
semicontinuous rate, and approximation by bounded vertex partitions imply
the restricted upper Laplace bound.

The final graphon theorem must discharge the embedding, cut approximation,
rate comparison, and compactness hypotheses for the actual cut quotient.
No large-deviation or Laplace conclusion is assumed as a structure field.
-/

open Filter
open scoped BigOperators Classical Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Hypertrees.Manuscript.Graphon.Laplace

/-- Lower semicontinuity makes the potential-rate inequality uniform for
nearby coarse approximations of points in a compact set. -/
theorem exists_radius_of_compact_rate_bound
    {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {I Ψ : X → ℝ} (hI : LowerSemicontinuous I) (hΨ : Continuous Ψ)
    {b ε : ℝ} (hε : 0 < ε) (hbound : ∀ x ∈ K, Ψ x ≤ I x + b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : X, dist x y < δ →
      Ψ x ≤ I y + b + ε := by
  let D : Set (X × X) := (fun x : X => (x,x)) '' K
  have hD : IsCompact D := hK.image (continuous_id.prodMk continuous_id)
  have hlsc : LowerSemicontinuous (fun z : X × X => I z.2 + -Ψ z.1) :=
    (hI.comp continuous_snd).add ((hΨ.comp continuous_fst).neg.lowerSemicontinuous)
  have hopen : IsOpen {z : X × X | -b - ε < I z.2 + -Ψ z.1} :=
    hlsc.isOpen_preimage (-b-ε)
  have hsub : D ⊆ {z : X × X | -b - ε < I z.2 + -Ψ z.1} := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hbound x hx
    dsimp
    linarith
  obtain ⟨δ, hδ, hthick⟩ := hD.exists_thickening_subset_open hopen hsub
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hxy
  have hmem : (x,y) ∈ Metric.thickening δ D := by
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(x,x), ⟨x, hx, rfl⟩, ?_⟩
    simpa only [dist_prod_same_left, dist_comm] using hxy
  have h := hthick hmem
  dsimp at h
  linarith

open CochainTypes FiniteCochainKernel FiniteWeakRegularity

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A pointwise profile witness is paid for by the exact uniform cochain
law, with the explicit finite partition/type prefactor. -/
theorem expect_le_partition_cost {n k : ℕ}
    (P : Cochain (n+1) G → Prop) (F : Cochain (n+1) G → ℝ) (c : ℝ)
    (hpoint : ∀ f, P f → ∃ a : Fin (n+1) → Fin k,
      ((n : ℝ)+1)^2 * F f ≤ partitionRate a f + c*((n : ℝ)+1)^2) :
    (UniformCochains.law (n+1) G).expect (fun f =>
      if P f then Real.exp (((n : ℝ)+1)^2 * F f) else 0) ≤
      Real.exp (c*((n : ℝ)+1)^2) *
        ((k : ℝ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^(k*k*Fintype.card G)) := by
  have hp (f : Cochain (n+1) G) :
      (if P f then Real.exp (((n : ℝ)+1)^2 * F f) else 0) ≤
      Real.exp (c*((n : ℝ)+1)^2) *
        ∑ a : Fin (n+1) → Fin k, Real.exp (partitionRate a f) := by
    by_cases hf : P f
    · rw [ite_eq_left hf]
      obtain ⟨a, ha⟩ := hpoint f hf
      have hterm : Real.exp (partitionRate a f) ≤
          ∑ d : Fin (n+1) → Fin k, Real.exp (partitionRate d f) :=
        Finset.single_le_sum (fun d _ => (Real.exp_pos _).le) (Finset.mem_univ a)
      calc
        _ ≤ Real.exp (partitionRate a f + c*((n : ℝ)+1)^2) := Real.exp_le_exp.mpr ha
        _ = Real.exp (c*((n : ℝ)+1)^2) * Real.exp (partitionRate a f) := by
          rw [Real.exp_add, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
    · rw [ite_eq_right hf]
      positivity
  have h := (UniformCochains.law (n+1) G).expect_mono hp
  rw [FiniteLaw.expect_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (expect_sum_exp_partitionRate_le (G := G) (n+1) k) (Real.exp_pos _).le)

/-- The restricted upper Laplace bound for actual empirical points whose finite
averages uniformly approximate them and pay their rate cost.
The approximation condition is deterministic, and the law is concrete. -/
theorem upper_of_cut_approximation
    {X : Type*} [PseudoMetricSpace X]
    (empirical : ∀ n : ℕ, Cochain (n+1) G → X)
    (coarse : ∀ n k : ℕ, (Fin (n+1) → Fin k) → Cochain (n+1) G → X)
    (I : X → ℝ)
    (hI : LowerSemicontinuous I)
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ θ : ℝ, 0 < θ ∧
      ∀ (n k : ℕ) (a : Fin (n+1) → Fin k) (f : Cochain (n+1) G),
        CoordinateCutClose (uniformDiagonal f) (averagedKernel a (uniformDiagonal f)) θ →
          dist (empirical n f) (coarse n k a f) < δ)
    (hrate : ∀ (n k : ℕ) (a : Fin (n+1) → Fin k) (f : Cochain (n+1) G),
      ((n : ℝ)+1)^2 * I (coarse n k a f) ≤
        partitionRate a f)
    (K : Set X) (hK : IsCompact K) (Ψ : X → ℝ) (hΨ : Continuous Ψ)
    (b : ℝ) (hbound : ∀ x ∈ K, Ψ x ≤ I x + b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).expect (fun f =>
        if empirical n f ∈ K then
          Real.exp (((n : ℝ)+1)^2 * Ψ (empirical n f)) else 0) ≤
        Real.exp ((b+ε)*((n : ℝ)+1)^2) := by
  obtain ⟨δ, hδ, hnear⟩ := exists_radius_of_compact_rate_bound hK hI hΨ
    (show 0 < ε/2 by positivity) hbound
  obtain ⟨θ, hθ, hclose⟩ := hclose δ hδ
  obtain ⟨m, hm'⟩ := exists_nat_gt (1/θ^2)
  have hm : 1 < (m : ℝ)*θ^2 := (div_lt_iff₀ (sq_pos_of_pos hθ)).mp hm'
  let k : ℕ := 4^m
  have hpoint (n : ℕ) (f : Cochain (n+1) G)
      (hf : empirical n f ∈ K) :
      ∃ a : Fin (n+1) → Fin k,
        ((n : ℝ)+1)^2 * Ψ (empirical n f) ≤
          partitionRate a f + (b+ε/2)*((n : ℝ)+1)^2 := by
    obtain ⟨a, ha⟩ := exists_cut_close_fixed_partition (uniformDiagonal f) hθ hm
    have hdist := hclose n k a f ha
    have hb := hnear _ hf _ hdist
    have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg ((n : ℝ)+1))
    have hcost := hrate n k a f
    exact ⟨a, by nlinarith⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (FiniteTypePrefactor.eventually_le_exp k (k*k*Fintype.card G)
      (show 0 < ε/2 by positivity))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpre := hN (n+1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hpre
  have hfinite := expect_le_partition_cost
    (fun f : Cochain (n+1) G => empirical n f ∈ K)
    (fun f => Ψ (empirical n f)) (b+ε/2) (hpoint n)
  calc
    _ ≤ Real.exp ((b+ε/2)*((n : ℝ)+1)^2) *
        ((k : ℝ)^(n+1) * (((n+1).choose 2 : ℝ)+1)^(k*k*Fintype.card G)) := hfinite
    _ ≤ Real.exp ((b+ε/2)*((n : ℝ)+1)^2) *
        Real.exp ((ε/2)*((n : ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_left hpre (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The exponentiated closed-set upper LDP is the zero-potential case of
upper Laplace. This formulation remains valid for empty events. -/
theorem closed_upper_of_cut_approximation
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (empirical : ∀ n : ℕ, Cochain (n+1) G → X)
    (coarse : ∀ n k : ℕ, (Fin (n+1) → Fin k) → Cochain (n+1) G → X)
    (I : X → ℝ)
    (hI : LowerSemicontinuous I)
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ θ : ℝ, 0 < θ ∧
      ∀ (n k : ℕ) (a : Fin (n+1) → Fin k) (f : Cochain (n+1) G),
        CoordinateCutClose (uniformDiagonal f) (averagedKernel a (uniformDiagonal f)) θ →
          dist (empirical n f) (coarse n k a f) < δ)
    (hrate : ∀ (n k : ℕ) (a : Fin (n+1) → Fin k) (f : Cochain (n+1) G),
      ((n : ℝ)+1)^2 * I (coarse n k a f) ≤
        partitionRate a f)
    (K : Set X) (hK : IsClosed K) (r : ℝ) (hr : ∀ x ∈ K, r ≤ I x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).prob
        (fun f => empirical n f ∈ K) ≤
          Real.exp ((-r+ε)*((n : ℝ)+1)^2) := by
  have h := upper_of_cut_approximation empirical coarse I hI hclose hrate K hK.isCompact
    (fun _ => 0) continuous_const (-r) (fun x hx => by linarith [hr x hx]) hε
  simpa [FiniteLaw.expect, FiniteLaw.prob] using h

end Hypertrees.Manuscript.Graphon.Laplace
