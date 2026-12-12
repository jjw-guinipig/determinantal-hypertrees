import Hypertrees.Manuscript.GraphonLaplaceFinite
import Hypertrees.Manuscript.GraphonRateCut
import Hypertrees.Manuscript.GraphonCutCompact

/-!
# Upper Laplace bounds for the actual empirical cut graphon

The sampling law is the uniform law on actual cochains. Empirical kernels
use equal interval cells and the uniform diagonal. The finite partition
approximation and entropy costs are discharged by proved step identities.
-/

open MeasureTheory Filter
open scoped Classical ENNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon

variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev CutGraphon (G : Type*) [AddCommGroup G] [Fintype G] :=
  Cut.Space (G := G) (volume : Measure I)

/-- The actual uniformly completed empirical cochain kernel in cut space. -/
def empirical {n : ℕ} (f : Cochain (n+1) G) : CutGraphon G :=
  Cut.mk volume (Step.ofFinite (FiniteCochainKernel.uniformDiagonal f))
    (Step.symmetric_ofFinite _ (FiniteCochainKernel.uniformDiagonal_symmetric f))

/-- The actual coarse empirical kernel associated to a finite vertex partition. -/
def empiricalCoarse {n k : ℕ} (a : Fin (n+1) → Fin k) (f : Cochain (n+1) G) :
    CutGraphon G :=
  Cut.mk volume
    (Step.ofFinite (FiniteWeakRegularity.averagedKernel a
      (FiniteCochainKernel.uniformDiagonal f)))
    (Step.symmetric_ofFinite _ (FiniteWeakRegularity.averagedKernel_symmetric a _
      (FiniteCochainKernel.uniformDiagonal_symmetric f)))

theorem empiricalCoarse_approximation :
    ∀ δ : ℝ, 0 < δ → ∃ θ : ℝ, 0 < θ ∧
      ∀ (n k : ℕ) (a : Fin (n+1) → Fin k) (f : Cochain (n+1) G),
        FiniteCochainKernel.CoordinateCutClose
          (FiniteCochainKernel.uniformDiagonal f)
          (FiniteWeakRegularity.averagedKernel a (FiniteCochainKernel.uniformDiagonal f)) θ →
        dist (empirical f) (empiricalCoarse a f) < δ := by
  intro δ hδ
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro n k a f h
  exact (Step.cutSpace_dist_ofFinite_le _ _
    (FiniteCochainKernel.uniformDiagonal_symmetric f)
    (FiniteWeakRegularity.averagedKernel_symmetric a _
      (FiniteCochainKernel.uniformDiagonal_symmetric f)) h).trans_lt (half_lt_self hδ)

@[simp] theorem rateQ_empiricalCoarse {n k : ℕ}
    (a : Fin (n+1) → Fin k) (f : Cochain (n+1) G) :
    rateQ (empiricalCoarse a f) = FiniteCochainKernel.rate
      (FiniteWeakRegularity.averagedKernel a (FiniteCochainKernel.uniformDiagonal f)) := by
  exact rateQ_ofFinite _
    (FiniteWeakRegularity.averagedKernel_symmetric a _
      (FiniteCochainKernel.uniformDiagonal_symmetric f))

variable [DecidableEq G]

theorem empiricalCoarse_rate_le (n k : ℕ) (a : Fin (n+1) → Fin k)
    (f : Cochain (n+1) G) :
    ((n : ℝ)+1)^2 * rateQ (empiricalCoarse a f) ≤ CochainTypes.partitionRate a f := by
  rw [rateQ_empiricalCoarse]
  simpa only [Nat.cast_add, Nat.cast_one] using CochainTypes.rate_averaged_uniformDiagonal_le a f

/-- The upper Laplace bound on every compact subset of the actual cut space. -/
theorem empirical_laplace_upper_of_isCompact
    (K : Set (CutGraphon G)) (hK : IsCompact K)
    (Ψ : CutGraphon G → ℝ) (hΨ : Continuous Ψ)
    (b : ℝ) (hbound : ∀ W ∈ K, Ψ W ≤ rateQ W + b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).expect (fun f =>
        if empirical f ∈ K then Real.exp (((n : ℝ)+1)^2 * Ψ (empirical f)) else 0) ≤
        Real.exp ((b+ε)*((n : ℝ)+1)^2) :=
  Laplace.upper_of_cut_approximation
    (fun _ f => empirical f) (fun _ _ a f => empiricalCoarse a f) rateQ
    lowerSemicontinuous_rateQ empiricalCoarse_approximation empiricalCoarse_rate_le
    K hK Ψ hΨ b hbound hε

/-- The compact-set upper LDP for the actual empirical law. -/
theorem empirical_compact_upper
    (K : Set (CutGraphon G)) (hK : IsCompact K)
    (r : ℝ) (hr : ∀ W ∈ K, r ≤ rateQ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).prob (fun f => empirical f ∈ K) ≤
        Real.exp ((-r+ε)*((n : ℝ)+1)^2) := by
  have h := empirical_laplace_upper_of_isCompact K hK (fun _ => 0) continuous_const
    (-r) (fun W hW => by linarith [hr W hW]) hε
  simpa [FiniteLaw.expect, FiniteLaw.prob] using h

/-- The closed-set upper Laplace bound on the actual compact cut quotient. -/
theorem empirical_laplace_upper
    (K : Set (CutGraphon G)) (hK : IsClosed K)
    (Ψ : CutGraphon G → ℝ) (hΨ : Continuous Ψ)
    (b : ℝ) (hbound : ∀ W ∈ K, Ψ W ≤ rateQ W + b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).expect (fun f =>
        if empirical f ∈ K then Real.exp (((n : ℝ)+1)^2 * Ψ (empirical f)) else 0) ≤
        Real.exp ((b+ε)*((n : ℝ)+1)^2) :=
  empirical_laplace_upper_of_isCompact K hK.isCompact Ψ hΨ b hbound hε

/-- The empirical upper LDP for every closed subset of the compact cut space. -/
theorem empirical_closed_upper
    (K : Set (CutGraphon G)) (hK : IsClosed K)
    (r : ℝ) (hr : ∀ W ∈ K, r ≤ rateQ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law (n+1) G).prob (fun f => empirical f ∈ K) ≤
        Real.exp ((-r+ε)*((n : ℝ)+1)^2) :=
  empirical_compact_upper K hK.isCompact r hr hε

end Hypertrees.Manuscript.Graphon
