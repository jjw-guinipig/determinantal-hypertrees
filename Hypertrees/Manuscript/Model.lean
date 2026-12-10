import Hypertrees.MainTheorems
import Hypertrees.Manuscript.BoundaryRank

open scoped BigOperators Classical Topology
open Filter
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript

/-- The index of a hypertree on the common tail of the sampling models.
The number of vertices is one more than this index. -/
abbrev treeIndex (u k : ℕ) := k + u + 3

abbrev Kernel (n u : ℕ) := Hypertree n → FiniteLaw (FaceTuple (n+1) u)
abbrev SamplingScheme (u : ℕ) := (k : ℕ) → Kernel (treeIndex u k) u

variable {n u : ℕ}

def tupleMarginal (K : Kernel n u) : FiniteLaw (FaceTuple (n+1) u) :=
  FiniteLaw.map (fun s : (Σ _ : Hypertree n, FaceTuple (n+1) u) => s.2)
    (FiniteLaw.sigma (Hypertree.law n) K)

def independenceError (K : Kernel n u) : ℝ :=
  (Hypertree.law n).expect fun T => FiniteLaw.tv (K T) (tupleMarginal K)

def AsymptoticallyIndependent (K : SamplingScheme u) : Prop :=
  Tendsto (fun k => independenceError (K k)) atTop (𝓝 0)

def classes (p : ℕ) [Fact p.Prime] (T : Hypertree n)
    (x : FaceTuple (n+1) u) (i : Fin u) : T.PrimaryHomology p :=
  PrimaryComponent.projection T.Homology p
    (BoundarySampling.orientedBoundaryClass (T.faces : Set (Triangle (n+1))) (x i).1 (x i).2)

/-- Actual filled homology for an arbitrary ordered tuple, including repeated or present faces. -/
abbrev Filled (p : ℕ) (T : Hypertree n) (x : FaceTuple (n+1) u) :=
  PrimaryPart (FirstHomology ((T.faces : Set (Triangle (n+1))) ∪ Set.range (fun i => (x i).1))) p

def fillingEquiv (p : ℕ) [Fact p.Prime] (T : Hypertree n) (x : FaceTuple (n+1) u) :
    Filled p T x ≃+ (T.PrimaryHomology p ⧸ relationSubgroup (classes p T x)) :=
  BoundarySampling.primaryFillingOrientedEquiv (T.faces : Set (Triangle (n+1))) p
    (fun i => (x i).1) (fun i => (x i).2)

def classMass (p : ℕ) (K : Kernel n u) (G : Type*) [AddCommGroup G] : ℝ :=
  (Hypertree.law n).expect fun T => (K T).prob fun x => Nonempty (Filled p T x ≃+ G)

def boundaryTV (p : ℕ) [Fact p.Prime] (K : Kernel n u) : ℝ :=
  (Hypertree.law n).expect fun T => FiniteLaw.tv (FiniteLaw.map (classes p T) (K T))
    (FiniteLaw.iid (FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)) u)

def quotientRankProb (p : ℕ) [Fact p.Prime] (K : Kernel n u) : ℝ :=
  (tupleMarginal K).prob fun x => FullColumnRank (fun i => boundaryColumn p (x i))

def differenceRankProb (p : ℕ) [Fact p.Prime] (K : Kernel n u) : ℝ :=
  let ν := tupleMarginal K
  (FiniteLaw.prod ν ν).prob fun xy => FullColumnRank (differenceColumns p xy.1 xy.2)

def QuotientLaw (p : ℕ) [Fact p.Prime] (K : SamplingScheme u) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsAddPGroup p G →
    Tendsto (fun k => classMass p (K k) G) atTop
      (𝓝 (PGroupMoment.clConstant (p : ℝ) u / ((Nat.card G : ℝ)^u * Nat.card (G ≃+ G))))

def ConditionalUniformity (p : ℕ) [Fact p.Prime] (K : SamplingScheme u) : Prop :=
  Tendsto (fun k => boundaryTV p (K k)) atTop (𝓝 0)

/-- Target of Theorem A(a). All point masses converge simultaneously on the left. -/
def TheoremAQuotient (p : ℕ) [Fact p.Prime] (u : ℕ) : Prop :=
  Odd p → ∀ K : SamplingScheme u, AsymptoticallyIndependent K →
    (QuotientLaw p K ↔ Tendsto (fun k => quotientRankProb p (K k)) atTop (𝓝 1))

/-- Target of Theorem A(b). The primed tuple is an independent copy of the marginal. -/
def TheoremABoundary (p : ℕ) [Fact p.Prime] (u : ℕ) : Prop :=
  Odd p → ∀ K : SamplingScheme u, AsymptoticallyIndependent K →
    (ConditionalUniformity p K ↔ Tendsto (fun k => differenceRankProb p (K k)) atTop (𝓝 1))

/-- Replacing the kernel by its marginal costs at most the same error for every class. -/
theorem classMass_decoupling (p : ℕ) (K : Kernel n u) (G : Type*) [AddCommGroup G] :
    |classMass p K G - classMass p (fun _ => tupleMarginal K) G| ≤ independenceError K := by
  unfold classMass independenceError
  rw [← FiniteLaw.expect_sub]
  exact (FiniteLaw.abs_expect_le _ _).trans (FiniteLaw.expect_mono _ fun T =>
    FiniteLaw.abs_prob_sub_le_tv _ _ _)

/-- Decoupling also controls the expected TV of the joint boundary classes. -/
theorem boundaryTV_decoupling (p : ℕ) [Fact p.Prime] (K : Kernel n u) :
    |boundaryTV p K - boundaryTV p (fun _ => tupleMarginal K)| ≤ independenceError K := by
  unfold boundaryTV independenceError
  rw [← FiniteLaw.expect_sub]
  apply (FiniteLaw.abs_expect_le _ _).trans
  apply FiniteLaw.expect_mono
  intro T
  let μ := FiniteLaw.map (classes p T) (K T)
  let ν := FiniteLaw.map (classes p T) (tupleMarginal K)
  let U := FiniteLaw.iid (FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)) u
  have h := FiniteLaw.tv_map_le (classes p T) (K T) (tupleMarginal K)
  change FiniteLaw.tv μ ν ≤ _ at h
  change |FiniteLaw.tv μ U - FiniteLaw.tv ν U| ≤ _
  have h₁ := FiniteLaw.tv_triangle μ ν U
  have h₂ := FiniteLaw.tv_triangle ν μ U
  rw [FiniteLaw.tv_comm ν μ] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Hypertrees.Manuscript
