import Hypertrees.FiniteTypes
import Hypertrees.UniformCochains

/-!
# Entropy costs for actual cochain vertex partitions

Edge labels are independently reoriented according to the vertex blocks.
Their empirical block profile therefore satisfies the proved finite
method-of-types bound. Summing over every vertex partition permits a
partition chosen after seeing the cochain, with only an `exp(O(n))` cost.
This module does not assume or assert weak regularity or a Laplace principle.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.CochainTypes

variable {n k : ℕ} {G B : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype B] [DecidableEq B]

/-- Applying fixed independent bijections to the increasing-edge labels. -/
def reorientedLabels (e : Edge n → G ≃ G) (f : Cochain n G) : Edge n → G :=
  fun i => e i (Cochain.edgeEquiv n G f i)

omit [Fintype G] [DecidableEq G] in
@[simp] theorem reorientedLabels_inverse (e : Edge n → G ≃ G) (x : Edge n → G) :
    reorientedLabels e ((Cochain.edgeEquiv n G).symm x) = fun i => e i (x i) := by
  unfold reorientedLabels
  rw [Equiv.apply_symm_apply]

/-- The actual cochain law has the same profile moment bound after reorientation. -/
theorem expect_exp_edge_profileRate_le (b : Edge n → B) (e : Edge n → G ≃ G) :
    (UniformCochains.law n G).expect
      (fun f => Real.exp (FiniteTypes.profileRate b
        (FiniteTypes.blockProfile b (reorientedLabels e f)))) ≤
      ((n.choose 2 : ℝ) + 1) ^ (Fintype.card B * Fintype.card G) := by
  rw [UniformCochains.law, FiniteLaw.expect_map]
  simp_rw [reorientedLabels_inverse]
  have h := FiniteTypes.expect_exp_reoriented_profileRate_le b e
  rw [card_edge] at h
  exact h

/-- The unordered pair of vertex-block labels, written in increasing order. -/
def edgeBlock (a : Fin n → Fin k) (e : Edge n) : Fin k × Fin k :=
  if a e.val.1 ≤ a e.val.2 then (a e.val.1, a e.val.2)
  else (a e.val.2, a e.val.1)

/-- An edge is oriented from the earlier vertex block to the later one.
Within a block, its original increasing-vertex orientation is retained. -/
def edgeReorientation (a : Fin n → Fin k) (e : Edge n) : G ≃ G :=
  if a e.val.1 ≤ a e.val.2 then Equiv.refl G else Equiv.neg G

/-- The actual entropy cost of the empirical edge-label profile for a vertex partition. -/
def partitionRate (a : Fin n → Fin k) (f : Cochain n G) : ℝ :=
  FiniteTypes.profileRate (edgeBlock a)
    (FiniteTypes.blockProfile (edgeBlock a)
      (reorientedLabels (edgeReorientation a) f))

/-- A fixed vertex partition has only a polynomial type cost. -/
theorem expect_exp_partitionRate_le (a : Fin n → Fin k) :
    (UniformCochains.law n G).expect (fun f => Real.exp (partitionRate a f)) ≤
      ((n.choose 2 : ℝ) + 1) ^ (k * k * Fintype.card G) := by
  simpa only [partitionRate, Fintype.card_prod, Fintype.card_fin] using
    expect_exp_edge_profileRate_le (G := G) (edgeBlock a) (edgeReorientation a)

/-- The entropy bound remains subexponential on the `n²` scale even when all
vertex partitions with at most `k` named blocks are considered simultaneously. -/
theorem expect_sum_exp_partitionRate_le (n k : ℕ) :
    (UniformCochains.law n G).expect
      (fun f => ∑ a : Fin n → Fin k, Real.exp (partitionRate a f)) ≤
      (k : ℝ)^n * ((n.choose 2 : ℝ) + 1) ^ (k * k * Fintype.card G) := by
  have he : (UniformCochains.law n G).expect
      (fun f => ∑ a : Fin n → Fin k, Real.exp (partitionRate a f)) =
      ∑ a : Fin n → Fin k, (UniformCochains.law n G).expect
        (fun f => Real.exp (partitionRate a f)) := by
    simp only [FiniteLaw.expect, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  calc
    _ ≤ ∑ _a : Fin n → Fin k,
        ((n.choose 2 : ℝ) + 1) ^ (k * k * Fintype.card G) :=
      Finset.sum_le_sum (fun a _ => expect_exp_partitionRate_le a)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

end Hypertrees.CochainTypes
