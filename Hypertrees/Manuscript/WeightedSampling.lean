import Hypertrees.Manuscript.Model

open scoped BigOperators Classical Topology NNReal
open Filter
noncomputable section

namespace Hypertrees.Manuscript

/-- Probability of drawing an atom from the remaining population. -/
def drawStep {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ≥0)
    (S : Finset α) (hS : S.Nonempty) : FiniteLaw α := by
  classical
  let W := ∑ a ∈ S, (w a : ℝ)
  let q := fun a => if W = 0 then (S.card : ℝ)⁻¹ else (w a : ℝ) / W
  refine { mass := fun a => if a ∈ S then q a else 0,
           nonneg := ?_, total := ?_ }
  · intro a
    have hW : 0 ≤ W := Finset.sum_nonneg fun a _ => (w a).property
    by_cases ha : a ∈ S <;> by_cases hz : W = 0 <;>
      simp [ha, q, hz] <;> positivity
  · rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (· ∈ S) = S := by ext; simp
    rw [hfilter]
    by_cases hz : W = 0
    · have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
      simp [q, hz, nsmul_eq_mul, hcard]
    · simp only [q, if_neg hz, ← Finset.sum_div]
      exact div_self hz

def nextFace {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ≥0) : FiniteLaw α :=
  drawStep w Finset.univ Finset.univ_nonempty

private theorem capacity_after_erase {α : Type*} [DecidableEq α] (S : Finset α)
    (a : α) {u : ℕ} (h : u+1 ≤ S.card) : u ≤ (S.erase a).card := by
  by_cases ha : a ∈ S
  · rw [Finset.card_erase_of_mem ha]; omega
  · simpa [ha] using (show u ≤ S.card by omega)

private def weightedStep {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ≥0)
    {u : ℕ} (S : Finset α) (h : u+1 ≤ S.card) (K : α → FiniteLaw (Fin u → α)) :
    FiniteLaw (Fin (u+1) → α) := by
    classical
    let μ := drawStep w S (Finset.card_pos.mp (by omega))
    refine { mass := fun x => μ (x 0) * K (x 0) (Fin.tail x),
             nonneg := fun x => mul_nonneg (μ.nonneg _) ((K _).nonneg _),
             total := ?_ }
    let e := Fin.consEquiv (fun _ : Fin (u+1) => α)
    rw [← e.sum_comp (fun x => μ (x 0) * K (x 0) (Fin.tail x)), Fintype.sum_prod_type]
    change (∑ a, ∑ t : Fin u → α, μ a * K a t) = 1
    simp_rw [← Finset.mul_sum, (K _).total, mul_one]
    exact μ.total

/-- Ordered sampling without replacement. The density recurses at the actual
head of the tuple, including after the last positive weight has been removed. -/
def weightedDraw {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ≥0) :
    (u : ℕ) → (S : Finset α) → u ≤ S.card → FiniteLaw (Fin u → α)
  | 0, _, _ => FiniteLaw.pure Fin.elim0
  | u+1, S, h => weightedStep w S h
      (fun a => weightedDraw w u (S.erase a) (capacity_after_erase S a h))

abbrev FaceWeights (u : ℕ) := (k : ℕ) → Triangle (treeIndex u k + 1) → ℝ≥0

theorem missing_capacity (u k : ℕ) (T : Hypertree (treeIndex u k)) : u ≤ T.facesᶜ.card := by
  rw [Finset.card_compl, card_triangle, T.card_faces]
  have he : (treeIndex u k+1).choose 3 = (treeIndex u k).choose 2 + (treeIndex u k).choose 3 := Nat.choose_succ_succ _ _
  rw [he,Nat.add_sub_cancel_left]
  have hl := linear_lower_choose_three (k+u)
  unfold treeIndex at *
  omega

def weightedMissing {u : ℕ} (w : FaceWeights u) : SamplingScheme u := fun k T => by
  classical
  exact FiniteLaw.map (fun z : Fin u → Triangle _ => fun i => (z i, true))
    (weightedDraw (w k) u T.facesᶜ (missing_capacity u k T))

/-- Convergence to zero of the maximum unconditional inclusion probability,
expressed uniformly over the varying finite set of faces. -/
def DiffuseInclusion {u : ℕ} (K : SamplingScheme u) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ t : Triangle (treeIndex u k + 1),
    (tupleMarginal (K k)).prob (fun x => ∃ i, (x i).1 = t) < ε

/-- Target of Corollary B for the sequential weighted sampler with vertex-order orientation. -/
def CorollaryB (p : ℕ) [Fact p.Prime] (u : ℕ) : Prop :=
  Odd p → ∀ w : FaceWeights u,
    (ConditionalUniformity p (weightedMissing w) ↔ DiffuseInclusion (weightedMissing w)) ∧
    (DiffuseInclusion (weightedMissing w) → QuotientLaw p (weightedMissing w))

/-- A heavy oriented atom in one slot forces a zero difference column
with probability at least the square of its mass. -/
theorem slot_collision_le_failure {n u p : ℕ} [Fact p.Prime]
    (ν : FiniteLaw (FaceTuple n u)) (i : Fin u) (t : OrientedFace n) :
    (ν.prob (fun x => x i = t))^2 ≤
      (FiniteLaw.prod ν ν).prob (fun xy => ¬ FullColumnRank (differenceColumns p xy.1 xy.2)) := by
  rw [pow_two, ← FiniteLaw.prob_prod_and]
  apply FiniteLaw.prob_mono
  intro xy h
  exact not_full_difference_of_match (h.1.trans h.2.symm)

/-- This necessity estimate also works for samplers using both orientations. -/
theorem inclusion_le_sqrt_failure {n u p : ℕ} [Fact p.Prime]
    (ν : FiniteLaw (FaceTuple n u)) (t : Triangle n) :
    ν.prob (fun x => ∃ i, (x i).1 = t) ≤
      (Fintype.card (Fin u × Bool) : ℝ) *
      Real.sqrt ((FiniteLaw.prod ν ν).prob
        (fun xy => ¬ FullColumnRank (differenceColumns p xy.1 xy.2))) := by
  classical
  let P := fun (ib : Fin u × Bool) (x : FaceTuple n u) => x ib.1 = (t, ib.2)
  have h := ν.prob_exists_le_sum P
  have hcover : ν.prob (fun x => ∃ i, (x i).1 = t) ≤ ν.prob (fun x => ∃ ib, P ib x) := by
    apply ν.prob_mono
    rintro x ⟨i, hi⟩
    exact ⟨(i, (x i).2), Prod.ext hi rfl⟩
  apply (hcover.trans h).trans
  let b := (FiniteLaw.prod ν ν).prob (fun xy => ¬ FullColumnRank (differenceColumns p xy.1 xy.2))
  have hslot (ib : Fin u × Bool) : ν.prob (P ib) ≤ Real.sqrt b := by
    have hs : (ν.prob (P ib))^2 ≤ b := slot_collision_le_failure (p := p) ν ib.1 (t, ib.2)
    calc
      _ = Real.sqrt ((ν.prob (P ib))^2) := (Real.sqrt_sq (ν.prob_nonneg _)).symm
      _ ≤ Real.sqrt b := Real.sqrt_le_sqrt hs
  simpa [b] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin u × Bool)))
    (fun i _ => hslot i)

theorem diffuse_of_difference_rank {u p : ℕ} [Fact p.Prime] (K : SamplingScheme u)
    (h : Tendsto (fun k => differenceRankProb p (K k)) atTop (𝓝 1)) :
    DiffuseInclusion K := by
  let b := fun k => (1 : ℝ) - differenceRankProb p (K k)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hs : Tendsto (fun k => (Fintype.card (Fin u × Bool) : ℝ) * Real.sqrt (b k))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (Fintype.card (Fin u × Bool) : ℝ))).mul
      hb.sqrt
  intro ε hε
  filter_upwards [(tendsto_order.mp hs).2 ε hε] with k hk
  intro t
  have hcomp := FiniteLaw.prob_not_add_prob
    (FiniteLaw.prod (tupleMarginal (K k)) (tupleMarginal (K k)))
    (fun xy => FullColumnRank (differenceColumns p xy.1 xy.2))
  have he : (FiniteLaw.prod (tupleMarginal (K k)) (tupleMarginal (K k))).prob
      (fun xy => ¬ FullColumnRank (differenceColumns p xy.1 xy.2)) = b k := by
    unfold b differenceRankProb
    linarith
  have hle := inclusion_le_sqrt_failure (p := p) (tupleMarginal (K k)) t
  rw [he] at hle
  exact hle.trans_lt hk

end Hypertrees.Manuscript
