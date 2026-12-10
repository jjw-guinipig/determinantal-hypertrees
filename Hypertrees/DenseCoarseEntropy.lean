import Hypertrees.DenseCochainCompletion
import Hypertrees.CochainTypes
import Hypertrees.FiniteLikelihood
import Hypertrees.CharacterConcentration

/-!
# Coarse kernel entropy is bounded by the actual cochain type cost

The independent variables are unordered edges. Off-diagonal block pairs are
reoriented before their empirical laws are formed. Within diagonal blocks,
averaging also mixes the two orientations and the uniform diagonal cells.
The likelihood inequality handles both operations without a correction term.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.FiniteWeakRegularity

variable {V C B : Type*} [Fintype V] [Fintype C]

/-- A positive entry remains positive under averaging over its block rectangle. -/
theorem averagedKernel_pos_of_pos (b : V → B) (W : V → V → FiniteLaw C)
    (i j : V) (g : C) (h : 0 < W i j g) : 0 < averagedKernel b W i j g := by
  change 0 < project b (vector W) ((i, j), g)
  rw [project_apply_eq_average]
  apply div_pos _ (mul_pos (Nat.cast_pos.mpr (fiber_card_pos b i))
    (Nat.cast_pos.mpr (fiber_card_pos b j)))
  have hrow : W i j g ≤ ∑ y ∈ fiber b j, vector W ((i, y), g) := by
    exact Finset.single_le_sum (fun y _ => (W i y).nonneg g) (mem_fiber_self b j)
  have hall : (∑ y ∈ fiber b j, vector W ((i, y), g)) ≤
      ∑ x ∈ fiber b i, ∑ y ∈ fiber b j, vector W ((x, y), g) := by
    exact Finset.single_le_sum
      (fun x _ => Finset.sum_nonneg (fun y _ => (W x y).nonneg g)) (mem_fiber_self b i)
  exact h.trans_le (hrow.trans hall)

/-- A cell law indexed by its block names, with a harmless value for empty cells. -/
def blockLaw [Nonempty C] (b : V → B) (W : V → V → FiniteLaw C)
    (a : B × B) : FiniteLaw C :=
  if h : ∃ i j, b i = a.1 ∧ b j = a.2 then
    averagedKernel b W h.choose h.choose_spec.choose
  else FiniteLaw.uniform

/-- Every occupied named cell has the actual averaged law. -/
theorem blockLaw_apply [Nonempty C] (b : V → B) (W : V → V → FiniteLaw C)
    (i j : V) : blockLaw b W (b i, b j) = averagedKernel b W i j := by
  have h : ∃ x y, b x = b i ∧ b y = b j := ⟨i, j, rfl, rfl⟩
  rw [blockLaw, dite_eq_left h]
  exact averagedKernel_eq_of_same_blocks b W h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2

end Hypertrees.FiniteWeakRegularity

namespace Hypertrees.CochainTypes

open FiniteWeakRegularity FiniteCochainKernel

variable {n k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Every originally observed label has positive mass in its coarse cell law. -/
theorem averaged_uniformDiagonal_observed_pos (a : Fin n → Fin k) (f : Cochain n G)
    (i j : Fin n) : 0 < averagedKernel a (uniformDiagonal f) i j (f i j) := by
  apply averagedKernel_pos_of_pos
  by_cases h : i = j
  · simp [uniformDiagonal, h, FiniteLaw.uniform, Fintype.card_pos]
  · simp [uniformDiagonal, h, FiniteLaw.pure]

omit [DecidableEq G] in
/-- The coarse diagonal law is positive at every group element. -/
theorem averaged_uniformDiagonal_diag_pos (a : Fin n → Fin k) (f : Cochain n G)
    (i : Fin n) (g : G) : 0 < averagedKernel a (uniformDiagonal f) i i g := by
  apply averagedKernel_pos_of_pos
  simp [uniformDiagonal, FiniteLaw.uniform, Fintype.card_pos]

omit [DecidableEq G] in
/-- Sorting the block names and reorienting the edge preserve its coarse likelihood. -/
theorem blockLaw_reoriented (a : Fin n → Fin k) (f : Cochain n G) (e : Edge n) :
    blockLaw a (uniformDiagonal f) (edgeBlock a e)
      (reorientedLabels (edgeReorientation a) f e) =
    averagedKernel a (uniformDiagonal f) e.val.1 e.val.2 (f e.val.1 e.val.2) := by
  have hs := averagedKernel_symmetric a (uniformDiagonal f) (uniformDiagonal_symmetric f)
  by_cases h : a e.val.1 ≤ a e.val.2
  · simp only [edgeBlock, edgeReorientation, h, ite_true, reorientedLabels,
      Equiv.refl_apply, blockLaw_apply]
    rfl
  · simp only [edgeBlock, edgeReorientation, h, ite_false, reorientedLabels,
      Equiv.neg_apply, blockLaw_apply]
    change averagedKernel a (uniformDiagonal f) e.val.2 e.val.1 (-f e.val.1 e.val.2) = _
    exact (hs e.val.1 e.val.2 (f e.val.1 e.val.2)).symm

/-- The entropy summed over ordered vertex pairs is at most twice the
actual entropy cost of the independently sampled unordered edge labels. -/
theorem sum_entropy_averaged_uniformDiagonal_le (a : Fin n → Fin k) (f : Cochain n G) :
    (∑ i, ∑ j, (averagedKernel a (uniformDiagonal f) i j).uniformEntropy) ≤
      2 * partitionRate a f := by
  let W := averagedKernel a (uniformDiagonal f)
  let L : Fin n → Fin n → ℝ := fun i j =>
    if i = j then 0 else Real.log ((Fintype.card G : ℝ) * W i j (f i j))
  have hsym : ∀ i j, L i j = L j i := by
    intro i j
    by_cases hij : i = j
    · subst j; rfl
    · have hs := averagedKernel_symmetric a (uniformDiagonal f)
        (uniformDiagonal_symmetric f) i j (f i j)
      simp only [L, hij, Ne.symm hij, ite_false]
      rw [Cochain.apply_reverse f i j]
      exact congrArg (fun x => Real.log ((Fintype.card G : ℝ) * x)) hs
  have hdiag : ∀ i, L i i = 0 := by intro i; simp [L]
  have hcell (i j : Fin n) :
      (∑ g, uniformDiagonal f i j g * Real.log ((Fintype.card G : ℝ) * W i j g)) ≤
      L i j := by
    by_cases hij : i = j
    · subst j
      simpa only [uniformDiagonal, ite_true, L, FiniteLaw.uniformCrossEntropy] using
        FiniteLaw.uniformCrossEntropy_uniform_le_zero (W i i)
          (averaged_uniformDiagonal_diag_pos a f i)
    · simp [uniformDiagonal, hij, FiniteLaw.pure, L]
  have hedge : (∑ e : Edge n, L e.val.1 e.val.2) ≤ partitionRate a f := by
    have hpos (e : Edge n) : 0 <
        blockLaw a (uniformDiagonal f) (edgeBlock a e)
          (reorientedLabels (edgeReorientation a) f e) := by
      rw [blockLaw_reoriented]
      exact averaged_uniformDiagonal_observed_pos a f _ _
    have h := FiniteTypes.sum_log_le_profileRate (edgeBlock a)
      (reorientedLabels (edgeReorientation a) f)
      (blockLaw a (uniformDiagonal f)) hpos
    simp_rw [blockLaw_reoriented] at h
    calc
      _ = ∑ e : Edge n, Real.log
          ((Fintype.card G : ℝ) * W e.val.1 e.val.2 (f e.val.1 e.val.2)) := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [L, ne_of_lt e.property, ite_false]
      _ ≤ _ := h
  rw [sum_uniformEntropy_averagedKernel]
  calc
    _ ≤ ∑ i, ∑ j, L i j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcell i j))
    _ = 2 * ∑ e : Edge n, L e.val.1 e.val.2 :=
      CharacterConcentration.sum_symmetric_zero_diag L hsym hdiag
    _ ≤ _ := mul_le_mul_of_nonneg_left hedge (by norm_num)

/-- With the normalized kernel rate, the coarse entropy costs no more than
the actual unordered-edge empirical profile. -/
theorem rate_averaged_uniformDiagonal_le [NeZero n]
    (a : Fin n → Fin k) (f : Cochain n G) :
    (n : ℝ)^2 * rate (averagedKernel a (uniformDiagonal f)) ≤ partitionRate a f := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := sum_entropy_averaged_uniformDiagonal_le a f
  unfold rate
  field_simp
  nlinarith

end Hypertrees.CochainTypes
