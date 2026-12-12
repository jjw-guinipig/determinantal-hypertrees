import Hypertrees.Manuscript.GraphonStepCompact
import Hypertrees.Manuscript.GraphonStepRelabel
import Hypertrees.DenseCoarseEntropy
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Canonical interval representation of finite block averages

Sorting the finite block labels puts each block in a consecutive interval.
The actual measure-preserving cell permutation identifies its cut class
with a member of the compact threshold-step family.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.StepCompact

open FiniteWeakRegularity

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {n k : ℕ} [NeZero n] [NeZero k]

def tag (j : Fin k) : Pattern k := fun r => decide (r ≤ j)

theorem tag_injective : Function.Injective (@tag k) := by
  intro i j h
  apply le_antisymm
  · have hi := congrFun h i
    simpa only [tag, le_refl, decide_true, true_eq_decide_iff] using hi
  · have hj := congrFun h j
    simpa only [tag, le_refl, decide_true, decide_eq_true_eq] using hj

def decode : Pattern k → Fin k := Function.invFun tag

@[simp] theorem decode_tag (j : Fin k) : decode (tag j) = j :=
  Function.leftInverse_invFun tag_injective j

def threshold (c : Fin n → Fin k) (j : Fin k) : I :=
  ⟨((Finset.univ.filter fun i => c i < j).card : ℝ) / n,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))).mpr (by
      have hh : (Finset.univ.filter fun i => c i < j).card ≤ n := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => c i < j)
      exact_mod_cast hh)⟩

theorem threshold_le_iff (c : Fin n → Fin k) (hc : Monotone c)
    (x : I) (hx : (x : ℝ) < 1) (j : Fin k) :
    threshold c j ≤ x ↔ j ≤ c (Step.cell n x) := by
  let i := Step.cell n x
  have hcell := (Step.cell_eq_iff_of_lt_one x hx i).mp rfl
  change (i : ℝ)/(n : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < ((i : ℝ)+1)/(n : ℝ) at hcell
  have hcount : (i : ℕ) < (Finset.univ.filter fun a => c a < j).card ↔ c i < j :=
    Tuple.lt_card_lt_iff_apply_lt_of_monotone hc
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  change ((Finset.univ.filter fun a => c a < j).card : ℝ) / n ≤ (x : ℝ) ↔ j ≤ c i
  by_cases h : j ≤ c i
  · have hi : (Finset.univ.filter fun a => c a < j).card ≤ (i : ℕ) :=
      Nat.le_of_not_gt (fun hh => (not_lt_of_ge h) (hcount.mp hh))
    have hi' : ((Finset.univ.filter fun a => c a < j).card : ℝ) / n ≤ (i : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi) hn.le
    exact ⟨fun _ => h, fun _ => hi'.trans hcell.1⟩
  · have hi := Nat.succ_le_of_lt (hcount.mpr (lt_of_not_ge h))
    have hi' : ((i : ℝ)+1)/n ≤ ((Finset.univ.filter fun a => c a < j).card : ℝ)/n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi) hn.le
    exact iff_of_false (not_le_of_gt (hcell.2.trans_le hi')) h

theorem part_threshold (c : Fin n → Fin k) (hc : Monotone c)
    (x : I) (hx : (x : ℝ) < 1) :
    part (threshold c) x = tag (c (Step.cell n x)) := by
  funext j
  simp only [part, tag, threshold_le_iff c hc x hx j]

def sortedParameters (b : Fin n → Fin k) (W : FiniteCochainKernel n G) : Parameters k G :=
  (threshold (b ∘ Tuple.sort b),
    fun a d => blockLaw b W (decode a, decode d))

theorem sortedParameters_kernel_ae (b : Fin n → Fin k) (W : FiniteCochainKernel n G)
    (hW : W.Symmetric) :
    ∀ᵐ xy : I × I ∂volume.prod volume,
      (kernel (sortedParameters b W)).law xy =
        (Step.ofFinite (fun i j => averagedKernel b W (Tuple.sort b i) (Tuple.sort b j))).law xy := by
  filter_upwards [Step.lt_one_prod_ae] with xy hxy
  apply FiniteLaw.ext
  intro g
  change symLaw (fun a d => blockLaw b W (decode a, decode d))
    (part (threshold (b ∘ Tuple.sort b)) xy.1)
    (part (threshold (b ∘ Tuple.sort b)) xy.2) g = _
  rw [part_threshold _ (Tuple.monotone_sort b) xy.1 hxy.1,
    part_threshold _ (Tuple.monotone_sort b) xy.2 hxy.2]
  let i := Tuple.sort b (Step.cell n xy.1)
  let j := Tuple.sort b (Step.cell n xy.2)
  change (blockLaw b W (decode (tag (b i)), decode (tag (b j))) g +
    blockLaw b W (decode (tag (b j)), decode (tag (b i))) (-g)) / 2 = _
  simp only [decode_tag, blockLaw_apply]
  change (averagedKernel b W (Tuple.sort b (Step.cell n xy.1)) (Tuple.sort b (Step.cell n xy.2)) g +
    averagedKernel b W (Tuple.sort b (Step.cell n xy.2)) (Tuple.sort b (Step.cell n xy.1)) (-g))/2 =
    averagedKernel b W (Tuple.sort b (Step.cell n xy.1)) (Tuple.sort b (Step.cell n xy.2)) g
  rw [← averagedKernel_symmetric b W hW _ _ g]
  ring

theorem averaged_mem_range (b : Fin n → Fin k) (W : FiniteCochainKernel n G)
    (hW : W.Symmetric) :
    Cut.mk volume (Step.ofFinite (averagedKernel b W))
      (Step.symmetric_ofFinite _ (averagedKernel_symmetric b W hW)) ∈
        Set.range (@toSpace G _ _ k) := by
  let Q : FiniteCochainKernel n G := averagedKernel b W
  have hQ : FiniteCochainKernel.Symmetric Q := averagedKernel_symmetric b W hW
  let e := Step.permutationRelabel (Tuple.sort b)
  have hae : ∀ᵐ xy : I × I ∂volume.prod volume,
      (kernel (sortedParameters b W)).law xy =
        (Cut.pullback volume e (Step.ofFinite Q)).law xy := by
    filter_upwards [sortedParameters_kernel_ae b W hW,
      Step.pullback_ofFinite_permutation_ae (Tuple.sort b) Q] with xy h₁ h₂
    exact h₁.trans h₂.symm
  refine ⟨sortedParameters b W, ?_⟩
  have heq := Cut.mk_eq_of_ae_eq volume (kernel (sortedParameters b W))
    (Cut.pullback volume e (Step.ofFinite Q)) (kernel_symmetric _)
    (Cut.symmetric_pullback volume _ (Step.symmetric_ofFinite Q hQ) e) hae
  rw [Cut.mk_pullback] at heq
  exact heq

end Hypertrees.Manuscript.Graphon.StepCompact
