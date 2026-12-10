import Hypertrees.DenseFiniteKernel
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Finite weak regularity for kernels with a finite label set

Partitions are refined by the two vertex subsets witnessing a large cut
error. The conditional block approximation is the genuine orthogonal
projection onto block-constant arrays, and every unsuccessful refinement
increases its squared norm. This is a finite-dimensional energy argument.
-/

open scoped BigOperators Classical
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.FiniteWeakRegularity

variable {V C B : Type*} [Fintype V] [Fintype C]

abbrev Space (V C : Type*) [Fintype V] [Fintype C] :=
  EuclideanSpace ℝ ((V × V) × C)

/-- The subspace of arrays constant on every pair of vertex blocks, at each label. -/
def blockSpace (b : V → B) : Submodule ℝ (Space V C) where
  carrier := {w | ∀ i j i' j' g, b i = b i' → b j = b j' →
    w ((i, j), g) = w ((i', j'), g)}
  zero_mem' := by
    change ∀ i j i' j' g, b i = b i' → b j = b j' →
      (0 : Space V C) ((i, j), g) = (0 : Space V C) ((i', j'), g)
    intros
    rfl
  add_mem' := by
    intro x y hx hy i j i' j' g hi hj
    simp only [PiLp.add_apply, hx i j i' j' g hi hj, hy i j i' j' g hi hj]
  smul_mem' := by
    intro a x hx i j i' j' g hi hj
    simp only [PiLp.smul_apply, hx i j i' j' g hi hj]

/-- The genuine orthogonal block approximation. -/
def project (b : V → B) (w : Space V C) : Space V C := (blockSpace b).starProjection w

/-- Unnormalized block energy. Normalization by `|V|²` is deferred. -/
def energy (b : V → B) (w : Space V C) : ℝ := ‖project b w‖^2

theorem energy_nonneg (b : V → B) (w : Space V C) : 0 ≤ energy b w := sq_nonneg _

theorem energy_le (b : V → B) (w : Space V C) : energy b w ≤ ‖w‖^2 := by
  have hp : ‖project b w‖ ≤ ‖w‖ :=
    (blockSpace (C := C) b).norm_starProjection_apply_le w
  exact pow_le_pow_left₀ (norm_nonneg (project b w)) hp 2

/-- Refining a partition enlarges its block-constant subspace. -/
theorem blockSpace_le_of_refines {B' : Type*} (b : V → B) (b' : V → B')
    (h : ∀ i j, b' i = b' j → b i = b j) :
    blockSpace (C := C) b ≤ blockSpace b' := by
  intro w hw i j i' j' g hi hj
  exact hw i j i' j' g (h i i' hi) (h j j' hj)

/-- Pythagoras for two nested block approximations. -/
theorem energy_refinement {B' : Type*} (b : V → B) (b' : V → B')
    (h : blockSpace (C := C) b ≤ blockSpace b') (w : Space V C) :
    energy b' w = energy b w + ‖project b' w - project b w‖^2 := by
  have hc : project b (project b' w) = project b w := by
    have he := congrArg (fun T : Space V C →L[ℝ] Space V C => T w)
      (Submodule.starProjection_comp_starProjection_of_le h)
    exact he
  have ho : inner ℝ (project b' w - project b w) (project b w) = 0 := by
    have he := (blockSpace b).starProjection_inner_eq_zero (project b' w) (project b w)
      ((blockSpace b).starProjection_apply_mem w)
    change inner ℝ (project b' w - project b (project b' w)) (project b w) = 0 at he
    rwa [hc] at he
  have hor : inner ℝ (project b w) (project b' w - project b w) = 0 := by
    rw [real_inner_comm]
    exact ho
  have he := norm_add_sq_real (project b w) (project b' w - project b w)
  have ha : project b w + (project b' w - project b w) = project b' w := by abel
  rw [ha, hor] at he
  unfold energy
  nlinarith

/-- Rectangle indicators in a single label coordinate. -/
def cutTest (S T : Finset V) (g : C) : Space V C :=
  toLp 2 (fun a => if a.1.1 ∈ S ∧ a.1.2 ∈ T ∧ a.2 = g then 1 else 0)

/-- A cut test has squared norm at most the number of vertex pairs. -/
theorem cutTest_norm_sq_le (S T : Finset V) (g : C) :
    ‖cutTest S T g‖^2 ≤ (Fintype.card V : ℝ)^2 := by
  have ht (i j : V) :
      (∑ c : C, ‖(if i ∈ S ∧ j ∈ T ∧ c = g then (1 : ℝ) else 0)‖^2) =
        if i ∈ S ∧ j ∈ T then 1 else 0 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ T <;> simp [hi, hj]
  simp only [cutTest, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [ht]
  calc
    _ ≤ ∑ _i : V, ∑ _j : V, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> norm_num
    _ = _ := by simp [sq]

/-- A fixed-width binary code for a vertex partition. -/
abbrev Code (t : ℕ) := Fin t → Bool × Bool

/-- Refinement by the two subsets of a cut witness. -/
def extend {t : ℕ} (b : V → Code t) (S T : Finset V) : V → Code (t+1) :=
  fun i => Fin.cases (decide (i ∈ S), decide (i ∈ T)) (b i)

theorem extend_refines {t : ℕ} (b : V → Code t) (S T : Finset V) :
    blockSpace (C := C) b ≤ blockSpace (extend b S T) := by
  apply blockSpace_le_of_refines
  intro i j hij
  funext z
  have he := congrFun hij z.succ
  simpa only [extend, Fin.cases_succ] using he

/-- The cut witness becomes block-constant after refinement. -/
theorem cutTest_mem_extended {t : ℕ} (b : V → Code t) (S T : Finset V) (g : C) :
    cutTest S T g ∈ blockSpace (extend b S T) := by
  intro i j i' j' c hi hj
  have hS : decide (i ∈ S) = decide (i' ∈ S) := by
    have he := congrArg (fun z : Code (t+1) => (z 0).1) hi
    simpa only [extend, Fin.cases_zero] using he
  have hT : decide (j ∈ T) = decide (j' ∈ T) := by
    have he := congrArg (fun z : Code (t+1) => (z 0).2) hj
    simpa only [extend, Fin.cases_zero] using he
  have hS' : (i ∈ S) = (i' ∈ S) := by
    apply propext
    simpa only [decide_eq_decide] using hS
  have hT' : (j ∈ T) = (j' ∈ T) := by
    apply propext
    simpa only [decide_eq_decide] using hT
  simp only [cutTest, PiLp.toLp_apply, hS', hT']

/-- Being cut-close to the block approximation, simultaneously for every label. -/
def CutClose (b : V → B) (w : Space V C) (ε : ℝ) : Prop :=
  ∀ S T : Finset V, ∀ g : C,
    |inner ℝ (w - project b w) (cutTest S T g)| ≤ ε * (Fintype.card V : ℝ)^2

/-- A normalized finite probability kernel, represented in Euclidean space. -/
def vector (W : V → V → FiniteLaw C) : Space V C :=
  toLp 2 (fun a => W a.1.1 a.1.2 a.2)

/-- Normalization of every cell bounds the entire energy by `|V|²`. -/
theorem vector_norm_sq_le (W : V → V → FiniteLaw C) :
    ‖vector W‖^2 ≤ (Fintype.card V : ℝ)^2 := by
  have hcell (i j : V) : (∑ g, ‖W i j g‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ g, W i j g := by
        apply Finset.sum_le_sum
        intro g _
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [(W i j).nonneg g, (W i j).mass_le_one g]
      _ = 1 := (W i j).total
  simp only [vector, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _i : V, ∑ _j : V, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcell i j))
    _ = _ := by simp [sq]

set_option maxHeartbeats 200000 in
/-- Every witnessed cut error forces a definite increase in block energy. -/
theorem energy_increment [Nonempty V] {t : ℕ} (b : V → Code t)
    (w : Space V C) {ε : ℝ} (hε : 0 < ε) (S T : Finset V) (g : C)
    (hcut : ε * (Fintype.card V : ℝ)^2 <
      |inner ℝ (w - project b w) (cutTest S T g)|) :
    energy b w + ε^2 * (Fintype.card V : ℝ)^2 < energy (extend b S T) w := by
  let b' := extend b S T
  let d := project b' w - project b w
  have horth : inner ℝ (w - project b' w) (cutTest S T g) = 0 :=
    (blockSpace (C := C) b').starProjection_inner_eq_zero w (cutTest S T g)
      (cutTest_mem_extended b S T g)
  have heq : inner ℝ (w - project b w) (cutTest S T g) =
      inner ℝ d (cutTest S T g) := by
    simp only [inner_sub_left] at horth
    dsimp [d]
    simp only [inner_sub_left]
    linarith
  have hcs : |inner ℝ d (cutTest S T g)| ≤ ‖d‖ * ‖cutTest S T g‖ :=
    by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) d (cutTest S T g)
  have hlt : ε * (Fintype.card V : ℝ)^2 < ‖d‖ * ‖cutTest S T g‖ := by
    rw [heq] at hcut
    exact hcut.trans_le hcs
  have hsq := pow_lt_pow_left₀ hlt
    (show 0 ≤ ε * (Fintype.card V : ℝ)^2 by positivity) (show (2 : ℕ) ≠ 0 by decide)
  simp only [mul_pow] at hsq
  have hbound := mul_le_mul_of_nonneg_left (cutTest_norm_sq_le S T g) (sq_nonneg ‖d‖)
  have hN : (0 : ℝ) < (Fintype.card V : ℝ)^2 := by positivity
  have hd : ε^2 * (Fintype.card V : ℝ)^2 < ‖d‖^2 := by
    by_contra hnot
    have he := mul_le_mul_of_nonneg_right (le_of_not_gt hnot) hN.le
    nlinarith
  rw [energy_refinement b b' (extend_refines b S T) w]
  dsimp [d] at hd
  linarith

/-- If no earlier partition is cut-close, successive refinements force linear
energy growth. Every partition used has an explicit finite binary code. -/
theorem exists_close_or_energy [Nonempty V] (w : Space V C)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    (∃ t ≤ m, ∃ b : V → Code t, CutClose b w ε) ∨
      ∃ b : V → Code m, (m : ℝ) * ε^2 * (Fintype.card V : ℝ)^2 ≤ energy b w := by
  induction m with
  | zero =>
      right
      refine ⟨fun _ => Fin.elim0, ?_⟩
      simpa only [Nat.cast_zero, zero_mul] using energy_nonneg (fun _ : V => Fin.elim0) w
  | succ m ih =>
      rcases ih with ⟨t, htm, b, hb⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨t, htm.trans (Nat.le_succ m), b, hb⟩
      · by_cases hg : CutClose b w ε
        · exact Or.inl ⟨m, Nat.le_succ m, b, hg⟩
        · unfold CutClose at hg
          push Not at hg
          obtain ⟨S, T, g, hcut⟩ := hg
          refine Or.inr ⟨extend b S T, ?_⟩
          have hinc := energy_increment b w hε S T g hcut
          push_cast
          nlinarith

/-- Finite weak regularity for an actual normalized finite probability kernel.
The bound depends only on the requested error, and works simultaneously for
all labels without introducing a graphon compactness hypothesis. -/
theorem exists_cut_close_code [Nonempty V] (W : V → V → FiniteLaw C)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 < (m : ℝ) * ε^2) :
    ∃ t ≤ m, ∃ b : V → Code t, CutClose b (vector W) ε := by
  rcases exists_close_or_energy (vector W) hε m with hgood | ⟨b, hb⟩
  · exact hgood
  · have hu := (energy_le b (vector W)).trans (vector_norm_sq_le W)
    have hN : (0 : ℝ) < (Fintype.card V : ℝ)^2 := by positivity
    have hlo := mul_lt_mul_of_pos_right hm hN
    exfalso
    nlinarith

/-- Injective renaming of blocks leaves the projection unchanged. -/
theorem blockSpace_comp_injective {B' : Type*} (b : V → B) (e : B → B')
    (he : Function.Injective e) :
    blockSpace (C := C) (e ∘ b) = blockSpace b := by
  apply le_antisymm
  · exact blockSpace_le_of_refines (e ∘ b) b (fun _ _ h => congrArg e h)
  · exact blockSpace_le_of_refines b (e ∘ b) (fun _ _ h => he h)

theorem cutClose_comp_injective {B' : Type*} (b : V → B) (e : B → B')
    (he : Function.Injective e) (w : Space V C) (ε : ℝ) :
    CutClose (e ∘ b) w ε ↔ CutClose b w ε := by
  simp only [CutClose, project, blockSpace_comp_injective b e he]

theorem card_code (t : ℕ) : Fintype.card (Code t) = 4^t := by
  simp [Code, Fintype.card_prod]

/-- An explicit finite partition form of weak regularity. There are at most
`4^m` vertex blocks, where `m ε² > 1`, uniformly in the number of vertices
and simultaneously over the finite label set. -/
theorem exists_cut_close_partition [Nonempty V] (W : V → V → FiniteLaw C)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 < (m : ℝ) * ε^2) :
    ∃ k ≤ 4^m, ∃ b : V → Fin k, CutClose b (vector W) ε := by
  obtain ⟨t, htm, b, hb⟩ := exists_cut_close_code W hε hm
  let e := Fintype.equivFin (Code t)
  refine ⟨Fintype.card (Code t), ?_, e ∘ b, ?_⟩
  · rw [card_code]
    exact Nat.pow_le_pow_right (by norm_num) htm
  · exact (cutClose_comp_injective b e e.injective (vector W) ε).2 hb

end Hypertrees.FiniteWeakRegularity
