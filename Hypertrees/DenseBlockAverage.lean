import Hypertrees.DenseWeakRegularity

/-!
# Block projections are actual probability kernels

The orthogonal projection used by finite weak regularity is identified with
cell averaging. Its coordinates are nonnegative and normalized, so it
produces the actual finite kernels used by the entropy inequalities.
-/

open scoped BigOperators Classical
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.FiniteWeakRegularity

variable {V C B : Type*} [Fintype V] [Fintype C]

/-- Pairing with a cut test is the ordinary rectangle sum at its label. -/
theorem inner_cutTest (w : Space V C) (S T : Finset V) (g : C) :
    inner ℝ w (cutTest S T g) = ∑ i ∈ S, ∑ j ∈ T, w ((i, j), g) := by
  have ht (i j : V) :
      (∑ c : C, w ((i, j), c) *
        (if i ∈ S ∧ j ∈ T ∧ c = g then (1 : ℝ) else 0)) =
      if i ∈ S then (if j ∈ T then w ((i, j), g) else 0) else 0 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ T <;> simp [hi, hj]
  simp only [PiLp.inner_apply, Real.inner_apply, cutTest, Fintype.sum_prod_type]
  simp_rw [ht]
  simp

/-- The vertices in the same block as a given vertex. -/
def fiber (b : V → B) (i : V) : Finset V := Finset.univ.filter (fun j => b j = b i)

theorem mem_fiber_self (b : V → B) (i : V) : i ∈ fiber b i := by simp [fiber]

theorem fiber_card_pos (b : V → B) (i : V) : 0 < (fiber b i).card :=
  Finset.card_pos.mpr ⟨i, mem_fiber_self b i⟩

/-- A block rectangle test is already in the block-constant subspace. -/
theorem cutTest_fiber_mem (b : V → B) (i j : V) (g : C) :
    cutTest (fiber b i) (fiber b j) g ∈ blockSpace b := by
  intro x y x' y' c hx hy
  simp only [cutTest, PiLp.toLp_apply, fiber, Finset.mem_filter, Finset.mem_univ,
    true_and, hx, hy]

/-- Every projected coordinate satisfies the exact cell-sum identity. -/
theorem project_cell_sum (b : V → B) (w : Space V C) (i j : V) (g : C) :
    (∑ x ∈ fiber b i, ∑ y ∈ fiber b j, w ((x, y), g)) =
      ((fiber b i).card : ℝ) * (fiber b j).card * project b w ((i, j), g) := by
  have ho := (blockSpace (C := C) b).starProjection_inner_eq_zero w
    (cutTest (fiber b i) (fiber b j) g) (cutTest_fiber_mem b i j g)
  change inner ℝ (w - project b w) (cutTest (fiber b i) (fiber b j) g) = 0 at ho
  rw [inner_sub_left, inner_cutTest, inner_cutTest] at ho
  have hp : (∑ x ∈ fiber b i, ∑ y ∈ fiber b j, project b w ((x, y), g)) =
      ((fiber b i).card : ℝ) * (fiber b j).card * project b w ((i, j), g) := by
    have hm := (blockSpace (C := C) b).starProjection_apply_mem w
    change project b w ∈ blockSpace b at hm
    calc
      _ = ∑ _x ∈ fiber b i, ∑ _y ∈ fiber b j, project b w ((i, j), g) := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        exact hm x y i j g (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      _ = _ := by simp [mul_assoc]
  rw [hp] at ho
  linarith

/-- The projected coordinate is the arithmetic average over its block rectangle. -/
theorem project_apply_eq_average (b : V → B) (w : Space V C) (i j : V) (g : C) :
    project b w ((i, j), g) =
      (∑ x ∈ fiber b i, ∑ y ∈ fiber b j, w ((x, y), g)) /
        (((fiber b i).card : ℝ) * (fiber b j).card) := by
  have hd : (0 : ℝ) < ((fiber b i).card : ℝ) * (fiber b j).card :=
    mul_pos (Nat.cast_pos.mpr (fiber_card_pos b i)) (Nat.cast_pos.mpr (fiber_card_pos b j))
  apply (eq_div_iff hd.ne').2
  rw [mul_comm]
  exact (project_cell_sum b w i j g).symm

/-- Block averaging preserves nonnegativity. -/
theorem project_vector_nonneg (b : V → B) (W : V → V → FiniteLaw C)
    (i j : V) (g : C) : 0 ≤ project b (vector W) ((i, j), g) := by
  rw [project_apply_eq_average]
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  exact (W x y).nonneg g

/-- Block averaging preserves total mass exactly. -/
theorem sum_project_vector (b : V → B) (W : V → V → FiniteLaw C) (i j : V) :
    (∑ g : C, project b (vector W) ((i, j), g)) = 1 := by
  have hsum := congrArg (fun f : C → ℝ => ∑ g, f g)
    (funext (project_cell_sum b (vector W) i j))
  have he : (∑ g : C, ∑ x ∈ fiber b i, ∑ y ∈ fiber b j, vector W ((x, y), g)) =
      ((fiber b i).card : ℝ) * (fiber b j).card := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ x ∈ fiber b i, ∑ y ∈ fiber b j, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        exact (W x y).total
      _ = _ := by simp
  simp only at hsum
  rw [he, ← Finset.mul_sum] at hsum
  have hd : (0 : ℝ) < ((fiber b i).card : ℝ) * (fiber b j).card :=
    mul_pos (Nat.cast_pos.mpr (fiber_card_pos b i)) (Nat.cast_pos.mpr (fiber_card_pos b j))
  nlinarith

/-- The actual probability kernel obtained from the block projection. -/
def averagedKernel (b : V → B) (W : V → V → FiniteLaw C) (i j : V) : FiniteLaw C where
  mass g := project b (vector W) ((i, j), g)
  nonneg g := project_vector_nonneg b W i j g
  total := sum_project_vector b W i j

/-- The constructed law-valued kernel has exactly the orthogonal projection's vector. -/
theorem vector_averagedKernel (b : V → B) (W : V → V → FiniteLaw C) :
    vector (averagedKernel b W) = project b (vector W) := by
  ext a
  rfl

/-- The averaged law depends only on its two vertex blocks. -/
theorem averagedKernel_eq_of_same_blocks (b : V → B) (W : V → V → FiniteLaw C)
    {i j i' j' : V} (hi : b i = b i') (hj : b j = b j') :
    averagedKernel b W i j = averagedKernel b W i' j' := by
  apply FiniteLaw.ext
  intro g
  exact (blockSpace (C := C) b).starProjection_apply_mem (vector W) i j i' j' g hi hj

/-- Cell averaging preserves the reversal symmetry of a group-valued kernel. -/
theorem averagedKernel_symmetric [AddCommGroup C] (b : V → B)
    (W : V → V → FiniteLaw C) (hW : ∀ i j g, W i j g = W j i (-g)) :
    ∀ i j g, averagedKernel b W i j g = averagedKernel b W j i (-g) := by
  intro i j g
  change project b (vector W) ((i, j), g) = project b (vector W) ((j, i), -g)
  rw [project_apply_eq_average, project_apply_eq_average]
  have hs : (∑ x ∈ fiber b i, ∑ y ∈ fiber b j, vector W ((x, y), g)) =
      ∑ y ∈ fiber b j, ∑ x ∈ fiber b i, vector W ((y, x), -g) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    exact hW x y g
  rw [hs, mul_comm ((fiber b i).card : ℝ)]

/-- Applying any coordinate function to a block projection keeps it block-constant. -/
theorem function_project_mem (b : V → B) (w : Space V C) (F : C → ℝ → ℝ) :
    toLp 2 (fun a : (V × V) × C => F a.2 (project b w a)) ∈ blockSpace b := by
  intro i j i' j' g hi hj
  change F g (project b w ((i, j), g)) = F g (project b w ((i', j'), g))
  exact congrArg (F g)
    ((blockSpace (C := C) b).starProjection_apply_mem w i j i' j' g hi hj)

/-- Projection preserves pairings with coordinate functions of the projected kernel. -/
theorem sum_pairing_averagedKernel (b : V → B) (W : V → V → FiniteLaw C)
    (F : C → ℝ → ℝ) :
    (∑ i, ∑ j, ∑ g, W i j g * F g (averagedKernel b W i j g)) =
      ∑ i, ∑ j, ∑ g, averagedKernel b W i j g * F g (averagedKernel b W i j g) := by
  let z : Space V C := toLp 2 (fun a => F a.2 (project b (vector W) a))
  have hz : z ∈ blockSpace b := function_project_mem b (vector W) F
  have ho := (blockSpace (C := C) b).starProjection_inner_eq_zero (vector W) z hz
  change inner ℝ (vector W - project b (vector W)) z = 0 at ho
  rw [inner_sub_left] at ho
  have he : inner ℝ (vector W) z = inner ℝ (project b (vector W)) z := sub_eq_zero.mp ho
  simpa only [PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type,
    vector, z, averagedKernel] using he

/-- The entropy of a block average is the cross entropy against the original kernel. -/
theorem sum_uniformEntropy_averagedKernel (b : V → B) (W : V → V → FiniteLaw C) :
    (∑ i, ∑ j, (averagedKernel b W i j).uniformEntropy) =
      ∑ i, ∑ j, ∑ g, W i j g *
        Real.log ((Fintype.card C : ℝ) * averagedKernel b W i j g) := by
  exact (sum_pairing_averagedKernel b W
    (fun _ x => Real.log ((Fintype.card C : ℝ) * x))).symm

/-- Weak regularity in the ordinary rectangle-sum formulation for actual kernels. -/
theorem exists_averagedKernel_cut_close [Nonempty V] (W : V → V → FiniteLaw C)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 < (m : ℝ) * ε^2) :
    ∃ k ≤ 4^m, ∃ b : V → Fin k, ∀ S T : Finset V, ∀ g : C,
      |∑ i ∈ S, ∑ j ∈ T, (W i j g - averagedKernel b W i j g)| ≤
        ε * (Fintype.card V : ℝ)^2 := by
  obtain ⟨k, hk, b, hb⟩ := exists_cut_close_partition W hε hm
  refine ⟨k, hk, b, fun S T g => ?_⟩
  have h := hb S T g
  rw [inner_cutTest] at h
  exact h

end Hypertrees.FiniteWeakRegularity
