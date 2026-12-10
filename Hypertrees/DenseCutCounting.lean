import Hypertrees.DenseBlockAverage

/-!
# Finite cut estimates for bounded edge weights

A rectangle-sum bound controls every bilinear test with weights in `[0,1]`.
The proof selects positive rows and columns, so no measure-theoretic layer
cake formula or graphon compactness is needed.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.FiniteCutCounting

variable {V : Type*} [Fintype V]

/-- The unnormalized cut bound, tested on all vertex rectangles. -/
def CutBound (A : V → V → ℝ) (δ : ℝ) : Prop :=
  ∀ S T : Finset V, |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ δ

/-- Edge weights bounded by one and nonnegative. -/
def Bounded (A : V → V → ℝ) : Prop := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

/-- Every weighted real sum is bounded above by the sum of its positive terms. -/
theorem weighted_sum_le_positive (a c : V → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (∑ i, a i * c i) ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ c i), c i := by
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0 ≤ c i
  · simp only [h, ite_true]
    exact mul_le_of_le_one_left h (ha i).2
  · simp only [h, ite_false]
    exact mul_nonpos_of_nonneg_of_nonpos (ha i).1 (le_of_not_ge h)

/-- A cut bound controls all nonnegative rank-one tests bounded by one. -/
theorem weighted_sum_le (A : V → V → ℝ) {δ : ℝ} (hA : CutBound A δ)
    (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    (∑ i, ∑ j, a i * A i j * b j) ≤ δ := by
  let S := Finset.univ.filter (fun i => 0 ≤ ∑ j, A i j * b j)
  let T := Finset.univ.filter (fun j => 0 ≤ ∑ i ∈ S, A i j)
  calc
    _ = ∑ i, a i * ∑ j, A i j * b j := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i ∈ S, ∑ j, A i j * b j := weighted_sum_le_positive a _ ha
    _ = ∑ j, b j * ∑ i ∈ S, A i j := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_comm]
    _ ≤ ∑ j ∈ T, ∑ i ∈ S, A i j := weighted_sum_le_positive b _ hb
    _ = ∑ i ∈ S, ∑ j ∈ T, A i j := Finset.sum_comm
    _ ≤ |∑ i ∈ S, ∑ j ∈ T, A i j| := le_abs_self _
    _ ≤ δ := hA S T

/-- The two-sided bounded-weight cut estimate. -/
theorem abs_weighted_sum_le (A : V → V → ℝ) {δ : ℝ} (hA : CutBound A δ)
    (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    |∑ i, ∑ j, a i * A i j * b j| ≤ δ := by
  apply abs_le.mpr
  constructor
  · have hneg : CutBound (fun i j => -A i j) δ := by
      intro S T
      simpa only [Finset.sum_neg_distrib, abs_neg] using hA S T
    have h := weighted_sum_le (fun i j => -A i j) hneg a b ha hb
    simp only [mul_neg, neg_mul, Finset.sum_neg_distrib] at h
    linarith
  · exact weighted_sum_le A hA a b ha hb

/-- Triangle sum with three possibly distinct edge kernels. -/
def triangle (A B C : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i j * B i k * C k j

/-- Diamond sum with five possibly distinct edge kernels. -/
def diamond (A B C D E : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j * B i k * C k j * D i l * E l j

/-- The triangle sum when the changed kernel is its first edge. -/
theorem abs_triangle_le (A B C : V → V → ℝ) {δ : ℝ} (hA : CutBound A δ)
    (hB : Bounded B) (hC : Bounded C) :
    |triangle A B C| ≤ (Fintype.card V : ℝ) * δ := by
  have he : triangle A B C = ∑ k, ∑ i, ∑ j, B i k * A i j * C k j := by
    unfold triangle
    simp_rw [Finset.sum_comm (f := fun j k => A _ j * B _ k * C k j)]
    rw [Finset.sum_comm]
    congr 1
    ext k
    congr 1
    ext i
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  calc
    _ ≤ ∑ k, |∑ i, ∑ j, B i k * A i j * C k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : V, δ := Finset.sum_le_sum (fun k _ =>
      abs_weighted_sum_le A hA (fun i => B i k) (C k) (fun i => hB i k) (hC k))
    _ = _ := by simp

/-- The same estimate for the second edge, by rearranging the triangle. -/
theorem abs_triangle_second_le (A B C : V → V → ℝ) {δ : ℝ} (hB : CutBound B δ)
    (hA : Bounded A) (hC : Bounded C) :
    |triangle A B C| ≤ (Fintype.card V : ℝ) * δ := by
  have he : triangle A B C = triangle B A (fun i j => C j i) := by
    unfold triangle
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  exact abs_triangle_le B A _ hB hA (fun i j => hC j i)

/-- The same estimate for the third edge. -/
theorem abs_triangle_third_le (A B C : V → V → ℝ) {δ : ℝ} (hC : CutBound C δ)
    (hA : Bounded A) (hB : Bounded B) :
    |triangle A B C| ≤ (Fintype.card V : ℝ) * δ := by
  have he : triangle A B C = triangle C (fun i j => B j i) A := by
    unfold triangle
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (f := fun i k => A i _ * B i k * C k _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  exact abs_triangle_le C _ A hC (fun i j => hB j i) hA

/-- A triangle changes by at most three cut errors. -/
theorem abs_triangle_sub_le (A B C A' B' C' : V → V → ℝ) {δ : ℝ}
    (_hA : Bounded A) (hB : Bounded B) (hC : Bounded C)
    (hA' : Bounded A') (hB' : Bounded B') (_hC' : Bounded C')
    (hAA : CutBound (fun i j => A i j - A' i j) δ)
    (hBB : CutBound (fun i j => B i j - B' i j) δ)
    (hCC : CutBound (fun i j => C i j - C' i j) δ) :
    |triangle A B C - triangle A' B' C'| ≤ 3 * (Fintype.card V : ℝ) * δ := by
  have he : triangle A B C - triangle A' B' C' =
      triangle (fun i j => A i j - A' i j) B C +
      triangle A' (fun i j => B i j - B' i j) C +
      triangle A' B' (fun i j => C i j - C' i j) := by
    simp only [triangle, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he]
  have h1 := abs_triangle_le _ B C hAA hB hC
  have h2 := abs_triangle_second_le A' _ C hBB hA' hC
  have h3 := abs_triangle_third_le A' B' _ hCC hA' hB'
  calc
    _ ≤ |triangle (fun i j => A i j - A' i j) B C| +
      |triangle A' (fun i j => B i j - B' i j) C| +
      |triangle A' B' (fun i j => C i j - C' i j)| := abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- Products of weights in `[0,1]` remain in that interval. -/
theorem unitInterval_mul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a*b ∧ a*b ≤ 1 := by
  constructor
  · exact mul_nonneg ha.1 hb.1
  · calc
      _ ≤ 1*b := mul_le_mul_of_nonneg_right ha.2 hb.1
      _ ≤ 1 := by simpa only [one_mul] using hb.2

/-- Moving the last variable to the front of a fourfold finite sum. -/
theorem sum_four_rotate (F : V → V → V → V → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ l, ∑ i, ∑ j, ∑ k, F i j k l := by
  simp_rw [Finset.sum_comm (f := fun k l => F _ _ k l)]
  simp_rw [Finset.sum_comm (f := fun j l => ∑ k, F _ j k l)]
  rw [Finset.sum_comm]

/-- Cutting the middle edge of a diamond. -/
theorem abs_diamond_le (A B C D E : V → V → ℝ) {δ : ℝ} (hA : CutBound A δ)
    (hB : Bounded B) (hC : Bounded C) (hD : Bounded D) (hE : Bounded E) :
    |diamond A B C D E| ≤ (Fintype.card V : ℝ)^2 * δ := by
  have he : diamond A B C D E =
      ∑ l, triangle A (fun i k => B i k * D i l) (fun k j => C k j * E l j) := by
    unfold diamond triangle
    rw [sum_four_rotate]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  calc
    _ ≤ ∑ l, |triangle A (fun i k => B i k * D i l) (fun k j => C k j * E l j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : V, (Fintype.card V : ℝ) * δ := by
      apply Finset.sum_le_sum
      intro l _
      exact abs_triangle_le A _ _ hA (fun i k => unitInterval_mul (hB i k) (hD i l))
        (fun k j => unitInterval_mul (hC k j) (hE l j))
    _ = _ := by simp [pow_two, mul_assoc]

/-- Cutting the first leg of a diamond. -/
theorem abs_diamond_second_le (A B C D E : V → V → ℝ) {δ : ℝ} (hB : CutBound B δ)
    (hA : Bounded A) (hC : Bounded C) (hD : Bounded D) (hE : Bounded E) :
    |diamond A B C D E| ≤ (Fintype.card V : ℝ)^2 * δ := by
  have he : diamond A B C D E =
      ∑ l, triangle (fun i j => A i j * D i l) B (fun k j => C k j * E l j) := by
    unfold diamond triangle
    rw [sum_four_rotate]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  calc
    _ ≤ ∑ l, |triangle (fun i j => A i j * D i l) B (fun k j => C k j * E l j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : V, (Fintype.card V : ℝ) * δ := by
      apply Finset.sum_le_sum
      intro l _
      exact abs_triangle_second_le _ B _ hB
        (fun i j => unitInterval_mul (hA i j) (hD i l))
        (fun k j => unitInterval_mul (hC k j) (hE l j))
    _ = _ := by simp [pow_two, mul_assoc]

/-- Cutting the second leg of a diamond. -/
theorem abs_diamond_third_le (A B C D E : V → V → ℝ) {δ : ℝ} (hC : CutBound C δ)
    (hA : Bounded A) (hB : Bounded B) (hD : Bounded D) (hE : Bounded E) :
    |diamond A B C D E| ≤ (Fintype.card V : ℝ)^2 * δ := by
  have he : diamond A B C D E =
      ∑ l, triangle (fun i j => A i j * E l j) (fun i k => B i k * D i l) C := by
    unfold diamond triangle
    rw [sum_four_rotate]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  calc
    _ ≤ ∑ l, |triangle (fun i j => A i j * E l j) (fun i k => B i k * D i l) C| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : V, (Fintype.card V : ℝ) * δ := by
      apply Finset.sum_le_sum
      intro l _
      exact abs_triangle_third_le _ _ C hC
        (fun i j => unitInterval_mul (hA i j) (hE l j))
        (fun i k => unitInterval_mul (hB i k) (hD i l))
    _ = _ := by simp [pow_two, mul_assoc]

/-- Interchanging the two length-two paths leaves the diamond sum unchanged. -/
theorem diamond_swap_paths (A B C D E : V → V → ℝ) :
    diamond A B C D E = diamond A D E B C := by
  unfold diamond
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Cutting either leg on the second path has the same bound. -/
theorem abs_diamond_fourth_le (A B C D E : V → V → ℝ) {δ : ℝ} (hD : CutBound D δ)
    (hA : Bounded A) (hB : Bounded B) (hC : Bounded C) (hE : Bounded E) :
    |diamond A B C D E| ≤ (Fintype.card V : ℝ)^2 * δ := by
  rw [diamond_swap_paths]
  exact abs_diamond_second_le A D E B C hD hA hE hB hC

/-- Cutting the last leg of a diamond. -/
theorem abs_diamond_fifth_le (A B C D E : V → V → ℝ) {δ : ℝ} (hE : CutBound E δ)
    (hA : Bounded A) (hB : Bounded B) (hC : Bounded C) (hD : Bounded D) :
    |diamond A B C D E| ≤ (Fintype.card V : ℝ)^2 * δ := by
  rw [diamond_swap_paths]
  exact abs_diamond_third_le A D E B C hE hA hD hB hC

/-- The five-edge counting lemma, with arbitrary bounded kernels on each edge. -/
theorem abs_diamond_sub_le (A B C D E A' B' C' D' E' : V → V → ℝ) {δ : ℝ}
    (_hA : Bounded A) (hB : Bounded B) (hC : Bounded C) (hD : Bounded D) (hE : Bounded E)
    (hA' : Bounded A') (hB' : Bounded B') (hC' : Bounded C') (hD' : Bounded D')
    (_hE' : Bounded E')
    (hAA : CutBound (fun i j => A i j - A' i j) δ)
    (hBB : CutBound (fun i j => B i j - B' i j) δ)
    (hCC : CutBound (fun i j => C i j - C' i j) δ)
    (hDD : CutBound (fun i j => D i j - D' i j) δ)
    (hEE : CutBound (fun i j => E i j - E' i j) δ) :
    |diamond A B C D E - diamond A' B' C' D' E'| ≤
      5 * (Fintype.card V : ℝ)^2 * δ := by
  have he : diamond A B C D E - diamond A' B' C' D' E' =
      diamond (fun i j => A i j - A' i j) B C D E +
      diamond A' (fun i j => B i j - B' i j) C D E +
      diamond A' B' (fun i j => C i j - C' i j) D E +
      diamond A' B' C' (fun i j => D i j - D' i j) E +
      diamond A' B' C' D' (fun i j => E i j - E' i j) := by
    simp only [diamond, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he]
  have h1 := abs_diamond_le _ B C D E hAA hB hC hD hE
  have h2 := abs_diamond_second_le A' _ C D E hBB hA' hC hD hE
  have h3 := abs_diamond_third_le A' B' _ D E hCC hA' hB' hD hE
  have h4 := abs_diamond_fourth_le A' B' C' _ E hDD hA' hB' hC' hE
  have h5 := abs_diamond_fifth_le A' B' C' D' _ hEE hA' hB' hC' hD'
  calc
    _ ≤ |diamond (fun i j => A i j - A' i j) B C D E| +
      |diamond A' (fun i j => B i j - B' i j) C D E| +
      |diamond A' B' (fun i j => C i j - C' i j) D E| +
      |diamond A' B' C' (fun i j => D i j - D' i j) E| +
      |diamond A' B' C' D' (fun i j => E i j - E' i j)| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

end Hypertrees.FiniteCutCounting
