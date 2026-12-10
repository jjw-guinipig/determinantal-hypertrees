import Hypertrees.Sampling
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Order.Units

/-!
# The finite determinantal containment identity

We work with ordered choices of columns. Repetitions receive zero weight, and
every unordered basis has exactly the same number of orderings. This avoids
choosing an order on the column index type.

The Cauchy–Binet identity below is derived from the Leibniz formula, finite
sum/product interchange, and the determinant rule for column permutations.
No determinantal probability identity is assumed.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.Determinantal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private def permSign (σ : Equiv.Perm ι) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem permSign_mul_self (σ : Equiv.Perm ι) :
    permSign σ * permSign σ = 1 := by
  unfold permSign
  exact_mod_cast Int.units_coe_mul_self (Equiv.Perm.sign σ)

private theorem det_eq_sum (M : Matrix ι ι ℝ) :
    M.det = ∑ σ : Equiv.Perm ι, permSign σ * ∏ i, M (σ i) i := by
  simpa only [permSign] using Matrix.det_apply' M

private theorem signed_permutation_sum (M : Matrix ι ι ℝ) (τ : Equiv.Perm ι) :
    (∑ σ : Equiv.Perm ι,
      (permSign σ * permSign τ) * ∏ i, M (σ i) (τ i)) = M.det := by
  calc
    _ = permSign τ * (M.submatrix id τ).det := by
      rw [det_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Matrix.submatrix_apply, id_eq]
      ring
    _ = permSign τ * (permSign τ * M.det) := by
      rw [Matrix.det_permute']
      rfl
    _ = M.det := by rw [← mul_assoc, permSign_mul_self, one_mul]

private theorem gram_product (M : Matrix ι κ ℝ) (σ τ : Equiv.Perm ι) :
    (∑ a : ι → κ, ∏ i, M (σ i) (a i) * M (τ i) (a i)) =
      ∏ i, (M * M.transpose) (σ i) (τ i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum]

/-- The squared determinant of the columns chosen by an ordered assignment. -/
def weight (M : Matrix ι κ ℝ) (a : ι → κ) : ℝ :=
  (M.submatrix id a).det ^ 2

omit [Fintype κ] in
theorem weight_nonneg (M : Matrix ι κ ℝ) (a : ι → κ) : 0 ≤ weight M a :=
  sq_nonneg _

omit [Fintype κ] in
private theorem weight_expansion (M : Matrix ι κ ℝ) (a : ι → κ) :
    weight M a = ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      (permSign σ * permSign τ) * ∏ i, M (σ i) (a i) * M (τ i) (a i) := by
  unfold weight
  rw [pow_two, det_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring

/-- Ordered Cauchy–Binet: each basis occurs once for every row permutation. -/
theorem sum_weight_eq_det_gram (M : Matrix ι κ ℝ) :
    (∑ a : ι → κ, weight M a) =
      (Fintype.card (Equiv.Perm ι) : ℝ) * (M * M.transpose).det := by
  simp_rw [weight_expansion]
  rw [Finset.sum_comm]
  calc
    (∑ σ : Equiv.Perm ι, ∑ a : ι → κ, ∑ τ : Equiv.Perm ι,
        (permSign σ * permSign τ) * ∏ i, M (σ i) (a i) * M (τ i) (a i))
        = ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
          (permSign σ * permSign τ) * ∏ i, (M * M.transpose) (σ i) (τ i) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Finset.mul_sum, gram_product]
    _ = ∑ τ : Equiv.Perm ι, (M * M.transpose).det := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      exact signed_permutation_sum (M * M.transpose) τ
    _ = _ := by simp

/-- The same identity with the familiar factorial multiplicity. -/
theorem sum_weight_eq_factorial_det_gram (M : Matrix ι κ ℝ) :
    (∑ a : ι → κ, weight M a) =
      ((Fintype.card ι).factorial : ℝ) * (M * M.transpose).det := by
  simpa only [Fintype.card_perm] using sum_weight_eq_det_gram M

omit [Fintype κ] in
/-- Repeated columns have zero determinantal weight. -/
theorem weight_eq_zero_of_not_injective (M : Matrix ι κ ℝ) (a : ι → κ)
    (ha : ¬Function.Injective a) : weight M a = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
    simpa only [Function.Injective, not_forall, not_imp, exists_prop] using ha
  unfold weight
  rw [Matrix.det_zero_of_column_eq hne (fun _ => by simp [hij])]
  norm_num

private theorem perm_card_pos : 0 < (Fintype.card (Equiv.Perm ι) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Equiv.Perm ι)

/-- A nonzero maximal minor gives the required nondegeneracy of the Gram matrix. -/
theorem det_gram_pos_of_minor_ne_zero (M : Matrix ι κ ℝ) (a : ι → κ)
    (ha : (M.submatrix id a).det ≠ 0) : 0 < (M * M.transpose).det := by
  have hp : 0 < weight M a := sq_pos_of_ne_zero ha
  have hsum : 0 < ∑ b : ι → κ, weight M b :=
    lt_of_lt_of_le hp (Finset.single_le_sum
      (fun b (_ : b ∈ Finset.univ) => weight_nonneg M b) (Finset.mem_univ a))
  rw [sum_weight_eq_det_gram] at hsum
  exact (mul_pos_iff_of_pos_left perm_card_pos).mp hsum

theorem sum_weight_pos (M : Matrix ι κ ℝ) (hM : 0 < (M * M.transpose).det) :
    0 < ∑ a : ι → κ, weight M a := by
  rw [sum_weight_eq_det_gram]
  exact mul_pos perm_card_pos hM

/-- The normalized law of ordered maximal minors. -/
def law (M : Matrix ι κ ℝ) (hM : 0 < (M * M.transpose).det) : FiniteLaw (ι → κ) where
  mass a := weight M a / ∑ b : ι → κ, weight M b
  nonneg a := div_nonneg (weight_nonneg M a) (sum_weight_pos M hM).le
  total := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt (sum_weight_pos M hM))

@[simp] theorem law_apply (M : Matrix ι κ ℝ) (hM : 0 < (M * M.transpose).det)
    (a : ι → κ) : law M hM a = weight M a / ∑ b : ι → κ, weight M b := rfl

variable [DecidableEq κ]

/-- Keeping selected columns and replacing the rest by zero. -/
def maskColumns (M : Matrix ι κ ℝ) (Y : Finset κ) : Matrix ι κ ℝ :=
  fun i j => if j ∈ Y then M i j else 0

omit [Fintype κ] in
theorem weight_maskColumns (M : Matrix ι κ ℝ) (Y : Finset κ) (a : ι → κ) :
    weight (maskColumns M Y) a = if ∀ i, a i ∈ Y then weight M a else 0 := by
  by_cases h : ∀ i, a i ∈ Y
  · rw [ite_eq_left h]
    have hm : (maskColumns M Y).submatrix id a = M.submatrix id a := by
      ext i j
      simp [maskColumns, h j]
    simp only [weight, hm]
  · simp only [h, ite_false]
    obtain ⟨j, hj⟩ := not_forall.mp h
    unfold weight
    rw [Matrix.det_eq_zero_of_column_eq_zero j (fun i => by
      simp [maskColumns, hj])]
    norm_num

/-- Containment in a column set is a ratio of Gram determinants. -/
theorem containment_probability (M : Matrix ι κ ℝ)
    (hM : 0 < (M * M.transpose).det) (Y : Finset κ) :
    FiniteLaw.prob (law M hM) (fun a => ∀ i, a i ∈ Y) =
      (maskColumns M Y * (maskColumns M Y).transpose).det / (M * M.transpose).det := by
  classical
  unfold FiniteLaw.prob
  calc
    _ = (∑ a : ι → κ, weight (maskColumns M Y) a) /
          (∑ a : ι → κ, weight M a) := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [weight_maskColumns, law_apply]
      split_ifs <;> simp [div_eq_mul_inv]
    _ = _ := by
      rw [sum_weight_eq_det_gram, sum_weight_eq_det_gram]
      exact mul_div_mul_left _ _ (ne_of_gt perm_card_pos)

/-- The matrix obtained by restricting the column index type to `Y`. -/
def restrictColumns (M : Matrix ι κ ℝ) (Y : Finset κ) : Matrix ι Y ℝ :=
  fun i j => M i j

omit [Fintype ι] [DecidableEq ι] in
/-- Column restriction and zeroing the complementary columns have the same Gram matrix. -/
theorem restrictColumns_gram (M : Matrix ι κ ℝ) (Y : Finset κ) :
    restrictColumns M Y * (restrictColumns M Y).transpose =
      maskColumns M Y * (maskColumns M Y).transpose := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, restrictColumns, maskColumns]
  rw [Finset.sum_coe_sort Y (fun k : κ => M i k * M j k),
    ← Fintype.sum_extend_by_zero]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

/-- The containment identity in the usual notation using the restricted matrix. -/
theorem containment_probability_restrict (M : Matrix ι κ ℝ)
    (hM : 0 < (M * M.transpose).det) (Y : Finset κ) :
    FiniteLaw.prob (law M hM) (fun a => ∀ i, a i ∈ Y) =
      (restrictColumns M Y * (restrictColumns M Y).transpose).det /
        (M * M.transpose).det := by
  rw [containment_probability, restrictColumns_gram]

/-- If the full Gram matrix is scalar, its determinant absorbs the normalization. -/
theorem containment_probability_of_scalar_gram (M : Matrix ι κ ℝ)
    (hM : 0 < (M * M.transpose).det) (c : ℝ)
    (hGram : M * M.transpose = c • (1 : Matrix ι ι ℝ)) (Y : Finset κ) :
    FiniteLaw.prob (law M hM) (fun a => ∀ i, a i ∈ Y) =
      (c⁻¹ • (restrictColumns M Y * (restrictColumns M Y).transpose)).det := by
  rw [containment_probability_restrict, hGram, Matrix.det_smul, Matrix.det_one,
    mul_one, Matrix.det_smul]
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- Forget the ordering of a column assignment. -/
def selectedColumns (a : ι → κ) : Finset κ := Finset.univ.image a

omit [Fintype κ] [DecidableEq ι] in
theorem selectedColumns_subset_iff (a : ι → κ) (Y : Finset κ) :
    selectedColumns a ⊆ Y ↔ ∀ i, a i ∈ Y := by
  simp [selectedColumns, Finset.image_subset_iff]

omit [Fintype κ] [DecidableEq ι] in
theorem selectedColumns_card_of_injective (a : ι → κ) (ha : Function.Injective a) :
    (selectedColumns a).card = Fintype.card ι := by
  simp [selectedColumns, Finset.card_image_of_injective _ ha]

/-- The induced determinantal law on unordered column sets. -/
def subsetLaw (M : Matrix ι κ ℝ) (hM : 0 < (M * M.transpose).det) :
    FiniteLaw (Finset κ) :=
  FiniteLaw.map selectedColumns (law M hM)

/-- The unordered law is concentrated on sets of size equal to the row count. -/
theorem subsetLaw_card (M : Matrix ι κ ℝ) (hM : 0 < (M * M.transpose).det) :
    FiniteLaw.prob (subsetLaw M hM) (fun S => S.card = Fintype.card ι) = 1 := by
  rw [subsetLaw, FiniteLaw.prob_map]
  unfold FiniteLaw.prob
  calc
    _ = ∑ a : ι → κ, law M hM a := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : Function.Injective a
      · simp [selectedColumns_card_of_injective a ha]
      · have hw := weight_eq_zero_of_not_injective M a ha
        simp [law_apply, hw]
    _ = 1 := (law M hM).total

/-- Determinantal containment for the random unordered basis. -/
theorem subset_containment_probability (M : Matrix ι κ ℝ)
    (hM : 0 < (M * M.transpose).det) (Y : Finset κ) :
    FiniteLaw.prob (subsetLaw M hM) (fun S => S ⊆ Y) =
      (restrictColumns M Y * (restrictColumns M Y).transpose).det /
        (M * M.transpose).det := by
  rw [subsetLaw, FiniteLaw.prob_map]
  calc
    _ = FiniteLaw.prob (law M hM) (fun a => ∀ i, a i ∈ Y) :=
      FiniteLaw.prob_congr _ (fun a => selectedColumns_subset_iff a Y)
    _ = _ := containment_probability_restrict M hM Y

/-- The scalar-Gram containment formula for unordered column sets. -/
theorem subset_containment_probability_of_scalar_gram (M : Matrix ι κ ℝ)
    (hM : 0 < (M * M.transpose).det) (c : ℝ)
    (hGram : M * M.transpose = c • (1 : Matrix ι ι ℝ)) (Y : Finset κ) :
    FiniteLaw.prob (subsetLaw M hM) (fun S => S ⊆ Y) =
      (c⁻¹ • (restrictColumns M Y * (restrictColumns M Y).transpose)).det := by
  rw [subsetLaw, FiniteLaw.prob_map]
  calc
    _ = FiniteLaw.prob (law M hM) (fun a => ∀ i, a i ∈ Y) :=
      FiniteLaw.prob_congr _ (fun a => selectedColumns_subset_iff a Y)
    _ = _ := containment_probability_of_scalar_gram M hM c hGram Y

end Hypertrees.Determinantal
