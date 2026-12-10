import Hypertrees.Determinantal

/-!
# Point probabilities for unordered determinantal bases

The containment formula already determines the mass of a set with the row-rank
cardinality: every positive-mass subset contained in that set must equal it.
This gives the squared-minor formula without choosing a global ordering of
the column index type.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.Determinantal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

theorem point_mass_eq_containment (M : Matrix ι κ ℝ)
    (hM : 0 < (M * M.transpose).det) (Y : Finset κ)
    (hY : Y.card = Fintype.card ι) :
    subsetLaw M hM Y = (subsetLaw M hM).prob (fun S => S ⊆ Y) := by
  unfold subsetLaw
  rw [FiniteLaw.map_apply, FiniteLaw.prob_map]
  unfold FiniteLaw.prob
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Function.Injective a
  · have hcard := selectedColumns_card_of_injective a ha
    have heq : selectedColumns a = Y ↔ selectedColumns a ⊆ Y := by
      constructor
      · intro h
        rw [h]
      · intro h
        exact Finset.eq_of_subset_of_card_le h (by omega)
    simp only [heq]
    split_ifs <;> rfl
  · simp [law_apply, weight_eq_zero_of_not_injective M a ha]

/-- Exact mass of an unordered set of the appropriate cardinality. -/
theorem point_mass_ratio (M : Matrix ι κ ℝ)
    (hM : 0 < (M * M.transpose).det) (Y : Finset κ)
    (hY : Y.card = Fintype.card ι) :
    subsetLaw M hM Y =
      (restrictColumns M Y * (restrictColumns M Y).transpose).det /
        (M * M.transpose).det := by
  rw [point_mass_eq_containment M hM Y hY,
    subset_containment_probability]

omit [DecidableEq ι] [Fintype κ] in
theorem restrict_selectedColumns_gram (M : Matrix ι κ ℝ)
    (a : ι → κ) (ha : Function.Injective a) :
    restrictColumns M (selectedColumns a) *
        (restrictColumns M (selectedColumns a)).transpose =
      M.submatrix id a * (M.submatrix id a).transpose := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, restrictColumns,
    Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort (selectedColumns a) (fun t : κ => M i t * M j t)]
  unfold selectedColumns
  rw [Finset.sum_image (fun _ _ _ _ h => ha h)]

/-- Forgetting the column order cancels exactly its multiplicity. -/
theorem point_mass_selectedColumns (M : Matrix ι κ ℝ)
    (hM : 0 < (M * M.transpose).det) (a : ι → κ)
    (ha : Function.Injective a) :
    subsetLaw M hM (selectedColumns a) =
      weight M a / (M * M.transpose).det := by
  rw [point_mass_ratio M hM _ (selectedColumns_card_of_injective a ha),
    restrict_selectedColumns_gram M a ha, Matrix.det_mul, Matrix.det_transpose]
  simp only [weight, pow_two]

end Hypertrees.Determinantal
