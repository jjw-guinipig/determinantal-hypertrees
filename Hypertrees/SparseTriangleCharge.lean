import Hypertrees.SparseForestCharge

/-!
# Charging the triangles completed by one inserted support edge

The final-degree weight of all three edges of a completed triangle is
bounded by the current-neighbor charge. Summing over common neighbors and
then over the new endpoint gives the same exponential placement cost as
in the forest argument. Degrees are actual graph degrees throughout.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SparseForestCharge

variable {V : Type*} [Fintype V]

/-- Sum of the three final-degree denominators of one triangle. -/
def triangleWeight (F : SimpleGraph V) (i j w : V) : ℝ :=
  1/((F.degree i : ℝ)+F.degree j) +
    1/((F.degree i : ℝ)+F.degree w) +
      1/((F.degree j : ℝ)+F.degree w)

theorem triangleWeight_nonneg (F : SimpleGraph V) (i j w : V) :
    0 ≤ triangleWeight F i j w := by
  unfold triangleWeight
  positivity

/-- The three reciprocal final-degree terms are paid for by two copies of
`1/d_i` and one copy of `1/max(d_j,d_w)` at the insertion time. -/
theorem triangleWeight_le (S F : SimpleGraph V) (hSF : S ≤ F)
    (i j w : V) (hw : w ∈ common S i j) :
    triangleWeight F i j w ≤
      2/(S.degree i : ℝ) + 1/max (S.degree j : ℝ) (S.degree w : ℝ) := by
  obtain ⟨hiw,hjw⟩ := (mem_common S i j w).mp hw
  have hi : 0 < (S.degree i : ℝ) := by
    exact_mod_cast (S.degree_pos_iff_exists_adj i).mpr ⟨w,hiw⟩
  have hj : 0 < (S.degree j : ℝ) := by
    exact_mod_cast (S.degree_pos_iff_exists_adj j).mpr ⟨w,hjw⟩
  have hiF : (S.degree i : ℝ) ≤ F.degree i := by
    exact_mod_cast SimpleGraph.degree_le_of_le (v := i) hSF
  have hjF : (S.degree j : ℝ) ≤ F.degree j := by
    exact_mod_cast SimpleGraph.degree_le_of_le (v := j) hSF
  have hwF : (S.degree w : ℝ) ≤ F.degree w := by
    exact_mod_cast SimpleGraph.degree_le_of_le (v := w) hSF
  have hiFj : (S.degree i : ℝ) ≤ (F.degree i : ℝ)+F.degree j :=
    hiF.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hiFw : (S.degree i : ℝ) ≤ (F.degree i : ℝ)+F.degree w :=
    hiF.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hmaxpos : 0 < max (S.degree j : ℝ) (S.degree w : ℝ) :=
    hj.trans_le (le_max_left _ _)
  have hmaxle : max (S.degree j : ℝ) (S.degree w : ℝ) ≤
      (F.degree j : ℝ)+F.degree w := by
    apply max_le
    · exact hjF.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · exact hwF.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₁ := one_div_le_one_div_of_le hi hiFj
  have h₂ := one_div_le_one_div_of_le hi hiFw
  have h₃ := one_div_le_one_div_of_le hmaxpos hmaxle
  unfold triangleWeight
  have htwo : 2/(S.degree i : ℝ) = 1/(S.degree i : ℝ)+1/(S.degree i : ℝ) := by ring
  rw [htwo]
  linarith

/-- Weight of the triangles completed when `ij` is inserted into the current
graph. The diagonal is excluded from possible new edges. -/
def insertionCharge (S F : SimpleGraph V) (i j : V) : ℝ :=
  if i = j then 0 else ∑ w ∈ common S i j, triangleWeight F i j w

theorem insertionCharge_nonneg (S F : SimpleGraph V) (i j : V) :
    0 ≤ insertionCharge S F i j := by
  unfold insertionCharge
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun w _ => triangleWeight_nonneg F i j w

/-- Charging all newly completed triangles costs at most `H_i(j)`. -/
theorem insertionCharge_le (S F : SimpleGraph V) (hSF : S ≤ F) (i j : V) :
    insertionCharge S F i j ≤ charge S i j := by
  by_cases hij : i = j
  · simp [insertionCharge, charge, hij]
  simp only [insertionCharge, charge, hij, ite_false]
  calc
    _ ≤ ∑ w ∈ common S i j,
        (2/(S.degree i : ℝ) + 1/max (S.degree j : ℝ) (S.degree w : ℝ)) :=
      Finset.sum_le_sum fun w hw => triangleWeight_le S F hSF i j w hw
    _ = raw S i j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold raw
      ring

/-- Actual final-degree triangle costs satisfy the exponential endpoint sum
used to place a child edge in a weighted forest. -/
theorem sum_exp_insertionCharge_le_factor (S F : SimpleGraph V) (hSF : S ≤ F)
    (i : V) {lam δ : ℝ} (hlam : 0 < lam)
    (hdegree : ∀ v, (F.degree v : ℝ) ≤ δ*Fintype.card V) :
    (∑ j : V, Real.exp (6*insertionCharge S F i j/lam)) ≤
      (Fintype.card V : ℝ)*(1+δ*(Real.exp (18/lam)-1)) := by
  calc
    _ ≤ ∑ j : V, Real.exp (6*charge S i j/lam) := by
      apply Finset.sum_le_sum
      intro j _
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (insertionCharge_le S F hSF i j) (by norm_num)) hlam.le
    _ ≤ _ := by
      apply sum_exp_charge_le_factor S i hlam
      letI : Nonempty V := ⟨i⟩
      obtain ⟨v,hv⟩ := S.exists_maximal_degree_vertex
      rw [hv]
      have hle : (S.degree v : ℝ) ≤ F.degree v := by
        exact_mod_cast SimpleGraph.degree_le_of_le (v := v) hSF
      exact hle.trans (hdegree v)

end Hypertrees.SparseForestCharge
