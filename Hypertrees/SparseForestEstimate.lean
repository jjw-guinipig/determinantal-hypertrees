import Hypertrees.SparseForestParameters

/-!
# The actual weighted forest estimate

This is the manuscript's forest lemma for cochains on `n` vertices. The
diagonal perturbations are arbitrary nonnegative label weights. The cutoff
and large-`n` threshold are independent of those weights.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Total mass of the nonzero-label diagonal weights. -/
def diagonalMass (a : Edge n → G → ℝ) : ℝ :=
  ∑ e : Edge n, ∑ c ∈ Finset.univ.erase (0 : G), a e c

theorem diagonalMass_nonneg (a : Edge n → G → ℝ)
    (ha : ∀ e c, c ≠ 0 → 0 ≤ a e c) : 0 ≤ diagonalMass a := by
  exact Finset.sum_nonneg (fun e _ => Finset.sum_nonneg
    (fun c hc => ha e c (Finset.mem_erase.mp hc).1))

/-- The factor `exp(1)/6` is strictly below one half. -/
theorem marking_product_le_exp (hn : 0 < n) (a : Edge n → G → ℝ)
    (ha : ∀ e c, c ≠ 0 → 0 ≤ a e c) :
    (∏ e : Edge n, (1+(Real.exp 1/(6*(n : ℝ)))*
      ∑ c ∈ Finset.univ.erase (0 : G), a e c)) ≤
        Real.exp ((1/(2*(n : ℝ)))*diagonalMass a) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs (e : Edge n) : 0 ≤ ∑ c ∈ Finset.univ.erase (0 : G), a e c :=
    Finset.sum_nonneg (fun c hc => ha e c (Finset.mem_erase.mp hc).1)
  have hcoeff : Real.exp 1/(6*(n : ℝ)) ≤ 1/(2*(n : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [Real.exp_one_lt_three,hnR]
  calc
    _ ≤ Real.exp (∑ e : Edge n, (Real.exp 1/(6*(n : ℝ)))*
        ∑ c ∈ Finset.univ.erase (0 : G), a e c) :=
      Real.prod_one_add_le_exp_sum _ (fun e => mul_nonneg (by positivity) (hs e))
    _ = Real.exp ((Real.exp 1/(6*(n : ℝ)))*diagonalMass a) := by
      rw [← Finset.mul_sum]
      rfl
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hcoeff (diagonalMass_nonneg a ha))

/-- For every exponential error there is a positive degree cutoff such that
the complete actual perturbed-Gram sum obeys the weighted forest estimate.
There are no auxiliary counting or determinant-estimate hypotheses. -/
theorem forest_estimate (hodd : Odd (Fintype.card G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ a : Edge n → G → ℝ, (∀ e c, c ≠ 0 → 0 ≤ a e c) →
        normalizedSum a δ (6*(n : ℝ)) ≤
          Real.exp (ε*n+(1/(2*(n : ℝ)))*diagonalMass a) := by
  obtain ⟨lam,δ,hlam,hδ,hrate,hratio⟩ := exists_forest_parameters (G := G) hε
  obtain ⟨N,hN,hpref⟩ := forest_prefactor_eventually_le hε hrate hratio
  refine ⟨δ,hδ,N,hN,?_⟩
  intro n hn a ha
  have hnpos : 0 < n := lt_of_lt_of_le (by omega : 0 < N) hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have heq := forestRatio_eq (G := G) n hnpos lam δ
  have hγ : Real.exp 1*commonCost n G lam δ/(6*(n : ℝ)) < 1 := by
    rw [heq]
    exact hratio
  have h := normalizedSum_le_product hodd a ha hlam hδ.le (by positivity) hγ
  rw [heq] at h
  calc
    _ ≤ _ := h
    _ ≤ Real.exp (ε*n) * Real.exp ((1/(2*(n : ℝ)))*diagonalMass a) := by
      apply mul_le_mul (hpref n hn) (marking_product_le_exp hnpos a ha)
      · apply Finset.prod_nonneg
        intro e _
        have hsum : 0 ≤ ∑ c ∈ Finset.univ.erase (0 : G), a e c :=
          Finset.sum_nonneg (fun c hc => ha e c (Finset.mem_erase.mp hc).1)
        positivity
      · exact (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

end Hypertrees.SparsePlacementKernel
