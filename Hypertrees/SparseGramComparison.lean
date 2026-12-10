import Hypertrees.SupportLaplacian

/-!
# A Gram matrix split into Laplacian columns and three-edge columns

Columns with zero sum and at most two nonzero entries give a genuine
nonnegative weighted Laplacian. The other columns are bounded by a
diagonal matrix using their squared lengths and Cauchy--Schwarz.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SparseGramComparison

open SparseMatrixTree

variable {E T : Type*} [Fintype E] [DecidableEq E] [Fintype T]

theorem gram_energy (B : Matrix E T ℝ) (x : E → ℝ) :
    x ⬝ᵥ (B*B.transpose).mulVec x =
      ∑ t : T, (∑ e : E, B e t*x e)^2 := by
  rw [← Matrix.mulVec_mulVec]
  have h := Matrix.dotProduct_transpose_mulVec B.transpose x (B.transpose.mulVec x)
  simpa only [Matrix.transpose_transpose, dotProduct, Matrix.mulVec,
    Matrix.transpose_apply, pow_two] using h

/-- Zero-sum columns supported on at most two coordinates have nonpositive
off-diagonal products. -/
theorem product_nonpos_of_sum_zero_card_le_two (b : E → ℝ)
    (hsum : ∑ e : E, b e = 0)
    (hcard : (Finset.univ.filter fun e => b e ≠ 0).card ≤ 2)
    {e d : E} (hed : e ≠ d) : b e*b d ≤ 0 := by
  by_cases he : b e = 0
  · simp [he]
  by_cases hd : b d = 0
  · simp [hd]
  let S : Finset E := Finset.univ.filter fun i => b i ≠ 0
  have hsub : ({e,d} : Finset E) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [S, he, hd]
  have hS : S = {e,d} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    simpa [Finset.card_pair hed] using hcard
  have hsum' : ∑ i ∈ S, b i = 0 := by
    simpa only [S, Finset.sum_filter_ne_zero] using hsum
  rw [hS, Finset.sum_pair hed] at hsum'
  have hbd : b d = -b e := by linarith
  rw [hbd, mul_neg, ← pow_two]
  exact neg_nonpos.mpr (sq_nonneg _)

def part (B : Matrix E T ℝ) (P : T → Prop) :
    Matrix E {t // P t} ℝ := B.submatrix id Subtype.val

def partGram (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P] : Matrix E E ℝ :=
  part B P*(part B P).transpose

theorem gram_split (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P] :
    B*B.transpose = partGram B P + partGram B (fun t => ¬ P t) := by
  ext e d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    partGram, part, Matrix.submatrix_apply, id_eq]
  exact (Fintype.sum_subtype_add_sum_subtype P (fun t => B e t*B d t)).symm

/-- The edge weights contributed by the zero-sum columns. -/
def weights (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P] (e d : E) : ℝ :=
  if e = d then 0 else -partGram B P e d

theorem weights_symm (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P] (e d : E) :
    weights B P e d = weights B P d e := by
  have h (e d : E) : partGram B P e d = partGram B P d e := by
    simp only [partGram, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp only [weights, h e d, eq_comm]

theorem partGram_row_sum_zero (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P]
    (hsum : ∀ t, P t → ∑ e : E, B e t = 0) (e : E) :
    (∑ d : E, partGram B P e d) = 0 := by
  simp only [partGram, Matrix.mul_apply, Matrix.transpose_apply, part,
    Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [← Finset.mul_sum, hsum t.val t.property, mul_zero]

theorem weights_nonneg (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P]
    (hoff : ∀ t, P t → ∀ e d, e ≠ d → B e t*B d t ≤ 0) (e d : E) :
    0 ≤ weights B P e d := by
  by_cases hed : e = d
  · simp [weights, hed]
  simp only [weights, hed, ite_false, neg_nonneg, partGram, Matrix.mul_apply,
    Matrix.transpose_apply, part, Matrix.submatrix_apply, id_eq]
  exact Finset.sum_nonpos fun t _ => hoff t.val t.property e d hed

/-- The zero-sum Gram block equals a weighted Laplacian exactly. -/
theorem partGram_eq_laplacian (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P]
    (hsum : ∀ t, P t → ∑ e : E, B e t = 0) :
    partGram B P = laplacian (weights B P) := by
  have hrow (e : E) : (∑ d : E, weights B P e d) = partGram B P e e := by
    have hpoint (d : E) : weights B P e d + partGram B P e d =
        if d = e then partGram B P e e else 0 := by
      by_cases hed : e = d
      · subst d
        simp [weights]
      · simp [weights, hed, Ne.symm hed]
    have h := congrArg (fun a : E → ℝ => ∑ d, a d) (funext hpoint)
    simp only [Finset.sum_add_distrib, partGram_row_sum_zero B P hsum,
      add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext e d
  by_cases hed : e = d
  · subst d
    simp only [laplacian, ite_true, hrow]
    simp [weights]
  · simp [laplacian, weights, hed]

/-- Incidence count of the remaining columns. -/
def degree (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P] (e : E) : ℕ :=
  (Finset.univ.filter fun t : {t // ¬ P t} => B e t.val ≠ 0).card

theorem other_part_energy_le (B : Matrix E T ℝ) (P : T → Prop) [DecidablePred P]
    {K : ℝ} (hcolumn : ∀ t, ¬ P t → ∑ e : E, (B e t)^2 ≤ K) (x : E → ℝ) :
    x ⬝ᵥ (partGram B (fun t => ¬ P t)).mulVec x ≤
      K * ∑ e : E, (degree B P e : ℝ)*(x e)^2 := by
  rw [partGram, gram_energy]
  have hcol (t : {t // ¬ P t}) :
      (∑ e : E, B e t.val*x e)^2 ≤
        K * ∑ e : E, if B e t.val ≠ 0 then (x e)^2 else 0 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (s := Finset.univ)
      (r := fun e => B e t.val*x e)
      (f := fun e => (B e t.val)^2)
      (g := fun e => if B e t.val ≠ 0 then (x e)^2 else 0)
      (fun e _ => sq_nonneg _) (fun e _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      (fun e _ => by by_cases he : B e t.val = 0 <;> simp [he, mul_pow])
    exact hcs.trans (mul_le_mul_of_nonneg_right (hcolumn t.val t.property)
      (Finset.sum_nonneg fun e _ => by split_ifs; exact sq_nonneg _; exact le_rfl))
  calc
    _ ≤ ∑ t : {t // ¬ P t}, K * ∑ e : E,
        if B e t.val ≠ 0 then (x e)^2 else 0 :=
      Finset.sum_le_sum fun t _ => hcol t
    _ = K * ∑ e : E, (degree B P e : ℝ)*(x e)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [degree]

/-- The complete Gram comparison, including the actual diagonal incidence
counts of the remaining columns. -/
theorem gram_energy_le_laplacian_diagonal (B : Matrix E T ℝ)
    (P : T → Prop) [DecidablePred P]
    (hsum : ∀ t, P t → ∑ e : E, B e t = 0)
    {K : ℝ} (hcolumn : ∀ t, ¬ P t → ∑ e : E, (B e t)^2 ≤ K) (x : E → ℝ) :
    x ⬝ᵥ (B*B.transpose).mulVec x ≤
      x ⬝ᵥ (laplacian (weights B P)).mulVec x +
        K * ∑ e : E, (degree B P e : ℝ)*(x e)^2 := by
  have hrem := other_part_energy_le (E := E) (T := T) B P (K := K) hcolumn x
  have hadd := add_le_add_left hrem (x ⬝ᵥ (laplacian (weights B P)).mulVec x)
  rw [gram_split B P, Matrix.add_mulVec, dotProduct_add,
    partGram_eq_laplacian B P hsum]
  simpa only [add_comm] using hadd

end Hypertrees.SparseGramComparison
