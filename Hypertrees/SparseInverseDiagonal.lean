import Hypertrees.SupportLaplacian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverse diagonal bounds for marked support Laplacians

All vectors on a principal block are extended by zero at the marked
vertices. The proof uses the actual Laplacian energy and its incident
edges. Evaluating the coercive estimate at the inverse column gives the
inverse-diagonal bound used before the rooted-forest expansion.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SparseInverseDiagonal

open SparseMatrixTree

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Extend unmarked coordinates by zero on marked coordinates. -/
def extend (U : E → Prop) [DecidablePred U] (x : {e // U e} → ℝ) (e : E) : ℝ :=
  if he : U e then x ⟨e, he⟩ else 0

omit [Fintype E] [DecidableEq E] in
@[simp] theorem extend_subtype (U : E → Prop) [DecidablePred U]
    (x : {e // U e} → ℝ) (e : {e // U e}) : extend U x e.val = x e := by
  simp [extend, e.property]

theorem sum_mul_extend (U : E → Prop) [DecidablePred U]
    (x : {e // U e} → ℝ) (a : E → ℝ) :
    (∑ e : E, a e * extend U x e) = ∑ e : {e // U e}, a e.val * x e := by
  have h := Fintype.sum_subtype_add_sum_subtype U (fun e => a e * extend U x e)
  have hpos : (∑ e : {e // U e}, a e.val * extend U x e.val) =
      ∑ e : {e // U e}, a e.val * x e := by
    apply Finset.sum_congr rfl
    intro e _
    rw [extend_subtype]
  have hneg : (∑ e : {e // ¬ U e}, a e.val * extend U x e.val) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    simp [extend, e.property]
  rw [hpos, hneg, add_zero] at h
  exact h.symm

theorem principal_energy (A : Matrix E E ℝ) (U : E → Prop) [DecidablePred U]
    (x : {e // U e} → ℝ) :
    x ⬝ᵥ (A.submatrix (fun e => e.val) (fun e => e.val)).mulVec x =
      extend U x ⬝ᵥ A.mulVec (extend U x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  have hin (i : E) : (∑ j : E, A i j * extend U x j) =
      ∑ j : {e // U e}, A i j.val * x j := sum_mul_extend U x (A i)
  simp_rw [hin]
  symm
  calc
    _ = ∑ i : E, (∑ j : {e // U e}, A i j.val * x j) * extend U x i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i : {e // U e}, (∑ j : {e // U e}, A i.val j.val * x j) * x i :=
      sum_mul_extend U x _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem sum_extend_sq (U : E → Prop) [DecidablePred U] (x : {e // U e} → ℝ) :
    (∑ e : E, (extend U x e)^2) = ∑ e : {e // U e}, (x e)^2 := by
  simpa only [pow_two, extend_subtype] using sum_mul_extend U x (extend U x)

/-- A row of symmetric nonnegative edge energy is contained in the full
undirected energy. -/
theorem incident_energy_le (w : E → E → ℝ) (hsym : ∀ i j, w i j = w j i)
    (hw : ∀ i j, 0 ≤ w i j) (y : E → ℝ) (e : E) :
    (∑ j : E, w e j * (y e-y j)^2) ≤ y ⬝ᵥ (laplacian w).mulVec y := by
  rw [laplacian_energy w hsym]
  let a : E → E → ℝ := fun i j => w i j*(y i-y j)^2
  have ha (i j : E) : 0 ≤ a i j := mul_nonneg (hw i j) (sq_nonneg _)
  have hs (i j : E) : a i j = a j i := by
    dsimp [a]
    rw [hsym i j, sub_sq_comm]
  have he : a e e = 0 := by simp [a]
  have hrows : (∑ i : E, if i = e then ∑ j : E, a e j else a i e) ≤
      ∑ i : E, ∑ j : E, a i j := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = e
    · subst i
      simp
    · simp only [hi, ite_false]
      exact Finset.single_le_sum (fun j _ => ha i j) (Finset.mem_univ e)
  have hsum : (∑ i : E, if i = e then ∑ j : E, a e j else a i e) =
      2 * (∑ j : E, a e j) := by
    have hpoint (i : E) :
        (if i = e then ∑ j : E, a e j else a i e) =
          (if i = e then ∑ j : E, a e j else 0) + a i e := by
      by_cases hi : i = e <;> simp [hi, he]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hswap : (∑ i : E, a i e) = ∑ i : E, a e i := by
      apply Finset.sum_congr rfl
      intro i _
      exact hs i e
    rw [hswap]
    ring
  rw [hsum] at hrows
  change (∑ j : E, a e j) ≤ (∑ i : E, ∑ j : E, a i j)/2
  linarith

/-- Neighbor coordinates and the selected coordinate are disjoint. -/
theorem neighbor_square_sum_le (N : Finset E) (e : E) (he : e ∉ N) (y : E → ℝ) :
    y e^2 + ∑ j ∈ N, y j^2 ≤ ∑ j : E, y j^2 := by
  calc
    _ = ∑ j ∈ insert e N, y j^2 := (Finset.sum_insert he).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (y j))

/-- A principal Laplacian with diagonal `2*lam` controls one coordinate by
the number of incident support edges, including marked edges. -/
theorem coordinate_coercivity (w : E → E → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (U : E → Prop) [DecidablePred U] {lam : ℝ} (hlam : 0 ≤ lam)
    (e : {i // U i}) (N : Finset E) (he : e.val ∉ N)
    (hweight : ∀ j ∈ N, lam ≤ w e.val j) (x : {i // U i} → ℝ) :
    (lam/2)*((N.card : ℝ)+2)*(x e)^2 ≤
      x ⬝ᵥ ((laplacian w).submatrix (fun i : {e // U e} => i.val) (fun i : {e // U e} => i.val) +
        (2*lam) • (1 : Matrix {i // U i} {i // U i} ℝ)).mulVec x := by
  let y : E → ℝ := extend U x
  have hye : y e.val = x e := extend_subtype U x e
  have henergy := incident_energy_le w hsym hw y e.val
  have hsubset : (∑ j ∈ N, lam*(y e.val-y j)^2) ≤
      ∑ j : E, w e.val j*(y e.val-y j)^2 := by
    calc
      _ ≤ ∑ j ∈ N, w e.val j*(y e.val-y j)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hweight j hj) (sq_nonneg _)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg
        (fun j => mul_nonneg (hw e.val j) (sq_nonneg _))
  have hnorm := neighbor_square_sum_le N e.val he y
  have hsmall : ((N.card : ℝ)/2)*(y e.val)^2 ≤
      (∑ j ∈ N, (y e.val-y j)^2) + ∑ j ∈ N, y j^2 := by
    have h := Finset.sum_le_sum (s := N)
      (f := fun _ => (y e.val)^2/2)
      (g := fun j => (y e.val-y j)^2+y j^2)
      (fun j _ => by nlinarith [sq_nonneg (y e.val-2*y j)])
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_assoc, div_mul_eq_mul_div] using h
  have hsmall' := mul_le_mul_of_nonneg_left hsmall hlam
  have hnorm' := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 2*lam by positivity)
  have hsqN : 0 ≤ lam*(∑ j ∈ N, y j^2) :=
    mul_nonneg hlam (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hsqe : 0 ≤ lam*(y e.val)^2 := mul_nonneg hlam (sq_nonneg _)
  have hprincipal : x ⬝ᵥ
      ((laplacian w).submatrix (fun i : {e // U e} => i.val) (fun i : {e // U e} => i.val) +
        (2*lam) • (1 : Matrix {i // U i} {i // U i} ℝ)).mulVec x =
      y ⬝ᵥ (laplacian w).mulVec y + 2*lam*(∑ i : E, y i^2) := by
    rw [Matrix.add_mulVec, dotProduct_add, principal_energy]
    congr 1
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_extend_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hprincipal]
  rw [← Finset.mul_sum] at hsubset
  rw [← hye]
  nlinarith

/-- The variational inverse-diagonal estimate, obtained by substituting the
actual inverse column into a coordinate coercivity inequality. -/
theorem inverse_diagonal_le (A : Matrix E E ℝ) (hdet : A.det ≠ 0)
    (e : E) {c : ℝ} (hc : 0 < c)
    (henergy : ∀ x : E → ℝ, c*(x e)^2 ≤ x ⬝ᵥ A.mulVec x) :
    A⁻¹ e e ≤ 1/c := by
  let x : E → ℝ := A⁻¹.mulVec (Pi.single e 1)
  have hx : A.mulVec x = Pi.single e 1 := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hxe : x e = A⁻¹ e e := by simp [x, Matrix.mulVec_single]
  have hquad : x ⬝ᵥ A.mulVec x = x e := by rw [hx]; simp
  have h := henergy x
  rw [hquad, hxe] at h
  by_cases he : A⁻¹ e e ≤ 0
  · exact he.trans (by positivity)
  · have he' : 0 < A⁻¹ e e := lt_of_not_ge he
    apply (le_div_iff₀ hc).mpr
    nlinarith

/-- The exact inverse-diagonal constant used in the forest argument. -/
theorem principal_inverse_diagonal_le (w : E → E → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (U : E → Prop) [DecidablePred U] {lam : ℝ} (hlam : 0 < lam)
    (e : {i // U i}) (N : Finset E) (he : e.val ∉ N)
    (hweight : ∀ j ∈ N, lam ≤ w e.val j) :
    (((laplacian w).submatrix (fun i : {i // U i} => i.val) (fun i : {i // U i} => i.val) +
      (2*lam) • (1 : Matrix {i // U i} {i // U i} ℝ))⁻¹) e e ≤
      2/(lam*((N.card : ℝ)+2)) := by
  have hdet := principal_laplacian_det_pos w U hw (show 0 < 2*lam by positivity)
  have h := inverse_diagonal_le _ hdet.ne' e
    (show 0 < (lam/2)*((N.card : ℝ)+2) by positivity)
    (coordinate_coercivity w hsym hw U hlam.le e N he hweight)
  have hconst : 1/((lam/2)*((N.card : ℝ)+2)) = 2/(lam*((N.card : ℝ)+2)) := by
    field_simp [ne_of_gt hlam, show (N.card : ℝ)+2 ≠ 0 by positivity]
  simpa only [hconst] using h

end Hypertrees.SparseInverseDiagonal
