import Hypertrees.FiniteHoeffding
import Hypertrees.UniformCochains
import Hypertrees.CharacterOperator

/-!
# Concentration of actual uniform cochain character statistics

Nontrivial character evaluations have mean zero under uniform edge labels.
The resulting weighted real sums satisfy the finite Hoeffding bound. The law
is the existing actual uniform-cochain law, transported through its proved
edge-label equivalence.
-/

open scoped BigOperators Classical ComplexConjugate
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees
namespace CharacterConcentration

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Every nontrivial character, with any fixed complex coefficient, has zero
real mean under the actual uniform group law. -/
theorem uniform_real_character_mean (χ : AddChar G ℂ) (hχ : χ ≠ 0) (c : ℂ) :
    (FiniteLaw.uniform : FiniteLaw G).expect (fun g => (c * χ g).re) = 0 := by
  have hs : (∑ g : G, c * χ g) = 0 := by
    rw [← Finset.mul_sum, (AddChar.sum_eq_zero_iff_ne_zero).2 hχ, mul_zero]
  have hr := congrArg Complex.re hs
  simp only [Complex.re_sum, Complex.zero_re] at hr
  simp only [FiniteLaw.expect, FiniteLaw.uniform, ← Finset.mul_sum, hr, mul_zero]

theorem abs_real_character_le (χ : AddChar G ℂ) (c : ℂ) (g : G) :
    |(c * χ g).re| ≤ ‖c‖ := by
  simpa only [norm_mul, AddChar.norm_apply, mul_one] using Complex.abs_re_le_norm (c * χ g)

/-- Weighted character sums of independently uniform labels have Gaussian tails. -/
theorem prob_uniform_character_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) (c : ι → ℂ) {s V : ℝ}
    (hs : 0 ≤ s) (hV : 0 < V) (hvar : ∑ i, ‖c i‖ ^ 2 ≤ V) :
    (FiniteLaw.uniform : FiniteLaw (ι → G)).prob
        (fun x => s ≤ |∑ i, (c i * χ (x i)).re|) ≤
      2 * Real.exp (-s ^ 2 / (2 * V)) := by
  have h := FiniteLaw.prob_abs_sum_ge_le
    (fun _ : ι => (FiniteLaw.uniform : FiniteLaw G))
    (fun i g => (c i * χ g).re) (fun i => ‖c i‖) (fun i => norm_nonneg _)
    (fun i g => abs_real_character_le χ (c i) g)
    (fun i => uniform_real_character_mean χ hχ (c i)) hs hV hvar
  simpa only [FiniteLaw.independentProduct_uniform] using h

variable {n : ℕ}

/-- An edge statistic on the actual cochain. -/
def edgeStatistic (χ : AddChar G ℂ) (c : Edge n → ℂ) (f : Cochain n G) : ℝ :=
  ∑ e : Edge n, (c e * χ (f e.val.1 e.val.2)).re

omit [Fintype G] in
@[simp] theorem edgeEquiv_symm_apply (x : Edge n → G) (e : Edge n) :
    (Cochain.edgeEquiv n G).symm x e.val.1 e.val.2 = x e := by
  change (Cochain.edgeEquiv n G ((Cochain.edgeEquiv n G).symm x)) e = x e
  rw [Equiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
/-- The same bound under the paper's actual independent uniform cochain law. -/
theorem prob_edgeStatistic (χ : AddChar G ℂ) (hχ : χ ≠ 0)
    (c : Edge n → ℂ) {s V : ℝ} (hs : 0 ≤ s) (hV : 0 < V)
    (hvar : ∑ e, ‖c e‖ ^ 2 ≤ V) :
    (UniformCochains.law n G).prob (fun f => s ≤ |edgeStatistic χ c f|) ≤
      2 * Real.exp (-s ^ 2 / (2 * V)) := by
  rw [UniformCochains.law, FiniteLaw.prob_map]
  simp only [edgeStatistic, edgeEquiv_symm_apply]
  have h := prob_uniform_character_sum (ι := Edge n) χ hχ c hs hV hvar
  exact h

/-- Increasing-edge summation for a symmetric zero-diagonal real matrix. -/
theorem sum_symmetric_zero_diag (a : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, a i j = a j i) (hdiag : ∀ i, a i i = 0) :
    (∑ i, ∑ j, a i j) = 2 * ∑ e : Edge n, a e.val.1 e.val.2 := by
  have hp (i j : Fin n) : a i j =
      (if i < j then a i j else 0) + (if j < i then a j i else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt_of_gt hij]
    · subst j; simp [hdiag]
    · simp [hij, not_lt_of_gt hij, hsym]
  have he : (∑ e : Edge n, a e.val.1 e.val.2) =
      ∑ i, ∑ j, if i < j then a i j else 0 := by
    change (∑ e : {p : Fin n × Fin n // p.1 < p.2}, a e.val.1 e.val.2) = _
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (by simp) (fun p => a p.1 p.2)]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [he]
  calc
    _ = ∑ i, ∑ j, ((if i < j then a i j else 0) +
        (if j < i then a j i else 0)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hp i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => if j < i then a j i else 0)]
      ring

/-- The coefficients of the Hermitian quadratic form as independent edge terms. -/
def quadraticCoefficient (v : EuclideanSpace ℂ (Fin n)) (e : Edge n) : ℂ :=
  (2 : ℂ) / (n : ℂ) * conj (ofLp v e.val.1) * ofLp v e.val.2

/-- The real quadratic form of the actual normalized character operator. -/
def quadraticForm (χ : AddChar G ℂ) (v : EuclideanSpace ℂ (Fin n))
    (f : Cochain n G) : ℝ :=
  (inner ℂ v (matrixOperator (normalizedCharacterMatrix f χ) v)).re

/-- The Hermitian quadratic form is exactly a sum of independent edge terms. -/
theorem quadraticForm_eq_edgeStatistic (χ : AddChar G ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (f : Cochain n G) :
    quadraticForm χ v f = edgeStatistic χ (quadraticCoefficient v) f := by
  let a : Fin n → Fin n → ℝ := fun i j =>
    (conj (ofLp v i) * normalizedCharacterMatrix f χ i j * ofLp v j).re
  have hsym (i j : Fin n) : a i j = a j i := by
    have hstar : conj (normalizedCharacterMatrix f χ i j) =
        normalizedCharacterMatrix f χ j i :=
      (normalizedCharacterMatrix_isHermitian f χ).apply j i
    have hc : conj (conj (ofLp v i) * normalizedCharacterMatrix f χ i j * ofLp v j) =
        conj (ofLp v j) * normalizedCharacterMatrix f χ j i * ofLp v i := by
      simp only [map_mul, starRingEnd_self_apply, hstar]
      ring
    simpa only [Complex.conj_re] using congrArg Complex.re hc
  have hdiag (i : Fin n) : a i i = 0 := by
    simp [a, normalizedCharacterMatrix, characterMatrix]
  have hquad : quadraticForm χ v f = ∑ i, ∑ j, a i j := by
    simp only [quadraticForm, matrixOperator, PiLp.inner_apply, RCLike.inner_apply',
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Complex.re_sum, a, mul_assoc]
  rw [hquad, sum_symmetric_zero_diag a hsym hdiag, Finset.mul_sum]
  unfold edgeStatistic
  apply Finset.sum_congr rfl
  intro e _
  have hc : quadraticCoefficient v e * χ (f e.val.1 e.val.2) =
      (2 : ℂ) * (conj (ofLp v e.val.1) *
        normalizedCharacterMatrix f χ e.val.1 e.val.2 * ofLp v e.val.2) := by
    simp only [quadraticCoefficient, normalizedCharacterMatrix, Matrix.smul_apply,
      smul_eq_mul, characterMatrix, ite_eq_right (ne_of_lt e.property), div_eq_mul_inv]
    ring
  rw [hc]
  simp [a, Complex.mul_re]

/-- A nonnegative sum over increasing edges is bounded by the ordered-pair sum. -/
theorem sum_edges_le_sum_pairs (a : Fin n → Fin n → ℝ) (ha : ∀ i j, 0 ≤ a i j) :
    (∑ e : Edge n, a e.val.1 e.val.2) ≤ ∑ i, ∑ j, a i j := by
  have hp : (∑ p : Fin n × Fin n, a p.1 p.2) = ∑ i, ∑ j, a i j :=
    Fintype.sum_prod_type (fun p : Fin n × Fin n => a p.1 p.2)
  rw [← hp]
  change (∑ e : {p : Fin n × Fin n // p.1 < p.2}, a e.val.1 e.val.2) ≤ _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
    (by simp) (fun p => a p.1 p.2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => ha p.1 p.2)

/-- The variance proxy of a quadratic form is of order `n⁻²`, uniformly in
the vector's direction. -/
theorem quadraticCoefficient_sq_sum_le (v : EuclideanSpace ℂ (Fin n)) :
    (∑ e : Edge n, ‖quadraticCoefficient v e‖ ^ 2) ≤
      (4 / (n : ℝ)^2) * ‖v‖^4 := by
  have he (e : Edge n) : ‖quadraticCoefficient v e‖^2 =
      (4 / (n : ℝ)^2) * (‖ofLp v e.val.1‖^2 * ‖ofLp v e.val.2‖^2) := by
    simp only [quadraticCoefficient, norm_mul, norm_div, Complex.norm_conj, Complex.norm_ofNat,
      Complex.norm_natCast, mul_pow, div_pow]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ i, ∑ j, ‖ofLp v i‖^2 * ‖ofLp v j‖^2 :=
      sum_edges_le_sum_pairs _ (fun _ _ => by positivity)
    _ = ‖v‖^4 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← PiLp.norm_sq_eq_of_L2]
      ring

/-- Fixed-vector concentration for the actual uniform cochain law. The
radius two accommodates deterministic rounding of unit vectors. -/
theorem prob_quadraticForm (hn : 0 < n) (χ : AddChar G ℂ) (hχ : χ ≠ 0)
    (v : EuclideanSpace ℂ (Fin n)) (hv : ‖v‖ ≤ 2) {s : ℝ} (hs : 0 ≤ s) :
    (UniformCochains.law n G).prob (fun f => s ≤ |quadraticForm χ v f|) ≤
      2 * Real.exp (-s^2 * (n : ℝ)^2 / 128) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hV : (0 : ℝ) < 64 / (n : ℝ)^2 := by positivity
  have hvar : (∑ e : Edge n, ‖quadraticCoefficient v e‖^2) ≤
      64 / (n : ℝ)^2 := by
    have hv4 := pow_le_pow_left₀ (norm_nonneg v) hv 4
    calc
      _ ≤ (4 / (n : ℝ)^2) * ‖v‖^4 := quadraticCoefficient_sq_sum_le v
      _ ≤ (4 / (n : ℝ)^2) * (2 : ℝ)^4 :=
        mul_le_mul_of_nonneg_left hv4 (by positivity)
      _ = _ := by ring
  have h := prob_edgeStatistic χ hχ (quadraticCoefficient v) hs hV hvar
  simp_rw [← quadraticForm_eq_edgeStatistic] at h
  convert h using 1
  congr 2
  field_simp
  ring

end CharacterConcentration
end Hypertrees
