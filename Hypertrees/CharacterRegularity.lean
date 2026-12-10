import Hypertrees.CharacterOperator
import Hypertrees.Regularity

/-!
# Small character norm forces regularity

The constant-vector Rayleigh quotient detects a sparse cochain. Minimizing
over vertex coboundaries then gives the manuscript's quantitative inclusion
of the small-character-norm region in the regular classes.
-/

open scoped BigOperators Classical ComplexConjugate Matrix
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

variable {n : ℕ} {G : Type*} [AddCommGroup G]

namespace Cochain

private theorem supportCard_eq_sum (f : Cochain n G) :
    (supportCard f : ℝ) = ∑ i, ∑ j, if i < j ∧ f i j ≠ 0 then (1 : ℝ) else 0 := by
  have hn : supportCard f = ∑ i, ∑ j, if i < j ∧ f i j ≠ 0 then (1 : ℕ) else 0 := by
    simp only [supportCard, support, Finset.card_eq_sum_ones, Finset.sum_filter,
      Fintype.sum_prod_type]
  exact_mod_cast hn

/-- Each unoriented support edge occurs in both directions. -/
theorem directed_support_count (f : Cochain n G) :
    (∑ i, ∑ j, if f i j ≠ 0 then (1 : ℝ) else 0) = 2 * supportCard f := by
  have h (i j : Fin n) :
      (if f i j ≠ 0 then (1 : ℝ) else 0) =
        (if i < j ∧ f i j ≠ 0 then 1 else 0) +
        (if j < i ∧ f j i ≠ 0 then 1 else 0) := by
    rw [apply_reverse f i j]
    by_cases hij : i = j
    · subst j
      simp
    · split_ifs <;> simp_all <;> omega
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i ∧ f j i ≠ 0 then (1 : ℝ) else 0)]
  rw [← supportCard_eq_sum]
  ring

end Cochain

variable [Fintype G]

/-- Every nonzero edge can decrease the real character sum by at most two. -/
theorem characterMatrix_re_sum_lower (f : Cochain n G) (χ : AddChar G ℂ) :
    (n : ℝ)^2 - n - 4 * Cochain.supportCard f ≤
      ∑ i, ∑ j, (characterMatrix f χ i j).re := by
  have he (i j : Fin n) :
      1 - (if i = j then (1 : ℝ) else 0) -
          2 * (if f i j ≠ 0 then (1 : ℝ) else 0) ≤
        (characterMatrix f χ i j).re := by
    by_cases hij : i = j
    · subst j
      simp [characterMatrix]
    · by_cases hf : f i j = 0
      · simp [characterMatrix, hij, hf]
      · have h := (abs_le.mp (Complex.abs_re_le_norm (χ (f i j)))).1
        have hr : -1 ≤ (χ (f i j)).re := by simpa only [AddChar.norm_apply] using h
        simp [characterMatrix, hij, hf]
        linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => he i j))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hd : (∑ i : Fin n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0) = n := by simp
  rw [hd] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [Cochain.directed_support_count] at hs
  nlinarith

private def constantVector (n : ℕ) : EuclideanSpace ℂ (Fin n) := toLp 2 (fun _ => 1)

private theorem constantVector_norm_sq : ‖constantVector n‖^2 = (n : ℝ) := by
  simp [constantVector, PiLp.norm_sq_eq_of_L2]

omit [Fintype G] in
private theorem constantVector_inner (f : Cochain n G) (χ : AddChar G ℂ) :
    inner ℂ (constantVector n)
        (matrixOperator (normalizedCharacterMatrix f χ) (constantVector n)) =
      (n : ℂ)⁻¹ * ∑ i, ∑ j, characterMatrix f χ i j := by
  simp only [constantVector, matrixOperator, Matrix.toEuclideanCLM_toLp,
    PiLp.inner_apply, RCLike.inner_apply', Matrix.mulVec, dotProduct,
    normalizedCharacterMatrix, Matrix.smul_apply, smul_eq_mul]
  simp only [map_one, one_mul, mul_one, ← Finset.mul_sum]

/-- Cauchy--Schwarz gives the Rayleigh bound without assuming self-adjointness. -/
theorem re_inner_le_opNorm_mul_norm_sq
    (L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ v (L v)).re ≤ ‖L‖ * ‖v‖^2 := by
  calc
    _ ≤ ‖inner ℂ v (L v)‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖L v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg v)
    _ = _ := by ring

/-- The constant vector detects all but twice the mass of nonzero ordered edges. -/
theorem characterOperatorNorm_support_lower (f : Cochain n G) (χ : AddChar G ℂ)
    (hn : 0 < n) :
    1 - 1 / (n : ℝ) - 4 * Cochain.supportCard f / (n : ℝ)^2 ≤
      ‖matrixOperator (normalizedCharacterMatrix f χ)‖ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have h := re_inner_le_opNorm_mul_norm_sq
    (matrixOperator (normalizedCharacterMatrix f χ)) (constantVector n)
  rw [constantVector_inner, constantVector_norm_sq] at h
  have hre : ((n : ℂ)⁻¹ * ∑ i, ∑ j, characterMatrix f χ i j).re =
      (n : ℝ)⁻¹ * ∑ i, ∑ j, (characterMatrix f χ i j).re := by
    rw [show (n : ℂ)⁻¹ = ((n : ℝ)⁻¹ : ℝ) by simp]
    simp only [Complex.re_ofReal_mul, Complex.re_sum]
  rw [hre] at h
  have hb := mul_le_mul_of_nonneg_left (characterMatrix_re_sum_lower f χ)
    (inv_nonneg.mpr hnR.le)
  have hm := mul_le_mul_of_nonneg_left (hb.trans h) hnR.le
  have hs : (n : ℝ) * ((n : ℝ)⁻¹ *
      ((n : ℝ)^2 - n - 4 * Cochain.supportCard f)) =
      (n : ℝ)^2 - n - 4 * Cochain.supportCard f := by
    rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  rw [hs] at hm
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hnR)).mp
  have he : (1 - 1 / (n : ℝ) - 4 * Cochain.supportCard f / (n : ℝ)^2) * (n : ℝ)^2 =
      (n : ℝ)^2 - n - 4 * Cochain.supportCard f := by field_simp
  rw [he]
  nlinarith

/-- Gauge invariance lets the Rayleigh estimate use the minimum support. -/
theorem characterOperatorNorm_minSupport_lower (f : Cochain n G) (χ : AddChar G ℂ)
    (hn : 0 < n) :
    1 - 1 / (n : ℝ) - 4 * Cochain.minSupport f / (n : ℝ)^2 ≤
      ‖matrixOperator (normalizedCharacterMatrix f χ)‖ := by
  obtain ⟨b, hb⟩ := Cochain.exists_gauge_minSupport f
  have h := characterOperatorNorm_support_lower (Cochain.gauge f b) χ hn
  rw [hb, characterOperatorNorm_gauge] at h
  exact h

variable {H : Type*} [AddCommGroup H] [Fintype H]

omit [Fintype G] [Fintype H] in
theorem normalizedCharacterMatrix_map (f : Cochain n G) (π : G →+ H)
    (θ : AddChar H ℂ) :
    normalizedCharacterMatrix (Cochain.map π f) θ =
      normalizedCharacterMatrix f (θ.compAddMonoidHom π) := by
  ext i j
  simp only [normalizedCharacterMatrix, Matrix.smul_apply, characterMatrix, Cochain.map_apply,
    AddChar.compAddMonoidHom_apply]

/-- A sparse nontrivial quotient supplies a nontrivial character of `G` whose
Rayleigh quotient is large. The character is obtained from finite dual separation. -/
theorem characterNorm_minSupport_quotient_lower [Nontrivial H]
    (f : Cochain n G) (π : G →+ H) (hπ : Function.Surjective π) (hn : 0 < n) :
    1 - 1 / (n : ℝ) - 4 * Cochain.minSupport (Cochain.map π f) / (n : ℝ)^2 ≤
      characterNorm f := by
  obtain ⟨a, ha⟩ := exists_ne (0 : H)
  obtain ⟨θ, hθ⟩ := (AddChar.exists_apply_ne_zero (a := a)).2 ha
  have hχ : θ.compAddMonoidHom π ≠ 0 := by
    intro hz
    obtain ⟨g, hg⟩ := hπ a
    have h := congrArg (fun ψ : AddChar G ℂ => ψ g) hz
    simp only [AddChar.compAddMonoidHom_apply, hg, AddChar.zero_apply] at h
    exact hθ h
  have h := characterOperatorNorm_minSupport_lower (Cochain.map π f) θ hn
  rw [normalizedCharacterMatrix_map] at h
  exact h.trans (opNorm_le_characterNorm f _ hχ)

theorem characterNorm_zmod_minSupport_lower (p : ℕ) [Fact p.Prime]
    (f : Cochain n G) (π : G →+ ZMod p) (hπ : Function.Surjective π) (hn : 0 < n) :
    1 - 1 / (n : ℝ) - 4 * Cochain.minSupport (Cochain.map π f) / (n : ℝ)^2 ≤
      characterNorm f :=
  characterNorm_minSupport_quotient_lower f π hπ hn

/-- The quantitative regularity threshold in the manuscript. -/
theorem regular_of_characterNorm_lt (p : ℕ) [Fact p.Prime]
    (ρ : ℝ) (f : Cochain n G) (hn : 0 < n)
    (hω : characterNorm f < 1 - 1 / (n : ℝ) - 4 * ρ) :
    Cochain.Regular p ρ f := by
  intro π hπ
  by_contra hnot
  have hw : (Cochain.minSupport (Cochain.map π f) : ℝ) ≤ ρ * (n : ℝ)^2 :=
    le_of_not_gt hnot
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv : (Cochain.minSupport (Cochain.map π f) : ℝ) / (n : ℝ)^2 ≤ ρ :=
    (div_le_iff₀ (sq_pos_of_pos hnR)).2 hw
  have hb := characterNorm_zmod_minSupport_lower p f π hπ hn
  have hfour : 4 * (Cochain.minSupport (Cochain.map π f) : ℝ) / (n : ℝ)^2 ≤ 4 * ρ := by
    calc
      _ = 4 * ((Cochain.minSupport (Cochain.map π f) : ℝ) / (n : ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hbound := (sub_le_sub_left hfour (1 - 1 / (n : ℝ))).trans hb
  exact (not_lt_of_ge hbound) hω

namespace CochainClass

theorem regular_of_characterNorm_lt (p : ℕ) [Fact p.Prime]
    (ρ : ℝ) (c : CochainClass n G) (hn : 0 < n)
    (hω : characterNorm c < 1 - 1 / (n : ℝ) - 4 * ρ) : Regular p ρ c := by
  induction c using Quotient.inductionOn with
  | h f => exact Hypertrees.regular_of_characterNorm_lt p ρ f hn hω

/-- For any `ε < 1 - 1/n - 4ρ`, the set `U = {ω ≤ ε}` lies in the regular classes. -/
theorem smallNorm_subset_regular (p : ℕ) [Fact p.Prime]
    (ρ ε : ℝ) (hn : 0 < n) (hε : ε < 1 - 1 / (n : ℝ) - 4 * ρ) :
    {c : CochainClass n G | characterNorm c ≤ ε} ⊆ {c | Regular p ρ c} := by
  intro c hc
  exact regular_of_characterNorm_lt p ρ c hn (hc.trans_lt hε)

end CochainClass

end Hypertrees

#print axioms Hypertrees.characterOperatorNorm_support_lower
#print axioms Hypertrees.characterNorm_minSupport_quotient_lower
#print axioms Hypertrees.regular_of_characterNorm_lt
#print axioms Hypertrees.CochainClass.smallNorm_subset_regular
