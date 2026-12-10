import Hypertrees.FiniteFourier
import Hypertrees.CharacterMatrix
import Hypertrees.TriangleCounting
import Hypertrees.Simplex
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Fourier coefficients of actual oriented triangle boundaries

The law below samples an increasing triangle uniformly and then chooses one
of its two orientations independently and uniformly. The cubic trace identity
is connected to this law, including its exact finite-size normalization.
-/

open scoped BigOperators Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

namespace FiniteLaw

theorem fourierCoeff_map {α G : Type*} [Fintype α] [AddCommGroup G] [Fintype G]
    (μ : FiniteLaw α) (f : α → G) (χ : AddChar G ℂ) :
    fourierCoeff (map f μ) χ = ∑ a, (μ a : ℂ) * χ (f a) := by
  unfold fourierCoeff
  simp only [map_apply, Complex.ofReal_sum, Finset.sum_mul, apply_ite,
    Complex.ofReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

end FiniteLaw

variable {n : ℕ} {G : Type*} [AddCommGroup G]

namespace Cochain

/-- The signed coboundary on an actual triangle. -/
def orientedValue (f : Cochain n G) (x : Triangle n × Bool) : G :=
  if x.2 then curl f x.1.val.1 x.1.val.2.1 x.1.val.2.2
  else -curl f x.1.val.1 x.1.val.2.1 x.1.val.2.2

theorem triangle_nonempty (hn : 3 ≤ n) : Nonempty (Triangle n) := by
  apply Fintype.card_pos_iff.mp
  rw [card_triangle]
  exact Nat.choose_pos hn

/-- The manuscript's law `μ_f`: all triangles with independent fair orientation. -/
def allTriangleLaw [Fintype G] (f : Cochain n G) (hn : 3 ≤ n) : FiniteLaw G := by
  letI : Nonempty (Triangle n) := triangle_nonempty hn
  exact FiniteLaw.map (orientedValue f)
    (FiniteLaw.prod (FiniteLaw.uniform : FiniteLaw (Triangle n))
      (FiniteLaw.uniform : FiniteLaw Bool))

theorem allTriangleLaw_gauge [Fintype G] (f : Cochain n G) (hn : 3 ≤ n)
    (b : Fin n → G) : allTriangleLaw (gauge f b) hn = allTriangleLaw f hn := by
  unfold allTriangleLaw
  congr 1
  funext x
  simp only [orientedValue, curl_gauge]

private def symmetricCharacter (χ : AddChar G ℂ) (g : G) : ℂ := χ g + χ (-g)

private theorem symmetricCharacter_neg (χ : AddChar G ℂ) (g : G) :
    symmetricCharacter χ (-g) = symmetricCharacter χ g := by
  simp [symmetricCharacter, add_comm]

theorem fourierCoeff_allTriangleLaw [Fintype G] (f : Cochain n G)
    (hn : 3 ≤ n) (χ : AddChar G ℂ) :
    FiniteLaw.fourierCoeff (allTriangleLaw f hn) χ =
      (2 * (n.choose 3 : ℂ))⁻¹ *
        ∑ t : Triangle n, (χ (curl f t.val.1 t.val.2.1 t.val.2.2) +
          χ (-curl f t.val.1 t.val.2.1 t.val.2.2)) := by
  unfold allTriangleLaw
  rw [FiniteLaw.fourierCoeff_map, Fintype.sum_prod_type]
  simp only [FiniteLaw.prod_apply, FiniteLaw.uniform, orientedValue,
    Fintype.card_bool, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, card_triangle]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  norm_num
  ring

private theorem curl_swap_first (f : Cochain n G) (i j k : Fin n) :
    curl f j i k = -curl f i j k := by
  unfold curl
  rw [apply_reverse f i j]
  abel

private def forwardTerm (f : Cochain n G) (χ : AddChar G ℂ)
    (i j k : Fin n) : ℂ :=
  if i < j ∧ j ≠ k ∧ k ≠ i then χ (curl f i j k) else 0

private def reverseTerm (f : Cochain n G) (χ : AddChar G ℂ)
    (i j k : Fin n) : ℂ :=
  if i < j ∧ j ≠ k ∧ k ≠ i then χ (-curl f i j k) else 0

private def orderedTerm (f : Cochain n G) (χ : AddChar G ℂ)
    (i j k : Fin n) : ℂ :=
  if i < j ∧ j < k then symmetricCharacter χ (curl f i j k) else 0

private theorem characterTerm_split (f : Cochain n G) (χ : AddChar G ℂ)
    (i j k : Fin n) :
    (if i ≠ j ∧ j ≠ k ∧ k ≠ i then χ (curl f i j k) else 0) =
      forwardTerm f χ i j k + reverseTerm f χ j i k := by
  unfold forwardTerm reverseTerm
  rw [curl_swap_first f i j k, neg_neg]
  split_ifs <;> simp_all <;> omega

private theorem orientedTerm_split (f : Cochain n G) (χ : AddChar G ℂ)
    (i j k : Fin n) :
    forwardTerm f χ i j k + reverseTerm f χ i j k =
      orderedTerm f χ i j k + orderedTerm f χ i k j + orderedTerm f χ k i j := by
  unfold forwardTerm reverseTerm orderedTerm
  rw [curl_swap_last f i j k, curl_cycle f i j k, symmetricCharacter_neg]
  unfold symmetricCharacter
  split_ifs <;> simp_all <;> omega

private theorem orderedTerm_sum (f : Cochain n G) (χ : AddChar G ℂ) :
    (∑ i, ∑ j, ∑ k, orderedTerm f χ i j k) =
      ∑ t : Triangle n, symmetricCharacter χ (curl f t.val.1 t.val.2.1 t.val.2.2) := by
  change _ = ∑ t : {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}, _
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2))
    (by simp) (fun t => symmetricCharacter χ (curl f t.1 t.2.1 t.2.2))]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, orderedTerm]

end Cochain

/-- Each of the two orientations of an increasing triangle occurs three times
in the trace expansion. -/
theorem characterMatrix_trace_cube_oriented (f : Cochain n G) (χ : AddChar G ℂ) :
    Matrix.trace (characterMatrix f χ ^ 3) =
      3 * ∑ t : Triangle n, (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2) +
        χ (-Cochain.curl f t.val.1 t.val.2.1 t.val.2.2)) := by
  rw [characterMatrix_trace_cube]
  simp_rw [Cochain.characterTerm_split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => ∑ k, Cochain.reverseTerm f χ j i k)]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, Cochain.orientedTerm_split,
    Finset.sum_add_distrib]
  have h₁ : (∑ i, ∑ j, ∑ k, Cochain.orderedTerm f χ i k j) =
      ∑ i, ∑ j, ∑ k, Cochain.orderedTerm f χ i j k := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have h₂ : (∑ i, ∑ j, ∑ k, Cochain.orderedTerm f χ k i j) =
      ∑ i, ∑ j, ∑ k, Cochain.orderedTerm f χ i j k := by
    calc
      _ = ∑ i, ∑ k, ∑ j, Cochain.orderedTerm f χ k i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  rw [h₁, h₂, Cochain.orderedTerm_sum]
  simp only [Cochain.symmetricCharacter, Finset.sum_add_distrib]
  ring

/-- The matrix of the character operator on normalized block indicators. -/
def normalizedCharacterMatrix (f : Cochain n G) (χ : AddChar G ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (n : ℂ)⁻¹ • characterMatrix f χ

private theorem six_choose_three (hn : 3 ≤ n) :
    (6 : ℂ) * n.choose 3 = (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) := by
  have h₁ := Nat.add_one_mul_choose_eq (n - 1) 2
  have h₂ := Nat.add_one_mul_choose_eq (n - 2) 1
  have hn₁ : n - 1 + 1 = n := by omega
  have hn₂ : n - 2 + 1 = n - 1 := by omega
  rw [hn₁] at h₁
  rw [hn₂, Nat.choose_one_right] at h₂
  have h₁' : (n : ℂ) * ((n - 1).choose 2 : ℂ) = (n.choose 3 : ℂ) * 3 := by
    exact_mod_cast h₁
  have h₂' : ((n : ℂ) - 1) * ((n : ℂ) - 2) = ((n - 1).choose 2 : ℂ) * 2 := by
    have hc : ((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ) =
        ((n - 1).choose 2 : ℂ) * 2 := by exact_mod_cast h₂
    simpa only [Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_one, Nat.cast_ofNat] using hc
  linear_combination -2 * h₁' - (n : ℂ) * h₂'

/-- The exact identity in Lemma `fourier` of the manuscript. -/
theorem normalizedCharacterMatrix_trace_cube [Fintype G] (f : Cochain n G)
    (hn : 3 ≤ n) (χ : AddChar G ℂ) :
    Matrix.trace (normalizedCharacterMatrix f χ ^ 3) =
      (((n : ℂ) - 1) * ((n : ℂ) - 2) / (n : ℂ)^2) *
        FiniteLaw.fourierCoeff (Cochain.allTriangleLaw f hn) χ := by
  unfold normalizedCharacterMatrix
  rw [smul_pow, Matrix.trace_smul, characterMatrix_trace_cube_oriented,
    Cochain.fourierCoeff_allTriangleLaw]
  simp only [smul_eq_mul]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc0 : (n.choose 3 : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hc := six_choose_three (n := n) hn
  field_simp
  linear_combination
    (∑ t : Triangle n, (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2) +
      χ (-Cochain.curl f t.val.1 t.val.2.1 t.val.2.2))) * hc

end Hypertrees
