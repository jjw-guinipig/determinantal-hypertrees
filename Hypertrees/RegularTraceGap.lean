import Hypertrees.Regularity
import Hypertrees.TriangleFourier
import Hypertrees.DenseCochainCompletion
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A cubic trace gap for actual regular cochains

A nontrivial character has a proper kernel. Finite p-group separation
produces a quotient to `ZMod p`, and the simplex support inequality turns
regularity into a positive density of nontrivial character values.
-/

open scoped BigOperators Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace Hypertrees
namespace RegularTraceGap

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem re_lt_one (χ : AddChar G ℂ) (g : G) (h : χ g ≠ 1) : (χ g).re < 1 := by
  have hle : (χ g).re ≤ 1 := by simpa using Complex.re_le_norm (χ g)
  by_contra hn
  have hre : (χ g).re = 1 := le_antisymm hle (le_of_not_gt hn)
  have hs := Complex.sq_norm_sub_sq_re (χ g)
  rw [AddChar.norm_apply, hre] at hs
  have him : (χ g).im = 0 := by nlinarith [sq_nonneg ((χ g).im)]
  exact h (Complex.ext (by simpa using hre) (by simpa using him))

/-- A positive gap, uniform over all nonidentity character values of `G`. -/
def characterGap (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  (Finset.univ : Finset (AddChar G ℂ × G)).inf' Finset.univ_nonempty
    (fun x => if x.1 x.2 = 1 then 1 else 1-(x.1 x.2).re)

theorem characterGap_pos : 0 < characterGap G := by
  apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
  intro x _
  split_ifs with hx
  · norm_num
  · exact sub_pos.mpr (re_lt_one x.1 x.2 hx)

theorem re_le_sub_characterGap (χ : AddChar G ℂ) (g : G) (h : χ g ≠ 1) :
    (χ g).re ≤ 1-characterGap G := by
  have hmin := Finset.inf'_le
    (fun x : AddChar G ℂ × G => if x.1 x.2 = 1 then (1 : ℝ) else 1-(x.1 x.2).re)
    (Finset.mem_univ (χ,g))
  change characterGap G ≤ (if χ g = 1 then 1 else 1-(χ g).re) at hmin
  rw [ite_eq_right h] at hmin
  linarith

def characterKernel (χ : AddChar G ℂ) : AddSubgroup G where
  carrier := {g | χ g = 1}
  zero_mem' := χ.map_zero_eq_one
  add_mem' := by
    intro a b ha hb
    change χ (a+b) = 1
    rw [χ.map_add_eq_mul, ha, hb, one_mul]
  neg_mem' := by
    intro a ha
    change χ (-a) = 1
    rw [χ.map_neg_eq_inv, ha, inv_one]

theorem characterKernel_ne_top (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    characterKernel χ ≠ ⊤ := by
  intro h
  apply hχ
  ext g
  change χ g = 1
  have hg : g ∈ characterKernel χ := by rw [h]; trivial
  exact hg

theorem exists_quotient_detected_by_character {p : ℕ} [Fact p.Prime]
    (hG : IsAddPGroup p G) (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ∃ π : G →+ ZMod p, Function.Surjective π ∧
      ∀ g, π g ≠ 0 → χ g ≠ 1 := by
  obtain ⟨π,hπ,hker⟩ := exists_surjective_zmod_killing_subgroup hG
    (characterKernel χ) (characterKernel_ne_top χ hχ)
  refine ⟨π,hπ,?_⟩
  intro g hg hval
  exact hg (hker hval)

theorem triangleSupportCard_eq_sum {n : ℕ} (f : Cochain n G) :
    Cochain.triangleSupportCard f =
      ∑ t : Triangle n, if Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 ≠ 0 then 1 else 0 := by
  change _ = ∑ t : {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}, _
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2))
    (by simp) (fun t => if Cochain.curl f t.1 t.2.1 t.2.2 ≠ 0 then (1 : ℕ) else 0)]
  simp only [Cochain.triangleSupportCard, Cochain.triangleSupport,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp_all

theorem triangleSupportCard_eq_sum_real {n : ℕ} (f : Cochain n G) :
    (Cochain.triangleSupportCard f : ℝ) =
      ∑ t : Triangle n, if Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 ≠ 0 then 1 else 0 := by
  rw [triangleSupportCard_eq_sum]
  push_cast
  rfl

theorem trace_cube_re {n : ℕ} (f : Cochain n G) (χ : AddChar G ℂ) :
    (normalizedCharacterMatrix f χ ^ 3).trace.re =
      6 * (n : ℝ)⁻¹ ^ 3 *
        ∑ t : Triangle n, (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2)).re := by
  have hs : (∑ t : Triangle n,
      (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2) +
       χ (-Cochain.curl f t.val.1 t.val.2.1 t.val.2.2))) =
      ((2 * ∑ t : Triangle n,
        (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2)).re : ℝ) : ℂ) := by
    simp_rw [AddChar.map_neg_eq_conj, Complex.add_conj]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum]
  unfold normalizedCharacterMatrix
  rw [smul_pow, Matrix.trace_smul, characterMatrix_trace_cube_oriented, hs]
  simp only [smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

theorem triangle_character_sum_le {n : ℕ} {p : ℕ} [Fact p.Prime]
    (hG : IsAddPGroup p G) (f : Cochain n G) (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ∃ π : G →+ ZMod p, Function.Surjective π ∧
      (∑ t : Triangle n, (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2)).re) ≤
        (n.choose 3 : ℝ)-characterGap G * Cochain.triangleSupportCard (Cochain.map π f) := by
  classical
  letI : DecidableEq (ZMod p) := Classical.decEq _
  obtain ⟨π,hπ,hdetect⟩ := exists_quotient_detected_by_character hG χ hχ
  refine ⟨π,hπ,?_⟩
  rw [triangleSupportCard_eq_sum_real, Finset.mul_sum]
  have hsum : (∑ t : Triangle n, (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2)).re) ≤
      ∑ t : Triangle n,
        (1 - characterGap G *
          (if Cochain.curl (Cochain.map π f) t.val.1 t.val.2.1 t.val.2.2 ≠ 0 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro t _
    split_ifs with ht
    · have hd := re_le_sub_characterGap χ
        (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2)
        (hdetect _ (by simpa only [Cochain.curl_map] using ht))
      simpa only [mul_one] using hd
    · simp only [mul_zero, sub_zero]
      simpa using Complex.re_le_norm (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2))
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_triangle] using hsum

/-- Regularity gives a dimension-independent gap below a cubic trace of one. -/
theorem regular_trace_cube_le {n p : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hG : IsAddPGroup p G) {ρ : ℝ}
    {f : Cochain n G} (hf : Cochain.Regular p ρ f)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    (normalizedCharacterMatrix f χ ^ 3).trace.re ≤ 1-2*characterGap G*ρ := by
  obtain ⟨π,hπ,hs⟩ := triangle_character_sum_le hG f χ hχ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : (n : ℝ) * Cochain.minSupport (Cochain.map π f) ≤
      3 * Cochain.triangleSupportCard (Cochain.map π f) := by
    exact_mod_cast Cochain.simplex_support_inequality (Cochain.map π f)
  have hr := mul_lt_mul_of_pos_left (hf π hπ) hnR
  have hcount : ρ*(n : ℝ)^3 <
      3 * Cochain.triangleSupportCard (Cochain.map π f) := by nlinarith
  have hgap := mul_le_mul_of_nonneg_left (le_of_lt hcount)
    (le_of_lt (characterGap_pos (G := G)))
  have hchoose : (n.choose 3 : ℝ) ≤ (n : ℝ)^3/6 := by
    have h := Nat.choose_le_pow_div (α := ℝ) 3 n
    norm_num [Nat.factorial] at h
    exact h
  have hsum : (∑ t : Triangle n,
        (χ (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2)).re) ≤
      (n : ℝ)^3*(1-2*characterGap G*ρ)/6 := by nlinarith
  rw [trace_cube_re]
  calc
    _ ≤ 6*(n : ℝ)⁻¹^3 * ((n : ℝ)^3*(1-2*characterGap G*ρ)/6) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

/-- The same gap for the uniform-diagonal kernel used in the finite proof. -/
theorem regular_kernel_trace_cube_le {n p : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hG : IsAddPGroup p G) {ρ : ℝ}
    {f : Cochain n G} (hf : Cochain.Regular p ρ f)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    (FiniteCochainKernel.characterMatrix (FiniteCochainKernel.uniformDiagonal f) χ ^ 3).trace.re ≤
      1-2*characterGap G*ρ := by
  rw [FiniteCochainKernel.characterMatrix_uniformDiagonal f χ hχ]
  exact regular_trace_cube_le hn hG hf χ hχ

end RegularTraceGap
end Hypertrees
