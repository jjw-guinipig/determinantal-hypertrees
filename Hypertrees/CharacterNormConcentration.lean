import Hypertrees.CharacterConcentration
import Hypertrees.GridEntropy

/-!
# Exponential concentration of the actual cochain character norm

A concrete coordinate grid and independent-edge Hoeffding bounds give
`Pr(omega(f)>epsilon) <= exp(-beta*n^2)` for every fixed positive epsilon.
This is proved for the actual uniform-cochain law; no graphon large-deviation
principle is assumed in this argument.
-/

open scoped BigOperators Classical Topology
open Filter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees
namespace CharacterConcentration

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem prob_operatorNorm_gt (hn : 0 < n) (χ : AddChar G ℂ) (hχ : χ ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (UniformCochains.law n G).prob
        (fun f => ε < ‖matrixOperator (normalizedCharacterMatrix f χ)‖) ≤
      2 * (32 * (n : ℝ) + 1) ^ (2 * n) * Real.exp (-ε^2 * (n : ℝ)^2 / 512) := by
  let μ := UniformCochains.law n G
  let S := FiniteOperatorNet.grid n
  let P (v : S) (f : Cochain n G) := ε / 2 ≤ |quadraticForm χ v.val f|
  have hcover (f : Cochain n G)
      (hf : ε < ‖matrixOperator (normalizedCharacterMatrix f χ)‖) : ∃ v : S, P v f := by
    obtain ⟨v, hv, hlarge⟩ := FiniteOperatorNet.exists_large_quadratic hn
      (normalizedCharacterMatrix f χ) (normalizedCharacterMatrix_isHermitian f χ) hε hf
    exact ⟨⟨v, hv⟩, hlarge.le⟩
  have hpoint (v : S) : μ.prob (P v) ≤
      2 * Real.exp (-ε^2 * (n : ℝ)^2 / 512) := by
    have h := prob_quadraticForm hn χ hχ v.val
      (FiniteOperatorNet.norm_le_two_of_mem_grid v.property) (show 0 ≤ ε / 2 by positivity)
    have heq : -(ε / 2)^2 * (n : ℝ)^2 / 128 = -ε^2 * (n : ℝ)^2 / 512 := by ring
    rw [heq] at h
    exact h
  have hcard : (Fintype.card S : ℝ) ≤ (32 * (n : ℝ) + 1) ^ (2 * n) := by
    have h : Fintype.card S ≤ (32 * n + 1) ^ (2 * n) := by
      simpa only [Fintype.card_coe, S] using FiniteOperatorNet.card_grid_le n
    exact_mod_cast h
  calc
    _ ≤ μ.prob (fun f => ∃ v : S, P v f) := FiniteLaw.prob_mono μ hcover
    _ ≤ ∑ v : S, μ.prob (P v) := FiniteLaw.prob_exists_le_sum μ P
    _ ≤ ∑ _v : S, 2 * Real.exp (-ε^2 * (n : ℝ)^2 / 512) :=
      Finset.sum_le_sum (fun v _ => hpoint v)
    _ = (Fintype.card S : ℝ) * (2 * Real.exp (-ε^2 * (n : ℝ)^2 / 512)) := by simp
    _ ≤ (32 * (n : ℝ) + 1) ^ (2 * n) *
        (2 * Real.exp (-ε^2 * (n : ℝ)^2 / 512)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- Every large maximum is witnessed by an actual nontrivial character. -/
theorem exists_large_character (f : Cochain n G) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε < characterNorm f) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ ε < ‖matrixOperator (normalizedCharacterMatrix f χ)‖ := by
  by_contra! hn
  have hsup : (Finset.univ.erase (0 : AddChar G ℂ)).sup
      (fun χ => ‖matrixOperator (normalizedCharacterMatrix f χ)‖₊) ≤ (⟨ε, hε⟩ : NNReal) := by
    apply Finset.sup_le
    intro χ hχ
    exact_mod_cast hn χ (Finset.mem_erase.mp hχ).1
  have hle : characterNorm f ≤ ε := by exact_mod_cast hsup
  linarith

/-- A finite-n bound with explicit grid size and constants. -/
theorem prob_characterNorm_gt (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    (UniformCochains.law n G).prob (fun f => ε < characterNorm f) ≤
      (2 * Fintype.card G : ℝ) * (32 * (n : ℝ) + 1) ^ (2 * n) *
        Real.exp (-ε^2 * (n : ℝ)^2 / 512) := by
  let μ := UniformCochains.law n G
  let P (χ : AddChar G ℂ) (f : Cochain n G) :=
    χ ≠ 0 ∧ ε < ‖matrixOperator (normalizedCharacterMatrix f χ)‖
  have hpoint (χ : AddChar G ℂ) : μ.prob (P χ) ≤
      2 * (32 * (n : ℝ) + 1) ^ (2 * n) * Real.exp (-ε^2 * (n : ℝ)^2 / 512) := by
    by_cases hχ : χ = 0
    · subst χ
      simp [P, FiniteLaw.prob]
      positivity
    · exact (FiniteLaw.prob_mono μ (fun _ h => h.2)).trans (prob_operatorNorm_gt hn χ hχ hε)
  calc
    _ ≤ μ.prob (fun f => ∃ χ, P χ f) :=
      FiniteLaw.prob_mono μ (fun f h => exists_large_character f hε h)
    _ ≤ ∑ χ, μ.prob (P χ) := FiniteLaw.prob_exists_le_sum μ P
    _ ≤ ∑ _χ : AddChar G ℂ,
        2 * (32 * (n : ℝ) + 1) ^ (2 * n) * Real.exp (-ε^2 * (n : ℝ)^2 / 512) :=
      Finset.sum_le_sum (fun χ _ => hpoint χ)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul]; ring

/-- The large-n exponential tail needed in the analytic lemma. -/
theorem eventually_prob_characterNorm_gt_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (UniformCochains.law n G).prob (fun f => ε < characterNorm f) ≤
        Real.exp (-(ε^2 / 1024) * (n : ℝ)^2) := by
  have hq : (0 : ℝ) < 2 * Fintype.card G := by positivity
  have ha : (0 : ℝ) < ε^2 / 512 := by positivity
  filter_upwards [FiniteOperatorNet.eventually_grid_gaussian_le hq ha,
    eventually_gt_atTop (0 : ℕ)] with n hgrid hn
  have hfinite := prob_characterNorm_gt (G := G) hn hε.le
  have heq : -ε^2 * (n : ℝ)^2 / 512 = -(ε^2 / 512) * (n : ℝ)^2 := by ring
  rw [heq] at hfinite
  have h := hfinite.trans hgrid
  have heq2 : -((ε^2 / 512) / 2) * (n : ℝ)^2 = -(ε^2 / 1024) * (n : ℝ)^2 := by ring
  rwa [heq2] at h

end CharacterConcentration
end Hypertrees
