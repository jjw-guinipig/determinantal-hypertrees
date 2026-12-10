import Hypertrees.FiniteLawTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-!
# Continuous tests under weighted concentration

These are conditional limit reductions. They prove the implication from
concentration of explicitly supplied nonnegative weights to convergence for
every continuous test function on the actual compact probability simplex.
They do not assert the manuscript's dense or exceptional weight estimates.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section

namespace Hypertrees.FiniteLaw

universe u v

variable {α : Type u} [Fintype α]

/-- Split a weighted continuous-test error into a small TV neighborhood and
its complement. The function need only satisfy the displayed local modulus. -/
theorem weighted_centered_error_le {I : Type v} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ν : I → FiniteLaw α) (κ : FiniteLaw α)
    (F : FiniteLaw α → ℝ) {B ε δ : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ, |F μ| ≤ B)
    (hnear : ∀ μ, tv μ κ < δ → |F μ - F κ| ≤ ε) :
    |∑ i, w i * (F (ν i) - F κ)| ≤
      ε * (∑ i, w i) + 2 * B * ∑ i, if δ ≤ tv (ν i) κ then w i else 0 := by
  calc
    _ ≤ ∑ i, |w i * (F (ν i) - F κ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |F (ν i) - F κ| := by
      simp only [abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ i, (ε * w i + 2 * B * (if δ ≤ tv (ν i) κ then w i else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : δ ≤ tv (ν i) κ
      · have hd : |F (ν i) - F κ| ≤ 2 * B := by
          calc
            _ ≤ |F (ν i)| + |F κ| := abs_sub _ _
            _ ≤ B + B := add_le_add (hB _) (hB _)
            _ = _ := by ring
        simp only [hi, ↓reduceIte]
        have hh := mul_le_mul_of_nonneg_left hd (hw i)
        have hp := mul_nonneg hε (hw i)
        nlinarith
      · have hd := hnear (ν i) (lt_of_not_ge hi)
        simp only [hi, ↓reduceIte, mul_zero, add_zero]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hd (hw i)
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Mass tending to one and weighted TV concentration imply convergence for
every continuous test function; continuity is used through compactness. -/
theorem tendsto_weighted_test_of_tv_concentration
    {I : ℕ → Type v} [∀ n, Fintype (I n)]
    (w : (n : ℕ) → I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (ν : (n : ℕ) → I n → FiniteLaw α) (κ : FiniteLaw α)
    (hmass : Tendsto (fun n => ∑ i, w n i) atTop (𝓝 1))
    (hconc : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => ∑ i, if δ ≤ tv (ν n i) κ then w n i else 0) atTop (𝓝 0))
    (F : FiniteLaw α → ℝ) (hF : Continuous F) :
    Tendsto (fun n => ∑ i, w n i * F (ν n i)) atTop (𝓝 (F κ)) := by
  obtain ⟨B, _hBpos, hB⟩ := continuous_bounded hF
  have hcenter : Tendsto (fun n => ∑ i, w n i * (F (ν n i) - F κ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := continuous_tv_modulus hF (half_pos hε)
    have hupper : Tendsto
        (fun n => ε / 2 * (∑ i, w n i) +
          2 * B * ∑ i, if δ ≤ tv (ν n i) κ then w n i else 0)
        atTop (𝓝 (ε / 2)) := by
      simpa using (hmass.const_mul (ε / 2)).add ((hconc δ hδ).const_mul (2 * B))
    have hevent := (tendsto_order.mp hupper).2 ε (by linarith)
    filter_upwards [hevent] with n hn
    simp only [Real.dist_eq, sub_zero]
    exact (weighted_centered_error_le (w n) (hw n) (ν n) κ F
      (le_of_lt (half_pos hε)) hB (fun μ hμ => (hmod μ κ hμ).le)).trans_lt hn
  have hid (n : ℕ) : (∑ i, w n i * F (ν n i)) =
      (∑ i, w n i * (F (ν n i) - F κ)) + (∑ i, w n i) * F κ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  simpa only [← hid, zero_add, one_mul] using hcenter.add (hmass.mul_const (F κ))

/-- A deterministic TV bound on positive-weight states transfers concentration
of a scalar diagnostic to concentration of the laws themselves. -/
theorem tv_concentration_of_diagnostic
    {I : ℕ → Type v} [∀ n, Fintype (I n)]
    (w : (n : ℕ) → I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (ν : (n : ℕ) → I n → FiniteLaw α) (κ : FiniteLaw α)
    (ω : (n : ℕ) → I n → ℝ) (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ∀ i, 0 < w n i → tv (ν n i) κ ≤ a n + C * ω n i)
    (hconc : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ∑ i, if η ≤ ω n i then w n i else 0) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => ∑ i, if δ ≤ tv (ν n i) κ then w n i else 0) atTop (𝓝 0) := by
  intro δ hδ
  let η : ℝ := δ / (2 * (C + 1))
  have hη : 0 < η := div_pos hδ (by positivity)
  have hCη : C * η < δ / 2 := by
    have he : (C + 1) * η = δ / 2 := by
      dsimp [η]
      field_simp
    nlinarith
  have haevent := (tendsto_order.mp ha).2 (δ / 2) (half_pos hδ)
  have hcmp : ∀ᶠ n in atTop,
      (∑ i, if δ ≤ tv (ν n i) κ then w n i else 0) ≤
        ∑ i, if η ≤ ω n i then w n i else 0 := by
    filter_upwards [hbound, haevent] with n hn han
    apply Finset.sum_le_sum
    intro i _
    by_cases hwi : w n i = 0
    · simp [hwi]
    by_cases hfar : δ ≤ tv (ν n i) κ
    · have hpos : 0 < w n i := lt_of_le_of_ne (hw n i) (Ne.symm hwi)
      have hω : η ≤ ω n i := by
        by_contra hnot
        have hlt : ω n i < η := lt_of_not_ge hnot
        have hm := mul_le_mul_of_nonneg_left hlt.le hC
        have hb := hn i hpos
        linarith
      simp [hfar, hω]
    · simp only [hfar, ↓reduceIte]
      split_ifs
      · exact hw n i
      · rfl
  apply squeeze_zero'
    (Eventually.of_forall (fun n => Finset.sum_nonneg fun i _ => by
      split_ifs; exact hw n i; rfl)) hcmp (hconc η hη)

/-- The continuous-test reduction used after the two dense-region weight
estimates are established. All concentration assumptions are explicit. -/
theorem tendsto_weighted_test_of_diagnostic
    {I : ℕ → Type v} [∀ n, Fintype (I n)]
    (w : (n : ℕ) → I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (ν : (n : ℕ) → I n → FiniteLaw α) (κ : FiniteLaw α)
    (ω : (n : ℕ) → I n → ℝ) (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0))
    (hmass : Tendsto (fun n => ∑ i, w n i) atTop (𝓝 1))
    (hbound : ∀ᶠ n in atTop, ∀ i, 0 < w n i → tv (ν n i) κ ≤ a n + C * ω n i)
    (hconc : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ∑ i, if η ≤ ω n i then w n i else 0) atTop (𝓝 0))
    (F : FiniteLaw α → ℝ) (hF : Continuous F) :
    Tendsto (fun n => ∑ i, w n i * F (ν n i)) atTop (𝓝 (F κ)) :=
  tendsto_weighted_test_of_tv_concentration w hw ν κ hmass
    (tv_concentration_of_diagnostic w hw ν κ ω a hC ha hbound hconc) F hF

/-- A vanishing total exceptional weight kills every continuous test. -/
theorem tendsto_weighted_test_zero_of_mass_zero
    {I : ℕ → Type v} [∀ n, Fintype (I n)]
    (w : (n : ℕ) → I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (ν : (n : ℕ) → I n → FiniteLaw α)
    (hmass : Tendsto (fun n => ∑ i, w n i) atTop (𝓝 0))
    (F : FiniteLaw α → ℝ) (hF : Continuous F) :
    Tendsto (fun n => ∑ i, w n i * F (ν n i)) atTop (𝓝 0) := by
  obtain ⟨B, _hBpos, hB⟩ := continuous_bounded hF
  have hbound (n : ℕ) : |∑ i, w n i * F (ν n i)| ≤ B * ∑ i, w n i := by
    calc
      _ ≤ ∑ i, |w n i * F (ν n i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, w n i * |F (ν n i)| := by simp only [abs_mul, abs_of_nonneg (hw _ _)]
      _ ≤ ∑ i, w n i * B := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hB _) (hw n i)
      _ = _ := by rw [← Finset.sum_mul]; ring
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq, sub_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) hbound
  simpa using hmass.const_mul B

end Hypertrees.FiniteLaw

#print axioms Hypertrees.FiniteLaw.tendsto_weighted_test_of_tv_concentration
#print axioms Hypertrees.FiniteLaw.tendsto_weighted_test_of_diagnostic
