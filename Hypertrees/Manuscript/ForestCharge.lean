import Hypertrees.SparseForestCharge

open scoped BigOperators Classical
noncomputable section

namespace Hypertrees.Manuscript

/-- The charge is bounded from each endpoint. Summing the smaller of the two
exponential weights over unordered edges spends at most half the row budget. -/
theorem unordered_charge_le_half {m : ℕ} (H : Fin m → Fin m → ℝ)
    {t b : ℝ} (ht : 0 ≤ t) (hrow : ∀ i, ∑ j, Real.exp (t * H i j) ≤ b) :
    (∑ i, ∑ j, if i < j then Real.exp (t * min (H i j) (H j i)) else 0) ≤ m * b / 2 := by
  classical
  let W := fun i j => if i < j then Real.exp (t * min (H i j) (H j i)) else 0
  have hpair (i j : Fin m) : W i j + W j i ≤ Real.exp (t * H i j) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simpa [W, h, not_lt.mpr h.le] using
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left (H i j) (H j i)) ht))
    · simpa [W] using (Real.exp_pos (t * H i i)).le
    · simpa [W, h, not_lt.mpr h.le] using
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right (H j i) (H i j)) ht))
  have h₁ : (∑ i, ∑ j, (W i j + W j i)) ≤ ∑ i, ∑ j, Real.exp (t * H i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have h₂ : (∑ i, ∑ j, Real.exp (t * H i j)) ≤ (m : ℝ) * b := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hrow i)
  have hs : (∑ i, ∑ j, W j i) = ∑ i, ∑ j, W i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, hs] at h₁
  change (∑ i, ∑ j, W i j) ≤ _
  linarith

/-- The actual H_i(j) and xi in the proof of Lemma 4.3. -/
theorem unordered_forest_charge {m : ℕ} (S : SimpleGraph (Fin m))
    {δ lam : ℝ} (hlam : 0 < lam) (hd : (S.maxDegree : ℝ) ≤ δ*m) :
    (∑ i, ∑ j, if i < j then Real.exp ((6/lam) *
        min (SparseForestCharge.charge S i j) (SparseForestCharge.charge S j i)) else 0) ≤
      (m : ℝ)^2 * (1 + δ * (Real.exp (18/lam)-1)) / 2 := by
  have hr (i : Fin m) := SparseForestCharge.sum_exp_charge_le_factor S i hlam
    (by simpa using hd)
  have hrow (i : Fin m) : (∑ j, Real.exp ((6/lam) * SparseForestCharge.charge S i j)) ≤
      m * (1 + δ * (Real.exp (18/lam)-1)) := by
    simpa [div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using hr i
  convert unordered_charge_le_half (SparseForestCharge.charge S)
    (show 0 ≤ (6:ℝ)/lam by positivity) hrow using 1 <;> ring

end Hypertrees.Manuscript
