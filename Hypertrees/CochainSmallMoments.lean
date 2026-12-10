import Hypertrees.CochainTupleBootstrap

/-! A small-support weight estimate controls actual moments of the small-map count. -/

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.CochainRealized

open CochainClass

def positiveSmallMass (ρ : ℝ) (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  ∑ c : CochainClass (n+1) G,
    if 0 < minSupport c ∧ (minSupport c : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2
    then CochainMoments.descentProbability (BoundaryModel.law n) c else 0

theorem positiveSmallMass_nonneg (ρ : ℝ) (n : ℕ) (G : Type*)
    [AddCommGroup G] [Fintype G] : 0 ≤ positiveSmallMass ρ n G := by
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact (BoundaryModel.law n).prob_nonneg _
  · rfl

theorem positiveSmallMass_mono {ρ τ : ℝ} (h : ρ ≤ τ) (n : ℕ) (G : Type*)
    [AddCommGroup G] [Fintype G] : positiveSmallMass ρ n G ≤ positiveSmallMass τ n G := by
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : 0 < minSupport c ∧ (minSupport c : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2
  · have hc' : 0 < minSupport c ∧ (minSupport c : ℝ) ≤ τ*((n+1 : ℕ) : ℝ)^2 :=
      ⟨hc.1,hc.2.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩
    simp only [hc,hc',ite_true,le_refl]
  · simp only [hc,ite_false]
    split_ifs
    · exact (BoundaryModel.law n).prob_nonneg _
    · rfl

theorem positiveSmallMass_tendsto_of_le {ρ τ : ℝ} (h : ρ ≤ τ) (G : Type*)
    [AddCommGroup G] [Fintype G]
    (hτ : Tendsto (fun n => positiveSmallMass τ n G) atTop (𝓝 0)) :
    Tendsto (fun n => positiveSmallMass ρ n G) atTop (𝓝 0) :=
  squeeze_zero (fun n => positiveSmallMass_nonneg ρ n G)
    (fun n => positiveSmallMass_mono h n G) hτ

theorem expect_positiveSmallCount (ρ : ℝ) (n : ℕ) (G : Type*)
    [AddCommGroup G] [Fintype G] :
    (Hypertree.law n).expect (fun T =>
      (positiveSmallCount (G := G) (T.faces : Set (Triangle (n+1)))
        (ρ*((n+1 : ℕ) : ℝ)^2) : ℝ)) = positiveSmallMass ρ n G := by
  simp only [positiveSmallCount]
  rw [hypertree_expectation_count]
  unfold positiveSmallMass
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : 0 < minSupport c ∧ (minSupport c : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2
  · simp only [h,ite_true]
  · simp only [h,ite_false]

def smallMoment (p : ℕ) [Fact p.Prime] (ρ : ℝ) (k n : ℕ) : ℝ :=
  (Hypertree.law n).expect (fun T =>
    (smallCount (G := ZMod p) (T.faces : Set (Triangle (n+1)))
      (ρ*((n+1 : ℕ) : ℝ)^2) : ℝ)^k)

variable {p : ℕ} [Fact p.Prime]

theorem one_le_smallMoment {ρ : ℝ} (hρ : 0 ≤ ρ) (k n : ℕ) :
    1 ≤ smallMoment p ρ k n := by
  rw [← FiniteLaw.expect_const (Hypertree.law n) 1]
  apply FiniteLaw.expect_mono
  intro T
  apply one_le_pow₀
  exact_mod_cast one_le_smallCount (G := ZMod p)
    (T.faces : Set (Triangle (n+1))) (a := ρ*((n+1 : ℕ) : ℝ)^2)
      (mul_nonneg hρ (sq_nonneg (((n+1 : ℕ) : ℝ))))

theorem smallMoment_le_one_add {ρ : ℝ} (hρ : 0 ≤ ρ) (k n : ℕ) :
    smallMoment p ρ k n ≤ 1+positiveSmallMass (k*ρ) n (Fin k → ZMod p) := by
  have hpoint (T : Hypertree n) :
      (smallCount (G := ZMod p) (T.faces : Set (Triangle (n+1)))
        (ρ*((n+1 : ℕ) : ℝ)^2) : ℝ)^k ≤
      1+(positiveSmallCount (G := Fin k → ZMod p) (T.faces : Set (Triangle (n+1)))
        ((k*ρ)*((n+1 : ℕ) : ℝ)^2) : ℝ) := by
    have h := small_tuple_count_le (G := ZMod p) (T.faces : Set (Triangle (n+1)))
      (ρ*((n+1 : ℕ) : ℝ)^2) k
    rw [← mul_assoc] at h
    rw [smallCount_eq_one_add (G := Fin k → ZMod p) _ (by positivity)] at h
    exact_mod_cast h
  have h := (Hypertree.law n).expect_mono hpoint
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const,expect_positiveSmallCount] at h
  exact h

theorem smallMoment_tendsto_one {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ)
    (hsmall : Tendsto (fun n => positiveSmallMass (k*ρ) n (Fin k → ZMod p)) atTop (𝓝 0)) :
    Tendsto (smallMoment p ρ k) atTop (𝓝 1) := by
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
  simp only [add_zero] at hu
  exact tendsto_const_nhds.squeeze hu
    (fun n => one_le_smallMoment hρ k n) (fun n => smallMoment_le_one_add hρ k n)

theorem expect_regularCount (p : ℕ) (ρ : ℝ) (n : ℕ) (G : Type*)
    [AddCommGroup G] [Fintype G] :
    (Hypertree.law n).expect (fun T =>
      (regularCount (T.faces : Set (Triangle (n+1))) p ρ G : ℝ)) =
      CochainWeightPolynomial.regularMass p ρ n G :=
  hypertree_expectation_count _

end Hypertrees.CochainRealized
