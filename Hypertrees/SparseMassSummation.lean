import Hypertrees.CochainSmallMoments
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Summing the actual fixed-support estimates, with no loss from the number
of support sizes. A summable exponential majorant gives vanishing mass. -/

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.CochainRealized

open CochainClass

def supportMass (s n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  ∑ c : CochainClass (n+1) G, if minSupport c=s then
    CochainMoments.descentProbability (BoundaryModel.law n) c else 0

theorem positiveSmallMass_eq_support_sum (ρ : ℝ) (n : ℕ) (G : Type*)
    [AddCommGroup G] [Fintype G] :
    positiveSmallMass ρ n G =
      ∑ s ∈ (Finset.univ : Finset (CochainClass (n+1) G)).image minSupport,
        if 0 < s ∧ (s : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2 then supportMass s n G else 0 := by
  let S := (Finset.univ : Finset (CochainClass (n+1) G)).image minSupport
  have hf := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (CochainClass (n+1) G))) (t := S)
    (g := minSupport) (fun c _ => Finset.mem_image.mpr ⟨c,Finset.mem_univ c,rfl⟩)
    (fun c => if 0 < minSupport c ∧ (minSupport c : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2
      then CochainMoments.descentProbability (BoundaryModel.law n) c else 0)
  unfold positiveSmallMass
  rw [← hf]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_filter]
  by_cases hs : 0 < s ∧ (s : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2
  · simp only [hs,ite_true]
    unfold supportMass
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : minSupport c=s
    · simp only [hc,hs,and_self,ite_true]
    · simp only [hc,ite_false]
  · simp only [hs,ite_false]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : minSupport c=s
    · simp only [hc,hs,ite_false,ite_true]
    · simp only [hc,ite_false]

theorem positiveSmallMass_le_exponential_sum {ρ c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (hbound : ∀ s : ℕ, 0 < s → (s : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2 →
      supportMass s n G ≤ C*((s : ℝ)/(n+1 : ℕ))*Real.exp (-c*s)) :
    positiveSmallMass ρ n G ≤
      (C/((n+1 : ℕ) : ℝ))*(∑' s : ℕ, (s : ℝ)*Real.exp (-c*s)) := by
  rw [positiveSmallMass_eq_support_sum]
  let S := (Finset.univ : Finset (CochainClass (n+1) G)).image minSupport
  have hsum : Summable (fun s : ℕ => (s : ℝ)*Real.exp (-c*s)) := by
    simpa only [pow_one] using Real.summable_pow_mul_exp_neg_nat_mul 1 hc
  calc
    _ ≤ ∑ s ∈ S, (C/((n+1 : ℕ) : ℝ))*((s : ℝ)*Real.exp (-c*s)) := by
      apply Finset.sum_le_sum
      intro s _
      split_ifs with hs
      · convert hbound s hs.1 hs.2 using 1 <;> ring
      · positivity
    _ = (C/((n+1 : ℕ) : ℝ))*(∑ s ∈ S, (s : ℝ)*Real.exp (-c*s)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum S (fun s _ => by positivity))
      (by positivity)

theorem positiveSmallMass_tendsto_of_supportMass {ρ c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (hbound : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s → (s : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2 →
      supportMass s n G ≤ C*((s : ℝ)/(n+1 : ℕ))*Real.exp (-c*s)) :
    Tendsto (fun n => positiveSmallMass ρ n G) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => C/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_one_div,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have hu := hbase.mul_const (∑' s : ℕ, (s : ℝ)*Real.exp (-c*s))
  simp only [zero_mul] at hu
  exact tendsto_const_nhds.squeeze' hu
    (Eventually.of_forall fun n => positiveSmallMass_nonneg ρ n G)
    (hbound.mono fun n hn => positiveSmallMass_le_exponential_sum hc hC n G hn)

end Hypertrees.CochainRealized
