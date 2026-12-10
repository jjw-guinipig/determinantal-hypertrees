import Hypertrees.PGroupMomentGeneration

/-! # Normalized generating probabilities -/

noncomputable section
open scoped Classical BigOperators Topology
open Filter
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

def generatingFactor (p : ℝ) (r m : ℕ) : ℝ :=
  ∏ i : Fin r, (1 - p ^ i.val / p ^ m)

theorem generatingFactor_mul (p : ℝ) (hp : p ≠ 0) (r m : ℕ) :
    generatingFactor p r m * (p ^ r) ^ m =
      ∏ i : Fin r, (p ^ m - p ^ i.val) := by
  have heq : generatingFactor p r m =
      (∏ i : Fin r, (p ^ m - p ^ i.val)) / (p ^ m) ^ r := by
    unfold generatingFactor
    calc
      _ = ∏ i : Fin r, (p ^ m - p ^ i.val) / p ^ m := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp
      _ = _ := by rw [Finset.prod_div_distrib]; simp
  have hpow : (p ^ r) ^ m = (p ^ m) ^ r := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [heq, hpow]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hp))

variable {p : ℕ} [Fact p.Prime]

theorem card_surjection_free (a m : ℕ) (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (hk : ∀ x : G, p ^ a • x = 0)
    (hm : primeRank (p := p) G ≤ m) :
    (Nat.card (Surjection (FreeGroup p a m) G) : ℝ) =
      (Nat.card G : ℝ) ^ m * generatingFactor (p : ℝ) (primeRank (p := p) G) m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have heq := card_surjection_free_mul a m G hG hk hm
  have hprod : ((∏ i : Fin (primeRank (p := p) G), (p ^ m - p ^ i.val) : ℕ) : ℝ) =
      ∏ i : Fin (primeRank (p := p) G), ((p : ℝ) ^ m - (p : ℝ) ^ i.val) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_sub (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))]
    simp only [Nat.cast_pow]
  have heqR := congrArg (fun x : ℕ => (x : ℝ)) heq
  simp only [Nat.cast_mul, Nat.cast_pow] at heqR
  rw [hprod] at heqR
  apply mul_right_cancel₀ (show ((p : ℝ) ^ primeRank (p := p) G) ^ m ≠ 0 by positivity)
  calc
    _ = (Nat.card G : ℝ) ^ m * ∏ i : Fin (primeRank (p := p) G),
        ((p : ℝ) ^ m - (p : ℝ) ^ i.val) := heqR
    _ = _ := by rw [← generatingFactor_mul (p : ℝ) hp]; ring

theorem generatingFactor_tendsto_one (p : ℝ) (hp : 1 < p) (r : ℕ) :
    Tendsto (generatingFactor p r) atTop (𝓝 1) := by
  have hpow : Tendsto (fun m : ℕ => (p ^ m)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ p⁻¹) (inv_lt_one_of_one_lt₀ hp)
    simpa only [inv_pow] using h
  have h (i : Fin r) :
      Tendsto (fun m : ℕ => 1 - p ^ i.val / p ^ m) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hpow.const_mul (p ^ i.val))
  change Tendsto (fun m => ∏ i : Fin r, (1 - p ^ i.val / p ^ m)) atTop (𝓝 1)
  simpa only [Finset.prod_const_one] using
    tendsto_finsetProd (Finset.univ : Finset (Fin r)) (fun i _ => h i)

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.card_surjection_free
#print axioms Hypertrees.PGroupMoment.generatingFactor_tendsto_one
