import Hypertrees.PGroupCyclicStructure
import Hypertrees.MainMarkedLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tightness follows from the actual surjection moments

Only targets of the form `ZMod p` and `ZMod (p^k)` are needed for the tail
bound. A large finite abelian p-group has either many homomorphisms to the
residue field or at least Euler-phi(p^k) surjections onto the cyclic target.
This removes the independent tightness assumption from the C-to-B reduction.
-/

open scoped Classical BigOperators Topology
open Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees

def surjectionCodomainEquiv {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (e : B ≃+ C) :
    Surjection A B ≃ Surjection A C where
  toFun f := ⟨e.toAddMonoidHom.comp f.val, e.surjective.comp f.property⟩
  invFun f := ⟨e.symm.toAddMonoidHom.comp f.val, e.symm.surjective.comp f.property⟩
  left_inv f := by apply Subtype.ext; ext x; simp
  right_inv f := by apply Subtype.ext; ext x; simp

namespace FiniteLaw

/-- Markov's bound for an arbitrary event on which the nonnegative statistic
is at least a prescribed positive threshold. -/
theorem prob_le_expect_div {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (P : Ω → Prop) (f : Ω → ℝ) {b : ℝ}
    (hb : 0 < b) (hf : ∀ ω, 0 ≤ f ω) (hPf : ∀ ω, P ω → b ≤ f ω) :
    μ.prob P ≤ μ.expect f / b := by
  apply (le_div_iff₀ hb).mpr
  unfold prob expect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : P ω
  · simp only [ite_true, h]
    exact mul_le_mul_of_nonneg_left (hPf ω h) (μ.nonneg ω)
  · simp only [ite_false, h, zero_mul]
    exact mul_nonneg (μ.nonneg ω) (hf ω)

theorem prob_mono_event {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    μ.prob P ≤ μ.prob Q := by
  unfold prob
  apply Finset.sum_le_sum
  intro ω _
  by_cases hP : P ω
  · simp only [hP, h ω hP, ite_true, le_refl]
  · simp only [hP, ite_false]
    split_ifs <;> simp [μ.nonneg]

end FiniteLaw

namespace Hypertree

variable {p : ℕ} [Fact p.Prime]

/-- The constant test in C gives the actual unmarked moment for every finite
p-group, with no restriction on the chosen coding of that group. -/
theorem unit_moment_limit_of_marked
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup)
    (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) :
    Tendsto (fun n => (law n).expect (fun T =>
      (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ))) atTop (𝓝 1) := by
  obtain ⟨C, ⟨e⟩⟩ := FinitePGroupCode.exists_equiv G hG
  have h := hmarked C (fun _ => 1) continuous_const
  simp only [primaryMarkedSum_one] at h
  have hc (n : ℕ) (T : Hypertree n) :
      Nat.card (Surjection (T.PrimaryHomology p) G) =
        Nat.card (Surjection (T.PrimaryHomology p) C.Carrier) :=
    Nat.card_congr (surjectionCodomainEquiv e)
  simpa only [hc] using h

/-- Ordinary moments are sums over the finitely many actual image subgroups. -/
theorem hom_moment_limit_of_marked
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup)
    (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) :
    Tendsto (fun n => (law n).expect (fun T =>
      (Nat.card (T.PrimaryHomology p →+ G) : ℝ))) atTop
      (𝓝 (Fintype.card (AddSubgroup G) : ℝ)) := by
  have h (S : AddSubgroup G) := unit_moment_limit_of_marked hmarked S
    (hG.of_injective S.subtype S.subtype_injective)
  have hs := tendsto_finsetSum (Finset.univ : Finset (AddSubgroup G)) (fun S _ => h S)
  have heq (n : ℕ) : (law n).expect (fun T => (Nat.card (T.PrimaryHomology p →+ G) : ℝ)) =
      ∑ S : AddSubgroup G, (law n).expect (fun T =>
        (Nat.card (Surjection (T.PrimaryHomology p) S) : ℝ)) := by
    unfold FiniteLaw.expect
    simp_rw [card_hom_eq_sum_surjection, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_comm
  simpa only [← heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hs

/-- An explicit two-statistic bound for the actual homology order tail. -/
theorem order_tail_bound (n k R : ℕ) (hR : 0 < R) :
    (law n).prob (fun T => (p ^ k) ^ R < Nat.card (T.PrimaryHomology p)) ≤
      (law n).expect (fun T => (Nat.card (T.PrimaryHomology p →+ ZMod p) : ℝ)) / R +
      (law n).expect (fun T => (Nat.card
        (Surjection (T.PrimaryHomology p) (ZMod (p ^ k))) : ℝ)) / (p ^ k).totient := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let P := fun T : Hypertree n => R < Nat.card (T.PrimaryHomology p →+ ZMod p)
  let Q := fun T : Hypertree n => Nonempty
    (Surjection (T.PrimaryHomology p) (ZMod (p ^ k)))
  have hcover : ∀ T : Hypertree n, (p ^ k) ^ R < Nat.card (T.PrimaryHomology p) → P T ∨ Q T := by
    intro T ht
    by_contra! h
    have hcard := card_le_of_hom_le_of_no_cyclic_surjection
      (T.PrimaryHomology p) (PrimaryComponent.isAddPGroup _ p) k R
        (Nat.le_of_not_gt h.1) h.2
    exact (not_lt_of_ge hcard) ht
  have hP := FiniteLaw.prob_le_expect_div (law n) P
    (fun T => (Nat.card (T.PrimaryHomology p →+ ZMod p) : ℝ))
    (b := R) (by exact_mod_cast hR) (fun _ => Nat.cast_nonneg _) (by
      intro T ht
      exact_mod_cast (Nat.le_of_lt ht))
  have hphi : 0 < (p ^ k).totient := Nat.totient_pos.mpr
    (Nat.pow_pos (Fact.out : p.Prime).pos)
  have hQ := FiniteLaw.prob_le_expect_div (law n) Q
    (fun T => (Nat.card (Surjection (T.PrimaryHomology p) (ZMod (p ^ k))) : ℝ))
    (b := (p ^ k).totient) (by exact_mod_cast hphi) (fun _ => Nat.cast_nonneg _) (by
      intro T ⟨π⟩
      exact_mod_cast totient_le_card_surjection π.val π.property)
  exact (FiniteLaw.prob_mono_event (law n) hcover).trans
    ((FiniteLaw.prob_or_le (law n) P Q).trans (add_le_add hP hQ))

/-- Cyclic p-power surjection multiplicity grows at least linearly in the
exponent index; the actual growth is exponential. -/
theorem succ_le_totient_prime_power (k : ℕ) : k + 1 ≤ (p ^ (k+1)).totient := by
  rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
  have hp := (Fact.out : p.Prime).two_le
  have hpow : k < p ^ k := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hm : p ^ k ≤ p ^ k * (p-1) := by
    have hp' : 1 ≤ p-1 := by omega
    exact Nat.le_mul_of_pos_right _ hp'
  omega

/-- Tightness of the original homology is a consequence of Proposition C's
constant tests. There is no additional compactness or distributional
hypothesis in this theorem. -/
theorem primaryHomologyTight_of_marked
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup) :
    PrimaryHomologyTight p := by
  intro ε hε
  let C : ℝ := Fintype.card (AddSubgroup (ZMod p)) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨R, hR⟩ := exists_nat_gt (2*C/ε + 1)
  have hR0 : 0 < (R : ℝ) := lt_trans (by positivity : (0 : ℝ) < 2*C/ε+1) hR
  have hRnat : 0 < R := by exact_mod_cast hR0
  have hCR : C/(R : ℝ) < ε/2 := by
    apply (div_lt_iff₀ hR0).mpr
    have h : 2*C/ε < (R : ℝ) := by linarith
    have h' := (div_lt_iff₀ hε).mp h
    nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt (4/ε)
  let k := K+1
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hphi0 : 0 < ((p ^ k).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pow_pos (Fact.out : p.Prime).pos)
  have hphi : 2/((p ^ k).totient : ℝ) < ε/2 := by
    have hlin : (K : ℝ)+1 ≤ ((p ^ k).totient : ℝ) := by
      exact_mod_cast succ_le_totient_prime_power (p := p) K
    have hlt : 4/ε < ((p ^ k).totient : ℝ) := by linarith
    have h' := (div_lt_iff₀ hε).mp hlt
    apply (div_lt_iff₀ hphi0).mpr
    nlinarith
  have hZ : IsAddPGroup p (ZMod p) := IsAddPGroup.of_card (n := 1) (by simp)
  have hZk : IsAddPGroup p (ZMod (p ^ k)) := IsAddPGroup.of_card (n := k) (by simp)
  have hhom := (tendsto_order.mp (hom_moment_limit_of_marked hmarked (ZMod p) hZ)).2
    C (by dsimp [C]; linarith)
  have hsur := (tendsto_order.mp (unit_moment_limit_of_marked hmarked (ZMod (p ^ k)) hZk)).2
    2 (by norm_num)
  refine ⟨FinitePGroupCode.boundedCodes p ((p ^ k)^R), ?_⟩
  filter_upwards [hhom, hsur] with n hn1 hn2
  have hcover : ∀ T : Hypertree n,
      (∀ D ∈ FinitePGroupCode.boundedCodes p ((p ^ k)^R),
        ¬ Nonempty (T.PrimaryHomology p ≃+ D.Carrier)) →
      (p ^ k)^R < Nat.card (T.PrimaryHomology p) := by
    intro T hT
    by_contra! hc
    obtain ⟨D, hD, he⟩ := FinitePGroupCode.exists_bounded_equiv (T.PrimaryHomology p)
      (PrimaryComponent.isAddPGroup _ p) (by simpa [Nat.card_eq_fintype_card] using hc)
    exact hT D hD he
  calc
    (law n).prob (fun T => ∀ D ∈ FinitePGroupCode.boundedCodes p ((p ^ k)^R),
      ¬ Nonempty (T.PrimaryHomology p ≃+ D.Carrier))
      ≤ (law n).prob (fun T => (p ^ k)^R < Nat.card (T.PrimaryHomology p)) :=
        FiniteLaw.prob_mono_event (law n) hcover
    _ ≤ (law n).expect (fun T => (Nat.card (T.PrimaryHomology p →+ ZMod p) : ℝ)) / R +
        (law n).expect (fun T => (Nat.card
          (Surjection (T.PrimaryHomology p) (ZMod (p ^ k))) : ℝ)) / (p ^ k).totient :=
      order_tail_bound n k R hRnat
    _ ≤ C/R + 2/((p ^ k).totient : ℝ) :=
      add_le_add (div_le_div_of_nonneg_right hn1.le hR0.le)
        (div_le_div_of_nonneg_right hn2.le hphi0.le)
    _ < ε := by linarith

/-- The actual marked joint-TV conclusion now follows from C alone. The
previous separate tightness hypothesis has been discharged by cyclic moments. -/
theorem joint_primary_tv_limit_of_marked
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup) (u : ℕ) :
    Tendsto (tailJointPrimaryTV p u) atTop (𝓝 0) :=
  joint_primary_tv_limit_of_marked_of_tight hmarked
    (primaryHomologyTight_of_marked hmarked) u

end Hypertree
end Hypertrees
