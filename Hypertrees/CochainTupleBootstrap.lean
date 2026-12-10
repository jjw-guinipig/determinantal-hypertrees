import Hypertrees.CochainSmallTuples
import Hypertrees.ExceptionalTupleCounting

/-! The tuple-counting inequality for the actual realized regular classes. -/

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

namespace Hypertrees.CochainRealized

open CochainClass ExceptionalCounting

variable {n p : ℕ} [Fact p.Prime]

def regularCount (Y : Set (Triangle (n+1))) (p : ℕ) (ρ : ℝ)
    (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  count Y (Regular p ρ : CochainClass (n+1) G → Prop)

def residueCount (Y : Set (Triangle (n+1))) (p : ℕ) : ℕ :=
  Nat.card (FirstHomology Y →+ ZMod p)

theorem bad_regular_tuple_count_le (Y : Set (Triangle (n+1)))
    [Finite (FirstHomology Y)] (ρ : ℝ) {k : ℕ} (hk : 0 < k) :
    (residueCount Y p)^k ≤ regularCount Y p ρ (Fin k → ZMod p) +
      p^k*smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2)*
        (residueCount Y p)^(k-1) := by
  let A := FirstHomology Y
  let P : (A →+ ZMod p) → Prop := fun φ =>
    (minSupport (homClass Y φ) : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2
  let R : (A →+ (Fin k → ZMod p)) → Prop := fun φ => Regular p ρ (homClass Y φ)
  have hbad : ∀ φ, ¬R φ → ∃ π : Surjection (Fin k → ZMod p) (ZMod p), P (π.val.comp φ) := by
    intro φ h
    change ¬Regular p ρ (homClass Y φ) at h
    rw [regular_iff_postcompose] at h
    push Not at h
    obtain ⟨π,hπ,hs⟩ := h
    refine ⟨⟨π,hπ⟩,?_⟩
    change (minSupport (homClass Y (π.comp φ)) : ℝ) ≤ _
    rw [homClass_postcompose]
    exact hs
  have hb := bad_tuple_card_le (p := p) A hk P R hbad
  have hpart := Nat.card_congr (Equiv.sumCompl R)
  rw [Nat.card_sum,homPi_card] at hpart
  have hR : Nat.card {φ : A →+ (Fin k → ZMod p) // R φ} =
      regularCount Y p ρ (Fin k → ZMod p) := by
    exact homPredicate_card Y (Regular p ρ : CochainClass (n+1) (Fin k → ZMod p) → Prop)
  have hP : Nat.card {φ : A →+ ZMod p // P φ} =
      smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2) := by
    exact homPredicate_card Y (fun c : CochainClass (n+1) (ZMod p) =>
      (minSupport c : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2)
  rw [hP] at hb
  rw [hR] at hpart
  change residueCount Y p^k ≤ _
  change _ + _=residueCount Y p^k at hpart
  dsimp only [A,residueCount] at hb hpart ⊢
  omega

theorem residue_moment_pointwise (Y : Set (Triangle (n+1)))
    [Finite (FirstHomology Y)] (ρ : ℝ) {k : ℕ} (hk : 0 < k) :
    (residueCount Y p : ℝ)^k ≤
      2*(regularCount Y p ρ (Fin k → ZMod p) : ℝ) +
      (2*(p : ℝ)^k)^k *
        (smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2) : ℝ)^k := by
  have hb := bad_regular_tuple_count_le (p := p) Y ρ hk
  have hbr : (residueCount Y p : ℝ)^k - (regularCount Y p ρ (Fin k → ZMod p) : ℝ) ≤
      (p : ℝ)^k*(smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2) : ℝ)*
        (residueCount Y p : ℝ)^(k-1) := by
    have hh : (residueCount Y p : ℝ)^k ≤ (regularCount Y p ρ (Fin k → ZMod p) : ℝ) +
        (p : ℝ)^k*(smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2) : ℝ)*
          (residueCount Y p : ℝ)^(k-1) := by exact_mod_cast hb
    linarith
  have h := moment_bootstrap (Nat.cast_nonneg (residueCount Y p))
    (Nat.cast_nonneg (smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2)))
    (Nat.cast_nonneg (regularCount Y p ρ (Fin k → ZMod p)))
    (pow_nonneg (Nat.cast_nonneg p) k) hk hbr
  simpa only [mul_pow] using h

end Hypertrees.CochainRealized
