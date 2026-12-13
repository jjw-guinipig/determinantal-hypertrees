import Hypertrees.CochainExceptionalMass
import Hypertrees.TrivialTarget

/-! Assembly of Proposition C from the single remaining sparse-support estimate.
All dense, tuple-counting and exceptional-bootstrap steps are actual theorems. -/

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.Hypertree

open CochainRealized CochainConcentration

variable {p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Only elementary-abelian targets are needed in the sparse input. -/
theorem markedLimit_of_smallSupport (hG : IsAddPGroup p G)
    (hsparse : ∀ k : ℕ, 0 < k → ∃ τ : ℝ, 0 < τ ∧
      Tendsto (fun n => positiveSmallMass τ n (Fin k → ZMod p)) atTop (𝓝 0)) :
    MarkedLimit hG := by
  rcases subsingleton_or_nontrivial G with hGtriv | hGnontriv
  · letI := hGtriv
    exact markedLimit_trivial hG
  · letI := hGnontriv
    obtain ⟨d,hdpos,hd⟩ := hG.nontrivial_iff_card.mp hGnontriv
    have hk : 0 < 2*d := by omega
    obtain ⟨τ,hτ,hsmall⟩ := hsparse (2*d) hk
    let ρ : ℝ := min (τ/((2*d : ℕ) : ℝ)) (1/8)
    have hkR : (0 : ℝ) < (2*d : ℕ) := by exact_mod_cast hk
    have hρ : 0 < ρ := lt_min (div_pos hτ hkR) (by norm_num)
    have hρsmall : ρ ≤ 1/8 := min_le_right _ _
    have hscale : ((2*d : ℕ) : ℝ)*ρ ≤ τ := by
      have hh : ρ ≤ τ/((2*d : ℕ) : ℝ) := min_le_left _ _
      have hx := (le_div_iff₀ hkR).mp hh
      nlinarith
    have hsmallρ := positiveSmallMass_tendsto_of_le hscale (Fin (2*d) → ZMod p) hsmall
    have hex := exceptionalMass_tendsto_zero_of_small hG hρ hρsmall hdpos hd hsmallρ
    have hq : 2 ≤ Fintype.card G := by
      have hp := (Fact.out : p.Prime).two_le
      have hpow := Nat.le_self_pow hdpos.ne' p
      have hh : 2 ≤ Nat.card G := by rw [hd]; omega
      simpa only [Nat.card_eq_fintype_card] using hh
    exact marked_limit_of_weight_estimates p hG ρ
      (Manuscript.Graphon.regularWeight_mass_tendsto_one_via_cut_laplace hG hρ hρsmall hq)
      (fun _ hη => Manuscript.Graphon.regularWeight_far_tendsto_zero_via_cut_laplace hG hρ hη) hex

end Hypertrees.Hypertree
