import Hypertrees.MomentTightness
import Hypertrees.SparseMomentReduction
import Mathlib.Algebra.BigOperators.Field

/-!
# Uniform integrability of actual homology moments

Surjection counts are unbounded statistics. Their squares are bounded by
ordinary homomorphism counts to the product target. The finite image
identity therefore supplies a uniform second-moment bound from C, and
large surjection-count tails vanish uniformly in the dimension index.
-/

open scoped Classical BigOperators Topology
open Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees

/-- Maps into a product are exactly pairs of maps. -/
def homProductEquiv {A G H : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H] :
    (A →+ G × H) ≃ (A →+ G) × (A →+ H) where
  toFun f := ⟨(AddMonoidHom.fst G H).comp f, (AddMonoidHom.snd G H).comp f⟩
  invFun f := f.1.prod f.2
  left_inv f := by ext x <;> rfl
  right_inv f := by apply Prod.ext <;> ext x <;> rfl

/-- The square bound is a count of actual maps, not a moment hypothesis. -/
theorem card_surjection_sq_le_hom_product (A G : Type*)
    [AddCommGroup A] [Finite A] [AddCommGroup G] [Finite G] :
    Nat.card (Surjection A G) ^ 2 ≤ Nat.card (A →+ G × G) := by
  rw [Nat.card_congr homProductEquiv, Nat.card_prod, ← pow_two]
  exact Nat.pow_le_pow_left (Nat.card_le_card_of_injective
    (fun f : Surjection A G => f.val) Subtype.val_injective) 2

namespace Hypertree
variable {p : ℕ} [Fact p.Prime]

/-- The product target is a p-group whenever G is. -/
theorem isAddPGroup_self_prod (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) : IsAddPGroup p (G × G) := by
  obtain ⟨d, hd⟩ := hG.exists_card_eq
  apply IsAddPGroup.of_card (n := d+d)
  rw [Nat.card_prod, hd, pow_add]

/-- A uniform eventual second-moment bound for the actual surjection count. -/
theorem eventually_surjection_second_moment_le
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup)
    (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) :
    ∀ᶠ n in atTop, (law n).expect (fun T =>
      (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ)^2) ≤
        (Fintype.card (AddSubgroup (G × G)) : ℝ)+1 := by
  have h := (tendsto_order.mp (hom_moment_limit_of_marked hmarked (G × G)
    (isAddPGroup_self_prod G hG))).2
    ((Fintype.card (AddSubgroup (G × G)) : ℝ)+1) (by linarith)
  filter_upwards [h] with n hn
  refine (FiniteLaw.expect_mono (law n) ?_).trans hn.le
  intro T
  exact_mod_cast card_surjection_sq_le_hom_product (T.PrimaryHomology p) G

/-- The expected contribution where the surjection count exceeds R can be
made arbitrarily small, uniformly for all sufficiently large n. -/
theorem surjection_moments_uniformly_integrable
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup)
    (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n in atTop, (law n).expect (fun T =>
        if R < (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) then
          (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) else 0) < ε := by
  intro ε hε
  let C : ℝ := Fintype.card (AddSubgroup (G × G)) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let R := 2*C/ε
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  filter_upwards [eventually_surjection_second_moment_le hmarked G hG] with n hn
  have hpoint (T : Hypertree n) :
      (if R < (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) then
        (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) else 0) ≤
      (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ)^2/R := by
    split_ifs with ht
    · apply (le_div_iff₀ hR).mpr
      have hnon : (0 : ℝ) ≤ Nat.card (Surjection (T.PrimaryHomology p) G) := Nat.cast_nonneg _
      nlinarith
    · positivity
  calc
    _ ≤ (law n).expect (fun T => (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ)^2/R) :=
      FiniteLaw.expect_mono (law n) hpoint
    _ = (law n).expect (fun T => (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ)^2)/R := by
      simp only [FiniteLaw.expect, mul_div_assoc, Finset.sum_div]
    _ ≤ C/R := div_le_div_of_nonneg_right hn hR.le
    _ = ε/2 := by dsimp [R]; field_simp
    _ < ε := by linarith

end Hypertree
end Hypertrees
