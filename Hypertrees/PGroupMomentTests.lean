import Hypertrees.PGroupMomentRecognition
import Hypertrees.MomentUniformIntegrability

/-! # The algebra of finite primary-group homomorphism tests -/

noncomputable section
open scoped Classical BigOperators
open Polynomial
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {p : ℕ} [Fact p.Prime]

def homCount (C : FinitePGroupCode p) : FinitePGroupCode p → ℝ :=
  fun X => Nat.card (X.Carrier →+ C.Carrier)

def homTests : Submodule ℝ (FinitePGroupCode p → ℝ) :=
  Submodule.span ℝ (Set.range homCount)

theorem homCount_mem (C : FinitePGroupCode p) : homCount C ∈ homTests :=
  Submodule.subset_span ⟨C, rfl⟩

theorem isAddPGroup_prod (C D : FinitePGroupCode p) :
    IsAddPGroup p (C.Carrier × D.Carrier) := by
  obtain ⟨c, hc⟩ := C.isAddPGroup.exists_card_eq
  obtain ⟨d, hd⟩ := D.isAddPGroup.exists_card_eq
  apply IsAddPGroup.of_card (n := c + d)
  rw [Nat.card_prod, hc, hd, pow_add]

theorem homCount_mul_mem (C D : FinitePGroupCode p) :
    homCount C * homCount D ∈ homTests := by
  obtain ⟨E, ⟨e⟩⟩ := FinitePGroupCode.exists_equiv (C.Carrier × D.Carrier)
    (isAddPGroup_prod C D)
  have heq : homCount C * homCount D = homCount E := by
    funext X
    change (Nat.card (X.Carrier →+ C.Carrier) : ℝ) *
      Nat.card (X.Carrier →+ D.Carrier) = Nat.card (X.Carrier →+ E.Carrier)
    rw [← Nat.cast_mul]
    congr 1
    rw [← Nat.card_congr e.addMonoidHomCongrRight.toEquiv,
      Nat.card_congr homProductEquiv, Nat.card_prod]
  rw [heq]
  exact homCount_mem E

theorem one_mem_homTests : (1 : FinitePGroupCode p → ℝ) ∈ homTests := by
  have hU : IsAddPGroup p PUnit.{1} := by
    apply IsAddPGroup.of_card (n := 0)
    simp
  obtain ⟨C, ⟨e⟩⟩ := FinitePGroupCode.exists_equiv PUnit.{1} hU
  have heq : homCount C = 1 := by
    funext X
    change (Nat.card (X.Carrier →+ C.Carrier) : ℝ) = 1
    rw [← Nat.card_congr e.addMonoidHomCongrRight.toEquiv]
    have hc : Nat.card (X.Carrier →+ PUnit.{1}) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g => AddMonoidHom.ext (fun _ => Subsingleton.elim _ _)⟩,
        ⟨0⟩⟩
    exact_mod_cast hc
  rw [← heq]
  exact homCount_mem C

theorem const_mem_homTests (c : ℝ) : (fun _ : FinitePGroupCode p => c) ∈ homTests := by
  convert (homTests (p := p)).smul_mem c one_mem_homTests using 1
  funext X
  change c = c * 1
  ring

theorem mul_mem_homTests {f g : FinitePGroupCode p → ℝ}
    (hf : f ∈ homTests) (hg : g ∈ homTests) : f * g ∈ homTests := by
  change f ∈ Submodule.span ℝ (Set.range homCount) at hf
  change g ∈ Submodule.span ℝ (Set.range homCount) at hg
  refine Submodule.span_induction₂
    (p := fun f g _ _ => f * g ∈ homTests) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨C, rfl⟩ ⟨D, rfl⟩
    exact homCount_mul_mem C D
  · intro g _
    simpa using (homTests (p := p)).zero_mem
  · intro f _
    simpa using (homTests (p := p)).zero_mem
  · intro f g h _ _ _ hfh hgh
    simpa only [add_mul] using (homTests (p := p)).add_mem hfh hgh
  · intro f g h _ _ _ hfg hfh
    simpa only [mul_add] using (homTests (p := p)).add_mem hfg hfh
  · intro c f g _ _ hfg
    simpa only [smul_mul_assoc] using (homTests (p := p)).smul_mem c hfg
  · intro c f g _ _ hfg
    simpa only [mul_smul_comm] using (homTests (p := p)).smul_mem c hfg

theorem pow_mem_homTests {f : FinitePGroupCode p → ℝ} (hf : f ∈ homTests) (k : ℕ) :
    f ^ k ∈ homTests := by
  induction k with
  | zero => simpa using one_mem_homTests (p := p)
  | succ k ih => simpa only [pow_succ] using mul_mem_homTests ih hf

theorem eval_mem_homTests (P : ℝ[X]) {f : FinitePGroupCode p → ℝ} (hf : f ∈ homTests) :
    (fun X => P.eval (f X)) ∈ homTests := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    convert (homTests (p := p)).add_mem hP hQ using 1
    funext X
    exact Polynomial.eval_add
  | monomial k c =>
    convert (homTests (p := p)).smul_mem c (pow_mem_homTests hf k) using 1
    funext X
    exact Polynomial.eval_monomial

theorem prod_mem_homTests {ι : Type*} (s : Finset ι) (f : ι → FinitePGroupCode p → ℝ)
    (hf : ∀ i ∈ s, f i ∈ homTests) : (∏ i ∈ s, f i) ∈ homTests := by
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_homTests (p := p)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_mem_homTests (hf i (by simp)) (ih (fun j hj => hf j (by simp [hj])))

def rankGrid (X : FinitePGroupCode p) : ℝ := (p : ℝ) ^ primeRank (p := p) X.Carrier

theorem rankGrid_mem_homTests : rankGrid (p := p) ∈ homTests := by
  have hF : IsAddPGroup p (ZMod p) := by
    apply IsAddPGroup.of_card (n := 1)
    simp [Nat.card_eq_fintype_card]
  obtain ⟨C, ⟨e⟩⟩ := FinitePGroupCode.exists_equiv (ZMod p) hF
  have heq : rankGrid (p := p) = homCount C := by
    funext X
    simp only [rankGrid, homCount, ← Nat.cast_pow, ← hom_residue_card,
      Nat.card_congr e.addMonoidHomCongrRight.toEquiv]
  rw [heq]
  exact homCount_mem C

theorem rankGrid_one_le (X : FinitePGroupCode p) : 1 ≤ rankGrid X := by
  apply one_le_pow₀
  exact_mod_cast (Fact.out : p.Prime).one_lt.le

/-- Every test is controlled by one power of the intrinsic rank statistic. -/
theorem homTest_growth {f : FinitePGroupCode p → ℝ} (hf : f ∈ homTests) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ X, |f X| ≤ C * rankGrid X ^ d := by
  change f ∈ Submodule.span ℝ (Set.range homCount) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨C, rfl⟩ := hf
    obtain ⟨a, ha⟩ := C.isAddPGroup.exists_card_eq
    refine ⟨1, by norm_num, a, ?_⟩
    intro X
    have h := hom_card_le_card_pow_rank X.Carrier C.Carrier X.isAddPGroup
    rw [← Nat.card_eq_fintype_card, ha] at h
    change |(Nat.card (X.Carrier →+ C.Carrier) : ℝ)| ≤
      1 * ((p : ℝ) ^ primeRank (p := p) X.Carrier) ^ a
    rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    have hh : (Nat.card (X.Carrier →+ C.Carrier) : ℝ) ≤
        ((p ^ a) ^ primeRank (p := p) X.Carrier : ℕ) := by exact_mod_cast h
    simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm] using hh
  | zero => exact ⟨0, le_rfl, 0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨C, hC, d, hf⟩ := hf
    obtain ⟨D, hD, e, hg⟩ := hg
    refine ⟨C + D, add_nonneg hC hD, d + e, ?_⟩
    intro X
    calc
      |(f + g) X| ≤ |f X| + |g X| := abs_add_le _ _
      _ ≤ C * rankGrid X ^ d + D * rankGrid X ^ e := add_le_add (hf X) (hg X)
      _ ≤ C * rankGrid X ^ (d + e) + D * rankGrid X ^ (d + e) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (rankGrid_one_le X) (by omega : d ≤ d + e)) hC)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (rankGrid_one_le X) (by omega : e ≤ d + e)) hD)
      _ = _ := by ring
  | smul c f _ hf =>
    obtain ⟨C, hC, d, hf⟩ := hf
    refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, d, ?_⟩
    intro X
    change |c * f X| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf X) (abs_nonneg c)).trans_eq (by ring)

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.homTest_growth
