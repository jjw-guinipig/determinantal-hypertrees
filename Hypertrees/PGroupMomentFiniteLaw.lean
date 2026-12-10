import Hypertrees.PGroupMomentIndicator
import Hypertrees.PGroupMomentRankTail

/-! # Finite random primary groups and their moment tests

The sample space may vary with the index. All moments below count actual
homomorphisms and surjections between finite abelian primary groups.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

universe u v

structure FiniteModel (p : ℕ) where
  Sample : Type u
  finiteSample : Fintype Sample
  law : FiniteLaw Sample
  value : Sample → FinitePGroupCode p

attribute [instance] FiniteModel.finiteSample

variable {p : ℕ} [Fact p.Prime]

namespace FiniteModel

def expectation (M : FiniteModel p) (f : FinitePGroupCode p → ℝ) : ℝ :=
  M.law.expect (fun ω => f (M.value ω))

def homMoment (M : FiniteModel p) (G : Type*) [AddCommGroup G] : ℝ :=
  M.expectation (fun X => (Nat.card (X.Carrier →+ G) : ℝ))

def surMoment (M : FiniteModel p) (G : Type*) [AddCommGroup G] : ℝ :=
  M.expectation (fun X => (Nat.card (Surjection X.Carrier G) : ℝ))

def isoProb (M : FiniteModel p) (H : FinitePGroupCode p) : ℝ :=
  M.law.prob (fun ω => Nonempty ((M.value ω).Carrier ≃+ H.Carrier))

theorem homMoment_eq_sum_surMoment (M : FiniteModel p)
    (G : Type*) [AddCommGroup G] [Fintype G] :
    M.homMoment G = ∑ S : AddSubgroup G, M.surMoment S := by
  unfold homMoment surMoment expectation FiniteLaw.expect
  simp_rw [card_hom_eq_sum_surjection, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem surMoment_congr (M : FiniteModel p) {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    M.surMoment G = M.surMoment H := by
  unfold surMoment expectation
  congr 1
  funext ω
  change (Nat.card (Surjection (M.value ω).Carrier G) : ℝ) =
    Nat.card (Surjection (M.value ω).Carrier H)
  exact_mod_cast Nat.card_congr (surjectionCodomainEquiv (A := (M.value ω).Carrier) e)

@[simp] theorem expectation_const (M : FiniteModel p) (c : ℝ) :
    M.expectation (fun _ => c) = c := M.law.expect_const c

theorem expectation_add (M : FiniteModel p) (f g : FinitePGroupCode p → ℝ) :
    M.expectation (f + g) = M.expectation f + M.expectation g :=
  M.law.expect_add _ _

theorem expectation_smul (M : FiniteModel p) (c : ℝ) (f : FinitePGroupCode p → ℝ) :
    M.expectation (c • f) = c * M.expectation f :=
  M.law.expect_const_mul c _

end FiniteModel

def codeOf (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) :
    FinitePGroupCode p := Classical.choose (FinitePGroupCode.exists_equiv G hG)

def codeEquiv (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) :
    G ≃+ (codeOf G hG).Carrier :=
  Classical.choice (Classical.choose_spec (FinitePGroupCode.exists_equiv G hG))

def homLimit (a : FinitePGroupCode p → ℝ) (G : Type*)
    [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) : ℝ :=
  ∑ S : AddSubgroup G, a (codeOf S (hG.of_injective S.subtype S.subtype_injective))

theorem homMoment_tendsto_of_surMoment
    (M : ℕ → FiniteModel.{u} p) (a : FinitePGroupCode p → ℝ)
    (hM : ∀ C, Tendsto (fun n => (M n).surMoment C.Carrier) atTop (𝓝 (a C)))
    (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) :
    Tendsto (fun n => (M n).homMoment G) atTop (𝓝 (homLimit a G hG)) := by
  have h (S : AddSubgroup G) :
      Tendsto (fun n => (M n).surMoment S) atTop
        (𝓝 (a (codeOf S (hG.of_injective S.subtype S.subtype_injective)))) := by
    simpa only [FiniteModel.surMoment_congr (M _) (codeEquiv S
      (hG.of_injective S.subtype S.subtype_injective))] using
        hM (codeOf S (hG.of_injective S.subtype S.subtype_injective))
  simpa only [← FiniteModel.homMoment_eq_sum_surMoment, homLimit] using
    tendsto_finsetSum (Finset.univ : Finset (AddSubgroup G)) (fun S _ => h S)

theorem homLimit_le_subgroup_card (a : FinitePGroupCode p → ℝ)
    (ha : ∀ C, a C ≤ 1) (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : IsAddPGroup p G) :
    homLimit a G hG ≤ (Nat.card (AddSubgroup G) : ℝ) := by
  calc
    _ ≤ ∑ S : AddSubgroup G, (1 : ℝ) := Finset.sum_le_sum (fun S _ => ha _)
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem homTest_difference_tendsto_zero
    (M : ℕ → FiniteModel.{u} p) (N : ℕ → FiniteModel.{v} p)
    (hhom : ∀ C : FinitePGroupCode p, Tendsto (fun n => (M n).homMoment C.Carrier -
      (N n).homMoment C.Carrier) atTop (𝓝 0))
    {f : FinitePGroupCode p → ℝ} (hf : f ∈ homTests) :
    Tendsto (fun n => (M n).expectation f - (N n).expectation f) atTop (𝓝 0) := by
  change f ∈ Submodule.span ℝ (Set.range homCount) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨C, rfl⟩ := hf
    exact hhom C
  | zero => simpa only [FiniteModel.expectation, Pi.zero_apply,
      FiniteLaw.expect_const, sub_self] using tendsto_const_nhds
  | add f g _ _ hf hg =>
    convert hf.add hg using 1
    · funext n
      simp only [FiniteModel.expectation_add]
      ring
    · ring
  | smul c f _ hf =>
    convert hf.const_mul c using 1
    · funext n
      simp only [FiniteModel.expectation_smul]
      ring
    · ring

theorem eventually_rank_moment_le
    (M : ℕ → FiniteModel.{u} p) (a : FinitePGroupCode p → ℝ)
    (hM : ∀ C, Tendsto (fun n => (M n).surMoment C.Carrier) atTop (𝓝 (a C)))
    (ha : ∀ C, a C ≤ 1) (k : ℕ) :
    ∀ᶠ n in atTop, (M n).expectation (rankGrid ^ k) ≤
      2 * rankMomentBound (p : ℝ) k := by
  let E := Fin k → ZMod p
  have hE : IsAddPGroup p E := by
    apply IsAddPGroup.of_card (n := k)
    simp [E, Nat.card_eq_fintype_card]
  have heq (n : ℕ) : (M n).expectation (rankGrid ^ k) = (M n).homMoment E := by
    unfold FiniteModel.expectation FiniteModel.homMoment
    congr 1
    funext ω
    change ((p : ℝ) ^ primeRank (p := p) (M n |>.value ω).Carrier) ^ k =
      (Nat.card ((M n |>.value ω).Carrier →+ (Fin k → ZMod p)) : ℝ)
    rw [hom_elementary_card (p := p)]
    simp only [Nat.cast_pow]
  have hlim := homMoment_tendsto_of_surMoment M a hM E hE
  have hL : homLimit a E hE ≤ rankMomentBound (p : ℝ) k := by
    refine (homLimit_le_subgroup_card a ha E hE).trans ?_
    have h := elementary_subgroup_card_le p k
    dsimp [E, rankMomentBound]
    exact_mod_cast h
  have hb : 0 < rankMomentBound (p : ℝ) k := by
    unfold rankMomentBound
    have hp : 0 < p := (Fact.out : p.Prime).pos
    positivity
  have hev := (tendsto_order.mp hlim).2 (2 * rankMomentBound (p : ℝ) k)
    (by linarith)
  filter_upwards [hev] with n hn
  rw [heq]
  exact hn.le

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.eventually_rank_moment_le
