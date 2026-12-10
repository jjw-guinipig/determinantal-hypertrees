import Hypertrees.Manuscript.FixedCycles
import Hypertrees.PGroupSeparation
import Hypertrees.CharacterAssignment

open scoped BigOperators Classical
noncomputable section
namespace Hypertrees.Manuscript

variable {I E : Type*} [Fintype I] [Fintype E]

/-- Simultaneous evaluation of edge labels on integral cycle columns. -/
def integerEvaluation (B : I → E → ℤ) (G : Type*) [AddCommGroup G] : (E → G) →+ (I → G) where
  toFun x i := ∑ e, B i e • x e
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [zsmul_add, Finset.sum_add_distrib]

/-- Independence modulo p is sufficient for evaluation onto every finite abelian p-group.
A proper image would have a residue-field character vanishing on it. Evaluating that
character on one edge labelled by g gives a relation between the columns mod p.
Varying g kills the character on every coordinate summand of the target. -/
theorem integerEvaluation_surjective {p : ℕ} [Fact p.Prime]
    (B : I → E → ℤ) (hB : FullColumnRank (fun i e => (B i e : ZMod p)))
    (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G) :
    Function.Surjective (integerEvaluation B G) := by
  obtain ⟨a, ha⟩ := PGroupMoment.exists_killed G hG
  have hpI : IsAddPGroup p (I → G) := fun y =>
    ⟨a, funext fun i => ha (y i)⟩
  apply (surjective_iff_detected_by_zmod hpI _).mpr
  intro π hπ hz
  let ψ (i : I) : G →+ ZMod p := π.comp (AddMonoidHom.single (fun _ : I => G) i)
  have hsum (y : I → G) : π y = ∑ i, ψ i (y i) := by
    change π y = ∑ i, π (Pi.single i (y i))
    rw [← map_sum, Finset.univ_sum_single]
  have hcoeff (g : G) : (fun i => ψ i g) = 0 := by
    apply hB
    intro e
    have hz' : π (integerEvaluation B G (Pi.single e g)) = 0 :=
      DFunLike.congr_fun hz (Pi.single e g)
    rw [hsum] at hz'
    have hcol (i : I) : integerEvaluation B G (Pi.single e g) i = B i e • g := by
      change (∑ j, B i j • (Pi.single e g : E → G) j) = _
      rw [Finset.sum_eq_single e]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    simpa only [hcol, map_zsmul, zsmul_eq_mul, mul_comm] using hz'
  have hzero (y : I → G) : π y = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero (fun i _ => congrFun (hcoeff (y i)) i)
  obtain ⟨y, hy⟩ := hπ 1
  exact one_ne_zero (hy.symm.trans (hzero y))

/-- A nontrivial target character stays nontrivial on the edge-label group. -/
theorem nontrivial_evaluation_character {p : ℕ} [Fact p.Prime] (B : I → E → ℤ)
    (hB : FullColumnRank (fun i e => (B i e : ZMod p)))
    (G : Type*) [AddCommGroup G] [Fintype G] (hG : IsAddPGroup p G)
    (χ : AddChar (I → G) ℂ) (hχ : χ ≠ 0) :
    ∃ (e : E) (g : G), χ (integerEvaluation B G (Pi.single e g)) ≠ 1 := by
  classical
  by_contra h
  push_neg at h
  apply hχ
  ext y
  obtain ⟨x, rfl⟩ := integerEvaluation_surjective B hB G hG y
  calc
    χ (integerEvaluation B G x) =
      χ (integerEvaluation B G (∑ e, Pi.single e (x e))) :=
        congrArg (fun z => χ (integerEvaluation B G z)) (Finset.univ_sum_single x).symm
    _ = ∏ e, χ (integerEvaluation B G (Pi.single e (x e))) := by
      rw [map_sum]
      exact CharacterAssignment.apply_sum χ _ _
    _ = 1 := by simp only [h, Finset.prod_const_one]
    _ = (0 : AddChar (I → G) ℂ) (integerEvaluation B G x) := by simp

end Hypertrees.Manuscript
