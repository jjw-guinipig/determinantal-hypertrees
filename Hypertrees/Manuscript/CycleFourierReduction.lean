import Hypertrees.Manuscript.FixedCycleIdentity
import Hypertrees.Manuscript.CycleEvaluation
import Hypertrees.CochainCoefficientSupport

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

variable {G : Type*} [AddCommGroup G]

/-- Pair a cochain with the full vector of increasing-edge coefficients. -/
def edgePairing {n : ℕ} (f : Cochain n G) : CycleLattice n →+ G where
  toFun z := ∑ e : Edge n, z.val e.val.1 e.val.2 • f e.val.1 e.val.2
  map_zero' := by simp
  map_add' x y := by
    change (∑ e : Edge n, (x.val e.val.1 e.val.2 + y.val e.val.1 e.val.2) • _) = _
    simp [add_zsmul, Finset.sum_add_distrib]

theorem edgePairing_triangle {n : ℕ} (f : Cochain n G) (t : Triangle n) :
    edgePairing f t.boundary = Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 := by
  change (∑ e : Edge n, CochainCoefficients.boundaryCoefficient t e • f e.val.1 e.val.2) = _
  simp only [CochainCoefficients.boundaryCoefficient_eq, sub_zsmul, add_zsmul,
    ite_smul, one_zsmul, zero_zsmul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have collapse (a : Edge n) :
      (∑ e : Edge n, if e = a then f e.val.1 e.val.2 else 0) = f a.val.1 a.val.2 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro e _ h
      simp [h]
    · simp
  rw [Finset.sum_neg_distrib, collapse, collapse, collapse]
  simp [Cochain.curl, CochainCoefficients.firstEdge, CochainCoefficients.lastEdge,
    CochainCoefficients.outerEdge, sub_eq_add_neg]

/-- The star-coordinate definition used for homology evaluates on the original
integral edge coefficients used in the rank hypothesis. -/
theorem edgePairing_eq_evaluate {n : ℕ} (f : Cochain (n+1) G) :
    edgePairing f = CycleLattice.evaluate f := by
  ext z
  rw [CycleLattice.star_expansion z, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_zsmul, map_zsmul]
  apply congrArg (fun a : G => CycleLattice.starCoordinates n z e • a)
  exact (edgePairing_triangle f (BoundaryModel.starTriangle e)).trans
    (CycleLattice.evaluate_star_triangle f e).symm

variable {I E : Type*} [Fintype I] [Fintype E]

def edgeCharacter [DecidableEq E] (B : I → E → ℤ) (χ : AddChar (I → G) ℂ) (e : E) :
    AddChar G ℂ :=
  χ.compAddMonoidHom ((integerEvaluation B G).comp (AddMonoidHom.single (fun _ : E => G) e))

theorem character_product [DecidableEq E] (B : I → E → ℤ) (χ : AddChar (I → G) ℂ)
    (x : E → G) : χ (integerEvaluation B G x) = ∏ e, edgeCharacter B χ e (x e) := by
  calc
    _ = χ (integerEvaluation B G (∑ e, Pi.single e (x e))) := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum]
      exact CharacterAssignment.apply_sum χ _ _

theorem cycle_character_product {n k : ℕ} (z : Fin k → CycleLattice (n+1))
    (χ : AddChar (Fin k → G) ℂ) (f : Cochain (n+1) G) :
    χ (fun i => CycleLattice.evaluate f (z i)) =
      ∏ e : Edge (n+1), edgeCharacter (fun i (t : Edge (n+1)) => (z i).val t.val.1 t.val.2)
        χ e (f e.val.1 e.val.2) := by
  rw [← edgePairing_eq_evaluate]
  exact character_product _ _ _

variable [Fintype G] {p d k : ℕ} [Fact p.Prime]

/-- The zero Fourier mode is the unmarked moment, also for a nonempty family. -/
theorem cycleFourierMass_zero_limit (hp : Odd p) (hG : IsAddPGroup p G)
    (z : Fin k → CycleLattice (d+1)) :
    Tendsto (fun m => cycleFourierMass
      (fun i => includeCycle (show d ≤ d+m by omega) (z i)) (0 : AddChar (Fin k → G) ℂ))
      atTop (𝓝 1) := by
  let ε : Fin 0 → CycleLattice (d+1) := Fin.elim0
  have he := killingMoment_empty hp ε G hG
  have hc := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp he
  apply (show Tendsto (fun m => (killingMoment p ε G m : ℂ)) atTop (𝓝 1) from by simpa [Function.comp_def] using hc).congr
  intro m
  simp [killingMoment_eq_descent_sum hG, cycleFourierMass, Complex.ofReal_sum]

/-- It suffices to cancel the explicit nontrivial Fourier sums of the actual
descent probabilities. The zero mode and every normalization are discharged. -/
theorem killingMoment_limit_of_cancellation (hp : Odd p) (hG : IsAddPGroup p G)
    (z : Fin k → CycleLattice (d+1))
    (hc : ∀ χ : AddChar (Fin k → G) ℂ, χ ≠ 0 → Tendsto (fun m => cycleFourierMass
      (fun i => includeCycle (show d ≤ d+m by omega) (z i)) χ) atTop (𝓝 0)) :
    Tendsto (killingMoment p z G) atTop (𝓝 (((Fintype.card G : ℝ)^k)⁻¹)) := by
  let F := fun (χ : AddChar (Fin k → G) ℂ) (m : ℕ) => cycleFourierMass
    (fun i => includeCycle (show d ≤ d+m by omega) (z i)) χ
  have hm (χ : AddChar (Fin k → G) ℂ) : Tendsto (F χ) atTop (𝓝 (if χ = 0 then 1 else 0)) := by
    by_cases hz : χ = 0
    · subst χ
      simpa [F] using cycleFourierMass_zero_limit hp hG z
    · simpa only [if_neg hz, F] using hc χ hz
  have hs : Tendsto (fun m => ∑ χ, F χ m) atTop (𝓝 1) := by
    simpa using tendsto_finsetSum Finset.univ (fun χ _ => hm χ)
  have hcast := hs.const_mul (Fintype.card (Fin k → G) : ℂ)⁻¹
  have he : Tendsto (fun m => (killingMoment p z G m : ℂ)) atTop
      (𝓝 (Fintype.card (Fin k → G) : ℂ)⁻¹) := by
    simpa only [F, ← killingMoment_fourier hG z, mul_one] using hcast
  have hreal : Tendsto (fun m => (killingMoment p z G m : ℂ)) atTop
      (𝓝 (↑((Fintype.card (Fin k → G) : ℝ)⁻¹) : ℂ)) := by
    simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using he
  have hre := (Complex.continuous_re.tendsto _).comp hreal
  simpa only [Function.comp_def,Complex.ofReal_re,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hre

end Hypertrees.Manuscript
