import Hypertrees.Manuscript.PlacementAverage

open scoped Classical BigOperators
noncomputable section

namespace Hypertrees.Manuscript

variable {d k n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def cycleEntries {r : ℕ} (z : Fin k → CycleLattice r) (i : Fin k) (e : Edge r) : ℤ :=
  (z i).val e.val.1 e.val.2

private theorem evaluation_single {r : ℕ} (B : Fin k → Edge r → ℤ)
    (e : Edge r) (g : G) (i : Fin k) :
    integerEvaluation B G (Pi.single e g) i = B i e • g := by
  change (∑ j, B i j • (Pi.single e g : Edge r → G) j) = _
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem edge_to_first (e : Edge (d+2)) :
    ∃ π : Equiv.Perm (Fin (d+2)), π e.val.1 = 0 ∧ π e.val.2 = (0 : Fin (d+1)).succ := by
  let σ := Equiv.swap e.val.1 0
  have ha : σ e.val.1 = 0 := Equiv.swap_apply_left _ _
  have hb : σ e.val.2 ≠ 0 := fun h => e.property.ne (σ.injective (ha.trans h.symm))
  let τ := Equiv.swap (σ e.val.2) (0 : Fin (d+1)).succ
  refine ⟨σ.trans τ, ?_, Equiv.swap_apply_left _ _⟩
  change τ (σ e.val.1) = 0
  rw [ha]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm (Fin.succ_ne_zero _))

/-- Relabeling the supporting simplex brings a nontrivial edge character
to (0,1), with the same integral coefficient in every column. -/
theorem distinguish_by_relabel {p : ℕ} [Fact p.Prime] (z : Fin k → CycleLattice (d+2))
    (hB : FullColumnRank (fun i e => (cycleEntries z i e : ZMod p)))
    (hG : IsAddPGroup p G) (χ : AddChar (Fin k → G) ℂ) (hχ : χ ≠ 0) :
    ∃ π : Equiv.Perm (Fin (d+2)), edgeCharacter
      (cycleEntries (fun i => permuteCycle π (z i))) χ (edge01 d) ≠ 0 := by
  obtain ⟨e,g,hne⟩ := nontrivial_evaluation_character (cycleEntries z) hB G hG χ hχ
  obtain ⟨π, ha, hb⟩ := edge_to_first e
  have h₀ : π.symm 0 = e.val.1 := by rw [← ha, π.symm_apply_apply]
  have h₁ : π.symm (0 : Fin (d+1)).succ = e.val.2 := by rw [← hb, π.symm_apply_apply]
  have hentry (i) : cycleEntries (fun j => permuteCycle π (z j)) i (edge01 d) = cycleEntries z i e := by
    change (z i).val (π.symm 0) (π.symm (0 : Fin (d+1)).succ) = _
    rw [h₀,h₁] <;> rfl
  refine ⟨π, fun hz => hne ?_⟩
  have he := DFunLike.congr_fun hz g
  change χ (integerEvaluation _ G (Pi.single (edge01 d) g)) = 1 at he
  have hv : integerEvaluation (cycleEntries (fun i => permuteCycle π (z i))) G
      (Pi.single (edge01 d) g) = integerEvaluation (cycleEntries z) G (Pi.single e g) := by
    funext i
    rw [evaluation_single, evaluation_single, hentry]
  convert (congrArg χ hv).symm.trans he using 4 <;> apply Subsingleton.elim

theorem fourierMass_source_relabel (h : d ≤ n) (π : Equiv.Perm (Fin (d+1)))
    (z : Fin k → CycleLattice (d+1)) (χ : AddChar (Fin k → G) ℂ) :
    cycleFourierMass (fun i => includeCycle h (permuteCycle π (z i))) χ =
      cycleFourierMass (fun i => includeCycle h (z i)) χ := by
  simp only [includeCycle_eq_placement, placeCycle_permute]
  have hbase : Function.Injective (basePlacement h) := fun i j he => Fin.ext (congrArg (fun v : Fin (n+1) => v.val) he)
  exact fourier_eq_of_placements z χ _ _ (hbase.comp π.injective) hbase

theorem placedTest_le_characterNorm (h : d+1 ≤ n) (z : Fin k → CycleLattice (d+2))
    (χ : AddChar (Fin k → G) ℂ) (hdist : edgeCharacter (cycleEntries z) χ (edge01 d) ≠ 0)
    (c : CochainClass (n+1) G) :
    ‖placedTest h z χ c‖ ≤ CochainClass.characterNorm c + 2 * (((d+2).choose 2 : ℝ) / (n+1 : ℕ)) := by
  induction c using Quotient.inductionOn with
  | h f =>
    have hprod (x : Fin (d+2) → Fin (n+1)) :
        χ (fun i => CochainClass.evaluate (CochainClass.mk f) (placeCycle x (z i))) =
          ∏ e, edgeCharacter (cycleEntries z) χ e (f (x e.val.1) (x e.val.2)) := by
      simp only [CochainClass.evaluate_mk, evaluate_placement]
      exact cycle_character_product z χ (pullCochain x f)
    change ‖placedTest h z χ (CochainClass.mk f)‖ ≤ _
    unfold placedTest
    simp_rw [hprod]
    exact injective_character_product_bound (Nat.succ_pos _) (by simpa using Nat.succ_le_succ h)
      f (edgeCharacter (cycleEntries z) χ) hdist

end Hypertrees.Manuscript
