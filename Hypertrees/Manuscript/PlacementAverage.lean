import Hypertrees.Manuscript.RelabelLaw
import Hypertrees.Manuscript.EdgePattern

open scoped Classical BigOperators
noncomputable section

namespace Hypertrees.Manuscript

variable {d n k : ℕ}

/-- Extend a bijection between two labeled vertex lists to a permutation
of the target. The final transposition fixes all previously matched vertices. -/
theorem match_placements {A : Type*} (r : ℕ) (x y : Fin r → A)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ π : Equiv.Perm A, ∀ i, π (x i) = y i := by
  classical
  induction r with
  | zero => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨π, hπ⟩ := ih (Fin.tail x) (Fin.tail y) (hx.comp (Fin.succ_injective _))
      (hy.comp (Fin.succ_injective _))
    refine ⟨π.trans (Equiv.swap (π (x 0)) (y 0)), ?_⟩
    intro i
    refine Fin.cases (by simp) (fun j => ?_) i
    change Equiv.swap (π (x 0)) (y 0) (π (x j.succ)) = y j.succ
    have h₁ : π (x j.succ) ≠ π (x 0) := fun h => Fin.succ_ne_zero j (hx (π.injective h))
    have h₂ : π (x j.succ) ≠ y 0 := fun h =>
      Fin.succ_ne_zero j (hy ((hπ j).symm.trans h))
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    exact hπ j

private def placeCochain {N : ℕ} (x : Fin (d+1) → Fin N) : Cochain (d+1) (CycleLattice N) where
  val i j := CycleLattice.triangle (x 0) (x i) (x j)
  diagonal i := CycleLattice.triangle_zero_right _ _
  skew i j := CycleLattice.triangle_swap_right _ _ _

def placeHom {N : ℕ} (x : Fin (d+1) → Fin N) : CycleLattice (d+1) →+ CycleLattice N :=
  CycleLattice.evaluate (placeCochain x)

@[simp] theorem placeHom_triangle {N : ℕ} (x : Fin (d+1) → Fin N) (a b c : Fin (d+1)) :
    placeHom x (CycleLattice.triangle a b c) = CycleLattice.triangle (x a) (x b) (x c) := by
  rw [placeHom, CycleLattice.evaluate_triangle]
  exact (CycleLattice.triangle_anchor_identity (x 0) (x a) (x b) (x c)).symm

theorem placeHom_eq {N : ℕ} (x : Fin (d+1) → Fin N) (z : CycleLattice (d+1)) :
    placeHom x z = placeCycle x z := by
  conv_lhs => rw [CycleLattice.star_expansion z]
  simp only [placeCycle, map_sum, map_zsmul, placeHom_triangle]

theorem placeCycle_permute {N : ℕ} (x : Fin (d+1) → Fin N) (π : Equiv.Perm (Fin (d+1)))
    (z : CycleLattice (d+1)) :
    placeCycle x (permuteCycle π z) = placeCycle (x ∘ π) z := by
  rw [← placeHom_eq]
  conv_lhs => rw [CycleLattice.star_expansion z]
  simp only [map_sum, map_zsmul, permuteCycle_triangle, placeHom_triangle, placeCycle, Function.comp_apply]

def pullCochain {G : Type*} [AddCommGroup G] {D N : ℕ} (x : Fin D → Fin N)
    (f : Cochain N G) : Cochain D G where
  val i j := f (x i) (x j)
  diagonal i := f.diagonal _
  skew i j := f.skew _ _

theorem evaluate_placement {G : Type*} [AddCommGroup G] (f : Cochain (n+1) G)
    (x : Fin (d+1) → Fin (n+1)) (z : CycleLattice (d+1)) :
    CycleLattice.evaluate f (placeCycle x z) = CycleLattice.evaluate (pullCochain x f) z := by
  conv_rhs => rw [CycleLattice.star_expansion z]
  simp only [placeCycle, map_sum, map_zsmul, CycleLattice.evaluate_triangle] <;> rfl

def basePlacement (h : d ≤ n) : Fin (d+1) → Fin (n+1) := Fin.castLE (Nat.succ_le_succ h)

theorem includeCycle_eq_placement (h : d ≤ n) (z : CycleLattice (d+1)) :
    includeCycle h z = placeCycle (basePlacement h) z := rfl

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem fourier_eq_of_placements (z : Fin k → CycleLattice (d+1))
    (χ : AddChar (Fin k → G) ℂ) (x y : Fin (d+1) → Fin (n+1))
    (hx : Function.Injective x) (hy : Function.Injective y) :
    cycleFourierMass (fun i => placeCycle x (z i)) χ =
      cycleFourierMass (fun i => placeCycle y (z i)) χ := by
  obtain ⟨π, hπ⟩ := match_placements _ x y hx hy
  have he : π ∘ x = y := funext hπ
  have h := cycleFourierMass_relabel π (fun i => placeCycle x (z i)) χ
  simpa only [permute_placeCycle, he] using h.symm

def placedTest (h : d ≤ n) (z : Fin k → CycleLattice (d+1)) (χ : AddChar (Fin k → G) ℂ)
    (c : CochainClass (n+1) G) : ℂ :=
  complexMean (FiniteLaw.withoutReplacement (d+1) (α := Fin (n+1)) (by simpa using Nat.succ_le_succ h))
    (fun x => χ (fun i => CochainClass.evaluate c (placeCycle x (z i))))

/-- The unaveraged sum for the input simplex equals the weighted sum of
injective-placement averages. No invariance of a chosen cochain representative
or of the regularity cutoff is required. -/
theorem fourierMass_eq_placementAverage (h : d ≤ n) (z : Fin k → CycleLattice (d+1))
    (χ : AddChar (Fin k → G) ℂ) :
    cycleFourierMass (fun i => includeCycle h (z i)) χ =
      ∑ c : SurjectiveClass n G, (CochainMoments.descentProbability (BoundaryModel.law n) c.val : ℂ) *
        placedTest h z χ c.val := by
  let ν := FiniteLaw.withoutReplacement (α := Fin (n+1)) (d+1) (by simpa using Nat.succ_le_succ h)
  let F := fun x : Fin (d+1) → Fin (n+1) => cycleFourierMass (fun i => placeCycle x (z i)) χ
  let b := basePlacement h
  have hb : Function.Injective b := fun i j he => Fin.ext (congrArg (fun v : Fin (n+1) => v.val) he)
  change F b = _
  calc
    F b = ∑ x, (ν x : ℂ) * F b := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, ν.total]; simp
    _ = ∑ x, (ν x : ℂ) * F x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Function.Injective x
      · rw [show F b = F x from fourier_eq_of_placements z χ b x hb hx]
      · simp [ν, FiniteLaw.withoutReplacement_apply, hx]
    _ = _ := by
      unfold F cycleFourierMass placedTest complexMean
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem norm_placedTest_le_one (h : d ≤ n) (z : Fin k → CycleLattice (d+1))
    (χ : AddChar (Fin k → G) ℂ) (c : CochainClass (n+1) G) : ‖placedTest h z χ c‖ ≤ 1 := by
  unfold placedTest complexMean
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (FiniteLaw.nonneg _ _), FiniteLaw.total, le_refl]

end Hypertrees.Manuscript
