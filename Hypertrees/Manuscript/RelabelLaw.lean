import Hypertrees.Manuscript.VertexRelabel

open scoped Classical BigOperators
noncomputable section

namespace Hypertrees.Manuscript

variable {n : ℕ}

private def starAction (π : Equiv.Perm (Fin (n+1))) : (Edge n → ℤ) ≃+ (Edge n → ℤ) :=
  ((CycleLattice.starCoordinates n).symm.trans (cyclePerm π)).trans (CycleLattice.starCoordinates n)

/-- Matrix columns are the images of the coordinate units under a change of anchor. -/
private def starMatrix (π : Equiv.Perm (Fin (n+1))) : Matrix (Edge n) (Edge n) ℤ :=
  fun i j => starAction π (Pi.single j 1) i

private theorem starMatrix_action (π : Equiv.Perm (Fin (n+1))) (x : Edge n → ℤ) (i : Edge n) :
    (starMatrix π).mulVec x i = starAction π x i := by
  classical
  have single (j : Edge n) : Pi.single j (x j) = x j • (Pi.single j 1 : Edge n → ℤ) := by
    funext k
    by_cases h : k = j <;> simp [Pi.single_apply, h, zsmul_eq_mul]
  conv_rhs => rw [← Finset.univ_sum_single x]
  simp_rw [single, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- The new ordered minor differs by the common integral automorphism of
the row lattice and one orientation sign per selected column. -/
private theorem integerMinor_relabel (π : Equiv.Perm (Fin (n+1))) (a : Edge n → Triangle (n+1)) :
    (BoundaryModel.integerMatrix n).submatrix id (facePerm π ∘ a) =
      (starMatrix π * (BoundaryModel.integerMatrix n).submatrix id a) *
        Matrix.diagonal (fun j => orientationSign π (a j)) := by
  ext i j
  rw [Matrix.mul_diagonal]
  let v := CycleLattice.starCoordinates n (a j).boundary
  change CycleLattice.starCoordinates n (facePerm π (a j)).boundary i =
    (starMatrix π).mulVec v i * orientationSign π (a j)
  rw [facePerm_boundary, map_zsmul, Pi.smul_apply, zsmul_eq_mul, starMatrix_action]
  simp [starAction, v, cyclePerm, mul_comm]

private theorem weight_relabel_factor (π : Equiv.Perm (Fin (n+1))) (a : Edge n → Triangle (n+1)) :
    Determinantal.weight (BoundaryModel.matrix n) (facePerm π ∘ a) =
      ((starMatrix π).det : ℝ)^2 * Determinantal.weight (BoundaryModel.matrix n) a := by
  have hs : (∏ i, orientationSign π (a i))^2 = 1 := by
    have h (S : Finset (Edge n)) : (∏ i ∈ S, orientationSign π (a i))^2 = 1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.prod_insert hi, mul_pow, ih, mul_one]
        unfold orientationSign
        split_ifs <;> norm_num
    exact h Finset.univ
  unfold Determinantal.weight
  rw [BoundaryModel.det_integerMatrix_cast, BoundaryModel.det_integerMatrix_cast, integerMinor_relabel,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hreal : ((∏ i, orientationSign π (a i) : ℤ) : ℝ)^2 = 1 := by exact_mod_cast hs
  push_cast
  push_cast at hreal
  simp only [mul_pow, hreal, mul_one]

/-- All ordered minors acquire the same squared row factor. Summing over
their permutation proves the factor is one, since their total mass is positive. -/
theorem ordered_weight_relabel (π : Equiv.Perm (Fin (n+1))) (a : Edge n → Triangle (n+1)) :
    Determinantal.weight (BoundaryModel.matrix n) (facePerm π ∘ a) =
      Determinantal.weight (BoundaryModel.matrix n) a := by
  let E := Equiv.arrowCongr (Equiv.refl (Edge n)) (facePerm π)
  let W := Determinantal.weight (BoundaryModel.matrix n)
  have hsum : (∑ b, W (facePerm π ∘ b)) = ∑ b, W b := E.sum_comp W
  have hfac (b) : W (facePerm π ∘ b) = ((starMatrix π).det : ℝ)^2 * W b :=
    weight_relabel_factor π b
  simp_rw [hfac] at hsum
  rw [← Finset.mul_sum] at hsum
  have hpos : 0 < ∑ b, W b := Determinantal.sum_weight_pos _ (BoundaryModel.gram_det_pos n)
  have hone : ((starMatrix π).det : ℝ)^2 = 1 := by
    apply mul_right_cancel₀ hpos.ne'
    simpa only [one_mul] using hsum
  rw [weight_relabel_factor, hone, one_mul]

/-- The map on cochain classes is defined on the integral cycle lattice. -/
def classPerm {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin (n+1))) :
    Equiv.Perm (CochainClass (n+1) G) :=
  let e := CochainClass.homEquiv n G
  let pre : Equiv.Perm (CycleLattice (n+1) →+ G) :=
    { toFun := fun φ => φ.comp (permuteCycle π.symm)
      invFun := fun φ => φ.comp (permuteCycle π)
      left_inv := fun φ => by ext z; exact congrArg φ (permuteCycle_inverse π z)
      right_inv := fun φ => by ext z; exact congrArg φ (permuteCycle_inverse π.symm z) }
  (e.trans pre).trans e.symm

@[simp] theorem evaluate_classPerm {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin (n+1)))
    (c : CochainClass (n+1) G) (z : CycleLattice (n+1)) :
    CochainClass.evaluate (classPerm π c) z = CochainClass.evaluate c (permuteCycle π.symm z) := by
  change ((CochainClass.homEquiv n G) ((CochainClass.homEquiv n G).symm _)) z = _
  rw [Equiv.apply_symm_apply] <;> rfl

def surjectiveClassPerm {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin (n+1))) :
    Equiv.Perm (SurjectiveClass n G) := (classPerm π).subtypeEquiv (by
  intro c
  constructor
  · intro h g
    obtain ⟨z, hz⟩ := h g
    exact ⟨permuteCycle π z, by simpa only [evaluate_classPerm, permuteCycle_inverse] using hz⟩
  · intro h g
    obtain ⟨z, hz⟩ := h g
    exact ⟨permuteCycle π.symm z, (evaluate_classPerm π c z).symm.trans hz⟩)

theorem allowed_face_relabel {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin (n+1)))
    (c : CochainClass (n+1) G) (t : Triangle (n+1)) :
    facePerm π t ∈ (classPerm π c).allowedTriangles ↔ t ∈ c.allowedTriangles := by
  rw [CochainClass.mem_allowedTriangles, CochainClass.mem_allowedTriangles, evaluate_classPerm,
    facePerm_boundary, map_zsmul, permuteCycle_inverse, map_zsmul]
  unfold orientationSign
  split_ifs <;> simp

/-- Exact invariance of the determinant containment weight for each actual
cochain class, before imposing regularity or taking any limits. -/
theorem descentWeight_relabel {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Equiv.Perm (Fin (n+1))) (c : CochainClass (n+1) G) :
    CochainMoments.descentProbability (BoundaryModel.law n) (classPerm π c) =
      CochainMoments.descentProbability (BoundaryModel.law n) c := by
  let E := Equiv.arrowCongr (Equiv.refl (Edge n)) (facePerm π)
  let μ := Determinantal.law (BoundaryModel.matrix n) (BoundaryModel.gram_det_pos n)
  unfold CochainMoments.descentProbability BoundaryModel.law Determinantal.subsetLaw
  rw [FiniteLaw.prob_map, FiniteLaw.prob_map]
  unfold FiniteLaw.prob
  conv_lhs => rw [← Equiv.sum_comp E _]
  apply Finset.sum_congr rfl
  intro a _
  have hsel : Determinantal.selectedColumns (E a) ⊆ (classPerm π c).allowedTriangles ↔
      Determinantal.selectedColumns a ⊆ c.allowedTriangles := by
    change Determinantal.selectedColumns (facePerm π ∘ a) ⊆ _ ↔ _
    simp only [Determinantal.selectedColumns_subset_iff, Function.comp_apply, allowed_face_relabel]
  by_cases ha : Determinantal.selectedColumns a ⊆ c.allowedTriangles
  · simp only [if_pos ha, if_pos (hsel.mpr ha)]
    change μ (facePerm π ∘ a) = μ a
    simp only [μ, Determinantal.law_apply, ordered_weight_relabel]
  · simp only [if_neg ha, if_neg (mt hsel.mp ha)]

theorem cycleFourierMass_relabel {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    (π : Equiv.Perm (Fin (n+1))) (z : Fin k → CycleLattice (n+1)) (χ : AddChar (Fin k → G) ℂ) :
    cycleFourierMass (fun i => permuteCycle π (z i)) χ = cycleFourierMass z χ := by
  unfold cycleFourierMass
  let F := fun c : SurjectiveClass n G =>
    (CochainMoments.descentProbability (BoundaryModel.law n) c.val : ℂ) *
      χ (fun i => CochainClass.evaluate c.val (permuteCycle π (z i)))
  change (∑ c, F c) = _
  rw [← Equiv.sum_comp (surjectiveClassPerm (G := G) π) F]
  apply Finset.sum_congr rfl
  intro c _
  change (CochainMoments.descentProbability _ (classPerm π c.val) : ℂ) *
    χ (fun i => CochainClass.evaluate (classPerm π c.val) (permuteCycle π (z i))) = _
  simp only [descentWeight_relabel, evaluate_classPerm, permuteCycle_inverse]

end Hypertrees.Manuscript
