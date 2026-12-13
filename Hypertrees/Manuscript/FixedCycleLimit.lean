import Hypertrees.Manuscript.DistinguishedEdge
import Hypertrees.Manuscript.GraphonCutRegularMass

open scoped Classical BigOperators Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

open CochainConcentration

variable {p n k d : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Fintype G]

private def allWeight (c : SurjectiveClass n G) : ℝ :=
  CochainMoments.descentProbability (BoundaryModel.law n) c.val

private theorem allWeight_sum_limit (hp : Odd p) (hG : IsAddPGroup p G) :
    Tendsto (fun n => ∑ c : SurjectiveClass n G, allWeight c) atTop (𝓝 1) := by
  let z : Fin 0 → CycleLattice (0+1) := Fin.elim0
  have h := killingMoment_empty hp z G hG
  apply h.congr
  intro n
  rw [killingMoment_eq_descent_sum hG]
  simp [allWeight, Nat.zero_add]
  exact congrArg (fun N : ℕ => ∑ c : SurjectiveClass N G,
    CochainMoments.descentProbability (BoundaryModel.law N) c.val) (Nat.zero_add n)

private theorem small_far_bound (h : d+1 ≤ n) (z : Fin k → CycleLattice (d+2))
    (χ : AddChar (Fin k → G) ℂ) (hχ : edgeCharacter (cycleEntries z) χ (edge01 d) ≠ 0)
    (ρ η : ℝ) (hη : 0 ≤ η) :
    ‖cycleFourierMass (fun i => includeCycle h (z i)) χ‖ ≤
      (η + 2 * (((d+2).choose 2 : ℝ) / (n+1 : ℕ))) *
        (∑ c : SurjectiveClass n G, regularWeight p ρ n c) +
      (∑ c : SurjectiveClass n G, if η ≤ CochainClass.characterNorm c.val then regularWeight p ρ n c else 0) +
      ∑ c : SurjectiveClass n G, exceptionalWeight p ρ n c := by
  let b : ℝ := 2 * (((d+2).choose 2 : ℝ) / (n+1 : ℕ))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  rw [fourierMass_eq_placementAverage]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  let r := regularWeight p ρ n c
  let s := exceptionalWeight p ρ n c
  have hr : 0 ≤ r := regularWeight_nonneg _ _ _ _
  have hs : 0 ≤ s := exceptionalWeight_nonneg _ _ _ _
  have hw : 0 ≤ CochainMoments.descentProbability (BoundaryModel.law n) c.val :=
    (BoundaryModel.law n).prob_nonneg (fun Y => Y ⊆ c.val.allowedTriangles)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, ← regular_add_exceptional p ρ]
  let a := ‖placedTest h z χ c.val‖
  have hone : a ≤ 1 := norm_placedTest_le_one h z χ c.val
  change (r+s)*a ≤ (η+b)*r + (if η ≤ CochainClass.characterNorm c.val then r else 0) + s
  have hsa : s*a ≤ s := mul_le_of_le_one_right hs hone
  by_cases hfar : η ≤ CochainClass.characterNorm c.val
  · rw [if_pos hfar, add_mul]
    linarith [mul_le_of_le_one_right hr hone, mul_nonneg (add_nonneg hη hb) hr]
  · have ha : a ≤ η+b := (placedTest_le_characterNorm h z χ hχ c.val).trans
        (add_le_add (le_of_lt (lt_of_not_ge hfar)) (le_refl b))
    rw [if_neg hfar, add_zero, add_mul]
    linarith [mul_le_mul_of_nonneg_right ha hr, mul_comm a r]

private theorem fourier_limit_distinguished (hp : Odd p) (hG : IsAddPGroup p G)
    [Nontrivial G] (z : Fin k → CycleLattice (d+2)) (χ : AddChar (Fin k → G) ℂ)
    (hχ : edgeCharacter (cycleEntries z) χ (edge01 d) ≠ 0) :
    Tendsto (fun m => cycleFourierMass (fun i => includeCycle (show d+1 ≤ d+1+m by omega) (z i)) χ)
      atTop (𝓝 0) := by
  let N := fun m => d+1+m
  have hi : Tendsto N atTop atTop := tendsto_atTop.2 (fun b =>
    Filter.eventually_atTop.mpr ⟨b, fun m hm => by dsimp [N]; omega⟩)
  let ρ : ℝ := 1/8
  have hρ : 0 < ρ := by norm_num [ρ]
  let R := fun m => ∑ c : SurjectiveClass (N m) G, regularWeight p ρ (N m) c
  let S := fun m => ∑ c : SurjectiveClass (N m) G, exceptionalWeight p ρ (N m) c
  have hR : Tendsto R atTop (𝓝 1) :=
    (Graphon.regularWeight_mass_tendsto_one_via_cut_laplace
      hG hρ (le_refl _) (Fintype.one_lt_card (α := G))).comp hi
  have hS : Tendsto S atTop (𝓝 0) := by
    have he (m) : S m = (∑ c : SurjectiveClass (N m) G, allWeight c) - R m := by
      apply eq_sub_of_add_eq
      change (∑ c : SurjectiveClass (N m) G, exceptionalWeight p ρ _ c) +
        (∑ c : SurjectiveClass (N m) G, regularWeight p ρ _ c) = _
      rw [add_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun c _ => regular_add_exceptional p ρ _ c)
    have ht : Tendsto (fun m => (∑ c : SurjectiveClass (N m) G, allWeight c) - R m) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self] using ((allWeight_sum_limit hp hG).comp hi).sub hR
    exact ht.congr (fun m => (he m).symm)
  let err := fun m => 2 * (((d+2).choose 2 : ℝ) / (N m + 1 : ℕ))
  have herr : Tendsto err atTop (𝓝 0) := by
    have hh := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hi).const_mul
      (2 * ((d+2).choose 2 : ℝ))
    simpa [err, Function.comp_def, div_eq_mul_inv, mul_assoc] using hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let F := fun m => ∑ c : SurjectiveClass (N m) G,
    if η ≤ CochainClass.characterNorm c.val then regularWeight p ρ (N m) c else 0
  have hF : Tendsto F atTop (𝓝 0) :=
    (Graphon.regularWeight_far_tendsto_zero_via_cut_laplace hG hρ hη).comp hi
  have hu : Tendsto (fun m => (η + err m) * R m + F m + S m) atTop (𝓝 η) := by
    simpa using ((((tendsto_const_nhds (x := η)).add herr).mul hR).add hF).add hS
  filter_upwards [(tendsto_order.mp hu).2 ε (by dsimp [η]; linarith)] with m hm
  rw [dist_zero_right]
  exact (small_far_bound (p := p) (show d+1 ≤ N m by dsimp [N]; omega) z χ hχ ρ η hη.le).trans_lt hm

/-- Proposition 3.1 for every fixed finite family of integral cycles whose
increasing-edge coefficient columns are independent modulo the odd prime p. -/
theorem fixed_cycle_limit (hp : Odd p) (z : Fin k → CycleLattice (d+1))
    (hB : FullColumnRank (fun i e => (cycleEntries z i e : ZMod p))) (hG : IsAddPGroup p G) :
    Tendsto (killingMoment p z G) atTop (𝓝 ((Fintype.card G : ℝ)^k)⁻¹) := by
  apply killingMoment_limit_of_cancellation hp hG z
  intro χ hχ
  rcases subsingleton_or_nontrivial G with h | h
  · letI := h
    exfalso
    apply hχ
    ext y
    rw [Subsingleton.elim y (0 : Fin k → G)]
    simp
  · letI := h
    cases d with
    | zero =>
      obtain ⟨e, _, _⟩ := nontrivial_evaluation_character (cycleEntries z) hB G hG χ hχ
      have h₁ := e.val.1.isLt
      have h₂ := e.val.2.isLt
      have hlt : e.val.1.val < e.val.2.val := e.property
      omega
    | succ d =>
      obtain ⟨π,hdist⟩ := distinguish_by_relabel z hB hG χ hχ
      apply (fourier_limit_distinguished hp hG (fun i => permuteCycle π (z i)) χ hdist).congr
      intro m
      exact fourierMass_source_relabel _ π z χ

theorem fixedCycleMoments (p : ℕ) [Fact p.Prime] : FixedCycleMoments p :=
  fun hp _ _ z hB _ _ _ hG => fixed_cycle_limit hp z hB hG

end Hypertrees.Manuscript
