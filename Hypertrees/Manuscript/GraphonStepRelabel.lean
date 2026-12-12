import Hypertrees.Manuscript.GraphonStepDensity
import Mathlib.MeasureTheory.Group.Measure

/-!
# Actual interval relabelings of equal cells

A permutation of the finite vertex set is realized by translations on the
half-open equal cells, with the endpoint `1` fixed. The resulting map is an
actual invertible measurable Lebesgue-preserving map of the unit interval.
-/

open MeasureTheory Set
open scoped Classical ENNReal BigOperators unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.Step

variable {n : ℕ} [NeZero n]

def permuteReal (pmt : Equiv.Perm (Fin n)) (x : I) : ℝ :=
  if x = 1 then 1 else
    (x : ℝ) + ((pmt (cell n x) : ℝ) - (cell n x : ℝ)) / n

theorem permuteReal_cell_bounds (pmt : Equiv.Perm (Fin n)) {x : I} (hx : x ≠ 1) :
    (pmt (cell n x) : ℝ)/(n : ℝ) ≤ permuteReal pmt x ∧
      permuteReal pmt x < ((pmt (cell n x) : ℝ)+1)/(n : ℝ) := by
  have hxlt : (x : ℝ) < 1 := lt_of_le_of_ne x.property.2 (fun h => hx (Subtype.ext h))
  have hb := (cell_eq_iff_of_lt_one x hxlt (cell n x)).mp rfl
  change (cell n x : ℝ)/(n : ℝ) ≤ (x : ℝ) ∧
    (x : ℝ) < ((cell n x : ℝ)+1)/(n : ℝ) at hb
  simp only [permuteReal, ite_eq_right hx]
  simp only [sub_div, add_div] at hb ⊢
  constructor <;> linarith

theorem permuteReal_mem (pmt : Equiv.Perm (Fin n)) (x : I) :
    permuteReal pmt x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x = 1
  · simp [permuteReal, hx]
  · have hb := permuteReal_cell_bounds pmt hx
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    constructor
    · exact (div_nonneg (by positivity) hn.le).trans hb.1
    · apply hb.2.le.trans
      apply (div_le_one hn).mpr
      exact_mod_cast (pmt (cell n x)).isLt

def permute (pmt : Equiv.Perm (Fin n)) (x : I) : I :=
  ⟨permuteReal pmt x, permuteReal_mem pmt x⟩

@[simp] theorem permute_one (pmt : Equiv.Perm (Fin n)) : permute pmt 1 = 1 := by
  apply Subtype.ext
  simp [permute, permuteReal]

theorem permute_lt_one (pmt : Equiv.Perm (Fin n)) {x : I} (hx : x ≠ 1) :
    (permute pmt x : ℝ) < 1 := by
  have hb := (permuteReal_cell_bounds pmt hx).2
  apply hb.trans_le
  apply (div_le_one (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))).mpr
  exact_mod_cast (pmt (cell n x)).isLt

theorem permute_ne_one (pmt : Equiv.Perm (Fin n)) {x : I} (hx : x ≠ 1) :
    permute pmt x ≠ 1 := by
  intro h
  have hh := permute_lt_one pmt hx
  simp [h] at hh

theorem cell_permute (pmt : Equiv.Perm (Fin n)) {x : I} (hx : x ≠ 1) :
    cell n (permute pmt x) = pmt (cell n x) := by
  apply (cell_eq_iff_of_lt_one (permute pmt x) (permute_lt_one pmt hx) _).mpr
  exact permuteReal_cell_bounds pmt hx

theorem permute_measurable (pmt : Equiv.Perm (Fin n)) : Measurable (permute pmt) := by
  apply Measurable.subtype_mk
  apply Measurable.ite (measurableSet_singleton (1 : I)) measurable_const
  exact measurable_subtype_coe.add
    (((measurable_of_countable (fun i : Fin n => (pmt i : ℝ)-(i : ℝ))).comp
      (cell_measurable n)).div_const n)

theorem permute_symm_apply (pmt : Equiv.Perm (Fin n)) (x : I) :
    permute pmt.symm (permute pmt x) = x := by
  by_cases hx : x = 1
  · simp [hx]
  · have hy := permute_ne_one pmt hx
    have hc := cell_permute pmt hx
    apply Subtype.ext
    change permuteReal pmt.symm (permute pmt x) = (x : ℝ)
    rw [permuteReal, ite_eq_right hy, hc, Equiv.symm_apply_apply]
    change permuteReal pmt x + ((cell n x : ℝ)-(pmt (cell n x) : ℝ))/(n : ℝ) = _
    rw [permuteReal, ite_eq_right hx]
    ring

/-- The measurable interval equivalence realizing a finite permutation. -/
def permuteEquiv (pmt : Equiv.Perm (Fin n)) : I ≃ᵐ I where
  toFun := permute pmt
  invFun := permute pmt.symm
  left_inv := permute_symm_apply pmt
  right_inv := by
    intro x
    simpa only [Equiv.symm_symm] using permute_symm_apply pmt.symm x
  measurable_toFun := permute_measurable pmt
  measurable_invFun := permute_measurable pmt.symm

theorem ne_one_of_mem_openCell {x : I} {i : Fin n}
    (hx : x ∈ Ico (leftEndpoint i) (rightEndpoint i)) : x ≠ 1 := by
  have hx' : (x : ℝ) < (rightEndpoint i : ℝ) := hx.2
  have hh : (x : ℝ) < 1 := hx'.trans_le (rightEndpoint i).property.2
  intro h
  simp [h] at hh

theorem cell_eq_of_mem_openCell {x : I} {i : Fin n}
    (hx : x ∈ Ico (leftEndpoint i) (rightEndpoint i)) : cell n x = i := by
  have hx' : (x : ℝ) < (rightEndpoint i : ℝ) := hx.2
  exact (cell_eq_iff_of_lt_one x (hx'.trans_le (rightEndpoint i).property.2) i).mpr hx

theorem permute_coe_of_mem_openCell (pmt : Equiv.Perm (Fin n)) {x : I} {i : Fin n}
    (hx : x ∈ Ico (leftEndpoint i) (rightEndpoint i)) :
    (permute pmt x : ℝ) = (x : ℝ) + ((pmt i : ℝ)-(i : ℝ))/(n : ℝ) := by
  change permuteReal pmt x = _
  rw [permuteReal, ite_eq_right (ne_one_of_mem_openCell hx), cell_eq_of_mem_openCell hx]

theorem permute_mem_openCell (pmt : Equiv.Perm (Fin n)) {x : I} {i : Fin n}
    (hx : x ∈ Ico (leftEndpoint i) (rightEndpoint i)) :
    permute pmt x ∈ Ico (leftEndpoint (pmt i)) (rightEndpoint (pmt i)) := by
  apply (cell_eq_iff_of_lt_one (permute pmt x)
    (permute_lt_one pmt (ne_one_of_mem_openCell hx)) _).mp
  rw [cell_permute pmt (ne_one_of_mem_openCell hx), cell_eq_of_mem_openCell hx]

theorem permuteEquiv_image_openCell (pmt : Equiv.Perm (Fin n)) (i : Fin n) :
    permuteEquiv pmt '' Ico (leftEndpoint i) (rightEndpoint i) =
      Ico (leftEndpoint (pmt i)) (rightEndpoint (pmt i)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact permute_mem_openCell pmt hx
  · intro hy
    refine ⟨permute pmt.symm y, ?_, ?_⟩
    · simpa only [Equiv.symm_apply_apply] using permute_mem_openCell pmt.symm hy
    · simpa only [permuteEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Equiv.symm_symm] using permute_symm_apply pmt.symm y

private theorem volume_add_image (c : ℝ) (A : Set ℝ) :
    volume ((fun x : ℝ => x+c) '' A) = volume A := by
  have hm : MeasurePreserving (MeasurableEquiv.addRight c) volume volume :=
    measurePreserving_add_right volume c
  have h := hm.measure_preimage_equiv (MeasurableEquiv.addRight c '' A)
  rw [Set.preimage_image_eq A (MeasurableEquiv.addRight c).injective] at h
  exact h.symm

theorem volume_openCell_preimage (pmt : Equiv.Perm (Fin n)) (i : Fin n) (S : Set I) :
    volume (Ico (leftEndpoint i) (rightEndpoint i) ∩ permuteEquiv pmt ⁻¹' S) =
      volume (Ico (leftEndpoint (pmt i)) (rightEndpoint (pmt i)) ∩ S) := by
  let A := Ico (leftEndpoint i) (rightEndpoint i) ∩ permuteEquiv pmt ⁻¹' S
  let B := Ico (leftEndpoint (pmt i)) (rightEndpoint (pmt i)) ∩ S
  let c : ℝ := ((pmt i : ℝ)-(i : ℝ))/(n : ℝ)
  have himg : permuteEquiv pmt '' A = B := by
    dsimp [A, B]
    rw [image_inter_preimage, permuteEquiv_image_openCell]
  have hreal : ((↑) : I → ℝ) '' B =
      (fun t : ℝ => t+c) '' (((↑) : I → ℝ) '' A) := by
    rw [← himg, image_image, image_image]
    apply image_congr
    intro x hx
    exact permute_coe_of_mem_openCell pmt hx.1
  change volume A = volume B
  rw [unitInterval.volume_apply, unitInterval.volume_apply, hreal]
  exact (volume_add_image c _).symm

theorem volume_cell_preimage (pmt : Equiv.Perm (Fin n)) (i : Fin n) (S : Set I) :
    volume (cellSet n i ∩ permuteEquiv pmt ⁻¹' S) =
      volume (cellSet n (pmt i) ∩ S) := by
  have hleft : (cellSet n i ∩ permuteEquiv pmt ⁻¹' S) =ᵐ[volume]
      (Ico (leftEndpoint i) (rightEndpoint i) ∩ permuteEquiv pmt ⁻¹' S) := by
    filter_upwards [cell_fiber_ae i] with x hx
    exact and_congr hx Iff.rfl
  have hright : (cellSet n (pmt i) ∩ S) =ᵐ[volume]
      (Ico (leftEndpoint (pmt i)) (rightEndpoint (pmt i)) ∩ S) := by
    filter_upwards [cell_fiber_ae (pmt i)] with x hx
    exact and_congr hx Iff.rfl
  rw [measure_congr hleft, measure_congr hright]
  exact volume_openCell_preimage pmt i S

theorem sum_volume_cells (S : Set I) :
    (∑ i : Fin n, volume (cellSet n i ∩ S)) = volume S := by
  have h := sum_measure_preimage_singleton (μ := (volume : Measure I).restrict S)
    Finset.univ (f := cell n) (fun i _ => (cell_measurable n) (measurableSet_singleton i))
  calc
    _ = ∑ i : Fin n, (volume.restrict S) (cell n ⁻¹' {i}) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Measure.restrict_apply ((cell_measurable n) (measurableSet_singleton i))).symm
    _ = _ := by
      simpa only [Finset.coe_univ, preimage_univ, Measure.restrict_apply_univ] using h

/-- The actual piecewise translation permutation preserves Lebesgue measure. -/
theorem permuteEquiv_measurePreserving (pmt : Equiv.Perm (Fin n)) :
    MeasurePreserving (permuteEquiv pmt) volume volume := by
  refine ⟨(permuteEquiv pmt).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (permuteEquiv pmt).measurable hS, ← sum_volume_cells (n := n)]
  simp_rw [volume_cell_preimage]
  exact (Equiv.sum_comp pmt (fun i => volume (cellSet n i ∩ S))).trans (sum_volume_cells S)

/-- A finite vertex permutation, realized as a genuine interval relabeling. -/
def permutationRelabel (pmt : Equiv.Perm (Fin n)) : Cut.Relabel (volume : Measure I) :=
  ⟨permuteEquiv pmt, permuteEquiv_measurePreserving pmt⟩

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem pullback_ofFinite_permutation_ae (pmt : Equiv.Perm (Fin n))
    (W : FiniteCochainKernel n G) :
    ∀ᵐ xy : I × I ∂volume.prod volume,
      (Cut.pullback volume (permutationRelabel pmt) (ofFinite W)).law xy =
        (ofFinite (fun i j => W (pmt i) (pmt j))).law xy := by
  filter_upwards [lt_one_prod_ae] with xy hxy
  have hx : xy.1 ≠ 1 := fun h => by simpa [h] using hxy.1
  have hy : xy.2 ≠ 1 := fun h => by simpa [h] using hxy.2
  change W (cell n (permute pmt xy.1)) (cell n (permute pmt xy.2)) = _
  rw [cell_permute pmt hx, cell_permute pmt hy]
  rfl

end Hypertrees.Manuscript.Graphon.Step
