import Hypertrees.Manuscript.GraphonConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Basic

/-!
# The cut pseudometric on measurable finite-law kernels

The labeled cut distance is the supremum of the coordinate discrepancies
on measurable rectangles. The unlabeled distance takes the infimum over
actual measure-preserving measurable equivalences of the vertex space.
The metric space is the separation quotient for this pseudometric.

No compactness or representation theorem is assumed in these definitions.
-/

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

namespace Hypertrees.Manuscript.Graphon.Cut

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The mass of one color on a measurable rectangle. -/
def rectangleMass (W : Kernel Ω G) (g : G) (S T : Set Ω) : ℝ :=
  ∫ xy in S ×ˢ T, W.law xy g ∂μ.prod μ

omit [AddCommGroup G] in
theorem mass_integrable (W : Kernel Ω G) (g : G) :
    Integrable (fun xy => W.law xy g) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (W.measurable_mass g).aestronglyMeasurable
  exact ae_of_all _ fun xy => by
    rw [Real.norm_eq_abs, abs_of_nonneg (W.law xy |>.nonneg g)]
    exact W.law xy |>.mass_le_one g

omit [AddCommGroup G] [IsProbabilityMeasure μ] in
theorem rectangleMass_nonneg (W : Kernel Ω G) (g : G) (S T : Set Ω) :
    0 ≤ rectangleMass μ W g S T :=
  integral_nonneg fun xy => W.law xy |>.nonneg g

omit [AddCommGroup G] in
theorem rectangleMass_le_one (W : Kernel Ω G) (g : G) (S T : Set Ω) :
    rectangleMass μ W g S T ≤ 1 := by
  calc
    _ ≤ ∫ xy, W.law xy g ∂μ.prod μ :=
      setIntegral_le_integral (mass_integrable μ W g)
        (ae_of_all _ fun xy => W.law xy |>.nonneg g)
    _ ≤ ∫ _ : Ω × Ω, (1 : ℝ) ∂μ.prod μ :=
      integral_mono (mass_integrable μ W g) (integrable_const _)
        (fun xy => W.law xy |>.mass_le_one g)
    _ = 1 := by simp

private def values (U V : Kernel Ω G) : Set ℝ :=
  {r | ∃ g S T, MeasurableSet S ∧ MeasurableSet T ∧
    r = |rectangleMass μ U g S T - rectangleMass μ V g S T|}

omit [IsProbabilityMeasure μ] in
private theorem values_nonempty (U V : Kernel Ω G) : (values μ U V).Nonempty := by
  refine ⟨|rectangleMass μ U 0 ∅ ∅ - rectangleMass μ V 0 ∅ ∅|,
    0, ∅, ∅, MeasurableSet.empty, MeasurableSet.empty, rfl⟩

theorem rectangleMass_sub_le_one (U V : Kernel Ω G) (g : G) (S T : Set Ω) :
    |rectangleMass μ U g S T - rectangleMass μ V g S T| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · linarith [rectangleMass_nonneg μ U g S T, rectangleMass_le_one μ V g S T]
  · linarith [rectangleMass_nonneg μ V g S T, rectangleMass_le_one μ U g S T]

private theorem values_bddAbove (U V : Kernel Ω G) : BddAbove (values μ U V) := by
  refine ⟨1, ?_⟩
  rintro r ⟨g, S, T, _, _, rfl⟩
  exact rectangleMass_sub_le_one μ U V g S T

/-- The labeled coordinate cut distance. -/
def distance (U V : Kernel Ω G) : ℝ := sSup (values μ U V)

theorem rectangleMass_sub_le_distance (U V : Kernel Ω G) (g : G)
    {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |rectangleMass μ U g S T - rectangleMass μ V g S T| ≤ distance μ U V :=
  le_csSup (values_bddAbove μ U V) ⟨g, S, T, hS, hT, rfl⟩

theorem distance_nonneg (U V : Kernel Ω G) : 0 ≤ distance μ U V := by
  exact (abs_nonneg _).trans
    (rectangleMass_sub_le_distance μ U V 0 MeasurableSet.empty MeasurableSet.empty)

theorem distance_le_one (U V : Kernel Ω G) : distance μ U V ≤ 1 := by
  apply csSup_le (values_nonempty μ U V)
  rintro r ⟨g, S, T, _, _, rfl⟩
  exact rectangleMass_sub_le_one μ U V g S T

theorem distance_le_iff (U V : Kernel Ω G) (r : ℝ) :
    distance μ U V ≤ r ↔ ∀ g S T, MeasurableSet S → MeasurableSet T →
      |rectangleMass μ U g S T - rectangleMass μ V g S T| ≤ r := by
  constructor
  · intro h g S T hS hT
    exact (rectangleMass_sub_le_distance μ U V g hS hT).trans h
  · intro h
    apply csSup_le (values_nonempty μ U V)
    rintro z ⟨g, S, T, hS, hT, rfl⟩
    exact h g S T hS hT

@[simp] theorem distance_self (W : Kernel Ω G) : distance μ W W = 0 := by
  apply le_antisymm _ (distance_nonneg μ W W)
  rw [distance_le_iff]
  intros
  simp

theorem distance_comm (U V : Kernel Ω G) : distance μ U V = distance μ V U := by
  apply le_antisymm
  · rw [distance_le_iff]
    intro g S T hS hT
    rw [abs_sub_comm]
    exact rectangleMass_sub_le_distance μ V U g hS hT
  · rw [distance_le_iff]
    intro g S T hS hT
    rw [abs_sub_comm]
    exact rectangleMass_sub_le_distance μ U V g hS hT

theorem distance_triangle (U V W : Kernel Ω G) :
    distance μ U W ≤ distance μ U V + distance μ V W := by
  rw [distance_le_iff]
  intro g S T hS hT
  exact (abs_sub_le _ _ _).trans (add_le_add
    (rectangleMass_sub_le_distance μ U V g hS hT)
    (rectangleMass_sub_le_distance μ V W g hS hT))

theorem distance_le_sum_integral (U V : Kernel Ω G) :
    distance μ U V ≤ ∑ g, ∫ xy, |U.law xy g - V.law xy g| ∂μ.prod μ := by
  rw [distance_le_iff]
  intro g S T hS hT
  have hi := (mass_integrable μ U g).sub (mass_integrable μ V g)
  calc
    _ = |∫ xy in S ×ˢ T, U.law xy g - V.law xy g ∂μ.prod μ| := by
      rw [integral_sub (mass_integrable μ U g).integrableOn
        (mass_integrable μ V g).integrableOn]
      rfl
    _ ≤ ∫ xy in S ×ˢ T, |U.law xy g - V.law xy g| ∂μ.prod μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ xy, |U.law xy g - V.law xy g| ∂μ.prod μ :=
      setIntegral_le_integral hi.abs (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ _ := Finset.single_le_sum
      (f := fun d : G => ∫ xy, |U.law xy d - V.law xy d| ∂μ.prod μ)
      (fun d _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ g)

theorem distance_eq_zero_of_ae_eq (U V : Kernel Ω G)
    (h : ∀ᵐ xy ∂μ.prod μ, U.law xy = V.law xy) : distance μ U V = 0 := by
  apply le_antisymm _ (distance_nonneg μ U V)
  rw [distance_le_iff]
  intro g S T hS hT
  have he : rectangleMass μ U g S T = rectangleMass μ V g S T := by
    apply integral_congr_ae
    exact (ae_restrict_of_ae h).mono fun xy hxy => congrArg (fun P : FiniteLaw G => P g) hxy
  rw [he, sub_self, abs_zero]

/-- An actual invertible relabeling preserving the vertex probability measure. -/
structure Relabel where
  equiv : Ω ≃ᵐ Ω
  preserving : MeasurePreserving equiv μ μ

namespace Relabel

def refl : Relabel μ := ⟨MeasurableEquiv.refl Ω, MeasurePreserving.id μ⟩

def symm (e : Relabel μ) : Relabel μ :=
  ⟨e.equiv.symm, MeasurePreserving.symm e.equiv e.preserving⟩

def trans (e f : Relabel μ) : Relabel μ :=
  ⟨e.equiv.trans f.equiv, e.preserving.trans f.preserving⟩

end Relabel

/-- Simultaneous relabeling of both vertex coordinates. -/
def pullback (e : Relabel μ) (W : Kernel Ω G) : Kernel Ω G where
  law xy := W.law (e.equiv xy.1, e.equiv xy.2)
  measurable_mass g := (W.measurable_mass g).comp
    ((e.equiv.measurable.comp measurable_fst).prodMk
      (e.equiv.measurable.comp measurable_snd))

omit [AddCommGroup G] in
private theorem kernel_ext {U V : Kernel Ω G} (h : U.law = V.law) : U = V := by
  cases U
  cases V
  cases h
  rfl

omit [AddCommGroup G] [IsProbabilityMeasure μ] in
@[simp] theorem pullback_refl (W : Kernel Ω G) : pullback μ (Relabel.refl μ) W = W := by
  apply kernel_ext
  rfl

omit [AddCommGroup G] [IsProbabilityMeasure μ] in
@[simp] theorem pullback_trans (e f : Relabel μ) (W : Kernel Ω G) :
    pullback μ e (pullback μ f W) = pullback μ (e.trans μ f) W := by
  apply kernel_ext
  rfl

omit [AddCommGroup G] [IsProbabilityMeasure μ] in
@[simp] theorem pullback_symm (e : Relabel μ) (W : Kernel Ω G) :
    pullback μ (e.symm μ) (pullback μ e W) = W := by
  apply kernel_ext
  funext xy
  simp [pullback, Relabel.symm]

omit [AddCommGroup G] [IsProbabilityMeasure μ] in
@[simp] theorem pullback_symm' (e : Relabel μ) (W : Kernel Ω G) :
    pullback μ e (pullback μ (e.symm μ) W) = W := by
  apply kernel_ext
  funext xy
  simp [pullback, Relabel.symm]

omit [AddCommGroup G] in
theorem rectangleMass_pullback (e : Relabel μ) (W : Kernel Ω G) (g : G)
    (S T : Set Ω) :
    rectangleMass μ (pullback μ e W) g S T =
      rectangleMass μ W g (e.equiv '' S) (e.equiv '' T) := by
  have h := (e.preserving.prod e.preserving).setIntegral_image_emb
    (e.equiv.prodCongr e.equiv).measurableEmbedding
    (fun xy => W.law xy g) (S ×ˢ T)
  rw [Set.prodMap_image_prod] at h
  exact h.symm

theorem distance_pullback_le (e : Relabel μ) (U V : Kernel Ω G) :
    distance μ (pullback μ e U) (pullback μ e V) ≤ distance μ U V := by
  rw [distance_le_iff]
  intro g S T hS hT
  rw [rectangleMass_pullback, rectangleMass_pullback]
  exact rectangleMass_sub_le_distance μ U V g
    (e.equiv.measurableEmbedding.measurableSet_image.mpr hS)
    (e.equiv.measurableEmbedding.measurableSet_image.mpr hT)

@[simp] theorem distance_pullback (e : Relabel μ) (U V : Kernel Ω G) :
    distance μ (pullback μ e U) (pullback μ e V) = distance μ U V := by
  apply le_antisymm (distance_pullback_le μ e U V)
  simpa only [pullback_symm] using
    distance_pullback_le μ (e.symm μ) (pullback μ e U) (pullback μ e V)

/-- The cut distance modulo invertible measure-preserving relabeling. -/
def delta (U V : Kernel Ω G) : ℝ :=
  sInf (Set.range fun e : Relabel μ => distance μ U (pullback μ e V))

theorem delta_nonneg (U V : Kernel Ω G) : 0 ≤ delta μ U V := by
  unfold delta
  refine le_csInf ?_ ?_
  · exact ⟨distance μ U (pullback μ (Relabel.refl μ) V), Relabel.refl μ, rfl⟩
  · rintro _ ⟨e,rfl⟩
    exact distance_nonneg μ _ _

theorem delta_le_relabel (U V : Kernel Ω G) (e : Relabel μ) :
    delta μ U V ≤ distance μ U (pullback μ e V) := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨f,hf⟩ => hf ▸ distance_nonneg μ U (pullback μ f V)⟩
  · exact ⟨e,rfl⟩

theorem delta_le_distance (U V : Kernel Ω G) : delta μ U V ≤ distance μ U V := by
  simpa only [pullback_refl] using delta_le_relabel μ U V (Relabel.refl μ)

@[simp] theorem delta_self (W : Kernel Ω G) : delta μ W W = 0 :=
  le_antisymm ((delta_le_distance μ W W).trans (distance_self μ W).le)
    (delta_nonneg μ W W)

theorem le_delta_iff (U V : Kernel Ω G) (r : ℝ) :
    r ≤ delta μ U V ↔ ∀ e : Relabel μ, r ≤ distance μ U (pullback μ e V) := by
  constructor
  · intro h e
    exact h.trans (delta_le_relabel μ U V e)
  · intro h
    unfold delta
    refine le_csInf ?_ ?_
    · exact ⟨distance μ U (pullback μ (Relabel.refl μ) V), Relabel.refl μ, rfl⟩
    · rintro _ ⟨e,rfl⟩
      exact h e

theorem delta_comm (U V : Kernel Ω G) : delta μ U V = delta μ V U := by
  have h (A B : Kernel Ω G) : delta μ A B ≤ delta μ B A := by
    rw [le_delta_iff]
    intro e
    have he : distance μ A (pullback μ (e.symm μ) B) =
        distance μ B (pullback μ e A) := by
      calc
        _ = distance μ (pullback μ (e.symm μ) B) A := distance_comm μ _ _
        _ = distance μ (pullback μ (e.symm μ) B)
              (pullback μ (e.symm μ) (pullback μ e A)) := by rw [pullback_symm]
        _ = _ := distance_pullback μ _ _ _
    rw [← he]
    exact delta_le_relabel μ A B (e.symm μ)
  exact le_antisymm (h U V) (h V U)

theorem delta_triangle (U V W : Kernel Ω G) :
    delta μ U W ≤ delta μ U V + delta μ V W := by
  have h : delta μ U W - delta μ V W ≤ delta μ U V := by
    rw [le_delta_iff]
    intro e
    have h' : delta μ U W - distance μ U (pullback μ e V) ≤ delta μ V W := by
      rw [le_delta_iff]
      intro f
      have h₁ := delta_le_relabel μ U W (e.trans μ f)
      have h₂ := distance_triangle μ U (pullback μ e V)
        (pullback μ e (pullback μ f W))
      rw [distance_pullback, pullback_trans] at h₂
      linarith
    linarith
  linarith

@[simp] theorem delta_pullback_self (W : Kernel Ω G) (e : Relabel μ) :
    delta μ W (pullback μ e W) = 0 := by
  apply le_antisymm _ (delta_nonneg μ _ _)
  have h := delta_le_relabel μ W (pullback μ e W) (e.symm μ)
  simpa only [pullback_symm, distance_self] using h

@[simp] theorem delta_pullback_right (U V : Kernel Ω G) (e : Relabel μ) :
    delta μ U (pullback μ e V) = delta μ U V := by
  apply le_antisymm
  · have h := delta_triangle μ U V (pullback μ e V)
    simpa only [delta_pullback_self, add_zero] using h
  · have h := delta_triangle μ U (pullback μ e V) V
    rw [delta_comm μ (pullback μ e V) V, delta_pullback_self, add_zero] at h
    exact h

@[simp] theorem delta_pullback_left (U V : Kernel Ω G) (e : Relabel μ) :
    delta μ (pullback μ e U) V = delta μ U V := by
  rw [delta_comm, delta_pullback_right, delta_comm]

theorem symmetric_pullback (W : Kernel Ω G) (hW : Symmetric μ W)
    (e : Relabel μ) : Symmetric μ (pullback μ e W) := by
  have h := (e.preserving.prod e.preserving).quasiMeasurePreserving.ae hW
  exact h

/-- Symmetric measurable representatives, with the cut pseudometric. -/
def Representative := {W : Kernel Ω G // Symmetric μ W}

instance : PseudoMetricSpace (Representative (G := G) μ) where
  dist U V := delta μ U.val V.val
  dist_self W := delta_self μ W.val
  dist_comm U V := delta_comm μ U.val V.val
  dist_triangle U V W := delta_triangle μ U.val V.val W.val

/-- The metric quotient by zero cut distance, including relabeling. -/
abbrev Space := SeparationQuotient (Representative (G := G) μ)

/-- The actual class of a symmetric measurable kernel. -/
def mk (W : Kernel Ω G) (hW : Symmetric μ W) : Space (G := G) μ :=
  SeparationQuotient.mk (⟨W,hW⟩ : Representative μ)

@[simp] theorem dist_mk (U V : Kernel Ω G) (hU : Symmetric μ U) (hV : Symmetric μ V) :
    dist (mk μ U hU) (mk μ V hV) = delta μ U V := rfl

theorem mk_pullback (W : Kernel Ω G) (hW : Symmetric μ W) (e : Relabel μ) :
    mk μ (pullback μ e W) (symmetric_pullback μ W hW e) = mk μ W hW := by
  apply dist_eq_zero.mp
  rw [dist_mk, delta_comm, delta_pullback_self]

theorem mk_eq_of_ae_eq (U V : Kernel Ω G) (hU : Symmetric μ U) (hV : Symmetric μ V)
    (h : ∀ᵐ xy ∂μ.prod μ, U.law xy = V.law xy) : mk μ U hU = mk μ V hV := by
  apply dist_eq_zero.mp
  rw [dist_mk]
  apply le_antisymm _ (delta_nonneg μ U V)
  exact (delta_le_distance μ U V).trans_eq (distance_eq_zero_of_ae_eq μ U V h)

end Hypertrees.Manuscript.Graphon.Cut
