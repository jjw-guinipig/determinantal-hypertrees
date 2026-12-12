import Hypertrees.Manuscript.GraphonFiniteSpace
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor

/-!
# Equal-cell step kernels on the unit interval

The finite vertex space is realized by actual equal Lebesgue-measure intervals.
The endpoint `1` is placed in cell `0`; this null-set convention has no effect
on any of the integral identities.
-/

open MeasureTheory Set
open scoped Classical ENNReal BigOperators unitInterval

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.Step

variable {n : ℕ} [NeZero n]

/-- The equal-cell index on the unit interval. -/
def cell (n : ℕ) [NeZero n] (x : I) : Fin n :=
  ⟨⌊(n : ℝ) * (x : ℝ)⌋₊ % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem cell_measurable (n : ℕ) [NeZero n] : Measurable (cell n) := by
  exact (measurable_of_countable (fun k : ℕ =>
    (⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n))).comp
    ((measurable_const.mul measurable_subtype_coe).nat_floor)

def leftEndpoint (i : Fin n) : I :=
  ⟨(i : ℝ) / n, by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    constructor
    · positivity
    · exact (div_le_one hn).mpr
        (by exact_mod_cast i.isLt.le)⟩

def rightEndpoint (i : Fin n) : I :=
  ⟨((i : ℝ) + 1) / n, by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    constructor
    · positivity
    · exact (div_le_one hn).mpr
        (by exact_mod_cast i.isLt)⟩

theorem cell_eq_iff_of_lt_one (x : I) (hx : (x : ℝ) < 1) (i : Fin n) :
    cell n x = i ↔ x ∈ Ico (leftEndpoint i) (rightEndpoint i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hnonneg : 0 ≤ (n : ℝ) * (x : ℝ) := mul_nonneg hn.le x.property.1
  have hfloor : ⌊(n : ℝ) * (x : ℝ)⌋₊ < n :=
    (Nat.floor_lt hnonneg).mpr (by nlinarith)
  rw [Fin.ext_iff]
  change ⌊(n : ℝ) * (x : ℝ)⌋₊ % n = i.val ↔ _
  rw [Nat.mod_eq_of_lt hfloor, Nat.floor_eq_iff hnonneg]
  change _ ↔ (i : ℝ) / n ≤ (x : ℝ) ∧ (x : ℝ) < ((i : ℝ)+1)/n
  rw [div_le_iff₀ hn, lt_div_iff₀ hn]
  simp only [mul_comm]

theorem cell_fiber_ae (i : Fin n) :
    {x : I | cell n x = i} =ᵐ[volume] Ico (leftEndpoint i) (rightEndpoint i) := by
  have he : ∀ᵐ x : I ∂volume, x ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [he] with x hx
  have hx' : (x : ℝ) < 1 := lt_of_le_of_ne x.property.2 (by
    intro h
    apply hx
    exact Subtype.ext h)
  exact cell_eq_iff_of_lt_one x hx' i

theorem volume_cell (i : Fin n) :
    volume {x : I | cell n x = i} = (n : ℝ≥0∞)⁻¹ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [measure_congr (cell_fiber_ae i), unitInterval.volume_Ico]
  change ENNReal.ofReal (((i : ℝ)+1)/(n : ℝ) - (i : ℝ)/(n : ℝ)) = _
  have hid : ((i : ℝ)+1)/(n : ℝ) - (i : ℝ)/(n : ℝ) = (n : ℝ)⁻¹ := by ring
  rw [hid, ENNReal.ofReal_inv_of_pos hn]
  simp

/-- The interval cell map has exactly the uniform finite law. -/
theorem cell_measurePreserving (n : ℕ) [NeZero n] :
    MeasurePreserving (cell n) volume (FiniteSpace.vertexMeasure n) := by
  refine ⟨cell_measurable n, ?_⟩
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (cell_measurable n) (measurableSet_singleton i)]
  change volume {x : I | cell n x = i} = _
  rw [volume_cell]
  simp [FiniteSpace.vertexMeasure, ProbabilityTheory.uniformOn_univ]

theorem integral_cell (f : Fin n → ℝ) :
    (∫ x : I, f (cell n x)) = (n : ℝ)⁻¹ * ∑ i, f i := by
  have h := integral_map (μ := (volume : Measure I)) (cell_measurable n).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable
  rw [(cell_measurePreserving n).map_eq] at h
  exact h.symm.trans (FiniteSpace.integral_vertex f)

theorem integral_cell_complex (f : Fin n → ℂ) :
    (∫ x : I, f (cell n x)) = (n : ℂ)⁻¹ * ∑ i, f i := by
  have h := integral_map (μ := (volume : Measure I)) (cell_measurable n).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable
  rw [(cell_measurePreserving n).map_eq] at h
  exact h.symm.trans (FiniteSpace.integral_vertex_complex f)

theorem integral_cell_prod (f : Fin n × Fin n → ℝ) :
    (∫ xy : I × I, f (cell n xy.1, cell n xy.2) ∂volume.prod volume) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, f (i,j) := by
  have hp := (cell_measurePreserving n).prod (cell_measurePreserving n)
  have h := integral_map (μ := (volume : Measure I).prod volume) hp.measurable.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm.trans (FiniteSpace.integral_vertex_prod f)

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A finite kernel as an actual equal-cell step kernel on `[0,1]`. -/
def ofFinite (W : FiniteCochainKernel n G) : Kernel I G where
  law xy := W (cell n xy.1) (cell n xy.2)
  measurable_mass g := (measurable_of_countable (fun ij : Fin n × Fin n => W ij.1 ij.2 g)).comp
    (((cell_measurable n).comp measurable_fst).prodMk ((cell_measurable n).comp measurable_snd))

omit [AddCommGroup G] in
@[simp] theorem ofFinite_law (W : FiniteCochainKernel n G) (x y : I) :
    (ofFinite W).law (x,y) = W (cell n x) (cell n y) := rfl

theorem symmetric_ofFinite (W : FiniteCochainKernel n G)
    (hW : W.Symmetric) : Symmetric volume (ofFinite W) :=
  ae_of_all _ fun xy g => hW (cell n xy.1) (cell n xy.2) g

omit [AddCommGroup G] in
private theorem kernel_ext {U V : Kernel I G} (h : U.law = V.law) : U = V := by
  cases U
  cases V
  cases h
  rfl

theorem square_ofFinite (W : FiniteCochainKernel n G) :
    square volume (ofFinite W) = ofFinite (FiniteCochainKernel.square W) := by
  apply kernel_ext
  funext xy
  apply FiniteLaw.ext
  intro g
  change (∫ z : I, (W (cell n xy.1) (cell n z)).convolution
      (W (cell n z) (cell n xy.2)) g) =
    (n : ℝ)⁻¹ * ∑ z, (W (cell n xy.1) z).convolution (W z (cell n xy.2)) g
  exact integral_cell (n := n)
    (fun z => (W (cell n xy.1) z).convolution (W z (cell n xy.2)) g)

omit [AddCommGroup G] in
theorem rate_ofFinite (W : FiniteCochainKernel n G) :
    rate volume (ofFinite W) = FiniteCochainKernel.rate W := by
  unfold rate FiniteCochainKernel.rate
  change (∫ xy : I × I, (W (cell n xy.1) (cell n xy.2)).uniformEntropy
    ∂volume.prod volume) / 2 = _
  rw [integral_cell_prod (n := n) (fun ij => (W ij.1 ij.2).uniformEntropy)]
  ring

theorem residualEnergy_ofFinite (W : FiniteCochainKernel n G) :
    residualEnergy volume (ofFinite W) = FiniteCochainKernel.defectEnergy W := by
  unfold residualEnergy FiniteCochainKernel.defectEnergy
  rw [square_ofFinite]
  exact integral_cell_prod (n := n)
    (fun ij => ∑ g, (W ij.1 ij.2 g - FiniteCochainKernel.square W ij.1 ij.2 g)^2)

theorem smoothedEntropy_ofFinite (W : FiniteCochainKernel n G) (a : ℝ) :
    smoothedEntropy volume (ofFinite W) a = FiniteCochainKernel.smoothedEntropy W a := by
  unfold smoothedEntropy FiniteCochainKernel.smoothedEntropy
  rw [square_ofFinite]
  exact integral_cell_prod (n := n)
    (fun ij => (W ij.1 ij.2).smoothedRelativeEntropy
      (FiniteCochainKernel.square W ij.1 ij.2) a)

theorem smoothedLogFunctional_ofFinite (W : FiniteCochainKernel n G)
    {a : ℝ} (ha : 0 < a) :
    smoothedLogFunctional volume (ofFinite W) a =
      FiniteCochainKernel.smoothedLogFunctional W a := by
  rw [smoothedLogFunctional_eq _ _ ha,
    FiniteCochainKernel.smoothedLogFunctional_eq _ ha,
    rate_ofFinite, smoothedEntropy_ofFinite]

theorem energy_ofFinite (W : FiniteCochainKernel n G) (χ : AddChar G ℂ) :
    energy volume (ofFinite W) χ =
      ∑ i, ∑ j, ‖FiniteCochainKernel.characterMatrix W χ i j‖ ^ 2 := by
  unfold energy
  change (∫ xy : I × I, ‖(W (cell n xy.1) (cell n xy.2)).fourierCoeff χ‖^2
    ∂volume.prod volume) = _
  rw [integral_cell_prod (n := n) (fun ij => ‖(W ij.1 ij.2).fourierCoeff χ‖^2)]
  simp only [FiniteCochainKernel.characterMatrix,
    norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]

theorem cubicTrace_ofFinite (W : FiniteCochainKernel n G) (χ : AddChar G ℂ) :
    cubicTrace volume (ofFinite W) χ =
      (FiniteCochainKernel.characterMatrix W χ ^ 3).trace.re := by
  unfold cubicTrace
  simp_rw [← character_square volume (ofFinite W) χ]
  rw [square_ofFinite]
  change (∫ xy : I × I, ((FiniteCochainKernel.square W (cell n xy.1) (cell n xy.2)).fourierCoeff χ *
    (W (cell n xy.2) (cell n xy.1)).fourierCoeff χ).re ∂volume.prod volume) = _
  rw [integral_cell_prod (n := n) (fun ij =>
    ((FiniteCochainKernel.square W ij.1 ij.2).fourierCoeff χ * (W ij.2 ij.1).fourierCoeff χ).re)]
  have hp : FiniteCochainKernel.characterMatrix W χ ^ 3 =
      FiniteCochainKernel.characterMatrix (FiniteCochainKernel.square W) χ *
        FiniteCochainKernel.characterMatrix W χ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ,
      ← FiniteCochainKernel.characterMatrix_square]
  rw [hp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hn : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  simp only [FiniteCochainKernel.characterMatrix, hn,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

end Hypertrees.Manuscript.Graphon.Step
