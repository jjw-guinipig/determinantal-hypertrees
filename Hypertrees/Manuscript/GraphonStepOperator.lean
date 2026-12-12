import Hypertrees.Manuscript.GraphonStepDensity
import Hypertrees.Manuscript.GraphonOperator
import Hypertrees.DenseCochainCompletion

/-!
# The exact integral-operator norm of an interval step kernel

The integral operator factors through the actual cell averages. Their `L²`
contraction gives the upper bound; piecewise constant inputs give the reverse
bound. Thus the continuum operator norm equals the normalized matrix norm.
-/

open MeasureTheory Set
open scoped Classical ENNReal NNReal BigOperators unitInterval
open WithLp

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.Manuscript.Graphon.Step

variable {n : ℕ} [NeZero n]

theorem sum_integral_cells_complex (f : I → ℂ) (hf : Integrable f volume) :
    (∑ i : Fin n, ∫ x in cellSet n i, f x) = ∫ x, f x := by
  let F : Fin n → I → ℂ := fun i => (cellSet n i).indicator f
  have hi i : Integrable (F i) volume := hf.indicator (measurable_cellSet n i)
  calc
    _ = ∑ i : Fin n, ∫ x, F i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_indicator (measurable_cellSet n i)).symm
    _ = ∫ x, ∑ i : Fin n, F i x :=
      (integral_finsetSum Finset.univ (fun i _ => hi i)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by
      simp [F, cellSet, Set.indicator_apply])

theorem cell_measureReal (i : Fin n) : volume.real (cellSet n i) = (n : ℝ)⁻¹ := by
  rw [measureReal_def]
  simp only [cellSet, volume_cell, ENNReal.toReal_inv, ENNReal.toReal_natCast]

def averageVector (f : I → ℂ) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun i => (n : ℂ) * ∫ x in cellSet n i, f x)

theorem averageVector_norm_sq_le (f : I → ℂ) (hf : MemLp f 2 volume) :
    ‖averageVector (n := n) f‖^2 ≤ (n : ℝ) * ∫ x, ‖f x‖^2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hi (i : Fin n) : ‖∫ x in cellSet n i, f x‖^2 ≤
      (n : ℝ)⁻¹ * ∫ x in cellSet n i, ‖f x‖^2 := by
    have hh := integral_mul_norm_sq_le (volume.restrict (cellSet n i))
      (memLp_const (1 : ℂ) : MemLp (fun _ : I => (1:ℂ)) 2 (volume.restrict (cellSet n i)))
      (hf.restrict (cellSet n i))
    simpa only [one_mul, norm_one, one_pow, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ, cell_measureReal] using hh
  simp only [averageVector, PiLp.norm_sq_eq_of_L2, norm_mul, Complex.norm_natCast, mul_pow]
  calc
    _ ≤ ∑ i : Fin n, (n : ℝ) * ∫ x in cellSet n i, ‖f x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hh := mul_le_mul_of_nonneg_left (hi i) (sq_nonneg (n : ℝ))
      have he : (n : ℝ)^2 * ((n : ℝ)⁻¹ * ∫ x in cellSet n i, ‖f x‖^2) =
          (n : ℝ) * ∫ x in cellSet n i, ‖f x‖^2 := by field_simp
      exact hh.trans_eq he
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact sum_integral_fibers volume (cell n) (measurable_cellSet n)
        (fun x => ‖f x‖^2) hf.norm.integrable_sq

theorem step_memLp (b : Fin n → ℂ) : MemLp (fun x : I => b (cell n x)) 2 volume := by
  apply MemLp.of_bound ((measurable_of_countable b).comp (cell_measurable n)).aestronglyMeasurable
    (∑ i, ‖b i‖)
  exact ae_of_all _ fun x =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (cell n x))

theorem integral_step_norm_sq (b : EuclideanSpace ℂ (Fin n)) :
    (∫ x : I, ‖b (cell n x)‖^2) = (n : ℝ)⁻¹ * ‖b‖^2 := by
  rw [integral_cell (n := n) (fun i => ‖b i‖^2), PiLp.norm_sq_eq_of_L2]

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem operatorAction_ofFinite_average (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) (f : I → ℂ) (hf : Integrable f volume) (x : I) :
    operatorAction volume (ofFinite W) χ f x =
      matrixOperator (FiniteCochainKernel.characterMatrix W χ)
        (averageVector f) (cell n x) := by
  unfold operatorAction
  rw [← sum_integral_cells_complex (n := n) _
    (operatorAction_integrable_integrand volume (ofFinite W) χ hf x)]
  simp only [matrixOperator, averageVector, Matrix.toEuclideanCLM_toLp,
    Matrix.mulVec, dotProduct, FiniteCochainKernel.characterMatrix]
  apply Finset.sum_congr rfl
  intro j _
  have heq : (∫ y in cellSet n j, character (ofFinite W) χ (x,y) * f y) =
      (W (cell n x) j).fourierCoeff χ * ∫ y in cellSet n j, f y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict (measurable_cellSet n j)] with y hy
    change (W (cell n x) (cell n y)).fourierCoeff χ * f y = _
    rw [show cell n y = j from hy]
  rw [heq]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

theorem operatorAction_ofFinite_step (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) (b : EuclideanSpace ℂ (Fin n)) (x : I) :
    operatorAction volume (ofFinite W) χ (fun y => b (cell n y)) x =
      matrixOperator (FiniteCochainKernel.characterMatrix W χ) b (cell n x) := by
  unfold operatorAction
  change (∫ y : I, (W (cell n x) (cell n y)).fourierCoeff χ * b (cell n y)) = _
  rw [integral_cell_complex (n := n) (fun j => (W (cell n x) j).fourierCoeff χ * b j)]
  simp only [matrixOperator, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, FiniteCochainKernel.characterMatrix, Finset.mul_sum, mul_assoc]

theorem characterOperator_ofFinite_norm_le (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    ‖characterOperator volume (ofFinite W) χ‖ ≤
      ‖matrixOperator (FiniteCochainKernel.characterMatrix W χ)‖ := by
  let M := matrixOperator (FiniteCochainKernel.characterMatrix W χ)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro f
  have hf : Integrable (fun x => f x) volume := (Lp.memLp f).integrable (by norm_num)
  have heq : ‖characterOperator volume (ofFinite W) χ f‖^2 =
      (n : ℝ)⁻¹ * ‖M (averageVector (n := n) f)‖^2 := by
    rw [← integral_norm_sq_L2 volume]
    calc
      _ = ∫ x : I, ‖M (averageVector (n := n) f) (cell n x)‖^2 := by
        apply integral_congr_ae
        filter_upwards [characterOperator_apply_ae volume (ofFinite W) χ f] with x hx
        rw [hx]
        change ‖operatorAction volume (ofFinite W) χ f x‖^2 = _
        rw [operatorAction_ofFinite_average W χ f hf]
      _ = _ := integral_step_norm_sq _
  have hc := averageVector_norm_sq_le (n := n) (fun x => f x) (Lp.memLp f)
  rw [integral_norm_sq_L2 volume] at hc
  have hm := pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm (averageVector (n := n) f)) 2
  simp only [mul_pow] at hm
  have hs : ‖characterOperator volume (ofFinite W) χ f‖^2 ≤ ‖M‖^2 * ‖f‖^2 := by
    calc
      _ = (n : ℝ)⁻¹ * ‖M (averageVector (n := n) f)‖^2 := heq
      _ ≤ (n : ℝ)⁻¹ * (‖M‖^2 * ‖averageVector (n := n) f‖^2) :=
        mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hn.le)
      _ ≤ (n : ℝ)⁻¹ * (‖M‖^2 * ((n : ℝ) * ‖f‖^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
          (inv_nonneg.mpr hn.le)
      _ = _ := by field_simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg f))).mp
  simpa only [mul_pow] using hs

theorem matrixOperator_norm_le_ofFinite (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    ‖matrixOperator (FiniteCochainKernel.characterMatrix W χ)‖ ≤
      ‖characterOperator volume (ofFinite W) χ‖ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro b
  have hh := integral_action_norm_sq_le volume (ofFinite W) χ (step_memLp (fun i => b i))
  simp_rw [operatorAction_ofFinite_step W χ b] at hh
  rw [integral_step_norm_sq, integral_step_norm_sq] at hh
  have hs : ‖matrixOperator (FiniteCochainKernel.characterMatrix W χ) b‖^2 ≤
      ‖characterOperator volume (ofFinite W) χ‖^2 * ‖b‖^2 := by
    apply (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp
    calc
      _ ≤ ‖characterOperator volume (ofFinite W) χ‖^2 * ((n : ℝ)⁻¹ * ‖b‖^2) := hh
      _ = _ := by ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg b))).mp
  simpa only [mul_pow] using hs

/-- Exact equality of the continuum integral-operator norm and normalized finite matrix norm. -/
theorem characterOperator_norm_ofFinite (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    ‖characterOperator volume (ofFinite W) χ‖ =
      ‖matrixOperator (FiniteCochainKernel.characterMatrix W χ)‖ :=
  le_antisymm (characterOperator_ofFinite_norm_le W χ) (matrixOperator_norm_le_ofFinite W χ)

/-- Uniform diagonal completion and equal-interval realization preserve the cochain norm exactly. -/
theorem omega_uniformDiagonal (f : Cochain n G) :
    omega volume (ofFinite (FiniteCochainKernel.uniformDiagonal f)) = characterNorm f := by
  let W := ofFinite (FiniteCochainKernel.uniformDiagonal f)
  have hop (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
      ‖characterOperator volume W χ‖ = ‖matrixOperator (normalizedCharacterMatrix f χ)‖ := by
    rw [show W = ofFinite (FiniteCochainKernel.uniformDiagonal f) from rfl,
      characterOperator_norm_ofFinite, FiniteCochainKernel.characterMatrix_uniformDiagonal f χ hχ]
  apply le_antisymm
  · apply omega_le volume W (characterNorm_nonneg f)
    intro χ hχ
    rw [hop χ hχ]
    exact opNorm_le_characterNorm f χ hχ
  · have h : ((Finset.univ.erase (0 : AddChar G ℂ)).sup
        (fun χ => ‖matrixOperator (normalizedCharacterMatrix f χ)‖₊)) ≤
        (⟨omega volume W, omega_nonneg volume W⟩ : ℝ≥0) := by
      apply Finset.sup_le
      intro χ hχ
      have hχ' : χ ≠ 0 := (Finset.mem_erase.mp hχ).1
      have hh := characterOperator_norm_le_omega volume W χ hχ'
      rw [hop χ hχ'] at hh
      exact_mod_cast hh
    exact_mod_cast h

end Hypertrees.Manuscript.Graphon.Step
