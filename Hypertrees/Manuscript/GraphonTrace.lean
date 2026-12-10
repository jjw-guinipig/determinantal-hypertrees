import Hypertrees.Manuscript.GraphonConvolution
import Hypertrees.DenseEntropyGap

/-! The projection obstruction in the far-character argument of §4.1.
For a Hermitian kernel the cubic pairing is the integral formula for the
trace of the cube. We use Cauchy–Schwarz and Fubini directly on kernels. -/

open MeasureTheory
open scoped Classical ENNReal ComplexConjugate BigOperators
noncomputable section

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Kernel Ω G)

private theorem measurable_character (χ : AddChar G ℂ) : Measurable (character W χ) := by
  unfold character FiniteLaw.fourierCoeff
  apply Finset.measurable_fun_sum
  intro g _
  exact (Complex.continuous_ofReal.measurable.comp (W.measurable_mass g)).mul measurable_const

private theorem square_integrable (χ : AddChar G ℂ) :
    Integrable (fun xy => ‖character W χ xy‖^2) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (1:ℝ))
    (((measurable_character W χ).norm.pow_const 2).aestronglyMeasurable)
  apply ae_of_all
  intro xy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (FiniteLaw.norm_fourierCoeff_le_one (W.law xy) χ) 2).trans_eq
    (one_pow 2)

private theorem kernel_cauchy {f g : Ω → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ z, ‖f z‖ ≤ 1) (hg1 : ∀ z, ‖g z‖ ≤ 1) :
    ‖∫ z, f z * g z ∂μ‖^2 ≤ (∫ z, ‖f z‖^2 ∂μ) * ∫ z, ‖g z‖^2 ∂μ := by
  have hLp (h : Ω → ℂ) (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ 1) :
      MemLp (fun z => ‖h z‖) (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hm.norm.aestronglyMeasurable 1
      (ae_of_all _ fun z => by simpa using hb z)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun z => norm_nonneg (f z)) (ae_of_all μ fun z => norm_nonneg (g z))
    (hLp f hf hf1) (hLp g hg hg1)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  have hn := norm_integral_le_integral_norm (μ := μ) (fun z => f z * g z)
  simp only [norm_mul] at hn
  have h := pow_le_pow_left₀ (norm_nonneg _) (hn.trans hh) 2
  simpa only [mul_pow, Real.sq_sqrt (integral_nonneg fun z => sq_nonneg ‖f z‖),
    Real.sq_sqrt (integral_nonneg fun z => sq_nonneg ‖g z‖)] using h

def energy (χ : AddChar G ℂ) : ℝ := ∫ xy, ‖character W χ xy‖^2 ∂μ.prod μ

def cubicPairing (χ : AddChar G ℂ) : ℝ :=
  ∫ xy, (character (square μ W) χ xy * conj (character W χ xy)).re ∂μ.prod μ

/-- Integral around an ordered triangle, with the real part convention of §4.1. -/
def cubicTrace (χ : AddChar G ℂ) : ℝ :=
  ∫ xy, ((∫ z, character W χ (xy.1,z) * character W χ (z,xy.2) ∂μ) *
    character W χ (xy.2,xy.1)).re ∂μ.prod μ

theorem cubicPairing_eq_trace (hW : Symmetric μ W) (χ : AddChar G ℂ) :
    cubicPairing μ W χ = cubicTrace μ W χ := by
  apply integral_congr_ae
  filter_upwards [hW] with xy hxy
  have hsym : conj (character W χ xy) = character W χ (xy.2,xy.1) := by
    simp only [character, FiniteLaw.fourierCoeff, map_sum, map_mul, Complex.conj_ofReal]
    calc
      _ = ∑ g : G, (W.law xy (-g) : ℂ) * conj (χ (-g)) :=
        (Equiv.sum_comp (Equiv.neg G) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        rw [hxy (-g), neg_neg, AddChar.map_neg_eq_conj]
        simp
  rw [character_square, hsym]

theorem energy_square_le (χ : AddChar G ℂ) :
    energy μ (square μ W) χ ≤ (energy μ W χ)^2 := by
  let f := fun xy => ‖character W χ xy‖^2
  let L := fun x => ∫ z, f (x,z) ∂μ
  let R := fun y => ∫ z, f (z,y) ∂μ
  have hf : Integrable f (μ.prod μ) := square_integrable μ W χ
  have hL : (∫ x, L x ∂μ) = energy μ W χ := (integral_prod f hf).symm
  have hR : (∫ y, R y ∂μ) = energy μ W χ := (integral_prod_symm f hf).symm
  calc
    _ ≤ ∫ xy, L xy.1 * R xy.2 ∂μ.prod μ := by
      apply integral_mono (square_integrable μ (square μ W) χ)
        (hf.integral_prod_left.mul_prod hf.integral_prod_right)
      intro xy
      change ‖character (square μ W) χ xy‖^2 ≤ L xy.1 * R xy.2
      rw [character_square μ W χ xy]
      exact kernel_cauchy μ
        (f := fun z => character W χ (xy.1,z))
        (g := fun z => character W χ (z,xy.2))
        ((measurable_character W χ).comp (measurable_const.prodMk measurable_id))
        ((measurable_character W χ).comp (measurable_id.prodMk measurable_const))
        (fun z => FiniteLaw.norm_fourierCoeff_le_one (W.law (xy.1,z)) χ)
        (fun z => FiniteLaw.norm_fourierCoeff_le_one (W.law (z,xy.2)) χ)
    _ = (∫ x, L x ∂μ) * ∫ y, R y ∂μ := integral_prod_mul L R
    _ = _ := by rw [hL,hR,pow_two]

theorem one_le_cubic_of_zero (χ : AddChar G ℂ) (hd : defect μ W = 0)
    (hmode : ¬ (∀ᵐ xy ∂μ.prod μ, character W χ xy = 0)) :
    1 ≤ cubicPairing μ W χ := by
  have hfixed := (defect_eq_zero_iff μ W).mp hd
  have heq : energy μ (square μ W) χ = energy μ W χ := by
    apply integral_congr_ae
    filter_upwards [hfixed] with xy hx
    simp only [character, ← hx]
  have hcube : cubicPairing μ W χ = energy μ W χ := by
    apply integral_congr_ae
    filter_upwards [hfixed] with xy hx
    simp only [character, ← hx, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hpos : 0 < energy μ W χ := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) ?_
    intro hz
    have hz' := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all (μ.prod μ) fun xy => sq_nonneg ‖character W χ xy‖)
      (square_integrable μ W χ)).mp hz.symm
    apply hmode
    filter_upwards [hz'] with xy hx
    change ‖character W χ xy‖^2 = 0 at hx
    simpa using hx
  have hh := energy_square_le μ W χ
  rw [heq] at hh
  rw [hcube]
  by_contra! hlt
  nlinarith only [hh, mul_pos hpos (sub_pos.mpr hlt)]

/-- On a compact family with a nonzero Fourier mode and all nontrivial cubic
pairings below one, the entropy defect is uniformly bounded away from zero. -/
theorem far_character_gap {A : Type*} [TopologicalSpace A] (F : A → Kernel Ω G)
    (K : Set A) (hK : IsCompact K)
    (hlsc : LowerSemicontinuousOn (fun a => defect μ (F a)) K)
    (hmode : ∀ a ∈ K, ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
      ¬ (∀ᵐ xy ∂μ.prod μ, character (F a) χ xy = 0))
    (hsym : ∀ a ∈ K, Symmetric μ (F a))
    (htrace : ∀ a ∈ K, ∀ χ : AddChar G ℂ, χ ≠ 0 → cubicTrace μ (F a) χ < 1) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ a ∈ K, c ≤ defect μ (F a) := by
  apply uniform_defect_of_compact μ F K hK hlsc
  intro a ha hfixed
  obtain ⟨χ,hχ,hn⟩ := hmode a ha
  have hc := one_le_cubic_of_zero μ (F a) χ ((defect_eq_zero_iff μ (F a)).mpr hfixed) hn
  rw [cubicPairing_eq_trace μ (F a) (hsym a ha) χ] at hc
  exact (not_lt_of_ge hc) (htrace a ha χ hχ)

end Hypertrees.Manuscript.Graphon
