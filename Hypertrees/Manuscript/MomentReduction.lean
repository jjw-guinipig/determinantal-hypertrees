import Hypertrees.Manuscript.Model

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

open PGroupMoment

variable {p n u : ℕ} [Fact p.Prime]

private instance finiteFilled (T : Hypertree n) (x : FaceTuple (n+1) u) :
    Fintype (Filled p T x) :=
  Fintype.ofEquiv (T.PrimaryHomology p ⧸ relationSubgroup (classes p T x))
    (fillingEquiv p T x).symm.toEquiv

private def groupModel (p : ℕ) [Fact p.Prime] (K : Kernel n u) : FiniteModel p where
  Sample := Σ _ : Hypertree n, FaceTuple (n+1) u
  finiteSample := inferInstance
  law := FiniteLaw.sigma (Hypertree.law n) K
  value s := codeOf (Filled p s.1 s.2) (PrimaryComponent.isAddPGroup _ p)

def quotientMoment (p : ℕ) (K : Kernel n u) (G : Type*) [AddCommGroup G] : ℝ :=
  (Hypertree.law n).expect fun T => (K T).expect fun x =>
    (Nat.card (Surjection (Filled p T x) G) : ℝ)

/-- Evaluation on every sampled boundary must vanish for a surjection to factor through the fill. -/
theorem quotientMoment_eq_killing (K : Kernel n u) (G : Type*) [AddCommGroup G] [Fintype G] :
    quotientMoment p K G = (Hypertree.law n).expect fun T => (K T).expect fun x =>
      (Nat.card {φ : Surjection (T.PrimaryHomology p) G // ∀ i, φ.val (classes p T x i) = 0} : ℝ) := by
  unfold quotientMoment
  apply congrArg (FiniteLaw.expect _)
  funext T
  apply congrArg (FiniteLaw.expect _)
  funext x
  exact_mod_cast (Nat.card_congr (surjectionDomainEquiv (G := G) (fillingEquiv p T x))).trans
    (card_surjections_quotient (G := G) (classes p T x))

private theorem model_moment (K : Kernel n u) (G : Type*) [AddCommGroup G] :
    (groupModel p K).surMoment G = quotientMoment p K G := by
  change (FiniteLaw.sigma (Hypertree.law n) K).expect _ = _
  erw [FiniteLaw.expect_sigma]
  unfold quotientMoment
  apply congrArg (FiniteLaw.expect _)
  funext T
  apply congrArg (FiniteLaw.expect _)
  funext x
  change (Nat.card (Surjection (codeOf (Filled p T x) (PrimaryComponent.isAddPGroup _ p)).Carrier G) : ℝ) = _
  exact_mod_cast (Nat.card_congr (surjectionDomainEquiv (G := G)
    (codeEquiv (Filled p T x) (PrimaryComponent.isAddPGroup _ p)))).symm

private theorem model_classMass (K : Kernel n u) (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : IsAddPGroup p G) :
    (groupModel p K).isoProb (codeOf G hG) = classMass p K G := by
  change (FiniteLaw.sigma (Hypertree.law n) K).prob _ = _
  erw [FiniteLaw.prob_sigma]
  unfold classMass
  apply congrArg (FiniteLaw.expect _)
  funext T
  apply FiniteLaw.prob_congr
  intro x
  let e := codeEquiv (Filled p T x) (PrimaryComponent.isAddPGroup _ p)
  let f := codeEquiv G hG
  constructor
  · rintro ⟨i⟩
    exact ⟨e.trans (i.trans f.symm)⟩
  · rintro ⟨i⟩
    exact ⟨e.symm.trans (i.trans f)⟩

/-- The moment-determinacy step of A(a) for arbitrary actual kernels. -/
theorem quotientLaw_of_moments (K : SamplingScheme u)
    (hm : ∀ C : FinitePGroupCode p,
      Tendsto (fun k => quotientMoment p (K k) C.Carrier) atTop
        (𝓝 (((Fintype.card C.Carrier : ℝ)^u)⁻¹))) : QuotientLaw p K := by
  let M := fun k => groupModel p (K k)
  let a := fun C : FinitePGroupCode p => ((Fintype.card C.Carrier : ℝ)^u)⁻¹
  have hb (C) : a C ≤ 1 := by
    apply inv_le_one_of_one_le₀
    apply one_le_pow₀
    exact_mod_cast (Fintype.card_pos (α := C.Carrier))
  have hM (C) : Tendsto (fun k => (M k).surMoment C.Carrier) atTop (𝓝 (a C)) := by
    simpa only [M, a, model_moment] using hm C
  have hN (C : FinitePGroupCode p) : Tendsto (fun k => (referenceModel p u k).surMoment C.Carrier)
      atTop (𝓝 (a C)) := by
    simpa only [a, Nat.card_eq_fintype_card] using referenceModel_surMoment_limit u C.Carrier C.isAddPGroup
  intro G _ _ hG
  let C := codeOf G hG
  let e := codeEquiv G hG
  have hc := isoProb_tendsto_of_same_moments M (referenceModel p u) a hb hM hN C
    (clMass p u C) (referenceModel_isoProb_limit u C)
  have hcard : Nat.card C.Carrier = Nat.card G := Nat.card_congr e.symm.toEquiv
  have haut : Nat.card (C.Carrier ≃+ C.Carrier) = Nat.card (G ≃+ G) :=
    Nat.card_congr (additiveAutEquiv e).symm
  unfold clMass at hc
  rw [hcard, haut] at hc
  exact hc.congr (fun k => model_classMass (K k) G hG)

/-- The excess of a scalar rank moment bounds the probability of a defect.
The lower gap can be used for either of the paper's two matrices. -/
theorem defect_mass_le_excess {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (bad : Ω → Prop) (score : Ω → ℝ) (baseline gap : ℝ)
    (h : ∀ ω, (if bad ω then gap else 0) ≤ score ω - baseline) :
    gap * μ.prob bad ≤ μ.expect score - baseline := by
  classical
  have hm := FiniteLaw.expect_mono μ h
  rw [FiniteLaw.expect_sub, FiniteLaw.expect_const] at hm
  have hi : (fun ω => if bad ω then gap else 0) =
      (fun ω => gap * (if bad ω then 1 else 0)) := by
    funext ω
    by_cases hb : bad ω <;> simp [hb]
  rwa [hi, FiniteLaw.expect_const_mul, FiniteLaw.expect_indicator] at hm

/-- The scalar formula in §3 uses every rank, including deficient patterns. -/
theorem scalar_rank_gap {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (r : Ω → ℕ) (u : ℕ) (hr : ∀ x, r x ≤ u) {b : ℝ} (hb : 1 < b) :
    ((b-1)/b^u) * μ.prob (fun x => r x < u) ≤
      μ.expect (fun x => 1 / b^(r x)) - 1/b^u := by
  classical
  apply defect_mass_le_excess
  intro x
  by_cases h : r x < u
  · rw [if_pos h]
    have hp : b^(r x + 1) ≤ b^u := pow_le_pow_right₀ hb.le (by omega)
    rw [pow_succ] at hp
    have hdiv : b / b^u ≤ 1 / b^(r x) := by
      apply (div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)).mpr
      simpa [mul_comm] using hp
    rw [sub_div]
    linarith
  · have he : r x = u := le_antisymm (hr x) (Nat.le_of_not_gt h)
    simp [h, he]

end Hypertrees.Manuscript
