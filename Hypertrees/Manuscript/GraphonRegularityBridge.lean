import Hypertrees.QuantitativeEstimates
import Hypertrees.RegularTraceGap
import Hypertrees.DescentHadamard

/-!
# Triangle regularity and support regularity

The manuscript's quotient triangle-support condition is sandwiched between
the existing support-regular conditions. All proofs in this file are finite;
no graphon analytic input is used.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

namespace Hypertrees

namespace Cochain

variable {n : ℕ} {G : Type*} [AddCommGroup G]

@[simp] theorem triangleSupportCard_gauge (f : Cochain n G) (b : Fin n → G) :
    triangleSupportCard (gauge f b) = triangleSupportCard f := by
  simp only [triangleSupportCard, triangleSupport, curl_gauge]

private theorem triangleSupportCard_eq_sum_triangles (f : Cochain n G) :
    triangleSupportCard f =
      ∑ t : Triangle n, if curl f t.val.1 t.val.2.1 t.val.2.2 ≠ 0 then 1 else 0 := by
  change _ = ∑ t : {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}, _
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2))
    (by simp) (fun t => if curl f t.1 t.2.1 t.2.2 ≠ 0 then (1 : ℕ) else 0)]
  simp only [triangleSupportCard, triangleSupport, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp_all

private theorem triangleSupportCard_eq_sum_triangles_real (f : Cochain n G) :
    (triangleSupportCard f : ℝ) =
      ∑ t : Triangle n, if curl f t.val.1 t.val.2.1 t.val.2.2 ≠ 0 then 1 else 0 := by
  rw [triangleSupportCard_eq_sum_triangles]
  push_cast
  rfl

private theorem supportCard_eq_sum_edges (f : Cochain n G) :
    supportCard f =
      ∑ e : Edge n, if f e.val.1 e.val.2 ≠ 0 then 1 else 0 := by
  change _ = ∑ e : {e : Fin n × Fin n // e.1 < e.2}, _
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2))
    (by simp) (fun e => if f e.1 e.2 ≠ 0 then (1 : ℕ) else 0)]
  simp only [supportCard, support, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp_all

private theorem supportCard_eq_sum_edges_real (f : Cochain n G) :
    (supportCard f : ℝ) =
      ∑ e : Edge n, if f e.val.1 e.val.2 ≠ 0 then 1 else 0 := by
  rw [supportCard_eq_sum_edges]
  push_cast
  rfl

private theorem boundary_row_energy (e : Edge n) :
    (∑ t : Triangle n, (BoundaryMatrices.triangleBoundary n e t)^2) =
      (n : ℝ) - 2 := by
  have h := congrFun₂ (BoundaryMatrices.complete_boundary_hodge (n := n)) e e
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, BoundaryMatrices.lower_gram_diag] at h
  have heq := eq_sub_iff_add_eq.mpr h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using heq

private theorem exists_support_edge_on_nonzero_triangle
    (f : Cochain n G) (t : Triangle n)
    (ht : curl f t.val.1 t.val.2.1 t.val.2.2 ≠ 0) :
    ∃ e : Edge n, f e.val.1 e.val.2 ≠ 0 ∧
      (BoundaryMatrices.triangleBoundary n e t)^2 = 1 := by
  rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
  have hik := lt_trans hij hjk
  by_cases h₁ : f i j = 0
  · by_cases h₂ : f j k = 0
    · have h₃ : f i k ≠ 0 := by
        intro h₃
        exact ht (by simp [curl, h₁, h₂, h₃])
      refine ⟨⟨(i,k), hik⟩, h₃, ?_⟩
      simp [BoundaryMatrices.triangleBoundary, ne_of_lt hij, ne_of_gt hjk]
    · refine ⟨⟨(j,k), hjk⟩, h₂, ?_⟩
      simp [BoundaryMatrices.triangleBoundary, ne_of_gt hij, ne_of_gt hjk]
  · refine ⟨⟨(i,j), hij⟩, h₁, ?_⟩
    simp [BoundaryMatrices.triangleBoundary, ne_of_lt hij, ne_of_lt hjk]

/-- Each nonzero-curl triangle meets a support edge, and each edge belongs
to exactly `n-2` triangles. The real form is valid at every vertex count. -/
theorem triangleSupportCard_le_supportCard_real (f : Cochain n G) :
    (triangleSupportCard f : ℝ) ≤ ((n : ℝ) - 2) * supportCard f := by
  rw [triangleSupportCard_eq_sum_triangles_real]
  calc
    _ ≤ ∑ t : Triangle n, ∑ e : Edge n,
        if f e.val.1 e.val.2 ≠ 0 then
          (BoundaryMatrices.triangleBoundary n e t)^2 else 0 := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : curl f t.val.1 t.val.2.1 t.val.2.2 ≠ 0
      · rw [ite_eq_left ht]
        obtain ⟨e, he, henergy⟩ := exists_support_edge_on_nonzero_triangle f t ht
        calc
          (1 : ℝ) = (if f e.val.1 e.val.2 ≠ 0 then
              (BoundaryMatrices.triangleBoundary n e t)^2 else 0) := by
            rw [ite_eq_left he, henergy]
          _ ≤ _ := Finset.single_le_sum
            (f := fun d : Edge n => if f d.val.1 d.val.2 ≠ 0 then
              (BoundaryMatrices.triangleBoundary n d t)^2 else 0)
            (fun d _ => by split_ifs <;> positivity) (Finset.mem_univ e)
      · rw [ite_eq_right ht]
        exact Finset.sum_nonneg (fun e _ => by split_ifs <;> positivity)
    _ = ∑ e : Edge n,
        if f e.val.1 e.val.2 ≠ 0 then (n : ℝ) - 2 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : f e.val.1 e.val.2 ≠ 0
      · simpa [he] using boundary_row_energy e
      · simp [he]
    _ = ((n : ℝ) - 2) * supportCard f := by
      rw [supportCard_eq_sum_edges_real, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp

/-- The incidence bound applies to the true minimum support by gauge invariance. -/
theorem triangleSupportCard_le_minSupport_real (f : Cochain n G) :
    (triangleSupportCard f : ℝ) ≤ ((n : ℝ) - 2) * minSupport f := by
  obtain ⟨b, hb⟩ := exists_gauge_minSupport f
  have h := triangleSupportCard_le_supportCard_real (gauge f b)
  simpa only [triangleSupportCard_gauge, hb] using h

end Cochain

namespace Manuscript

variable {G : Type*} [AddCommGroup G]

/-- The triangle-support regularity condition tested on every scalar quotient. -/
def TriangleRegular {N : ℕ} (p : ℕ) (ρ : ℝ) (f : Cochain N G) : Prop :=
  ∀ π : G →+ ZMod p, Function.Surjective π →
    ρ * (N.choose 3 : ℝ) ≤
      (Cochain.triangleSupportCard (Cochain.map π f) : ℝ)

@[simp] theorem triangleRegular_gauge_iff {N : ℕ} (p : ℕ) (ρ : ℝ)
    (f : Cochain N G) (b : Fin N → G) :
    TriangleRegular p ρ (Cochain.gauge f b) ↔ TriangleRegular p ρ f := by
  simp only [TriangleRegular, Cochain.map_gauge, Cochain.triangleSupportCard_gauge]

theorem triangleRegular_iff_of_gaugeEquivalent {N p : ℕ} {ρ : ℝ}
    {f g : Cochain N G} (h : Cochain.GaugeEquivalent f g) :
    TriangleRegular p ρ f ↔ TriangleRegular p ρ g := by
  obtain ⟨b, rfl⟩ := h
  exact (triangleRegular_gauge_iff p ρ f b).symm

def TriangleRegularClass {N : ℕ} (p : ℕ) (ρ : ℝ) : CochainClass N G → Prop :=
  Quotient.lift (TriangleRegular p ρ)
    (fun _ _ h => propext (triangleRegular_iff_of_gaugeEquivalent h))

@[simp] theorem triangleRegularClass_mk_iff {N : ℕ} (p : ℕ) (ρ : ℝ)
    (f : Cochain N G) :
    TriangleRegularClass p ρ (CochainClass.mk f) ↔ TriangleRegular p ρ f := Iff.rfl

theorem regular_half_imp_triangleRegular {N p : ℕ}
    (hN : 3 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (f : Cochain N G) :
    Cochain.Regular p (ρ / 2) f → TriangleRegular p ρ f := by
  intro hf π hπ
  have hmin := hf π hπ
  have hsimplex : (N : ℝ) * Cochain.minSupport (Cochain.map π f) ≤
      3 * Cochain.triangleSupportCard (Cochain.map π f) := by
    exact_mod_cast Cochain.simplex_support_inequality (Cochain.map π f)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmult := mul_lt_mul_of_pos_left hmin hNpos
  have hchoose := Nat.choose_le_pow_div (α := ℝ) 3 N
  norm_num [Nat.factorial] at hchoose
  have hscaled := mul_le_mul_of_nonneg_left hchoose hρ.le
  nlinarith

private theorem six_choose_three_real {N : ℕ} (hN : 3 ≤ N) :
    (6 : ℝ) * N.choose 3 = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
  have h₁ := Nat.add_one_mul_choose_eq (N - 1) 2
  have h₂ := Nat.add_one_mul_choose_eq (N - 2) 1
  have hN₁ : N - 1 + 1 = N := by omega
  have hN₂ : N - 2 + 1 = N - 1 := by omega
  rw [hN₁] at h₁
  rw [hN₂, Nat.choose_one_right] at h₂
  have h₁' : (N : ℝ) * ((N - 1).choose 2 : ℝ) = (N.choose 3 : ℝ) * 3 := by
    exact_mod_cast h₁
  have h₂' : ((N : ℝ) - 1) * ((N : ℝ) - 2) = ((N - 1).choose 2 : ℝ) * 2 := by
    have hc : ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) =
        ((N - 1).choose 2 : ℝ) * 2 := by exact_mod_cast h₂
    simpa only [Nat.cast_sub (show 1 ≤ N by omega),
      Nat.cast_sub (show 2 ≤ N by omega), Nat.cast_one, Nat.cast_ofNat] using hc
  linear_combination -2 * h₁' - (N : ℝ) * h₂'

theorem triangleRegular_imp_regular_twelfth {N p : ℕ}
    (hN : 3 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (f : Cochain N G) :
    TriangleRegular p ρ f → Cochain.Regular p (ρ / 12) f := by
  intro hf π hπ
  have ht := hf π hπ
  have hupper := Cochain.triangleSupportCard_le_minSupport_real (Cochain.map π f)
  have hc := six_choose_three_real hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNtwo : (0 : ℝ) < (N : ℝ) - 2 := by
    have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hprod : ((N : ℝ) - 2) * (ρ * (N : ℝ) * ((N : ℝ) - 1) / 6) ≤
      ((N : ℝ) - 2) * Cochain.minSupport (Cochain.map π f) := by
    calc
      _ = ρ * ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) / 6 := by ring
      _ = ρ * (N.choose 3 : ℝ) := by rw [← hc]; ring
      _ ≤ _ := ht
      _ ≤ _ := hupper
  have hlower := (mul_le_mul_iff_right₀ hNtwo).mp hprod
  have hpos : 0 < ρ * (N : ℝ) * ((N : ℝ) - 2) :=
    mul_pos (mul_pos hρ hNpos) hNtwo
  nlinarith

theorem regularClass_half_imp_triangleRegularClass {N p : ℕ}
    (hN : 3 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (c : CochainClass N G) :
    CochainClass.Regular p (ρ / 2) c → TriangleRegularClass p ρ c := by
  induction c using Quotient.inductionOn with
  | h f => exact regular_half_imp_triangleRegular hN hρ f

theorem triangleRegularClass_imp_regularClass_twelfth {N p : ℕ}
    (hN : 3 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (c : CochainClass N G) :
    TriangleRegularClass p ρ c → CochainClass.Regular p (ρ / 12) c := by
  induction c using Quotient.inductionOn with
  | h f => exact triangleRegular_imp_regular_twelfth hN hρ f

variable [Fintype G]

open CochainWeightPolynomial

theorem allTriangleLaw_prob_quotient_nonzero {N p : ℕ}
    (hN : 3 ≤ N) (f : Cochain N G) (π : G →+ ZMod p) :
    (Cochain.allTriangleLaw f hN).prob (fun g => π g ≠ 0) =
      (Cochain.triangleSupportCard (Cochain.map π f) : ℝ) / (N.choose 3 : ℝ) := by
  unfold Cochain.allTriangleLaw
  rw [FiniteLaw.prob_map]
  unfold FiniteLaw.prob
  rw [Fintype.sum_prod_type, Cochain.triangleSupportCard_eq_sum_triangles_real,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fintype.sum_bool, Cochain.orientedValue, Bool.false_eq_true,
    ↓reduceIte, FiniteLaw.prod_apply, FiniteLaw.uniform, Fintype.card_bool,
    Nat.cast_ofNat, card_triangle, map_neg, neg_ne_zero, Cochain.curl_map]
  by_cases ht : π (Cochain.curl f t.val.1 t.val.2.1 t.val.2.2) ≠ 0
  · simp [ht]
    ring
  · simp [ht]

/-- The scalar-quotient condition is exactly the manuscript's maximal-subgroup
condition for the actual fairly oriented all-triangle law. -/
theorem triangleRegular_iff_maximal_subgroups {N p : ℕ}
    [Fact p.Prime] (hG : IsAddPGroup p G)
    (hN : 3 ≤ N) (ρ : ℝ) (f : Cochain N G) :
    TriangleRegular p ρ f ↔
      ∀ H : AddSubgroup G, IsCoatom H →
        (Cochain.allTriangleLaw f hN).prob (fun g => g ∈ H) ≤ 1 - ρ := by
  let μ := Cochain.allTriangleLaw f hN
  have hchoose : (0 : ℝ) < N.choose 3 := by
    exact_mod_cast Nat.choose_pos hN
  constructor
  · intro hf H hH
    obtain ⟨π, hπ, hker⟩ := exists_surjective_zmod_killing_subgroup hG H hH.ne_top
    have hprob : ρ ≤ μ.prob (fun g => π g ≠ 0) := by
      rw [show μ = Cochain.allTriangleLaw f hN from rfl,
        allTriangleLaw_prob_quotient_nonzero hN f π]
      exact (le_div_iff₀ hchoose).mpr (hf π hπ)
    have hmono : μ.prob (fun g => π g ≠ 0) ≤ μ.prob (fun g => ¬ g ∈ H) := by
      apply FiniteLaw.prob_mono
      intro g hg hmem
      exact hg (hker hmem)
    have hsum := μ.prob_not_add_prob (fun g => g ∈ H)
    change μ.prob (fun g => g ∈ H) ≤ 1 - ρ
    linarith
  · intro hf π hπ
    have hker : π.ker ≠ ⊤ := by
      intro htop
      obtain ⟨g, hg⟩ := hπ (1 : ZMod p)
      have hz : π g = 0 := by
        have hmem : g ∈ π.ker := by rw [htop]; trivial
        exact hmem
      exact one_ne_zero (hg.symm.trans hz)
    let : Finite (AddSubgroup G) :=
      Finite.of_injective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
    obtain ⟨H, hH, hkerH⟩ := (eq_top_or_exists_le_coatom π.ker).resolve_left hker
    have hmono : μ.prob (fun g => π g = 0) ≤ μ.prob (fun g => g ∈ H) := by
      apply FiniteLaw.prob_mono
      intro g hg
      exact hkerH hg
    have hbound := hf H hH
    change μ.prob (fun g => g ∈ H) ≤ 1 - ρ at hbound
    have hsum := μ.prob_not_add_prob (fun g => π g = 0)
    have hprob : ρ ≤ μ.prob (fun g => π g ≠ 0) := by linarith
    apply (le_div_iff₀ hchoose).mp
    rw [← allTriangleLaw_prob_quotient_nonzero hN f π]
    exact hprob

def triangleRegularMass (p : ℕ) (ρ : ℝ) (n : ℕ)
    (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  ∑ c : CochainClass (n+1) G, if TriangleRegularClass p ρ c then
    CochainMoments.descentProbability (BoundaryModel.law n) c else 0

def triangleFarMass (p : ℕ) (ρ η : ℝ) (n : ℕ)
    (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  ∑ c : CochainClass (n+1) G,
    if TriangleRegularClass p ρ c ∧ η ≤ CochainClass.characterNorm c then
      CochainMoments.descentProbability (BoundaryModel.law n) c else 0

/-- The actual determinant weights preserve both regularity inclusions. -/
theorem triangleRegularMass_sandwich (p : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (hn : 2 ≤ n) :
    regularMass p (ρ / 2) n G ≤ triangleRegularMass p ρ n G ∧
      triangleRegularMass p ρ n G ≤ regularMass p (ρ / 12) n G := by
  have hN : 3 ≤ n+1 := by omega
  constructor
  · unfold regularMass triangleRegularMass
    apply Finset.sum_le_sum
    intro c _
    by_cases hR : CochainClass.Regular p (ρ / 2) c
    · have hT := regularClass_half_imp_triangleRegularClass hN hρ c hR
      simp only [hR, hT, ite_true, le_refl]
    · simp only [hR, ite_false]
      split_ifs
      · exact (BoundaryModel.law n).prob_nonneg _
      · rfl
  · unfold regularMass triangleRegularMass
    apply Finset.sum_le_sum
    intro c _
    by_cases hT : TriangleRegularClass p ρ c
    · have hR := triangleRegularClass_imp_regularClass_twelfth hN hρ c hT
      simp only [hR, hT, ite_true, le_refl]
    · simp only [hT, ite_false]
      split_ifs
      · exact (BoundaryModel.law n).prob_nonneg _
      · rfl

theorem triangleFarMass_le_support_far (p : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (η : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    triangleFarMass p ρ η n G ≤ farRegularMass p (ρ / 12) η n G := by
  unfold triangleFarMass farRegularMass
  apply Finset.sum_le_sum
  intro c _
  by_cases hT : TriangleRegularClass p ρ c ∧ η ≤ CochainClass.characterNorm c
  · have hR := triangleRegularClass_imp_regularClass_twelfth (by omega) hρ c hT.1
    have hF : c ∈ farRegularSet p (ρ / 12) η n G := ⟨hR, hT.2⟩
    simp [hT, hF]
  · simp only [hT, ite_false]
    split_ifs
    · exact (BoundaryModel.law n).prob_nonneg _
    · rfl

/-- A route-independent transfer of the quantitative regular-mass conclusion.
The same constant works for every fixed triangle-regularity threshold. -/
theorem triangle_regular_mass_fourth_of_regular_mass (p : ℕ)
    (hMass : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 →
      ∀ᶠ n : ℕ in atTop,
        |regularMass p ρ n G - 1| ≤ C / ((n : ℝ) + 1)^4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 →
      ∀ᶠ n : ℕ in atTop,
        |triangleRegularMass p ρ n G - 1| ≤ C / ((n : ℝ) + 1)^4 := by
  obtain ⟨C, hC, hMass⟩ := hMass
  refine ⟨C, hC, ?_⟩
  intro ρ hρ hρsmall
  filter_upwards [hMass (ρ / 2) (by linarith) (by linarith),
    hMass (ρ / 12) (by linarith) (by linarith),
    eventually_ge_atTop (2 : ℕ)] with n hloerr hhierr hn
  obtain ⟨hlo, hhi⟩ := triangleRegularMass_sandwich (G := G) p hρ hn
  exact abs_le.mpr
    ⟨(abs_le.mp hloerr).1.trans (sub_le_sub_right hlo 1),
      (sub_le_sub_right hhi 1).trans (abs_le.mp hhierr).2⟩

/-- The finite-cochain proof also yields the triangle-regular mass estimate.
This declaration is not a graphon proof. -/
theorem triangle_regular_mass_fourth_finite {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 →
      ∀ᶠ n : ℕ in atTop,
        |triangleRegularMass p ρ n G - 1| ≤ C / ((n : ℝ) + 1)^4 :=
  triangle_regular_mass_fourth_of_regular_mass p
    (QuantitativeEstimates.regular_mass_fourth hG hq)

theorem triangle_far_mass_of_support_far (p : ℕ) {ρ η : ℝ} (hρ : 0 < ρ)
    (hFar : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      farRegularMass p (ρ / 12) η n G ≤
        Real.exp (-c * ((n : ℝ) + 1)^2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      triangleFarMass p ρ η n G ≤ Real.exp (-c * ((n : ℝ) + 1)^2) := by
  obtain ⟨c, hc, hFar⟩ := hFar
  refine ⟨c, hc, ?_⟩
  filter_upwards [hFar, eventually_ge_atTop (2 : ℕ)] with n hn hN
  exact (triangleFarMass_le_support_far (G := G) p hρ η hN).trans hn

end Manuscript
end Hypertrees
