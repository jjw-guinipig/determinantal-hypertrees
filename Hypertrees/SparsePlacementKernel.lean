import Hypertrees.SparseSequentialSum
import Hypertrees.SparseOrientedCharge
import Hypertrees.SparseForestCounting

/-!
# Actual endpoint and group-label kernels for forest placement

A placement choice specifies two ordered vertices and a group label.
Ordinary parents allow either of their two endpoints as the common vertex;
the auxiliary parent allows both endpoints to vary. The current graph is
the union of the initial marked graph and the actual previous choices.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparsePlacementKernel

open SparseForestCharge SparseForestCounting

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Ordered endpoints and their outgoing group label. Zero labels and repeated
endpoints are admitted in the ambient finite type for an upper bound. -/
abbrev Choice (n : ℕ) (G : Type*) := Fin n × Fin n × G

def graph (S : SimpleGraph (Fin n)) {k : ℕ} (x : Fin k → Choice n G) :
    SimpleGraph (Fin n) :=
  S ⊔ ⨆ i : Fin k, SimpleGraph.edge (x i).1 (x i).2.1

/-- Exponential cost paid by the actual current graph. -/
def chargeFactor (S : SimpleGraph (Fin n)) (lam : ℝ) (a : Choice n G) : ℝ :=
  Real.exp (6*charge S a.1 a.2.1/lam)

/-- An ordinary parent has two possible common endpoints. Its label is read
outwards, hence the minus sign at its second endpoint. -/
def ordinaryCost (S : SimpleGraph (Fin n)) (lam : ℝ)
    (b a : Choice n G) : ℝ :=
  if a.2.2 = 0 then 0 else
    ((if a.1 = b.1 then lam + if a.2.2 = b.2.2 then 1 else 0 else 0) +
      (if a.1 = b.2.1 then lam + if a.2.2 = -b.2.2 then 1 else 0 else 0)) *
        chargeFactor S lam a

/-- Each ordered placement of a child of the auxiliary root has weight `lam`. -/
def auxiliaryCost (S : SimpleGraph (Fin n)) (lam : ℝ) (a : Choice n G) : ℝ :=
  if a.2.2 = 0 then 0 else lam * chargeFactor S lam a

def commonCost (n : ℕ) (G : Type*) [Fintype G] (lam δ : ℝ) : ℝ :=
  2*(1+((Fintype.card G : ℝ)-1)*lam)*n*(1+δ*(Real.exp (18/lam)-1))

def rootRatio (n : ℕ) (G : Type*) [Fintype G] (lam : ℝ) : ℝ :=
  (n : ℝ)*((Fintype.card G : ℝ)-1)*lam /
    (2*(1+((Fintype.card G : ℝ)-1)*lam))

theorem ordinaryCost_nonneg (S : SimpleGraph (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (b a : Choice n G) : 0 ≤ ordinaryCost S lam b a := by
  unfold ordinaryCost chargeFactor
  split_ifs <;> positivity

theorem auxiliaryCost_nonneg (S : SimpleGraph (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (a : Choice n G) : 0 ≤ auxiliaryCost S lam a := by
  unfold auxiliaryCost chargeFactor
  split_ifs <;> positivity

/-- The label sum bound also holds for a zero parent label, which can occur
only in the deliberately enlarged space of invalid placement histories. -/
theorem sum_child_label_cost_le (a : G) (lam : ℝ) :
    (∑ c ∈ Finset.univ.erase (0 : G), (lam + if c = a then 1 else 0)) ≤
      1+((Fintype.card G : ℝ)-1)*lam := by
  by_cases ha : a = 0
  · subst a
    have he : ∀ c ∈ Finset.univ.erase (0 : G), (lam + if c = 0 then 1 else 0) = lam := by
      intro c hc
      simp only [Finset.mem_erase] at hc
      simp [hc.1]
    rw [Finset.sum_congr rfl he]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : G)),
      Finset.card_univ, nsmul_eq_mul]
    rw [Nat.cast_sub (show 1 ≤ Fintype.card G from Fintype.card_pos), Nat.cast_one]
    linarith
  · exact (sum_child_label_cost a ha lam).le

theorem sum_child_cost_le_any (S : SimpleGraph (Fin n)) (i : Fin n) (a : G)
    {lam δ : ℝ} (hlam : 0 < lam) (hdegree : (S.maxDegree : ℝ) ≤ δ*n) :
    (∑ j : Fin n, ∑ c ∈ Finset.univ.erase (0 : G),
      (lam + if c = a then 1 else 0) * Real.exp (6*charge S i j/lam)) ≤
      (1+((Fintype.card G : ℝ)-1)*lam)*n*(1+δ*(Real.exp (18/lam)-1)) := by
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hl : 0 ≤ 1+((Fintype.card G : ℝ)-1)*lam := by nlinarith
  calc
    _ ≤ ∑ j : Fin n, (1+((Fintype.card G : ℝ)-1)*lam)*Real.exp (6*charge S i j/lam) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_child_label_cost_le a lam) (Real.exp_pos _).le
    _ = (1+((Fintype.card G : ℝ)-1)*lam) * ∑ j : Fin n, Real.exp (6*charge S i j/lam) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (sum_exp_charge_le_factor S i hlam
        (by simpa using hdegree)) hl
      simpa only [Fintype.card_fin, mul_assoc] using h

theorem sum_ite_nonzero (f : G → ℝ) :
    (∑ c : G, if c = 0 then 0 else f c) = ∑ c ∈ Finset.univ.erase (0 : G), f c := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : G))]
  simp only [ite_true, add_zero]
  apply Finset.sum_congr rfl
  intro c hc
  simp [(Finset.mem_erase.mp hc).1]

/-- The complete ordinary-child sum, with the current graph held fixed. -/
theorem sum_ordinaryCost_le (S : SimpleGraph (Fin n)) (b : Choice n G)
    {lam δ : ℝ} (hlam : 0 < lam) (hdegree : (S.maxDegree : ℝ) ≤ δ*n) :
    (∑ a : Choice n G, ordinaryCost S lam b a) ≤ commonCost n G lam δ := by
  simp only [Fintype.sum_prod_type, ordinaryCost, chargeFactor]
  simp_rw [sum_ite_nonzero, add_mul, Finset.sum_add_distrib]
  have hfirst : (∑ i : Fin n, ∑ j : Fin n, ∑ c ∈ Finset.univ.erase (0 : G),
      (if i = b.1 then lam + if c = b.2.2 then 1 else 0 else 0) *
        Real.exp (6*charge S i j/lam)) =
      ∑ j : Fin n, ∑ c ∈ Finset.univ.erase (0 : G),
        (lam + if c = b.2.2 then 1 else 0)*Real.exp (6*charge S b.1 j/lam) := by
    simp only [ite_mul, zero_mul, ← Finset.sum_ite_irrel]
    simp
  have hsecond : (∑ i : Fin n, ∑ j : Fin n, ∑ c ∈ Finset.univ.erase (0 : G),
      (if i = b.2.1 then lam + if c = -b.2.2 then 1 else 0 else 0) *
        Real.exp (6*charge S i j/lam)) =
      ∑ j : Fin n, ∑ c ∈ Finset.univ.erase (0 : G),
        (lam + if c = -b.2.2 then 1 else 0)*Real.exp (6*charge S b.2.1 j/lam) := by
    simp only [ite_mul, zero_mul, ← Finset.sum_ite_irrel]
    simp
  rw [hfirst,hsecond]
  have h₁ := sum_child_cost_le_any S b.1 b.2.2 hlam hdegree
  have h₂ := sum_child_cost_le_any S b.2.1 (-b.2.2) hlam hdegree
  unfold commonCost
  linarith

theorem rootRatio_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ rootRatio n G lam := by
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold rootRatio
  positivity

theorem commonCost_nonneg {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) :
    0 ≤ commonCost n G lam δ := by
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have he : 0 ≤ Real.exp (18/lam)-1 := by
    have := Real.one_le_exp_iff.mpr (show (0 : ℝ) ≤ 18/lam by positivity)
    linarith
  unfold commonCost
  positivity

theorem rootRatio_mul_commonCost {lam δ : ℝ} (hlam : 0 < lam) :
    rootRatio n G lam * commonCost n G lam δ =
      (n : ℝ)^2*((Fintype.card G : ℝ)-1)*lam*(1+δ*(Real.exp (18/lam)-1)) := by
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc : 2*(1+((Fintype.card G : ℝ)-1)*lam) ≠ 0 := by nlinarith
  unfold rootRatio commonCost
  field_simp

/-- The auxiliary-root sum is the weighted root cost from the forest count. -/
theorem sum_auxiliaryCost_le (S : SimpleGraph (Fin n)) {lam δ : ℝ}
    (hlam : 0 < lam) (hdegree : (S.maxDegree : ℝ) ≤ δ*n) :
    (∑ a : Choice n G, auxiliaryCost S lam a) ≤
      rootRatio n G lam * commonCost n G lam δ := by
  simp only [Fintype.sum_prod_type, auxiliaryCost, chargeFactor]
  simp_rw [sum_ite_nonzero]
  rw [rootRatio_mul_commonCost hlam]
  simpa only [Fintype.card_fin] using
    sum_auxiliary_root_cost_le (A := G) S hlam (by simpa using hdegree)

end Hypertrees.SparsePlacementKernel
