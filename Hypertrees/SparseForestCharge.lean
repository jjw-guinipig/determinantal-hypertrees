import Hypertrees.SupportGram
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The local triangle charge in the sparse forest argument

The graph below is the actual nonzero-edge support. The finite charge is
the one used when a newly placed edge closes support triangles. Its sum
over possible endpoints is controlled by the maximum degree, and the
corresponding exponential sum has the precise factor used by the forest
encoding. No forest enumeration estimate is assumed in this file.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SparseForestCharge

variable {V : Type*} [Fintype V]

def common (S : SimpleGraph V) (i j : V) : Finset V :=
  S.neighborFinset i ∩ S.neighborFinset j

@[simp] theorem mem_common (S : SimpleGraph V) (i j w : V) :
    w ∈ common S i j ↔ S.Adj i w ∧ S.Adj j w := by
  simp [common]

theorem common_eq_filter (S : SimpleGraph V) (i j : V) :
    common S i j = (S.neighborFinset i).filter (fun w => w ∈ S.neighborFinset j) := by
  ext w
  simp [common]

theorem common_card_le_left (S : SimpleGraph V) (i j : V) :
    (common S i j).card ≤ S.degree i := by
  simpa [common] using Finset.card_le_card (Finset.inter_subset_left (s₁ := S.neighborFinset i)
    (s₂ := S.neighborFinset j))

theorem common_card_le_right (S : SimpleGraph V) (i j : V) :
    (common S i j).card ≤ S.degree j := by
  simpa [common] using Finset.card_le_card (Finset.inter_subset_right (s₁ := S.neighborFinset i)
    (s₂ := S.neighborFinset j))

theorem common_eq_empty_of_degree_zero_left (S : SimpleGraph V) {i : V}
    (hi : S.degree i = 0) (j : V) : common S i j = ∅ := by
  apply Finset.card_eq_zero.mp
  exact Nat.eq_zero_of_le_zero (hi ▸ common_card_le_left S i j)

theorem common_eq_empty_of_degree_zero_right (S : SimpleGraph V) (i : V) {j : V}
    (hj : S.degree j = 0) : common S i j = ∅ := by
  apply Finset.card_eq_zero.mp
  exact Nat.eq_zero_of_le_zero (hj ▸ common_card_le_right S i j)

/-- The charge before deleting the diagonal `j=i`. -/
def raw (S : SimpleGraph V) (i j : V) : ℝ :=
  2 * (common S i j).card / S.degree i +
    ∑ w ∈ common S i j, (1 : ℝ) / max (S.degree j : ℝ) (S.degree w : ℝ)

/-- The manuscript's `H_i(j)`, with `H_i(i)=0`. -/
def charge (S : SimpleGraph V) (i j : V) : ℝ :=
  if i = j then 0 else raw S i j

theorem raw_nonneg (S : SimpleGraph V) (i j : V) : 0 ≤ raw S i j := by
  unfold raw
  positivity

theorem charge_nonneg (S : SimpleGraph V) (i j : V) : 0 ≤ charge S i j := by
  unfold charge
  split_ifs
  · exact le_rfl
  · exact raw_nonneg S i j

theorem charge_le_raw (S : SimpleGraph V) (i j : V) : charge S i j ≤ raw S i j := by
  unfold charge
  split_ifs
  · exact raw_nonneg S i j
  · exact le_rfl

theorem first_term_le_two (S : SimpleGraph V) (i j : V) :
    2 * (common S i j).card / (S.degree i : ℝ) ≤ 2 := by
  by_cases hi : S.degree i = 0
  · simp [hi]
  have hi' : (0 : ℝ) < S.degree i := by exact_mod_cast Nat.pos_of_ne_zero hi
  apply (div_le_iff₀ hi').mpr
  have h : ((common S i j).card : ℝ) ≤ S.degree i := by
    exact_mod_cast common_card_le_left S i j
  linarith

theorem second_term_le_one (S : SimpleGraph V) (i j : V) :
    (∑ w ∈ common S i j, (1 : ℝ) / max (S.degree j : ℝ) (S.degree w : ℝ)) ≤ 1 := by
  by_cases hj : S.degree j = 0
  · simp [common_eq_empty_of_degree_zero_right S i hj]
  have hj' : (0 : ℝ) < S.degree j := by exact_mod_cast Nat.pos_of_ne_zero hj
  calc
    _ ≤ ∑ _w ∈ common S i j, (1 : ℝ) / S.degree j := by
      apply Finset.sum_le_sum
      intro w _
      exact one_div_le_one_div_of_le hj' (le_max_left _ _)
    _ = (common S i j).card / (S.degree j : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ 1 := by
      apply (div_le_iff₀ hj').mpr
      simpa using (show ((common S i j).card : ℝ) ≤ S.degree j from
        by exact_mod_cast common_card_le_right S i j)

theorem charge_le_three (S : SimpleGraph V) (i j : V) : charge S i j ≤ 3 := by
  apply (charge_le_raw S i j).trans
  unfold raw
  linarith [first_term_le_two S i j, second_term_le_one S i j]

/-- Count length-two walks by their middle vertex. -/
theorem sum_common_card (S : SimpleGraph V) (i : V) :
    (∑ j : V, (common S i j).card) = ∑ w ∈ S.neighborFinset i, S.degree w := by
  simp only [common_eq_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  have h (j : V) : (if w ∈ S.neighborFinset j then (1 : ℕ) else 0) =
      if j ∈ S.neighborFinset w then 1 else 0 := by
    simp only [SimpleGraph.mem_neighborFinset]
    rw [S.adj_comm]
  simp_rw [h]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun j => j ∈ S.neighborFinset w) =
      S.neighborFinset w := by ext j; simp
  rw [hfilter]
  simp

theorem sum_first_term_le (S : SimpleGraph V) (i : V) :
    (∑ j : V, 2 * (common S i j).card / (S.degree i : ℝ)) ≤ 2 * S.maxDegree := by
  by_cases hi : S.degree i = 0
  · simp [hi]
  have hi' : (0 : ℝ) < S.degree i := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hcount : (∑ j : V, (common S i j).card) ≤ S.degree i * S.maxDegree := by
    rw [sum_common_card]
    calc
      _ ≤ ∑ _w ∈ S.neighborFinset i, S.maxDegree :=
        Finset.sum_le_sum fun w _ => S.degree_le_maxDegree w
      _ = _ := by simp
  rw [← Finset.sum_div, ← Finset.mul_sum]
  apply (div_le_iff₀ hi').mpr
  have hc : (∑ j : V, ((common S i j).card : ℝ)) ≤
      (S.degree i : ℝ) * S.maxDegree := by exact_mod_cast hcount
  nlinarith

theorem sum_second_term_le (S : SimpleGraph V) (i : V) :
    (∑ j : V, ∑ w ∈ common S i j,
      (1 : ℝ) / max (S.degree j : ℝ) (S.degree w : ℝ)) ≤ S.degree i := by
  have hsw : (∑ j : V, ∑ w ∈ common S i j,
        (1 : ℝ) / max (S.degree j : ℝ) (S.degree w : ℝ)) =
      ∑ w ∈ S.neighborFinset i, ∑ j ∈ S.neighborFinset w,
        (1 : ℝ) / max (S.degree j : ℝ) (S.degree w : ℝ) := by
    simp only [common_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [S.adj_comm]
  rw [hsw]
  calc
    _ ≤ ∑ _w ∈ S.neighborFinset i, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro w hw
      have hw' : 0 < S.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        apply Finset.card_pos.mpr
        exact ⟨i, by simpa [S.adj_comm] using hw⟩
      have hwR : (0 : ℝ) < S.degree w := by exact_mod_cast hw'
      calc
        _ ≤ ∑ _j ∈ S.neighborFinset w, (1 : ℝ) / S.degree w := by
          apply Finset.sum_le_sum
          intro j _
          exact one_div_le_one_div_of_le hwR (le_max_right _ _)
        _ = 1 := by simp [div_eq_mul_inv, ne_of_gt hwR]
    _ = _ := by simp

/-- The exact endpoint-charge estimate used in the manuscript. -/
theorem sum_charge_le (S : SimpleGraph V) (i : V) :
    (∑ j : V, charge S i j) ≤ 3 * S.maxDegree := by
  calc
    _ ≤ ∑ j : V, raw S i j := Finset.sum_le_sum fun j _ => charge_le_raw S i j
    _ = (∑ j : V, 2 * (common S i j).card / (S.degree i : ℝ)) +
        (∑ j : V, ∑ w ∈ common S i j,
          (1 : ℝ) / max (S.degree j : ℝ) (S.degree w : ℝ)) :=
      Finset.sum_add_distrib
    _ ≤ 3 * S.maxDegree := by
      have hd : (S.degree i : ℝ) ≤ S.maxDegree := by exact_mod_cast S.degree_le_maxDegree i
      linarith [sum_first_term_le S i, sum_second_term_le S i]

theorem exp_le_chord {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) :
    Real.exp (t*x) ≤ 1 + x/3 * (Real.exp (3*t)-1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (3*t)) (show 0 ≤ 1-x/3 by linarith)
    (show 0 ≤ x/3 by positivity) (show 1-x/3+x/3=1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc
    Real.exp (t*x) = Real.exp (x/3*(3*t)) := by congr 1; ring
    _ ≤ 1-x/3+x/3*Real.exp (3*t) := h
    _ = _ := by ring

/-- Exponential endpoint cost for arbitrary nonnegative `t`. -/
theorem sum_exp_charge_le (S : SimpleGraph V) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    (∑ j : V, Real.exp (t * charge S i j)) ≤
      Fintype.card V + S.maxDegree * (Real.exp (3*t)-1) := by
  have he : 0 ≤ Real.exp (3*t)-1 := by
    have h := Real.one_le_exp_iff.mpr (show 0 ≤ 3*t by positivity)
    linarith
  calc
    _ ≤ ∑ j : V, (1 + charge S i j / 3 * (Real.exp (3*t)-1)) :=
      Finset.sum_le_sum fun j _ => exp_le_chord (charge_nonneg S i j) (charge_le_three S i j)
    _ = Fintype.card V + ((∑ j : V, charge S i j) / 3) * (Real.exp (3*t)-1) := by
      simp [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (show (∑ j : V, charge S i j) / 3 ≤ S.maxDegree by
          linarith [sum_charge_le S i]) he
      linarith

/-- The coefficient `1 + delta*(exp(18/lambda)-1)` in the forest encoding. -/
theorem sum_exp_charge_le_factor (S : SimpleGraph V) (i : V)
    {δ lam : ℝ} (hlam : 0 < lam)
    (hdegree : (S.maxDegree : ℝ) ≤ δ * Fintype.card V) :
    (∑ j : V, Real.exp (6 * charge S i j / lam)) ≤
      Fintype.card V * (1 + δ * (Real.exp (18/lam)-1)) := by
  have h := sum_exp_charge_le S i (t := 6/lam) (by positivity)
  have he : 0 ≤ Real.exp (18/lam)-1 := by
    have := Real.one_le_exp_iff.mpr (show (0 : ℝ) ≤ 18/lam by positivity)
    linarith
  have hd := mul_le_mul_of_nonneg_right hdegree he
  have harg : 3 * (6/lam) = 18/lam := by ring
  simp only [harg] at h
  have hmul (j : V) : 6 * charge S i j / lam = (6/lam) * charge S i j := by ring
  simp_rw [hmul]
  nlinarith

section LabelCosts

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- For a prescribed nonzero outgoing parent label, exactly one nonzero
child label carries the additional unit weight. -/
theorem sum_child_label_cost (a : A) (ha : a ≠ 0) (lam : ℝ) :
    (∑ c ∈ Finset.univ.erase (0 : A), (lam + if c = a then 1 else 0)) =
      1 + ((Fintype.card A : ℝ)-1)*lam := by
  rw [Finset.sum_add_distrib]
  have hm : a ∈ Finset.univ.erase (0 : A) := by simp [ha]
  have hs : (∑ c ∈ Finset.univ.erase (0 : A), if c = a then (1 : ℝ) else 0) = 1 := by simp [ha]
  rw [hs]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : A)),
    Finset.card_univ, nsmul_eq_mul]
  rw [Nat.cast_sub (show 1 ≤ Fintype.card A from Fintype.card_pos), Nat.cast_one]
  ring

/-- Sum all label and endpoint choices for one endpoint of an ordinary
parent edge, including the exact triangle-charge exponential factor. -/
theorem sum_child_cost_le (S : SimpleGraph V) (i : V) (a : A) (ha : a ≠ 0)
    {δ lam : ℝ} (hlam : 0 < lam)
    (hdegree : (S.maxDegree : ℝ) ≤ δ * Fintype.card V) :
    (∑ j : V, ∑ c ∈ Finset.univ.erase (0 : A),
      (lam + if c = a then 1 else 0) * Real.exp (6*charge S i j/lam)) ≤
      (1+((Fintype.card A : ℝ)-1)*lam) * Fintype.card V *
        (1+δ*(Real.exp (18/lam)-1)) := by
  have hlabel : 0 ≤ 1+((Fintype.card A : ℝ)-1)*lam := by
    have hq : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
    nlinarith
  simp_rw [← Finset.sum_mul, sum_child_label_cost a ha lam]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (sum_exp_charge_le_factor S i hlam hdegree) hlabel
  simpa only [mul_assoc] using h

/-- The two choices of common endpoint give the factor
`2*(1+(q-1)*lam)*m*xi` used in the forest encoding. -/
theorem sum_two_endpoint_child_cost_le (S : SimpleGraph V) (i₁ i₂ : V)
    (a₁ a₂ : A) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    {δ lam : ℝ} (hlam : 0 < lam)
    (hdegree : (S.maxDegree : ℝ) ≤ δ*Fintype.card V) :
    (∑ j : V, ∑ c ∈ Finset.univ.erase (0 : A),
      (lam + if c = a₁ then 1 else 0) * Real.exp (6*charge S i₁ j/lam)) +
    (∑ j : V, ∑ c ∈ Finset.univ.erase (0 : A),
      (lam + if c = a₂ then 1 else 0) * Real.exp (6*charge S i₂ j/lam)) ≤
      2*(1+((Fintype.card A : ℝ)-1)*lam)*Fintype.card V*
        (1+δ*(Real.exp (18/lam)-1)) := by
  have h₁ := sum_child_cost_le S i₁ a₁ ha₁ hlam hdegree
  have h₂ := sum_child_cost_le S i₂ a₂ ha₂ hlam hdegree
  linarith

/-- Ordered endpoints account for the auxiliary-root edge weight `2*lam`
on unordered edges. This is its complete endpoint/label cost bound. -/
theorem sum_auxiliary_root_cost_le (S : SimpleGraph V)
    {δ lam : ℝ} (hlam : 0 < lam)
    (hdegree : (S.maxDegree : ℝ) ≤ δ*Fintype.card V) :
    (∑ i : V, ∑ j : V, ∑ _c ∈ Finset.univ.erase (0 : A),
      lam * Real.exp (6*charge S i j/lam)) ≤
      (Fintype.card V : ℝ)^2 * ((Fintype.card A : ℝ)-1)*lam*
        (1+δ*(Real.exp (18/lam)-1)) := by
  have hq : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hl : 0 ≤ ((Fintype.card A : ℝ)-1)*lam := by nlinarith
  have hc : ((Finset.univ.erase (0 : A)).card : ℝ) = (Fintype.card A : ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : A)), Finset.card_univ,
      Nat.cast_sub (show 1 ≤ Fintype.card A from Fintype.card_pos), Nat.cast_one]
  simp only [Finset.sum_const, nsmul_eq_mul, hc]
  have heach (i : V) :
      (∑ j : V, ((Fintype.card A : ℝ)-1)*(lam*Real.exp (6*charge S i j/lam))) ≤
        ((Fintype.card A : ℝ)-1)*lam*Fintype.card V*
          (1+δ*(Real.exp (18/lam)-1)) := by
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (sum_exp_charge_le_factor S i hlam hdegree) hl
    simpa only [mul_assoc] using h
  calc
    _ ≤ ∑ _i : V, ((Fintype.card A : ℝ)-1)*lam*Fintype.card V*
        (1+δ*(Real.exp (18/lam)-1)) := Finset.sum_le_sum fun i _ => heach i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end LabelCosts

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- The actual support graph of a cochain. -/
def supportGraph (f : Cochain n G) : SimpleGraph (Fin n) where
  Adj i j := f i j ≠ 0
  symm := ⟨fun i j hij => by simpa [Cochain.apply_reverse f i j] using hij⟩
  loopless := ⟨fun i => by simp⟩

@[simp] theorem supportGraph_degree (f : Cochain n G) (i : Fin n) :
    (supportGraph f).degree i = Cochain.rowDegree f i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold Cochain.rowDegree
  congr 1
  ext j
  rw [SimpleGraph.mem_neighborFinset, Cochain.mem_rowSupport]
  change (f i j ≠ 0) ↔ j ≠ i ∧ f i j ≠ 0
  constructor
  · intro h
    refine ⟨?_, h⟩
    intro hj
    subst j
    exact h (Cochain.apply_self f i)
  · exact fun h => h.2

/-- The endpoint estimate applied to the manuscript's actual support degree bound. -/
theorem cochain_sum_exp_charge_le_factor (f : Cochain n G) (i : Fin n)
    {δ lam : ℝ} (hlam : 0 < lam)
    (hdegree : ∀ j, (Cochain.rowDegree f j : ℝ) ≤ δ*n) :
    (∑ j : Fin n, Real.exp (6 * charge (supportGraph f) i j / lam)) ≤
      n * (1 + δ * (Real.exp (18/lam)-1)) := by
  have hm : ((supportGraph f).maxDegree : ℝ) ≤ δ*n := by
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨j,hj⟩ := (supportGraph f).exists_maximal_degree_vertex
    rw [hj, supportGraph_degree]
    exact hdegree j
  simpa using sum_exp_charge_le_factor (supportGraph f) i hlam (by simpa using hm)

end Hypertrees.SparseForestCharge
