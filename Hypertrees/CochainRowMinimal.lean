import Hypertrees.Cochains
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Row minimality of minimum-support cochains

A gauge supported at one vertex translates exactly the labels in that row.
The support here is the actual set of increasing nonzero edges. Splitting it
into edges incident to the vertex and the remaining edges proves that a
minimum-support representative has at least as many zero labels as any other
label in each row. For finite coefficient groups this also bounds every row
degree.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.Cochain

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- The number of outgoing edges with a prescribed label, excluding the diagonal. -/
def rowMultiplicity (f : Cochain n G) (i : Fin n) (c : G) : ℕ :=
  ((Finset.univ.erase i).filter fun j => f i j = c).card

/-- The nonzero outgoing edges at a vertex. -/
def rowSupport (f : Cochain n G) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).filter fun j => f i j ≠ 0

/-- Degree in the actual support graph. -/
def rowDegree (f : Cochain n G) (i : Fin n) : ℕ := (rowSupport f i).card

@[simp] theorem mem_rowSupport (f : Cochain n G) (i j : Fin n) :
    j ∈ rowSupport f i ↔ j ≠ i ∧ f i j ≠ 0 := by
  simp [rowSupport]

/-- Zero is a most frequent label in every row. -/
def RowMinimal (f : Cochain n G) : Prop :=
  ∀ i c, rowMultiplicity f i c ≤ rowMultiplicity f i 0

/-- Change only the potential at `i`. The outgoing labels at `i` are shifted by `-c`. -/
def vertexShift (f : Cochain n G) (i : Fin n) (c : G) : Cochain n G :=
  gauge f (fun j => if j = i then c else 0)

@[simp] theorem vertexShift_apply_row (f : Cochain n G) (i j : Fin n) (c : G)
    (hji : j ≠ i) : vertexShift f i c i j = f i j - c := by
  simp [vertexShift, hji]

@[simp] theorem vertexShift_apply_off_row (f : Cochain n G) (i j k : Fin n) (c : G)
    (hji : j ≠ i) (hki : k ≠ i) : vertexShift f i c j k = f j k := by
  simp [vertexShift, hji, hki]

theorem rowMultiplicity_zero_vertexShift (f : Cochain n G) (i : Fin n) (c : G) :
    rowMultiplicity (vertexShift f i c) i 0 = rowMultiplicity f i c := by
  unfold rowMultiplicity
  congr 1
  ext j
  by_cases hji : j = i
  · simp [hji]
  · simp [hji, vertexShift_apply_row, sub_eq_zero]

theorem rowMultiplicity_zero_add_rowDegree (f : Cochain n G) (i : Fin n) :
    rowMultiplicity f i 0 + rowDegree f i = n - 1 := by
  unfold rowMultiplicity rowDegree rowSupport
  rw [Finset.card_filter_add_card_filter_not]
  simp

/-- The increasing representative of the edge from a fixed vertex. -/
private def incidentPair (i j : Fin n) : Fin n × Fin n :=
  if i < j then (i, j) else (j, i)

private theorem incidentPair_injective (i : Fin n) :
    Function.Injective (incidentPair i) := by
  intro a b h
  by_cases ha : i < a <;> by_cases hb : i < b
  · simpa [incidentPair, ha, hb] using h
  · simp only [incidentPair, ite_eq_left ha, ite_eq_right hb, Prod.mk.injEq] at h
    exact False.elim ((ne_of_lt ha) h.2.symm)
  · simp only [incidentPair, ite_eq_right ha, ite_eq_left hb, Prod.mk.injEq] at h
    exact False.elim ((ne_of_lt hb) h.2)
  · simpa [incidentPair, ha, hb] using h

private theorem incidentPair_mem_support (f : Cochain n G) (i j : Fin n) :
    incidentPair i j ∈ support f ↔ f i j ≠ 0 := by
  rcases lt_trichotomy i j with hij | hij | hji
  · simp [incidentPair, hij]
  · subst j
    simp [incidentPair]
  · simp [incidentPair, not_lt.mpr hji.le, hji, apply_reverse f i j]

private def offRowSupport (f : Cochain n G) (i : Fin n) : Finset (Fin n × Fin n) :=
  (support f).filter fun e => e.1 ≠ i ∧ e.2 ≠ i

private theorem support_split_row (f : Cochain n G) (i : Fin n) :
    support f = offRowSupport f i ∪ (rowSupport f i).image (incidentPair i) := by
  ext e
  rcases e with ⟨a, b⟩
  constructor
  · intro hab
    rcases (mem_support f a b).mp hab with ⟨hlt, hne⟩
    by_cases hai : a = i
    · subst a
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨b, (mem_rowSupport f i b).mpr ⟨ne_of_gt hlt, hne⟩,
        by simp [incidentPair, hlt]⟩
    · by_cases hbi : b = i
      · subst b
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨a, (mem_rowSupport f i a).mpr ⟨hai, ?_⟩, ?_⟩
        · simpa [apply_reverse f a i] using hne
        · simp [incidentPair, not_lt.mpr hlt.le]
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hab, hai, hbi⟩
  · intro hab
    rcases Finset.mem_union.mp hab with hab | hab
    · exact (Finset.mem_filter.mp hab).1
    · rcases Finset.mem_image.mp hab with ⟨j, hj, heq⟩
      rw [← heq]
      exact (incidentPair_mem_support f i j).mpr ((mem_rowSupport f i j).mp hj).2

private theorem support_split_row_disjoint (f : Cochain n G) (i : Fin n) :
    Disjoint (offRowSupport f i) ((rowSupport f i).image (incidentPair i)) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have hn := (Finset.mem_filter.mp he).2
  rcases Finset.mem_image.mp he' with ⟨j, hj, rfl⟩
  by_cases hij : i < j
  · exact hn.1 (by simp [incidentPair, hij])
  · exact hn.2 (by simp [incidentPair, hij])

private theorem supportCard_split_row (f : Cochain n G) (i : Fin n) :
    supportCard f = (offRowSupport f i).card + rowDegree f i := by
  unfold supportCard
  rw [support_split_row f i, Finset.card_union_of_disjoint (support_split_row_disjoint f i),
    Finset.card_image_of_injective _ (incidentPair_injective i)]
  rfl

private theorem offRowSupport_vertexShift (f : Cochain n G) (i : Fin n) (c : G) :
    offRowSupport (vertexShift f i c) i = offRowSupport f i := by
  ext e
  rcases e with ⟨a, b⟩
  by_cases hai : a = i
  · simp [offRowSupport, hai]
  · by_cases hbi : b = i
    · simp [offRowSupport, hbi]
    · simp [offRowSupport, hai, hbi, vertexShift_apply_off_row]

/-- Minimum support forces zero to be a most frequent label in each row.
This is the manuscript's row-minimality inequality. -/
theorem rowMinimal_of_minSupport (f : Cochain n G)
    (hmin : supportCard f = minSupport f) : RowMinimal f := by
  intro i c
  have hcard : supportCard f ≤ supportCard (vertexShift f i c) := by
    rw [hmin]
    exact minSupport_le_supportCard_gauge f _
  have hdeg : rowDegree f i ≤ rowDegree (vertexShift f i c) i := by
    rw [supportCard_split_row f i,
      supportCard_split_row (vertexShift f i c) i, offRowSupport_vertexShift] at hcard
    exact Nat.le_of_add_le_add_left hcard
  have hbefore := rowMultiplicity_zero_add_rowDegree f i
  have hafter := rowMultiplicity_zero_add_rowDegree (vertexShift f i c) i
  rw [rowMultiplicity_zero_vertexShift] at hafter
  omega

/-- Every cochain class has a row-minimal representative realizing its true minimum support. -/
theorem exists_rowMinimal_gauge (f : Cochain n G) :
    ∃ b : Fin n → G,
      supportCard (gauge f b) = minSupport f ∧ RowMinimal (gauge f b) := by
  obtain ⟨b, hb⟩ := exists_gauge_minSupport f
  refine ⟨b, hb, rowMinimal_of_minSupport (gauge f b) ?_⟩
  simpa using hb

variable [Fintype G]

theorem sum_rowMultiplicity (f : Cochain n G) (i : Fin n) :
    ∑ c : G, rowMultiplicity f i c = n - 1 := by
  unfold rowMultiplicity
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.erase i) (Finset.univ : Finset G) (fun j => f i j)

/-- A row-minimal cochain has degree at most `(1 - 1 / |G|) (n - 1)`;
the statement is an exact integer inequality with no division. -/
theorem RowMinimal.degree_bound {f : Cochain n G} (hf : RowMinimal f) (i : Fin n) :
    Fintype.card G * rowDegree f i ≤ (Fintype.card G - 1) * (n - 1) := by
  have hcount : n - 1 ≤ Fintype.card G * rowMultiplicity f i 0 := by
    calc
      n - 1 = ∑ c : G, rowMultiplicity f i c := (sum_rowMultiplicity f i).symm
      _ ≤ ∑ _ : G, rowMultiplicity f i 0 := Finset.sum_le_sum fun c _ => hf i c
      _ = Fintype.card G * rowMultiplicity f i 0 := by simp
  have hrow := rowMultiplicity_zero_add_rowDegree f i
  have hq : Fintype.card G - 1 + 1 = Fintype.card G :=
    Nat.sub_add_cancel (Fintype.card_pos : 0 < Fintype.card G)
  nlinarith

theorem degree_bound_of_minSupport (f : Cochain n G)
    (hmin : supportCard f = minSupport f) (i : Fin n) :
    Fintype.card G * rowDegree f i ≤ (Fintype.card G - 1) * (n - 1) :=
  (rowMinimal_of_minSupport f hmin).degree_bound i

end Hypertrees.Cochain
