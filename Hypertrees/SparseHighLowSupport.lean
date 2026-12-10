import Hypertrees.SparseLowDefect

/-!
# Support size from row minimality and unequal high-row pairs

The cochain support splits exactly into its two diagonal blocks and the
cross rows. Row minimality bounds every cross-row label count by the zero
count plus the number of high vertices. Summing the unequal-pair identity
then pays for all cross support.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseHighLow

open Cochain SupportGram SupportProjection SparseRowTypes

variable {n h m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def crossSupport (x : Fin h → Fin m → G) : ℕ :=
  ∑ i : Fin h, (Finset.univ.filter (fun u => x i u ≠ 0)).card

theorem crossSupport_cast (x : Fin h → Fin m → G) :
    (crossSupport x : ℝ) = ∑ i : Fin h, ∑ u : Fin m, if x i u ≠ 0 then 1 else 0 := by
  simp only [crossSupport,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem nonzeroCount_eq (x : Fin m → G) :
    (Finset.univ.filter (fun u => x u ≠ 0)).card = m-labelCount x 0 := by
  have h := Finset.card_filter_add_card_filter_not (p := fun u => x u=0)
    (s := (Finset.univ : Finset (Fin m)))
  simp only [Finset.card_univ,Fintype.card_fin] at h
  change labelCount x 0 + (Finset.univ.filter (fun u => x u ≠ 0)).card = m at h
  omega

theorem supportCard_partition (f : Cochain n G) (H : Finset (Fin n)) :
    supportCard f = supportCard (restrictTo f H) + supportCard (restrictTo f (lowVertices H)) +
      crossSupport (crossLabels f H) := by
  have he : (∑ i : Fin n, ∑ j : Fin n, supportAdjacency f i j) =
      2*(supportCard (restrictTo f H) : ℝ) +
        2*(supportCard (restrictTo f (lowVertices H)) : ℝ) +
          2*(crossSupport (crossLabels f H) : ℝ) := by
    have hsplit (i : Fin n) := sum_partitionVertices H (fun j => supportAdjacency f i j)
    rw [sum_partitionVertices H]
    simp_rw [hsplit,Finset.sum_add_distrib]
    have hHH : (∑ i : Fin H.card, ∑ j : Fin H.card,
        supportAdjacency f (orderedVertices H i) (orderedVertices H j)) =
          2*(supportCard (restrictTo f H) : ℝ) := supportAdjacency_sum (restrictTo f H)
    have hOO : (∑ i : Fin (lowVertices H).card, ∑ j : Fin (lowVertices H).card,
        supportAdjacency f (orderedVertices (lowVertices H) i) (orderedVertices (lowVertices H) j)) =
          2*(supportCard (restrictTo f (lowVertices H)) : ℝ) :=
      supportAdjacency_sum (restrictTo f (lowVertices H))
    have hHO : (∑ i : Fin H.card, ∑ j : Fin (lowVertices H).card,
        supportAdjacency f (orderedVertices H i) (orderedVertices (lowVertices H) j)) =
          (crossSupport (crossLabels f H) : ℝ) := (crossSupport_cast (crossLabels f H)).symm
    have hOH : (∑ i : Fin (lowVertices H).card, ∑ j : Fin H.card,
        supportAdjacency f (orderedVertices (lowVertices H) i) (orderedVertices H j)) =
          (crossSupport (crossLabels f H) : ℝ) := by
      rw [Finset.sum_comm]
      simp_rw [supportAdjacency_symm f (orderedVertices H _)]
      exact hHO
    rw [hHH,hOO,hHO,hOH]
    ring
  rw [supportAdjacency_sum] at he
  have hr : (supportCard f : ℝ) = supportCard (restrictTo f H) +
      supportCard (restrictTo f (lowVertices H)) + crossSupport (crossLabels f H) := by linarith
  exact_mod_cast hr

theorem low_high_ne (H : Finset (Fin n)) (i : Fin H.card) (u : Fin (lowVertices H).card) :
    orderedVertices (lowVertices H) u ≠ orderedVertices H i := by
  have hu : orderedVertices (lowVertices H) u ∉ H :=
    Finset.mem_compl.mp (orderedVertices_mem (lowVertices H) u)
  intro heq
  exact hu (heq ▸ orderedVertices_mem H i)

theorem rowMultiplicity_as_sum (f : Cochain n G) (i : Fin n) (c : G) :
    rowMultiplicity f i c = ∑ j : Fin n, if j ≠ i ∧ f i j = c then 1 else 0 := by
  unfold rowMultiplicity
  have he : (Finset.univ.erase i).filter (fun j => f i j=c) =
      Finset.univ.filter (fun j => j ≠ i ∧ f i j=c) := by ext j; simp
  rw [he,Finset.card_filter]

theorem rowMultiplicity_partition (f : Cochain n G) (H : Finset (Fin n))
    (i : Fin H.card) (c : G) :
    rowMultiplicity f (orderedVertices H i) c =
      rowMultiplicity (restrictTo f H) i c + labelCount (crossLabels f H i) c := by
  rw [rowMultiplicity_as_sum,sum_partitionVertices H]
  rw [rowMultiplicity_as_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have heq : orderedVertices H j = orderedVertices H i ↔ j=i :=
      (orderedVertices H).injective.eq_iff
    simp only [restrictTo_apply,ne_eq,heq]
  · simp only [labelCount,Finset.card_filter,crossLabels]
    apply Finset.sum_congr rfl
    intro u _
    have hne : orderedVertices (lowVertices H) u ≠ orderedVertices H i := low_high_ne H i u
    split_ifs with hleft hright hright
    · rfl
    · exact (hright hleft.2).elim
    · exact (hleft ⟨hne,hright⟩).elim
    · rfl

theorem rowMinimal_crossCount_le (f : Cochain n G) (hf : RowMinimal f)
    (H : Finset (Fin n)) (i : Fin H.card) (c : G) :
    labelCount (crossLabels f H i) c ≤ labelCount (crossLabels f H i) 0 + H.card := by
  have hm := hf (orderedVertices H i) c
  rw [rowMultiplicity_partition,rowMultiplicity_partition] at hm
  have hrow := rowMultiplicity_zero_add_rowDegree (restrictTo f H) i
  omega

theorem crossSupport_le_unequal (f : Cochain n G) (hf : RowMinimal f)
    (H : Finset (Fin n)) :
    ((lowVertices H).card : ℝ)*crossSupport (crossLabels f H) ≤
      2*crossMass (crossLabels f H) + (lowVertices H).card*(H.card : ℝ)^2 := by
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin H.card))) =>
    nonzero_le_unequal (crossLabels f H i) (rowMinimal_crossCount_le f hf H i))
  simp_rw [← nonzeroCount_eq] at hs
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  change (lowVertices H).card * crossSupport (crossLabels f H) ≤
    (∑ i : Fin H.card, unequalCount (crossLabels f H i)) +
      (lowVertices H).card*(H.card*H.card) at hs
  have hsR : ((lowVertices H).card : ℝ) * crossSupport (crossLabels f H) ≤
    (∑ i : Fin H.card, (unequalCount (crossLabels f H i) : ℝ)) +
      (lowVertices H).card*(H.card*(H.card : ℝ)) := by exact_mod_cast hs
  rw [rowUnequal_sum_eq_two_crossMass] at hsR
  nlinarith only [hsR]

/-- The support-size control needed to convert the low determinant loss and
row unequal-pair loss into an exponential in the whole support. -/
theorem supportCard_le_low_and_cross (f : Cochain n G) (hf : RowMinimal f)
    (H : Finset (Fin n)) (hm : 0 < (lowVertices H).card) :
    (supportCard f : ℝ) ≤ supportCard (restrictTo f (lowVertices H)) +
      2*(H.card : ℝ)^2 + 2*crossMass (crossLabels f H)/(lowVertices H).card := by
  have hH : (supportCard (restrictTo f H) : ℝ) ≤ (H.card : ℝ)^2 := by
    simpa only [pow_two,Nat.cast_mul] using
      (Nat.cast_le (α := ℝ)).mpr (supportCard_le_square (restrictTo f H))
  have hsplit : (supportCard f : ℝ) = supportCard (restrictTo f H) +
      supportCard (restrictTo f (lowVertices H)) + crossSupport (crossLabels f H) := by
    exact_mod_cast supportCard_partition f H
  have hc := crossSupport_le_unequal f hf H
  have hmR : (0 : ℝ) < (lowVertices H).card := Nat.cast_pos.mpr hm
  have hx : (crossSupport (crossLabels f H) : ℝ) ≤
      2*crossMass (crossLabels f H)/(lowVertices H).card+(H.card : ℝ)^2 := by
    calc
      _ ≤ (2*crossMass (crossLabels f H)+(lowVertices H).card*(H.card : ℝ)^2)/
          (lowVertices H).card := (le_div_iff₀ hmR).mpr (by nlinarith only [hc])
      _ = _ := by field_simp
  linarith only [hH,hsplit,hx]

end Hypertrees.SparseHighLow
