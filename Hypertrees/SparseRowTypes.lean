import Hypertrees.FiniteTypes

/-!
# Row frequencies and unequal pairs

The row weights and type counts are calculated from the actual labels.
The product of empirical frequencies has total mass at most the number of
possible types. The unequal-pair identity connects these weights to the
support size under row minimality.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseRowTypes

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]

def labelCount (x : Fin m → G) (c : G) : ℕ :=
  (Finset.univ.filter (fun i => x i = c)).card

def frequency (x : Fin m → G) (c : G) : ℝ := (labelCount x c : ℝ)/m

def likelihood (x : Fin m → G) : ℝ := ∏ i : Fin m, frequency x (x i)

def unequalCount (x : Fin m → G) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if x i ≠ x j then 1 else 0

theorem frequency_nonneg (x : Fin m → G) (c : G) : 0 ≤ frequency x c := by
  unfold frequency
  positivity

theorem likelihood_nonneg (x : Fin m → G) : 0 ≤ likelihood x :=
  Finset.prod_nonneg (fun i _ => frequency_nonneg x (x i))

theorem sum_labelCount (x : Fin m → G) : ∑ c : G, labelCount x c = m := by
  simpa only [labelCount,Finset.mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_fin] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m))
      (Finset.univ : Finset G) x

theorem row_equal_unequal (x : Fin m → G) (i : Fin m) :
    (∑ j : Fin m, if x i ≠ x j then 1 else 0) + labelCount x (x i) = m := by
  unfold labelCount
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  have h (j : Fin m) :
      (if x i ≠ x j then (1 : ℕ) else 0) + (if x j = x i then 1 else 0) = 1 := by
    by_cases h : x i = x j <;> simp [h,eq_comm]
  simp_rw [h]
  simp

theorem unequal_add_sum_count (x : Fin m → G) :
    unequalCount x + (∑ i : Fin m, labelCount x (x i)) = m^2 := by
  rw [unequalCount,← Finset.sum_add_distrib]
  simp only [row_equal_unequal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,pow_two]

theorem sum_sampled_count (x : Fin m → G) :
    (∑ i : Fin m, labelCount x (x i)) = ∑ c : G, labelCount x c ^ 2 := by
  have hc (c : G) : labelCount x c ^ 2 =
      ∑ i : Fin m, if x i = c then labelCount x c else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const]
    simp only [labelCount,smul_eq_mul,pow_two]
  simp_rw [hc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem unequal_add_sum_squares (x : Fin m → G) :
    unequalCount x + (∑ c : G, labelCount x c ^ 2) = m^2 := by
  rw [← sum_sampled_count]
  exact unequal_add_sum_count x

theorem nonzero_le_unequal {G : Type*} [Fintype G] [AddCommGroup G]
    (x : Fin m → G) {a : ℕ} (h : ∀ c, labelCount x c ≤ labelCount x 0+a) :
    m*(m-labelCount x 0) ≤ unequalCount x + m*a := by
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => h (x i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  have hid := unequal_add_sum_count x
  have hzero : labelCount x 0 ≤ m := by
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hsub : m-labelCount x 0+labelCount x 0=m := Nat.sub_add_cancel hzero
  nlinarith only [hsum,hid,hsub]

theorem unit_profile_eq_frequency (x : Fin m → G) (hm : 0 < m) (c : G) :
    FiniteTypes.blockProfile (fun _ : Fin m => ()) x () c = frequency x c := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [FiniteTypes.blockProfile,FiniteTypes.blockSize,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hmR]
  change FiniteTypes.blockCount (fun _ : Fin m => ()) x () c/(m : ℝ) = _
  congr 1
  simp only [FiniteTypes.blockCount,labelCount,Finset.card_filter,true_and,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- The method-of-types row bound, including the empty row. -/
theorem sum_likelihood_le : (∑ x : Fin m → G, likelihood x) ≤
    ((m : ℝ)+1)^Fintype.card G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [likelihood]
  let b : Fin m → Unit := fun _ => ()
  have hp (x : Fin m → G) :
      (FiniteLaw.uniform : FiniteLaw (Fin m → G)) x *
          Real.exp (FiniteTypes.profileRate b (FiniteTypes.blockProfile b x)) = likelihood x := by
    have he := FiniteTypes.uniform_mass_eq_exp_mul_product b x
      (FiniteTypes.blockProfile b x) (FiniteTypes.has_blockProfile b x)
    rw [he]
    rw [mul_comm (Real.exp _) (FiniteLaw.independentProduct _ _),mul_assoc,← Real.exp_add]
    simp only [neg_add_cancel,Real.exp_zero,mul_one]
    change (∏ i : Fin m, FiniteTypes.blockProfile b x (b i) (x i)) =
      ∏ i : Fin m, frequency x (x i)
    apply Finset.prod_congr rfl
    intro i _
    exact unit_profile_eq_frequency x hm (x i)
  have h := FiniteTypes.expect_exp_profileRate_le (G := G) b
  simpa only [FiniteLaw.expect,hp,Fintype.card_fin,Fintype.card_unit,one_mul] using h

end Hypertrees.SparseRowTypes
