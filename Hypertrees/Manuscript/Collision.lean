import Hypertrees.Manuscript.Model

open scoped BigOperators Classical
noncomputable section

namespace Hypertrees.Manuscript

/-- The same marked value in two independent copies counts the squared masses
of the pushforward law. The copies encompass the whole tuple. -/
theorem collision_probability {Ω α : Type*} [Fintype Ω] [Fintype α]
    (ν : FiniteLaw Ω) (f : Ω → α) :
    (FiniteLaw.prod ν ν).prob (fun xy => f xy.1 = f xy.2) =
      ∑ y, (FiniteLaw.map f ν y)^2 := by
  classical
  let μ := FiniteLaw.prod ν ν
  have hsplit (xy : Ω × Ω) :
      (if f xy.1 = f xy.2 then μ xy else 0) =
        ∑ y : α, if f xy.1 = y ∧ f xy.2 = y then μ xy else 0 := by
    rw [Finset.sum_eq_single (f xy.1)]
    · by_cases h : f xy.1 = f xy.2 <;> simp [h, eq_comm]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  change (∑ xy, if f xy.1 = f xy.2 then μ xy else 0) = _
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (FiniteLaw.prod ν ν).prob (fun xy => f xy.1 = y ∧ f xy.2 = y) := by
      unfold FiniteLaw.prob
      apply Finset.sum_congr rfl
      intro xy _
      by_cases h : f xy.1 = y ∧ f xy.2 = y <;> simp [h,μ]
    _ = _ := by
      rw [FiniteLaw.prob_prod_and ν ν (fun x => f x = y) (fun x => f x = y),pow_two]
      have hy := FiniteLaw.prob_map f ν (fun a => a = y)
      rw [FiniteLaw.prob_eq] at hy
      rw [hy]

/-- The collision excess over the uniform baseline is the squared ℓ² error. -/
theorem collision_excess {α : Type*} [Fintype α] [Nonempty α] (μ : FiniteLaw α) :
    ∑ y, (μ y - (FiniteLaw.uniform : FiniteLaw α) y)^2 =
      (∑ y, (μ y)^2) - (Fintype.card α : ℝ)⁻¹ := by
  classical
  let c : ℝ := (Fintype.card α : ℝ)⁻¹
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm (y : α) :
      (μ y - (FiniteLaw.uniform : FiniteLaw α) y)^2 =
      (μ y)^2 - μ y * (2*c) + c^2 := by
    change (μ y - c)^2 = _
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.total]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul, c]
  field_simp <;> ring

end Hypertrees.Manuscript
