import Hypertrees.SupportRestrictionDeterminant
import Hypertrees.SupportPlacementSubsets
import Hypertrees.SupportBicyclic
import Hypertrees.SupportPaddingWeight
import Hypertrees.SupportBlockComparison
import Hypertrees.SparseMassSummation
import Hypertrees.PlacementBinomial

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Hypertrees.SupportPlacement

open SupportGram SupportSplit SparseHighLow SupportProjection
variable {G : Type*} [AddCommGroup G] [Fintype G]

def gramAt {n : ℕ} (s : ℕ) (f : Cochain n G) : ℝ :=
  if Cochain.supportCard f = s then (gram f).det else 0

def gramSum (G : Type*) [AddCommGroup G] [Fintype G] (s n : ℕ) : ℝ :=
  ∑ f : Cochain n G, gramAt s f

theorem gramAt_nonneg {n : ℕ} (s : ℕ) (f : Cochain n G) : 0 ≤ gramAt s f := by
  unfold gramAt
  split <;> first | exact gram_det_nonneg _ | exact le_rfl

theorem gramSum_nonneg (s n : ℕ) : 0 ≤ gramSum G s n :=
  Finset.sum_nonneg (fun f _ => gramAt_nonneg s f)

theorem sum_on_subset {n : ℕ} (s : ℕ) (O : Finset (Fin n)) :
    (∑ f : Cochain n G, if active f ⊆ O then gramAt s f else 0) = gramSum G s O.card := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun f : Cochain n G => active f ⊆ O) _ (by simp) (gramAt s)]
  apply Fintype.sum_equiv (supportedEquiv O)
  intro f
  simp only [gramAt, supportedEquiv, Equiv.coe_fn_mk,
    supportCard_restrict f.val O f.property, ← gram_det_restrict f.val O f.property]

/-- Count ambient subsets using a uniform bound on the active vertex count. -/
theorem gramSum_placement_of_active_bound {n b s v : ℕ}
    (hsb : v ≤ b) (hbn : b ≤ n)
    (hactive : ∀ f : Cochain n G, gramAt s f ≠ 0 → (active f).card ≤ v) :
    (b.choose v : ℝ) * gramSum G s n ≤ (n.choose v : ℝ) * gramSum G s b := by
  have h := weighted_containing_subsets (active (G := G) (n := n)) (gramAt s) hsb hbn
    (gramAt_nonneg s) hactive
  simp_rw [sum_on_subset] at h
  have h' : ((n-v).choose (b-v) : ℝ) * gramSum G s n ≤ (n.choose b : ℝ) * gramSum G s b := by
    calc
      _ ≤ ∑ O ∈ vertexSubsets n b, gramSum G s O.card := h
      _ = ∑ O ∈ vertexSubsets n b, gramSum G s b :=
        Finset.sum_congr rfl (fun O hO => by rw [(mem_vertexSubsets (O := O)).mp hO])
      _ = _ := by simp
  have hchoose : (n.choose b : ℝ) * b.choose v = n.choose v * (n-v).choose (b-v) := by
    exact_mod_cast Nat.choose_mul (n := n) hsb
  have hh := mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ b.choose v by positivity)
  have hvn : 0 < ((n-v).choose (b-v) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply le_of_mul_le_mul_left _ hvn
  calc
    _ = ((n-v).choose (b-v) * gramSum G s n) * b.choose v := by ring
    _ ≤ _ := hh
    _ = _ := by linear_combination gramSum G s b * hchoose

theorem gramSum_placement (hodd : Odd (Fintype.card G)) {n b s : ℕ}
    (hs : 0 < s) (hsb : s-1 ≤ b) (hbn : b ≤ n) :
    (b.choose (s-1) : ℝ) * gramSum G s n ≤ (n.choose (s-1) : ℝ) * gramSum G s b := by
  apply gramSum_placement_of_active_bound hsb hbn
  intro f hf
  unfold gramAt at hf
  split at hf
  next he =>
    rw [← he] at hs ⊢
    exact active_card_le_support_sub_one hodd f hf hs
  next => contradiction

theorem gramSum_placement_two (hodd : Odd (Fintype.card G)) {n b s : ℕ}
    (hs : 0 < s) (hsb : s-2 ≤ b) (hbn : b ≤ n) :
    (b.choose (s-2) : ℝ) * gramSum G s n ≤ (n.choose (s-2) : ℝ) * gramSum G s b := by
  apply gramSum_placement_of_active_bound hsb hbn
  intro f hf
  unfold gramAt at hf
  split at hf
  next he =>
    rw [← he] at hs ⊢
    have h := active_add_two_le_support hodd f hf hs
    omega
  next => contradiction

theorem gramSum_one_zero (hodd : Odd (Fintype.card G)) (n : ℕ) : gramSum G 1 n = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  unfold gramAt
  split
  next he =>
    by_contra hd
    have h := active_add_two_le_support hodd f hd (by omega)
    omega
  next => rfl

def rowWeight (G : Type*) [AddCommGroup G] [Fintype G] (s n : ℕ) : ℝ :=
  ∑ f : Cochain (n+1) G, if Cochain.supportCard f = s ∧ Cochain.RowMinimal f then weight f else 0

theorem rowWeight_nonneg (s n : ℕ) : 0 ≤ rowWeight G s n := by
  apply Finset.sum_nonneg
  intro f _
  split <;> first | exact weight_nonneg _ | exact le_rfl

private theorem exists_min_rep {n : ℕ} (c : CochainClass n G) :
    ∃ f : Cochain n G, CochainClass.mk f = c ∧
      Cochain.supportCard f = CochainClass.minSupport c ∧ Cochain.RowMinimal f := by
  induction c using Quotient.inductionOn with
  | _ f =>
    obtain ⟨b, hb, hr⟩ := Cochain.exists_rowMinimal_gauge f
    refine ⟨Cochain.gauge f b, ?_, hb, hr⟩
    exact (Quotient.sound (show Cochain.GaugeEquivalent f (Cochain.gauge f b) from ⟨b,rfl⟩)).symm

theorem supportMass_le_rowWeight (s n : ℕ)
    (hcut : (s : ℝ) ≤ ((n : ℝ)+1)^2/(8*(Fintype.card G : ℝ)^2)) :
    CochainRealized.supportMass s n G ≤
      Real.exp (8*(Fintype.card G : ℝ)*s/((n : ℝ)+1)) * rowWeight G s n := by
  choose rep hrep hsize hrow using (fun c : CochainClass (n+1) G => exists_min_rep c)
  let K := Real.exp (8*(Fintype.card G : ℝ)*s/((n : ℝ)+1))
  have hK : 0 ≤ K := (Real.exp_pos _).le
  unfold CochainRealized.supportMass rowWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn rep (fun _ _ _ _ he => by
    simpa only [hrep] using congrArg CochainClass.mk he) (by simp)
  · intro c _
    by_cases hc : CochainClass.minSupport c = s
    · have he := (hsize c).trans hc
      simp only [hc, he, hrow, and_self, ite_true]
      have hd := descent_le_exp_weight (rep c) (hrow c) (by rwa [he])
      simpa only [hrep, he] using hd
    · have he : Cochain.supportCard (rep c) ≠ s := by rwa [hsize c]
      simp [hc, he]
  · intro f _ _
    apply mul_nonneg hK
    split <;> first | exact weight_nonneg _ | exact le_rfl

end Hypertrees.SupportPlacement
