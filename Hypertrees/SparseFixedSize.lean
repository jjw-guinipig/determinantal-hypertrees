import Hypertrees.SparseEnvelopeSum
import Hypertrees.PaddedPlacement

open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
namespace Hypertrees.SparseHighLow

open SparsePlacementKernel SupportProjection SupportPlacement SparseForestCharge
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- For b comparable to or smaller than Ms, the row-minimal weight decays
exponentially as soon as the forest estimate and density cutoffs apply. -/
theorem exists_rowWeight_decay (hodd : Odd (Fintype.card G)) {M : ℝ} (hM : 0 < M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℕ, ∀ n s : ℕ,
      K ≤ n+1 → 1 ≤ s → (n : ℝ)+1 ≤ M*s → (s : ℝ) ≤ ρ*((n : ℝ)+1)^2 →
        rowWeight G s n ≤ Real.exp (-(s : ℝ)/8) := by
  let ε : ℝ := 1/(192*M)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ,hδ,N,hN,hforest⟩ := forest_estimate (G := G) hodd hε
  let τ : ℝ := min (δ/2) (1/768)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτδ : τ ≤ δ/2 := min_le_left _ _
  have hbudget : ε*M+4*τ ≤ (1 : ℝ)/48 := by
    have he : ε*M=1/192 := by dsimp [ε]; field_simp
    rw [he]
    have : τ ≤ 1/768 := min_le_right _ _
    linarith
  have hq : 1 ≤ (Fintype.card G : ℝ) := by exact_mod_cast (Fintype.card_pos (α := G))
  obtain ⟨ρ,hρ,b₀,hb₀,habs⟩ := SparseError.error_absorption hq hM hε.le hτ hbudget
  obtain ⟨K,hK⟩ := exists_nat_ge (max b₀ (2*(N : ℝ)))
  refine ⟨min ρ (τ/12), lt_min hρ (by positivity), K, ?_⟩
  intro n s hKn hs hbM hsmall
  let b : ℝ := (n : ℝ)+1
  have hb : 0 < b := by dsimp [b]; positivity
  have hKb : (K : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hKn
  have hbig : b₀ ≤ b := ((le_max_left _ _).trans hK).trans hKb
  have hNbig : 2*(N : ℝ) ≤ b := ((le_max_right _ _).trans hK).trans hKb
  have hρb : (s : ℝ) ≤ ρ*b^2 := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hτb : (s : ℝ) ≤ τ*b^2/12 := by
    have hh := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    convert hh using 1 <;> dsimp [b] <;> ring
  let W (f : Cochain (n+1) G) (H : Finset (Fin (n+1))) :=
    envelope (n+1) N ε δ (crossLabels f H) (restrictTo f (lowVertices H))
  have hterm (f : Cochain (n+1) G) (hf : f.supportCard=s ∧ f.RowMinimal) :
      weight f ≤ Real.exp (-(s : ℝ)/8) * W f (highVertices f τ) := by
    let H := highVertices f τ
    let m : ℝ := (lowVertices H).card
    let g := restrictTo f (lowVertices H)
    have h5 := low_card_ge_five_sixths f hτ (by omega) (by simpa only [hf.1,Nat.cast_add,Nat.cast_one] using hτb)
    simp only [Nat.cast_add,Nat.cast_one] at h5
    change 5*b/6 ≤ m at h5
    have hmN : N ≤ (lowVertices H).card := by
      apply Nat.cast_le (α := ℝ) |>.mp
      change (N : ℝ) ≤ m; linarith
    have hmb : m ≤ b := by
      have hc := card_high_add_low H
      dsimp [m,b]; exact_mod_cast (show (lowVertices H).card ≤ n+1 by omega)
    have ht : g.supportCard ≤ s := by
      have hc := supportCard_partition f H
      rw [hf.1] at hc
      change (restrictTo f (lowVertices H)).supportCard ≤ s
      omega
    have hh := high_card_le f hτ (by omega)
    simp only [Nat.cast_add,Nat.cast_one,hf.1] at hh
    have he := habs b s H.card m g.supportCard hbig (by exact_mod_cast hs) (by positivity)
      (Nat.cast_nonneg _) (by positivity) hbM hρb hh hmb (by exact_mod_cast ht)
    have hd := low_maxDegree_le f hτ.le
    simp only [Nat.cast_add,Nat.cast_one] at hd
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hcut : τ*b ≤ δ*m := by
      have hcoef : τ ≤ δ/2 := hτδ
      nlinarith only [mul_le_mul_of_nonneg_right hcoef hb.le, mul_nonneg hδ.le (show 0 ≤ m-b/2 by linarith)]
    have hw := weight_envelope f hf.2 τ ε δ H rfl h5 (hd.trans hcut) (by simpa only [hf.1] using he)
    dsimp only at hw
    unfold W envelope
    rw [if_pos hmN]
    simp only [Nat.cast_add,Nat.cast_one,hf.1] at *
    calc
      _ ≤ _ := hw
      _ = _ := by
        rw [show -(s : ℝ)/8 - countLog (Fintype.card G) ((n : ℝ)+1) H.card - forestLog ε (crossLabels f H) =
          -(s : ℝ)/8 + (-countLog (Fintype.card G) ((n : ℝ)+1) H.card - forestLog ε (crossLabels f H)) by ring,
          Real.exp_add]
        ring
  have hpos (f H) : 0 ≤ W f H := envelope_nonneg _ _ _ _ _ _
  unfold rowWeight
  calc
    _ ≤ ∑ f : Cochain (n+1) G, Real.exp (-(s : ℝ)/8) * ∑ H, W f H := by
      apply Finset.sum_le_sum
      intro f _
      have hsingle : W f (highVertices f τ) ≤ ∑ H, W f H :=
        Finset.single_le_sum (f := W f) (fun H _ => hpos f H) (Finset.mem_univ _)
      split
      · next hf => exact (hterm f hf).trans (mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le)
      · exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun _ _ => hpos _ _))
    _ = Real.exp (-(s : ℝ)/8) * ∑ H, ∑ f, W f H := by rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (sum_envelope_all (G := G) hforest (n+1))

end Hypertrees.SparseHighLow
