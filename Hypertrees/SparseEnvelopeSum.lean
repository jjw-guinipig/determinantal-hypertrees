import Hypertrees.SparseWeightEnvelope
import Hypertrees.WeightedPlacement

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
namespace Hypertrees.SparseHighLow

open SparseRowTypes SparsePlacementKernel SupportPlacement
variable {n h m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def envelope (b N : ℕ) (ε δ : ℝ) (x : Fin h → Fin m → G) (g : Cochain m G) : ℝ :=
  if N ≤ m then forestTerm δ x g * rowLikelihood x *
    Real.exp (-countLog (Fintype.card G) b h - forestLog ε x) else 0

theorem envelope_nonneg (b N : ℕ) (ε δ : ℝ) (x : Fin h → Fin m → G) (g : Cochain m G) :
    0 ≤ envelope b N ε δ x g := by
  unfold envelope
  split
  · exact mul_nonneg (mul_nonneg (forestTerm_nonneg _ _ _) (rowLikelihood_nonneg _)) (Real.exp_pos _).le
  · exact le_rfl

theorem sum_rowLikelihood_le :
    (∑ x : Fin h → Fin m → G, rowLikelihood x) ≤ ((m : ℝ)+1)^(Fintype.card G*h) := by
  have he := Fintype.prod_sum (fun (_ : Fin h) (y : Fin m → G) => likelihood y)
  change (∑ x : Fin h → Fin m → G, ∏ i, likelihood (x i)) ≤ _
  rw [← he]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun y _ => likelihood_nonneg y)) sum_likelihood_le h

private theorem high_internal_count (G : Type*) [AddCommGroup G] [Fintype G] (h : ℕ) :
    Fintype.card (Cochain h G) ≤ (Fintype.card G)^(h^2) := by
  have he : Function.Injective (Cochain.val : Cochain h G → Fin h → Fin h → G) :=
    fun _ _ he => Cochain.ext (fun i j => congrFun (congrFun he i) j)
  have hc := Fintype.card_le_of_injective _ he
  simpa only [Fintype.card_fun,Fintype.card_fin,← pow_mul,pow_two] using hc

def ForestBound (G : Type*) [AddCommGroup G] [Fintype G] (N : ℕ) (ε δ : ℝ) : Prop :=
  ∀ m ≥ N, ∀ a : Edge m → G → ℝ, (∀ e c, c ≠ 0 → 0 ≤ a e c) →
    normalizedSum a δ (6*(m : ℝ)) ≤ Real.exp (ε*m+(1/(2*(m : ℝ)))*diagonalMass a)

theorem sum_envelope_low {N : ℕ} {ε δ : ℝ} (hf : ForestBound G N ε δ)
    (b : ℕ) (x : Fin h → Fin m → G) :
    (∑ g : Cochain m G, envelope b N ε δ x g) ≤ rowLikelihood x * Real.exp (-countLog (Fintype.card G) b h) := by
  by_cases hm : N ≤ m
  · simp only [envelope,hm,ite_true,← Finset.sum_mul,sum_forestTerm]
    have hf' := hf m hm (rowDiagonal x) (fun e c _ => rowDiagonal_nonneg x e c)
    rw [diagonalMass_rowDiagonal] at hf'
    have he : ε*(m : ℝ)+(1/(2*(m : ℝ)))*crossMass x = forestLog ε x := by unfold forestLog; ring
    rw [he] at hf'
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf' (rowLikelihood_nonneg _)) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_right_comm,← Real.exp_add]
        ring_nf
  · simp only [envelope,hm,ite_false,Finset.sum_const_zero]
    exact mul_nonneg (rowLikelihood_nonneg _) (Real.exp_pos _).le

theorem countLog_exp (q b h : ℕ) (hq : 0 < q) :
    Real.exp (countLog q b h) = (q : ℝ)^(h^2) * ((b : ℝ)+1)^(q*h + h + 1) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold countLog
  rw [Real.exp_add]
  congr 1
  · rw [← Real.exp_log hq', ← Real.exp_nat_mul]
    congr 1
    simp only [Nat.cast_pow, Real.log_exp]
    ring
  · have hb : 0 < (b : ℝ)+1 := by positivity
    conv_rhs => rw [← Real.exp_log hb, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

theorem sum_envelope_fixed {N : ℕ} {ε δ : ℝ} (hf : ForestBound G N ε δ) (H : Finset (Fin n)) :
    (∑ f : Cochain n G, envelope n N ε δ (crossLabels f H) (restrictTo f (lowVertices H))) ≤
      1/((n : ℝ)+1)^(H.card+1) := by
  let h := H.card
  let m := (lowVertices H).card
  let q := Fintype.card G
  have hq : 0 < q := Fintype.card_pos
  have hrq : 0 < (q : ℝ) := by exact_mod_cast hq
  have hmb : m ≤ n := by have := card_high_add_low H; dsimp [m]; omega
  rw [sum_cochain_partition H]
  have hx (a : Cochain H.card G) (x : Fin H.card → Fin (lowVertices H).card → G) (g : Cochain (lowVertices H).card G) :
      crossLabels (recombine H a x g) H = x := by funext i j; exact recombine_cross _ _ _ _ _ _
  have hg (a : Cochain H.card G) (x : Fin H.card → Fin (lowVertices H).card → G) (g : Cochain (lowVertices H).card G) :
      restrictTo (recombine H a x g) (lowVertices H) = g := by ext i j; exact recombine_low _ _ _ _ _ _
  simp_rw [hx,hg]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hxsum := Finset.sum_le_sum (fun (x : Fin h → Fin m → G) (_ : x ∈ Finset.univ) => sum_envelope_low hf n x)
  rw [← Finset.sum_mul] at hxsum
  have hl := (sum_rowLikelihood_le (G := G) (m := m) (h := h)).trans
    (pow_le_pow_left₀ (by positivity) (show (m : ℝ)+1 ≤ (n : ℝ)+1 by exact_mod_cast Nat.succ_le_succ hmb) _)
  have hI : (Fintype.card (Cochain h G) : ℝ) ≤ (q : ℝ)^(h^2) := by exact_mod_cast high_internal_count G h
  change (Fintype.card (Cochain h G) : ℝ) * _ ≤ 1/((n : ℝ)+1)^(h+1)
  calc
    _ ≤ (q : ℝ)^(h^2) * (((n : ℝ)+1)^(q*h) * Real.exp (-countLog q n h)) := by
      apply mul_le_mul hI (hxsum.trans (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le))
      · exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun g _ => envelope_nonneg _ _ _ _ _ _))
      · positivity
    _ = _ := by
      rw [Real.exp_neg,countLog_exp q n h hq,show q*h+h+1=q*h+(h+1) by omega,pow_add]
      field_simp

theorem sum_envelope_all {N : ℕ} {ε δ : ℝ} (hf : ForestBound G N ε δ) (n : ℕ) :
    (∑ H : Finset (Fin n), ∑ f : Cochain n G, envelope n N ε δ (crossLabels f H) (restrictTo f (lowVertices H))) ≤ 1 := by
  apply (Finset.sum_le_sum (fun H _ => sum_envelope_fixed hf H)).trans
  let B : ℝ := (n : ℝ)+1
  have hB : 0 < B := by dsimp [B]; positivity
  have he := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
    (t := Finset.range (n+1)) (g := Finset.card)
    (fun H _ => Finset.mem_range.mpr (by have := Finset.card_le_univ H; simpa using Nat.lt_succ_of_le this))
    (fun H => 1/B^(H.card+1))
  change (∑ H : Finset (Fin n), 1/B^(H.card+1)) ≤ 1
  rw [← he]
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), 1/B := by
      apply Finset.sum_le_sum
      intro k _
      have hset : (Finset.univ.filter (fun H : Finset (Fin n) => H.card=k)) = vertexSubsets n k := by ext H; simp
      rw [hset]
      calc
        _ = ∑ _ ∈ vertexSubsets n k, 1/B^(k+1) := Finset.sum_congr rfl (fun O hO => by rw [(mem_vertexSubsets (O := O)).mp hO])
        _ = (n.choose k : ℝ) / B^(k+1) := by simp [div_eq_mul_inv]
        _ ≤ B^k/B^(k+1) := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg hB.le _)
          have h : (n.choose k : ℝ) ≤ (n : ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
          exact h.trans (pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith) _)
        _ = 1/B := by rw [pow_succ]; field_simp
    _ = _ := by simp [B,div_eq_mul_inv, mul_inv_cancel₀ (by positivity : (n : ℝ)+1 ≠ 0)]

end Hypertrees.SparseHighLow
