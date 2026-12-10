import Hypertrees.Manuscript.ScalarRankCriteria
import Hypertrees.Manuscript.WeightedRankCriteria
import Hypertrees.MomentUniformIntegrability

open scoped Classical BigOperators Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

private theorem surj_uniform {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A]
    [Fintype B] (f : A →+ B) (hf : Function.Surjective f) :
    FiniteLaw.map f FiniteLaw.uniform = FiniteLaw.uniform := by
  let μ := FiniteLaw.map f FiniteLaw.uniform
  have hc (b : B) : μ b = μ 0 := by
    obtain ⟨x,hx⟩ := hf b
    let e : Equiv.Perm A :=
      { toFun := fun a => a+x
        invFun := fun a => a-x
        left_inv := fun a => add_sub_cancel_right a x
        right_inv := fun a => sub_add_cancel a x }
    change (∑ a, if f a = b then (Fintype.card A:ℝ)⁻¹ else 0) = _
    rw [← Equiv.sum_comp e (fun a => if f a = b then (Fintype.card A:ℝ)⁻¹ else 0)]
    change (∑ a, if f (a+x) = b then _ else _) = _
    simp only [map_add,hx,add_eq_right] <;> rfl
  have ht := μ.total
  rw [Finset.sum_congr rfl (fun b _ => hc b)] at ht
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  have hcard : (Fintype.card B:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply FiniteLaw.ext
  intro b
  change μ b = (Fintype.card B:ℝ)⁻¹
  rw [hc,← one_div]
  apply (eq_div_iff hcard).mpr
  simpa only [mul_comm] using ht

private theorem iid_flat {A : Type*} [Fintype A] [Nonempty A] (u : ℕ) :
    (FiniteLaw.uniform : FiniteLaw A).iid u = FiniteLaw.uniform := by
  apply FiniteLaw.ext
  intro _
  rw [FiniteLaw.iid_uniform_apply]
  simp [FiniteLaw.uniform,Fintype.card_fun,inv_pow]

variable {p n u : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Fintype G]

theorem collisionAtTree_le_tv (T : Hypertree n) (ν : FiniteLaw (FaceTuple (n+1) u)) :
    collisionAtTree (p := p) T ν G ≤ 2 * (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ) *
      FiniteLaw.tv (FiniteLaw.map (classes p T) ν) ((FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)).iid u) := by
  let μ := FiniteLaw.map (classes p T) ν
  let U : FiniteLaw (Fin u → T.PrimaryHomology p) := FiniteLaw.uniform
  rw [iid_flat]
  have hsingle (φ : Surjection (T.PrimaryHomology p) G) :
      (∑ a : Fin u → G, (FiniteLaw.map (projectedTuple T φ) ν a -
        (FiniteLaw.uniform : FiniteLaw (Fin u → G)) a)^2) ≤ 2 * FiniteLaw.tv μ U := by
    let f : (Fin u → T.PrimaryHomology p) →+ (Fin u → G) :=
      { toFun := fun x i => φ.val (x i),map_zero' := by ext; simp,map_add' := by intros; ext; simp }
    have hf : Function.Surjective f := fun y =>
      ⟨fun i => (φ.property (y i)).choose,funext (fun i => (φ.property (y i)).choose_spec)⟩
    let projectedLaw := FiniteLaw.map (projectedTuple T φ) ν
    let V : FiniteLaw (Fin u → G) := FiniteLaw.uniform
    have htv := FiniteLaw.tv_map_le f μ U
    have he : FiniteLaw.map f μ = projectedLaw := by dsimp only [μ]; rw [FiniteLaw.map_map]; rfl
    rw [he,show FiniteLaw.map f U = V from surj_uniform f hf] at htv
    have hpoint (a) : (projectedLaw a - V a)^2 ≤ |projectedLaw a - V a| := by
      have h₁ : |projectedLaw a-V a| ≤ 1 := abs_le.mpr ⟨by linarith [projectedLaw.nonneg a,V.mass_le_one a],
        by linarith [projectedLaw.mass_le_one a,V.nonneg a]⟩
      calc
        _ = |projectedLaw a - V a| * |projectedLaw a - V a| := by rw [← pow_two,sq_abs]
        _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) h₁
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
    change (∑ a, (projectedLaw a-V a)^2) ≤ _
    calc
      _ ≤ ∑ a, |projectedLaw a - V a| := hs
      _ = 2 * FiniteLaw.tv projectedLaw V := by unfold FiniteLaw.tv; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htv (by norm_num)
  unfold collisionAtTree
  calc
    _ ≤ ∑ _φ : Surjection (T.PrimaryHomology p) G, 2 * FiniteLaw.tv μ U :=
      Finset.sum_le_sum (fun φ _ => hsingle φ)
    _ = _ := by simp [Nat.card_eq_fintype_card,nsmul_eq_mul,μ,U] <;> ring

/-- Conditional uniformity forces the summed collision excess to vanish.
Truncate the unfilled surjection count using its uniform integrability. -/
theorem collision_limit_of_uniformity (hp : Odd p) (K : SamplingScheme u)
    (hI : AsymptoticallyIndependent K) (hv : ConditionalUniformity p K) (hG : IsAddPGroup p G) :
    Tendsto (fun k => (Hypertree.law (treeIndex u k)).expect (fun T =>
      collisionAtTree (p := p) T (tupleMarginal (K k)) G)) atTop (𝓝 0) := by
  let μ := fun k => Hypertree.law (treeIndex u k)
  let ν := fun k => tupleMarginal (K k)
  let V := fun k (T : Hypertree (treeIndex u k)) => FiniteLaw.tv (FiniteLaw.map (classes p T) (ν k))
    ((FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)).iid u)
  let D := fun k (T : Hypertree (treeIndex u k)) => (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ)
  have hl : Tendsto (fun k => (μ k).expect (V k)) atTop (𝓝 0) := (independent_reduction K hI).2.mp hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,hr⟩ := Hypertree.surjection_moments_uniformly_integrable
    (fun C => Hypertree.propositionC hp C.isAddPGroup) G hG (ε/4) (by linarith)
  have hz : Tendsto (fun k => (2*R)*(μ k).expect (V k)) atTop (𝓝 0) := by
    simpa using hl.const_mul (2*R)
  filter_upwards [(treeIndex_tendsto u).eventually hr,(tendsto_order.mp hz).2 (ε/2) (by linarith)]
    with k hk ht
  have hb := (μ k).expect_mono (fun T => show collisionAtTree (p := p) T (ν k) G ≤
      (2*R)*V k T + 2*(if R < D k T then D k T else 0) by
    apply (collisionAtTree_le_tv T (ν k)).trans
    change (2*D k T)*V k T ≤ _
    have h₀ : 0 ≤ V k T := FiniteLaw.tv_nonneg _ _
    have h₁ : V k T ≤ 1 := FiniteLaw.tv_le_one _ _
    have hd : 0 ≤ D k T := Nat.cast_nonneg _
    split_ifs with h
    · nlinarith [mul_le_of_le_one_right hd h₁,mul_nonneg hR.le h₀]
    · nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) h₀])
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul] at hb
  have hn : 0 ≤ (μ k).expect (fun T => collisionAtTree (p := p) T (ν k) G) :=
    (μ k).expect_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  change (μ k).expect (fun T => if R < D k T then D k T else 0) < ε/4 at hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  linarith

theorem theoremABoundary (p u : ℕ) [Fact p.Prime] : TheoremABoundary p u := by
  intro hp K hI
  exact ⟨fun h => difference_rank_of_scalar_collision hp K
    (collision_limit_of_uniformity hp K hI h (IsAddPGroup.of_card (n := 1) (by simp))),
    conditionalUniformity_of_difference_rank hp K hI⟩

theorem corollaryB (p u : ℕ) [Fact p.Prime] : CorollaryB p u := by
  cases u with
  | zero => exact corollaryB_zero p
  | succ u =>
    intro hp w
    have hI := weighted_asymptotically_independent w
    have h := theoremABoundary p (u+1) hp (weightedMissing w) hI
    exact ⟨⟨fun hv => diffuse_of_difference_rank _ (h.mp hv),
      fun hd => h.mpr (weighted_rank_limits (p := p) w hd).2⟩,
      fun hd => quotientLaw_of_rank hp _ hI (weighted_rank_limits (p := p) w hd).1⟩

end Hypertrees.Manuscript
