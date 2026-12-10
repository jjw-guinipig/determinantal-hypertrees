import Hypertrees.Manuscript.CollisionMoment
import Hypertrees.Manuscript.IndependentReduction

open scoped BigOperators Classical Topology
open Filter
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript

private theorem tv_square_le {A : Type*} [Fintype A] (μ ν : FiniteLaw A) :
    FiniteLaw.tv μ ν ^ 2 ≤ (Fintype.card A : ℝ) / 4 * ∑ a, (μ a - ν a)^2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun _ => (1:ℝ)) (fun a => |μ a - ν a|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sq_abs] at hc
  unfold FiniteLaw.tv
  nlinarith

private theorem iid_uniform_eq {A : Type*} [Fintype A] [Nonempty A] (u : ℕ) :
    (FiniteLaw.uniform : FiniteLaw A).iid u = FiniteLaw.uniform := by
  apply FiniteLaw.ext
  intro x
  rw [FiniteLaw.iid_uniform_apply]
  simp [FiniteLaw.uniform, Fintype.card_fun, inv_pow]

variable {p n u : ℕ} [Fact p.Prime]

/-- An isomorphism type in the tightness argument needs only one summand of
the collision excess, namely any isomorphism from the realized group. -/
theorem class_tv_square_le (T : Hypertree n) (ν : FiniteLaw (FaceTuple (n+1) u))
    (G : Type*) [AddCommGroup G] [Fintype G] :
    (if Nonempty (T.PrimaryHomology p ≃+ G) then
      FiniteLaw.tv (FiniteLaw.map (classes p T) ν) ((FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)).iid u)
      else 0)^2 ≤ (Fintype.card (Fin u → G) : ℝ) / 4 * collisionAtTree (p := p) T ν G := by
  classical
  have hnn (φ : Surjection (T.PrimaryHomology p) G) :
      0 ≤ ∑ a : Fin u → G, (FiniteLaw.map (projectedTuple T φ) ν a -
        (FiniteLaw.uniform : FiniteLaw (Fin u → G)) a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : Nonempty (T.PrimaryHomology p ≃+ G)
  · let e := h.some
    let E := Equiv.arrowCongr (Equiv.refl (Fin u)) e.toEquiv
    let φ : Surjection (T.PrimaryHomology p) G := ⟨e.toAddMonoidHom, e.surjective⟩
    have he : FiniteLaw.tv (FiniteLaw.map (classes p T) ν)
        (FiniteLaw.uniform : FiniteLaw (Fin u → T.PrimaryHomology p)) =
        FiniteLaw.tv (FiniteLaw.map (projectedTuple T φ) ν) FiniteLaw.uniform := by
      rw [← FiniteLaw.tv_map_equiv E, FiniteLaw.map_uniform_equiv, FiniteLaw.map_map]
      rfl
    rw [if_pos h, iid_uniform_eq, he]
    exact (tv_square_le _ _).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun ψ _ => hnn ψ) (Finset.mem_univ φ)) (by positivity))
  · rw [if_neg h, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun φ _ => hnn φ)

/-- Vanishing of the summed collision excess for each target implies conditional
uniformity for an arbitrary asymptotically independent face kernel. Tightness
comes from the square unfilled model. -/
theorem boundaryLaw_of_collision_limits (hp : Odd p) (K : SamplingScheme u)
    (hI : AsymptoticallyIndependent K)
    (hc : ∀ C : FinitePGroupCode p, Tendsto (fun k => (Hypertree.law (treeIndex u k)).expect
      (fun T => collisionAtTree (p := p) T (tupleMarginal (K k)) C.Carrier)) atTop (𝓝 0)) :
    ConditionalUniformity p K := by
  apply (independent_reduction K hI).2.mpr
  let μ := fun k => Hypertree.law (treeIndex u k)
  let ν := fun k => tupleMarginal (K k)
  let tv := fun k (T : Hypertree (treeIndex u k)) => FiniteLaw.tv
    (FiniteLaw.map (classes p T) (ν k)) ((FiniteLaw.uniform : FiniteLaw (T.PrimaryHomology p)).iid u)
  let P := fun k (T : Hypertree (treeIndex u k)) (C : FinitePGroupCode p) =>
    Nonempty (T.PrimaryHomology p ≃+ C.Carrier)
  change Tendsto (fun k => (μ k).expect (tv k)) atTop (𝓝 0)
  apply FiniteLaw.tendsto_expect_zero_of_coverwise_of_tight μ P tv
    (fun _ _ => FiniteLaw.tv_nonneg _ _) (fun _ _ => FiniteLaw.tv_le_one _ _)
  · intro C
    let V := fun k (T : Hypertree (treeIndex u k)) => if P k T C then tv k T else 0
    let a : ℝ := (Fintype.card (Fin u → C.Carrier) : ℝ)/4
    have hsq (k) : ((μ k).expect (V k))^2 ≤ a * (μ k).expect (fun T =>
        collisionAtTree (p := p) T (ν k) C.Carrier) := by
      have hj := FiniteLaw.expect_on_event_sq_le (μ k) (V k) (fun _ => True)
      have hmean := (μ k).expect_mono (fun T => class_tv_square_le T (ν k) C.Carrier (p := p))
      rw [FiniteLaw.expect_const_mul] at hmean
      have hone : (μ k).prob (fun _ => True) = 1 := by simp [FiniteLaw.prob, (μ k).total]
      simp only [if_true, hone, mul_one] at hj
      exact hj.trans hmean
    have hlim := ((hc C).const_mul a).sqrt
    apply squeeze_zero (fun k => (μ k).expect_nonneg (fun T => by
      change 0 ≤ if P k T C then tv k T else 0
      split_ifs <;> first | exact FiniteLaw.tv_nonneg _ _ | exact le_rfl))
      (fun k => Real.le_sqrt_of_sq_le (hsq k))
    simpa only [mul_zero, Real.sqrt_zero] using hlim
  · intro ε hε
    obtain ⟨S, hS⟩ := Hypertree.primaryHomologyTight_of_marked
      (p := p) (fun C => Hypertree.propositionC hp C.isAddPGroup) ε hε
    have hi : Tendsto (treeIndex u) atTop atTop := by
      apply tendsto_atTop.mpr
      exact fun b => Filter.eventually_atTop.mpr ⟨b, fun k hk => by unfold treeIndex; omega⟩
    refine ⟨S, ?_⟩
    apply (hi.eventually (p := fun n => (Hypertree.law n).prob (fun T =>
      ∀ C ∈ S, ¬ Nonempty (T.PrimaryHomology p ≃+ C.Carrier)) < ε))
    exact hS

end Hypertrees.Manuscript
