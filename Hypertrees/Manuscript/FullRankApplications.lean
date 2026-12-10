import Hypertrees.Manuscript.FacePatterns
import Hypertrees.Manuscript.QuotientLimit
import Hypertrees.Manuscript.BoundaryLimit

open scoped Classical BigOperators Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

variable {p n u : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Fintype G]

def differenceCycles (x y : FaceTuple (n+1) u) (i : Fin u) :=
  faceCycle (x i) - faceCycle (y i)

theorem face_entry (t : OrientedFace (n+1)) (e : Edge (n+1)) :
    ((faceCycle t).val e.val.1 e.val.2 : ZMod p) = boundaryColumn p t e := by
  cases h : t.2 <;> simp [faceCycle,boundaryColumn,h]

theorem difference_entry (x y : FaceTuple (n+1) u) (i : Fin u) (e : Edge (n+1)) :
    (cycleEntries (differenceCycles x y) i e : ZMod p) = differenceColumns p x y i e := by
  change (((faceCycle (x i)).val e.val.1 e.val.2 - (faceCycle (y i)).val e.val.1 e.val.2 : ℤ) :
    ZMod p) = _
  rw [Int.cast_sub,face_entry,face_entry] <;> rfl

theorem uniform_face_limit (hp : Odd p) (hG : IsAddPGroup p G) (u : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : FaceTuple (n+1) u,
      FullColumnRank (fun i => boundaryColumn p (x i)) →
      |patternMoment p (fun i => faceCycle (x i)) G - ((Fintype.card G : ℝ)^u)⁻¹| ≤ ε := by
  let Z := fun (s : FaceTuple (6*u+1) u) (i : Fin u) => faceCycle (s i)
  filter_upwards [uniform_pattern_limit hp hG Z ε hε,eventually_ge_atTop (6*u)] with n hn hsize
  intro x hx
  obtain ⟨j,s,_,hs,_⟩ := common_face_pattern hsize x x
  have hj : (fun i => placeCycle j (Z s i)) = fun i => faceCycle (x i) := by
    funext i
    exact (place_faceCycle j (s i)).trans (congrArg faceCycle (hs i))
  have hr := hn s j j.injective
  rw [hj] at hr
  apply hr
  simpa only [cycleEntries,face_entry] using hx

theorem uniform_difference_limit (hp : Odd p) (hG : IsAddPGroup p G) (u : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : FaceTuple (n+1) u, FullColumnRank (differenceColumns p x y) →
      |patternMoment p (differenceCycles x y) G - ((Fintype.card G : ℝ)^u)⁻¹| ≤ ε := by
  let I := FaceTuple (6*u+1) u
  let Z := fun xy : I × I => differenceCycles xy.1 xy.2
  filter_upwards [uniform_pattern_limit hp hG Z ε hε,eventually_ge_atTop (6*u)] with n hn hsize
  intro x y hx
  obtain ⟨j,s,t,hs,ht⟩ := common_face_pattern hsize x y
  have hj : (fun i => placeCycle j (Z (s,t) i)) = differenceCycles x y := by
    funext i
    simp only [Z,differenceCycles, ← placeHom_eq,map_sub]
    simp only [placeHom_eq,place_faceCycle,hs,ht]
  have hr := hn (s,t) j j.injective
  rw [hj] at hr
  apply hr
  simpa only [difference_entry] using hx

theorem treeIndex_tendsto (u : ℕ) : Tendsto (treeIndex u) atTop atTop :=
  tendsto_atTop.2 (fun b => Filter.eventually_atTop.mpr ⟨b,fun k hk => by unfold treeIndex; omega⟩)

/-- Sufficiency in Theorem A(a) for the manuscript's arbitrary conditional kernels. -/
theorem quotientLaw_of_rank (hp : Odd p) (K : SamplingScheme u) (hI : AsymptoticallyIndependent K)
    (hR : Tendsto (fun k => quotientRankProb p (K k)) atTop (𝓝 1)) : QuotientLaw p K := by
  apply quotientLaw_of_full_rank_pattern_estimate hp K hI hR
  intro C ε hε
  exact (treeIndex_tendsto u).eventually (uniform_face_limit hp C.isAddPGroup u ε hε)

private theorem avg_swap {A B : Type*} [Fintype A] [Fintype B] (μ : FiniteLaw A) (ν : FiniteLaw B)
    (f : A → B → ℝ) :
    μ.expect (fun a => ν.expect (f a)) = ν.expect (fun b => μ.expect (fun a => f a b)) := by
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

def unfilledMoment (p n : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G] : ℝ :=
  (Hypertree.law n).expect (fun T => (Nat.card (Surjection (T.PrimaryHomology p) G) : ℝ))

theorem collision_expectation (ν : FiniteLaw (FaceTuple (n+1) u)) :
    (Hypertree.law n).expect (fun T => collisionAtTree (p := p) T ν G) =
      (FiniteLaw.prod ν ν).expect (fun xy => patternMoment p (differenceCycles xy.1 xy.2) G) -
        ((Fintype.card G : ℝ)^u)⁻¹ * unfilledMoment p n G := by
  simp_rw [collisionAtTree_eq_killed, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [FiniteLaw.expect_sub,avg_swap]
  congr 1
  rw [unfilledMoment,← FiniteLaw.expect_const_mul]
  apply congrArg (FiniteLaw.expect _)
  funext T
  exact mul_comm _ _

theorem patternMoment_le (z : Fin u → CycleLattice (n+1)) :
    patternMoment p z G ≤ unfilledMoment p n G := by
  apply FiniteLaw.expect_mono
  intro T
  unfold killedAtTree
  exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem patternMoment_nonneg (z : Fin u → CycleLattice (n+1)) : 0 ≤ patternMoment p z G :=
  (Hypertree.law n).expect_nonneg (fun _ => Nat.cast_nonneg _)

/-- On full-rank patterns the conditional error is uniform. On the complement
the unfilled moment bounds all killed moments, uniformly in the chosen tuple. -/
private theorem average_good {Ω : ℕ → Type*} [∀ k, Fintype (Ω k)]
    (μ : ∀ k, FiniteLaw (Ω k)) (good : ∀ k, Ω k → Prop) (F : ∀ k, Ω k → ℝ)
    {g : ℝ} (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1)
    (hpos : ∀ k x, 0 ≤ F k x) (hbound : ∀ᶠ k in atTop, ∀ x, F k x ≤ 2)
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x, good k x → |F k x - g| ≤ ε)
    (hr : Tendsto (fun k => (μ k).prob (good k)) atTop (𝓝 1)) :
    Tendsto (fun k => (μ k).expect (F k)) atTop (𝓝 g) := by
  have hbad : Tendsto (fun k => 1-(μ k).prob (good k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hgood (ε/2) (by linarith),hbound,
    (tendsto_order.mp hbad).2 (ε/4) (by linarith)] with k hk hb he
  have hp (x) : |F k x-g| ≤ ε/2 + 2 * (if ¬good k x then (1:ℝ) else 0) := by
    by_cases h : good k x
    · simpa [h] using hk x h
    · simp only [h, not_false_eq_true, ite_true, mul_one]
      exact abs_le.mpr ⟨by linarith [hpos k x],by linarith [hb x]⟩
  have hs := (μ k).expect_mono hp
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul] at hs
  have hprob : ((μ k).expect (fun x => if ¬ good k x then (1:ℝ) else 0)) =
      (μ k).prob (fun x => ¬good k x) := by
    rw [← FiniteLaw.expect_indicator]
    apply congrArg (μ k).expect
    funext x
    by_cases h : good k x <;> simp [h]
  rw [hprob] at hs
  have ht := (μ k).abs_expect_le (fun x => F k x-g)
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at ht
  rw [Real.dist_eq]
  linarith [(μ k).prob_not_add_prob (good k)]

theorem conditionalUniformity_of_difference_rank (hp : Odd p) (K : SamplingScheme u)
    (hI : AsymptoticallyIndependent K)
    (hR : Tendsto (fun k => differenceRankProb p (K k)) atTop (𝓝 1)) :
    ConditionalUniformity p K := by
  apply boundaryLaw_of_collision_limits hp K hI
  intro C
  let g := ((Fintype.card C.Carrier : ℝ)^u)⁻¹
  let M := fun k => FiniteLaw.prod (tupleMarginal (K k)) (tupleMarginal (K k))
  let good := fun k (xy : FaceTuple (treeIndex u k+1) u × FaceTuple (treeIndex u k+1) u) =>
    FullColumnRank (differenceColumns p xy.1 xy.2)
  let F := fun k (xy : FaceTuple (treeIndex u k+1) u × FaceTuple (treeIndex u k+1) u) =>
    patternMoment p (differenceCycles xy.1 xy.2) C.Carrier
  have hU : Tendsto (fun k => unfilledMoment p (treeIndex u k) C.Carrier) atTop (𝓝 1) :=
    (Hypertree.unit_moment_limit_of_marked (fun A => Hypertree.propositionC hp A.isAddPGroup)
      C.Carrier C.isAddPGroup).comp (treeIndex_tendsto u)
  have hg : g ≤ 1 := by
    apply inv_le_one_of_one_le₀
    apply one_le_pow₀
    exact_mod_cast (show 1 ≤ Fintype.card C.Carrier from Fintype.card_pos)
  have hF : Tendsto (fun k => (M k).expect (F k)) atTop (𝓝 g) := by
    apply average_good M good F (by dsimp [g]; positivity) hg (fun _ _ => patternMoment_nonneg _) _ _ hR
    · filter_upwards [(tendsto_order.mp hU).2 2 (by norm_num)] with k hk
      exact fun xy => (patternMoment_le _).trans hk.le
    · intro ε hε
      filter_upwards [(treeIndex_tendsto u).eventually (uniform_difference_limit hp C.isAddPGroup u ε hε)]
        with k hk
      exact fun xy => hk xy.1 xy.2
  simp_rw [collision_expectation]
  simpa only [g,mul_one,sub_self] using hF.sub (hU.const_mul g)

end Hypertrees.Manuscript
