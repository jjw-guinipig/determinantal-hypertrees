import Hypertrees.Manuscript.BoundaryConverse

open scoped Classical BigOperators Topology
open Filter
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript

variable {p n u : ℕ} [Fact p.Prime]
private abbrev Draw (n u : ℕ) := Σ _ : Hypertree n, FaceTuple (n+1) u
private def joint (K : Kernel n u) : FiniteLaw (Draw n u) := FiniteLaw.sigma (Hypertree.law n) K
private def isoAt (s : Draw n u) (C : FinitePGroupCode p) := Nonempty (Filled p s.1 s.2 ≃+ C.Carrier)
private def countAt (p : ℕ) (s : Draw n u) : ℝ := Nat.card (Surjection (Filled p s.1 s.2) (ZMod p))
private def covered (s : Draw n u) (S : Finset (FinitePGroupCode p)) : Prop :=
  ∃ C ∈ S, isoAt s C
private def cutMoment (K : Kernel n u) (S : Finset (FinitePGroupCode p)) : ℝ :=
  (joint K).expect (fun s => if covered s S then countAt p s else 0)

private theorem joint_mass (K : Kernel n u) (C : FinitePGroupCode p) :
    (joint K).prob (fun s => isoAt s C) = classMass p K C.Carrier := by
  unfold joint isoAt classMass
  rw [FiniteLaw.prob_sigma]

private theorem joint_moment (K : Kernel n u) :
    (joint K).expect (countAt p) = quotientMoment p K (ZMod p) := by
  unfold joint countAt quotientMoment
  rw [FiniteLaw.expect_sigma]

private theorem covered_insert (s : Draw n u) (C : FinitePGroupCode p) (S : Finset (FinitePGroupCode p)) :
    covered s (insert C S) ↔ isoAt s C ∨ covered s S := by
  simp [covered]

/-- Integrate on a finite union of isomorphism classes, allowing multiple
codes for an isomorphism type. A redundant code contributes zero. -/
private theorem cut_difference (K L : SamplingScheme u) (hK : QuotientLaw p K) (hL : QuotientLaw p L)
    (S : Finset (FinitePGroupCode p)) :
    Tendsto (fun k => cutMoment (K k) S - cutMoment (L k) S) atTop (𝓝 0) := by
  induction S using Finset.induction_on with
  | empty => simp [cutMoment,covered]
  | insert C S _ ih =>
    by_cases h : ∃ D ∈ S, Nonempty (C.Carrier ≃+ D.Carrier)
    · obtain ⟨D,hD,⟨e⟩⟩ := h
      have same {m : ℕ} (J : Kernel m u) : cutMoment J (insert C S) = cutMoment J S := by
        unfold cutMoment
        apply congrArg (FiniteLaw.expect _)
        funext s
        have hh : isoAt s C → covered s S := fun ⟨i⟩ => ⟨D,hD,⟨i.trans e⟩⟩
        have hu : covered s (insert C S) ↔ covered s S :=
          (covered_insert s C S).trans ⟨fun h => h.elim hh id,Or.inr⟩
        rw [propext hu]
      simpa only [same] using ih
    · let w : ℝ := Nat.card (Surjection C.Carrier (ZMod p))
      have addClass {m : ℕ} (J : Kernel m u) :
          cutMoment J (insert C S) = cutMoment J S + w*classMass p J C.Carrier := by
        have ht (s : Draw m u) :
            (if covered s (insert C S) then countAt p s else 0) =
              (if covered s S then countAt p s else 0) + w*(if isoAt s C then 1 else 0) := by
          rw [propext (covered_insert s C S)]
          by_cases hc : isoAt s C
          · obtain ⟨i⟩ := hc
            have hn : ¬covered s S := fun ⟨D,hD,⟨e⟩⟩ => h ⟨D,hD,⟨i.symm.trans e⟩⟩
            have he : countAt p s = w := by
              dsimp only [countAt,w]
              exact_mod_cast Nat.card_congr (surjectionDomainEquiv (G := ZMod p) i)
            simp [show isoAt s C from ⟨i⟩,hn,he]
          · simp [hc]
        unfold cutMoment
        simp_rw [ht]
        rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_indicator,joint_mass]
      have hc := ((hK C.Carrier C.isAddPGroup).sub (hL C.Carrier C.isAddPGroup)).const_mul w
      simp only [sub_self,mul_zero] at hc
      have hlim := ih.add hc
      simp only [zero_add] at hlim
      apply hlim.congr
      intro k
      rw [addClass,addClass]
      ring

private theorem unfilled_order_tight (hp : Odd p) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ᶠ n in atTop, (Hypertree.law n).prob
      (fun T => B < Nat.card (T.PrimaryHomology p)) < ε := by
  obtain ⟨S,hS⟩ := Hypertree.primaryHomologyTight_of_marked (p := p)
    (fun C => Hypertree.propositionC hp C.isAddPGroup) ε hε
  refine ⟨∑ C ∈ S, C.card,?_⟩
  filter_upwards [hS] with n hn
  apply lt_of_le_of_lt _ hn
  apply FiniteLaw.prob_mono
  intro T h C hc ⟨e⟩
  have he : Nat.card (T.PrimaryHomology p) = C.card := by
    rw [Nat.card_congr e.toEquiv]
    exact Nat.card_fin _
  have hle := Finset.single_le_sum (f := fun X : FinitePGroupCode p => X.card)
    (fun X _ => Nat.zero_le X.card) hc
  omega

private theorem filled_order_le (s : Draw n u) : Nat.card (Filled p s.1 s.2) ≤ Nat.card (s.1.PrimaryHomology p) := by
  let e := fillingEquiv p s.1 s.2
  let q : s.1.PrimaryHomology p → Filled p s.1 s.2 :=
    fun x => e.symm ((QuotientAddGroup.mk' (relationSubgroup (classes p s.1 s.2))) x)
  have hs : Function.Surjective q := e.symm.surjective.comp (QuotientAddGroup.mk'_surjective _)
  apply Nat.card_le_card_of_injective (fun y => (hs y).choose)
  intro a b hab
  exact (hs a).choose_spec.symm.trans ((congrArg q hab).trans (hs b).choose_spec)

private theorem countAt_le (s : Draw n u) :
    countAt p s ≤ (Nat.card (Surjection (s.1.PrimaryHomology p) (ZMod p)) : ℝ) := by
  have he := (Nat.card_congr (surjectionDomainEquiv (G := ZMod p) (fillingEquiv p s.1 s.2))).trans
    (card_surjections_quotient (G := ZMod p) (classes p s.1 s.2))
  unfold countAt
  rw [he]
  exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- The truncation and its error are uniform in the entire triangle kernel.
Large filled groups require large unfilled groups, and every filled
surjection injects into the unfilled surjection set. -/
private theorem cut_error (hp : Odd p) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (FinitePGroupCode p), ∀ᶠ n in atTop, ∀ K : Kernel n u,
      |quotientMoment p K (ZMod p) - cutMoment K S| < ε := by
  have hG : IsAddPGroup p (ZMod p) := IsAddPGroup.of_card (n := 1) (by simp)
  obtain ⟨R,hR,ht⟩ := Hypertree.surjection_moments_uniformly_integrable
    (fun C => Hypertree.propositionC hp C.isAddPGroup) (ZMod p) hG (ε/2) (by linarith)
  obtain ⟨B,hB⟩ := unfilled_order_tight (p := p) hp (ε/(2*R)) (by positivity)
  let S := FinitePGroupCode.boundedCodes p B
  refine ⟨S,?_⟩
  filter_upwards [ht,hB] with n hn hb
  intro K
  let D := fun T : Hypertree n => (Nat.card (Surjection (T.PrimaryHomology p) (ZMod p)) : ℝ)
  let large := fun T : Hypertree n => B < Nat.card (T.PrimaryHomology p)
  have hcover (s : Draw n u) (hsmall : ¬large s.1) : covered s S := by
    letI : Fintype (Filled p s.1 s.2) := Fintype.ofEquiv _ (fillingEquiv p s.1 s.2).symm.toEquiv
    have hsize := (filled_order_le (p := p) s).trans (le_of_not_gt hsmall)
    obtain ⟨C,hC,e⟩ := FinitePGroupCode.exists_bounded_equiv (Filled p s.1 s.2)
      (PrimaryComponent.isAddPGroup _ p) (by simpa only [Nat.card_eq_fintype_card] using hsize)
    exact ⟨C,hC,e⟩
  let tail := fun s : Draw n u => if covered s S then 0 else countAt p s
  have he : quotientMoment p K (ZMod p) - cutMoment K S = (joint K).expect tail := by
    rw [← joint_moment]
    unfold cutMoment
    rw [← FiniteLaw.expect_sub]
    apply congrArg (FiniteLaw.expect _)
    funext s
    by_cases h : covered s S <;> simp [h,tail]
  rw [he,abs_of_nonneg ((joint K).expect_nonneg (fun s => by
    dsimp [tail,countAt]; split_ifs <;> positivity))]
  have hw (s : Draw n u) : tail s ≤
      (if R < D s.1 then D s.1 else 0) + R*(if large s.1 then 1 else 0) := by
    have hd : 0 ≤ D s.1 := Nat.cast_nonneg _
    have hs : countAt p s ≤ D s.1 := countAt_le s
    by_cases hl : large s.1
    · by_cases hc : covered s S <;> by_cases hr : R < D s.1 <;>
        simp [tail,hc,hr,hl] <;> linarith
    · simp [tail,hcover s hl,hl]
      split_ifs <;> linarith
  let bound (T : Hypertree n) := (if R < D T then D T else 0) + R*(if large T then 1 else 0)
  have project : (joint K).expect (fun s => bound s.1) = (Hypertree.law n).expect bound := by
    unfold joint
    rw [FiniteLaw.expect_sigma]
    apply congrArg (Hypertree.law n).expect
    funext T
    exact FiniteLaw.expect_const (K T) (bound T)
  have hm : (joint K).expect tail ≤ (Hypertree.law n).expect bound :=
    ((joint K).expect_mono hw).trans_eq project
  dsimp only [bound] at hm
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul] at hm
  have hprob : ((Hypertree.law n).expect (fun T => if large T then (1:ℝ) else 0)) =
      (Hypertree.law n).prob large := by
    rw [← FiniteLaw.expect_indicator]
    apply congrArg (Hypertree.law n).expect
    funext T
    by_cases h : large T <;> simp [h]
  rw [hprob] at hm
  change (Hypertree.law n).expect (fun T => if R < D T then D T else 0) < ε/2 at hn
  change (Hypertree.law n).prob large < ε/(2*R) at hb
  have hh := (lt_div_iff₀ (show 0 < 2*R by positivity)).mp hb
  linarith [mul_comm R ((Hypertree.law n).prob large)]

set_option maxHeartbeats 1000000 in
private theorem fair_scalar_limit (hp : Odd p) (u : ℕ) :
    Tendsto (fun k => quotientMoment p (uniformFair u k) (ZMod p)) atTop (𝓝 (1/(p:ℝ)^u)) := by
  have hG : IsAddPGroup p (ZMod p) := IsAddPGroup.of_card (n := 1) (by simp)
  have h := Hypertree.filled_moment_limit_of_marked hG (Hypertree.propositionC hp hG) u
  simp only [ZMod.card,← one_div] at h
  apply h.congr
  intro k
  letI : Fact (3 ≤ treeIndex u k) := ⟨by unfold treeIndex; omega⟩
  unfold Hypertree.tailProcessLaw Hypertree.processLaw quotientMoment uniformFair
  erw [FiniteLaw.expect_sigma]
  apply congrArg (FiniteLaw.expect _)
  funext T
  rw [FiniteLaw.expect_map]
  apply congrArg (FiniteLaw.expect _)
  funext s
  have he := T.filledFaces_coe s
  change (Nat.card (Surjection (PrimaryPart (FirstHomology (T.filledFaces s : Set (Triangle (treeIndex u k+1)))) p)
    (ZMod p)) : ℝ) = _
  rw [he]
  rfl

private theorem abs_sub_of_cut_bounds {a b c d ε : ℝ}
    (h₁ : |a-c| < ε/3) (h : |c-d| < ε/3) (h₂ : |b-d| < ε/3) : |a-b| < ε := by
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₁).1,(abs_lt.mp h).1,(abs_lt.mp h₂).2],
    by linarith [(abs_lt.mp h₁).2,(abs_lt.mp h).2,(abs_lt.mp h₂).1]⟩

set_option maxHeartbeats 1000000 in
theorem scalar_moment_of_quotientLaw (hp : Odd p) (K : SamplingScheme u) (hK : QuotientLaw p K) :
    Tendsto (fun k => quotientMoment p (K k) (ZMod p)) atTop (𝓝 (1/(p:ℝ)^u)) := by
  let L := uniformFair u
  have hL := uniformFair_quotient hp u
  have hd : Tendsto (fun k => quotientMoment p (K k) (ZMod p) - quotientMoment p (L k) (ZMod p))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨S,hS⟩ := cut_error (p := p) (u := u) hp (ε/3) (by linarith)
    have hm := cut_difference K L hK hL S
    filter_upwards [(treeIndex_tendsto u).eventually hS,Metric.tendsto_nhds.mp hm (ε/3) (by linarith)]
      with k hk h
    have h₁ : |quotientMoment p (K k) (ZMod p) - cutMoment (K k) S| < ε/3 := hk (K k)
    have h₂ : |quotientMoment p (L k) (ZMod p) - cutMoment (L k) S| < ε/3 := hk (L k)
    rw [Real.dist_eq,sub_zero] at h ⊢
    exact abs_sub_of_cut_bounds (a := quotientMoment p (K k) (ZMod p))
      (b := quotientMoment p (L k) (ZMod p)) (c := cutMoment (K k) S)
      (d := cutMoment (L k) S) (ε := ε) h₁ h h₂
  simpa only [sub_add_cancel,zero_add,L] using hd.add (fair_scalar_limit hp u)

theorem theoremAQuotient (p u : ℕ) [Fact p.Prime] : TheoremAQuotient p u := by
  intro hp K hI
  refine ⟨fun h => ?_,quotientLaw_of_rank hp K hI⟩
  exact quotient_rank_of_scalar hp K (scalar_moment_of_quotientLaw hp _
    ((independent_reduction K hI).1.mp h))

end Hypertrees.Manuscript
