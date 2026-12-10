import Hypertrees.Manuscript.ScalarPatterns

open scoped Classical BigOperators Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript
variable {p n u : ℕ} [Fact p.Prime]

private theorem rank_from_floor {Ω : ℕ → Type*} [∀ k, Fintype (Ω k)]
    (μ : ∀ k, FiniteLaw (Ω k)) (P : ∀ k, Ω k → Prop) (F : ∀ k, Ω k → ℝ)
    (hl : Tendsto (fun k => (μ k).expect (F k)) atTop (𝓝 (1/(p:ℝ)^u)))
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ω, scalarFloor p u (P k ω) - ε ≤ F k ω) :
    Tendsto (fun k => (μ k).prob (P k)) atTop (𝓝 1) := by
  let g := 1/(p:ℝ)^u
  let b := ((p:ℝ)-1)/(p:ℝ)^u
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb : 0 < b := div_pos (by linarith) (by positivity)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε*b/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hf δ hδ,(tendsto_order.mp hl).2 (g+δ) (by change g < g+δ; linarith)] with k hk hm
  have he := defect_mass_le_excess (μ k) (fun x => ¬P k x) (fun x => F k x+δ) g b (by
    intro x
    have h := hk x
    by_cases hP : P k x <;> simp [scalarFloor,hP] at h ⊢ <;> simp only [g,b,one_div] at h ⊢ <;> linarith)
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const] at he
  have hc := (μ k).prob_not_add_prob (P k)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((μ k).prob_le_one _))]
  have htail : (μ k).prob (fun x => ¬ P k x) < ε := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    calc
      b * (μ k).prob (fun x => ¬ P k x) ≤ (μ k).expect (F k)+δ-g := he
      _ < b*ε := by dsimp [δ] at *; linarith [mul_comm ε b]
  linarith

theorem quotient_rank_of_scalar (hp : Odd p) (K : SamplingScheme u)
    (hl : Tendsto (fun k => quotientMoment p (fun _ : Hypertree (treeIndex u k) =>
      tupleMarginal (K k)) (ZMod p)) atTop (𝓝 (1/(p:ℝ)^u))) :
    Tendsto (fun k => quotientRankProb p (K k)) atTop (𝓝 1) := by
  let F := fun k (x : FaceTuple (treeIndex u k+1) u) => patternMoment p (fun i => faceCycle (x i)) (ZMod p)
  apply rank_from_floor (p := p) (u := u) (fun k => tupleMarginal (K k))
    (fun _ x => FullColumnRank (fun i => boundaryColumn p (x i))) F
  · simpa only [independent_quotientMoment,F,patternMoment] using hl
  · intro ε hε
    let Z := fun (s : FaceTuple (6*u+1) u) (i : Fin u) => faceCycle (s i)
    filter_upwards [(treeIndex_tendsto u).eventually (uniform_scalar_floor hp Z ε hε),
      (treeIndex_tendsto u).eventually (eventually_ge_atTop (6*u))] with k hk hn
    intro x
    obtain ⟨j,s,_,hs,_⟩ := common_face_pattern hn x x
    have hj : (fun i => placeCycle j (Z s i)) = fun i => faceCycle (x i) :=
      funext (fun i => (place_faceCycle j (s i)).trans (congrArg faceCycle (hs i)))
    have htest := hk s j j.injective
    rw [hj] at htest
    simpa only [residueFull,cycleEntries,face_entry,F] using htest

theorem difference_rank_of_scalar_collision (hp : Odd p) (K : SamplingScheme u)
    (hl : Tendsto (fun k => (Hypertree.law (treeIndex u k)).expect
      (fun T => collisionAtTree (p := p) T (tupleMarginal (K k)) (ZMod p))) atTop (𝓝 0)) :
    Tendsto (fun k => differenceRankProb p (K k)) atTop (𝓝 1) := by
  have hG : IsAddPGroup p (ZMod p) := IsAddPGroup.of_card (n := 1) (by simp)
  let μ := fun k => FiniteLaw.prod (tupleMarginal (K k)) (tupleMarginal (K k))
  let F := fun k (xy : FaceTuple (treeIndex u k+1) u × FaceTuple (treeIndex u k+1) u) =>
    patternMoment p (differenceCycles xy.1 xy.2) (ZMod p)
  have hu : Tendsto (fun k => unfilledMoment p (treeIndex u k) (ZMod p)) atTop (𝓝 1) :=
    (Hypertree.unit_moment_limit_of_marked (fun C => Hypertree.propositionC hp C.isAddPGroup)
      (ZMod p) hG).comp (treeIndex_tendsto u)
  apply rank_from_floor (p := p) (u := u) μ
    (fun _ xy => FullColumnRank (differenceColumns p xy.1 xy.2)) F
  · simp_rw [collision_expectation,ZMod.card] at hl
    simpa only [μ,F,one_div,mul_one,zero_add,sub_add_cancel] using
      hl.add (hu.const_mul (((p:ℝ)^u)⁻¹))
  · intro ε hε
    let I := FaceTuple (6*u+1) u
    let Z := fun xy : I × I => differenceCycles xy.1 xy.2
    filter_upwards [(treeIndex_tendsto u).eventually (uniform_scalar_floor hp Z ε hε),
      (treeIndex_tendsto u).eventually (eventually_ge_atTop (6*u))] with k hk hn
    rintro ⟨x,y⟩
    obtain ⟨j,s,t,hs,ht⟩ := common_face_pattern hn x y
    have hj : (fun i => placeCycle j (Z (s,t) i)) = differenceCycles x y := by
      funext i
      simp only [Z,differenceCycles,← placeHom_eq,map_sub]
      simp only [placeHom_eq,place_faceCycle,hs,ht]
    simpa only [hj,residueFull,difference_entry,F] using hk (s,t) j j.injective

end Hypertrees.Manuscript
