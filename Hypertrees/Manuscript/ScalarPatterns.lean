import Hypertrees.Manuscript.FullRankApplications

open scoped Classical BigOperators Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

variable {p d n u : ℕ} [Fact p.Prime]

abbrev residueFull (p : ℕ) [Fact p.Prime] (z : Fin u → CycleLattice (d+1)) :=
  FullColumnRank (fun i e => (cycleEntries z i e : ZMod p))

private theorem place_comp (x : Fin (d+1) → Fin (n+1)) (y : Fin (n+1) → Fin (d+1))
    (h : Function.LeftInverse y x) (z : CycleLattice (d+1)) : placeCycle y (placeCycle x z) = z := by
  simp only [← placeHom_eq]
  conv_lhs => rw [CycleLattice.star_expansion z]
  have hy (i) : y (x i) = i := h i
  simp only [map_sum,map_zsmul,placeHom_triangle,hy]
  exact (CycleLattice.star_expansion z).symm

theorem residueFull_place_iff (x : Fin (d+1) → Fin (n+1)) (hx : Function.Injective x)
    (z : Fin u → CycleLattice (d+1)) :
    residueFull p (fun i => placeCycle x (z i)) ↔ residueFull p z := by
  refine ⟨fullRank_of_placed x z,fun h => ?_⟩
  apply fullRank_of_placed (Function.invFun x)
  simpa only [place_comp x (Function.invFun x) (Function.leftInverse_invFun hx)] using h

/-- Deleting a column with nonzero coefficient in a residue-field relation
preserves the zero test exactly, even after placement in a larger simplex. -/
private theorem drop_relation {k : ℕ} (z : Fin (k+1) → CycleLattice (d+1))
    (a : Fin (k+1) → ZMod p) (j : Fin (k+1)) (hj : a j ≠ 0)
    (ha : ∀ e, ∑ i, a i * (cycleEntries z i e : ZMod p) = 0)
    (f : Cochain (d+1) (ZMod p)) :
    (∀ i, CycleLattice.evaluate f (z i) = 0) ↔
      ∀ i : Fin k, CycleLattice.evaluate f (z (Equiv.swap j 0 i.succ)) = 0 := by
  refine ⟨fun h i => h _, fun h i => ?_⟩
  let v := fun i => CycleLattice.evaluate f (z i)
  have hdot : ∑ i, a i * v i = 0 := by
    change ∑ i, a i * CycleLattice.evaluate f (z i) = 0
    simp only [← edgePairing_eq_evaluate]
    change (∑ i, a i * ∑ e : Edge (d+1), cycleEntries z i e • f e.val.1 e.val.2) = 0
    simp only [zsmul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    simp only [← mul_assoc,← Finset.sum_mul,ha e,zero_mul]
  let σ := Equiv.swap j 0
  have hsum := Equiv.sum_comp σ (fun l => a l * v l)
  rw [hdot,Fin.sum_univ_succ] at hsum
  have ht : (∑ t : Fin k, a (σ t.succ) * v (σ t.succ)) = 0 :=
    Finset.sum_eq_zero (fun t _ => by rw [show v (σ t.succ) = 0 from h t,mul_zero])
  change a (σ 0) * v (σ 0) + _ = 0 at hsum
  rw [ht,add_zero] at hsum
  have hzero : v (σ 0) = 0 := (mul_eq_zero.mp hsum).resolve_left (by simpa [σ] using hj)
  obtain ⟨b,rfl⟩ := σ.surjective i
  exact Fin.cases hzero (fun t => h t) b

private theorem killingMoment_drop {k : ℕ} (z : Fin (k+1) → CycleLattice (d+1))
    (a : Fin (k+1) → ZMod p) (j : Fin (k+1)) (hj : a j ≠ 0)
    (ha : ∀ e, ∑ i, a i * (cycleEntries z i e : ZMod p) = 0) (m : ℕ) :
    killingMoment p z (ZMod p) m =
      killingMoment p (fun i : Fin k => z (Equiv.swap j 0 i.succ)) (ZMod p) m := by
  have hG : IsAddPGroup p (ZMod p) := IsAddPGroup.of_card (n := 1) (by simp)
  rw [killingMoment_eq_descent_sum hG,killingMoment_eq_descent_sum hG]
  apply Finset.sum_congr rfl
  intro c _
  have hh (b : CochainClass (d+m+1) (ZMod p)) :
      (∀ i, CochainClass.evaluate b (includeCycle (show d ≤ d+m by omega) (z i)) = 0) ↔
        ∀ t : Fin k, CochainClass.evaluate b
          (includeCycle (show d ≤ d+m by omega) (z (Equiv.swap j 0 t.succ))) = 0 := by
    induction b using Quotient.inductionOn with
    | h f =>
      change (∀ i, CochainClass.evaluate (CochainClass.mk f) (includeCycle _ (z i)) = 0) ↔
        ∀ t : Fin k, CochainClass.evaluate (CochainClass.mk f) (includeCycle _ (z (Equiv.swap j 0 t.succ))) = 0
      simp only [CochainClass.evaluate_mk,includeCycle_eq_placement,evaluate_placement]
      exact drop_relation z a j hj ha _
  by_cases H : ∀ i, CochainClass.evaluate c.val (includeCycle (show d ≤ d+m by omega) (z i)) = 0
  · rw [if_pos H, if_pos ((hh c.val).mp H)]
  · rw [if_neg H, if_neg (mt (hh c.val).mpr H)]

/-- The scalar moment has a power-of-p limit. The exponent is found by
successively deleting dependent columns, and equals u exactly at full rank. -/
theorem scalar_pattern_limit (hp : Odd p) (z : Fin u → CycleLattice (d+1)) :
    ∃ r ≤ u, (r = u ↔ residueFull p z) ∧
      Tendsto (killingMoment p z (ZMod p)) atTop (𝓝 (1 / (p:ℝ)^r)) := by
  induction u with
  | zero =>
    exact ⟨0,le_rfl,⟨fun _ c _ => funext (fun i => Fin.elim0 i),fun _ => rfl⟩,
      by simpa using killingMoment_empty hp z (ZMod p) (IsAddPGroup.of_card (n := 1) (by simp))⟩
  | succ k ih =>
    by_cases hf : residueFull p z
    · refine ⟨k+1,le_rfl,⟨fun _ => hf,fun _ => rfl⟩,?_⟩
      simpa [one_div] using fixedCycleMoments p hp d (k+1) z hf (ZMod p)
        (IsAddPGroup.of_card (n := 1) (by simp))
    · unfold residueFull FullColumnRank at hf
      push_neg at hf
      obtain ⟨a,ha,hn⟩ := hf
      obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra! h
        exact hn (funext h)
      obtain ⟨r,hr,_,hl⟩ := ih (fun i : Fin k => z (Equiv.swap j 0 i.succ))
      refine ⟨r,by omega,⟨fun h => by omega,fun h => (hn (h a ha)).elim⟩,?_⟩
      exact hl.congr (fun m => (killingMoment_drop z a j hj ha m).symm)

def scalarFloor (p u : ℕ) (full : Prop) : ℝ :=
  1/(p:ℝ)^u + (if full then 0 else ((p:ℝ)-1)/(p:ℝ)^u)

theorem scalarFloor_le {r u : ℕ} (hr : r ≤ u) (full : Prop) (hf : r=u ↔ full) :
    scalarFloor p u full ≤ 1/(p:ℝ)^r := by
  have hb : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_cases h : full
  · simp [scalarFloor,h,hf.mpr h]
  · have hlt : r < u := lt_of_le_of_ne hr (mt hf.mp h)
    have hpow := pow_le_pow_right₀ hb.le (show r+1 ≤ u by omega)
    rw [pow_succ] at hpow
    have hrat : (p:ℝ)/(p:ℝ)^u ≤ 1/(p:ℝ)^r := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa [mul_comm] using hpow
    calc
      scalarFloor p u full = (p:ℝ)/(p:ℝ)^u := by simp only [scalarFloor,if_neg h,← add_div] <;> ring
      _ ≤ _ := hrat

/-- One lower bound, with a positive gap on deficient patterns, holds on
every injective placement of every member of a finite family. -/
theorem uniform_scalar_floor {I : Type*} [Fintype I] (hp : Odd p)
    (Z : I → Fin u → CycleLattice (d+1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t, ∀ x : Fin (d+1) → Fin (n+1), Function.Injective x →
      scalarFloor p u (residueFull p (fun i => placeCycle x (Z t i))) - ε ≤
        patternMoment p (fun i => placeCycle x (Z t i)) (ZMod p) := by
  have hG : IsAddPGroup p (ZMod p) := IsAddPGroup.of_card (n := 1) (by simp)
  have each (t) : ∀ᶠ m : ℕ in atTop, scalarFloor p u (residueFull p (Z t)) - ε ≤
      killingMoment p (Z t) (ZMod p) m := by
    obtain ⟨r,hr,hf,hl⟩ := scalar_pattern_limit hp (Z t)
    have hb := scalarFloor_le (p := p) hr _ hf
    filter_upwards [(tendsto_order.mp hl).1 (scalarFloor p u (residueFull p (Z t))-ε)
      (by linarith)] with m hm
    exact hm.le
  have fin (S : Finset I) : ∀ᶠ m : ℕ in atTop, ∀ t ∈ S,
      scalarFloor p u (residueFull p (Z t)) - ε ≤ killingMoment p (Z t) (ZMod p) m := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert t S _ ih =>
      filter_upwards [each t,ih] with m ht hs
      simpa only [Finset.forall_mem_insert] using And.intro ht hs
  have hall : ∀ᶠ m : ℕ in atTop, ∀ t, scalarFloor p u (residueFull p (Z t)) - ε ≤
      killingMoment p (Z t) (ZMod p) m := by simpa using fin Finset.univ
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp hall
  apply Filter.eventually_atTop.mpr
  refine ⟨d+M,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=d+m := ⟨n-d,by omega⟩
  intro t x hx
  rw [patternMoment_place hG _ _ hx,propext (residueFull_place_iff x hx _)]
  exact hM m (by omega) t

end Hypertrees.Manuscript
