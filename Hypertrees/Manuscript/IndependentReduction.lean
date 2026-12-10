import Hypertrees.Manuscript.Model

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Manuscript

variable {n u : ℕ}

@[simp] theorem marginal_const (ν : FiniteLaw (FaceTuple (n+1) u)) :
    tupleMarginal (fun _ : Hypertree n => ν) = ν := by
  unfold tupleMarginal
  apply FiniteLaw.ext
  intro x
  rw [← FiniteLaw.prob_eq, FiniteLaw.prob_map, FiniteLaw.prob_sigma]
  change (Hypertree.law n).expect (fun _ => ν.prob (fun y => y = x)) = ν x
  simp [FiniteLaw.prob_eq]

private theorem same_limit {x y δ : ℕ → ℝ} {c : ℝ}
    (h : ∀ k, |x k - y k| ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 c) ↔ Tendsto y atTop (𝓝 c) := by
  have hd : Tendsto (fun k => x k - y k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [Real.norm_eq_abs] using squeeze_zero (fun k => abs_nonneg _) h hδ
  constructor
  · intro hx
    have he : (fun k => x k - (x k - y k)) = y := by funext k; ring
    simpa only [he, sub_zero] using hx.sub hd
  · intro hy
    simpa only [sub_add_cancel, zero_add] using hd.add hy

/-- Both asymptotic observables can be evaluated with independent tuples drawn from the marginal. -/
theorem independent_reduction {p : ℕ} [Fact p.Prime] (K : SamplingScheme u)
    (h : AsymptoticallyIndependent K) :
    (QuotientLaw p K ↔ QuotientLaw p (fun k _ => tupleMarginal (K k))) ∧
    (ConditionalUniformity p K ↔ ConditionalUniformity p (fun k _ => tupleMarginal (K k))) := by
  constructor
  · have hm (G : Type) [AddCommGroup G] (c : ℝ) := same_limit (c := c)
        (fun k => classMass_decoupling p (K k) G) h
    constructor <;> intro hQ G _ _ hG
    · exact (hm G _).mp (hQ G hG)
    · exact (hm G _).mpr (hQ G hG)
  · exact same_limit (fun k => boundaryTV_decoupling p (K k)) h

end Hypertrees.Manuscript
