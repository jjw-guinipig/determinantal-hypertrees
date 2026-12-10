import Hypertrees.MainMomentLimit

/-!
# The trivial coefficient group

The marked assertion is exact, without any limit or sparse estimate, for
a trivial target. This separates the trivial case before the positive-rank
moment bootstrap used for nontrivial coefficient groups.
-/

open scoped BigOperators Classical Topology
open Filter

noncomputable section

namespace Hypertrees
namespace FiniteLaw

variable {G : Type*} [Fintype G] [Subsingleton G] [Nonempty G]

theorem eq_uniform_of_subsingleton (μ : FiniteLaw G) : μ = uniform := by
  let _ : Unique G := {
    default := Classical.choice (inferInstance : Nonempty G)
    uniq := fun _ => Subsingleton.elim _ _
  }
  apply FiniteLaw.ext
  intro g
  have h := μ.total
  simp only [Fintype.sum_unique] at h
  simpa [FiniteLaw.uniform, Subsingleton.elim g default] using h

end FiniteLaw

/-- There is exactly one surjection to the trivial group. -/
@[instance_reducible]
def uniqueSurjectionTrivial (A G : Type*) [AddCommGroup A] [AddCommGroup G]
    [Subsingleton G] : Unique (Surjection A G) where
  default := ⟨0, fun _g => ⟨0, Subsingleton.elim _ _⟩⟩
  uniq _φ := Subtype.ext (AddMonoidHom.ext (fun _ => Subsingleton.elim _ _))

namespace Hypertree

variable {p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G] [Subsingleton G]

theorem primaryMarkedSum_trivial {n : ℕ} (T : Hypertree n)
    (hG : IsAddPGroup p G) (F : FiniteLaw G → ℝ) :
    CochainMarkedMoments.primaryMarkedSum T.faces hG F = F FiniteLaw.uniform := by
  let _ := uniqueSurjectionTrivial (T.PrimaryHomology p) G
  unfold CochainMarkedMoments.primaryMarkedSum
  simp only [Fintype.sum_unique, FiniteLaw.eq_uniform_of_subsingleton]

/-- Proposition C is unconditional for a trivial target group. -/
theorem markedLimit_trivial (hG : IsAddPGroup p G) : MarkedLimit hG := by
  intro F _hF
  have h (n : ℕ) : (law n).expect (fun T =>
      CochainMarkedMoments.primaryMarkedSum T.faces hG F) = F FiniteLaw.uniform := by
    simp only [primaryMarkedSum_trivial, FiniteLaw.expect_const]
  simpa only [h] using (tendsto_const_nhds : Tendsto (fun _n : ℕ => F FiniteLaw.uniform)
    atTop (𝓝 (F FiniteLaw.uniform)))

end Hypertree
end Hypertrees
