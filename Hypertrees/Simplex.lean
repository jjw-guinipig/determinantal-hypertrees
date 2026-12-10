import Hypertrees.Cochains
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The simplex support inequality

Every support is counted on increasing pairs or increasing triples.  The
proof counts the support of the star gauges exactly: each nonzero triangle
boundary contributes once at each of its three vertices.
-/

namespace Hypertrees.Cochain

variable {n : ℕ} {G : Type*} [AddCommGroup G]

theorem curl_swap_last (f : Cochain n G) (i j k : Fin n) :
    curl f i k j = -curl f i j k := by
  unfold curl
  rw [apply_reverse f j k]
  abel

theorem curl_cycle (f : Cochain n G) (i j k : Fin n) :
    curl f k i j = curl f i j k := by
  unfold curl
  rw [apply_reverse f i k, apply_reverse f j k]
  abel

@[simp] theorem curl_repeat_first (f : Cochain n G) (i j : Fin n) :
    curl f i i j = 0 := by simp [curl]

@[simp] theorem curl_repeat_last (f : Cochain n G) (i j : Fin n) :
    curl f i j j = 0 := by simp [curl]

@[simp] theorem curl_repeat_outer (f : Cochain n G) (i j : Fin n) :
    curl f i j i = 0 := by
  unfold curl
  rw [apply_reverse f i j, apply_self]
  abel

noncomputable section

/-- The support of the coboundary, counted on increasing triples. -/
def triangleSupport (f : Cochain n G) : Finset (Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ curl f t.1 t.2.1 t.2.2 ≠ 0)

def triangleSupportCard (f : Cochain n G) : ℕ := (triangleSupport f).card

private def triangleIndicator (f : Cochain n G) (i j k : Fin n) : ℕ := by
  classical
  exact if i < j ∧ j < k ∧ curl f i j k ≠ 0 then 1 else 0

private def incidenceIndicator (f : Cochain n G) (i j k : Fin n) : ℕ := by
  classical
  exact if i < j ∧ curl f i j k ≠ 0 then 1 else 0

private theorem triangleSupportCard_eq_sum (f : Cochain n G) :
    triangleSupportCard f = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      triangleIndicator f i j k := by
  classical
  simp only [triangleSupportCard, triangleSupport, Finset.card_eq_sum_ones,
    Finset.sum_filter, Fintype.sum_prod_type, triangleIndicator]

private theorem supportCard_starGauge_eq_sum (f : Cochain n G) (v : Fin n) :
    supportCard (starGauge f v) = ∑ i : Fin n, ∑ j : Fin n,
      incidenceIndicator f i j v := by
  classical
  unfold supportCard support
  rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rfl

private theorem incidence_decomposition (f : Cochain n G) (i j k : Fin n) :
    incidenceIndicator f i j k = triangleIndicator f i j k +
      triangleIndicator f i k j + triangleIndicator f k i j := by
  classical
  unfold incidenceIndicator triangleIndicator
  rw [curl_swap_last f i j k, curl_cycle f i j k]
  by_cases hz : curl f i j k = 0
  · simp [hz]
  · have hik : i ≠ k := by
      intro h
      subst k
      exact hz (curl_repeat_outer f i j)
    have hjk : j ≠ k := by
      intro h
      subst k
      exact hz (curl_repeat_last f i j)
    simp only [neg_ne_zero]
    split_ifs <;> simp_all <;> omega

/-- Exact double counting of nonzero boundary triangles by their three anchors. -/
theorem sum_starGauge_supportCard (f : Cochain n G) :
    (∑ v : Fin n, supportCard (starGauge f v)) = 3 * triangleSupportCard f := by
  classical
  have h₁ : (∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n, triangleIndicator f i j v) =
      triangleSupportCard f := by
    rw [triangleSupportCard_eq_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  have h₂ : (∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n, triangleIndicator f i v j) =
      triangleSupportCard f := by
    rw [triangleSupportCard_eq_sum, Finset.sum_comm]
  calc
    (∑ v : Fin n, supportCard (starGauge f v)) =
        ∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (triangleIndicator f i j v + triangleIndicator f i v j +
            triangleIndicator f v i j) := by
      simp_rw [supportCard_starGauge_eq_sum, incidence_decomposition]
    _ = (∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n, triangleIndicator f i j v) +
        (∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n, triangleIndicator f i v j) +
        (∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n, triangleIndicator f v i j) := by
      simp only [Finset.sum_add_distrib]
    _ = triangleSupportCard f + triangleSupportCard f + triangleSupportCard f := by
      rw [h₁, h₂, ← triangleSupportCard_eq_sum]
    _ = 3 * triangleSupportCard f := by omega

/-- Meshulam--Wallach's simplex inequality in a form valid also for `n = 0`. -/
theorem simplex_support_inequality (f : Cochain n G) :
    n * minSupport f ≤ 3 * triangleSupportCard f := by
  classical
  calc
    n * minSupport f = ∑ _v : Fin n, minSupport f := by simp
    _ ≤ ∑ v : Fin n, supportCard (starGauge f v) := by
      apply Finset.sum_le_sum
      intro v hv
      exact minSupport_le_supportCard_gauge f (fun i => f i v)
    _ = 3 * triangleSupportCard f := sum_starGauge_supportCard f

/-- The divided real-valued form used in the manuscript. -/
theorem simplex_support_inequality_real (f : Cochain n G) (hn : 0 < n) :
    (minSupport f : ℝ) ≤ 3 / (n : ℝ) * (triangleSupportCard f : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ) * (minSupport f : ℝ) ≤ 3 * (triangleSupportCard f : ℝ) := by
    exact_mod_cast simplex_support_inequality f
  calc
    (minSupport f : ℝ) ≤ (3 * (triangleSupportCard f : ℝ)) / n :=
      (le_div_iff₀ hn').2 (by nlinarith)
    _ = 3 / (n : ℝ) * (triangleSupportCard f : ℝ) := by ring

end
end Hypertrees.Cochain
