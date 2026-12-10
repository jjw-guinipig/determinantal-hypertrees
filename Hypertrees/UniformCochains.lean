import Hypertrees.CochainBoundaryLaw
import Hypertrees.FiniteKernel

/-!
# Independent edge labels give uniform cochain classes

The explicit gauge decomposition identifies a cochain with its quotient class
and its labels along the anchor star. This proves the uniform pushforward;
the mere count of classes is not used as a substitute for equal fibers.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees
namespace Cochain

def alternatingEquiv (n : ℕ) (G : Type*) [AddCommGroup G] :
    Cochain n G ≃ Alternating n G where
  toFun := Alternating.ofCochain
  invFun := Alternating.toCochain
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent coordinates are the labels on increasing edges. -/
def edgeEquiv (n : ℕ) (G : Type*) [AddCommGroup G] :
    Cochain n G ≃ (Edge n → G) :=
  (alternatingEquiv n G).trans (Alternating.edgeEquiv n G).toEquiv

instance (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype (Cochain n G) :=
  Fintype.ofEquiv (Edge n → G) (edgeEquiv n G).symm

instance (n : ℕ) (G : Type*) [AddCommGroup G] : Nonempty (Cochain n G) := ⟨0⟩

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- Reconstruct a cochain from its class and anchor-star labels. -/
def ofClassStar (c : CochainClass (n+1) G) (b : Fin n → G) : Cochain (n+1) G :=
  gauge (CycleLattice.ofHom (CochainClass.evaluate c)) (Fin.cases 0 b)

theorem ofClassStar_class (c : CochainClass (n+1) G) (b : Fin n → G) :
    CochainClass.mk (ofClassStar c b) = c := by
  apply (CochainClass.homEquiv n G).injective
  change CycleLattice.evaluate (gauge (CycleLattice.ofHom (CochainClass.evaluate c)) _) = _
  rw [CycleLattice.evaluate_gauge, CycleLattice.evaluate_ofHom]
  rfl

@[simp] theorem ofClassStar_anchor (c : CochainClass (n+1) G) (b : Fin n → G)
    (i : Fin n) : ofClassStar c b 0 i.succ = b i := by
  simp [ofClassStar, gauge_apply, CycleLattice.ofHom_apply, CycleLattice.triangle_zero_left]

theorem ofClassStar_mk (f : Cochain (n+1) G) :
    ofClassStar (CochainClass.mk f) (fun i => f 0 i.succ) = f := by
  unfold ofClassStar
  rw [CochainClass.evaluate_mk, CycleLattice.ofHom_evaluate]
  have hb : Fin.cases 0 (fun i : Fin n => f 0 i.succ) = fun i => -f i 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using apply_reverse f j.succ 0
  rw [hb]
  exact gauge_neg f (fun i => f i 0)

/-- An actual bijection, so every quotient class has exactly the same number
of cochain representatives. -/
def classStarEquiv (n : ℕ) (G : Type*) [AddCommGroup G] :
    Cochain (n+1) G ≃ CochainClass (n+1) G × (Fin n → G) where
  toFun f := (CochainClass.mk f, fun i => f 0 i.succ)
  invFun cb := ofClassStar cb.1 cb.2
  left_inv := ofClassStar_mk
  right_inv cb := by
    apply Prod.ext
    · exact ofClassStar_class cb.1 cb.2
    · funext i
      exact ofClassStar_anchor cb.1 cb.2 i

/-- Every class has exactly one free label on each non-anchor star edge. -/
def classFiberEquiv (c : CochainClass (n+1) G) :
    {f : Cochain (n+1) G // CochainClass.mk f = c} ≃ (Fin n → G) where
  toFun f i := f.val 0 i.succ
  invFun b := ⟨ofClassStar c b, ofClassStar_class c b⟩
  left_inv f := by
    apply Subtype.ext
    simpa only [f.property] using ofClassStar_mk f.val
  right_inv b := by
    funext i
    exact ofClassStar_anchor c b i

theorem card_classFiber [Fintype G] (c : CochainClass (n+1) G) :
    Fintype.card {f : Cochain (n+1) G // CochainClass.mk f = c} =
      Fintype.card G ^ n := by
  rw [Fintype.card_congr (classFiberEquiv c), Fintype.card_fun, Fintype.card_fin]

end Cochain

namespace UniformCochains

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

instance : Nonempty (CochainClass (n+1) G) := ⟨CochainClass.mk 0⟩

/-- The input law is uniform on all independent increasing-edge label tuples. -/
def law (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : FiniteLaw (Cochain n G) :=
  FiniteLaw.map (Cochain.edgeEquiv n G).symm FiniteLaw.uniform

theorem law_eq_uniform (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    law n G = FiniteLaw.uniform :=
  FiniteLaw.map_uniform_equiv (Cochain.edgeEquiv n G).symm

theorem map_fst_uniform {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    FiniteLaw.map Prod.fst (FiniteLaw.uniform : FiniteLaw (α × β)) =
      (FiniteLaw.uniform : FiniteLaw α) := by
  rw [FiniteLaw.uniform_prod]
  apply FiniteLaw.ext
  intro a
  simp only [FiniteLaw.map_apply, Fintype.sum_prod_type, FiniteLaw.prod_apply]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, FiniteLaw.total]

/-- Uniform independent edge labels push forward to the uniform class law. -/
theorem quotient_law (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    FiniteLaw.map CochainClass.mk (law (n+1) G) =
      (FiniteLaw.uniform : FiniteLaw (CochainClass (n+1) G)) := by
  rw [law_eq_uniform]
  have h := congrArg (FiniteLaw.map Prod.fst)
    (FiniteLaw.map_uniform_equiv (Cochain.classStarEquiv n G))
  rw [FiniteLaw.map_map, map_fst_uniform] at h
  exact h

/-- The exact `q^(-r)` probability used in the determinant-polynomial argument. -/
theorem quotient_mass (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (c : CochainClass (n+1) G) :
    FiniteLaw.map CochainClass.mk (law (n+1) G) c =
      ((Fintype.card G : ℝ) ^ n.choose 2)⁻¹ := by
  rw [quotient_law]
  simp [FiniteLaw.uniform, CochainClass.card]

/-- The exact averaging identity used when replacing sums over classes by
expectations under independently sampled edge labels. -/
theorem expect_class_statistic (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (F : CochainClass (n+1) G → ℝ) :
    (law (n+1) G).expect (fun f => F (CochainClass.mk f)) =
      ((Fintype.card G : ℝ) ^ n.choose 2)⁻¹ * ∑ c, F c := by
  rw [← FiniteLaw.expect_map, quotient_law]
  simp [FiniteLaw.expect, FiniteLaw.uniform, CochainClass.card, ← Finset.mul_sum]

/-- The equivalent unnormalized class-sum identity. -/
theorem sum_class_statistic (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (F : CochainClass (n+1) G → ℝ) :
    (∑ c, F c) = (Fintype.card G : ℝ) ^ n.choose 2 *
      (law (n+1) G).expect (fun f => F (CochainClass.mk f)) := by
  rw [expect_class_statistic]
  have h : (Fintype.card G : ℝ) ^ n.choose 2 ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

end UniformCochains
end Hypertrees
