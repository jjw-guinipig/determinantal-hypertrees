module

public import Hypertrees.Cochains
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Fintype.Pi

/-!
# The integral cycle lattice and its star coordinates

An integral edge chain is represented by an alternating integer matrix.  Its
boundary vanishes precisely when every row sum vanishes.  The anchor is vertex
`0`; this is the paper's last-vertex construction after relabeling.
-/

public section

namespace Hypertrees

/-- Increasing representatives of the unoriented edges. -/
@[expose] def Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

instance (n : ℕ) : Fintype (Edge n) := inferInstanceAs (Fintype {e : Fin n × Fin n // e.1 < e.2})
instance (n : ℕ) : DecidableEq (Edge n) := inferInstanceAs (DecidableEq {e : Fin n × Fin n // e.1 < e.2})

theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  change Fintype.card {e : Fin n × Fin n // e.1 < e.2} = _
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt]
  simp

/-- Alternating matrices, with diagonal zero even in the presence of 2-torsion. -/
@[expose] def alternatingSubgroup (n : ℕ) (G : Type*) [AddCommGroup G] :
    AddSubgroup (Fin n → Fin n → G) where
  carrier := {a | (∀ i, a i i = 0) ∧ ∀ i j, a j i = -a i j}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    constructor
    · intro i
      change a i i + b i i = 0
      rw [ha.1, hb.1, add_zero]
    · intro i j
      change a j i + b j i = -(a i j + b i j)
      rw [ha.2, hb.2]
      abel
  neg_mem' := by
    intro a ha
    constructor
    · intro i
      change -a i i = 0
      rw [ha.1, neg_zero]
    · intro i j
      change -a j i = -(-a i j)
      rw [ha.2]

abbrev Alternating (n : ℕ) (G : Type*) [AddCommGroup G] := ↥(alternatingSubgroup n G)

namespace Alternating

variable {n : ℕ} {G : Type*} [AddCommGroup G]

@[expose] def toCochain (a : Alternating n G) : Cochain n G :=
  ⟨a.val, a.property.1, a.property.2⟩

@[expose] def ofCochain (f : Cochain n G) : Alternating n G :=
  ⟨f.val, f.diagonal, f.skew⟩

@[expose] def fromEdges (a : Edge n → G) : Alternating n G := by
  refine ⟨fun i j => if h : i < j then a ⟨(i,j), h⟩
    else if h : j < i then -a ⟨(j,i), h⟩ else 0, ?_⟩
  constructor
  · intro i
    simp
  · intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt_of_gt hij]
    · subst j
      simp
    · simp [hij, not_lt_of_gt hij]

@[expose] def restrictEdges : Alternating n G →+ (Edge n → G) where
  toFun a e := a.val e.val.1 e.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Alternating matrices are exactly independent labels on increasing edges. -/
@[expose] def edgeEquiv (n : ℕ) (G : Type*) [AddCommGroup G] :
    Alternating n G ≃+ (Edge n → G) where
  toFun := restrictEdges
  invFun := fromEdges
  left_inv a := by
    apply Subtype.ext
    funext i j
    change (if i < j then a.val i j else if j < i then -a.val j i else 0) = a.val i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij]
    · subst j
      simp [a.property.1]
    · rw [ite_eq_right (not_lt_of_gt hij), ite_eq_left hij]
      exact (a.property.2 j i).symm
  right_inv a := by
    funext e
    exact dite_eq_left e.property
  map_add' _ _ := rfl

end Alternating

/-- The incidence kernel in the integral edge-chain group of a complete graph. -/
@[expose] def cycleSubgroup (n : ℕ) : AddSubgroup (Fin n → Fin n → ℤ) where
  carrier := {z | z ∈ alternatingSubgroup n ℤ ∧ ∀ i, ∑ j, z i j = 0}
  zero_mem' := by simp [alternatingSubgroup]
  add_mem' := by
    intro a b ha hb
    refine ⟨(alternatingSubgroup n ℤ).add_mem ha.1 hb.1, ?_⟩
    intro i
    change ∑ j, (a i j + b i j) = 0
    rw [Finset.sum_add_distrib, ha.2, hb.2, add_zero]
  neg_mem' := by
    intro a ha
    refine ⟨(alternatingSubgroup n ℤ).neg_mem ha.1, ?_⟩
    intro i
    change ∑ j, -a i j = 0
    rw [Finset.sum_neg_distrib, ha.2, neg_zero]

abbrev CycleLattice (n : ℕ) := ↥(cycleSubgroup n)

namespace CycleLattice

variable {n : ℕ}

theorem alternating_total_sum (a : Alternating n ℤ) : ∑ i, ∑ j, a.val i j = 0 := by
  have h : (∑ i, ∑ j, a.val i j) = -(∑ i, ∑ j, a.val i j) := by
    calc
      (∑ i, ∑ j, a.val i j) = ∑ j, ∑ i, a.val i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -a.val j i := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact a.property.2 j i
      _ = -(∑ i, ∑ j, a.val i j) := by simp
  omega

@[expose] def fill (a : Alternating n ℤ) : Fin (n+1) → Fin (n+1) → ℤ :=
  Fin.cases (Fin.cases 0 (fun j => ∑ k, a.val j k))
    (fun i => Fin.cases (-∑ k, a.val i k) (fun j => a.val i j))

@[simp] theorem fill_zero_zero (a : Alternating n ℤ) : fill a 0 0 = 0 := rfl
@[simp] theorem fill_zero_succ (a : Alternating n ℤ) (j : Fin n) :
    fill a 0 j.succ = ∑ k, a.val j k := rfl
@[simp] theorem fill_succ_zero (a : Alternating n ℤ) (i : Fin n) :
    fill a i.succ 0 = -∑ k, a.val i k := rfl
@[simp] theorem fill_succ_succ (a : Alternating n ℤ) (i j : Fin n) :
    fill a i.succ j.succ = a.val i j := rfl

/-- Fill anchor edges uniquely so that an alternating matrix becomes a cycle. -/
@[expose] def fromAlternating (a : Alternating n ℤ) : CycleLattice (n+1) := by
  refine ⟨fill a, ?_⟩
  constructor
  · constructor
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · exact a.property.1 i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simp
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · exact a.property.2 i j
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.sum_univ_succ]
      simpa using alternating_total_sum a
    · rw [Fin.sum_univ_succ]
      simp

@[expose] def restrictAnchor : CycleLattice (n+1) →+ Alternating n ℤ where
  toFun z := ⟨fun i j => z.val i.succ j.succ,
    (fun i => z.property.1.1 i.succ),
    (fun i j => z.property.1.2 i.succ j.succ)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem succ_zero_eq (z : CycleLattice (n+1)) (i : Fin n) :
    z.val i.succ 0 = -∑ j : Fin n, z.val i.succ j.succ := by
  have h := z.property.2 i.succ
  rw [Fin.sum_univ_succ] at h
  omega

theorem zero_succ_eq (z : CycleLattice (n+1)) (i : Fin n) :
    z.val 0 i.succ = ∑ j : Fin n, z.val i.succ j.succ := by
  rw [z.property.1.2 i.succ 0, succ_zero_eq, neg_neg]

/-- A cycle is determined by its edges away from the anchor. -/
theorem ext_away_anchor {z w : CycleLattice (n+1)}
    (h : ∀ i j : Fin n, z.val i.succ j.succ = w.val i.succ j.succ) : z = w := by
  apply Subtype.ext
  funext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact (z.property.1.1 0).trans (w.property.1.1 0).symm
    · rw [zero_succ_eq, zero_succ_eq]
      exact Finset.sum_congr rfl (fun k _ => h j k)
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [succ_zero_eq, succ_zero_eq]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => h i k)
    · exact h i j

@[expose] def anchorEquiv (n : ℕ) : CycleLattice (n+1) ≃+ Alternating n ℤ where
  toFun := restrictAnchor
  invFun := fromAlternating
  left_inv z := by
    apply ext_away_anchor
    intro i j
    rfl
  right_inv a := by
    apply Subtype.ext
    funext i j
    rfl
  map_add' _ _ := rfl

/-- Integral star coordinates: there are `n.choose 2` independent coordinates. -/
@[expose] def starCoordinates (n : ℕ) : CycleLattice (n+1) ≃+ (Edge n → ℤ) :=
  (anchorEquiv n).trans (Alternating.edgeEquiv n ℤ)

@[simp] theorem starCoordinates_apply (z : CycleLattice (n+1)) (e : Edge n) :
    starCoordinates n z e = z.val e.val.1.succ e.val.2.succ := rfl

/-- The oriented edge from `i` to `j`, embedded in the alternating array. -/
@[expose] def edgeChain (i j : Fin n) : Alternating n ℤ := by
  refine ⟨fun a b => (if a = i ∧ b = j then 1 else 0) -
    (if a = j ∧ b = i then 1 else 0), ?_⟩
  constructor
  · intro a
    simp [and_comm]
  · intro a b
    simp only [and_comm]
    abel

@[simp] theorem edgeChain_apply (i j a b : Fin n) :
    (edgeChain i j).val a b = (if a = i ∧ b = j then 1 else 0) -
      (if a = j ∧ b = i then 1 else 0) := rfl

theorem edgeChain_row_sum (i j a : Fin n) :
    ∑ b, (edgeChain i j).val a b =
      (if a = i then 1 else 0) - (if a = j then 1 else 0) := by
  simp only [edgeChain_apply, Finset.sum_sub_distrib]
  have hsum (i j : Fin n) : (∑ b : Fin n, if a = i ∧ b = j then (1 : ℤ) else 0) =
      if a = i then 1 else 0 := by
    by_cases h : a = i <;> simp [h]
  rw [hsum, hsum]

/-- The actual integral boundary `[ij] + [jk] - [ik]`. -/
@[expose] def triangle (i j k : Fin n) : CycleLattice n := by
  refine ⟨(edgeChain i j + edgeChain j k - edgeChain i k).val, ?_⟩
  constructor
  · exact (edgeChain i j + edgeChain j k - edgeChain i k).property
  · intro a
    change ∑ b, ((edgeChain i j).val a b + (edgeChain j k).val a b -
      (edgeChain i k).val a b) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [edgeChain_row_sum, edgeChain_row_sum, edgeChain_row_sum]
    abel

@[simp] theorem triangle_apply (i j k a b : Fin n) :
    (triangle i j k).val a b = (edgeChain i j).val a b +
      (edgeChain j k).val a b - (edgeChain i k).val a b := rfl

theorem triangle_anchor_identity (v i j k : Fin n) :
    triangle i j k = triangle v i j + triangle v j k - triangle v i k := by
  apply Subtype.ext
  funext a b
  change _ = ((triangle v i j).val a b + (triangle v j k).val a b) -
    (triangle v i k).val a b
  simp only [triangle_apply]
  abel

theorem triangle_zero_left (i j : Fin n) : triangle i i j = 0 := by
  apply Subtype.ext
  funext a b
  simp [triangle_apply]

theorem triangle_zero_right (i j : Fin n) : triangle i j j = 0 := by
  apply Subtype.ext
  funext a b
  simp [triangle_apply]

theorem triangle_swap_right (i j k : Fin n) : triangle i k j = -triangle i j k := by
  apply Subtype.ext
  funext a b
  change _ = -(triangle i j k).val a b
  simp only [triangle_apply, edgeChain_apply]
  abel

theorem starCoordinates_triangle (e d : Edge n) :
    starCoordinates n (triangle 0 e.val.1.succ e.val.2.succ) d =
      if d = e then 1 else 0 := by
  rw [starCoordinates_apply]
  simp only [triangle_apply, edgeChain_apply, Fin.succ_ne_zero, false_and,
    and_false, ite_false, zero_add, sub_zero, Fin.succ_inj]
  have rev : ¬ (d.val.1 = e.val.2 ∧ d.val.2 = e.val.1) := by
    rintro ⟨h₁, h₂⟩
    have hd := d.property
    rw [h₁, h₂] at hd
    exact (not_lt_of_gt e.property) hd
  have same : (d.val.1 = e.val.1 ∧ d.val.2 = e.val.2) ↔ d = e := by
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Subtype.ext (Prod.ext h₁ h₂)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp [rev, same]

/-- Every cycle is the integer combination of the anchor triangles given by
its coefficients away from the anchor. -/
theorem star_expansion (z : CycleLattice (n+1)) :
    z = ∑ e : Edge n, (starCoordinates n z e) •
      triangle 0 e.val.1.succ e.val.2.succ := by
  apply (starCoordinates n).injective
  funext d
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply,
    starCoordinates_triangle]
  simp

section Evaluation

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The homomorphism on the integral cycle lattice determined by a cochain. -/
@[expose] def evaluate (f : Cochain (n+1) G) : CycleLattice (n+1) →+ G where
  toFun z := ∑ e : Edge n, (starCoordinates n z e) •
    Cochain.curl f 0 e.val.1.succ e.val.2.succ
  map_zero' := by simp
  map_add' z w := by simp [add_zsmul, Finset.sum_add_distrib]

@[simp] theorem evaluate_star_triangle (f : Cochain (n+1) G) (e : Edge n) :
    evaluate f (triangle 0 e.val.1.succ e.val.2.succ) =
      Cochain.curl f 0 e.val.1.succ e.val.2.succ := by
  change (∑ d : Edge n, (starCoordinates n (triangle 0 e.val.1.succ e.val.2.succ) d) •
    Cochain.curl f 0 d.val.1.succ d.val.2.succ) = _
  simp only [starCoordinates_triangle]
  simp

theorem evaluate_anchor_triangle (f : Cochain (n+1) G) (i j : Fin (n+1)) :
    evaluate f (triangle 0 i j) = Cochain.curl f 0 i j := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [triangle_zero_left, map_zero]
    simp [Cochain.curl]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [triangle_swap_right, triangle_zero_left, neg_zero, map_zero]
      simp only [Cochain.curl, Cochain.apply_self, sub_zero]
      rw [Cochain.apply_reverse f 0 i.succ]
      simp
    · rcases lt_trichotomy i j with hij | hij | hij
      · exact evaluate_star_triangle f ⟨(i,j), hij⟩
      · subst j
        rw [triangle_zero_right, map_zero]
        simp [Cochain.curl]
      · rw [triangle_swap_right 0 j.succ i.succ, map_neg]
        rw [evaluate_star_triangle f ⟨(j,i), hij⟩]
        simp only [Cochain.curl]
        rw [Cochain.apply_reverse f j.succ i.succ]
        abel

/-- Cochain evaluation agrees with the boundary formula on every triangle. -/
@[simp] theorem evaluate_triangle (f : Cochain (n+1) G) (i j k : Fin (n+1)) :
    evaluate f (triangle i j k) = Cochain.curl f i j k := by
  rw [triangle_anchor_identity 0 i j k, map_sub, map_add]
  rw [evaluate_anchor_triangle, evaluate_anchor_triangle, evaluate_anchor_triangle]
  simp only [Cochain.curl]
  abel

@[simp] theorem evaluate_gauge (f : Cochain (n+1) G) (b : Fin (n+1) → G) :
    evaluate (Cochain.gauge f b) = evaluate f := by
  ext z
  simp [evaluate, Cochain.curl_gauge]

@[simp] theorem evaluate_map (φ : G →+ H) (f : Cochain (n+1) G) :
    evaluate (Cochain.map φ f) = φ.comp (evaluate f) := by
  ext z
  simp [evaluate, Cochain.curl_map, map_sum]

/-- The generated subgroup in the cochain argument is the actual image of the
integral cycle-lattice homomorphism. -/
theorem evaluate_range_eq_closure (f : Cochain (n+1) G) :
    (evaluate f).range = AddSubgroup.closure
      (Set.range (fun t : Fin (n+1) × Fin (n+1) × Fin (n+1) =>
        Cochain.curl f t.1 t.2.1 t.2.2)) := by
  apply le_antisymm
  · rintro y ⟨z, rfl⟩
    change (∑ e : Edge n, (starCoordinates n z e) •
      Cochain.curl f 0 e.val.1.succ e.val.2.succ) ∈ _
    apply AddSubgroup.sum_mem
    intro e _
    apply AddSubgroup.zsmul_mem
    exact AddSubgroup.subset_closure ⟨(0,e.val.1.succ,e.val.2.succ), rfl⟩
  · apply (AddSubgroup.closure_le _).mpr
    rintro y ⟨⟨i,j,k⟩, rfl⟩
    exact ⟨triangle i j k, evaluate_triangle f i j k⟩

/-- A homomorphism on cycles gives its unique representative vanishing on the
anchor star. -/
@[expose] def ofHom (ψ : CycleLattice (n+1) →+ G) : Cochain (n+1) G where
  val i j := ψ (triangle 0 i j)
  diagonal i := by rw [triangle_zero_right, map_zero]
  skew i j := by rw [triangle_swap_right, map_neg]

@[simp] theorem ofHom_apply (ψ : CycleLattice (n+1) →+ G) (i j : Fin (n+1)) :
    ofHom ψ i j = ψ (triangle 0 i j) := rfl

@[simp] theorem curl_ofHom (ψ : CycleLattice (n+1) →+ G) (i j k : Fin (n+1)) :
    Cochain.curl (ofHom ψ) i j k = ψ (triangle i j k) := by
  simp only [Cochain.curl, ofHom_apply]
  rw [← map_add, ← map_sub, ← triangle_anchor_identity]

@[simp] theorem evaluate_ofHom (ψ : CycleLattice (n+1) →+ G) :
    evaluate (ofHom ψ) = ψ := by
  ext z
  calc
    evaluate (ofHom ψ) z = ∑ e : Edge n, (starCoordinates n z e) •
        ψ (triangle 0 e.val.1.succ e.val.2.succ) := by
      simp [evaluate]
    _ = ψ (∑ e : Edge n, (starCoordinates n z e) •
        triangle 0 e.val.1.succ e.val.2.succ) := by simp
    _ = ψ z := congrArg ψ (star_expansion z).symm

theorem ofHom_evaluate (f : Cochain (n+1) G) :
    ofHom (evaluate f) = Cochain.starGauge f 0 := by
  ext i j
  rw [ofHom_apply, evaluate_triangle, Cochain.starGauge_apply]
  simp only [Cochain.curl]
  rw [Cochain.apply_reverse f 0 j, Cochain.apply_reverse f 0 i]
  abel

/-- Freely prescribe the images of the integral star basis. -/
@[expose] def homOfLabels (a : Edge n → G) : CycleLattice (n+1) →+ G where
  toFun z := ∑ e : Edge n, (starCoordinates n z e) • a e
  map_zero' := by simp
  map_add' z w := by simp [add_zsmul, Finset.sum_add_distrib]

@[simp] theorem homOfLabels_star_triangle (a : Edge n → G) (e : Edge n) :
    homOfLabels a (triangle 0 e.val.1.succ e.val.2.succ) = a e := by
  change (∑ d : Edge n, (starCoordinates n (triangle 0 e.val.1.succ e.val.2.succ) d) •
    a d) = _
  simp only [starCoordinates_triangle]
  simp

@[expose] def homCoordinates (n : ℕ) (G : Type*) [AddCommGroup G] :
    (CycleLattice (n+1) →+ G) ≃ (Edge n → G) where
  toFun ψ e := ψ (triangle 0 e.val.1.succ e.val.2.succ)
  invFun := homOfLabels
  left_inv ψ := by
    ext z
    change (∑ e : Edge n, (starCoordinates n z e) •
      ψ (triangle 0 e.val.1.succ e.val.2.succ)) = ψ z
    calc
      _ = ψ (∑ e : Edge n, (starCoordinates n z e) •
        triangle 0 e.val.1.succ e.val.2.succ) := by simp
      _ = ψ z := congrArg ψ (star_expansion z).symm
  right_inv a := by
    funext e
    exact homOfLabels_star_triangle a e

end Evaluation

end CycleLattice

namespace CochainClass

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- Evaluation is well defined on cochains modulo coboundaries. -/
@[expose] def evaluate : CochainClass (n+1) G → (CycleLattice (n+1) →+ G) :=
  Quotient.lift CycleLattice.evaluate (by
    intro f g h
    obtain ⟨b, rfl⟩ := h
    exact (CycleLattice.evaluate_gauge f b).symm)

@[simp] theorem evaluate_mk (f : Cochain (n+1) G) :
    evaluate (mk f) = CycleLattice.evaluate f := rfl

/-- The concrete cochain-class / cycle-homomorphism correspondence. -/
@[expose] def homEquiv (n : ℕ) (G : Type*) [AddCommGroup G] :
    CochainClass (n+1) G ≃ (CycleLattice (n+1) →+ G) where
  toFun := evaluate
  invFun ψ := mk (CycleLattice.ofHom ψ)
  left_inv := by
    intro c
    refine Quotient.inductionOn c ?_
    intro f
    apply Quotient.sound
    apply Cochain.gaugeEquivalent_symm
    refine ⟨fun i => f i 0, ?_⟩
    exact CycleLattice.ofHom_evaluate f
  right_inv ψ := CycleLattice.evaluate_ofHom ψ

/-- A class has precisely one free coefficient for every non-anchor edge. -/
@[expose] def edgeEquiv (n : ℕ) (G : Type*) [AddCommGroup G] :
    CochainClass (n+1) G ≃ (Edge n → G) :=
  (homEquiv n G).trans (CycleLattice.homCoordinates n G)

noncomputable instance (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype (CochainClass (n+1) G) :=
  Fintype.ofEquiv (Edge n → G) (edgeEquiv n G).symm

theorem card (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype.card (CochainClass (n+1) G) = (Fintype.card G) ^ n.choose 2 := by
  rw [Fintype.card_congr (edgeEquiv n G), Fintype.card_fun, card_edge]

end CochainClass
end Hypertrees
