import Hypertrees.Homology
import Hypertrees.CompleteSkeleton
import Hypertrees.Simplex
import Hypertrees.Determinantal

/-!
# The actual boundary matrices of the complete two-skeleton

Edges and triangles are indexed by their increasing orientations. The matrix
entries below are the coefficients of `[ij] + [jk] - [ik]`. We identify the
matrix Laplacian with the coordinate Hodge identity and then restrict it to
orthonormal cycle coordinates.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.BoundaryMatrices

variable {n : ℕ}

/-- Coordinates of a cochain on increasing edges. -/
def edgeValues (f : Cochain n ℝ) : Edge n → ℝ := fun e => f e.val.1 e.val.2

/-- Extend edge coordinates to an antisymmetric cochain. -/
def cochainOfEdges (x : Edge n → ℝ) : Cochain n ℝ :=
  (Alternating.fromEdges x).toCochain

@[simp] theorem edgeValues_cochainOfEdges (x : Edge n → ℝ) :
    edgeValues (cochainOfEdges x) = x := by
  funext e
  change (if h : e.val.1 < e.val.2 then x ⟨e.val, h⟩
    else if h : e.val.2 < e.val.1 then -x ⟨(e.val.2, e.val.1), h⟩ else 0) = x e
  rw [dite_eq_left e.property]
  rfl

/-- The triangle-to-edge boundary matrix. -/
def triangleBoundary (n : ℕ) : Matrix (Edge n) (Triangle n) ℝ := fun e t =>
  (if e.val.1 = t.val.1 ∧ e.val.2 = t.val.2.1 then 1 else 0) +
  (if e.val.1 = t.val.2.1 ∧ e.val.2 = t.val.2.2 then 1 else 0) -
  (if e.val.1 = t.val.1 ∧ e.val.2 = t.val.2.2 then 1 else 0)

/-- The edge-to-vertex boundary matrix, with boundary `[j]-[i]`. -/
def edgeBoundary (n : ℕ) : Matrix (Fin n) (Edge n) ℝ := fun i e =>
  (if i = e.val.2 then 1 else 0) - (if i = e.val.1 then 1 else 0)

private theorem sum_edges (F : Fin n → Fin n → ℝ) :
    (∑ e : Edge n, F e.val.1 e.val.2) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then F i j else 0 := by
  have h := Finset.sum_subtype (F := inferInstance)
    (p := fun e : Fin n × Fin n => e.1 < e.2)
    (Finset.univ.filter fun e => e.1 < e.2) (by intro e; simp)
    (fun e => F e.1 e.2)
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2),
        F e.1 e.2 := h.symm
    _ = _ := by rw [Finset.sum_filter, Fintype.sum_prod_type]

private theorem sum_triangles (F : Fin n → Fin n → Fin n → ℝ) :
    (∑ t : Triangle n, F t.val.1 t.val.2.1 t.val.2.2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then F i j k else 0 := by
  have h := Finset.sum_subtype (F := inferInstance)
    (p := fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (by intro t; simp) (fun t => F t.1 t.2.1 t.2.2)
  calc
    _ = ∑ t ∈ Finset.univ.filter
        (fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
        F t.1 t.2.1 t.2.2 := h.symm
    _ = _ := by simp only [Finset.sum_filter, Fintype.sum_prod_type]

private theorem edge_delta_sum (f : Cochain n ℝ) (i j : Fin n) (hij : i < j) :
    (∑ e : Edge n, (if e.val.1 = i ∧ e.val.2 = j then (1 : ℝ) else 0) *
      edgeValues f e) = f i j := by
  unfold edgeValues
  rw [sum_edges (fun a b => (if a = i ∧ b = j then (1 : ℝ) else 0) * f a b)]
  have h (a b : Fin n) :
      (if a < b then (if a = i ∧ b = j then (1 : ℝ) else 0) * f a b else 0) =
      if a = i then if b = j then f i j else 0 else 0 := by
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b
        simp [hij]
      · simp [hb]
    · simp [ha]
  simp_rw [h]
  simp

/-- The transpose boundary matrix evaluates triangle coboundaries. -/
theorem transpose_boundary_mulVec (f : Cochain n ℝ) (t : Triangle n) :
    (triangleBoundary n).transpose.mulVec (edgeValues f) t =
      Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, triangleBoundary,
    add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [edge_delta_sum f _ _ t.property.1,
    edge_delta_sum f _ _ t.property.2,
    edge_delta_sum f _ _ (lt_trans t.property.1 t.property.2)]
  rfl

private theorem sum_triangles_first_edge (F : Fin n → Fin n → Fin n → ℝ)
    (i j : Fin n) (hij : i < j) :
    (∑ t : Triangle n,
      (if i = t.val.1 ∧ j = t.val.2.1 then (1 : ℝ) else 0) *
        F t.val.1 t.val.2.1 t.val.2.2) =
      ∑ k : Fin n, if j < k then F i j k else 0 := by
  rw [sum_triangles (fun a b c =>
    (if i = a ∧ j = b then (1 : ℝ) else 0) * F a b c)]
  have h (a b c : Fin n) :
      (if a < b ∧ b < c then
        (if i = a ∧ j = b then (1 : ℝ) else 0) * F a b c else 0) =
      if a = i then if b = j then if j < c then F i j c else 0 else 0 else 0 := by
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b
        simp [hij]
      · simp [hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]
  simp_rw [h]
  simp

private theorem sum_triangles_last_edge (F : Fin n → Fin n → Fin n → ℝ)
    (i j : Fin n) (hij : i < j) :
    (∑ t : Triangle n,
      (if i = t.val.2.1 ∧ j = t.val.2.2 then (1 : ℝ) else 0) *
        F t.val.1 t.val.2.1 t.val.2.2) =
      ∑ k : Fin n, if k < i then F k i j else 0 := by
  rw [sum_triangles (fun a b c =>
    (if i = b ∧ j = c then (1 : ℝ) else 0) * F a b c)]
  have h (a b c : Fin n) :
      (if a < b ∧ b < c then
        (if i = b ∧ j = c then (1 : ℝ) else 0) * F a b c else 0) =
      if b = i then if c = j then if a < i then F a i j else 0 else 0 else 0 := by
    by_cases hb : b = i
    · subst b
      by_cases hc : c = j
      · subst c
        simp [hij]
      · simp [hc, Ne.symm hc]
    · simp [hb, Ne.symm hb]
  simp_rw [h]
  simp

private theorem sum_triangles_outer_edge (F : Fin n → Fin n → Fin n → ℝ)
    (i j : Fin n) :
    (∑ t : Triangle n,
      (if i = t.val.1 ∧ j = t.val.2.2 then (1 : ℝ) else 0) *
        F t.val.1 t.val.2.1 t.val.2.2) =
      ∑ k : Fin n, if i < k ∧ k < j then F i k j else 0 := by
  rw [sum_triangles (fun a b c =>
    (if i = a ∧ j = c then (1 : ℝ) else 0) * F a b c)]
  have h (a b c : Fin n) :
      (if a < b ∧ b < c then
        (if i = a ∧ j = c then (1 : ℝ) else 0) * F a b c else 0) =
      if a = i then if c = j then if i < b ∧ b < j then F i b j else 0 else 0 else 0 := by
    by_cases ha : a = i
    · subst a
      by_cases hc : c = j
      · subst c
        simp
      · simp [hc, Ne.symm hc]
    · simp [ha, Ne.symm ha]
  simp_rw [h]
  simp

/-- Summing the three incidences of each increasing triangle gives the third-vertex sum. -/
theorem boundary_mulVec_curl (f : Cochain n ℝ) (e : Edge n) :
    (triangleBoundary n).mulVec
      (fun t => Cochain.curl f t.val.1 t.val.2.1 t.val.2.2) e =
        ∑ k : Fin n, Cochain.curl f e.val.1 e.val.2 k := by
  simp only [Matrix.mulVec, dotProduct, triangleBoundary, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_triangles_first_edge _ _ _ e.property,
    sum_triangles_last_edge _ _ _ e.property, sum_triangles_outer_edge]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Cochain.curl_cycle f e.val.1 e.val.2 k,
    Cochain.curl_swap_last f e.val.1 e.val.2 k]
  rcases lt_trichotomy k e.val.1 with hk | hk | hk
  · have hkj : k < e.val.2 := lt_trans hk e.property
    simp [hk, not_lt_of_gt hk, not_lt_of_gt hkj]
  · subst k
    simp [e.property]
  · rcases lt_trichotomy k e.val.2 with hkj | hkj | hkj
    · simp [hk, hkj, not_lt_of_gt hk, not_lt_of_gt hkj]
    · subst k
      simp [e.property]
    · simp [hk, hkj, not_lt_of_gt hk, not_lt_of_gt hkj]

private theorem edgeChain_coefficient (i j : Fin n) (hij : i < j) (e : Edge n) :
    ((CycleLattice.edgeChain i j).val e.val.1 e.val.2 : ℝ) =
      if e.val.1 = i ∧ e.val.2 = j then 1 else 0 := by
  have hrev : ¬(e.val.1 = j ∧ e.val.2 = i) := by
    rintro ⟨h₁, h₂⟩
    have he := e.property
    rw [h₁, h₂] at he
    exact (lt_asymm hij he)
  simp [CycleLattice.edgeChain_apply, hrev]

/-- The real matrix entries are the actual integral triangle-boundary coefficients. -/
theorem triangleBoundary_eq_integral (e : Edge n) (t : Triangle n) :
    triangleBoundary n e t = (t.boundary.val e.val.1 e.val.2 : ℝ) := by
  symm
  simp only [Triangle.boundary, CycleLattice.triangle_apply, Int.cast_add, Int.cast_sub]
  rw [edgeChain_coefficient _ _ t.property.1,
    edgeChain_coefficient _ _ t.property.2,
    edgeChain_coefficient _ _ (lt_trans t.property.1 t.property.2)]
  rfl

/-- The matrix upper Laplacian is the third-vertex curl sum. -/
theorem upper_gram_mulVec (x : Edge n → ℝ) (e : Edge n) :
    (triangleBoundary n * (triangleBoundary n).transpose).mulVec x e =
      ∑ k : Fin n, Cochain.curl (cochainOfEdges x) e.val.1 e.val.2 k := by
  rw [← Matrix.mulVec_mulVec]
  have ht : (triangleBoundary n).transpose.mulVec x =
      (fun t => Cochain.curl (cochainOfEdges x) t.val.1 t.val.2.1 t.val.2.2) := by
    funext t
    simpa only [edgeValues_cochainOfEdges] using transpose_boundary_mulVec (cochainOfEdges x) t
  rw [ht]
  exact boundary_mulVec_curl (cochainOfEdges x) e

/-- On the real cycle space the upper Gram operator is `n` times the identity. -/
theorem upper_gram_mulVec_on_cycles (x : Edge n → ℝ)
    (hx : Cochain.IsCycle (cochainOfEdges x)) :
    (triangleBoundary n * (triangleBoundary n).transpose).mulVec x = (n : ℝ) • x := by
  funext e
  rw [upper_gram_mulVec, Cochain.upper_laplacian_on_cycles _ hx]
  have he : cochainOfEdges x e.val.1 e.val.2 = x e :=
    congrFun (edgeValues_cochainOfEdges x) e
  rw [he]
  simp [nsmul_eq_mul]

private theorem sum_edges_head (F : Fin n → Fin n → ℝ) (i : Fin n) :
    (∑ e : Edge n, (if i = e.val.1 then (1 : ℝ) else 0) * F e.val.1 e.val.2) =
      ∑ j : Fin n, if i < j then F i j else 0 := by
  rw [sum_edges (fun a b => (if i = a then (1 : ℝ) else 0) * F a b)]
  have h (a b : Fin n) :
      (if a < b then (if i = a then (1 : ℝ) else 0) * F a b else 0) =
      if a = i then if i < b then F i b else 0 else 0 := by
    by_cases ha : a = i
    · subst a
      simp
    · simp [ha, Ne.symm ha]
  simp_rw [h]
  simp

private theorem sum_edges_tail (F : Fin n → Fin n → ℝ) (i : Fin n) :
    (∑ e : Edge n, (if i = e.val.2 then (1 : ℝ) else 0) * F e.val.1 e.val.2) =
      ∑ j : Fin n, if j < i then F j i else 0 := by
  rw [sum_edges (fun a b => (if i = b then (1 : ℝ) else 0) * F a b)]
  have h (a b : Fin n) :
      (if a < b then (if i = b then (1 : ℝ) else 0) * F a b else 0) =
      if b = i then if a < i then F a i else 0 else 0 := by
    by_cases hb : b = i
    · subst b
      simp
    · simp [hb, Ne.symm hb]
  simp_rw [h]
  simp

/-- Vertex boundaries are the negatives of the antisymmetric row sums. -/
theorem edgeBoundary_mulVec (f : Cochain n ℝ) (i : Fin n) :
    (edgeBoundary n).mulVec (edgeValues f) i = -∑ j : Fin n, f i j := by
  simp only [Matrix.mulVec, dotProduct, edgeBoundary, edgeValues, sub_mul,
    Finset.sum_sub_distrib]
  rw [sum_edges_tail, sum_edges_head, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Cochain.apply_reverse f i j]
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, not_lt_of_gt hij]
  · subst j
    simp
  · simp [hij, not_lt_of_gt hij]

theorem edgeBoundary_mulVec_coordinates (x : Edge n → ℝ) (i : Fin n) :
    (edgeBoundary n).mulVec x i = -∑ j : Fin n, cochainOfEdges x i j := by
  simpa only [edgeValues_cochainOfEdges] using edgeBoundary_mulVec (cochainOfEdges x) i

/-- The transpose incidence matrix takes differences at the two endpoints. -/
theorem transpose_edgeBoundary_mulVec (y : Fin n → ℝ) (e : Edge n) :
    (edgeBoundary n).transpose.mulVec y e = y e.val.2 - y e.val.1 := by
  simp [Matrix.mulVec, dotProduct, edgeBoundary, sub_mul, Finset.sum_sub_distrib,
    ite_mul]

/-- The lower Gram operator is the difference of the two row sums. -/
theorem lower_gram_mulVec (x : Edge n → ℝ) (e : Edge n) :
    ((edgeBoundary n).transpose * edgeBoundary n).mulVec x e =
      (∑ j : Fin n, cochainOfEdges x e.val.1 j) -
        ∑ j : Fin n, cochainOfEdges x e.val.2 j := by
  rw [← Matrix.mulVec_mulVec, transpose_edgeBoundary_mulVec,
    edgeBoundary_mulVec_coordinates, edgeBoundary_mulVec_coordinates]
  ring

/-- The complete two-skeleton Hodge identity for the actual finite boundary matrices. -/
theorem complete_boundary_hodge :
    triangleBoundary n * (triangleBoundary n).transpose +
      (edgeBoundary n).transpose * edgeBoundary n =
        (n : ℝ) • (1 : Matrix (Edge n) (Edge n) ℝ) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  funext e
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [upper_gram_mulVec, lower_gram_mulVec]
  have he : cochainOfEdges x e.val.1 e.val.2 = x e :=
    congrFun (edgeValues_cochainOfEdges x) e
  simpa only [he, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul] using
    Cochain.complete_skeleton_hodge (cochainOfEdges x) e.val.1 e.val.2

/-- The cycle condition used above is exactly the kernel of the incidence matrix. -/
theorem isCycle_iff_incidence_kernel (x : Edge n → ℝ) :
    Cochain.IsCycle (cochainOfEdges x) ↔ (edgeBoundary n).mulVec x = 0 := by
  constructor
  · intro h
    funext i
    rw [edgeBoundary_mulVec_coordinates, h i, neg_zero]
    rfl
  · intro h i
    have hi := congrFun h i
    rw [edgeBoundary_mulVec_coordinates] at hi
    exact neg_eq_zero.mp hi

/-- The boundary of each triangle has zero vertex boundary. -/
theorem edgeBoundary_mul_triangleBoundary :
    edgeBoundary n * triangleBoundary n = 0 := by
  ext i t
  let b : Fin n → ℝ := fun j => if i = j then 1 else 0
  let f : Cochain n ℝ := Cochain.gauge 0 b
  have hf : edgeValues f = fun e => edgeBoundary n i e := by
    funext e
    simp [f, b, edgeValues, edgeBoundary]
  change (∑ e : Edge n, edgeBoundary n i e * triangleBoundary n e t) = 0
  calc
    _ = (triangleBoundary n).transpose.mulVec (edgeValues f) t := by
      simp only [hf, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    _ = Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 := transpose_boundary_mulVec f t
    _ = 0 := by simp [f, Cochain.curl]

/-- Every real cycle in the complete graph is a real linear combination of triangle boundaries. -/
theorem isCycle_iff_exists_triangle_boundary (hn : 0 < n) (x : Edge n → ℝ) :
    Cochain.IsCycle (cochainOfEdges x) ↔
      ∃ y : Triangle n → ℝ, (triangleBoundary n).mulVec y = x := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  constructor
  · intro hx
    refine ⟨(n : ℝ)⁻¹ • (triangleBoundary n).transpose.mulVec x, ?_⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, upper_gram_mulVec_on_cycles x hx,
      smul_smul, inv_mul_cancel₀ hn0, one_smul]
  · rintro ⟨y, rfl⟩
    apply (isCycle_iff_incidence_kernel _).2
    rw [Matrix.mulVec_mulVec, edgeBoundary_mul_triangleBoundary, Matrix.zero_mulVec]

section CycleCoordinates

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- Triangle boundaries expressed in a system of orthonormal cycle coordinates. -/
def cycleBoundary (B : Matrix (Edge n) r ℝ) : Matrix r (Triangle n) ℝ :=
  B.transpose * triangleBoundary n

omit [Fintype r] in
/-- Every orthonormal system of cycles sees the full upper Gram operator as `nI`. -/
theorem cycleBoundary_gram (B : Matrix (Edge n) r ℝ)
    (hB : B.transpose * B = 1)
    (hcycles : ∀ j, Cochain.IsCycle (cochainOfEdges (fun e => B e j))) :
    cycleBoundary B * (cycleBoundary B).transpose = (n : ℝ) • (1 : Matrix r r ℝ) := by
  have hJB : (triangleBoundary n * (triangleBoundary n).transpose) * B = (n : ℝ) • B := by
    ext e j
    exact congrFun (upper_gram_mulVec_on_cycles (fun e => B e j) (hcycles j)) e
  unfold cycleBoundary
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    B.transpose * triangleBoundary n * ((triangleBoundary n).transpose * B)
        = B.transpose * ((triangleBoundary n * (triangleBoundary n).transpose) * B) := by
          simp only [Matrix.mul_assoc]
    _ = B.transpose * ((n : ℝ) • B) := by rw [hJB]
    _ = (n : ℝ) • (1 : Matrix r r ℝ) := by rw [Matrix.mul_smul, hB]

omit [Fintype r] in
/-- The restriction statement expressed entirely in terms of the two boundary matrices. -/
theorem cycleBoundary_gram_of_incidence (B : Matrix (Edge n) r ℝ)
    (hB : B.transpose * B = 1) (hD : edgeBoundary n * B = 0) :
    cycleBoundary B * (cycleBoundary B).transpose = (n : ℝ) • (1 : Matrix r r ℝ) := by
  apply cycleBoundary_gram B hB
  intro j
  apply (isCycle_iff_incidence_kernel _).2
  funext i
  exact congrFun₂ hD i j

theorem cycleBoundary_gram_det_pos (hn : 0 < n) (B : Matrix (Edge n) r ℝ)
    (hB : B.transpose * B = 1)
    (hcycles : ∀ j, Cochain.IsCycle (cochainOfEdges (fun e => B e j))) :
    0 < (cycleBoundary B * (cycleBoundary B).transpose).det := by
  rw [cycleBoundary_gram B hB hcycles, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_pos (Nat.cast_pos.mpr hn) _

/-- The normalized containment formula for actual triangle boundaries in orthonormal cycle coordinates. -/
theorem cycleBoundary_containment (hn : 0 < n) (B : Matrix (Edge n) r ℝ)
    (hB : B.transpose * B = 1)
    (hcycles : ∀ j, Cochain.IsCycle (cochainOfEdges (fun e => B e j)))
    (Y : Finset (Triangle n)) :
    FiniteLaw.prob (Determinantal.subsetLaw (cycleBoundary B)
      (cycleBoundary_gram_det_pos hn B hB hcycles)) (fun S => S ⊆ Y) =
        ((n : ℝ)⁻¹ • (Determinantal.restrictColumns (cycleBoundary B) Y *
          (Determinantal.restrictColumns (cycleBoundary B) Y).transpose)).det :=
  Determinantal.subset_containment_probability_of_scalar_gram (cycleBoundary B)
    (cycleBoundary_gram_det_pos hn B hB hcycles) (n : ℝ)
    (cycleBoundary_gram B hB hcycles) Y

end CycleCoordinates

/-- Sum an orientation-independent face statistic over the triangles
incident with an edge, using the third vertex as the index. -/
theorem sum_incident_triangles_even (F : Fin n → Fin n → Fin n → ℝ)
    (hcycle : ∀ i j k, F k i j = F i j k)
    (hswap : ∀ i j k, F i k j = F i j k) (e : Edge n) :
    (∑ t : Triangle n, (triangleBoundary n e t)^2 * F t.val.1 t.val.2.1 t.val.2.2) =
      ∑ k : Fin n, if k ≠ e.val.1 ∧ k ≠ e.val.2 then F e.val.1 e.val.2 k else 0 := by
  have hsq (t : Triangle n) : (triangleBoundary n e t)^2 =
      (if e.val.1 = t.val.1 ∧ e.val.2 = t.val.2.1 then (1 : ℝ) else 0) +
      (if e.val.1 = t.val.2.1 ∧ e.val.2 = t.val.2.2 then 1 else 0) +
      (if e.val.1 = t.val.1 ∧ e.val.2 = t.val.2.2 then 1 else 0) := by
    have hi := t.property.1
    have hj := t.property.2
    have he := e.property
    unfold triangleBoundary
    split_ifs <;> simp_all
  simp_rw [hsq, add_mul, Finset.sum_add_distrib]
  rw [sum_triangles_first_edge F _ _ e.property,
    sum_triangles_last_edge F _ _ e.property, sum_triangles_outer_edge F]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hcycle, hswap]
  have he := e.property
  split_ifs <;> simp_all <;> omega

end Hypertrees.BoundaryMatrices
