import Hypertrees.Manuscript.PatternCancellation
import Hypertrees.Manuscript.CycleFourierReduction

open scoped Classical BigOperators
noncomputable section

namespace Hypertrees.Manuscript

variable {d n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def edge01 (d : ℕ) : Edge (d+2) := ⟨(0, (0 : Fin (d+1)).succ), Fin.succ_pos _⟩

private def vertexMap (i j : Fin n) (t : Fin d → Fin n) : Fin (d+2) → Fin n :=
  Fin.cons i (Fin.cons j t)

private theorem vertexMap_without_right (i j : Fin n) (t : Fin d → Fin n) (a : Fin (d+2))
    (h : a ≠ (0 : Fin (d+1)).succ) : vertexMap i j t a = vertexMap i i t a := by
  cases a using Fin.cases with
  | zero => rfl
  | succ a =>
    cases a using Fin.cases with
    | zero => exact (h rfl).elim
    | succ a => rfl

private theorem vertexMap_without_left (i j : Fin n) (t : Fin d → Fin n) (a : Fin (d+2))
    (h : a ≠ 0) : vertexMap i j t a = vertexMap j j t a := by
  cases a using Fin.cases with
  | zero => exact (h rfl).elim
  | succ a => rfl

private def edgeFactor (f : Cochain n G) (ψ : Edge (d+2) → AddChar G ℂ)
    (x : Fin (d+2) → Fin n) (e : Edge (d+2)) : ℂ := ψ e (f (x e.val.1) (x e.val.2))

/-- Ordered labels place the distinguished edge at (0,1). Every other edge
touches at most one of its endpoints. This gives explicit left and right
factors even when the frozen vertex map has repeated images. -/
private theorem edgeFactor_split (f : Cochain n G) (ψ : Edge (d+2) → AddChar G ℂ)
    (i j : Fin n) (t : Fin d → Fin n) (e : Edge (d+2)) (hne : e ≠ edge01 d) :
    let b := (0 : Fin (d+1)).succ
    let hits := e.val.1 = b ∨ e.val.2 = b
    edgeFactor f ψ (vertexMap i j t) e =
      (if hits then 1 else edgeFactor f ψ (vertexMap i i t) e) *
      (if hits then edgeFactor f ψ (vertexMap j j t) e else 1) := by
  dsimp only
  by_cases hh : e.val.1 = (0 : Fin (d+1)).succ ∨ e.val.2 = (0 : Fin (d+1)).succ
  · have hr : e.val.2 ≠ 0 := by
      intro he
      have hlt := e.property
      rw [he] at hlt
      exact (not_lt_of_ge (Fin.zero_le _)) hlt
    have hl : e.val.1 ≠ 0 := by
      intro he
      rcases hh with h | h
      · exact Fin.succ_ne_zero _ (h.symm.trans he)
      · exact hne (Subtype.ext (Prod.ext he h))
    simp only [if_pos hh, one_mul, edgeFactor,
      vertexMap_without_left i j t _ hl, vertexMap_without_left i j t _ hr]
  · push_neg at hh
    simp only [hh.1, hh.2, or_self, if_false, mul_one, edgeFactor,
      vertexMap_without_right i j t _ hh.1, vertexMap_without_right i j t _ hh.2]

def patternTest (f : Cochain n G) (ψ : Edge (d+2) → AddChar G ℂ)
    (x : Fin (d+2) → Fin n) : ℂ :=
  (∏ e ∈ Finset.univ.erase (edge01 d), edgeFactor f ψ x e) *
    characterMatrix f (ψ (edge01 d)) (x 0) (x (0 : Fin (d+1)).succ)

private theorem unit_edge_prod (S : Finset (Edge (d+2))) (g : Edge (d+2) → ℂ)
    (hg : ∀ e, ‖g e‖ = 1) : ‖∏ e ∈ S, g e‖ = 1 := by
  simp [norm_prod, hg]

/-- The operator bound applies to the product of all edge characters with no
factorization hypothesis. The test uses a zero diagonal on the distinguished
edge, agreeing with its character value on injective vertex placements. -/
theorem edge_product_bound [Nonempty (Fin n)] (hn : 0 < n) (hd : d+2 ≤ Fintype.card (Fin n))
    (f : Cochain n G) (ψ : Edge (d+2) → AddChar G ℂ) (hψ : ψ (edge01 d) ≠ 0) :
    ‖complexMean (FiniteLaw.withoutReplacement (d+2) hd) (patternTest f ψ)‖ ≤
      characterNorm f + 2 * (((d+2).choose 2 : ℝ) / n) := by
  let S := Finset.univ.erase (edge01 d)
  let b := (0 : Fin (d+1)).succ
  let H := fun e : Edge (d+2) => e.val.1 = b ∨ e.val.2 = b
  let L := fun (t : Fin d → Fin n) (i : Fin n) => ∏ e ∈ S,
    if H e then (1:ℂ) else edgeFactor f ψ (vertexMap i i t) e
  let R := fun (t : Fin d → Fin n) (j : Fin n) => ∏ e ∈ S,
    if H e then edgeFactor f ψ (vertexMap j j t) e else (1:ℂ)
  refine injective_pattern_bound hn hd f (ψ (edge01 d)) hψ _ ?_ L R ?_ ?_ ?_
  · intro x
    unfold patternTest
    rw [norm_mul, unit_edge_prod _ (edgeFactor f ψ x) (fun e => AddChar.norm_apply _ _), one_mul]
    unfold characterMatrix
    split_ifs <;> simp [AddChar.norm_apply]
  · intro t i
    apply le_of_eq
    exact unit_edge_prod _ _ (fun e => by by_cases h : H e <;> simp [h, edgeFactor, AddChar.norm_apply])
  · intro t j
    apply le_of_eq
    exact unit_edge_prod _ _ (fun e => by by_cases h : H e <;> simp [h, edgeFactor, AddChar.norm_apply])
  · intro i j t
    have hp : (∏ e ∈ S, edgeFactor f ψ (vertexMap i j t) e) = L t i * R t j := by
      unfold L R
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun e he => edgeFactor_split f ψ i j t e (Finset.mem_erase.mp he).1)
    change (∏ e ∈ S, edgeFactor f ψ (vertexMap i j t) e) *
      characterMatrix f (ψ (edge01 d)) i j = _
    rw [hp]
    ring

/-- On the support of sampling without replacement the diagonal correction is
identically absent. Thus the bound applies to the actual character product. -/
theorem injective_character_product_bound [Nonempty (Fin n)] (hn : 0 < n)
    (hd : d+2 ≤ Fintype.card (Fin n)) (f : Cochain n G)
    (ψ : Edge (d+2) → AddChar G ℂ) (hψ : ψ (edge01 d) ≠ 0) :
    ‖complexMean (FiniteLaw.withoutReplacement (d+2) hd) (fun x =>
      ∏ e : Edge (d+2), ψ e (f (x e.val.1) (x e.val.2)))‖ ≤
      characterNorm f + 2 * (((d+2).choose 2 : ℝ) / n) := by
  rw [← show complexMean (FiniteLaw.withoutReplacement (d+2) hd) (patternTest f ψ) =
      complexMean (FiniteLaw.withoutReplacement (d+2) hd) (fun x =>
        ∏ e : Edge (d+2), ψ e (f (x e.val.1) (x e.val.2))) from ?_]
  · exact edge_product_bound hn hd f ψ hψ
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : Function.Injective x
    · apply congrArg (fun a : ℂ => ((FiniteLaw.withoutReplacement (d+2) hd) x : ℂ) * a)
      have hh : x 0 ≠ x (0 : Fin (d+1)).succ :=
        fun h => Fin.succ_ne_zero _ (hx h).symm
      unfold patternTest
      rw [characterMatrix, if_neg hh]
      exact Finset.prod_erase_mul _ (edgeFactor f ψ x) (Finset.mem_univ (edge01 d))
    · simp [FiniteLaw.withoutReplacement_apply, hx]

end Hypertrees.Manuscript
