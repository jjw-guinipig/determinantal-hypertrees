import Hypertrees.SupportSplitCounting
import Mathlib.Logic.Equiv.Prod

/-! A full allowed triangle forces an extra split at each of its three
vertices. Isolated vertices are excluded from both counts. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.SupportSplit

open SupportGram SupportGramComparison

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def active (f : Cochain n G) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j, f i j ≠ 0

def labels (f : Cochain n G) (i : Fin n) : Finset G :=
  Finset.univ.filter fun g => g ≠ 0 ∧ ∃ j, f i j=g

theorem mem_active (f : Cochain n G) (i : Fin n) :
    i ∈ active f ↔ ∃ j, f i j ≠ 0 := by simp [active]

theorem mem_labels (f : Cochain n G) (i : Fin n) (g : G) :
    g ∈ labels f i ↔ g ≠ 0 ∧ ∃ j, f i j=g := by simp [labels]

theorem card_vertices_eq_sum_labels (f : Cochain n G) :
    Fintype.card (Vertex f)=∑ i : Fin n, (labels f i).card := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun i g => g ≠ 0 ∧ ∃ j, f i j=g)),Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Fintype.card_subtype _

theorem label_card_pos_of_active (f : Cochain n G) {i : Fin n}
    (hi : i ∈ active f) : 1 ≤ (labels f i).card := by
  obtain ⟨j,hj⟩ := (mem_active f i).mp hi
  apply Finset.one_le_card.mpr
  exact ⟨f i j,(mem_labels f i _).mpr ⟨hj,⟨j,rfl⟩⟩⟩

theorem label_card_ge_two (f : Cochain n G) {i j k : Fin n}
    (hij : f i j ≠ 0) (hik : f i k ≠ 0) (hne : f i j ≠ f i k) :
    2 ≤ (labels f i).card := by
  have hsub : {f i j,f i k} ⊆ labels f i := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact (mem_labels f i _).mpr ⟨hij,⟨j,rfl⟩⟩
    · exact (mem_labels f i _).mpr ⟨hik,⟨k,rfl⟩⟩
  simpa [hne] using Finset.card_le_card hsub

theorem active_card_le_vertices (f : Cochain n G) :
    (active f).card ≤ Fintype.card (Vertex f) := by
  rw [card_vertices_eq_sum_labels,active,Finset.card_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · exact label_card_pos_of_active f ((mem_active f i).mpr hi)
  · exact Nat.zero_le _

theorem triangle_splits (f : Cochain n G) (t : FullTriangle f) :
    2 ≤ (labels f t.val.val.val.1).card ∧
    2 ≤ (labels f t.val.val.val.2.1).card ∧
    2 ≤ (labels f t.val.val.val.2.2).card := by
  let i := t.val.val.val.1
  let j := t.val.val.val.2.1
  let k := t.val.val.val.2.2
  have hab : f i j ≠ 0 := fun h => t.property (Or.inl h)
  have hbc : f j k ≠ 0 := fun h => t.property (Or.inr (Or.inl h))
  have hac : f i k ≠ 0 := fun h => t.property (Or.inr (Or.inr h))
  have heq : f i j+f j k=f i k := by
    exact sub_eq_zero.mp t.val.property
  have hba : f j i ≠ 0 := by simpa [Cochain.apply_reverse f i j] using hab
  have hca : f k i ≠ 0 := by simpa [Cochain.apply_reverse f i k] using hac
  have hcb : f k j ≠ 0 := by simpa [Cochain.apply_reverse f j k] using hbc
  refine ⟨label_card_ge_two f hab hac ?_,label_card_ge_two f hba hbc ?_,
    label_card_ge_two f hca hcb ?_⟩
  · intro h
    apply hbc
    exact add_left_cancel (heq.trans (by rw [h,add_zero]))
  · intro h
    apply hac
    rw [← heq,← h,Cochain.apply_reverse f i j,add_neg_cancel]
  · intro h
    apply hab
    change f k i=f k j at h
    rw [Cochain.apply_reverse f i k,Cochain.apply_reverse f j k] at h
    have h' : f i k=f j k := neg_injective h
    exact add_right_cancel (heq.trans (by rw [h',zero_add]))

theorem full_triangle_add_three_le_vertices (f : Cochain n G) (t : FullTriangle f) :
    (active f).card+3 ≤ Fintype.card (Vertex f) := by
  let S : Finset (Fin n) := {t.val.val.val.1,t.val.val.val.2.1,t.val.val.val.2.2}
  have hlt := t.val.val.property
  have hcard : S.card=3 := by
    simp [S,ne_of_lt hlt.1,ne_of_lt hlt.2,ne_of_lt (hlt.1.trans hlt.2)]
  have hsplit := triangle_splits f t
  have hsum : (∑ i : Fin n, if i ∈ active f then 1 else 0)+
      (∑ i : Fin n, if i ∈ S then 1 else 0) ≤
      ∑ i : Fin n, (labels f i).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · have hc : 2 ≤ (labels f i).card := by
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact hsplit.1
        · exact hsplit.2.1
        · exact hsplit.2.2
      split_ifs <;> omega
    · by_cases ha : i ∈ active f
      · simpa [hi,ha] using label_card_pos_of_active f ha
      · simp [hi,ha]
  have hfilter (A : Finset (Fin n)) : Finset.univ.filter (fun i => i ∈ A)=A := by
    ext i
    simp
  simpa only [Finset.sum_boole,hfilter,hcard,Nat.cast_id,
    ← card_vertices_eq_sum_labels] using hsum

end Hypertrees.SupportSplit
