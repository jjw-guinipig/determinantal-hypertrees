module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ext

public section

/-!
# Cochains on a complete graph

The coefficients form an arbitrary additive commutative group.  An edge is
counted once, by its representative `(i,j)` with `i < j`.  The minimum support
is the actual minimum over all coboundary translates, not an assumed bound.
-/

namespace Hypertrees

structure Cochain (n : ℕ) (G : Type*) [AddCommGroup G] where
  val : Fin n → Fin n → G
  diagonal : ∀ i, val i i = 0
  skew : ∀ i j, val j i = -val i j

namespace Cochain

variable {n : ℕ} {G H K : Type*}
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

instance : CoeFun (Cochain n G) (fun _ => Fin n → Fin n → G) := ⟨Cochain.val⟩

@[ext] theorem ext {f g : Cochain n G} (h : ∀ i j, f i j = g i j) : f = g := by
  cases f
  cases g
  congr
  funext i j
  exact h i j

@[simp] theorem apply_self (f : Cochain n G) (i : Fin n) : f i i = 0 :=
  f.diagonal i

theorem apply_reverse (f : Cochain n G) (i j : Fin n) : f j i = -f i j :=
  f.skew i j

instance : Zero (Cochain n G) where
  zero := ⟨fun _ _ => 0, by simp, by simp⟩

@[simp] theorem zero_apply (i j : Fin n) : (0 : Cochain n G) i j = 0 := rfl

/-- Add the coboundary of a vertex potential. -/
@[expose] def gauge (f : Cochain n G) (b : Fin n → G) : Cochain n G where
  val i j := f i j + b j - b i
  diagonal i := by simp
  skew i j := by rw [apply_reverse]; abel

@[simp] theorem gauge_apply (f : Cochain n G) (b : Fin n → G) (i j : Fin n) :
    gauge f b i j = f i j + b j - b i := rfl

@[simp] theorem gauge_zero (f : Cochain n G) : gauge f (fun _ => 0) = f := by
  ext i j
  simp

theorem gauge_gauge (f : Cochain n G) (b c : Fin n → G) :
    gauge (gauge f b) c = gauge f (fun i => b i + c i) := by
  ext i j
  simp only [gauge_apply]
  abel

@[simp] theorem gauge_neg (f : Cochain n G) (b : Fin n → G) :
    gauge (gauge f b) (fun i => -b i) = f := by
  ext i j
  simp only [gauge_apply]
  abel

/-- Postcompose all edge labels with an additive homomorphism. -/
@[expose] def map (φ : G →+ H) (f : Cochain n G) : Cochain n H where
  val i j := φ (f i j)
  diagonal i := by simp
  skew i j := by rw [apply_reverse, map_neg]

@[simp] theorem map_apply (φ : G →+ H) (f : Cochain n G) (i j : Fin n) :
    map φ f i j = φ (f i j) := rfl

@[simp] theorem map_zero (φ : G →+ H) : map φ (0 : Cochain n G) = 0 := by
  ext i j
  simp

@[simp] theorem map_id (f : Cochain n G) : map (AddMonoidHom.id G) f = f := by
  ext i j
  rfl

theorem map_comp (φ : G →+ H) (ψ : H →+ K) (f : Cochain n G) :
    map ψ (map φ f) = map (ψ.comp φ) f := by
  ext i j
  rfl

theorem map_gauge (φ : G →+ H) (f : Cochain n G) (b : Fin n → G) :
    map φ (gauge f b) = gauge (map φ f) (fun i => φ (b i)) := by
  ext i j
  simp

noncomputable section

/-- The unoriented support, represented by increasing pairs. -/
@[expose] def support (f : Cochain n G) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun e => e.1 < e.2 ∧ f e.1 e.2 ≠ 0)

@[simp] theorem mem_support (f : Cochain n G) (i j : Fin n) :
    (i,j) ∈ support f ↔ i < j ∧ f i j ≠ 0 := by
  classical
  simp [support]

@[expose] def supportCard (f : Cochain n G) : ℕ := (support f).card

@[simp] theorem support_zero : support (0 : Cochain n G) = ∅ := by
  classical
  ext e
  simp [support]

@[simp] theorem supportCard_zero : supportCard (0 : Cochain n G) = 0 := by
  simp [supportCard]

theorem supportCard_eq_zero_iff (f : Cochain n G) : supportCard f = 0 ↔ f = 0 := by
  classical
  constructor
  · intro h
    have hempty : support f = ∅ := Finset.card_eq_zero.mp h
    have hlt : ∀ i j, i < j → f i j = 0 := by
      intro i j hij
      by_contra hne
      have hmem : (i,j) ∈ support f := (mem_support f i j).2 ⟨hij, hne⟩
      simp [hempty] at hmem
    ext i j
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hlt i j hij
    · subst j
      simp
    · rw [apply_reverse f j i, hlt j i hij, neg_zero]
      rfl
  · rintro rfl
    exact supportCard_zero

theorem supportCard_le_square (f : Cochain n G) : supportCard f ≤ n * n := by
  classical
  calc
    supportCard f ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = n * n := by simp

theorem support_map_subset (φ : G →+ H) (f : Cochain n G) :
    support (map φ f) ⊆ support f := by
  intro e he
  rcases e with ⟨i,j⟩
  rcases (mem_support _ i j).1 he with ⟨hij, hne⟩
  apply (mem_support f i j).2
  refine ⟨hij, ?_⟩
  intro hz
  apply hne
  simp [hz]

theorem supportCard_map_le (φ : G →+ H) (f : Cochain n G) :
    supportCard (map φ f) ≤ supportCard f :=
  Finset.card_le_card (support_map_subset φ f)

theorem possibleWeight (f : Cochain n G) :
    ∃ k : ℕ, ∃ b : Fin n → G, supportCard (gauge f b) = k :=
  ⟨supportCard f, (fun _ => 0), by simp⟩

/-- The minimum support size in the cochain class of `f`. -/
@[expose] def minSupport (f : Cochain n G) : ℕ := by
  classical
  exact Nat.find (possibleWeight f)

theorem exists_gauge_minSupport (f : Cochain n G) :
    ∃ b : Fin n → G, supportCard (gauge f b) = minSupport f := by
  classical
  exact Nat.find_spec (possibleWeight f)

theorem minSupport_le_supportCard_gauge (f : Cochain n G) (b : Fin n → G) :
    minSupport f ≤ supportCard (gauge f b) := by
  classical
  exact Nat.find_min' (possibleWeight f) ⟨b, rfl⟩

theorem minSupport_le_supportCard (f : Cochain n G) : minSupport f ≤ supportCard f := by
  simpa using minSupport_le_supportCard_gauge f (fun _ => 0)

@[simp] theorem minSupport_zero : minSupport (0 : Cochain n G) = 0 := by
  have h := minSupport_le_supportCard (0 : Cochain n G)
  simpa using h

private theorem minSupport_gauge_le (f : Cochain n G) (b : Fin n → G) :
    minSupport (gauge f b) ≤ minSupport f := by
  obtain ⟨c, hc⟩ := exists_gauge_minSupport f
  have hcancel : gauge (gauge f b) (fun i => c i - b i) = gauge f c := by
    ext i j
    simp only [gauge_apply]
    abel
  calc
    minSupport (gauge f b) ≤ supportCard (gauge (gauge f b) (fun i => c i - b i)) :=
      minSupport_le_supportCard_gauge _ _
    _ = minSupport f := by rw [hcancel, hc]

@[simp] theorem minSupport_gauge (f : Cochain n G) (b : Fin n → G) :
    minSupport (gauge f b) = minSupport f := by
  apply le_antisymm (minSupport_gauge_le f b)
  have h := minSupport_gauge_le (gauge f b) (fun i => -b i)
  simpa using h

theorem minSupport_map_le (φ : G →+ H) (f : Cochain n G) :
    minSupport (map φ f) ≤ minSupport f := by
  obtain ⟨b, hb⟩ := exists_gauge_minSupport f
  calc
    minSupport (map φ f) ≤ supportCard (gauge (map φ f) (fun i => φ (b i))) :=
      minSupport_le_supportCard_gauge _ _
    _ = supportCard (map φ (gauge f b)) := by rw [map_gauge]
    _ ≤ supportCard (gauge f b) := supportCard_map_le _ _
    _ = minSupport f := hb

/-- Assemble cochains as the coordinates of a product-valued cochain. -/
@[expose] def tuple {ι : Type*} (f : ι → Cochain n G) : Cochain n (ι → G) where
  val i j a := f a i j
  diagonal i := by funext a; exact apply_self (f a) i
  skew i j := by funext a; exact apply_reverse (f a) i j

@[simp] theorem tuple_apply {ι : Type*} (f : ι → Cochain n G)
    (i j : Fin n) (a : ι) : tuple f i j a = f a i j := rfl

theorem gauge_tuple {ι : Type*} (f : ι → Cochain n G) (b : Fin n → ι → G) :
    gauge (tuple f) b = tuple (fun a => gauge (f a) (fun i => b i a)) := by
  ext i j a
  rfl

theorem support_tuple {ι : Type*} [Fintype ι] (f : ι → Cochain n G) :
    support (tuple f) = Finset.univ.biUnion (fun a => support (f a)) := by
  classical
  ext e
  rcases e with ⟨i,j⟩
  simp only [mem_support, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hij, hne⟩
    have hsome : ∃ a, f a i j ≠ 0 := by
      by_contra h
      apply hne
      funext a
      exact not_not.mp (fun ha => h ⟨a, ha⟩)
    obtain ⟨a, ha⟩ := hsome
    exact ⟨a, hij, ha⟩
  · rintro ⟨a, hij, ha⟩
    exact ⟨hij, fun h => ha (congrFun h a)⟩

theorem supportCard_tuple_le {ι : Type*} [Fintype ι] (f : ι → Cochain n G) :
    supportCard (tuple f) ≤ ∑ a, supportCard (f a) := by
  classical
  unfold supportCard
  rw [support_tuple]
  exact Finset.card_biUnion_le

/-- The minimum support of a tuple is at most the sum of its coordinate minima. -/
theorem minSupport_tuple_le {ι : Type*} [Fintype ι] (f : ι → Cochain n G) :
    minSupport (tuple f) ≤ ∑ a, minSupport (f a) := by
  classical
  let b : ι → Fin n → G := fun a => Classical.choose (exists_gauge_minSupport (f a))
  have hb (a : ι) : supportCard (gauge (f a) (b a)) = minSupport (f a) :=
    Classical.choose_spec (exists_gauge_minSupport (f a))
  calc
    minSupport (tuple f) ≤ supportCard (gauge (tuple f) (fun i a => b a i)) :=
      minSupport_le_supportCard_gauge _ _
    _ = supportCard (tuple (fun a => gauge (f a) (b a))) := by rw [gauge_tuple]
    _ ≤ ∑ a, supportCard (gauge (f a) (b a)) := supportCard_tuple_le _
    _ = ∑ a, minSupport (f a) := Finset.sum_congr rfl (fun a _ => hb a)

theorem minSupport_eq_zero_iff_gauge (f : Cochain n G) :
    minSupport f = 0 ↔ ∃ b : Fin n → G, gauge f b = 0 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_gauge_minSupport f
    refine ⟨b, (supportCard_eq_zero_iff _).1 ?_⟩
    exact hb.trans h
  · rintro ⟨b, hb⟩
    have h := minSupport_le_supportCard_gauge f b
    simpa [hb] using h

/-- A coboundary is the edge difference of a vertex potential. -/
@[expose] def coboundary (b : Fin n → G) : Cochain n G := gauge 0 b

@[simp] theorem coboundary_apply (b : Fin n → G) (i j : Fin n) :
    coboundary b i j = b j - b i := by simp [coboundary]

@[expose] def IsCoboundary (f : Cochain n G) : Prop := ∃ b : Fin n → G, f = coboundary b

theorem minSupport_eq_zero_iff (f : Cochain n G) :
    minSupport f = 0 ↔ IsCoboundary f := by
  rw [minSupport_eq_zero_iff_gauge]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(fun i => -b i), ?_⟩
    have h := congrArg (fun g => gauge g (fun i => -b i)) hb
    simpa [coboundary] using h
  · rintro ⟨b, rfl⟩
    exact ⟨(fun i => -b i), by simp [coboundary]⟩

/-- The value on the oriented boundary of a triangle. -/
@[expose] def curl (f : Cochain n G) (i j k : Fin n) : G := f i j + f j k - f i k

@[simp] theorem curl_zero (i j k : Fin n) : curl (0 : Cochain n G) i j k = 0 := by
  simp [curl]

@[simp] theorem curl_gauge (f : Cochain n G) (b : Fin n → G) (i j k : Fin n) :
    curl (gauge f b) i j k = curl f i j k := by
  simp only [curl, gauge_apply]
  abel

theorem curl_map (φ : G →+ H) (f : Cochain n G) (i j k : Fin n) :
    curl (map φ f) i j k = φ (curl f i j k) := by
  simp [curl]

/-- The gauge which kills every edge incident to the anchor vertex. -/
@[expose] def starGauge (f : Cochain n G) (v : Fin n) : Cochain n G :=
  gauge f (fun i => f i v)

theorem starGauge_apply (f : Cochain n G) (v i j : Fin n) :
    starGauge f v i j = curl f i j v := rfl

@[simp] theorem starGauge_at_anchor (f : Cochain n G) (v i : Fin n) :
    starGauge f v i v = 0 := by simp [starGauge]

@[simp] theorem minSupport_starGauge (f : Cochain n G) (v : Fin n) :
    minSupport (starGauge f v) = minSupport f := minSupport_gauge _ _

theorem isCoboundary_iff_curl_eq_zero (f : Cochain n G) (v : Fin n) :
    IsCoboundary f ↔ ∀ i j k, curl f i j k = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ i j k
    simp [coboundary]
  · intro h
    apply (minSupport_eq_zero_iff f).1
    apply (minSupport_eq_zero_iff_gauge f).2
    refine ⟨(fun i => f i v), ?_⟩
    ext i j
    exact h i j v

/-- Equality of cochain classes modulo vertex coboundaries. -/
@[expose] def GaugeEquivalent (f g : Cochain n G) : Prop := ∃ b : Fin n → G, g = gauge f b

theorem gaugeEquivalent_refl (f : Cochain n G) : GaugeEquivalent f f :=
  ⟨(fun _ => 0), by simp⟩

theorem gaugeEquivalent_symm {f g : Cochain n G} (h : GaugeEquivalent f g) :
    GaugeEquivalent g f := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨(fun i => -b i), by simp⟩

theorem gaugeEquivalent_trans {f g h : Cochain n G}
    (hfg : GaugeEquivalent f g) (hgh : GaugeEquivalent g h) : GaugeEquivalent f h := by
  obtain ⟨b, rfl⟩ := hfg
  obtain ⟨c, rfl⟩ := hgh
  exact ⟨(fun i => b i + c i), gauge_gauge _ _ _⟩

theorem minSupport_eq_of_gaugeEquivalent {f g : Cochain n G}
    (h : GaugeEquivalent f g) : minSupport f = minSupport g := by
  obtain ⟨b, rfl⟩ := h
  exact (minSupport_gauge _ _).symm

@[expose] def gaugeSetoid (n : ℕ) (G : Type*) [AddCommGroup G] : Setoid (Cochain n G) where
  r := GaugeEquivalent
  iseqv := ⟨gaugeEquivalent_refl, gaugeEquivalent_symm, gaugeEquivalent_trans⟩

end
end Cochain

/-- `H¹(K_n; G)`, implemented as edge labels modulo vertex coboundaries. -/
@[expose] def CochainClass (n : ℕ) (G : Type*) [AddCommGroup G] :=
  Quotient (Cochain.gaugeSetoid n G)

namespace CochainClass

variable {n : ℕ} {G : Type*} [AddCommGroup G]

@[expose] def mk (f : Cochain n G) : CochainClass n G := Quotient.mk _ f

@[expose] noncomputable def minSupport : CochainClass n G → ℕ :=
  Quotient.lift Cochain.minSupport (fun _ _ h => Cochain.minSupport_eq_of_gaugeEquivalent h)

@[simp] theorem minSupport_mk (f : Cochain n G) :
    minSupport (mk f) = Cochain.minSupport f := rfl

end CochainClass
end Hypertrees
