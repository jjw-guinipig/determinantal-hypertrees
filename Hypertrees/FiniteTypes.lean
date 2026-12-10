import Hypertrees.EntropyFiniteLaw
import Hypertrees.FiniteHoeffding

/-!
# Exact finite method of types for edge-label block profiles

The event records the actual label counts in each prescribed block of
independent coordinates. Its probability under uniform labels is bounded by
its entropy cost, without an asymptotic theorem or an assumed large-deviation
principle. Empty blocks are permitted and contribute zero cost.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.FiniteTypes

variable {ι B G : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype B] [DecidableEq B] [Fintype G] [DecidableEq G] [Nonempty G]

/-- The number of coordinates in a block, viewed as a real number. -/
def blockSize (b : ι → B) (a : B) : ℝ :=
  ∑ i, if b i = a then 1 else 0

/-- The number of occurrences of one label in one block. -/
def blockCount (b : ι → B) (x : ι → G) (a : B) (g : G) : ℝ :=
  ∑ i, if b i = a ∧ x i = g then 1 else 0

/-- A profile specifies each block's empirical label law. Empty blocks impose
no restriction, since both sides of the count identity are zero. -/
def HasProfile (b : ι → B) (x : ι → G) (μ : B → FiniteLaw G) : Prop :=
  ∀ a g, blockCount b x a g = blockSize b a * μ a g

/-- The entropy cost in unnormalized coordinate-count units. -/
def profileRate (b : ι → B) (μ : B → FiniteLaw G) : ℝ :=
  ∑ a, blockSize b a * (μ a).uniformEntropy

omit [DecidableEq ι] [Fintype B] in
theorem blockSize_nonneg (b : ι → B) (a : B) : 0 ≤ blockSize b a := by
  unfold blockSize
  positivity

omit [DecidableEq ι] [Fintype B] [Fintype G] [Nonempty G] in
theorem blockCount_nonneg (b : ι → B) (x : ι → G) (a : B) (g : G) :
    0 ≤ blockCount b x a g := by
  unfold blockCount
  positivity

omit [DecidableEq ι] [DecidableEq G] in
theorem profileRate_nonneg (b : ι → B) (μ : B → FiniteLaw G) :
    0 ≤ profileRate b μ :=
  Finset.sum_nonneg fun a _ => mul_nonneg (blockSize_nonneg b a)
    (FiniteLaw.uniformEntropy_nonneg (μ a))

omit [DecidableEq ι] [Fintype B] [Nonempty G] in
/-- An observed label has positive mass in its empirical profile. -/
theorem profile_positive_at_sample (b : ι → B) (x : ι → G)
    (μ : B → FiniteLaw G) (hx : HasProfile b x μ) (i : ι) :
    0 < μ (b i) (x i) := by
  have hcount : (1 : ℝ) ≤ blockCount b x (b i) (x i) := by
    have h := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
        show (0 : ℝ) ≤ if b j = b i ∧ x j = x i then 1 else 0 by positivity)
      (Finset.mem_univ i)
    simpa [blockCount] using h
  rw [hx] at hcount
  by_contra hpos
  have hz := le_antisymm (le_of_not_gt hpos) ((μ (b i)).nonneg (x i))
  norm_num [hz] at hcount

omit [DecidableEq ι] [Nonempty G] in
/-- Regrouping a coordinate statistic by its actual block/label counts. -/
theorem sum_eq_counts (b : ι → B) (x : ι → G) (F : B → G → ℝ) :
    (∑ i, F (b i) (x i)) = ∑ a, ∑ g, blockCount b x a g * F a g := by
  have hp (i : ι) : F (b i) (x i) =
      ∑ a, ∑ g, (if b i = a ∧ x i = g then (1 : ℝ) else 0) * F a g := by
    have ha (a : B) :
        (∑ g, (if b i = a ∧ x i = g then (1 : ℝ) else 0) * F a g) =
          if b i = a then F a (x i) else 0 := by
      by_cases h : b i = a
      · simp [h]
      · simp [h]
    simp_rw [ha]
    simp
  calc
    _ = ∑ i, ∑ a, ∑ g,
        (if b i = a ∧ x i = g then (1 : ℝ) else 0) * F a g :=
      Finset.sum_congr rfl (fun i _ => hp i)
    _ = _ := by
      unfold blockCount
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]

omit [DecidableEq ι] [Nonempty G] in
/-- On a profile event, every coordinate sum has the stated empirical average. -/
theorem sum_eq_profile (b : ι → B) (x : ι → G) (μ : B → FiniteLaw G)
    (hx : HasProfile b x μ) (F : B → G → ℝ) :
    (∑ i, F (b i) (x i)) = ∑ a, blockSize b a * (μ a).expect (F a) := by
  calc
    _ = ∑ a, ∑ g, blockCount b x a g * F a g := sum_eq_counts b x F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [FiniteLaw.expect, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [hx a g]
      ring

omit [DecidableEq ι] [Nonempty G] in
/-- The profile's entropy is the observed log likelihood ratio. -/
theorem sum_log_eq_profileRate (b : ι → B) (x : ι → G)
    (μ : B → FiniteLaw G) (hx : HasProfile b x μ) :
    (∑ i, Real.log ((Fintype.card G : ℝ) * μ (b i) (x i))) =
      profileRate b μ := by
  exact sum_eq_profile b x μ hx (fun a g => Real.log ((Fintype.card G : ℝ) * μ a g))

/-- Exact change of measure on a profile event. -/
theorem uniform_mass_eq_exp_mul_product (b : ι → B) (x : ι → G)
    (μ : B → FiniteLaw G) (hx : HasProfile b x μ) :
    (FiniteLaw.uniform : FiniteLaw (ι → G)) x =
      Real.exp (-profileRate b μ) *
        FiniteLaw.independentProduct (fun i => μ (b i)) x := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have he : Real.exp (profileRate b μ) =
      (Fintype.card G : ℝ) ^ Fintype.card ι *
        FiniteLaw.independentProduct (fun i => μ (b i)) x := by
    rw [← sum_log_eq_profileRate b x μ hx, Real.exp_sum]
    simp only [Real.exp_log (mul_pos hq (profile_positive_at_sample b x μ hx _)),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rfl
  have hprod : FiniteLaw.independentProduct (fun i => μ (b i)) x =
      Real.exp (profileRate b μ) / (Fintype.card G : ℝ) ^ Fintype.card ι := by
    apply (eq_div_iff (pow_ne_zero _ hq.ne')).2
    rw [mul_comm]
    exact he.symm
  rw [hprod, ← mul_div_assoc, ← Real.exp_add]
  simp only [neg_add_cancel, Real.exp_zero, one_div, FiniteLaw.uniform,
    Fintype.card_fun, Nat.cast_pow]

/-- The probability of an exact block profile is at most the exponential of
minus its entropy cost, for every finite coordinate set and every partition. -/
theorem prob_profile_le (b : ι → B) (μ : B → FiniteLaw G) :
    (FiniteLaw.uniform : FiniteLaw (ι → G)).prob (fun x => HasProfile b x μ) ≤
      Real.exp (-profileRate b μ) := by
  have he : (FiniteLaw.uniform : FiniteLaw (ι → G)).prob (fun x => HasProfile b x μ) =
      Real.exp (-profileRate b μ) *
        (FiniteLaw.independentProduct (fun i => μ (b i))).prob (fun x => HasProfile b x μ) := by
    simp only [FiniteLaw.prob, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : HasProfile b x μ
    · simp only [hx, ite_true]
      exact uniform_mass_eq_exp_mul_product b x μ hx
    · simp only [hx, ite_false, mul_zero]
  rw [he]
  calc
    _ ≤ Real.exp (-profileRate b μ) * 1 :=
      mul_le_mul_of_nonneg_left
        (FiniteLaw.prob_le_one _ _) (Real.exp_pos _).le
    _ = _ := mul_one _

omit [DecidableEq ι] [Fintype B] [Nonempty G] in
/-- Counts within a block sum to its size. -/
theorem sum_blockCount (b : ι → B) (x : ι → G) (a : B) :
    (∑ g, blockCount b x a g) = blockSize b a := by
  unfold blockCount blockSize
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : b i = a
  · simp [hi]
  · simp [hi]

omit [DecidableEq ι] [Fintype B] [Fintype G] [Nonempty G] in
theorem blockCount_le_size (b : ι → B) (x : ι → G) (a : B) (g : G) :
    blockCount b x a g ≤ blockSize b a := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hb : b i = a <;> by_cases hx : x i = g <;> simp [hb, hx]

/-- The actual empirical profile, with the uniform law assigned to empty blocks. -/
def blockProfile (b : ι → B) (x : ι → G) (a : B) : FiniteLaw G :=
  if h : 0 < blockSize b a then
    { mass g := blockCount b x a g / blockSize b a
      nonneg g := div_nonneg (blockCount_nonneg b x a g) h.le
      total := by
        rw [← Finset.sum_div, sum_blockCount, div_self h.ne'] }
  else FiniteLaw.uniform

omit [DecidableEq ι] [Fintype B] in
/-- The canonical empirical profile satisfies every count identity. -/
theorem has_blockProfile (b : ι → B) (x : ι → G) :
    HasProfile b x (blockProfile b x) := by
  intro a g
  unfold blockProfile
  split_ifs with h
  · change blockCount b x a g = blockSize b a * (blockCount b x a g / blockSize b a)
    field_simp
  · have hz : blockSize b a = 0 :=
      le_antisymm (le_of_not_gt h) (blockSize_nonneg b a)
    have hc : blockCount b x a g = 0 := le_antisymm
      ((blockCount_le_size b x a g).trans_eq hz) (blockCount_nonneg b x a g)
    simp [hz, hc]

/-- A finite code for all block counts. -/
def countCode (b : ι → B) (x : ι → G) : B × G → Fin (Fintype.card ι + 1) :=
  fun ag => ⟨(Finset.univ.filter (fun i => b i = ag.1 ∧ x i = ag.2)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)⟩

omit [DecidableEq ι] [Fintype B] [Fintype G] [Nonempty G] in
theorem blockCount_eq_countCode (b : ι → B) (x : ι → G) (a : B) (g : G) :
    blockCount b x a g = ((countCode b x (a, g)).val : ℝ) := by
  simp [blockCount, countCode]

omit [DecidableEq ι] [Fintype B] in
/-- Equal count codes determine equal empirical profiles, including empty blocks. -/
theorem blockProfile_eq_of_countCode_eq (b : ι → B) {x y : ι → G}
    (h : countCode b x = countCode b y) : blockProfile b x = blockProfile b y := by
  funext a
  apply FiniteLaw.ext
  intro g
  have hc : blockCount b x a g = blockCount b y a g := by
    rw [blockCount_eq_countCode, blockCount_eq_countCode, h]
  simp only [blockProfile]
  split_ifs <;> simp only [hc]

/-- The finite set of profiles actually realized by label assignments. -/
def profiles (b : ι → B) : Finset (B → FiniteLaw G) :=
  Finset.univ.image (blockProfile b)

/-- An actual assignment determines a member of the attainable profile set. -/
def profileIndex (b : ι → B) (x : ι → G) : profiles (G := G) b :=
  ⟨blockProfile b x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩

/-- There are at most polynomially many types for a fixed number of blocks. -/
theorem card_profiles_le (b : ι → B) :
    (profiles (G := G) b).card ≤ (Fintype.card ι + 1) ^ (Fintype.card B * Fintype.card G) := by
  have hex (μ : profiles (G := G) b) : ∃ x : ι → G, blockProfile b x = μ.val := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp μ.property
    exact ⟨x, hx⟩
  let rep (μ : profiles (G := G) b) : ι → G := Classical.choose (hex μ)
  have hrep (μ : profiles (G := G) b) : blockProfile b (rep μ) = μ.val := Classical.choose_spec (hex μ)
  have hinj : Function.Injective (fun μ : profiles (G := G) b => countCode b (rep μ)) := by
    intro μ ν h
    apply Subtype.ext
    rw [← hrep μ, ← hrep ν]
    exact blockProfile_eq_of_countCode_eq b h
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_prod] using hcard

/-- The law of the actual block profile under independent uniform labels. -/
def profileLaw (b : ι → B) : FiniteLaw (profiles (G := G) b) :=
  FiniteLaw.map (profileIndex b) FiniteLaw.uniform

/-- Each attainable profile obeys its exact entropy bound. -/
theorem profileLaw_le (b : ι → B) (μ : profiles (G := G) b) :
    profileLaw (G := G) b μ ≤ Real.exp (-profileRate b μ.val) := by
  change (FiniteLaw.map (profileIndex b) FiniteLaw.uniform) μ ≤ _
  rw [FiniteLaw.map_apply]
  change (FiniteLaw.uniform : FiniteLaw (ι → G)).prob
    (fun x => profileIndex b x = μ) ≤ _
  apply le_trans _ (prob_profile_le b μ.val)
  apply FiniteLaw.prob_mono
  intro x hx
  have hp : blockProfile b x = μ.val := congrArg Subtype.val hx
  rw [← hp]
  exact has_blockProfile b x

/-- The method-of-types exponential moment. The right-hand side is polynomial
in the number of labels when the number of blocks and the label group are fixed. -/
theorem expect_exp_profileRate_le (b : ι → B) :
    (FiniteLaw.uniform : FiniteLaw (ι → G)).expect
      (fun x => Real.exp (profileRate b (blockProfile b x))) ≤
        (Fintype.card ι + 1 : ℝ) ^ (Fintype.card B * Fintype.card G) := by
  have he : (profileLaw (G := G) b).expect (fun μ => Real.exp (profileRate b μ.val)) =
      (FiniteLaw.uniform : FiniteLaw (ι → G)).expect
        (fun x => Real.exp (profileRate b (blockProfile b x))) :=
    FiniteLaw.expect_map FiniteLaw.uniform (profileIndex b) _
  rw [← he]
  calc
    _ ≤ ∑ _μ : profiles (G := G) b, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro μ _
      calc
        _ ≤ Real.exp (-profileRate b μ.val) * Real.exp (profileRate b μ.val) :=
          mul_le_mul_of_nonneg_right (profileLaw_le b μ) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ _ := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr (card_profiles_le b)

/-- Independent bijections of the label alphabets preserve the type bound.
This permits orienting every edge from its earlier vertex block to its later one. -/
theorem expect_exp_reoriented_profileRate_le (b : ι → B) (e : ι → G ≃ G) :
    (FiniteLaw.uniform : FiniteLaw (ι → G)).expect
      (fun x => Real.exp (profileRate b (blockProfile b (fun i => e i (x i))))) ≤
        (Fintype.card ι + 1 : ℝ) ^ (Fintype.card B * Fintype.card G) := by
  let E : (ι → G) ≃ (ι → G) := Equiv.piCongrRight e
  let F : (ι → G) → ℝ := fun x => Real.exp (profileRate b (blockProfile b x))
  have he : (FiniteLaw.uniform : FiniteLaw (ι → G)).expect (fun x => F (E x)) =
      (FiniteLaw.uniform : FiniteLaw (ι → G)).expect F := by
    rw [← FiniteLaw.expect_map, FiniteLaw.map_uniform_equiv]
  change (FiniteLaw.uniform : FiniteLaw (ι → G)).expect (fun x => F (E x)) ≤ _
  rw [he]
  exact expect_exp_profileRate_le b

end Hypertrees.FiniteTypes
