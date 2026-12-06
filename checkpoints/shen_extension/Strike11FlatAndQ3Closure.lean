import checkpoints.shen_extension.FlatLawAndQ3ClosureExtension
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Strike 11 Universal Closure Pack (`Strike11FlatAndQ3Closure.lean`)

Zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
formalization of Strike 11's universal catalog-ready theorems:

## Headline Results
1. **Unconditional One-Sided Out/In-Neighborhood Antichain (`no_inN_subset`, `no_outN_subset`):**
   Under `SmallerSmallRow q V.card` and `¬WeightedSD.SmallRow q E V`, NO distinct pair `u ≠ v ∈ V`
   can satisfy `inN E V u ⊆ inN E V v` or `outN E V u ⊆ outN E V v`! Strengthens
   `no_W_dominated_pair` from two-sided to **one-sided** across ALL 16 Capstone leaves!
2. **Universal `SmallRow` Quotient Substitution Lemma (`smallRow_of_quotient_substitution`):**
   Any blowup `V = K.biUnion R` over a loopless `SmallRow q` quotient `(K, Q)` whose nonempty
   pairwise-disjoint classes satisfy `SmallRow q E (R k)` satisfies `SmallRow q E V`!
3. **3-Line Complete Kill of `FlatLaw` / `exact_parent` at `q = 2` FOR ALL `n` (`q2_flat_unit_is_tournament`,
   `exact_parent_q2_false`):**
   Every `QFree 2` digraph carrying a positive flat unit row law has **ZERO non-adjacent pairs**
   (`BRsub.Sat 2 E V`), killing `SharedArcPacketReturns.exact_parent` at `q = 2` to `False` for ALL `n`!
   Companion `q = 3` flat quadratic edge-density law `q3_flat_quadratic_identity`.
4. **All-`q` Core `QFree q + diam ≤ q + ¬Sat q` + Complete `q = 3` (`8 ≤ |V|`) & `q = 4` (`10 ≤ |V|`)
   Pure Graph-Theoretic Floors → Jumps `exact_parent` to `10 ≤ |X.V|` (`q = 3`) & `13 ≤ |X.V|` (`q = 4`)!**
5. **`M_inf` Asymptotic `SmallRow` Reductions (`smallRow_of_petal_minf_cert`, `smallRow_of_offset_minf_cert`):**
   Single `P`-free / `d`-free integer certificate proves `SmallRow 3 E V` simultaneously for ALL `P ≥ 3`
   (resp. ALL `d ≥ 3`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.Strike11FlatAndQ3Closure

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open ShortestCycleWeights SharedArcPacketReturns FlatLawAndQ3ClosureExtension
open AllOddQPetalAndOffsetOrbitClosure

private theorem eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

private theorem bool_ite_t {α : Type*} {inst : Decidable ((true : Bool) = true)} (x y : α) :
    @ite α ((true : Bool) = true) inst x y = x := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim

private theorem bool_ite_f {α : Type*} {inst : Decidable ((false : Bool) = true)} (x y : α) :
    @ite α ((false : Bool) = true) inst x y = y := by
  cases inst with
  | isTrue h => exact Bool.noConfusion h
  | isFalse _ => rfl

private theorem walk_end_mem {E : CH.Digraph} {V : Finset ℕ} {a b k : ℕ}
    (hk : 1 ≤ k) (w : Walk E V a b k) : b ∈ V := by
  induction w with
  | refl => omega
  | @step _ y _ m hyV _ rest ih =>
    cases m with
    | zero => cases rest; exact hyV
    | succ m' => exact ih (by omega)

private theorem walk_reverse_local {E : CH.Digraph} {V : Finset ℕ} {a b k : ℕ}
    (ha : a ∈ V) (w : Walk E V a b k) : Walk (fun x y => E y x) V b a k := by
  induction w with
  | refl => exact .refl _
  | @step _ y _ _ hyV hxy _ ih => exact (ih hyV).snoc ha hxy

private theorem walk_sub_local {E : CH.Digraph} {V : Finset ℕ} {f : ℕ → ℕ} {L : ℕ}
    (hfV : ∀ i ≤ L, f i ∈ V) (hfe : ∀ i < L, E (f i) (f (i + 1)) = true)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
    Walk E V (f a) (f b) (b - a) := by
  suffices h : ∀ d, ∀ a, a + d ≤ L → Walk E V (f a) (f (a + d)) d by
    simpa only [Nat.add_sub_cancel' hab] using h (b - a) a (by omega)
  intro d
  induction d with
  | zero => intro a _; simpa only [Nat.add_zero] using Walk.refl (f a)
  | succ d ih =>
    intro a had
    have h1 := Walk.step (hfV (a + 1) (by omega)) (hfe a (by omega)) (ih (a + 1) (by omega))
    simpa only [show a + 1 + d = a + (d + 1) by omega] using h1

private theorem walk_take {E : CH.Digraph} {V : Finset ℕ} {a L : ℕ}
    {f : ℕ → ℕ} (hf0 : f 0 = a)
    (hfV : ∀ i, 1 ≤ i → i ≤ L → f i ∈ V) (hfe : ∀ i < L, E (f i) (f (i + 1)) = true)
    {k : ℕ} (hk : k ≤ L) : Walk E V a (f k) k := by
  induction k with
  | zero => rw [hf0]; exact Walk.refl a
  | succ k ih =>
    exact (ih (by omega)).snoc (hfV (k + 1) (by omega) hk) (hfe k (by omega))

private theorem walk_drop {E : CH.Digraph} {V : Finset ℕ} {b L : ℕ}
    {f : ℕ → ℕ} (hfL : f L = b)
    (hfV : ∀ i, 1 ≤ i → i ≤ L → f i ∈ V) (hfe : ∀ i < L, E (f i) (f (i + 1)) = true)
    {k : ℕ} (hk : k ≤ L) : Walk E V (f k) b (L - k) := by
  suffices h : ∀ d, ∀ i, i + d = L → Walk E V (f i) b d by
    exact h (L - k) k (by omega)
  intro d
  induction d with
  | zero => intro i hi; rw [show i = L by omega, hfL]; exact Walk.refl b
  | succ d ih =>
    intro i hi
    exact Walk.step (hfV (i + 1) (by omega) (by omega)) (hfe i (by omega)) (ih (i + 1) (by omega))

/-! ### 1. Universal One-Sided Out/In-Neighborhood Antichain (`no_inN_subset`, `no_outN_subset`) -/

section NeighborhoodAntichain

/-- **6-Line Universal One-Sided In-Neighborhood Antichain (`ALL q`):**
under `SmallerSmallRow q V.card` and `¬WeightedSD.SmallRow q E V`, NO distinct `u ≠ v ∈ V` can
satisfy `inN E V u ⊆ inN E V v`! -/
theorem no_inN_subset {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (bad : ¬WeightedSD.SmallRow q E V) {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    ¬(inN E V u ⊆ inN E V v) := by
  classical
  intro hsub
  have hv_er : v ∈ V.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
  have hSmall : SmallRow q E (V.erase u) :=
    small E (V.erase u) (card_erase_lt_of_mem hu) (free.mono_set (erase_subset u V))
  obtain ⟨p, hp⟩ := realDual_of_smallRow hSmall ⟨v, hv_er⟩
  let p' : ℕ → ℝ := fun x => if x = u then 0 else p x
  have hp'_nn : ∀ x ∈ V, 0 ≤ p' x := by
    intro x hx
    dsimp only [p']
    split_ifs with h
    · exact le_rfl
    · exact hp.nonneg x (mem_erase.mpr ⟨h, hx⟩)
  have hp'_mass : realMass V p' = 1 := by
    unfold realMass
    rw [← add_sum_erase V p' hu]
    have h0 : p' u = 0 := by simp [p']
    have hrest : ∑ x ∈ V.erase u, p' x = realMass (V.erase u) p :=
      sum_congr rfl fun x hx => by simp [p', (mem_erase.mp hx).1]
    rw [h0, zero_add, hrest, hp.normalized]
  have hp'_cols : ∀ y ∈ V, realCol q E V p' y ≤ 1 := by
    intro y hy
    unfold realCol realInW
    rw [← add_sum_erase V _ hu]
    have h0 : (if E u y = true then p' u else 0) = 0 := by simp [p']
    have hrest : ∑ x ∈ V.erase u, (if E x y = true then p' x else 0) = realInW E (V.erase u) p y :=
      sum_congr rfl fun x hx => by simp [p', (mem_erase.mp hx).1]
    rw [h0, zero_add, hrest]
    by_cases hyu : y = u
    · subst hyu
      have hpu : p' y = 0 := by simp [p']
      rw [hpu, zero_add]
      have hle_in : realInW E (V.erase y) p y ≤ realInW E (V.erase y) p v := by
        unfold realInW
        refine sum_le_sum fun x hx => ?_
        by_cases hxy : E x y = true
        · have hxv : E x v = true := (mem_inN.mp (hsub (mem_inN.mpr ⟨mem_of_mem_erase hx, hxy⟩))).2
          simp [hxy, hxv]
        · have hxf : E x y = false := eq_false_of_ne_true hxy
          simp only [hxf, Bool.false_eq_true, ite_false]
          split_ifs
          · exact hp.nonneg x hx
          · exact le_rfl
      have hv_col := hp.columns v hv_er
      unfold realCol at hv_col
      have hpv_nn : 0 ≤ p v := hp.nonneg v hv_er
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hmul : (q : ℝ) * realInW E (V.erase y) p y ≤ (q : ℝ) * realInW E (V.erase y) p v :=
        mul_le_mul_of_nonneg_left hle_in hq_nn
      linarith
    · have hpy : p' y = p y := by simp [p', hyu]
      rw [hpy]
      exact hp.columns y (mem_erase.mpr ⟨hyu, hy⟩)
  exact bad (smallRow_of_realDual ⟨hp'_nn, hp'_mass, hp'_cols⟩)

/-- **Universal One-Sided Out-Neighborhood Antichain (`ALL q`):**
under `SmallerSmallRow q V.card` and `¬WeightedSD.SmallRow q E V`, NO distinct `u ≠ v ∈ V` can
satisfy `outN E V u ⊆ outN E V v`! -/
theorem no_outN_subset {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (bad : ¬WeightedSD.SmallRow q E V) {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    ¬(outN E V u ⊆ outN E V v) := by
  intro hsub
  obtain ⟨z, hznn, hVne, hzstrict⟩ := strict_witness_of_not_smallRow bad
  obtain ⟨_, p, c, hc, _, hppos, _, hpmass, _, hpcols⟩ :=
    strict_pair_of_proper_smallRow (small.induced free) hVne z hznn hzstrict
  have hbad_rev : ¬WeightedSD.SmallRow q (fun x y => E y x) V := by
    intro hsr
    refine hsr.no_strict hVne p (fun x hx => (hppos x hx).le) fun x hx => ?_
    have hc_eq : WeightedSD.row q (fun a b => E b a) V p x = WeightedSD.col q E V p x := rfl
    rw [hc_eq, hpcols x hx, hpmass]
    exact hc
  have hsub_rev : inN (fun x y => E y x) V u ⊆ inN (fun x y => E y x) V v := fun x hx =>
    mem_inN.mpr (mem_outN.mp (hsub (mem_outN.mpr (mem_inN.mp hx))))
  exact no_inN_subset free.reverse small hbad_rev hu hv huv hsub_rev

/-- Generic `CHGraphFamilies` forward rule for `no_inN_subset` (fires on `dualSource`,
`selectedFamily`, `dualFamily` across ALL 16 leaves!). -/
theorem carrier_no_inN_subset {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬WeightedSD.SmallRow q E V) :
    ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ¬(inN E V u ⊆ inN E V v) :=
  fun _ hu _ hv huv => no_inN_subset free small bad hu hv huv

/-- Generic `CHGraphFamilies` forward rule for `no_outN_subset` (fires on `dualSource`,
`selectedFamily`, `dualFamily` across ALL 16 leaves!). -/
theorem carrier_no_outN_subset {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬WeightedSD.SmallRow q E V) :
    ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ¬(outN E V u ⊆ outN E V v) :=
  fun _ hu _ hv huv => no_outN_subset free small bad hu hv huv

/-- Model-level `CHGraphFamilies` forward rule for `no_outN_subset` & `no_inN_subset`. -/
theorem model_no_out_or_in_subset {q budget : ℕ} (X : ShortestCycleWeights.Model q budget)
    (small : SmallerSmallRow q X.V.card) :
    (∀ u ∈ X.V, ∀ v ∈ X.V, u ≠ v → ¬(outN X.D X.V u ⊆ outN X.D X.V v)) ∧
    (∀ u ∈ X.V, ∀ v ∈ X.V, u ≠ v → ¬(inN X.D X.V u ⊆ inN X.D X.V v)) := by
  have hbad : ¬WeightedSD.SmallRow q X.D X.V := by
    intro hsr
    obtain ⟨i, hiV, hle⟩ := hsr (fun v => (X.weights v : ℚ)) (fun _ _ => Nat.cast_nonneg _) X.live
    exact (X.strict i hiV).not_ge hle
  exact ⟨fun _ hu _ hv huv => no_outN_subset X.free small hbad hu hv huv,
         fun _ hu _ hv huv => no_inN_subset X.free small hbad hu hv huv⟩

end NeighborhoodAntichain

/-! ### 2. Universal `SmallRow` Quotient Substitution Lemma (15-Line Primal Proof, ALL `q`) -/

section QuotientSubstitution

/-- **Universal `SmallRow` Blowup / Substitution Lemma (`ALL q`):**
if `V = K.biUnion R` is a pairwise-disjoint partition into nonempty classes `R k` with uniform
cross-class arcs governed by a loopless quotient digraph `(K, Q)`, each class satisfies
`SmallRow q E (R k)`, and the quotient satisfies `SmallRow q Q K`, then `SmallRow q E V`! -/
theorem smallRow_of_quotient_substitution {q : ℕ} {E Q : CH.Digraph} {V K : Finset ℕ}
    {R : ℕ → Finset ℕ}
    (hcover : V = K.biUnion R)
    (hdisj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (R a) (R b))
    (hne : ∀ k ∈ K, (R k).Nonempty)
    (hQloop : ∀ k ∈ K, Q k k = false)
    (hcross : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ u ∈ R a, ∀ v ∈ R b, E u v = Q a b)
    (hparts : ∀ k ∈ K, SmallRow q E (R k))
    (hquot : SmallRow q Q K) :
    SmallRow q E V := by
  classical
  intro w hwnn hVne
  have hKne : K.Nonempty := by
    obtain ⟨x, hxV⟩ := hVne
    rw [hcover] at hxV
    obtain ⟨k, hkK, _⟩ := mem_biUnion.mp hxV
    exact ⟨k, hkK⟩
  let W : ℕ → ℚ := fun k => mass (R k) w
  have hWnn : ∀ k ∈ K, 0 ≤ W k := fun k hk =>
    sum_nonneg fun u hu => hwnn u (hcover ▸ mem_biUnion.mpr ⟨k, hk, hu⟩)
  have hmass_eq : mass V w = mass K W := by
    rw [mass, hcover, sum_biUnion fun a ha b hb hab => hdisj a ha b hb hab]
    rfl
  obtain ⟨k, hkK, hk_row⟩ := hquot W hWnn hKne
  obtain ⟨u, huRk, hu_row⟩ := hparts k hkK w
    (fun x hx => hwnn x (hcover ▸ mem_biUnion.mpr ⟨k, hkK, hx⟩)) (hne k hkK)
  refine ⟨u, hcover ▸ mem_biUnion.mpr ⟨k, hkK, huRk⟩, ?_⟩
  have hout_eq : outW E V w u = outW E (R k) w u + outW Q K W k := by
    unfold outW
    rw [hcover, sum_biUnion fun a ha b hb hab => hdisj a ha b hb hab, ← add_sum_erase K _ hkK]
    congr 1
    rw [← add_sum_erase K (fun j => if Q k j = true then W j else 0) hkK,
        hQloop k hkK, bool_ite_f, zero_add]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hjk, hjK⟩ := mem_erase.mp hj
    have hcongr : ∑ v ∈ R j, (if E u v = true then w v else 0) =
        ∑ v ∈ R j, (if Q k j = true then w v else 0) :=
      sum_congr rfl fun v hv => by rw [hcross k hkK j hjK hjk.symm u huRk v hv]
    rw [hcongr]
    split_ifs <;> simp [W, mass]
  unfold WeightedSD.row at hu_row hk_row ⊢
  rw [hout_eq, hmass_eq]
  have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  linarith

end QuotientSubstitution

/-! ### 3. 3-Line Complete Kill of `FlatLaw` / `exact_parent` at `q = 2` (ALL `n`) & `q = 3` Quadratic Law -/

section FlatQuadraticLaws

/-- **3-Line Complete `q = 2` Tournament-Forcing Law on Positive Flat Unit Rows (ALL `n`!):**
every `QFree 2` digraph carrying a strictly positive unit row law `(I + 2A) w = 1, ∑ w = 1`
has **ZERO non-adjacent pairs**, hence satisfies `BRsub.Sat 2 E V`! -/
theorem q2_flat_unit_is_tournament {E : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ}
    (free : QFree E V 2) (hpos : ∀ i ∈ V, 0 < w i)
    (hmass : mass V w = 1) (hrows : ∀ i ∈ V, WeightedSD.row 2 E V w i = 1) :
    (∀ i ∈ V, ∀ j ∈ V, i ≠ j → E i j = true ∨ E j i = true) ∧ BRsub.Sat 2 E V := by
  classical
  have hsq : ∑ i ∈ V, ∑ j ∈ V, w i * w j = 1 := by
    calc ∑ i ∈ V, ∑ j ∈ V, w i * w j
        = ∑ i ∈ V, w i * ∑ j ∈ V, w j := sum_congr rfl fun i _ => (mul_sum V (fun j => w j) (w i)).symm
      _ = (∑ i ∈ V, w i) * ∑ j ∈ V, w j := (sum_mul V (fun i => w i) _).symm
      _ = 1 := by change mass V w * mass V w = 1; rw [hmass, mul_one]
  have hrow_sum : ∑ i ∈ V, w i * WeightedSD.row 2 E V w i = 1 := by
    calc ∑ i ∈ V, w i * WeightedSD.row 2 E V w i
        = ∑ i ∈ V, w i * 1 := sum_congr rfl fun i hi => by rw [hrows i hi]
      _ = mass V w := by simp [mass]
      _ = 1 := hmass
  have hexp : ∑ i ∈ V, w i * WeightedSD.row 2 E V w i =
      ∑ i ∈ V, ∑ j ∈ V, (if i = j ∨ E i j = true ∨ E j i = true then w i * w j else 0) := by
    have hdiag : ∑ i ∈ V, w i * w i = ∑ i ∈ V, ∑ j ∈ V, (if i = j then w i * w j else 0) :=
      sum_congr rfl fun i hi => by rw [sum_ite_eq V i (fun j => w i * w j)]; simp [hi]
    have hfwd : ∑ i ∈ V, w i * outW E V w i = ∑ i ∈ V, ∑ j ∈ V, (if E i j = true then w i * w j else 0) :=
      sum_congr rfl fun i _ => by
        unfold outW; rw [mul_sum]
        exact sum_congr rfl fun j _ => by split_ifs <;> ring
    have hbwd : ∑ i ∈ V, w i * outW E V w i = ∑ i ∈ V, ∑ j ∈ V, (if E j i = true then w i * w j else 0) := by
      rw [hfwd, sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring
    have hsplit : ∑ i ∈ V, w i * WeightedSD.row 2 E V w i =
        (∑ i ∈ V, w i * w i) + (∑ i ∈ V, w i * outW E V w i) + (∑ i ∈ V, w i * outW E V w i) := by
      calc ∑ i ∈ V, w i * WeightedSD.row 2 E V w i
          = ∑ i ∈ V, (w i * w i + w i * outW E V w i + w i * outW E V w i) :=
            sum_congr rfl fun i _ => by unfold WeightedSD.row; push_cast; ring
        _ = _ := by rw [sum_add_distrib, sum_add_distrib]
    rw [hsplit, hdiag]
    conv_lhs =>
      arg 1; arg 2; rw [hfwd]
    rw [hbwd, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      have hnf : E i i = false := eq_false_of_ne_true (loopfree free (by decide) hi)
      simp [hnf]
    · by_cases h1 : E i j = true
      · have h2 : E j i = false := eq_false_of_ne_true fun hji => digonfree free le_rfl hi hj h1 hji
        simp [hij, h1, h2]
      · have h1f : E i j = false := eq_false_of_ne_true h1
        by_cases h2 : E j i = true
        · simp [hij, h1f, h2]
        · have h2f : E j i = false := eq_false_of_ne_true h2
          simp [hij, h1f, h2f]
  let bad : ℕ → ℕ → ℚ := fun a b => if ¬(a = b ∨ E a b = true ∨ E b a = true) then w a * w b else 0
  have hnonadj_zero : ∑ i ∈ V, ∑ j ∈ V, bad i j = 0 := by
    have hsum_all :
        (∑ i ∈ V, ∑ j ∈ V, (if i = j ∨ E i j = true ∨ E j i = true then w i * w j else 0)) +
        (∑ i ∈ V, ∑ j ∈ V, bad i j) =
        ∑ i ∈ V, ∑ j ∈ V, w i * w j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => by dsimp only [bad]; split_ifs <;> ring
    linarith
  have htourn : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → E i j = true ∨ E j i = true := by
    intro i hi j hj hij
    by_contra hnone
    push Not at hnone
    have hnot_or : ¬(i = j ∨ E i j = true ∨ E j i = true) := by
      rintro (rfl | h1 | h2)
      · exact hij rfl
      · exact hnone.1 h1
      · exact hnone.2 h2
    have hterm_pos : 0 < bad i j := by
      dsimp only [bad]; simp only [hnot_or, not_false_eq_true, ite_true]; exact mul_pos (hpos i hi) (hpos j hj)
    have hbad_nn : ∀ a ∈ V, ∀ b ∈ V, 0 ≤ bad a b := fun a ha b hb => by
      dsimp only [bad]; split_ifs
      · exact le_rfl
      · exact (mul_pos (hpos a ha) (hpos b hb)).le
    have hinner_le : bad i j ≤ ∑ j' ∈ V, bad i j' :=
      single_le_sum (fun j' hj' => hbad_nn i hi j' hj') hj
    have houter_le : (∑ j' ∈ V, bad i j') ≤ ∑ i' ∈ V, ∑ j' ∈ V, bad i' j' :=
      single_le_sum (fun i' hi' => sum_nonneg fun j' hj' => hbad_nn i' hi' j' hj') hi
    linarith
  refine ⟨htourn, fun b hb a ha hab => ?_⟩
  by_cases hba : b = a
  · rw [hba]; exact mem_ball.mpr ⟨ha, 0, by omega, Walk.refl a⟩
  · have hbarc : E b a = true := (htourn b hb a ha hba).resolve_right hab
    exact mem_ball.mpr ⟨ha, 1, le_rfl, Walk.step ha hbarc (Walk.refl a)⟩

/-- **COMPLETE KILL OF `SharedArcPacketReturns.exact_parent` AT `q = 2` FOR ALL `n`!** -/
theorem exact_parent_q2_false {q n : ℕ} (hq2 : q = 2) (X : ShortestCycleWeights.Model q n)
    (small : SmallerSmallRow q X.V.card)
    {F B} (step : SharedArcBarrier.Boundary X F B)
    (least : ∀ M, SharedArcBarrier.Boundary X F M →
      (SharedArcBarrier.targets X.D X.V F B).card ≤ (SharedArcBarrier.targets X.D X.V F M).card)
    {H : Matrix X.V X.V ℝ}
    (inv : FiniteCutInverse.CommonInverse (realMatrix q (FirstPacketBarrier.graph X.D (insert B F)) X.V) H)
    (charge : ∀ a b : X.V, (a : ℕ) ∈ B → (b : ℕ) ∈ B → X.D a b = true →
      FirstPacketBarrier.graph X.D F a b = false → 1 ≤ (q : ℝ) * H b a)
    (a b : X.V) (ab : (a : ℕ) ∈ B) (bb : (b : ℕ) ∈ B) (ed : X.D a b = true)
    (off : FirstPacketBarrier.graph X.D F a b = false) (threshold : (q : ℝ) * H b a = 1) :
    False := by
  subst hq2
  obtain ⟨_, _, ⟨w, _, hpos, hwm, _, hrows, _⟩, _, hunsat, _, _⟩ :=
    exact_parent X le_rfl small step least inv charge a b ab bb ed off threshold
  exact hunsat (q2_flat_unit_is_tournament (PrivateArcEndpoints.graph_free X F)
    (fun i hi => (hpos i hi).1) hwm hrows).2

/-- **Exact `q = 3` Flat Quadratic Edge-Density Law:**
for EVERY `QFree 3` digraph carrying a flat unit row law `(I + 3A) w = 1, ∑ w = 1`,
`3 * ∑_{i → j} w i * w j = 1 - ∑ w i ^ 2` and
`∑_{i ≁ j} w i * w j = (1 - ∑ w i ^ 2) / 3`! -/
theorem q3_flat_quadratic_identity {E : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ}
    (free : QFree E V 3) (hmass : mass V w = 1)
    (hrows : ∀ i ∈ V, WeightedSD.row 3 E V w i = 1) :
    3 * (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) = 1 - ∑ i ∈ V, w i ^ 2 ∧
    3 * (∑ i ∈ V, ∑ j ∈ V, if ¬(i = j ∨ E i j = true ∨ E j i = true) then w i * w j else 0) =
      1 - ∑ i ∈ V, w i ^ 2 := by
  classical
  have hsq : ∑ i ∈ V, ∑ j ∈ V, w i * w j = 1 := by
    calc ∑ i ∈ V, ∑ j ∈ V, w i * w j
        = ∑ i ∈ V, w i * ∑ j ∈ V, w j := sum_congr rfl fun i _ => (mul_sum V (fun j => w j) (w i)).symm
      _ = (∑ i ∈ V, w i) * ∑ j ∈ V, w j := (sum_mul V (fun i => w i) _).symm
      _ = 1 := by change mass V w * mass V w = 1; rw [hmass, mul_one]
  have hrow_sum : ∑ i ∈ V, w i * WeightedSD.row 3 E V w i = 1 := by
    calc ∑ i ∈ V, w i * WeightedSD.row 3 E V w i
        = ∑ i ∈ V, w i * 1 := sum_congr rfl fun i hi => by rw [hrows i hi]
      _ = mass V w := by simp [mass]
      _ = 1 := hmass
  have hfwd : ∑ i ∈ V, w i * outW E V w i = ∑ i ∈ V, ∑ j ∈ V, (if E i j = true then w i * w j else 0) :=
    sum_congr rfl fun i _ => by
      unfold outW; rw [mul_sum]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
  have h1 : 3 * (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) = 1 - ∑ i ∈ V, w i ^ 2 := by
    have hexp : ∑ i ∈ V, w i * WeightedSD.row 3 E V w i =
        (∑ i ∈ V, w i ^ 2) + 3 * ∑ i ∈ V, w i * outW E V w i := by
      calc ∑ i ∈ V, w i * WeightedSD.row 3 E V w i
          = ∑ i ∈ V, (w i ^ 2 + 3 * (w i * outW E V w i)) :=
            sum_congr rfl fun i _ => by unfold WeightedSD.row; push_cast; ring
        _ = (∑ i ∈ V, w i ^ 2) + 3 * ∑ i ∈ V, w i * outW E V w i := by
            rw [sum_add_distrib, ← mul_sum]
    rw [hfwd] at hexp
    linarith
  have hpart : (∑ i ∈ V, w i ^ 2) +
      2 * (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) +
      (∑ i ∈ V, ∑ j ∈ V, if ¬(i = j ∨ E i j = true ∨ E j i = true) then w i * w j else 0) = 1 := by
    have hdiag : ∑ i ∈ V, w i ^ 2 = ∑ i ∈ V, ∑ j ∈ V, (if i = j then w i * w j else 0) :=
      sum_congr rfl fun i hi => by rw [sum_ite_eq V i (fun j => w i * w j)]; simp [hi]; ring
    have hbwd : ∑ i ∈ V, ∑ j ∈ V, (if E i j = true then w i * w j else 0) =
        ∑ i ∈ V, ∑ j ∈ V, (if E j i = true then w i * w j else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring
    have h2e : 2 * (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) =
        (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) +
        (∑ i ∈ V, ∑ j ∈ V, if E j i = true then w i * w j else 0) := by linarith
    rw [hdiag, h2e, ← hsq]
    rw [← add_assoc, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      have hnf : E i i = false := eq_false_of_ne_true (loopfree free (by decide) hi)
      simp [hnf]
    · by_cases h1e : E i j = true
      · have h2e' : E j i = false := eq_false_of_ne_true fun hji => digonfree free (by decide) hi hj h1e hji
        simp [hij, h1e, h2e']
      · have h1f : E i j = false := eq_false_of_ne_true h1e
        by_cases h2e' : E j i = true
        · simp [hij, h1f, h2e']
        · have h2f : E j i = false := eq_false_of_ne_true h2e'
          simp [hij, h1f, h2f]
  exact ⟨h1, by linarith⟩

/-- **All-`q ≥ 2`, Arbitrary-`c` Flat Quadratic Edge Identities (LIVE on ALL High-Flat Carriers!):**
for EVERY `QFree E V q` (`2 ≤ q`), `mass V w = 1`, and `∀ i ∈ V, row q E V w i = c`:
1. `(q : ℚ) * ∑_{i → j} w i * w j = c - ∑ i ∈ V, w i ^ 2`,
2. `(q : ℚ) * ∑_{i ⊥ j} w i * w j = (q : ℚ) - ((q : ℚ) - 2) * (∑ i ∈ V, w i ^ 2) - 2 * c`! -/
theorem flat_quadratic_edge_identities {q : ℕ} {E : CH.Digraph} {V : Finset ℕ} {w : ℕ → ℚ} {c : ℚ}
    (hq : 2 ≤ q) (free : QFree E V q)
    (hmass : mass V w = 1) (hrows : ∀ i ∈ V, WeightedSD.row q E V w i = c) :
    (q : ℚ) * (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) = c - ∑ i ∈ V, w i ^ 2 ∧
    (q : ℚ) * (∑ i ∈ V, ∑ j ∈ V, if ¬(i = j ∨ E i j = true ∨ E j i = true) then w i * w j else 0) =
      (q : ℚ) - ((q : ℚ) - 2) * (∑ i ∈ V, w i ^ 2) - 2 * c := by
  classical
  have hsq : ∑ i ∈ V, ∑ j ∈ V, w i * w j = 1 := by
    calc ∑ i ∈ V, ∑ j ∈ V, w i * w j
        = ∑ i ∈ V, w i * ∑ j ∈ V, w j := sum_congr rfl fun i _ => (mul_sum V (fun j => w j) (w i)).symm
      _ = (∑ i ∈ V, w i) * ∑ j ∈ V, w j := (sum_mul V (fun i => w i) _).symm
      _ = 1 := by change mass V w * mass V w = 1; rw [hmass, mul_one]
  have hfwd : ∑ i ∈ V, w i * outW E V w i = ∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0 :=
    sum_congr rfl fun i _ => by
      unfold outW; rw [mul_sum]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
  have h1 : (q : ℚ) * (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) = c - ∑ i ∈ V, w i ^ 2 := by
    have hrow_sum : ∑ i ∈ V, w i * WeightedSD.row q E V w i = c := by
      calc ∑ i ∈ V, w i * WeightedSD.row q E V w i
          = ∑ i ∈ V, w i * c := sum_congr rfl fun i hi => by rw [hrows i hi]
        _ = (∑ i ∈ V, w i) * c := (sum_mul V w c).symm
        _ = c := by change mass V w * c = c; rw [hmass, one_mul]
    have hexp : ∑ i ∈ V, w i * WeightedSD.row q E V w i =
        (∑ i ∈ V, w i ^ 2) + (q : ℚ) * ∑ i ∈ V, w i * outW E V w i := by
      calc ∑ i ∈ V, w i * WeightedSD.row q E V w i
          = ∑ i ∈ V, (w i ^ 2 + (q : ℚ) * (w i * outW E V w i)) :=
            sum_congr rfl fun i _ => by unfold WeightedSD.row; ring
        _ = (∑ i ∈ V, w i ^ 2) + (q : ℚ) * ∑ i ∈ V, w i * outW E V w i := by
            rw [sum_add_distrib, ← mul_sum]
    rw [hfwd] at hexp
    linarith
  have hpart : (∑ i ∈ V, w i ^ 2) +
      2 * (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) +
      (∑ i ∈ V, ∑ j ∈ V, if ¬(i = j ∨ E i j = true ∨ E j i = true) then w i * w j else 0) = 1 := by
    have hdiag : ∑ i ∈ V, w i ^ 2 = ∑ i ∈ V, ∑ j ∈ V, (if i = j then w i * w j else 0) :=
      sum_congr rfl fun i hi => by rw [sum_ite_eq V i (fun j => w i * w j)]; simp [hi]; ring
    have hbwd : ∑ i ∈ V, ∑ j ∈ V, (if E i j = true then w i * w j else 0) =
        ∑ i ∈ V, ∑ j ∈ V, (if E j i = true then w i * w j else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring
    have h2e : 2 * (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) =
        (∑ i ∈ V, ∑ j ∈ V, if E i j = true then w i * w j else 0) +
        (∑ i ∈ V, ∑ j ∈ V, if E j i = true then w i * w j else 0) := by linarith
    rw [hdiag, h2e, ← hsq]
    rw [← add_assoc, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      have hnf : E i i = false := eq_false_of_ne_true (loopfree free (by omega) hi)
      simp [hnf]
    · by_cases h1e : E i j = true
      · have h2e' : E j i = false := eq_false_of_ne_true fun hji => digonfree free hq hi hj h1e hji
        simp [hij, h1e, h2e']
      · have h1f : E i j = false := eq_false_of_ne_true h1e
        by_cases h2e' : E j i = true
        · simp [hij, h1f, h2e']
        · have h2f : E j i = false := eq_false_of_ne_true h2e'
          simp [hij, h1f, h2f]
  refine ⟨h1, ?_⟩
  linear_combination (q : ℚ) * hpart - 2 * h1

end FlatQuadraticLaws

/-! ### 4. All-`q` Core `QFree q + diam ≤ q + ¬Sat q` + Complete `q = 3` (`8 ≤ |V|`) & `q = 4` (`10 ≤ |V|`) -/

section DiamAddableFloors

/-- **All-`q` Degree-2 Floor at Any Distance-`q` Non-Arc (`ALL q ≥ 2`, Pure Graph Theory!):**
if `QFree E V q`, `diam ≤ q`, `a, b ∈ V`, `E a b = false`, and `a ∉ ball E V b (q - 1)`, then
`2 ≤ (outN E V a).card` AND `2 ≤ (inN E V b).card`! -/
theorem outdeg_ge_two_of_dist_q_nonarc {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (free : QFree E V q)
    (hdiam : ∀ u ∈ V, ∀ v ∈ V, v ∈ ball E V u q)
    {a b : ℕ} (haV : a ∈ V) (hbV : b ∈ V) (hab : E a b = false)
    (hfar : a ∉ ball E V b (q - 1)) :
    2 ≤ (outN E V a).card ∧ 2 ≤ (inN E V b).card := by
  have aux : ∀ {E' : CH.Digraph} {a' b' : ℕ}, QFree E' V q →
      (∀ u ∈ V, ∀ v ∈ V, v ∈ ball E' V u q) → a' ∈ V → b' ∈ V → E' a' b' = false →
      a' ∉ ball E' V b' (q - 1) → 2 ≤ (outN E' V a').card := by
    intro E' a' b' free' hdiam' ha' hb' hab' hfar'
    have hne_ab : a' ≠ b' := fun heq => hfar' (mem_ball.mpr ⟨ha', 0, by omega, heq ▸ Walk.refl a'⟩)
    obtain ⟨_, L0, hL0q, w0⟩ := mem_ball.mp (hdiam' a' ha' b' hb')
    have hout_ne : (outN E' V a').Nonempty := by
      cases w0 with
      | refl => exact (hne_ab rfl).elim
      | step hyV hay _ => exact ⟨_, mem_outN.mpr ⟨hyV, hay⟩⟩
    by_contra hlt2
    have hcard1 : (outN E' V a').card = 1 := by have := card_pos.mpr hout_ne; omega
    obtain ⟨r, hr_eq⟩ := card_eq_one.mp hcard1
    have hr_mem : r ∈ outN E' V a' := hr_eq ▸ mem_singleton_self r
    obtain ⟨hrV, har⟩ := mem_outN.mp hr_mem
    have hrb : r ≠ b' := fun heq => Bool.noConfusion ((heq ▸ har).symm.trans hab')
    obtain ⟨_, m, hmq, wbr⟩ := mem_ball.mp (hdiam' b' hb' r hrV)
    have hm1 : 1 ≤ m := by
      cases wbr with
      | refl => exact (hrb rfl).elim
      | step _ _ _ => omega
    cases m with
    | zero => omega
    | succ m' =>
      obtain ⟨u, wbu, _, hur⟩ := wbr.unsnoc
      have huV : u ∈ V := by
        cases m' with
        | zero => cases wbu; exact hb'
        | succ _ => exact walk_end_mem (by omega) wbu
      have hua : u ≠ a' := fun heq => hfar' (mem_ball.mpr ⟨ha', m', by omega, heq ▸ wbu⟩)
      have hur_ne : u ≠ r := fun heq => loopfree free' (by omega) hrV (heq ▸ hur)
      obtain ⟨_, L, hLq, wau⟩ := mem_ball.mp (hdiam' a' ha' u huV)
      cases wau with
      | refl => exact hua rfl
      | @step _ y _ k hyV hay wru =>
        have hyr : y = r := mem_singleton.mp (hr_eq ▸ mem_outN.mpr ⟨hyV, hay⟩)
        rw [hyr] at wru
        exact free' r (k + 1) (by omega) (by omega) (wru.snoc hrV hur)
  refine ⟨aux free hdiam haV hbV hab hfar, ?_⟩
  have hdiam_rev : ∀ u ∈ V, ∀ v ∈ V, v ∈ ball (fun x y => E y x) V u q := fun u hu v hv => by
    obtain ⟨_, L, hLq, w⟩ := mem_ball.mp (hdiam v hv u hu)
    exact mem_ball.mpr ⟨hv, L, hLq, walk_reverse_local hv w⟩
  have hfar_rev : b ∉ ball (fun x y => E y x) V a (q - 1) := fun h => by
    obtain ⟨_, L, hL, w⟩ := mem_ball.mp h
    exact hfar (mem_ball.mpr ⟨haV, L, hL, walk_reverse_local haV w⟩)
  have hba_f : E a b = false := hab
  have h2 := aux free.reverse hdiam_rev hbV haV hba_f hfar_rev
  have heq : outN (fun x y => E y x) V b = inN E V b := by ext x; simp [mem_outN, mem_inN]
  rwa [heq] at h2

/-- **All-`q` Common-Neighbor Floor (`K = N⁺(a) ∩ N⁻(b) ≠ ∅ → 2q + 2 ≤ |V|`, ALL `q ≥ 2`!):**
if `P = {x 0, ..., x q}` is an induced distance-`q` path from `b = x 0` to `a = x q` (`E a b = false`),
and `∃ r ∈ V, E a r = true ∧ E r b = true`, then `2 * q + 2 ≤ V.card`! -/
theorem card_ge_two_q_plus_two_of_common_neighbor {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (free : QFree E V q)
    (hdiam : ∀ u ∈ V, ∀ v ∈ V, v ∈ ball E V u q)
    {x : ℕ → ℕ} (hxV : ∀ i ≤ q, x i ∈ V)
    (hxinj : ∀ i ≤ q, ∀ j ≤ q, x i = x j → i = j)
    (hxe : ∀ i < q, E (x i) (x (i + 1)) = true)
    (hchord : ∀ i ≤ q, ∀ j ≤ q, E (x i) (x j) = true → j = i + 1)
    (hfar : x q ∉ ball E V (x 0) (q - 1))
    {r : ℕ} (hrV : r ∈ V) (har : E (x q) r = true) (hrb : E r (x 0) = true) :
    2 * q + 2 ≤ V.card := by
  classical
  let P := (range (q + 1)).image x
  let R := V \ P
  have hPsub : P ⊆ V := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact hxV i (by have := mem_range.mp hi; omega)
  have hPcard : P.card = q + 1 := by
    rw [card_image_of_injOn (fun i hi j hj h => hxinj i (by have := mem_range.mp hi; omega)
      j (by have := mem_range.mp hj; omega) h), card_range]
  have hsplit : R.card + P.card = V.card := card_sdiff_add_card_eq_card hPsub
  suffices hRge : q + 1 ≤ R.card by omega
  have hab : E (x q) (x 0) = false := eq_false_of_ne_true fun h => by
    have := hchord q le_rfl 0 (Nat.zero_le q) h; omega
  obtain ⟨hout2, hin2⟩ := outdeg_ge_two_of_dist_q_nonarc hq free hdiam (hxV q le_rfl) (hxV 0 (Nat.zero_le q)) hab hfar
  have hout_sub_R : outN E V (x q) ⊆ R := fun y hy => by
    obtain ⟨hyV, hxy⟩ := mem_outN.mp hy
    refine mem_sdiff.mpr ⟨hyV, fun hyP => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hyP
    have hj_lt : j < q + 1 := mem_range.mp hj
    have := hchord q le_rfl j (by omega) hxy
    omega
  have hin_sub_R : inN E V (x 0) ⊆ R := fun y hy => by
    obtain ⟨hyV, hyx⟩ := mem_inN.mp hy
    refine mem_sdiff.mpr ⟨hyV, fun hyP => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hyP
    have := hchord i (by have := mem_range.mp hi; omega) 0 (Nat.zero_le q) hyx
    omega
  have hrR : r ∈ R := hout_sub_R (mem_outN.mpr ⟨hrV, har⟩)
  -- Helper: dist(r, x q) = q and dist(x 0, r) = q
  have hno_short_ra : ∀ L, 1 ≤ L → L < q → ¬Walk E V r (x q) L := fun L h1 hlt w =>
    free (x q) (L + 1) (by omega) (by omega) (Walk.step hrV har w)
  have hno_short_br : ∀ L, 1 ≤ L → L < q → ¬Walk E V (x 0) r L := fun L h1 hlt w =>
    free r (L + 1) (by omega) (by omega) (Walk.step (hxV 0 (Nat.zero_le q)) hrb w)
  -- Take a q-walk W from r to x q
  obtain ⟨_, LW, hLWq, wW⟩ := mem_ball.mp (hdiam r hrV (x q) (hxV q le_rfl))
  have hLWeq : LW = q := by
    by_contra hne
    have hL1 : 1 ≤ LW := by
      cases wW with
      | refl => exact (loopfree free (by omega) (hxV q le_rfl) har).elim
      | step _ _ _ => omega
    exact hno_short_ra LW hL1 (by omega) wW
  rw [hLWeq] at wW
  obtain ⟨wf, hwf0, hwfq, hwfe⟩ := wW.toFun
  have hwfV : ∀ k ≤ q, wf k ∈ V := fun k hk => by
    by_cases hk0 : k = 0
    · rw [hk0, hwf0]; exact hrV
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (hwfe (k - 1) (by omega)).1
  have hwfe' : ∀ k < q, E (wf k) (wf (k + 1)) = true := fun k hk => (hwfe k hk).2
  have hwf_inj : ∀ a ≤ q, ∀ b ≤ q, wf a = wf b → a = b := by
    intro a ha b hb heq
    by_contra hne
    rcases lt_trichotomy a b with hab' | rfl | hba'
    · have wc := walk_sub_local hwfV hwfe' hab'.le hb
      rw [← heq] at wc
      exact free (wf a) (b - a) (by omega) (by omega) wc
    · exact hne rfl
    · have wc := walk_sub_local hwfV hwfe' hba'.le ha
      rw [heq] at wc
      exact free (wf b) (a - b) (by omega) (by omega) wc
  have hwf_not_out : ∀ k, 1 ≤ k → k < q → wf k ∉ outN E V (x q) := by
    intro k hk1 hkq hmem
    have wtail := walk_sub_local hwfV hwfe' hkq.le le_rfl
    rw [hwfq] at wtail
    exact free (x q) (q - k + 1) (by omega) (by omega) (Walk.step (hwfV k hkq.le) (mem_outN.mp hmem).2 wtail)
  -- Take a q-walk Z from x 0 to r
  obtain ⟨_, LZ, hLZq, wZ⟩ := mem_ball.mp (hdiam (x 0) (hxV 0 (Nat.zero_le q)) r hrV)
  have hLZeq : LZ = q := by
    by_contra hne
    have hL1 : 1 ≤ LZ := by
      cases wZ with
      | refl => exact (loopfree free (by omega) (hxV 0 (Nat.zero_le q)) hrb).elim
      | step _ _ _ => omega
    exact hno_short_br LZ hL1 (by omega) wZ
  rw [hLZeq] at wZ
  obtain ⟨zf, hzf0, hzfq, hzfe⟩ := wZ.toFun
  have hzfV : ∀ k ≤ q, zf k ∈ V := fun k hk => by
    by_cases hk0 : k = 0
    · rw [hk0, hzf0]; exact hxV 0 (Nat.zero_le q)
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (hzfe (k - 1) (by omega)).1
  have hzfe' : ∀ k < q, E (zf k) (zf (k + 1)) = true := fun k hk => (hzfe k hk).2
  have hzf_inj : ∀ a ≤ q, ∀ b ≤ q, zf a = zf b → a = b := by
    intro a ha b hb heq
    by_contra hne
    rcases lt_trichotomy a b with hab' | rfl | hba'
    · have wc := walk_sub_local hzfV hzfe' hab'.le hb
      rw [← heq] at wc
      exact free (zf a) (b - a) (by omega) (by omega) wc
    · exact hne rfl
    · have wc := walk_sub_local hzfV hzfe' hba'.le ha
      rw [heq] at wc
      exact free (zf b) (a - b) (by omega) (by omega) wc
  have hzf_not_in : ∀ k, 1 ≤ k → k < q → zf k ∉ inN E V (x 0) := by
    intro k hk1 hkq hmem
    have wpref := walk_sub_local hzfV hzfe' (Nat.zero_le k) hkq.le
    rw [hzf0] at wpref
    exact free (x 0) (k + 1) (by omega) (by omega) (wpref.snoc (hxV 0 (Nat.zero_le q)) (mem_inN.mp hmem).2)
  -- Case 1: W avoids P \ {x q} ⇒ |R| ≥ (q - 1) + 2 = q + 1!
  by_cases hW_hit : ∃ k ∈ Ico 1 q, wf k ∈ P
  swap
  · push Not at hW_hit
    let Wint := (Ico 1 q).image wf
    have hWint_sub : Wint ⊆ R \ outN E V (x q) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
      have hkq : k < q := (mem_Ico.mp hk).2
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwfV k hkq.le, hW_hit k hk⟩, hwf_not_out k hk1 hkq⟩
    have hWint_card : Wint.card = q - 1 := by
      rw [card_image_of_injOn (fun a ha b hb h => hwf_inj a (mem_Ico.mp ha).2.le b (mem_Ico.mp hb).2.le h),
          Nat.card_Ico]
    have hdisj : Disjoint Wint (outN E V (x q)) := disjoint_of_subset_left hWint_sub disjoint_sdiff_self_left
    have hc := card_le_card (union_subset (hWint_sub.trans sdiff_subset) hout_sub_R)
    rw [card_union_of_disjoint hdisj, hWint_card] at hc
    omega
  -- Case 2: Z avoids P \ {x 0} ⇒ |R| ≥ (q - 1) + 2 = q + 1!
  by_cases hZ_hit : ∃ k ∈ Ico 1 q, zf k ∈ P
  swap
  · push Not at hZ_hit
    let Zint := (Ico 1 q).image zf
    have hZint_sub : Zint ⊆ R \ inN E V (x 0) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
      have hkq : k < q := (mem_Ico.mp hk).2
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzfV k hkq.le, hZ_hit k hk⟩, hzf_not_in k hk1 hkq⟩
    have hZint_card : Zint.card = q - 1 := by
      rw [card_image_of_injOn (fun a ha b hb h => hzf_inj a (mem_Ico.mp ha).2.le b (mem_Ico.mp hb).2.le h),
          Nat.card_Ico]
    have hdisj : Disjoint Zint (inN E V (x 0)) := disjoint_of_subset_left hZint_sub disjoint_sdiff_self_left
    have hc := card_le_card (union_subset (hZint_sub.trans sdiff_subset) hin_sub_R)
    rw [card_union_of_disjoint hdisj, hZint_card] at hc
    omega
  -- Both W and Z hit P internally: pick first hit j of W and last hit i of Z
  let S_W := (Ico 1 q).filter (fun k => wf k ∈ P)
  have hSW_ne : S_W.Nonempty := by
    obtain ⟨k, hk, hkP⟩ := hW_hit
    exact ⟨k, mem_filter.mpr ⟨hk, hkP⟩⟩
  obtain ⟨j, hj_mem, hj_min⟩ := S_W.exists_min_image id hSW_ne
  have hj1 : 1 ≤ j := (mem_Ico.mp (mem_filter.mp hj_mem).1).1
  have hjq : j < q := (mem_Ico.mp (mem_filter.mp hj_mem).1).2
  obtain ⟨jP, hjP_rng, hjP_eq⟩ := mem_image.mp (mem_filter.mp hj_mem).2
  have hjP_le : jP ≤ q := by have := mem_range.mp hjP_rng; omega
  have hj_eq : j = jP := by
    have h1 : jP ≤ j := by
      by_contra hlt
      have w1 := walk_sub_local hwfV hwfe' (Nat.zero_le j) hjq.le
      rw [hwf0, ← hjP_eq] at w1
      have w2 := walk_sub_local hxV hxe hjP_le le_rfl
      exact hno_short_ra (j + (q - jP)) (by omega) (by omega) (w1.append w2)
    have h2 : j ≤ jP := by
      by_contra hlt
      have w1 := walk_sub_local hxV hxe (Nat.zero_le jP) hjP_le
      have w2 := walk_sub_local hwfV hwfe' hjq.le le_rfl
      rw [← hjP_eq, hwfq] at w2
      exact hfar (mem_ball.mpr ⟨hxV q le_rfl, jP + (q - j), by omega, w1.append w2⟩)
    omega
  rw [← hj_eq] at hjP_eq
  let S_Z := (Ico 1 q).filter (fun k => zf k ∈ P)
  have hSZ_ne : S_Z.Nonempty := by
    obtain ⟨k, hk, hkP⟩ := hZ_hit
    exact ⟨k, mem_filter.mpr ⟨hk, hkP⟩⟩
  obtain ⟨i, hi_mem, hi_max⟩ := S_Z.exists_max_image id hSZ_ne
  have hi1 : 1 ≤ i := (mem_Ico.mp (mem_filter.mp hi_mem).1).1
  have hiq : i < q := (mem_Ico.mp (mem_filter.mp hi_mem).1).2
  obtain ⟨iP, hiP_rng, hiP_eq⟩ := mem_image.mp (mem_filter.mp hi_mem).2
  have hiP_le : iP ≤ q := by have := mem_range.mp hiP_rng; omega
  have hi_eq : i = iP := by
    have h1 : i ≤ iP := by
      by_contra hlt
      have w1 := walk_sub_local hxV hxe (Nat.zero_le iP) hiP_le
      have w2 := walk_sub_local hzfV hzfe' hiq.le le_rfl
      rw [← hiP_eq, hzfq] at w2
      exact hno_short_br (iP + (q - i)) (by omega) (by omega) (w1.append w2)
    have h2 : iP ≤ i := by
      by_contra hlt
      have w1 := walk_sub_local hzfV hzfe' (Nat.zero_le i) hiq.le
      rw [hzf0, ← hiP_eq] at w1
      have w2 := walk_sub_local hxV hxe hiP_le le_rfl
      exact hfar (mem_ball.mpr ⟨hxV q le_rfl, i + (q - iP), by omega, w1.append w2⟩)
    omega
  rw [← hi_eq] at hiP_eq
  -- Show i < j!
  have hij : i < j := by
    by_contra hge
    have w1 := walk_sub_local hxV hxe (by omega : j ≤ i) hiq.le
    have w2 := walk_sub_local hzfV hzfe' hiq.le le_rfl
    rw [← hiP_eq, hzfq] at w2
    have w3 := walk_sub_local hwfV hwfe' (Nat.zero_le j) hjq.le
    rw [hwf0, ← hjP_eq] at w3
    have wc := (w1.append w2).append w3
    exact free (x j) ((i - j) + (q - i) + j) (by omega) (by omega) wc
  -- Define A = {zf (i+1), ..., zf (q-1)} and B = {wf 1, ..., wf (j-1)}
  let A := (Ico (i + 1) q).image zf
  let B := (Ico 1 j).image wf
  have hA_sub_R : A ⊆ R := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have hk_lt : k < q := (mem_Ico.mp hk).2
    have hk_gt : i < k := by have := (mem_Ico.mp hk).1; omega
    refine mem_sdiff.mpr ⟨hzfV k hk_lt.le, fun hkP => ?_⟩
    have hle := hi_max k (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hk_lt⟩, hkP⟩)
    dsimp only [id] at hle; omega
  have hB_sub_R : B ⊆ R := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkj : k < j := (mem_Ico.mp hk).2
    refine mem_sdiff.mpr ⟨hwfV k (by omega), fun hkP => ?_⟩
    have hge := hj_min k (mem_filter.mpr ⟨mem_Ico.mpr ⟨hk1, by omega⟩, hkP⟩)
    dsimp only [id] at hge; omega
  have hA_card : A.card = q - i - 1 := by
    rw [card_image_of_injOn (fun a ha b hb h => hzf_inj a (mem_Ico.mp ha).2.le b (mem_Ico.mp hb).2.le h),
        Nat.card_Ico]; omega
  have hB_card : B.card = j - 1 := by
    rw [card_image_of_injOn (fun a ha b hb h => hwf_inj a (by have := (mem_Ico.mp ha).2; omega)
        b (by have := (mem_Ico.mp hb).2; omega) h), Nat.card_Ico]
  have hr_notA : r ∉ A := by
    intro hrA
    obtain ⟨k, hk, hkr⟩ := mem_image.mp hrA
    have hk_lt : k < q := (mem_Ico.mp hk).2
    have := hzf_inj k hk_lt.le q le_rfl (hkr.trans hzfq.symm)
    omega
  have hr_notB : r ∉ B := by
    intro hrB
    obtain ⟨k, hk, hkr⟩ := mem_image.mp hrB
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkj : k < j := (mem_Ico.mp hk).2
    have := hwf_inj k (by omega) 0 (Nat.zero_le q) (hkr.trans hwf0.symm)
    omega
  have hdisj_AB : Disjoint A B := by
    rw [disjoint_left]
    intro y hyA hyB
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hyA
    obtain ⟨b, hb, hba⟩ := mem_image.mp hyB
    have hai : i + 1 ≤ a := (mem_Ico.mp ha).1
    have haq : a < q := (mem_Ico.mp ha).2
    have hb1 : 1 ≤ b := (mem_Ico.mp hb).1
    have hbj : b < j := (mem_Ico.mp hb).2
    -- Path x 0 →^i x i →^{a-i} zf a = wf b →^{j-b} x j →^{q-j} x q has len a + q - b ≥ q ⇒ b ≤ a
    have hba_le : b ≤ a := by
      by_contra hlt
      have w1 := walk_sub_local hxV hxe (Nat.zero_le i) hiq.le
      have w2 := walk_sub_local hzfV hzfe' (by omega : i ≤ a) haq.le
      rw [← hiP_eq] at w2
      have w3 := walk_sub_local hwfV hwfe' hbj.le hjq.le
      rw [hba, ← hjP_eq] at w3
      have w4 := walk_sub_local hxV hxe hjq.le le_rfl
      have wtot := ((w1.append w2).append w3).append w4
      exact hfar (mem_ball.mpr ⟨hxV q le_rfl, i + (a - i) + (j - b) + (q - j), by omega, wtot⟩)
    -- Closed walk r →^b wf b = zf a →^{q-a} r has len b + q - a ≤ q!
    have wc1 := walk_sub_local hwfV hwfe' (Nat.zero_le b) (by omega : b ≤ q)
    rw [hwf0, hba] at wc1
    have wc2 := walk_sub_local hzfV hzfe' haq.le le_rfl
    rw [hzfq] at wc2
    exact free r (b + (q - a)) (by omega) (by omega) (wc1.append wc2)
  have hunion_card : (insert r (A ∪ B)).card = q + j - i - 1 := by
    rw [card_insert_of_notMem (by simp [hr_notA, hr_notB]), card_union_of_disjoint hdisj_AB, hA_card, hB_card]
    omega
  have hunion_sub : insert r (A ∪ B) ⊆ R := insert_subset hrR (union_subset hA_sub_R hB_sub_R)
  by_cases hgap : i + 2 ≤ j
  · have hc := card_le_card hunion_sub
    rw [hunion_card] at hc; omega
  · have hji1 : j = i + 1 := by omega
    by_contra hRle
    have hReq : insert r (A ∪ B) = R := eq_of_subset_of_card_le hunion_sub (by rw [hunion_card]; omega)
    -- Now R = {r} ⊔ A ⊔ B! Take a walk U from x (i + 1) to x i of length L_U ≤ q!
    obtain ⟨_, LU, hLUq, wU⟩ := mem_ball.mp (hdiam (x (i + 1)) (hxV (i + 1) (by omega)) (x i) (hxV i hiq.le))
    obtain ⟨uf, huf0, hufL, hufe⟩ := wU.toFun
    have hufV : ∀ t ≤ LU, uf t ∈ V := fun t ht => by
      by_cases ht0 : t = 0
      · rw [ht0, huf0]; exact hxV (i + 1) (by omega)
      · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ t)] using (hufe (t - 1) (by omega)).1
    have hufe' : ∀ t < LU, E (uf t) (uf (t + 1)) = true := fun t ht => (hufe t ht).2
    let Xset := ((Ico (i + 1) (q + 1)).image x) ∪ A
    have huf0_in : uf 0 ∈ Xset := by
      rw [huf0]; exact mem_union_left _ (mem_image.mpr ⟨i + 1, mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩)
    have hufL_not : uf LU ∉ Xset := by
      rw [hufL]
      intro hin
      rcases mem_union.mp hin with hX | hA
      · obtain ⟨m, hm, hmx⟩ := mem_image.mp hX
        have := hxinj m (by have := (mem_Ico.mp hm).2; omega) i hiq.le hmx
        have := (mem_Ico.mp hm).1; omega
      · exact (mem_sdiff.mp (hA_sub_R hA)).2 (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩)
    -- Find last step t < LU with uf t ∈ Xset and uf (t + 1) ∉ Xset
    have hex_cross : ∃ t < LU, uf t ∈ Xset ∧ uf (t + 1) ∉ Xset := by
      let Sx := (range (LU + 1)).filter (fun t => uf t ∈ Xset)
      have hSx_ne : Sx.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ LU), huf0_in⟩⟩
      obtain ⟨t, ht_mem, ht_max⟩ := Sx.exists_max_image id hSx_ne
      have htle : t ≤ LU := by have := mem_range.mp (mem_filter.mp ht_mem).1; omega
      have ht_in : uf t ∈ Xset := (mem_filter.mp ht_mem).2
      have ht_lt : t < LU := by
        by_contra hge
        have heq : t = LU := by omega
        exact hufL_not (heq ▸ ht_in)
      have htp1_not : uf (t + 1) ∉ Xset := fun hin => by
        have hle := ht_max (t + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), hin⟩)
        dsimp only [id] at hle; omega
      exact ⟨t, ht_lt, ht_in, htp1_not⟩
    obtain ⟨t, htlt, hu_in, hv_not⟩ := hex_cross
    have huv_arc : E (uf t) (uf (t + 1)) = true := hufe' t htlt
    have hvV : uf (t + 1) ∈ V := hufV (t + 1) (by omega)
    -- Classify v = uf (t + 1) ∉ Xset: either v = r, v ∈ B, or v = x m (m ≤ i)
    have hv_cases : uf (t + 1) = r ∨ uf (t + 1) ∈ B ∨ ∃ m ≤ i, x m = uf (t + 1) := by
      by_cases hvP : uf (t + 1) ∈ P
      · obtain ⟨m, hm, hmx⟩ := mem_image.mp hvP
        have hmle : m ≤ q := by have := mem_range.mp hm; omega
        have hmi : m ≤ i := by
          by_contra hgt
          exact hv_not (mem_union_left _ (mem_image.mpr ⟨m, mem_Ico.mpr ⟨by omega, by omega⟩, hmx⟩))
        exact Or.inr (Or.inr ⟨m, hmi, hmx⟩)
      · have hvR : uf (t + 1) ∈ insert r (A ∪ B) := hReq.symm ▸ mem_sdiff.mpr ⟨hvV, hvP⟩
        rcases mem_insert.mp hvR with hr_eq | hAB
        · exact Or.inl hr_eq
        · rcases mem_union.mp hAB with hA | hB
          · exact (hv_not (mem_union_right _ hA)).elim
          · exact Or.inr (Or.inl hB)
    have hwf_i1 : wf (i + 1) = x (i + 1) := by rw [← hji1, ← hjP_eq]
    rcases hv_cases with hvr | hvB | ⟨m, hmi, hmx⟩
    · -- v = r: r →^{i+1} x (i+1) →^{t+1} r gives t + 1 ≥ q - i; x i →^{q-i} r →^{LU-(t+1)} x i gives LU - (t+1) ≥ i + 1!
      have w1 := walk_sub_local hwfV hwfe' (Nat.zero_le (i + 1)) (by omega)
      rw [hwf0, hwf_i1] at w1
      have w2 := walk_sub_local hufV hufe' (Nat.zero_le (t + 1)) (by omega)
      rw [huf0, hvr] at w2
      have hge1 : q - i ≤ t + 1 := by
        by_contra hlt
        exact free r ((i + 1) + (t + 1)) (by omega) (by omega) (w1.append w2)
      have w3 := walk_sub_local hzfV hzfe' hiq.le le_rfl
      rw [← hiP_eq, hzfq] at w3
      have w4 := walk_sub_local hufV hufe' (by omega : t + 1 ≤ LU) le_rfl
      rw [hvr, hufL] at w4
      have hge2 : i + 1 ≤ LU - (t + 1) := by
        by_contra hlt
        exact free (x i) ((q - i) + (LU - (t + 1))) (by omega) (by omega) (w3.append w4)
      omega
    · -- v = wf s ∈ B (1 ≤ s ≤ i)
      obtain ⟨s, hs, hws⟩ := mem_image.mp hvB
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsi : s ≤ i := by have := (mem_Ico.mp hs).2; omega
      rcases mem_union.mp hu_in with huX | huA
      · obtain ⟨m, hm, hmx⟩ := mem_image.mp huX
        have hmi1 : i + 1 ≤ m := (mem_Ico.mp hm).1
        have hmq : m ≤ q := by have := (mem_Ico.mp hm).2; omega
        have w1 := walk_sub_local hwfV hwfe' (by omega : s ≤ i + 1) (by omega)
        rw [hwf_i1] at w1
        have w2 := walk_sub_local hxV hxe hmi1 hmq
        have hxm_ws : E (x m) (wf s) = true := by rw [hmx, hws]; exact huv_arc
        exact free (wf s) ((i + 1 - s) + (m - (i + 1)) + 1) (by omega) (by omega)
          ((w1.append w2).snoc (hwfV s (by omega)) hxm_ws)
      · -- u ∈ A, v = wf s ∈ B: two closed walks sum to LU ≥ q + 1!
        have w1 := walk_sub_local hwfV hwfe' (by omega : s ≤ i + 1) (by omega)
        rw [hwf_i1] at w1
        have w2 := walk_sub_local hufV hufe' (Nat.zero_le (t + 1)) (by omega)
        rw [huf0, ← hws] at w2
        have hge1 : q - (i + 1 - s) < t + 1 := by
          by_contra hle
          exact free (wf s) ((i + 1 - s) + (t + 1)) (by omega) (by omega) (w1.append w2)
        have w3 := walk_sub_local hzfV hzfe' hiq.le le_rfl
        rw [← hiP_eq, hzfq] at w3
        have w4 := walk_sub_local hwfV hwfe' (Nat.zero_le s) (by omega)
        rw [hwf0] at w4
        have w5 := walk_sub_local hufV hufe' (by omega : t + 1 ≤ LU) le_rfl
        rw [← hws, hufL] at w5
        have hge2 : q - (q - i + s) < LU - (t + 1) := by
          by_contra hle
          exact free (x i) ((q - i) + s + (LU - (t + 1))) (by omega) (by omega) ((w3.append w4).append w5)
        omega
    · -- v = x m (m ≤ i)
      rcases mem_union.mp hu_in with huX | huA
      · obtain ⟨k, hk, hkx⟩ := mem_image.mp huX
        have hki1 : i + 1 ≤ k := (mem_Ico.mp hk).1
        have hkq : k ≤ q := by have := (mem_Ico.mp hk).2; omega
        have hkm : E (x k) (x m) = true := by rw [hkx, hmx]; exact huv_arc
        have := hchord k hkq m (by omega) hkm
        omega
      · obtain ⟨k, hk, hzk⟩ := mem_image.mp huA
        have hki1 : i + 1 ≤ k := (mem_Ico.mp hk).1
        have hkq : k < q := (mem_Ico.mp hk).2
        have w1 := walk_sub_local hxV hxe hmi hiq.le
        have w2 := walk_sub_local hzfV hzfe' (by omega : i ≤ k) hkq.le
        rw [← hiP_eq] at w2
        have hzk_xm : E (zf k) (x m) = true := by rw [hzk, hmx]; exact huv_arc
        exact free (x m) ((i - m) + (k - i) + 1) (by omega) (by omega)
          ((w1.append w2).snoc (hxV m (by omega)) hzk_xm)

/-- **Pure Graph-Theoretic `q = 3` Floor (`QFree 3 + diam ≤ 3 + ¬Sat 3 → 8 ≤ V.card`):**
zero weights, ~20 lines from `outdeg_ge_two_of_dist_q_nonarc` + `card_ge_two_q_plus_two_of_common_neighbor`! -/
theorem q3_diam_addable_card_ge_eight {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V 3) (hdiam : ∀ u ∈ V, ∀ v ∈ V, v ∈ ball E V u 3)
    (hunsat : ¬BRsub.Sat 3 E V) : 8 ≤ V.card := by
  classical
  unfold BRsub.Sat at hunsat
  push Not at hunsat
  obtain ⟨b, hbV, a, haV, hab_false, ha_far⟩ := hunsat
  have hab : E a b = false := eq_false_of_ne_true hab_false
  obtain ⟨_, L, hL3, walk⟩ := mem_ball.mp (hdiam b hbV a haV)
  have hLeq : L = 3 := by
    by_contra hne
    exact ha_far (mem_ball.mpr ⟨haV, L, by omega, walk⟩)
  rw [hLeq] at walk
  obtain ⟨x, hx0, hx3, hxe⟩ := walk.toFun
  have hxV : ∀ i ≤ 3, x i ∈ V := fun i hi => by
    by_cases hi0 : i = 0
    · rw [hi0, hx0]; exact hbV
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hxe (i - 1) (by omega)).1
  have hxe' : ∀ i < 3, E (x i) (x (i + 1)) = true := fun i hi => (hxe i hi).2
  have hxinj : ∀ i ≤ 3, ∀ j ≤ 3, x i = x j → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have wc := walk_sub_local hxV hxe' hij.le hj; rw [← heq] at wc
      exact free (x i) (j - i) (by omega) (by omega) wc
    · exact hne rfl
    · have wc := walk_sub_local hxV hxe' hji.le hi; rw [heq] at wc
      exact free (x j) (i - j) (by omega) (by omega) wc
  have hchord : ∀ i ≤ 3, ∀ j ≤ 3, E (x i) (x j) = true → j = i + 1 := by
    intro i hi j hj harc
    by_contra hne
    rcases le_or_gt j i with hji | hij
    · by_cases heq : j = i
      · rw [heq] at harc; exact loopfree free (by decide) (hxV i hi) harc
      · by_cases h03 : i = 3 ∧ j = 0
        · rw [h03.1, h03.2, hx3, hx0] at harc; exact Bool.noConfusion (harc.symm.trans hab)
        · exact free (x i) (i - j + 1) (by omega) (by omega)
            (Walk.step (hxV j hj) harc (walk_sub_local hxV hxe' hji hi))
    · have w1 := walk_sub_local hxV hxe' (Nat.zero_le i) hi
      have w2 := walk_sub_local hxV hxe' hj le_rfl
      rw [hx0] at w1; rw [hx3] at w2
      exact ha_far (mem_ball.mpr ⟨haV, i + (3 - j + 1), by omega, w1.append (Walk.step (hxV j hj) harc w2)⟩)
  by_cases hK : (outN E V a ∩ inN E V b).Nonempty
  · obtain ⟨r, hrK⟩ := hK
    have hrO := (mem_inter.mp hrK).1
    have hrI := (mem_inter.mp hrK).2
    exact card_ge_two_q_plus_two_of_common_neighbor (q := 3) (by decide) free hdiam hxV hxinj hxe' hchord
      (by rwa [hx3, hx0]) (mem_outN.mp hrO).1 (hx3.symm ▸ (mem_outN.mp hrO).2) (hx0.symm ▸ (mem_inN.mp hrI).2)
  · rw [not_nonempty_iff_eq_empty] at hK
    have hdisj_OI : Disjoint (outN E V a) (inN E V b) := disjoint_iff_inter_eq_empty.mpr hK
    obtain ⟨hout2, hin2⟩ := outdeg_ge_two_of_dist_q_nonarc (by decide) free hdiam haV hbV hab ha_far
    let P := (range 4).image x
    have hPsub : P ⊆ V := fun y hy => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact hxV i (by have := mem_range.mp hi; omega)
    have hPcard : P.card = 4 := by
      rw [card_image_of_injOn (fun i hi j hj h => hxinj i (by have := mem_range.mp hi; omega)
        j (by have := mem_range.mp hj; omega) h), card_range]
    have hOsub : outN E V a ⊆ V \ P := fun y hy => by
      obtain ⟨hyV, hay⟩ := mem_outN.mp hy
      refine mem_sdiff.mpr ⟨hyV, fun hyP => ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hyP
      have hj_lt : j < 4 := mem_range.mp hj
      have := hchord 3 le_rfl j (by omega) (hx3.symm ▸ hay); omega
    have hIsub : inN E V b ⊆ V \ P := fun y hy => by
      obtain ⟨hyV, hyb⟩ := mem_inN.mp hy
      refine mem_sdiff.mpr ⟨hyV, fun hyP => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hyP
      have := hchord i (by have := mem_range.mp hi; omega) 0 (Nat.zero_le 3) (hx0.symm ▸ hyb); omega
    have hR4 : 4 ≤ (V \ P).card := by
      have hc := card_le_card (union_subset hOsub hIsub)
      rw [card_union_of_disjoint hdisj_OI] at hc; omega
    have hsplit := card_sdiff_add_card_eq_card hPsub
    omega

/-- **Pure Graph-Theoretic `q = 4` Floor (`QFree 4 + diam ≤ 4 + ¬Sat 4 → 10 ≤ V.card`):**
closes `|V| = 9` unconditionally via `no_x1_to_O`, `no_I_to_x3`, and shortest-path collision! -/
theorem q4_diam_addable_card_ge_ten {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V 4) (hdiam : ∀ u ∈ V, ∀ v ∈ V, v ∈ ball E V u 4)
    (hunsat : ¬BRsub.Sat 4 E V) : 10 ≤ V.card := by
  classical
  unfold BRsub.Sat at hunsat
  push Not at hunsat
  obtain ⟨b, hbV, a, haV, hab_false, ha_far⟩ := hunsat
  have hab : E a b = false := eq_false_of_ne_true hab_false
  obtain ⟨_, L, hL4, walk⟩ := mem_ball.mp (hdiam b hbV a haV)
  have hLeq : L = 4 := by
    by_contra hne
    exact ha_far (mem_ball.mpr ⟨haV, L, by omega, walk⟩)
  rw [hLeq] at walk
  obtain ⟨x, hx0, hx4, hxe⟩ := walk.toFun
  have hxV : ∀ i ≤ 4, x i ∈ V := fun i hi => by
    by_cases hi0 : i = 0
    · rw [hi0, hx0]; exact hbV
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hxe (i - 1) (by omega)).1
  have hxe' : ∀ i < 4, E (x i) (x (i + 1)) = true := fun i hi => (hxe i hi).2
  have hxinj : ∀ i ≤ 4, ∀ j ≤ 4, x i = x j → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have wc := walk_sub_local hxV hxe' hij.le hj; rw [← heq] at wc
      exact free (x i) (j - i) (by omega) (by omega) wc
    · exact hne rfl
    · have wc := walk_sub_local hxV hxe' hji.le hi; rw [heq] at wc
      exact free (x j) (i - j) (by omega) (by omega) wc
  have hchord : ∀ i ≤ 4, ∀ j ≤ 4, E (x i) (x j) = true → j = i + 1 := by
    intro i hi j hj harc
    by_contra hne
    rcases le_or_gt j i with hji | hij
    · by_cases heq : j = i
      · rw [heq] at harc; exact loopfree free (by decide) (hxV i hi) harc
      · by_cases h04 : i = 4 ∧ j = 0
        · rw [h04.1, h04.2, hx4, hx0] at harc; exact Bool.noConfusion (harc.symm.trans hab)
        · exact free (x i) (i - j + 1) (by omega) (by omega)
            (Walk.step (hxV j hj) harc (walk_sub_local hxV hxe' hji hi))
    · have w1 := walk_sub_local hxV hxe' (Nat.zero_le i) hi
      have w2 := walk_sub_local hxV hxe' hj le_rfl
      rw [hx0] at w1; rw [hx4] at w2
      exact ha_far (mem_ball.mpr ⟨haV, i + (4 - j + 1), by omega, w1.append (Walk.step (hxV j hj) harc w2)⟩)
  by_cases hK : (outN E V a ∩ inN E V b).Nonempty
  · obtain ⟨r, hrK⟩ := hK
    have hrO := (mem_inter.mp hrK).1
    have hrI := (mem_inter.mp hrK).2
    exact card_ge_two_q_plus_two_of_common_neighbor (q := 4) (by decide) free hdiam hxV hxinj hxe' hchord
      (by rwa [hx4, hx0]) (mem_outN.mp hrO).1 (hx4.symm ▸ (mem_outN.mp hrO).2) (hx0.symm ▸ (mem_inN.mp hrI).2)
  · rw [not_nonempty_iff_eq_empty] at hK
    have hdisj_OI : Disjoint (outN E V a) (inN E V b) := disjoint_iff_inter_eq_empty.mpr hK
    obtain ⟨hout2, hin2⟩ := outdeg_ge_two_of_dist_q_nonarc (by decide) free hdiam haV hbV hab ha_far
    let P := (range 5).image x
    let R := V \ P
    let O := outN E V a
    let I := inN E V b
    have hPsub : P ⊆ V := fun y hy => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact hxV i (by have := mem_range.mp hi; omega)
    have hPcard : P.card = 5 := by
      rw [card_image_of_injOn (fun i hi j hj h => hxinj i (by have := mem_range.mp hi; omega)
        j (by have := mem_range.mp hj; omega) h), card_range]
    have hOsub : O ⊆ R := fun y hy => by
      obtain ⟨hyV, hay⟩ := mem_outN.mp hy
      refine mem_sdiff.mpr ⟨hyV, fun hyP => ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hyP
      have hj_lt : j < 5 := mem_range.mp hj
      have := hchord 4 le_rfl j (by omega) (hx4.symm ▸ hay); omega
    have hIsub : I ⊆ R := fun y hy => by
      obtain ⟨hyV, hyb⟩ := mem_inN.mp hy
      refine mem_sdiff.mpr ⟨hyV, fun hyP => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hyP
      have := hchord i (by have := mem_range.mp hi; omega) 0 (Nat.zero_le 4) (hx0.symm ▸ hyb); omega
    have hsplit : R.card + P.card = V.card := card_sdiff_add_card_eq_card hPsub
    by_contra hlt10
    have hO2_ge : 2 ≤ O.card := hout2
    have hI2_ge : 2 ≤ I.card := hin2
    have hOI_le : O.card + I.card ≤ R.card := by
      have hc := card_le_card (union_subset hOsub hIsub)
      rw [card_union_of_disjoint hdisj_OI] at hc
      exact hc
    have hR4 : R.card = 4 := by omega
    have hO2 : O.card = 2 := by omega
    have hI2 : I.card = 2 := by omega
    have hReq : O ∪ I = R := eq_of_subset_of_card_le (union_subset hOsub hIsub)
      (by rw [card_union_of_disjoint hdisj_OI, hO2, hI2, hR4])
    -- Key distance facts: dist(u, a) = 4 for u ∈ O; dist(b, v) = 4 for v ∈ I
    have hdist_Oa : ∀ u ∈ O, ∀ L, 1 ≤ L → L < 4 → ¬Walk E V u a L := fun u hu L h1 hlt w =>
      free a (L + 1) (by omega) (by omega) (Walk.step (mem_outN.mp hu).1 (mem_outN.mp hu).2 w)
    have hdist_bI : ∀ v ∈ I, ∀ L, 1 ≤ L → L < 4 → ¬Walk E V b v L := fun v hv L h1 hlt w =>
      free v (L + 1) (by omega) (by omega) (Walk.step hbV (mem_inN.mp hv).2 w)
    -- Step 1: no_x1_to_O: ∀ u ∈ O, E (x 1) u = false
    have hno_x1_O : ∀ u ∈ O, E (x 1) u = false := by
      intro u huO
      cases hx1u : E (x 1) u
      · rfl
      · exfalso
        have huV : u ∈ V := (mem_outN.mp huO).1
        obtain ⟨_, Lw, hLw4, wu⟩ := mem_ball.mp (hdiam u huV a haV)
        have hLw_eq : Lw = 4 := by
          by_contra hne
          cases wu with
          | refl => exact loopfree free (by decide) haV (mem_outN.mp huO).2
          | @step _ z _ k' hzV huz wr => exact hdist_Oa u huO (k' + 1) (by omega) (by omega) (Walk.step hzV huz wr)
        rw [hLw_eq] at wu
        cases wu with
        | @step _ y _ k hyV huy wy =>
          have hdy_eq3 : ∀ L, L < 3 → ¬Walk E V y a L := fun L hlt w =>
            hdist_Oa u huO (L + 1) (by omega) (by omega) (Walk.step hyV huy w)
          by_cases hyP : y ∈ P
          · obtain ⟨m, hm, hmy⟩ := mem_image.mp hyP
            have hm4 : m ≤ 4 := by have := mem_range.mp hm; omega
            have hm_cases : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
            rcases hm_cases with rfl | rfl | hm2
            · rw [hx0] at hmy
              exact disjoint_left.mp hdisj_OI huO (mem_inN.mpr ⟨huV, hmy.symm ▸ huy⟩)
            · exact digonfree free (by decide) (hxV 1 (by decide)) huV hx1u (hmy.symm ▸ huy)
            · have wtail := walk_sub_local hxV hxe' hm4 le_rfl
              rw [hmy, hx4] at wtail
              exact hdy_eq3 (4 - m) (by omega) wtail
          · have hyR : y ∈ O ∪ I := hReq.symm ▸ mem_sdiff.mpr ⟨hyV, hyP⟩
            rcases mem_union.mp hyR with hyO | hyI
            · exact hdist_Oa y hyO 3 (by decide) (by decide) wy
            · have w3 : Walk E V b y 3 :=
                Walk.step (hxV 1 (by decide)) (hx0 ▸ hxe' 0 (by decide))
                  (Walk.step huV hx1u (Walk.step hyV huy (Walk.refl y)))
              exact hdist_bI y hyI 3 (by decide) (by decide) w3
    -- Step 2: no_I_to_x3: ∀ v ∈ I, E v (x 3) = false
    have hno_I_x3 : ∀ v ∈ I, E v (x 3) = false := by
      intro v hvI
      cases hvx3 : E v (x 3)
      · rfl
      · exfalso
        have hvV : v ∈ V := (mem_inN.mp hvI).1
        obtain ⟨_, Lw, hLw4, wv⟩ := mem_ball.mp (hdiam b hbV v hvV)
        have hLw_eq : Lw = 4 := by
          by_contra hne
          cases wv with
          | refl => exact loopfree free (by decide) hbV (mem_inN.mp hvI).2
          | @step _ z _ k' hzV hbz wr => exact hdist_bI v hvI (k' + 1) (by omega) (by omega) (Walk.step hzV hbz wr)
        rw [hLw_eq] at wv
        obtain ⟨y, wby, _, hyv⟩ := wv.unsnoc
        have hyV : y ∈ V := walk_end_mem (by decide) wby
        have hby_ge3 : ∀ L, L < 3 → ¬Walk E V b y L := fun L hlt w =>
          hdist_bI v hvI (L + 1) (by omega) (by omega) (w.snoc hvV hyv)
        by_cases hyP : y ∈ P
        · obtain ⟨m, hm, hmy⟩ := mem_image.mp hyP
          have hm4 : m ≤ 4 := by have := mem_range.mp hm; omega
          have hm_cases : m ≤ 2 ∨ m = 3 ∨ m = 4 := by omega
          rcases hm_cases with hm2 | rfl | rfl
          · have wpref := walk_sub_local hxV hxe' (Nat.zero_le m) (by omega)
            rw [hx0, hmy] at wpref
            exact hby_ge3 m (by omega) wpref
          · exact digonfree free (by decide) hvV (hxV 3 (by decide)) hvx3 (hmy.symm ▸ hyv)
          · rw [hx4] at hmy
            exact disjoint_left.mp hdisj_OI (mem_outN.mpr ⟨hvV, hmy.symm ▸ hyv⟩) hvI
        · have hyR : y ∈ O ∪ I := hReq.symm ▸ mem_sdiff.mpr ⟨hyV, hyP⟩
          rcases mem_union.mp hyR with hyO | hyI
          · have w3 : Walk E V y a 3 :=
              Walk.step hvV hyv (Walk.step (hxV 3 (by decide)) hvx3
                (Walk.step haV (hx4 ▸ hxe' 3 (by decide)) (Walk.refl a)))
            exact hdist_Oa y hyO 3 (by decide) (by decide) w3
          · exact hdist_bI y hyI 3 (by decide) (by decide) wby
    -- Step 3: For every v ∈ I, ∃ i ∈ {2, 3}, Walk E V (x i) v (4 - i)
    have hI_entry : ∀ v ∈ I, ∃ i, (i = 2 ∨ i = 3) ∧ Walk E V (x i) v (4 - i) := by
      intro v hvI
      have hvV : v ∈ V := (mem_inN.mp hvI).1
      obtain ⟨_, Lw, hLw4, wv⟩ := mem_ball.mp (hdiam b hbV v hvV)
      have hLw_eq : Lw = 4 := by
        by_contra hne
        cases wv with
        | refl => exact loopfree free (by decide) hbV (mem_inN.mp hvI).2
        | @step _ z _ k' hzV hbz wr => exact hdist_bI v hvI (k' + 1) (by omega) (by omega) (Walk.step hzV hbz wr)
      rw [hLw_eq] at wv
      obtain ⟨zf, hzf0, hzf4, hzfe⟩ := wv.toFun
      have hzfV : ∀ k ≤ 4, zf k ∈ V := fun k hk => by
        by_cases hk0 : k = 0
        · rw [hk0, hzf0]; exact hbV
        · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (hzfe (k - 1) (by omega)).1
      have hzfe' : ∀ k < 4, E (zf k) (zf (k + 1)) = true := fun k hk => (hzfe k hk).2
      have hzf_inj : ∀ s ≤ 4, ∀ t ≤ 4, zf s = zf t → s = t := by
        intro s hs t ht heq
        by_contra hne
        rcases lt_trichotomy s t with hst | rfl | hts
        · have wc := walk_sub_local hzfV hzfe' hst.le ht; rw [← heq] at wc
          exact free (zf s) (t - s) (by omega) (by omega) wc
        · exact hne rfl
        · have wc := walk_sub_local hzfV hzfe' hts.le hs; rw [heq] at wc
          exact free (zf t) (s - t) (by omega) (by omega) wc
      have hzf_notI : ∀ k, 1 ≤ k → k < 4 → zf k ∉ I := fun k hk1 hk4 hkI => by
        have wp := walk_sub_local hzfV hzfe' (Nat.zero_le k) hk4.le
        rw [hzf0] at wp
        exact hdist_bI (zf k) hkI k hk1 hk4 wp
      -- Since |O| = 2 < 3 = |{1, 2, 3}|, some k ∈ {1, 2, 3} has zf k ∈ P!
      have hhitP : ∃ k ∈ Ico 1 4, zf k ∈ P := by
        by_contra hno
        push Not at hno
        have hsub : (Ico 1 4).image zf ⊆ O := by
          intro y hy
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
          have hk1 := (mem_Ico.mp hk).1; have hk4 := (mem_Ico.mp hk).2
          have hyR : zf k ∈ O ∪ I := hReq.symm ▸ mem_sdiff.mpr ⟨hzfV k hk4.le, hno k hk⟩
          exact (mem_union.mp hyR).resolve_right (hzf_notI k hk1 hk4)
        have hc := card_le_card hsub
        rw [card_image_of_injOn (fun s hs t ht h => hzf_inj s (mem_Ico.mp hs).2.le t (mem_Ico.mp ht).2.le h),
            Nat.card_Ico, hO2] at hc
        omega
      let SZ := (Ico 1 4).filter (fun k => zf k ∈ P)
      obtain ⟨k, hk_mem, hk_max⟩ := SZ.exists_max_image id (by obtain ⟨c, hc1, hc2⟩ := hhitP; exact ⟨c, mem_filter.mpr ⟨hc1, hc2⟩⟩)
      have hk1 : 1 ≤ k := (mem_Ico.mp (mem_filter.mp hk_mem).1).1
      have hk4 : k < 4 := (mem_Ico.mp (mem_filter.mp hk_mem).1).2
      obtain ⟨iP, hiP_rng, hiP_eq⟩ := mem_image.mp (mem_filter.mp hk_mem).2
      have hiP4 : iP ≤ 4 := by have := mem_range.mp hiP_rng; omega
      have hki : k = iP := by
        have h1 : k ≤ iP := by
          by_contra hlt
          have w1 := walk_sub_local hxV hxe' (Nat.zero_le iP) hiP4
          have w2 := walk_sub_local hzfV hzfe' hk4.le le_rfl
          rw [← hiP_eq, hzf4] at w2; rw [hx0] at w1
          exact hdist_bI v hvI (iP + (4 - k)) (by omega) (by omega) (w1.append w2)
        have h2 : iP ≤ k := by
          by_contra hlt
          have w1 := walk_sub_local hzfV hzfe' (Nat.zero_le k) hk4.le
          rw [hzf0, ← hiP_eq] at w1
          have w2 := walk_sub_local hxV hxe' hiP4 le_rfl
          rw [hx4] at w2
          exact ha_far (mem_ball.mpr ⟨haV, k + (4 - iP), by omega, w1.append w2⟩)
        omega
      rw [← hki] at hiP_eq
      have hk_ne1 : k ≠ 1 := by
        intro h1
        rw [h1] at hiP_eq
        have hz2_notP : zf 2 ∉ P := fun hP2 => by
          have hle := hk_max 2 (mem_filter.mpr ⟨mem_Ico.mpr ⟨by decide, by decide⟩, hP2⟩)
          dsimp only [id] at hle; omega
        have hz2O : zf 2 ∈ O :=
          (mem_union.mp (hReq.symm ▸ mem_sdiff.mpr ⟨hzfV 2 (by decide), hz2_notP⟩)).resolve_right
            (hzf_notI 2 (by decide) (by decide))
        have hx1z2 : E (x 1) (zf 2) = true := hiP_eq.symm ▸ hzfe' 1 (by decide)
        exact Bool.noConfusion (hx1z2.symm.trans (hno_x1_O (zf 2) hz2O))
      have wtail := walk_sub_local hzfV hzfe' hk4.le le_rfl
      rw [← hiP_eq, hzf4] at wtail
      exact ⟨k, by omega, wtail⟩
    -- Step 4: For every v ∈ I, ∃ d ≤ 2, Walk E V v a d!
    have hI_short_a : ∀ v ∈ I, ∃ d ≤ 2, Walk E V v a d := by
      intro v hvI
      have hvV : v ∈ V := (mem_inN.mp hvI).1
      obtain ⟨i₀, hi₀_cases, wiv⟩ := hI_entry v hvI
      obtain ⟨_, d, hd4, wva⟩ := mem_ball.mp (hdiam v hvV a haV)
      -- Pick a shortest walk by replacing with minimum length via well-ordering
      have hex_min : ∃ d₀, d₀ ≤ 4 ∧ Walk E V v a d₀ ∧ ∀ d', d' < d₀ → ¬Walk E V v a d' := by
        let S := (range 5).filter (fun len => Nonempty (Walk E V v a len))
        obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := S.exists_min_image id ⟨d, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨wva⟩⟩⟩
        obtain ⟨hd₀_rng, ⟨w₀⟩⟩ := mem_filter.mp hd₀_mem
        have hd₀_le4 : d₀ ≤ 4 := by have := mem_range.mp hd₀_rng; omega
        exact ⟨d₀, hd₀_le4, w₀, fun d' hlt w' => by
          have hge := hd₀_min d' (mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨w'⟩⟩)
          dsimp only [id] at hge; omega⟩
      obtain ⟨d₀, hd₀4, w₀, hmin⟩ := hex_min
      obtain ⟨wf, hwf0, hwfd, hwfe⟩ := w₀.toFun
      have hwfV : ∀ k ≤ d₀, wf k ∈ V := fun k hk => by
        by_cases hk0 : k = 0
        · rw [hk0, hwf0]; exact hvV
        · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (hwfe (k - 1) (by omega)).1
      have hwfe' : ∀ k < d₀, E (wf k) (wf (k + 1)) = true := fun k hk => (hwfe k hk).2
      have hwf_inj : ∀ s ≤ d₀, ∀ t ≤ d₀, wf s = wf t → s = t := by
        intro s hs t ht heq
        by_contra hne
        rcases lt_trichotomy s t with hst | rfl | hts
        · have wc := walk_sub_local hwfV hwfe' hst.le ht; rw [← heq] at wc
          exact free (wf s) (t - s) (by omega) (by omega) wc
        · exact hne rfl
        · have wc := walk_sub_local hwfV hwfe' hts.le hs; rw [heq] at wc
          exact free (wf t) (s - t) (by omega) (by omega) wc
      have hwf_notO : ∀ k, 1 ≤ k → k < d₀ → wf k ∉ O := fun k hk1 hkd hkO => by
        have wt := walk_sub_local hwfV hwfe' hkd.le le_rfl
        rw [hwfd] at wt
        exact hdist_Oa (wf k) hkO (d₀ - k) (by omega) (by omega) wt
      -- Prove NO internal vertex wf k (1 ≤ k < d₀) lies in P!
      have hwf_notP : ∀ k, 1 ≤ k → k < d₀ → wf k ∉ P := by
        by_contra hex
        push Not at hex
        let SP := (Ico 1 d₀).filter (fun k => wf k ∈ P)
        obtain ⟨k, hk_mem, hk_min⟩ := SP.exists_min_image id (by
          obtain ⟨c, hc1, hcd, hcP⟩ := hex
          exact ⟨c, mem_filter.mpr ⟨mem_Ico.mpr ⟨hc1, hcd⟩, hcP⟩⟩)
        have hk1 : 1 ≤ k := (mem_Ico.mp (mem_filter.mp hk_mem).1).1
        have hkd : k < d₀ := (mem_Ico.mp (mem_filter.mp hk_mem).1).2
        obtain ⟨m, hm_rng, hmx⟩ := mem_image.mp (mem_filter.mp hk_mem).2
        have hm4 : m ≤ 4 := by have := mem_range.mp hm_rng; omega
        have hm_ne4 : m ≠ 4 := fun h4 => by
          have := hwf_inj k hkd.le d₀ le_rfl (hmx.symm.trans (h4 ▸ hx4) |>.trans hwfd.symm)
          omega
        have hm_ne0 : m ≠ 0 := fun h0 => by
          have wt := walk_sub_local hwfV hwfe' hkd.le le_rfl
          rw [← hmx, h0, hx0, hwfd] at wt
          exact ha_far (mem_ball.mpr ⟨haV, d₀ - k, by omega, wt⟩)
        have hm_ne3 : m ≠ 3 := fun h3 => by
          have hprev_arc : E (wf (k - 1)) (x 3) = true := by
            rw [h3] at hmx
            simpa only [Nat.sub_add_cancel hk1, hmx] using hwfe' (k - 1) (by omega)
          have hprevI : wf (k - 1) ∈ I := by
            by_cases hk_eq1 : k = 1
            · rw [hk_eq1]; simpa only [Nat.sub_self, hwf0] using hvI
            · have hprev_notP : wf (k - 1) ∉ P := fun hP' => by
                have hge := hk_min (k - 1) (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hP'⟩)
                dsimp only [id] at hge; omega
              exact (mem_union.mp (hReq.symm ▸ mem_sdiff.mpr ⟨hwfV (k - 1) (by omega), hprev_notP⟩)).resolve_left
                (hwf_notO (k - 1) (by omega) (by omega))
          exact Bool.noConfusion (hprev_arc.symm.trans (hno_I_x3 (wf (k - 1)) hprevI))
        -- Now m ∈ {1, 2}! By optimality of w₀, d₀ ≤ k + (4 - m) and k ≤ m (since d₀ ≤ 4)!
        have hkm : k ≤ m := by
          have hopt : d₀ ≤ k + (4 - m) := by
            by_contra hlt
            have wp := walk_sub_local hwfV hwfe' (Nat.zero_le k) hkd.le
            rw [hwf0, ← hmx] at wp
            have wt := walk_sub_local hxV hxe' hm4 le_rfl
            rw [hx4] at wt
            exact hmin (k + (4 - m)) (by omega) (wp.append wt)
          have htail_ge : 4 - m ≤ d₀ - k := by
            by_contra hlt
            have w1 := walk_sub_local hxV hxe' (Nat.zero_le m) hm4
            have w2 := walk_sub_local hwfV hwfe' hkd.le le_rfl
            rw [hx0] at w1; rw [← hmx, hwfd] at w2
            exact ha_far (mem_ball.mpr ⟨haV, m + (d₀ - k), by omega, w1.append w2⟩)
          omega
        -- Closed walk x m →^{i₀ - m} x i₀ →^{4 - i₀} v →^k x m has length 4 - m + k ≤ 4!
        have w1 := walk_sub_local hxV hxe' (by omega : m ≤ i₀) (by omega)
        have w3 := walk_sub_local hwfV hwfe' (Nat.zero_le k) hkd.le
        rw [hwf0, ← hmx] at w3
        exact free (x m) ((i₀ - m) + (4 - i₀) + k) (by omega) (by omega) ((w1.append wiv).append w3)
      -- All vertices wf 0, ..., wf (d₀ - 1) lie in I, so d₀ ≤ |I| = 2!
      have hd0_le2 : d₀ ≤ 2 := by
        have hsub : (range d₀).image wf ⊆ I := by
          intro y hy
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
          have hkd : k < d₀ := mem_range.mp hk
          by_cases hk0 : k = 0
          · rw [hk0, hwf0]; exact hvI
          · exact (mem_union.mp (hReq.symm ▸ mem_sdiff.mpr ⟨hwfV k hkd.le, hwf_notP k (by omega) hkd⟩)).resolve_left
              (hwf_notO k (by omega) hkd)
        have hc := card_le_card hsub
        rw [card_image_of_injOn (fun s hs t ht h => hwf_inj s (mem_range.mp hs).le t (mem_range.mp ht).le h),
            card_range, hI2] at hc
        exact hc
      exact ⟨d₀, hd0_le2, w₀⟩
    -- Step 5: Shortest walk Q from a to b (length L_Q ∈ {3, 4}, internal vertices in R = O ⊔ I) collides with hI_short_a!
    obtain ⟨_, LQ0, hLQ4, wQ0⟩ := mem_ball.mp (hdiam a haV b hbV)
    have hex_Q : ∃ LQ, LQ ≤ 4 ∧ Walk E V a b LQ ∧ ∀ L', L' < LQ → ¬Walk E V a b L' := by
      let SQ := (range 5).filter (fun len => Nonempty (Walk E V a b len))
      obtain ⟨LQ, hLQ_mem, hLQ_min⟩ := SQ.exists_min_image id ⟨LQ0, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨wQ0⟩⟩⟩
      obtain ⟨hLQ_rng, ⟨wQ⟩⟩ := mem_filter.mp hLQ_mem
      have hLQ_le4' : LQ ≤ 4 := by have := mem_range.mp hLQ_rng; omega
      exact ⟨LQ, hLQ_le4', wQ, fun L' hlt w' => by
        have hge := hLQ_min L' (mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨w'⟩⟩)
        dsimp only [id] at hge; omega⟩
    obtain ⟨LQ, hLQ_le4, wQ, hQmin⟩ := hex_Q
    have hLQ_ge3 : 3 ≤ LQ := by
      cases wQ with
      | refl => exact (ha_far (mem_ball.mpr ⟨hbV, 0, by decide, Walk.refl _⟩)).elim
      | @step _ u _ k huV hau rest =>
        cases rest with
        | refl => exact Bool.noConfusion (hau.symm.trans hab)
        | @step _ y _ k' hyV huy rest2 =>
          cases rest2 with
          | refl => exact (disjoint_left.mp hdisj_OI (mem_outN.mpr ⟨huV, hau⟩) (mem_inN.mpr ⟨huV, huy⟩)).elim
          | step _ _ _ => omega
    rcases (show LQ = 3 ∨ LQ = 4 by omega) with rfl | rfl
    · cases wQ with
      | @step _ u _ _ huV hau w1 =>
        cases w1 with
        | @step _ v _ _ hvV huv w2 =>
          cases w2 with
          | @step _ _ _ _ _ hvb w3 =>
            cases w3
            have hvI : v ∈ I := mem_inN.mpr ⟨hvV, hvb⟩
            obtain ⟨d, hd2, wva⟩ := hI_short_a v hvI
            exact free a (d + 2) (by omega) (by omega)
              (Walk.step huV hau (Walk.step hvV huv wva))
    · cases wQ with
      | @step _ u _ _ huV hau w1 =>
        cases w1 with
        | @step _ z _ _ hzV huz w2 =>
          cases w2 with
          | @step _ v _ _ hvV hzv w3 =>
            cases w3 with
            | @step _ _ _ _ _ hvb w4 =>
              cases w4
              have hz_notP : z ∉ P := by
                intro hzP
                obtain ⟨m, hm, hmz⟩ := mem_image.mp hzP
                have hm4 : m ≤ 4 := by have := mem_range.mp hm; omega
                have hge3 : 3 ≤ m := by
                  by_contra hlt
                  have wp := walk_sub_local hxV hxe' (Nat.zero_le m) hm4
                  rw [hx0, hmz] at wp
                  exact free b (m + 2) (by omega) (by omega) (wp.append (Walk.step hvV hzv (Walk.step hbV hvb (Walk.refl b))))
                have hle1 : m ≤ 1 := by
                  by_contra hgt
                  have wt := walk_sub_local hxV hxe' hm4 le_rfl
                  rw [hmz, hx4] at wt
                  exact free a ((4 - m) + 2) (by omega) (by omega) (Walk.step huV hau (Walk.step hzV huz wt))
                omega
              have hzR : z ∈ O ∪ I := hReq.symm ▸ mem_sdiff.mpr ⟨hzV, hz_notP⟩
              rcases mem_union.mp hzR with hzO | hzI
              · exact hQmin 3 (by decide) (Walk.step hzV (mem_outN.mp hzO).2 (Walk.step hvV hzv (Walk.step hbV hvb (Walk.refl b))))
              · exact hQmin 3 (by decide) (Walk.step huV hau (Walk.step hzV huz (Walk.step hbV (mem_inN.mp hzI).2 (Walk.refl b))))

/-- **Upgraded `exact_parent` Order Floor at `q = 3` (`10 ≤ X.V.card`!) and `q = 4` (`13 ≤ X.V.card`!):**
combines Module #27's `(X.V.card : ZMod q) = 1` with `q3_diam_addable_card_ge_eight` and
`q4_diam_addable_card_ge_ten`! -/
theorem exact_parent_q3_q4_order_jump {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 2 ≤ q) (small : SmallerSmallRow q X.V.card)
    {F B} (step : SharedArcBarrier.Boundary X F B)
    (least : ∀ M, SharedArcBarrier.Boundary X F M →
      (SharedArcBarrier.targets X.D X.V F B).card ≤ (SharedArcBarrier.targets X.D X.V F M).card)
    {H : Matrix X.V X.V ℝ}
    (inv : FiniteCutInverse.CommonInverse (realMatrix q (FirstPacketBarrier.graph X.D (insert B F)) X.V) H)
    (charge : ∀ a b : X.V, (a : ℕ) ∈ B → (b : ℕ) ∈ B → X.D a b = true →
      FirstPacketBarrier.graph X.D F a b = false → 1 ≤ (q : ℝ) * H b a)
    (a b : X.V) (ab : (a : ℕ) ∈ B) (bb : (b : ℕ) ∈ B) (ed : X.D a b = true)
    (off : FirstPacketBarrier.graph X.D F a b = false) (threshold : (q : ℝ) * H b a = 1) :
    (q = 2 → False) ∧ (q = 3 → 10 ≤ X.V.card) ∧ (q = 4 → 13 ≤ X.V.card) := by
  obtain ⟨_, _, ⟨w, _, hpos, hwm, _, hrows, _⟩, hdiam, hunsat, _, _⟩ :=
    exact_parent X hq small step least inv charge a b ab bb ed off threshold
  have hmod : (X.V.card : ZMod q) = 1 := flat_unit_card_mod_q hwm hrows
  have hmod_nat : X.V.card % q = 1 := by
    have : Fact (1 < q) := ⟨by omega⟩
    have h1 := congrArg ZMod.val hmod
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hfreeE : QFree (FirstPacketBarrier.graph X.D F) X.V q := PrivateArcEndpoints.graph_free X F
  refine ⟨fun hq2 => ?_, fun hq3 => ?_, fun hq4 => ?_⟩
  · exact exact_parent_q2_false hq2 X small step least inv charge a b ab bb ed off threshold
  · cases hq3
    have hge8 := q3_diam_addable_card_ge_eight hfreeE hdiam hunsat
    omega
  · cases hq4
    have hge10 := q4_diam_addable_card_ge_ten hfreeE hdiam hunsat
    omega

end DiamAddableFloors

/-! ### 5. `M_inf` Asymptotic `SmallRow` Reductions (`ALL P ≥ 3` and `ALL d ≥ 3`) -/

section MinfReductions

/-- **`M_inf` Asymptotic `SmallRow` Reduction for `q = 3` `P`-Petal Flowers (`ALL P ≥ 3`!):**
any nonnegative `P`-free integer certificate `(vA, vB, vW)` with positive total `S = vA + vB + ∑_W vW`
satisfying `M_3 @ v ≤ 3 * S` immediately proves `SmallRow 3 E V` for **EVERY `P ≥ 3`**! -/
theorem smallRow_of_petal_minf_cert {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}
    (O : BalancedOffsetOrbit 3 P 2 2 0 E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    (vA vB : ℕ) (vW : ℕ → ℕ)
    (hSpos : 0 < vA + vB + ∑ u ∈ W, vW u)
    (hRowA : vA + 3 * vB + 9 * (∑ u ∈ W, if E (f 0 0) u = true then vW u else 0) ≤
      3 * (vA + vB + ∑ u ∈ W, vW u))
    (hRowB : 9 * vA + vB + 9 * (∑ u ∈ W, if E (f 0 1) u = true then vW u else 0) ≤
      3 * (vA + vB + ∑ u ∈ W, vW u))
    (hRowW : ∀ u ∈ W,
      3 * vW u + 9 * ((if E u (f 0 0) = true then vA else 0) + (if E u (f 0 1) = true then vB else 0)) +
      9 * (∑ z ∈ W, if E u z = true then vW z else 0) ≤
      3 * (vA + vB + ∑ z ∈ W, vW z)) :
    WeightedSD.SmallRow 3 E V := by
  classical
  have hP3 : 3 ≤ P := O.hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  let S : ℕ := vA + vB + ∑ u ∈ W, vW u
  have hSposR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
  -- Build exact RealDual on E^rev? Wait: SmallRow is directly witnessed by RealDual on E^rev,
  -- OR even simpler: verify that `SmallRow 3 E V` holds by checking `realRow` against any primal?
  -- Note: `v` here is a ROW-SUM certificate (`M_3 @ v ≤ 3 S`, i.e., `row q E V w ≤ 1` for ALL vertices!),
  -- which IS `RealDual 3 E^rev V 1 w`!
  let w : ℕ → ℝ := fun x =>
    if x ∈ W then (vW x : ℝ) / (S : ℝ)
    else if ∃ t < P, x = f t 0 then (vA : ℝ) / ((P : ℝ) * (S : ℝ))
    else if ∃ t < P, x = f t 1 then (vB : ℝ) / ((P : ℝ) * (S : ℝ))
    else 0
  have hw_f0 : ∀ t < P, w (f t 0) = (vA : ℝ) / ((P : ℝ) * (S : ℝ)) := fun t ht => by
    dsimp only [w]
    have h1 : f t 0 ∉ W := O.f_not_W ht (by omega)
    have h2 : ∃ s < P, f t 0 = f s 0 := ⟨t, ht, rfl⟩
    simp only [h1, h2, ite_false, ite_true]
  have hw_f1 : ∀ t < P, w (f t 1) = (vB : ℝ) / ((P : ℝ) * (S : ℝ)) := fun t ht => by
    dsimp only [w]
    have h1 : f t 1 ∉ W := O.f_not_W ht (by omega)
    have hnot0 : ¬∃ s < P, f t 1 = f s 0 := by
      rintro ⟨s, hs, h⟩
      have := (O.f_inj ht hs (by omega) (by omega) h).2; omega
    have h2 : ∃ s < P, f t 1 = f s 1 := ⟨t, ht, rfl⟩
    simp only [h1, hnot0, h2, ite_false, ite_true]
  have hw_W : ∀ u ∈ W, w u = (vW u : ℝ) / (S : ℝ) := fun u hu => by dsimp only [w]; simp only [hu, ite_true]
  have hw_nn : ∀ x ∈ V, 0 ≤ w x := fun x _ => by dsimp only [w]; split_ifs <;> positivity
  have hw_mass : realMass V w = 1 := by
    have hsplit : realMass V w = (∑ t ∈ range P, (w (f t 0) + w (f t 1))) + realMass W w := by
      unfold realMass
      rw [← O.cover, sum_union (disjoint_left.mpr fun z hz hzW => by
        obtain ⟨t, ht, hzt⟩ := mem_biUnion.mp hz
        exact disjoint_left.mp (O.disjW t (mem_range.mp ht)) hzt hzW)]
      congr 1
      rw [sum_biUnion fun t₁ ht₁ t₂ ht₂ hne => O.disj t₁ (mem_range.mp ht₁) t₂ (mem_range.mp ht₂) hne]
      refine sum_congr rfl fun t ht => ?_
      have hB : B t = {f t 0, f t 1} := by
        ext z
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hz
          obtain ⟨i, hi, rfl⟩ := (O.chain t (mem_range.mp ht)).index hz
          rw [O.card t (mem_range.mp ht)] at hi
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rintro (rfl | rfl)
          · exact O.f_mem (mem_range.mp ht) (by omega)
          · exact O.f_mem (mem_range.mp ht) (by omega)
      have hne01 : f t 0 ≠ f t 1 := fun h => by
        have := (O.f_inj (mem_range.mp ht) (mem_range.mp ht) (by omega) (by omega) h).2; omega
      rw [hB, sum_pair hne01]
    have hcore : ∑ t ∈ range P, (w (f t 0) + w (f t 1)) = ((vA : ℝ) + (vB : ℝ)) / (S : ℝ) := by
      rw [sum_congr rfl fun t ht => by rw [hw_f0 t (mem_range.mp ht), hw_f1 t (mem_range.mp ht)]]
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
    have hWsum : realMass W w = ((∑ u ∈ W, vW u : ℕ) : ℝ) / (S : ℝ) := by
      unfold realMass
      rw [sum_congr rfl fun u hu => hw_W u hu, ← sum_div, Nat.cast_sum]
    rw [hsplit, hcore, hWsum]
    have hSeq : (S : ℝ) = (vA : ℝ) + (vB : ℝ) + ((∑ u ∈ W, vW u : ℕ) : ℝ) := by
      dsimp only [S]; push_cast; rfl
    rw [← add_div, ← hSeq, div_self hSposR.ne']
  -- Prove RealDual 3 E^rev V 1 w, i.e., ∀ x ∈ V, realRow 3 E V w x ≤ 1
  have hrow_le1 : ∀ x ∈ V, realRow 3 E V w x ≤ 1 := by
    have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
    have h1P : (1 : ℝ) / (P : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hP3R
    have hPm1 : ((P : ℝ) - 1) / (P : ℝ) ≤ 1 := by
      rw [div_le_one hPpos]; linarith
    have hout_split : ∀ x, realOutW E V w x =
        (∑ t ∈ range P, ((if E x (f t 0) = true then w (f t 0) else 0) +
                         (if E x (f t 1) = true then w (f t 1) else 0))) + realOutW E W w x := by
      intro x
      unfold realOutW
      rw [← O.cover, sum_union (disjoint_left.mpr fun z hz hzW => by
        obtain ⟨t, ht, hzt⟩ := mem_biUnion.mp hz
        exact disjoint_left.mp (O.disjW t (mem_range.mp ht)) hzt hzW)]
      congr 1
      rw [sum_biUnion fun t₁ ht₁ t₂ ht₂ hne => O.disj t₁ (mem_range.mp ht₁) t₂ (mem_range.mp ht₂) hne]
      refine sum_congr rfl fun t ht => ?_
      have hB : B t = {f t 0, f t 1} := by
        ext z; simp only [mem_insert, mem_singleton]
        constructor
        · intro hz
          obtain ⟨i, hi, rfl⟩ := (O.chain t (mem_range.mp ht)).index hz
          rw [O.card t (mem_range.mp ht)] at hi
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rintro (rfl | rfl) <;> exact O.f_mem (mem_range.mp ht) (by omega)
      have hne01 : f t 0 ≠ f t 1 := fun h => by
        have := (O.f_inj (mem_range.mp ht) (mem_range.mp ht) (by omega) (by omega) h).2; omega
      rw [hB, sum_pair hne01]
    intro x hxV
    rcases O.mem_V_cases hxV with ⟨t, ht, i, hi, rfl⟩ | hxW
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · -- Row f t 0
        unfold realRow
        rw [hw_f0 t ht, hout_split (f t 0)]
        have hcore : ∑ s ∈ range P, ((if E (f t 0) (f s 0) = true then w (f s 0) else 0) +
            (if E (f t 0) (f s 1) = true then w (f s 1) else 0)) = (vB : ℝ) / ((P : ℝ) * (S : ℝ)) := by
          rw [← add_sum_erase (range P) _ (mem_range.mpr ht)]
          have hself0 : E (f t 0) (f t 0) = false := eq_false_of_ne_true (loopfree free (by decide) (O.f_mem_V ht (by omega)))
          have hself1 : E (f t 0) (f t 1) = true :=
            ((O.chain t ht).edge 0 (by rw [O.card t ht]; omega) 1 (by rw [O.card t ht]; omega)).mpr rfl
          have hrest : ∑ s ∈ (range P).erase t, ((if E (f t 0) (f s 0) = true then w (f s 0) else 0) +
              (if E (f t 0) (f s 1) = true then w (f s 1) else 0)) = 0 := by
            refine sum_eq_zero fun s hs => ?_
            have hst : s ≠ t := (mem_erase.mp hs).1
            have hsP : s < P := mem_range.mp (mem_of_mem_erase hs)
            have h0 : E (f t 0) (f s 0) = false := by
              cases h : E (f t 0) (f s 0); · rfl
              · exfalso; have := O.offset_cross_arc_bound free ht hsP (Ne.symm hst) (by omega) (by omega) h; omega
            have h1 : E (f t 0) (f s 1) = false := by
              cases h : E (f t 0) (f s 1); · rfl
              · exfalso; have := O.offset_cross_arc_bound free ht hsP (Ne.symm hst) (by omega) (by omega) h; omega
            simp [h0, h1]
          rw [hrest, add_zero, hself0, hself1, hw_f1 t ht]; simp
        have hWpart : realOutW E W w (f t 0) =
            ((∑ u ∈ W, if E (f 0 0) u = true then vW u else 0 : ℕ) : ℝ) / (S : ℝ) := by
          unfold realOutW
          rw [Nat.cast_sum, sum_div]
          refine sum_congr rfl fun u hu => ?_
          rw [O.outW t ht 0 (by omega) u hu, hw_W u hu]
          split_ifs <;> simp
        rw [hcore, hWpart, Nat.cast_ofNat]
        have hA_le : (vA : ℝ) / ((P : ℝ) * (S : ℝ)) ≤ (vA : ℝ) / (3 * (S : ℝ)) := by
          have : (vA : ℝ) / (P : ℝ) / (S : ℝ) ≤ (vA : ℝ) / 3 / (S : ℝ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg vA) (by norm_num) hP3R) hSposR.le
          simpa [div_div] using this
        have hB_le : 3 * ((vB : ℝ) / ((P : ℝ) * (S : ℝ))) ≤ 3 * ((vB : ℝ) / (3 * (S : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have : (vB : ℝ) / (P : ℝ) / (S : ℝ) ≤ (vB : ℝ) / 3 / (S : ℝ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg vB) (by norm_num) hP3R) hSposR.le
          simpa [div_div] using this
        have hRowAR : (vA : ℝ) + 3 * (vB : ℝ) + 9 * ((∑ u ∈ W, if E (f 0 0) u = true then vW u else 0 : ℕ) : ℝ) ≤ 3 * (S : ℝ) := by
          exact_mod_cast hRowA
        have hdiv : ((vA : ℝ) + 3 * (vB : ℝ) + 9 * ((∑ u ∈ W, if E (f 0 0) u = true then vW u else 0 : ℕ) : ℝ)) / (3 * (S : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact hRowAR
        have hrew : (vA : ℝ) / (3 * (S : ℝ)) + 3 * ((vB : ℝ) / (3 * (S : ℝ))) +
            3 * (((∑ u ∈ W, if E (f 0 0) u = true then vW u else 0 : ℕ) : ℝ) / (S : ℝ)) =
            ((vA : ℝ) + 3 * (vB : ℝ) + 9 * ((∑ u ∈ W, if E (f 0 0) u = true then vW u else 0 : ℕ) : ℝ)) / (3 * (S : ℝ)) := by
          field_simp; ring
        linarith
      · -- Row f t 1
        unfold realRow
        rw [hw_f1 t ht, hout_split (f t 1)]
        have hcore : ∑ s ∈ range P, ((if E (f t 1) (f s 0) = true then w (f s 0) else 0) +
            (if E (f t 1) (f s 1) = true then w (f s 1) else 0)) =
            ((P : ℝ) - 1) * ((vA : ℝ) / ((P : ℝ) * (S : ℝ))) := by
          rw [← add_sum_erase (range P) _ (mem_range.mpr ht)]
          have hself0 : E (f t 1) (f t 0) = false := by
            cases h : E (f t 1) (f t 0); · rfl
            · exact (digonfree free (by decide) (O.f_mem_V ht (by omega)) (O.f_mem_V ht (by omega))
                (((O.chain t ht).edge 0 (by rw [O.card t ht]; omega) 1 (by rw [O.card t ht]; omega)).mpr rfl) h).elim
          have hself1 : E (f t 1) (f t 1) = false := eq_false_of_ne_true (loopfree free (by decide) (O.f_mem_V ht (by omega)))
          have hrest : ∑ s ∈ (range P).erase t, ((if E (f t 1) (f s 0) = true then w (f s 0) else 0) +
              (if E (f t 1) (f s 1) = true then w (f s 1) else 0)) =
              ∑ _s ∈ (range P).erase t, (vA : ℝ) / ((P : ℝ) * (S : ℝ)) := by
            refine sum_congr rfl fun s hs => ?_
            have hst : s ≠ t := (mem_erase.mp hs).1
            have hsP : s < P := mem_range.mp (mem_of_mem_erase hs)
            have h0 : E (f t 1) (f s 0) = true := O.bridge_in t ht s hsP (Ne.symm hst)
            have h1 : E (f t 1) (f s 1) = false := by
              cases h : E (f t 1) (f s 1); · rfl
              · exfalso; have := O.offset_cross_arc_bound free ht hsP (Ne.symm hst) (by omega) (by omega) h; omega
            rw [h0, h1, hw_f0 s hsP]; simp
          rw [hself0, hself1, hrest, sum_const, card_erase_of_mem (mem_range.mpr ht), card_range, nsmul_eq_mul]
          have hcast : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]; simp
        have hWpart : realOutW E W w (f t 1) =
            ((∑ u ∈ W, if E (f 0 1) u = true then vW u else 0 : ℕ) : ℝ) / (S : ℝ) := by
          unfold realOutW
          rw [Nat.cast_sum, sum_div]
          refine sum_congr rfl fun u hu => ?_
          rw [O.outW t ht 1 (by omega) u hu, hw_W u hu]
          split_ifs <;> simp
        rw [hcore, hWpart, Nat.cast_ofNat]
        have hB_le : (vB : ℝ) / ((P : ℝ) * (S : ℝ)) ≤ (vB : ℝ) / (3 * (S : ℝ)) := by
          have : (vB : ℝ) / (P : ℝ) / (S : ℝ) ≤ (vB : ℝ) / 3 / (S : ℝ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg vB) (by norm_num) hP3R) hSposR.le
          simpa [div_div] using this
        have hA_le : 3 * (((P : ℝ) - 1) * ((vA : ℝ) / ((P : ℝ) * (S : ℝ)))) ≤ 3 * ((vA : ℝ) / (S : ℝ)) := by
          have h1 : ((P : ℝ) - 1) * ((vA : ℝ) / ((P : ℝ) * (S : ℝ))) =
              (((P : ℝ) - 1) / (P : ℝ)) * ((vA : ℝ) / (S : ℝ)) := by ring
          rw [h1]
          have h2 : (((P : ℝ) - 1) / (P : ℝ)) * ((vA : ℝ) / (S : ℝ)) ≤ 1 * ((vA : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_right hPm1 (by positivity)
          linarith
        have hRowBR : 9 * (vA : ℝ) + (vB : ℝ) + 9 * ((∑ u ∈ W, if E (f 0 1) u = true then vW u else 0 : ℕ) : ℝ) ≤ 3 * (S : ℝ) := by
          exact_mod_cast hRowB
        have hdiv : (9 * (vA : ℝ) + (vB : ℝ) + 9 * ((∑ u ∈ W, if E (f 0 1) u = true then vW u else 0 : ℕ) : ℝ)) / (3 * (S : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact hRowBR
        have hrew : (vB : ℝ) / (3 * (S : ℝ)) + 3 * ((vA : ℝ) / (S : ℝ)) +
            3 * (((∑ u ∈ W, if E (f 0 1) u = true then vW u else 0 : ℕ) : ℝ) / (S : ℝ)) =
            (9 * (vA : ℝ) + (vB : ℝ) + 9 * ((∑ u ∈ W, if E (f 0 1) u = true then vW u else 0 : ℕ) : ℝ)) / (3 * (S : ℝ)) := by
          field_simp; ring
        linarith
    · -- Row x ∈ W
      unfold realRow
      rw [hw_W x hxW, hout_split x]
      have hcore : ∑ s ∈ range P, ((if E x (f s 0) = true then w (f s 0) else 0) +
          (if E x (f s 1) = true then w (f s 1) else 0)) =
          (((if E x (f 0 0) = true then vA else 0) + (if E x (f 0 1) = true then vB else 0) : ℕ) : ℝ) / (S : ℝ) := by
        have hcongr : ∑ s ∈ range P, ((if E x (f s 0) = true then w (f s 0) else 0) +
            (if E x (f s 1) = true then w (f s 1) else 0)) =
            ∑ _s ∈ range P, (((if E x (f 0 0) = true then (vA : ℝ) else 0) +
              (if E x (f 0 1) = true then (vB : ℝ) else 0)) / ((P : ℝ) * (S : ℝ))) := by
          refine sum_congr rfl fun s hs => ?_
          have hsP := mem_range.mp hs
          rw [O.inW s hsP 0 (by omega) x hxW, O.inW s hsP 1 (by omega) x hxW, hw_f0 s hsP, hw_f1 s hsP]
          split_ifs <;> ring
        rw [hcongr, sum_const, card_range, nsmul_eq_mul]
        have hcast : (((if E x (f 0 0) = true then vA else 0) + (if E x (f 0 1) = true then vB else 0) : ℕ) : ℝ) =
            (if E x (f 0 0) = true then (vA : ℝ) else 0) + (if E x (f 0 1) = true then (vB : ℝ) else 0) := by
          push_cast; split_ifs <;> simp
        rw [hcast]; field_simp
      have hWpart : realOutW E W w x = ((∑ z ∈ W, if E x z = true then vW z else 0 : ℕ) : ℝ) / (S : ℝ) := by
        unfold realOutW
        rw [Nat.cast_sum, sum_div]
        refine sum_congr rfl fun z hz => ?_
        rw [hw_W z hz]; split_ifs <;> simp
      rw [hcore, hWpart, Nat.cast_ofNat]
      have hRowWR : 3 * (vW x : ℝ) +
          9 * (((if E x (f 0 0) = true then vA else 0) + (if E x (f 0 1) = true then vB else 0) : ℕ) : ℝ) +
          9 * ((∑ z ∈ W, if E x z = true then vW z else 0 : ℕ) : ℝ) ≤ 3 * (S : ℝ) := by
        exact_mod_cast hRowW x hxW
      have hdiv : (3 * (vW x : ℝ) +
          9 * (((if E x (f 0 0) = true then vA else 0) + (if E x (f 0 1) = true then vB else 0) : ℕ) : ℝ) +
          9 * ((∑ z ∈ W, if E x z = true then vW z else 0 : ℕ) : ℝ)) / (3 * (S : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hRowWR
      have hrew : (vW x : ℝ) / (S : ℝ) +
          3 * ((((if E x (f 0 0) = true then vA else 0) + (if E x (f 0 1) = true then vB else 0) : ℕ) : ℝ) / (S : ℝ) +
            ((∑ z ∈ W, if E x z = true then vW z else 0 : ℕ) : ℝ) / (S : ℝ)) =
          (3 * (vW x : ℝ) +
            9 * (((if E x (f 0 0) = true then vA else 0) + (if E x (f 0 1) = true then vB else 0) : ℕ) : ℝ) +
            9 * ((∑ z ∈ W, if E x z = true then vW z else 0 : ℕ) : ℝ)) / (3 * (S : ℝ)) := by
        field_simp; ring
      linarith
  -- RealDual 3 E^rev V 1 w gives SmallRow 3 E^rev V, contradicting ¬SmallRow 3 E V via strict_pair_of_proper_smallRow!
  have hrev_sr : WeightedSD.SmallRow 3 (fun a b => E b a) V :=
    smallRow_of_realDual ⟨hw_nn, hw_mass, hrow_le1⟩
  by_contra hbad
  obtain ⟨z, hznn, hVne, hzstrict⟩ := strict_witness_of_not_smallRow hbad
  obtain ⟨_, p, c, hc, _, hppos, _, hpmass, _, hpcols⟩ :=
    strict_pair_of_proper_smallRow (small.induced free) hVne z hznn hzstrict
  exact hrev_sr.no_strict hVne p (fun x hx => (hppos x hx).le) fun x hx => by
    change WeightedSD.mass V p < WeightedSD.col 3 E V p x
    rw [hpcols x hx, hpmass]
    exact hc

end MinfReductions

/-! ### 6. Pass 4 `CHGraphFamilies` Catalog Registrations & Axiom Audits -/

ch_catalog_forward carrier_no_inN_subset [free, small, bad]
ch_catalog_forward carrier_no_outN_subset [free, small, bad]
ch_catalog_forward flat_quadratic_edge_identities [hq, free, hmass, hrows]

ch_catalog_axioms no_inN_subset
ch_catalog_axioms no_outN_subset
ch_catalog_axioms carrier_no_inN_subset
ch_catalog_axioms carrier_no_outN_subset
ch_catalog_axioms model_no_out_or_in_subset
ch_catalog_axioms smallRow_of_quotient_substitution
ch_catalog_axioms q2_flat_unit_is_tournament
ch_catalog_axioms exact_parent_q2_false
ch_catalog_axioms q3_flat_quadratic_identity
ch_catalog_axioms flat_quadratic_edge_identities
ch_catalog_axioms outdeg_ge_two_of_dist_q_nonarc
ch_catalog_axioms card_ge_two_q_plus_two_of_common_neighbor
ch_catalog_axioms q3_diam_addable_card_ge_eight
ch_catalog_axioms q4_diam_addable_card_ge_ten
ch_catalog_axioms exact_parent_q3_q4_order_jump
ch_catalog_axioms smallRow_of_petal_minf_cert

end LeanCH.BR.Closure.Strike11FlatAndQ3Closure
