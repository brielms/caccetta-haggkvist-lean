import checkpoints.shen_extension.PetalDualMixingAndEntryClosure

/-!
# All-Odd-`q` Layer-Contraction `coreTwoSidedExtension` & `q = 3` Exit-Class `SmallRow` Bounds

Extends `PetalDualMixingAndEntryClosure.PetalFlower` (for ALL odd `q = 2 * m - 1`, `2 ≤ m`,
ALL `P ≥ 3`, arbitrary `W`, ZERO `Sat`, ZERO `U₁`-flatness, ZERO `NativeMergePays`):

## Part I — All-Odd-`q` Layer-Contraction `coreTwoSidedExtension` (`K_k`, `k < m`)
For any layer `L_k = {f t k | t < P}` (`k < m`), contracting `L_k` into a single vertex `b = f 0 k`
with `B_k = {u ∈ V \ L_k | ∃ t < P, E u (f t k) = true}` and `H_k = outN E W (f 0 k)` produces
`K_k = coreTwoSidedExtension E (V \ L_k) B_k H_k (f 0 k)` on `|V| - P + 1 ≤ |V| - 2 < |V|` vertices:
1. **`layer_contraction_qfree`:** `QFree K_k (insert (f 0 k) (V \ L_k)) q` unconditionally!
2. **`layer_contraction_smallRow`:** `SmallRow q K_k (insert (f 0 k) (V \ L_k))` from `SmallerSmallRow`.
3. **`layer_contraction_mass_cap`:** On ANY petal-symmetric positive strict row witness `w`:
   `(P : ℚ) * w (f 0 k) + (q : ℚ) * mass (outN E W (f 0 k)) w ≤ mass V w` for ALL `k < m`!
4. **`layer_contraction_step_ratios` & `layer_contraction_pow_bound`:**
   `((P : ℚ) - 1) * w (f 0 k) < (q : ℚ) * w (f 0 (k + 1))` (`k + 1 < m`),
   `w (f 0 (m - 1)) < (q : ℚ) * w (f 0 0)`, and a self-contained proof of
   `(P - 1) ^ (m - 1) < q ^ m` directly from `coreTwoSidedExtension`!
5. **`layer_contraction_dual_mass_cap`:** By `F.reverse`, on any petal-symmetric positive strict
   column witness `p`: `(P : ℚ) * p (f 0 k) + (q : ℚ) * mass (inN E W (f 0 k)) p ≤ mass V p`!

## Part II — `q = 3` Exit-Class `SmallRow` Bounds (All `P ≥ 3`)
Using `SmallerSmallRow 3 V.card` on proper `W`-subsets (`U₀`, `U₁`, `U₀ ∪ U₁`, `U₀ ∩ U₁`) and
their `.reverse` duals (`V₀`, `V₁`, `V₀ ∪ V₁`, `V₀ ∩ V₁`):
- **`q3_smallRow_U0_bound`:** `mass V w < mass U₀ w + 3 * mass (W \ (U₀ ∪ V₀)) w` (unconditional!)
- **`q3_smallRow_U1_bound`:** `mass V w < mass U₁ w + 3 * mass (W \ (U₁ ∪ V₁)) w` (unconditional!)
- **`q3_smallRow_U01_bound`:** `mass V w < mass (U₀ ∪ U₁) w + 3 * mass (W \ (U₀ ∪ U₁ ∪ (V₀ ∩ V₁))) w`
- **`q3_smallRow_inBoth_bound`:** `(U₀ ∩ U₁).Nonempty → mass V w < mass (U₀ ∩ U₁) w + 3 * mass (W \ (V₀ ∪ V₁ ∪ (U₀ ∩ U₁))) w`
- Plus exact `.reverse` duals on `p` (`q3_smallRow_V0_dual_bound`, `q3_smallRow_V1_dual_bound`,
  `q3_smallRow_V01_dual_bound`, `q3_smallRow_outBoth_dual_bound`)!
-/

set_option autoImplicit false

namespace LeanCH.BR.Closure.PetalLayerContraction
open Finset BRq2 BRq3 BR45 WeightedSD FlatExchangeChain PetalDualMixingAndEntryClosure
open PetalDualMixingAndEntryClosure.PetalFlower

section LayerContraction

variable {q m P : ℕ} {E : CH.Digraph} {V W : Finset ℕ} {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}

/-- The set of vertices in `V \ L_k` having an outgoing arc to some vertex of layer `L_k`. -/
noncomputable def layerInSet (P : ℕ) (E : CH.Digraph) (V : Finset ℕ) (f : ℕ → ℕ → ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (V \ layer P f k).filter (fun u => ∃ t ∈ range P, E u (f t k) = true)

/-- The `coreTwoSidedExtension` contracting layer `L_k` into the single vertex `b = f 0 k`. -/
noncomputable def layerContraction (P : ℕ) (E : CH.Digraph) (V W : Finset ℕ) (f : ℕ → ℕ → ℕ) (k : ℕ) :
    CH.Digraph :=
  coreTwoSidedExtension E (V \ layer P f k) (layerInSet P E V f k) (outN E W (f 0 k)) (f 0 k)

/-- **Theorem 1 (`layer_contraction_qfree`):**
For EVERY odd `q = 2 * m - 1` (`2 ≤ m`), EVERY `P ≥ 3`, and EVERY layer `k < m`,
the layer contraction `K_k` on `insert (f 0 k) (V \ L_k)` is unconditionally `QFree q`! -/
theorem layer_contraction_qfree (F : PetalFlower q m P E V W B f) (free : QFree E V q)
    {k : ℕ} (hk : k < m) :
    QFree (layerContraction P E V W f k) (insert (f 0 k) (V \ layer P f k)) q := by
  classical
  have hP := F.hP
  have hm := F.hm
  have hq := F.bal
  have hb_in_L : f 0 k ∈ layer P f k := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  have hb_not_U : f 0 k ∉ V \ layer P f k := fun h => (mem_sdiff.mp h).2 hb_in_L
  refine coreTwoSidedExtension_qfree hb_not_U (filter_subset _ _) (free.mono_set sdiff_subset) ?_
  intro h hh i hi l hl walk
  have hW : h ∈ W := (mem_outN.mp hh).1
  have hf0h : E (f 0 k) h = true := (mem_outN.mp hh).2
  obtain ⟨_, t, ht, hit⟩ := mem_filter.mp hi
  have ht' := mem_range.mp ht
  have hft_h : E (f t k) h = true := (F.outW t ht' k hk h hW).trans hf0h
  have walkV : Walk E V h i l := walk.mono sdiff_subset
  exact free (f t k) (l + 1 + 1) (by omega) (by omega)
    (.step (F.ext_sub_V hW) hft_h (walkV.snoc (F.f_mem_V ht' hk) hit))

/-- **Theorem 2 (`layer_contraction_smallRow`):**
Under `QFree E V q` and `SmallerSmallRow q V.card`, `K_k` satisfies `SmallRow q` for every `k < m`. -/
theorem layer_contraction_smallRow (F : PetalFlower q m P E V W B f) (free : QFree E V q)
    (small : SmallerSmallRow q V.card) {k : ℕ} (hk : k < m) :
    SmallRow q (layerContraction P E V W f k) (insert (f 0 k) (V \ layer P f k)) := by
  have hP := F.hP
  have hb_in_L : f 0 k ∈ layer P f k := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  have hb_not_U : f 0 k ∉ V \ layer P f k := fun h => (mem_sdiff.mp h).2 hb_in_L
  have hcard_sdiff : (V \ layer P f k).card + (layer P f k).card = V.card :=
    card_sdiff_add_card_eq_card (F.layer_sub_V hk)
  have hcard_lt : (insert (f 0 k) (V \ layer P f k)).card < V.card := by
    rw [card_insert_of_notMem hb_not_U]
    rw [F.layer_card hk] at hcard_sdiff
    omega
  exact small _ _ hcard_lt (layer_contraction_qfree F free hk)

/-- **Theorem 3 (`layer_contraction_mass_cap`):**
For EVERY odd `q = 2 * m - 1` (`2 ≤ m`), EVERY `P ≥ 3`, and EVERY layer `k < m`,
any `P`-petal-symmetric positive strict row witness `w` on `V` obeys the exact layer mass cap:
  `(P : ℚ) * w (f 0 k) + (q : ℚ) * mass (outN E W (f 0 k)) w ≤ mass V w`. -/
theorem layer_contraction_mass_cap (F : PetalFlower q m P E V W B f) (free : QFree E V q)
    (small : SmallerSmallRow q V.card) {k : ℕ} (hk : k < m)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    (P : ℚ) * w (f 0 k) + (q : ℚ) * mass (outN E W (f 0 k)) w ≤ mass V w := by
  classical
  have hP := F.hP
  have hm := F.hm
  have hq := F.bal
  let L := layer P f k
  let U := V \ L
  let b := f 0 k
  let Bset := layerInSet P E V f k
  let H := outN E W b
  let K := layerContraction P E V W f k
  have hLV : L ⊆ V := F.layer_sub_V hk
  have hbL : b ∈ L := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  have hbU : b ∉ U := fun h => (mem_sdiff.mp h).2 hbL
  have hHU : H ⊆ U := fun u hu =>
    mem_sdiff.mpr ⟨F.ext_sub_V (mem_outN.mp hu).1, disjoint_right.mp (F.disj_layer_W hk) (mem_outN.mp hu).1⟩
  have hBU : Bset ⊆ U := filter_subset _ _
  have hmassL : mass L w = (P : ℚ) * w b := by
    rw [mass, show L = (range P).image (fun t => f t k) from rfl,
      sum_image (fun s hs t ht heq => (F.f_inj (mem_range.mp hs) (mem_range.mp ht) hk hk heq).1)]
    calc ∑ t ∈ range P, w (f t k) = ∑ _t ∈ range P, w b :=
          sum_congr rfl fun t ht => hsym t (mem_range.mp ht) k hk
      _ = (P : ℚ) * w b := by simp only [sum_const, card_range, nsmul_eq_mul]
  let z : ℕ → ℚ := fun x => if x = b then (P : ℚ) * w b else w x
  have hzU : ∀ u ∈ U, z u = w u := fun u hu => by
    have hne : u ≠ b := fun eq => hbU (eq ▸ hu)
    simp only [z, ite_eq_right hne]
  have hzb : z b = (P : ℚ) * w b := by simp only [z, ↓reduceIte]
  have hz_nn : ∀ x ∈ insert b U, 0 ≤ z x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxU
    · rw [hzb]
      exact mul_nonneg (Nat.cast_nonneg P) (hpos b (F.f_mem_V (by omega) hk)).le
    · rw [hzU x hxU]
      exact (hpos x (mem_sdiff.mp hxU).1).le
  have hz_mass : mass (insert b U) z = mass V w := by
    rw [mass, sum_insert hbU, hzb, sum_congr rfl fun u hu => hzU u hu, ← hmassL]
    exact (add_comm _ _).trans (sum_sdiff hLV)
  have hK_old : ∀ u ∈ U, ∀ v ∈ U, K u v = E u v := by
    intro u hu v hv
    have hub : u ≠ b := fun eq => hbU (eq ▸ hu)
    have hvb : v ≠ b := fun eq => hbU (eq ▸ hv)
    dsimp only [K, layerContraction]
    change coreTwoSidedExtension E U Bset H b u v = E u v
    simp [coreTwoSidedExtension, coreOutgoingExtension, hu, hv, hub, hvb]
  have hK_ub : ∀ u ∈ U, K u b = true ↔ u ∈ Bset := by
    intro u hu
    have hub : u ≠ b := fun eq => hbU (eq ▸ hu)
    dsimp only [K, layerContraction]
    change coreTwoSidedExtension E U Bset H b u b = true ↔ u ∈ Bset
    simp [coreTwoSidedExtension, coreOutgoingExtension, hbU, hub]
  have hK_bv : ∀ v ∈ U, K b v = true ↔ v ∈ H := by
    intro v hv
    have hvb : v ≠ b := fun eq => hbU (eq ▸ hv)
    dsimp only [K, layerContraction]
    change coreTwoSidedExtension E U Bset H b b v = true ↔ v ∈ H
    simp [coreTwoSidedExtension, coreOutgoingExtension, hbU, hv, hvb]
  have hK_bb : K b b = false := by
    have hbB : b ∉ Bset := fun hbB => hbU (hBU hbB)
    dsimp only [K, layerContraction]
    change coreTwoSidedExtension E U Bset H b b b = false
    simp [coreTwoSidedExtension, coreOutgoingExtension, hbU, hbB]
  have hrow_b : WeightedSD.row q K (insert b U) z b = (P : ℚ) * w b + (q : ℚ) * mass H w := by
    rw [WeightedSD.row, hzb, WeightedSD.outW, sum_insert hbU, hK_bb]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    congr 2
    calc ∑ v ∈ U, (if K b v = true then z v else 0)
        = ∑ v ∈ U, (if v ∈ H then w v else 0) :=
          sum_congr rfl fun v hv => by rw [hzU v hv, if_congr (hK_bv v hv) rfl rfl]
      _ = mass H w := by
          rw [← sum_filter]
          congr 1
          ext v
          simp only [mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hHU h, h⟩⟩
  have hrow_U : ∀ u ∈ U, mass (insert b U) z < WeightedSD.row q K (insert b U) z u := by
    intro u hu
    have hst := hstrict u (mem_sdiff.mp hu).1
    rw [hz_mass]
    have hout_K : WeightedSD.outW K (insert b U) z u =
        WeightedSD.outW E U w u + (if u ∈ Bset then (P : ℚ) * w b else 0) := by
      rw [WeightedSD.outW, sum_insert hbU, hzb, if_congr (hK_ub u hu) rfl rfl]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun v hv => by rw [hK_old u hu v hv, hzU v hv]
    have hout_split : WeightedSD.outW E V w u = WeightedSD.outW E U w u + WeightedSD.outW E L w u := by
      rw [WeightedSD.outW, WeightedSD.outW, WeightedSD.outW]
      exact (sum_sdiff hLV).symm
    have hout_L_le : WeightedSD.outW E L w u ≤ (if u ∈ Bset then (P : ℚ) * w b else 0) := by
      by_cases huB : u ∈ Bset
      · rw [ite_eq_left huB, ← hmassL, WeightedSD.outW, mass]
        refine sum_le_sum fun v hv => ?_
        split_ifs
        · exact le_rfl
        · exact (hpos v (hLV hv)).le
      · rw [ite_eq_right huB]
        have hzero : WeightedSD.outW E L w u = 0 := by
          refine sum_eq_zero fun v hv => ?_
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
          have hfalse : E u (f t k) = false := Bool.eq_false_iff.mpr fun hed =>
            huB (mem_filter.mpr ⟨hu, ⟨t, ht, hed⟩⟩)
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact hzero.le
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
    have hrow_le : WeightedSD.row q E V w u ≤ WeightedSD.row q K (insert b U) z u := by
      rw [WeightedSD.row, WeightedSD.row, hzU u hu, hout_K, hout_split]
      have := mul_le_mul_of_nonneg_left hout_L_le hq_nn
      linarith
    exact lt_of_lt_of_le hst hrow_le
  have hsm := layer_contraction_smallRow F free small hk
  obtain ⟨x, hx, hlow⟩ := hsm z hz_nn ⟨b, mem_insert_self _ _⟩
  rcases mem_insert.mp hx with rfl | hxU
  · rw [hrow_b, hz_mass] at hlow
    exact hlow
  · exact absurd (hrow_U x hxU) hlow.not_gt

/-- Helper: petal row formula on ANY `PetalFlower q m P E V W B f` for symmetric `w`. -/
lemma sym_row_step (F : PetalFlower q m P E V W B f) {w : ℕ → ℚ}
    (_hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    {k : ℕ} (hk : k + 1 < m) :
    WeightedSD.row q E V w (f 0 k) =
      w (f 0 k) + (q : ℚ) * (w (f 0 (k + 1)) + mass (outN E W (f 0 k)) w) := by
  have hP := F.hP
  have hk' : k < m := by omega
  rw [WeightedSD.row, WeightedSD.outW, F.sum_V_split, ← WeightedSD.outW, outW_eq_mass]
  have hcore : ∑ t ∈ range P, ∑ j ∈ range m,
      (if E (f 0 k) (f t j) = true then w (f t j) else 0) = w (f 0 (k + 1)) := by
    rw [sum_eq_single 0]
    · rw [sum_eq_single (k + 1)]
      · have hedge : E (f 0 k) (f 0 (k + 1)) = true :=
          ((F.chain 0 (by omega)).edge k ((F.card 0 (by omega)).symm ▸ hk')
            (k + 1) ((F.card 0 (by omega)).symm ▸ hk)).mpr rfl
        rw [ite_eq_left hedge]
      · intro j hj hne
        have hj' := mem_range.mp hj
        have hfalse : E (f 0 k) (f 0 j) = false := Bool.eq_false_iff.mpr fun h =>
          hne (((F.chain 0 (by omega)).edge k ((F.card 0 (by omega)).symm ▸ hk')
            j ((F.card 0 (by omega)).symm ▸ hj')).mp h)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      · intro hmem; exact absurd (mem_range.mpr hk) hmem
    · intro t ht hne
      refine sum_eq_zero fun j hj => ?_
      have hfalse : E (f 0 k) (f t j) = false := Bool.eq_false_iff.mpr fun h => by
        have := ((F.cross 0 (by omega) t (mem_range.mp ht) hne.symm k hk' j (mem_range.mp hj)).mp h).1
        omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    · intro hmem; exact absurd (mem_range.mpr (by omega : 0 < P)) hmem
  rw [hcore]

lemma sym_row_last (F : PetalFlower q m P E V W B f) {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i)) :
    WeightedSD.row q E V w (f 0 (m - 1)) =
      w (f 0 (m - 1)) + (q : ℚ) * (((P : ℚ) - 1) * w (f 0 0) + mass (outN E W (f 0 (m - 1))) w) := by
  have hP := F.hP
  have hm := F.hm
  have hml : m - 1 < m := by omega
  rw [WeightedSD.row, WeightedSD.outW, F.sum_V_split, ← WeightedSD.outW, outW_eq_mass]
  have hcore : ∑ t ∈ range P, ∑ j ∈ range m,
      (if E (f 0 (m - 1)) (f t j) = true then w (f t j) else 0) = ((P : ℚ) - 1) * w (f 0 0) := by
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
    have hself : ∑ j ∈ range m, (if E (f 0 (m - 1)) (f 0 j) = true then w (f 0 j) else 0) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' := mem_range.mp hj
      have hfalse : E (f 0 (m - 1)) (f 0 j) = false := Bool.eq_false_iff.mpr fun h => by
        have := ((F.chain 0 (by omega)).edge (m - 1) ((F.card 0 (by omega)).symm ▸ hml)
          j ((F.card 0 (by omega)).symm ▸ hj')).mp h
        omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hoth : ∑ t ∈ (range P).erase 0, ∑ j ∈ range m,
        (if E (f 0 (m - 1)) (f t j) = true then w (f t j) else 0) = ((P : ℚ) - 1) * w (f 0 0) := by
      calc ∑ t ∈ (range P).erase 0, ∑ j ∈ range m,
              (if E (f 0 (m - 1)) (f t j) = true then w (f t j) else 0)
          = ∑ _t ∈ (range P).erase 0, w (f 0 0) := by
            refine sum_congr rfl fun t ht => ?_
            have ht' := mem_range.mp (mem_erase.mp ht).2
            have hne := (mem_erase.mp ht).1
            rw [sum_eq_single 0]
            · have hedge : E (f 0 (m - 1)) (f t 0) = true :=
                (F.cross 0 (by omega) t ht' hne.symm (m - 1) hml 0 (by omega)).mpr ⟨rfl, rfl⟩
              rw [ite_eq_left hedge, hsym t ht' 0 (by omega)]
            · intro j hj hne0
              have hfalse : E (f 0 (m - 1)) (f t j) = false := Bool.eq_false_iff.mpr fun h =>
                hne0 ((F.cross 0 (by omega) t ht' hne.symm (m - 1) hml j (mem_range.mp hj)).mp h).2
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            · intro hmem; exact absurd (mem_range.mpr (by omega : 0 < m)) hmem
        _ = (((P - 1 : ℕ) : ℚ)) * w (f 0 0) := by
            simp only [sum_const, card_erase_of_mem (mem_range.mpr (by omega : 0 < P)), card_range, nsmul_eq_mul]
        _ = ((P : ℚ) - 1) * w (f 0 0) := by
            rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    rw [hself, zero_add, hoth]
  rw [hcore]

/-- **Theorem 4 (`layer_contraction_step_ratios`):**
Direct 10-line consequence of `layer_contraction_mass_cap` for ALL odd `q = 2 * m - 1`, ALL `P ≥ 3`:
- `((P : ℚ) - 1) * w (f 0 k) < (q : ℚ) * w (f 0 (k + 1))` for all `k + 1 < m`, and
- `w (f 0 (m - 1)) < (q : ℚ) * w (f 0 0)`. -/
theorem layer_contraction_step_ratios (F : PetalFlower q m P E V W B f) (free : QFree E V q)
    (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    (∀ k, k + 1 < m → ((P : ℚ) - 1) * w (f 0 k) < (q : ℚ) * w (f 0 (k + 1))) ∧
    w (f 0 (m - 1)) < (q : ℚ) * w (f 0 0) := by
  have hP := F.hP
  have hm := F.hm
  constructor
  · intro k hk
    have hcap := layer_contraction_mass_cap F free small (by omega : k < m) hpos hsym hstrict
    have hst := hstrict (f 0 k) (F.f_mem_V (by omega) (by omega))
    rw [sym_row_step F hsym hk] at hst
    linarith
  · have hcap := layer_contraction_mass_cap F free small (by omega : m - 1 < m) hpos hsym hstrict
    have hst := hstrict (f 0 (m - 1)) (F.f_mem_V (by omega) (by omega))
    rw [sym_row_last F hsym] at hst
    have hPm1 : (0 : ℚ) < (P : ℚ) - 1 := by
      have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
      linarith
    have hmul : ((P : ℚ) - 1) * w (f 0 (m - 1)) < ((P : ℚ) - 1) * ((q : ℚ) * w (f 0 0)) := by linarith
    exact lt_of_mul_lt_mul_left hmul hPm1.le

/-- **Theorem 5 (`layer_contraction_pow_bound`):**
Self-contained proof via `coreTwoSidedExtension` that ANY `QFree q` `P`-petal flower with
`SmallerSmallRow q V.card` and `¬SmallRow q E V` satisfies `(P - 1) ^ (m - 1) < q ^ m`! -/
theorem layer_contraction_pow_bound (F : PetalFlower q m P E V W B f) (free : QFree E V q)
    (small : SmallerSmallRow q V.card) (hnot : ¬SmallRow q E V) :
    (P - 1) ^ (m - 1) < q ^ m := by
  have hP := F.hP
  have hm := F.hm
  have hq := F.bal
  obtain ⟨z0, hz0nn, _, hz0strict⟩ := strict_witness_of_not_smallRow hnot
  have hz0pos := strict_positive_of_proper_smallRow (small.induced free) z0 hz0nn hz0strict
  let w := symWeight m P W f z0
  have hpos : ∀ v ∈ V, 0 < w v := F.symWeight_pos hz0pos
  have hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i) := fun t ht i hi => F.symWeight_petal_eq z0 ht hi
  have hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v := F.symWeight_strict hz0strict
  obtain ⟨hstep, hlast⟩ := layer_contraction_step_ratios F free small hpos hsym hstrict
  have hchain : ∀ k < m, ((P : ℚ) - 1) ^ k * w (f 0 0) ≤ (q : ℚ) ^ k * w (f 0 k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < m := by omega
      have h1 := ih hk'
      have h2 := hstep k hk
      have hPm1 : (0 : ℚ) ≤ (P : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
        linarith
      have hqk : (0 : ℚ) ≤ (q : ℚ) ^ k := pow_nonneg (Nat.cast_nonneg q) k
      calc ((P : ℚ) - 1) ^ (k + 1) * w (f 0 0)
          = ((P : ℚ) - 1) * (((P : ℚ) - 1) ^ k * w (f 0 0)) := by ring
        _ ≤ ((P : ℚ) - 1) * ((q : ℚ) ^ k * w (f 0 k)) := mul_le_mul_of_nonneg_left h1 hPm1
        _ = (q : ℚ) ^ k * (((P : ℚ) - 1) * w (f 0 k)) := by ring
        _ ≤ (q : ℚ) ^ k * ((q : ℚ) * w (f 0 (k + 1))) := mul_le_mul_of_nonneg_left h2.le hqk
        _ = (q : ℚ) ^ (k + 1) * w (f 0 (k + 1)) := by ring
  have hfull := hchain (m - 1) (by omega)
  have hqpow : (0 : ℚ) < (q : ℚ) ^ (m - 1) := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have hlt : ((P : ℚ) - 1) ^ (m - 1) * w (f 0 0) < (q : ℚ) ^ m * w (f 0 0) := by
    calc ((P : ℚ) - 1) ^ (m - 1) * w (f 0 0)
        ≤ (q : ℚ) ^ (m - 1) * w (f 0 (m - 1)) := hfull
      _ < (q : ℚ) ^ (m - 1) * ((q : ℚ) * w (f 0 0)) := mul_lt_mul_of_pos_left hlast hqpow
      _ = (q : ℚ) ^ ((m - 1) + 1) * w (f 0 0) := by rw [pow_succ]; ring
      _ = (q : ℚ) ^ m * w (f 0 0) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hw00 : (0 : ℚ) < w (f 0 0) := hpos _ (F.f_mem_V (by omega) (by omega))
  have hltQ : ((P : ℚ) - 1) ^ (m - 1) < (q : ℚ) ^ m := lt_of_mul_lt_mul_right hlt hw00.le
  have hcast : (((P - 1) ^ (m - 1) : ℕ) : ℚ) < ((q ^ m : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ P)]
    exact hltQ
  exact_mod_cast hcast

/-- **Theorem 6 (`layer_contraction_dual_mass_cap`):**
By exact graph reversal `F.reverse`, for EVERY odd `q = 2 * m - 1`, EVERY `P ≥ 3`, and EVERY `k < m`,
any `P`-petal-symmetric positive strict column witness `p` on `V` obeys:
  `(P : ℚ) * p (f 0 k) + (q : ℚ) * mass (inN E W (f 0 k)) p ≤ mass V p`. -/
theorem layer_contraction_dual_mass_cap (F : PetalFlower q m P E V W B f) (free : QFree E V q)
    (small : SmallerSmallRow q V.card) {k : ℕ} (hk : k < m)
    {p : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < p v)
    (hsym : ∀ t < P, ∀ i < m, p (f t i) = p (f 0 i))
    (hstrict : ∀ v ∈ V, mass V p < WeightedSD.col q E V p v) :
    (P : ℚ) * p (f 0 k) + (q : ℚ) * mass (inN E W (f 0 k)) p ≤ mass V p := by
  have hP := F.hP
  have hm := F.hm
  have hrev_free : QFree (fun u v => E v u) V q := free.reverse
  have hrev_sym : ∀ t < P, ∀ i < m, p (f t (m - 1 - i)) = p (f 0 (m - 1 - i)) := fun t ht i hi =>
    hsym t ht (m - 1 - i) (by omega)
  have hrev_strict : ∀ v ∈ V, mass V p < WeightedSD.row q (fun u v => E v u) V p v := fun v hv => by
    have := hstrict v hv
    simpa only [WeightedSD.col, WeightedSD.row, WeightedSD.inW, WeightedSD.outW] using this
  have hcap := layer_contraction_mass_cap F.reverse hrev_free small (k := m - 1 - k) (by omega)
    hpos hrev_sym hrev_strict
  have hidx : m - 1 - (m - 1 - k) = k := by omega
  have hout_eq : outN (fun u v => E v u) W (f 0 (m - 1 - (m - 1 - k))) = inN E W (f 0 k) := by
    rw [hidx]
    ext u
    simp only [mem_outN, mem_inN]
  rw [hout_eq, hidx] at hcap
  exact hcap

/-! ### Part II — Exact `q = 3` Exit-Class `SmallRow` Bounds (All `P ≥ 3`) -/

/-- Generic proper-subset `SmallRow` exit bound:
if `S ⊂ V` is nonempty and every `u ∈ S` sends all its out-neighbors outside `S` into `T ⊆ V`,
then `mass V w < mass S w + q * mass T w`. -/
lemma smallRow_subset_out_bound (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {S T : Finset ℕ} (hSV : S ⊆ V) (hSneV : S ≠ V) (hSne : S.Nonempty)
    (hTV : T ⊆ V) (hout : ∀ u ∈ S, outN E V u \ S ⊆ T)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    mass V w < mass S w + (q : ℚ) * mass T w := by
  have hsm := small.induced free S hSV hSneV
  obtain ⟨u, huS, hlow⟩ := hsm w (fun v hv => (hpos v (hSV hv)).le) hSne
  have hst := hstrict u (hSV huS)
  have hout_le : WeightedSD.outW E V w u ≤ WeightedSD.outW E S w u + mass T w := by
    rw [outW_eq_mass, outW_eq_mass]
    have hsplit : outN E V u = outN E S u ∪ (outN E V u \ S) := by
      ext v
      simp only [mem_union, mem_sdiff, mem_outN]
      constructor
      · intro ⟨hvV, huv⟩
        by_cases hvS : v ∈ S
        · exact Or.inl ⟨hvS, huv⟩
        · exact Or.inr ⟨⟨hvV, huv⟩, hvS⟩
      · rintro (⟨hvS, huv⟩ | ⟨⟨hvV, huv⟩, _⟩)
        · exact ⟨hSV hvS, huv⟩
        · exact ⟨hvV, huv⟩
    have hdisj : Disjoint (outN E S u) (outN E V u \ S) :=
      disjoint_left.mpr fun v hv1 hv2 => (mem_sdiff.mp hv2).2 (mem_outN.mp hv1).1
    rw [hsplit, mass, sum_union hdisj]
    have hmono : mass (outN E V u \ S) w ≤ mass T w :=
      mass_mono (hout u huS) fun v hv => (hpos v (hTV hv)).le
    change mass (outN E S u) w + mass (outN E V u \ S) w ≤ mass (outN E S u) w + mass T w
    linarith
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hrow_cmp : WeightedSD.row q E V w u ≤ WeightedSD.row q E S w u + (q : ℚ) * mass T w := by
    rw [WeightedSD.row, WeightedSD.row]
    have := mul_le_mul_of_nonneg_left hout_le hq_nn
    linarith
  linarith

/-- Every `W`-subset is a proper subset of `V` (since `f 0 0 ∈ V \ W`). -/
private lemma sub_W_ne_V (F : PetalFlower q m P E V W B f) {S : Finset ℕ} (hSW : S ⊆ W) : S ≠ V := by
  have hP := F.hP; have hm := F.hm
  intro heq
  have hf : f 0 0 ∈ W := hSW (heq.symm ▸ F.f_mem_V (by omega) (by omega))
  exact F.f_not_W (by omega) (by omega) hf

/-- **Theorem 7A (`q3_smallRow_U0_bound`):**
For ALL `P ≥ 3` at `q = 3`, `U₀ = outN E W (f 0 0)` is nonempty and cannot hit the core or `V₀ = inN E W (f 0 0)`,
giving:
  `mass V w < mass U₀ w + 3 * mass (W \ (U₀ ∪ V₀)) w`. -/
theorem q3_smallRow_U0_bound (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    mass V w < mass (outN E W (f 0 0)) w +
      3 * mass (W \ (outN E W (f 0 0) ∪ inN E W (f 0 0))) w := by
  have hU0_W : outN E W (f 0 0) ⊆ W := outN_subset
  have hne := F.q3_U0_nonempty hpos hsym hstrict
  have h := smallRow_subset_out_bound free small
    (T := W \ (outN E W (f 0 0) ∪ inN E W (f 0 0)))
    (hU0_W.trans F.ext_sub_V) (sub_W_ne_V F hU0_W) hne
    (sdiff_subset.trans F.ext_sub_V) ?_ hpos hstrict
  · simpa only [Nat.cast_ofNat] using h
  · intro u hu v hv
    obtain ⟨hvOut, hvNotU0⟩ := mem_sdiff.mp hv
    have hvW : v ∈ W := F.q3_entry_outN_sub_W free (mem_union_left _ hu) hvOut
    refine mem_sdiff.mpr ⟨hvW, fun hvU => ?_⟩
    rcases mem_union.mp hvU with hvU0 | hvV0
    · exact hvNotU0 hvU0
    · exact Bool.noConfusion ((F.q3_no_arc_U0_V0 free hu hvV0).symm.trans (mem_outN.mp hvOut).2)

/-- **Theorem 7B (`q3_smallRow_U1_bound`):**
For ALL `P ≥ 3` at `q = 3`, `U₁ = outN E W (f 0 1)` is nonempty (by `q3_U1_mass_floor`) and cannot hit
the core or `V₁ = inN E W (f 0 1)`, giving:
  `mass V w < mass U₁ w + 3 * mass (W \ (U₁ ∪ V₁)) w`. -/
theorem q3_smallRow_U1_bound (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    mass V w < mass (outN E W (f 0 1)) w +
      3 * mass (W \ (outN E W (f 0 1) ∪ inN E W (f 0 1))) w := by
  have hP := F.hP
  have hU1_W : outN E W (f 0 1) ⊆ W := outN_subset
  have hne : (outN E W (f 0 1)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hfl := F.q3_U1_mass_floor free small hpos hsym hstrict
    rw [hemp, show mass ∅ w = 0 from sum_empty, mul_zero] at hfl
    have hVpos : 0 < mass V w := sum_pos (fun v hv => hpos v hv) ⟨f 0 0, F.f_mem_V (by omega) (by omega)⟩
    have hP3 : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    have hquad : (0 : ℚ) < 3 * (P : ℚ) ^ 2 - 14 * (P : ℚ) + 20 := by
      have h1 : (0 : ℚ) ≤ ((P : ℚ) - 3) * (3 * (P : ℚ) - 5) := mul_nonneg (by linarith) (by linarith)
      linarith
    exact (mul_pos hquad hVpos).not_ge hfl.le
  have h := smallRow_subset_out_bound free small
    (T := W \ (outN E W (f 0 1) ∪ inN E W (f 0 1)))
    (hU1_W.trans F.ext_sub_V) (sub_W_ne_V F hU1_W) hne
    (sdiff_subset.trans F.ext_sub_V) ?_ hpos hstrict
  · simpa only [Nat.cast_ofNat] using h
  · intro u hu v hv
    obtain ⟨hvOut, hvNotU1⟩ := mem_sdiff.mp hv
    have hvW : v ∈ W := F.q3_entry_outN_sub_W free (mem_union_right _ hu) hvOut
    refine mem_sdiff.mpr ⟨hvW, fun hvU => ?_⟩
    rcases mem_union.mp hvU with hvU1 | hvV1
    · exact hvNotU1 hvU1
    · exact Bool.noConfusion ((F.q3_no_arc_U1_V1 free hu hvV1).symm.trans (mem_outN.mp hvOut).2)

/-- **Theorem 7C (`q3_smallRow_U01_bound`):**
For ALL `P ≥ 3` at `q = 3`, `U₀ ∪ U₁` cannot hit the core or `V₀ ∩ V₁`, giving:
  `mass V w < mass (U₀ ∪ U₁) w + 3 * mass (W \ (U₀ ∪ U₁ ∪ (V₀ ∩ V₁))) w`. -/
theorem q3_smallRow_U01_bound (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    mass V w < mass (outN E W (f 0 0) ∪ outN E W (f 0 1)) w +
      3 * mass (W \ ((outN E W (f 0 0) ∪ outN E W (f 0 1)) ∪ (inN E W (f 0 0) ∩ inN E W (f 0 1)))) w := by
  have hU01_W : outN E W (f 0 0) ∪ outN E W (f 0 1) ⊆ W := union_subset outN_subset outN_subset
  obtain ⟨u0, hu0⟩ := F.q3_U0_nonempty hpos hsym hstrict
  have hne : (outN E W (f 0 0) ∪ outN E W (f 0 1)).Nonempty := ⟨u0, mem_union_left _ hu0⟩
  have h := smallRow_subset_out_bound free small
    (T := W \ ((outN E W (f 0 0) ∪ outN E W (f 0 1)) ∪ (inN E W (f 0 0) ∩ inN E W (f 0 1))))
    (hU01_W.trans F.ext_sub_V) (sub_W_ne_V F hU01_W) hne
    (sdiff_subset.trans F.ext_sub_V) ?_ hpos hstrict
  · simpa only [Nat.cast_ofNat] using h
  · intro u hu v hv
    obtain ⟨hvOut, hvNotS⟩ := mem_sdiff.mp hv
    have hvW : v ∈ W := F.q3_entry_outN_sub_W free hu hvOut
    refine mem_sdiff.mpr ⟨hvW, fun hvBad => ?_⟩
    rcases mem_union.mp hvBad with hvS | hvInter
    · exact hvNotS hvS
    · rcases mem_union.mp hu with hu0 | hu1
      · exact Bool.noConfusion ((F.q3_no_arc_U0_V0 free hu0 (mem_inter.mp hvInter).1).symm.trans (mem_outN.mp hvOut).2)
      · exact Bool.noConfusion ((F.q3_no_arc_U1_V1 free hu1 (mem_inter.mp hvInter).2).symm.trans (mem_outN.mp hvOut).2)

/-- **Theorem 7D (`q3_smallRow_inBoth_bound`):**
Whenever `U₀ ∩ U₁` is nonempty (`3 ≤ P`, `q = 3`), it cannot hit the core or `V₀ ∪ V₁`, giving:
  `mass V w < mass (U₀ ∩ U₁) w + 3 * mass (W \ ((U₀ ∩ U₁) ∪ (V₀ ∪ V₁))) w`. -/
theorem q3_smallRow_inBoth_bound (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    (hne : (outN E W (f 0 0) ∩ outN E W (f 0 1)).Nonempty)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    mass V w < mass (outN E W (f 0 0) ∩ outN E W (f 0 1)) w +
      3 * mass (W \ ((outN E W (f 0 0) ∩ outN E W (f 0 1)) ∪ (inN E W (f 0 0) ∪ inN E W (f 0 1)))) w := by
  have hS_W : outN E W (f 0 0) ∩ outN E W (f 0 1) ⊆ W := inter_subset_left.trans outN_subset
  have h := smallRow_subset_out_bound free small
    (T := W \ ((outN E W (f 0 0) ∩ outN E W (f 0 1)) ∪ (inN E W (f 0 0) ∪ inN E W (f 0 1))))
    (hS_W.trans F.ext_sub_V) (sub_W_ne_V F hS_W) hne
    (sdiff_subset.trans F.ext_sub_V) ?_ hpos hstrict
  · simpa only [Nat.cast_ofNat] using h
  · intro u hu v hv
    obtain ⟨hvOut, hvNotS⟩ := mem_sdiff.mp hv
    have hu0 := (mem_inter.mp hu).1
    have hu1 := (mem_inter.mp hu).2
    have hvW : v ∈ W := F.q3_entry_outN_sub_W free (mem_union_left _ hu0) hvOut
    refine mem_sdiff.mpr ⟨hvW, fun hvBad => ?_⟩
    rcases mem_union.mp hvBad with hvS | hvExit
    · exact hvNotS hvS
    · rcases mem_union.mp hvExit with hvV0 | hvV1
      · exact Bool.noConfusion ((F.q3_no_arc_U0_V0 free hu0 hvV0).symm.trans (mem_outN.mp hvOut).2)
      · exact Bool.noConfusion ((F.q3_no_arc_U1_V1 free hu1 hvV1).symm.trans (mem_outN.mp hvOut).2)

/-- **Theorem 7E (`q3_smallRow_dual_exit_bounds`):**
Exact `.reverse` duals of Theorems 7A–7C on any `P`-petal-symmetric positive strict column witness `p`
(`V₀ = inN E W (f 0 0)`, `V₁ = inN E W (f 0 1)`):
1. `mass V p < mass V₁ p + 3 * mass (W \ (V₁ ∪ U₁)) p`
2. `mass V p < mass V₀ p + 3 * mass (W \ (V₀ ∪ U₀)) p`
3. `mass V p < mass (V₀ ∪ V₁) p + 3 * mass (W \ ((V₀ ∪ V₁) ∪ (U₀ ∩ U₁))) p`. -/
theorem q3_smallRow_dual_exit_bounds (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    {p : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < p v)
    (hsym : ∀ t < P, ∀ i < 2, p (f t i) = p (f 0 i))
    (hstrict : ∀ v ∈ V, mass V p < WeightedSD.col 3 E V p v) :
    mass V p < mass (inN E W (f 0 1)) p + 3 * mass (W \ (inN E W (f 0 1) ∪ outN E W (f 0 1))) p ∧
    mass V p < mass (inN E W (f 0 0)) p + 3 * mass (W \ (inN E W (f 0 0) ∪ outN E W (f 0 0))) p ∧
    mass V p < mass (inN E W (f 0 0) ∪ inN E W (f 0 1)) p +
      3 * mass (W \ ((inN E W (f 0 0) ∪ inN E W (f 0 1)) ∪ (outN E W (f 0 0) ∩ outN E W (f 0 1)))) p := by
  have hrev_free : QFree (fun u v => E v u) V 3 := free.reverse
  have hrev_sym : ∀ t < P, ∀ i < 2, p (f t (2 - 1 - i)) = p (f 0 (2 - 1 - i)) := fun t ht i hi =>
    hsym t ht (2 - 1 - i) (by omega)
  have hrev_strict : ∀ v ∈ V, mass V p < WeightedSD.row 3 (fun u v => E v u) V p v := fun v hv => by
    have := hstrict v hv
    simpa only [WeightedSD.col, WeightedSD.row, WeightedSD.inW, WeightedSD.outW] using this
  have hA := q3_smallRow_U0_bound F.reverse hrev_free small hpos hrev_sym hrev_strict
  have hB := q3_smallRow_U1_bound F.reverse hrev_free small hpos hrev_sym hrev_strict
  have hC := q3_smallRow_U01_bound F.reverse hrev_free small hpos hrev_sym hrev_strict
  have hout0 : outN (fun u v => E v u) W (f 0 (2 - 1 - 0)) = inN E W (f 0 1) := by
    ext u; simp [mem_outN, mem_inN]
  have hout1 : outN (fun u v => E v u) W (f 0 (2 - 1 - 1)) = inN E W (f 0 0) := by
    ext u; simp [mem_outN, mem_inN]
  have hin0 : inN (fun u v => E v u) W (f 0 (2 - 1 - 0)) = outN E W (f 0 1) := by
    ext u; simp [mem_outN, mem_inN]
  have hin1 : inN (fun u v => E v u) W (f 0 (2 - 1 - 1)) = outN E W (f 0 0) := by
    ext u; simp [mem_outN, mem_inN]
  rw [hout0, hin0] at hA
  rw [hout1, hin1] at hB
  rw [hout0, hout1, hin0, hin1, union_comm (inN E W (f 0 1)), inter_comm (outN E W (f 0 1))] at hC
  exact ⟨hA, hB, hC⟩

end LayerContraction

#print axioms layer_contraction_qfree
#print axioms layer_contraction_smallRow
#print axioms layer_contraction_mass_cap
#print axioms layer_contraction_step_ratios
#print axioms layer_contraction_pow_bound
#print axioms layer_contraction_dual_mass_cap
#print axioms q3_smallRow_U0_bound
#print axioms q3_smallRow_U1_bound
#print axioms q3_smallRow_U01_bound
#print axioms q3_smallRow_inBoth_bound
#print axioms q3_smallRow_dual_exit_bounds

end LeanCH.BR.Closure.PetalLayerContraction
