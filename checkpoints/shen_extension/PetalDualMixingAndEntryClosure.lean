import checkpoints.shen_extension.FlatPeelReach
import checkpoints.shen_extension.FlatExchangeChain
import LeanCH.BR.BRWeightedSmallRow

/-!
# General-`P` All-Odd-`q` Dual Mixing Certificates and `q = 3` Exact `0-1` Entry/Exit Closure

Two new unconditional, zero-`Sat`, zero-`U₁`-flatness theorem families for arbitrary
`P`-petal flowers (`3 ≤ P`, `2 ≤ m`, `2 * m = q + 1`) in Factor 2a (`hEveryChildFlat`):

## Part I — Pure Convex Dual Lifting & Mixing (All Odd `q`, All `P ≥ 3`, Zero `QFree` Needed!)
Using ONLY the lifted `RealDual` certificates from the `m` specific proper subsets
`U₁ = (range (P - 1)).biUnion B ∪ W` and `S_k = {f 0 0, …, f 0 (k-1), f 1 k, …, f 1 (m-1)} ∪ W`
(`1 ≤ k < m`, with `S_1 = {f 0 0, f 1 1} ∪ W = S_bridge` at `m = 2`):

1. **`petal_all_odd_q_dual_pow_smallRow`:**
   For EVERY odd `q = 2 * m - 1` (`2 ≤ m`) and EVERY `P ≥ 3` with `q ^ m ≤ (P - 1) ^ (m - 1)`,
   `SmallRow q E U₁` and `∀ k ∈ Ico 1 m, SmallRow q E (S_k)` directly imply `SmallRow q E V`
   via an explicit closed-form `m`-term convex combination `μ₀ p̃ + ∑_{k=1}^{m-1} μ_k r̃^{(k)}`
   (normalized by `∑ μ`). This upgrades `(P - 1)^(m - 1) < q^m` from a primal-collapse
   obstruction into a direct `m`-subset dual certificate with ZERO `SmallerSmallRow` beyond
   those `m` subsets and ZERO `QFree`.
2. **`petal_q3_dual_mixing_squeeze`:**
   At `q = 3, m = 2` and ANY `P ≥ 3`, for ANY `RealDual 3 E U₁ 1 p` (with petal averages
   `x₀, x₁`) and ANY `RealDual 3 E S_bridge 1 r` (with `r₀ = r (f 0 0)`, `r₁ = r (f 1 1)`),
   `¬SmallRow 3 E V` forces the exact quadratic dual squeeze:
   `3 * P * r₀ * x₀ + (10 - P) * r₁ * x₀ + 3 * P * r₁ * x₁ < (10 - P) * r₀ * x₁`.
3. **`petal_q3_ge_ten_smallRow` & `petal_q3_dual_ratio_squeeze`:**
   - For ALL `10 ≤ P` at `q = 3`: `SmallRow 3 E U₁ → SmallRow 3 E S_bridge → SmallRow 3 E V`.
   - For ALL `3 ≤ P ≤ 9` at `q = 3`: `¬SmallRow 3 E V` forces BOTH
     `3 * P * x₀ < (10 - P) * x₁` and `3 * P * r₁ < (10 - P) * r₀`
     (at `P = 3`: `9 * x₀ < 7 * x₁` and `9 * r₁ < 7 * r₀` with ZERO `U₁`-flatness!).

## Part II — Exact `q = 3` (`0-1` Digraph) Entry/Exit Disjointness & Mass-Floor Closure (All `P ≥ 3`)
Exploiting the true `0-1` digraph structure of `E` + `QFree 3 E V` + `SmallerSmallRow 3 V.card`
(with ZERO `NativeMergePays`, ZERO `U₁`-flatness, ZERO `Sat`):

4. **`q3_entry_exit_disjoint` & `q3_forbidden_W_arcs`:**
   `(U₀ ∪ U₁) ∩ (V₀ ∪ V₁) = ∅`, no `U₀ → V₀` arc, no `U₁ → V₁` arc,
   `U₀ ∩ U₁ ⊆ interior E V W 2`, `U₀ ⊆ interior E V (V \ L₀) 2`, `U₁ ⊆ interior E V (V \ L₁) 2`.
5. **`q3_exterior_mass_gt_one_third`:**
   On any `P`-petal-symmetric positive strict row witness `w` on `V` (`3 ≤ P`):
   `mass V w < 3 * mass W w` and `3 * P * (w (f 0 0) + w (f 0 1)) < 2 * mass V w`
   (at `P = 3`: `9 * (a₀ + a₁) < 2 * mass V w`, `15 * a₀ < 2 * mass V w`, `6 * a₁ < mass V w`).
6. **`q3_U1_mass_floor`, `q3_no_empty_U1`, `q3_no_empty_V0`:**
   Unconditionally for ALL `3 ≤ P`:
   `(3 * P^2 - 14 * P + 20) * mass V w < 9 * P * (P + 2) * mass (outN E W (f 0 1)) w`
   (at `P = 3`: `mass V w < 27 * mass U₁ w`, `4 * mass V w < 27 * mass U₀ w`).
   Hence ANY `q = 3` `P`-petal flower with `outN E W (f 0 1) = ∅` (in particular EVERY
   pure-bridge `U₁ = ∅, V₀ = ∅` flower of arbitrary `|W|` and arbitrary internal graph `E|_W`)
   OR with `inN E W (f 0 0) = ∅` satisfies `SmallRow 3 E V` unconditionally!
7. **`q3_exit_mass_floor` & `q3_inBoth_budget`:**
   - `P * (w (f 0 0) + w (f 0 1)) < 2 * mass (inN E W (f 0 0) ∪ inN E W (f 0 1)) w`
     (from `SmallRow 3 E (W \ (V₀ ∪ V₁))`).
   - `3 * mass (outN E W (f 0 0) ∩ outN E W (f 0 1)) w < mass W w`
     (yielding `(P - 1) * w (f 0 0) < 3 * mass (outN E W (f 0 0) \ outN E W (f 0 1)) w`,
     killing `U₀ ⊆ U₁` unconditionally without `NativeMergePays`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.PetalDualMixingAndEntryClosure

open Finset BRq2 BRq3 BR45 WeightedSD ForwardMerge FlatPeelReach FlatExchangeChain

/-- A `P`-petal flower `V = (⋃_{t < P} B t) ∪ W` with `3 ≤ P`, `2 ≤ m`, `2 * m = q + 1`. -/
structure PetalFlower (q m P : ℕ) (E : CH.Digraph) (V W : Finset ℕ)
    (B : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  hm : 2 ≤ m
  bal : 2 * m = q + 1
  hP : 3 ≤ P
  disj : ∀ s < P, ∀ t < P, s ≠ t → Disjoint (B s) (B t)
  disjW : ∀ t < P, Disjoint (B t) W
  cover : (range P).biUnion B ∪ W = V
  chain : ∀ t < P, Chain E (B t) (f t)
  card : ∀ t < P, (B t).card = m
  cross : ∀ s < P, ∀ t < P, s ≠ t → ∀ i < m, ∀ j < m,
    E (f s i) (f t j) = true ↔ i = m - 1 ∧ j = 0
  outW : ∀ t < P, ∀ i < m, ∀ w ∈ W, E (f t i) w = E (f 0 i) w
  inW : ∀ t < P, ∀ i < m, ∀ w ∈ W, E w (f t i) = E w (f 0 i)

namespace PetalFlower

variable {q m P : ℕ} {E : CH.Digraph} {V W : Finset ℕ} {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}

/-- The petal core `⋃_{t < P} B t`. -/
def core (P : ℕ) (B : ℕ → Finset ℕ) : Finset ℕ := (range P).biUnion B

/-- The `(P - 1)`-petal child `U₁ = (⋃_{t < P - 1} B t) ∪ W`. -/
def U1 (P : ℕ) (B : ℕ → Finset ℕ) (W : Finset ℕ) : Finset ℕ :=
  (range (P - 1)).biUnion B ∪ W

/-- The single-cut representative `cutRep f k i`: petal `0` for `i < k`, petal `1` for `k ≤ i`. -/
def cutRep (f : ℕ → ℕ → ℕ) (k i : ℕ) : ℕ :=
  if i < k then f 0 i else f 1 i

/-- The single-cut core `{cutRep f k i | i < m}` breaking ONLY the internal arc `(k - 1) → k`. -/
def cutCore (m : ℕ) (f : ℕ → ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (range m).image (cutRep f k)

/-- The single-cut proper subset `S_k = cutCore m f k ∪ W` (`1 ≤ k < m`).
At `m = 2, k = 1`, `cutSub 2 f 1 W = {f 0 0, f 1 1} ∪ W = S_bridge`. -/
def cutSub (m : ℕ) (f : ℕ → ℕ → ℕ) (k : ℕ) (W : Finset ℕ) : Finset ℕ :=
  cutCore m f k ∪ W

lemma hq_ge_three (F : PetalFlower q m P E V W B f) : 3 ≤ q := by
  have := F.hm; have := F.bal; omega

lemma hq_pos_real (F : PetalFlower q m P E V W B f) : (0 : ℝ) < (q : ℝ) := by
  have := F.hq_ge_three; exact_mod_cast (by omega : 0 < q)

lemma hP_pos_real (F : PetalFlower q m P E V W B f) : (0 : ℝ) < (P : ℝ) := by
  have := F.hP; exact_mod_cast (by omega : 0 < P)

lemma hPm1_pos_real (F : PetalFlower q m P E V W B f) : (0 : ℝ) < ((P - 1 : ℕ) : ℝ) := by
  have := F.hP; exact_mod_cast (by omega : 0 < P - 1)

lemma core_sub_V (F : PetalFlower q m P E V W B f) : core P B ⊆ V :=
  F.cover ▸ subset_union_left

lemma ext_sub_V (F : PetalFlower q m P E V W B f) : W ⊆ V :=
  F.cover ▸ subset_union_right

lemma disj_core_ext (F : PetalFlower q m P E V W B f) : Disjoint (core P B) W := by
  refine disjoint_left.mpr fun x hx hW => ?_
  obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (F.disjW t (mem_range.mp ht)) hxt hW

lemma f_mem (F : PetalFlower q m P E V W B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∈ B t :=
  (F.chain t ht).mem ((F.card t ht).symm ▸ hi)

lemma f_mem_core (F : PetalFlower q m P E V W B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∈ core P B :=
  mem_biUnion.mpr ⟨t, mem_range.mpr ht, F.f_mem ht hi⟩

lemma f_mem_V (F : PetalFlower q m P E V W B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∈ V :=
  F.core_sub_V (F.f_mem_core ht hi)

lemma f_not_W (F : PetalFlower q m P E V W B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∉ W :=
  disjoint_left.mp (F.disjW t ht) (F.f_mem ht hi)

lemma f_inj (F : PetalFlower q m P E V W B f) {s t i j : ℕ}
    (hs : s < P) (ht : t < P) (hi : i < m) (hj : j < m) (heq : f s i = f t j) :
    s = t ∧ i = j := by
  have hst : s = t := by
    by_contra hne
    exact disjoint_left.mp (F.disj s hs t ht hne) (F.f_mem hs hi) (heq ▸ F.f_mem ht hj)
  rw [hst] at heq
  have hij : i = j := (F.chain t ht).injective
    (mem_range.mpr ((F.card t ht).symm ▸ hi))
    (mem_range.mpr ((F.card t ht).symm ▸ hj)) heq
  exact ⟨hst, hij⟩

lemma sum_block (F : PetalFlower q m P E V W B f) {α : Type*} [AddCommMonoid α]
    {t : ℕ} (ht : t < P) (φ : ℕ → α) :
    ∑ u ∈ B t, φ u = ∑ i ∈ range m, φ (f t i) := by
  have hspan : (range m).image (f t) = B t := by
    rw [← F.card t ht]; exact (F.chain t ht).span
  have hinj : Set.InjOn (f t) (range m) := by
    rw [← F.card t ht]; exact (F.chain t ht).injective
  rw [← hspan, sum_image (fun a ha b hb hab => hinj ha hb hab)]

lemma sum_V_split (F : PetalFlower q m P E V W B f) {α : Type*} [AddCommMonoid α]
    (φ : ℕ → α) :
    ∑ u ∈ V, φ u = (∑ t ∈ range P, ∑ i ∈ range m, φ (f t i)) + ∑ w ∈ W, φ w := by
  rw [← F.cover]
  change ∑ u ∈ core P B ∪ W, φ u = _
  rw [sum_union F.disj_core_ext]
  congr 1
  unfold core
  rw [sum_biUnion (fun s hs t ht hne => F.disj s (mem_range.mp hs) t (mem_range.mp ht) hne)]
  exact sum_congr rfl fun t ht => F.sum_block (mem_range.mp ht) φ

lemma sum_U1_split (F : PetalFlower q m P E V W B f) {α : Type*} [AddCommMonoid α]
    (φ : ℕ → α) :
    ∑ u ∈ U1 P B W, φ u = (∑ t ∈ range (P - 1), ∑ i ∈ range m, φ (f t i)) + ∑ w ∈ W, φ w := by
  have hP := F.hP
  have hd : Disjoint ((range (P - 1)).biUnion B) W := by
    refine disjoint_left.mpr fun x hx hW => ?_
    obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (F.disjW t (by have := mem_range.mp ht; omega)) hxt hW
  rw [U1, sum_union hd, sum_biUnion (fun s hs t ht hne =>
    F.disj s (by have := mem_range.mp hs; omega) t (by have := mem_range.mp ht; omega) hne)]
  congr 1
  exact sum_congr rfl fun t ht => F.sum_block (by have := mem_range.mp ht; omega) φ

lemma U1_nonempty (F : PetalFlower q m P E V W B f) : (U1 P B W).Nonempty := by
  have hP := F.hP; have hm := F.hm
  exact ⟨f 0 0, mem_union_left _ (mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), F.f_mem (by omega) (by omega)⟩)⟩

lemma U1_sub_V (F : PetalFlower q m P E V W B f) : U1 P B W ⊆ V := by
  have hP := F.hP
  rw [← F.cover]
  refine union_subset_union_left ?_
  intro u hu
  obtain ⟨t, ht, hut⟩ := mem_biUnion.mp hu
  exact mem_biUnion.mpr ⟨t, mem_range.mpr (by have := mem_range.mp ht; omega), hut⟩

lemma V_nonempty (F : PetalFlower q m P E V W B f) : V.Nonempty := by
  have hP := F.hP; have hm := F.hm
  exact ⟨f 0 0, F.f_mem_V (by omega) (by omega)⟩

lemma cutRep_mem (F : PetalFlower q m P E V W B f) {k i : ℕ} (hi : i < m) :
    cutRep f k i ∈ B (if i < k then 0 else 1) := by
  have hP := F.hP
  by_cases hik : i < k
  · simp only [cutRep, ite_eq_left hik]; exact F.f_mem (by omega) hi
  · simp only [cutRep, ite_eq_right hik]; exact F.f_mem (by omega) hi

lemma cutRep_injOn (F : PetalFlower q m P E V W B f) (k : ℕ) :
    Set.InjOn (cutRep f k) (range m) := by
  intro i hi j hj heq
  have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
  have hP := F.hP
  by_cases hik : i < k <;> by_cases hjk : j < k
  · simp only [cutRep, ite_eq_left hik, ite_eq_left hjk] at heq
    exact (F.f_inj (by omega) (by omega) hi' hj' heq).2
  · simp only [cutRep, ite_eq_left hik, ite_eq_right hjk] at heq
    have := (F.f_inj (by omega) (by omega) hi' hj' heq).1; omega
  · simp only [cutRep, ite_eq_right hik, ite_eq_left hjk] at heq
    have := (F.f_inj (by omega) (by omega) hi' hj' heq).1; omega
  · simp only [cutRep, ite_eq_right hik, ite_eq_right hjk] at heq
    exact (F.f_inj (by omega) (by omega) hi' hj' heq).2

lemma disj_cutCore_W (F : PetalFlower q m P E V W B f) (k : ℕ) :
    Disjoint (cutCore m f k) W := by
  have hP := F.hP
  refine disjoint_left.mpr fun u hu huW => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  have hi' := mem_range.mp hi
  by_cases hik : i < k
  · simp only [cutRep, ite_eq_left hik] at huW; exact F.f_not_W (by omega) hi' huW
  · simp only [cutRep, ite_eq_right hik] at huW; exact F.f_not_W (by omega) hi' huW

lemma cutSub_nonempty (F : PetalFlower q m P E V W B f) (k : ℕ) :
    (cutSub m f k W).Nonempty := by
  have hm := F.hm
  exact ⟨cutRep f k 0, mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)⟩

lemma sum_cutSub_split (F : PetalFlower q m P E V W B f) {α : Type*} [AddCommMonoid α]
    (k : ℕ) (φ : ℕ → α) :
    ∑ u ∈ cutSub m f k W, φ u = (∑ i ∈ range m, φ (cutRep f k i)) + ∑ w ∈ W, φ w := by
  rw [cutSub, sum_union (F.disj_cutCore_W k), cutCore,
    sum_image (fun a ha b hb hab => F.cutRep_injOn k ha hb hab)]

lemma cutRep_arc (F : PetalFlower q m P E V W B f) {k i j : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m) (hi : i < m) (hj : j < m) :
    E (cutRep f k i) (cutRep f k j) = true ↔ (j = i + 1 ∧ j ≠ k) ∨ (i = m - 1 ∧ j = 0) := by
  have hP := F.hP
  by_cases hik : i < k <;> by_cases hjk : j < k
  · simp only [cutRep, ite_eq_left hik, ite_eq_left hjk]
    rw [(F.chain 0 (by omega)).edge i ((F.card 0 (by omega)).symm ▸ hi)
      j ((F.card 0 (by omega)).symm ▸ hj)]
    omega
  · simp only [cutRep, ite_eq_left hik, ite_eq_right hjk]
    rw [F.cross 0 (by omega) 1 (by omega) (by omega) i hi j hj]
    omega
  · simp only [cutRep, ite_eq_right hik, ite_eq_left hjk]
    rw [F.cross 1 (by omega) 0 (by omega) (by omega) i hi j hj]
    omega
  · simp only [cutRep, ite_eq_right hik, ite_eq_right hjk]
    rw [(F.chain 1 (by omega)).edge i ((F.card 1 (by omega)).symm ▸ hi)
      j ((F.card 1 (by omega)).symm ▸ hj)]
    omega

lemma cutRep_outW (F : PetalFlower q m P E V W B f) {k i : ℕ} (hi : i < m) {w : ℕ} (hw : w ∈ W) :
    E (cutRep f k i) w = E (f 0 i) w := by
  have hP := F.hP
  by_cases hik : i < k
  · simp only [cutRep, ite_eq_left hik]
  · simp only [cutRep, ite_eq_right hik]; exact F.outW 1 (by omega) i hi w hw

lemma cutRep_inW (F : PetalFlower q m P E V W B f) {k i : ℕ} (hi : i < m) {w : ℕ} (hw : w ∈ W) :
    E w (cutRep f k i) = E w (f 0 i) := by
  have hP := F.hP
  by_cases hik : i < k
  · simp only [cutRep, ite_eq_left hik]
  · simp only [cutRep, ite_eq_right hik]; exact F.inW 1 (by omega) i hi w hw

/-! ### Exact Graph-Reversal Involution on `PetalFlower` -/

private lemma chain_reverse {L : Finset ℕ} {fn : ℕ → ℕ}
    (hc : Chain E L fn) (hcard : L.card = m) :
    Chain (fun u v => E v u) L (fun i => fn (m - 1 - i)) where
  span := by
    rw [hcard]
    ext u
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hc.mem (hcard.symm ▸ (by omega))
    · intro hu
      obtain ⟨j, hj, rfl⟩ := hc.index hu
      rw [hcard] at hj
      exact ⟨m - 1 - j, by omega, by congr 1; omega⟩
  injective := by
    intro i hi j hj heq
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    rw [hcard] at hi' hj'
    have hsub := hc.injective (mem_range.mpr (hcard.symm ▸ (by omega)))
      (mem_range.mpr (hcard.symm ▸ (by omega))) heq
    omega
  edge := by
    intro i hi j hj
    rw [hcard] at hi hj
    rw [hc.edge (m - 1 - j) (hcard.symm ▸ (by omega)) (m - 1 - i) (hcard.symm ▸ (by omega))]
    omega

/-- Exact graph-reversal involution on a `P`-petal flower. -/
theorem reverse (F : PetalFlower q m P E V W B f) :
    PetalFlower q m P (fun u v => E v u) V W B (fun t i => f t (m - 1 - i)) where
  hm := F.hm
  bal := F.bal
  hP := F.hP
  disj := F.disj
  disjW := F.disjW
  cover := F.cover
  chain := fun t ht => chain_reverse (F.chain t ht) (F.card t ht)
  card := F.card
  cross := fun s hs t ht hne i hi j hj => by
    rw [F.cross t ht s hs hne.symm (m - 1 - j) (by omega) (m - 1 - i) (by omega)]
    omega
  outW := fun t ht i hi w hw => F.inW t ht (m - 1 - i) (by omega) w hw
  inW := fun t ht i hi w hw => F.outW t ht (m - 1 - i) (by omega) w hw

/-! ## Part I — Unified Dual Lifting (`liftCore`) and Exact Mixing Theorems -/

/-- Lift a level-constant core weight `val : ℕ → ℝ` and exterior weight `pW : ℕ → ℝ` onto `V`. -/
def liftCore (m P : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ)
    (val : ℕ → ℝ) (pW : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v ∈ W then pW v else ∑ t ∈ range P, ∑ i ∈ range m, if v = f t i then val i else 0

lemma liftCore_on_W (_F : PetalFlower q m P E V W B f) (val pW : ℕ → ℝ) {w : ℕ} (hw : w ∈ W) :
    liftCore m P W f val pW w = pW w := by
  simp only [liftCore, ite_eq_left hw]

lemma liftCore_on_f (F : PetalFlower q m P E V W B f) (val pW : ℕ → ℝ)
    {t i : ℕ} (ht : t < P) (hi : i < m) :
    liftCore m P W f val pW (f t i) = val i := by
  simp only [liftCore, ite_eq_right (F.f_not_W ht hi)]
  rw [sum_eq_single t]
  · rw [sum_eq_single i]
    · simp only [↓reduceIte]
    · intro j hj hne
      have hne' : f t i ≠ f t j := fun h => hne ((F.f_inj ht ht hi (mem_range.mp hj) h).2.symm)
      simp only [ite_eq_right hne']
    · intro hi0; exact absurd (mem_range.mpr hi) hi0
  · intro s hs hne
    refine sum_eq_zero fun j hj => ?_
    have hne' : f t i ≠ f s j := fun h => hne ((F.f_inj ht (mem_range.mp hs) hi (mem_range.mp hj) h).1.symm)
    simp only [ite_eq_right hne']
  · intro ht0; exact absurd (mem_range.mpr ht) ht0

lemma liftCore_nonneg (F : PetalFlower q m P E V W B f) {val pW : ℕ → ℝ}
    (hval : ∀ i < m, 0 ≤ val i) (hpW : ∀ w ∈ W, 0 ≤ pW w) :
    ∀ v ∈ V, 0 ≤ liftCore m P W f val pW v := by
  intro v hv
  rw [← F.cover] at hv
  rcases mem_union.mp hv with hvC | hvW
  · obtain ⟨t, ht, hvB⟩ := mem_biUnion.mp hvC
    have ht' := mem_range.mp ht
    obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hvB
    rw [F.card t ht'] at hi
    rw [F.liftCore_on_f val pW ht' hi]
    exact hval i hi
  · rw [F.liftCore_on_W val pW hvW]
    exact hpW v hvW

lemma realMass_liftCore (F : PetalFlower q m P E V W B f) (val pW : ℕ → ℝ) :
    realMass V (liftCore m P W f val pW) = (P : ℝ) * (∑ i ∈ range m, val i) + realMass W pW := by
  rw [realMass, F.sum_V_split]
  congr 1
  · calc ∑ t ∈ range P, ∑ i ∈ range m, liftCore m P W f val pW (f t i)
        = ∑ _t ∈ range P, ∑ i ∈ range m, val i :=
          sum_congr rfl fun t ht => sum_congr rfl fun i hi =>
            F.liftCore_on_f val pW (mem_range.mp ht) (mem_range.mp hi)
      _ = (P : ℝ) * ∑ i ∈ range m, val i := by
          simp only [sum_const, card_range, nsmul_eq_mul]
  · exact sum_congr rfl fun w hw => F.liftCore_on_W val pW hw

lemma realCol_liftCore_W (F : PetalFlower q m P E V W B f) (val pW : ℕ → ℝ)
    {w : ℕ} (hw : w ∈ W) :
    realCol q E V (liftCore m P W f val pW) w =
      pW w + (q : ℝ) * ((P : ℝ) * (∑ i ∈ range m, if E (f 0 i) w = true then val i else 0) +
        realInW E W pW w) := by
  rw [realCol, F.liftCore_on_W val pW hw, realInW, F.sum_V_split]
  congr 3
  · calc ∑ t ∈ range P, ∑ i ∈ range m,
            (if E (f t i) w = true then liftCore m P W f val pW (f t i) else 0)
        = ∑ _t ∈ range P, ∑ i ∈ range m, (if E (f 0 i) w = true then val i else 0) :=
          sum_congr rfl fun t ht => sum_congr rfl fun i hi => by
            rw [F.outW t (mem_range.mp ht) i (mem_range.mp hi) w hw,
              F.liftCore_on_f val pW (mem_range.mp ht) (mem_range.mp hi)]
      _ = (P : ℝ) * ∑ i ∈ range m, (if E (f 0 i) w = true then val i else 0) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
  · exact sum_congr rfl fun u hu => by rw [F.liftCore_on_W val pW hu]

lemma realCol_liftCore_zero (F : PetalFlower q m P E V W B f) (val pW : ℕ → ℝ)
    {t : ℕ} (ht : t < P) :
    realCol q E V (liftCore m P W f val pW) (f t 0) =
      val 0 + (q : ℝ) * (((P : ℝ) - 1) * val (m - 1) + realInW E W pW (f 0 0)) := by
  have hm := F.hm; have hP := F.hP
  rw [realCol, F.liftCore_on_f val pW ht (by omega), realInW, F.sum_V_split]
  congr 3
  · rw [← add_sum_erase _ _ (mem_range.mpr ht)]
    have hself : ∑ i ∈ range m, (if E (f t i) (f t 0) = true then liftCore m P W f val pW (f t i) else 0) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hfalse : E (f t i) (f t 0) = false := Bool.eq_false_iff.mpr fun h => by
        have := ((F.chain t ht).edge i ((F.card t ht).symm ▸ mem_range.mp hi)
          0 ((F.card t ht).symm ▸ (by omega))).mp h
        omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hother : ∑ s ∈ (range P).erase t, ∑ i ∈ range m,
        (if E (f s i) (f t 0) = true then liftCore m P W f val pW (f s i) else 0) =
        ((P : ℝ) - 1) * val (m - 1) := by
      calc ∑ s ∈ (range P).erase t, ∑ i ∈ range m,
              (if E (f s i) (f t 0) = true then liftCore m P W f val pW (f s i) else 0)
          = ∑ _s ∈ (range P).erase t, val (m - 1) := by
            refine sum_congr rfl fun s hs => ?_
            have hs' := mem_range.mp (mem_erase.mp hs).2
            have hne := (mem_erase.mp hs).1
            rw [sum_eq_single (m - 1)]
            · have hedge : E (f s (m - 1)) (f t 0) = true :=
                (F.cross s hs' t ht hne (m - 1) (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
              rw [ite_eq_left hedge, F.liftCore_on_f val pW hs' (by omega)]
            · intro i hi hne_i
              have hfalse : E (f s i) (f t 0) = false := Bool.eq_false_iff.mpr fun h =>
                hne_i ((F.cross s hs' t ht hne i (mem_range.mp hi) 0 (by omega)).mp h).1
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
        _ = (((P - 1 : ℕ) : ℝ)) * val (m - 1) := by
            simp only [sum_const, card_erase_of_mem (mem_range.mpr ht), card_range, nsmul_eq_mul]
        _ = ((P : ℝ) - 1) * val (m - 1) := by
            rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    rw [hself, zero_add, hother]
  · exact sum_congr rfl fun w hw => by
      rw [F.inW t ht 0 (by omega) w hw, F.liftCore_on_W val pW hw]

lemma realCol_liftCore_pos (F : PetalFlower q m P E V W B f) (val pW : ℕ → ℝ)
    {t i : ℕ} (ht : t < P) (hi1 : 1 ≤ i) (him : i < m) :
    realCol q E V (liftCore m P W f val pW) (f t i) =
      val i + (q : ℝ) * (val (i - 1) + realInW E W pW (f 0 i)) := by
  have hm := F.hm
  rw [realCol, F.liftCore_on_f val pW ht him, realInW, F.sum_V_split]
  congr 3
  · rw [← add_sum_erase _ _ (mem_range.mpr ht)]
    have hself : ∑ j ∈ range m, (if E (f t j) (f t i) = true then liftCore m P W f val pW (f t j) else 0) =
        val (i - 1) := by
      rw [sum_eq_single (i - 1)]
      · have hedge : E (f t (i - 1)) (f t i) = true :=
          ((F.chain t ht).edge (i - 1) ((F.card t ht).symm ▸ (by omega))
            i ((F.card t ht).symm ▸ him)).mpr (by omega)
        rw [ite_eq_left hedge, F.liftCore_on_f val pW ht (by omega)]
      · intro j hj hne_j
        have hfalse : E (f t j) (f t i) = false := Bool.eq_false_iff.mpr fun h => by
          have := ((F.chain t ht).edge j ((F.card t ht).symm ▸ mem_range.mp hj)
            i ((F.card t ht).symm ▸ him)).mp h
          omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
    have hother : ∑ s ∈ (range P).erase t, ∑ j ∈ range m,
        (if E (f s j) (f t i) = true then liftCore m P W f val pW (f s j) else 0) = 0 := by
      refine sum_eq_zero fun s hs => sum_eq_zero fun j hj => ?_
      have hs' := mem_range.mp (mem_erase.mp hs).2
      have hne := (mem_erase.mp hs).1
      have hfalse : E (f s j) (f t i) = false := Bool.eq_false_iff.mpr fun h => by
        have := ((F.cross s hs' t ht hne j (mem_range.mp hj) i him).mp h).2
        omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [hself, hother, add_zero]
  · exact sum_congr rfl fun w hw => by
      rw [F.inW t ht i him w hw, F.liftCore_on_W val pW hw]

/-! ### Lifted Dual 1: From `U₁ = (range (P - 1)).biUnion B ∪ W` -/

/-- Average weight on level `i` of a `RealDual` on `U₁`. -/
noncomputable def avgU1 (P : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ s ∈ range (P - 1), p (f s i)) / ((P - 1 : ℕ) : ℝ)

/-- Lifted dual on `V` obtained from `RealDual q E (U1 P B W) 1 p`. -/
noncomputable def liftU1 (m P : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ → ℝ) : ℕ → ℝ :=
  liftCore m P W f (fun i => (∑ s ∈ range (P - 1), p (f s i)) / (P : ℝ)) p

lemma avgU1_nonneg (F : PetalFlower q m P E V W B f) {p : ℕ → ℝ}
    (hp : RealDual q E (U1 P B W) 1 p) {i : ℕ} (hi : i < m) :
    0 ≤ avgU1 P f p i := by
  have hP := F.hP
  refine div_nonneg (sum_nonneg fun s hs => ?_) F.hPm1_pos_real.le
  exact hp.nonneg _ (mem_union_left _ (mem_biUnion.mpr ⟨s, hs, F.f_mem (by have := mem_range.mp hs; omega) hi⟩))

lemma liftU1_nonneg (F : PetalFlower q m P E V W B f) {p : ℕ → ℝ}
    (hp : RealDual q E (U1 P B W) 1 p) :
    ∀ v ∈ V, 0 ≤ liftU1 m P W f p v := by
  have hP := F.hP
  refine F.liftCore_nonneg (fun i hi => div_nonneg (sum_nonneg fun s hs => ?_) F.hP_pos_real.le)
    (fun w hw => hp.nonneg w (mem_union_right _ hw))
  exact hp.nonneg _ (mem_union_left _ (mem_biUnion.mpr ⟨s, hs, F.f_mem (by have := mem_range.mp hs; omega) hi⟩))

lemma realMass_liftU1 (F : PetalFlower q m P E V W B f) {p : ℕ → ℝ}
    (hp : RealDual q E (U1 P B W) 1 p) :
    realMass V (liftU1 m P W f p) = 1 := by
  rw [liftU1, F.realMass_liftCore]
  have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  calc (P : ℝ) * (∑ i ∈ range m, (∑ s ∈ range (P - 1), p (f s i)) / (P : ℝ)) + realMass W p
      = (∑ i ∈ range m, ∑ s ∈ range (P - 1), p (f s i)) + realMass W p := by
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => mul_div_cancel₀ _ hP0
    _ = (∑ s ∈ range (P - 1), ∑ i ∈ range m, p (f s i)) + ∑ w ∈ W, p w := by
        rw [sum_comm]; rfl
    _ = realMass (U1 P B W) p := (F.sum_U1_split p).symm
    _ = 1 := hp.normalized

lemma realCol_liftU1_W (F : PetalFlower q m P E V W B f) {p : ℕ → ℝ}
    (hp : RealDual q E (U1 P B W) 1 p) {w : ℕ} (hw : w ∈ W) :
    realCol q E V (liftU1 m P W f p) w ≤ 1 := by
  have hP := F.hP; have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  have hcol : realCol q E V (liftU1 m P W f p) w = realCol q E (U1 P B W) p w := by
    rw [liftU1, F.realCol_liftCore_W _ _ hw]
    conv_rhs => rw [realCol, realInW, F.sum_U1_split]
    congr 3
    rw [mul_sum, sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    by_cases he : E (f 0 i) w = true
    · rw [ite_eq_left he, mul_div_cancel₀ _ hP0]
      exact sum_congr rfl fun s hs => by
        rw [F.outW s (by have := mem_range.mp hs; omega) i hi' w hw, ite_eq_left he]
    · have hfalse : E (f 0 i) w = false := Bool.eq_false_iff.mpr he
      rw [ite_eq_right he, mul_zero]
      symm
      refine sum_eq_zero fun s hs => ?_
      rw [F.outW s (by have := mem_range.mp hs; omega) i hi' w hw, hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hcol]
  exact hp.columns w (mem_union_right _ hw)

lemma realCol_liftU1_zero (F : PetalFlower q m P E V W B f) {p : ℕ → ℝ}
    (hp : RealDual q E (U1 P B W) 1 p) {t : ℕ} (ht : t < P) :
    realCol q E V (liftU1 m P W f p) (f t 0) ≤
      1 + ((q : ℝ) * avgU1 P f p (m - 1) - avgU1 P f p 0) / (P : ℝ) := by
  have hP := F.hP; have hm := F.hm
  have hPm1_pos : (0 : ℝ) < ((P - 1 : ℕ) : ℝ) := F.hPm1_pos_real
  have hPm1_cast : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
  -- Sum the U1 column inequalities over all s ∈ range (P - 1) at level 0
  have hsum_le : ∑ s ∈ range (P - 1), realCol q E (U1 P B W) p (f s 0) ≤ ((P - 1 : ℕ) : ℝ) := by
    calc ∑ s ∈ range (P - 1), realCol q E (U1 P B W) p (f s 0)
        ≤ ∑ _s ∈ range (P - 1), (1 : ℝ) := sum_le_sum fun s hs =>
          hp.columns _ (mem_union_left _ (mem_biUnion.mpr ⟨s, hs, F.f_mem (by have := mem_range.mp hs; omega) (by omega)⟩))
      _ = ((P - 1 : ℕ) : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  -- Evaluate each realInW E (U1 P B W) p (f s 0)
  have hcol_each : ∀ s ∈ range (P - 1),
      realCol q E (U1 P B W) p (f s 0) =
        p (f s 0) + (q : ℝ) * ((∑ u ∈ (range (P - 1)).erase s, p (f u (m - 1))) + realInW E W p (f 0 0)) := by
    intro s hs
    have hs' : s < P - 1 := mem_range.mp hs
    rw [realCol, realInW, F.sum_U1_split]
    congr 3
    · rw [← add_sum_erase _ _ hs]
      have hself : ∑ i ∈ range m, (if E (f s i) (f s 0) = true then p (f s i) else 0) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have hfalse : E (f s i) (f s 0) = false := Bool.eq_false_iff.mpr fun h => by
          have := ((F.chain s (by omega)).edge i ((F.card s (by omega)).symm ▸ mem_range.mp hi)
            0 ((F.card s (by omega)).symm ▸ (by omega))).mp h
          omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hoth : ∑ u ∈ (range (P - 1)).erase s, ∑ i ∈ range m, (if E (f u i) (f s 0) = true then p (f u i) else 0) =
          ∑ u ∈ (range (P - 1)).erase s, p (f u (m - 1)) := by
        refine sum_congr rfl fun u hu => ?_
        have hu' : u < P - 1 := mem_range.mp (mem_erase.mp hu).2
        have hne := (mem_erase.mp hu).1
        rw [sum_eq_single (m - 1)]
        · have hedge : E (f u (m - 1)) (f s 0) = true :=
            (F.cross u (by omega) s (by omega) hne (m - 1) (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
          rw [ite_eq_left hedge]
        · intro i hi hne_i
          have hfalse : E (f u i) (f s 0) = false := Bool.eq_false_iff.mpr fun h =>
            hne_i ((F.cross u (by omega) s (by omega) hne i (mem_range.mp hi) 0 (by omega)).mp h).1
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
      rw [hself, zero_add, hoth]
    · exact sum_congr rfl fun w hw => by rw [F.inW s (by omega) 0 (by omega) w hw]
  -- Double sum identity: ∑ s ∈ range (P - 1), ∑ u ∈ erase s, p (f u (m - 1)) = (P - 2) * ∑ u, p (f u (m - 1))
  have hdouble : ∑ s ∈ range (P - 1), ∑ u ∈ (range (P - 1)).erase s, p (f u (m - 1)) =
      ((P : ℝ) - 2) * ∑ u ∈ range (P - 1), p (f u (m - 1)) := by
    have hsplit : ∀ s ∈ range (P - 1),
        ∑ u ∈ (range (P - 1)).erase s, p (f u (m - 1)) =
          (∑ u ∈ range (P - 1), p (f u (m - 1))) - p (f s (m - 1)) := by
      intro s hs
      have := add_sum_erase (range (P - 1)) (fun u => p (f u (m - 1))) hs
      linarith
    rw [sum_congr rfl hsplit, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hPm1_cast]
    ring
  rw [sum_congr rfl hcol_each, sum_add_distrib, ← mul_sum, sum_add_distrib, hdouble,
    sum_const, card_range, nsmul_eq_mul, hPm1_cast] at hsum_le
  -- Express sums in terms of avgU1
  have hS0 : ∑ s ∈ range (P - 1), p (f s 0) = ((P : ℝ) - 1) * avgU1 P f p 0 := by
    rw [avgU1, ← hPm1_cast, mul_div_cancel₀ _ hPm1_pos.ne']
  have hSm : ∑ s ∈ range (P - 1), p (f s (m - 1)) = ((P : ℝ) - 1) * avgU1 P f p (m - 1) := by
    rw [avgU1, ← hPm1_cast, mul_div_cancel₀ _ hPm1_pos.ne']
  rw [hS0, hSm] at hsum_le
  have hPm1_gt : (0 : ℝ) < (P : ℝ) - 1 := by linarith [hPm1_cast, hPm1_pos]
  have havg_col : avgU1 P f p 0 + (q : ℝ) * (((P : ℝ) - 2) * avgU1 P f p (m - 1) + realInW E W p (f 0 0)) ≤ 1 := by
    have hmul : ((P : ℝ) - 1) * (avgU1 P f p 0 + (q : ℝ) * (((P : ℝ) - 2) * avgU1 P f p (m - 1) + realInW E W p (f 0 0))) ≤
        ((P : ℝ) - 1) * 1 := by
      have heq : ((P : ℝ) - 1) * (avgU1 P f p 0 + (q : ℝ) * (((P : ℝ) - 2) * avgU1 P f p (m - 1) + realInW E W p (f 0 0))) =
          ((P : ℝ) - 1) * avgU1 P f p 0 + (q : ℝ) * (((P : ℝ) - 2) * (((P : ℝ) - 1) * avgU1 P f p (m - 1)) +
            ((P : ℝ) - 1) * realInW E W p (f 0 0)) := by ring
      rw [heq]; linarith
    exact le_of_mul_le_mul_left hmul hPm1_gt
  rw [liftU1, F.realCol_liftCore_zero _ _ ht, hS0, hSm]
  have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  have hdiff : ((P : ℝ) - 1) * avgU1 P f p 0 / (P : ℝ) +
      (q : ℝ) * (((P : ℝ) - 1) * (((P : ℝ) - 1) * avgU1 P f p (m - 1) / (P : ℝ)) + realInW E W p (f 0 0)) =
      (avgU1 P f p 0 + (q : ℝ) * (((P : ℝ) - 2) * avgU1 P f p (m - 1) + realInW E W p (f 0 0))) +
      ((q : ℝ) * avgU1 P f p (m - 1) - avgU1 P f p 0) / (P : ℝ) := by
    field_simp [hP0]; ring
  rw [hdiff]
  linarith

lemma realCol_liftU1_pos (F : PetalFlower q m P E V W B f) {p : ℕ → ℝ}
    (hp : RealDual q E (U1 P B W) 1 p) {t i : ℕ} (ht : t < P) (hi1 : 1 ≤ i) (him : i < m) :
    realCol q E V (liftU1 m P W f p) (f t i) ≤
      1 - ((q : ℝ) * avgU1 P f p (i - 1) + avgU1 P f p i) / (P : ℝ) := by
  have hP := F.hP
  have hPm1_pos : (0 : ℝ) < ((P - 1 : ℕ) : ℝ) := F.hPm1_pos_real
  have hPm1_cast : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
  have hsum_le : ∑ s ∈ range (P - 1), realCol q E (U1 P B W) p (f s i) ≤ ((P - 1 : ℕ) : ℝ) := by
    calc ∑ s ∈ range (P - 1), realCol q E (U1 P B W) p (f s i)
        ≤ ∑ _s ∈ range (P - 1), (1 : ℝ) := sum_le_sum fun s hs =>
          hp.columns _ (mem_union_left _ (mem_biUnion.mpr ⟨s, hs, F.f_mem (by have := mem_range.mp hs; omega) him⟩))
      _ = ((P - 1 : ℕ) : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have hcol_each : ∀ s ∈ range (P - 1),
      realCol q E (U1 P B W) p (f s i) =
        p (f s i) + (q : ℝ) * (p (f s (i - 1)) + realInW E W p (f 0 i)) := by
    intro s hs
    have hs' : s < P - 1 := mem_range.mp hs
    rw [realCol, realInW, F.sum_U1_split]
    congr 3
    · rw [← add_sum_erase _ _ hs]
      have hself : ∑ j ∈ range m, (if E (f s j) (f s i) = true then p (f s j) else 0) = p (f s (i - 1)) := by
        rw [sum_eq_single (i - 1)]
        · have hedge : E (f s (i - 1)) (f s i) = true :=
            ((F.chain s (by omega)).edge (i - 1) ((F.card s (by omega)).symm ▸ (by omega))
              i ((F.card s (by omega)).symm ▸ him)).mpr (by omega)
          rw [ite_eq_left hedge]
        · intro j hj hne_j
          have hfalse : E (f s j) (f s i) = false := Bool.eq_false_iff.mpr fun h => by
            have := ((F.chain s (by omega)).edge j ((F.card s (by omega)).symm ▸ mem_range.mp hj)
              i ((F.card s (by omega)).symm ▸ him)).mp h
            omega
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
      have hoth : ∑ u ∈ (range (P - 1)).erase s, ∑ j ∈ range m,
          (if E (f u j) (f s i) = true then p (f u j) else 0) = 0 := by
        refine sum_eq_zero fun u hu => sum_eq_zero fun j hj => ?_
        have hu' : u < P - 1 := mem_range.mp (mem_erase.mp hu).2
        have hne := (mem_erase.mp hu).1
        have hfalse : E (f u j) (f s i) = false := Bool.eq_false_iff.mpr fun h => by
          have := ((F.cross u (by omega) s (by omega) hne j (mem_range.mp hj) i him).mp h).2
          omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [hself, hoth, add_zero]
    · exact sum_congr rfl fun w hw => by rw [F.inW s (by omega) i him w hw]
  rw [sum_congr rfl hcol_each, sum_add_distrib, ← mul_sum, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul, hPm1_cast] at hsum_le
  have hSi : ∑ s ∈ range (P - 1), p (f s i) = ((P : ℝ) - 1) * avgU1 P f p i := by
    rw [avgU1, ← hPm1_cast, mul_div_cancel₀ _ hPm1_pos.ne']
  have hSim : ∑ s ∈ range (P - 1), p (f s (i - 1)) = ((P : ℝ) - 1) * avgU1 P f p (i - 1) := by
    rw [avgU1, ← hPm1_cast, mul_div_cancel₀ _ hPm1_pos.ne']
  rw [hSi, hSim] at hsum_le
  have hPm1_gt : (0 : ℝ) < (P : ℝ) - 1 := by linarith [hPm1_cast, hPm1_pos]
  have havg_col : avgU1 P f p i + (q : ℝ) * (avgU1 P f p (i - 1) + realInW E W p (f 0 i)) ≤ 1 := by
    have hmul : ((P : ℝ) - 1) * (avgU1 P f p i + (q : ℝ) * (avgU1 P f p (i - 1) + realInW E W p (f 0 i))) ≤
        ((P : ℝ) - 1) * 1 := by
      have heq : ((P : ℝ) - 1) * (avgU1 P f p i + (q : ℝ) * (avgU1 P f p (i - 1) + realInW E W p (f 0 i))) =
          ((P : ℝ) - 1) * avgU1 P f p i + (q : ℝ) * (((P : ℝ) - 1) * avgU1 P f p (i - 1) +
            ((P : ℝ) - 1) * realInW E W p (f 0 i)) := by ring
      rw [heq]; linarith
    exact le_of_mul_le_mul_left hmul hPm1_gt
  rw [liftU1, F.realCol_liftCore_pos _ _ ht hi1 him, hSi, hSim]
  have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  have hdiff : ((P : ℝ) - 1) * avgU1 P f p i / (P : ℝ) +
      (q : ℝ) * (((P : ℝ) - 1) * avgU1 P f p (i - 1) / (P : ℝ) + realInW E W p (f 0 i)) =
      (avgU1 P f p i + (q : ℝ) * (avgU1 P f p (i - 1) + realInW E W p (f 0 i))) -
      ((q : ℝ) * avgU1 P f p (i - 1) + avgU1 P f p i) / (P : ℝ) := by
    field_simp [hP0]; ring
  rw [hdiff]
  linarith

/-! ### Lifted Dual 2: From `S_k = cutSub m f k W` (`1 ≤ k < m`) -/

/-- Lifted dual on `V` obtained from `RealDual q E (cutSub m f k W) 1 r`. -/
noncomputable def liftSk (m P : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ)
    (k : ℕ) (r : ℕ → ℝ) : ℕ → ℝ :=
  liftCore m P W f (fun i => r (cutRep f k i) / (P : ℝ)) r

lemma liftSk_nonneg (F : PetalFlower q m P E V W B f) {k : ℕ} {r : ℕ → ℝ}
    (hr : RealDual q E (cutSub m f k W) 1 r) :
    ∀ v ∈ V, 0 ≤ liftSk m P W f k r v := by
  refine F.liftCore_nonneg (fun i hi => div_nonneg
    (hr.nonneg _ (mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩))) F.hP_pos_real.le)
    (fun w hw => hr.nonneg w (mem_union_right _ hw))

lemma realMass_liftSk (F : PetalFlower q m P E V W B f) {k : ℕ} {r : ℕ → ℝ}
    (hr : RealDual q E (cutSub m f k W) 1 r) :
    realMass V (liftSk m P W f k r) = 1 := by
  rw [liftSk, F.realMass_liftCore]
  have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  calc (P : ℝ) * (∑ i ∈ range m, r (cutRep f k i) / (P : ℝ)) + realMass W r
      = (∑ i ∈ range m, r (cutRep f k i)) + ∑ w ∈ W, r w := by
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => mul_div_cancel₀ _ hP0
    _ = realMass (cutSub m f k W) r := (F.sum_cutSub_split k r).symm
    _ = 1 := hr.normalized

lemma realCol_liftSk_W (F : PetalFlower q m P E V W B f) {k : ℕ} {r : ℕ → ℝ}
    (hr : RealDual q E (cutSub m f k W) 1 r) {w : ℕ} (hw : w ∈ W) :
    realCol q E V (liftSk m P W f k r) w ≤ 1 := by
  have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  have hcol : realCol q E V (liftSk m P W f k r) w = realCol q E (cutSub m f k W) r w := by
    rw [liftSk, F.realCol_liftCore_W _ _ hw]
    conv_rhs => rw [realCol, realInW, F.sum_cutSub_split k]
    congr 3
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [F.cutRep_outW hi' hw]
    by_cases he : E (f 0 i) w = true
    · rw [ite_eq_left he, ite_eq_left he, mul_div_cancel₀ _ hP0]
    · rw [ite_eq_right he, ite_eq_right he, mul_zero]
  rw [hcol]
  exact hr.columns w (mem_union_right _ hw)

lemma realCol_liftSk_zero (F : PetalFlower q m P E V W B f) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m) {r : ℕ → ℝ} (hr : RealDual q E (cutSub m f k W) 1 r)
    {t : ℕ} (ht : t < P) :
    realCol q E V (liftSk m P W f k r) (f t 0) ≤
      1 - (((P : ℝ) - 1) * r (cutRep f k 0) + (q : ℝ) * r (cutRep f k (m - 1))) / (P : ℝ) := by
  have hm := F.hm; have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  have hc0 := hr.columns (cutRep f k 0) (mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩))
  rw [realCol, realInW, F.sum_cutSub_split k] at hc0
  have hcore : ∑ i ∈ range m, (if E (cutRep f k i) (cutRep f k 0) = true then r (cutRep f k i) else 0) =
      r (cutRep f k (m - 1)) := by
    rw [sum_eq_single (m - 1)]
    · have hedge : E (cutRep f k (m - 1)) (cutRep f k 0) = true :=
        (F.cutRep_arc hk1 hkm (by omega) (by omega)).mpr (Or.inr ⟨rfl, rfl⟩)
      rw [ite_eq_left hedge]
    · intro i hi hne
      have hfalse : E (cutRep f k i) (cutRep f k 0) = false := Bool.eq_false_iff.mpr fun h => by
        rcases (F.cutRep_arc hk1 hkm (mem_range.mp hi) (by omega)).mp h with ⟨h0, _⟩ | ⟨hm1, _⟩
        · omega
        · exact hne hm1
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
  have hW : ∑ w ∈ W, (if E w (cutRep f k 0) = true then r w else 0) = realInW E W r (f 0 0) :=
    sum_congr rfl fun w hw => by rw [F.cutRep_inW (by omega) hw]
  rw [hcore, hW] at hc0
  rw [liftSk, F.realCol_liftCore_zero _ _ ht]
  have hdiff : r (cutRep f k 0) / (P : ℝ) +
      (q : ℝ) * (((P : ℝ) - 1) * (r (cutRep f k (m - 1)) / (P : ℝ)) + realInW E W r (f 0 0)) =
      (r (cutRep f k 0) + (q : ℝ) * (r (cutRep f k (m - 1)) + realInW E W r (f 0 0))) -
      (((P : ℝ) - 1) * r (cutRep f k 0) + (q : ℝ) * r (cutRep f k (m - 1))) / (P : ℝ) := by
    field_simp [hP0]; ring
  rw [hdiff]
  linarith

lemma realCol_liftSk_ne (F : PetalFlower q m P E V W B f) {k i : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m) (hi1 : 1 ≤ i) (him : i < m) (hnek : i ≠ k)
    {r : ℕ → ℝ} (hr : RealDual q E (cutSub m f k W) 1 r) {t : ℕ} (ht : t < P) :
    realCol q E V (liftSk m P W f k r) (f t i) ≤
      1 - (((P : ℝ) - 1) * ((q : ℝ) * r (cutRep f k (i - 1)) + r (cutRep f k i))) / (P : ℝ) := by
  have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  have hci := hr.columns (cutRep f k i) (mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr him, rfl⟩))
  rw [realCol, realInW, F.sum_cutSub_split k] at hci
  have hcore : ∑ j ∈ range m, (if E (cutRep f k j) (cutRep f k i) = true then r (cutRep f k j) else 0) =
      r (cutRep f k (i - 1)) := by
    rw [sum_eq_single (i - 1)]
    · have hedge : E (cutRep f k (i - 1)) (cutRep f k i) = true :=
        (F.cutRep_arc hk1 hkm (by omega) him).mpr (Or.inl ⟨by omega, hnek⟩)
      rw [ite_eq_left hedge]
    · intro j hj hne
      have hfalse : E (cutRep f k j) (cutRep f k i) = false := Bool.eq_false_iff.mpr fun h => by
        rcases (F.cutRep_arc hk1 hkm (mem_range.mp hj) him).mp h with ⟨heq, _⟩ | ⟨_, hi0⟩
        · omega
        · omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
  have hW : ∑ w ∈ W, (if E w (cutRep f k i) = true then r w else 0) = realInW E W r (f 0 i) :=
    sum_congr rfl fun w hw => by rw [F.cutRep_inW him hw]
  rw [hcore, hW] at hci
  rw [liftSk, F.realCol_liftCore_pos _ _ ht hi1 him]
  have hdiff : r (cutRep f k i) / (P : ℝ) +
      (q : ℝ) * (r (cutRep f k (i - 1)) / (P : ℝ) + realInW E W r (f 0 i)) =
      (r (cutRep f k i) + (q : ℝ) * (r (cutRep f k (i - 1)) + realInW E W r (f 0 i))) -
      (((P : ℝ) - 1) * ((q : ℝ) * r (cutRep f k (i - 1)) + r (cutRep f k i))) / (P : ℝ) := by
    field_simp [hP0]; ring
  rw [hdiff]
  linarith

lemma realCol_liftSk_eq (F : PetalFlower q m P E V W B f) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m) {r : ℕ → ℝ} (hr : RealDual q E (cutSub m f k W) 1 r)
    {t : ℕ} (ht : t < P) :
    realCol q E V (liftSk m P W f k r) (f t k) ≤
      1 + ((q : ℝ) * r (cutRep f k (k - 1)) - ((P : ℝ) - 1) * r (cutRep f k k)) / (P : ℝ) := by
  have hP0 : (P : ℝ) ≠ 0 := F.hP_pos_real.ne'
  have hck := hr.columns (cutRep f k k) (mem_union_left _ (mem_image.mpr ⟨k, mem_range.mpr hkm, rfl⟩))
  rw [realCol, realInW, F.sum_cutSub_split k] at hck
  have hcore : ∑ j ∈ range m, (if E (cutRep f k j) (cutRep f k k) = true then r (cutRep f k j) else 0) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hfalse : E (cutRep f k j) (cutRep f k k) = false := Bool.eq_false_iff.mpr fun h => by
      rcases (F.cutRep_arc hk1 hkm (mem_range.mp hj) hkm).mp h with ⟨_, hne⟩ | ⟨_, hk0⟩
      · exact hne rfl
      · omega
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  have hW : ∑ w ∈ W, (if E w (cutRep f k k) = true then r w else 0) = realInW E W r (f 0 k) :=
    sum_congr rfl fun w hw => by rw [F.cutRep_inW hkm hw]
  rw [hcore, zero_add, hW] at hck
  rw [liftSk, F.realCol_liftCore_pos _ _ ht hk1 hkm]
  have hdiff : r (cutRep f k k) / (P : ℝ) +
      (q : ℝ) * (r (cutRep f k (k - 1)) / (P : ℝ) + realInW E W r (f 0 k)) =
      (r (cutRep f k k) + (q : ℝ) * realInW E W r (f 0 k)) +
      ((q : ℝ) * r (cutRep f k (k - 1)) - ((P : ℝ) - 1) * r (cutRep f k k)) / (P : ℝ) := by
    field_simp [hP0]; ring
  rw [hdiff]
  linarith

/-! ### Convex Combination Helpers for `RealDual` -/

private lemma realMass_linear_comb (S : Finset ℕ) (I : Finset ℕ) (μ : ℕ → ℝ) (d : ℕ → ℕ → ℝ) :
    realMass S (fun v => ∑ k ∈ I, μ k * d k v) = ∑ k ∈ I, μ k * realMass S (d k) := by
  simp only [realMass, mul_sum]
  rw [sum_comm]

private lemma realCol_linear_comb (S : Finset ℕ) (I : Finset ℕ) (μ : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (v : ℕ) :
    realCol q E S (fun u => ∑ k ∈ I, μ k * d k u) v = ∑ k ∈ I, μ k * realCol q E S (d k) v := by
  simp only [realCol, realInW, mul_add, sum_add_distrib]
  congr 1
  have hite : ∀ u ∈ S, (if E u v = true then ∑ k ∈ I, μ k * d k u else 0) =
      ∑ k ∈ I, (if E u v = true then μ k * d k u else 0) := by
    intro u _
    by_cases h : E u v = true
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, sum_const_zero]
  rw [sum_congr rfl hite, sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  calc (q : ℝ) * ∑ u ∈ S, (if E u v = true then μ k * d k u else 0)
      = (q : ℝ) * ∑ u ∈ S, μ k * (if E u v = true then d k u else 0) := by
        congr 1; exact sum_congr rfl fun u _ => by split_ifs <;> ring
    _ = (q : ℝ) * (μ k * ∑ u ∈ S, if E u v = true then d k u else 0) := by rw [← mul_sum]
    _ = μ k * ((q : ℝ) * ∑ u ∈ S, if E u v = true then d k u else 0) := by ring

private lemma realDual_of_unnorm_comb {S I : Finset ℕ} {μ : ℕ → ℝ} {d : ℕ → ℕ → ℝ}
    (hμ_nn : ∀ k ∈ I, 0 ≤ μ k) (hμ_pos : 0 < ∑ k ∈ I, μ k)
    (hd_nn : ∀ k ∈ I, ∀ v ∈ S, 0 ≤ d k v)
    (hd_mass : ∀ k ∈ I, realMass S (d k) = 1)
    (hcol : ∀ v ∈ S, ∑ k ∈ I, μ k * realCol q E S (d k) v ≤ ∑ k ∈ I, μ k) :
    RealDual q E S 1 (fun v => ∑ k ∈ I, (μ k / ∑ j ∈ I, μ j) * d k v) := by
  let Z := ∑ j ∈ I, μ j
  have hZ : 0 < Z := hμ_pos
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact sum_nonneg fun k hk => mul_nonneg (div_nonneg (hμ_nn k hk) hZ.le) (hd_nn k hk v hv)
  · rw [realMass_linear_comb]
    calc ∑ k ∈ I, (μ k / Z) * realMass S (d k)
        = ∑ k ∈ I, μ k / Z := sum_congr rfl fun k hk => by rw [hd_mass k hk, mul_one]
      _ = (∑ k ∈ I, μ k) / Z := by rw [sum_div]
      _ = 1 := div_self hZ.ne'
  · intro v hv
    rw [realCol_linear_comb]
    have hfactor : ∑ k ∈ I, (μ k / Z) * realCol q E S (d k) v =
        (∑ k ∈ I, μ k * realCol q E S (d k) v) / Z := by
      rw [sum_div]
      exact sum_congr rfl fun k _ => div_mul_eq_mul_div _ _ _
    rw [hfactor, div_le_one hZ]
    exact hcol v hv

/-! ### Theorem 1: All-Odd-`q`, All-`P ≥ 3` Explicit `m`-Term Dual Mixing Certificate (`q^m ≤ (P - 1)^(m - 1)`) -/

/-- **All-Odd-`q` Explicit `m`-Term Dual Mixing Theorem:**
For EVERY odd `q = 2 * m - 1` (`2 ≤ m`) and EVERY `P ≥ 3` with `q ^ m ≤ (P - 1) ^ (m - 1)`,
`SmallRow q E (U1 P B W)` together with `SmallRow q E (cutSub m f k W)` for `1 ≤ k < m`
directly implies `SmallRow q E V` via an explicit closed-form `m`-term convex combination of
lifted duals — with ZERO `QFree`, ZERO `Sat`, ZERO `U₁`-flatness, and ZERO `SmallerSmallRow`
beyond those `m` specific subsets! -/
theorem petal_all_odd_q_dual_pow_smallRow (F : PetalFlower q m P E V W B f)
    (hpow : q ^ m ≤ (P - 1) ^ (m - 1))
    (hU1 : SmallRow q E (U1 P B W))
    (hSk : ∀ k, 1 ≤ k → k < m → SmallRow q E (cutSub m f k W)) :
    SmallRow q E V := by
  have hm := F.hm; have hP := F.hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := F.hq_pos_real
  have hP_pos : (0 : ℝ) < (P : ℝ) := F.hP_pos_real
  have hPm1_pos : (0 : ℝ) < (P : ℝ) - 1 := by
    have : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    linarith [F.hPm1_pos_real]
  obtain ⟨p, hp⟩ := realDual_of_smallRow hU1 F.U1_nonempty
  -- Extract a RealDual on each S_k for 1 ≤ k < m
  have hex : ∀ k : ℕ, ∃ r : ℕ → ℝ, (1 ≤ k ∧ k < m) → RealDual q E (cutSub m f k W) 1 r := by
    intro k
    by_cases hk : 1 ≤ k ∧ k < m
    · obtain ⟨r, hr⟩ := realDual_of_smallRow (hSk k hk.1 hk.2) (F.cutSub_nonempty k)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose rFam hrFam using hex
  -- First handle degenerate cases where a single lifted dual already has realCol ≤ 1 everywhere!
  by_cases hx0 : avgU1 P f p (m - 1) = 0
  · refine smallRow_of_realDual (p := liftU1 m P W f p)
      ⟨F.liftU1_nonneg hp, F.realMass_liftU1 hp, ?_⟩
    intro v hv
    rw [← F.cover] at hv
    rcases mem_union.mp hv with hvC | hvW
    · obtain ⟨t, ht, hvB⟩ := mem_biUnion.mp hvC
      have ht' := mem_range.mp ht
      obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hvB
      rw [F.card t ht'] at hi
      by_cases hi0 : i = 0
      · rw [hi0]
        have hc := F.realCol_liftU1_zero hp ht'
        have hx0_nn := F.avgU1_nonneg hp (by omega : 0 < m)
        rw [hx0, mul_zero, zero_sub] at hc
        have hneg : -(avgU1 P f p 0) / (P : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hP_pos.le
        linarith
      · have hc := F.realCol_liftU1_pos hp ht' (by omega) hi
        have hnn : 0 ≤ ((q : ℝ) * avgU1 P f p (i - 1) + avgU1 P f p i) / (P : ℝ) :=
          div_nonneg (add_nonneg (mul_nonneg hq_pos.le (F.avgU1_nonneg hp (by omega)))
            (F.avgU1_nonneg hp hi)) hP_pos.le
        linarith
    · exact F.realCol_liftU1_W hp hvW
  by_cases hr0 : ∃ k, 1 ≤ k ∧ k < m ∧ rFam k (cutRep f k (k - 1)) = 0
  · obtain ⟨k, hk1, hkm, hkz⟩ := hr0
    have hrk := hrFam k ⟨hk1, hkm⟩
    refine smallRow_of_realDual (p := liftSk m P W f k (rFam k))
      ⟨F.liftSk_nonneg hrk, F.realMass_liftSk hrk, ?_⟩
    intro v hv
    rw [← F.cover] at hv
    rcases mem_union.mp hv with hvC | hvW
    · obtain ⟨t, ht, hvB⟩ := mem_biUnion.mp hvC
      have ht' := mem_range.mp ht
      obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hvB
      rw [F.card t ht'] at hi
      have hr_nn : ∀ j < m, 0 ≤ rFam k (cutRep f k j) := fun j hj =>
        hrk.nonneg _ (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩))
      by_cases hi0 : i = 0
      · rw [hi0]
        have hc := F.realCol_liftSk_zero hk1 hkm hrk ht'
        have hnn : 0 ≤ (((P : ℝ) - 1) * rFam k (cutRep f k 0) + (q : ℝ) * rFam k (cutRep f k (m - 1))) / (P : ℝ) :=
          div_nonneg (add_nonneg (mul_nonneg hPm1_pos.le (hr_nn 0 (by omega)))
            (mul_nonneg hq_pos.le (hr_nn (m - 1) (by omega)))) hP_pos.le
        linarith
      · by_cases hik : i = k
        · rw [hik]
          have hc := F.realCol_liftSk_eq hk1 hkm hrk ht'
          rw [hkz, mul_zero, zero_sub] at hc
          have hneg : -(((P : ℝ) - 1) * rFam k (cutRep f k k)) / (P : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hPm1_pos.le (hr_nn k hkm))) hP_pos.le
          linarith
        · have hc := F.realCol_liftSk_ne hk1 hkm (by omega) hi hik hrk ht'
          have hnn : 0 ≤ (((P : ℝ) - 1) * ((q : ℝ) * rFam k (cutRep f k (i - 1)) + rFam k (cutRep f k i))) / (P : ℝ) :=
            div_nonneg (mul_nonneg hPm1_pos.le (add_nonneg (mul_nonneg hq_pos.le (hr_nn (i - 1) (by omega)))
              (hr_nn i hi))) hP_pos.le
          linarith
    · exact F.realCol_liftSk_W hrk hvW
  -- Non-degenerate case: x_{m-1} > 0 and rFam k (cutRep f k (k - 1)) > 0 for all 1 ≤ k < m
  push Not at hr0
  have hx_pos : 0 < avgU1 P f p (m - 1) :=
    lt_of_le_of_ne (F.avgU1_nonneg hp (by omega)) (Ne.symm hx0)
  have hr_pos : ∀ k, 1 ≤ k → k < m → 0 < rFam k (cutRep f k (k - 1)) := by
    intro k hk1 hkm
    have hrk := hrFam k ⟨hk1, hkm⟩
    have hnn := hrk.nonneg _ (mem_union_left _ (mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩))
    exact lt_of_le_of_ne hnn (Ne.symm (hr0 k hk1 hkm))
  -- Explicit closed-form positive weights μ_0 = 1 / x_{m-1}, μ_k = (q / (P - 1))^k / r_k(k - 1)
  let d : ℕ → ℕ → ℝ := fun k => if k = 0 then liftU1 m P W f p else liftSk m P W f k (rFam k)
  let μ : ℕ → ℝ := fun k =>
    if k = 0 then 1 / avgU1 P f p (m - 1)
    else ((q : ℝ) / ((P : ℝ) - 1)) ^ k / rFam k (cutRep f k (k - 1))
  have hμ_pos_each : ∀ k ∈ range m, 0 < μ k := by
    intro k hk
    have hkm := mem_range.mp hk
    by_cases hk0 : k = 0
    · simp only [μ, ite_eq_left hk0]; exact div_pos one_pos hx_pos
    · simp only [μ, ite_eq_right hk0]
      exact div_pos (pow_pos (div_pos hq_pos hPm1_pos) k) (hr_pos k (by omega) hkm)
  have hμ_nn : ∀ k ∈ range m, 0 ≤ μ k := fun k hk => (hμ_pos_each k hk).le
  have hμ_sum_pos : 0 < ∑ k ∈ range m, μ k :=
    sum_pos hμ_pos_each ⟨0, mem_range.mpr (by omega)⟩
  have hd_nn : ∀ k ∈ range m, ∀ v ∈ V, 0 ≤ d k v := by
    intro k hk v hv
    by_cases hk0 : k = 0
    · simp only [d, ite_eq_left hk0]; exact F.liftU1_nonneg hp v hv
    · simp only [d, ite_eq_right hk0]
      exact F.liftSk_nonneg (hrFam k ⟨by omega, mem_range.mp hk⟩) v hv
  have hd_mass : ∀ k ∈ range m, realMass V (d k) = 1 := by
    intro k hk
    by_cases hk0 : k = 0
    · simp only [d, ite_eq_left hk0]; exact F.realMass_liftU1 hp
    · simp only [d, ite_eq_right hk0]
      exact F.realMass_liftSk (hrFam k ⟨by omega, mem_range.mp hk⟩)
  -- Helper: upper bound on μ k * (realCol (d k) v - 1) for every k ∈ range m and v ∈ V
  have hcol_bound : ∀ v ∈ V, ∑ k ∈ range m, μ k * realCol q E V (d k) v ≤ ∑ k ∈ range m, μ k := by
    intro v hv
    -- Suffices to show ∑ k ∈ range m, μ k * (realCol (d k) v - 1) ≤ 0
    suffices hsub : ∑ k ∈ range m, μ k * (realCol q E V (d k) v - 1) ≤ 0 by
      have hrew : ∑ k ∈ range m, μ k * (realCol q E V (d k) v - 1) =
          (∑ k ∈ range m, μ k * realCol q E V (d k) v) - ∑ k ∈ range m, μ k := by
        simp only [mul_sub, mul_one, sum_sub_distrib]
      linarith
    rw [← F.cover] at hv
    rcases mem_union.mp hv with hvC | hvW
    · obtain ⟨t, ht, hvB⟩ := mem_biUnion.mp hvC
      have ht' := mem_range.mp ht
      obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hvB
      rw [F.card t ht'] at hi
      -- Bound each term k ∈ range m according to whether i = 0, 1 ≤ i < m - 1, or i = m - 1!
      by_cases hi0 : i = 0
      · -- At level i = 0: k = 0 contributes ≤ q / P; k = 1 contributes ≤ -q / P; all k ≥ 2 contribute ≤ 0!
        rw [hi0]
        have h0_mem : (0 : ℕ) ∈ range m := mem_range.mpr (by omega)
        have h1_mem : (1 : ℕ) ∈ (range m).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
        rw [← add_sum_erase _ _ h0_mem, ← add_sum_erase _ _ h1_mem]
        have ht0 : μ 0 * (realCol q E V (d 0) (f t 0) - 1) ≤ (q : ℝ) / (P : ℝ) := by
          simp only [μ, d, ↓reduceIte]
          have hc := F.realCol_liftU1_zero hp ht'
          have hnn0 := F.avgU1_nonneg hp (by omega : 0 < m)
          have hstep : realCol q E V (liftU1 m P W f p) (f t 0) - 1 ≤
              ((q : ℝ) * avgU1 P f p (m - 1)) / (P : ℝ) := by
            have hle : ((q : ℝ) * avgU1 P f p (m - 1) - avgU1 P f p 0) / (P : ℝ) ≤
                ((q : ℝ) * avgU1 P f p (m - 1)) / (P : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hP_pos.le
            linarith
          calc (1 / avgU1 P f p (m - 1)) * (realCol q E V (liftU1 m P W f p) (f t 0) - 1)
              ≤ (1 / avgU1 P f p (m - 1)) * (((q : ℝ) * avgU1 P f p (m - 1)) / (P : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep (div_nonneg zero_le_one hx_pos.le)
            _ = (q : ℝ) / (P : ℝ) := by field_simp [hx_pos.ne', hP_pos.ne']
        have ht1 : μ 1 * (realCol q E V (d 1) (f t 0) - 1) ≤ -((q : ℝ) / (P : ℝ)) := by
          simp only [μ, d, one_ne_zero, ↓reduceIte, pow_one, Nat.sub_self]
          have hr1 := hrFam 1 ⟨le_rfl, by omega⟩
          have hc := F.realCol_liftSk_zero (k := 1) le_rfl (by omega) hr1 ht'
          have hr_m1 := hr1.nonneg _ (mem_union_left _ (mem_image.mpr ⟨m - 1, mem_range.mpr (by omega), rfl⟩))
          have hstep : realCol q E V (liftSk m P W f 1 (rFam 1)) (f t 0) - 1 ≤
              -((((P : ℝ) - 1) * rFam 1 (cutRep f 1 0)) / (P : ℝ)) := by
            have hle : (((P : ℝ) - 1) * rFam 1 (cutRep f 1 0)) / (P : ℝ) ≤
                (((P : ℝ) - 1) * rFam 1 (cutRep f 1 0) + (q : ℝ) * rFam 1 (cutRep f 1 (m - 1))) / (P : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [mul_nonneg hq_pos.le hr_m1]) hP_pos.le
            linarith
          have hr10_pos : 0 < rFam 1 (cutRep f 1 0) := hr_pos 1 le_rfl (by omega)
          have hcoef_nn : 0 ≤ ((q : ℝ) / ((P : ℝ) - 1)) / rFam 1 (cutRep f 1 0) :=
            div_nonneg (div_nonneg hq_pos.le hPm1_pos.le) hr10_pos.le
          calc (((q : ℝ) / ((P : ℝ) - 1)) / rFam 1 (cutRep f 1 0)) *
                  (realCol q E V (liftSk m P W f 1 (rFam 1)) (f t 0) - 1)
              ≤ (((q : ℝ) / ((P : ℝ) - 1)) / rFam 1 (cutRep f 1 0)) *
                  (-((((P : ℝ) - 1) * rFam 1 (cutRep f 1 0)) / (P : ℝ))) :=
                mul_le_mul_of_nonneg_left hstep hcoef_nn
            _ = -((q : ℝ) / (P : ℝ)) := by
                field_simp [hPm1_pos.ne', hr10_pos.ne', hP_pos.ne']
        have hrest : ∑ k ∈ ((range m).erase 0).erase 1, μ k * (realCol q E V (d k) (f t 0) - 1) ≤ 0 := by
          refine sum_nonpos fun k hk => ?_
          have hk0 : k ≠ 0 := (mem_erase.mp (mem_erase.mp hk).2).1
          have hkm : k < m := mem_range.mp (mem_erase.mp (mem_erase.mp hk).2).2
          have hrk := hrFam k ⟨by omega, hkm⟩
          have hc := F.realCol_liftSk_zero (by omega) hkm hrk ht'
          have hr_nn0 := hrk.nonneg _ (mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩))
          have hr_nnm := hrk.nonneg _ (mem_union_left _ (mem_image.mpr ⟨m - 1, mem_range.mpr (by omega), rfl⟩))
          have hnonpos : realCol q E V (d k) (f t 0) - 1 ≤ 0 := by
            simp only [d, ite_eq_right hk0]
            have hnn : 0 ≤ (((P : ℝ) - 1) * rFam k (cutRep f k 0) + (q : ℝ) * rFam k (cutRep f k (m - 1))) / (P : ℝ) :=
              div_nonneg (add_nonneg (mul_nonneg hPm1_pos.le hr_nn0) (mul_nonneg hq_pos.le hr_nnm)) hP_pos.le
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn k (mem_range.mpr hkm)) hnonpos
        linarith
      · -- Level 1 ≤ i < m:
        -- Term k = i contributes ≤ (q / (P - 1))^i * q / P!
        -- If i + 1 < m: term k = i + 1 contributes ≤ -(q / (P - 1))^i * q / P; all others ≤ 0!
        -- If i = m - 1: term k = 0 contributes ≤ -1 / P, and (q / (P - 1))^(m-1) * q ≤ 1 by hpow!
        have hi1 : 1 ≤ i := by omega
        have hi_mem : i ∈ range m := mem_range.mpr hi
        have hti : μ i * (realCol q E V (d i) (f t i) - 1) ≤
            ((q : ℝ) / ((P : ℝ) - 1)) ^ i * (q : ℝ) / (P : ℝ) := by
          simp only [μ, d, ite_eq_right hi0]
          have hri := hrFam i ⟨hi1, hi⟩
          have hc := F.realCol_liftSk_eq hi1 hi hri ht'
          have hrii := hri.nonneg _ (mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩))
          have hstep : realCol q E V (liftSk m P W f i (rFam i)) (f t i) - 1 ≤
              ((q : ℝ) * rFam i (cutRep f i (i - 1))) / (P : ℝ) := by
            have hle : ((q : ℝ) * rFam i (cutRep f i (i - 1)) - ((P : ℝ) - 1) * rFam i (cutRep f i i)) / (P : ℝ) ≤
                ((q : ℝ) * rFam i (cutRep f i (i - 1))) / (P : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [mul_nonneg hPm1_pos.le hrii]) hP_pos.le
            linarith
          have hrip := hr_pos i hi1 hi
          have hcoef_nn : 0 ≤ ((q : ℝ) / ((P : ℝ) - 1)) ^ i / rFam i (cutRep f i (i - 1)) :=
            div_nonneg (pow_nonneg (div_nonneg hq_pos.le hPm1_pos.le) i) hrip.le
          calc (((q : ℝ) / ((P : ℝ) - 1)) ^ i / rFam i (cutRep f i (i - 1))) *
                  (realCol q E V (liftSk m P W f i (rFam i)) (f t i) - 1)
              ≤ (((q : ℝ) / ((P : ℝ) - 1)) ^ i / rFam i (cutRep f i (i - 1))) *
                  (((q : ℝ) * rFam i (cutRep f i (i - 1))) / (P : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep hcoef_nn
            _ = ((q : ℝ) / ((P : ℝ) - 1)) ^ i * (q : ℝ) / (P : ℝ) := by
                field_simp [hrip.ne', hP_pos.ne']
        have hnonpos_other : ∀ k ∈ range m, k ≠ i → μ k * (realCol q E V (d k) (f t i) - 1) ≤ 0 := by
          intro k hk hne
          have hkm := mem_range.mp hk
          by_cases hk0 : k = 0
          · simp only [d, ite_eq_left hk0]
            have hc := F.realCol_liftU1_pos hp ht' hi1 hi
            have hnn : 0 ≤ ((q : ℝ) * avgU1 P f p (i - 1) + avgU1 P f p i) / (P : ℝ) :=
              div_nonneg (add_nonneg (mul_nonneg hq_pos.le (F.avgU1_nonneg hp (by omega)))
                (F.avgU1_nonneg hp hi)) hP_pos.le
            exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn k hk) (by linarith)
          · simp only [d, ite_eq_right hk0]
            have hrk := hrFam k ⟨by omega, hkm⟩
            have hc := F.realCol_liftSk_ne (by omega) hkm hi1 hi hne.symm hrk ht'
            have hr_nn1 := hrk.nonneg _ (mem_union_left _ (mem_image.mpr ⟨i - 1, mem_range.mpr (by omega), rfl⟩))
            have hr_nn2 := hrk.nonneg _ (mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩))
            have hnn : 0 ≤ (((P : ℝ) - 1) * ((q : ℝ) * rFam k (cutRep f k (i - 1)) + rFam k (cutRep f k i))) / (P : ℝ) :=
              div_nonneg (mul_nonneg hPm1_pos.le (add_nonneg (mul_nonneg hq_pos.le hr_nn1) hr_nn2)) hP_pos.le
            exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn k hk) (by linarith)
        by_cases him1 : i + 1 < m
        · -- Pair k = i with k = i + 1!
          have hip_mem : i + 1 ∈ (range m).erase i := mem_erase.mpr ⟨by omega, mem_range.mpr him1⟩
          rw [← add_sum_erase _ _ hi_mem, ← add_sum_erase _ _ hip_mem]
          have htip : μ (i + 1) * (realCol q E V (d (i + 1)) (f t i) - 1) ≤
              -(((q : ℝ) / ((P : ℝ) - 1)) ^ i * (q : ℝ) / (P : ℝ)) := by
            have hne0 : i + 1 ≠ 0 := by omega
            simp only [μ, d, ite_eq_right hne0, Nat.add_sub_cancel]
            have hrp := hrFam (i + 1) ⟨by omega, him1⟩
            have hc := F.realCol_liftSk_ne (k := i + 1) (by omega) him1 hi1 hi (by omega) hrp ht'
            have hrim := hrp.nonneg _ (mem_union_left _ (mem_image.mpr ⟨i - 1, mem_range.mpr (by omega), rfl⟩))
            have hstep : realCol q E V (liftSk m P W f (i + 1) (rFam (i + 1))) (f t i) - 1 ≤
                -((((P : ℝ) - 1) * rFam (i + 1) (cutRep f (i + 1) i)) / (P : ℝ)) := by
              have hle : (((P : ℝ) - 1) * rFam (i + 1) (cutRep f (i + 1) i)) / (P : ℝ) ≤
                  (((P : ℝ) - 1) * ((q : ℝ) * rFam (i + 1) (cutRep f (i + 1) (i - 1)) +
                    rFam (i + 1) (cutRep f (i + 1) i))) / (P : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hq_pos.le hrim]) hPm1_pos.le) hP_pos.le
              linarith
            have hrpp : 0 < rFam (i + 1) (cutRep f (i + 1) i) := hr_pos (i + 1) (by omega) him1
            have hcoef_nn : 0 ≤ ((q : ℝ) / ((P : ℝ) - 1)) ^ (i + 1) / rFam (i + 1) (cutRep f (i + 1) i) :=
              div_nonneg (pow_nonneg (div_nonneg hq_pos.le hPm1_pos.le) (i + 1)) hrpp.le
            have hsimp : (((q : ℝ) / ((P : ℝ) - 1)) ^ (i + 1) / rFam (i + 1) (cutRep f (i + 1) i)) *
                (-((((P : ℝ) - 1) * rFam (i + 1) (cutRep f (i + 1) i)) / (P : ℝ))) =
                -(((q : ℝ) / ((P : ℝ) - 1)) ^ i * (q : ℝ) / (P : ℝ)) := by
              rw [pow_succ]
              field_simp [hPm1_pos.ne', hrpp.ne', hP_pos.ne']
            calc (((q : ℝ) / ((P : ℝ) - 1)) ^ (i + 1) / rFam (i + 1) (cutRep f (i + 1) i)) *
                    (realCol q E V (liftSk m P W f (i + 1) (rFam (i + 1))) (f t i) - 1)
                ≤ (((q : ℝ) / ((P : ℝ) - 1)) ^ (i + 1) / rFam (i + 1) (cutRep f (i + 1) i)) *
                    (-((((P : ℝ) - 1) * rFam (i + 1) (cutRep f (i + 1) i)) / (P : ℝ))) :=
                  mul_le_mul_of_nonneg_left hstep hcoef_nn
              _ = -(((q : ℝ) / ((P : ℝ) - 1)) ^ i * (q : ℝ) / (P : ℝ)) := hsimp
          have hrest : ∑ k ∈ ((range m).erase i).erase (i + 1),
              μ k * (realCol q E V (d k) (f t i) - 1) ≤ 0 :=
            sum_nonpos fun k hk => hnonpos_other k (mem_erase.mp (mem_erase.mp hk).2).2
              (mem_erase.mp (mem_erase.mp hk).2).1
          linarith
        · -- i = m - 1: pair k = m - 1 with k = 0 and apply hpow : q^m ≤ (P - 1)^(m - 1)!
          have hi_eq : i = m - 1 := by omega
          have h0_mem : (0 : ℕ) ∈ (range m).erase i := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
          rw [← add_sum_erase _ _ hi_mem, ← add_sum_erase _ _ h0_mem]
          have ht0 : μ 0 * (realCol q E V (d 0) (f t i) - 1) ≤ -(1 / (P : ℝ)) := by
            simp only [μ, d, ↓reduceIte]
            have hc := F.realCol_liftU1_pos hp ht' hi1 hi
            have hstep : realCol q E V (liftU1 m P W f p) (f t i) - 1 ≤
                -(avgU1 P f p (m - 1) / (P : ℝ)) := by
              rw [hi_eq] at hc
              have hle : avgU1 P f p (m - 1) / (P : ℝ) ≤
                  ((q : ℝ) * avgU1 P f p (m - 1 - 1) + avgU1 P f p (m - 1)) / (P : ℝ) :=
                div_le_div_of_nonneg_right (by linarith [mul_nonneg hq_pos.le (F.avgU1_nonneg hp (by omega : m - 1 - 1 < m))]) hP_pos.le
              rw [hi_eq]; linarith
            calc (1 / avgU1 P f p (m - 1)) * (realCol q E V (liftU1 m P W f p) (f t i) - 1)
                ≤ (1 / avgU1 P f p (m - 1)) * (-(avgU1 P f p (m - 1) / (P : ℝ))) :=
                  mul_le_mul_of_nonneg_left hstep (div_nonneg zero_le_one hx_pos.le)
              _ = -(1 / (P : ℝ)) := by field_simp [hx_pos.ne', hP_pos.ne']
          have hrest : ∑ k ∈ ((range m).erase i).erase 0,
              μ k * (realCol q E V (d k) (f t i) - 1) ≤ 0 :=
            sum_nonpos fun k hk => hnonpos_other k (mem_erase.mp (mem_erase.mp hk).2).2
              (mem_erase.mp (mem_erase.mp hk).2).1
          have hpowR : (q : ℝ) ^ m ≤ ((P : ℝ) - 1) ^ (m - 1) := by
            have hcast : ((q ^ m : ℕ) : ℝ) ≤ (((P - 1) ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast hpow
            rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one] at hcast
            exact hcast
          have hratio_le : ((q : ℝ) / ((P : ℝ) - 1)) ^ i * (q : ℝ) ≤ 1 := by
            rw [hi_eq, div_pow, div_mul_eq_mul_div, ← pow_succ, show m - 1 + 1 = m by omega]
            exact (div_le_one (pow_pos hPm1_pos (m - 1))).mpr hpowR
          have hdiv_le : ((q : ℝ) / ((P : ℝ) - 1)) ^ i * (q : ℝ) / (P : ℝ) ≤ 1 / (P : ℝ) :=
            div_le_div_of_nonneg_right hratio_le hP_pos.le
          linarith
    · -- v ∈ W: EVERY lifted dual satisfies realCol ≤ 1 on W!
      refine sum_nonpos fun k hk => ?_
      have hkm := mem_range.mp hk
      have hle : realCol q E V (d k) v ≤ 1 := by
        by_cases hk0 : k = 0
        · simp only [d, ite_eq_left hk0]; exact F.realCol_liftU1_W hp hvW
        · simp only [d, ite_eq_right hk0]; exact F.realCol_liftSk_W (hrFam k ⟨by omega, hkm⟩) hvW
      exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn k hk) (by linarith)
  exact smallRow_of_realDual (realDual_of_unnorm_comb hμ_nn hμ_sum_pos hd_nn hd_mass hcol_bound)

/-! ### Theorem 2: Exact `q = 3, m = 2` All-`P ≥ 3` Two-Dual Mixing Squeeze (`U₁` + `S_bridge`) -/

/-- **Exact `q = 3, m = 2` Dual Mixing Squeeze (All `P ≥ 3`, Zero `U₁`-Flatness, Zero `Sat`):**
For ANY `P`-petal flower at `q = 3, m = 2`, ANY `RealDual 3 E (U1 P B W) 1 p` (with petal
averages `x₀ = avgU1 P f p 0`, `x₁ = avgU1 P f p 1`), and ANY `RealDual 3 E (cutSub 2 f 1 W) 1 r`
(`S_bridge = {f 0 0, f 1 1} ∪ W`, with `r₀ = r (f 0 0)`, `r₁ = r (f 1 1)`), `¬SmallRow 3 E V`
forces:
  `3 * P * r₀ * x₀ + (10 - P) * r₁ * x₀ + 3 * P * r₁ * x₁ < (10 - P) * r₀ * x₁`. -/
theorem petal_q3_dual_mixing_squeeze (F : PetalFlower 3 2 P E V W B f)
    {p r : ℕ → ℝ}
    (hp : RealDual 3 E (U1 P B W) 1 p)
    (hr : RealDual 3 E (cutSub 2 f 1 W) 1 r)
    (hbad : ¬ SmallRow 3 E V) :
    3 * (P : ℝ) * r (f 0 0) * avgU1 P f p 0 +
      (10 - (P : ℝ)) * r (f 1 1) * avgU1 P f p 0 +
      3 * (P : ℝ) * r (f 1 1) * avgU1 P f p 1 <
      (10 - (P : ℝ)) * r (f 0 0) * avgU1 P f p 1 := by
  have hP := F.hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := F.hP_pos_real
  have hPm1_pos : (0 : ℝ) < (P : ℝ) - 1 := by
    have : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    linarith [F.hPm1_pos_real]
  set x0 := avgU1 P f p 0
  set x1 := avgU1 P f p 1
  set r0 := r (f 0 0)
  set r1 := r (f 1 1)
  have hx0_nn : 0 ≤ x0 := F.avgU1_nonneg hp (by omega)
  have hx1_nn : 0 ≤ x1 := F.avgU1_nonneg hp (by omega)
  have hcut0 : cutRep f 1 0 = f 0 0 := by simp [cutRep]
  have hcut1 : cutRep f 1 1 = f 1 1 := by simp [cutRep]
  have hr0_nn : 0 ≤ r0 := by
    dsimp only [r0]; rw [← hcut0]; exact hr.nonneg _ (mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩))
  have hr1_nn : 0 ≤ r1 := by
    dsimp only [r1]; rw [← hcut1]; exact hr.nonneg _ (mem_union_left _ (mem_image.mpr ⟨1, mem_range.mpr (by omega), rfl⟩))
  -- Exact excess/slack quantities (scaled by P):
  -- liftU1: at 0: +(3*x1 - x0)/P; at 1: -(3*x0 + x1)/P
  -- liftSk 1: at 0: -((P - 1)*r0 + 3*r1)/P; at 1: +(3*r0 - (P - 1)*r1)/P
  set E0 := 3 * x1 - x0
  set S1 := 3 * x0 + x1
  set S0 := ((P : ℝ) - 1) * r0 + 3 * r1
  set E1 := 3 * r0 - ((P : ℝ) - 1) * r1
  have hS1_nn : 0 ≤ S1 := by linarith
  have hS0_nn : 0 ≤ S0 := add_nonneg (mul_nonneg hPm1_pos.le hr0_nn) (by linarith)
  -- Helper: any nonnegative (μ0, μ1) with μ0 + μ1 > 0, μ0 * E0 ≤ μ1 * S0, μ1 * E1 ≤ μ0 * S1 gives SmallRow 3 E V!
  have hmix_kill : ∀ μ0 μ1 : ℝ, 0 ≤ μ0 → 0 ≤ μ1 → 0 < μ0 + μ1 →
      μ0 * E0 ≤ μ1 * S0 → μ1 * E1 ≤ μ0 * S1 → False := by
    intro μ0 μ1 hμ0 hμ1 hsum h0 h1
    let d : ℕ → ℕ → ℝ := fun k => if k = 0 then liftU1 2 P W f p else liftSk 2 P W f 1 r
    let μ : ℕ → ℝ := fun k => if k = 0 then μ0 else μ1
    have hμ_nn : ∀ k ∈ range 2, 0 ≤ μ k := by
      intro k _; by_cases hk : k = 0
      · simp only [μ, ite_eq_left hk]; exact hμ0
      · simp only [μ, ite_eq_right hk]; exact hμ1
    have hμ_sum : ∑ k ∈ range 2, μ k = μ0 + μ1 := by
      rw [sum_range_succ, sum_range_one]; simp [μ]
    have hd_nn : ∀ k ∈ range 2, ∀ v ∈ V, 0 ≤ d k v := by
      intro k _ v hv; by_cases hk : k = 0
      · simp only [d, ite_eq_left hk]; exact F.liftU1_nonneg hp v hv
      · simp only [d, ite_eq_right hk]; exact F.liftSk_nonneg hr v hv
    have hd_mass : ∀ k ∈ range 2, realMass V (d k) = 1 := by
      intro k _; by_cases hk : k = 0
      · simp only [d, ite_eq_left hk]; exact F.realMass_liftU1 hp
      · simp only [d, ite_eq_right hk]; exact F.realMass_liftSk hr
    have hcol : ∀ v ∈ V, ∑ k ∈ range 2, μ k * realCol 3 E V (d k) v ≤ ∑ k ∈ range 2, μ k := by
      intro v hv
      rw [sum_range_succ, sum_range_one, hμ_sum]
      simp only [μ, d, ↓reduceIte, one_ne_zero]
      rw [← F.cover] at hv
      rcases mem_union.mp hv with hvC | hvW
      · obtain ⟨t, ht, hvB⟩ := mem_biUnion.mp hvC
        have ht' := mem_range.mp ht
        obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hvB
        rw [F.card t ht'] at hi
        by_cases hi0 : i = 0
        · rw [hi0]
          have hcU := F.realCol_liftU1_zero hp ht'
          have hcS := F.realCol_liftSk_zero (k := 1) le_rfl (by omega) hr ht'
          rw [hcut0, hcut1] at hcS
          have hmulU := mul_le_mul_of_nonneg_left hcU hμ0
          have hmulS := mul_le_mul_of_nonneg_left hcS hμ1
          rw [mul_add, mul_one] at hmulU
          rw [mul_sub, mul_one] at hmulS
          have hcancel : μ0 * (E0 / (P : ℝ)) - μ1 * (S0 / (P : ℝ)) ≤ 0 := by
            rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hP_pos.le
          dsimp only [E0, S0, x0, x1, r0, r1] at hcancel
          norm_num at hmulU hmulS
          linarith
        · have hi1 : i = 1 := by omega
          rw [hi1]
          have hcU := F.realCol_liftU1_pos hp ht' (i := 1) le_rfl (by decide)
          have hcS := F.realCol_liftSk_eq (k := 1) le_rfl (by omega) hr ht'
          rw [hcut0, hcut1] at hcS
          have hmulU := mul_le_mul_of_nonneg_left hcU hμ0
          have hmulS := mul_le_mul_of_nonneg_left hcS hμ1
          rw [mul_sub, mul_one] at hmulU
          rw [mul_add, mul_one] at hmulS
          have hcancel : μ1 * (E1 / (P : ℝ)) - μ0 * (S1 / (P : ℝ)) ≤ 0 := by
            rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hP_pos.le
          dsimp only [E1, S1, x0, x1, r0, r1] at hcancel
          norm_num at hmulU hmulS
          linarith
      · have hcU := F.realCol_liftU1_W hp hvW
        have hcS := F.realCol_liftSk_W hr hvW
        have hmulU := mul_le_mul_of_nonneg_left hcU hμ0
        have hmulS := mul_le_mul_of_nonneg_left hcS hμ1
        linarith
    exact hbad (smallRow_of_realDual (realDual_of_unnorm_comb hμ_nn (hμ_sum.symm ▸ hsum) hd_nn hd_mass hcol))
  -- Therefore E0 > 0 and E1 > 0
  have hE0_pos : 0 < E0 := by
    by_contra hle; push Not at hle
    exact hmix_kill 1 0 zero_le_one le_rfl (by linarith) (by linarith) (by linarith)
  have hE1_pos : 0 < E1 := by
    by_contra hle; push Not at hle
    exact hmix_kill 0 1 le_rfl zero_le_one (by linarith) (by linarith) (by linarith)
  -- Plug μ0 = S0 + E1 > 0? Even simpler: μ0 = S0, μ1 = E0 gives μ0 * E0 = μ1 * S0!
  -- So μ1 * E1 ≤ μ0 * S1 would fail ONLY if E0 * E1 > S0 * S1!
  have hprod : S0 * S1 < E0 * E1 := by
    by_contra hle; push Not at hle
    exact hmix_kill S0 E0 hS0_nn hE0_pos.le (by linarith) (by ring_nf; exact le_rfl) (by linarith)
  -- Expand E0 * E1 - S0 * S1 = (10 - P)*r0*x1 - 3*P*r0*x0 - (10 - P)*r1*x0 - 3*P*r1*x1!
  have hid : E0 * E1 - S0 * S1 =
      (10 - (P : ℝ)) * r0 * x1 -
      (3 * (P : ℝ) * r0 * x0 + (10 - (P : ℝ)) * r1 * x0 + 3 * (P : ℝ) * r1 * x1) := by
    dsimp only [E0, E1, S0, S1]; ring
  linarith

/-- **Pure 2-Dual Proof of `P ≤ 9` at `q = 3`:**
For EVERY `10 ≤ P`, `SmallRow 3 E (U1 P B W)` and `SmallRow 3 E (cutSub 2 f 1 W)` ALONE
imply `SmallRow 3 E V`! -/
theorem petal_q3_ge_ten_smallRow (F : PetalFlower 3 2 P E V W B f) (hP10 : 10 ≤ P)
    (hU1 : SmallRow 3 E (U1 P B W)) (hSbr : SmallRow 3 E (cutSub 2 f 1 W)) :
    SmallRow 3 E V := by
  have hpow : 3 ^ 2 ≤ (P - 1) ^ (2 - 1) := by
    norm_num
    omega
  exact F.petal_all_odd_q_dual_pow_smallRow hpow hU1 (fun k hk1 hk2 => by
    have hk : k = 1 := by omega
    rw [hk]; exact hSbr)

/-- **Quantitative Ratio Squeeze for `3 ≤ P ≤ 9` at `q = 3` (Zero `U₁`-Flatness!):**
`¬SmallRow 3 E V` forces BOTH `3 * P * x₀ < (10 - P) * x₁` and `3 * P * r₁ < (10 - P) * r₀`.
At `P = 3`, this gives `9 * x₀ < 7 * x₁` and `9 * r₁ < 7 * r₀` unconditionally! -/
theorem petal_q3_dual_ratio_squeeze (F : PetalFlower 3 2 P E V W B f) (hP9 : P ≤ 9)
    {p r : ℕ → ℝ}
    (hp : RealDual 3 E (U1 P B W) 1 p)
    (hr : RealDual 3 E (cutSub 2 f 1 W) 1 r)
    (hbad : ¬ SmallRow 3 E V) :
    3 * (P : ℝ) * avgU1 P f p 0 < (10 - (P : ℝ)) * avgU1 P f p 1 ∧
    3 * (P : ℝ) * r (f 1 1) < (10 - (P : ℝ)) * r (f 0 0) := by
  have hsq := F.petal_q3_dual_mixing_squeeze hp hr hbad
  have h10_pos : (0 : ℝ) < 10 - (P : ℝ) := by
    have : (P : ℝ) ≤ 9 := by exact_mod_cast hP9
    linarith
  have hx0 := F.avgU1_nonneg hp (by omega : 0 < 2)
  have hx1 := F.avgU1_nonneg hp (by omega : 1 < 2)
  have hcut0 : cutRep f 1 0 = f 0 0 := by simp [cutRep]
  have hcut1 : cutRep f 1 1 = f 1 1 := by simp [cutRep]
  have hr0 : 0 ≤ r (f 0 0) := by
    rw [← hcut0]; exact hr.nonneg _ (mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩))
  have hr1 : 0 ≤ r (f 1 1) := by
    rw [← hcut1]; exact hr.nonneg _ (mem_union_left _ (mem_image.mpr ⟨1, mem_range.mpr (by omega), rfl⟩))
  have h3P_nn : (0 : ℝ) ≤ 3 * (P : ℝ) := mul_nonneg (by norm_num) F.hP_pos_real.le
  have ht1 : 0 ≤ (10 - (P : ℝ)) * r (f 1 1) * avgU1 P f p 0 :=
    mul_nonneg (mul_nonneg h10_pos.le hr1) hx0
  have ht2 : 0 ≤ 3 * (P : ℝ) * r (f 1 1) * avgU1 P f p 1 :=
    mul_nonneg (mul_nonneg h3P_nn hr1) hx1
  have ht3 : 0 ≤ 3 * (P : ℝ) * r (f 0 0) * avgU1 P f p 0 :=
    mul_nonneg (mul_nonneg h3P_nn hr0) hx0
  have hr0_pos : 0 < r (f 0 0) := by
    by_contra hle; push Not at hle
    have h0 : r (f 0 0) = 0 := le_antisymm hle hr0
    rw [h0] at hsq
    simp only [mul_zero, zero_mul, zero_add] at hsq
    linarith
  have hx1_pos : 0 < avgU1 P f p 1 := by
    by_contra hle; push Not at hle
    have h0 : avgU1 P f p 1 = 0 := le_antisymm hle hx1
    rw [h0] at hsq
    simp only [mul_zero, add_zero] at hsq
    linarith
  constructor
  · have hmul : r (f 0 0) * (3 * (P : ℝ) * avgU1 P f p 0) < r (f 0 0) * ((10 - (P : ℝ)) * avgU1 P f p 1) := by
      have heqL : r (f 0 0) * (3 * (P : ℝ) * avgU1 P f p 0) = 3 * (P : ℝ) * r (f 0 0) * avgU1 P f p 0 := by ring
      have heqR : r (f 0 0) * ((10 - (P : ℝ)) * avgU1 P f p 1) = (10 - (P : ℝ)) * r (f 0 0) * avgU1 P f p 1 := by ring
      rw [heqL, heqR]; linarith
    exact lt_of_mul_lt_mul_left hmul hr0_pos.le
  · have hmul : avgU1 P f p 1 * (3 * (P : ℝ) * r (f 1 1)) < avgU1 P f p 1 * ((10 - (P : ℝ)) * r (f 0 0)) := by
      have heqL : avgU1 P f p 1 * (3 * (P : ℝ) * r (f 1 1)) = 3 * (P : ℝ) * r (f 1 1) * avgU1 P f p 1 := by ring
      have heqR : avgU1 P f p 1 * ((10 - (P : ℝ)) * r (f 0 0)) = (10 - (P : ℝ)) * r (f 0 0) * avgU1 P f p 1 := by ring
      rw [heqL, heqR]; linarith
    exact lt_of_mul_lt_mul_left hmul hx1_pos.le

/-! ## Part II — Exact `q = 3` (`0-1` Digraph) Entry/Exit Disjointness & Mass-Floor Closure (All `P ≥ 3`) -/

/-- Exact `P`-petal symmetrization of any weighting `w : ℕ → ℚ` on `V`. -/
def symWeight (m P : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) (w : ℕ → ℚ) (v : ℕ) : ℚ :=
  if v ∈ W then w v
  else ∑ t ∈ range P, ∑ i ∈ range m, if v = f t i then (∑ s ∈ range P, w (f s i)) / (P : ℚ) else 0

lemma symWeight_on_W (_F : PetalFlower q m P E V W B f) (w : ℕ → ℚ) {u : ℕ} (hu : u ∈ W) :
    symWeight m P W f w u = w u := by
  simp only [symWeight, ite_eq_left hu]

lemma symWeight_on_f (F : PetalFlower q m P E V W B f) (w : ℕ → ℚ)
    {t i : ℕ} (ht : t < P) (hi : i < m) :
    symWeight m P W f w (f t i) = (∑ s ∈ range P, w (f s i)) / (P : ℚ) := by
  simp only [symWeight, ite_eq_right (F.f_not_W ht hi)]
  rw [sum_eq_single t]
  · rw [sum_eq_single i]
    · simp only [↓reduceIte]
    · intro j hj hne
      have hne' : f t i ≠ f t j := fun h => hne ((F.f_inj ht ht hi (mem_range.mp hj) h).2.symm)
      simp only [ite_eq_right hne']
    · intro hi0; exact absurd (mem_range.mpr hi) hi0
  · intro s hs hne
    refine sum_eq_zero fun j hj => ?_
    have hne' : f t i ≠ f s j := fun h => hne ((F.f_inj ht (mem_range.mp hs) hi (mem_range.mp hj) h).1.symm)
    simp only [ite_eq_right hne']
  · intro ht0; exact absurd (mem_range.mpr ht) ht0

lemma symWeight_petal_eq (F : PetalFlower q m P E V W B f) (w : ℕ → ℚ)
    {t i : ℕ} (ht : t < P) (hi : i < m) :
    symWeight m P W f w (f t i) = symWeight m P W f w (f 0 i) := by
  have hP := F.hP
  rw [F.symWeight_on_f w ht hi, F.symWeight_on_f w (by omega) hi]

lemma symWeight_pos (F : PetalFlower q m P E V W B f) {w : ℕ → ℚ}
    (hpos : ∀ v ∈ V, 0 < w v) :
    ∀ v ∈ V, 0 < symWeight m P W f w v := by
  have hP := F.hP
  have hPQ : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (by omega : 0 < P)
  intro v hv
  rw [← F.cover] at hv
  rcases mem_union.mp hv with hvC | hvW
  · obtain ⟨t, ht, hvB⟩ := mem_biUnion.mp hvC
    have ht' := mem_range.mp ht
    obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hvB
    rw [F.card t ht'] at hi
    rw [F.symWeight_on_f w ht' hi]
    exact div_pos (sum_pos (fun s hs => hpos _ (F.f_mem_V (mem_range.mp hs) hi)) ⟨0, mem_range.mpr (by omega)⟩) hPQ
  · rw [F.symWeight_on_W w hvW]; exact hpos v (F.ext_sub_V hvW)

lemma mass_symWeight (F : PetalFlower q m P E V W B f) (w : ℕ → ℚ) :
    mass V (symWeight m P W f w) = mass V w := by
  have hP := F.hP
  have hPQ : (P : ℚ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  simp only [mass, F.sum_V_split]
  congr 1
  · calc ∑ t ∈ range P, ∑ i ∈ range m, symWeight m P W f w (f t i)
        = ∑ _t ∈ range P, ∑ i ∈ range m, (∑ s ∈ range P, w (f s i)) / (P : ℚ) :=
          sum_congr rfl fun t ht => sum_congr rfl fun i hi =>
            F.symWeight_on_f w (mem_range.mp ht) (mem_range.mp hi)
      _ = (P : ℚ) * ∑ i ∈ range m, (∑ s ∈ range P, w (f s i)) / (P : ℚ) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
      _ = ∑ i ∈ range m, ∑ s ∈ range P, w (f s i) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => mul_div_cancel₀ _ hPQ
      _ = ∑ s ∈ range P, ∑ i ∈ range m, w (f s i) := sum_comm
  · exact sum_congr rfl fun u hu => F.symWeight_on_W w hu

/-- `symWeight` preserves strict row positivity on `V` (`row q E V (symWeight w) v > mass V (symWeight w)`). -/
lemma symWeight_strict (F : PetalFlower q m P E V W B f) {w : ℕ → ℚ}
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    ∀ v ∈ V, mass V (symWeight m P W f w) < WeightedSD.row q E V (symWeight m P W f w) v := by
  have hP := F.hP; have hm := F.hm
  have hPQ_pos : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (by omega : 0 < P)
  have hPQ : (P : ℚ) ≠ 0 := hPQ_pos.ne'
  rw [F.mass_symWeight]
  intro v hv
  rw [← F.cover] at hv
  rcases mem_union.mp hv with hvC | hvW
  · obtain ⟨t, ht, hvB⟩ := mem_biUnion.mp hvC
    have ht' := mem_range.mp ht
    obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hvB
    rw [F.card t ht'] at hi
    -- Average row q E V w (f s i) > mass V w over s ∈ range P!
    have hsum_gt : (P : ℚ) * mass V w < ∑ s ∈ range P, WeightedSD.row q E V w (f s i) := by
      calc (P : ℚ) * mass V w
          = ∑ _s ∈ range P, mass V w := by simp only [sum_const, card_range, nsmul_eq_mul]
        _ < ∑ s ∈ range P, WeightedSD.row q E V w (f s i) :=
          sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ fun s hs =>
            hstrict _ (F.f_mem_V (mem_range.mp hs) hi)
    -- Show P * row (symWeight w) (f t i) = ∑ s ∈ range P, row w (f s i)!
    have hrow_eq : (P : ℚ) * WeightedSD.row q E V (symWeight m P W f w) (f t i) =
        ∑ s ∈ range P, WeightedSD.row q E V w (f s i) := by
      have hout_W_eq : ∀ s < P, WeightedSD.outW E W (symWeight m P W f w) (f s i) = WeightedSD.outW E W w (f 0 i) := by
        intro s hs
        unfold WeightedSD.outW
        exact sum_congr rfl fun u hu => by rw [F.outW s hs i hi u hu, F.symWeight_on_W w hu]
      have hout_W_w : ∀ s < P, WeightedSD.outW E W w (f s i) = WeightedSD.outW E W w (f 0 i) := by
        intro s hs
        unfold WeightedSD.outW
        exact sum_congr rfl fun u hu => by rw [F.outW s hs i hi u hu]
      by_cases him : i + 1 < m
      · -- Internal arc f s i → f s (i + 1), no cross arcs!
        have hcore_sym : ∑ u ∈ range P, ∑ j ∈ range m,
            (if E (f t i) (f u j) = true then symWeight m P W f w (f u j) else 0) =
            (∑ s ∈ range P, w (f s (i + 1))) / (P : ℚ) := by
          rw [sum_eq_single t]
          · rw [sum_eq_single (i + 1)]
            · have hedge : E (f t i) (f t (i + 1)) = true :=
                ((F.chain t ht').edge i ((F.card t ht').symm ▸ hi)
                  (i + 1) ((F.card t ht').symm ▸ him)).mpr rfl
              rw [ite_eq_left hedge, F.symWeight_on_f w ht' him]
            · intro j hj hne
              have hfalse : E (f t i) (f t j) = false := Bool.eq_false_iff.mpr fun h =>
                hne (((F.chain t ht').edge i ((F.card t ht').symm ▸ hi)
                  j ((F.card t ht').symm ▸ mem_range.mp hj)).mp h)
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            · intro hmem; exact absurd (mem_range.mpr him) hmem
          · intro u hu hne
            refine sum_eq_zero fun j hj => ?_
            have hfalse : E (f t i) (f u j) = false := Bool.eq_false_iff.mpr fun h => by
              have := ((F.cross t ht' u (mem_range.mp hu) hne.symm i hi j (mem_range.mp hj)).mp h).1
              omega
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          · intro hmem; exact absurd (mem_range.mpr ht') hmem
        have hcore_w : ∀ s ∈ range P, ∑ u ∈ range P, ∑ j ∈ range m,
            (if E (f s i) (f u j) = true then w (f u j) else 0) = w (f s (i + 1)) := by
          intro s hs
          have hs' := mem_range.mp hs
          rw [sum_eq_single s]
          · rw [sum_eq_single (i + 1)]
            · have hedge : E (f s i) (f s (i + 1)) = true :=
                ((F.chain s hs').edge i ((F.card s hs').symm ▸ hi)
                  (i + 1) ((F.card s hs').symm ▸ him)).mpr rfl
              rw [ite_eq_left hedge]
            · intro j hj hne
              have hfalse : E (f s i) (f s j) = false := Bool.eq_false_iff.mpr fun h =>
                hne (((F.chain s hs').edge i ((F.card s hs').symm ▸ hi)
                  j ((F.card s hs').symm ▸ mem_range.mp hj)).mp h)
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            · intro hmem; exact absurd (mem_range.mpr him) hmem
          · intro u hu hne
            refine sum_eq_zero fun j hj => ?_
            have hfalse : E (f s i) (f u j) = false := Bool.eq_false_iff.mpr fun h => by
              have := ((F.cross s hs' u (mem_range.mp hu) hne.symm i hi j (mem_range.mp hj)).mp h).1
              omega
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          · intro hmem; exact absurd hs hmem
        have hLHS : WeightedSD.row q E V (symWeight m P W f w) (f t i) =
            (∑ s ∈ range P, w (f s i)) / (P : ℚ) +
              (q : ℚ) * ((∑ s ∈ range P, w (f s (i + 1))) / (P : ℚ) + WeightedSD.outW E W w (f 0 i)) := by
          rw [WeightedSD.row, F.symWeight_on_f w ht' hi, WeightedSD.outW, F.sum_V_split, hcore_sym]
          congr 3; exact hout_W_eq t ht'
        have hRHS : ∑ s ∈ range P, WeightedSD.row q E V w (f s i) =
            (∑ s ∈ range P, w (f s i)) +
              (q : ℚ) * ((∑ s ∈ range P, w (f s (i + 1))) + (P : ℚ) * WeightedSD.outW E W w (f 0 i)) := by
          have hterm : ∀ s ∈ range P, WeightedSD.row q E V w (f s i) =
              w (f s i) + (q : ℚ) * (w (f s (i + 1)) + WeightedSD.outW E W w (f 0 i)) := by
            intro s hs
            rw [WeightedSD.row, WeightedSD.outW, F.sum_V_split, hcore_w s hs]
            congr 3; exact hout_W_w s (mem_range.mp hs)
          rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_add_distrib,
            sum_const, card_range, nsmul_eq_mul]
        rw [hLHS, hRHS]
        field_simp [hPQ]
      · -- Last level i = m - 1: cross arcs f s (m - 1) → f u 0 for u ≠ s!
        have hi_eq : i = m - 1 := by omega
        have hcore_sym : ∑ u ∈ range P, ∑ j ∈ range m,
            (if E (f t i) (f u j) = true then symWeight m P W f w (f u j) else 0) =
            ((P : ℚ) - 1) * ((∑ s ∈ range P, w (f s 0)) / (P : ℚ)) := by
          rw [← add_sum_erase _ _ (mem_range.mpr ht')]
          have hself : ∑ j ∈ range m, (if E (f t i) (f t j) = true then symWeight m P W f w (f t j) else 0) = 0 := by
            refine sum_eq_zero fun j hj => ?_
            have hfalse : E (f t i) (f t j) = false := Bool.eq_false_iff.mpr fun h => by
              have hj' := mem_range.mp hj
              have := ((F.chain t ht').edge i ((F.card t ht').symm ▸ hi)
                j ((F.card t ht').symm ▸ hj')).mp h
              omega
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          have hoth : ∑ u ∈ (range P).erase t, ∑ j ∈ range m,
              (if E (f t i) (f u j) = true then symWeight m P W f w (f u j) else 0) =
              ((P : ℚ) - 1) * ((∑ s ∈ range P, w (f s 0)) / (P : ℚ)) := by
            calc ∑ u ∈ (range P).erase t, ∑ j ∈ range m,
                    (if E (f t i) (f u j) = true then symWeight m P W f w (f u j) else 0)
                = ∑ _u ∈ (range P).erase t, (∑ s ∈ range P, w (f s 0)) / (P : ℚ) := by
                  refine sum_congr rfl fun u hu => ?_
                  have hu' := mem_range.mp (mem_erase.mp hu).2
                  have hne := (mem_erase.mp hu).1
                  rw [sum_eq_single 0]
                  · have hedge : E (f t i) (f u 0) = true :=
                      (F.cross t ht' u hu' hne.symm i hi 0 (by omega)).mpr ⟨hi_eq, rfl⟩
                    rw [ite_eq_left hedge, F.symWeight_on_f w hu' (by omega)]
                  · intro j hj hne0
                    have hfalse : E (f t i) (f u j) = false := Bool.eq_false_iff.mpr fun h =>
                      hne0 ((F.cross t ht' u hu' hne.symm i hi j (mem_range.mp hj)).mp h).2
                    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
                  · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
              _ = (((P - 1 : ℕ) : ℚ)) * ((∑ s ∈ range P, w (f s 0)) / (P : ℚ)) := by
                  simp only [sum_const, card_erase_of_mem (mem_range.mpr ht'), card_range, nsmul_eq_mul]
              _ = ((P : ℚ) - 1) * ((∑ s ∈ range P, w (f s 0)) / (P : ℚ)) := by
                  rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
          rw [hself, zero_add, hoth]
        have hcore_w : ∀ s ∈ range P, ∑ u ∈ range P, ∑ j ∈ range m,
            (if E (f s i) (f u j) = true then w (f u j) else 0) =
            ∑ u ∈ (range P).erase s, w (f u 0) := by
          intro s hs
          have hs' := mem_range.mp hs
          rw [← add_sum_erase _ _ hs]
          have hself : ∑ j ∈ range m, (if E (f s i) (f s j) = true then w (f s j) else 0) = 0 := by
            refine sum_eq_zero fun j hj => ?_
            have hfalse : E (f s i) (f s j) = false := Bool.eq_false_iff.mpr fun h => by
              have hj' := mem_range.mp hj
              have := ((F.chain s hs').edge i ((F.card s hs').symm ▸ hi)
                j ((F.card s hs').symm ▸ hj')).mp h
              omega
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          rw [hself, zero_add]
          refine sum_congr rfl fun u hu => ?_
          have hu' := mem_range.mp (mem_erase.mp hu).2
          have hne := (mem_erase.mp hu).1
          rw [sum_eq_single 0]
          · have hedge : E (f s i) (f u 0) = true :=
              (F.cross s hs' u hu' hne.symm i hi 0 (by omega)).mpr ⟨hi_eq, rfl⟩
            rw [ite_eq_left hedge]
          · intro j hj hne0
            have hfalse : E (f s i) (f u j) = false := Bool.eq_false_iff.mpr fun h =>
              hne0 ((F.cross s hs' u hu' hne.symm i hi j (mem_range.mp hj)).mp h).2
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
        have hdouble : ∑ s ∈ range P, ∑ u ∈ (range P).erase s, w (f u 0) =
            ((P : ℚ) - 1) * ∑ u ∈ range P, w (f u 0) := by
          have hsplit : ∀ s ∈ range P,
              ∑ u ∈ (range P).erase s, w (f u 0) = (∑ u ∈ range P, w (f u 0)) - w (f s 0) := by
            intro s hs
            have := add_sum_erase (range P) (fun u => w (f u 0)) hs
            linarith
          rw [sum_congr rfl hsplit, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
          ring
        have hLHS : WeightedSD.row q E V (symWeight m P W f w) (f t i) =
            (∑ s ∈ range P, w (f s i)) / (P : ℚ) +
              (q : ℚ) * (((P : ℚ) - 1) * ((∑ s ∈ range P, w (f s 0)) / (P : ℚ)) + WeightedSD.outW E W w (f 0 i)) := by
          rw [WeightedSD.row, F.symWeight_on_f w ht' hi, WeightedSD.outW, F.sum_V_split, hcore_sym]
          congr 3; exact hout_W_eq t ht'
        have hRHS : ∑ s ∈ range P, WeightedSD.row q E V w (f s i) =
            (∑ s ∈ range P, w (f s i)) +
              (q : ℚ) * (((P : ℚ) - 1) * (∑ s ∈ range P, w (f s 0)) + (P : ℚ) * WeightedSD.outW E W w (f 0 i)) := by
          have hterm : ∀ s ∈ range P, WeightedSD.row q E V w (f s i) =
              w (f s i) + (q : ℚ) * ((∑ u ∈ (range P).erase s, w (f u 0)) + WeightedSD.outW E W w (f 0 i)) := by
            intro s hs
            rw [WeightedSD.row, WeightedSD.outW, F.sum_V_split, hcore_w s hs]
            congr 3; exact hout_W_w s (mem_range.mp hs)
          rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_add_distrib, hdouble,
            sum_const, card_range, nsmul_eq_mul]
        rw [hLHS, hRHS]
        field_simp [hPQ]
    rw [← hrow_eq] at hsum_gt
    exact lt_of_mul_lt_mul_left hsum_gt hPQ_pos.le
  · -- v ∈ W: row_V(symWeight w, v) = row_V(w, v) EXACTLY!
    have hrow_W : WeightedSD.row q E V (symWeight m P W f w) v = WeightedSD.row q E V w v := by
      rw [WeightedSD.row, WeightedSD.row, F.symWeight_on_W w hvW, WeightedSD.outW, WeightedSD.outW, F.sum_V_split, F.sum_V_split]
      congr 3
      · calc ∑ t ∈ range P, ∑ i ∈ range m, (if E v (f t i) = true then symWeight m P W f w (f t i) else 0)
            = ∑ _t ∈ range P, ∑ i ∈ range m, (if E v (f 0 i) = true then (∑ s ∈ range P, w (f s i)) / (P : ℚ) else 0) :=
              sum_congr rfl fun t ht => sum_congr rfl fun i hi => by
                rw [F.inW t (mem_range.mp ht) i (mem_range.mp hi) v hvW,
                  F.symWeight_on_f w (mem_range.mp ht) (mem_range.mp hi)]
          _ = (P : ℚ) * ∑ i ∈ range m, (if E v (f 0 i) = true then (∑ s ∈ range P, w (f s i)) / (P : ℚ) else 0) := by
              simp only [sum_const, card_range, nsmul_eq_mul]
          _ = ∑ i ∈ range m, ∑ s ∈ range P, (if E v (f s i) = true then w (f s i) else 0) := by
              rw [mul_sum]
              refine sum_congr rfl fun i hi => ?_
              have hi' := mem_range.mp hi
              by_cases he : E v (f 0 i) = true
              · rw [ite_eq_left he, mul_div_cancel₀ _ hPQ]
                exact sum_congr rfl fun s hs => by
                  rw [F.inW s (mem_range.mp hs) i hi' v hvW, ite_eq_left he]
              · have hfalse : E v (f 0 i) = false := Bool.eq_false_iff.mpr he
                rw [ite_eq_right he, mul_zero]
                symm
                refine sum_eq_zero fun s hs => ?_
                rw [F.inW s (mem_range.mp hs) i hi' v hvW, hfalse]
                simp only [Bool.false_eq_true, ↓reduceIte]
          _ = ∑ s ∈ range P, ∑ i ∈ range m, (if E v (f s i) = true then w (f s i) else 0) := sum_comm
      · exact sum_congr rfl fun u hu => by rw [F.symWeight_on_W w hu]
    rw [hrow_W]
    exact hstrict v (F.ext_sub_V hvW)

/-! ### `QFree(3)` Entry/Exit Disjointness and Forbidden Arcs in `W` (`q = 3, m = 2`, All `P ≥ 3`) -/

/-- **Theorem 3 (`q3_entry_exit_disjoint`):**
In ANY `QFree(3)` `P`-petal flower (`3 ≤ P`), the entry set `U₀ ∪ U₁` and the exit set
`V₀ ∪ V₁` are completely disjoint: no `w ∈ W` can have BOTH an arc from a petal AND an arc
to a petal! -/
theorem q3_entry_exit_disjoint (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3) :
    Disjoint (outN E W (f 0 0) ∪ outN E W (f 0 1)) (inN E W (f 0 0) ∪ inN E W (f 0 1)) := by
  have hP := F.hP
  refine disjoint_left.mpr fun u huIn huOut => ?_
  rcases mem_union.mp huIn with hu0 | hu1 <;> rcases mem_union.mp huOut with hv0 | hv1
  · -- f 0 0 → u → f 0 0 (2-cycle)
    have h0 := mem_outN.mp hu0; have h1 := mem_inN.mp hv0
    exact free (f 0 0) 2 (by decide) (by omega)
      (.step (F.ext_sub_V h0.1) h0.2 (.step (F.f_mem_V (by omega) (by omega)) h1.2 (.refl _)))
  · -- f 0 0 → u → f 1 1 → f 0 0 (3-cycle!)
    have h0 := mem_outN.mp hu0; have h1 := mem_inN.mp hv1
    have huf11 : E u (f 1 1) = true := (F.inW 1 (by omega) 1 (by omega) u h0.1).trans h1.2
    have hf11f00 : E (f 1 1) (f 0 0) = true :=
      (F.cross 1 (by omega) 0 (by omega) (by omega) 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
    exact free (f 0 0) 3 (by decide) (by omega)
      (.step (F.ext_sub_V h0.1) h0.2 (.step (F.f_mem_V (by omega) (by omega)) huf11
        (.step (F.f_mem_V (by omega) (by omega)) hf11f00 (.refl _))))
  · -- f 0 0 → f 0 1 → u → f 0 0 (3-cycle!)
    have h0 := mem_outN.mp hu1; have h1 := mem_inN.mp hv0
    have hf00f01 : E (f 0 0) (f 0 1) = true :=
      ((F.chain 0 (by omega)).edge 0 ((F.card 0 (by omega)).symm ▸ (by omega))
        1 ((F.card 0 (by omega)).symm ▸ (by omega))).mpr rfl
    exact free (f 0 0) 3 (by decide) (by omega)
      (.step (F.f_mem_V (by omega) (by omega)) hf00f01 (.step (F.ext_sub_V h0.1) h0.2
        (.step (F.f_mem_V (by omega) (by omega)) h1.2 (.refl _))))
  · -- f 0 1 → u → f 0 1 (2-cycle)
    have h0 := mem_outN.mp hu1; have h1 := mem_inN.mp hv1
    exact free (f 0 1) 2 (by decide) (by omega)
      (.step (F.ext_sub_V h0.1) h0.2 (.step (F.f_mem_V (by omega) (by omega)) h1.2 (.refl _)))

/-- No arc from `U₀` to `V₀` (`f 0 0 → u → v → f 0 0` is a 3-cycle). -/
theorem q3_no_arc_U0_V0 (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    {u v : ℕ} (hu : u ∈ outN E W (f 0 0)) (hv : v ∈ inN E W (f 0 0)) :
    E u v = false := by
  have hP := F.hP
  cases h : E u v
  · rfl
  · have h0 := mem_outN.mp hu; have h1 := mem_inN.mp hv
    exact (free (f 0 0) 3 (by decide) (by omega)
      (.step (F.ext_sub_V h0.1) h0.2 (.step (F.ext_sub_V h1.1) h
        (.step (F.f_mem_V (by omega) (by omega)) h1.2 (.refl _))))).elim

/-- No arc from `U₁` to `V₁` (`f 0 1 → u → v → f 0 1` is a 3-cycle). -/
theorem q3_no_arc_U1_V1 (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    {u v : ℕ} (hu : u ∈ outN E W (f 0 1)) (hv : v ∈ inN E W (f 0 1)) :
    E u v = false := by
  have hP := F.hP
  cases h : E u v
  · rfl
  · have h0 := mem_outN.mp hu; have h1 := mem_inN.mp hv
    exact (free (f 0 1) 3 (by decide) (by omega)
      (.step (F.ext_sub_V h0.1) h0.2 (.step (F.ext_sub_V h1.1) h
        (.step (F.f_mem_V (by omega) (by omega)) h1.2 (.refl _))))).elim

/-- Every entry vertex `u ∈ U₀ ∪ U₁` has all its out-neighbors inside `W` (`outN E V u ⊆ W`). -/
lemma q3_entry_outN_sub_W (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    {u : ℕ} (hu : u ∈ outN E W (f 0 0) ∪ outN E W (f 0 1)) :
    outN E V u ⊆ W := by
  have hP := F.hP
  have huW : u ∈ W := by
    rcases mem_union.mp hu with h0 | h1
    · exact (mem_outN.mp h0).1
    · exact (mem_outN.mp h1).1
  intro v hv
  obtain ⟨hvV, huv⟩ := mem_outN.mp hv
  rw [← F.cover] at hvV
  rcases mem_union.mp hvV with hvC | hvW
  · exfalso
    obtain ⟨t, ht, hvB⟩ := mem_biUnion.mp hvC
    have ht' := mem_range.mp ht
    obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hvB
    rw [F.card t ht'] at hi
    have huv0 : E u (f 0 i) = true := (F.inW t ht' i hi u huW).symm.trans huv
    have huOut : u ∈ inN E W (f 0 0) ∪ inN E W (f 0 1) := by
      by_cases hi0 : i = 0
      · rw [hi0] at huv0; exact mem_union_left _ (mem_inN.mpr ⟨huW, huv0⟩)
      · have hi1 : i = 1 := by omega
        rw [hi1] at huv0; exact mem_union_right _ (mem_inN.mpr ⟨huW, huv0⟩)
    exact disjoint_left.mp (F.q3_entry_exit_disjoint free) hu huOut
  · exact hvW

/-- `U₀ ∩ U₁` (`inBoth`) lies inside `FlatPeelReach.interior E V W 2` unconditionally. -/
theorem q3_inBoth_sub_interior_W (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3) :
    outN E W (f 0 0) ∩ outN E W (f 0 1) ⊆ interior E V W 2 := by
  intro u hu
  have hu0 := (mem_inter.mp hu).1; have hu1 := (mem_inter.mp hu).2
  have huW := (mem_outN.mp hu0).1
  have huIn : u ∈ outN E W (f 0 0) ∪ outN E W (f 0 1) := mem_union_left _ hu0
  refine mem_filter.mpr ⟨F.ext_sub_V huW, fun x hx => ?_⟩
  obtain ⟨hxV, k, hk, walk⟩ := mem_ball.mp hx
  cases walk with
  | refl => exact huW
  | @step _ v _ _ hvV huv tail =>
    have hvW : v ∈ W := F.q3_entry_outN_sub_W free huIn (mem_outN.mpr ⟨hvV, huv⟩)
    cases tail with
    | refl => exact hvW
    | step hxV' hvx tail2 =>
      cases tail2 with
      | refl =>
        by_contra hxW
        rw [← F.cover] at hxV'
        have hxC := (mem_union.mp hxV').resolve_right hxW
        obtain ⟨t, ht, hxB⟩ := mem_biUnion.mp hxC
        have ht' := mem_range.mp ht
        obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hxB
        rw [F.card t ht'] at hi
        have hvx0 : E v (f 0 i) = true := (F.inW t ht' i hi v hvW).symm.trans hvx
        by_cases hi0 : i = 0
        · rw [hi0] at hvx0
          exact Bool.noConfusion ((F.q3_no_arc_U0_V0 free hu0 (mem_inN.mpr ⟨hvW, hvx0⟩)).symm.trans huv)
        · have hi1 : i = 1 := by omega
          rw [hi1] at hvx0
          exact Bool.noConfusion ((F.q3_no_arc_U1_V1 free hu1 (mem_inN.mpr ⟨hvW, hvx0⟩)).symm.trans huv)
      | step _ _ _ => omega

/-- Layer `L_i = {f t i | t < P}` (`i < 2`). -/
def layer (P : ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) : Finset ℕ := (range P).image (fun t => f t i)

lemma layer_sub_V (F : PetalFlower q m P E V W B f) {i : ℕ} (hi : i < m) :
    layer P f i ⊆ V := by
  intro u hu
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
  exact F.f_mem_V (mem_range.mp ht) hi

lemma layer_card (F : PetalFlower q m P E V W B f) {i : ℕ} (hi : i < m) :
    (layer P f i).card = P := by
  rw [layer, card_image_of_injOn (fun s hs t ht heq =>
    (F.f_inj (mem_range.mp hs) (mem_range.mp ht) hi hi heq).1), card_range]

lemma disj_layer_W (F : PetalFlower q m P E V W B f) {i : ℕ} (hi : i < m) :
    Disjoint (layer P f i) W := by
  refine disjoint_left.mpr fun u hu huW => ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
  exact F.f_not_W (mem_range.mp ht) hi huW

/-- `U₀ ⊆ interior E V (V \ L₀) 2` and `U₁ ⊆ interior E V (V \ L₁) 2`. -/
lemma q3_outW_sub_interior_drop_layer (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    {i : ℕ} (hi : i < 2) :
    outN E W (f 0 i) ⊆ interior E V (V \ layer P f i) 2 := by
  intro u hu
  have huW := (mem_outN.mp hu).1
  have huIn : u ∈ outN E W (f 0 0) ∪ outN E W (f 0 1) := by
    by_cases hi0 : i = 0
    · rw [hi0] at hu; exact mem_union_left _ hu
    · have hi1 : i = 1 := by omega
      rw [hi1] at hu; exact mem_union_right _ hu
  refine mem_filter.mpr ⟨F.ext_sub_V huW, fun x hx => ?_⟩
  obtain ⟨hxV, k, hk, walk⟩ := mem_ball.mp hx
  refine mem_sdiff.mpr ⟨hxV, fun hxL => ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hxL
  have ht' := mem_range.mp ht
  cases walk with
  | refl => exact F.f_not_W ht' hi huW
  | @step _ v _ _ hvV huv tail =>
    have hvW : v ∈ W := F.q3_entry_outN_sub_W free huIn (mem_outN.mpr ⟨hvV, huv⟩)
    cases tail with
    | refl => exact F.f_not_W ht' hi hvW
    | step hxV' hvx tail2 =>
      cases tail2 with
      | refl =>
        have hvx0 : E v (f 0 i) = true := (F.inW t ht' i hi v hvW).symm.trans hvx
        by_cases hi0 : i = 0
        · rw [hi0] at hu hvx0
          exact Bool.noConfusion ((F.q3_no_arc_U0_V0 free hu (mem_inN.mpr ⟨hvW, hvx0⟩)).symm.trans huv)
        · have hi1 : i = 1 := by omega
          rw [hi1] at hu hvx0
          exact Bool.noConfusion ((F.q3_no_arc_U1_V1 free hu (mem_inN.mpr ⟨hvW, hvx0⟩)).symm.trans huv)
      | step _ _ _ => omega

/-! ### Petal Row Formulas and Weight Window for `q = 3, m = 2`, All `P ≥ 3` -/

lemma q3_sym_mass (F : PetalFlower 3 2 P E V W B f) {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i)) :
    mass V w = (P : ℚ) * (w (f 0 0) + w (f 0 1)) + mass W w := by
  simp only [mass, F.sum_V_split]
  congr 1
  calc ∑ t ∈ range P, ∑ i ∈ range 2, w (f t i)
      = ∑ _t ∈ range P, (w (f 0 0) + w (f 0 1)) :=
        sum_congr rfl fun t ht => by
          rw [sum_range_succ, sum_range_one, hsym t (mem_range.mp ht) 0 (by omega),
            hsym t (mem_range.mp ht) 1 (by omega)]
    _ = (P : ℚ) * (w (f 0 0) + w (f 0 1)) := by
        simp only [sum_const, card_range, nsmul_eq_mul]

lemma q3_sym_row0 (F : PetalFlower 3 2 P E V W B f) {w : ℕ → ℚ}
    (_hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i)) :
    WeightedSD.row 3 E V w (f 0 0) = w (f 0 0) + 3 * w (f 0 1) + 3 * mass (outN E W (f 0 0)) w := by
  have hP := F.hP
  rw [WeightedSD.row, WeightedSD.outW, F.sum_V_split, ← WeightedSD.outW, outW_eq_mass]
  have hcore : ∑ t ∈ range P, ∑ i ∈ range 2, (if E (f 0 0) (f t i) = true then w (f t i) else 0) = w (f 0 1) := by
    rw [sum_eq_single 0]
    · rw [sum_range_succ, sum_range_one]
      have h0 : E (f 0 0) (f 0 0) = false := Bool.eq_false_iff.mpr fun h => by
        have := ((F.chain 0 (by omega)).edge 0 ((F.card 0 (by omega)).symm ▸ (by omega))
          0 ((F.card 0 (by omega)).symm ▸ (by omega))).mp h; omega
      have h1 : E (f 0 0) (f 0 1) = true :=
        ((F.chain 0 (by omega)).edge 0 ((F.card 0 (by omega)).symm ▸ (by omega))
          1 ((F.card 0 (by omega)).symm ▸ (by omega))).mpr rfl
      rw [h0, h1]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    · intro t ht hne
      refine sum_eq_zero fun i hi => ?_
      have hfalse : E (f 0 0) (f t i) = false := Bool.eq_false_iff.mpr fun h => by
        have := ((F.cross 0 (by omega) t (mem_range.mp ht) hne.symm 0 (by omega) i (mem_range.mp hi)).mp h).1
        omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
  rw [hcore]; norm_num; ring

lemma q3_sym_row1 (F : PetalFlower 3 2 P E V W B f) {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i)) :
    WeightedSD.row 3 E V w (f 0 1) =
      w (f 0 1) + 3 * ((P : ℚ) - 1) * w (f 0 0) + 3 * mass (outN E W (f 0 1)) w := by
  have hP := F.hP
  rw [WeightedSD.row, WeightedSD.outW, F.sum_V_split, ← WeightedSD.outW, outW_eq_mass]
  have hcore : ∑ t ∈ range P, ∑ i ∈ range 2, (if E (f 0 1) (f t i) = true then w (f t i) else 0) =
      ((P : ℚ) - 1) * w (f 0 0) := by
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
    have hself : ∑ i ∈ range 2, (if E (f 0 1) (f 0 i) = true then w (f 0 i) else 0) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hfalse : E (f 0 1) (f 0 i) = false := Bool.eq_false_iff.mpr fun h => by
        have hi' := mem_range.mp hi
        have := ((F.chain 0 (by omega)).edge 1 ((F.card 0 (by omega)).symm ▸ (by omega))
          i ((F.card 0 (by omega)).symm ▸ hi')).mp h
        omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hoth : ∑ t ∈ (range P).erase 0, ∑ i ∈ range 2, (if E (f 0 1) (f t i) = true then w (f t i) else 0) =
        ((P : ℚ) - 1) * w (f 0 0) := by
      calc ∑ t ∈ (range P).erase 0, ∑ i ∈ range 2, (if E (f 0 1) (f t i) = true then w (f t i) else 0)
          = ∑ _t ∈ (range P).erase 0, w (f 0 0) := by
            refine sum_congr rfl fun t ht => ?_
            have ht' := mem_range.mp (mem_erase.mp ht).2
            have hne := (mem_erase.mp ht).1
            rw [sum_range_succ, sum_range_one]
            have h0 : E (f 0 1) (f t 0) = true :=
              (F.cross 0 (by omega) t ht' hne.symm 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
            have h1 : E (f 0 1) (f t 1) = false := Bool.eq_false_iff.mpr fun h => by
              have := ((F.cross 0 (by omega) t ht' hne.symm 1 (by omega) 1 (by omega)).mp h).2; omega
            rw [h0, h1, hsym t ht' 0 (by omega)]
            simp only [↓reduceIte, Bool.false_eq_true, add_zero]
        _ = (((P - 1 : ℕ) : ℚ)) * w (f 0 0) := by
            simp only [sum_const, card_erase_of_mem (mem_range.mpr (by omega : 0 < P)), card_range, nsmul_eq_mul]
        _ = ((P : ℚ) - 1) * w (f 0 0) := by
            rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    rw [hself, zero_add, hoth]
  rw [hcore]; norm_num; ring

/-- Any `q = 3` `P`-petal flower with `¬SmallRow 3 E V` has `U₀ ≠ ∅` (and in particular `W.Nonempty`). -/
lemma q3_U0_nonempty (F : PetalFlower 3 2 P E V W B f)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    (outN E W (f 0 0)).Nonempty := by
  have hP := F.hP
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hst0 := hstrict (f 0 0) (F.f_mem_V (by omega) (by omega))
  rw [F.q3_sym_row0 hsym, hemp, show mass ∅ w = 0 from sum_empty, mul_zero, add_zero, F.q3_sym_mass hsym] at hst0
  have ha0 : 0 < w (f 0 0) := hpos _ (F.f_mem_V (by omega) (by omega))
  have ha1 : 0 < w (f 0 1) := hpos _ (F.f_mem_V (by omega) (by omega))
  have hWnn : 0 ≤ mass W w := sum_nonneg fun u hu => (hpos u (F.ext_sub_V hu)).le
  have hP3 : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
  have hle1 : 3 * (w (f 0 0) + w (f 0 1)) ≤ (P : ℚ) * (w (f 0 0) + w (f 0 1)) :=
    mul_le_mul_of_nonneg_right hP3 (by linarith)
  linarith

/-- **Theorem 5 (`q3_exterior_mass_gt_one_third`):**
On EVERY `QFree(3)` `P`-petal flower (`3 ≤ P`, `0-1` digraph), any `P`-petal-symmetric positive
strict row witness `w` satisfies:
  `mass V w < 3 * mass W w`  and  `3 * P * (w (f 0 0) + w (f 0 1)) < 2 * mass V w`. -/
theorem q3_exterior_mass_gt_one_third (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    mass V w < 3 * mass W w ∧
    3 * (P : ℚ) * (w (f 0 0) + w (f 0 1)) < 2 * mass V w := by
  obtain ⟨u, hu0⟩ := F.q3_U0_nonempty hpos hsym hstrict
  have huW := (mem_outN.mp hu0).1
  have huIn : u ∈ outN E W (f 0 0) ∪ outN E W (f 0 1) := mem_union_left _ hu0
  have hout_sub : outN E V u ⊆ W.erase u := by
    intro v hv
    refine mem_erase.mpr ⟨?_, F.q3_entry_outN_sub_W free huIn hv⟩
    intro heq
    have huv := (mem_outN.mp hv).2
    rw [heq] at huv
    exact free u 1 (by decide) (by omega) (.step (F.ext_sub_V huW) huv (.refl _))
  have hst := hstrict u (F.ext_sub_V huW)
  rw [WeightedSD.row, outW_eq_mass] at hst
  have hmono : mass (outN E V u) w ≤ mass (W.erase u) w :=
    mass_mono hout_sub fun x hx => (hpos x (F.ext_sub_V (mem_erase.mp hx).2)).le
  have herase : mass (W.erase u) w + w u = mass W w := sum_erase_add W w huW
  have hwu : 0 < w u := hpos u (F.ext_sub_V huW)
  have hWgt : mass V w < 3 * mass W w := by norm_num at hst; linarith
  have hmass := F.q3_sym_mass hsym
  have hassoc : 3 * (P : ℚ) * (w (f 0 0) + w (f 0 1)) = 3 * ((P : ℚ) * (w (f 0 0) + w (f 0 1))) := by ring
  exact ⟨hWgt, by rw [hassoc]; linarith⟩

/-- Layer-drop `budget` ratio inequalities for ALL `P ≥ 3` at `q = 3`:
`(P - 1) * w (f 0 0) < 3 * w (f 0 1)` and `w (f 0 1) < (2 * P - 3) * w (f 0 0)`. -/
theorem q3_petal_budget_ratios (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    ((P : ℚ) - 1) * w (f 0 0) < 3 * w (f 0 1) ∧
    3 * mass (outN E W (f 0 0)) w < mass V w - (P : ℚ) * w (f 0 0) ∧
    3 * mass (outN E W (f 0 1)) w < mass V w - (P : ℚ) * w (f 0 1) := by
  have hP := F.hP
  obtain ⟨u0, hu0⟩ := F.q3_U0_nonempty hpos hsym hstrict
  have hu0W := (mem_outN.mp hu0).1
  have hbud : ∀ i < 2, 3 * mass (outN E W (f 0 i)) w < mass V w - (P : ℚ) * w (f 0 i) := by
    intro i hi
    have hsub : V \ layer P f i ⊆ V := sdiff_subset
    have hcard_eq : (V \ layer P f i).card + (layer P f i).card = V.card :=
      card_sdiff_add_card_eq_card (F.layer_sub_V hi)
    have hroom : (V \ layer P f i).card + 1 < V.card := by
      rw [F.layer_card hi] at hcard_eq; omega
    have hlive : (V \ layer P f i).Nonempty :=
      ⟨u0, mem_sdiff.mpr ⟨F.ext_sub_V hu0W, disjoint_right.mp (F.disj_layer_W hi) hu0W⟩⟩
    have hb := FlatPeelReach.budget (by decide : 2 ≤ 3) free small hsub hroom hlive hpos hstrict
    have hmass_L : mass (layer P f i) w = (P : ℚ) * w (f 0 i) := by
      rw [mass, layer, sum_image (fun s hs t ht heq =>
        (F.f_inj (mem_range.mp hs) (mem_range.mp ht) hi hi heq).1)]
      calc ∑ t ∈ range P, w (f t i) = ∑ _t ∈ range P, w (f 0 i) :=
            sum_congr rfl fun t ht => hsym t (mem_range.mp ht) i hi
        _ = (P : ℚ) * w (f 0 i) := by simp only [sum_const, card_range, nsmul_eq_mul]
    have hmass_sdiff : mass (V \ layer P f i) w + mass (layer P f i) w = mass V w :=
      sum_sdiff (F.layer_sub_V hi)
    have hmono : mass (outN E W (f 0 i)) w ≤ mass (interior E V (V \ layer P f i) 2) w :=
      mass_mono (F.q3_outW_sub_interior_drop_layer free hi) fun x hx => (hpos x (mem_filter.mp hx).1).le
    norm_num at hb
    linarith
  have hbud0 := hbud 0 (by omega)
  have hbud1 := hbud 1 (by omega)
  have hst0 := hstrict (f 0 0) (F.f_mem_V (by omega) (by omega))
  rw [F.q3_sym_row0 hsym] at hst0
  exact ⟨by rw [sub_mul, one_mul]; linarith, hbud0, hbud1⟩

/-- **Theorem 6A (`q3_U1_mass_floor`):**
On EVERY `QFree(3)` `P`-petal flower (`3 ≤ P`, `0-1` digraph) with `SmallerSmallRow 3 V.card`,
any `P`-petal-symmetric positive strict row witness `w` satisfies:
  `(3 * P^2 - 14 * P + 20) * mass V w < 9 * P * (P + 2) * mass (outN E W (f 0 1)) w`.
In particular, at `P = 3`: `mass V w < 27 * mass (outN E W (f 0 1)) w`! -/
theorem q3_U1_mass_floor (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    (3 * (P : ℚ) ^ 2 - 14 * (P : ℚ) + 20) * mass V w <
      9 * (P : ℚ) * ((P : ℚ) + 2) * mass (outN E W (f 0 1)) w := by
  have hP := F.hP
  have hP_pos : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (by omega : 0 < P)
  have hP2_pos : (0 : ℚ) < (P : ℚ) + 2 := by linarith
  have h3P4_pos : (0 : ℚ) < 3 * (P : ℚ) - 4 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    linarith
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    linarith
  have hst1 := hstrict (f 0 1) (F.f_mem_V (by omega) (by omega))
  rw [F.q3_sym_row1 hsym] at hst1
  have hrat := (F.q3_petal_budget_ratios free small hpos hsym hstrict).1
  have hext := (F.q3_exterior_mass_gt_one_third free hpos hsym hstrict).2
  -- Linear combination:
  --   3 * P * (P + 2) * (row1 - mass V w)
  -- + 3 * P * (3 * P - 4) * (3 * a1 - (P - 1) * a0)
  -- + 10 * (P - 1) * (2 * mass V w - 3 * P * (a0 + a1))
  -- = 9 * P * (P + 2) * mass U1 w - (3 * P^2 - 14 * P + 20) * mass V w > 0!
  have ht1 : 0 < (3 * (P : ℚ) * ((P : ℚ) + 2)) *
      (w (f 0 1) + 3 * ((P : ℚ) - 1) * w (f 0 0) + 3 * mass (outN E W (f 0 1)) w - mass V w) :=
    mul_pos (mul_pos (by linarith) hP2_pos) (by linarith)
  have ht2 : 0 < (3 * (P : ℚ) * (3 * (P : ℚ) - 4)) * (3 * w (f 0 1) - ((P : ℚ) - 1) * w (f 0 0)) :=
    mul_pos (mul_pos (by linarith) h3P4_pos) (by linarith)
  have ht3 : 0 < (10 * ((P : ℚ) - 1)) * (2 * mass V w - 3 * (P : ℚ) * (w (f 0 0) + w (f 0 1))) :=
    mul_pos (by linarith) (by linarith)
  have hid : (3 * (P : ℚ) * ((P : ℚ) + 2)) *
      (w (f 0 1) + 3 * ((P : ℚ) - 1) * w (f 0 0) + 3 * mass (outN E W (f 0 1)) w - mass V w) +
      (3 * (P : ℚ) * (3 * (P : ℚ) - 4)) * (3 * w (f 0 1) - ((P : ℚ) - 1) * w (f 0 0)) +
      (10 * ((P : ℚ) - 1)) * (2 * mass V w - 3 * (P : ℚ) * (w (f 0 0) + w (f 0 1))) =
      9 * (P : ℚ) * ((P : ℚ) + 2) * mass (outN E W (f 0 1)) w -
      (3 * (P : ℚ) ^ 2 - 14 * (P : ℚ) + 20) * mass V w := by ring
  linarith

/-- **Theorem 6B (`q3_no_empty_U1`):**
UNCONDITIONAL `0-1` DIGRAPH CLOSURE OF `U₁ = ∅` (ALL `3 ≤ P`, ARBITRARY `|W|`, ARBITRARY `E|_W`):
If `outN E W (f 0 1) = ∅` (in particular, ANY pure-bridge `U₁ = ∅, V₀ = ∅` flower!), then
`SmallRow 3 E V` holds unconditionally (ZERO `NativeMergePays`, ZERO `U₁`-flatness, ZERO `Sat`)! -/
theorem q3_no_empty_U1 (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    (hU1_empty : outN E W (f 0 1) = ∅) :
    SmallRow 3 E V := by
  by_contra hbad
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := symWeight 2 P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := F.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i) := fun t ht i hi => F.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := F.symWeight_strict hz_strict
  have hfloor := F.q3_U1_mass_floor free small hw_pos hw_sym hw_strict
  rw [hU1_empty, show mass ∅ w = 0 from sum_empty, mul_zero] at hfloor
  have hmass_pos : 0 < mass V w := sum_pos hw_pos F.V_nonempty
  have hquad_pos : (0 : ℚ) < 3 * (P : ℚ) ^ 2 - 14 * (P : ℚ) + 20 := by
    have hP3 : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast F.hP
    have hsq : 0 ≤ ((P : ℚ) - 3) * (3 * (P : ℚ) - 5) := mul_nonneg (by linarith) (by linarith)
    have hexp : 3 * (P : ℚ) ^ 2 - 14 * (P : ℚ) + 20 = ((P : ℚ) - 3) * (3 * (P : ℚ) - 5) + 5 := by ring
    rw [hexp]; linarith
  have hprod_pos : 0 < (3 * (P : ℚ) ^ 2 - 14 * (P : ℚ) + 20) * mass V w := mul_pos hquad_pos hmass_pos
  linarith

/-- **Theorem 7 (`q3_no_empty_V0`):**
By exact `E^rev` duality (`PetalFlower.reverse`), ANY `q = 3` `P`-petal flower (`3 ≤ P`)
with `inN E W (f 0 0) = ∅` satisfies `SmallRow 3 E V` unconditionally! -/
theorem q3_no_empty_V0 (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    (hV0_empty : inN E W (f 0 0) = ∅) :
    SmallRow 3 E V := by
  by_contra hbad
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  obtain ⟨_, p, c, hc, _, hp_pos, _, hpm, _, hpc⟩ :=
    strict_pair_of_proper_smallRow (small.induced free) F.V_nonempty z hz_nn hz_strict
  have hbad_rev : ¬ SmallRow 3 (fun u v => E v u) V := by
    intro hsr
    refine hsr.no_strict F.V_nonempty p (fun v hv => (hp_pos v hv).le) ?_
    intro v hv
    have hrow_col : WeightedSD.row 3 (fun u v => E v u) V p v = WeightedSD.col 3 E V p v := rfl
    rw [hrow_col, hpc v hv, hpm]
    exact hc
  have hU1_rev : outN (fun u v => E v u) W (f 0 (2 - 1 - 1)) = ∅ := by
    have h0 : 2 - 1 - 1 = 0 := rfl
    rw [h0]
    ext u
    simp only [mem_outN, notMem_empty, iff_false]
    intro h
    have hm : u ∈ inN E W (f 0 0) := mem_inN.mpr h
    rw [hV0_empty] at hm
    exact notMem_empty u hm
  exact hbad_rev (F.reverse.q3_no_empty_U1 free.reverse small hU1_rev)

/-- **Theorem 8A (`q3_exit_mass_floor`):**
From `SmallRow 3 E (W \ (V₀ ∪ V₁))`, on EVERY `QFree(3)` `P`-petal flower (`3 ≤ P`):
  `P * (w (f 0 0) + w (f 0 1)) < 2 * mass (inN E W (f 0 0) ∪ inN E W (f 0 1)) w`. -/
theorem q3_exit_mass_floor (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    (P : ℚ) * (w (f 0 0) + w (f 0 1)) < 2 * mass (inN E W (f 0 0) ∪ inN E W (f 0 1)) w := by
  let Eout := inN E W (f 0 0) ∪ inN E W (f 0 1)
  let S := W \ Eout
  have hEout_sub_W : Eout ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have hS_sub_W : S ⊆ W := sdiff_subset
  have hS_sub_V : S ⊆ V := hS_sub_W.trans F.ext_sub_V
  have hS_ne_V : S ≠ V := by
    intro heq
    have hP := F.hP
    have hf0 := F.f_mem_V (by omega : 0 < P) (by omega : 0 < 2)
    rw [← heq] at hf0
    exact F.f_not_W (by omega) (by omega) (hS_sub_W hf0)
  obtain ⟨u0, hu0⟩ := F.q3_U0_nonempty hpos hsym hstrict
  have hS_live : S.Nonempty :=
    ⟨u0, mem_sdiff.mpr ⟨(mem_outN.mp hu0).1,
      disjoint_left.mp (F.q3_entry_exit_disjoint free) (mem_union_left _ hu0)⟩⟩
  obtain ⟨v, hvS, hvle⟩ := small.induced free S hS_sub_V hS_ne_V w (fun x hx => (hpos x (hS_sub_V hx)).le) hS_live
  have hvW := (mem_sdiff.mp hvS).1
  have hvNotOut := (mem_sdiff.mp hvS).2
  -- Every out-neighbor of v in V lies inside W = S ∪ Eout (since v ∉ Eout)!
  have hout_sub_W : outN E V v ⊆ W := by
    intro x hx
    obtain ⟨hxV, hvx⟩ := mem_outN.mp hx
    rw [← F.cover] at hxV
    rcases mem_union.mp hxV with hxC | hxW
    · exfalso
      obtain ⟨t, ht, hxB⟩ := mem_biUnion.mp hxC
      have ht' := mem_range.mp ht
      obtain ⟨i, hi, rfl⟩ := (F.chain t ht').index hxB
      rw [F.card t ht'] at hi
      have hvx0 : E v (f 0 i) = true := (F.inW t ht' i hi v hvW).symm.trans hvx
      have hvIn : v ∈ Eout := by
        by_cases hi0 : i = 0
        · rw [hi0] at hvx0; exact mem_union_left _ (mem_inN.mpr ⟨hvW, hvx0⟩)
        · have hi1 : i = 1 := by omega
          rw [hi1] at hvx0; exact mem_union_right _ (mem_inN.mpr ⟨hvW, hvx0⟩)
      exact hvNotOut hvIn
    · exact hxW
  -- Split outW E V w v into outW E S w v + outW E Eout w v
  have hrow_split : WeightedSD.row 3 E V w v ≤ WeightedSD.row 3 E S w v + 3 * mass Eout w := by
    rw [WeightedSD.row, WeightedSD.row, outW_eq_mass, outW_eq_mass]
    have hsub_union : outN E V v ⊆ outN E S v ∪ Eout := by
      intro x hx
      have hxW := hout_sub_W hx
      by_cases hxE : x ∈ Eout
      · exact mem_union_right _ hxE
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hxW, hxE⟩, (mem_outN.mp hx).2⟩)
    have hdisj_u : Disjoint (outN E S v) Eout :=
      disjoint_sdiff_self_left.mono_left outN_subset
    have hm_le : mass (outN E V v) w ≤ mass (outN E S v ∪ Eout) w :=
      mass_mono hsub_union fun x hx => by
        rcases mem_union.mp hx with hx1 | hx2
        · exact (hpos x (hS_sub_V (outN_subset hx1))).le
        · exact (hpos x (F.ext_sub_V (hEout_sub_W hx2))).le
    have hsum_u : mass (outN E S v ∪ Eout) w = mass (outN E S v) w + mass Eout w := sum_union hdisj_u
    rw [hsum_u] at hm_le
    norm_num; linarith
  have hst := hstrict v (hS_sub_V hvS)
  have hmass_W_split : mass S w + mass Eout w = mass W w := sum_sdiff hEout_sub_W
  have hmass_V := F.q3_sym_mass hsym
  linarith

/-- **Theorem 8B (`q3_inBoth_budget` & `q3_no_U0_subset_U1`):**
On EVERY `QFree(3)` `P`-petal flower (`3 ≤ P`, `0-1` digraph) with `SmallerSmallRow 3 V.card`:
1. `3 * mass (outN E W (f 0 0) ∩ outN E W (f 0 1)) w < mass W w`,
2. `((P : ℚ) - 1) * w (f 0 0) + ((P : ℚ) - 3) * w (f 0 1) < 3 * mass (outN E W (f 0 0) \ outN E W (f 0 1)) w`
   (at `P = 3`: `2 * w (f 0 0) < 3 * mass (U₀ \ U₁) w`),
3. In particular, if `outN E W (f 0 0) ⊆ outN E W (f 0 1)` (covering EVERY module flower!),
   then `SmallRow 3 E V` holds unconditionally (ZERO `NativeMergePays` needed!). -/
theorem q3_inBoth_budget (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v) :
    3 * mass (outN E W (f 0 0) ∩ outN E W (f 0 1)) w < mass W w ∧
    ((P : ℚ) - 1) * w (f 0 0) + ((P : ℚ) - 3) * w (f 0 1) <
      3 * mass (outN E W (f 0 0) \ outN E W (f 0 1)) w := by
  have hP := F.hP
  obtain ⟨u0, hu0⟩ := F.q3_U0_nonempty hpos hsym hstrict
  have hW_live : W.Nonempty := ⟨u0, (mem_outN.mp hu0).1⟩
  have hcard_V : V.card = 2 * P + W.card := by
    rw [← F.cover]
    change (core P B ∪ W).card = _
    rw [card_union_of_disjoint F.disj_core_ext]
    congr 1
    unfold core
    rw [card_biUnion (fun s hs t ht hne => F.disj s (mem_range.mp hs) t (mem_range.mp ht) hne)]
    calc ∑ t ∈ range P, (B t).card = ∑ _t ∈ range P, 2 :=
          sum_congr rfl fun t ht => F.card t (mem_range.mp ht)
      _ = 2 * P := by simp only [sum_const, card_range, smul_eq_mul]; ring
  have hroom : W.card + 1 < V.card := by omega
  have hb := FlatPeelReach.budget (by decide : 2 ≤ 3) free small F.ext_sub_V hroom hW_live hpos hstrict
  have hmono : mass (outN E W (f 0 0) ∩ outN E W (f 0 1)) w ≤ mass (interior E V W 2) w :=
    mass_mono (F.q3_inBoth_sub_interior_W free) fun x hx => (hpos x (mem_filter.mp hx).1).le
  have hbud_inB : 3 * mass (outN E W (f 0 0) ∩ outN E W (f 0 1)) w < mass W w := by
    norm_num at hb; linarith
  have hsplit_U0 : mass (outN E W (f 0 0) \ outN E W (f 0 1)) w +
      mass (outN E W (f 0 0) ∩ outN E W (f 0 1)) w = mass (outN E W (f 0 0)) w := by
    have heq : outN E W (f 0 0) \ (outN E W (f 0 0) ∩ outN E W (f 0 1)) =
        outN E W (f 0 0) \ outN E W (f 0 1) := by
      ext x; simp only [mem_sdiff, mem_inter]; tauto
    rw [← heq]
    exact sum_sdiff inter_subset_left
  have hst0 := hstrict (f 0 0) (F.f_mem_V (by omega) (by omega))
  rw [F.q3_sym_row0 hsym, F.q3_sym_mass hsym, mul_add] at hst0
  exact ⟨hbud_inB, by rw [sub_mul, one_mul, sub_mul]; linarith⟩

/-- **Corollary (`q3_no_U0_subset_U1`):**
Any `q = 3` `P`-petal flower (`3 ≤ P`) with `outN E W (f 0 0) ⊆ outN E W (f 0 1)`
(including EVERY module `P`-petal flower!) satisfies `SmallRow 3 E V` unconditionally! -/
theorem q3_no_U0_subset_U1 (F : PetalFlower 3 2 P E V W B f) (free : QFree E V 3)
    (small : SmallerSmallRow 3 V.card)
    (hsub : outN E W (f 0 0) ⊆ outN E W (f 0 1)) :
    SmallRow 3 E V := by
  by_contra hbad
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := symWeight 2 P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := F.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i) := fun t ht i hi => F.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := F.symWeight_strict hz_strict
  have hfloor := (F.q3_inBoth_budget free small hw_pos hw_sym hw_strict).2
  have hemp : outN E W (f 0 0) \ outN E W (f 0 1) = ∅ := sdiff_eq_empty_iff_subset.mpr hsub
  rw [hemp, mass, sum_empty, mul_zero] at hfloor
  have hP := F.hP
  have hP3 : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
  have ha0 := hw_pos (f 0 0) (F.f_mem_V (by omega) (by omega))
  have ha1 := hw_pos (f 0 1) (F.f_mem_V (by omega) (by omega))
  have hnn0 : 0 < ((P : ℚ) - 1) * w (f 0 0) := mul_pos (by linarith) ha0
  have hnn1 : 0 ≤ ((P : ℚ) - 3) * w (f 0 1) := mul_nonneg (by linarith) ha1.le
  linarith

end PetalFlower

#print axioms PetalFlower.reverse
#print axioms PetalFlower.petal_all_odd_q_dual_pow_smallRow
#print axioms PetalFlower.petal_q3_dual_mixing_squeeze
#print axioms PetalFlower.petal_q3_ge_ten_smallRow
#print axioms PetalFlower.petal_q3_dual_ratio_squeeze
#print axioms PetalFlower.q3_entry_exit_disjoint
#print axioms PetalFlower.q3_no_arc_U0_V0
#print axioms PetalFlower.q3_no_arc_U1_V1
#print axioms PetalFlower.q3_inBoth_sub_interior_W
#print axioms PetalFlower.q3_exterior_mass_gt_one_third
#print axioms PetalFlower.q3_petal_budget_ratios
#print axioms PetalFlower.q3_U1_mass_floor
#print axioms PetalFlower.q3_no_empty_U1
#print axioms PetalFlower.q3_no_empty_V0
#print axioms PetalFlower.q3_exit_mass_floor
#print axioms PetalFlower.q3_inBoth_budget
#print axioms PetalFlower.q3_no_U0_subset_U1

end LeanCH.BR.Closure.PetalDualMixingAndEntryClosure
