import checkpoints.shen_extension.FlatPeelReach
import checkpoints.shen_extension.FlatExchangeChain
import LeanCH.BR.BRWeightedSmallRow

/-!
# All-Odd-`q` Petal Flowers & All-`r₀` Balanced Offset Orbits Closure (`AllOddQPetalAndOffsetOrbitClosure.lean`)

Unconditional, zero-`sorry`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0 closure
theorems unifying BOTH standard `P`-petal flowers (`r₀ = 0, k = m, 2 * m = q + 1`) AND
arbitrary balanced offset `Iso` orbits (`2 * r₀ + k = m, m + k = q + 1`, including the
`q = 3` `(1, 1, 1)` offset orbit `m = 3, k = 1, r₀ = 1`) for EVERY odd `q ≥ 3` and EVERY `P ≥ 3`!

## Main Results
1. **Cross-Arc Classification (`offset_cross_arc_bound`, `petal_cross_arc_iff`):**
   On every `QFree q` `BalancedOffsetOrbit q P m k r₀`:
   - Any cross-petal arc `f s i → f t j` (`s ≠ t`) satisfies `j + (r₀ + k - 1) ≤ i`.
   - At `r₀ = 0, k = m`, this recovers the exact characterization `i = m - 1 ∧ j = 0`.
2. **`S_P` Petal-Swap Automorphism (`swapPetals`, `walk_swapPetals`) & Universal Interior Inclusions:**
   - `offset_outW_sub_interior_drop_layer`: for ALL `i < m`,
     `outN E W (f 0 i) ⊆ interior E V (V \ layer P f i) (q - 1)`.
   - `offset_inAll_sub_interior_W`:
     `inAll ⊆ interior E V W (q - 1)`.
3. **Universal Module / Uniform-Entry Elimination & All-`q`, All-`r₀` Period Upper Bounds:**
   - `offset_entry_mass_lower`: `((r₀ + k - 1 : ℕ) : ℚ) * mass W w < q * ∑_{i < r₀ + k - 1} mass U_i w`
     (forcing `W.Nonempty` and `∃ i < r₀ + k - 1, (outN E W (f 0 i)).Nonempty`).
   - `offset_inAll_budget`: `q * mass inAll w < mass W w`.
   - `offset_no_uniform_entry`: kills EVERY uniform-entry / module `BalancedOffsetOrbit`
     for ALL `q ≥ 3`, ALL `r₀ ≥ 0`, ALL `P ≥ 3` with ZERO `NativeMergePays`!
   - `offset_period_upper_bound_all_q_all_r0`: `¬SmallRow q E V → P - 1 < (2 * r₀ + 1) * q ^ 2`
     (and uniform `r₀`-free corollary `offset_period_lt_q_cube`: `¬SmallRow q E V → P ≤ q ^ 3`).
   - `offset_q3_r1_period_le_20` & `offset_q3_r1_period_le_18_no_shortcut`:
     for every `q = 3` `(1, 1, 1)` offset orbit (`m = 3, k = 1, r₀ = 1`),
     `¬SmallRow 3 E V → P ≤ 20` (and `P ≤ 18` when `E (f 0 2) (f 1 0) = false`)!
4. **All-Odd-`q` (`r₀ = 0`, `q = 2 * m - 1`) Entry/Exit Separation, Zero Direct Arcs (`q ≥ 5`),
   Exterior Mass `> 1 / q`, and Exit Mass Floor:**
   - `all_odd_q_no_short_walk_Ui_Vj`: exact pairwise walk-length lower bound between `U_i` and `V_j`.
   - `all_odd_q_entry_exit_disjoint`: `Disjoint entrySet exitSet` for ALL odd `q ≥ 3`.
   - `all_odd_q_no_short_entry_exit_walk`: every walk from `entrySet` to `exitSet` has length `≥ m - 1`.
   - `all_odd_q_ge_five_no_entry_exit_arc`: for EVERY odd `q ≥ 5` (`3 ≤ m`), ZERO direct arcs
     from `entrySet` to `exitSet` (`E u v = false`).
   - `all_odd_q_same_layer_walk_ge`: every walk from `U_i` to `V_i` has length `≥ q - 1`.
   - `all_odd_q_entry_sub_interior_W`: `entrySet ⊆ interior E V W (m - 1)`.
   - `all_odd_q_exterior_mass_gt_inv_q`: `mass V w < q * mass W w` and
     `q * P * (∑_{i < m} w (f 0 i)) < (q - 1) * mass V w`.
   - `all_odd_q_exit_mass_floor`: `P * (∑_{i < m} w (f 0 i)) < (q - 1) * mass exitSet w`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.AllOddQPetalAndOffsetOrbitClosure

open Finset BRq2 BRq3 BR45 WeightedSD ForwardMerge FlatPeelReach FlatExchangeChain

private lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := by
  simp only [hp, ↓reduceIte]

private lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) {a b : α} :
    (if p then a else b) = b := by
  simp only [hp, ↓reduceIte]

private lemma chain_walk {E : CH.Digraph} {L : Finset ℕ} {fn : ℕ → ℕ}
    (hc : Chain E L fn) {a b : ℕ} (hab : a ≤ b) (hb : b < L.card) :
    Walk E L (fn a) (fn b) (b - a) := by
  apply walk_between (m := b) _ hab le_rfl
  intro k hk
  exact ⟨hc.mem (by omega), (hc.edge k (by omega) (k + 1) (by omega)).mpr rfl⟩

private lemma pick_third_petal {P s t : ℕ} (hP : 3 ≤ P) :
    ∃ u < P, u ≠ s ∧ u ≠ t := by
  by_cases h0 : 0 ≠ s ∧ 0 ≠ t
  · exact ⟨0, by omega, h0.1, h0.2⟩
  · by_cases h1 : 1 ≠ s ∧ 1 ≠ t
    · exact ⟨1, by omega, h1.1, h1.2⟩
    · exact ⟨2, by omega, by omega, by omega⟩

/-! ### 1. Unified `BalancedOffsetOrbit` Structure (`r₀ = 0` Petal Flowers & `r₀ ≥ 1` Offset Orbits) -/

/-- A balanced periodic family of `P ≥ 3` pairwise-disjoint twin chains `B 0, …, B (P - 1)`
of length `m` with exterior `W = V \ ⋃ B t`, satisfying the exact `OffsetOrbitSqueeze` balance
equations `2 * r₀ + k = m` and `m + k = q + 1` (hence `q = 2 * (r₀ + k) - 1` is odd).
Specializing `r₀ = 0, k = m` gives a standard `P`-petal flower; specializing `q = 3, m = 3, k = 1, r₀ = 1`
gives the `(1, 1, 1)` offset orbit. -/
structure BalancedOffsetOrbit (q P m k r₀ : ℕ) (E : CH.Digraph) (V W : Finset ℕ)
    (B : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  hq : 3 ≤ q
  hP : 3 ≤ P
  hk : 1 ≤ k
  hrk : 2 * r₀ + k = m
  hsum : m + k = q + 1
  disj : ∀ s < P, ∀ t < P, s ≠ t → Disjoint (B s) (B t)
  disjW : ∀ t < P, Disjoint (B t) W
  cover : (range P).biUnion B ∪ W = V
  chain : ∀ t < P, Chain E (B t) (f t)
  card : ∀ t < P, (B t).card = m
  bridge_out : ∀ s < P, ∀ t < P, s ≠ t → E (f s (m - 1)) (f t r₀) = true
  bridge_in : ∀ s < P, ∀ t < P, s ≠ t → E (f s (r₀ + k - 1)) (f t 0) = true
  cross_sym : ∀ s < P, ∀ t < P, s ≠ t → ∀ i < m, ∀ j < m,
    E (f s i) (f t j) = E (f 0 i) (f 1 j)
  outW : ∀ t < P, ∀ i < m, ∀ w ∈ W, E (f t i) w = E (f 0 i) w
  inW : ∀ t < P, ∀ i < m, ∀ w ∈ W, E w (f t i) = E w (f 0 i)

namespace BalancedOffsetOrbit

variable {q P m k r₀ : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
variable {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}

/-- The petal core `⋃_{t < P} B t`. -/
def core (P : ℕ) (B : ℕ → Finset ℕ) : Finset ℕ := (range P).biUnion B

/-- Layer `L_i = {f t i | t < P}`. -/
def layer (P : ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) : Finset ℕ := (range P).image (fun t => f t i)

/-- Exterior vertices entered from ALL `m` layers (`⋂_{i < m} U_i`). -/
def inAll (m : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) (E : CH.Digraph) : Finset ℕ :=
  W.filter (fun u => ∀ i ∈ range m, E (f 0 i) u = true)

/-- Exterior vertices exiting to ALL `m` layers (`⋂_{i < m} V_i`). -/
def outAll (m : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) (E : CH.Digraph) : Finset ℕ :=
  W.filter (fun u => ∀ i ∈ range m, E u (f 0 i) = true)

/-- Total exterior entry set `⋃_{i < m} outN E W (f 0 i)`. -/
def entrySet (m : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) (E : CH.Digraph) : Finset ℕ :=
  (range m).biUnion (fun i => outN E W (f 0 i))

/-- Total exterior exit set `⋃_{j < m} inN E W (f 0 j)`. -/
def exitSet (m : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) (E : CH.Digraph) : Finset ℕ :=
  (range m).biUnion (fun j => inN E W (f 0 j))

lemma hodd (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : 2 * (r₀ + k) = q + 1 := by
  have := O.hrk; have := O.hsum; omega

lemma hm_ge_two (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : 2 ≤ m := by
  have := O.hq; have := O.hk; have := O.hrk; have := O.hsum; omega

lemma hr0_lt_m (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : r₀ < m := by
  have := O.hk; have := O.hrk; omega

lemma hL_ge_one (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : 1 ≤ r₀ + k - 1 := by
  have := O.hq; have := O.hodd; omega

lemma hL_lt_m (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : r₀ + k - 1 < m := by
  have := O.hk; have := O.hrk; omega

lemma hq_ge_two (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : 2 ≤ q := by
  have := O.hq; omega

lemma core_sub_V (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : core P B ⊆ V :=
  O.cover ▸ subset_union_left

lemma ext_sub_V (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : W ⊆ V :=
  O.cover ▸ subset_union_right

lemma disj_core_ext (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : Disjoint (core P B) W := by
  refine disjoint_left.mpr fun x hx hW => ?_
  obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (O.disjW t (mem_range.mp ht)) hxt hW

lemma f_mem (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∈ B t :=
  (O.chain t ht).mem ((O.card t ht).symm ▸ hi)

lemma f_mem_core (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∈ core P B :=
  mem_biUnion.mpr ⟨t, mem_range.mpr ht, O.f_mem ht hi⟩

lemma f_mem_V (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∈ V :=
  O.core_sub_V (O.f_mem_core ht hi)

lemma V_nonempty (O : BalancedOffsetOrbit q P m k r₀ E V W B f) : V.Nonempty := by
  have hP := O.hP; have hm2 := O.hm_ge_two
  exact ⟨f 0 0, O.f_mem_V (by omega) (by omega)⟩

/-- Exact graph-reversal duality (`E ↦ E^rev`, `f t i ↦ f t (m - 1 - i)`) preserves
`BalancedOffsetOrbit q P m k r₀`, swapping `bridge_out ↔ bridge_in` and `outW ↔ inW`. -/
theorem reverse (O : BalancedOffsetOrbit q P m k r₀ E V W B f) :
    BalancedOffsetOrbit q P m k r₀ (fun u v => E v u) V W B (fun t i => f t (m - 1 - i)) where
  hq := O.hq
  hP := O.hP
  hk := O.hk
  hrk := O.hrk
  hsum := O.hsum
  disj := O.disj
  disjW := O.disjW
  cover := O.cover
  card := O.card
  chain := fun t ht =>
    let hc := O.chain t ht
    let hcard := O.card t ht
    { span := by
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
        omega }
  bridge_out := fun s hs t ht hne => by
    have hk := O.hk; have hrk := O.hrk; have hm2 := O.hm_ge_two
    have h1 : m - 1 - (m - 1) = 0 := by omega
    have h2 : m - 1 - r₀ = r₀ + k - 1 := by omega
    rw [h1, h2]
    exact O.bridge_in t ht s hs hne.symm
  bridge_in := fun s hs t ht hne => by
    have hk := O.hk; have hrk := O.hrk; have hm2 := O.hm_ge_two
    have h1 : m - 1 - (r₀ + k - 1) = r₀ := by omega
    have h2 : m - 1 - 0 = m - 1 := by omega
    rw [h1, h2]
    exact O.bridge_out t ht s hs hne.symm
  cross_sym := fun s hs t ht hne i hi j hj => by
    have hP := O.hP
    have h1 := O.cross_sym t ht s hs hne.symm (m - 1 - j) (by omega) (m - 1 - i) (by omega)
    have h2 := O.cross_sym 1 (by omega) 0 (by omega) (by omega) (m - 1 - j) (by omega) (m - 1 - i) (by omega)
    exact h1.trans h2.symm
  outW := fun t ht i hi w hw => O.inW t ht (m - 1 - i) (by omega) w hw
  inW := fun t ht i hi w hw => O.outW t ht (m - 1 - i) (by omega) w hw

lemma f_not_W (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {t i : ℕ} (ht : t < P) (hi : i < m) :
    f t i ∉ W :=
  disjoint_left.mp (O.disjW t ht) (O.f_mem ht hi)

lemma f_inj (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {s t i j : ℕ}
    (hs : s < P) (ht : t < P) (hi : i < m) (hj : j < m) (heq : f s i = f t j) :
    s = t ∧ i = j := by
  have hst : s = t := by
    by_contra hne
    exact disjoint_left.mp (O.disj s hs t ht hne) (O.f_mem hs hi) (heq ▸ O.f_mem ht hj)
  rw [hst] at heq
  have hij : i = j := (O.chain t ht).injective
    (mem_range.mpr ((O.card t ht).symm ▸ hi))
    (mem_range.mpr ((O.card t ht).symm ▸ hj)) heq
  exact ⟨hst, hij⟩

lemma mem_core_exists (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {x : ℕ}
    (hx : x ∈ core P B) : ∃ t < P, ∃ i < m, x = f t i := by
  obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
  have ht' := mem_range.mp ht
  obtain ⟨i, hi, hiEq⟩ := (O.chain t ht').index hxt
  rw [O.card t ht'] at hi
  exact ⟨t, ht', i, hi, hiEq.symm⟩

lemma mem_V_cases (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {x : ℕ} (hx : x ∈ V) :
    (∃ t < P, ∃ i < m, x = f t i) ∨ x ∈ W := by
  rw [← O.cover] at hx
  rcases mem_union.mp hx with hxC | hxW
  · exact Or.inl (O.mem_core_exists hxC)
  · exact Or.inr hxW

lemma block_walk (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {t a b : ℕ}
    (ht : t < P) (hab : a ≤ b) (hb : b < m) : Walk E V (f t a) (f t b) (b - a) :=
  (chain_walk (O.chain t ht) hab ((O.card t ht).symm ▸ hb)).mono
    ((subset_biUnion_of_mem B (mem_range.mpr ht)).trans O.core_sub_V)

lemma sum_block (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {α : Type*} [AddCommMonoid α]
    {t : ℕ} (ht : t < P) (φ : ℕ → α) :
    ∑ u ∈ B t, φ u = ∑ i ∈ range m, φ (f t i) := by
  have hspan : (range m).image (f t) = B t := by
    rw [← O.card t ht]; exact (O.chain t ht).span
  have hinj : Set.InjOn (f t) (range m) := by
    rw [← O.card t ht]; exact (O.chain t ht).injective
  rw [← hspan, sum_image (fun a ha b hb hab => hinj ha hb hab)]

lemma sum_V_split (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {α : Type*} [AddCommMonoid α]
    (φ : ℕ → α) :
    ∑ u ∈ V, φ u = (∑ t ∈ range P, ∑ i ∈ range m, φ (f t i)) + ∑ w ∈ W, φ w := by
  rw [← O.cover]
  change ∑ u ∈ core P B ∪ W, φ u = _
  rw [sum_union O.disj_core_ext]
  congr 1
  unfold core
  rw [sum_biUnion (fun s hs t ht hne => O.disj s (mem_range.mp hs) t (mem_range.mp ht) hne)]
  exact sum_congr rfl fun t ht => O.sum_block (mem_range.mp ht) φ

lemma card_V (O : BalancedOffsetOrbit q P m k r₀ E V W B f) :
    V.card = P * m + W.card := by
  rw [← O.cover]
  change (core P B ∪ W).card = _
  rw [card_union_of_disjoint O.disj_core_ext]
  congr 1
  unfold core
  rw [card_biUnion (fun s hs t ht hne => O.disj s (mem_range.mp hs) t (mem_range.mp ht) hne)]
  calc ∑ t ∈ range P, (B t).card = ∑ _t ∈ range P, m :=
        sum_congr rfl fun t ht => O.card t (mem_range.mp ht)
    _ = P * m := by simp only [sum_const, card_range, smul_eq_mul]

lemma layer_sub_V (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {i : ℕ} (hi : i < m) :
    layer P f i ⊆ V := by
  intro u hu
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
  exact O.f_mem_V (mem_range.mp ht) hi

lemma layer_card (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {i : ℕ} (hi : i < m) :
    (layer P f i).card = P := by
  rw [layer, card_image_of_injOn (fun s hs t ht heq =>
    (O.f_inj (mem_range.mp hs) (mem_range.mp ht) hi hi heq).1), card_range]

lemma disj_layer_W (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {i : ℕ} (hi : i < m) :
    Disjoint (layer P f i) W := by
  refine disjoint_left.mpr fun u hu huW => ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
  exact O.f_not_W (mem_range.mp ht) hi huW

lemma entrySet_sub_W (_O : BalancedOffsetOrbit q P m k r₀ E V W B f) :
    entrySet m W f E ⊆ W := by
  intro u hu
  obtain ⟨_, _, hu'⟩ := mem_biUnion.mp hu
  exact (mem_outN.mp hu').1

lemma exitSet_sub_W (_O : BalancedOffsetOrbit q P m k r₀ E V W B f) :
    exitSet m W f E ⊆ W := by
  intro u hu
  obtain ⟨_, _, hu'⟩ := mem_biUnion.mp hu
  exact (mem_inN.mp hu').1

/-! ### 2. `QFree q` Cross-Arc Classification (`offset_cross_arc_bound` & `petal_cross_arc_iff`) -/

/-- **Theorem 1 (`offset_cross_arc_bound`):**
In ANY `QFree q` `BalancedOffsetOrbit q P m k r₀` (`P ≥ 3`), every cross-petal arc
`f s i → f t j` (`s ≠ t`) satisfies `j + (r₀ + k - 1) ≤ i`. -/
theorem offset_cross_arc_bound (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) {s t i j : ℕ} (hs : s < P) (ht : t < P) (hne : s ≠ t)
    (hi : i < m) (hj : j < m) (harc : E (f s i) (f t j) = true) :
    j + (r₀ + k - 1) ≤ i := by
  have hk := O.hk; have hrk := O.hrk; have hsum := O.hsum; have hP := O.hP
  by_cases hjL : j ≤ r₀ + k - 1
  · -- Cycle: f s i → f t j →* f t (r₀ + k - 1) → f s 0 →* f s i
    have w1 : Walk E V (f t j) (f t (r₀ + k - 1)) (r₀ + k - 1 - j) :=
      O.block_walk ht hjL (by omega)
    have w2 : Walk E V (f s 0) (f s i) i := by
      simpa only [Nat.sub_zero] using O.block_walk hs (Nat.zero_le i) hi
    have h1 : Walk E V (f s i) (f s 0) (((r₀ + k - 1 - j) + 1) + 1) :=
      .step (O.f_mem_V ht hj) harc (w1.snoc (O.f_mem_V hs (by omega)) (O.bridge_in t ht s hs hne.symm))
    have cyc : Walk E V (f s i) (f s i) ((((r₀ + k - 1 - j) + 1) + 1) + i) := h1.append w2
    have hgt : q < (((r₀ + k - 1 - j) + 1) + 1) + i := by
      by_contra hle
      exact free (f s i) _ (by omega) (by omega) cyc
    omega
  · by_cases hir : r₀ ≤ i
    · -- Cycle: f s i → f t j →* f t (m - 1) → f s r₀ →* f s i
      have w1 : Walk E V (f t j) (f t (m - 1)) (m - 1 - j) :=
        O.block_walk ht (by omega) (by omega)
      have w2 : Walk E V (f s r₀) (f s i) (i - r₀) := O.block_walk hs hir hi
      have h1 : Walk E V (f s i) (f s r₀) (((m - 1 - j) + 1) + 1) :=
        .step (O.f_mem_V ht hj) harc (w1.snoc (O.f_mem_V hs (by omega)) (O.bridge_out t ht s hs hne.symm))
      have cyc : Walk E V (f s i) (f s i) ((((m - 1 - j) + 1) + 1) + (i - r₀)) := h1.append w2
      have hgt : q < (((m - 1 - j) + 1) + 1) + (i - r₀) := by
        by_contra hle
        exact free (f s i) _ (by omega) (by omega) cyc
      omega
    · -- Third petal u ∉ {s, t}: f s i → f t j →* f t (m-1) → f u r₀ →* f u (r₀+k-1) → f s 0 →* f s i
      obtain ⟨u, hu, hus, hut⟩ := pick_third_petal (s := s) (t := t) hP
      have w1 : Walk E V (f t j) (f t (m - 1)) (m - 1 - j) :=
        O.block_walk ht (by omega) (by omega)
      have w2 : Walk E V (f u r₀) (f u (r₀ + k - 1)) (r₀ + k - 1 - r₀) :=
        O.block_walk hu (by omega) (by omega)
      have w3 : Walk E V (f s 0) (f s i) i := by
        simpa only [Nat.sub_zero] using O.block_walk hs (Nat.zero_le i) hi
      have p1 : Walk E V (f s i) (f u r₀) (((m - 1 - j) + 1) + 1) :=
        .step (O.f_mem_V ht hj) harc (w1.snoc (O.f_mem_V hu (by omega)) (O.bridge_out t ht u hu hut.symm))
      have p2 : Walk E V (f u r₀) (f s 0) ((r₀ + k - 1 - r₀) + 1) :=
        w2.snoc (O.f_mem_V hs (by omega)) (O.bridge_in u hu s hs hus)
      have cyc : Walk E V (f s i) (f s i) (((((m - 1 - j) + 1) + 1) + ((r₀ + k - 1 - r₀) + 1)) + i) :=
        (p1.append p2).append w3
      exfalso
      exact free (f s i) _ (by omega) (by omega) cyc

/-- Specialization of `offset_cross_arc_bound` to `r₀ = 0, k = m` (`PetalFlower`):
`E (f s i) (f t j) = true ↔ i = m - 1 ∧ j = 0`. -/
theorem petal_cross_arc_iff (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) {s t i j : ℕ} (hs : s < P) (ht : t < P) (hne : s ≠ t)
    (hi : i < m) (hj : j < m) :
    E (f s i) (f t j) = true ↔ i = m - 1 ∧ j = 0 := by
  constructor
  · intro harc
    have hbd := O.offset_cross_arc_bound free hs ht hne hi hj harc
    omega
  · rintro ⟨rfl, rfl⟩
    exact O.bridge_out s hs t ht hne

/-! ### 3. `S_P` Automorphism (`swapPetals`) & Universal Interior Inclusions (ALL `q`, ALL `r₀ ≥ 0`) -/

/-- Computable petal transposition swapping `B 0 ↔ B t₀` and fixing all other petals and `W`. -/
def swapPetals (m : ℕ) (f : ℕ → ℕ → ℕ) (t₀ x : ℕ) : ℕ :=
  if t₀ = 0 then x
  else if ∃ i ∈ range m, x = f 0 i then
    ∑ i ∈ range m, if x = f 0 i then f t₀ i else 0
  else if ∃ i ∈ range m, x = f t₀ i then
    ∑ i ∈ range m, if x = f t₀ i then f 0 i else 0
  else x

lemma swapPetals_f0 (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {t₀ i : ℕ} (_ht₀ : t₀ < P) (hi : i < m) :
    swapPetals m f t₀ (f 0 i) = f t₀ i := by
  have hP := O.hP
  unfold swapPetals
  by_cases h0 : t₀ = 0
  · rw [ite_eq_left h0, h0]
  · rw [ite_eq_right h0]
    have hex : ∃ j ∈ range m, f 0 i = f 0 j := ⟨i, mem_range.mpr hi, rfl⟩
    rw [ite_eq_left hex, sum_eq_single i]
    · exact ite_eq_left rfl
    · intro j hj hne
      have hne' : f 0 i ≠ f 0 j := fun h => hne ((O.f_inj (by omega) (by omega) hi (mem_range.mp hj) h).2.symm)
      exact ite_eq_right hne'
    · intro hmem; exact absurd (mem_range.mpr hi) hmem

lemma swapPetals_ft0 (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {t₀ i : ℕ} (ht₀ : t₀ < P) (hi : i < m) :
    swapPetals m f t₀ (f t₀ i) = f 0 i := by
  have hP := O.hP
  unfold swapPetals
  by_cases h0 : t₀ = 0
  · rw [ite_eq_left h0, h0]
  · rw [ite_eq_right h0]
    have hnot0 : ¬ ∃ j ∈ range m, f t₀ i = f 0 j := by
      rintro ⟨j, hj, heq⟩
      exact h0 (O.f_inj ht₀ (by omega) hi (mem_range.mp hj) heq).1
    rw [ite_eq_right hnot0]
    have hex : ∃ j ∈ range m, f t₀ i = f t₀ j := ⟨i, mem_range.mpr hi, rfl⟩
    rw [ite_eq_left hex, sum_eq_single i]
    · exact ite_eq_left rfl
    · intro j hj hne
      have hne' : f t₀ i ≠ f t₀ j := fun h => hne ((O.f_inj ht₀ ht₀ hi (mem_range.mp hj) h).2.symm)
      exact ite_eq_right hne'
    · intro hmem; exact absurd (mem_range.mpr hi) hmem

lemma swapPetals_f_other (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {t₀ s i : ℕ} (ht₀ : t₀ < P) (hs : s < P) (hs0 : s ≠ 0) (hst : s ≠ t₀) (hi : i < m) :
    swapPetals m f t₀ (f s i) = f s i := by
  have hP := O.hP
  unfold swapPetals
  by_cases h0 : t₀ = 0
  · exact ite_eq_left h0
  · rw [ite_eq_right h0]
    have hnot0 : ¬ ∃ j ∈ range m, f s i = f 0 j := by
      rintro ⟨j, hj, heq⟩
      exact hs0 (O.f_inj hs (by omega) hi (mem_range.mp hj) heq).1
    have hnot1 : ¬ ∃ j ∈ range m, f s i = f t₀ j := by
      rintro ⟨j, hj, heq⟩
      exact hst (O.f_inj hs ht₀ hi (mem_range.mp hj) heq).1
    rw [ite_eq_right hnot0, ite_eq_right hnot1]

lemma swapPetals_W (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {t₀ w : ℕ} (ht₀ : t₀ < P) (hw : w ∈ W) :
    swapPetals m f t₀ w = w := by
  have hP := O.hP
  unfold swapPetals
  by_cases h0 : t₀ = 0
  · exact ite_eq_left h0
  · rw [ite_eq_right h0]
    have hnot0 : ¬ ∃ j ∈ range m, w = f 0 j := by
      rintro ⟨j, hj, rfl⟩
      exact O.f_not_W (by omega) (mem_range.mp hj) hw
    have hnot1 : ¬ ∃ j ∈ range m, w = f t₀ j := by
      rintro ⟨j, hj, rfl⟩
      exact O.f_not_W ht₀ (mem_range.mp hj) hw
    rw [ite_eq_right hnot0, ite_eq_right hnot1]

/-- Helper giving the swapped petal index `swapIdx t₀ s` of petal `s`. -/
private def swapIdx (t₀ s : ℕ) : ℕ :=
  if s = 0 then t₀ else if s = t₀ then 0 else s

private lemma swapIdx_lt {P t₀ s : ℕ} (ht₀ : t₀ < P) (hs : s < P) : swapIdx t₀ s < P := by
  unfold swapIdx
  by_cases h0 : s = 0
  · rw [ite_eq_left h0]; exact ht₀
  · rw [ite_eq_right h0]
    by_cases ht : s = t₀
    · rw [ite_eq_left ht]; omega
    · rw [ite_eq_right ht]; exact hs

private lemma swapIdx_ne {t₀ s t : ℕ} (hne : s ≠ t) : swapIdx t₀ s ≠ swapIdx t₀ t := by
  unfold swapIdx
  by_cases hs0 : s = 0 <;> by_cases ht0 : t = 0
  · exact absurd (hs0.trans ht0.symm) hne
  · rw [ite_eq_left hs0, ite_eq_right ht0]
    by_cases htt : t = t₀
    · rw [ite_eq_left htt]; intro h; exact ht0 (htt.trans h)
    · rw [ite_eq_right htt]; exact fun h => htt h.symm
  · rw [ite_eq_right hs0, ite_eq_left ht0]
    by_cases hst : s = t₀
    · rw [ite_eq_left hst]; intro h; exact hs0 (hst.trans h.symm)
    · rw [ite_eq_right hst]; exact hst
  · rw [ite_eq_right hs0, ite_eq_right ht0]
    by_cases hst : s = t₀ <;> by_cases htt : t = t₀
    · exact absurd (hst.trans htt.symm) hne
    · rw [ite_eq_left hst, ite_eq_right htt]; exact Ne.symm ht0
    · rw [ite_eq_right hst, ite_eq_left htt]; exact hs0
    · rw [ite_eq_right hst, ite_eq_right htt]; exact hne

lemma swapPetals_f (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {t₀ s i : ℕ} (ht₀ : t₀ < P) (hs : s < P) (hi : i < m) :
    swapPetals m f t₀ (f s i) = f (swapIdx t₀ s) i := by
  unfold swapIdx
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0, hs0]; exact O.swapPetals_f0 ht₀ hi
  · rw [ite_eq_right hs0]
    by_cases hst : s = t₀
    · rw [ite_eq_left hst, hst]; exact O.swapPetals_ft0 ht₀ hi
    · rw [ite_eq_right hst]; exact O.swapPetals_f_other ht₀ hs hs0 hst hi

lemma swapPetals_mem_V (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {t₀ x : ℕ} (ht₀ : t₀ < P) (hx : x ∈ V) :
    swapPetals m f t₀ x ∈ V := by
  rcases O.mem_V_cases hx with ⟨s, hs, i, hi, rfl⟩ | hxW
  · rw [O.swapPetals_f ht₀ hs hi]
    exact O.f_mem_V (swapIdx_lt ht₀ hs) hi
  · rw [O.swapPetals_W ht₀ hxW]
    exact O.ext_sub_V hxW

/-- `swapPetals` is a graph automorphism of `(V, E)` for every `t₀ < P`. -/
theorem swapPetals_edge (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {t₀ x y : ℕ} (ht₀ : t₀ < P) (hx : x ∈ V) (hy : y ∈ V) :
    E (swapPetals m f t₀ x) (swapPetals m f t₀ y) = E x y := by
  rcases O.mem_V_cases hx with ⟨s, hs, i, hi, rfl⟩ | hxW <;>
    rcases O.mem_V_cases hy with ⟨t, ht, j, hj, rfl⟩ | hyW
  · rw [O.swapPetals_f ht₀ hs hi, O.swapPetals_f ht₀ ht hj]
    have hs' := swapIdx_lt ht₀ hs
    have ht' := swapIdx_lt ht₀ ht
    by_cases hst : s = t
    · rw [hst]
      cases hL : E (f (swapIdx t₀ t) i) (f (swapIdx t₀ t) j) <;>
        cases hR : E (f t i) (f t j)
      · rfl
      · exfalso
        have hj1 : j = i + 1 := ((O.chain t ht).edge i ((O.card t ht).symm ▸ hi)
          j ((O.card t ht).symm ▸ hj)).mp hR
        have htrue : E (f (swapIdx t₀ t) i) (f (swapIdx t₀ t) j) = true :=
          ((O.chain (swapIdx t₀ t) ht').edge i ((O.card (swapIdx t₀ t) ht').symm ▸ hi)
            j ((O.card (swapIdx t₀ t) ht').symm ▸ hj)).mpr hj1
        exact Bool.noConfusion (hL.symm.trans htrue)
      · exfalso
        have hj1 : j = i + 1 := ((O.chain (swapIdx t₀ t) ht').edge i
          ((O.card (swapIdx t₀ t) ht').symm ▸ hi) j ((O.card (swapIdx t₀ t) ht').symm ▸ hj)).mp hL
        have htrue : E (f t i) (f t j) = true :=
          ((O.chain t ht).edge i ((O.card t ht).symm ▸ hi) j ((O.card t ht).symm ▸ hj)).mpr hj1
        exact Bool.noConfusion (hR.symm.trans htrue)
      · rfl
    · rw [O.cross_sym (swapIdx t₀ s) hs' (swapIdx t₀ t) ht' (swapIdx_ne hst) i hi j hj,
        O.cross_sym s hs t ht hst i hi j hj]
  · rw [O.swapPetals_f ht₀ hs hi, O.swapPetals_W ht₀ hyW,
      O.outW (swapIdx t₀ s) (swapIdx_lt ht₀ hs) i hi y hyW, O.outW s hs i hi y hyW]
  · rw [O.swapPetals_W ht₀ hxW, O.swapPetals_f ht₀ ht hj,
      O.inW (swapIdx t₀ t) (swapIdx_lt ht₀ ht) j hj x hxW, O.inW t ht j hj x hxW]
  · rw [O.swapPetals_W ht₀ hxW, O.swapPetals_W ht₀ hyW]

/-- `swapPetals` transports any walk in `V` preserving its length. -/
theorem walk_swapPetals (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {t₀ x y L : ℕ} (ht₀ : t₀ < P) (hx : x ∈ V) (hw : Walk E V x y L) :
    Walk E V (swapPetals m f t₀ x) (swapPetals m f t₀ y) L := by
  induction hw with
  | refl => exact .refl _
  | @step a b c l hb hab tail ih =>
    have hab' : E (swapPetals m f t₀ a) (swapPetals m f t₀ b) = true :=
      (O.swapPetals_edge ht₀ hx hb).trans hab
    exact .step (O.swapPetals_mem_V ht₀ hb) hab' (ih hb)

/-- **Theorem 2A (`offset_outW_sub_interior_drop_layer`):**
For EVERY `q ≥ 3`, EVERY `r₀ ≥ 0`, EVERY `P ≥ 3`, and EVERY layer `i < m`:
  `outN E W (f 0 i) ⊆ interior E V (V \ layer P f i) (q - 1)`. -/
theorem offset_outW_sub_interior_drop_layer (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) {i : ℕ} (hi : i < m) :
    outN E W (f 0 i) ⊆ interior E V (V \ layer P f i) (q - 1) := by
  have hq := O.hq
  intro u hu
  have huW := (mem_outN.mp hu).1
  have huArc := (mem_outN.mp hu).2
  refine mem_filter.mpr ⟨O.ext_sub_V huW, fun x hx => ?_⟩
  obtain ⟨hxV, l, hl, walk⟩ := mem_ball.mp hx
  refine mem_sdiff.mpr ⟨hxV, fun hxL => ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hxL
  have ht' := mem_range.mp ht
  have wswap := O.walk_swapPetals ht' (O.ext_sub_V huW) walk
  rw [O.swapPetals_W ht' huW, O.swapPetals_ft0 ht' hi] at wswap
  exact free (f 0 i) (l + 1) (by omega) (by omega) (.step (O.ext_sub_V huW) huArc wswap)

/-- **Theorem 2B (`offset_inAll_sub_interior_W`):**
For EVERY `q ≥ 3`, EVERY `r₀ ≥ 0`, and EVERY `P ≥ 3`:
  `inAll m W f E ⊆ interior E V W (q - 1)`. -/
theorem offset_inAll_sub_interior_W (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) :
    inAll m W f E ⊆ interior E V W (q - 1) := by
  have hq := O.hq
  intro u hu
  have huW := (mem_filter.mp hu).1
  have huAll := (mem_filter.mp hu).2
  refine mem_filter.mpr ⟨O.ext_sub_V huW, fun x hx => ?_⟩
  obtain ⟨hxV, l, hl, walk⟩ := mem_ball.mp hx
  rcases O.mem_V_cases hxV with ⟨t, ht, i, hi, rfl⟩ | hxW
  · exfalso
    have wswap := O.walk_swapPetals ht (O.ext_sub_V huW) walk
    rw [O.swapPetals_W ht huW, O.swapPetals_ft0 ht hi] at wswap
    exact free (f 0 i) (l + 1) (by omega) (by omega)
      (.step (O.ext_sub_V huW) (huAll i (mem_range.mpr hi)) wswap)
  · exact hxW

/-! ### 4. Petal Symmetrization, Universal Non-Uniform Entry/Module Kill, & Period Upper Bounds -/

/-- Petal-averaged weighting: constant across petals on each layer `L_i`, unchanged on `W`. -/
def symWeight (m P : ℕ) (W : Finset ℕ) (f : ℕ → ℕ → ℕ) (w : ℕ → ℚ) (v : ℕ) : ℚ :=
  if v ∈ W then w v
  else ∑ t ∈ range P, ∑ i ∈ range m,
    if v = f t i then (∑ s ∈ range P, w (f s i)) / (P : ℚ) else 0

lemma symWeight_on_W (_O : BalancedOffsetOrbit q P m k r₀ E V W B f) (w : ℕ → ℚ)
    {u : ℕ} (hu : u ∈ W) : symWeight m P W f w u = w u := by
  unfold symWeight; exact ite_eq_left hu

lemma symWeight_on_f (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (w : ℕ → ℚ)
    {t i : ℕ} (ht : t < P) (hi : i < m) :
    symWeight m P W f w (f t i) = (∑ s ∈ range P, w (f s i)) / (P : ℚ) := by
  unfold symWeight
  rw [ite_eq_right (O.f_not_W ht hi), sum_eq_single t]
  · rw [sum_eq_single i]
    · exact ite_eq_left rfl
    · intro j hj hne
      have hne' : f t i ≠ f t j := fun h => hne ((O.f_inj ht ht hi (mem_range.mp hj) h).2.symm)
      exact ite_eq_right hne'
    · intro hmem; exact absurd (mem_range.mpr hi) hmem
  · intro s hs hne
    refine sum_eq_zero fun j hj => ?_
    have hne' : f t i ≠ f s j := fun h => hne ((O.f_inj ht (mem_range.mp hs) hi (mem_range.mp hj) h).1.symm)
    exact ite_eq_right hne'
  · intro hmem; exact absurd (mem_range.mpr ht) hmem

lemma symWeight_petal_eq (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (w : ℕ → ℚ)
    {t i : ℕ} (ht : t < P) (hi : i < m) :
    symWeight m P W f w (f t i) = symWeight m P W f w (f 0 i) := by
  have hP := O.hP
  rw [O.symWeight_on_f w ht hi, O.symWeight_on_f w (by omega) hi]

lemma symWeight_pos (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {w : ℕ → ℚ}
    (hpos : ∀ v ∈ V, 0 < w v) :
    ∀ v ∈ V, 0 < symWeight m P W f w v := by
  have hP := O.hP
  have hPQ : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (by omega : 0 < P)
  intro v hv
  rcases O.mem_V_cases hv with ⟨t, ht, i, hi, rfl⟩ | hvW
  · rw [O.symWeight_on_f w ht hi]
    exact div_pos (sum_pos (fun s hs => hpos _ (O.f_mem_V (mem_range.mp hs) hi))
      ⟨0, mem_range.mpr (by omega)⟩) hPQ
  · rw [O.symWeight_on_W w hvW]; exact hpos v (O.ext_sub_V hvW)

lemma mass_symWeight (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (w : ℕ → ℚ) :
    mass V (symWeight m P W f w) = mass V w := by
  have hP := O.hP
  have hPQ : (P : ℚ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  simp only [mass, O.sum_V_split]
  congr 1
  · calc ∑ t ∈ range P, ∑ i ∈ range m, symWeight m P W f w (f t i)
        = ∑ _t ∈ range P, ∑ i ∈ range m, (∑ s ∈ range P, w (f s i)) / (P : ℚ) :=
          sum_congr rfl fun t ht => sum_congr rfl fun i hi =>
            O.symWeight_on_f w (mem_range.mp ht) (mem_range.mp hi)
      _ = (P : ℚ) * ∑ i ∈ range m, (∑ s ∈ range P, w (f s i)) / (P : ℚ) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
      _ = ∑ i ∈ range m, ∑ s ∈ range P, w (f s i) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_div_cancel₀ _ hPQ
      _ = ∑ s ∈ range P, ∑ i ∈ range m, w (f s i) := sum_comm
  · exact sum_congr rfl fun u hu => O.symWeight_on_W w hu

lemma symWeight_strict (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {w : ℕ → ℚ}
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    ∀ v ∈ V, mass V (symWeight m P W f w) < WeightedSD.row q E V (symWeight m P W f w) v := by
  have hP := O.hP
  have hPQ_pos : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (by omega : 0 < P)
  have hPQ : (P : ℚ) ≠ 0 := hPQ_pos.ne'
  rw [O.mass_symWeight]
  intro v hv
  rcases O.mem_V_cases hv with ⟨t, ht, i, hi, rfl⟩ | hvW
  · have hsum_gt : (P : ℚ) * mass V w < ∑ s ∈ range P, WeightedSD.row q E V w (f s i) := by
      calc (P : ℚ) * mass V w
          = ∑ _s ∈ range P, mass V w := by simp only [sum_const, card_range, nsmul_eq_mul]
        _ < ∑ s ∈ range P, WeightedSD.row q E V w (f s i) :=
          sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ fun s hs =>
            hstrict _ (O.f_mem_V (mem_range.mp hs) hi)
    -- Helper: internal chain sum for any weight φ on petal s
    have hself_sum : ∀ (φ : ℕ → ℚ) (s : ℕ), s < P →
        ∑ j ∈ range m, (if E (f s i) (f s j) = true then φ (f s j) else 0) =
          if i + 1 < m then φ (f s (i + 1)) else 0 := by
      intro φ s hs
      by_cases hi1 : i + 1 < m
      · rw [ite_eq_left hi1, sum_eq_single (i + 1)]
        · have hedge : E (f s i) (f s (i + 1)) = true :=
            ((O.chain s hs).edge i ((O.card s hs).symm ▸ hi)
              (i + 1) ((O.card s hs).symm ▸ hi1)).mpr rfl
          exact ite_eq_left hedge
        · intro j hj hne
          have hfalse : E (f s i) (f s j) = false := Bool.eq_false_iff.mpr fun h =>
            hne (((O.chain s hs).edge i ((O.card s hs).symm ▸ hi)
              j ((O.card s hs).symm ▸ mem_range.mp hj)).mp h)
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        · intro hmem; exact absurd (mem_range.mpr hi1) hmem
      · rw [ite_eq_right hi1]
        refine sum_eq_zero fun j hj => ?_
        have hfalse : E (f s i) (f s j) = false := Bool.eq_false_iff.mpr fun h => by
          have hj' := mem_range.mp hj
          have := ((O.chain s hs).edge i ((O.card s hs).symm ▸ hi)
            j ((O.card s hs).symm ▸ hj')).mp h
          omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    -- Helper: cross-petal sum for symWeight
    have hcross_sym : ∑ u ∈ (range P).erase t, ∑ j ∈ range m,
        (if E (f t i) (f u j) = true then symWeight m P W f w (f u j) else 0) =
        ((P : ℚ) - 1) * ∑ j ∈ range m,
          (if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0) := by
      calc ∑ u ∈ (range P).erase t, ∑ j ∈ range m,
              (if E (f t i) (f u j) = true then symWeight m P W f w (f u j) else 0)
          = ∑ _u ∈ (range P).erase t, ∑ j ∈ range m,
              (if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0) := by
            refine sum_congr rfl fun u hu => sum_congr rfl fun j hj => ?_
            have hu' := mem_range.mp (mem_erase.mp hu).2
            have hne := (mem_erase.mp hu).1
            rw [O.cross_sym t ht u hu' hne.symm i hi j (mem_range.mp hj),
              O.symWeight_on_f w hu' (mem_range.mp hj)]
        _ = (((P - 1 : ℕ) : ℚ)) * ∑ j ∈ range m,
              (if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0) := by
            simp only [sum_const, card_erase_of_mem (mem_range.mpr ht), card_range, nsmul_eq_mul]
        _ = ((P : ℚ) - 1) * ∑ j ∈ range m,
              (if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0) := by
            rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    -- Helper: double sum over cross petals for w
    have hcross_w : ∑ s ∈ range P, ∑ u ∈ (range P).erase s, ∑ j ∈ range m,
        (if E (f s i) (f u j) = true then w (f u j) else 0) =
        ((P : ℚ) - 1) * ∑ j ∈ range m,
          (if E (f 0 i) (f 1 j) = true then ∑ u ∈ range P, w (f u j) else 0) := by
      have hrewrite : ∀ s ∈ range P, ∑ u ∈ (range P).erase s, ∑ j ∈ range m,
          (if E (f s i) (f u j) = true then w (f u j) else 0) =
          ∑ j ∈ range m, (if E (f 0 i) (f 1 j) = true then ∑ u ∈ (range P).erase s, w (f u j) else 0) := by
        intro s hs
        have hs' := mem_range.mp hs
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        by_cases he : E (f 0 i) (f 1 j) = true
        · rw [ite_eq_left he]
          exact sum_congr rfl fun u hu => by
            have hu' := mem_range.mp (mem_erase.mp hu).2
            have hne := (mem_erase.mp hu).1
            rw [O.cross_sym s hs' u hu' hne.symm i hi j hj', ite_eq_left he]
        · rw [ite_eq_right he]
          refine sum_eq_zero fun u hu => ?_
          have hu' := mem_range.mp (mem_erase.mp hu).2
          have hne := (mem_erase.mp hu).1
          rw [O.cross_sym s hs' u hu' hne.symm i hi j hj', ite_eq_right he]
      rw [sum_congr rfl hrewrite, sum_comm, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases he : E (f 0 i) (f 1 j) = true
      · rw [ite_eq_left he]
        have hsplit : ∀ s ∈ range P,
            ∑ u ∈ (range P).erase s, w (f u j) = (∑ u ∈ range P, w (f u j)) - w (f s j) := by
          intro s hs
          have := add_sum_erase (range P) (fun u => w (f u j)) hs
          linarith
        have hsum_er : ∑ s ∈ range P, (if E (f 0 i) (f 1 j) = true then ∑ u ∈ (range P).erase s, w (f u j) else 0) =
            ∑ s ∈ range P, ((∑ u ∈ range P, w (f u j)) - w (f s j)) :=
          sum_congr rfl fun s hs => by rw [ite_eq_left he, hsplit s hs]
        rw [hsum_er, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
      · rw [ite_eq_right he, mul_zero]
        exact sum_eq_zero fun _ _ => ite_eq_right he
    -- Helper: W-out-sum invariance
    have houtW_sym : ∑ u ∈ W, (if E (f t i) u = true then symWeight m P W f w u else 0) =
        WeightedSD.outW E W w (f 0 i) := by
      rw [WeightedSD.outW]
      exact sum_congr rfl fun u hu => by rw [O.outW t ht i hi u hu, O.symWeight_on_W w hu]
    have houtW_w : ∀ s < P, ∑ u ∈ W, (if E (f s i) u = true then w u else 0) =
        WeightedSD.outW E W w (f 0 i) := by
      intro s hs; rw [WeightedSD.outW]
      exact sum_congr rfl fun u hu => by rw [O.outW s hs i hi u hu]
    -- Helper: P * self term
    have hP_self : (P : ℚ) * (if i + 1 < m then symWeight m P W f w (f t (i + 1)) else 0) =
        ∑ s ∈ range P, (if i + 1 < m then w (f s (i + 1)) else 0) := by
      by_cases hi1 : i + 1 < m
      · rw [ite_eq_left hi1, O.symWeight_on_f w ht hi1, mul_div_cancel₀ _ hPQ]
        exact sum_congr rfl fun _ _ => (ite_eq_left hi1).symm
      · rw [ite_eq_right hi1, mul_zero]
        symm; exact sum_eq_zero fun _ _ => ite_eq_right hi1
    -- Helper: P * cross term
    have hP_cross : (P : ℚ) * (((P : ℚ) - 1) * ∑ j ∈ range m,
          (if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0)) =
        ((P : ℚ) - 1) * ∑ j ∈ range m,
          (if E (f 0 i) (f 1 j) = true then ∑ s ∈ range P, w (f s j) else 0) := by
      have hcomm : (P : ℚ) * (((P : ℚ) - 1) * ∑ j ∈ range m,
            (if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0)) =
          ((P : ℚ) - 1) * ((P : ℚ) * ∑ j ∈ range m,
            (if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0)) := by ring
      rw [hcomm]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases he : E (f 0 i) (f 1 j) = true
      · rw [ite_eq_left he, ite_eq_left he, mul_div_cancel₀ _ hPQ]
      · rw [ite_eq_right he, ite_eq_right he, mul_zero]
    -- Combine P * row(symWeight w, f t i) = ∑ s, row(w, f s i)
    have hrow_eq : (P : ℚ) * WeightedSD.row q E V (symWeight m P W f w) (f t i) =
        ∑ s ∈ range P, WeightedSD.row q E V w (f s i) := by
      have hLHS : WeightedSD.row q E V (symWeight m P W f w) (f t i) =
          (∑ s ∈ range P, w (f s i)) / (P : ℚ) + (q : ℚ) * (
            (if i + 1 < m then symWeight m P W f w (f t (i + 1)) else 0) +
            ((P : ℚ) - 1) * (∑ j ∈ range m,
              if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0) +
            WeightedSD.outW E W w (f 0 i)) := by
        rw [WeightedSD.row, O.symWeight_on_f w ht hi, WeightedSD.outW, O.sum_V_split]
        congr 2
        rw [← add_sum_erase _ _ (mem_range.mpr ht), hself_sum _ t ht, hcross_sym, houtW_sym]
      have hRHS_term : ∀ s ∈ range P, WeightedSD.row q E V w (f s i) =
          w (f s i) + (q : ℚ) * (
            (if i + 1 < m then w (f s (i + 1)) else 0) +
            (∑ u ∈ (range P).erase s, ∑ j ∈ range m, if E (f s i) (f u j) = true then w (f u j) else 0) +
            WeightedSD.outW E W w (f 0 i)) := by
        intro s hs
        have hs' := mem_range.mp hs
        rw [WeightedSD.row, WeightedSD.outW, O.sum_V_split,
          ← add_sum_erase _ _ hs, hself_sum _ s hs', houtW_w s hs']
      have hRHS : ∑ s ∈ range P, WeightedSD.row q E V w (f s i) =
          (∑ s ∈ range P, w (f s i)) + (q : ℚ) * (
            (∑ s ∈ range P, if i + 1 < m then w (f s (i + 1)) else 0) +
            ((P : ℚ) - 1) * (∑ j ∈ range m,
              if E (f 0 i) (f 1 j) = true then ∑ s ∈ range P, w (f s j) else 0) +
            (P : ℚ) * WeightedSD.outW E W w (f 0 i)) := by
        rw [sum_congr rfl hRHS_term, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib,
          hcross_w, sum_const, card_range, nsmul_eq_mul]
      rw [hLHS, hRHS, mul_add, mul_div_cancel₀ _ hPQ]
      congr 1
      have hdist : (P : ℚ) * ((q : ℚ) * (
            (if i + 1 < m then symWeight m P W f w (f t (i + 1)) else 0) +
            ((P : ℚ) - 1) * (∑ j ∈ range m,
              if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0) +
            WeightedSD.outW E W w (f 0 i))) =
          (q : ℚ) * (
            (P : ℚ) * (if i + 1 < m then symWeight m P W f w (f t (i + 1)) else 0) +
            (P : ℚ) * (((P : ℚ) - 1) * (∑ j ∈ range m,
              if E (f 0 i) (f 1 j) = true then (∑ s ∈ range P, w (f s j)) / (P : ℚ) else 0)) +
            (P : ℚ) * WeightedSD.outW E W w (f 0 i)) := by ring
      rw [hdist, hP_self, hP_cross]
    rw [← hrow_eq] at hsum_gt
    exact lt_of_mul_lt_mul_left hsum_gt hPQ_pos.le
  · -- v ∈ W: row(symWeight w, v) = row(w, v)
    have hrow_W : WeightedSD.row q E V (symWeight m P W f w) v = WeightedSD.row q E V w v := by
      rw [WeightedSD.row, WeightedSD.row, O.symWeight_on_W w hvW, WeightedSD.outW, WeightedSD.outW,
        O.sum_V_split, O.sum_V_split]
      congr 3
      · calc ∑ t ∈ range P, ∑ i ∈ range m, (if E v (f t i) = true then symWeight m P W f w (f t i) else 0)
            = ∑ _t ∈ range P, ∑ i ∈ range m,
                (if E v (f 0 i) = true then (∑ s ∈ range P, w (f s i)) / (P : ℚ) else 0) :=
              sum_congr rfl fun t ht => sum_congr rfl fun i hi => by
                rw [O.inW t (mem_range.mp ht) i (mem_range.mp hi) v hvW,
                  O.symWeight_on_f w (mem_range.mp ht) (mem_range.mp hi)]
          _ = (P : ℚ) * ∑ i ∈ range m,
                (if E v (f 0 i) = true then (∑ s ∈ range P, w (f s i)) / (P : ℚ) else 0) := by
              simp only [sum_const, card_range, nsmul_eq_mul]
          _ = ∑ i ∈ range m, ∑ s ∈ range P, (if E v (f s i) = true then w (f s i) else 0) := by
              rw [mul_sum]
              refine sum_congr rfl fun i hi => ?_
              have hi' := mem_range.mp hi
              by_cases he : E v (f 0 i) = true
              · rw [ite_eq_left he, mul_div_cancel₀ _ hPQ]
                exact sum_congr rfl fun s hs => by
                  rw [O.inW s (mem_range.mp hs) i hi' v hvW, ite_eq_left he]
              · rw [ite_eq_right he, mul_zero]
                symm
                exact sum_eq_zero fun s hs => by
                  rw [O.inW s (mem_range.mp hs) i hi' v hvW, ite_eq_right he]
          _ = ∑ s ∈ range P, ∑ i ∈ range m, (if E v (f s i) = true then w (f s i) else 0) := sum_comm
      · exact sum_congr rfl fun u hu => by rw [O.symWeight_on_W w hu]
    rw [hrow_W]
    exact hstrict v (O.ext_sub_V hvW)

/-- Symmetric mass formula: `mass V w = P * (∑ i < m, w (f 0 i)) + mass W w`. -/
lemma sym_mass (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i)) :
    mass V w = (P : ℚ) * (∑ i ∈ range m, w (f 0 i)) + mass W w := by
  simp only [mass, O.sum_V_split]
  congr 1
  calc ∑ t ∈ range P, ∑ i ∈ range m, w (f t i)
      = ∑ _t ∈ range P, ∑ i ∈ range m, w (f 0 i) :=
        sum_congr rfl fun t ht => sum_congr rfl fun i hi => hsym t (mem_range.mp ht) i (mem_range.mp hi)
    _ = (P : ℚ) * ∑ i ∈ range m, w (f 0 i) := by simp only [sum_const, card_range, nsmul_eq_mul]

/-- General symmetric row formula for layer `i < m` on `BalancedOffsetOrbit`. -/
lemma sym_row_general (O : BalancedOffsetOrbit q P m k r₀ E V W B f) {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i)) {i : ℕ} (hi : i < m) :
    WeightedSD.row q E V w (f 0 i) =
      w (f 0 i) + (q : ℚ) * (
        (if i + 1 < m then w (f 0 (i + 1)) else 0) +
        ((P : ℚ) - 1) * (∑ j ∈ range m, if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0) +
        mass (outN E W (f 0 i)) w) := by
  have hP := O.hP
  rw [WeightedSD.row, WeightedSD.outW, O.sum_V_split, ← WeightedSD.outW, outW_eq_mass,
    ← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < P))]
  have hself : ∑ j ∈ range m, (if E (f 0 i) (f 0 j) = true then w (f 0 j) else 0) =
      if i + 1 < m then w (f 0 (i + 1)) else 0 := by
    by_cases hi1 : i + 1 < m
    · rw [ite_eq_left hi1, sum_eq_single (i + 1)]
      · exact ite_eq_left (((O.chain 0 (by omega)).edge i ((O.card 0 (by omega)).symm ▸ hi)
          (i + 1) ((O.card 0 (by omega)).symm ▸ hi1)).mpr rfl)
      · intro j hj hne
        have hfalse : E (f 0 i) (f 0 j) = false := Bool.eq_false_iff.mpr fun h =>
          hne (((O.chain 0 (by omega)).edge i ((O.card 0 (by omega)).symm ▸ hi)
            j ((O.card 0 (by omega)).symm ▸ mem_range.mp hj)).mp h)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      · intro hmem; exact absurd (mem_range.mpr hi1) hmem
    · rw [ite_eq_right hi1]
      refine sum_eq_zero fun j hj => ?_
      have hfalse : E (f 0 i) (f 0 j) = false := Bool.eq_false_iff.mpr fun h => by
        have hj' := mem_range.mp hj
        have := ((O.chain 0 (by omega)).edge i ((O.card 0 (by omega)).symm ▸ hi)
          j ((O.card 0 (by omega)).symm ▸ hj')).mp h
        omega
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  have hcross : ∑ t ∈ (range P).erase 0, ∑ j ∈ range m,
      (if E (f 0 i) (f t j) = true then w (f t j) else 0) =
      ((P : ℚ) - 1) * (∑ j ∈ range m, if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0) := by
    calc ∑ t ∈ (range P).erase 0, ∑ j ∈ range m, (if E (f 0 i) (f t j) = true then w (f t j) else 0)
        = ∑ _t ∈ (range P).erase 0, ∑ j ∈ range m, (if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0) := by
          refine sum_congr rfl fun t ht => sum_congr rfl fun j hj => ?_
          have ht' := mem_range.mp (mem_erase.mp ht).2
          have hne := (mem_erase.mp ht).1
          rw [O.cross_sym 0 (by omega) t ht' hne.symm i hi j (mem_range.mp hj),
            hsym t ht' j (mem_range.mp hj)]
      _ = (((P - 1 : ℕ) : ℚ)) * (∑ j ∈ range m, if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0) := by
          simp only [sum_const, card_erase_of_mem (mem_range.mpr (by omega : 0 < P)), card_range, nsmul_eq_mul]
      _ = ((P : ℚ) - 1) * (∑ j ∈ range m, if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0) := by
          rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
  rw [hself, hcross]

/-- For every `i < r₀ + k - 1`, `f 0 i` has ZERO cross-petal out-neighbors under `QFree q`,
so its symmetric row is simply `w (f 0 i) + q * w (f 0 (i + 1)) + q * mass (outN E W (f 0 i)) w`. -/
lemma sym_row_lt_L (O : BalancedOffsetOrbit q P m k r₀ E V W B f) (free : QFree E V q)
    {w : ℕ → ℚ} (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    {i : ℕ} (hiL : i < r₀ + k - 1) :
    WeightedSD.row q E V w (f 0 i) =
      w (f 0 i) + (q : ℚ) * w (f 0 (i + 1)) + (q : ℚ) * mass (outN E W (f 0 i)) w := by
  have hP := O.hP; have hk := O.hk; have hrk := O.hrk
  have hi : i < m := by omega
  have hi1 : i + 1 < m := by omega
  rw [O.sym_row_general hsym hi, ite_eq_left hi1]
  have hzero : ∑ j ∈ range m, (if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hfalse : E (f 0 i) (f 1 j) = false := Bool.eq_false_iff.mpr fun h => by
      have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) hi (mem_range.mp hj) h
      omega
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  rw [hzero, mul_zero, add_zero, mul_add]
  ring

/-- **Theorem 3A (`offset_entry_mass_lower`):**
Summing the first `L = r₀ + k - 1` petal rows yields, for EVERY `q ≥ 3`, EVERY `r₀ ≥ 0`, EVERY `P ≥ 3`:
  `((r₀ + k - 1 : ℕ) : ℚ) * mass W w < (q : ℚ) * ∑ i ∈ range (r₀ + k - 1), mass (outN E W (f 0 i)) w`.
In particular, `W.Nonempty` and `∃ i < r₀ + k - 1, (outN E W (f 0 i)).Nonempty` hold unconditionally! -/
theorem offset_entry_mass_lower (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) {w : ℕ → ℚ}
    (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    ((r₀ + k - 1 : ℕ) : ℚ) * mass W w <
      (q : ℚ) * ∑ i ∈ range (r₀ + k - 1), mass (outN E W (f 0 i)) w := by
  set L := r₀ + k - 1 with hLdef
  have hL1 : 1 ≤ L := O.hL_ge_one
  have hLm : L < m := O.hL_lt_m
  have hP := O.hP; have hodd := O.hodd; have hm2 := O.hm_ge_two; have hrk := O.hrk
  have ha_pos : ∀ j < m, 0 < w (f 0 j) := fun j hj => hpos _ (O.f_mem_V (by omega) hj)
  have hsum_strict : ((L : ℕ) : ℚ) * mass V w < ∑ i ∈ range L, WeightedSD.row q E V w (f 0 i) := by
    calc ((L : ℕ) : ℚ) * mass V w
        = ∑ _i ∈ range L, mass V w := by simp only [sum_const, card_range, nsmul_eq_mul]
      _ < ∑ i ∈ range L, WeightedSD.row q E V w (f 0 i) :=
        sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩ fun i hi =>
          hstrict _ (O.f_mem_V (by omega) (by have := mem_range.mp hi; omega))
  have hsum_rows : ∑ i ∈ range L, WeightedSD.row q E V w (f 0 i) =
      (∑ i ∈ range L, w (f 0 i)) + (q : ℚ) * (∑ i ∈ range L, w (f 0 (i + 1))) +
        (q : ℚ) * ∑ i ∈ range L, mass (outN E W (f 0 i)) w := by
    have hcongr : ∑ i ∈ range L, WeightedSD.row q E V w (f 0 i) =
        ∑ i ∈ range L, ((w (f 0 i) + (q : ℚ) * w (f 0 (i + 1))) + (q : ℚ) * mass (outN E W (f 0 i)) w) :=
      sum_congr rfl fun i hi => O.sym_row_lt_L free hsym (mem_range.mp hi)
    rw [hcongr, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  -- Core comparison: ∑_{i < L} w(f 0 i) + q * ∑_{i < L} w(f 0 (i+1)) ≤ L * P * ∑_{j < m} w(f 0 j)
  have hcore_le : (∑ i ∈ range L, w (f 0 i)) + (q : ℚ) * (∑ i ∈ range L, w (f 0 (i + 1))) ≤
      ((L : ℕ) : ℚ) * ((P : ℚ) * ∑ j ∈ range m, w (f 0 j)) := by
    by_cases hLeq1 : L = 1
    · have hq3 : q = 3 := by omega
      rw [hLeq1, hq3, sum_range_one, sum_range_one]
      have h01_sub : ({0, 1} : Finset ℕ) ⊆ range m := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
      have hsum01 : w (f 0 0) + w (f 0 1) ≤ ∑ j ∈ range m, w (f 0 j) := by
        calc w (f 0 0) + w (f 0 1)
            = ∑ j ∈ ({0, 1} : Finset ℕ), w (f 0 j) := by
              rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
          _ ≤ ∑ j ∈ range m, w (f 0 j) :=
              sum_le_sum_of_subset_of_nonneg h01_sub fun j hj _ => (ha_pos j (mem_range.mp hj)).le
      have hP3 : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
      have hsum_nn : 0 ≤ ∑ j ∈ range m, w (f 0 j) :=
        sum_nonneg fun j hj => (ha_pos j (mem_range.mp hj)).le
      have h3le : 3 * (w (f 0 0) + w (f 0 1)) ≤ (P : ℚ) * ∑ j ∈ range m, w (f 0 j) :=
        (mul_le_mul_of_nonneg_left hsum01 (by norm_num : (0 : ℚ) ≤ 3)).trans
          (mul_le_mul_of_nonneg_right hP3 hsum_nn)
      have ha0 := ha_pos 0 (by omega)
      norm_num; linarith
    · have hL2 : 2 ≤ L := by omega
      have hS0 : ∑ i ∈ range L, w (f 0 i) ≤ ∑ j ∈ range m, w (f 0 j) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega : L ≤ m))
          fun j hj _ => (ha_pos j (mem_range.mp hj)).le
      have hS1 : ∑ i ∈ range L, w (f 0 (i + 1)) ≤ ∑ j ∈ range m, w (f 0 j) := by
        have hshift : ∑ i ∈ range L, w (f 0 (i + 1)) = ∑ j ∈ (range L).image (· + 1), w (f 0 j) := by
          rw [sum_image (fun a _ b _ hab => by omega)]
        rw [hshift]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => (ha_pos j (mem_range.mp hj)).le
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (by have := mem_range.mp hi; omega)
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      have hsum_nn : 0 ≤ ∑ j ∈ range m, w (f 0 j) :=
        sum_nonneg fun j hj => (ha_pos j (mem_range.mp hj)).le
      have hcoeff_nat : 1 + q ≤ L * P := by
        have h1 : 1 + q = 2 * L + 2 := by omega
        have h2 : 3 * L ≤ L * P := by
          have : L * 3 ≤ L * P := Nat.mul_le_mul_left L hP
          omega
        omega
      have hcoeff : (1 : ℚ) + (q : ℚ) ≤ ((L : ℕ) : ℚ) * (P : ℚ) := by
        exact_mod_cast hcoeff_nat
      have h1 : (∑ i ∈ range L, w (f 0 i)) + (q : ℚ) * (∑ i ∈ range L, w (f 0 (i + 1))) ≤
          ((1 : ℚ) + (q : ℚ)) * ∑ j ∈ range m, w (f 0 j) := by
        have hqS1 := mul_le_mul_of_nonneg_left hS1 hq_nn
        rw [add_mul, one_mul]; linarith
      have h2 : ((1 : ℚ) + (q : ℚ)) * ∑ j ∈ range m, w (f 0 j) ≤
          (((L : ℕ) : ℚ) * (P : ℚ)) * ∑ j ∈ range m, w (f 0 j) :=
        mul_le_mul_of_nonneg_right hcoeff hsum_nn
      have hassoc : (((L : ℕ) : ℚ) * (P : ℚ)) * ∑ j ∈ range m, w (f 0 j) =
          ((L : ℕ) : ℚ) * ((P : ℚ) * ∑ j ∈ range m, w (f 0 j)) := by ring
      linarith
  rw [O.sym_mass hsym, mul_add] at hsum_strict
  rw [hsum_rows] at hsum_strict
  linarith

/-- Any `QFree q` `BalancedOffsetOrbit` with a positive symmetric strict weighting has `W.Nonempty`
and some `i < r₀ + k - 1` with `(outN E W (f 0 i)).Nonempty`. -/
lemma offset_exists_entry_nonempty (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) {w : ℕ → ℚ}
    (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    ∃ i < r₀ + k - 1, (outN E W (f 0 i)).Nonempty := by
  by_contra hall
  have hzero : ∑ i ∈ range (r₀ + k - 1), mass (outN E W (f 0 i)) w = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hemp : outN E W (f 0 i) = ∅ := not_nonempty_iff_eq_empty.mp fun hne =>
      hall ⟨i, mem_range.mp hi, hne⟩
    rw [hemp, mass, sum_empty]
  have hlow := O.offset_entry_mass_lower free hpos hsym hstrict
  rw [hzero, mul_zero] at hlow
  have hWnn : 0 ≤ mass W w := sum_nonneg fun u hu => (hpos u (O.ext_sub_V hu)).le
  have hLnn : (0 : ℚ) ≤ ((r₀ + k - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  have hprod : 0 ≤ ((r₀ + k - 1 : ℕ) : ℚ) * mass W w := mul_nonneg hLnn hWnn
  linarith

lemma offset_W_nonempty (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) {w : ℕ → ℚ}
    (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    W.Nonempty := by
  obtain ⟨_, _, u, hu⟩ := O.offset_exists_entry_nonempty free hpos hsym hstrict
  exact ⟨u, (mem_outN.mp hu).1⟩

/-- **Theorem 3B (`offset_inAll_budget`):**
For EVERY `q ≥ 3`, EVERY `r₀ ≥ 0`, EVERY `P ≥ 3`:
  `(q : ℚ) * mass (inAll m W f E) w < mass W w`. -/
theorem offset_inAll_budget (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    (q : ℚ) * mass (inAll m W f E) w < mass W w := by
  have hW_live := O.offset_W_nonempty free hpos hsym hstrict
  have hcard := O.card_V
  have hP := O.hP; have hm2 := O.hm_ge_two
  have hroom : W.card + 1 < V.card := by
    have : 2 * 3 ≤ P * m := by
      have h1 : 3 * 2 ≤ P * m := Nat.mul_le_mul hP hm2
      omega
    omega
  have hb := FlatPeelReach.budget O.hq_ge_two free small O.ext_sub_V hroom hW_live hpos hstrict
  have hmono : mass (inAll m W f E) w ≤ mass (interior E V W (q - 1)) w :=
    mass_mono (O.offset_inAll_sub_interior_W free) fun x hx => (hpos x (mem_filter.mp hx).1).le
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmono hq_nn) hb

/-- **Theorem 3C (`offset_no_uniform_entry` — Universal Module Kill WITHOUT `NativeMergePays`):**
If `∀ i < r₀ + k - 1, outN E W (f 0 i) ⊆ inAll m W f E` (in particular, if all petals have
uniform exterior entry neighborhoods, covering EVERY module `BalancedOffsetOrbit` and EVERY
module `P`-petal flower for ALL odd `q ≥ 3`, ALL `r₀ ≥ 0`, ALL `P ≥ 3`), then `SmallRow q E V`
holds unconditionally! -/
theorem offset_no_uniform_entry (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (hunif : ∀ i < r₀ + k - 1, outN E W (f 0 i) ⊆ inAll m W f E) :
    SmallRow q E V := by
  by_contra hbad
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := symWeight m P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v := O.symWeight_strict hz_strict
  have hlow := O.offset_entry_mass_lower free hw_pos hw_sym hw_strict
  have hbud := O.offset_inAll_budget free small hw_pos hw_sym hw_strict
  have hLpos : (0 : ℚ) < ((r₀ + k - 1 : ℕ) : ℚ) := by
    have := O.hL_ge_one; exact_mod_cast (by omega : 0 < r₀ + k - 1)
  have hsum_le : ∑ i ∈ range (r₀ + k - 1), mass (outN E W (f 0 i)) w ≤
      ((r₀ + k - 1 : ℕ) : ℚ) * mass (inAll m W f E) w := by
    calc ∑ i ∈ range (r₀ + k - 1), mass (outN E W (f 0 i)) w
        ≤ ∑ _i ∈ range (r₀ + k - 1), mass (inAll m W f E) w :=
          sum_le_sum fun i hi => mass_mono (hunif i (mem_range.mp hi))
            fun x hx => (hw_pos x (O.ext_sub_V (mem_filter.mp hx).1)).le
      _ = ((r₀ + k - 1 : ℕ) : ℚ) * mass (inAll m W f E) w := by
          simp only [sum_const, card_range, nsmul_eq_mul]
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have h1 : (q : ℚ) * ∑ i ∈ range (r₀ + k - 1), mass (outN E W (f 0 i)) w ≤
      ((r₀ + k - 1 : ℕ) : ℚ) * ((q : ℚ) * mass (inAll m W f E) w) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le hq_nn
    have hassoc : (q : ℚ) * (((r₀ + k - 1 : ℕ) : ℚ) * mass (inAll m W f E) w) =
        ((r₀ + k - 1 : ℕ) : ℚ) * ((q : ℚ) * mass (inAll m W f E) w) := by ring
    linarith
  have h2 : ((r₀ + k - 1 : ℕ) : ℚ) * ((q : ℚ) * mass (inAll m W f E) w) <
      ((r₀ + k - 1 : ℕ) : ℚ) * mass W w :=
    mul_lt_mul_of_pos_left hbud hLpos
  linarith

/-- **Corollary (`offset_no_uniform_exit` — Dual Universal Exit-Module Kill):**
By `BalancedOffsetOrbit.reverse`, if `∀ i < r₀ + k - 1, inN E W (f 0 (m - 1 - i)) ⊆ outAll m W f E`,
then `SmallRow q E V` holds unconditionally for ALL odd `q ≥ 3`, ALL `r₀ ≥ 0`, ALL `P ≥ 3`! -/
theorem offset_no_uniform_exit (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (hunif : ∀ i < r₀ + k - 1, inN E W (f 0 (m - 1 - i)) ⊆ outAll m W f E) :
    SmallRow q E V := by
  by_contra hbad
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  obtain ⟨_, p, c, hc, _, hp_pos, _, hpm, _, hpc⟩ :=
    strict_pair_of_proper_smallRow (small.induced free) O.V_nonempty z hz_nn hz_strict
  have hbad_rev : ¬ SmallRow q (fun u v => E v u) V := by
    intro hsr
    refine hsr.no_strict O.V_nonempty p (fun v hv => (hp_pos v hv).le) ?_
    intro v hv
    have hrow_col : WeightedSD.row q (fun u v => E v u) V p v = WeightedSD.col q E V p v := rfl
    rw [hrow_col, hpc v hv, hpm]
    exact hc
  have hunif_rev : ∀ i < r₀ + k - 1,
      outN (fun u v => E v u) W (f 0 (m - 1 - i)) ⊆ inAll m W (fun t j => f t (m - 1 - j)) (fun u v => E v u) := by
    intro i hi u hu
    have hu_in : u ∈ inN E W (f 0 (m - 1 - i)) := mem_inN.mpr (mem_outN.mp hu)
    have hu_out := hunif i hi hu_in
    refine mem_filter.mpr ⟨(mem_filter.mp hu_out).1, fun j hj => ?_⟩
    exact (mem_filter.mp hu_out).2 (m - 1 - j) (mem_range.mpr (by have := mem_range.mp hj; omega))
  exact hbad_rev (O.reverse.offset_no_uniform_entry free.reverse small hunif_rev)

/-! ### 5. Layer-Drop Budget Ratios & All-`q`, All-`r₀` Period Upper Bounds -/

/-- Layer-drop `budget` for every layer `i < m`:
`q * mass (outN E W (f 0 i)) w < mass V w - P * w (f 0 i)`. -/
theorem offset_layer_budget (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v)
    {i : ℕ} (hi : i < m) :
    (q : ℚ) * mass (outN E W (f 0 i)) w < mass V w - (P : ℚ) * w (f 0 i) := by
  have hP := O.hP
  obtain ⟨u0, hu0⟩ := O.offset_W_nonempty free hpos hsym hstrict
  have hsub : V \ layer P f i ⊆ V := sdiff_subset
  have hcard_eq : (V \ layer P f i).card + (layer P f i).card = V.card :=
    card_sdiff_add_card_eq_card (O.layer_sub_V hi)
  have hroom : (V \ layer P f i).card + 1 < V.card := by
    rw [O.layer_card hi] at hcard_eq; omega
  have hlive : (V \ layer P f i).Nonempty :=
    ⟨u0, mem_sdiff.mpr ⟨O.ext_sub_V hu0, disjoint_right.mp (O.disj_layer_W hi) hu0⟩⟩
  have hb := FlatPeelReach.budget O.hq_ge_two free small hsub hroom hlive hpos hstrict
  have hmass_L : mass (layer P f i) w = (P : ℚ) * w (f 0 i) := by
    rw [mass, layer, sum_image (fun s hs t ht heq =>
      (O.f_inj (mem_range.mp hs) (mem_range.mp ht) hi hi heq).1)]
    calc ∑ t ∈ range P, w (f t i) = ∑ _t ∈ range P, w (f 0 i) :=
          sum_congr rfl fun t ht => hsym t (mem_range.mp ht) i hi
      _ = (P : ℚ) * w (f 0 i) := by simp only [sum_const, card_range, nsmul_eq_mul]
  have hmass_sdiff : mass (V \ layer P f i) w + mass (layer P f i) w = mass V w :=
    sum_sdiff (O.layer_sub_V hi)
  have hmono : mass (outN E W (f 0 i)) w ≤ mass (interior E V (V \ layer P f i) (q - 1)) w :=
    mass_mono (O.offset_outW_sub_interior_drop_layer free hi)
      fun x hx => (hpos x (mem_filter.mp hx).1).le
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have h1 := mul_le_mul_of_nonneg_left hmono hq_nn
  linarith

/-- For every `i < r₀ + k - 1`: `((P : ℚ) - 1) * w (f 0 i) < (q : ℚ) * w (f 0 (i + 1))`. -/
lemma offset_ratio_lt_L (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v)
    {i : ℕ} (hiL : i < r₀ + k - 1) :
    ((P : ℚ) - 1) * w (f 0 i) < (q : ℚ) * w (f 0 (i + 1)) := by
  have hP := O.hP; have hLm := O.hL_lt_m
  have hi : i < m := by omega
  have hbud := O.offset_layer_budget free small hpos hsym hstrict hi
  have hst := hstrict (f 0 i) (O.f_mem_V (by omega) hi)
  rw [O.sym_row_lt_L free hsym hiL] at hst
  rw [sub_mul, one_mul]
  linarith

/-- Upper bound on the cross-petal sum at any layer `i < m` from `offset_cross_arc_bound`. -/
lemma offset_cross_sum_le (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    {i : ℕ} (hi : i < m) (hiL : r₀ + k - 1 ≤ i) :
    (∑ j ∈ range m, if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0) ≤
      ∑ j ∈ range (i + 1 - (r₀ + k - 1)), w (f 0 j) := by
  have hP := O.hP; have hk := O.hk; have hrk := O.hrk
  calc ∑ j ∈ range m, (if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0)
      ≤ ∑ j ∈ range m, (if j < i + 1 - (r₀ + k - 1) then w (f 0 j) else 0) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        by_cases he : E (f 0 i) (f 1 j) = true
        · have hbd := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) hi hj' he
          rw [ite_eq_left he, ite_eq_left (by omega : j < i + 1 - (r₀ + k - 1))]
        · rw [ite_eq_right he]
          by_cases hlt : j < i + 1 - (r₀ + k - 1)
          · rw [ite_eq_left hlt]; exact (hpos _ (O.f_mem_V (by omega) hj')).le
          · rw [ite_eq_right hlt]
    _ = ∑ j ∈ range (i + 1 - (r₀ + k - 1)), w (f 0 j) := by
        rw [← sum_filter]
        congr 1
        ext j
        simp only [mem_filter, mem_range]
        omega

/-- For `r₀ + k - 1 ≤ i < m - 1`:
`((P : ℚ) - 1) * w (f 0 i) < q * w (f 0 (i + 1)) + q * ((P : ℚ) - 1) * ∑_{j < i + 1 - L} w (f 0 j)`. -/
lemma offset_ratio_mid (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v)
    {i : ℕ} (hiL : r₀ + k - 1 ≤ i) (hi1 : i + 1 < m) :
    ((P : ℚ) - 1) * w (f 0 i) <
      (q : ℚ) * w (f 0 (i + 1)) +
        (q : ℚ) * (((P : ℚ) - 1) * ∑ j ∈ range (i + 1 - (r₀ + k - 1)), w (f 0 j)) := by
  have hP := O.hP
  have hi : i < m := by omega
  have hbud := O.offset_layer_budget free small hpos hsym hstrict hi
  have hst := hstrict (f 0 i) (O.f_mem_V (by omega) hi)
  rw [O.sym_row_general hsym hi, ite_eq_left hi1] at hst
  have hcross := O.offset_cross_sum_le free hpos hi hiL
  have hPm1_nn : (0 : ℚ) ≤ (P : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    linarith
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hmul : (q : ℚ) * (((P : ℚ) - 1) * (∑ j ∈ range m, if E (f 0 i) (f 1 j) = true then w (f 0 j) else 0)) ≤
      (q : ℚ) * (((P : ℚ) - 1) * ∑ j ∈ range (i + 1 - (r₀ + k - 1)), w (f 0 j)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross hPm1_nn) hq_nn
  rw [mul_add, mul_add] at hst
  rw [sub_mul, one_mul]
  linarith

/-- Last-layer (`i = m - 1`) ratio inequality:
`w (f 0 (m - 1)) < (q : ℚ) * ∑ j ∈ range (r₀ + 1), w (f 0 j)`. -/
lemma offset_ratio_last (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    w (f 0 (m - 1)) < (q : ℚ) * ∑ j ∈ range (r₀ + 1), w (f 0 j) := by
  have hP := O.hP; have hm2 := O.hm_ge_two; have hk := O.hk; have hrk := O.hrk
  have hi : m - 1 < m := by omega
  have hni1 : ¬ (m - 1 + 1 < m) := by omega
  have hiL : r₀ + k - 1 ≤ m - 1 := by omega
  have hrange_eq : m - 1 + 1 - (r₀ + k - 1) = r₀ + 1 := by omega
  have hbud := O.offset_layer_budget free small hpos hsym hstrict hi
  have hst := hstrict (f 0 (m - 1)) (O.f_mem_V (by omega) hi)
  rw [O.sym_row_general hsym hi, ite_eq_right hni1, zero_add] at hst
  have hcross := O.offset_cross_sum_le free hpos hi hiL
  rw [hrange_eq] at hcross
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    linarith
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hmul : (q : ℚ) * (((P : ℚ) - 1) * (∑ j ∈ range m, if E (f 0 (m - 1)) (f 1 j) = true then w (f 0 j) else 0)) ≤
      (q : ℚ) * (((P : ℚ) - 1) * ∑ j ∈ range (r₀ + 1), w (f 0 j)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross hPm1_pos.le) hq_nn
  rw [mul_add] at hst
  have hlt_Pm1 : ((P : ℚ) - 1) * w (f 0 (m - 1)) <
      ((P : ℚ) - 1) * ((q : ℚ) * ∑ j ∈ range (r₀ + 1), w (f 0 j)) := by
    have hcomm : (q : ℚ) * (((P : ℚ) - 1) * ∑ j ∈ range (r₀ + 1), w (f 0 j)) =
        ((P : ℚ) - 1) * ((q : ℚ) * ∑ j ∈ range (r₀ + 1), w (f 0 j)) := by ring
    rw [sub_mul, one_mul]
    linarith
  exact lt_of_mul_lt_mul_left hlt_Pm1 hPm1_pos.le

/-- **Theorem 4A (`offset_period_upper_bound_all_q_all_r0`):**
For EVERY odd `q ≥ 3`, EVERY `r₀ ≥ 0`, EVERY `k ≥ 1`, and EVERY `P ≥ 3`:
if `¬SmallRow q E V` on a `QFree q` `BalancedOffsetOrbit q P m k r₀`, then
  `P - 1 < (2 * r₀ + 1) * q ^ 2`. -/
theorem offset_period_upper_bound_all_q_all_r0
    (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (hbad : ¬ SmallRow q E V) :
    P - 1 < (2 * r₀ + 1) * q ^ 2 := by
  have hP := O.hP; have hq := O.hq; have hk := O.hk; have hrk := O.hrk; have hsum := O.hsum
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := symWeight m P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v := O.symWeight_strict hz_strict
  set L := r₀ + k - 1 with hLdef
  have hL1 : 1 ≤ L := O.hL_ge_one
  have hLm : L < m := O.hL_lt_m
  have hr0L : r₀ ≤ L := by omega
  have haL_pos : 0 < w (f 0 L) := hw_pos _ (O.f_mem_V (by omega) hLm)
  by_contra hge
  have hge_nat : (2 * r₀ + 1) * q ^ 2 ≤ P - 1 := by omega
  have hq_le_Pm1_nat : q ≤ P - 1 := by
    have h1 : q * 1 ≤ q * q := Nat.mul_le_mul_left q (by omega)
    have h2 : 1 * (q * q) ≤ (2 * r₀ + 1) * (q * q) := Nat.mul_le_mul_right _ (by omega)
    have hsq : q ^ 2 = q * q := sq q
    rw [hsq] at hge_nat
    omega
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    linarith
  have hq_le_Pm1 : (q : ℚ) ≤ (P : ℚ) - 1 := by
    have hcast : (q : ℚ) ≤ ((P - 1 : ℕ) : ℚ) := by exact_mod_cast hq_le_Pm1_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one] at hcast
  have hge_Q : ((2 * r₀ + 1 : ℕ) : ℚ) * (q : ℚ) ^ 2 ≤ (P : ℚ) - 1 := by
    have hcast : (((2 * r₀ + 1) * q ^ 2 : ℕ) : ℚ) ≤ ((P - 1 : ℕ) : ℚ) := by exact_mod_cast hge_nat
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one] at hcast
    exact hcast
  -- Step 1: For all d ≤ L, w (f 0 (L - d)) ≤ w (f 0 L)
  have hdown : ∀ d, d ≤ L → w (f 0 (L - d)) ≤ w (f 0 L) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hjL : L - (d + 1) < L := by omega
      have hsucc : L - (d + 1) + 1 = L - d := by omega
      have hrat := O.offset_ratio_lt_L free small hw_pos hw_sym hw_strict hjL
      rw [hsucc] at hrat
      have hnext_pos : 0 < w (f 0 (L - d)) := hw_pos _ (O.f_mem_V (by omega) (by omega))
      have hle_Pm1 : (q : ℚ) * w (f 0 (L - d)) ≤ ((P : ℚ) - 1) * w (f 0 (L - d)) :=
        mul_le_mul_of_nonneg_right hq_le_Pm1 hnext_pos.le
      have hlt : w (f 0 (L - (d + 1))) < w (f 0 (L - d)) :=
        lt_of_mul_lt_mul_left (lt_of_lt_of_le hrat hle_Pm1) hPm1_pos.le
      linarith
  have hle_L : ∀ j ≤ L, w (f 0 j) ≤ w (f 0 L) := by
    intro j hj
    have heq : L - (L - j) = j := by omega
    rw [← heq]
    exact hdown (L - j) (by omega)
  have hscaled_lt_L : ∀ j < L, ((P : ℚ) - 1) * w (f 0 j) < (q : ℚ) * w (f 0 L) := by
    intro j hj
    have hrat := O.offset_ratio_lt_L free small hw_pos hw_sym hw_strict hj
    have hle1 : w (f 0 (j + 1)) ≤ w (f 0 L) := hle_L (j + 1) (by omega)
    exact lt_of_lt_of_le hrat (mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg q))
  -- Step 2: Split r₀ = 0 vs 1 ≤ r₀
  by_cases hr0_zero : r₀ = 0
  · have hmL : m - 1 = L := by omega
    have hlast := O.offset_ratio_last free small hw_pos hw_sym hw_strict
    rw [hr0_zero, hmL, show (0 : ℕ) + 1 = 1 from rfl, sum_range_one] at hlast
    have h0 := hscaled_lt_L 0 (by omega)
    have hmul1 : ((P : ℚ) - 1) * w (f 0 L) < ((P : ℚ) - 1) * ((q : ℚ) * w (f 0 0)) :=
      mul_lt_mul_of_pos_left hlast hPm1_pos
    have hmul2 : (q : ℚ) * (((P : ℚ) - 1) * w (f 0 0)) < (q : ℚ) * ((q : ℚ) * w (f 0 L)) :=
      mul_lt_mul_of_pos_left h0 (by exact_mod_cast (by omega : 0 < q))
    have hcomm1 : ((P : ℚ) - 1) * ((q : ℚ) * w (f 0 0)) = (q : ℚ) * (((P : ℚ) - 1) * w (f 0 0)) := by ring
    have hcomm2 : (q : ℚ) * ((q : ℚ) * w (f 0 L)) = (q : ℚ) ^ 2 * w (f 0 L) := by ring
    have hlt_sq : ((P : ℚ) - 1) * w (f 0 L) < (q : ℚ) ^ 2 * w (f 0 L) := by linarith
    have hq_sq_le : (q : ℚ) ^ 2 ≤ (P : ℚ) - 1 := by
      rw [hr0_zero] at hge_Q; norm_num at hge_Q; exact hge_Q
    have hge_mul := mul_le_mul_of_nonneg_right hq_sq_le haL_pos.le
    linarith
  · have hr0_pos : 1 ≤ r₀ := by omega
    have hq_pos_Q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
    -- Bound w (f 0 (m - 1)) < q * (r₀ + 1) * w (f 0 L)
    have hlast_bd : w (f 0 (m - 1)) < (q : ℚ) * ((r₀ + 1 : ℕ) : ℚ) * w (f 0 L) := by
      have hlast := O.offset_ratio_last free small hw_pos hw_sym hw_strict
      have hsum_le : ∑ j ∈ range (r₀ + 1), w (f 0 j) ≤ ((r₀ + 1 : ℕ) : ℚ) * w (f 0 L) := by
        calc ∑ j ∈ range (r₀ + 1), w (f 0 j)
            ≤ ∑ _j ∈ range (r₀ + 1), w (f 0 L) :=
              sum_le_sum fun j hj => hle_L j (by have := mem_range.mp hj; omega)
          _ = ((r₀ + 1 : ℕ) : ℚ) * w (f 0 L) := by simp only [sum_const, card_range, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum_le hq_pos_Q.le
      have hassoc : (q : ℚ) * (((r₀ + 1 : ℕ) : ℚ) * w (f 0 L)) =
          (q : ℚ) * ((r₀ + 1 : ℕ) : ℚ) * w (f 0 L) := by ring
      linarith
    -- Backward induction: for all d with 1 ≤ d ≤ r₀, w (f 0 (m - 1 - d)) < w (f 0 L)
    have hback : ∀ d, 1 ≤ d → d ≤ r₀ → w (f 0 (m - 1 - d)) < w (f 0 L) := by
      intro d
      induction d with
      | zero => intro h1; omega
      | succ d ih =>
        intro _ hd
        set i := m - 1 - (d + 1) with hidef
        have hiL : L ≤ i := by omega
        have hi1 : i + 1 < m := by omega
        have hi_range : i + 1 - L = r₀ - d := by omega
        have hmid := O.offset_ratio_mid free small hw_pos hw_sym hw_strict hiL hi1
        rw [hi_range] at hmid
        -- Bound ((P - 1) * ∑_{j < r₀ - d} w (f 0 j)) ≤ (r₀ : ℚ) * (q * w (f 0 L))
        have hcross_bd : ((P : ℚ) - 1) * ∑ j ∈ range (r₀ - d), w (f 0 j) ≤
            (r₀ : ℚ) * ((q : ℚ) * w (f 0 L)) := by
          rw [mul_sum]
          have h1 : ∑ j ∈ range (r₀ - d), ((P : ℚ) - 1) * w (f 0 j) ≤
              ∑ _j ∈ range (r₀ - d), ((q : ℚ) * w (f 0 L)) :=
            sum_le_sum fun j hj => (hscaled_lt_L j (by have := mem_range.mp hj; omega)).le
          rw [sum_const, card_range, nsmul_eq_mul] at h1
          have hcard_le : ((r₀ - d : ℕ) : ℚ) ≤ (r₀ : ℚ) := by exact_mod_cast (by omega : r₀ - d ≤ r₀)
          exact h1.trans (mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hq_pos_Q.le haL_pos.le))
        by_cases hd0 : d = 0
        · have hi_succ : i + 1 = m - 1 := by omega
          rw [hi_succ] at hmid
          have h1 := mul_lt_mul_of_pos_left hlast_bd hq_pos_Q
          have h2 := mul_le_mul_of_nonneg_left hcross_bd hq_pos_Q.le
          have hcomb : (q : ℚ) * ((q : ℚ) * ((r₀ + 1 : ℕ) : ℚ) * w (f 0 L)) +
              (q : ℚ) * ((r₀ : ℚ) * ((q : ℚ) * w (f 0 L))) =
              ((2 * r₀ + 1 : ℕ) : ℚ) * (q : ℚ) ^ 2 * w (f 0 L) := by
            push_cast; ring
          have hbound_Pm1 : ((2 * r₀ + 1 : ℕ) : ℚ) * (q : ℚ) ^ 2 * w (f 0 L) ≤
              ((P : ℚ) - 1) * w (f 0 L) :=
            mul_le_mul_of_nonneg_right hge_Q haL_pos.le
          exact lt_of_mul_lt_mul_left (by linarith : ((P : ℚ) - 1) * w (f 0 i) < ((P : ℚ) - 1) * w (f 0 L))
            hPm1_pos.le
        · have hi_succ : i + 1 = m - 1 - d := by omega
          have hprev := ih (by omega) (by omega)
          rw [hi_succ] at hmid
          have h1 := mul_lt_mul_of_pos_left hprev hq_pos_Q
          have h2 := mul_le_mul_of_nonneg_left hcross_bd hq_pos_Q.le
          have hq_le_sq : (q : ℚ) ≤ (q : ℚ) ^ 2 := by
            have h1q : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 1 ≤ q)
            have := mul_le_mul_of_nonneg_left h1q hq_pos_Q.le
            linarith [mul_one (q : ℚ), sq (q : ℚ)]
          have hcoeff_le : (q : ℚ) + (r₀ : ℚ) * (q : ℚ) ^ 2 ≤ ((2 * r₀ + 1 : ℕ) : ℚ) * (q : ℚ) ^ 2 := by
            have hnn : 0 ≤ (r₀ : ℚ) * (q : ℚ) ^ 2 := mul_nonneg (Nat.cast_nonneg r₀) (sq_nonneg _)
            have hexp : ((2 * r₀ + 1 : ℕ) : ℚ) * (q : ℚ) ^ 2 =
                2 * ((r₀ : ℚ) * (q : ℚ) ^ 2) + (q : ℚ) ^ 2 := by push_cast; ring
            rw [hexp]; linarith
          have hstep : (q : ℚ) * w (f 0 L) + (q : ℚ) * ((r₀ : ℚ) * ((q : ℚ) * w (f 0 L))) ≤
              ((2 * r₀ + 1 : ℕ) : ℚ) * (q : ℚ) ^ 2 * w (f 0 L) := by
            have hlhs : (q : ℚ) * w (f 0 L) + (q : ℚ) * ((r₀ : ℚ) * ((q : ℚ) * w (f 0 L))) =
                ((q : ℚ) + (r₀ : ℚ) * (q : ℚ) ^ 2) * w (f 0 L) := by ring
            rw [hlhs]
            exact mul_le_mul_of_nonneg_right hcoeff_le haL_pos.le
          have hbound_Pm1 : ((2 * r₀ + 1 : ℕ) : ℚ) * (q : ℚ) ^ 2 * w (f 0 L) ≤
              ((P : ℚ) - 1) * w (f 0 L) :=
            mul_le_mul_of_nonneg_right hge_Q haL_pos.le
          exact lt_of_mul_lt_mul_left (by linarith : ((P : ℚ) - 1) * w (f 0 i) < ((P : ℚ) - 1) * w (f 0 L))
            hPm1_pos.le
    have hcontra := hback r₀ hr0_pos le_rfl
    have hm_sub : m - 1 - r₀ = L := by omega
    rw [hm_sub] at hcontra
    exact lt_irrefl _ hcontra

/-- **Corollary (`offset_period_lt_q_cube`):**
Uniform `r₀`-free period cap across EVERY `BalancedOffsetOrbit` of EVERY offset `r₀ ≥ 0`
and EVERY odd `q ≥ 3`: `¬SmallRow q E V → P ≤ q ^ 3`. -/
theorem offset_period_lt_q_cube (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (hbad : ¬ SmallRow q E V) :
    P ≤ q ^ 3 := by
  have hbd := O.offset_period_upper_bound_all_q_all_r0 free small hbad
  have hodd := O.hodd; have hk := O.hk
  have h2r : 2 * r₀ + 1 ≤ q := by omega
  have hmul : (2 * r₀ + 1) * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) h2r
  have hcube : q * q ^ 2 = q ^ 3 := by ring
  omega

/-- **Theorem 4B (`offset_q3_r1_period_le_20`):**
Sharp period bound for the `q = 3` `(1, 1, 1)` offset orbit (`m = 3, k = 1, r₀ = 1`):
every `QFree(3)` `(1, 1, 1)` offset orbit with `P ≥ 21` satisfies `SmallRow 3 E V` unconditionally! -/
theorem offset_q3_r1_period_le_20 (O : BalancedOffsetOrbit 3 P 3 1 1 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (hbad : ¬ SmallRow 3 E V) :
    P ≤ 20 := by
  have hP := O.hP
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := symWeight 3 P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < 3, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := O.symWeight_strict hz_strict
  have h0 := O.offset_ratio_lt_L free small hw_pos hw_sym hw_strict (i := 0) (by decide)
  have h1 := O.offset_ratio_mid free small hw_pos hw_sym hw_strict (i := 1) (by decide) (by decide)
  have h2 := O.offset_ratio_last free small hw_pos hw_sym hw_strict
  rw [show (1 + 1 - (1 + 1 - 1) : ℕ) = 1 from rfl, sum_range_one] at h1
  rw [show (1 + 1 : ℕ) = 2 from rfl, sum_range_succ, sum_range_one] at h2
  norm_num at h0 h1 h2
  rw [mul_add] at h2
  have ha1 : 0 < w (f 0 1) := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    linarith
  have hcomb : ((P : ℚ) - 1) * w (f 0 1) < 9 * w (f 0 1) + (3 * ((P : ℚ) - 1) + 9) * w (f 0 0) := by
    have : (3 * ((P : ℚ) - 1) + 9) * w (f 0 0) = 3 * (((P : ℚ) - 1) * w (f 0 0)) + 9 * w (f 0 0) := by ring
    linarith
  have hmul1 : ((P : ℚ) - 1) * (((P : ℚ) - 1) * w (f 0 1)) <
      ((P : ℚ) - 1) * (9 * w (f 0 1) + (3 * ((P : ℚ) - 1) + 9) * w (f 0 0)) :=
    mul_lt_mul_of_pos_left hcomb hPm1_pos
  have hmul0 : (3 * ((P : ℚ) - 1) + 9) * (((P : ℚ) - 1) * w (f 0 0)) <
      (3 * ((P : ℚ) - 1) + 9) * (3 * w (f 0 1)) :=
    mul_lt_mul_of_pos_left h0 (by linarith)
  have hrewL : ((P : ℚ) - 1) * (((P : ℚ) - 1) * w (f 0 1)) = ((P : ℚ) - 1) ^ 2 * w (f 0 1) := by ring
  have hrewR : ((P : ℚ) - 1) * (9 * w (f 0 1) + (3 * ((P : ℚ) - 1) + 9) * w (f 0 0)) =
      9 * ((P : ℚ) - 1) * w (f 0 1) + (3 * ((P : ℚ) - 1) + 9) * (((P : ℚ) - 1) * w (f 0 0)) := by ring
  have hrewR2 : 9 * ((P : ℚ) - 1) * w (f 0 1) + (3 * ((P : ℚ) - 1) + 9) * (3 * w (f 0 1)) =
      (18 * ((P : ℚ) - 1) + 27) * w (f 0 1) := by ring
  have hquad : ((P : ℚ) - 1) ^ 2 < 18 * ((P : ℚ) - 1) + 27 :=
    lt_of_mul_lt_mul_right (by linarith : ((P : ℚ) - 1) ^ 2 * w (f 0 1) < (18 * ((P : ℚ) - 1) + 27) * w (f 0 1))
      ha1.le
  by_contra hgt
  have hP21 : (20 : ℚ) ≤ (P : ℚ) - 1 := by
    have : (21 : ℚ) ≤ (P : ℚ) := by exact_mod_cast (by omega : 21 ≤ P)
    linarith
  have hmul20 : (20 : ℚ) * 2 ≤ ((P : ℚ) - 1) * (((P : ℚ) - 1) - 18) :=
    mul_le_mul hP21 (by linarith) (by norm_num) (by linarith)
  have hexp : ((P : ℚ) - 1) * (((P : ℚ) - 1) - 18) = ((P : ℚ) - 1) ^ 2 - 18 * ((P : ℚ) - 1) := by ring
  linarith

/-- Sharp period bound `P ≤ 18` for the `q = 3` `(1, 1, 1)` offset orbit without the optional
shortcut arc `f 0 2 → f 1 0`. -/
theorem offset_q3_r1_period_le_18_no_shortcut (O : BalancedOffsetOrbit 3 P 3 1 1 E V W B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (hno : E (f 0 2) (f 1 0) = false) (hbad : ¬ SmallRow 3 E V) :
    P ≤ 18 := by
  have hP := O.hP
  obtain ⟨z, hz_nn, _, hz_strict⟩ := strict_witness_of_not_smallRow hbad
  have hz_pos := strict_positive_of_proper_smallRow (small.induced free) z hz_nn hz_strict
  let w := symWeight 3 P W f z
  have hw_pos : ∀ v ∈ V, 0 < w v := O.symWeight_pos hz_pos
  have hw_sym : ∀ t < P, ∀ i < 3, w (f t i) = w (f 0 i) := fun t ht i hi => O.symWeight_petal_eq z ht hi
  have hw_strict : ∀ v ∈ V, mass V w < WeightedSD.row 3 E V w v := O.symWeight_strict hz_strict
  have h0 := O.offset_ratio_lt_L free small hw_pos hw_sym hw_strict (i := 0) (by decide)
  have h1 := O.offset_ratio_mid free small hw_pos hw_sym hw_strict (i := 1) (by decide) (by decide)
  rw [show (1 + 1 - (1 + 1 - 1) : ℕ) = 1 from rfl, sum_range_one] at h1
  norm_num at h0 h1
  -- Sharp last-layer row: only j = 1 contributes!
  have hbud2 := O.offset_layer_budget free small hw_pos hw_sym hw_strict (i := 2) (by decide)
  have hst2 := hw_strict (f 0 2) (O.f_mem_V (by omega) (by decide))
  rw [O.sym_row_general hw_sym (i := 2) (by decide), ite_eq_right (by decide : ¬ (2 + 1 < 3)), zero_add] at hst2
  have hsum2 : (∑ j ∈ range 3, if E (f 0 2) (f 1 j) = true then w (f 0 j) else 0) = w (f 0 1) := by
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    have h21 : E (f 0 2) (f 1 1) = true := O.bridge_out 0 (by omega) 1 (by omega) (by omega)
    have h22 : E (f 0 2) (f 1 2) = false := Bool.eq_false_iff.mpr fun h => by
      have := O.offset_cross_arc_bound free (by omega) (by omega) (by omega) (by decide) (by decide) h
      omega
    rw [hno, h21, h22]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  rw [hsum2] at hst2
  norm_num at hbud2 hst2
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    linarith
  have h2 : w (f 0 2) < 3 * w (f 0 1) := by
    have hlt : ((P : ℚ) - 1) * w (f 0 2) < ((P : ℚ) - 1) * (3 * w (f 0 1)) := by
      have hcomm : 3 * (((P : ℚ) - 1) * w (f 0 1)) = ((P : ℚ) - 1) * (3 * w (f 0 1)) := by ring
      rw [mul_add] at hst2
      rw [sub_mul, one_mul]
      linarith
    exact lt_of_mul_lt_mul_left hlt hPm1_pos.le
  have ha1 : 0 < w (f 0 1) := hw_pos _ (O.f_mem_V (by omega) (by omega))
  have hlt18 : ((P : ℚ) - 1) * w (f 0 1) < 18 * w (f 0 1) := by linarith
  have hPm1_lt : (P : ℚ) - 1 < 18 := lt_of_mul_lt_mul_right hlt18 ha1.le
  by_contra hgt
  have hP19 : (19 : ℚ) ≤ (P : ℚ) := by exact_mod_cast (by omega : 19 ≤ P)
  linarith

/-! ### 6. All-Odd-`q` (`r₀ = 0`, `q = 2 * m - 1`) Entry/Exit Separation, Zero Direct Arcs (`q ≥ 5`),
    Exterior Mass `> 1 / q`, and Exit Mass Floor -/

/-- **Theorem 5A (`all_odd_q_no_short_walk_Ui_Vj`):**
In ANY `QFree q` `P`-petal flower (`r₀ = 0, k = m, 2 * m = q + 1, m ≥ 2, P ≥ 3`), every walk
`Walk E V u v L` from `u ∈ outN E W (f 0 i)` to `v ∈ inN E W (f 0 j)` satisfies:
- `j ≤ i → q < L + 2 + (i - j)`
- `i < j → q + j < L + m + 2 + i`. -/
theorem all_odd_q_no_short_walk_Ui_Vj (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) {i j u v L : ℕ} (hi : i < m) (hj : j < m)
    (hu : u ∈ outN E W (f 0 i)) (hv : v ∈ inN E W (f 0 j)) (hw : Walk E V u v L) :
    (j ≤ i → q < L + 2 + (i - j)) ∧ (i < j → q + j < L + m + 2 + i) := by
  have hP := O.hP
  have huW := (mem_outN.mp hu).1; have huArc := (mem_outN.mp hu).2
  have hvW := (mem_inN.mp hv).1; have hvArc := (mem_inN.mp hv).2
  constructor
  · intro hji
    -- f 0 j →* f 0 i → u →* v → f 0 j
    have w1 : Walk E V (f 0 j) (f 0 i) (i - j) := O.block_walk (by omega) hji hi
    have w2 : Walk E V (f 0 i) (f 0 j) ((L + 1) + 1) :=
      .step (O.ext_sub_V huW) huArc (hw.snoc (O.f_mem_V (by omega) hj) hvArc)
    have cyc : Walk E V (f 0 j) (f 0 j) ((i - j) + ((L + 1) + 1)) := w1.append w2
    by_contra hle
    exact free (f 0 j) _ (by omega) (by omega) cyc
  · intro hij
    -- f 0 j →* f 0 (m - 1) → f 1 0 →* f 1 i → u →* v → f 0 j
    have w1 : Walk E V (f 0 j) (f 0 (m - 1)) (m - 1 - j) :=
      O.block_walk (by omega) (by omega) (by omega)
    have w2 : Walk E V (f 1 0) (f 1 i) i := by
      simpa only [Nat.sub_zero] using O.block_walk (t := 1) (by omega) (Nat.zero_le i) hi
    have hbr : E (f 0 (m - 1)) (f 1 0) = true := O.bridge_out 0 (by omega) 1 (by omega) (by omega)
    have hu1 : E (f 1 i) u = true := (O.outW 1 (by omega) i hi u huW).trans huArc
    have p1 : Walk E V (f 0 j) (f 1 0) ((m - 1 - j) + 1) := w1.snoc (O.f_mem_V (by omega) (by omega)) hbr
    have p2 : Walk E V (f 1 0) (f 0 j) (i + ((L + 1) + 1)) :=
      w2.append (.step (O.ext_sub_V huW) hu1 (hw.snoc (O.f_mem_V (by omega) hj) hvArc))
    have cyc : Walk E V (f 0 j) (f 0 j) (((m - 1 - j) + 1) + (i + ((L + 1) + 1))) := p1.append p2
    by_contra hle
    exact free (f 0 j) _ (by omega) (by omega) cyc

/-- **Theorem 5B (`all_odd_q_no_short_entry_exit_walk`):**
In ANY `QFree q` `P`-petal flower (`r₀ = 0, q = 2 * m - 1, m ≥ 2, P ≥ 3`), every walk from
`entrySet` to `exitSet` has length `L ≥ m - 1`. -/
theorem all_odd_q_no_short_entry_exit_walk (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) {u v L : ℕ}
    (hu : u ∈ entrySet m W f E) (hv : v ∈ exitSet m W f E) (hw : Walk E V u v L) :
    m - 1 ≤ L := by
  obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv
  have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
  have hsum := O.hsum; have hm2 := O.hm_ge_two
  have hbd := O.all_odd_q_no_short_walk_Ui_Vj free hi' hj' hui hvj hw
  by_cases hji : j ≤ i
  · have := hbd.1 hji; omega
  · have := hbd.2 (by omega); omega

/-- **Corollary (`all_odd_q_entry_exit_disjoint`):**
For EVERY odd `q ≥ 3` (`m ≥ 2`) and EVERY `P ≥ 3`, `entrySet` and `exitSet` are disjoint! -/
theorem all_odd_q_entry_exit_disjoint (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) :
    Disjoint (entrySet m W f E) (exitSet m W f E) := by
  have hm2 := O.hm_ge_two
  refine disjoint_left.mpr fun u huIn huOut => ?_
  have := O.all_odd_q_no_short_entry_exit_walk free huIn huOut (.refl u)
  omega

/-- **Corollary (`all_odd_q_ge_five_no_entry_exit_arc`):**
For EVERY odd `q ≥ 5` (`3 ≤ m`) and EVERY `P ≥ 3`, there are ZERO direct arcs from `entrySet`
to `exitSet` (`E u v = false`)! -/
theorem all_odd_q_ge_five_no_entry_exit_arc (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) (hq5 : 5 ≤ q) {u v : ℕ}
    (hu : u ∈ entrySet m W f E) (hv : v ∈ exitSet m W f E) :
    E u v = false := by
  have hsum := O.hsum
  cases h : E u v
  · rfl
  · exfalso
    have hvW : v ∈ W := O.exitSet_sub_W hv
    have hlen := O.all_odd_q_no_short_entry_exit_walk free hu hv
      (.step (O.ext_sub_V hvW) h (.refl v))
    omega

/-- **Corollary (`all_odd_q_same_layer_walk_ge`):**
For EVERY odd `q ≥ 3` and EVERY layer `i < m`, every walk from `outN E W (f 0 i)` to
`inN E W (f 0 i)` has length `L ≥ q - 1`. -/
theorem all_odd_q_same_layer_walk_ge (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) {i u v L : ℕ} (hi : i < m)
    (hu : u ∈ outN E W (f 0 i)) (hv : v ∈ inN E W (f 0 i)) (hw : Walk E V u v L) :
    q - 1 ≤ L := by
  have h := (O.all_odd_q_no_short_walk_Ui_Vj free hi hi hu hv hw).1 le_rfl
  omega

/-- Any walk from `u ∈ W` to `x ∈ core P B` of length `L` hits some exit vertex `v ∈ exitSet`
in `L' + 1 ≤ L` steps. -/
private lemma walk_W_to_core_hits_exit (O : BalancedOffsetOrbit q P m k r₀ E V W B f)
    {u x L : ℕ} (hu : u ∈ W) (hx : x ∈ core P B) (hw : Walk E V u x L) :
    ∃ v ∈ exitSet m W f E, ∃ L', L' + 1 ≤ L ∧ Walk E V u v L' := by
  induction hw with
  | refl => exact absurd hu (disjoint_left.mp O.disj_core_ext hx)
  | @step a b c l hb hab tail ih =>
    rcases O.mem_V_cases hb with ⟨t, ht, j, hj, rfl⟩ | hbW
    · have ha_exit : a ∈ exitSet m W f E := by
        refine mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_inN.mpr ⟨hu, ?_⟩⟩
        exact (O.inW t ht j hj a hu).symm.trans hab
      exact ⟨a, ha_exit, 0, by omega, .refl a⟩
    · obtain ⟨v, hv, L', hL', hw'⟩ := ih hbW hx
      exact ⟨v, hv, L' + 1, by omega, .step hb hab hw'⟩

/-- **Theorem 5C (`all_odd_q_entry_sub_interior_W`):**
In ANY `QFree q` `P`-petal flower (`r₀ = 0, q = 2 * m - 1, m ≥ 2, P ≥ 3`), every entry vertex
stays inside `W` for at least `m - 1` steps:
  `entrySet m W f E ⊆ interior E V W (m - 1)`. -/
theorem all_odd_q_entry_sub_interior_W (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) :
    entrySet m W f E ⊆ interior E V W (m - 1) := by
  intro u hu
  have huW := O.entrySet_sub_W hu
  refine mem_filter.mpr ⟨O.ext_sub_V huW, fun x hx => ?_⟩
  obtain ⟨hxV, l, hl, walk⟩ := mem_ball.mp hx
  rw [← O.cover] at hxV
  rcases mem_union.mp hxV with hxC | hxW
  · exfalso
    obtain ⟨v, hv, L', hL', hw'⟩ := O.walk_W_to_core_hits_exit huW hxC walk
    have hge := O.all_odd_q_no_short_entry_exit_walk free hu hv hw'
    omega
  · exact hxW

/-- **Theorem 5D (`all_odd_q_exterior_mass_gt_inv_q`):**
On EVERY `QFree q` `P`-petal flower (`r₀ = 0, q = 2 * m - 1, m ≥ 2, P ≥ 3`), any positive
`P`-petal-symmetric strict row witness `w` satisfies:
  `mass V w < (q : ℚ) * mass W w`  and
  `(q : ℚ) * (P : ℚ) * (∑ i ∈ range m, w (f 0 i)) < ((q : ℚ) - 1) * mass V w`. -/
theorem all_odd_q_exterior_mass_gt_inv_q (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) {w : ℕ → ℚ}
    (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    mass V w < (q : ℚ) * mass W w ∧
    (q : ℚ) * (P : ℚ) * (∑ i ∈ range m, w (f 0 i)) < ((q : ℚ) - 1) * mass V w := by
  obtain ⟨i, hiL, u, hu⟩ := O.offset_exists_entry_nonempty free hpos hsym hstrict
  have hLm := O.hL_lt_m
  have huW := (mem_outN.mp hu).1
  have huIn : u ∈ entrySet m W f E := mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), hu⟩
  have hout_sub : outN E V u ⊆ W.erase u := by
    intro v hv
    obtain ⟨hvV, huv⟩ := mem_outN.mp hv
    have hvW : v ∈ W := by
      have hm2 := O.hm_ge_two
      have hint := O.all_odd_q_entry_sub_interior_W free huIn
      exact (mem_filter.mp hint).2 (mem_ball.mpr ⟨hvV, 1, by omega, .step hvV huv (.refl v)⟩)
    refine mem_erase.mpr ⟨?_, hvW⟩
    intro heq
    rw [heq] at huv
    exact free u 1 (by decide) (by have := O.hq; omega) (.step (O.ext_sub_V huW) huv (.refl u))
  have hst := hstrict u (O.ext_sub_V huW)
  rw [WeightedSD.row, outW_eq_mass] at hst
  have hmono : mass (outN E V u) w ≤ mass (W.erase u) w :=
    mass_mono hout_sub fun x hx => (hpos x (O.ext_sub_V (mem_erase.mp hx).2)).le
  have herase : mass (W.erase u) w + w u = mass W w := sum_erase_add W w huW
  have hwu : 0 < w u := hpos u (O.ext_sub_V huW)
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast O.hq
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := by linarith
  have hmul_mono := mul_le_mul_of_nonneg_left hmono hq_nn
  have hq_wu : w u < (q : ℚ) * w u := by
    have := mul_lt_mul_of_pos_right (by linarith : (1 : ℚ) < (q : ℚ)) hwu
    linarith
  have hWgt : mass V w < (q : ℚ) * mass W w := by
    have hexp : (q : ℚ) * mass (W.erase u) w + (q : ℚ) * w u = (q : ℚ) * mass W w := by
      rw [← mul_add, herase]
    linarith
  have hmass := O.sym_mass hsym
  have hcore_lt : (q : ℚ) * ((P : ℚ) * ∑ i ∈ range m, w (f 0 i)) < ((q : ℚ) - 1) * mass V w := by
    have hmulV : (q : ℚ) * mass V w = (q : ℚ) * ((P : ℚ) * ∑ i ∈ range m, w (f 0 i)) + (q : ℚ) * mass W w := by
      rw [hmass, mul_add]
    rw [sub_mul, one_mul]
    linarith
  have hassoc : (q : ℚ) * (P : ℚ) * (∑ i ∈ range m, w (f 0 i)) =
      (q : ℚ) * ((P : ℚ) * ∑ i ∈ range m, w (f 0 i)) := by ring
  exact ⟨hWgt, by rw [hassoc]; exact hcore_lt⟩

/-- **Theorem 5E (`all_odd_q_exit_mass_floor`):**
On EVERY `QFree q` `P`-petal flower (`r₀ = 0, q = 2 * m - 1, m ≥ 2, P ≥ 3`) with
`SmallerSmallRow q V.card`:
  `(P : ℚ) * (∑ i ∈ range m, w (f 0 i)) < ((q : ℚ) - 1) * mass (exitSet m W f E) w`. -/
theorem all_odd_q_exit_mass_floor (O : BalancedOffsetOrbit q P m m 0 E V W B f)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    {w : ℕ → ℚ} (hpos : ∀ v ∈ V, 0 < w v)
    (hsym : ∀ t < P, ∀ i < m, w (f t i) = w (f 0 i))
    (hstrict : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v) :
    (P : ℚ) * (∑ i ∈ range m, w (f 0 i)) < ((q : ℚ) - 1) * mass (exitSet m W f E) w := by
  let Eout := exitSet m W f E
  let S := W \ Eout
  have hEout_sub_W : Eout ⊆ W := O.exitSet_sub_W
  have hS_sub_W : S ⊆ W := sdiff_subset
  have hS_sub_V : S ⊆ V := hS_sub_W.trans O.ext_sub_V
  have hP := O.hP; have hm2 := O.hm_ge_two
  have hS_ne_V : S ≠ V := by
    intro heq
    have hf0 := O.f_mem_V (by omega : 0 < P) (by omega : 0 < m)
    rw [← heq] at hf0
    exact O.f_not_W (by omega) (by omega) (hS_sub_W hf0)
  obtain ⟨i, hiL, u0, hu0⟩ := O.offset_exists_entry_nonempty free hpos hsym hstrict
  have hLm := O.hL_lt_m
  have hu0In : u0 ∈ entrySet m W f E := mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), hu0⟩
  have hS_live : S.Nonempty :=
    ⟨u0, mem_sdiff.mpr ⟨(mem_outN.mp hu0).1,
      disjoint_left.mp (O.all_odd_q_entry_exit_disjoint free) hu0In⟩⟩
  obtain ⟨v, hvS, hvle⟩ :=
    small.induced free S hS_sub_V hS_ne_V w (fun x hx => (hpos x (hS_sub_V hx)).le) hS_live
  have hvW := (mem_sdiff.mp hvS).1
  have hvNotOut := (mem_sdiff.mp hvS).2
  have hout_sub_W : outN E V v ⊆ W := by
    intro x hx
    obtain ⟨hxV, hvx⟩ := mem_outN.mp hx
    rcases O.mem_V_cases hxV with ⟨t, ht, j, hj, rfl⟩ | hxW
    · exfalso
      have hvx0 : E v (f 0 j) = true := (O.inW t ht j hj v hvW).symm.trans hvx
      exact hvNotOut (mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_inN.mpr ⟨hvW, hvx0⟩⟩)
    · exact hxW
  have hrow_split : WeightedSD.row q E V w v ≤ WeightedSD.row q E S w v + (q : ℚ) * mass Eout w := by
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
        · exact (hpos x (O.ext_sub_V (hEout_sub_W hx2))).le
    have hsum_u : mass (outN E S v ∪ Eout) w = mass (outN E S v) w + mass Eout w := sum_union hdisj_u
    rw [hsum_u] at hm_le
    have hmul := mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg (α := ℚ) q)
    rw [mul_add] at hmul
    linarith
  have hst := hstrict v (hS_sub_V hvS)
  have hmass_W_split : mass S w + mass Eout w = mass W w := sum_sdiff hEout_sub_W
  have hmass_V := O.sym_mass hsym
  rw [sub_mul, one_mul]
  linarith

end BalancedOffsetOrbit

#print axioms BalancedOffsetOrbit.reverse
#print axioms BalancedOffsetOrbit.offset_cross_arc_bound
#print axioms BalancedOffsetOrbit.petal_cross_arc_iff
#print axioms BalancedOffsetOrbit.swapPetals_edge
#print axioms BalancedOffsetOrbit.walk_swapPetals
#print axioms BalancedOffsetOrbit.offset_outW_sub_interior_drop_layer
#print axioms BalancedOffsetOrbit.offset_inAll_sub_interior_W
#print axioms BalancedOffsetOrbit.offset_entry_mass_lower
#print axioms BalancedOffsetOrbit.offset_inAll_budget
#print axioms BalancedOffsetOrbit.offset_no_uniform_entry
#print axioms BalancedOffsetOrbit.offset_no_uniform_exit
#print axioms BalancedOffsetOrbit.offset_layer_budget
#print axioms BalancedOffsetOrbit.offset_period_upper_bound_all_q_all_r0
#print axioms BalancedOffsetOrbit.offset_period_lt_q_cube
#print axioms BalancedOffsetOrbit.offset_q3_r1_period_le_20
#print axioms BalancedOffsetOrbit.offset_q3_r1_period_le_18_no_shortcut
#print axioms BalancedOffsetOrbit.all_odd_q_no_short_walk_Ui_Vj
#print axioms BalancedOffsetOrbit.all_odd_q_no_short_entry_exit_walk
#print axioms BalancedOffsetOrbit.all_odd_q_entry_exit_disjoint
#print axioms BalancedOffsetOrbit.all_odd_q_ge_five_no_entry_exit_arc
#print axioms BalancedOffsetOrbit.all_odd_q_same_layer_walk_ge
#print axioms BalancedOffsetOrbit.all_odd_q_entry_sub_interior_W
#print axioms BalancedOffsetOrbit.all_odd_q_exterior_mass_gt_inv_q
#print axioms BalancedOffsetOrbit.all_odd_q_exit_mass_floor

end LeanCH.BR.Closure.AllOddQPetalAndOffsetOrbitClosure
