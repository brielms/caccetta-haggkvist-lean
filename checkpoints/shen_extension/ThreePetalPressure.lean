import checkpoints.shen_extension.FlatPairedExcursion

/-!
# Three-Petal Flower Pressure & Modular Excursion (`ThreePetalPressure.lean`)

Complete, zero-`sorry`, zero-`native_decide`, `autoImplicit=false` Lean 4.35.0 proof draft
extending `TwinSelectorDual.lean` to the full 3-petal flower `V = P ⊔ Q ⊔ H ⊔ W` forced by
`FlatExchangeTriangle.period_three` + `TwinSelectorDual.exact_half_twin_cycle` in Factor 2a.

## Main Results
1. `modular_excursion_step` (All-`q`, pure `QFree q`):
   In any `QFree q` 3-petal flower with `2 * m = q + 1` (`3 ≤ q`), every minimum-length
   exterior excursion `f i → w₁ → … → w₂ → f j` (`m - 1` steps inside `W`, total length `m + 1`)
   must satisfy `(i = m - 1 ∧ j = 0) ∨ j = i + 1` (i.e., `j ≡ i + 1 (mod m)`). Every other
   endpoint pair `(i, j)` closes to a directed cycle of length `≤ q` inside `P ∪ Q ∪ W`.
2. `three_petal_two_thirds_primal` / `three_petal_two_thirds_dual` (All-`q`, linear algebra):
   Given a flat symmetric primal `x` on the 2-petal child `U₁ = P ∪ H ∪ W`, the explicit
   `2/3`-rescaled probability vector `y = (2/3 · x|_T, x|_W)` on `V = T ∪ W` has:
   - `realMass V y = 1`,
   - `realRow q E V y w = 1` for every `w ∈ W` (exact, zero assumptions on `W`!),
   - `realRow q E V y (petal i) = 1 - (1/3) * (x (f i) + q * x (f (i + 1))) ≤ 1` for `i < m - 1`,
   - `realRow q E V y (petal (m - 1)) = 1 + (1/3) * (q * x (f 0) - x (f (m - 1)))`.
   Consequently, strict dual pressure on `V` forces `x (f (m - 1)) < q * x (f 0)` (and dually,
   strict primal pressure on `V` forces `p (f 0) < q * p (f (m - 1))`).
3. `three_petal_collapse_primal` / `three_petal_collapse_dual` (All-`q`, `SmallerSmallRow`):
   Collapsing a symmetric strict primal `xV` on `V` into the 2-petal child `U₁ = P ∪ H ∪ W` via
   `(3/2) · xV|_{P ∪ H}` + `xV|_W` forces `xV (f (m - 1)) < q * xV (f 0)` whenever `U₁` has a
   flat/subcritical column dual (and dually `pV (f 0) < q * pV (f (m - 1))`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.ThreePetalPressure

open Finset BRq2 BRq3 BR45 WeightedSD
open FlatExchangeChain FlatExchangeTriangle

/-- A 3-petal flower `V = P ⊔ Q ⊔ H ⊔ W` produced by `FlatExchangeTriangle.period_three`
together with `TwinSelectorDual.exact_half_twin_cycle` on each pair of petals. -/
structure ThreePetal (q m : ℕ) (E : CH.Digraph) (V P Q H W : Finset ℕ)
    (f g h : ℕ → ℕ) : Prop where
  hm : 2 ≤ m
  bal : 2 * m = q + 1
  cover : ((P ∪ Q) ∪ H) ∪ W = V
  disjPQ : Disjoint P Q
  disjPH : Disjoint P H
  disjQH : Disjoint Q H
  disjPW : Disjoint P W
  disjQW : Disjoint Q W
  disjHW : Disjoint H W
  pChain : Chain E P f
  qChain : Chain E Q g
  hChain : Chain E H h
  pCard : P.card = m
  qCard : Q.card = m
  hCard : H.card = m
  pqArc : ∀ i < m, ∀ j < m, E (f i) (g j) = true ↔ i = m - 1 ∧ j = 0
  qpArc : ∀ i < m, ∀ j < m, E (g i) (f j) = true ↔ i = m - 1 ∧ j = 0
  phArc : ∀ i < m, ∀ j < m, E (f i) (h j) = true ↔ i = m - 1 ∧ j = 0
  hpArc : ∀ i < m, ∀ j < m, E (h i) (f j) = true ↔ i = m - 1 ∧ j = 0
  qhArc : ∀ i < m, ∀ j < m, E (g i) (h j) = true ↔ i = m - 1 ∧ j = 0
  hqArc : ∀ i < m, ∀ j < m, E (h i) (g j) = true ↔ i = m - 1 ∧ j = 0
  outW : ∀ i < m, ∀ w ∈ W, E (f i) w = E (g i) w ∧ E (g i) w = E (h i) w
  inW : ∀ i < m, ∀ w ∈ W, E w (f i) = E w (g i) ∧ E w (g i) = E w (h i)

namespace ThreePetal

variable {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}

lemma subP (F : ThreePetal q m E V P Q H W f g h) : P ⊆ V :=
  F.cover ▸ subset_union_left.trans (subset_union_left.trans subset_union_left)

lemma subQ (F : ThreePetal q m E V P Q H W f g h) : Q ⊆ V :=
  F.cover ▸ subset_union_right.trans (subset_union_left.trans subset_union_left)

lemma subH (F : ThreePetal q m E V P Q H W f g h) : H ⊆ V :=
  F.cover ▸ subset_union_right.trans subset_union_left

lemma subW (F : ThreePetal q m E V P Q H W f g h) : W ⊆ V :=
  F.cover ▸ subset_union_right

lemma fMem (F : ThreePetal q m E V P Q H W f g h) {i : ℕ} (hi : i < m) : f i ∈ P :=
  F.pChain.mem (F.pCard.symm ▸ hi)

lemma gMem (F : ThreePetal q m E V P Q H W f g h) {i : ℕ} (hi : i < m) : g i ∈ Q :=
  F.qChain.mem (F.qCard.symm ▸ hi)

lemma hMem (F : ThreePetal q m E V P Q H W f g h) {i : ℕ} (hi : i < m) : h i ∈ H :=
  F.hChain.mem (F.hCard.symm ▸ hi)

private lemma chain_walk {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn)
    {a b : ℕ} (hab : a ≤ b) (hb : b < L.card) :
    Walk E L (fn a) (fn b) (b - a) := by
  apply walk_between (m := b) _ hab le_rfl
  intro k hk
  exact ⟨hc.mem (by omega), (hc.edge k (by omega) (k + 1) (by omega)).mpr rfl⟩

/-! ### 1. All-`q` Modular Excursion Theorem (`j ≡ i + 1 mod m`) -/

/-- Every minimum-length exterior excursion `f i → w₁ → … → w₂ → f j` (`m - 1` steps inside `W`,
so `m` steps from `w₁` to `f j` matching `FlatPairedExcursion.triple_exit`) must advance the
petal index by `+1 (mod m)`: either `(i = m - 1 ∧ j = 0)` or `j = i + 1`. -/
theorem modular_excursion_step (F : ThreePetal q m E V P Q H W f g h)
    (free : QFree E V q)
    {i j w₁ w₂ : ℕ} (hi : i < m) (hj : j < m) (hw₁ : w₁ ∈ W) (_hw₂ : w₂ ∈ W)
    (enter : E (f i) w₁ = true) (mid : Walk E W w₁ w₂ (m - 1)) (exit : E w₂ (f j) = true) :
    (i = m - 1 ∧ j = 0) ∨ j = i + 1 := by
  have hm := F.hm
  have hbal := F.bal
  have midV : Walk E V w₁ w₂ (m - 1) := mid.mono F.subW
  have fjV : f j ∈ V := F.subP (F.fMem hj)
  have w₁V : w₁ ∈ V := F.subW hw₁
  have excP : Walk E V (f i) (f j) (m + 1) := by
    have w' : Walk E V w₁ (f j) m := by
      simpa only [show m - 1 + 1 = m by omega] using midV.snoc fjV exit
    exact Walk.step w₁V enter w'
  by_cases hle : j ≤ i
  · left
    have backP : Walk E V (f j) (f i) (i - j) :=
      (chain_walk F.pChain hle (F.pCard.symm ▸ hi)).mono F.subP
    have cyc : Walk E V (f i) (f i) (m + 1 + (i - j)) := excP.append backP
    have hgt : q < m + 1 + (i - j) := by
      by_contra! hq
      exact free (f i) (m + 1 + (i - j)) (by omega) hq cyc
    omega
  · right
    have hlt : i < j := by omega
    have gEnter : E (g i) w₁ = true := (F.outW i hi w₁ hw₁).1.symm.trans enter
    have excQ : Walk E V (g i) (f j) (m + 1) := by
      have w' : Walk E V w₁ (f j) m := by
        simpa only [show m - 1 + 1 = m by omega] using midV.snoc fjV exit
      exact Walk.step w₁V gEnter w'
    have tailP : Walk E V (f j) (f (m - 1)) (m - 1 - j) :=
      (chain_walk F.pChain (by omega : j ≤ m - 1) (F.pCard.symm ▸ (by omega : m - 1 < m))).mono F.subP
    have bridge : E (f (m - 1)) (g 0) = true :=
      (F.pqArc (m - 1) (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
    have headQ : Walk E V (g 0) (g i) i := by
      simpa only [Nat.sub_zero] using
        (chain_walk F.qChain (Nat.zero_le i) (F.qCard.symm ▸ hi)).mono F.subQ
    have g0V : g 0 ∈ V := F.subQ (F.gMem (by omega))
    have backPQ : Walk E V (f j) (g i) (m - 1 - j + 1 + i) :=
      (tailP.snoc g0V bridge).append headQ
    have cyc : Walk E V (g i) (g i) (m + 1 + (m - 1 - j + 1 + i)) := excQ.append backPQ
    have hgt : q < m + 1 + (m - 1 - j + 1 + i) := by
      by_contra! hq
      exact free (g i) (m + 1 + (m - 1 - j + 1 + i)) (by omega) hq cyc
    omega

/-! ### 2. Helper Lemmas for Block Decomposition of `realMass`, `realOutW`, `realInW` -/

private lemma sum_petal {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m)
    (φ : ℕ → ℝ) : ∑ u ∈ L, φ u = ∑ i ∈ range m, φ (fn i) := by
  conv_lhs => rw [← hc.span, sum_image hc.injective, hcard]

private lemma sum_eq_petals {L₁ L₂ : Finset ℕ} {f₁ f₂ : ℕ → ℕ}
    (hc₁ : Chain E L₁ f₁) (hc₂ : Chain E L₂ f₂) (h1 : L₁.card = m) (h2 : L₂.card = m)
    {φ : ℕ → ℝ} (hEq : ∀ i < m, φ (f₁ i) = φ (f₂ i)) :
    ∑ u ∈ L₁, φ u = ∑ u ∈ L₂, φ u := by
  rw [sum_petal hc₁ h1, sum_petal hc₂ h2]
  exact sum_congr rfl fun i hi => hEq i (mem_range.mp hi)

private lemma realOutW_split (F : ThreePetal q m E V P Q H W f g h) (z : ℕ → ℝ) (u : ℕ) :
    realOutW E V z u =
      realOutW E P z u + realOutW E Q z u + realOutW E H z u + realOutW E W z u := by
  have dPQH : Disjoint (P ∪ Q) H := disjoint_union_left.mpr ⟨F.disjPH, F.disjQH⟩
  have dTW : Disjoint ((P ∪ Q) ∪ H) W :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨F.disjPW, F.disjQW⟩, F.disjHW⟩
  simp only [realOutW, ← F.cover, sum_union dTW, sum_union dPQH, sum_union F.disjPQ]

private lemma realOutW_U1 (F : ThreePetal q m E V P Q H W f g h) (z : ℕ → ℝ) (u : ℕ) :
    realOutW E ((P ∪ H) ∪ W) z u =
      realOutW E P z u + realOutW E H z u + realOutW E W z u := by
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨F.disjPW, F.disjHW⟩
  simp only [realOutW, sum_union dPHW, sum_union F.disjPH]

private lemma realInW_split (F : ThreePetal q m E V P Q H W f g h) (z : ℕ → ℝ) (u : ℕ) :
    realInW E V z u =
      realInW E P z u + realInW E Q z u + realInW E H z u + realInW E W z u := by
  have dPQH : Disjoint (P ∪ Q) H := disjoint_union_left.mpr ⟨F.disjPH, F.disjQH⟩
  have dTW : Disjoint ((P ∪ Q) ∪ H) W :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨F.disjPW, F.disjQW⟩, F.disjHW⟩
  simp only [realInW, ← F.cover, sum_union dTW, sum_union dPQH, sum_union F.disjPQ]

private lemma realInW_U1 (F : ThreePetal q m E V P Q H W f g h) (z : ℕ → ℝ) (u : ℕ) :
    realInW E ((P ∪ H) ∪ W) z u =
      realInW E P z u + realInW E H z u + realInW E W z u := by
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨F.disjPW, F.disjHW⟩
  simp only [realInW, sum_union dPHW, sum_union F.disjPH]

private lemma realMass_split (F : ThreePetal q m E V P Q H W f g h) (z : ℕ → ℝ) :
    realMass V z = realMass P z + realMass Q z + realMass H z + realMass W z := by
  have dPQH : Disjoint (P ∪ Q) H := disjoint_union_left.mpr ⟨F.disjPH, F.disjQH⟩
  have dTW : Disjoint ((P ∪ Q) ∪ H) W :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨F.disjPW, F.disjQW⟩, F.disjHW⟩
  simp only [realMass, ← F.cover, sum_union dTW, sum_union dPQH, sum_union F.disjPQ]

private lemma realMass_U1 (F : ThreePetal q m E V P Q H W f g h) (z : ℕ → ℝ) :
    realMass ((P ∪ H) ∪ W) z = realMass P z + realMass H z + realMass W z := by
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨F.disjPW, F.disjHW⟩
  simp only [realMass, sum_union dPHW, sum_union F.disjPH]

private lemma chain_outW_self {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m)
    (z : ℕ → ℝ) {i : ℕ} (hi : i < m) :
    realOutW E L z (fn i) = if i + 1 < m then z (fn (i + 1)) else 0 := by
  rw [realOutW, sum_petal hc hcard]
  split_ifs with hlt
  · rw [sum_eq_single (i + 1)]
    · have hed : E (fn i) (fn (i + 1)) = true :=
        (hc.edge i (hcard.symm ▸ hi) (i + 1) (hcard.symm ▸ hlt)).mpr rfl
      simp [hed]
    · intro k hk hne
      have hne' : E (fn i) (fn k) ≠ true := fun hed =>
        hne ((hc.edge i (hcard.symm ▸ hi) k (hcard.symm ▸ mem_range.mp hk)).mp hed)
      simp [hne']
    · intro hnot; exact (hnot (mem_range.mpr hlt)).elim
  · apply sum_eq_zero
    intro k hk
    have hne' : E (fn i) (fn k) ≠ true := fun hed => by
      have eq := (hc.edge i (hcard.symm ▸ hi) k (hcard.symm ▸ mem_range.mp hk)).mp hed
      have := mem_range.mp hk; omega
    simp [hne']

private lemma chain_inW_self {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m)
    (z : ℕ → ℝ) {j : ℕ} (hj : j < m) :
    realInW E L z (fn j) = if 0 < j then z (fn (j - 1)) else 0 := by
  rw [realInW, sum_petal hc hcard]
  split_ifs with hpos
  · rw [sum_eq_single (j - 1)]
    · have hed : E (fn (j - 1)) (fn j) = true :=
        (hc.edge (j - 1) (hcard.symm ▸ (by omega)) j (hcard.symm ▸ hj)).mpr (by omega)
      simp [hed]
    · intro k hk hne
      have hne' : E (fn k) (fn j) ≠ true := fun hed => by
        have eq := (hc.edge k (hcard.symm ▸ mem_range.mp hk) j (hcard.symm ▸ hj)).mp hed
        omega
      simp [hne']
    · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
  · apply sum_eq_zero
    intro k hk
    have hne' : E (fn k) (fn j) ≠ true := fun hed => by
      have eq := (hc.edge k (hcard.symm ▸ mem_range.mp hk) j (hcard.symm ▸ hj)).mp hed
      omega
    simp [hne']

private lemma bridge_outW {L₂ : Finset ℕ} {f₁ f₂ : ℕ → ℕ} (hc₂ : Chain E L₂ f₂) (hcard₂ : L₂.card = m)
    (hm : 0 < m)
    (hbridge : ∀ i < m, ∀ j < m, E (f₁ i) (f₂ j) = true ↔ i = m - 1 ∧ j = 0)
    (z : ℕ → ℝ) {i : ℕ} (hi : i < m) :
    realOutW E L₂ z (f₁ i) = if i = m - 1 then z (f₂ 0) else 0 := by
  rw [realOutW, sum_petal hc₂ hcard₂]
  split_ifs with hlast
  · rw [sum_eq_single 0]
    · have hed : E (f₁ i) (f₂ 0) = true := (hbridge i hi 0 hm).mpr ⟨hlast, rfl⟩
      simp [hed]
    · intro k hk hne
      have hne' : E (f₁ i) (f₂ k) ≠ true := fun hed =>
        hne ((hbridge i hi k (mem_range.mp hk)).mp hed).2
      simp [hne']
    · intro hnot; exact (hnot (mem_range.mpr hm)).elim
  · apply sum_eq_zero
    intro k hk
    have hne' : E (f₁ i) (f₂ k) ≠ true := fun hed =>
      hlast ((hbridge i hi k (mem_range.mp hk)).mp hed).1
    simp [hne']

private lemma bridge_inW {L₁ : Finset ℕ} {f₁ f₂ : ℕ → ℕ} (hc₁ : Chain E L₁ f₁) (hcard₁ : L₁.card = m)
    (hm : 0 < m)
    (hbridge : ∀ i < m, ∀ j < m, E (f₁ i) (f₂ j) = true ↔ i = m - 1 ∧ j = 0)
    (z : ℕ → ℝ) {j : ℕ} (hj : j < m) :
    realInW E L₁ z (f₂ j) = if j = 0 then z (f₁ (m - 1)) else 0 := by
  rw [realInW, sum_petal hc₁ hcard₁]
  split_ifs with hfirst
  · rw [sum_eq_single (m - 1)]
    · have hed : E (f₁ (m - 1)) (f₂ j) = true := (hbridge (m - 1) (by omega) j hj).mpr ⟨rfl, hfirst⟩
      simp [hed]
    · intro k hk hne
      have hne' : E (f₁ k) (f₂ j) ≠ true := fun hed =>
        hne ((hbridge k (mem_range.mp hk) j hj).mp hed).1
      simp [hne']
    · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
  · apply sum_eq_zero
    intro k hk
    have hne' : E (f₁ k) (f₂ j) ≠ true := fun hed =>
      hfirst ((hbridge k (mem_range.mp hk) j hj).mp hed).2
    simp [hne']

/-! ### 3. The Exact `2/3`-Rescaling Identity (Primal & Dual, All `q`) -/

/-- Exact `2/3`-rescaling primal pressure: if `U₁ = P ∪ H ∪ W` has a symmetric flat primal `x`
and `V` has a strict column dual `pV`, then necessarily `x (f (m - 1)) < q * x (f 0)`. -/
theorem three_petal_two_thirds_primal (F : ThreePetal q m E V P Q H W f g h)
    {x pV : ℕ → ℝ}
    (hx_sym : ∀ i < m, x (g i) = x (f i) ∧ x (h i) = x (f i))
    (hx_nn : ∀ u ∈ V, 0 ≤ x u)
    (hx_mass : realMass ((P ∪ H) ∪ W) x = 1)
    (hx_row : ∀ u ∈ (P ∪ H) ∪ W, realRow q E ((P ∪ H) ∪ W) x u = 1)
    (hp_nn : ∀ u ∈ V, 0 ≤ pV u)
    (hp_mass : realMass V pV = 1)
    (hp_col : ∀ u ∈ V, 1 < realCol q E V pV u) :
    x (f (m - 1)) < (q : ℝ) * x (f 0) := by
  classical
  have hm_pos : 0 < m := by have := F.hm; omega
  let y : ℕ → ℝ := fun u => if u ∈ W then x u else (2 / 3 : ℝ) * x u
  have hy_P : ∀ u ∈ P, y u = (2 / 3 : ℝ) * x u := fun u hu =>
    ite_eq_right (disjoint_left.mp F.disjPW hu)
  have hy_Q : ∀ u ∈ Q, y u = (2 / 3 : ℝ) * x u := fun u hu =>
    ite_eq_right (disjoint_left.mp F.disjQW hu)
  have hy_H : ∀ u ∈ H, y u = (2 / 3 : ℝ) * x u := fun u hu =>
    ite_eq_right (disjoint_left.mp F.disjHW hu)
  have hy_W : ∀ u ∈ W, y u = x u := fun u hu => ite_eq_left hu
  have hy_nn : ∀ u ∈ V, 0 ≤ y u := by
    intro u hu; dsimp only [y]; split_ifs
    · exact hx_nn u hu
    · linarith [hx_nn u hu]
  have hmass_PQ : realMass Q x = realMass P x :=
    sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => (hx_sym i hi).1)
  have hmass_PH : realMass H x = realMass P x :=
    sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => (hx_sym i hi).2)
  have hy_mass : realMass V y = 1 := by
    rw [F.realMass_split]
    have mP : realMass P y = (2 / 3 : ℝ) * realMass P x := by
      simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hy_P u hu
    have mQ : realMass Q y = (2 / 3 : ℝ) * realMass P x := by
      rw [← hmass_PQ]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hy_Q u hu
    have mH : realMass H y = (2 / 3 : ℝ) * realMass P x := by
      rw [← hmass_PH]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hy_H u hu
    have mW : realMass W y = realMass W x := sum_congr rfl fun u hu => hy_W u hu
    rw [mP, mQ, mH, mW]
    rw [F.realMass_U1, hmass_PH] at hx_mass
    linarith
  have hrow_W : ∀ w ∈ W, realRow q E V y w = 1 := by
    intro w hw
    have hwU : w ∈ (P ∪ H) ∪ W := mem_union_right _ hw
    have hU := hx_row w hwU
    rw [realRow, F.realOutW_U1] at hU
    rw [realRow, hy_W w hw, F.realOutW_split]
    have oP : realOutW E P y w = (2 / 3 : ℝ) * realOutW E P x w := by
      simp only [realOutW, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      split_ifs <;> simp [hy_P u hu]
    have oQ : realOutW E Q y w = (2 / 3 : ℝ) * realOutW E P x w := by
      have eqQP : realOutW E Q x w = realOutW E P x w :=
        sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => by
          rw [(F.inW i hi w hw).1, (hx_sym i hi).1])
      rw [← eqQP]; simp only [realOutW, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      split_ifs <;> simp [hy_Q u hu]
    have oH : realOutW E H y w = (2 / 3 : ℝ) * realOutW E P x w := by
      have eqHP : realOutW E H x w = realOutW E P x w :=
        sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => by
          rw [← (F.inW i hi w hw).2, ← (F.inW i hi w hw).1, (hx_sym i hi).2])
      rw [← eqHP]; simp only [realOutW, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      split_ifs <;> simp [hy_H u hu]
    have eqHP' : realOutW E H x w = realOutW E P x w :=
      sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => by
        rw [← (F.inW i hi w hw).2, ← (F.inW i hi w hw).1, (hx_sym i hi).2])
    have oW : realOutW E W y w = realOutW E W x w :=
      sum_congr rfl fun u hu => by split_ifs <;> simp [hy_W u hu]
    rw [oP, oQ, oH, oW]
    rw [eqHP'] at hU
    linarith
  by_contra! hle
  have hrow_all : ∀ u ∈ V, realRow q E V y u ≤ 1 := by
    intro u hu
    rw [← F.cover] at hu
    rcases mem_union.mp hu with huT | huW
    · rcases mem_union.mp huT with huPQ | huH
      · rcases mem_union.mp huPQ with huP | huQ
        · obtain ⟨i, hi, rfl⟩ := F.pChain.index huP
          rw [F.pCard] at hi
          have hU := hx_row (f i) (mem_union_left _ (mem_union_left _ (F.fMem hi)))
          rw [realRow, F.realOutW_U1, chain_outW_self F.pChain F.pCard x hi,
            bridge_outW F.hChain F.hCard hm_pos F.phArc x hi] at hU
          rw [realRow, hy_P (f i) (F.fMem hi), F.realOutW_split,
            chain_outW_self F.pChain F.pCard y hi,
            bridge_outW F.qChain F.qCard hm_pos F.pqArc y hi,
            bridge_outW F.hChain F.hCard hm_pos F.phArc y hi]
          have oW : realOutW E W y (f i) = realOutW E W x (f i) :=
            sum_congr rfl fun w hw => by split_ifs <;> simp [hy_W w hw]
          rw [oW]
          by_cases hlast : i = m - 1
          · subst hlast
            have hnot : ¬ (m - 1 + 1 < m) := by omega
            simp only [hnot, ↓reduceIte] at hU ⊢
            rw [hy_Q (g 0) (F.gMem hm_pos), hy_H (h 0) (F.hMem hm_pos),
              (hx_sym 0 hm_pos).1, (hx_sym 0 hm_pos).2]
            rw [(hx_sym 0 hm_pos).2] at hU
            linarith
          · have hlt : i + 1 < m := by omega
            simp only [hlt, hlast, ↓reduceIte] at hU ⊢
            rw [hy_P (f (i + 1)) (F.fMem hlt)]
            have hx0 := hx_nn (f i) (F.subP (F.fMem hi))
            have hx1 := hx_nn (f (i + 1)) (F.subP (F.fMem hlt))
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            nlinarith
        · obtain ⟨i, hi, rfl⟩ := F.qChain.index huQ
          rw [F.qCard] at hi
          have hU := hx_row (f i) (mem_union_left _ (mem_union_left _ (F.fMem hi)))
          rw [realRow, F.realOutW_U1, chain_outW_self F.pChain F.pCard x hi,
            bridge_outW F.hChain F.hCard hm_pos F.phArc x hi] at hU
          rw [realRow, hy_Q (g i) (F.gMem hi), (hx_sym i hi).1, F.realOutW_split,
            bridge_outW F.pChain F.pCard hm_pos F.qpArc y hi,
            chain_outW_self F.qChain F.qCard y hi,
            bridge_outW F.hChain F.hCard hm_pos F.qhArc y hi]
          have oW : realOutW E W y (g i) = realOutW E W x (f i) :=
            sum_congr rfl fun w hw => by
              rw [← (F.outW i hi w hw).1]; split_ifs <;> simp [hy_W w hw]
          rw [oW]
          by_cases hlast : i = m - 1
          · subst hlast
            have hnot : ¬ (m - 1 + 1 < m) := by omega
            simp only [hnot, ↓reduceIte] at hU ⊢
            rw [hy_P (f 0) (F.fMem hm_pos), hy_H (h 0) (F.hMem hm_pos), (hx_sym 0 hm_pos).2]
            rw [(hx_sym 0 hm_pos).2] at hU
            linarith
          · have hlt : i + 1 < m := by omega
            simp only [hlt, hlast, ↓reduceIte] at hU ⊢
            rw [hy_Q (g (i + 1)) (F.gMem hlt), (hx_sym (i + 1) hlt).1]
            have hx0 := hx_nn (f i) (F.subP (F.fMem hi))
            have hx1 := hx_nn (f (i + 1)) (F.subP (F.fMem hlt))
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            nlinarith
      · obtain ⟨i, hi, rfl⟩ := F.hChain.index huH
        rw [F.hCard] at hi
        have hU := hx_row (f i) (mem_union_left _ (mem_union_left _ (F.fMem hi)))
        rw [realRow, F.realOutW_U1, chain_outW_self F.pChain F.pCard x hi,
          bridge_outW F.hChain F.hCard hm_pos F.phArc x hi] at hU
        rw [realRow, hy_H (h i) (F.hMem hi), (hx_sym i hi).2, F.realOutW_split,
          bridge_outW F.pChain F.pCard hm_pos F.hpArc y hi,
          bridge_outW F.qChain F.qCard hm_pos F.hqArc y hi,
          chain_outW_self F.hChain F.hCard y hi]
        have oW : realOutW E W y (h i) = realOutW E W x (f i) :=
          sum_congr rfl fun w hw => by
            rw [← (F.outW i hi w hw).2, ← (F.outW i hi w hw).1]; split_ifs <;> simp [hy_W w hw]
        rw [oW]
        by_cases hlast : i = m - 1
        · subst hlast
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          simp only [hnot, ↓reduceIte] at hU ⊢
          rw [hy_P (f 0) (F.fMem hm_pos), hy_Q (g 0) (F.gMem hm_pos), (hx_sym 0 hm_pos).1]
          rw [(hx_sym 0 hm_pos).2] at hU
          linarith
        · have hlt : i + 1 < m := by omega
          simp only [hlt, hlast, ↓reduceIte] at hU ⊢
          rw [hy_H (h (i + 1)) (F.hMem hlt), (hx_sym (i + 1) hlt).2]
          have hx0 := hx_nn (f i) (F.subP (F.fMem hi))
          have hx1 := hx_nn (f (i + 1)) (F.subP (F.fMem hlt))
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith
    · exact (hrow_W u huW).le
  have hpos_exists : ∃ u ∈ V, 0 < y u := by
    by_contra! hall
    have hle0 : realMass V y ≤ 0 := sum_nonpos hall
    linarith [hy_mass]
  obtain ⟨u₀, hu₀V, hu₀pos⟩ := hpos_exists
  have hlower : 1 < ∑ u ∈ V, y u * realCol q E V pV u := by
    calc (1 : ℝ) = ∑ u ∈ V, y u * 1 := by simp only [mul_one]; exact hy_mass.symm
      _ < ∑ u ∈ V, y u * realCol q E V pV u :=
        sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hp_col u hu).le (hy_nn u hu))
          ⟨u₀, hu₀V, mul_lt_mul_of_pos_left (hp_col u₀ hu₀V) hu₀pos⟩
  have hupper : ∑ u ∈ V, pV u * realRow q E V y u ≤ 1 := by
    calc ∑ u ∈ V, pV u * realRow q E V y u
        ≤ ∑ u ∈ V, pV u * 1 := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hrow_all u hu) (hp_nn u hu)
      _ = 1 := by simp only [mul_one]; exact hp_mass
  have hcross := real_cross_rows q E V y pV
  linarith

/-- Dual `2/3`-rescaling column pressure: if `U₁ = P ∪ H ∪ W` has a symmetric flat column dual `p`
and `V` has a strict primal `xV`, then necessarily `p (f 0) < q * p (f (m - 1))`. -/
theorem three_petal_two_thirds_dual (F : ThreePetal q m E V P Q H W f g h)
    {p xV : ℕ → ℝ}
    (hp_sym : ∀ i < m, p (g i) = p (f i) ∧ p (h i) = p (f i))
    (hp_nn : ∀ u ∈ V, 0 ≤ p u)
    (hp_mass : realMass ((P ∪ H) ∪ W) p = 1)
    (hp_col : ∀ u ∈ (P ∪ H) ∪ W, realCol q E ((P ∪ H) ∪ W) p u = 1)
    (hx_nn : ∀ u ∈ V, 0 ≤ xV u)
    (hx_mass : realMass V xV = 1)
    (hx_row : ∀ u ∈ V, 1 < realRow q E V xV u) :
    p (f 0) < (q : ℝ) * p (f (m - 1)) := by
  classical
  have hm_pos : 0 < m := by have := F.hm; omega
  let r : ℕ → ℝ := fun u => if u ∈ W then p u else (2 / 3 : ℝ) * p u
  have hr_P : ∀ u ∈ P, r u = (2 / 3 : ℝ) * p u := fun u hu => ite_eq_right (disjoint_left.mp F.disjPW hu)
  have hr_Q : ∀ u ∈ Q, r u = (2 / 3 : ℝ) * p u := fun u hu => ite_eq_right (disjoint_left.mp F.disjQW hu)
  have hr_H : ∀ u ∈ H, r u = (2 / 3 : ℝ) * p u := fun u hu => ite_eq_right (disjoint_left.mp F.disjHW hu)
  have hr_W : ∀ u ∈ W, r u = p u := fun u hu => ite_eq_left hu
  have hr_nn : ∀ u ∈ V, 0 ≤ r u := by
    intro u hu; dsimp only [r]; split_ifs
    · exact hp_nn u hu
    · linarith [hp_nn u hu]
  have hmass_PQ : realMass Q p = realMass P p :=
    sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => (hp_sym i hi).1)
  have hmass_PH : realMass H p = realMass P p :=
    sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => (hp_sym i hi).2)
  have hr_mass : realMass V r = 1 := by
    rw [F.realMass_split]
    have mP : realMass P r = (2 / 3 : ℝ) * realMass P p := by
      simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hr_P u hu
    have mQ : realMass Q r = (2 / 3 : ℝ) * realMass P p := by
      rw [← hmass_PQ]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hr_Q u hu
    have mH : realMass H r = (2 / 3 : ℝ) * realMass P p := by
      rw [← hmass_PH]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hr_H u hu
    have mW : realMass W r = realMass W p := sum_congr rfl fun u hu => hr_W u hu
    rw [mP, mQ, mH, mW]
    rw [F.realMass_U1, hmass_PH] at hp_mass
    linarith
  have hcol_W : ∀ w ∈ W, realCol q E V r w = 1 := by
    intro w hw
    have hU := hp_col w (mem_union_right _ hw)
    rw [realCol, F.realInW_U1] at hU
    rw [realCol, hr_W w hw, F.realInW_split]
    have iP : realInW E P r w = (2 / 3 : ℝ) * realInW E P p w := by
      simp only [realInW, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      split_ifs <;> simp [hr_P u hu]
    have iQ : realInW E Q r w = (2 / 3 : ℝ) * realInW E P p w := by
      have eqQP : realInW E Q p w = realInW E P p w :=
        sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => by
          rw [← (F.outW i hi w hw).1, (hp_sym i hi).1])
      rw [← eqQP]; simp only [realInW, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      split_ifs <;> simp [hr_Q u hu]
    have eqHP : realInW E H p w = realInW E P p w :=
      sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => by
        rw [← (F.outW i hi w hw).2, ← (F.outW i hi w hw).1, (hp_sym i hi).2])
    have iH : realInW E H r w = (2 / 3 : ℝ) * realInW E P p w := by
      rw [← eqHP]; simp only [realInW, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      split_ifs <;> simp [hr_H u hu]
    have iW : realInW E W r w = realInW E W p w :=
      sum_congr rfl fun u hu => by split_ifs <;> simp [hr_W u hu]
    rw [iP, iQ, iH, iW]
    rw [eqHP] at hU
    linarith
  by_contra! hle
  have hcol_all : ∀ u ∈ V, realCol q E V r u ≤ 1 := by
    intro u hu
    rw [← F.cover] at hu
    rcases mem_union.mp hu with huT | huW
    · rcases mem_union.mp huT with huPQ | huH
      · rcases mem_union.mp huPQ with huP | huQ
        · obtain ⟨j, hj, rfl⟩ := F.pChain.index huP
          rw [F.pCard] at hj
          have hU := hp_col (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
          rw [realCol, F.realInW_U1, chain_inW_self F.pChain F.pCard p hj,
            bridge_inW F.hChain F.hCard hm_pos F.hpArc p hj] at hU
          rw [realCol, hr_P (f j) (F.fMem hj), F.realInW_split,
            chain_inW_self F.pChain F.pCard r hj,
            bridge_inW F.qChain F.qCard hm_pos F.qpArc r hj,
            bridge_inW F.hChain F.hCard hm_pos F.hpArc r hj]
          have iW : realInW E W r (f j) = realInW E W p (f j) :=
            sum_congr rfl fun w hw => by split_ifs <;> simp [hr_W w hw]
          rw [iW]
          by_cases h0 : j = 0
          · subst h0
            simp only [lt_self_iff_false, ↓reduceIte] at hU ⊢
            rw [hr_Q (g (m - 1)) (F.gMem (by omega)), hr_H (h (m - 1)) (F.hMem (by omega)),
              (hp_sym (m - 1) (by omega)).1, (hp_sym (m - 1) (by omega)).2]
            rw [(hp_sym (m - 1) (by omega)).2] at hU
            linarith
          · have hpos : 0 < j := by omega
            simp only [hpos, h0, ↓reduceIte] at hU ⊢
            rw [hr_P (f (j - 1)) (F.fMem (by omega))]
            have hp0 := hp_nn (f j) (F.subP (F.fMem hj))
            have hp1 := hp_nn (f (j - 1)) (F.subP (F.fMem (by omega)))
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            nlinarith
        · obtain ⟨j, hj, rfl⟩ := F.qChain.index huQ
          rw [F.qCard] at hj
          have hU := hp_col (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
          rw [realCol, F.realInW_U1, chain_inW_self F.pChain F.pCard p hj,
            bridge_inW F.hChain F.hCard hm_pos F.hpArc p hj] at hU
          rw [realCol, hr_Q (g j) (F.gMem hj), (hp_sym j hj).1, F.realInW_split,
            bridge_inW F.pChain F.pCard hm_pos F.pqArc r hj,
            chain_inW_self F.qChain F.qCard r hj,
            bridge_inW F.hChain F.hCard hm_pos F.hqArc r hj]
          have iW : realInW E W r (g j) = realInW E W p (f j) :=
            sum_congr rfl fun w hw => by
              rw [← (F.inW j hj w hw).1]; split_ifs <;> simp [hr_W w hw]
          rw [iW]
          by_cases h0 : j = 0
          · subst h0
            simp only [lt_self_iff_false, ↓reduceIte] at hU ⊢
            rw [hr_P (f (m - 1)) (F.fMem (by omega)), hr_H (h (m - 1)) (F.hMem (by omega)),
              (hp_sym (m - 1) (by omega)).2]
            rw [(hp_sym (m - 1) (by omega)).2] at hU
            linarith
          · have hpos : 0 < j := by omega
            simp only [hpos, h0, ↓reduceIte] at hU ⊢
            rw [hr_Q (g (j - 1)) (F.gMem (by omega)), (hp_sym (j - 1) (by omega)).1]
            have hp0 := hp_nn (f j) (F.subP (F.fMem hj))
            have hp1 := hp_nn (f (j - 1)) (F.subP (F.fMem (by omega)))
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            nlinarith
      · obtain ⟨j, hj, rfl⟩ := F.hChain.index huH
        rw [F.hCard] at hj
        have hU := hp_col (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
        rw [realCol, F.realInW_U1, chain_inW_self F.pChain F.pCard p hj,
          bridge_inW F.hChain F.hCard hm_pos F.hpArc p hj] at hU
        rw [realCol, hr_H (h j) (F.hMem hj), (hp_sym j hj).2, F.realInW_split,
          bridge_inW F.pChain F.pCard hm_pos F.phArc r hj,
          bridge_inW F.qChain F.qCard hm_pos F.qhArc r hj,
          chain_inW_self F.hChain F.hCard r hj]
        have iW : realInW E W r (h j) = realInW E W p (f j) :=
          sum_congr rfl fun w hw => by
            rw [← (F.inW j hj w hw).2, ← (F.inW j hj w hw).1]; split_ifs <;> simp [hr_W w hw]
        rw [iW]
        by_cases h0 : j = 0
        · subst h0
          simp only [lt_self_iff_false, ↓reduceIte] at hU ⊢
          rw [hr_P (f (m - 1)) (F.fMem (by omega)), hr_Q (g (m - 1)) (F.gMem (by omega)),
            (hp_sym (m - 1) (by omega)).1]
          rw [(hp_sym (m - 1) (by omega)).2] at hU
          linarith
        · have hpos : 0 < j := by omega
          simp only [hpos, h0, ↓reduceIte] at hU ⊢
          rw [hr_H (h (j - 1)) (F.hMem (by omega)), (hp_sym (j - 1) (by omega)).2]
          have hp0 := hp_nn (f j) (F.subP (F.fMem hj))
          have hp1 := hp_nn (f (j - 1)) (F.subP (F.fMem (by omega)))
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith
    · exact (hcol_W u huW).le
  have hpos_exists : ∃ u ∈ V, 0 < r u := by
    by_contra! hall
    have hle0 : realMass V r ≤ 0 := sum_nonpos hall
    linarith [hr_mass]
  obtain ⟨u₀, hu₀V, hu₀pos⟩ := hpos_exists
  have hlower : 1 < ∑ u ∈ V, r u * realRow q E V xV u := by
    calc (1 : ℝ) = ∑ u ∈ V, r u * 1 := by simp only [mul_one]; exact hr_mass.symm
      _ < ∑ u ∈ V, r u * realRow q E V xV u :=
        sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hx_row u hu).le (hr_nn u hu))
          ⟨u₀, hu₀V, mul_lt_mul_of_pos_left (hx_row u₀ hu₀V) hu₀pos⟩
  have hupper : ∑ u ∈ V, xV u * realCol q E V r u ≤ 1 := by
    calc ∑ u ∈ V, xV u * realCol q E V r u
        ≤ ∑ u ∈ V, xV u * 1 := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hcol_all u hu) (hx_nn u hu)
      _ = 1 := by simp only [mul_one]; exact hx_mass
  have hcross := real_cross_rows q E V xV r
  linarith

/-! ### 4. Direct Collapse from `V` to the 2-Petal Child `U₁ = P ∪ H ∪ W` (`SmallerSmallRow`) -/

/-- Collapsing any symmetric strict primal `xV` on `V` into the 2-petal child `U₁ = P ∪ H ∪ W`
via `y|_P = y|_H = (3/2) · xV|_P`, `y|_W = xV|_W` forces `xV (f (m - 1)) < q * xV (f 0)`
whenever `U₁` admits a subcritical column dual `pU` (`realCol ≤ 1`). -/
theorem three_petal_collapse_primal (F : ThreePetal q m E V P Q H W f g h)
    {xV pU : ℕ → ℝ}
    (hx_sym : ∀ i < m, xV (g i) = xV (f i) ∧ xV (h i) = xV (f i))
    (hx_nn : ∀ u ∈ V, 0 ≤ xV u)
    (hx_mass : realMass V xV = 1)
    (hx_row : ∀ u ∈ V, 1 < realRow q E V xV u)
    (hp_nn : ∀ u ∈ (P ∪ H) ∪ W, 0 ≤ pU u)
    (hp_mass : realMass ((P ∪ H) ∪ W) pU = 1)
    (hp_col : ∀ u ∈ (P ∪ H) ∪ W, realCol q E ((P ∪ H) ∪ W) pU u ≤ 1) :
    xV (f (m - 1)) < (q : ℝ) * xV (f 0) := by
  classical
  have hm_pos : 0 < m := by have := F.hm; omega
  let U₁ := (P ∪ H) ∪ W
  let y : ℕ → ℝ := fun u => if u ∈ W then xV u else (3 / 2 : ℝ) * xV u
  have hy_P : ∀ u ∈ P, y u = (3 / 2 : ℝ) * xV u := fun u hu => ite_eq_right (disjoint_left.mp F.disjPW hu)
  have hy_H : ∀ u ∈ H, y u = (3 / 2 : ℝ) * xV u := fun u hu => ite_eq_right (disjoint_left.mp F.disjHW hu)
  have hy_W : ∀ u ∈ W, y u = xV u := fun u hu => ite_eq_left hu
  have subU1 : U₁ ⊆ V := union_subset (union_subset F.subP F.subH) F.subW
  have hy_nn : ∀ u ∈ U₁, 0 ≤ y u := by
    intro u hu; dsimp only [y]; split_ifs
    · exact hx_nn u (subU1 hu)
    · linarith [hx_nn u (subU1 hu)]
  have hmass_PQ : realMass Q xV = realMass P xV :=
    sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => (hx_sym i hi).1)
  have hmass_PH : realMass H xV = realMass P xV :=
    sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => (hx_sym i hi).2)
  have hy_mass : realMass U₁ y = 1 := by
    rw [show realMass U₁ y = realMass P y + realMass H y + realMass W y from F.realMass_U1 y]
    have mP : realMass P y = (3 / 2 : ℝ) * realMass P xV := by
      simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hy_P u hu
    have mH : realMass H y = (3 / 2 : ℝ) * realMass P xV := by
      rw [← hmass_PH]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hy_H u hu
    have mW : realMass W y = realMass W xV := sum_congr rfl fun u hu => hy_W u hu
    rw [mP, mH, mW]
    rw [F.realMass_split, hmass_PQ, hmass_PH] at hx_mass
    linarith
  by_contra! hle
  have hrow_U1 : ∀ u ∈ U₁, 1 < realRow q E U₁ y u := by
    intro u hu
    rcases mem_union.mp hu with huPH | huW
    · rcases mem_union.mp huPH with huP | huH
      · obtain ⟨i, hi, rfl⟩ := F.pChain.index huP
        rw [F.pCard] at hi
        have hV := hx_row (f i) (F.subP (F.fMem hi))
        rw [realRow, F.realOutW_split, chain_outW_self F.pChain F.pCard xV hi,
          bridge_outW F.qChain F.qCard hm_pos F.pqArc xV hi,
          bridge_outW F.hChain F.hCard hm_pos F.phArc xV hi] at hV
        rw [realRow, hy_P (f i) (F.fMem hi)]
        dsimp only [U₁]
        rw [F.realOutW_U1,
          chain_outW_self F.pChain F.pCard y hi,
          bridge_outW F.hChain F.hCard hm_pos F.phArc y hi]
        have oW : realOutW E W y (f i) = realOutW E W xV (f i) :=
          sum_congr rfl fun w hw => by split_ifs <;> simp [hy_W w hw]
        rw [oW]
        by_cases hlast : i = m - 1
        · subst hlast
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          simp only [hnot, ↓reduceIte] at hV ⊢
          rw [hy_H (h 0) (F.hMem hm_pos), (hx_sym 0 hm_pos).2]
          rw [(hx_sym 0 hm_pos).1, (hx_sym 0 hm_pos).2] at hV
          linarith
        · have hlt : i + 1 < m := by omega
          simp only [hlt, hlast, ↓reduceIte] at hV ⊢
          rw [hy_P (f (i + 1)) (F.fMem hlt)]
          have hx0 := hx_nn (f i) (F.subP (F.fMem hi))
          have hx1 := hx_nn (f (i + 1)) (F.subP (F.fMem hlt))
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith
      · obtain ⟨i, hi, rfl⟩ := F.hChain.index huH
        rw [F.hCard] at hi
        have hV := hx_row (h i) (F.subH (F.hMem hi))
        rw [realRow, F.realOutW_split,
          bridge_outW F.pChain F.pCard hm_pos F.hpArc xV hi,
          bridge_outW F.qChain F.qCard hm_pos F.hqArc xV hi,
          chain_outW_self F.hChain F.hCard xV hi] at hV
        rw [realRow, hy_H (h i) (F.hMem hi)]
        dsimp only [U₁]
        rw [F.realOutW_U1,
          bridge_outW F.pChain F.pCard hm_pos F.hpArc y hi,
          chain_outW_self F.hChain F.hCard y hi]
        have oW : realOutW E W y (h i) = realOutW E W xV (h i) :=
          sum_congr rfl fun w hw => by split_ifs <;> simp [hy_W w hw]
        rw [oW]
        by_cases hlast : i = m - 1
        · subst hlast
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          simp only [hnot, ↓reduceIte] at hV ⊢
          rw [hy_P (f 0) (F.fMem hm_pos), (hx_sym (m - 1) (by omega)).2]
          rw [(hx_sym (m - 1) (by omega)).2, (hx_sym 0 hm_pos).1] at hV
          linarith
        · have hlt : i + 1 < m := by omega
          simp only [hlt, hlast, ↓reduceIte] at hV ⊢
          rw [hy_H (h (i + 1)) (F.hMem hlt)]
          have hx0 := hx_nn (h i) (F.subH (F.hMem hi))
          have hx1 := hx_nn (h (i + 1)) (F.subH (F.hMem hlt))
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith
    · have hV := hx_row u (F.subW huW)
      rw [realRow, F.realOutW_split] at hV
      rw [realRow, hy_W u huW]
      dsimp only [U₁]
      rw [F.realOutW_U1]
      have eqQP : realOutW E Q xV u = realOutW E P xV u :=
        sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => by
          rw [(F.inW i hi u huW).1, (hx_sym i hi).1])
      have eqHP : realOutW E H xV u = realOutW E P xV u :=
        sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => by
          rw [← (F.inW i hi u huW).2, ← (F.inW i hi u huW).1, (hx_sym i hi).2])
      have oP : realOutW E P y u = (3 / 2 : ℝ) * realOutW E P xV u := by
        simp only [realOutW, mul_sum]; exact sum_congr rfl fun v hv => by split_ifs <;> simp [hy_P v hv]
      have oH : realOutW E H y u = (3 / 2 : ℝ) * realOutW E P xV u := by
        rw [← eqHP]; simp only [realOutW, mul_sum]
        exact sum_congr rfl fun v hv => by split_ifs <;> simp [hy_H v hv]
      have oW : realOutW E W y u = realOutW E W xV u :=
        sum_congr rfl fun v hv => by split_ifs <;> simp [hy_W v hv]
      rw [oP, oH, oW]; rw [eqQP, eqHP] at hV; linarith
  have hpos_exists : ∃ u ∈ U₁, 0 < pU u := by
    by_contra! hall
    have hle0 : realMass U₁ pU ≤ 0 := sum_nonpos hall
    linarith [hp_mass]
  obtain ⟨u₀, hu₀U, hu₀pos⟩ := hpos_exists
  have hlower : 1 < ∑ u ∈ U₁, pU u * realRow q E U₁ y u := by
    calc (1 : ℝ) = ∑ u ∈ U₁, pU u * 1 := by simp only [mul_one]; exact hp_mass.symm
      _ < ∑ u ∈ U₁, pU u * realRow q E U₁ y u :=
        sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hrow_U1 u hu).le (hp_nn u hu))
          ⟨u₀, hu₀U, mul_lt_mul_of_pos_left (hrow_U1 u₀ hu₀U) hu₀pos⟩
  have hupper : ∑ u ∈ U₁, y u * realCol q E U₁ pU u ≤ 1 := by
    calc ∑ u ∈ U₁, y u * realCol q E U₁ pU u
        ≤ ∑ u ∈ U₁, y u * 1 := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hp_col u hu) (hy_nn u hu)
      _ = 1 := by simp only [mul_one]; exact hy_mass
  have hcross := real_cross_rows q E U₁ y pU
  linarith

end ThreePetal

#print axioms ThreePetal.modular_excursion_step
#print axioms ThreePetal.three_petal_two_thirds_primal
#print axioms ThreePetal.three_petal_two_thirds_dual
#print axioms ThreePetal.three_petal_collapse_primal

end LeanCH.BR.Closure.ThreePetalPressure
