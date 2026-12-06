import checkpoints.shen_extension.FlatPairedExcursion
import LeanCH.BR.BRWeightedDualCoverage

/-!
# Three-Petal Exact Surplus, No-Module Kill, and Forced `q = 3` Asymmetric Bridge

All-`q` and `q = 3` structural theorems closing the module regime (`C_7(1,2)[core]` and all
generalized all-`q` module blowups) and forcing an explicit `Sat`-locked exterior asymmetric
bridge on every 3-petal flower (`2 * m = q + 1`) in Factor 2a (`hEveryChildFlat`):

1. **Exact All-`q` 3-Petal Primal & Dual Surplus Identities (`three_petal_exact_primal_surplus`,
   `three_petal_exact_dual_surplus`):**
   On any 3-petal flower `V = ((P ∪ Q) ∪ H) ∪ W` (`2 * m = q + 1`, `m ≥ 2`) whose 2-petal
   child `U₁ = (P ∪ H) ∪ W` admits a symmetric flat column dual `p` (resp. flat row dual `z`),
   every primal row equalizer `(xV, c)` (resp. dual column equalizer `(πV, c)`) on `V` obeys:
   - `3 * (c - 1) = X 0 * (q * p (f (m - 1)) - p (f 0)) - ∑ j ∈ (range m).erase 0, X j * (p (f j) + q * p (f (j - 1)))`
   - `3 * (c - 1) = Π (m - 1) * (q * z (f 0) - z (f (m - 1))) - ∑ j ∈ range (m - 1), Π j * (z (f j) + q * z (f (j + 1)))`
   with `X i := xV (f i) + xV (g i) + xV (h i)` and `Π i := πV (f i) + πV (g i) + πV (h i)`
   (no petal symmetry assumption on `xV` or `πV` needed!).
2. **All-`q` No-Module / One-Sided-Uniformity Kills (`three_petal_no_in_uniform_out_contained`,
   `three_petal_no_out_uniform_in_contained`):**
   For ALL `q = 2 * m - 1` (`m ≥ 2`) and ALL `W`, no strict `c > 1` 3-petal flower can have
   in-uniform `W`-parents across the petal with `outN_W(f 0) ⊆ outN_W(f (m - 1))` (nor dually
   out-uniform `W`-heads with `inN_W(f (m - 1)) ⊆ inN_W(f 0)`). In particular, **no 3-petal
   flower can ever be a substitution module** (eliminating the entire `C_7(1,2)[core]` family
   and all higher-`q` module blowups).
3. **`q = 3` Unconditional Non-Containment & Forced Asymmetric Bridge (`three_petal_q3_asymmetry_forced`,
   `u0_only_forces_v1_only_bridge`, `v1_only_forces_u0_only_bridge`,
   `three_petal_q3_forced_asymmetric_bridge`):**
   At `q = 3, m = 2`, WITHOUT any uniformity hypothesis on `W`, `1 < c` + `QFree E V 3` +
   `BRsub.Sat 3 E U₁` + flat symmetric `(z, p)` on `U₁` unconditionally forces an explicit arc
   `y → z` inside `W` with `E (f 0) y = true ∧ E (f 1) y = false ∧ E z (f 1) = true ∧ E z (f 0) = false`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.ThreePetalAsymmetry

open Finset BRq2 BRq3 BR45 WeightedSD FlatExchangeChain

/-- A 3-petal flower `V = ((P ∪ Q) ∪ H) ∪ W` (`2 * m = q + 1`, `2 ≤ m`). -/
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

private lemma sum_petal {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m)
    (φ : ℕ → ℝ) : ∑ u ∈ L, φ u = ∑ i ∈ range m, φ (fn i) := by
  conv_lhs => rw [← hc.span, sum_image hc.injective, hcard]

private lemma sum_eq_petals {L₁ L₂ : Finset ℕ} {f₁ f₂ : ℕ → ℕ}
    (hc₁ : Chain E L₁ f₁) (hc₂ : Chain E L₂ f₂) (hcard₁ : L₁.card = m) (hcard₂ : L₂.card = m)
    {φ₁ φ₂ : ℕ → ℝ} (heq : ∀ i < m, φ₁ (f₁ i) = φ₂ (f₂ i)) :
    ∑ u ∈ L₁, φ₁ u = ∑ u ∈ L₂, φ₂ u := by
  rw [sum_petal hc₁ hcard₁, sum_petal hc₂ hcard₂]
  exact sum_congr rfl fun i hi => heq i (mem_range.mp hi)

private lemma sum_V_split (F : ThreePetal q m E V P Q H W f g h) (φ : ℕ → ℝ) :
    ∑ u ∈ V, φ u = (∑ u ∈ P, φ u) + (∑ u ∈ Q, φ u) + (∑ u ∈ H, φ u) + (∑ u ∈ W, φ u) := by
  have dPQH : Disjoint (P ∪ Q) H := disjoint_union_left.mpr ⟨F.disjPH, F.disjQH⟩
  have dTW : Disjoint ((P ∪ Q) ∪ H) W :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨F.disjPW, F.disjQW⟩, F.disjHW⟩
  simp only [← F.cover, sum_union dTW, sum_union dPQH, sum_union F.disjPQ]

private lemma sum_U1_split (F : ThreePetal q m E V P Q H W f g h) (φ : ℕ → ℝ) :
    ∑ u ∈ (P ∪ H) ∪ W, φ u = (∑ u ∈ P, φ u) + (∑ u ∈ H, φ u) + (∑ u ∈ W, φ u) := by
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨F.disjPW, F.disjHW⟩
  simp only [sum_union dPHW, sum_union F.disjPH]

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
  split_ifs with hzero
  · rw [sum_eq_single (m - 1)]
    · have hed : E (f₁ (m - 1)) (f₂ j) = true := (hbridge (m - 1) (by omega) j hj).mpr ⟨rfl, hzero⟩
      simp [hed]
    · intro k hk hne
      have hne' : E (f₁ k) (f₂ j) ≠ true := fun hed =>
        hne ((hbridge k (mem_range.mp hk) j hj).mp hed).1
      simp [hne']
    · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
  · apply sum_eq_zero
    intro k hk
    have hne' : E (f₁ k) (f₂ j) ≠ true := fun hed =>
      hzero ((hbridge k (mem_range.mp hk) j hj).mp hed).2
    simp [hne']

/-! ### Section 1: Exact All-`q` Primal & Dual Surplus Identities -/

/-- **Exact All-`q` 3-Petal Primal Surplus Identity:**
pairing the `2/3`-rescaled flat column dual `p` of `U₁ = (P ∪ H) ∪ W` with any row equalizer
`(xV, c)` on `V` isolates `3 * (c - 1)` purely onto the petal index sums `X i`. -/
theorem three_petal_exact_primal_surplus (F : ThreePetal q m E V P Q H W f g h)
    {p xV : ℕ → ℝ} {c : ℝ}
    (hp_sym : ∀ i < m, p (g i) = p (f i) ∧ p (h i) = p (f i))
    (hp_mass : realMass ((P ∪ H) ∪ W) p = 1)
    (hp_col : ∀ u ∈ (P ∪ H) ∪ W, realCol q E ((P ∪ H) ∪ W) p u = 1)
    (hx_mass : realMass V xV = 1)
    (hx_row : ∀ u ∈ V, realRow q E V xV u = c) :
    let X : ℕ → ℝ := fun i => xV (f i) + xV (g i) + xV (h i)
    3 * (c - 1) =
      X 0 * ((q : ℝ) * p (f (m - 1)) - p (f 0)) -
        ∑ j ∈ (range m).erase 0, X j * (p (f j) + (q : ℝ) * p (f (j - 1))) := by
  classical
  intro X
  have hm_pos : 0 < m := by have := F.hm; omega
  let r : ℕ → ℝ := fun u => if u ∈ W then p u else (2 / 3 : ℝ) * p u
  have hr_P : ∀ u ∈ P, r u = (2 / 3 : ℝ) * p u := fun u hu => ite_eq_right (disjoint_left.mp F.disjPW hu)
  have hr_Q : ∀ u ∈ Q, r u = (2 / 3 : ℝ) * p u := fun u hu => ite_eq_right (disjoint_left.mp F.disjQW hu)
  have hr_H : ∀ u ∈ H, r u = (2 / 3 : ℝ) * p u := fun u hu => ite_eq_right (disjoint_left.mp F.disjHW hu)
  have hr_W : ∀ u ∈ W, r u = p u := fun u hu => ite_eq_left hu
  have hmass_PQ : realMass Q p = realMass P p :=
    sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => (hp_sym i hi).1)
  have hmass_PH : realMass H p = realMass P p :=
    sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => (hp_sym i hi).2)
  have hr_mass : realMass V r = 1 := by
    rw [realMass, F.sum_V_split]
    have mP : ∑ u ∈ P, r u = (2 / 3 : ℝ) * realMass P p := by
      simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hr_P u hu
    have mQ : ∑ u ∈ Q, r u = (2 / 3 : ℝ) * realMass P p := by
      rw [← hmass_PQ]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hr_Q u hu
    have mH : ∑ u ∈ H, r u = (2 / 3 : ℝ) * realMass P p := by
      rw [← hmass_PH]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hr_H u hu
    have mW : ∑ u ∈ W, r u = realMass W p := sum_congr rfl fun u hu => hr_W u hu
    rw [mP, mQ, mH, mW]
    rw [realMass, F.sum_U1_split] at hp_mass
    change realMass P p + realMass H p + realMass W p = 1 at hp_mass
    rw [hmass_PH] at hp_mass
    linarith
  have hcol_W : ∀ w ∈ W, realCol q E V r w = 1 := by
    intro w hw
    have hU := hp_col w (mem_union_right _ hw)
    rw [realCol, realInW, F.sum_U1_split] at hU
    rw [realCol, hr_W w hw, realInW, F.sum_V_split]
    have iP : (∑ u ∈ P, if E u w = true then r u else 0) = (2 / 3 : ℝ) * realInW E P p w := by
      simp only [realInW, mul_sum]; exact sum_congr rfl fun u hu => by split_ifs <;> simp [hr_P u hu]
    have eqQP : realInW E Q p w = realInW E P p w :=
      sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => by
        rw [← (F.outW i hi w hw).1, (hp_sym i hi).1])
    have iQ : (∑ u ∈ Q, if E u w = true then r u else 0) = (2 / 3 : ℝ) * realInW E P p w := by
      rw [← eqQP]; simp only [realInW, mul_sum]; exact sum_congr rfl fun u hu => by split_ifs <;> simp [hr_Q u hu]
    have eqHP : realInW E H p w = realInW E P p w :=
      sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => by
        rw [← (F.outW i hi w hw).2, ← (F.outW i hi w hw).1, (hp_sym i hi).2])
    have iH : (∑ u ∈ H, if E u w = true then r u else 0) = (2 / 3 : ℝ) * realInW E P p w := by
      rw [← eqHP]; simp only [realInW, mul_sum]; exact sum_congr rfl fun u hu => by split_ifs <;> simp [hr_H u hu]
    have iW : (∑ u ∈ W, if E u w = true then r u else 0) = realInW E W p w :=
      sum_congr rfl fun u hu => by split_ifs <;> simp [hr_W u hu]
    rw [iP, iQ, iH, iW]
    change p w + (q : ℝ) * (realInW E P p w + realInW E H p w + realInW E W p w) = 1 at hU
    rw [eqHP] at hU
    linarith
  let δ : ℕ → ℝ := fun j =>
    if j = 0 then (1 / 3 : ℝ) * ((q : ℝ) * p (f (m - 1)) - p (f 0))
    else -(1 / 3 : ℝ) * (p (f j) + (q : ℝ) * p (f (j - 1)))
  have hcol_f (j : ℕ) (hj : j < m) : realCol q E V r (f j) = 1 + δ j := by
    have hU := hp_col (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
    rw [realCol, realInW, F.sum_U1_split] at hU
    change p (f j) + (q : ℝ) * (realInW E P p (f j) + realInW E H p (f j) + realInW E W p (f j)) = 1 at hU
    rw [chain_inW_self F.pChain F.pCard p hj, bridge_inW F.hChain F.hCard hm_pos F.hpArc p hj] at hU
    rw [realCol, hr_P (f j) (F.fMem hj), realInW, F.sum_V_split]
    change (2 / 3 : ℝ) * p (f j) + (q : ℝ) * (realInW E P r (f j) + realInW E Q r (f j) +
      realInW E H r (f j) + realInW E W r (f j)) = 1 + δ j
    rw [chain_inW_self F.pChain F.pCard r hj,
      bridge_inW F.qChain F.qCard hm_pos F.qpArc r hj,
      bridge_inW F.hChain F.hCard hm_pos F.hpArc r hj]
    have iW : realInW E W r (f j) = realInW E W p (f j) :=
      sum_congr rfl fun w hw => by split_ifs <;> simp [hr_W w hw]
    rw [iW]
    by_cases h0 : j = 0
    · subst h0
      simp only [lt_self_iff_false, ↓reduceIte, δ] at hU ⊢
      rw [hr_Q (g (m - 1)) (F.gMem (by omega)), hr_H (h (m - 1)) (F.hMem (by omega)),
        (hp_sym (m - 1) (by omega)).1, (hp_sym (m - 1) (by omega)).2]
      rw [(hp_sym (m - 1) (by omega)).2] at hU
      linarith
    · have hpos : 0 < j := by omega
      simp only [hpos, h0, ↓reduceIte, δ] at hU ⊢
      rw [hr_P (f (j - 1)) (F.fMem (by omega))]
      linarith
  have hcol_g (j : ℕ) (hj : j < m) : realCol q E V r (g j) = 1 + δ j := by
    have hU := hp_col (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
    rw [realCol, realInW, F.sum_U1_split] at hU
    change p (f j) + (q : ℝ) * (realInW E P p (f j) + realInW E H p (f j) + realInW E W p (f j)) = 1 at hU
    rw [chain_inW_self F.pChain F.pCard p hj, bridge_inW F.hChain F.hCard hm_pos F.hpArc p hj] at hU
    rw [realCol, hr_Q (g j) (F.gMem hj), (hp_sym j hj).1, realInW, F.sum_V_split]
    change (2 / 3 : ℝ) * p (f j) + (q : ℝ) * (realInW E P r (g j) + realInW E Q r (g j) +
      realInW E H r (g j) + realInW E W r (g j)) = 1 + δ j
    rw [bridge_inW F.pChain F.pCard hm_pos F.pqArc r hj,
      chain_inW_self F.qChain F.qCard r hj,
      bridge_inW F.hChain F.hCard hm_pos F.hqArc r hj]
    have iW : realInW E W r (g j) = realInW E W p (f j) :=
      sum_congr rfl fun w hw => by rw [← (F.inW j hj w hw).1]; split_ifs <;> simp [hr_W w hw]
    rw [iW]
    by_cases h0 : j = 0
    · subst h0
      simp only [lt_self_iff_false, ↓reduceIte, δ] at hU ⊢
      rw [hr_P (f (m - 1)) (F.fMem (by omega)), hr_H (h (m - 1)) (F.hMem (by omega)),
        (hp_sym (m - 1) (by omega)).2]
      rw [(hp_sym (m - 1) (by omega)).2] at hU
      linarith
    · have hpos : 0 < j := by omega
      simp only [hpos, h0, ↓reduceIte, δ] at hU ⊢
      rw [hr_Q (g (j - 1)) (F.gMem (by omega)), (hp_sym (j - 1) (by omega)).1]
      linarith
  have hcol_h (j : ℕ) (hj : j < m) : realCol q E V r (h j) = 1 + δ j := by
    have hU := hp_col (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
    rw [realCol, realInW, F.sum_U1_split] at hU
    change p (f j) + (q : ℝ) * (realInW E P p (f j) + realInW E H p (f j) + realInW E W p (f j)) = 1 at hU
    rw [chain_inW_self F.pChain F.pCard p hj, bridge_inW F.hChain F.hCard hm_pos F.hpArc p hj] at hU
    rw [realCol, hr_H (h j) (F.hMem hj), (hp_sym j hj).2, realInW, F.sum_V_split]
    change (2 / 3 : ℝ) * p (f j) + (q : ℝ) * (realInW E P r (h j) + realInW E Q r (h j) +
      realInW E H r (h j) + realInW E W r (h j)) = 1 + δ j
    rw [bridge_inW F.pChain F.pCard hm_pos F.phArc r hj,
      bridge_inW F.qChain F.qCard hm_pos F.qhArc r hj,
      chain_inW_self F.hChain F.hCard r hj]
    have iW : realInW E W r (h j) = realInW E W p (f j) :=
      sum_congr rfl fun w hw => by
        rw [← (F.inW j hj w hw).2, ← (F.inW j hj w hw).1]; split_ifs <;> simp [hr_W w hw]
    rw [iW]
    by_cases h0 : j = 0
    · subst h0
      simp only [lt_self_iff_false, ↓reduceIte, δ] at hU ⊢
      rw [hr_P (f (m - 1)) (F.fMem (by omega)), hr_Q (g (m - 1)) (F.gMem (by omega)),
        (hp_sym (m - 1) (by omega)).1]
      rw [(hp_sym (m - 1) (by omega)).2] at hU
      linarith
    · have hpos : 0 < j := by omega
      simp only [hpos, h0, ↓reduceIte, δ] at hU ⊢
      rw [hr_H (h (j - 1)) (F.hMem (by omega)), (hp_sym (j - 1) (by omega)).2]
      linarith
  have hcross := real_cross_rows q E V xV r
  have hlhs : (∑ u ∈ V, r u * realRow q E V xV u) = c := by
    calc
      ∑ u ∈ V, r u * realRow q E V xV u = ∑ u ∈ V, r u * c :=
        sum_congr rfl fun u hu => by rw [hx_row u hu]
      _ = realMass V r * c := by rw [← sum_mul]; rfl
      _ = c := by rw [hr_mass, one_mul]
  have hrhs : (∑ u ∈ V, xV u * realCol q E V r u) = 1 + ∑ j ∈ range m, X j * δ j := by
    rw [F.sum_V_split]
    have sP : ∑ u ∈ P, xV u * realCol q E V r u = realMass P xV + ∑ j ∈ range m, xV (f j) * δ j := by
      rw [sum_petal F.pChain F.pCard, realMass, sum_petal F.pChain F.pCard, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hcol_f j (mem_range.mp hj)]; ring
    have sQ : ∑ u ∈ Q, xV u * realCol q E V r u = realMass Q xV + ∑ j ∈ range m, xV (g j) * δ j := by
      rw [sum_petal F.qChain F.qCard, realMass, sum_petal F.qChain F.qCard, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hcol_g j (mem_range.mp hj)]; ring
    have sH : ∑ u ∈ H, xV u * realCol q E V r u = realMass H xV + ∑ j ∈ range m, xV (h j) * δ j := by
      rw [sum_petal F.hChain F.hCard, realMass, sum_petal F.hChain F.hCard, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hcol_h j (mem_range.mp hj)]; ring
    have sW : ∑ u ∈ W, xV u * realCol q E V r u = realMass W xV := by
      refine sum_congr rfl fun w hw => ?_
      rw [hcol_W w hw, mul_one]
    rw [sP, sQ, sH, sW]
    have hXsum : (∑ j ∈ range m, xV (f j) * δ j) + (∑ j ∈ range m, xV (g j) * δ j) +
        (∑ j ∈ range m, xV (h j) * δ j) = ∑ j ∈ range m, X j * δ j := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by dsimp only [X]; ring
    have hmass_eq : realMass P xV + realMass Q xV + realMass H xV + realMass W xV = 1 := by
      rw [realMass, F.sum_V_split] at hx_mass; exact hx_mass
    linarith
  have hsplit := add_sum_erase (range m) (fun j => X j * δ j) (mem_range.mpr hm_pos)
  have h0_term : X 0 * δ 0 = (1 / 3 : ℝ) * (X 0 * ((q : ℝ) * p (f (m - 1)) - p (f 0))) := by
    simp only [δ, ↓reduceIte]; ring
  have hrest_term : ∑ j ∈ (range m).erase 0, X j * δ j =
      -(1 / 3 : ℝ) * ∑ j ∈ (range m).erase 0, X j * (p (f j) + (q : ℝ) * p (f (j - 1))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := (mem_erase.mp hj).1
    simp only [δ, hj0, ↓reduceIte]; ring
  linarith

/-- **Exact All-`q` 3-Petal Dual Surplus Identity:**
pairing the `2/3`-rescaled flat primal `z` of `U₁ = (P ∪ H) ∪ W` with any column equalizer
`(πV, c)` on `V` isolates `3 * (c - 1)` purely onto the petal index sums `Π i`. -/
theorem three_petal_exact_dual_surplus (F : ThreePetal q m E V P Q H W f g h)
    {z πV : ℕ → ℝ} {c : ℝ}
    (hz_sym : ∀ i < m, z (g i) = z (f i) ∧ z (h i) = z (f i))
    (hz_mass : realMass ((P ∪ H) ∪ W) z = 1)
    (hz_row : ∀ u ∈ (P ∪ H) ∪ W, realRow q E ((P ∪ H) ∪ W) z u = 1)
    (hπ_mass : realMass V πV = 1)
    (hπ_col : ∀ u ∈ V, realCol q E V πV u = c) :
    let Psum : ℕ → ℝ := fun i => πV (f i) + πV (g i) + πV (h i)
    3 * (c - 1) =
      Psum (m - 1) * ((q : ℝ) * z (f 0) - z (f (m - 1))) -
        ∑ j ∈ range (m - 1), Psum j * (z (f j) + (q : ℝ) * z (f (j + 1))) := by
  classical
  intro Psum
  have hm_pos : 0 < m := by have := F.hm; omega
  let y : ℕ → ℝ := fun u => if u ∈ W then z u else (2 / 3 : ℝ) * z u
  have hy_P : ∀ u ∈ P, y u = (2 / 3 : ℝ) * z u := fun u hu => ite_eq_right (disjoint_left.mp F.disjPW hu)
  have hy_Q : ∀ u ∈ Q, y u = (2 / 3 : ℝ) * z u := fun u hu => ite_eq_right (disjoint_left.mp F.disjQW hu)
  have hy_H : ∀ u ∈ H, y u = (2 / 3 : ℝ) * z u := fun u hu => ite_eq_right (disjoint_left.mp F.disjHW hu)
  have hy_W : ∀ u ∈ W, y u = z u := fun u hu => ite_eq_left hu
  have hmass_PQ : realMass Q z = realMass P z :=
    sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => (hz_sym i hi).1)
  have hmass_PH : realMass H z = realMass P z :=
    sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => (hz_sym i hi).2)
  have hy_mass : realMass V y = 1 := by
    rw [realMass, F.sum_V_split]
    have mP : ∑ u ∈ P, y u = (2 / 3 : ℝ) * realMass P z := by
      simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hy_P u hu
    have mQ : ∑ u ∈ Q, y u = (2 / 3 : ℝ) * realMass P z := by
      rw [← hmass_PQ]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hy_Q u hu
    have mH : ∑ u ∈ H, y u = (2 / 3 : ℝ) * realMass P z := by
      rw [← hmass_PH]; simp only [realMass, mul_sum]; exact sum_congr rfl fun u hu => hy_H u hu
    have mW : ∑ u ∈ W, y u = realMass W z := sum_congr rfl fun u hu => hy_W u hu
    rw [mP, mQ, mH, mW]
    rw [realMass, F.sum_U1_split] at hz_mass
    change realMass P z + realMass H z + realMass W z = 1 at hz_mass
    rw [hmass_PH] at hz_mass
    linarith
  have hrow_W : ∀ w ∈ W, realRow q E V y w = 1 := by
    intro w hw
    have hU := hz_row w (mem_union_right _ hw)
    rw [realRow, realOutW, F.sum_U1_split] at hU
    rw [realRow, hy_W w hw, realOutW, F.sum_V_split]
    have oP : (∑ u ∈ P, if E w u = true then y u else 0) = (2 / 3 : ℝ) * realOutW E P z w := by
      simp only [realOutW, mul_sum]; exact sum_congr rfl fun u hu => by split_ifs <;> simp [hy_P u hu]
    have eqQP : realOutW E Q z w = realOutW E P z w :=
      sum_eq_petals F.qChain F.pChain F.qCard F.pCard (fun i hi => by
        rw [← (F.inW i hi w hw).1, (hz_sym i hi).1])
    have oQ : (∑ u ∈ Q, if E w u = true then y u else 0) = (2 / 3 : ℝ) * realOutW E P z w := by
      rw [← eqQP]; simp only [realOutW, mul_sum]; exact sum_congr rfl fun u hu => by split_ifs <;> simp [hy_Q u hu]
    have eqHP : realOutW E H z w = realOutW E P z w :=
      sum_eq_petals F.hChain F.pChain F.hCard F.pCard (fun i hi => by
        rw [← (F.inW i hi w hw).2, ← (F.inW i hi w hw).1, (hz_sym i hi).2])
    have oH : (∑ u ∈ H, if E w u = true then y u else 0) = (2 / 3 : ℝ) * realOutW E P z w := by
      rw [← eqHP]; simp only [realOutW, mul_sum]; exact sum_congr rfl fun u hu => by split_ifs <;> simp [hy_H u hu]
    have oW : (∑ u ∈ W, if E w u = true then y u else 0) = realOutW E W z w :=
      sum_congr rfl fun u hu => by split_ifs <;> simp [hy_W u hu]
    rw [oP, oQ, oH, oW]
    change z w + (q : ℝ) * (realOutW E P z w + realOutW E H z w + realOutW E W z w) = 1 at hU
    rw [eqHP] at hU
    linarith
  let δ : ℕ → ℝ := fun j =>
    if j = m - 1 then (1 / 3 : ℝ) * ((q : ℝ) * z (f 0) - z (f (m - 1)))
    else -(1 / 3 : ℝ) * (z (f j) + (q : ℝ) * z (f (j + 1)))
  have hrow_f (j : ℕ) (hj : j < m) : realRow q E V y (f j) = 1 + δ j := by
    have hU := hz_row (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
    rw [realRow, realOutW, F.sum_U1_split] at hU
    change z (f j) + (q : ℝ) * (realOutW E P z (f j) + realOutW E H z (f j) + realOutW E W z (f j)) = 1 at hU
    rw [chain_outW_self F.pChain F.pCard z hj, bridge_outW F.hChain F.hCard hm_pos F.phArc z hj] at hU
    rw [realRow, hy_P (f j) (F.fMem hj), realOutW, F.sum_V_split]
    change (2 / 3 : ℝ) * z (f j) + (q : ℝ) * (realOutW E P y (f j) + realOutW E Q y (f j) +
      realOutW E H y (f j) + realOutW E W y (f j)) = 1 + δ j
    rw [chain_outW_self F.pChain F.pCard y hj,
      bridge_outW F.qChain F.qCard hm_pos F.pqArc y hj,
      bridge_outW F.hChain F.hCard hm_pos F.phArc y hj]
    have oW : realOutW E W y (f j) = realOutW E W z (f j) :=
      sum_congr rfl fun w hw => by split_ifs <;> simp [hy_W w hw]
    rw [oW]
    by_cases hlast : j = m - 1
    · subst hlast
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp only [hnot, ↓reduceIte, δ] at hU ⊢
      rw [hy_Q (g 0) (F.gMem hm_pos), hy_H (h 0) (F.hMem hm_pos),
        (hz_sym 0 hm_pos).1, (hz_sym 0 hm_pos).2]
      rw [(hz_sym 0 hm_pos).2] at hU
      linarith
    · have hlt : j + 1 < m := by omega
      simp only [hlt, hlast, ↓reduceIte, δ] at hU ⊢
      rw [hy_P (f (j + 1)) (F.fMem hlt)]
      linarith
  have hrow_g (j : ℕ) (hj : j < m) : realRow q E V y (g j) = 1 + δ j := by
    have hU := hz_row (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
    rw [realRow, realOutW, F.sum_U1_split] at hU
    change z (f j) + (q : ℝ) * (realOutW E P z (f j) + realOutW E H z (f j) + realOutW E W z (f j)) = 1 at hU
    rw [chain_outW_self F.pChain F.pCard z hj, bridge_outW F.hChain F.hCard hm_pos F.phArc z hj] at hU
    rw [realRow, hy_Q (g j) (F.gMem hj), (hz_sym j hj).1, realOutW, F.sum_V_split]
    change (2 / 3 : ℝ) * z (f j) + (q : ℝ) * (realOutW E P y (g j) + realOutW E Q y (g j) +
      realOutW E H y (g j) + realOutW E W y (g j)) = 1 + δ j
    rw [bridge_outW F.pChain F.pCard hm_pos F.qpArc y hj,
      chain_outW_self F.qChain F.qCard y hj,
      bridge_outW F.hChain F.hCard hm_pos F.qhArc y hj]
    have oW : realOutW E W y (g j) = realOutW E W z (f j) :=
      sum_congr rfl fun w hw => by rw [← (F.outW j hj w hw).1]; split_ifs <;> simp [hy_W w hw]
    rw [oW]
    by_cases hlast : j = m - 1
    · subst hlast
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp only [hnot, ↓reduceIte, δ] at hU ⊢
      rw [hy_P (f 0) (F.fMem hm_pos), hy_H (h 0) (F.hMem hm_pos), (hz_sym 0 hm_pos).2]
      rw [(hz_sym 0 hm_pos).2] at hU
      linarith
    · have hlt : j + 1 < m := by omega
      simp only [hlt, hlast, ↓reduceIte, δ] at hU ⊢
      rw [hy_Q (g (j + 1)) (F.gMem hlt), (hz_sym (j + 1) hlt).1]
      linarith
  have hrow_h (j : ℕ) (hj : j < m) : realRow q E V y (h j) = 1 + δ j := by
    have hU := hz_row (f j) (mem_union_left _ (mem_union_left _ (F.fMem hj)))
    rw [realRow, realOutW, F.sum_U1_split] at hU
    change z (f j) + (q : ℝ) * (realOutW E P z (f j) + realOutW E H z (f j) + realOutW E W z (f j)) = 1 at hU
    rw [chain_outW_self F.pChain F.pCard z hj, bridge_outW F.hChain F.hCard hm_pos F.phArc z hj] at hU
    rw [realRow, hy_H (h j) (F.hMem hj), (hz_sym j hj).2, realOutW, F.sum_V_split]
    change (2 / 3 : ℝ) * z (f j) + (q : ℝ) * (realOutW E P y (h j) + realOutW E Q y (h j) +
      realOutW E H y (h j) + realOutW E W y (h j)) = 1 + δ j
    rw [bridge_outW F.pChain F.pCard hm_pos F.hpArc y hj,
      bridge_outW F.qChain F.qCard hm_pos F.hqArc y hj,
      chain_outW_self F.hChain F.hCard y hj]
    have oW : realOutW E W y (h j) = realOutW E W z (f j) :=
      sum_congr rfl fun w hw => by
        rw [← (F.outW j hj w hw).2, ← (F.outW j hj w hw).1]; split_ifs <;> simp [hy_W w hw]
    rw [oW]
    by_cases hlast : j = m - 1
    · subst hlast
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp only [hnot, ↓reduceIte, δ] at hU ⊢
      rw [hy_P (f 0) (F.fMem hm_pos), hy_Q (g 0) (F.gMem hm_pos), (hz_sym 0 hm_pos).1]
      rw [(hz_sym 0 hm_pos).2] at hU
      linarith
    · have hlt : j + 1 < m := by omega
      simp only [hlt, hlast, ↓reduceIte, δ] at hU ⊢
      rw [hy_H (h (j + 1)) (F.hMem hlt), (hz_sym (j + 1) hlt).2]
      linarith
  have hcross := real_cross_rows q E V y πV
  have hrhs_c : (∑ u ∈ V, y u * realCol q E V πV u) = c := by
    calc
      ∑ u ∈ V, y u * realCol q E V πV u = ∑ u ∈ V, y u * c :=
        sum_congr rfl fun u hu => by rw [hπ_col u hu]
      _ = realMass V y * c := by rw [← sum_mul]; rfl
      _ = c := by rw [hy_mass, one_mul]
  have hlhs_expand : (∑ u ∈ V, πV u * realRow q E V y u) = 1 + ∑ j ∈ range m, Psum j * δ j := by
    rw [F.sum_V_split]
    have sP : ∑ u ∈ P, πV u * realRow q E V y u = realMass P πV + ∑ j ∈ range m, πV (f j) * δ j := by
      rw [sum_petal F.pChain F.pCard, realMass, sum_petal F.pChain F.pCard, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hrow_f j (mem_range.mp hj)]; ring
    have sQ : ∑ u ∈ Q, πV u * realRow q E V y u = realMass Q πV + ∑ j ∈ range m, πV (g j) * δ j := by
      rw [sum_petal F.qChain F.qCard, realMass, sum_petal F.qChain F.qCard, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hrow_g j (mem_range.mp hj)]; ring
    have sH : ∑ u ∈ H, πV u * realRow q E V y u = realMass H πV + ∑ j ∈ range m, πV (h j) * δ j := by
      rw [sum_petal F.hChain F.hCard, realMass, sum_petal F.hChain F.hCard, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hrow_h j (mem_range.mp hj)]; ring
    have sW : ∑ u ∈ W, πV u * realRow q E V y u = realMass W πV := by
      refine sum_congr rfl fun w hw => ?_
      rw [hrow_W w hw, mul_one]
    rw [sP, sQ, sH, sW]
    have hPsum : (∑ j ∈ range m, πV (f j) * δ j) + (∑ j ∈ range m, πV (g j) * δ j) +
        (∑ j ∈ range m, πV (h j) * δ j) = ∑ j ∈ range m, Psum j * δ j := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by dsimp only [Psum]; ring
    have hmass_eq : realMass P πV + realMass Q πV + realMass H πV + realMass W πV = 1 := by
      rw [realMass, F.sum_V_split] at hπ_mass; exact hπ_mass
    linarith
  have hrange : range m = insert (m - 1) (range (m - 1)) := by
    rw [← range_add_one, Nat.sub_add_cancel (by omega)]
  have hnotmem : m - 1 ∉ range (m - 1) := by simp
  have hsplit : ∑ j ∈ range m, Psum j * δ j =
      Psum (m - 1) * δ (m - 1) + ∑ j ∈ range (m - 1), Psum j * δ j := by
    rw [hrange, sum_insert hnotmem]
  have hlast_term : Psum (m - 1) * δ (m - 1) =
      (1 / 3 : ℝ) * (Psum (m - 1) * ((q : ℝ) * z (f 0) - z (f (m - 1)))) := by
    simp only [δ, ↓reduceIte]; ring
  have hrest_term : ∑ j ∈ range (m - 1), Psum j * δ j =
      -(1 / 3 : ℝ) * ∑ j ∈ range (m - 1), Psum j * (z (f j) + (q : ℝ) * z (f (j + 1))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjne : j ≠ m - 1 := by have := mem_range.mp hj; omega
    simp only [δ, hjne, ↓reduceIte]; ring
  linarith

/-! ### Section 2: All-`q` No-Module & One-Sided Uniformity Kills -/

private lemma cyclic_eq_const_back {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (a : ℕ → ℝ) (K : ℝ)
    (hstep : ∀ i < m, a i + (q : ℝ) * a (if 0 < i then i - 1 else m - 1) = K) :
    ∀ i < m, a i = a 0 := by
  have hne : (range m).Nonempty := nonempty_range_iff.mpr (by omega)
  obtain ⟨imax, himax, hmax⟩ := (range m).exists_max_image a hne
  obtain ⟨imin, himin, hmin⟩ := (range m).exists_min_image a hne
  have himax' : imax < m := mem_range.mp himax
  have himin' : imin < m := mem_range.mp himin
  let jmax := if imax + 1 < m then imax + 1 else 0
  let jmin := if imin + 1 < m then imin + 1 else 0
  have hjmax_lt : jmax < m := by dsimp only [jmax]; split_ifs <;> omega
  have hjmin_lt : jmin < m := by dsimp only [jmin]; split_ifs <;> omega
  have hpred_max : (if 0 < jmax then jmax - 1 else m - 1) = imax := by
    dsimp only [jmax]; split_ifs <;> omega
  have hpred_min : (if 0 < jmin then jmin - 1 else m - 1) = imin := by
    dsimp only [jmin]; split_ifs <;> omega
  have h1 := hstep jmax hjmax_lt
  have h2 := hstep jmin hjmin_lt
  rw [hpred_max] at h1
  rw [hpred_min] at h2
  have hlo : a imin ≤ a jmax := hmin jmax (mem_range.mpr hjmax_lt)
  have hhi : a jmin ≤ a imax := hmax jmin (mem_range.mpr hjmin_lt)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hle : a imin ≤ a imax := hmax imin himin
  have h1' : (q : ℝ) * (a imax - a imin) ≤ a imax - a imin := by linarith
  have h2' : 2 * (a imax - a imin) ≤ (q : ℝ) * (a imax - a imin) :=
    mul_le_mul_of_nonneg_right hq2 (sub_nonneg.mpr hle)
  have heq : a imax = a imin := by linarith
  intro i hi
  have hi_le : a i ≤ a imax := hmax i (mem_range.mpr hi)
  have hi_ge : a imin ≤ a i := hmin i (mem_range.mpr hi)
  have h0_le : a 0 ≤ a imax := hmax 0 (mem_range.mpr (by omega))
  have h0_ge : a imin ≤ a 0 := hmin 0 (mem_range.mpr (by omega))
  linarith

private lemma cyclic_eq_const_fwd {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (a : ℕ → ℝ) (K : ℝ)
    (hstep : ∀ i < m, a i + (q : ℝ) * a (if i + 1 < m then i + 1 else 0) = K) :
    ∀ i < m, a i = a 0 := by
  have hne : (range m).Nonempty := nonempty_range_iff.mpr (by omega)
  obtain ⟨imax, himax, hmax⟩ := (range m).exists_max_image a hne
  obtain ⟨imin, himin, hmin⟩ := (range m).exists_min_image a hne
  have himax' : imax < m := mem_range.mp himax
  have himin' : imin < m := mem_range.mp himin
  let jmax := if 0 < imax then imax - 1 else m - 1
  let jmin := if 0 < imin then imin - 1 else m - 1
  have hjmax_lt : jmax < m := by dsimp only [jmax]; split_ifs <;> omega
  have hjmin_lt : jmin < m := by dsimp only [jmin]; split_ifs <;> omega
  have hsucc_max : (if jmax + 1 < m then jmax + 1 else 0) = imax := by
    dsimp only [jmax]; split_ifs <;> omega
  have hsucc_min : (if jmin + 1 < m then jmin + 1 else 0) = imin := by
    dsimp only [jmin]; split_ifs <;> omega
  have h1 := hstep jmax hjmax_lt
  have h2 := hstep jmin hjmin_lt
  rw [hsucc_max] at h1
  rw [hsucc_min] at h2
  have hlo : a imin ≤ a jmax := hmin jmax (mem_range.mpr hjmax_lt)
  have hhi : a jmin ≤ a imax := hmax jmin (mem_range.mpr hjmin_lt)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hle : a imin ≤ a imax := hmax imin himin
  have h1' : (q : ℝ) * (a imax - a imin) ≤ a imax - a imin := by linarith
  have h2' : 2 * (a imax - a imin) ≤ (q : ℝ) * (a imax - a imin) :=
    mul_le_mul_of_nonneg_right hq2 (sub_nonneg.mpr hle)
  have heq : a imax = a imin := by linarith
  intro i hi
  have hi_le : a i ≤ a imax := hmax i (mem_range.mpr hi)
  have hi_ge : a imin ≤ a i := hmin i (mem_range.mpr hi)
  have h0_le : a 0 ≤ a imax := hmax 0 (mem_range.mpr (by omega))
  have h0_ge : a imin ≤ a 0 := hmin 0 (mem_range.mpr (by omega))
  linarith

private lemma row_sum_petal_0 (F : ThreePetal q m E V P Q H W f g h) {xV : ℕ → ℝ} {c : ℝ}
    (hx_row : ∀ u ∈ V, realRow q E V xV u = c) :
    (xV (f 0) + xV (g 0) + xV (h 0)) + (q : ℝ) * (xV (f 1) + xV (g 1) + xV (h 1)) +
      3 * (q : ℝ) * realOutW E W xV (f 0) = 3 * c := by
  have hm := F.hm
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  have h0ne : (0 : ℕ) ≠ m - 1 := by omega
  have rf := hx_row (f 0) (F.subP (F.fMem h0))
  have rg := hx_row (g 0) (F.subQ (F.gMem h0))
  have rh := hx_row (h 0) (F.subH (F.hMem h0))
  rw [realRow, realOutW, F.sum_V_split] at rf rg rh
  change xV (f 0) + (q : ℝ) * (realOutW E P xV (f 0) + realOutW E Q xV (f 0) +
    realOutW E H xV (f 0) + realOutW E W xV (f 0)) = c at rf
  change xV (g 0) + (q : ℝ) * (realOutW E P xV (g 0) + realOutW E Q xV (g 0) +
    realOutW E H xV (g 0) + realOutW E W xV (g 0)) = c at rg
  change xV (h 0) + (q : ℝ) * (realOutW E P xV (h 0) + realOutW E Q xV (h 0) +
    realOutW E H xV (h 0) + realOutW E W xV (h 0)) = c at rh
  rw [chain_outW_self F.pChain F.pCard xV h0, bridge_outW F.qChain F.qCard h0 F.pqArc xV h0,
    bridge_outW F.hChain F.hCard h0 F.phArc xV h0] at rf
  rw [bridge_outW F.pChain F.pCard h0 F.qpArc xV h0, chain_outW_self F.qChain F.qCard xV h0,
    bridge_outW F.hChain F.hCard h0 F.qhArc xV h0] at rg
  rw [bridge_outW F.pChain F.pCard h0 F.hpArc xV h0, bridge_outW F.qChain F.qCard h0 F.hqArc xV h0,
    chain_outW_self F.hChain F.hCard xV h0] at rh
  have oW_g : realOutW E W xV (g 0) = realOutW E W xV (f 0) :=
    sum_congr rfl fun w hw => by rw [(F.outW 0 h0 w hw).1]
  have oW_h : realOutW E W xV (h 0) = realOutW E W xV (f 0) :=
    sum_congr rfl fun w hw => by rw [(F.outW 0 h0 w hw).1, (F.outW 0 h0 w hw).2]
  simp only [h1, h0ne, ↓reduceIte, zero_add, add_zero, oW_g, oW_h] at rf rg rh
  linarith

private lemma row_sum_petal_last (F : ThreePetal q m E V P Q H W f g h) {xV : ℕ → ℝ} {c : ℝ}
    (hx_row : ∀ u ∈ V, realRow q E V xV u = c) :
    (xV (f (m - 1)) + xV (g (m - 1)) + xV (h (m - 1))) +
      2 * (q : ℝ) * (xV (f 0) + xV (g 0) + xV (h 0)) +
      3 * (q : ℝ) * realOutW E W xV (f (m - 1)) = 3 * c := by
  have hm := F.hm
  have h0 : 0 < m := by omega
  have hl : m - 1 < m := by omega
  have hnot : ¬ (m - 1 + 1 < m) := by omega
  have rf := hx_row (f (m - 1)) (F.subP (F.fMem hl))
  have rg := hx_row (g (m - 1)) (F.subQ (F.gMem hl))
  have rh := hx_row (h (m - 1)) (F.subH (F.hMem hl))
  rw [realRow, realOutW, F.sum_V_split] at rf rg rh
  change xV (f (m - 1)) + (q : ℝ) * (realOutW E P xV (f (m - 1)) + realOutW E Q xV (f (m - 1)) +
    realOutW E H xV (f (m - 1)) + realOutW E W xV (f (m - 1))) = c at rf
  change xV (g (m - 1)) + (q : ℝ) * (realOutW E P xV (g (m - 1)) + realOutW E Q xV (g (m - 1)) +
    realOutW E H xV (g (m - 1)) + realOutW E W xV (g (m - 1))) = c at rg
  change xV (h (m - 1)) + (q : ℝ) * (realOutW E P xV (h (m - 1)) + realOutW E Q xV (h (m - 1)) +
    realOutW E H xV (h (m - 1)) + realOutW E W xV (h (m - 1))) = c at rh
  rw [chain_outW_self F.pChain F.pCard xV hl, bridge_outW F.qChain F.qCard h0 F.pqArc xV hl,
    bridge_outW F.hChain F.hCard h0 F.phArc xV hl] at rf
  rw [bridge_outW F.pChain F.pCard h0 F.qpArc xV hl, chain_outW_self F.qChain F.qCard xV hl,
    bridge_outW F.hChain F.hCard h0 F.qhArc xV hl] at rg
  rw [bridge_outW F.pChain F.pCard h0 F.hpArc xV hl, bridge_outW F.qChain F.qCard h0 F.hqArc xV hl,
    chain_outW_self F.hChain F.hCard xV hl] at rh
  have oW_g : realOutW E W xV (g (m - 1)) = realOutW E W xV (f (m - 1)) :=
    sum_congr rfl fun w hw => by rw [(F.outW (m - 1) hl w hw).1]
  have oW_h : realOutW E W xV (h (m - 1)) = realOutW E W xV (f (m - 1)) :=
    sum_congr rfl fun w hw => by rw [(F.outW (m - 1) hl w hw).1, (F.outW (m - 1) hl w hw).2]
  simp only [hnot, ↓reduceIte, zero_add, add_zero, oW_g, oW_h] at rf rg rh
  linarith

private lemma col_sum_petal_0 (F : ThreePetal q m E V P Q H W f g h) {πV : ℕ → ℝ} {c : ℝ}
    (hπ_col : ∀ u ∈ V, realCol q E V πV u = c) :
    (πV (f 0) + πV (g 0) + πV (h 0)) +
      2 * (q : ℝ) * (πV (f (m - 1)) + πV (g (m - 1)) + πV (h (m - 1))) +
      3 * (q : ℝ) * realInW E W πV (f 0) = 3 * c := by
  have hm := F.hm
  have h0 : 0 < m := by omega
  have cf := hπ_col (f 0) (F.subP (F.fMem h0))
  have cg := hπ_col (g 0) (F.subQ (F.gMem h0))
  have ch := hπ_col (h 0) (F.subH (F.hMem h0))
  rw [realCol, realInW, F.sum_V_split] at cf cg ch
  change πV (f 0) + (q : ℝ) * (realInW E P πV (f 0) + realInW E Q πV (f 0) +
    realInW E H πV (f 0) + realInW E W πV (f 0)) = c at cf
  change πV (g 0) + (q : ℝ) * (realInW E P πV (g 0) + realInW E Q πV (g 0) +
    realInW E H πV (g 0) + realInW E W πV (g 0)) = c at cg
  change πV (h 0) + (q : ℝ) * (realInW E P πV (h 0) + realInW E Q πV (h 0) +
    realInW E H πV (h 0) + realInW E W πV (h 0)) = c at ch
  rw [chain_inW_self F.pChain F.pCard πV h0, bridge_inW F.qChain F.qCard h0 F.qpArc πV h0,
    bridge_inW F.hChain F.hCard h0 F.hpArc πV h0] at cf
  rw [bridge_inW F.pChain F.pCard h0 F.pqArc πV h0, chain_inW_self F.qChain F.qCard πV h0,
    bridge_inW F.hChain F.hCard h0 F.hqArc πV h0] at cg
  rw [bridge_inW F.pChain F.pCard h0 F.phArc πV h0, bridge_inW F.qChain F.qCard h0 F.qhArc πV h0,
    chain_inW_self F.hChain F.hCard πV h0] at ch
  have iW_g : realInW E W πV (g 0) = realInW E W πV (f 0) :=
    sum_congr rfl fun w hw => by rw [(F.inW 0 h0 w hw).1]
  have iW_h : realInW E W πV (h 0) = realInW E W πV (f 0) :=
    sum_congr rfl fun w hw => by rw [(F.inW 0 h0 w hw).1, (F.inW 0 h0 w hw).2]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add, add_zero, iW_g, iW_h] at cf cg ch
  linarith

private lemma col_sum_petal_last (F : ThreePetal q m E V P Q H W f g h) {πV : ℕ → ℝ} {c : ℝ}
    (hπ_col : ∀ u ∈ V, realCol q E V πV u = c) :
    (πV (f (m - 1)) + πV (g (m - 1)) + πV (h (m - 1))) +
      (q : ℝ) * (πV (f (m - 2)) + πV (g (m - 2)) + πV (h (m - 2))) +
      3 * (q : ℝ) * realInW E W πV (f (m - 1)) = 3 * c := by
  have hm := F.hm
  have h0 : 0 < m := by omega
  have hl : m - 1 < m := by omega
  have hpos : 0 < m - 1 := by omega
  have hne0 : m - 1 ≠ 0 := by omega
  have hsub : m - 1 - 1 = m - 2 := by omega
  have cf := hπ_col (f (m - 1)) (F.subP (F.fMem hl))
  have cg := hπ_col (g (m - 1)) (F.subQ (F.gMem hl))
  have ch := hπ_col (h (m - 1)) (F.subH (F.hMem hl))
  rw [realCol, realInW, F.sum_V_split] at cf cg ch
  change πV (f (m - 1)) + (q : ℝ) * (realInW E P πV (f (m - 1)) + realInW E Q πV (f (m - 1)) +
    realInW E H πV (f (m - 1)) + realInW E W πV (f (m - 1))) = c at cf
  change πV (g (m - 1)) + (q : ℝ) * (realInW E P πV (g (m - 1)) + realInW E Q πV (g (m - 1)) +
    realInW E H πV (g (m - 1)) + realInW E W πV (g (m - 1))) = c at cg
  change πV (h (m - 1)) + (q : ℝ) * (realInW E P πV (h (m - 1)) + realInW E Q πV (h (m - 1)) +
    realInW E H πV (h (m - 1)) + realInW E W πV (h (m - 1))) = c at ch
  rw [chain_inW_self F.pChain F.pCard πV hl, bridge_inW F.qChain F.qCard h0 F.qpArc πV hl,
    bridge_inW F.hChain F.hCard h0 F.hpArc πV hl] at cf
  rw [bridge_inW F.pChain F.pCard h0 F.pqArc πV hl, chain_inW_self F.qChain F.qCard πV hl,
    bridge_inW F.hChain F.hCard h0 F.hqArc πV hl] at cg
  rw [bridge_inW F.pChain F.pCard h0 F.phArc πV hl, bridge_inW F.qChain F.qCard h0 F.qhArc πV hl,
    chain_inW_self F.hChain F.hCard πV hl] at ch
  have iW_g : realInW E W πV (g (m - 1)) = realInW E W πV (f (m - 1)) :=
    sum_congr rfl fun w hw => by rw [(F.inW (m - 1) hl w hw).1]
  have iW_h : realInW E W πV (h (m - 1)) = realInW E W πV (f (m - 1)) :=
    sum_congr rfl fun w hw => by rw [(F.inW (m - 1) hl w hw).1, (F.inW (m - 1) hl w hw).2]
  simp only [hpos, hne0, hsub, ↓reduceIte, zero_add, add_zero, iW_g, iW_h] at cf cg ch
  linarith

/-- **All-`q` No-Module / In-Uniform Kill (`q = 2 * m - 1`, `2 ≤ m`):**
no strict `c > 1` 3-petal flower with flat symmetric column dual `p` on `U₁` can simultaneously
have in-uniform `W`-parents across the petal (`∀ i < m, E w (f i) = E w (f 0)`) and
`outN_W(f 0) ⊆ outN_W(f (m - 1))`. In particular, **no 3-petal flower is a module**. -/
theorem three_petal_no_in_uniform_out_contained (F : ThreePetal q m E V P Q H W f g h)
    {p xV : ℕ → ℝ} {c : ℝ}
    (hp_sym : ∀ i < m, p (g i) = p (f i) ∧ p (h i) = p (f i))
    (hp_pos : ∀ u ∈ (P ∪ H) ∪ W, 0 < p u)
    (hp_mass : realMass ((P ∪ H) ∪ W) p = 1)
    (hp_col : ∀ u ∈ (P ∪ H) ∪ W, realCol q E ((P ∪ H) ∪ W) p u = 1)
    (hx_pos : ∀ u ∈ V, 0 < xV u)
    (hx_mass : realMass V xV = 1)
    (hx_row : ∀ u ∈ V, realRow q E V xV u = c)
    (hc : 1 < c)
    (hin_unif : ∀ i < m, ∀ w ∈ W, E w (f i) = E w (f 0))
    (hout_sub : ∀ w ∈ W, E (f 0) w = true → E (f (m - 1)) w = true) : False := by
  have hm := F.hm
  have hq3 : 3 ≤ q := by have := F.bal; omega
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  have hp_const : ∀ i < m, p (f i) = p (f 0) := by
    apply cyclic_eq_const_back hm (by omega : 2 ≤ q) (fun i => p (f i)) (1 - (q : ℝ) * realInW E W p (f 0))
    intro i hi
    have hU := hp_col (f i) (mem_union_left _ (mem_union_left _ (F.fMem hi)))
    rw [realCol, realInW, F.sum_U1_split] at hU
    change p (f i) + (q : ℝ) * (realInW E P p (f i) + realInW E H p (f i) + realInW E W p (f i)) = 1 at hU
    rw [chain_inW_self F.pChain F.pCard p hi, bridge_inW F.hChain F.hCard h0 F.hpArc p hi] at hU
    have hiW : realInW E W p (f i) = realInW E W p (f 0) :=
      sum_congr rfl fun w hw => by rw [hin_unif i hi w hw]
    rw [hiW] at hU
    by_cases hiz : i = 0
    · subst hiz
      simp only [lt_self_iff_false, ↓reduceIte, zero_add] at hU ⊢
      rw [(hp_sym (m - 1) (by omega)).2] at hU
      linarith
    · have hip : 0 < i := by omega
      simp only [hip, hiz, ↓reduceIte, add_zero] at hU ⊢
      linarith
  have hsur := F.three_petal_exact_primal_surplus hp_sym hp_mass hp_col hx_mass hx_row
  dsimp only at hsur
  let X : ℕ → ℝ := fun i => xV (f i) + xV (g i) + xV (h i)
  have hX_pos (i : ℕ) (hi : i < m) : 0 < X i :=
    add_pos (add_pos (hx_pos _ (F.subP (F.fMem hi))) (hx_pos _ (F.subQ (F.gMem hi))))
      (hx_pos _ (F.subH (F.hMem hi)))
  have hp0_pos : 0 < p (f 0) := hp_pos (f 0) (mem_union_left _ (mem_union_left _ (F.fMem h0)))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hterm1 : X 1 * (p (f 1) + (q : ℝ) * p (f 0)) ≤
      ∑ j ∈ (range m).erase 0, X j * (p (f j) + (q : ℝ) * p (f (j - 1))) := by
    have h1mem : 1 ∈ (range m).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr h1⟩
    have hnn : ∀ j ∈ (range m).erase 0, 0 ≤ X j * (p (f j) + (q : ℝ) * p (f (j - 1))) := by
      intro j hj
      have hjlt : j < m := mem_range.mp (mem_of_mem_erase hj)
      have hjp : 0 < p (f j) := hp_pos _ (mem_union_left _ (mem_union_left _ (F.fMem hjlt)))
      have hjm : 0 < p (f (j - 1)) := hp_pos _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
      exact mul_nonneg (hX_pos j hjlt).le (by nlinarith)
    simpa only [Nat.sub_self] using single_le_sum hnn h1mem
  rw [hp_const (m - 1) (by omega)] at hsur
  rw [hp_const 1 h1] at hterm1
  have hX_ineq : ((q : ℝ) + 1) * X 1 < ((q : ℝ) - 1) * X 0 := by
    change 3 * (c - 1) =
      X 0 * ((q : ℝ) * p (f 0) - p (f 0)) -
        ∑ j ∈ (range m).erase 0, X j * (p (f j) + (q : ℝ) * p (f (j - 1))) at hsur
    have hstrict : 0 < p (f 0) * (((q : ℝ) - 1) * X 0 - ((q : ℝ) + 1) * X 1) := by
      linarith
    nlinarith
  have hr0 := F.row_sum_petal_0 hx_row
  have hrl := F.row_sum_petal_last hx_row
  have hout_le : realOutW E W xV (f 0) ≤ realOutW E W xV (f (m - 1)) := by
    apply sum_le_sum
    intro w hw
    by_cases hfw : E (f 0) w = true
    · rw [ite_eq_left hfw, ite_eq_left (hout_sub w hw hfw)]
    · rw [ite_eq_right hfw]; split_ifs
      · exact (hx_pos w (F.subW hw)).le
      · exact le_rfl
  have hX_rec : (2 * (q : ℝ) - 1) * X 0 + X (m - 1) ≤ (q : ℝ) * X 1 := by
    change X 0 + (q : ℝ) * X 1 + 3 * (q : ℝ) * realOutW E W xV (f 0) = 3 * c at hr0
    change X (m - 1) + 2 * (q : ℝ) * X 0 + 3 * (q : ℝ) * realOutW E W xV (f (m - 1)) = 3 * c at hrl
    nlinarith
  have hX0_pos := hX_pos 0 h0
  have hXl_pos := hX_pos (m - 1) (by omega)
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hmul1 := mul_lt_mul_of_pos_left hX_ineq hq_pos
  have hmul2 := mul_le_mul_of_nonneg_left hX_rec (by linarith : (0 : ℝ) ≤ (q : ℝ) + 1)
  have hq_cmp : (q : ℝ) * ((q : ℝ) - 1) ≤ ((q : ℝ) + 1) * (2 * (q : ℝ) - 1) := by nlinarith
  have hq_X0 : (q : ℝ) * ((q : ℝ) - 1) * X 0 ≤ ((q : ℝ) + 1) * (2 * (q : ℝ) - 1) * X 0 :=
    mul_le_mul_of_nonneg_right hq_cmp hX0_pos.le
  have hq_Xl : 0 < ((q : ℝ) + 1) * X (m - 1) := mul_pos (by linarith) hXl_pos
  linarith

/-- **All-`q` Dual No-Module / Out-Uniform Kill (`q = 2 * m - 1`, `2 ≤ m`):**
no strict `c > 1` 3-petal flower with flat symmetric row dual `z` on `U₁` can simultaneously
have out-uniform `W`-heads across the petal (`∀ i < m, E (f i) w = E (f 0) w`) and
`inN_W(f (m - 1)) ⊆ inN_W(f 0)`. -/
theorem three_petal_no_out_uniform_in_contained (F : ThreePetal q m E V P Q H W f g h)
    {z πV : ℕ → ℝ} {c : ℝ}
    (hz_sym : ∀ i < m, z (g i) = z (f i) ∧ z (h i) = z (f i))
    (hz_pos : ∀ u ∈ (P ∪ H) ∪ W, 0 < z u)
    (hz_mass : realMass ((P ∪ H) ∪ W) z = 1)
    (hz_row : ∀ u ∈ (P ∪ H) ∪ W, realRow q E ((P ∪ H) ∪ W) z u = 1)
    (hπ_pos : ∀ u ∈ V, 0 < πV u)
    (hπ_mass : realMass V πV = 1)
    (hπ_col : ∀ u ∈ V, realCol q E V πV u = c)
    (hc : 1 < c)
    (hout_unif : ∀ i < m, ∀ w ∈ W, E (f i) w = E (f 0) w)
    (hin_sub : ∀ w ∈ W, E w (f (m - 1)) = true → E w (f 0) = true) : False := by
  have hm := F.hm
  have hq3 : 3 ≤ q := by have := F.bal; omega
  have h0 : 0 < m := by omega
  have hl : m - 1 < m := by omega
  have hlm2 : m - 2 < m - 1 := by omega
  have hz_const : ∀ i < m, z (f i) = z (f 0) := by
    apply cyclic_eq_const_fwd hm (by omega : 2 ≤ q) (fun i => z (f i)) (1 - (q : ℝ) * realOutW E W z (f 0))
    intro i hi
    have hU := hz_row (f i) (mem_union_left _ (mem_union_left _ (F.fMem hi)))
    rw [realRow, realOutW, F.sum_U1_split] at hU
    change z (f i) + (q : ℝ) * (realOutW E P z (f i) + realOutW E H z (f i) + realOutW E W z (f i)) = 1 at hU
    rw [chain_outW_self F.pChain F.pCard z hi, bridge_outW F.hChain F.hCard h0 F.phArc z hi] at hU
    have hoW : realOutW E W z (f i) = realOutW E W z (f 0) :=
      sum_congr rfl fun w hw => by rw [hout_unif i hi w hw]
    rw [hoW] at hU
    by_cases hlast : i = m - 1
    · subst hlast
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp only [hnot, ↓reduceIte, zero_add] at hU ⊢
      rw [(hz_sym 0 h0).2] at hU
      linarith
    · have hlt : i + 1 < m := by omega
      simp only [hlt, hlast, ↓reduceIte, add_zero] at hU ⊢
      linarith
  have hsur := F.three_petal_exact_dual_surplus hz_sym hz_mass hz_row hπ_mass hπ_col
  dsimp only at hsur
  let Psum : ℕ → ℝ := fun i => πV (f i) + πV (g i) + πV (h i)
  have hPsum_pos (i : ℕ) (hi : i < m) : 0 < Psum i :=
    add_pos (add_pos (hπ_pos _ (F.subP (F.fMem hi))) (hπ_pos _ (F.subQ (F.gMem hi))))
      (hπ_pos _ (F.subH (F.hMem hi)))
  have hz0_pos : 0 < z (f 0) := hz_pos (f 0) (mem_union_left _ (mem_union_left _ (F.fMem h0)))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hterm : Psum (m - 2) * (z (f (m - 2)) + (q : ℝ) * z (f (m - 1))) ≤
      ∑ j ∈ range (m - 1), Psum j * (z (f j) + (q : ℝ) * z (f (j + 1))) := by
    have hmem : m - 2 ∈ range (m - 1) := mem_range.mpr hlm2
    have hnn : ∀ j ∈ range (m - 1), 0 ≤ Psum j * (z (f j) + (q : ℝ) * z (f (j + 1))) := by
      intro j hj
      have hjlt : j < m - 1 := mem_range.mp hj
      have hzj : 0 < z (f j) := hz_pos _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
      have hzj1 : 0 < z (f (j + 1)) := hz_pos _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
      exact mul_nonneg (hPsum_pos j (by omega)).le (by nlinarith)
    have hadd : m - 2 + 1 = m - 1 := by omega
    simpa only [hadd] using single_le_sum hnn hmem
  rw [hz_const (m - 1) hl] at hsur
  rw [hz_const (m - 2) (by omega), hz_const (m - 1) hl] at hterm
  have hPsum_ineq : ((q : ℝ) + 1) * Psum (m - 2) < ((q : ℝ) - 1) * Psum (m - 1) := by
    change 3 * (c - 1) =
      Psum (m - 1) * ((q : ℝ) * z (f 0) - z (f 0)) -
        ∑ j ∈ range (m - 1), Psum j * (z (f j) + (q : ℝ) * z (f (j + 1))) at hsur
    have hstrict : 0 < z (f 0) * (((q : ℝ) - 1) * Psum (m - 1) - ((q : ℝ) + 1) * Psum (m - 2)) := by
      linarith
    nlinarith
  have hc0 := F.col_sum_petal_0 hπ_col
  have hcl := F.col_sum_petal_last hπ_col
  have hin_le : realInW E W πV (f (m - 1)) ≤ realInW E W πV (f 0) := by
    apply sum_le_sum
    intro w hw
    by_cases hwf : E w (f (m - 1)) = true
    · rw [ite_eq_left hwf, ite_eq_left (hin_sub w hw hwf)]
    · rw [ite_eq_right hwf]; split_ifs
      · exact (hπ_pos w (F.subW hw)).le
      · exact le_rfl
  have hPsum_rec : (2 * (q : ℝ) - 1) * Psum (m - 1) + Psum 0 ≤ (q : ℝ) * Psum (m - 2) := by
    change Psum 0 + 2 * (q : ℝ) * Psum (m - 1) + 3 * (q : ℝ) * realInW E W πV (f 0) = 3 * c at hc0
    change Psum (m - 1) + (q : ℝ) * Psum (m - 2) + 3 * (q : ℝ) * realInW E W πV (f (m - 1)) = 3 * c at hcl
    nlinarith
  have hPsum0_pos := hPsum_pos 0 h0
  have hPsuml_pos := hPsum_pos (m - 1) hl
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hmul1 := mul_lt_mul_of_pos_left hPsum_ineq hq_pos
  have hmul2 := mul_le_mul_of_nonneg_left hPsum_rec (by linarith : (0 : ℝ) ≤ (q : ℝ) + 1)
  have hq_cmp : (q : ℝ) * ((q : ℝ) - 1) ≤ ((q : ℝ) + 1) * (2 * (q : ℝ) - 1) := by nlinarith
  have hq_Psuml : (q : ℝ) * ((q : ℝ) - 1) * Psum (m - 1) ≤ ((q : ℝ) + 1) * (2 * (q : ℝ) - 1) * Psum (m - 1) :=
    mul_le_mul_of_nonneg_right hq_cmp hPsuml_pos.le
  have hq_Psum0 : 0 < ((q : ℝ) + 1) * Psum 0 := mul_pos (by linarith) hPsum0_pos
  linarith

/-! ### Section 3: `q = 3` Unconditional Non-Containment & Forced Asymmetric `Sat` Bridge -/

/-- **Unconditional `q = 3` (`m = 2`) Non-Containment:**
without ANY uniformity hypothesis on `W`, a strict `c > 1` 3-petal flower with flat symmetric
column dual `p` on `U₁` cannot have both `inN_W(f 1) ⊆ inN_W(f 0)` and `outN_W(f 0) ⊆ outN_W(f 1)`. -/
theorem three_petal_q3_asymmetry_forced (F : ThreePetal 3 2 E V P Q H W f g h)
    {p xV : ℕ → ℝ} {c : ℝ}
    (hp_sym : ∀ i < 2, p (g i) = p (f i) ∧ p (h i) = p (f i))
    (hp_pos : ∀ u ∈ (P ∪ H) ∪ W, 0 < p u)
    (hp_mass : realMass ((P ∪ H) ∪ W) p = 1)
    (hp_col : ∀ u ∈ (P ∪ H) ∪ W, realCol 3 E ((P ∪ H) ∪ W) p u = 1)
    (hx_pos : ∀ u ∈ V, 0 < xV u)
    (hx_mass : realMass V xV = 1)
    (hx_row : ∀ u ∈ V, realRow 3 E V xV u = c)
    (hc : 1 < c) :
    (∃ y ∈ W, E (f 0) y = true ∧ E (f 1) y = false) ∨
      (∃ z ∈ W, E z (f 1) = true ∧ E z (f 0) = false) := by
  by_contra! hboth
  obtain ⟨hout_sub, hin_sub⟩ := hboth
  have hout_imp : ∀ w ∈ W, E (f 0) w = true → E (f 1) w = true := by
    intro w hw h0
    cases h1 : E (f 1) w
    · exact False.elim (hout_sub w hw h0 h1)
    · rfl
  have hin_imp : ∀ w ∈ W, E w (f 1) = true → E w (f 0) = true := by
    intro w hw h1
    cases h0 : E w (f 0)
    · exact False.elim (hin_sub w hw h1 h0)
    · rfl
  have hU0 := hp_col (f 0) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
  have hU1 := hp_col (f 1) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
  rw [realCol, realInW, F.sum_U1_split] at hU0 hU1
  change p (f 0) + (3 : ℝ) * (realInW E P p (f 0) + realInW E H p (f 0) + realInW E W p (f 0)) = 1 at hU0
  change p (f 1) + (3 : ℝ) * (realInW E P p (f 1) + realInW E H p (f 1) + realInW E W p (f 1)) = 1 at hU1
  rw [chain_inW_self F.pChain F.pCard p (by omega : 0 < 2),
    bridge_inW F.hChain F.hCard (by omega : 0 < 2) F.hpArc p (by omega : 0 < 2)] at hU0
  rw [chain_inW_self F.pChain F.pCard p (by omega : 1 < 2),
    bridge_inW F.hChain F.hCard (by omega : 0 < 2) F.hpArc p (by omega : 1 < 2)] at hU1
  simp only [lt_self_iff_false, ↓reduceIte, zero_add, add_zero, show (0 : ℕ) < 1 by omega,
    show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, show (2 : ℕ) - 1 = 1 by omega] at hU0 hU1
  rw [(hp_sym 1 (by omega)).2] at hU0
  have hin_le : realInW E W p (f 1) ≤ realInW E W p (f 0) := by
    apply sum_le_sum
    intro w hw
    by_cases h1 : E w (f 1) = true
    · rw [ite_eq_left h1, ite_eq_left (hin_imp w hw h1)]
    · rw [ite_eq_right h1]; split_ifs
      · exact (hp_pos w (mem_union_right _ hw)).le
      · exact le_rfl
  have hp_le : p (f 1) ≤ p (f 0) := by linarith
  have hsur := F.three_petal_exact_primal_surplus hp_sym hp_mass hp_col hx_mass hx_row
  dsimp only at hsur
  have herase : (range 2).erase 0 = {1} := by decide
  rw [herase, sum_singleton] at hsur
  simp only [show (2 : ℕ) - 1 = 1 by omega, Nat.sub_self, Nat.cast_ofNat] at hsur
  let X0 : ℝ := xV (f 0) + xV (g 0) + xV (h 0)
  let X1 : ℝ := xV (f 1) + xV (g 1) + xV (h 1)
  have hX0_pos : 0 < X0 :=
    add_pos (add_pos (hx_pos _ (F.subP (F.fMem (by omega)))) (hx_pos _ (F.subQ (F.gMem (by omega)))))
      (hx_pos _ (F.subH (F.hMem (by omega))))
  have hX1_pos : 0 < X1 :=
    add_pos (add_pos (hx_pos _ (F.subP (F.fMem (by omega)))) (hx_pos _ (F.subQ (F.gMem (by omega)))))
      (hx_pos _ (F.subH (F.hMem (by omega))))
  have hp1_pos : 0 < p (f 1) := hp_pos (f 1) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
  have hX_ineq : 2 * X1 < X0 := by
    have : 3 * (c - 1) ≤ 2 * p (f 1) * (X0 - 2 * X1) := by
      change 3 * (c - 1) = X0 * (3 * p (f 1) - p (f 0)) - X1 * (p (f 1) + 3 * p (f 0)) at hsur
      nlinarith
    nlinarith
  have hr0 := F.row_sum_petal_0 hx_row
  have hrl := F.row_sum_petal_last hx_row
  simp only [show (2 : ℕ) - 1 = 1 by omega, Nat.cast_ofNat] at hr0 hrl
  have hout_le : realOutW E W xV (f 0) ≤ realOutW E W xV (f 1) := by
    apply sum_le_sum
    intro w hw
    by_cases h0 : E (f 0) w = true
    · rw [ite_eq_left h0, ite_eq_left (hout_imp w hw h0)]
    · rw [ite_eq_right h0]; split_ifs
      · exact (hx_pos w (F.subW hw)).le
      · exact le_rfl
  change X0 + 3 * X1 + 3 * 3 * realOutW E W xV (f 0) = 3 * c at hr0
  change X1 + 2 * 3 * X0 + 3 * 3 * realOutW E W xV (f 1) = 3 * c at hrl
  linarith

/-- Under `QFree E V 3` and `BRsub.Sat 3 E U₁`, every `u₀`-only exterior vertex `y ∈ W`
(`E (f 0) y = true ∧ E (f 1) y = false`) has an out-neighbor `z ∈ W` that is `v₁`-only
(`E z (f 1) = true ∧ E z (f 0) = false`). -/
theorem u0_only_forces_v1_only_bridge (F : ThreePetal 3 2 E V P Q H W f g h)
    (free : QFree E V 3) (sat : BRsub.Sat 3 E ((P ∪ H) ∪ W))
    {y : ℕ} (hy : y ∈ W) (hf0y : E (f 0) y = true) (hf1y : E (f 1) y = false) :
    ∃ z ∈ W, E y z = true ∧ E z (f 1) = true ∧ E z (f 0) = false := by
  have hf0P : f 0 ∈ P := F.fMem (by omega)
  have hf1P : f 1 ∈ P := F.fMem (by omega)
  have hg0Q : g 0 ∈ Q := F.gMem (by omega)
  have hyf1_false : E y (f 1) ≠ true := by
    intro hyf1
    have hf1g0 : E (f 1) (g 0) = true := (F.pqArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
    have hg0y : E (g 0) y = true := (F.outW 0 (by omega) y hy).1.symm.trans hf0y
    exact free (f 1) 3 (by decide) (by omega)
      (.step (F.subQ hg0Q) hf1g0 (.step (F.subW hy) hg0y (.step (F.subP hf1P) hyf1 (.refl _))))
  have hyU : y ∈ (P ∪ H) ∪ W := mem_union_right _ hy
  have hf1U : f 1 ∈ (P ∪ H) ∪ W := mem_union_left _ (mem_union_left _ hf1P)
  obtain ⟨_, k, hk, walk⟩ := mem_ball.mp (sat y hyU (f 1) hf1U (by simp [hf1y]))
  cases walk with
  | refl => exact (disjoint_left.mp F.disjPW hf1P hy).elim
  | @step _ z _ l hzU hyz tail =>
    cases tail with
    | refl => exact (hyf1_false hyz).elim
    | @step _ b _ m' _ hzb tail' =>
      cases tail' with
      | refl =>
        have hzW : z ∈ W := by
          rcases mem_union.mp hzU with hzPH | hzW
          · rcases mem_union.mp hzPH with hzP | hzH
            · obtain ⟨j, hj, rfl⟩ := F.pChain.index hzP
              rw [F.pCard] at hj
              have hj0 : j = 0 := by
                have heq := (F.pChain.edge j (F.pCard.symm ▸ hj) 1 (F.pCard.symm ▸ (by omega))).mp hzb
                omega
              subst hj0
              exact (free (f 0) 2 (by decide) (by omega)
                (.step (F.subW hy) hf0y (.step (F.subP hf0P) hyz (.refl _)))).elim
            · obtain ⟨j, hj, rfl⟩ := F.hChain.index hzH
              rw [F.hCard] at hj
              have hbad := ((F.hpArc j hj 1 (by omega)).mp hzb).2
              omega
          · exact hzW
        have hzf0 : E z (f 0) = false := by
          cases h0 : E z (f 0)
          · rfl
          · exact (free (f 0) 3 (by decide) (by omega)
              (.step (F.subW hy) hf0y (.step (F.subW hzW) hyz (.step (F.subP hf0P) h0 (.refl _))))).elim
        exact ⟨z, hzW, hyz, hzb, hzf0⟩
      | step _ _ _ => omega

/-- Exact dual: under `QFree E V 3` and `BRsub.Sat 3 E U₁`, every `v₁`-only exterior vertex `z ∈ W`
(`E z (f 1) = true ∧ E z (f 0) = false`) has an in-neighbor `y ∈ W` that is `u₀`-only
(`E (f 0) y = true ∧ E (f 1) y = false`). -/
theorem v1_only_forces_u0_only_bridge (F : ThreePetal 3 2 E V P Q H W f g h)
    (free : QFree E V 3) (sat : BRsub.Sat 3 E ((P ∪ H) ∪ W))
    {z : ℕ} (hz : z ∈ W) (hzf1 : E z (f 1) = true) (hzf0 : E z (f 0) = false) :
    ∃ y ∈ W, E y z = true ∧ E (f 0) y = true ∧ E (f 1) y = false := by
  have hf0P : f 0 ∈ P := F.fMem (by omega)
  have hf1P : f 1 ∈ P := F.fMem (by omega)
  have hg0Q : g 0 ∈ Q := F.gMem (by omega)
  have hf0z_false : E (f 0) z ≠ true := by
    intro hf0z
    have hf1g0 : E (f 1) (g 0) = true := (F.pqArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
    have hg0z : E (g 0) z = true := (F.outW 0 (by omega) z hz).1.symm.trans hf0z
    exact free (f 1) 3 (by decide) (by omega)
      (.step (F.subQ hg0Q) hf1g0 (.step (F.subW hz) hg0z (.step (F.subP hf1P) hzf1 (.refl _))))
  have hzU : z ∈ (P ∪ H) ∪ W := mem_union_right _ hz
  have hf0U : f 0 ∈ (P ∪ H) ∪ W := mem_union_left _ (mem_union_left _ hf0P)
  obtain ⟨_, k, hk, walk⟩ := mem_ball.mp (sat (f 0) hf0U z hzU (by simp [hzf0]))
  cases walk with
  | refl => exact (disjoint_left.mp F.disjPW hf0P hz).elim
  | @step _ y _ l hyU hf0y tail =>
    cases tail with
    | refl => exact (hf0z_false hf0y).elim
    | @step _ b _ m' _ hyb tail' =>
      cases tail' with
      | refl =>
        have hyW : y ∈ W := by
          rcases mem_union.mp hyU with hyPH | hyW
          · rcases mem_union.mp hyPH with hyP | hyH
            · obtain ⟨j, hj, rfl⟩ := F.pChain.index hyP
              rw [F.pCard] at hj
              have hj1 : j = 1 := by
                have heq := (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) j (F.pCard.symm ▸ hj)).mp hf0y
                omega
              subst hj1
              exact (free (f 1) 2 (by decide) (by omega)
                (.step (F.subW hz) hyb (.step (F.subP hf1P) hzf1 (.refl _)))).elim
            · obtain ⟨j, hj, rfl⟩ := F.hChain.index hyH
              rw [F.hCard] at hj
              have hbad := ((F.phArc 0 (by omega) j hj).mp hf0y).1
              omega
          · exact hyW
        have hf1y : E (f 1) y = false := by
          cases h1 : E (f 1) y
          · rfl
          · exact (free (f 1) 3 (by decide) (by omega)
              (.step (F.subW hyW) h1 (.step (F.subW hz) hyb (.step (F.subP hf1P) hzf1 (.refl _))))).elim
        exact ⟨y, hyW, hyb, hf0y, hf1y⟩
      | step _ _ _ => omega

/-- **Combined `q = 3` Forced Asymmetric Bridge Theorem:**
every strict `c > 1` `QFree 3` 3-petal flower with `BRsub.Sat 3 E U₁` and a flat symmetric
column dual `p` on `U₁` unconditionally contains an asymmetric exterior arc `y → z` inside `W`
with `E (f 0) y = true`, `E (f 1) y = false`, `E z (f 1) = true`, and `E z (f 0) = false`. -/
theorem three_petal_q3_forced_asymmetric_bridge (F : ThreePetal 3 2 E V P Q H W f g h)
    (free : QFree E V 3) (sat : BRsub.Sat 3 E ((P ∪ H) ∪ W))
    {p xV : ℕ → ℝ} {c : ℝ}
    (hp_sym : ∀ i < 2, p (g i) = p (f i) ∧ p (h i) = p (f i))
    (hp_pos : ∀ u ∈ (P ∪ H) ∪ W, 0 < p u)
    (hp_mass : realMass ((P ∪ H) ∪ W) p = 1)
    (hp_col : ∀ u ∈ (P ∪ H) ∪ W, realCol 3 E ((P ∪ H) ∪ W) p u = 1)
    (hx_pos : ∀ u ∈ V, 0 < xV u)
    (hx_mass : realMass V xV = 1)
    (hx_row : ∀ u ∈ V, realRow 3 E V xV u = c)
    (hc : 1 < c) :
    ∃ y ∈ W, ∃ z ∈ W, E y z = true ∧
      E (f 0) y = true ∧ E (f 1) y = false ∧
      E z (f 1) = true ∧ E z (f 0) = false := by
  rcases F.three_petal_q3_asymmetry_forced hp_sym hp_pos hp_mass hp_col hx_pos hx_mass hx_row hc with
    ⟨y, hy, hf0y, hf1y⟩ | ⟨z, hz, hzf1, hzf0⟩
  · obtain ⟨z, hz, hyz, hzf1, hzf0⟩ := F.u0_only_forces_v1_only_bridge free sat hy hf0y hf1y
    exact ⟨y, hy, z, hz, hyz, hf0y, hf1y, hzf1, hzf0⟩
  · obtain ⟨y, hy, hyz, hf0y, hf1y⟩ := F.v1_only_forces_u0_only_bridge free sat hz hzf1 hzf0
    exact ⟨y, hy, z, hz, hyz, hf0y, hf1y, hzf1, hzf0⟩

end ThreePetal

#print axioms ThreePetal.three_petal_exact_primal_surplus
#print axioms ThreePetal.three_petal_exact_dual_surplus
#print axioms ThreePetal.three_petal_no_in_uniform_out_contained
#print axioms ThreePetal.three_petal_no_out_uniform_in_contained
#print axioms ThreePetal.three_petal_q3_asymmetry_forced
#print axioms ThreePetal.u0_only_forces_v1_only_bridge
#print axioms ThreePetal.v1_only_forces_u0_only_bridge
#print axioms ThreePetal.three_petal_q3_forced_asymmetric_bridge

end LeanCH.BR.Closure.ThreePetalAsymmetry
