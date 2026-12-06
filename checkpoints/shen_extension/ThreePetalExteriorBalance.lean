import checkpoints.shen_extension.FlatPairedExcursion

/-!
# Three-Petal Exterior Balance & `W_in^{all}` Isolation (`ThreePetalExteriorBalance.lean`)

Complete, zero-`sorry`, zero-`native_decide`, `autoImplicit=false` Lean 4.35.0 proof draft
proving exact weighted balance laws and combinatorial isolation bounds on the 2-petal flat child
`U₁ = (P ∪ H) ∪ W` of a 3-petal flower (`2 * m = q + 1`) in Factor 2a.

## Main Results
1. `three_petal_exterior_primal_balance` (All-`q`, linear algebra):
   For any symmetric flat primal `x : ℕ → ℝ` on `U₁ = (P ∪ H) ∪ W` (`2 * m = q + 1`,
   `realMass U₁ x = 1`, `∀ i < m, realRow q E U₁ x (f i) = 1`),
   `∑ w ∈ W, ((q : ℝ) * ((inN E P w).card : ℝ) - (m : ℝ)) * x w = 0`.
2. `three_petal_exterior_dual_balance` (All-`q`, linear algebra):
   Dually, for any symmetric flat dual `p : ℕ → ℝ` on `U₁`,
   `∑ w ∈ W, ((q : ℝ) * ((outN E P w).card : ℝ) - (m : ℝ)) * p w = 0`.
3. `all_entry_avoids_exit_walk` & `all_exit_avoids_entry_walk` (All-`q`, pure `QFree q`):
   Any vertex `w ∈ W` receiving from all `m` petal indices (`∀ i < m, E (f i) w = true`) has
   **no** walk in `W` of length `d ≤ q - 2` to any exit vertex `u ∈ W` (`∃ j < m, E u (f j) = true`)
   — in particular `E w u = false` and no minimum-length (`m - 1` steps in `W`) excursion exists.
   Dually, any `u ∈ W` sending to all `m` petal indices receives no walk in `W` of length `≤ q - 2`
   from any entry vertex `w ∈ W`.
4. `q3_regular_k_le_3_impossible` (`q = 3, m = 2`, `1 ≤ k ≤ 3`):
   For `|W| = 3 * k` (`1 ≤ k ≤ 3`), no `QFree 3` 2-petal child `U₁ = (P ∪ H) ∪ W` can have
   minimum out-degree and in-degree `≥ k + 1` (ruling out `(k + 1)`-regular flat children
   for `w₀ ∈ {3, 6, 9}`, i.e., `|U₁| ∈ {7, 10, 13}`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.ThreePetalExteriorBalance

open Finset BRq2 BRq3 BR45 WeightedSD FlatExchangeChain

/-- A 2-petal flat child `U₁ = (P ∪ H) ∪ W` of a balanced 3-petal flower (`2 * m = q + 1`). -/
structure TwoPetalChild (q m : ℕ) (E : CH.Digraph) (P H W : Finset ℕ) (f h : ℕ → ℕ) : Prop where
  hm : 2 ≤ m
  bal : 2 * m = q + 1
  disjPH : Disjoint P H
  disjPW : Disjoint P W
  disjHW : Disjoint H W
  pChain : Chain E P f
  hChain : Chain E H h
  pCard : P.card = m
  hCard : H.card = m
  phArc : ∀ i < m, ∀ j < m, E (f i) (h j) = true ↔ i = m - 1 ∧ j = 0
  hpArc : ∀ i < m, ∀ j < m, E (h i) (f j) = true ↔ i = m - 1 ∧ j = 0
  outW : ∀ i < m, ∀ w ∈ W, E (f i) w = E (h i) w
  inW : ∀ i < m, ∀ w ∈ W, E w (f i) = E w (h i)

namespace TwoPetalChild

variable {q m : ℕ} {E : CH.Digraph} {P H W : Finset ℕ} {f h : ℕ → ℕ}

def U₁ (P H W : Finset ℕ) : Finset ℕ := (P ∪ H) ∪ W

lemma subP (_C : TwoPetalChild q m E P H W f h) : P ⊆ U₁ P H W :=
  subset_union_left.trans subset_union_left

lemma subH (_C : TwoPetalChild q m E P H W f h) : H ⊆ U₁ P H W :=
  subset_union_right.trans subset_union_left

lemma subW (_C : TwoPetalChild q m E P H W f h) : W ⊆ U₁ P H W :=
  subset_union_right

lemma fMem (C : TwoPetalChild q m E P H W f h) {i : ℕ} (hi : i < m) : f i ∈ P :=
  C.pChain.mem (C.pCard.symm ▸ hi)

lemma hMem (C : TwoPetalChild q m E P H W f h) {i : ℕ} (hi : i < m) : h i ∈ H :=
  C.hChain.mem (C.hCard.symm ▸ hi)

private lemma sum_petal {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m)
    (φ : ℕ → ℝ) : ∑ u ∈ L, φ u = ∑ i ∈ range m, φ (fn i) := by
  conv_lhs => rw [← hc.span, sum_image hc.injective, hcard]

private lemma realMass_U1 (C : TwoPetalChild q m E P H W f h) (z : ℕ → ℝ) :
    realMass (U₁ P H W) z = realMass P z + realMass H z + realMass W z := by
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨C.disjPW, C.disjHW⟩
  simp only [U₁, realMass, sum_union dPHW, sum_union C.disjPH]

private lemma realOutW_U1 (C : TwoPetalChild q m E P H W f h) (z : ℕ → ℝ) (u : ℕ) :
    realOutW E (U₁ P H W) z u = realOutW E P z u + realOutW E H z u + realOutW E W z u := by
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨C.disjPW, C.disjHW⟩
  simp only [U₁, realOutW, sum_union dPHW, sum_union C.disjPH]

private lemma realInW_U1 (C : TwoPetalChild q m E P H W f h) (z : ℕ → ℝ) (u : ℕ) :
    realInW E (U₁ P H W) z u = realInW E P z u + realInW E H z u + realInW E W z u := by
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨C.disjPW, C.disjHW⟩
  simp only [U₁, realInW, sum_union dPHW, sum_union C.disjPH]

private lemma outW_P_plus_H (C : TwoPetalChild q m E P H W f h) (x : ℕ → ℝ)
    (hsym : ∀ i < m, x (h i) = x (f i)) {i : ℕ} (hi : i < m) :
    realOutW E P x (f i) + realOutW E H x (f i) =
      if i + 1 < m then x (f (i + 1)) else x (f 0) := by
  have hm := C.hm
  have hP : realOutW E P x (f i) = if i + 1 < m then x (f (i + 1)) else 0 := by
    rw [realOutW, sum_petal C.pChain C.pCard]
    split_ifs with hlt
    · rw [sum_eq_single (i + 1)]
      · have hed : E (f i) (f (i + 1)) = true :=
          (C.pChain.edge i (C.pCard.symm ▸ hi) (i + 1) (C.pCard.symm ▸ hlt)).mpr rfl
        simp [hed]
      · intro j hj hne
        have hj' : j < m := mem_range.mp hj
        have hfalse : E (f i) (f j) ≠ true := fun he =>
          hne ((C.pChain.edge i (C.pCard.symm ▸ hi) j (C.pCard.symm ▸ hj')).mp he)
        simp [hfalse]
      · intro hnot; exact (hnot (mem_range.mpr hlt)).elim
    · apply sum_eq_zero
      intro j hj
      have hj' : j < m := mem_range.mp hj
      have hfalse : E (f i) (f j) ≠ true := fun he => by
        have := (C.pChain.edge i (C.pCard.symm ▸ hi) j (C.pCard.symm ▸ hj')).mp he
        omega
      simp [hfalse]
  have hH : realOutW E H x (f i) = if i + 1 < m then 0 else x (f 0) := by
    rw [realOutW, sum_petal C.hChain C.hCard]
    split_ifs with hlt
    · apply sum_eq_zero
      intro j hj
      have hj' : j < m := mem_range.mp hj
      have hfalse : E (f i) (h j) ≠ true := fun he => by
        have := (C.phArc i hi j hj').mp he
        omega
      simp [hfalse]
    · have him : i = m - 1 := by omega
      rw [sum_eq_single 0]
      · have hed : E (f i) (h 0) = true := (C.phArc i hi 0 (by omega)).mpr ⟨him, rfl⟩
        simp [hed, hsym 0 (by omega)]
      · intro j hj hne
        have hj' : j < m := mem_range.mp hj
        have hfalse : E (f i) (h j) ≠ true := fun he =>
          hne ((C.phArc i hi j hj').mp he).2
        simp [hfalse]
      · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
  rw [hP, hH]
  split_ifs <;> ring

private lemma inW_P_plus_H (C : TwoPetalChild q m E P H W f h) (p : ℕ → ℝ)
    (hsym : ∀ i < m, p (h i) = p (f i)) {i : ℕ} (hi : i < m) :
    realInW E P p (f i) + realInW E H p (f i) =
      if i = 0 then p (f (m - 1)) else p (f (i - 1)) := by
  have hm := C.hm
  have hP : realInW E P p (f i) = if i = 0 then 0 else p (f (i - 1)) := by
    rw [realInW, sum_petal C.pChain C.pCard]
    split_ifs with h0
    · apply sum_eq_zero
      intro j hj
      have hj' : j < m := mem_range.mp hj
      have hfalse : E (f j) (f i) ≠ true := fun he => by
        have := (C.pChain.edge j (C.pCard.symm ▸ hj') i (C.pCard.symm ▸ hi)).mp he
        omega
      simp [hfalse]
    · rw [sum_eq_single (i - 1)]
      · have hed : E (f (i - 1)) (f i) = true :=
          (C.pChain.edge (i - 1) (C.pCard.symm ▸ (by omega)) i (C.pCard.symm ▸ hi)).mpr (by omega)
        simp [hed]
      · intro j hj hne
        have hj' : j < m := mem_range.mp hj
        have hfalse : E (f j) (f i) ≠ true := fun he => by
          have := (C.pChain.edge j (C.pCard.symm ▸ hj') i (C.pCard.symm ▸ hi)).mp he
          omega
        simp [hfalse]
      · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
  have hH : realInW E H p (f i) = if i = 0 then p (f (m - 1)) else 0 := by
    rw [realInW, sum_petal C.hChain C.hCard]
    split_ifs with h0
    · rw [sum_eq_single (m - 1)]
      · have hed : E (h (m - 1)) (f i) = true := (C.hpArc (m - 1) (by omega) i hi).mpr ⟨rfl, h0⟩
        simp [hed, hsym (m - 1) (by omega)]
      · intro j hj hne
        have hj' : j < m := mem_range.mp hj
        have hfalse : E (h j) (f i) ≠ true := fun he =>
          hne ((C.hpArc j hj' i hi).mp he).1
        simp [hfalse]
      · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
    · apply sum_eq_zero
      intro j hj
      have hj' : j < m := mem_range.mp hj
      have hfalse : E (h j) (f i) ≠ true := fun he =>
        h0 ((C.hpArc j hj' i hi).mp he).2
      simp [hfalse]
  rw [hP, hH]
  split_ifs <;> ring

private lemma sum_cyc_next (hm : 2 ≤ m) (φ : ℕ → ℝ) :
    (∑ i ∈ range m, if i + 1 < m then φ (i + 1) else φ 0) = ∑ i ∈ range m, φ i := by
  have hm1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm1, sum_range_succ]
  simp only [lt_irrefl, ↓reduceIte]
  have hpref : (∑ i ∈ range (m - 1), if i + 1 < m - 1 + 1 then φ (i + 1) else φ 0) =
      ∑ i ∈ range (m - 1), φ (i + 1) := by
    apply sum_congr rfl
    intro i hi
    have hi' : i < m - 1 := mem_range.mp hi
    simp [show i + 1 < m - 1 + 1 by omega]
  rw [hpref]
  conv_rhs => rw [hm1, sum_range_succ']

private lemma sum_cyc_prev (hm : 2 ≤ m) (φ : ℕ → ℝ) :
    (∑ i ∈ range m, if i = 0 then φ (m - 1) else φ (i - 1)) = ∑ i ∈ range m, φ i := by
  have hm1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm1, sum_range_succ']
  simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  conv_rhs => rw [hm1, sum_range_succ]

/-! ### 1. Exact All-`q` Weighted Exterior Balance Identities -/

/-- **All-`q` Primal Exterior Balance Law:**
Summing the `m` flat petal rows `realRow q E U₁ x (f i) = 1` on `U₁ = (P ∪ H) ∪ W` (`2 * m = q + 1`)
cancels the petal mass `2 * realMass P x = 1 - realMass W x` identically, yielding
`∑ w ∈ W, ((q : ℝ) * (inN E P w).card - m) * x w = 0`. -/
theorem three_petal_exterior_primal_balance (C : TwoPetalChild q m E P H W f h)
    {x : ℕ → ℝ} (hmass : realMass (U₁ P H W) x = 1)
    (hsym : ∀ i < m, x (h i) = x (f i))
    (hrows : ∀ i < m, realRow q E (U₁ P H W) x (f i) = 1) :
    ∑ w ∈ W, ((q : ℝ) * ((inN E P w).card : ℝ) - (m : ℝ)) * x w = 0 := by
  have hsum_rows : (∑ i ∈ range m, realRow q E (U₁ P H W) x (f i)) = (m : ℝ) := by
    calc ∑ i ∈ range m, realRow q E (U₁ P H W) x (f i)
        = ∑ _i ∈ range m, (1 : ℝ) := sum_congr rfl fun i hi => hrows i (mem_range.mp hi)
      _ = (m : ℝ) := by simp
  have hexpand : (∑ i ∈ range m, realRow q E (U₁ P H W) x (f i)) =
      ((q : ℝ) + 1) * realMass P x +
        (q : ℝ) * ∑ w ∈ W, ((inN E P w).card : ℝ) * x w := by
    have hstep : ∀ i ∈ range m,
        realRow q E (U₁ P H W) x (f i) =
          x (f i) + (q : ℝ) * (if i + 1 < m then x (f (i + 1)) else x (f 0)) +
            (q : ℝ) * realOutW E W x (f i) := by
      intro i hi
      have hi' : i < m := mem_range.mp hi
      unfold realRow
      rw [C.realOutW_U1 x (f i), C.outW_P_plus_H x hsym hi']
      ring
    rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    rw [sum_cyc_next C.hm (fun i => x (f i))]
    have hPmass : ∑ i ∈ range m, x (f i) = realMass P x := (sum_petal C.pChain C.pCard x).symm
    have hswap : (∑ i ∈ range m, realOutW E W x (f i)) =
        ∑ w ∈ W, ((inN E P w).card : ℝ) * x w := by
      calc ∑ i ∈ range m, realOutW E W x (f i)
          = ∑ u ∈ P, realOutW E W x u := (sum_petal C.pChain C.pCard (fun u => realOutW E W x u)).symm
        _ = ∑ u ∈ P, ∑ w ∈ W, if E u w = true then x w else 0 := rfl
        _ = ∑ w ∈ W, ∑ u ∈ P, if E u w = true then x w else 0 := sum_comm
        _ = ∑ w ∈ W, ((inN E P w).card : ℝ) * x w := by
            apply sum_congr rfl
            intro w _
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            congr 1
    rw [hPmass, hswap]
    ring
  have hHmass : realMass H x = realMass P x := by
    rw [realMass, realMass, sum_petal C.hChain C.hCard, sum_petal C.pChain C.pCard]
    exact sum_congr rfl fun i hi => hsym i (mem_range.mp hi)
  have htot : 2 * realMass P x + realMass W x = 1 := by
    have := C.realMass_U1 x
    rw [hmass, hHmass] at this
    linarith
  have hbalR : (q : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast C.bal.symm
  have hbal_eq : (q : ℝ) * (∑ w ∈ W, ((inN E P w).card : ℝ) * x w) - (m : ℝ) * realMass W x = 0 := by
    rw [hsum_rows, hbalR] at hexpand
    have hm_tot : 2 * (m : ℝ) * realMass P x + (m : ℝ) * realMass W x = (m : ℝ) := by
      linear_combination (m : ℝ) * htot
    linarith
  have hrewrite : ∑ w ∈ W, ((q : ℝ) * ((inN E P w).card : ℝ) - (m : ℝ)) * x w =
      (q : ℝ) * (∑ w ∈ W, ((inN E P w).card : ℝ) * x w) - (m : ℝ) * realMass W x := by
    rw [realMass, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    ring
  rw [hrewrite, hbal_eq]

/-- **All-`q` Dual Exterior Balance Law:**
Summing the `m` flat petal columns `realCol q E U₁ p (f i) = 1` on `U₁ = (P ∪ H) ∪ W` (`2 * m = q + 1`)
yields `∑ w ∈ W, ((q : ℝ) * (outN E P w).card - m) * p w = 0`. -/
theorem three_petal_exterior_dual_balance (C : TwoPetalChild q m E P H W f h)
    {p : ℕ → ℝ} (hmass : realMass (U₁ P H W) p = 1)
    (hsym : ∀ i < m, p (h i) = p (f i))
    (hcols : ∀ i < m, realCol q E (U₁ P H W) p (f i) = 1) :
    ∑ w ∈ W, ((q : ℝ) * ((outN E P w).card : ℝ) - (m : ℝ)) * p w = 0 := by
  have hsum_cols : (∑ i ∈ range m, realCol q E (U₁ P H W) p (f i)) = (m : ℝ) := by
    calc ∑ i ∈ range m, realCol q E (U₁ P H W) p (f i)
        = ∑ _i ∈ range m, (1 : ℝ) := sum_congr rfl fun i hi => hcols i (mem_range.mp hi)
      _ = (m : ℝ) := by simp
  have hexpand : (∑ i ∈ range m, realCol q E (U₁ P H W) p (f i)) =
      ((q : ℝ) + 1) * realMass P p +
        (q : ℝ) * ∑ w ∈ W, ((outN E P w).card : ℝ) * p w := by
    have hstep : ∀ i ∈ range m,
        realCol q E (U₁ P H W) p (f i) =
          p (f i) + (q : ℝ) * (if i = 0 then p (f (m - 1)) else p (f (i - 1))) +
            (q : ℝ) * realInW E W p (f i) := by
      intro i hi
      have hi' : i < m := mem_range.mp hi
      unfold realCol
      rw [C.realInW_U1 p (f i), C.inW_P_plus_H p hsym hi']
      ring
    rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    rw [sum_cyc_prev C.hm (fun i => p (f i))]
    have hPmass : ∑ i ∈ range m, p (f i) = realMass P p := (sum_petal C.pChain C.pCard p).symm
    have hswap : (∑ i ∈ range m, realInW E W p (f i)) =
        ∑ w ∈ W, ((outN E P w).card : ℝ) * p w := by
      calc ∑ i ∈ range m, realInW E W p (f i)
          = ∑ u ∈ P, realInW E W p u := (sum_petal C.pChain C.pCard (fun u => realInW E W p u)).symm
        _ = ∑ u ∈ P, ∑ w ∈ W, if E w u = true then p w else 0 := rfl
        _ = ∑ w ∈ W, ∑ u ∈ P, if E w u = true then p w else 0 := sum_comm
        _ = ∑ w ∈ W, ((outN E P w).card : ℝ) * p w := by
            apply sum_congr rfl
            intro w _
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            congr 1
    rw [hPmass, hswap]
    ring
  have hHmass : realMass H p = realMass P p := by
    rw [realMass, realMass, sum_petal C.hChain C.hCard, sum_petal C.pChain C.pCard]
    exact sum_congr rfl fun i hi => hsym i (mem_range.mp hi)
  have htot : 2 * realMass P p + realMass W p = 1 := by
    have := C.realMass_U1 p
    rw [hmass, hHmass] at this
    linarith
  have hbalR : (q : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast C.bal.symm
  have hbal_eq : (q : ℝ) * (∑ w ∈ W, ((outN E P w).card : ℝ) * p w) - (m : ℝ) * realMass W p = 0 := by
    rw [hsum_cols, hbalR] at hexpand
    have hm_tot : 2 * (m : ℝ) * realMass P p + (m : ℝ) * realMass W p = (m : ℝ) := by
      linear_combination (m : ℝ) * htot
    linarith
  have hrewrite : ∑ w ∈ W, ((q : ℝ) * ((outN E P w).card : ℝ) - (m : ℝ)) * p w =
      (q : ℝ) * (∑ w ∈ W, ((outN E P w).card : ℝ) * p w) - (m : ℝ) * realMass W p := by
    rw [realMass, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    ring
  rw [hrewrite, hbal_eq]

/-! ### 2. All-`q` Isolation of Full-Entry (`W_in^{all}`) and Full-Exit (`W_out^{all}`) Vertices -/

/-- Any exterior vertex `w ∈ W` receiving arcs from every petal index `f 0, …, f (m - 1)`
cannot reach any exit vertex `u ∈ W` (`∃ j < m, E u (f j) = true`) by any walk in `W` of
length `d ≤ q - 2` (in particular `w ≠ u`, `E w u = false`, and no minimum-length `(m - 1)`-step
excursion exists). -/
theorem all_entry_avoids_exit_walk (C : TwoPetalChild q m E P H W f h)
    (free : QFree E (U₁ P H W) q)
    {w u d : ℕ} (hw : w ∈ W) (hd : d + 2 ≤ q)
    (hall : ∀ i < m, E (f i) w = true)
    (hexit : ∃ j < m, E u (f j) = true) :
    ¬ Walk E W w u d := by
  intro walk
  obtain ⟨j, hj, huf⟩ := hexit
  have hfw : E (f j) w = true := hall j hj
  have cyc : Walk E (U₁ P H W) (f j) (f j) (d + 2) := by
    have w1 : Walk E (U₁ P H W) w (f j) (d + 1) :=
      (walk.mono C.subW).snoc (C.subP (C.fMem hj)) huf
    have w2 : Walk E (U₁ P H W) (f j) (f j) (d + 1 + 1) :=
      Walk.step (C.subW hw) hfw w1
    simpa only [Nat.add_assoc] using w2
  exact free (f j) (d + 2) (by omega) hd cyc

/-- Dual isolation: any exterior vertex `u ∈ W` sending arcs to every petal index `f 0, …, f (m - 1)`
cannot be reached by any walk in `W` of length `d ≤ q - 2` from any entry vertex `w ∈ W`. -/
theorem all_exit_avoids_entry_walk (C : TwoPetalChild q m E P H W f h)
    (free : QFree E (U₁ P H W) q)
    {w u d : ℕ} (hw : w ∈ W) (hd : d + 2 ≤ q)
    (hentry : ∃ i < m, E (f i) w = true)
    (hall : ∀ j < m, E u (f j) = true) :
    ¬ Walk E W w u d := by
  intro walk
  obtain ⟨i, hi, hfw⟩ := hentry
  have huf : E u (f i) = true := hall i hi
  have cyc : Walk E (U₁ P H W) (f i) (f i) (d + 2) := by
    have w1 : Walk E (U₁ P H W) w (f i) (d + 1) :=
      (walk.mono C.subW).snoc (C.subP (C.fMem hi)) huf
    have w2 : Walk E (U₁ P H W) (f i) (f i) (d + 1 + 1) :=
      Walk.step (C.subW hw) hfw w1
    simpa only [Nat.add_assoc] using w2
  exact free (f i) (d + 2) (by omega) hd cyc

/-! ### 3. Impossibility of `(k + 1)`-Min-Degree Flat Children at `q = 3`, `k ∈ {1, 2, 3}` -/

private lemma digon_free_min_outdeg {q : ℕ} (hq : 2 ≤ q) {E : CH.Digraph} {V S : Finset ℕ}
    (free : QFree E V q) (hSV : S ⊆ V) (hne : S.Nonempty) :
    ∃ w ∈ S, 2 * (outN E S w).card + 1 ≤ S.card := by
  classical
  have hsum : 2 * (∑ w ∈ S, (outN E S w).card) ≤ S.card * (S.card - 1) := by
    have hpair : ∑ w ∈ S, (outN E S w).card + ∑ w ∈ S, (inN E S w).card =
        ∑ w ∈ S, (S.filter (fun u => E w u = true ∨ E u w = true)).card := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro w hw
      have hdisj : Disjoint (outN E S w) (inN E S w) := by
        rw [disjoint_left]
        intro u huo hui
        have h1 := (mem_outN.mp huo).2
        have h2 := (mem_inN.mp hui).2
        have cyc : Walk E V w w 2 :=
          Walk.step (hSV (mem_outN.mp huo).1) h1 (Walk.step (hSV hw) h2 (.refl _))
        exact free w 2 (by omega) hq cyc
      rw [← card_union_of_disjoint hdisj]
      congr 1
      ext u
      simp [mem_union, mem_outN, mem_inN, mem_filter]
      tauto
    have hsame : ∑ w ∈ S, (inN E S w).card = ∑ w ∈ S, (outN E S w).card := by
      have h1 : ∀ w ∈ S, (inN E S w).card = ∑ u ∈ S, if E u w = true then 1 else 0 := by
        intro w _; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
      have h2 : ∀ w ∈ S, (outN E S w).card = ∑ u ∈ S, if E w u = true then 1 else 0 := by
        intro w _; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
      rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2]
    have hle : ∑ w ∈ S, (S.filter (fun u => E w u = true ∨ E u w = true)).card ≤
        ∑ _w ∈ S, (S.card - 1) := by
      apply sum_le_sum
      intro w hw
      have hsub : S.filter (fun u => E w u = true ∨ E u w = true) ⊆ S.erase w := by
        intro u hu
        obtain ⟨huS, hor⟩ := mem_filter.mp hu
        refine mem_erase.mpr ⟨?_, huS⟩
        intro heq; subst heq
        rcases hor with hself | hself
        · exact free u 1 (by omega) (by omega) (Walk.step (hSV huS) hself (.refl _))
        · exact free u 1 (by omega) (by omega) (Walk.step (hSV huS) hself (.refl _))
      have hc := card_le_card hsub
      rwa [card_erase_of_mem hw] at hc
    simp only [sum_const, smul_eq_mul] at hle
    omega
  obtain ⟨w, hw, hmin⟩ := S.exists_min_image (fun v => (outN E S v).card) hne
  have hmul : S.card * (outN E S w).card ≤ ∑ v ∈ S, (outN E S v).card := by
    calc S.card * (outN E S w).card
        = ∑ _v ∈ S, (outN E S w).card := by simp [sum_const]
      _ ≤ ∑ v ∈ S, (outN E S v).card := sum_le_sum fun v hv => hmin v hv
  have hpos : 0 < S.card := card_pos.mpr hne
  have hmul2 : S.card * (2 * (outN E S w).card) ≤ S.card * (S.card - 1) := by nlinarith
  have hle1 : 2 * (outN E S w).card ≤ S.card - 1 := Nat.le_of_mul_le_mul_left hmul2 hpos
  exact ⟨w, hw, by omega⟩

private lemma digon_free_min_indeg {q : ℕ} (hq : 2 ≤ q) {E : CH.Digraph} {V S : Finset ℕ}
    (free : QFree E V q) (hSV : S ⊆ V) (hne : S.Nonempty) :
    ∃ u ∈ S, 2 * (inN E S u).card + 1 ≤ S.card := by
  have h := digon_free_min_outdeg hq free.reverse hSV hne
  obtain ⟨u, hu, hle⟩ := h
  refine ⟨u, hu, ?_⟩
  have heq : outN (fun i j => E j i) S u = inN E S u := by ext v; simp [mem_outN, mem_inN]
  rwa [heq] at hle

/-- **No `(k + 1)`-Min-Degree 2-Petal Child for `q = 3`, `k ∈ {1, 2, 3}` (`|W| = 3 * k`):**
On `U₁ = (P ∪ H) ∪ W` (`q = 3, m = 2, |U₁| = 3 * k + 4`), requiring `min(d⁺, d⁻) ≥ k + 1`
forces `|W_in^{both}| + |W_out^{both}| ≥ k + |W_mid|`. Combining `all_entry_avoids_exit_walk`
with digon-free average degree (and `exists_sink` when `|W_in^{both}| = 3`) rules out `k = 1, 2, 3`. -/
theorem q3_regular_k_le_3_impossible (C : TwoPetalChild 3 2 E P H W f h)
    (free : QFree E (U₁ P H W) 3)
    (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hWcard : W.card = 3 * k)
    (h_te : ∀ w ∈ W, ¬ ((E (f 0) w = true ∨ E (f 1) w = true) ∧
      (E w (f 0) = true ∨ E w (f 1) = true)))
    (hout : ∀ v ∈ U₁ P H W, k + 1 ≤ (outN E (U₁ P H W) v).card)
    (hin : ∀ v ∈ U₁ P H W, k + 1 ≤ (inN E (U₁ P H W) v).card) : False := by
  classical
  have hpCard := C.pCard
  have hhCard := C.hCard
  let Win0 := W.filter (fun w => E (f 0) w = true ∧ E (f 1) w = false)
  let Win1 := W.filter (fun w => E (f 0) w = false ∧ E (f 1) w = true)
  let WinB := W.filter (fun w => E (f 0) w = true ∧ E (f 1) w = true)
  let Wout0 := W.filter (fun w => E w (f 0) = true ∧ E w (f 1) = false)
  let Wout1 := W.filter (fun w => E w (f 0) = false ∧ E w (f 1) = true)
  let WoutB := W.filter (fun w => E w (f 0) = true ∧ E w (f 1) = true)
  let Wmid := W.filter (fun w => E (f 0) w = false ∧ E (f 1) w = false ∧
    E w (f 0) = false ∧ E w (f 1) = false)
  let Win := W.filter (fun w => E (f 0) w = true ∨ E (f 1) w = true)
  let Wout := W.filter (fun w => E w (f 0) = true ∨ E w (f 1) = true)
  -- Partition accounting on W:
  have hWin_split : Win.card = Win0.card + Win1.card + WinB.card := by
    have d01 : Disjoint Win0 Win1 := disjoint_left.mpr fun w h0 h1 => by
      have a := (mem_filter.mp h0).2.1; have b := (mem_filter.mp h1).2.1; rw [a] at b; exact Bool.noConfusion b
    have d01B : Disjoint (Win0 ∪ Win1) WinB := disjoint_left.mpr fun w h01 hB => by
      have b := (mem_filter.mp hB).2
      rcases mem_union.mp h01 with h0 | h1
      · have a := (mem_filter.mp h0).2.2; rw [b.2] at a; exact Bool.noConfusion a
      · have a := (mem_filter.mp h1).2.1; rw [b.1] at a; exact Bool.noConfusion a
    have heq : Win = (Win0 ∪ Win1) ∪ WinB := by
      ext w; simp only [Win, Win0, Win1, WinB, mem_union, mem_filter]
      cases E (f 0) w <;> cases E (f 1) w <;> simp
    rw [heq, card_union_of_disjoint d01B, card_union_of_disjoint d01]
  have hWout_split : Wout.card = Wout0.card + Wout1.card + WoutB.card := by
    have d01 : Disjoint Wout0 Wout1 := disjoint_left.mpr fun w h0 h1 => by
      have a := (mem_filter.mp h0).2.1; have b := (mem_filter.mp h1).2.1; rw [a] at b; exact Bool.noConfusion b
    have d01B : Disjoint (Wout0 ∪ Wout1) WoutB := disjoint_left.mpr fun w h01 hB => by
      have b := (mem_filter.mp hB).2
      rcases mem_union.mp h01 with h0 | h1
      · have a := (mem_filter.mp h0).2.2; rw [b.2] at a; exact Bool.noConfusion a
      · have a := (mem_filter.mp h1).2.1; rw [b.1] at a; exact Bool.noConfusion a
    have heq : Wout = (Wout0 ∪ Wout1) ∪ WoutB := by
      ext w; simp only [Wout, Wout0, Wout1, WoutB, mem_union, mem_filter]
      cases E w (f 0) <;> cases E w (f 1) <;> simp
    rw [heq, card_union_of_disjoint d01B, card_union_of_disjoint d01]
  have hW_split : W.card = Win.card + Wout.card + Wmid.card := by
    have dIO : Disjoint Win Wout := disjoint_left.mpr fun w hi ho =>
      h_te w (mem_filter.mp hi).1 ⟨(mem_filter.mp hi).2, (mem_filter.mp ho).2⟩
    have dIOM : Disjoint (Win ∪ Wout) Wmid := disjoint_left.mpr fun w hio hm => by
      obtain ⟨_, h1, h2, h3, h4⟩ := mem_filter.mp hm
      rcases mem_union.mp hio with hi | ho
      · rcases (mem_filter.mp hi).2 with a | a <;> simp_all
      · rcases (mem_filter.mp ho).2 with a | a <;> simp_all
    have heq : W = (Win ∪ Wout) ∪ Wmid := by
      ext w; simp only [Win, Wout, Wmid, mem_union, mem_filter]
      constructor
      · intro hw
        cases h1 : E (f 0) w <;> cases h2 : E (f 1) w <;>
          cases h3 : E w (f 0) <;> cases h4 : E w (f 1) <;> simp [hw]
      · rintro ((h | h) | h) <;> exact h.1
    rw [heq, card_union_of_disjoint dIOM, card_union_of_disjoint dIO]
  -- Petal degree lower bounds: f 0 and f 1 each have exactly 1 out-neighbor and 1 in-neighbor in P ∪ H.
  have hd_out_f0 : k ≤ Win0.card + WinB.card := by
    have hdeg := hout (f 0) (C.subP (C.fMem (by omega)))
    have hsplit : outN E (U₁ P H W) (f 0) ⊆ insert (f 1) (Win0 ∪ WinB) := by
      intro v hv
      obtain ⟨hvU, hfv⟩ := mem_outN.mp hv
      rcases mem_union.mp hvU with hvPH | hvW
      · rcases mem_union.mp hvPH with hvP | hvH
        · obtain ⟨j, hj, rfl⟩ := C.pChain.index hvP
          have hj1 : j = 1 := (C.pChain.edge 0 (C.pCard.symm ▸ (by omega)) j hj).mp hfv
          subst hj1; exact mem_insert_self _ _
        · obtain ⟨j, hj, rfl⟩ := C.hChain.index hvH
          have := (C.phArc 0 (by omega) j (C.hCard ▸ hj)).mp hfv
          omega
      · apply mem_insert_of_mem
        simp only [Win0, WinB, mem_union, mem_filter]
        cases h1 : E (f 1) v <;> simp [hvW, hfv]
    have hc := card_le_card hsplit
    have hd0B : Disjoint Win0 WinB := disjoint_left.mpr fun w h0 hB => by
      have a := (mem_filter.mp h0).2.2; have b := (mem_filter.mp hB).2.2; rw [b] at a; exact Bool.noConfusion a
    have hle := hc.trans (card_insert_le _ _)
    rw [card_union_of_disjoint hd0B] at hle
    omega
  have hd_out_f1 : k ≤ Win1.card + WinB.card := by
    have hdeg := hout (f 1) (C.subP (C.fMem (by omega)))
    have hsplit : outN E (U₁ P H W) (f 1) ⊆ insert (h 0) (Win1 ∪ WinB) := by
      intro v hv
      obtain ⟨hvU, hfv⟩ := mem_outN.mp hv
      rcases mem_union.mp hvU with hvPH | hvW
      · rcases mem_union.mp hvPH with hvP | hvH
        · obtain ⟨j, hj, rfl⟩ := C.pChain.index hvP
          have := (C.pChain.edge 1 (C.pCard.symm ▸ (by omega)) j hj).mp hfv
          omega
        · obtain ⟨j, hj, rfl⟩ := C.hChain.index hvH
          have hj0 : j = 0 := ((C.phArc 1 (by omega) j (C.hCard ▸ hj)).mp hfv).2
          subst hj0; exact mem_insert_self _ _
      · apply mem_insert_of_mem
        simp only [Win1, WinB, mem_union, mem_filter]
        cases h0 : E (f 0) v <;> simp [hvW, hfv]
    have hc := card_le_card hsplit
    have hd1B : Disjoint Win1 WinB := disjoint_left.mpr fun w h1 hB => by
      have a := (mem_filter.mp h1).2.1; have b := (mem_filter.mp hB).2.1; rw [b] at a; exact Bool.noConfusion a
    have hle := hc.trans (card_insert_le _ _)
    rw [card_union_of_disjoint hd1B] at hle
    omega
  have hd_in_f0 : k ≤ Wout0.card + WoutB.card := by
    have hdeg := hin (f 0) (C.subP (C.fMem (by omega)))
    have hsplit : inN E (U₁ P H W) (f 0) ⊆ insert (h 1) (Wout0 ∪ WoutB) := by
      intro v hv
      obtain ⟨hvU, hvf⟩ := mem_inN.mp hv
      rcases mem_union.mp hvU with hvPH | hvW
      · rcases mem_union.mp hvPH with hvP | hvH
        · obtain ⟨j, hj, rfl⟩ := C.pChain.index hvP
          have := (C.pChain.edge j hj 0 (C.pCard.symm ▸ (by omega))).mp hvf
          omega
        · obtain ⟨j, hj, rfl⟩ := C.hChain.index hvH
          have hj1 : j = 1 := ((C.hpArc j (C.hCard ▸ hj) 0 (by omega)).mp hvf).1
          subst hj1; exact mem_insert_self _ _
      · apply mem_insert_of_mem
        simp only [Wout0, WoutB, mem_union, mem_filter]
        cases h1 : E v (f 1) <;> simp [hvW, hvf]
    have hc := card_le_card hsplit
    have hd0B : Disjoint Wout0 WoutB := disjoint_left.mpr fun w h0 hB => by
      have a := (mem_filter.mp h0).2.2; have b := (mem_filter.mp hB).2.2; rw [b] at a; exact Bool.noConfusion a
    have hle := hc.trans (card_insert_le _ _)
    rw [card_union_of_disjoint hd0B] at hle
    omega
  have hd_in_f1 : k ≤ Wout1.card + WoutB.card := by
    have hdeg := hin (f 1) (C.subP (C.fMem (by omega)))
    have hsplit : inN E (U₁ P H W) (f 1) ⊆ insert (f 0) (Wout1 ∪ WoutB) := by
      intro v hv
      obtain ⟨hvU, hvf⟩ := mem_inN.mp hv
      rcases mem_union.mp hvU with hvPH | hvW
      · rcases mem_union.mp hvPH with hvP | hvH
        · obtain ⟨j, hj, rfl⟩ := C.pChain.index hvP
          have hj0 : j = 0 := by
            have := (C.pChain.edge j hj 1 (C.pCard.symm ▸ (by omega))).mp hvf
            omega
          subst hj0; exact mem_insert_self _ _
        · obtain ⟨j, hj, rfl⟩ := C.hChain.index hvH
          have := (C.hpArc j (C.hCard ▸ hj) 1 (by omega)).mp hvf
          omega
      · apply mem_insert_of_mem
        simp only [Wout1, WoutB, mem_union, mem_filter]
        cases h0 : E v (f 0) <;> simp [hvW, hvf]
    have hc := card_le_card hsplit
    have hd1B : Disjoint Wout1 WoutB := disjoint_left.mpr fun w h1 hB => by
      have a := (mem_filter.mp h1).2.1; have b := (mem_filter.mp hB).2.1; rw [b] at a; exact Bool.noConfusion a
    have hle := hc.trans (card_insert_le _ _)
    rw [card_union_of_disjoint hd1B] at hle
    omega
  -- Isolation of WinB out-neighbors: outN(w) ⊆ WinB ∪ Win0 ∪ Win1 ∪ Wmid!
  have hWinB_out : ∀ w ∈ WinB,
      outN E (U₁ P H W) w ⊆ outN E WinB w ∪ (Win0 ∪ Win1 ∪ Wmid) := by
    intro w hw u hu
    obtain ⟨hwW, hw0, hw1⟩ := mem_filter.mp hw
    obtain ⟨huU, hwu⟩ := mem_outN.mp hu
    have hnotPH : u ∉ P ∪ H := by
      intro huPH
      rcases mem_union.mp huPH with huP | huH
      · obtain ⟨j, hj, rfl⟩ := C.pChain.index huP
        have hj2 : j = 0 ∨ j = 1 := by omega
        rcases hj2 with rfl | rfl
        · exact h_te w hwW ⟨Or.inl hw0, Or.inl hwu⟩
        · exact h_te w hwW ⟨Or.inl hw0, Or.inr hwu⟩
      · obtain ⟨j, hj, rfl⟩ := C.hChain.index huH
        have hj2 : j = 0 ∨ j = 1 := by omega
        have hwf : E w (f j) = true := (C.inW j (by omega) w hwW).trans hwu
        rcases hj2 with rfl | rfl
        · exact h_te w hwW ⟨Or.inl hw0, Or.inl hwf⟩
        · exact h_te w hwW ⟨Or.inl hw0, Or.inr hwf⟩
    have huW : u ∈ W := (mem_union.mp huU).resolve_left hnotPH
    have hnotOut : u ∉ Wout := by
      intro huOut
      have hex : ∃ j < 2, E u (f j) = true := by
        rcases (mem_filter.mp huOut).2 with h0 | h1
        · exact ⟨0, by omega, h0⟩
        · exact ⟨1, by omega, h1⟩
      have hall : ∀ i < 2, E (f i) w = true := by
        intro i hi; have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> assumption
      exact C.all_entry_avoids_exit_walk free hwW (by omega : 1 + 2 ≤ 3) hall hex
        (Walk.step huW hwu (.refl _))
    by_cases huB : u ∈ WinB
    · exact mem_union_left _ (mem_outN.mpr ⟨huB, hwu⟩)
    · apply mem_union_right
      simp only [Win0, Win1, WinB, Wmid, Wout, mem_union, mem_filter] at huB hnotOut ⊢
      cases h0 : E (f 0) u <;> cases h1 : E (f 1) u <;>
        cases h2 : E u (f 0) <;> cases h3 : E u (f 1) <;> simp_all
  -- Dual isolation of WoutB in-neighbors: inN(u) ⊆ WoutB ∪ Wout0 ∪ Wout1 ∪ Wmid!
  have hWoutB_in : ∀ u ∈ WoutB,
      inN E (U₁ P H W) u ⊆ inN E WoutB u ∪ (Wout0 ∪ Wout1 ∪ Wmid) := by
    intro u hu w hw
    obtain ⟨huW, hu0, hu1⟩ := mem_filter.mp hu
    obtain ⟨hwU, hwu⟩ := mem_inN.mp hw
    have hnotPH : w ∉ P ∪ H := by
      intro hwPH
      rcases mem_union.mp hwPH with hwP | hwH
      · obtain ⟨i, hi, rfl⟩ := C.pChain.index hwP
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl
        · exact h_te u huW ⟨Or.inl hwu, Or.inl hu0⟩
        · exact h_te u huW ⟨Or.inr hwu, Or.inl hu0⟩
      · obtain ⟨i, hi, rfl⟩ := C.hChain.index hwH
        have hi2 : i = 0 ∨ i = 1 := by omega
        have hfu : E (f i) u = true := (C.outW i (by omega) u huW).trans hwu
        rcases hi2 with rfl | rfl
        · exact h_te u huW ⟨Or.inl hfu, Or.inl hu0⟩
        · exact h_te u huW ⟨Or.inr hfu, Or.inl hu0⟩
    have hwW : w ∈ W := (mem_union.mp hwU).resolve_left hnotPH
    have hnotIn : w ∉ Win := by
      intro hwIn
      have hent : ∃ i < 2, E (f i) w = true := by
        rcases (mem_filter.mp hwIn).2 with h0 | h1
        · exact ⟨0, by omega, h0⟩
        · exact ⟨1, by omega, h1⟩
      have hall : ∀ j < 2, E u (f j) = true := by
        intro j hj; have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> assumption
      exact C.all_exit_avoids_entry_walk free hwW (by omega : 1 + 2 ≤ 3) hent hall
        (Walk.step huW hwu (.refl _))
    by_cases hwB : w ∈ WoutB
    · exact mem_union_left _ (mem_inN.mpr ⟨hwB, hwu⟩)
    · apply mem_union_right
      simp only [Wout0, Wout1, WoutB, Wmid, Win, mem_union, mem_filter] at hwB hnotIn ⊢
      cases h0 : E (f 0) w <;> cases h1 : E (f 1) w <;>
        cases h2 : E w (f 0) <;> cases h3 : E w (f 1) <;> simp_all
  -- Degree bound helper on WinB and WoutB:
  have hWinB_sub : WinB ⊆ U₁ P H W := (filter_subset _ _).trans C.subW
  have hWoutB_sub : WoutB ⊆ U₁ P H W := (filter_subset _ _).trans C.subW
  have hbound_out : ∀ w ∈ WinB,
      k + 1 ≤ (outN E WinB w).card + Win0.card + Win1.card + Wmid.card := by
    intro w hw
    have h1 := hout w (hWinB_sub hw)
    have h2 := card_le_card (hWinB_out w hw)
    have hu1 := card_union_le (outN E WinB w) ((Win0 ∪ Win1) ∪ Wmid)
    have hu2 := card_union_le (Win0 ∪ Win1) Wmid
    have hu3 := card_union_le Win0 Win1
    omega
  have hbound_in : ∀ u ∈ WoutB,
      k + 1 ≤ (inN E WoutB u).card + Wout0.card + Wout1.card + Wmid.card := by
    intro u hu
    have h1 := hin u (hWoutB_sub hu)
    have h2 := card_le_card (hWoutB_in u hu)
    have hu1 := card_union_le (inN E WoutB u) ((Wout0 ∪ Wout1) ∪ Wmid)
    have hu2 := card_union_le (Wout0 ∪ Wout1) Wmid
    have hu3 := card_union_le Wout0 Wout1
    omega
  -- Case split on whether WinB and WoutB are nonempty:
  by_cases hA : WinB.Nonempty
  · by_cases hB : WoutB.Nonempty
    · obtain ⟨w, hw, hdw⟩ := digon_free_min_outdeg (by omega : 2 ≤ 3) free hWinB_sub hA
      obtain ⟨u, hu, hdu⟩ := digon_free_min_indeg (by omega : 2 ≤ 3) free hWoutB_sub hB
      have hbw := hbound_out w hw
      have hbu := hbound_in u hu
      by_cases hsmallA : WinB.card ≤ 3
      · obtain ⟨ws, hws, hsinkA⟩ := exists_sink (free.mono_set hWinB_sub) hA hsmallA
        have hzeroA : (outN E WinB ws).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv
          exact hsinkA v (mem_outN.mp hv).1 (mem_outN.mp hv).2
        have hbsA := hbound_out ws hws
        rw [hzeroA] at hbsA
        by_cases hsmallB : WoutB.card ≤ 3
        · obtain ⟨us, hus, hsinkB⟩ := exists_sink (free.mono_set hWoutB_sub).reverse hB hsmallB
          have hzeroB : (inN E WoutB us).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv
            exact hsinkB v (mem_inN.mp hv).1 (mem_inN.mp hv).2
          have hbsB := hbound_in us hus
          rw [hzeroB] at hbsB
          omega
        · omega
      · by_cases hsmallB : WoutB.card ≤ 3
        · obtain ⟨us, hus, hsinkB⟩ := exists_sink (free.mono_set hWoutB_sub).reverse hB hsmallB
          have hzeroB : (inN E WoutB us).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv
            exact hsinkB v (mem_inN.mp hv).1 (mem_inN.mp hv).2
          have hbsB := hbound_in us hus
          rw [hzeroB] at hbsB
          omega
        · omega
    · rw [not_nonempty_iff_eq_empty] at hB
      have hB0 : WoutB.card = 0 := by simp [hB]
      obtain ⟨w, hw, hdw⟩ := digon_free_min_outdeg (by omega : 2 ≤ 3) free hWinB_sub hA
      have hbw := hbound_out w hw
      omega
  · rw [not_nonempty_iff_eq_empty] at hA
    have hA0 : WinB.card = 0 := by simp [hA]
    have hB : WoutB.Nonempty := card_pos.mp (by omega)
    obtain ⟨u, hu, hdu⟩ := digon_free_min_indeg (by omega : 2 ≤ 3) free hWoutB_sub hB
    have hbu := hbound_in u hu
    omega

end TwoPetalChild

#print axioms TwoPetalChild.three_petal_exterior_primal_balance
#print axioms TwoPetalChild.three_petal_exterior_dual_balance
#print axioms TwoPetalChild.all_entry_avoids_exit_walk
#print axioms TwoPetalChild.all_exit_avoids_entry_walk
#print axioms TwoPetalChild.q3_regular_k_le_3_impossible

end LeanCH.BR.Closure.ThreePetalExteriorBalance
