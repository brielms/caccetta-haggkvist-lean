import checkpoints.subdiagonal.FanBudgetRelV
import checkpoints.subdiagonal.BiregularAllQ

/-!
# General Subdiagonal Structural Bridge Lemmas (`GeneralSubdiagBridge`)
(`checkpoints/subdiagonal/GeneralSubdiagBridge.lean`)

Formalizes the 5 clean structural bridge theorems connecting `FanBudgetRelV` + `Weapon6EvenClose` +
`BiregularAllQ` directly to the zero-import kernel certificates in `GeneralSubdiagCerts.lean`
across the entire unconditional finite box `9 ≤ q ≤ 363`:

1. **Abel Prefix Conversion & `D(D + 1)` Monotonicity Reduction:**
   - `relV_filter_card_le_pred`, `reachW_le_two_pred`: pointwise `reachW z ≤ 2 * (W.card - 1)`.
   - `abel_sum_prefix_eq`, `sum_layer_diff_lower_of_prefix`: converts any prefix floor
     `P j ≤ ((Icc 1 j).biUnion L).card` directly into
     `(∑ j ∈ Icc 1 k, (P j - P (j - 1)) * g j) + (U.card - P k) * g k ≤ ∑ j ∈ Icc 1 k, (L j).card * g j`.
   - `sum_layer_drop_D_sq_reduction`: exact algebraic `D(D + 1)` reduction for any
     `P_root j = (q + 1) * j - D j` with `0 = D 0 ≤ D 1 ≤ ... ≤ D k`, powering Tier 1 + Tier 2 Fast Path 2.
2. **`shift = 1 ⇒ shift = 0` Reduction (`sum_layer_shift1_to_shift0`):**
   - For ANY monotone `P₀` (`P₀ 0 = 0`, `1 ≤ P₀ 1`) and `P₁ j = if j = 0 then 0 else P₀ j - 1`,
     `y 1 ≤ 2 * (W₁ - 1)` lifts any `shift = 1` bound at `W₁` to `shift = 0` at `W₀ = W₁ + 1` with `+ 2` margin!
3. **3-Line LP-Dual Soundness (`sum_layer_dual_3line_lower`, `sum_layer_dual_3line_fans`):**
   - Clean 10-line wrapper powering `cert_dual_3line` for any `c_k` pairwise-disjoint complete fans in `S(k - 1)`.
4. **`i₁`-Split Structural Theorem (`i1_split_structure`, `sum_layer_i1_split_lower`):**
   - For `completeFansIn D V q (S(k - 1)) = 1`, extracts `i₁ = min {i ∈ 1..k-1 : (N₁ ∩ L i).Nonempty}`
     with `completeFansIn(S(i₁ - 1)) = 0`, `N₁ ⊆ L_{i₁..k-1}`, `T₁ ⊆ S(i₁ + 1)`, sink `t_sink ∈ T₁`,
     disjoint `A₀ = T₁ ∪ outN(t_sink) ⊆ S(i₁ + 2)` of size `2 * q + 1` with `dist(A₀, N₁) ≥ q - 1`,
     and exact disjoint-two-set sum lower bound powering `cert_i1_std_*` and `cert_i1_w6d_q16_*`.
5. **Case B (`W4_even`, `k = b - 1`, `N = L_b`, `N.card ∈ {q, q + 1}`, `completeFansIn(U ∪ N) > completeFansIn(U)`):**
   - `caseB_extract_fan`: extracts disjoint fan `(N', T')` with `+(q + 1 - m)` extra fan vertices in `U`.
   - `caseB1_impossible` (`m = q + 1`): 4-line contradiction via `BiregularAllQ.pAlt_all_ge_9`.
   - `caseB2c_impossible` (`m = N.card ≤ q`): contradiction via `outClosed_card_gt_q_sq`.
   - `ballWalk_shifted_even_caseB2a` & `even_shifted_of_fanCap_or_caseB2a` (`1 ≤ m ≤ b`):
     exact KL-margin extension of `Weapon4And5.ballWalk_shifted_allow` for all even `q ≥ 6`.
   - `caseB2b_zeroPeel_relV_sum` (`b + 1 ≤ m ≤ N.card - 1`): zero-deficiency, zero-peel `RelV` bound
     with `d = b`, `h_b ≤ b`, `N - h_b ≤ b + 1` matching `cert_caseB_high_m` identically!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Pointwise Reach Cap, Abel Prefix Conversion & `D(D + 1)` Monotonicity Reduction -/

/-- Irreflexivity of `RelV` caps each directional reach inside `W` by `W.card - 1`. -/
theorem relV_filter_card_le_pred {D : CH.Digraph} {V W : Finset ℕ} {R z : ℕ}
    [DecidablePred (fun x => RelV D V R z x)] (hzW : z ∈ W) :
    (W.filter (fun x => RelV D V R z x)).card ≤ W.card - 1 := by
  have hsub : W.filter (fun x => RelV D V R z x) ⊆ W.erase z := fun x hx =>
    mem_erase.mpr ⟨fun hxz => relV_irrefl (hxz ▸ (mem_filter.mp hx).2), (mem_filter.mp hx).1⟩
  have hc := card_le_card hsub
  rwa [card_erase_of_mem hzW] at hc

/-- Pointwise symmetric reach cap `reachW z ≤ 2 * (W.card - 1)` for every `z ∈ W`. -/
theorem reachW_le_two_pred {D : CH.Digraph} {V W : Finset ℕ} {R₁ R₂ z : ℕ}
    [DecidablePred (fun x => RelV D V R₁ z x)] [DecidablePred (fun x => RelV D V R₂ z x)]
    (hzW : z ∈ W) :
    (W.filter (fun x => RelV D V R₁ z x)).card +
      (W.filter (fun x => RelV D V R₂ z x)).card ≤ 2 * (W.card - 1) := by
  have h1 := relV_filter_card_le_pred (D := D) (V := V) (R := R₁) hzW
  have h2 := relV_filter_card_le_pred (D := D) (V := V) (R := R₂) hzW
  omega

/-- Exact discrete Abel summation identity on monotone prefix sequence `P` (`P 0 = 0`)
and antitone weights `g` on `Icc 1 k`. -/
theorem abel_sum_prefix_eq {k : ℕ} {P g : ℕ → ℕ}
    (hk1 : 1 ≤ k) (hP0 : P 0 = 0)
    (hPmono : ∀ j, 1 ≤ j → j < k → P j ≤ P (j + 1))
    (hanti : ∀ j, 1 ≤ j → j < k → g (j + 1) ≤ g j) :
    P k * g k + ∑ j ∈ Icc 1 (k - 1), P j * (g j - g (j + 1)) =
      ∑ j ∈ Icc 1 k, (P j - P (j - 1)) * g j := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    have h0 : Icc 1 (1 - 1) = ∅ := by decide
    rw [h0, sum_empty, add_zero, Icc_self, sum_singleton, Nat.sub_self, hP0, Nat.sub_zero]
  | succ m hm1 ih =>
    have ih' := ih (fun j hj1 hjm => hPmono j hj1 (by omega)) (fun j hj1 hjm => hanti j hj1 (by omega))
    have hI1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : m + 1 ∉ Icc 1 m := by simp
    have hI2 : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnot2 : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
    have hsum_m : ∑ j ∈ Icc 1 m, P j * (g j - g (j + 1)) =
        P m * (g m - g (m + 1)) + ∑ j ∈ Icc 1 (m - 1), P j * (g j - g (j + 1)) := by
      conv_lhs => rw [hI2, sum_insert hnot2]
    rw [Nat.add_sub_cancel, hI1, sum_insert hnot1, Nat.add_sub_cancel, hsum_m]
    have hPstep : P (m + 1) * g (m + 1) = (P (m + 1) - P m) * g (m + 1) + P m * g (m + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (hPmono m hm1 (by omega))]
    have hgstep : P m * g m = P m * g (m + 1) + P m * (g m - g (m + 1)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (hanti m hm1 (by omega))]
    omega

/-- Converts any prefix floor `P j ≤ ((Icc 1 j).biUnion L).card` directly into a difference-weighted
layer sum lower bound plus excess `(((Icc 1 k).biUnion L).card - P k) * g k`. -/
theorem sum_layer_diff_lower_of_prefix {L : ℕ → Finset ℕ} {k : ℕ} {P g : ℕ → ℕ}
    (hk1 : 1 ≤ k)
    (hdisj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j))
    (hP0 : P 0 = 0)
    (hPmono : ∀ j, 1 ≤ j → j < k → P j ≤ P (j + 1))
    (hanti : ∀ j, 1 ≤ j → j < k → g (j + 1) ≤ g j)
    (hPlow : ∀ j, 1 ≤ j → j ≤ k → P j ≤ ((Icc 1 j).biUnion L).card) :
    (∑ j ∈ Icc 1 k, (P j - P (j - 1)) * g j) + (((Icc 1 k).biUnion L).card - P k) * g k ≤
      ∑ j ∈ Icc 1 k, (L j).card * g j := by
  have h1 := sum_layer_antitone_lower_of_prefix hk1 hdisj hanti (fun j hj1 hjk => hPlow j hj1 (by omega))
  have h2 := abel_sum_prefix_eq hk1 hP0 hPmono hanti
  have hUk : ((Icc 1 k).biUnion L).card * g k =
      P k * g k + (((Icc 1 k).biUnion L).card - P k) * g k := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (hPlow k hk1 le_rfl)]
  omega

/-- **Bridge Lemma 1 (`D(D + 1)` Monotonicity Reduction):**
For ANY `P_root j = (q + 1) * j - D j` with `0 = D 0 ≤ D 1 ≤ ... ≤ D k`, `D j - D (j - 1) ≤ q + 1`,
and `∀ j ∈ Icc 1 k, g j ≤ 2 * (W - 1)` (`1 ≤ W`), any sum bound at `W` lifts to `W₀ = W + D k`
with the exact quadratic gain `+ D k * (D k + 1)`! -/
theorem sum_layer_drop_D_sq_reduction {q k W x extra : ℕ} {D g : ℕ → ℕ}
    (hW1 : 1 ≤ W)
    (hD0 : D 0 = 0)
    (hDmono : ∀ j, j < k → D j ≤ D (j + 1))
    (hDle : ∀ j, j ≤ k → D j ≤ (q + 1) * j)
    (hDstep : ∀ j ∈ Icc 1 k, D j - D (j - 1) ≤ q + 1)
    (hgcap : ∀ j ∈ Icc 1 k, g j ≤ 2 * (W - 1))
    (hsum : (∑ j ∈ Icc 1 k, (((q + 1) * j - D j) - ((q + 1) * (j - 1) - D (j - 1))) * g j) +
        x * g k + extra ≤ W * (W - 1)) :
    (∑ j ∈ Icc 1 k, (q + 1) * g j) + x * g k + extra + D k * (D k + 1) ≤
      (W + D k) * (W + D k - 1) := by
  have htele : ∀ m, m ≤ k → ∑ j ∈ Icc 1 m, (D j - D (j - 1)) = D m := by
    intro m
    induction m with
    | zero =>
      intro _; have h0 : Icc 1 0 = ∅ := by decide
      rw [h0, sum_empty, hD0]
    | succ m ih =>
      intro hmk
      have hI : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 1 m := by simp
      rw [hI, sum_insert hnot, Nat.add_sub_cancel, ih (by omega)]
      have hm := hDmono m (by omega)
      omega
  have hpt : ∀ j ∈ Icc 1 k,
      (q + 1) * g j =
        (((q + 1) * j - D j) - ((q + 1) * (j - 1) - D (j - 1))) * g j +
        (D j - D (j - 1)) * g j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hDj : D j ≤ (q + 1) * j := hDle j hjk
    have hDjm : D (j - 1) ≤ (q + 1) * (j - 1) := hDle (j - 1) (by omega)
    have hDinc : D (j - 1) ≤ D j := by
      have := hDmono (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at this
    have hmul : (q + 1) * j = (q + 1) * (j - 1) + (q + 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    have hst := hDstep j hj
    have hcoeff : (((q + 1) * j - D j) - ((q + 1) * (j - 1) - D (j - 1))) + (D j - D (j - 1)) = q + 1 := by
      omega
    rw [← Nat.add_mul, hcoeff]
  have hsum_split : ∑ j ∈ Icc 1 k, (q + 1) * g j =
      (∑ j ∈ Icc 1 k, (((q + 1) * j - D j) - ((q + 1) * (j - 1) - D (j - 1))) * g j) +
      (∑ j ∈ Icc 1 k, (D j - D (j - 1)) * g j) := by
    rw [← sum_add_distrib]; exact sum_congr rfl hpt
  have hdrop_le : ∑ j ∈ Icc 1 k, (D j - D (j - 1)) * g j ≤ D k * (2 * (W - 1)) := by
    calc ∑ j ∈ Icc 1 k, (D j - D (j - 1)) * g j
        ≤ ∑ j ∈ Icc 1 k, (D j - D (j - 1)) * (2 * (W - 1)) :=
          sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hgcap j hj)
      _ = (∑ j ∈ Icc 1 k, (D j - D (j - 1))) * (2 * (W - 1)) := by rw [← sum_mul]
      _ = D k * (2 * (W - 1)) := by rw [htele k le_rfl]
  have hid : W * (W - 1) + D k * (2 * (W - 1)) + D k * (D k + 1) = (W + D k) * (W + D k - 1) := by
    obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
    rw [Nat.add_sub_cancel, show w + 1 + D k - 1 = w + D k by omega]
    ring
  omega

/-- Convenience `RelV` wrapper for `sum_layer_drop_D_sq_reduction`: automatically derives `1 ≤ W.card`
and `g j ≤ 2 * (W.card - 1)` from nonempty layers `L j ⊆ W` via `reachW_le_two_pred`. -/
theorem sum_layer_drop_D_sq_of_relV {D : CH.Digraph} {V W : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k R₁ R₂ x extra : ℕ} {drop g : ℕ → ℕ}
    (hk1 : 1 ≤ k)
    (hdrop0 : drop 0 = 0)
    (hdropMono : ∀ j, j < k → drop j ≤ drop (j + 1))
    (hdropLe : ∀ j, j ≤ k → drop j ≤ (q + 1) * j)
    (hdropStep : ∀ j ∈ Icc 1 k, drop j - drop (j - 1) ≤ q + 1)
    (hne : ∀ j ∈ Icc 1 k, (L j).Nonempty)
    (hLW : ∀ j ∈ Icc 1 k, L j ⊆ W)
    (hglow : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      g j ≤ (by classical exact (W.filter (fun y => RelV D V R₁ z y)).card +
        (W.filter (fun y => RelV D V R₂ z y)).card))
    (hsum : (∑ j ∈ Icc 1 k, (((q + 1) * j - drop j) - ((q + 1) * (j - 1) - drop (j - 1))) * g j) +
        x * g k + extra ≤ W.card * (W.card - 1)) :
    (∑ j ∈ Icc 1 k, (q + 1) * g j) + x * g k + extra + drop k * (drop k + 1) ≤
      (W.card + drop k) * (W.card + drop k - 1) := by
  classical
  have hW1 : 1 ≤ W.card := by
    obtain ⟨z₁, hz₁⟩ := hne 1 (mem_Icc.mpr ⟨le_rfl, hk1⟩)
    exact card_pos.mpr ⟨z₁, hLW 1 (mem_Icc.mpr ⟨le_rfl, hk1⟩) hz₁⟩
  have hgcap : ∀ j ∈ Icc 1 k, g j ≤ 2 * (W.card - 1) := fun j hj => by
    obtain ⟨z, hz⟩ := hne j hj
    exact (hglow j hj z hz).trans (reachW_le_two_pred (hLW j hj hz))
  exact sum_layer_drop_D_sq_reduction hW1 hdrop0 hdropMono hdropLe hdropStep hgcap hsum

/-! ### 2. `shift = 1 ⇒ shift = 0` Reduction (`sum_layer_shift1_to_shift0`) -/

/-- **Bridge Lemma 2 (`shift = 1 ⇒ shift = 0` Reduction):**
For ANY monotone prefix floor `P₀` (`P₀ 0 = 0`, `1 ≤ P₀ 1`) and `P₁ j = if j = 0 then 0 else P₀ j - 1`,
any `shift = 1` bound at `W₁` (`1 ≤ W₁`) with `y 1 ≤ 2 * (W₁ - 1)` automatically implies the
`shift = 0` bound at `W₀ = W₁ + 1` with `+ 2` strict slack! -/
theorem sum_layer_shift1_to_shift0 {k W₁ x extra : ℕ} {P₀ y : ℕ → ℕ}
    (hk1 : 1 ≤ k) (hW1 : 1 ≤ W₁)
    (hP0 : P₀ 0 = 0) (hP1 : 1 ≤ P₀ 1)
    (hPmono : ∀ j, 1 ≤ j → j < k → P₀ j ≤ P₀ (j + 1))
    (hy1 : y 1 ≤ 2 * (W₁ - 1))
    (hsum : (∑ j ∈ Icc 1 k,
        ((if j = 0 then 0 else P₀ j - 1) - (if j - 1 = 0 then 0 else P₀ (j - 1) - 1)) * y j) +
        x * y k + extra ≤ W₁ * (W₁ - 1)) :
    (∑ j ∈ Icc 1 k, (P₀ j - P₀ (j - 1)) * y j) + x * y k + extra + 2 ≤ (W₁ + 1) * W₁ := by
  have hPge1 : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ P₀ j := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base => intro _; exact hP1
    | succ m hm1 ih => intro hmk; exact (ih (by omega)).trans (hPmono m hm1 (by omega))
  have hIsplit : Icc 1 k = insert 1 (Icc 2 k) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have hnot1 : 1 ∉ Icc 2 k := by simp only [mem_Icc]; omega
  have hrest_eq : ∑ j ∈ Icc 2 k,
      ((if j = 0 then 0 else P₀ j - 1) - (if j - 1 = 0 then 0 else P₀ (j - 1) - 1)) * y j =
      ∑ j ∈ Icc 2 k, (P₀ j - P₀ (j - 1)) * y j := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
    have hjne0 : j ≠ 0 := by omega
    have hjmne0 : j - 1 ≠ 0 := by omega
    rw [ite_eq_right hjne0, ite_eq_right hjmne0]
    have h1 := hPge1 j (by omega) hjk
    have h2 := hPge1 (j - 1) (by omega) (by omega)
    have h3 : P₀ (j - 1) ≤ P₀ j := by
      have := hPmono (j - 1) (by omega) (by omega); rwa [show j - 1 + 1 = j by omega] at this
    congr 1; omega
  have hsum_rel : ∑ j ∈ Icc 1 k, (P₀ j - P₀ (j - 1)) * y j =
      (∑ j ∈ Icc 1 k,
        ((if j = 0 then 0 else P₀ j - 1) - (if j - 1 = 0 then 0 else P₀ (j - 1) - 1)) * y j) + y 1 := by
    rw [hIsplit, sum_insert hnot1, sum_insert hnot1, hrest_eq]
    simp only [Nat.sub_self, ↓reduceIte, Nat.one_ne_zero, hP0, Nat.sub_zero]
    have h1 : P₀ 1 * y 1 = (P₀ 1 - 1) * y 1 + y 1 := by
      conv_lhs => rw [show P₀ 1 = (P₀ 1 - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hid : W₁ * (W₁ - 1) + 2 * (W₁ - 1) + 2 = (W₁ + 1) * W₁ := by
    obtain ⟨w, rfl⟩ : ∃ w, W₁ = w + 1 := ⟨W₁ - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  omega

/-- Convenience `RelV` wrapper for `sum_layer_shift1_to_shift0`: automatically derives `1 ≤ W₁.card`
and `y 1 ≤ 2 * (W₁.card - 1)` from `(L 1).Nonempty` and `L 1 ⊆ W₁` via `reachW_le_two_pred`. -/
theorem sum_layer_shift1_to_shift0_of_relV {D : CH.Digraph} {V W₁ : Finset ℕ} {L : ℕ → Finset ℕ}
    {k R₁ R₂ x extra : ℕ} {P₀ y : ℕ → ℕ}
    (hk1 : 1 ≤ k)
    (hP0 : P₀ 0 = 0) (hP1 : 1 ≤ P₀ 1)
    (hPmono : ∀ j, 1 ≤ j → j < k → P₀ j ≤ P₀ (j + 1))
    (hne1 : (L 1).Nonempty) (hL1W : L 1 ⊆ W₁)
    (hy1low : ∀ z ∈ L 1,
      y 1 ≤ (by classical exact (W₁.filter (fun u => RelV D V R₁ z u)).card +
        (W₁.filter (fun u => RelV D V R₂ z u)).card))
    (hsum : (∑ j ∈ Icc 1 k,
        ((if j = 0 then 0 else P₀ j - 1) - (if j - 1 = 0 then 0 else P₀ (j - 1) - 1)) * y j) +
        x * y k + extra ≤ W₁.card * (W₁.card - 1)) :
    (∑ j ∈ Icc 1 k, (P₀ j - P₀ (j - 1)) * y j) + x * y k + extra + 2 ≤ (W₁.card + 1) * W₁.card := by
  classical
  obtain ⟨z₁, hz₁⟩ := hne1
  have hW1 : 1 ≤ W₁.card := card_pos.mpr ⟨z₁, hL1W hz₁⟩
  have hy1 : y 1 ≤ 2 * (W₁.card - 1) := (hy1low z₁ hz₁).trans (reachW_le_two_pred (hL1W hz₁))
  exact sum_layer_shift1_to_shift0 hk1 hW1 hP0 hP1 hPmono hy1 hsum

/-! ### 3. 3-Line LP-Dual Soundness (`sum_layer_dual_3line_lower` & `sum_layer_dual_3line_fans`) -/

/-- **Bridge Lemma 3 (General 3-Line LP-Dual Soundness):**
Given antitone `y` on `Icc 1 k`, boost `β`, prefix floor `P_min` (`P_min 0 = 0`), and a boosted
subset `B ⊆ (Icc 1 (k - 1)).biUnion L` of size `m ≤ B.card` where `y j ≤ reachW z` on all `L j`
and `y j + β ≤ reachW z` on `L j ∩ B` (`j < k`), yields the exact LP-dual lower bound! -/
theorem sum_layer_dual_3line_lower {L : ℕ → Finset ℕ} {B : Finset ℕ}
    {k m β : ℕ} {P_min y reachW : ℕ → ℕ}
    (hk1 : 1 ≤ k)
    (hdisj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j))
    (hP0 : P_min 0 = 0)
    (hPmono : ∀ j, 1 ≤ j → j < k → P_min j ≤ P_min (j + 1))
    (hPlow : ∀ j, 1 ≤ j → j ≤ k → P_min j ≤ ((Icc 1 j).biUnion L).card)
    (hyanti : ∀ j, 1 ≤ j → j < k → y (j + 1) ≤ y j)
    (hBsub : B ⊆ (Icc 1 (k - 1)).biUnion L) (hm : m ≤ B.card)
    (hAll : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, y j ≤ reachW z)
    (hBoost : ∀ j ∈ Icc 1 (k - 1), ∀ z ∈ L j, z ∈ B → y j + β ≤ reachW z) :
    (∑ j ∈ Icc 1 k, (P_min j - P_min (j - 1)) * y j) +
      (((Icc 1 k).biUnion L).card - P_min k) * y k + m * β ≤
    ∑ j ∈ Icc 1 k, ∑ z ∈ L j, reachW z := by
  have h1 := sum_layer_boost_subset_min_gain (L := L) (B := B) (k := k) (m := m) (minGain := β)
    (f := fun _ z => reachW z) (g0 := y) (gb := fun j => y j + β)
    hk1 hdisj hBsub hm hAll hBoost (fun j _ => by omega)
  have h2 := sum_layer_diff_lower_of_prefix hk1 hdisj hP0 hPmono hyanti hPlow
  omega

/-- Complete-fan instantiation of `sum_layer_dual_3line_lower` with
`B = (completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L)).biUnion id` and `m = c_k * (q + 1)`
(matching `cert_dual_3line` in `GeneralSubdiagCerts.lean` directly!). -/
theorem sum_layer_dual_3line_fans {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k c_k β : ℕ} {P_min y reachW : ℕ → ℕ}
    (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hdisj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j))
    (hP0 : P_min 0 = 0)
    (hPmono : ∀ j, 1 ≤ j → j < k → P_min j ≤ P_min (j + 1))
    (hPlow : ∀ j, 1 ≤ j → j ≤ k → P_min j ≤ ((Icc 1 j).biUnion L).card)
    (hyanti : ∀ j, 1 ≤ j → j < k → y (j + 1) ≤ y j)
    (hck : c_k ≤ completeFansIn D V q ((Icc 1 (k - 1)).biUnion L))
    (hAll : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, y j ≤ reachW z)
    (hBoost : ∀ j ∈ Icc 1 (k - 1), ∀ z ∈ L j,
      z ∈ (completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L)).biUnion id → y j + β ≤ reachW z) :
    (∑ j ∈ Icc 1 k, (P_min j - P_min (j - 1)) * y j) +
      (((Icc 1 k).biUnion L).card - P_min k) * y k + c_k * (q + 1) * β ≤
    ∑ j ∈ Icc 1 k, ∑ z ∈ L j, reachW z := by
  let B := (completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L)).biUnion id
  have hBsub : B ⊆ (Icc 1 (k - 1)).biUnion L := fun z hz =>
    (mem_inter.mp (completeFanBasesIn_biUnion_sub hz)).1
  have hBcard : c_k * (q + 1) ≤ B.card := by
    dsimp only [B]
    rw [completeFanBasesIn_biUnion_card hq2 free reg, Nat.mul_comm (q + 1)]
    exact Nat.mul_le_mul_right (q + 1) hck
  exact sum_layer_dual_3line_lower hk1 hdisj hP0 hPmono hPlow hyanti hBsub hBcard hAll hBoost

/-! ### 4. `i₁`-Split Structural Theorem (`i1_split_structure` & `sum_layer_i1_split_lower`) -/

/-- **Bridge Lemma 4a (`i₁`-Split Structural Decomposition for `completeFansIn(S(k - 1)) = 1`):**
Extracts the unique complete fan `(N₁, T₁)` in `S(k - 1)`, its earliest appearance layer
`i₁ = min {i ∈ Icc 1 (k - 1) : (N₁ ∩ L i).Nonempty}`, and the sink-augmented set
`A₀_full = T₁ ∪ outN(t_sink)` satisfying:
- `completeFansIn(S(i₁ - 1)) = 0` (so `fanCap = 0` through layer `i₁`),
- `N₁ ⊆ (Icc i₁ (k - 1)).biUnion L` (`|N₁| = q + 1`),
- `T₁ ⊆ (Icc 1 (i₁ + 1)).biUnion L` (`|T₁| = q`) and `A₀_full ⊆ (Icc 1 (i₁ + 2)).biUnion L` (`|A₀_full| = 2 * q + 1`),
- `Disjoint A₀_full N₁` and `A₀_full ⊆ setBall D V T₁ 1`, so for EVERY `z ∈ A₀_full` and EVERY `r`
  with `r + 1 < q`, `Disjoint (puncture D V z r) N₁` (hence `completeFansIn (puncture D V z r) = 0`
  whenever `puncture D V z r ⊆ S` and `completeFansIn S = 1` with `N₁ ⊆ S`)! -/
theorem i1_split_structure {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q k : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hcf1 : completeFansIn D V q ((Icc 1 (k - 1)).biUnion L) = 1) :
    ∃ N₁ T₁ A₀_full : Finset ℕ, ∃ i₁ : ℕ,
      IsCompleteFan D V q N₁ T₁ ∧
      completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L) = {N₁} ∧
      1 ≤ i₁ ∧ i₁ ≤ k - 1 ∧
      completeFansIn D V q ((Icc 1 (i₁ - 1)).biUnion L) = 0 ∧
      N₁ ⊆ (Icc i₁ (k - 1)).biUnion L ∧
      T₁ ⊆ (Icc 1 (i₁ + 1)).biUnion L ∧
      T₁ ⊆ A₀_full ∧
      A₀_full ⊆ (Icc 1 (i₁ + 2)).biUnion L ∧
      A₀_full.card = 2 * q + 1 ∧
      Disjoint A₀_full N₁ ∧
      (∀ z ∈ A₀_full, ∀ r, r + 1 < q → Disjoint (puncture D V z r) N₁) ∧
      (∀ S : Finset ℕ, N₁ ⊆ S → completeFansIn D V q S = 1 →
        ∀ z ∈ A₀_full, ∀ r, r + 1 < q → puncture D V z r ⊆ S →
          completeFansIn D V q (puncture D V z r) = 0) := by
  classical
  obtain ⟨N₁, hB_eq⟩ := card_eq_one.mp hcf1
  have hN₁_mem : N₁ ∈ completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L) := by
    rw [hB_eq]; exact mem_singleton_self N₁
  obtain ⟨hN₁_sub, T₁, hfan⟩ := mem_completeFanBasesIn.mp hN₁_mem
  let idxSet := (Icc 1 (k - 1)).filter (fun i => (N₁ ∩ L i).Nonempty)
  have hidx_ne : idxSet.Nonempty := by
    obtain ⟨w, hwN₁⟩ := card_pos.mp (by rw [hfan.2.2.2.1]; exact Nat.succ_pos q : 0 < N₁.card)
    obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp (hN₁_sub hwN₁)
    exact ⟨i, mem_filter.mpr ⟨hi, w, mem_inter.mpr ⟨hwN₁, hwi⟩⟩⟩
  let i₁ := idxSet.min' hidx_ne
  have hi₁_mem : i₁ ∈ idxSet := min'_mem idxSet hidx_ne
  obtain ⟨hi₁_Icc, w₁, hw₁_inter⟩ := mem_filter.mp hi₁_mem
  obtain ⟨hi₁_1, hi₁_le⟩ := mem_Icc.mp hi₁_Icc
  obtain ⟨hw₁N₁, hw₁Li₁⟩ := mem_inter.mp hw₁_inter
  have hi₁_min : ∀ i ∈ idxSet, i₁ ≤ i := fun i hi => min'_le idxSet i hi
  have hN₁_ge : N₁ ⊆ (Icc i₁ (k - 1)).biUnion L := by
    intro w hwN₁
    obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp (hN₁_sub hwN₁)
    have hj_idx : j ∈ idxSet := mem_filter.mpr ⟨hj, w, mem_inter.mpr ⟨hwN₁, hwj⟩⟩
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hi₁_min j hj_idx, (mem_Icc.mp hj).2⟩, hwj⟩
  have hcf_prev : completeFansIn D V q ((Icc 1 (i₁ - 1)).biUnion L) = 0 := by
    rw [completeFansIn, card_eq_zero, eq_empty_iff_forall_notMem]
    intro N₀ hN₀
    have hsub_prev : (Icc 1 (i₁ - 1)).biUnion L ⊆ (Icc 1 (k - 1)).biUnion L := fun x hx => by
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩, hxj⟩
    have hN₀_in : N₀ ∈ completeFanBasesIn D V q ((Icc 1 (k - 1)).biUnion L) :=
      completeFanBasesIn_mono hsub_prev hN₀
    rw [hB_eq, mem_singleton] at hN₀_in
    rw [hN₀_in] at hN₀
    have hN₁_prev : N₁ ⊆ (Icc 1 (i₁ - 1)).biUnion L := (mem_completeFanBasesIn.mp hN₀).1
    obtain ⟨j, hj, hw₁j⟩ := mem_biUnion.mp (hN₁_prev hw₁N₁)
    obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
    have hj_idx : j ∈ idxSet := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hj1, by omega⟩, w₁, mem_inter.mpr ⟨hw₁N₁, hw₁j⟩⟩
    have hle := hi₁_min j hj_idx
    omega
  have hT₁_sub : T₁ ⊆ (Icc 1 (i₁ + 1)).biUnion L :=
    (hfan.2.2.2.2.2 w₁ hw₁N₁).2.trans (stepL i₁ hi₁_1 (by omega) w₁ hw₁Li₁)
  obtain ⟨t_sink, ht_sink, hsink⟩ := exists_sink (q := q) (free.mono_set hfan.2.1)
    (card_pos.mp (by rw [hfan.2.2.2.2.1]; omega)) (by rw [hfan.2.2.2.2.1])
  let A₀_full := T₁ ∪ outN D V t_sink
  have hdisj_T_out : Disjoint T₁ (outN D V t_sink) := disjoint_left.mpr fun y hyT hyo =>
    hsink y hyT (mem_outN.mp hyo).2
  have hA₀_card : A₀_full.card = 2 * q + 1 := by
    dsimp only [A₀_full]
    rw [card_union_of_disjoint hdisj_T_out, hfan.2.2.2.2.1, reg t_sink (hfan.2.1 ht_sink)]
    omega
  have hA₀_layers : A₀_full ⊆ (Icc 1 (i₁ + 2)).biUnion L := by
    refine union_subset ?_ ?_
    · intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp (hT₁_sub hx)
      exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩, hxj⟩
    · intro y hy
      obtain ⟨j, hj, htj⟩ := mem_biUnion.mp (hT₁_sub ht_sink)
      obtain ⟨hj1, hji1⟩ := mem_Icc.mp hj
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL j hj1 (by omega) t_sink htj hy)
      exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hya⟩
  have hA₀_in_ball : A₀_full ⊆ setBall D V T₁ 1 := by
    refine union_subset (setBall_mono D V T₁ (by decide : 0 ≤ 1)) ?_
    intro y hy
    unfold setBall
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hy).1, t_sink, ht_sink, (mem_outN.mp hy).2⟩)
  have hdisj_A₀_N₁ : Disjoint A₀_full N₁ := disjoint_left.mpr fun z hzA hzN₁ => by
    obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 1 z (hA₀_in_ball hzA)
    exact completeFan_no_short_walk_T_to_N free hfan ht hzN₁ (by omega) wk
  have hpunc_disj : ∀ z ∈ A₀_full, ∀ r, r + 1 < q → Disjoint (puncture D V z r) N₁ := by
    intro z hzA r hr
    refine disjoint_left.mpr fun x hxp hxN₁ => ?_
    obtain ⟨t, ht, l, hl, w1⟩ := setBall_walk hfan.2.1 1 z (hA₀_in_ball hzA)
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
    obtain ⟨_, hmr⟩ := mem_Icc.mp hm
    exact completeFan_no_short_walk_T_to_N free hfan ht hxN₁ (by omega) (w1.append (bfs_depth m x hxm))
  have hcf_zero : ∀ S : Finset ℕ, N₁ ⊆ S → completeFansIn D V q S = 1 →
      ∀ z ∈ A₀_full, ∀ r, r + 1 < q → puncture D V z r ⊆ S →
        completeFansIn D V q (puncture D V z r) = 0 := by
    intro S hN₁S hS1 z hzA r hr hpS
    have hdrop := completeFansIn_drop_of_disjoint_base hfan hN₁S hpS (hpunc_disj z hzA r hr)
    omega
  exact ⟨N₁, T₁, A₀_full, i₁, hfan, hB_eq, hi₁_1, hi₁_le, hcf_prev, hN₁_ge, hT₁_sub,
    subset_union_left, hA₀_layers, hA₀_card, hdisj_A₀_N₁, hpunc_disj, hcf_zero⟩

/-- **Bridge Lemma 4b (Exact Disjoint-Two-Set Boost Sum Bound for `i₁`-Split):**
Given base floor `gBase` on `Icc 1 k` and TWO pairwise-disjoint boosted subsets
`B_fan ⊆ (Icc i₁ (k - 1)).biUnion L` (`mFan ≤ gFan j - gBase j`) and
`A₀ ⊆ (Icc 1 a0Max).biUnion L` (`a0Max ≤ k - 1`, `mA0 ≤ gA0 j - gBase j`),
proves `(∑ j ∈ Icc 1 k, (L j).card * gBase j) + m1 * mFan + m2 * mA0 ≤ ∑ j ∈ Icc 1 k, ∑ z ∈ L j, f j z`
(matches BOTH `cCheckI1Std` and `cCheckW6DBranch` with `i1 > 0`!). -/
theorem sum_layer_i1_split_lower {L : ℕ → Finset ℕ} {B_fan A₀ : Finset ℕ}
    {k i₁ a0Max m1 m2 mFan mA0 : ℕ} {f : ℕ → ℕ → ℕ} {gBase gFan gA0 : ℕ → ℕ}
    (hi₁_1 : 1 ≤ i₁) (ha0_k : a0Max ≤ k - 1)
    (hdisj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j))
    (hBsub : B_fan ⊆ (Icc i₁ (k - 1)).biUnion L)
    (hAsub : A₀ ⊆ (Icc 1 a0Max).biUnion L)
    (hDisjBA : Disjoint B_fan A₀)
    (hm1 : m1 ≤ B_fan.card) (hm2 : m2 ≤ A₀.card)
    (hAll : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, gBase j ≤ f j z)
    (hFan : ∀ j ∈ Icc i₁ (k - 1), ∀ z ∈ L j, z ∈ B_fan → gFan j ≤ f j z)
    (hA0 : ∀ j ∈ Icc 1 a0Max, ∀ z ∈ L j, z ∈ A₀ → gA0 j ≤ f j z)
    (hMinFan : ∀ j ∈ Icc i₁ (k - 1), mFan ≤ gFan j - gBase j)
    (hMinA0 : ∀ j ∈ Icc 1 a0Max, mA0 ≤ gA0 j - gBase j) :
    (∑ j ∈ Icc 1 k, (L j).card * gBase j) + m1 * mFan + m2 * mA0 ≤
      ∑ j ∈ Icc 1 k, ∑ z ∈ L j, f j z := by
  have hlayer : ∀ j ∈ Icc 1 k,
      (L j).card * gBase j +
        (if j ∈ Icc i₁ (k - 1) then (L j ∩ B_fan).card * mFan else 0) +
        (if j ∈ Icc 1 a0Max then (L j ∩ A₀).card * mA0 else 0) ≤
      ∑ z ∈ L j, f j z := by
    intro j hj
    let Bf := if j ∈ Icc i₁ (k - 1) then L j ∩ B_fan else ∅
    let Ba := if j ∈ Icc 1 a0Max then L j ∩ A₀ else ∅
    have hBf_sub : Bf ⊆ L j := by dsimp only [Bf]; split_ifs <;> [exact inter_subset_left; exact empty_subset _]
    have hBa_sub : Ba ⊆ L j := by dsimp only [Ba]; split_ifs <;> [exact inter_subset_left; exact empty_subset _]
    have hdisj_fa : Disjoint Bf Ba := by
      dsimp only [Bf, Ba]
      split_ifs
      · exact hDisjBA.mono inter_subset_right inter_subset_right
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    have hUsub : Bf ∪ Ba ⊆ L j := union_subset hBf_sub hBa_sub
    rw [← sum_sdiff hUsub, sum_union hdisj_fa]
    have hrest : (L j \ (Bf ∪ Ba)).card * gBase j ≤ ∑ z ∈ L j \ (Bf ∪ Ba), f j z := by
      calc (L j \ (Bf ∪ Ba)).card * gBase j = ∑ _z ∈ L j \ (Bf ∪ Ba), gBase j := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ L j \ (Bf ∪ Ba), f j z := sum_le_sum fun z hz => hAll j hj z (Finset.mem_sdiff.mp hz).1
    have hbf : Bf.card * (gBase j + mFan) ≤ ∑ z ∈ Bf, f j z := by
      dsimp only [Bf]
      split_ifs with hji
      · calc (L j ∩ B_fan).card * (gBase j + mFan)
            = ∑ _z ∈ L j ∩ B_fan, (gBase j + mFan) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ z ∈ L j ∩ B_fan, f j z := sum_le_sum fun z hz => by
              have ha := hAll j hj z (mem_inter.mp hz).1
              have hb := hFan j hji z (mem_inter.mp hz).1 (mem_inter.mp hz).2
              have hm := hMinFan j hji
              omega
      · simp
    have hba : Ba.card * (gBase j + mA0) ≤ ∑ z ∈ Ba, f j z := by
      dsimp only [Ba]
      split_ifs with hja
      · calc (L j ∩ A₀).card * (gBase j + mA0)
            = ∑ _z ∈ L j ∩ A₀, (gBase j + mA0) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ z ∈ L j ∩ A₀, f j z := sum_le_sum fun z hz => by
              have ha := hAll j hj z (mem_inter.mp hz).1
              have hb := hA0 j hja z (mem_inter.mp hz).1 (mem_inter.mp hz).2
              have hm := hMinA0 j hja
              omega
      · simp
    have hpart := card_sdiff_add_card_eq_card hUsub
    rw [card_union_of_disjoint hdisj_fa] at hpart
    have hBf_card : Bf.card * mFan = if j ∈ Icc i₁ (k - 1) then (L j ∩ B_fan).card * mFan else 0 := by
      dsimp only [Bf]; split_ifs <;> simp
    have hBa_card : Ba.card * mA0 = if j ∈ Icc 1 a0Max then (L j ∩ A₀).card * mA0 else 0 := by
      dsimp only [Ba]; split_ifs <;> simp
    have hmul : (L j).card * gBase j + Bf.card * mFan + Ba.card * mA0 =
        (L j \ (Bf ∪ Ba)).card * gBase j + Bf.card * (gBase j + mFan) + Ba.card * (gBase j + mA0) := by
      rw [← hpart]; ring
    omega
  have hsum_all := sum_le_sum hlayer
  rw [sum_add_distrib, sum_add_distrib] at hsum_all
  have hBsum : ∑ j ∈ Icc 1 k, (if j ∈ Icc i₁ (k - 1) then (L j ∩ B_fan).card * mFan else 0) =
      B_fan.card * mFan := by
    rw [← sum_filter]
    have hflt : (Icc 1 k).filter (fun j => j ∈ Icc i₁ (k - 1)) = Icc i₁ (k - 1) := by
      ext j; simp only [mem_filter, mem_Icc]; omega
    rw [hflt, ← sum_mul]
    congr 1
    have hBeq : B_fan = (Icc i₁ (k - 1)).biUnion (fun j => L j ∩ B_fan) := by
      ext z; simp only [mem_biUnion, mem_inter]
      constructor
      · intro hzB
        obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp (hBsub hzB)
        exact ⟨j, hj, hzj, hzB⟩
      · rintro ⟨_, _, _, hzB⟩; exact hzB
    have hdisjB : Set.PairwiseDisjoint (Icc i₁ (k - 1) : Set ℕ) (fun j => L j ∩ B_fan) :=
      fun i hi j hj hne =>
        (hdisj i j (by have := (mem_Icc.mp hi).1; omega) (by have := (mem_Icc.mp hi).2; omega)
          (by have := (mem_Icc.mp hj).1; omega) (by have := (mem_Icc.mp hj).2; omega) hne).mono
          inter_subset_left inter_subset_left
    conv_rhs => rw [hBeq]
    exact (card_biUnion hdisjB).symm
  have hAsum : ∑ j ∈ Icc 1 k, (if j ∈ Icc 1 a0Max then (L j ∩ A₀).card * mA0 else 0) =
      A₀.card * mA0 := by
    rw [← sum_filter]
    have hflt : (Icc 1 k).filter (fun j => j ∈ Icc 1 a0Max) = Icc 1 a0Max := by
      ext j; simp only [mem_filter, mem_Icc]; omega
    rw [hflt, ← sum_mul]
    congr 1
    have hAeq : A₀ = (Icc 1 a0Max).biUnion (fun j => L j ∩ A₀) := by
      ext z; simp only [mem_biUnion, mem_inter]
      constructor
      · intro hzA
        obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp (hAsub hzA)
        exact ⟨j, hj, hzj, hzA⟩
      · rintro ⟨_, _, _, hzA⟩; exact hzA
    have hdisjA : Set.PairwiseDisjoint (Icc 1 a0Max : Set ℕ) (fun j => L j ∩ A₀) :=
      fun i hi j hj hne =>
        (hdisj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
          (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne).mono
          inter_subset_left inter_subset_left
    conv_rhs => rw [hAeq]
    exact (card_biUnion hdisjA).symm
  rw [hBsum, hAsum] at hsum_all
  have hm1' := Nat.mul_le_mul_right mFan hm1
  have hm2' := Nat.mul_le_mul_right mA0 hm2
  omega

/-! ### 5. Case B (`W4_even`, `k = b - 1`, `N = L_b`): Subcases B1, B2c, B2a, B2b -/

/-- **Case B Fan Extraction:** Whenever `completeFansIn D V q U < completeFansIn D V q (U ∪ N)`
with `Disjoint U N`, extracts a complete fan `(N', T')` with `N' ⊆ U ∪ N`, `(N' ∩ N).Nonempty`,
`N' ∩ U` disjoint from every complete fan inside `U`, and exact fan-vertex surplus
`(q + 1) * completeFansIn D V q U + (q + 1 - (N' ∩ N).card) ≤ (U ∩ fanN D V q).card`! -/
theorem caseB_extract_fan {D : CH.Digraph} {V U N : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hUN : Disjoint U N)
    (hgt : completeFansIn D V q U < completeFansIn D V q (U ∪ N)) :
    ∃ N' T' : Finset ℕ,
      IsCompleteFan D V q N' T' ∧
      N' ⊆ U ∪ N ∧
      1 ≤ (N' ∩ N).card ∧ (N' ∩ N).card ≤ N.card ∧ (N' ∩ N).card ≤ q + 1 ∧
      Disjoint (N' ∩ U) ((completeFanBasesIn D V q U).biUnion id) ∧
      (q + 1) * completeFansIn D V q U + (q + 1 - (N' ∩ N).card) ≤ (U ∩ fanN D V q).card := by
  let Dset := completeFanBasesIn D V q (U ∪ N) \ completeFanBasesIn D V q U
  have hsub_in : completeFanBasesIn D V q U ⊆ completeFanBasesIn D V q (U ∪ N) :=
    completeFanBasesIn_mono subset_union_left
  have hDcard := card_sdiff_add_card_eq_card hsub_in
  have hDpos : 0 < Dset.card := by
    dsimp only [Dset]
    unfold completeFansIn at hgt
    omega
  obtain ⟨N', hN'D⟩ := card_pos.mp hDpos
  obtain ⟨hN'_in, hN'_notU⟩ := Finset.mem_sdiff.mp hN'D
  obtain ⟨hN'_UN, T', hfan⟩ := mem_completeFanBasesIn.mp hN'_in
  have hnot_subU : ¬ (N' ⊆ U) := fun hs => hN'_notU (mem_completeFanBasesIn.mpr ⟨hs, T', hfan⟩)
  obtain ⟨w, hwN', hwnotU⟩ := Finset.not_subset.mp hnot_subU
  have hwN : w ∈ N := (mem_union.mp (hN'_UN hwN')).resolve_left hwnotU
  have hm1 : 1 ≤ (N' ∩ N).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwN', hwN⟩⟩
  have hmN : (N' ∩ N).card ≤ N.card := card_le_card inter_subset_right
  have hmq : (N' ∩ N).card ≤ q + 1 := by
    have := card_le_card (inter_subset_left (s₁ := N') (s₂ := N))
    rw [hfan.2.2.2.1] at this; exact this
  have hsplit_N' : (N' ∩ U).card + (N' ∩ N).card = q + 1 := by
    have heq : (N' ∩ U) ∪ (N' ∩ N) = N' := by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; rcases mem_union.mp (hN'_UN hx) with hxU | hxN
        · exact Or.inl ⟨hx, hxU⟩
        · exact Or.inr ⟨hx, hxN⟩
    have hdisj_int : Disjoint (N' ∩ U) (N' ∩ N) :=
      hUN.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hdisj_int, heq, hfan.2.2.2.1]
  have hdisj_U : Disjoint (N' ∩ U) ((completeFanBasesIn D V q U).biUnion id) :=
    disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨N₀, hN₀, hxN₀⟩ := mem_biUnion.mp hx2
      have hne : N' ≠ N₀ := fun he => hN'_notU (he ▸ hN₀)
      obtain ⟨_, T₀, hfan₀⟩ := mem_completeFanBasesIn.mp hN₀
      exact disjoint_left.mp ((completeFan_disjoint_or_eq hq2 free reg hfan hfan₀).resolve_right hne)
        (mem_inter.mp hx1).1 hxN₀
  have hN'U_sub : N' ∩ U ⊆ U ∩ fanN D V q := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_fanN_of_fan hfan (mem_inter.mp hx).1⟩
  have hcap : (q + 1) * completeFansIn D V q U + (q + 1 - (N' ∩ N).card) ≤ (U ∩ fanN D V q).card := by
    have hsub := union_subset completeFanBasesIn_biUnion_sub hN'U_sub
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj_U.symm, completeFanBasesIn_biUnion_card hq2 free reg] at hc
    omega
  exact ⟨N', T', hfan, hN'_UN, hm1, hmN, hmq, hdisj_U, hcap⟩

/-- **Case B Subcase B1 (`m = q + 1`, so `N' = N`):**
Impossible for ALL `q ≥ 9` whenever `N.card ≤ q + 1`, `T.card ≤ q`, `¬ IsCompleteFan D V q N T`,
and `U.card ≤ (q + 1) * (q / 2 - 1)` (4-line proof via `BiregularAllQ.pAlt_all_ge_9`)! -/
theorem caseB1_impossible {D : CH.Digraph} {V U N T N' T' : Finset ℕ} {q : ℕ}
    (hq9 : 9 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (hNle : N.card ≤ q + 1) (hTle : T.card ≤ q)
    (noPairFan : ¬ IsCompleteFan D V q N T)
    (hUle : U.card ≤ (q + 1) * (q / 2 - 1))
    (hfan : IsCompleteFan D V q N' T') (hm : (N' ∩ N).card = q + 1) :
    False := by
  have hN'_eq_int : N' ∩ N = N' := eq_of_subset_of_card_le inter_subset_left (by rw [hm, hfan.2.2.2.1])
  have hN_eq_int : N' ∩ N = N := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hN'_eq_N : N' = N := hN'_eq_int.symm.trans hN_eq_int
  rw [hN'_eq_N] at hfan
  have hnot_sub : ¬ (T' ⊆ T) := fun hsub => by
    have hTeq : T' = T := eq_of_subset_of_card_le hsub (by rw [hfan.2.2.2.2.1]; omega)
    exact noPairFan (hTeq ▸ hfan)
  obtain ⟨u₀, hu₀T', hu₀notT⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨w, hwN⟩ := card_pos.mp (by rw [hfan.2.2.2.1]; exact Nat.succ_pos q : 0 < N.card)
  have hu₀_notN : u₀ ∉ N := disjoint_right.mp hfan.2.2.1 hu₀T'
  have hu₀U : u₀ ∈ U := by
    have hmem := closedN w hwN ((hfan.2.2.2.2.2 w hwN).2 hu₀T')
    rcases mem_union.mp hmem with hUN | hT
    · exact (mem_union.mp hUN).resolve_right hu₀_notN
    · exact (hu₀notT hT).elim
  have hdisj_ball : Disjoint (ball D V u₀ (q - 1)) N :=
    completeFan_ball_disjoint_N (by omega) free hfan hu₀T'
  have hwalk_U : ∀ m x, m ≤ q - 1 → Walk D V u₀ x m → x ∈ U := by
    intro m
    induction m with
    | zero => intro x _ wk; cases wk; exact hu₀U
    | succ m ih =>
      intro x hm wk
      have hxV : x ∈ V := by
        cases wk with
        | step hv _ wk' =>
          have hrec : ∀ {a b n}, a ∈ V → Walk D V a b n → b ∈ V := by
            intro a b n ha wk0
            induction wk0 with
            | refl => exact ha
            | step hv' _ _ ih' => exact ih' hv'
          exact hrec hv wk'
      have hx_ball : x ∈ ball D V u₀ (q - 1) := mem_ball.mpr ⟨hxV, m + 1, hm, wk⟩
      have hx_notN : x ∉ N := disjoint_left.mp hdisj_ball hx_ball
      have hsplit : ∀ {a b n}, Walk D V a b (n + 1) →
          a ∈ V → ∃ y ∈ V, Walk D V a y n ∧ D y b = true := by
        intro a b n wk0 ha
        induction n generalizing a with
        | zero =>
          cases wk0 with
          | step _ hab w0 => cases w0; exact ⟨a, ha, .refl a, hab⟩
        | succ n ihn =>
          cases wk0 with
          | step hc hac w' =>
            obtain ⟨y, hyV, wy, hyb⟩ := ihn w' hc
            exact ⟨y, hyV, .step hc hac wy, hyb⟩
      obtain ⟨y, _, wy, hyx⟩ := hsplit wk (hfan.2.1 hu₀T')
      have hyU : y ∈ U := ih y (by omega) wy
      exact (mem_union.mp (closedU y hyU (mem_outN.mpr ⟨hxV, hyx⟩))).resolve_right hx_notN
  have hball_U : ball D V u₀ (q / 2) ⊆ U := fun x hx => by
    obtain ⟨_, m, hm, wk⟩ := mem_ball.mp hx
    exact hwalk_U m x (by omega) wk
  have hcard_ball := card_le_card hball_U
  rw [ball_card_puncture (hfan.2.1 hu₀T') (q / 2)] at hcard_ball
  have hpalt := pAlt_all_ge_9 hq9 free reg (q / 2) (by omega) u₀ (hfan.2.1 hu₀T')
  have hmul : (q + 1) * (q / 2) = (q + 1) * (q / 2 - 1) + (q + 1) := by
    conv_lhs => rw [show q / 2 = (q / 2 - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **Case B Subcase B2c (`m = N.card ≤ q`):**
Forces `U ∪ N` to be out-closed of size `≤ q * q`, contradicting `outClosed_card_gt_q_sq`! -/
theorem caseB2c_impossible {D : CH.Digraph} {V U N N' T' : Finset ℕ} {q : ℕ}
    (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hUV : U ⊆ V) (hNV : N ⊆ V) (hUN : Disjoint U N)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (hNle : N.card ≤ q) (hUN_le : U.card + N.card ≤ q * q)
    (hfan : IsCompleteFan D V q N' T') (hN'sub : N' ⊆ U ∪ N)
    (hm : (N' ∩ N).card = N.card) :
    False := by
  have hN_sub_N' : N ⊆ N' := by
    have heq : N' ∩ N = N := eq_of_subset_of_card_le inter_subset_right hm.ge
    rw [← heq]; exact inter_subset_left
  have hnot_sub : ¬ (N' ⊆ N) := fun hsub => by
    have := card_le_card hsub; rw [hfan.2.2.2.1] at this; omega
  obtain ⟨uStar, huStarN', huStarNotN⟩ := Finset.not_subset.mp hnot_sub
  have huStarU : uStar ∈ U := (mem_union.mp (hN'sub huStarN')).resolve_right huStarNotN
  have hT'_UN : T' ⊆ U ∪ N := (hfan.2.2.2.2.2 uStar huStarN').2.trans (closedU uStar huStarU)
  have hclosed_UN : ∀ v ∈ U ∪ N, outN D V v ⊆ U ∪ N := by
    intro v hv
    rcases mem_union.mp hv with hvU | hvN
    · exact closedU v hvU
    · have hvN' : v ∈ N' := hN_sub_N' hvN
      obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp (hfan.2.2.2.2.2 v hvN').1
      have hw1_out : w1 ∈ outN D N' v := by rw [hw1_eq]; exact mem_singleton_self w1
      have hw1N' : w1 ∈ N' := (mem_outN.mp hw1_out).1
      have hw1_notT' : w1 ∉ T' := disjoint_left.mp hfan.2.2.1 hw1N'
      have hsub : insert w1 T' ⊆ outN D V v :=
        insert_subset (mem_outN.mpr ⟨hfan.1 hw1N', (mem_outN.mp hw1_out).2⟩) (hfan.2.2.2.2.2 v hvN').2
      have hcard : (insert w1 T').card = (outN D V v).card := by
        rw [card_insert_of_notMem hw1_notT', hfan.2.2.2.2.1, reg v (hfan.1 hvN')]
      have heq : outN D V v = insert w1 T' := (eq_of_subset_of_card_le hsub hcard.ge).symm
      rw [heq]
      exact insert_subset (hN'sub hw1N') hT'_UN
  have hUN_ne : (U ∪ N).Nonempty := ⟨uStar, mem_union_left _ huStarU⟩
  have hgt := outClosed_card_gt_q_sq free (union_subset hUV hNV) hUN_ne hclosed_UN
    (fun v hv => by rw [reg v (union_subset hUV hNV hv)]; omega)
  rw [card_union_of_disjoint hUN] at hgt
  omega

private theorem walk_in_outClosed_gsb {D : CH.Digraph} {V W : Finset ℕ}
    (hclosed : ∀ u ∈ W, outN D V u ⊆ W) :
    ∀ {u x m}, u ∈ W → Walk D V u x m → Walk D W u x m ∧ x ∈ W
  | u, _, 0, hu, .refl _ => ⟨.refl u, hu⟩
  | u, _x, _ + 1, hu, .step hv huv wk =>
      have hvW : _ ∈ W := hclosed u hu (mem_outN.mpr ⟨hv, huv⟩)
      have ⟨wkW, hxW⟩ := walk_in_outClosed_gsb hclosed hvW wk
      ⟨.step hvW huv wkW, hxW⟩

private theorem walk_mono_set_gsb {D : CH.Digraph} {W V : Finset ℕ} (hWV : W ⊆ V) :
    ∀ {u x m}, Walk D W u x m → Walk D V u x m
  | _, _, _, .refl u => .refl u
  | _, _, _, .step hv huv wk => .step (hWV hv) huv (walk_mono_set_gsb hWV wk)

private theorem ball_eq_of_outClosed_gsb {D : CH.Digraph} {V W : Finset ℕ}
    (hWV : W ⊆ V) (hclosed : ∀ u ∈ W, outN D V u ⊆ W)
    {v : ℕ} (hv : v ∈ W) (s : ℕ) :
    ball D W v s = ball D V v s := by
  ext x
  simp only [mem_ball]
  constructor
  · rintro ⟨hxW, m, hm, wk⟩
    exact ⟨hWV hxW, m, hm, walk_mono_set_gsb hWV wk⟩
  · rintro ⟨_, m, hm, wk⟩
    obtain ⟨wkW, hxW⟩ := walk_in_outClosed_gsb hclosed hv wk
    exact ⟨hxW, m, hm, wkW⟩

set_option maxHeartbeats 800000 in
/-- **Case B Subcase B2a (`Weapon4And5` 3-Line Extension for ALL Even `q ≥ 6`):**
Extends `Weapon4And5.ballWalk_shifted_allow` so that every vertex `v ∈ V` may satisfy EITHER
the standard `Weapon4And5` condition OR the Case B2a condition (`1` extra `-1` penalty at `bw`,
compensated by `+(q + 1 - m)` extra fan vertices in `P(v, aw) ∩ fanN` with `m ≤ q / 2`),
achieving strictly positive KL numerator `c² + c + aw * (q + 1 - 2m) > 0` (`v ∉ fanN`)
and `c² + c + aw² + aw + aw * (q + 1 - 2m) > 0` (`w ∈ fanN`)! -/
theorem ballWalk_shifted_even_caseB2a {D : CH.Digraph} {V fanN : Finset ℕ} {q : ℕ}
    (hq6 : 6 ≤ q) (heven : q % 2 = 0)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hnonfan : ∀ v ∈ V, v ∉ fanN →
      (∃ c : ℕ, c ≤ q - (q / 2 - 1) ∧
        (q + 1) * c ≤ (puncture D V v (q / 2 - 1) ∩ fanN).card ∧
        (q + 1) * (q / 2 - 1) - c ≤ (puncture D V v (q / 2 - 1)).card ∧
        (q + 1) * (q - (q / 2 - 1)) - c - 1 ≤ (puncture D V v (q - (q / 2 - 1))).card) ∨
      (∃ c m : ℕ, c ≤ q - (q / 2 - 1) ∧ m ≤ q / 2 ∧
        (q + 1) * c + (q + 1 - m) ≤ (puncture D V v (q / 2 - 1) ∩ fanN).card ∧
        (q + 1) * (q / 2 - 1) - c ≤ (puncture D V v (q / 2 - 1)).card ∧
        (q + 1) * (q - (q / 2 - 1)) - c - 2 ≤ (puncture D V v (q - (q / 2 - 1))).card))
    (hfan : ∀ w ∈ V, w ∈ fanN →
      (∃ c : ℕ, c ≤ q - (q / 2 - 1) ∧
        (q / 2 - 1) + (q + 1) * c ≤ (puncture D V w (q / 2 - 1) ∩ fanN).card ∧
        (q + 1) * (q / 2 - 1) + (q / 2 - 2) - c ≤ (puncture D V w (q / 2 - 1)).card ∧
        (q + 1) * (q - (q / 2 - 1)) + (q / 2 - 1) - c ≤ (puncture D V w (q - (q / 2 - 1))).card) ∨
      (∃ c m : ℕ, c ≤ q - (q / 2 - 1) ∧ m ≤ q / 2 ∧
        (q / 2 - 1) + (q + 1) * c + (q + 1 - m) ≤ (puncture D V w (q / 2 - 1) ∩ fanN).card ∧
        (q + 1) * (q / 2 - 1) + (q / 2 - 2) - c ≤ (puncture D V w (q / 2 - 1)).card ∧
        (q + 1) * (q - (q / 2 - 1)) + (q / 2 - 2) - c ≤ (puncture D V w (q - (q / 2 - 1))).card))
    (hsmall_eq : ∀ v ∈ V, puncture D V v (q / 2 - 1) ∩ fanN = ∅ →
      (q + 1) * (q - 2 * (q / 2 - 1)) ≤ (puncture D V v (q - 2 * (q / 2 - 1))).card) :
    q * (q + 1) < V.card := by
  classical
  set aw := q / 2 - 1
  set bw := q - aw
  set r := q + 1
  set M₁ : ℕ := r * aw
  set M₂ : ℕ := r * bw
  have haw2 : 2 ≤ aw := by dsimp only [aw]; omega
  have haw_le_bw : aw ≤ bw := by dsimp only [aw, bw]; omega
  have hq_eq : aw + bw = q := by dsimp only [aw, bw]; omega
  have hbw_le_2aw : bw ≤ 2 * aw := by dsimp only [aw, bw]; omega
  have hMsum : M₁ + M₂ = q * r := by
    dsimp only [M₁, M₂]; rw [← Nat.mul_add, hq_eq, Nat.mul_comm]
  have hppos : ∀ v ∈ V, 0 < (puncture D V v aw).card := by
    intro v hv
    have h1 : q + 1 ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : (puncture D V v 1).card ≤ (puncture D V v aw).card := card_le_card (puncture_mono (by omega))
    omega
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by dsimp only [M₁, r]; nlinarith only [hq6, haw2])
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ ballKernel D V aw v w := by
    intro v _ w _; unfold ballKernel; split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V aw v w = 1 := by
    intro v hv
    unfold ballKernel
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hflt : V.filter (fun w => w ∈ puncture D V v aw) = puncture D V v aw := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    have hpR : ((puncture D V v aw).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hppos v hv).ne'
    rw [hflt, mul_one_div_cancel hpR]
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  let αN : ℕ := 2 * aw
  let αR : ℝ := (αN : ℝ)
  have hαR_eq : αR = 2 * (aw : ℝ) := by dsimp only [αR, αN]; push_cast; rfl
  have hαR_pos : (0 : ℝ) < αR := Nat.cast_pos.mpr (by dsimp only [αN]; omega)
  let φ : ℕ → ℝ := fun x => if x ∈ fanN then αR else 0
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by dsimp only [φ]; split_ifs <;> [exact hαR_pos.le; exact le_rfl]
  let L : ℕ → ℝ := fun v =>
    ((((puncture D V v bw).card : ℝ) - (M₂ : ℝ)) +
        (M₁ : ℝ) * Real.log (((puncture D V v aw).card : ℝ) / (M₁ : ℝ))) +
      ((∑ w ∈ V, ballKernel D V aw v w * φ w) - φ v)
  have hKφ_eq : ∀ v ∈ V, ∑ w ∈ V, ballKernel D V aw v w * φ w =
      (∑ x ∈ puncture D V v aw, φ x) / ((puncture D V v aw).card : ℝ) := by
    intro v hv
    have h1 : ∀ w ∈ V, ballKernel D V aw v w * φ w =
        if w ∈ puncture D V v aw then φ w / ((puncture D V v aw).card : ℝ) else 0 := by
      intro w _; unfold ballKernel; split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter, ← sum_div]
    congr 2
    ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
  have hsum_φ_lb : ∀ v ∈ V,
      ((puncture D V v aw ∩ fanN).card : ℝ) * αR ≤ ∑ x ∈ puncture D V v aw, φ x := by
    intro v _
    calc ((puncture D V v aw ∩ fanN).card : ℝ) * αR
        = ∑ _x ∈ puncture D V v aw ∩ fanN, αR := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ puncture D V v aw ∩ fanN, φ x :=
          sum_congr rfl fun x hx => by dsimp only [φ]; rw [ite_eq_left (mem_inter.mp hx).2]
      _ ≤ ∑ x ∈ puncture D V v aw, φ x :=
          sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => hφ_nn x
  have hM1R : (M₁ : ℝ) = (r : ℝ) * (aw : ℝ) := by dsimp only [M₁]; push_cast; rfl
  have hM2R : (M₂ : ℝ) = (r : ℝ) * (bw : ℝ) := by dsimp only [M₂]; push_cast; rfl
  have hrR : (r : ℝ) = (q : ℝ) + 1 := by dsimp only [r]; push_cast; rfl
  have h2M1_eq : 2 * (M₁ : ℝ) = (r : ℝ) * αR := by rw [hM1R, hαR_eq]; ring
  have hawR2 : (2 : ℝ) ≤ (aw : ℝ) := by exact_mod_cast haw2
  have hqR6 : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq6
  have hbw_le_α : (M₂ : ℝ) ≤ (r : ℝ) * αR := by
    rw [hM2R, hαR_eq]
    have h1 : (bw : ℝ) ≤ 2 * (aw : ℝ) := by exact_mod_cast hbw_le_2aw
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith only [h1, hr_nn]
  have hlocal : ∀ v ∈ V, (-1 : ℝ) ≤ L v ∧
      (L v = -1 → (puncture D V v aw).card = M₁ ∧ (puncture D V v bw).card = M₂ - 1 ∧
        puncture D V v aw ∩ fanN = ∅) := by
    intro v hv
    dsimp only [L]
    rw [hKφ_eq v hv]
    set m1 := (puncture D V v aw).card
    set mhi := (puncture D V v bw).card
    have hm_pos : (0 : ℝ) < (m1 : ℝ) := Nat.cast_pos.mpr (hppos v hv)
    have hm_le_mhi : m1 ≤ mhi := card_le_card (puncture_mono haw_le_bw)
    have hlog_lb : 1 - (M₁ : ℝ) / (m1 : ℝ) ≤ Real.log ((m1 : ℝ) / (M₁ : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hM1_pos hm_pos)
      have hinv : Real.log ((m1 : ℝ) / (M₁ : ℝ)) = -Real.log ((M₁ : ℝ) / (m1 : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      linarith only [h1, hinv]
    have hK_lb : ((puncture D V v aw ∩ fanN).card : ℝ) * αR / (m1 : ℝ) ≤
        (∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) :=
      div_le_div_of_nonneg_right (hsum_φ_lb v hv) hm_pos.le
    by_cases hvf : v ∈ fanN
    · -- `v ∈ fanN` (`φ v = αR`): strictly `-1 < L v` in BOTH standard and Case B2a!
      have hφv : φ v = αR := by dsimp only [φ]; rw [ite_eq_left hvf]
      rcases hfan v hv hvf with
        ⟨c, hc_le, hcap, hm_lo, hmhi_lo⟩ | ⟨c, m, hc_le, hm_le, hcap, hm_lo, hmhi_lo⟩
      · -- Standard `Weapon4And5` fan branch
        have hK_c : (((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR) / (m1 : ℝ) ≤
            (∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) := by
          have h1 : ((aw : ℝ) + (r : ℝ) * (c : ℝ)) ≤ ((puncture D V v aw ∩ fanN).card : ℝ) := by
            exact_mod_cast hcap
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hαR_pos.le) hm_pos.le).trans hK_lb
        have hbw_le_q : bw ≤ q := by dsimp only [bw]; omega
        have hm_lbR : (M₁ : ℝ) + ((aw : ℝ) - 1) - (c : ℝ) ≤ (m1 : ℝ) := by
          have hsub : c ≤ M₁ + (aw - 1) := by dsimp only [M₁, r]; nlinarith only [hq6, haw2, hbw_le_q, hc_le]
          have hcast : ((M₁ + (aw - 1) - c : ℕ) : ℝ) ≤ (m1 : ℝ) := by
            have : q / 2 - 2 = aw - 1 := by dsimp only [aw]; omega
            rw [this] at hm_lo; exact_mod_cast hm_lo
          rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ aw), Nat.cast_one] at hcast
          linarith only [hcast]
        have hmhi_lbR : (M₂ : ℝ) + (aw : ℝ) - (c : ℝ) ≤ (mhi : ℝ) := by
          have hsub : c ≤ M₂ + aw := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw, hc_le]
          have hcast : ((M₂ + aw - c : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
          rw [Nat.cast_sub hsub, Nat.cast_add] at hcast; linarith only [hcast]
        have hcR0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        have hbwR_le : (c : ℝ) ≤ 2 * (aw : ℝ) := by exact_mod_cast (hc_le.trans hbw_le_2aw)
        have hcoeff_pos : (0 : ℝ) < (aw : ℝ) - (c : ℝ) + (M₁ : ℝ) - αR + 1 := by
          rw [hM1R, hrR, hαR_eq]; nlinarith only [hqR6, hawR2, hbwR_le]
        have hnum_pos : (0 : ℝ) < (m1 : ℝ) * ((aw : ℝ) - (c : ℝ) + (M₁ : ℝ) - αR + 1) -
            (M₁ : ℝ) * (M₁ : ℝ) + ((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR := by
          have hstep1 := mul_le_mul_of_nonneg_right hm_lbR hcoeff_pos.le
          have hdiff : ((M₁ : ℝ) + ((aw : ℝ) - 1) - (c : ℝ)) *
                ((aw : ℝ) - (c : ℝ) + (M₁ : ℝ) - αR + 1) -
              (M₁ : ℝ) * (M₁ : ℝ) + ((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR =
              (c : ℝ) * ((r : ℝ) * αR - 2 * (M₁ : ℝ)) + (c : ℝ) * (c : ℝ) +
                (aw : ℝ) * (aw : ℝ) + 2 * (aw : ℝ) - 1 := by rw [hαR_eq]; ring
          have hpos : (0 : ℝ) < (c : ℝ) * ((r : ℝ) * αR - 2 * (M₁ : ℝ)) +
              (c : ℝ) * (c : ℝ) + (aw : ℝ) * (aw : ℝ) + 2 * (aw : ℝ) - 1 := by
            rw [← h2M1_eq]; nlinarith only [hawR2, hcR0]
          linarith only [hstep1, hdiff, hpos]
        have hdiv_pos : (0 : ℝ) < ((aw : ℝ) - (c : ℝ)) + (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m1 : ℝ)) +
            (((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR) / (m1 : ℝ) - αR + 1 := by
          have heq : ((aw : ℝ) - (c : ℝ)) + (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m1 : ℝ)) +
              (((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR) / (m1 : ℝ) - αR + 1 =
              ((m1 : ℝ) * ((aw : ℝ) - (c : ℝ) + (M₁ : ℝ) - αR + 1) -
                (M₁ : ℝ) * (M₁ : ℝ) + ((aw : ℝ) + (r : ℝ) * (c : ℝ)) * αR) / (m1 : ℝ) := by
            field_simp [hm_pos.ne']; ring
          rw [heq]; exact div_pos hnum_pos hm_pos
        have hmul_log := mul_le_mul_of_nonneg_left hlog_lb hM1_pos.le
        have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ))) +
            ((∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) - φ v) := by
          rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hmul_log, hK_c]
        exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
      · -- Case B2a fan branch (`c² + c + aw² + aw + aw * (q + 1 - 2m) > 0`)!
        have hmr : m ≤ r := by dsimp only [r]; omega
        have hK_cm : (((aw : ℝ) + (r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR) / (m1 : ℝ) ≤
            (∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) := by
          have h1 : ((aw + r * c + (r - m) : ℕ) : ℝ) ≤ ((puncture D V v aw ∩ fanN).card : ℝ) := by
            exact_mod_cast hcap
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmr] at h1
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hαR_pos.le) hm_pos.le).trans hK_lb
        have hbw_le_q : bw ≤ q := by dsimp only [bw]; omega
        have hm_lbR : (M₁ : ℝ) + ((aw : ℝ) - 1) - (c : ℝ) ≤ (m1 : ℝ) := by
          have hsub : c ≤ M₁ + (aw - 1) := by dsimp only [M₁, r]; nlinarith only [hq6, haw2, hbw_le_q, hc_le]
          have hcast : ((M₁ + (aw - 1) - c : ℕ) : ℝ) ≤ (m1 : ℝ) := by
            have : q / 2 - 2 = aw - 1 := by dsimp only [aw]; omega
            rw [this] at hm_lo; exact_mod_cast hm_lo
          rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ aw), Nat.cast_one] at hcast
          linarith only [hcast]
        have hmhi_lbR : (M₂ : ℝ) + ((aw : ℝ) - 1) - (c : ℝ) ≤ (mhi : ℝ) := by
          have hsub : c ≤ M₂ + (aw - 1) := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw, hc_le]
          have hcast : ((M₂ + (aw - 1) - c : ℕ) : ℝ) ≤ (mhi : ℝ) := by
            have : q / 2 - 2 = aw - 1 := by dsimp only [aw]; omega
            rw [this] at hmhi_lo; exact_mod_cast hmhi_lo
          rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ aw), Nat.cast_one] at hcast
          linarith only [hcast]
        have hcR0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        have hbwR_le : (c : ℝ) ≤ 2 * (aw : ℝ) := by exact_mod_cast (hc_le.trans hbw_le_2aw)
        have h2m_le_q : 2 * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ q)
        have hcoeff_pos : (0 : ℝ) < (M₁ : ℝ) - (aw : ℝ) - (c : ℝ) := by
          rw [hM1R, hrR]; nlinarith only [hqR6, hawR2, hbwR_le]
        have hnum_pos : (0 : ℝ) < (m1 : ℝ) * ((M₁ : ℝ) - (aw : ℝ) - (c : ℝ)) -
            (M₁ : ℝ) * (M₁ : ℝ) + ((aw : ℝ) + (r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR := by
          have hstep1 := mul_le_mul_of_nonneg_right hm_lbR hcoeff_pos.le
          have hdiff : ((M₁ : ℝ) + ((aw : ℝ) - 1) - (c : ℝ)) * ((M₁ : ℝ) - (aw : ℝ) - (c : ℝ)) -
              (M₁ : ℝ) * (M₁ : ℝ) + ((aw : ℝ) + (r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR =
              (c : ℝ) * (c : ℝ) + (c : ℝ) + (aw : ℝ) * (aw : ℝ) + (aw : ℝ) +
                (aw : ℝ) * ((q : ℝ) + 1 - 2 * (m : ℝ)) := by
            rw [hM1R, hαR_eq, hrR]; ring
          have hpos : (0 : ℝ) < (c : ℝ) * (c : ℝ) + (c : ℝ) + (aw : ℝ) * (aw : ℝ) + (aw : ℝ) +
              (aw : ℝ) * ((q : ℝ) + 1 - 2 * (m : ℝ)) := by
            nlinarith only [hcR0, hawR2, h2m_le_q]
          linarith only [hstep1, hdiff, hpos]
        have hdiv_pos : (0 : ℝ) < ((aw : ℝ) - 1 - (c : ℝ)) + (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m1 : ℝ)) +
            (((aw : ℝ) + (r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR) / (m1 : ℝ) - αR + 1 := by
          have heq : ((aw : ℝ) - 1 - (c : ℝ)) + (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m1 : ℝ)) +
              (((aw : ℝ) + (r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR) / (m1 : ℝ) - αR + 1 =
              ((m1 : ℝ) * ((M₁ : ℝ) - (aw : ℝ) - (c : ℝ)) - (M₁ : ℝ) * (M₁ : ℝ) +
                ((aw : ℝ) + (r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR) / (m1 : ℝ) := by
            rw [hαR_eq]; field_simp [hm_pos.ne']; ring
          rw [heq]; exact div_pos hnum_pos hm_pos
        have hmul_log := mul_le_mul_of_nonneg_left hlog_lb hM1_pos.le
        have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ))) +
            ((∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) - φ v) := by
          rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hmul_log, hK_cm]
        exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
    · -- `v ∉ fanN` (`φ v = 0`):
      have hφv : φ v = 0 := by dsimp only [φ]; rw [ite_eq_right hvf]
      rcases hnonfan v hv hvf with
        ⟨c, hc_le, hcap, hm_lo, hmhi_lo⟩ | ⟨c, m, hc_le, hm_le, hcap, hm_lo, hmhi_lo⟩
      · -- Standard `Weapon4And5` non-fan branch
        have hK_c : ((r : ℝ) * (c : ℝ) * αR) / (m1 : ℝ) ≤
            (∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) := by
          have h1 : (r : ℝ) * (c : ℝ) ≤ ((puncture D V v aw ∩ fanN).card : ℝ) := by exact_mod_cast hcap
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hαR_pos.le) hm_pos.le).trans hK_lb
        have hK_nn : (0 : ℝ) ≤ (∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) :=
          div_nonneg (sum_nonneg fun x _ => hφ_nn x) hm_pos.le
        by_cases hgood : M₂ ≤ mhi ∧ M₁ ≤ m1
        · have hmhiR : (M₂ : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hgood.1
          have hmR : (M₁ : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hgood.2
          have hMlog_nn : 0 ≤ (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ)) :=
            mul_nonneg hM1_pos.le (Real.log_nonneg ((one_le_div hM1_pos).mpr hmR))
          have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ))) +
              ((∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) - φ v) := by
            rw [hφv]; linarith only [hmhiR, hMlog_nn, hK_nn]
          exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
        · have hbw_le_q : bw ≤ q := by dsimp only [bw]; omega
          have hm_lbR : (M₁ : ℝ) - (c : ℝ) ≤ (m1 : ℝ) := by
            have hsub : c ≤ M₁ := by dsimp only [M₁, r]; nlinarith only [hq6, haw2, hbw_le_q, hc_le]
            have hcast : ((M₁ - c : ℕ) : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm_lo
            rw [Nat.cast_sub hsub] at hcast; exact hcast
          have hmhi_lbR : (M₂ : ℝ) - (c : ℝ) - 1 ≤ (mhi : ℝ) := by
            have hsub1 : c + 1 ≤ M₂ := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw, hc_le]
            have hcast : ((M₂ - c - 1 : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
            rw [Nat.cast_sub (by omega : 1 ≤ M₂ - c), Nat.cast_sub (by omega : c ≤ M₂), Nat.cast_one] at hcast
            exact hcast
          by_cases hmlt : m1 < M₁
          · have hc1 : 1 ≤ c := by omega
            have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
            have hm_lt_M1R : (m1 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hmlt
            have hnum_pos : (0 : ℝ) < (r : ℝ) * (c : ℝ) * αR - (M₁ : ℝ) * (c : ℝ) - (c : ℝ) * (m1 : ℝ) := by
              have heq : (r : ℝ) * (c : ℝ) * αR - (M₁ : ℝ) * (c : ℝ) - (c : ℝ) * (m1 : ℝ) =
                  (c : ℝ) * ((M₁ : ℝ) - (m1 : ℝ)) := by
                have := h2M1_eq; nlinarith only [this]
              rw [heq]; exact mul_pos (by linarith only [hcR1]) (by linarith only [hm_lt_M1R])
            have hlog_c : -(M₁ : ℝ) * (c : ℝ) / (m1 : ℝ) ≤ (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hlog_lb hM1_pos.le
              have h2 : -(M₁ : ℝ) * (c : ℝ) / (m1 : ℝ) ≤ (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m1 : ℝ)) := by
                rw [show (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m1 : ℝ)) = (M₁ : ℝ) * ((m1 : ℝ) - (M₁ : ℝ)) / (m1 : ℝ)
                  by field_simp [hm_pos.ne']]
                refine div_le_div_of_nonneg_right ?_ hm_pos.le
                nlinarith only [hm_lbR, hM1_pos]
              exact h2.trans h1
            have hdiv_pos : (0 : ℝ) < -((c : ℝ) + 1) + (-(M₁ : ℝ) * (c : ℝ) / (m1 : ℝ)) +
                ((r : ℝ) * (c : ℝ) * αR) / (m1 : ℝ) + 1 := by
              have heq : -((c : ℝ) + 1) + (-(M₁ : ℝ) * (c : ℝ) / (m1 : ℝ)) +
                  ((r : ℝ) * (c : ℝ) * αR) / (m1 : ℝ) + 1 =
                  ((r : ℝ) * (c : ℝ) * αR - (M₁ : ℝ) * (c : ℝ) - (c : ℝ) * (m1 : ℝ)) / (m1 : ℝ) := by
                field_simp [hm_pos.ne']; ring
              rw [heq]; exact div_pos hnum_pos hm_pos
            have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ))) +
                ((∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) - φ v) := by
              rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hlog_c, hK_c]
            exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
          · have hmge : M₁ ≤ m1 := by omega
            have hmhilt : mhi < M₂ := by omega
            have hmR : (M₁ : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hmge
            have hmltR : (m1 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (lt_of_le_of_lt hm_le_mhi hmhilt)
            have hlog_nn : 0 ≤ (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ)) :=
              mul_nonneg hM1_pos.le (Real.log_nonneg ((one_le_div hM1_pos).mpr hmR))
            by_cases hc0 : c = 0
            · have hmhi_eq : mhi = M₂ - 1 := by omega
              have hmhiR_eq : (mhi : ℝ) - (M₂ : ℝ) = -1 := by
                have h1 : 1 ≤ M₂ := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw]
                rw [hmhi_eq, Nat.cast_sub h1, Nat.cast_one]; ring
              have hge : (-1 : ℝ) ≤ (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ))) +
                  ((∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) - φ v) := by
                rw [hφv, hmhiR_eq]; linarith only [hlog_nn, hK_nn]
              refine ⟨hge, fun heq => ⟨?_, hmhi_eq, ?_⟩⟩
              · by_contra hne_m
                have hmg : M₁ < m1 := by omega
                have hgt1 : (1 : ℝ) < (m1 : ℝ) / (M₁ : ℝ) :=
                  (one_lt_div hM1_pos).mpr (by exact_mod_cast hmg)
                have hlog_pos : (0 : ℝ) < (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ)) :=
                  mul_pos hM1_pos (Real.log_pos hgt1)
                rw [hφv, hmhiR_eq] at heq; linarith only [heq, hlog_pos, hK_nn]
              · by_contra hne_emp
                have hpos_card : (0 : ℝ) < ((puncture D V v aw ∩ fanN).card : ℝ) :=
                  Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hne_emp))
                have hK_pos : (0 : ℝ) < (∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) :=
                  lt_of_lt_of_le (div_pos (mul_pos hpos_card hαR_pos) hm_pos) hK_lb
                rw [hφv, hmhiR_eq] at heq; linarith only [heq, hlog_nn, hK_pos]
            · have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
              have h2 : (m1 : ℝ) < (r : ℝ) * αR := lt_of_lt_of_le hmltR hbw_le_α
              have hnum_pos : (0 : ℝ) < (c : ℝ) * ((r : ℝ) * αR - (m1 : ℝ)) :=
                mul_pos (by linarith only [hcR1]) (by linarith only [h2])
              have hdiv_pos : (0 : ℝ) < -((c : ℝ) + 1) + ((r : ℝ) * (c : ℝ) * αR) / (m1 : ℝ) + 1 := by
                have heq : -((c : ℝ) + 1) + ((r : ℝ) * (c : ℝ) * αR) / (m1 : ℝ) + 1 =
                    ((c : ℝ) * ((r : ℝ) * αR - (m1 : ℝ))) / (m1 : ℝ) := by
                  field_simp [hm_pos.ne']; ring
                rw [heq]; exact div_pos hnum_pos hm_pos
              have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ))) +
                  ((∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) - φ v) := by
                rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hlog_nn, hK_c]
              exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
      · -- Case B2a non-fan branch (`c² + c + aw * (q + 1 - 2m) > 0` for ALL `m1 ≥ M₁ - c`)!
        have hmr : m ≤ r := by dsimp only [r]; omega
        have hK_cm : (((r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR) / (m1 : ℝ) ≤
            (∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) := by
          have h1 : ((r * c + (r - m) : ℕ) : ℝ) ≤ ((puncture D V v aw ∩ fanN).card : ℝ) := by
            exact_mod_cast hcap
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hmr] at h1
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hαR_pos.le) hm_pos.le).trans hK_lb
        have hbw_le_q : bw ≤ q := by dsimp only [bw]; omega
        have hm_lbR : (M₁ : ℝ) - (c : ℝ) ≤ (m1 : ℝ) := by
          have hsub : c ≤ M₁ := by dsimp only [M₁, r]; nlinarith only [hq6, haw2, hbw_le_q, hc_le]
          have hcast : ((M₁ - c : ℕ) : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm_lo
          rw [Nat.cast_sub hsub] at hcast; exact hcast
        have hmhi_lbR : (M₂ : ℝ) - (c : ℝ) - 2 ≤ (mhi : ℝ) := by
          have hsub2 : c + 2 ≤ M₂ := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw, hc_le]
          have hcast : ((M₂ - c - 2 : ℕ) : ℝ) ≤ (mhi : ℝ) := by exact_mod_cast hmhi_lo
          rw [Nat.cast_sub (by omega : 2 ≤ M₂ - c), Nat.cast_sub (by omega : c ≤ M₂), Nat.cast_ofNat] at hcast
          exact hcast
        have hcR0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        have hbwR_le : (c : ℝ) ≤ 2 * (aw : ℝ) := by exact_mod_cast (hc_le.trans hbw_le_2aw)
        have h2m_le_q : 2 * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ q)
        have hcoeff_pos : (0 : ℝ) < (M₁ : ℝ) - (c : ℝ) - 1 := by
          rw [hM1R, hrR]; nlinarith only [hqR6, hawR2, hbwR_le]
        have hnum_pos : (0 : ℝ) < (m1 : ℝ) * ((M₁ : ℝ) - (c : ℝ) - 1) -
            (M₁ : ℝ) * (M₁ : ℝ) + ((r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR := by
          have hstep1 := mul_le_mul_of_nonneg_right hm_lbR hcoeff_pos.le
          have hdiff : ((M₁ : ℝ) - (c : ℝ)) * ((M₁ : ℝ) - (c : ℝ) - 1) -
              (M₁ : ℝ) * (M₁ : ℝ) + ((r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR =
              (c : ℝ) * (c : ℝ) + (c : ℝ) + (aw : ℝ) * ((q : ℝ) + 1 - 2 * (m : ℝ)) := by
            rw [hM1R, hαR_eq, hrR]; ring
          have hpos : (0 : ℝ) < (c : ℝ) * (c : ℝ) + (c : ℝ) +
              (aw : ℝ) * ((q : ℝ) + 1 - 2 * (m : ℝ)) := by
            nlinarith only [hcR0, hawR2, h2m_le_q]
          linarith only [hstep1, hdiff, hpos]
        have hdiv_pos : (0 : ℝ) < -((c : ℝ) + 2) + (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m1 : ℝ)) +
            (((r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR) / (m1 : ℝ) + 1 := by
          have heq : -((c : ℝ) + 2) + (M₁ : ℝ) * (1 - (M₁ : ℝ) / (m1 : ℝ)) +
              (((r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR) / (m1 : ℝ) + 1 =
              ((m1 : ℝ) * ((M₁ : ℝ) - (c : ℝ) - 1) - (M₁ : ℝ) * (M₁ : ℝ) +
                ((r : ℝ) * (c : ℝ) + ((r : ℝ) - (m : ℝ))) * αR) / (m1 : ℝ) := by
            field_simp [hm_pos.ne']; ring
          rw [heq]; exact div_pos hnum_pos hm_pos
        have hmul_log := mul_le_mul_of_nonneg_left hlog_lb hM1_pos.le
        have hstrict : (-1 : ℝ) < (((mhi : ℝ) - (M₂ : ℝ)) + (M₁ : ℝ) * Real.log ((m1 : ℝ) / (M₁ : ℝ))) +
            ((∑ x ∈ puncture D V v aw, φ x) / (m1 : ℝ) - φ v) := by
          rw [hφv]; linarith only [hdiv_pos, hmhi_lbR, hmul_log, hK_cm]
        exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩
  -- Identical stationary-support + `TightPair.tight_pair_host` contradiction as `Weapon4And5`:
  by_contra! hVle
  have hcancel : ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V aw v w * φ w) - φ v) = 0 := by
    have hpt : ∀ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V aw v w * φ w) - φ v) =
        (∑ w ∈ V, μ v * ballKernel D V aw v w * φ w) - μ v * φ v := by
      intro v _; rw [mul_sub, mul_sum]; congr 1
      refine sum_congr rfl fun w _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_comm]
    have hcol : ∀ w ∈ V, ∑ v ∈ V, μ v * ballKernel D V aw v w * φ w = μ w * φ w := by
      intro w hw; rw [← sum_mul, ← hstat w hw]
    rw [sum_congr rfl hcol, sub_self]
  have hsplit : ∑ v ∈ V, μ v * L v =
      (∑ v ∈ V, μ v * ((((puncture D V v bw).card : ℝ) - (M₂ : ℝ)) +
          (M₁ : ℝ) * Real.log (((puncture D V v aw).card : ℝ) / (M₁ : ℝ)))) +
      ∑ v ∈ V, μ v * ((∑ w ∈ V, ballKernel D V aw v w * φ w) - φ v) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => by dsimp only [L]; ring
  have hfree_ab : QFree D V (aw + bw) := hq_eq.symm ▸ free
  have hbound := ballWalk_asymm_order_lower (a := aw) (b := bw) (M₁ := (M₁ : ℝ)) (M₂ := (M₂ : ℝ))
    (by omega) (by omega) hM1_pos hfree_ab hppos hnn hsum hstat
  have hMsumR : (M₁ : ℝ) + (M₂ : ℝ) = ((q * r : ℕ) : ℝ) := by exact_mod_cast hMsum
  have hVleR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVle
  have havg_le : ∑ v ∈ V, μ v * L v ≤ -1 := by
    rw [hsplit, hcancel, add_zero]; linarith only [hbound, hMsumR, hVleR]
  let W := V.filter (fun v => 0 < μ v)
  have hWV : W ⊆ V := filter_subset _ V
  have hWne : W.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    have h0 : ∑ v ∈ V, μ v = 0 := sum_eq_zero fun v hv => by
      have : v ∉ W := by rw [hE]; exact notMem_empty v
      have hle : μ v ≤ 0 := by by_contra! hpos; exact this (mem_filter.mpr ⟨hv, hpos⟩)
      exact le_antisymm hle (hnn v hv)
    linarith only [hsum, h0]
  have hW_eq : ∀ v ∈ W, L v = -1 := by
    intro v hv
    obtain ⟨hvV, hμpos⟩ := mem_filter.mp hv
    by_contra hne
    have hgt : (-1 : ℝ) < L v := lt_of_le_of_ne (hlocal v hvV).1 (Ne.symm hne)
    have hsum_gt : ∑ u ∈ V, μ u * (-1 : ℝ) < ∑ u ∈ V, μ u * L u :=
      sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hlocal u hu).1 (hnn u hu))
        ⟨v, hvV, mul_lt_mul_of_pos_left hgt hμpos⟩
    rw [← sum_mul, hsum, one_mul] at hsum_gt
    linarith only [hsum_gt, havg_le]
  have hW_closed : ∀ u ∈ W, outN D V u ⊆ W := by
    intro u hu w hw
    obtain ⟨huV, hμu⟩ := mem_filter.mp hu
    have hwV : w ∈ V := (mem_outN.mp hw).1
    have hw_punc : w ∈ puncture D V u aw := by
      have h1 : w ∈ puncture D V u 1 := by
        rw [puncture, Icc_self, singleton_biUnion, bfs_one_eq_outN free (by omega) huV]; exact hw
      exact puncture_mono (by omega : 1 ≤ aw) h1
    have hKpos : (0 : ℝ) < ballKernel D V aw u w := by
      unfold ballKernel; rw [ite_eq_left hw_punc]
      exact div_pos zero_lt_one (Nat.cast_pos.mpr (hppos u huV))
    have hterm : 0 < μ u * ballKernel D V aw u w := mul_pos hμu hKpos
    have hle_sum : μ u * ballKernel D V aw u w ≤ ∑ x ∈ V, μ x * ballKernel D V aw x w :=
      single_le_sum (fun x hx => mul_nonneg (hnn x hx) (hKnn x hx w hwV)) huV
    rw [← hstat w hwV] at hle_sum
    exact mem_filter.mpr ⟨hwV, lt_of_lt_of_le hterm hle_sum⟩
  have hWsize : W.card ≤ q * (q + 1) := (card_le_card hWV).trans hVle
  have hinner : ∀ v ∈ W, (q + 1) * aw + 1 ≤ (ball D W v aw).card := by
    intro v hv
    rw [ball_eq_of_outClosed_gsb hWV hW_closed hv aw, ball_card_puncture (hWV hv) aw]
    have := ((hlocal v (hWV hv)).2 (hW_eq v hv)).1
    dsimp only [M₁, r] at this; omega
  have houter : ∀ v ∈ W, (q + 1) * bw ≤ (ball D W v (q - aw)).card := by
    intro v hv
    change (q + 1) * bw ≤ (ball D W v bw).card
    rw [ball_eq_of_outClosed_gsb hWV hW_closed hv bw, ball_card_puncture (hWV hv) bw]
    have := ((hlocal v (hWV hv)).2 (hW_eq v hv)).2.1
    have hM2_pos : 1 ≤ M₂ := by dsimp only [M₂, r]; nlinarith only [hq6, haw2, haw_le_bw]
    dsimp only [M₂, r] at this hM2_pos; omega
  have hsmall : ∀ v ∈ W, (q + 1) * (q - 2 * aw) + 1 ≤ (ball D W v (q - 2 * aw)).card := by
    intro v hv
    rw [ball_eq_of_outClosed_gsb hWV hW_closed hv (q - 2 * aw), ball_card_puncture (hWV hv) (q - 2 * aw)]
    have hemp := ((hlocal v (hWV hv)).2 (hW_eq v hv)).2.2
    have hsm : (q + 1) * (q - 2 * aw) ≤ (puncture D V v (q - 2 * aw)).card :=
      hsmall_eq v (hWV hv) hemp
    omega
  apply LeanCH.BR.TightPair.tight_pair_host (free.mono_set hWV) (by dsimp only [aw]; omega)
    hWne hWsize hinner houter hsmall
  have hmul : q * (q + 1) = (q + 1) * aw + (q + 1) * bw := by
    rw [← Nat.mul_add, hq_eq, Nat.mul_comm]
  omega

/-- **Fan-Cap Wrapper for Even `q ≥ 6` Supporting Case B2a (`even_shifted_of_fanCap_or_caseB2a`):**
Allows every `bfs D V v` (`shift = 0`) and every `setLayer D V T₀` (`shift = 1`) to satisfy EITHER
the standard `fanCap` floor OR the Case B2a floor (`-1` extra slack at `bw`, compensated by an
extra fan `(N', T')` in `S(b)` with `m = |N' ∩ L_b| ≤ b` giving `+(q + 1 - m)` in `S(b - 1) ∩ fanN`)! -/
theorem even_shifted_of_fanCap_or_caseB2a {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq6 : 6 ≤ q) (heven : q % 2 = 0)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hbfs : ∀ v ∈ V,
      (q + 1) * (q / 2 - 1) - fanCap D V q 0 (q / 2) (bfs D V v) (q / 2 - 1) ≤
        (puncture D V v (q / 2 - 1)).card ∧
      ((q + 1) * (q - (q / 2 - 1)) - fanCap D V q 0 (q / 2) (bfs D V v) (q - (q / 2 - 1)) - 1 ≤
          (puncture D V v (q - (q / 2 - 1))).card ∨
       (∃ m ≤ q / 2,
          (q + 1) * fanCap D V q 0 (q / 2) (bfs D V v) (q - (q / 2 - 1)) + (q + 1 - m) ≤
            (puncture D V v (q / 2 - 1) ∩ fanN D V q).card ∧
          (q + 1) * (q - (q / 2 - 1)) - fanCap D V q 0 (q / 2) (bfs D V v) (q - (q / 2 - 1)) - 2 ≤
            (puncture D V v (q - (q / 2 - 1))).card)))
    (hset : ∀ N₀ T₀, IsCompleteFan D V q N₀ T₀ →
      (q + 1) * (q / 2 - 1) - 1 - fanCap D V q 1 (q / 2) (setLayer D V T₀) (q / 2 - 1) ≤
        (setBall D V T₀ (q / 2 - 2)).card ∧
      ((q + 1) * (q - (q / 2 - 1)) - 1 - fanCap D V q 1 (q / 2) (setLayer D V T₀) (q - (q / 2 - 1)) - 1 ≤
          (setBall D V T₀ (q - (q / 2 - 1) - 1)).card ∨
       (∃ m ≤ q / 2,
          (q + 1) * fanCap D V q 1 (q / 2) (setLayer D V T₀) (q - (q / 2 - 1)) + (q + 1 - m) ≤
            (setBall D V T₀ (q / 2 - 2) ∩ fanN D V q).card ∧
          (q + 1) * (q - (q / 2 - 1)) - 1 - fanCap D V q 1 (q / 2) (setLayer D V T₀) (q - (q / 2 - 1)) - 2 ≤
            (setBall D V T₀ (q - (q / 2 - 1) - 1)).card))) :
    q * (q + 1) < V.card := by
  refine ballWalk_shifted_even_caseB2a (fanN := fanN D V q) hq6 heven ne free reg ?_ ?_ ?_
  · intro v hv _
    set c := fanCap D V q 0 (q / 2) (bfs D V v) (q - (q / 2 - 1))
    have hc_le : c ≤ q - (q / 2 - 1) := by
      have h1 : c ≤ (q - (q / 2 - 1) - 0) / 2 := fanCap_le_half
      omega
    have hcb : fanCap D V q 0 (q / 2) (bfs D V v) (q / 2 - 1) ≤ c := fanCap_mono (by omega)
    obtain ⟨hb1, hb2 | ⟨m, hm, hcap2, hb2'⟩⟩ := hbfs v hv
    · left
      have hcap : (q + 1) * c ≤ (puncture D V v (q / 2 - 1) ∩ fanN D V q).card := by
        have hle : c ≤ completeFansIn D V q ((Icc 1 (min (q - (q / 2 - 1)) (q / 2) - 1)).biUnion (bfs D V v)) :=
          fanCap_le_completeFansIn
        have hm' : min (q - (q / 2 - 1)) (q / 2) - 1 = q / 2 - 1 := by omega
        rw [hm'] at hle
        exact (Nat.mul_le_mul_left (q + 1) hle).trans (fanBudget_counting (by omega) free reg)
      exact ⟨c, hc_le, hcap, by omega, hb2⟩
    · right
      exact ⟨c, m, hc_le, hm, hcap2, by omega, hb2'⟩
  · intro w _ hwf
    obtain ⟨_, N₀, T₀, hfan, hwN⟩ := mem_fanN.mp hwf
    set c := fanCap D V q 1 (q / 2) (setLayer D V T₀) (q - (q / 2 - 1))
    have hc_le : c ≤ q - (q / 2 - 1) := by
      have h1 : c ≤ (q - (q / 2 - 1) - 1) / 2 := fanCap_le_half
      omega
    have hcb : fanCap D V q 1 (q / 2) (setLayer D V T₀) (q / 2 - 1) ≤ c := fanCap_mono (by omega)
    have hlow_a := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := q / 2 - 1) (by omega) (by omega)
    have hlow_b := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := q - (q / 2 - 1)) (by omega) (by omega)
    rw [show q / 2 - 1 - 1 = q / 2 - 2 by omega] at hlow_a
    have hcq : c ≤ q := by omega
    have hm1_big : 1 + c ≤ (q + 1) * (q / 2 - 1) := by
      have ha2 : 2 ≤ q / 2 - 1 := by omega
      nlinarith only [ha2, hcq]
    have hm2_big : 3 + c ≤ (q + 1) * (q - (q / 2 - 1)) := by
      have hb4 : 4 ≤ q - (q / 2 - 1) := by omega
      nlinarith only [hb4, hcq]
    obtain ⟨hs1, hs2 | ⟨m, hm, hcap_ball, hs2'⟩⟩ := hset N₀ T₀ hfan
    · left
      have hle_cf : c ≤ completeFansIn D V q (setBall D V T₀ (q / 2 - 2)) := by
        have h1 : c ≤ completeFansIn D V q ((Icc 1 (min (q - (q / 2 - 1)) (q / 2) - 1)).biUnion (setLayer D V T₀)) :=
          fanCap_le_completeFansIn
        have hm' : min (q - (q / 2 - 1)) (q / 2) - 1 = q / 2 - 1 := by omega
        rw [hm', biUnion_setLayer D V T₀ (q / 2 - 1) (by omega),
          show q / 2 - 1 - 1 = q / 2 - 2 by omega] at h1
        exact h1
      have hcap : (q / 2 - 1) + (q + 1) * c ≤ (puncture D V w (q / 2 - 1) ∩ fanN D V q).card :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left (q + 1) hle_cf) (q / 2 - 1)).trans hlow_a.2.2.2
      have hpa : (q + 1) * (q / 2 - 1) + (q / 2 - 2) - c ≤ (puncture D V w (q / 2 - 1)).card := by
        have := hlow_a.2.2.1; omega
      have hpb : (q + 1) * (q - (q / 2 - 1)) + (q / 2 - 1) - c ≤ (puncture D V w (q - (q / 2 - 1))).card := by
        have := hlow_b.2.2.1; omega
      exact ⟨c, hc_le, hcap, hpa, hpb⟩
    · right
      -- Add the `q / 2 - 1` cycle vertices inside `N₀` (disjoint from `setBall D V T₀ (q / 2 - 2)`)!
      have hcap_punc : (q / 2 - 1) + (setBall D V T₀ (q / 2 - 2) ∩ fanN D V q).card ≤
          (puncture D V w (q / 2 - 1) ∩ fanN D V q).card := by
        let cycNext : ℕ → ℕ := fun u => by
          classical exact if h : ∃ y, outN D N₀ u = {y} then Classical.choose h else u
        have hcyc_step : ∀ u ∈ N₀, cycNext u ∈ N₀ ∧ D u (cycNext u) = true := by
          intro u hu
          have hex : ∃ y, outN D N₀ u = {y} := card_eq_one.mp (hfan.2.2.2.2.2 u hu).1
          have hmem : cycNext u ∈ outN D N₀ u := by
            classical
            dsimp only [cycNext]; rw [dite_eq_left hex]
            have hspec : outN D N₀ u = {Classical.choose hex} := Classical.choose_spec hex
            have hself : Classical.choose hex ∈ ({Classical.choose hex} : Finset ℕ) := mem_singleton_self _
            rwa [← hspec] at hself
          exact mem_outN.mp hmem
        have hcyc_walk : ∀ n u, u ∈ N₀ → cycNext^[n] u ∈ N₀ ∧ Walk D V u (cycNext^[n] u) n := by
          intro n; induction n with
          | zero => intro u hu; exact ⟨hu, .refl u⟩
          | succ n ih =>
            intro u hu; rw [Function.iterate_succ_apply]
            obtain ⟨h1N, h1a⟩ := hcyc_step u hu
            obtain ⟨hnN, hnw⟩ := ih (cycNext u) h1N
            exact ⟨hnN, .step (hfan.1 h1N) h1a hnw⟩
        have hcyc_inj : Set.InjOn (fun i => cycNext^[i] w) (Icc 1 (q / 2 - 1) : Set ℕ) := by
          intro i hi j hj heq
          by_contra hne
          have hlt_kill : ∀ a b', a ∈ (Icc 1 (q / 2 - 1) : Set ℕ) → b' ∈ (Icc 1 (q / 2 - 1) : Set ℕ) →
              a < b' → cycNext^[a] w = cycNext^[b'] w → False := by
            intro a b' _ hb' hab hab_eq
            have hdiff : cycNext^[b' - a] (cycNext^[a] w) = cycNext^[a] w := by
              rw [← Function.iterate_add_apply, show b' - a + a = b' by omega]; exact hab_eq.symm
            have haN : cycNext^[a] w ∈ N₀ := (hcyc_walk a w hwN).1
            have hwk := (hcyc_walk (b' - a) (cycNext^[a] w) haN).2
            rw [hdiff] at hwk
            have hb'_le := (mem_Icc.mp hb').2
            exact free (cycNext^[a] w) (b' - a) (by omega) (by omega) hwk
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hlt_kill i j hi hj hlt heq
          · exact hlt_kill j i hj hi hgt heq.symm
        let C := (Icc 1 (q / 2 - 1)).image (fun i => cycNext^[i] w)
        have hCcard : C.card = q / 2 - 1 := by rw [card_image_of_injOn hcyc_inj, Nat.card_Icc]; omega
        have hCsub : C ⊆ puncture D V w (q / 2 - 1) ∩ N₀ := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          obtain ⟨hi1, his⟩ := mem_Icc.mp hi
          obtain ⟨hiN, hiw⟩ := hcyc_walk i w hwN
          have hne_w : cycNext^[i] w ≠ w := fun he => by
            rw [he] at hiw; exact free w i hi1 (by omega) hiw
          have hball : cycNext^[i] w ∈ ball D V w (q / 2 - 1) := mem_ball.mpr ⟨hfan.1 hiN, i, his, hiw⟩
          rw [ball_eq_insert_puncture (hfan.1 hwN) (q / 2 - 1), mem_insert] at hball
          exact mem_inter.mpr ⟨hball.resolve_left hne_w, hiN⟩
        have hC_fan : C ⊆ puncture D V w (q / 2 - 1) ∩ fanN D V q := fun x hx =>
          mem_inter.mpr ⟨(mem_inter.mp (hCsub hx)).1, mem_fanN_of_fan hfan (mem_inter.mp (hCsub hx)).2⟩
        have hB_fan : setBall D V T₀ (q / 2 - 2) ∩ fanN D V q ⊆ puncture D V w (q / 2 - 1) ∩ fanN D V q :=
          fun x hx => mem_inter.mpr ⟨hlow_a.2.1 (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
        have hdisj_CB : Disjoint C (setBall D V T₀ (q / 2 - 2) ∩ fanN D V q) :=
          hlow_a.1.symm.mono (fun x hx => (mem_inter.mp (hCsub hx)).2) inter_subset_left
        have hc := card_le_card (union_subset hC_fan hB_fan)
        rwa [card_union_of_disjoint hdisj_CB, hCcard] at hc
      have hcap : (q / 2 - 1) + (q + 1) * c + (q + 1 - m) ≤ (puncture D V w (q / 2 - 1) ∩ fanN D V q).card := by
        dsimp only [c]; omega
      have hpa : (q + 1) * (q / 2 - 1) + (q / 2 - 2) - c ≤ (puncture D V w (q / 2 - 1)).card := by
        have := hlow_a.2.2.1; omega
      have hpb : (q + 1) * (q - (q / 2 - 1)) + (q / 2 - 2) - c ≤ (puncture D V w (q - (q / 2 - 1))).card := by
        have := hlow_b.2.2.1; omega
      exact ⟨c, m, hc_le, hm, hcap, hpa, hpb⟩
  · intro v hv hemp
    have h2eq : q - 2 * (q / 2 - 1) = 2 := by omega
    rw [h2eq]
    have h1 : (bfs D V v 1).card = q + 1 := by rw [bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : q + 1 ≤ (bfs D V v 2).card := by
      by_contra hlt
      have hcf := (bfs2_lt_implies_completeFan (by omega) free hv reg (by omega)).1
      obtain ⟨u, hu⟩ := card_pos.mp (by rw [reg v hv]; exact Nat.succ_pos q : 0 < (outN D V v).card)
      have hu1 : u ∈ bfs D V v 1 := by rwa [bfs_one_eq_outN free (by omega) hv]
      have huP : u ∈ puncture D V v (q / 2 - 1) :=
        mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, hu1⟩
      have huInter : u ∈ puncture D V v (q / 2 - 1) ∩ fanN D V q :=
        mem_inter.mpr ⟨huP, mem_fanN_of_fan hcf hu⟩
      rw [hemp] at huInter
      exact notMem_empty u huInter
    have hcard2 : (puncture D V v 2).card = (bfs D V v 1).card + (bfs D V v 2).card := by
      rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
    omega

/-- Pure-`ℕ` per-layer reach weight for Case B2b (`b + 1 ≤ m ≤ N.card - 1`, `N.card ≤ q + 1`). -/
def gCaseB2b (q k b : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  2 * max (ellTrue (q + 1) k b (q + 1) 0 P j) (dpMonoSharp q b b (b + 1) P (k - j) - b)

theorem gCaseB2b_antitone_j {q k b : ℕ} {P : ℕ → ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gCaseB2b q k b P j₂ ≤ gCaseB2b q k b P j₁ := by
  unfold gCaseB2b
  have h1 := ellTrue_antitone_j (r := q + 1) (k := k) (R := b) (nCard := q + 1) (loss := 0)
    hPmono (by omega) hle
  have h2 := Nat.sub_le_sub_right (dpMonoSharp_mono_t q b b (b + 1) P (by omega : k - j₂ ≤ k - j₁)) b
  have h3 := max_le_max h1 h2
  omega

private theorem walk_in_layers_gsb {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j y x, 1 ≤ j → j + m ≤ k + 2 →
      y ∈ (Icc 1 j).biUnion L → Walk D V y x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) y x m)
  | 0, _, y, _, _, _, hy, .refl _ => ⟨hy, fun _ => .refl y⟩
  | m + 1, j, y, x, hj1, hjm, hy, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have ⟨hx, hw⟩ := walk_in_layers_gsb stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_gsb {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j y x}, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion L → x ∈ (Icc 1 k).biUnion L ∪ S →
      Walk D V y x m → Walk D ((Icc 1 k).biUnion L ∪ S) y x m
  | 0, _, y, _, _, _, _, _, .refl _ => .refl y
  | 1, _, _, _, _, _, _, hx, .step _ hvy (.refl _) => .step hx hvy (.refl _)
  | m + 2, j, y, x, hj1, hjm, hy, hx, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion L ∪ S := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩)
      exact .step hvU hvy (walk_into_US_gsb stepL (by omega) (by omega) hv_in hx w)

/-- **Case B Subcase B2b (`b + 1 ≤ (N' ∩ N).card ≤ N.card - 1`, `N.card ≤ q + 1`, ZERO deficiency / ZERO peel!):**
Any `S ⊆ N' ∩ N` of size `h_b = max 1 (N.card + b - (q + 1)) ≤ b` gives `b ≤ (outN D (U ∪ S) v).card`
for EVERY `v ∈ U ∪ S` and `(N \ S).card ≤ b + 1`, proving the exact `gCaseB2b` sum inequality
(matching `cert_caseB_high_m` in `GeneralSubdiagCerts.lean` directly!) plus `gCaseB2b ... 1 ≤ 2 * (U.card - 1)`! -/
theorem caseB2b_zeroPeel_relV_sum {D : CH.Digraph} {V N' T' : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k : ℕ} {P : ℕ → ℕ}
    (hq4 : 4 ≤ q) (heven : q % 2 = 0) (hk1 : 1 ≤ k)
    (free : QFree D V q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (hPlow : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (hNle : (L (k + 1)).card ≤ q + 1) (hTle : (L (k + 2)).card ≤ q)
    (hfan : IsCompleteFan D V q N' T')
    (hN'sub : N' ⊆ (Icc 1 k).biUnion L ∪ L (k + 1))
    (hm_lo : q / 2 + 1 ≤ (N' ∩ L (k + 1)).card)
    (hm_hi : (N' ∩ L (k + 1)).card + 1 ≤ (L (k + 1)).card) :
    let U := (Icc 1 k).biUnion L
    (∑ j ∈ Icc 1 k, (L j).card * gCaseB2b q k (q / 2) P j) ≤ U.card * (U.card - 1) ∧
    ((L 1).Nonempty → gCaseB2b q k (q / 2) P 1 ≤ 2 * (U.card - 1)) := by
  classical
  set b := q / 2
  have hb2 : 2 ≤ b := by dsimp only [b]; omega
  have h2b : b + b = q := by dsimp only [b]; omega
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show y ∈ L (k + 1) from haeq ▸ hya)
  -- Pick `u* ∈ N' ∩ U` to place `T' ⊆ U ∪ N` and prove `b ≤ (T' ∩ U).card`!
  let M := N' ∩ N
  have hMsubN : M ⊆ N := inter_subset_right
  have hnot_subN : ¬ (N' ⊆ N) := fun hsub => by
    have heq : M = N' := eq_of_subset_of_card_le inter_subset_left (by
      have : N' ⊆ M := fun x hx => mem_inter.mpr ⟨hx, hsub hx⟩
      exact card_le_card this)
    have hc : M.card = q + 1 := by rw [heq, hfan.2.2.2.1]
    dsimp only [M, N] at hc; omega
  obtain ⟨uStar, huStarN', huStarNotN⟩ := Finset.not_subset.mp hnot_subN
  have huStarU : uStar ∈ U := (mem_union.mp (hN'sub huStarN')).resolve_right huStarNotN
  have hT'_UN : T' ⊆ U ∪ N := (hfan.2.2.2.2.2 uStar huStarN').2.trans (hclosedU uStar huStarU)
  have hT'N_sub : T' ∩ N ⊆ N \ M := fun x hx => by
    obtain ⟨hxT', hxN⟩ := mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxN, fun hxM => disjoint_left.mp hfan.2.2.1 (mem_inter.mp hxM).1 hxT'⟩
  have hT'N_le : (T' ∩ N).card ≤ b := by
    have hc1 := card_le_card hT'N_sub
    have hc2 := card_sdiff_add_card_eq_card hMsubN
    dsimp only [M, N] at hc1 hc2 ⊢; omega
  have hT'U_ge : b ≤ (T' ∩ U).card := by
    have heq : (T' ∩ U) ∪ (T' ∩ N) = T' := by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; rcases mem_union.mp (hT'_UN hx) with hxU | hxN
        · exact Or.inl ⟨hx, hxU⟩
        · exact Or.inr ⟨hx, hxN⟩
    have hdisj_int : Disjoint (T' ∩ U) (T' ∩ N) := hUN.mono inter_subset_right inter_subset_right
    have hc := card_union_of_disjoint hdisj_int
    rw [heq, hfan.2.2.2.2.1] at hc; omega
  -- Choose `S ⊆ M` of size `h_b = max 1 (N.card + b - (q + 1)) ≤ b < M.card`!
  set hb := max 1 (N.card + b - (q + 1))
  have hhb_le_b : hb ≤ b := by dsimp only [hb, N]; omega
  have hhb_le_M : hb ≤ M.card := by dsimp only [hb, M, N]; omega
  obtain ⟨S, hSM, hScard⟩ := exists_subset_card_eq hhb_le_M
  have hSN : S ⊆ N := hSM.trans hMsubN
  have hUSV : U ∪ S ⊆ V := union_subset hUV (hSN.trans hNV)
  have hNS_le : (N \ S).card ≤ b + 1 := by
    have hNs := card_sdiff_add_card_eq_card hSN
    dsimp only [hb, N] at hScard hNs ⊢; omega
  have hUS_deg : ∀ v ∈ U ∪ S, b ≤ (outN D (U ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with hvU | hvS
    · have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
        intro x hx
        obtain ⟨hxV, hxNS⟩ := Finset.mem_sdiff.mp hx
        refine mem_outN.mpr ⟨?_, (mem_outN.mp hxV).2⟩
        rcases mem_union.mp (hclosedU v hvU hxV) with hxU | hxN
        · exact mem_union_left _ hxU
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ hxS
          · exact (hxNS (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩)).elim
      have hc1 := card_le_card hsub
      have hc2 := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
      have hdv := deg v (hUV hvU)
      omega
    · have hvN' : v ∈ N' := (mem_inter.mp (hSM hvS)).1
      have hsub : T' ∩ U ⊆ outN D (U ∪ S) v := fun x hx =>
        mem_outN.mpr ⟨mem_union_left _ (mem_inter.mp hx).2,
          (mem_outN.mp ((hfan.2.2.2.2.2 v hvN').2 (mem_inter.mp hx).1)).2⟩
      exact hT'U_ge.trans (card_le_card hsub)
  -- Pointwise lower bound on `(U.filter (fun x => RelV D V b z x)).card` for every `z ∈ L j`:
  have hU_pt : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      max (ellTrue (q + 1) k b (q + 1) 0 P j) (dpMonoSharp q b b (b + 1) P (k - j) - b) ≤
        (U.filter (fun x => RelV D V b z x)).card := by
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hzUS : z ∈ U ∪ S := mem_union_left _ hzU
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    -- (a) `ellTrue`:
    have hell : ellTrue (q + 1) k b (q + 1) 0 P j ≤ (U.filter (fun x => RelV D V b z x)).card := by
      have hsub_pure : ∀ s, s ≤ min b t → puncture D V z s ⊆ U.filter (fun x => RelV D V b z x) := by
        intro s hs x hx
        obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
        obtain ⟨_, hms⟩ := mem_Icc.mp hm
        have hw := bfs_depth m x hxm
        have hmem := (walk_in_layers_gsb stepL m j z x hj1 (by omega) hz_in hw).1
        have hxU : x ∈ U := by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
        have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
        exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
      unfold ellTrue; dsimp only
      by_cases hbt : b ≤ t
      · rw [ite_eq_left hbt]
        exact (hPlow z (hUV hzU) b (by omega)).trans (card_le_card (hsub_pure b (by omega)))
      · rw [ite_eq_right hbt]
        have hv0 : P t ≤ (U.filter (fun x => RelV D V b z x)).card :=
          (hPlow z (hUV hzU) t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
        have hv1 : t + 1 ≤ b → P (t + 1) - (q + 1) ≤ (U.filter (fun x => RelV D V b z x)).card := by
          intro h1
          have hsub : puncture D V z (t + 1) \ N ⊆ U.filter (fun x => RelV D V b z x) := by
            intro x hx
            obtain ⟨hxp, hxN⟩ := Finset.mem_sdiff.mp hx
            obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
            obtain ⟨_, hms⟩ := mem_Icc.mp hm
            have hw := bfs_depth m x hxm
            have hmem := (walk_in_layers_gsb stepL m j z x hj1 (by omega) hz_in hw).1
            have hxU : x ∈ U := by
              obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
              by_cases hak : a ≤ k
              · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
              · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
                exact (hxN (show x ∈ L (k + 1) from haeq ▸ hxa)).elim
            have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
            exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
          have hc1 := hPlow z (hUV hzU) (t + 1) (by omega)
          have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N)
          have hc3 := card_le_card hsub; dsimp only [N] at hc2 hc3; omega
        have hv2 : t + 2 ≤ b → P (t + 2) + 0 + 1 - (q + 1) - (q + 1) ≤
            (U.filter (fun x => RelV D V b z x)).card := by
          intro h2
          have hsub : puncture D V z (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V b z x) := by
            intro x hx
            obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
            obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
            obtain ⟨_, hms⟩ := mem_Icc.mp hm
            have hw := bfs_depth m x hxm
            have hmem := (walk_in_layers_gsb stepL m j z x hj1 (by omega) hz_in hw).1
            have hxU : x ∈ U := by
              obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
              by_cases hak : a ≤ k
              · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
              · by_cases hak1 : a = k + 1
                · exact (hxNT (mem_union_left _ (show x ∈ L (k + 1) from hak1 ▸ hxa))).elim
                · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                  exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
            have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
            exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
          have hc1 := hPlow z (hUV hzU) (t + 2) (by omega)
          have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := N ∪ T)
          have hc3 := card_union_le N T
          have hc4 := card_le_card hsub; dsimp only [N, T] at hc2 hc3 hc4; omega
        split_ifs with c1 c2 c3
        · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
        · exact max_le hv0 (hv2 c1)
        · exact max_le hv0 (hv1 c3)
        · exact hv0
    -- (b) `dpMonoSharp q b b (b + 1) P t - b` directly inside `(D, U ∪ S)`:
    have hdp_bound : dpMonoSharp q b b (b + 1) P t - b ≤ (U.filter (fun x => RelV D V b z x)).card := by
      have hpref : ∀ s ≤ min t b, P s ≤ (puncture D (U ∪ S) z s).card := by
        intro s hs
        have hsub : puncture D V z s ⊆ puncture D (U ∪ S) z s := by
          intro w hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have ⟨hw_in, hwkU⟩ := walk_in_layers_gsb stepL m j z w hj1 (by omega) hz_in hwk
          have hwkUS : Walk D (U ∪ S) z w m :=
            (hwkU (by omega)).mono fun u hu => by
              obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
              exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
                by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
          have hwU : w ∈ U := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
          have hne : w ≠ z := fun h => root_not_mem_puncture (h ▸ hw)
          have hball : w ∈ ball D (U ∪ S) z s := mem_ball.mpr ⟨mem_union_left _ hwU, m, hms, hwkUS⟩
          rw [ball_eq_insert_puncture hzUS s, mem_insert] at hball
          exact hball.resolve_left hne
        exact (hPlow z (hUV hzU) s (by omega)).trans (card_le_card hsub)
      have hjump : t + 1 ≤ b → P (t + 1) - (b + 1) ≤ (puncture D (U ∪ S) z (t + 1)).card := by
        intro _
        have hsub : puncture D V z (t + 1) \ (N \ S) ⊆ puncture D (U ∪ S) z (t + 1) := by
          intro w hw
          obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
          obtain ⟨_, hmt⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have hw_in := (walk_in_layers_gsb stepL m j z w hj1 (by omega) hz_in hwk).1
          have hwUS : w ∈ U ∪ S := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            by_cases hck : c ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
            · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
              have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
              by_cases hwS : w ∈ S
              · exact mem_union_right _ hwS
              · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
          have hwkUS := walk_into_US_gsb stepL hj1 (by omega) hz_in hwUS hwk
          have hne : w ≠ z := fun h => root_not_mem_puncture (h ▸ hwp)
          have hball : w ∈ ball D (U ∪ S) z (t + 1) := mem_ball.mpr ⟨hwUS, m, hmt, hwkUS⟩
          rw [ball_eq_insert_puncture hzUS (t + 1), mem_insert] at hball
          exact hball.resolve_left hne
        have hc1 := hPlow z (hUV hzU) (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
        have hc3 := card_le_card hsub; omega
      have hdp := dpMonoSharp_sound (free.mono_set hUSV) hzUS hUS_deg hPmono hpref hjump
        hb2 (by omega) (by omega)
      have hproj : puncture D (U ∪ S) z b ⊆ U.filter (fun x => RelV D V b z x) ∪ S := by
        intro w hw
        have hwUS : w ∈ U ∪ S := puncture_sub hzUS hw
        rcases mem_union.mp hwUS with hwU | hwS
        · obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hmb⟩ := mem_Icc.mp hm
          have hwkV := (bfs_depth m w hwm).mono hUSV
          have hne : z ≠ w := fun heq => root_not_mem_puncture (heq ▸ hw)
          exact mem_union_left _ (mem_filter.mpr ⟨hwU, hne, m, hmb, hwkV⟩)
        · exact mem_union_right _ hwS
      have hc := (card_le_card hproj).trans (card_union_le _ _)
      omega
    exact max_le hell hdp_bound
  -- Symmetric double counting on `U` (`b + b = q`):
  have hpt_pair : ∀ z ∈ U,
      (U.filter (fun y => RelV D V b y z)).card + (U.filter (fun x => RelV D V b z x)).card + 1 ≤ U.card := by
    intro z hzU
    let inB := U.filter (fun y => RelV D V b y z)
    let outB := U.filter (fun x => RelV D V b z x)
    have hdisj : Disjoint inB outB := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, m1, hm1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, m2, hm2b, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ m1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ m2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (m1 + m2) (by omega) (by omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outB := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outB) ⊆ U :=
      insert_subset hzU (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj] at hc
    dsimp only [inB, outB] at hc; omega
  have hsum_in_out : ∑ z ∈ U, (U.filter (fun y => RelV D V b y z)).card =
      ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_upper : ∑ z ∈ U, 2 * (U.filter (fun x => RelV D V b z x)).card ≤ U.card * (U.card - 1) := by
    have h1 : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card +
          (U.filter (fun x => RelV D V b z x)).card + 1) ≤ ∑ _z ∈ U, U.card :=
      sum_le_sum fun z hz => hpt_pair z hz
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul,
        sum_add_distrib, hsum_in_out] at h1
    have h2eq : ∑ z ∈ U, 2 * (U.filter (fun x => RelV D V b z x)).card =
        (∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card) +
        (∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun _ _ => by ring
    have hmul : U.card * U.card = U.card * (U.card - 1) + U.card := by
      rcases Nat.eq_zero_or_pos U.card with h0 | hpos
      · simp [h0]
      · obtain ⟨u, hu⟩ : ∃ u, U.card = u + 1 := ⟨U.card - 1, by omega⟩
        rw [hu, Nat.add_sub_cancel]; ring
    omega
  have hdisjU : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  dsimp only
  refine ⟨?_, ?_⟩
  · have hlo : ∑ j ∈ Icc 1 k, (L j).card * gCaseB2b q k b P j ≤
        ∑ z ∈ U, 2 * (U.filter (fun x => RelV D V b z x)).card := by
      change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
      rw [sum_biUnion hdisjU]
      refine sum_le_sum fun j hj => ?_
      calc (L j).card * gCaseB2b q k b P j
          = ∑ _z ∈ L j, gCaseB2b q k b P j := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ L j, 2 * (U.filter (fun x => RelV D V b z x)).card :=
            sum_le_sum fun z hz => Nat.mul_le_mul_left 2 (hU_pt j hj z hz)
    exact hlo.trans hsum_upper
  · rintro ⟨z₁, hz₁⟩
    have hz₁U : z₁ ∈ U := mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩, hz₁⟩
    have h1 := hU_pt 1 (mem_Icc.mpr ⟨le_rfl, hk1⟩) z₁ hz₁
    have hcap := relV_filter_card_le_pred (D := D) (V := V) (R := b) hz₁U
    exact Nat.mul_le_mul_left 2 (h1.trans hcap)

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.sum_layer_drop_D_sq_of_relV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.sum_layer_drop_D_sq_of_relV
/-- info: 'LeanCH.Subdiagonal.sum_layer_shift1_to_shift0_of_relV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.sum_layer_shift1_to_shift0_of_relV
/-- info: 'LeanCH.Subdiagonal.sum_layer_dual_3line_fans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.sum_layer_dual_3line_fans
/-- info: 'LeanCH.Subdiagonal.i1_split_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.i1_split_structure
/-- info: 'LeanCH.Subdiagonal.sum_layer_i1_split_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.sum_layer_i1_split_lower
/-- info: 'LeanCH.Subdiagonal.caseB_extract_fan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.caseB_extract_fan
/-- info: 'LeanCH.Subdiagonal.caseB1_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.caseB1_impossible
/-- info: 'LeanCH.Subdiagonal.caseB2c_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.caseB2c_impossible
/-- info: 'LeanCH.Subdiagonal.ballWalk_shifted_even_caseB2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_shifted_even_caseB2a
/-- info: 'LeanCH.Subdiagonal.even_shifted_of_fanCap_or_caseB2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.even_shifted_of_fanCap_or_caseB2a
/-- info: 'LeanCH.Subdiagonal.caseB2b_zeroPeel_relV_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.caseB2b_zeroPeel_relV_sum
