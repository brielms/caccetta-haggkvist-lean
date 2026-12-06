import checkpoints.shen_extension.WeightedJoint
import checkpoints.shen_extension.Factor3aLinearHeadCapAndQ3Records
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Factor 3a (`SharedParent`): Universal All-`3 ≤ q` Vertex/Edge In-Expansion, Low-In-Degree Cap,
# `WeightedJoint` Bonus-Weight Avoidance, and Adjacent-Parent `spare = 1`
# (`Factor3aExpansionAndBonusClosure.lean`, Module #37)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of universal
all-`3 ≤ q` tight-regular theorems on Factor 3a (`V.card = q * (s - 1) + 2`, `OutEq s D V`,
`QFree D V q`, `∀ t < s, NoHost q t`):

1. **`carrier_vertex_in_expansion`**:
   For every nonempty `Z ⊆ V` and `1 ≤ k`, letting `S_k(Z) = {v ∈ V \ Z | k ≤ (outN D Z v).card}`,
   whenever `k + S_k(Z).card ≤ s` and `Z.card + S_k(Z).card < V.card`:
   `Z.card + 2 * q - 1 ≤ q * k + (q - 1) * S_k(Z).card`.
2. **`carrier_linear_vertex_in_expansion`**:
   For every nonempty `Z ⊆ V` with `Z.card + S_1(Z).card < V.card`:
   `Z.card + q - 1 ≤ (q - 1) * S_1(Z).card` (linear vertex in-expansion, ZERO `s`-threshold!).
3. **`carrier_quadratic_edge_cut` & `carrier_low_indegree_card_cap`**:
   - For every `Z ⊆ V` with `Z.card ≤ (q - 1) * (s - 1)`:
     `Z.card * Z.card ≤ 2 * q * (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card`.
   - For every `d` with `2 * q * d < s - 1`:
     `(V.filter (fun v => (inN D V v).card ≤ d)).card ≤ 2 * q * (q - 1) * d`
     (in particular every vertex has `1 ≤ (inN D V v).card`, and all `O(1)`-in-degree escape valves
     such as `Z_{29} ▷ C_4^k` are unconditionally ruled out!).
4. **`weighted_bonus_avoiding` & `weighted_bonus_avoiding_revBall`**:
   For every `B ⊆ V` (`2 ≤ B.card < V.card`) and `K : ℕ → ℕ` with `∑ w ∈ V \ B, K w ≤ B.card - 2`,
   there exists `u ∈ V \ B` with `2 + ∑ w ∈ outN D (V \ B) u, K w ≤ (outN D B u).card`.
   When `B = {v ∈ V | ∃ j ≤ q - 2, Walk D V v p j}` (`p ∈ V`), every `x ∈ outN D V p` sends `0`
   arcs into `B` by `QFree D V q`, so `u ∈ V \ (B ∪ outN D V p)`!
5. **`adjacent_parent_spare_one`**:
   For any `p ∈ V` and `b ∈ inN D V p` (`b → p`), every `z ∈ (ball D V p (q - 2)).erase p`
   has `D z p ≠ true ∧ D z b ≠ true` and therefore `NativeCascade.spare D (V \ {p, b}) (s - 1) z = 1`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.Factor3aExpansionAndBonusClosure

open Finset BRq2 BRq3 BR45 BypassRepair FundedCascade WeightedJoint
open scoped Classical

/-! ### Section 1: Universal All-`3 ≤ q` Vertex-In-Expansion & Quadratic Edge-Cut -/

/-- The `k`-heavy external in-neighborhood `S_k(Z) = {v ∈ V \ Z | k ≤ (outN D Z v).card}`. -/
noncomputable def heavyInSet (D : CH.Digraph) (V Z : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (V \ Z).filter (fun v => k ≤ (outN D Z v).card)

/-- **Theorem 1 (`carrier_vertex_in_expansion`)**:
On any tight-regular Factor 3a carrier (`V.card = q * (s - 1) + 2`, `OutEq s D V`, `QFree D V q`,
minimum order at `s` and `NoHost q t` for all `t < s`), every nonempty `Z ⊆ V` and `1 ≤ k` with
`k + |S_k(Z)| ≤ s` and `|Z| + |S_k(Z)| < |V|` satisfies
`Z.card + 2 * q - 1 ≤ q * k + (q - 1) * (heavyInSet D V Z k).card`. -/
theorem carrier_vertex_in_expansion {D : CH.Digraph} {V Z : Finset ℕ} {q s k : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (hcard : V.card = q * (s - 1) + 2)
    (none : ∀ t < s, NoHost q t)
    (hleast : ∀ (F : CH.Digraph) (W : Finset ℕ), QFree F W q →
      (∀ v ∈ W, s ≤ (outN F W v).card) → W.Nonempty → V.card ≤ W.card)
    (hZV : Z ⊆ V) (hZne : Z.Nonempty) (hk : 1 ≤ k)
    (hks : k + (heavyInSet D V Z k).card ≤ s)
    (hlt : Z.card + (heavyInSet D V Z k).card < V.card) :
    Z.card + 2 * q - 1 ≤ q * k + (q - 1) * (heavyInSet D V Z k).card := by
  set S := heavyInSet D V Z k
  have hSV : S ⊆ V := (filter_subset _ _).trans sdiff_subset
  have hdisj : Disjoint Z S := disjoint_sdiff.mono_right (filter_subset _ _)
  have hUsub : Z ∪ S ⊆ V := union_subset hZV hSV
  have hUcard : (Z ∪ S).card = Z.card + S.card := card_union_of_disjoint hdisj
  set W := V \ (Z ∪ S)
  have hWsub : W ⊆ V := sdiff_subset
  have hWcard : W.card = V.card - (Z.card + S.card) := by
    rw [card_sdiff_of_subset hUsub, hUcard]
  have hWne : W.Nonempty := card_pos.mp (by omega)
  set t := s + 1 - k - S.card
  have hdeg : ∀ v ∈ W, t ≤ (outN D W v).card := by
    intro v hv
    have hvV : v ∈ V := (mem_sdiff.mp hv).1
    have hvnotU : v ∉ Z ∪ S := (mem_sdiff.mp hv).2
    have hvnotZ : v ∉ Z := fun h => hvnotU (mem_union_left S h)
    have hvnotS : v ∉ S := fun h => hvnotU (mem_union_right Z h)
    have hvZ_lt : (outN D Z v).card < k := by
      by_contra hge
      exact hvnotS (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvV, hvnotZ⟩, Nat.le_of_not_lt hge⟩)
    have hvS_le : (outN D S v).card ≤ S.card := card_le_card (filter_subset _ _)
    have hcov : outN D V v ⊆ outN D W v ∪ (outN D Z v ∪ outN D S v) := by
      intro w hw
      obtain ⟨hwV, hvw⟩ := mem_outN.mp hw
      by_cases hwZ : w ∈ Z
      · exact mem_union_right _ (mem_union_left _ (mem_outN.mpr ⟨hwZ, hvw⟩))
      · by_cases hwS : w ∈ S
        · exact mem_union_right _ (mem_union_right _ (mem_outN.mpr ⟨hwS, hvw⟩))
        · refine mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hwV, ?_⟩, hvw⟩)
          simp only [mem_union, not_or]; exact ⟨hwZ, hwS⟩
    have hle1 : (outN D V v).card ≤ (outN D W v).card + (outN D Z v).card + (outN D S v).card := by
      have h1 := card_le_card hcov
      have h2 := card_union_le (outN D W v) (outN D Z v ∪ outN D S v)
      have h3 := card_union_le (outN D Z v) (outN D S v)
      omega
    have hregv := reg v hvV
    omega
  by_cases h1 : k + S.card = 1
  · have hts : t = s := by omega
    rw [hts] at hdeg
    have hle := hleast D W (free.mono_set hWsub) hdeg hWne
    have hZpos : 1 ≤ Z.card := hZne.card_pos
    omega
  · have htlts : t < s := by omega
    have hWbig : q * t + 1 ≤ W.card := by
      by_contra hle
      exact none t htlts D W hWne (by omega) (free.mono_set hWsub) hdeg
    have hq_id : q * t + q * k + q * S.card = q * (s - 1) + 2 * q := by
      have htsum : t + k + S.card = s - 1 + 2 := by omega
      calc q * t + q * k + q * S.card = q * (t + k + S.card) := by ring
        _ = q * (s - 1 + 2) := by rw [htsum]
        _ = q * (s - 1) + 2 * q := by ring
    have hS_split : q * S.card = (q - 1) * S.card + S.card := by
      cases q with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega

/-- **Corollary 1a (Linear Vertex In-Expansion, ZERO `s`-threshold!)**:
For every nonempty `Z ⊆ V` with `Z.card + (heavyInSet D V Z 1).card < V.card`:
`Z.card + q - 1 ≤ (q - 1) * (heavyInSet D V Z 1).card`. -/
theorem carrier_linear_vertex_in_expansion {D : CH.Digraph} {V Z : Finset ℕ} {q s : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (hcard : V.card = q * (s - 1) + 2)
    (none : ∀ t < s, NoHost q t)
    (hleast : ∀ (F : CH.Digraph) (W : Finset ℕ), QFree F W q →
      (∀ v ∈ W, s ≤ (outN F W v).card) → W.Nonempty → V.card ≤ W.card)
    (hZV : Z ⊆ V) (hZne : Z.Nonempty)
    (hlt : Z.card + (heavyInSet D V Z 1).card < V.card) :
    Z.card + q - 1 ≤ (q - 1) * (heavyInSet D V Z 1).card := by
  set S := heavyInSet D V Z 1
  by_cases hks : 1 + S.card ≤ s
  · have h := carrier_vertex_in_expansion hq hs free reg hcard none hleast hZV hZne le_rfl hks hlt
    change Z.card + 2 * q - 1 ≤ q * 1 + (q - 1) * S.card at h
    rw [Nat.mul_one] at h
    omega
  · have hSs : s ≤ S.card := by omega
    have h1 : Z.card + q - 1 + S.card ≤ q * s := by
      have hqs : q * (s - 1) + q = q * s := by
        cases s with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      omega
    have h2 : q * s ≤ (q - 1) * S.card + S.card := by
      have hqS : q * S.card = (q - 1) * S.card + S.card := by
        cases q with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      have hmul : q * s ≤ q * S.card := Nat.mul_le_mul_left q hSs
      omega
    omega

/-- Layer-cake lower bound: `∑ k ∈ Icc 1 K, (heavyInSet D V Z k).card ≤ ∑ v ∈ V \ Z, (outN D Z v).card`. -/
private theorem sum_heavyInSet_le_cut (D : CH.Digraph) (V Z : Finset ℕ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (heavyInSet D V Z k).card ≤ ∑ v ∈ V \ Z, (outN D Z v).card := by
  have h1 : ∀ k ∈ Finset.Icc 1 K, (heavyInSet D V Z k).card =
      ∑ v ∈ V \ Z, if k ≤ (outN D Z v).card then 1 else 0 := fun k _ => by
    rw [heavyInSet, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have h2 : ∑ k ∈ Finset.Icc 1 K, (if k ≤ (outN D Z v).card then 1 else 0) =
      ((Finset.Icc 1 K).filter (fun k => k ≤ (outN D Z v).card)).card := by
    rw [Finset.card_filter]
  rw [h2]
  have hsub : (Finset.Icc 1 K).filter (fun k => k ≤ (outN D Z v).card) ⊆
      Finset.Icc 1 (outN D Z v).card := by
    intro k hk
    simp only [mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1.1, hk.2⟩
  exact (card_le_card hsub).trans (by simp)

/-- **Corollary 1b (`carrier_quadratic_edge_cut`)**:
For EVERY `Z ⊆ V` with `Z.card ≤ (q - 1) * (s - 1)`:
`Z.card * Z.card ≤ 2 * q * (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card`. -/
theorem carrier_quadratic_edge_cut {D : CH.Digraph} {V Z : Finset ℕ} {q s : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (hcard : V.card = q * (s - 1) + 2)
    (none : ∀ t < s, NoHost q t)
    (hleast : ∀ (F : CH.Digraph) (W : Finset ℕ), QFree F W q →
      (∀ v ∈ W, s ≤ (outN F W v).card) → W.Nonempty → V.card ≤ W.card)
    (hZV : Z ⊆ V) (hZle : Z.card ≤ (q - 1) * (s - 1)) :
    Z.card * Z.card ≤ 2 * q * (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card := by
  by_cases hZ0 : Z.card = 0
  · rw [hZ0]; simp
  have hZne : Z.Nonempty := card_pos.mp (by omega)
  have hstep : ∀ k, 1 ≤ k → k ≤ Z.card / q + 1 →
      Z.card + q ≤ q * k + (q - 1) * (heavyInSet D V Z k).card := by
    intro k hk1 hkle
    set S := heavyInSet D V Z k
    by_cases hcond : k + S.card ≤ s ∧ Z.card + S.card < V.card
    · have h := carrier_vertex_in_expansion hq hs free reg hcard none hleast hZV hZne hk1 hcond.1 hcond.2
      change Z.card + 2 * q - 1 ≤ q * k + (q - 1) * S.card at h
      omega
    · have hSbig : s + 1 ≤ k + S.card := by
        by_cases h1 : k + S.card ≤ s
        · have h2 : V.card ≤ Z.card + S.card := by omega
          have hqsplit : q * (s - 1) = (q - 1) * (s - 1) + (s - 1) := by
            cases q with
            | zero => omega
            | succ m => simp [Nat.succ_mul]
          omega
        · omega
      have hmul : (q - 1) * (s + 1) ≤ (q - 1) * (k + S.card) := Nat.mul_le_mul_left (q - 1) hSbig
      have hqs1 : (q - 1) * (s + 1) = (q - 1) * (s - 1) + 2 * (q - 1) := by
        have : s + 1 = (s - 1) + 2 := by omega
        rw [this, Nat.mul_add, Nat.mul_comm (q - 1) 2]
      have hqk : (q - 1) * (k + S.card) = (q - 1) * k + (q - 1) * S.card := Nat.mul_add _ _ _
      have hqkle : (q - 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
      omega
  set m := Z.card
  set K := m / q
  set rem := m % q
  have hdiv : q * K + rem = m := Nat.div_add_mod m q
  have hrem : rem < q := Nat.mod_lt m (by omega)
  by_cases hK0 : K = 0
  · have h1 := hstep 1 le_rfl (by omega)
    rw [Nat.mul_one] at h1
    have hcut1 : (heavyInSet D V Z 1).card ≤ ∑ v ∈ V \ Z, (outN D Z v).card := by
      simpa using sum_heavyInSet_le_cut D V Z 1
    have hmq : m < q := by rw [hK0, Nat.mul_zero, zero_add] at hdiv; omega
    have hmul1 : m ≤ (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card := by
      have : (q - 1) * (heavyInSet D V Z 1).card ≤ (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card :=
        Nat.mul_le_mul_left (q - 1) hcut1
      omega
    calc m * m ≤ 2 * q * m := Nat.mul_le_mul_right m (by omega)
      _ ≤ 2 * q * ((q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card) := Nat.mul_le_mul_left (2 * q) hmul1
      _ = 2 * q * (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card := by ring
  · have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK0
    have hsum_step : ∑ k ∈ Finset.Icc 1 K, (m + q - q * k) ≤
        ∑ k ∈ Finset.Icc 1 K, (q - 1) * (heavyInSet D V Z k).card := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkm := Finset.mem_Icc.mp hk
      have hs' := hstep k hkm.1 (by omega)
      omega
    have hsum_rhs : ∑ k ∈ Finset.Icc 1 K, (q - 1) * (heavyInSet D V Z k).card ≤
        (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left (q - 1) (sum_heavyInSet_le_cut D V Z K)
    have h2lhs : 2 * ∑ k ∈ Finset.Icc 1 K, (m + q - q * k) = K * (q * K + 2 * rem + q) := by
      have hterm : ∀ k ∈ Finset.Icc 1 K, m + q - q * k = rem + q * (K + 1 - k) := by
        intro k hk
        have hkm := Finset.mem_Icc.mp hk
        have hqk : q * (K + 1 - k) + q * k = q * (K + 1) := by
          rw [← Nat.mul_add, show K + 1 - k + k = K + 1 by omega]
        have hqK1 : q * (K + 1) = q * K + q := Nat.mul_succ q K
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show K + 1 - 1 = K by omega, smul_eq_mul, ← Finset.mul_sum]
      have hbij : ∑ k ∈ Finset.Icc 1 K, (K + 1 - k) = ∑ j ∈ Finset.Icc 1 K, j := by
        refine Finset.sum_bij (fun k _ => K + 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨K + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hbij]
      have htri : 2 * ∑ j ∈ Finset.Icc 1 K, j = K * (K + 1) := by
        induction K with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.mul_add, ih]
          ring
      calc 2 * (K * rem + q * ∑ j ∈ Finset.Icc 1 K, j)
          = 2 * K * rem + q * (2 * ∑ j ∈ Finset.Icc 1 K, j) := by ring
        _ = 2 * K * rem + q * (K * (K + 1)) := by rw [htri]
        _ = K * (q * K + 2 * rem + q) := by ring
    have hsq_le : m * m ≤ q * (K * (q * K + 2 * rem + q)) := by
      have hrem2 : rem * rem ≤ q * q * K := by
        have h1 : rem * rem ≤ q * q := Nat.mul_le_mul hrem.le hrem.le
        have h2 : q * q ≤ q * q * K := Nat.le_mul_of_pos_right _ hKpos
        exact h1.trans h2
      have hexp : m * m + (q * q * K - rem * rem) = q * (K * (q * K + 2 * rem + q)) := by
        have h1 : m * m = q * K * (q * K) + 2 * q * K * rem + rem * rem := by
          rw [← hdiv]; ring
        have h2 : q * (K * (q * K + 2 * rem + q)) = q * K * (q * K) + 2 * q * K * rem + q * q * K := by ring
        omega
      omega
    have hmul2q : q * (2 * ∑ k ∈ Finset.Icc 1 K, (m + q - q * k)) ≤
        2 * q * (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card := by
      have hcomb := hsum_step.trans hsum_rhs
      calc q * (2 * ∑ k ∈ Finset.Icc 1 K, (m + q - q * k))
          = 2 * q * ∑ k ∈ Finset.Icc 1 K, (m + q - q * k) := by ring
        _ ≤ 2 * q * ((q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card) := Nat.mul_le_mul_left (2 * q) hcomb
        _ = 2 * q * (q - 1) * ∑ v ∈ V \ Z, (outN D Z v).card := by ring
    rw [h2lhs] at hmul2q
    exact hsq_le.trans hmul2q

/-- Double-counting upper bound: `∑ v ∈ V \ Z, (outN D Z v).card ≤ ∑ z ∈ Z, (inN D V z).card`. -/
private theorem cut_le_sum_inN {D : CH.Digraph} {V Z : Finset ℕ} (_hZV : Z ⊆ V) :
    ∑ v ∈ V \ Z, (outN D Z v).card ≤ ∑ z ∈ Z, (inN D V z).card := by
  have h1 : ∑ v ∈ V \ Z, (outN D Z v).card =
      ∑ v ∈ V \ Z, ∑ z ∈ Z, if D v z = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [outN, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  have h2 : (∑ v ∈ V \ Z, if D v z = true then 1 else 0) = ((V \ Z).filter (fun v => D v z = true)).card := by
    rw [Finset.card_filter]
  rw [h2]
  exact card_le_card (filter_subset_filter _ sdiff_subset)

/-- **Corollary 1c (`carrier_low_indegree_card_cap`)**:
On any tight-regular Factor 3a carrier, for every `d` with `2 * q * d < s - 1`:
`(V.filter (fun v => (inN D V v).card ≤ d)).card ≤ 2 * q * (q - 1) * d`!
In particular (`d = 0`), every vertex has `1 ≤ (inN D V v).card`! -/
theorem carrier_low_indegree_card_cap {D : CH.Digraph} {V : Finset ℕ} {q s d : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (hcard : V.card = q * (s - 1) + 2)
    (none : ∀ t < s, NoHost q t)
    (hleast : ∀ (F : CH.Digraph) (W : Finset ℕ), QFree F W q →
      (∀ v ∈ W, s ≤ (outN F W v).card) → W.Nonempty → V.card ≤ W.card)
    (hd : 2 * q * d < s - 1) :
    (V.filter (fun v => (inN D V v).card ≤ d)).card ≤ 2 * q * (q - 1) * d := by
  set Z := V.filter (fun v => (inN D V v).card ≤ d)
  have hZV : Z ⊆ V := filter_subset _ _
  have hcut_sub : ∀ Z' : Finset ℕ, Z' ⊆ Z → Z'.card ≤ (q - 1) * (s - 1) →
      Z'.card ≤ 2 * q * (q - 1) * d := by
    intro Z' hZ'Z hZ'le
    by_cases h0 : Z'.card = 0
    · omega
    have hqcut := carrier_quadratic_edge_cut hq hs free reg hcard none hleast (hZ'Z.trans hZV) hZ'le
    have hed : ∑ v ∈ V \ Z', (outN D Z' v).card ≤ Z'.card * d := by
      calc ∑ v ∈ V \ Z', (outN D Z' v).card
          ≤ ∑ z ∈ Z', (inN D V z).card := cut_le_sum_inN (hZ'Z.trans hZV)
        _ ≤ ∑ _z ∈ Z', d := Finset.sum_le_sum fun z hz => (mem_filter.mp (hZ'Z hz)).2
        _ = Z'.card * d := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : Z'.card * Z'.card ≤ Z'.card * (2 * q * (q - 1) * d) := by
      calc Z'.card * Z'.card ≤ 2 * q * (q - 1) * ∑ v ∈ V \ Z', (outN D Z' v).card := hqcut
        _ ≤ 2 * q * (q - 1) * (Z'.card * d) := Nat.mul_le_mul_left _ hed
        _ = Z'.card * (2 * q * (q - 1) * d) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  by_cases hle : Z.card ≤ (q - 1) * (s - 1)
  · exact hcut_sub Z (Finset.Subset.refl Z) hle
  · obtain ⟨Z', hZ'Z, hZ'card⟩ := Finset.exists_subset_card_eq (by omega : (q - 1) * (s - 1) ≤ Z.card)
    have hbd := hcut_sub Z' hZ'Z (by omega)
    rw [hZ'card] at hbd
    have hmul : (q - 1) * (s - 1) ≤ (q - 1) * (2 * q * d) := by
      calc (q - 1) * (s - 1) ≤ 2 * q * (q - 1) * d := hbd
        _ = (q - 1) * (2 * q * d) := by ring
    have hsle : s - 1 ≤ 2 * q * d := Nat.le_of_mul_le_mul_left hmul (by omega)
    omega

/-! ### Section 2: Universal All-`3 ≤ q` `WeightedJoint` Bonus-Weight Avoidance -/

/-- **Theorem 2 (`weighted_bonus_avoiding`)**:
On any tight-regular Factor 3a carrier (`V.card = q * (s - 1) + 2`, `OutEq s D V`, `QFree D V q`,
`NoHost q (s - 1)`), for every `B ⊆ V` with `2 ≤ B.card < V.card` and every `K : ℕ → ℕ` with
`∑ w ∈ V \ B, K w ≤ B.card - 2`, there exists `u ∈ V \ B` such that
`2 + ∑ w ∈ outN D (V \ B) u, K w ≤ (outN D B u).card`. -/
theorem weighted_bonus_avoiding {D : CH.Digraph} {V B : Finset ℕ} {q s : ℕ}
    (free : QFree D V q) (reg : OutEq s D V)
    (hcard : V.card = q * (s - 1) + 2) (none : NoHost q (s - 1))
    (hBV : B ⊆ V) (hB2 : 2 ≤ B.card) (hBlt : B.card < V.card)
    (K : ℕ → ℕ) (hKsum : ∑ w ∈ V \ B, K w ≤ B.card - 2) :
    ∃ u ∈ V \ B, 2 + ∑ w ∈ outN D (V \ B) u, K w ≤ (outN D B u).card := by
  by_contra hno
  push Not at hno
  let μ : ℕ → ℕ := fun v => if v ∈ B then 0 else 1 + K v
  have hVB_ne : (V \ B).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hBV]; omega)
  obtain ⟨v0, hv0⟩ := hVB_ne
  have hpos : ∃ v ∈ V, 0 < μ v :=
    ⟨v0, (mem_sdiff.mp hv0).1, by simp [μ, (mem_sdiff.mp hv0).2]⟩
  have hmass : ∑ v ∈ V, μ v ≤ q * (s - 1) := by
    have hsplit : ∑ v ∈ V, μ v = ∑ v ∈ B, μ v + ∑ v ∈ V \ B, μ v :=
      (Finset.sum_sdiff hBV).symm.trans (add_comm _ _)
    have hB0 : ∑ v ∈ B, μ v = 0 := Finset.sum_eq_zero fun v hv => by simp [μ, hv]
    have hVB : ∑ v ∈ V \ B, μ v = (V \ B).card + ∑ v ∈ V \ B, K v := by
      have h1 : ∑ v ∈ V \ B, μ v = ∑ v ∈ V \ B, (1 + K v) :=
        Finset.sum_congr rfl fun v hv => by simp [μ, (mem_sdiff.mp hv).2]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsplit, hB0, zero_add, hVB, card_sdiff_of_subset hBV]
    omega
  refine WeightedJoint.weighted_exit none μ free hpos hmass fun u huV hμu => ?_
  have huNotB : u ∉ B := by
    intro huB; simp [μ, huB] at hμu
  have huVB : u ∈ V \ B := mem_sdiff.mpr ⟨huV, huNotB⟩
  have hlt := hno u huVB
  have hdisj : Disjoint (outN D B u) (outN D (V \ B) u) := by
    rw [disjoint_left]
    intro w hw1 hw2
    exact (mem_sdiff.mp (mem_outN.mp hw2).1).2 (mem_outN.mp hw1).1
  have hunion : outN D V u = outN D B u ∪ outN D (V \ B) u := by
    ext w
    simp only [mem_union, mem_outN, mem_sdiff]
    constructor
    · rintro ⟨hwV, hwu⟩
      by_cases hwB : w ∈ B
      · exact Or.inl ⟨hwB, hwu⟩
      · exact Or.inr ⟨⟨hwV, hwB⟩, hwu⟩
    · rintro (⟨hwB, hwu⟩ | ⟨⟨hwV, _⟩, hwu⟩)
      · exact ⟨hBV hwB, hwu⟩
      · exact ⟨hwV, hwu⟩
  have hcard_split : (outN D V u).card = (outN D B u).card + (outN D (V \ B) u).card := by
    rw [hunion, card_union_of_disjoint hdisj]
  have hsum_out : ∑ w ∈ outN D V u, μ w = (outN D (V \ B) u).card + ∑ w ∈ outN D (V \ B) u, K w := by
    rw [hunion, Finset.sum_union hdisj]
    have h0 : ∑ w ∈ outN D B u, μ w = 0 :=
      Finset.sum_eq_zero fun w hw => by simp [μ, (mem_outN.mp hw).1]
    have h1 : ∑ w ∈ outN D (V \ B) u, μ w = ∑ w ∈ outN D (V \ B) u, (1 + K w) :=
      Finset.sum_congr rfl fun w hw => by simp [μ, (mem_sdiff.mp (mem_outN.mp hw).1).2]
    rw [h0, zero_add, h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hregu := reg u huV
  omega

/-- Reverse ball of radius `r` into `p`: `{v ∈ V | ∃ j ≤ r, Walk D V v p j}`. -/
noncomputable def revBall (D : CH.Digraph) (V : Finset ℕ) (p r : ℕ) : Finset ℕ :=
  V.filter (fun v => ∃ j ≤ r, Walk D V v p j)

/-- **Corollary 2a (`weighted_bonus_avoiding_revBall`)**:
When `B = revBall D V p (q - 2)` (`3 ≤ q, p ∈ V`), every `x ∈ outN D V p` sends `0` arcs into `B`
by `QFree D V q`, so the witness `u` from `weighted_bonus_avoiding` lies in `V \ (B ∪ outN D V p)`! -/
theorem weighted_bonus_avoiding_revBall {D : CH.Digraph} {V : Finset ℕ} {q s p : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (reg : OutEq s D V)
    (hcard : V.card = q * (s - 1) + 2) (none : NoHost q (s - 1))
    (_hpV : p ∈ V) (hB2 : 2 ≤ (revBall D V p (q - 2)).card)
    (hBlt : (revBall D V p (q - 2)).card < V.card)
    (K : ℕ → ℕ) (hKsum : ∑ w ∈ V \ revBall D V p (q - 2), K w ≤ (revBall D V p (q - 2)).card - 2) :
    ∃ u ∈ V \ (revBall D V p (q - 2) ∪ outN D V p),
      2 + ∑ w ∈ outN D (V \ revBall D V p (q - 2)) u, K w ≤ (outN D (revBall D V p (q - 2)) u).card := by
  set B := revBall D V p (q - 2)
  obtain ⟨u, huVB, hineq⟩ := weighted_bonus_avoiding free reg hcard none (filter_subset _ _) hB2 hBlt K hKsum
  have huV : u ∈ V := (mem_sdiff.mp huVB).1
  have huNotB : u ∉ B := (mem_sdiff.mp huVB).2
  have huNotO : u ∉ outN D V p := by
    intro huO
    have hpu : D p u = true := (mem_outN.mp huO).2
    have hBne : (outN D B u).Nonempty := card_pos.mp (by
      change 2 + _ ≤ (outN D B u).card at hineq; omega)
    obtain ⟨b, hb⟩ := hBne
    obtain ⟨hbB, hub⟩ := mem_outN.mp hb
    obtain ⟨hbV, j, hj, wbp⟩ := mem_filter.mp hbB
    have wpb : Walk D V p b 2 :=
      ((Walk.refl p).snoc huV hpu).snoc hbV hub
    exact free p (2 + j) (by omega) (by omega) (wpb.append wbp)
  refine ⟨u, mem_sdiff.mpr ⟨huV, ?_⟩, hineq⟩
  simp only [mem_union, not_or]
  exact ⟨huNotB, huNotO⟩

/-! ### Section 3: Universal `b → p` Adjacent-Parent `spare = 1` Theorem -/

/-- **Theorem 5 (`adjacent_parent_spare_one`)**:
For EVERY `3 ≤ q`, `1 ≤ s`, `QFree D V q`, `OutEq s D V`, `p ∈ V`, and `b ∈ inN D V p` (`b → p`),
every `z ∈ (ball D V p (q - 2)).erase p` sends ZERO arcs to `{p, b}`, and therefore satisfies
`NativeCascade.spare D (V \ {p, b}) (s - 1) z = 1`! -/
theorem adjacent_parent_spare_one {D : CH.Digraph} {V : Finset ℕ} {q s p b z : ℕ}
    (hq : 3 ≤ q) (hs : 1 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (hpV : p ∈ V) (hb : b ∈ inN D V p)
    (hz : z ∈ (ball D V p (q - 2)).erase p) :
    D z p ≠ true ∧ D z b ≠ true ∧
      FundedCascade.spare D (V \ {p, b}) (s - 1) z = 1 := by
  have hzp : z ≠ p := (mem_erase.mp hz).1
  have hzB : z ∈ ball D V p (q - 2) := (mem_erase.mp hz).2
  obtain ⟨hzV, j, hj, wpz⟩ := mem_ball.mp hzB
  have hjpos : 1 ≤ j := by
    cases j with
    | zero => cases wpz; exact absurd rfl hzp
    | succ _ => omega
  obtain ⟨hbV, hbp⟩ := mem_inN.mp hb
  have hno_p : D z p ≠ true := fun hzp_arc =>
    free p (j + 1) (by omega) (by omega) (wpz.snoc hpV hzp_arc)
  have hno_b : D z b ≠ true := fun hzb_arc =>
    free p (j + 2) (by omega) (by omega) ((wpz.snoc hbV hzb_arc).snoc hpV hbp)
  refine ⟨hno_p, hno_b, ?_⟩
  have hout_eq : outN D (V \ {p, b}) z = outN D V z := by
    ext w
    simp only [mem_outN, mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨⟨hwV, _⟩, hzw⟩; exact ⟨hwV, hzw⟩
    · rintro ⟨hwV, hzw⟩
      refine ⟨⟨hwV, ⟨?_, ?_⟩⟩, hzw⟩
      · rintro rfl; exact hno_p hzw
      · rintro rfl; exact hno_b hzw
  unfold FundedCascade.spare
  rw [hout_eq, reg z hzV]
  omega

/-! ### Axiom Audits -/

ch_catalog_axioms carrier_vertex_in_expansion
ch_catalog_axioms carrier_linear_vertex_in_expansion
ch_catalog_axioms carrier_quadratic_edge_cut
ch_catalog_axioms carrier_low_indegree_card_cap
ch_catalog_axioms weighted_bonus_avoiding
ch_catalog_axioms weighted_bonus_avoiding_revBall
ch_catalog_axioms adjacent_parent_spare_one

end LeanCH.BR.Closure.Factor3aExpansionAndBonusClosure
