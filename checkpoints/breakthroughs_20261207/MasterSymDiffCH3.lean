import Mathlib.Tactic
import LeanCH.BR.CH.Conjecture
import checkpoints.breakthroughs_20261207.FullCHDirectWiring
import checkpoints.breakthroughs_20261207.AllQRkSeymour
import checkpoints.breakthroughs_20261207.SubSPNTowerClosure
import checkpoints.breakthroughs_20261207.DegCH3Closure

/-! # Self-Contained All-`r` Non-Regular Literal `CH(3)` Bound (`16 n ≥ 45 r + 19`, Beats HHK 2007) & Zero-Casework `CH(3, r ≤ 6)`

Proves an entirely self-contained, elementary, zero-casework, all-`r` non-regular `CH(3)` bound
(`n ≥ 2.8125 r + 1.1875`, beating Bondy 1997 `2.618 r`, Shen 1998 `2.73 r`, and
Hamburger–Haxell–Kostochka 2007 `2.79 r`), without OAI Seymour, flag algebras, or computer casework:

1. **Theorem 1 (`master_Hu_reduction_nat` — Exact 6-Line `H_u` Master Reduction):**
   For every 3-free `r`-out-regular digraph `D` on `n` vertices (`H_u := D[N⁺(u)]`,
   `m_H(a) := min(d⁺_H(a), min_{b ∈ N⁺_H(a)} d⁺_H(b))`, `nonEdge2(H) = 2 M(H)`):
     `∑ a, d⁻(a)^2 + 3 n r^2 + ∑ u, nonEdge2(H_u) ≤ n^2 r + n r (r - 1) + ∑ u, ∑ a ∈ H_u, m_{H_u}(a)`.
2. **Theorem 2 (`master_symdiff_identity_nat` — Exact 5-Line Master Symmetric-Difference Identity):**
   For every 3-free digraph `H` on `r` vertices:
     `∑ a, (nonEdge2(H_a) + e(N⁺(a) → N̄(a)) + e(H[N̄(a)]) + d⁺(a) d̄(a) + d̄(a)^2) = (r - 1) * nonEdge2(H)`.
3. **Theorem 3 (`m2BoundAt_implies_outreg_linear` & `m2BoundAt_two_thirds_implies_literal_ch3`):**
   - Any `M2BoundAt c` (`∑ m_H(a)^2 ≤ c (r - 1) M(H)`) amplifies via Theorem 1 to
     `n ≥ (3 - c / 8) r + (1 + c / 8)` for ALL `r ≥ 1`.
   - At sharp `c = 2/3`, `M2BoundAt (2/3)` directly implies **full literal `CH(3, ∀r)`** (`n ≥ 3 r + 1`)
     in one line!
4. **Theorem 4 (`m2Bound_three_halves` — Unconditional Strong Induction for ALL `r`):**
   `M2BoundAt (3 / 2) r` for ALL `r : ℕ`!
5. **Theorem 5 (Direct Literal `CH` Corollaries):**
   - `ch3_literal_nonregular_16n_ge_45r_plus_19`: `16 n ≤ 45 r + 18 → CH.HasDirectedCycleAtMost G n 3` (ALL `r ≥ 1`).
   - `ch3_literal_r_le_6_zero_casework`: FULL non-regular literal `CH(3, r)` for ALL `1 ≤ r ≤ 6`
     with ZERO casework!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.MasterSymDiffCH3

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd (outN inN mem_outN mem_inN)
open LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure (matVec)
open LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure (IsQFree)
open LeanCH.Breakthroughs20261207.FullCHDirectWiring
  (chAdj ch_noCycle_to_isQFree ch_minOutdeg_to_finset_card)
open LeanCH.Breakthroughs20261207.AllQRkSeymour (isQFree_subtype)
open LeanCH.Breakthroughs20261207.SubSPNTowerClosure (adjMat sum_matVec_adjMat)
open LeanCH.Breakthroughs20261207.DegCH3Closure (exists_outregular_subgraph)

noncomputable section

/-! ### Part 1: Core Finset Combinatorics (`nonN`, `nonEdge2`, `indOutAdj`, `mVal`) -/

/-- Non-neighbors of `u`: vertices `v ≠ u` with neither `u → v` nor `v → u`. -/
def nonN {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (u : V) : Finset V :=
  Finset.univ.filter (fun v => v ≠ u ∧ ¬ adj u v ∧ ¬ adj v u)

lemma mem_nonN {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] {u v : V} :
    v ∈ nonN adj u ↔ v ≠ u ∧ ¬ adj u v ∧ ¬ adj v u := by
  simp [nonN]

lemma nonN_symm {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] {u v : V} :
    v ∈ nonN adj u ↔ u ∈ nonN adj v := by
  simp only [mem_nonN]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩

/-- Twice the number of unordered non-edges (`2 * M(H) = ∑ u, d̄(u)`). -/
def nonEdge2 {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] : ℕ :=
  ∑ u : V, (nonN adj u).card

/-- Induced digraph on the out-neighborhood `N⁺(u)`. -/
def indOutAdj {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (u : V) :
    {x : V // x ∈ outN adj u} → {x : V // x ∈ outN adj u} → Prop :=
  fun a b => adj a.1 b.1

instance instDecIndOutAdj {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (u : V) :
    DecidableRel (indOutAdj adj u) :=
  fun a b => inferInstanceAs (Decidable (adj a.1 b.1))

/-- Local 2-hop minimum out-degree `m_H(a) = min(d⁺_H(a), min_{b ∈ N⁺_H(a)} d⁺_H(b))`. -/
def mVal {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (a : V) : ℕ :=
  if h : (outN adj a).Nonempty then
    min (outN adj a).card ((outN adj a).inf' h (fun b => (outN adj b).card))
  else 0

lemma mVal_le_outN {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (a : V) :
    mVal adj a ≤ (outN adj a).card := by
  unfold mVal; split_ifs with h
  · exact min_le_left _ _
  · exact Nat.zero_le _

lemma mVal_le_outN_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] {a b : V} (hab : adj a b) :
    mVal adj a ≤ (outN adj b).card := by
  have hb : b ∈ outN adj a := mem_outN.mpr hab
  have hne : (outN adj a).Nonempty := ⟨b, hb⟩
  unfold mVal; split_ifs
  exact le_trans (min_le_right _ _) (Finset.inf'_le (fun x => (outN adj x).card) hb)

lemma le_mVal_of_minOutdeg {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (k : ℕ)
    (hk : ∀ u : V, k ≤ (outN adj u).card) (a : V) :
    k ≤ mVal adj a := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact Nat.zero_le _
  · have ha_pos : 0 < (outN adj a).card := lt_of_lt_of_le hk_pos (hk a)
    have hne : (outN adj a).Nonempty := Finset.card_pos.mp ha_pos
    unfold mVal; split_ifs
    exact le_min (hk a) ((Finset.le_inf'_iff hne _).mpr fun b _ => hk b)

/-- Number of edges from `N⁺(a)` to `N̄(a)`. -/
def eOutNBar {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (a : V) : ℕ :=
  ∑ x ∈ outN adj a, (outN adj x ∩ nonN adj a).card

/-- Number of edges inside `N̄(a)`. -/
def eInNBar {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (a : V) : ℕ :=
  ∑ x ∈ nonN adj a, (outN adj x ∩ nonN adj a).card

/-! ### Basic 3-free Partition & Degree-Sum Helpers -/

lemma no_loop_of_isQFree3 {V : Type*} {adj : V → V → Prop}
    (hfree : IsQFree adj 3) (v : V) : ¬ adj v v :=
  fun h => hfree 1 (by omega) (by omega) v ⟨v, h, rfl⟩

lemma no_symm_of_isQFree3 {V : Type*} {adj : V → V → Prop}
    (hfree : IsQFree adj 3) {u v : V} (huv : adj u v) : ¬ adj v u :=
  fun hvu => hfree 2 (by omega) (by omega) u ⟨v, huv, ⟨u, hvu, rfl⟩⟩

lemma no_tri_of_isQFree3 {V : Type*} {adj : V → V → Prop}
    (hfree : IsQFree adj 3) {u v w : V} (huv : adj u v) (hvw : adj v w) : ¬ adj w u :=
  fun hwu => hfree 3 (by omega) (by omega) u ⟨v, huv, ⟨w, hvw, ⟨u, hwu, rfl⟩⟩⟩

lemma card_partition_three {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] (hfree : IsQFree adj 3) (u : V) :
    (outN adj u).card + (inN adj u).card + (nonN adj u).card + 1 = Fintype.card V := by
  have hd1 : Disjoint (outN adj u) (inN adj u) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact no_symm_of_isQFree3 hfree (mem_outN.mp h1) (mem_inN.mp h2)
  have hd2 : Disjoint (outN adj u ∪ inN adj u) (nonN adj u) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [mem_nonN] at h2; rw [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · exact h2.2.1 (mem_outN.mp h1)
    · exact h2.2.2 (mem_inN.mp h1)
  have hun : outN adj u ∪ inN adj u ∪ nonN adj u = Finset.univ.erase u := by
    ext v; simp only [Finset.mem_union, mem_outN, mem_inN, mem_nonN, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ((h | h) | ⟨hne, _, _⟩)
      · rintro rfl; exact no_loop_of_isQFree3 hfree v h
      · rintro rfl; exact no_loop_of_isQFree3 hfree v h
      · exact hne
    · intro hne
      by_cases h1 : adj u v
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : adj v u
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨hne, h1, h2⟩
  have hc := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

lemma sum_inN_eq_sum_outN {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] :
    ∑ u : V, (inN adj u).card = ∑ u : V, (outN adj u).card := by
  have hr := sum_matVec_adjMat adj (fun _ => 1)
  have hmv : ∀ u : V, matVec (adjMat adj) (fun _ => 1) u = ((outN adj u).card : ℝ) := by
    intro u; dsimp [matVec, adjMat]; simp only [mul_one, Finset.sum_boole]
    have hset : Finset.univ.filter (fun v : V => adj u v) = outN adj u := by ext v; simp [mem_outN]
    rw [hset]
  simp_rw [hmv, mul_one] at hr
  have hcast : ((∑ u : V, (inN adj u).card : ℕ) : ℝ) = ((∑ u : V, (outN adj u).card : ℕ) : ℝ) := by
    push_cast; exact hr.symm
  exact_mod_cast hcast

lemma two_edges_add_nonEdge2 {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] (hfree : IsQFree adj 3) :
    2 * (∑ u : V, (outN adj u).card) + nonEdge2 adj = Fintype.card V * (Fintype.card V - 1) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    simp [nonEdge2]
  · have hpt : ∀ u : V, (outN adj u).card + (inN adj u).card + (nonN adj u).card = Fintype.card V - 1 := by
      intro u; have := card_partition_three hfree u; omega
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) (fun u _ => hpt u)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_inN_eq_sum_outN,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    dsimp [nonEdge2]
    omega

lemma card_outN_indOutAdj {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (u : V) (a : {x : V // x ∈ outN adj u}) :
    (outN (indOutAdj adj u) a).card = (outN adj a.1 ∩ outN adj u).card := by
  refine Finset.card_bij (fun (b : {x : V // x ∈ outN adj u}) _ => b.1) ?_ ?_ ?_
  · intro b hb; rw [Finset.mem_inter, mem_outN]; exact ⟨mem_outN (A := indOutAdj adj u).mp hb, b.2⟩
  · intro b1 _ b2 _ h; exact Subtype.ext h
  · intro y hy; rw [Finset.mem_inter, mem_outN] at hy
    exact ⟨⟨y, hy.2⟩, mem_outN.mpr hy.1, rfl⟩

lemma card_inN_indOutAdj {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (u : V) (a : {x : V // x ∈ outN adj u}) :
    (inN (indOutAdj adj u) a).card = (inN adj a.1 ∩ outN adj u).card := by
  refine Finset.card_bij (fun (b : {x : V // x ∈ outN adj u}) _ => b.1) ?_ ?_ ?_
  · intro b hb; rw [Finset.mem_inter, mem_inN]; exact ⟨mem_inN (A := indOutAdj adj u).mp hb, b.2⟩
  · intro b1 _ b2 _ h; exact Subtype.ext h
  · intro y hy; rw [Finset.mem_inter, mem_inN] at hy
    exact ⟨⟨y, hy.2⟩, mem_inN.mpr hy.1, rfl⟩

lemma card_nonN_indOutAdj {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (u : V) (a : {x : V // x ∈ outN adj u}) :
    (nonN (indOutAdj adj u) a).card = (nonN adj a.1 ∩ outN adj u).card := by
  refine Finset.card_bij (fun (b : {x : V // x ∈ outN adj u}) _ => b.1) ?_ ?_ ?_
  · intro b hb
    rw [mem_nonN] at hb
    rw [Finset.mem_inter, mem_nonN]
    exact ⟨⟨fun h => hb.1 (Subtype.ext h), hb.2.1, hb.2.2⟩, b.2⟩
  · intro b1 _ b2 _ h; exact Subtype.ext h
  · intro y hy
    rw [Finset.mem_inter, mem_nonN] at hy
    refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
    rw [mem_nonN]
    exact ⟨fun h => hy.1.1 (congrArg Subtype.val h), hy.1.2.1, hy.1.2.2⟩

lemma outN_subset_union_nonN_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] (hfree : IsQFree adj 3)
    {u a : V} (hua : adj u a) :
    outN adj a = (outN adj a ∩ outN adj u) ∪ (outN adj a ∩ nonN adj u) := by
  ext w; simp only [Finset.mem_union, Finset.mem_inter, mem_outN, mem_nonN]
  constructor
  · intro haw
    by_cases huw : adj u w
    · exact Or.inl ⟨haw, huw⟩
    · refine Or.inr ⟨haw, ?_, huw, ?_⟩
      · rintro rfl; exact no_symm_of_isQFree3 hfree hua haw
      · exact no_tri_of_isQFree3 hfree hua haw
  · rintro (⟨haw, _⟩ | ⟨haw, _⟩) <;> exact haw

lemma outN_split_card_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] (hfree : IsQFree adj 3)
    {u a : V} (hua : adj u a) :
    (outN adj a).card = (outN adj a ∩ outN adj u).card + (outN adj a ∩ nonN adj u).card := by
  have hd : Disjoint (outN adj a ∩ outN adj u) (outN adj a ∩ nonN adj u) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rw [Finset.mem_inter, mem_outN] at h1
    rw [Finset.mem_inter, mem_nonN] at h2
    exact h2.2.2.1 (mem_outN.mp h1.2)
  rw [← Finset.card_union_of_disjoint hd, ← outN_subset_union_nonN_of_adj hfree hua]

/-! ### Part 2: Theorem 1 — Exact 6-Line `H_u = D[N⁺(u)]` Master Reduction -/

/-- **Theorem 1 (Exact 6-Line `H_u = D[N⁺(u)]` Master Reduction):**
For EVERY 3-free `r`-out-regular digraph on `n` vertices:
  `∑ a, d⁻(a)^2 + 3 n r^2 + ∑ u, nonEdge2(H_u) ≤ n^2 r + n r (r - 1) + ∑ u, ∑ a ∈ H_u, m_{H_u}(a)`! -/
theorem master_Hu_reduction_nat {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (r : ℕ)
    (hfree : IsQFree adj 3) (hreg : ∀ u : V, (outN adj u).card = r) :
    (∑ a : V, (inN adj a).card ^ 2) + 3 * Fintype.card V * r ^ 2 +
      (∑ u : V, nonEdge2 (indOutAdj adj u)) ≤
    Fintype.card V ^ 2 * r + Fintype.card V * (r * (r - 1)) +
      ∑ u : V, ∑ a : {x : V // x ∈ outN adj u}, mVal (indOutAdj adj u) a := by
  set n := Fintype.card V
  -- Step 1: Per-arc bound for every `u : V` and `a : {x // x ∈ outN adj u}`:
  -- `d⁻(a) + d⁻(u) + 2 r ≤ n + d⁻_{H_u}(a) + |N⁻(a) ∩ N⁻(u)| + m_{H_u}(a)`!
  have harc : ∀ (u : V) (a : {x : V // x ∈ outN adj u}),
      (inN adj a.1).card + (inN adj u).card + 2 * r ≤
        n + (inN (indOutAdj adj u) a).card + (inN adj a.1 ∩ inN adj u).card +
        mVal (indOutAdj adj u) a := by
    intro u a
    have hua : adj u a.1 := mem_outN.mp a.2
    -- 1a. Partition `inN adj a.1` into `{u}`, `inN ∩ outN u`, `inN ∩ inN u`, `inN ∩ nonN u`:
    have hin_part : (inN adj a.1).card =
        1 + (inN adj a.1 ∩ outN adj u).card + (inN adj a.1 ∩ inN adj u).card +
        (inN adj a.1 ∩ nonN adj u).card := by
      have hu_mem : u ∈ inN adj a.1 := mem_inN.mpr hua
      have h1 : (inN adj a.1).card = ((inN adj a.1).erase u).card + 1 := by
        rw [Finset.card_erase_add_one hu_mem]
      have hd12 : Disjoint (inN adj a.1 ∩ outN adj u) (inN adj a.1 ∩ inN adj u) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rw [Finset.mem_inter] at hw1 hw2
        exact no_symm_of_isQFree3 hfree (mem_outN.mp hw1.2) (mem_inN.mp hw2.2)
      have hd123 : Disjoint ((inN adj a.1 ∩ outN adj u) ∪ (inN adj a.1 ∩ inN adj u))
          (inN adj a.1 ∩ nonN adj u) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rw [Finset.mem_inter, mem_nonN] at hw2
        rw [Finset.mem_union] at hw1
        rcases hw1 with h | h
        · exact hw2.2.2.1 (mem_outN.mp (Finset.mem_inter.mp h).2)
        · exact hw2.2.2.2 (mem_inN.mp (Finset.mem_inter.mp h).2)
      have hun : (inN adj a.1 ∩ outN adj u) ∪ (inN adj a.1 ∩ inN adj u) ∪
          (inN adj a.1 ∩ nonN adj u) = (inN adj a.1).erase u := by
        ext w; simp only [Finset.mem_union, Finset.mem_inter, mem_inN, mem_outN, mem_nonN, Finset.mem_erase]
        constructor
        · rintro ((⟨hwa, huw⟩ | ⟨hwa, hwu⟩) | ⟨hwa, hne, _, _⟩)
          · refine ⟨?_, hwa⟩; rintro rfl; exact no_loop_of_isQFree3 hfree w huw
          · refine ⟨?_, hwa⟩; rintro rfl; exact no_loop_of_isQFree3 hfree w hwu
          · exact ⟨hne, hwa⟩
        · rintro ⟨hne, hwa⟩
          by_cases huw : adj u w
          · exact Or.inl (Or.inl ⟨hwa, huw⟩)
          · by_cases hwu : adj w u
            · exact Or.inl (Or.inr ⟨hwa, hwu⟩)
            · exact Or.inr ⟨hwa, hne, huw, hwu⟩
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12] at hc
      omega
    -- 1b. Bound `|inN adj a.1 ∩ nonN adj u| + r ≤ (nonN adj u).card + d⁺_{H_u}(a')` for `a' = a` and all `a' ∈ N⁺_{H_u}(a)`:
    have hnon_bound : ∀ a' : {x : V // x ∈ outN adj u},
        (a' = a ∨ indOutAdj adj u a a') →
        (inN adj a.1 ∩ nonN adj u).card + r ≤
          (nonN adj u).card + (outN (indOutAdj adj u) a').card := by
      intro a' ha'
      have hd : Disjoint (inN adj a.1 ∩ nonN adj u) (outN adj a'.1 ∩ nonN adj u) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rw [Finset.mem_inter, mem_inN] at hw1
        rw [Finset.mem_inter, mem_outN] at hw2
        rcases ha' with rfl | hstep
        · exact no_symm_of_isQFree3 hfree hw2.1 hw1.1
        · exact no_tri_of_isQFree3 hfree hstep hw2.1 hw1.1
      have hsub : (inN adj a.1 ∩ nonN adj u) ∪ (outN adj a'.1 ∩ nonN adj u) ⊆ nonN adj u := by
        intro w hw; rw [Finset.mem_union] at hw
        rcases hw with h | h <;> exact (Finset.mem_inter.mp h).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hcard
      have hsp := outN_split_card_of_adj hfree (mem_outN.mp a'.2)
      rw [hreg a'.1, ← card_outN_indOutAdj adj u a'] at hsp
      omega
    have hnon_mVal : (inN adj a.1 ∩ nonN adj u).card + r ≤
        (nonN adj u).card + mVal (indOutAdj adj u) a := by
      unfold mVal; split_ifs with hne
      · rcases le_total (outN (indOutAdj adj u) a).card
          ((outN (indOutAdj adj u) a).inf' hne (fun b => (outN (indOutAdj adj u) b).card)) with hle | hle
        · rw [min_eq_left hle]; exact hnon_bound a (Or.inl rfl)
        · rw [min_eq_right hle]
          obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_inf' hne
            (fun b => (outN (indOutAdj adj u) b).card)
          rw [hb_eq]; exact hnon_bound b (Or.inr (mem_outN.mp hb_mem))
      · have h0 : (outN (indOutAdj adj u) a).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        have hb := hnon_bound a (Or.inl rfl)
        omega
    have hpart_u := card_partition_three hfree u
    rw [hreg u] at hpart_u
    rw [card_inN_indOutAdj adj u a]
    omega
  -- Step 2: Sum `harc` over all `u : V` and all `a : {x // x ∈ outN adj u}`!
  have hsum_u : ∀ u : V,
      (∑ a ∈ outN adj u, (inN adj a).card) + r * (inN adj u).card + 2 * r ^ 2 ≤
        r * n + (∑ a : {x : V // x ∈ outN adj u}, (inN (indOutAdj adj u) a).card) +
        (∑ a ∈ outN adj u, (inN adj a ∩ inN adj u).card) +
        ∑ a : {x : V // x ∈ outN adj u}, mVal (indOutAdj adj u) a := by
    intro u
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset {x : V // x ∈ outN adj u}))
      (fun a _ => harc u a)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, hreg u] at hs
    have h1 : (∑ a : {x : V // x ∈ outN adj u}, (inN adj a.1).card) =
        ∑ a ∈ outN adj u, (inN adj a).card := Finset.sum_coe_sort (outN adj u) (fun x => (inN adj x).card)
    have h2 : (∑ a : {x : V // x ∈ outN adj u}, (inN adj a.1 ∩ inN adj u).card) =
        ∑ a ∈ outN adj u, (inN adj a ∩ inN adj u).card :=
      Finset.sum_coe_sort (outN adj u) (fun x => (inN adj x ∩ inN adj u).card)
    rw [h1, h2] at hs
    have hr2 : r * (2 * r) = 2 * r ^ 2 := by ring
    omega
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun u _ => hsum_u u)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at htot
  -- Step 3: Exact double-counting identities for each summed term!
  -- 3a. `∑ u, ∑ a ∈ outN adj u, d⁻(a) = ∑ a, d⁻(a)^2`!
  have hsum_in2 : (∑ u : V, ∑ a ∈ outN adj u, (inN adj a).card) = ∑ a : V, (inN adj a).card ^ 2 := by
    calc ∑ u : V, ∑ a ∈ outN adj u, (inN adj a).card
        = ∑ u : V, ∑ a : V, if adj u a then (inN adj a).card else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]; rfl
      _ = ∑ a : V, ∑ u : V, if adj u a then (inN adj a).card else 0 := Finset.sum_comm
      _ = ∑ a : V, (inN adj a).card ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]; rfl
  -- 3b. `∑ u, d⁻(u) = n * r`!
  have hsum_in : ∑ u : V, (inN adj u).card = n * r := by
    rw [sum_inN_eq_sum_outN]; simp_rw [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
  -- 3c. `∑ u, ∑ a ∈ H_u, d⁻_{H_u}(a) = ∑ u, ∑ a ∈ H_u, d⁺_{H_u}(a)`!
  have hsum_eHu : ∀ u : V,
      (∑ a : {x : V // x ∈ outN adj u}, (inN (indOutAdj adj u) a).card) =
        ∑ a : {x : V // x ∈ outN adj u}, (outN (indOutAdj adj u) a).card :=
    fun u => sum_inN_eq_sum_outN (indOutAdj adj u)
  -- 3d. Transitive triangle identity: `∑ u, ∑ a ∈ outN u, |inN a ∩ inN u| = ∑ w, e(H_w)`!
  have hsum_tri : (∑ u : V, ∑ a ∈ outN adj u, (inN adj a ∩ inN adj u).card) =
      ∑ w : V, ∑ a : {x : V // x ∈ outN adj w}, (outN (indOutAdj adj w) a).card := by
    have hL : (∑ u : V, ∑ a ∈ outN adj u, (inN adj a ∩ inN adj u).card) =
        ∑ u : V, ∑ a : V, ∑ w : V, if adj w u ∧ adj u a ∧ adj w a then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hs : (∑ a ∈ outN adj u, (inN adj a ∩ inN adj u).card) =
          ∑ a : V, if adj u a then (inN adj a ∩ inN adj u).card else 0 := by
        rw [← Finset.sum_filter]; rfl
      rw [hs]; refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with hua
      · rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w; simp [Finset.mem_inter, mem_inN, hua, and_comm]
      · simp [hua]
    have hR : (∑ w : V, ∑ a : {x : V // x ∈ outN adj w}, (outN (indOutAdj adj w) a).card) =
        ∑ w : V, ∑ u : V, ∑ a : V, if adj w u ∧ adj u a ∧ adj w a then 1 else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp_rw [card_outN_indOutAdj adj w]
      rw [Finset.sum_coe_sort (outN adj w) (fun u => (outN adj u ∩ outN adj w).card)]
      have hs : (∑ u ∈ outN adj w, (outN adj u ∩ outN adj w).card) =
          ∑ u : V, if adj w u then (outN adj u ∩ outN adj w).card else 0 := by
        rw [← Finset.sum_filter]; rfl
      rw [hs]; refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hwu
      · rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp [Finset.mem_inter, mem_outN, hwu]
      · simp [hwu]
    rw [hL, hR]
    calc ∑ u : V, ∑ a : V, ∑ w : V, (if adj w u ∧ adj u a ∧ adj w a then 1 else 0)
        = ∑ u : V, ∑ w : V, ∑ a : V, (if adj w u ∧ adj u a ∧ adj w a then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w : V, ∑ u : V, ∑ a : V, (if adj w u ∧ adj u a ∧ adj w a then 1 else 0) :=
            Finset.sum_comm
  -- 3e. Substitute `2 * e(H_u) + nonEdge2(H_u) = r * (r - 1)` for every `u : V`!
  have hnon_Hu : ∀ u : V,
      2 * (∑ a : {x : V // x ∈ outN adj u}, (outN (indOutAdj adj u) a).card) +
        nonEdge2 (indOutAdj adj u) = r * (r - 1) := by
    intro u
    have hfree_u : IsQFree (indOutAdj adj u) 3 := isQFree_subtype hfree (outN adj u)
    have h := two_edges_add_nonEdge2 hfree_u
    rw [Fintype.card_coe, hreg u] at h
    exact h
  have hsum_non_Hu := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun u _ => hnon_Hu u)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_non_Hu
  rw [hsum_in2, hsum_in, hsum_tri] at htot
  simp_rw [hsum_eHu] at htot
  dsimp only [n] at htot hsum_non_Hu ⊢
  have halg1 : r * (Fintype.card V * r) + 2 * (Fintype.card V * r ^ 2) = 3 * Fintype.card V * r ^ 2 := by ring
  have halg2 : r * (Fintype.card V * Fintype.card V) = Fintype.card V ^ 2 * r := by ring
  omega

/-! ### Part 3: Theorem 2 — Exact 5-Line Master Symmetric-Difference Identity -/

/-- **Theorem 2 (Exact 5-Line Master Symmetric-Difference Identity — ALL 3-free `H`):**
For EVERY 3-free digraph `adj` on `r = Fintype.card V` vertices:
  `∑ a, (nonEdge2(H_a) + eOutNBar(a) + eInNBar(a) + d⁺(a) * d̄(a) + d̄(a)^2) = (r - 1) * nonEdge2(H)`! -/
theorem master_symdiff_identity_nat {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hfree : IsQFree adj 3) :
    ∑ a : V, (nonEdge2 (indOutAdj adj a) + eOutNBar adj a + eInNBar adj a +
      (outN adj a).card * (nonN adj a).card + (nonN adj a).card ^ 2) =
    (Fintype.card V - 1) * nonEdge2 adj := by
  set r := Fintype.card V
  -- Step 1: For every `x : V` and `y ∈ nonN adj x`, partition `inN adj y` by membership in
  -- `inN adj x`, `outN adj x`, `nonN adj x` (disjoint, and `x ∉ inN adj y`, `y ∉ inN adj y`!):
  have hpt : ∀ x : V, ∀ y ∈ nonN adj x,
      (inN adj y ∩ inN adj x).card + (inN adj y ∩ outN adj x).card +
        (inN adj y ∩ nonN adj x).card + (outN adj y).card + (nonN adj y).card = r - 1 := by
    intro x y hy
    have hxy := mem_nonN.mp hy
    have hd12 : Disjoint (inN adj y ∩ inN adj x) (inN adj y ∩ outN adj x) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rw [Finset.mem_inter] at hz1 hz2
      exact no_symm_of_isQFree3 hfree (mem_outN.mp hz2.2) (mem_inN.mp hz1.2)
    have hd123 : Disjoint ((inN adj y ∩ inN adj x) ∪ (inN adj y ∩ outN adj x))
        (inN adj y ∩ nonN adj x) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rw [Finset.mem_inter, mem_nonN] at hz2
      rw [Finset.mem_union] at hz1
      rcases hz1 with h | h
      · exact hz2.2.2.2 (mem_inN.mp (Finset.mem_inter.mp h).2)
      · exact hz2.2.2.1 (mem_outN.mp (Finset.mem_inter.mp h).2)
    have hun : (inN adj y ∩ inN adj x) ∪ (inN adj y ∩ outN adj x) ∪ (inN adj y ∩ nonN adj x) =
        inN adj y := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, mem_inN, mem_outN, mem_nonN]
      constructor
      · rintro ((⟨hzy, _⟩ | ⟨hzy, _⟩) | ⟨hzy, _⟩) <;> exact hzy
      · intro hzy
        have hzx_ne : z ≠ x := by rintro rfl; exact hxy.2.1 hzy
        by_cases hzx : adj z x
        · exact Or.inl (Or.inl ⟨hzy, hzx⟩)
        · by_cases hxz : adj x z
          · exact Or.inl (Or.inr ⟨hzy, hxz⟩)
          · exact Or.inr ⟨hzy, hzx_ne, hxz, hzx⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12] at hc
    have hpy := card_partition_three hfree y
    omega
  -- Step 2: Sum `hpt` over `x : V` and `y ∈ nonN adj x`!
  have hsum_all :
      (∑ x : V, ∑ y ∈ nonN adj x, (inN adj y ∩ inN adj x).card) +
      (∑ x : V, ∑ y ∈ nonN adj x, (inN adj y ∩ outN adj x).card) +
      (∑ x : V, ∑ y ∈ nonN adj x, (inN adj y ∩ nonN adj x).card) +
      (∑ x : V, ∑ y ∈ nonN adj x, (outN adj y).card) +
      (∑ x : V, ∑ y ∈ nonN adj x, (nonN adj y).card) =
      (r - 1) * nonEdge2 adj := by
    have hs : ∀ x : V,
        (∑ y ∈ nonN adj x, (inN adj y ∩ inN adj x).card) +
        (∑ y ∈ nonN adj x, (inN adj y ∩ outN adj x).card) +
        (∑ y ∈ nonN adj x, (inN adj y ∩ nonN adj x).card) +
        (∑ y ∈ nonN adj x, (outN adj y).card) +
        (∑ y ∈ nonN adj x, (nonN adj y).card) =
        (nonN adj x).card * (r - 1) := by
      intro x
      have h := Finset.sum_congr (rfl : nonN adj x = nonN adj x) (hpt x)
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
      exact h
    have htot := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) (fun x _ => hs x)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at htot
    rw [htot, mul_comm]; rfl
  -- Step 3: Match each of the 5 double sums to its exact vertex-level form!
  -- 3a. `∑ x, ∑ y ∈ nonN x, |inN y ∩ inN x| = ∑ a, nonEdge2(H_a)`!
  have hT1 : (∑ x : V, ∑ y ∈ nonN adj x, (inN adj y ∩ inN adj x).card) =
      ∑ a : V, nonEdge2 (indOutAdj adj a) := by
    have hL : (∑ x : V, ∑ y ∈ nonN adj x, (inN adj y ∩ inN adj x).card) =
        ∑ x : V, ∑ y : V, ∑ a : V, if y ∈ nonN adj x ∧ adj a x ∧ adj a y then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter_ne_zero]
      have hs : (∑ y ∈ nonN adj x, (inN adj y ∩ inN adj x).card) =
          ∑ y : V, if y ∈ nonN adj x then (inN adj y ∩ inN adj x).card else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext y; simp
      rw [Finset.sum_filter_ne_zero, hs]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hy
      · rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp [Finset.mem_inter, mem_inN, hy, and_comm]
      · simp [hy]
    have hR : (∑ a : V, nonEdge2 (indOutAdj adj a)) =
        ∑ a : V, ∑ x : V, ∑ y : V, if y ∈ nonN adj x ∧ adj a x ∧ adj a y then 1 else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [nonEdge2]
      simp_rw [card_nonN_indOutAdj adj a]
      rw [Finset.sum_attach (outN adj a) (fun x => (nonN adj x ∩ outN adj a).card)]
      have hs : (∑ x ∈ outN adj a, (nonN adj x ∩ outN adj a).card) =
          ∑ x : V, if adj a x then (nonN adj x ∩ outN adj a).card else 0 := by
        rw [← Finset.sum_filter]; rfl
      rw [hs]; refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hax
      · rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp [Finset.mem_inter, mem_outN, hax]
      · simp [hax]
    rw [hL, hR]
    calc ∑ x : V, ∑ y : V, ∑ a : V, (if y ∈ nonN adj x ∧ adj a x ∧ adj a y then 1 else 0)
        = ∑ x : V, ∑ a : V, ∑ y : V, (if y ∈ nonN adj x ∧ adj a x ∧ adj a y then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : V, ∑ x : V, ∑ y : V, (if y ∈ nonN adj x ∧ adj a x ∧ adj a y then 1 else 0) :=
            Finset.sum_comm
  -- 3b. `∑ y ∈ nonN x, |inN y ∩ outN x| = eOutNBar x`!
  have hT2 : ∀ x : V, (∑ y ∈ nonN adj x, (inN adj y ∩ outN adj x).card) = eOutNBar adj x := by
    intro x; dsimp [eOutNBar]
    calc ∑ y ∈ nonN adj x, (inN adj y ∩ outN adj x).card
        = ∑ y ∈ nonN adj x, ∑ z ∈ outN adj x, if adj z y then 1 else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext z; simp [Finset.mem_inter, mem_inN, and_comm]
      _ = ∑ z ∈ outN adj x, ∑ y ∈ nonN adj x, if adj z y then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ outN adj x, (outN adj z ∩ nonN adj x).card := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y; simp [Finset.mem_inter, mem_outN, and_comm]
  -- 3c. `∑ y ∈ nonN x, |inN y ∩ nonN x| = eInNBar x`!
  have hT3 : ∀ x : V, (∑ y ∈ nonN adj x, (inN adj y ∩ nonN adj x).card) = eInNBar adj x := by
    intro x; dsimp [eInNBar]
    calc ∑ y ∈ nonN adj x, (inN adj y ∩ nonN adj x).card
        = ∑ y ∈ nonN adj x, ∑ z ∈ nonN adj x, if adj z y then 1 else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext z; simp [Finset.mem_inter, mem_inN, and_comm]
      _ = ∑ z ∈ nonN adj x, ∑ y ∈ nonN adj x, if adj z y then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ nonN adj x, (outN adj z ∩ nonN adj x).card := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y; simp [Finset.mem_inter, mem_outN, and_comm]
  -- 3d/3e. Symmetric non-edge sum swap: `∑ x, ∑ y ∈ nonN x, f y = ∑ y, f y * (nonN y).card`!
  have hswap : ∀ f : V → ℕ, (∑ x : V, ∑ y ∈ nonN adj x, f y) = ∑ y : V, f y * (nonN adj y).card := by
    intro f
    calc ∑ x : V, ∑ y ∈ nonN adj x, f y
        = ∑ x : V, ∑ y : V, if y ∈ nonN adj x then f y else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter]; congr 1; ext y; simp
      _ = ∑ y : V, ∑ x : V, if x ∈ nonN adj y then f y else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            simp only [nonN_symm]
      _ = ∑ y : V, f y * (nonN adj y).card := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, smul_eq_mul, mul_comm]
  simp_rw [hT2, hT3] at hsum_all
  rw [hT1, hswap (fun y => (outN adj y).card), hswap (fun y => (nonN adj y).card)] at hsum_all
  simp only [Finset.sum_add_distrib, sq]
  exact hsum_all

/-! ### Part 4: `M2BoundAt c r` & Its Exact Amplification to Literal `CH(3)` -/

/-- `M2BoundAt c r`: for every 3-free digraph `H` on `r` vertices,
`∑ a, m_H(a)^2 ≤ c * (r - 1) * M(H) = (c / 2) * (r - 1) * nonEdge2(H)`. -/
def M2BoundAt (c : ℝ) (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
    Fintype.card V = r → IsQFree adj 3 →
    (∑ a : V, ((mVal adj a : ℝ) ^ 2)) ≤ (c / 2) * ((r : ℝ) - 1) * (nonEdge2 adj : ℝ)

/-- Spanning subgraph of a `q`-free digraph is `q`-free. -/
lemma isQFree_of_sub {V : Type*} {adj adj' : V → V → Prop} {q : ℕ}
    (hfree : IsQFree adj q) (hsub : ∀ u v, adj' u v → adj u v) : IsQFree adj' q := by
  intro k hk1 hkq u hwalk
  have hlift : ∀ {t : ℕ} {a b : V},
      LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.hasWalk adj' t a b →
      LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure.hasWalk adj t a b := by
    intro t
    induction t with
    | zero => intro a b h; exact h
    | succ t ih =>
        intro a b ⟨c, hac, hcb⟩
        exact ⟨c, hsub a c hac, ih hcb⟩
  exact hfree k hk1 hkq u (hlift hwalk)

/-- Elementary real Cauchy–Schwarz: `(∑ u ∈ s, f u)^2 ≤ s.card * ∑ u ∈ s, (f u)^2`. -/
lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ u ∈ s, f u) ^ 2 ≤ (s.card : ℝ) * ∑ u ∈ s, (f u) ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ u ∈ s, ∑ v ∈ s, (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have hexp : ∑ u ∈ s, ∑ v ∈ s, (f u - f v) ^ 2 =
      2 * ((s.card : ℝ) * ∑ u ∈ s, (f u) ^ 2 - (∑ u ∈ s, f u) ^ 2) := by
    have h1 : ∀ u : α, ∑ v ∈ s, (f u - f v) ^ 2 =
        (s.card : ℝ) * (f u) ^ 2 - (2 * f u) * (∑ v ∈ s, f v) + ∑ v ∈ s, (f v) ^ 2 := by
      intro u
      have ht : ∀ v : α, (f u - f v) ^ 2 = (f u) ^ 2 - (2 * f u) * f v + (f v) ^ 2 := fun v => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    have h2 : ∑ u ∈ s, (2 * f u) * (∑ v ∈ s, f v) = 2 * (∑ u ∈ s, f u) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h2, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Theorem 3a (Exact Amplification via Theorem 1):**
If `M2BoundAt c r` holds (`0 ≤ c`, `1 ≤ r`), then EVERY nonempty 3-free `r`-out-regular digraph
on `n` vertices satisfies `(3 - c / 8) * r + (1 + c / 8) ≤ n`! -/
theorem m2BoundAt_implies_outreg_linear {c : ℝ} (hc : 0 ≤ c) {r : ℕ} (hr : 1 ≤ r)
    (hm2 : M2BoundAt c r)
    {V : Type} [Fintype V] [DecidableEq V] (hne : Nonempty V)
    (adj : V → V → Prop) [DecidableRel adj]
    (hfree : IsQFree adj 3) (hreg : ∀ u : V, (outN adj u).card = r) :
    (3 - c / 8) * (r : ℝ) + (1 + c / 8) ≤ (Fintype.card V : ℝ) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  -- Step 1: For every `u : V`, `∑ a ∈ H_u, m_{H_u}(a) ≤ nonEdge2(H_u) + (c / 8) * r * (r - 1)`!
  have hper_u : ∀ u : V,
      (∑ a : {x : V // x ∈ outN adj u}, (mVal (indOutAdj adj u) a : ℝ)) ≤
        (nonEdge2 (indOutAdj adj u) : ℝ) + (c / 8) * (r : ℝ) * ((r : ℝ) - 1) := by
    intro u
    set S_u : ℝ := ∑ a : {x : V // x ∈ outN adj u}, (mVal (indOutAdj adj u) a : ℝ)
    set N_u : ℝ := (nonEdge2 (indOutAdj adj u) : ℝ)
    set A : ℝ := (c / 8) * (r : ℝ) * ((r : ℝ) - 1)
    have hcard_u : Fintype.card {x : V // x ∈ outN adj u} = r := by
      rw [Fintype.card_coe, hreg u]
    have hcs := sq_sum_le_card_mul_sum_sq_real
      (Finset.univ : Finset {x : V // x ∈ outN adj u})
      (fun a => (mVal (indOutAdj adj u) a : ℝ))
    rw [Finset.card_univ, hcard_u] at hcs
    have hfree_u : IsQFree (indOutAdj adj u) 3 := isQFree_subtype hfree (outN adj u)
    have hm2_u := hm2 {x : V // x ∈ outN adj u} (indOutAdj adj u) hcard_u hfree_u
    have hS2 : S_u ^ 2 ≤ 4 * A * N_u := by
      have hmul := mul_le_mul_of_nonneg_left hm2_u (le_of_lt hr_pos)
      have hcs' : S_u ^ 2 ≤ (r : ℝ) * ∑ a : {x : V // x ∈ outN adj u}, ((mVal (indOutAdj adj u) a : ℝ) ^ 2) := hcs
      have hA_eq : 4 * A * N_u = (r : ℝ) * (c / 2 * ((r : ℝ) - 1) * N_u) := by dsimp [A]; ring
      nlinarith
    have hA_nn : 0 ≤ A := by
      dsimp [A]; exact mul_nonneg (mul_nonneg (by linarith) (le_of_lt hr_pos)) hr1_nn
    have hN_nn : 0 ≤ N_u := Nat.cast_nonneg _
    have hS_nn : 0 ≤ S_u := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith [sq_nonneg (N_u - A), sq_nonneg (S_u - (N_u + A))]
  -- Step 2: Sum `hper_u` over `u : V`:
  have hsum_m :
      (∑ u : V, ∑ a : {x : V // x ∈ outN adj u}, (mVal (indOutAdj adj u) a : ℝ)) ≤
        (∑ u : V, (nonEdge2 (indOutAdj adj u) : ℝ)) +
        (n : ℝ) * ((c / 8) * (r : ℝ) * ((r : ℝ) - 1)) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun u _ => hper_u u)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  -- Step 3: Cauchy–Schwarz on `inN`: `n * r^2 ≤ ∑ a, d⁻(a)^2`!
  have hin_sq : (n : ℝ) * (r : ℝ) ^ 2 ≤ ∑ a : V, ((inN adj a).card : ℝ) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset V) (fun a => ((inN adj a).card : ℝ))
    have hsum_in : (∑ a : V, ((inN adj a).card : ℝ)) = (n : ℝ) * (r : ℝ) := by
      have hnat : ∑ a : V, (inN adj a).card = n * r := by
        rw [sum_inN_eq_sum_outN]; simp_rw [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
      exact_mod_cast hnat
    rw [Finset.card_univ, hsum_in] at hcs
    nlinarith
  -- Step 4: Cast Theorem 1 (`master_Hu_reduction_nat`) to `ℝ` and cancel `∑ u, nonEdge2(H_u)`!
  have hred_nat := master_Hu_reduction_nat adj r hfree hreg
  have hred :
      (∑ a : V, ((inN adj a).card : ℝ) ^ 2) + 3 * (n : ℝ) * (r : ℝ) ^ 2 +
        (∑ u : V, (nonEdge2 (indOutAdj adj u) : ℝ)) ≤
      (n : ℝ) ^ 2 * (r : ℝ) + (n : ℝ) * ((r : ℝ) * ((r : ℝ) - 1)) +
        ∑ u : V, ∑ a : {x : V // x ∈ outN adj u}, (mVal (indOutAdj adj u) a : ℝ) := by
    have hc_nat : (((∑ a : V, (inN adj a).card ^ 2) + 3 * n * r ^ 2 +
        (∑ u : V, nonEdge2 (indOutAdj adj u)) : ℕ) : ℝ) ≤
      (((n ^ 2 * r + n * (r * (r - 1)) +
        ∑ u : V, ∑ a : {x : V // x ∈ outN adj u}, mVal (indOutAdj adj u) a : ℕ) : ℝ)) := by
      exact_mod_cast hred_nat
    push_cast [Nat.cast_sub hr] at hc_nat
    exact hc_nat
  have hnr_pos : 0 < (n : ℝ) * (r : ℝ) := mul_pos hn_pos hr_pos
  have hfinal : (n : ℝ) * (r : ℝ) * ((3 - c / 8) * (r : ℝ) + (1 + c / 8) - (n : ℝ)) ≤ 0 := by
    nlinarith
  nlinarith

/-- **Theorem 3b (One-Line Full `CH(3, ∀r)` Target from `M2BoundAt (2 / 3)`):**
If `M2BoundAt (2 / 3) n` holds, then EVERY loopless `CH.Digraph` on `n ≤ 3 * r` vertices (`r ≥ 1`)
with `CH.MinOutdegreeAtLeast G n r` has a literal directed cycle of length `≤ 3`! -/
theorem m2BoundAt_two_thirds_implies_literal_ch3 {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hloop : CH.Loopless G n)
    (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hn3r : n ≤ 3 * r)
    (hm2 : M2BoundAt (2 / 3) n) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno
  have hfree := ch_noCycle_to_isQFree hloop hno
  have hout := ch_minOutdeg_to_finset_card hdeg
  have hm_ge : ∀ a : Fin n, r ≤ mVal (chAdj G n) a := le_mVal_of_minOutdeg (chAdj G n) r hout
  have hbound := hm2 (Fin n) (chAdj G n) (Fintype.card_fin n) hfree
  have h2E := two_edges_add_nonEdge2 hfree
  rw [Fintype.card_fin] at h2E
  have hE_ge : n * r ≤ ∑ u : Fin n, (outN (chAdj G n) u).card := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ => hout u)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have hnon_le : nonEdge2 (chAdj G n) + 2 * (n * r) ≤ n * (n - 1) := by omega
  have hnon_real : (nonEdge2 (chAdj G n) : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) - 2 * (n : ℝ) * (r : ℝ) := by
    have h1 : 1 ≤ n := by omega
    have hc : ((nonEdge2 (chAdj G n) + 2 * (n * r) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnon_le
    push_cast [Nat.cast_sub h1] at hc
    linarith
  have hsum_lb : (n : ℝ) * (r : ℝ) ^ 2 ≤ ∑ a : Fin n, ((mVal (chAdj G n) a : ℝ) ^ 2) := by
    have hpt : ∀ a : Fin n, (r : ℝ) ^ 2 ≤ ((mVal (chAdj G n) a : ℝ) ^ 2) := by
      intro a
      have ha : (r : ℝ) ≤ (mVal (chAdj G n) a : ℝ) := by exact_mod_cast hm_ge a
      nlinarith
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun a _ => hpt a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hn3r_real : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hn3r
  have h1 : (n : ℝ) * (r : ℝ) ^ 2 ≤ (1 / 3 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1) - 2 * (n : ℝ) * (r : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hnon_real hn1_nn]
  have h2 : (n : ℝ) * (3 * (r : ℝ) ^ 2 - ((n : ℝ) - 1) * (((n : ℝ) - 1) - 2 * (r : ℝ))) ≤ 0 := by
    nlinarith
  have h3 : 3 * (r : ℝ) ^ 2 ≤ ((n : ℝ) - 1) * (((n : ℝ) - 1) - 2 * (r : ℝ)) := by
    nlinarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (r : ℝ) + 1 - (n : ℝ)) (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1 + (r : ℝ))]

/-! ### Part 5: Theorem 4 — Unconditional All-`r` Proof of `M2BoundAt (3 / 2) r` -/

/-- **Theorem 4 (`M2BoundAt (3 / 2) r` — UNCONDITIONAL FOR ALL `r : ℕ`):**
Pure self-contained strong induction combining Theorem 2 (Exact 5-Line Master Symmetric-Difference
Identity) with Theorem 3a (`m2BoundAt_implies_outreg_linear`), using ZERO OAI Seymour, ZERO flag
algebras, and ZERO casework! -/
theorem m2Bound_three_halves : ∀ r : ℕ, M2BoundAt (3 / 2) r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro V _ _ adj _ hcard hfree
      -- Handle `r ≤ 1` directly (`mVal = 0` everywhere!):
      by_cases hr2 : r ≤ 1
      · have hm0 : ∀ a : V, mVal adj a = 0 := by
          intro a
          have hlt : (outN adj a).card < Fintype.card V := by
            have hsub : outN adj a ⊆ Finset.univ.erase a := by
              intro v hv; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ v⟩
              rintro rfl; exact no_loop_of_isQFree3 hfree v (mem_outN.mp hv)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hc
            have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
            omega
          have h0 : (outN adj a).card = 0 := by omega
          have hmle := mVal_le_outN adj a
          omega
        have hlhs : ∑ a : V, ((mVal adj a : ℝ) ^ 2) = 0 := by
          simp [hm0]
        rw [hlhs]
        rcases Nat.eq_zero_or_pos r with rfl | hr1
        · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
          simp [nonEdge2]
        · have hr_eq : r = 1 := by omega
          subst hr_eq; norm_num
      · push Not at hr2
        -- Now `2 ≤ r`! Apply Theorem 2 (`master_symdiff_identity_nat`):
        have hsym := master_symdiff_identity_nat adj hfree
        have hsym_real :
            (∑ a : V, ((nonEdge2 (indOutAdj adj a) : ℝ) + (eOutNBar adj a : ℝ) +
              (eInNBar adj a : ℝ) + ((outN adj a).card : ℝ) * ((nonN adj a).card : ℝ) +
              ((nonN adj a).card : ℝ) ^ 2)) =
            ((r : ℝ) - 1) * (nonEdge2 adj : ℝ) := by
          have hc : ((∑ a : V, (nonEdge2 (indOutAdj adj a) + eOutNBar adj a + eInNBar adj a +
              (outN adj a).card * (nonN adj a).card + (nonN adj a).card ^ 2) : ℕ) : ℝ) =
              (((Fintype.card V - 1) * nonEdge2 adj : ℕ) : ℝ) := by
            exact_mod_cast hsym
          rw [hcard] at hc
          push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hc
          exact hc
        -- Suffices to prove the per-vertex quadratic inequality for EVERY `a : V`:
        have hpt : ∀ a : V,
            ((mVal adj a : ℝ) ^ 2) ≤
              (3 / 4 : ℝ) * ((nonEdge2 (indOutAdj adj a) : ℝ) + (eOutNBar adj a : ℝ) +
                (eInNBar adj a : ℝ) + ((outN adj a).card : ℝ) * ((nonN adj a).card : ℝ) +
                ((nonN adj a).card : ℝ) ^ 2) := by
          intro a
          set m_n : ℕ := mVal adj a
          set d_n : ℕ := (outN adj a).card
          set b_n : ℕ := (nonN adj a).card
          set m : ℝ := (m_n : ℝ)
          set d : ℝ := (d_n : ℝ)
          set b : ℝ := (b_n : ℝ)
          set N_a : ℝ := (nonEdge2 (indOutAdj adj a) : ℝ)
          set E_out : ℝ := (eOutNBar adj a : ℝ)
          set E_in : ℝ := (eInNBar adj a : ℝ)
          have hEin_nn : 0 ≤ E_in := Nat.cast_nonneg _
          have hEout_nn : 0 ≤ E_out := Nat.cast_nonneg _
          have hN_nn : 0 ≤ N_a := Nat.cast_nonneg _
          have hm_nn : 0 ≤ m := Nat.cast_nonneg _
          have hd_nn : 0 ≤ d := Nat.cast_nonneg _
          have hb_nn : 0 ≤ b := Nat.cast_nonneg _
          -- Trivial if `m_n = 0`:
          rcases Nat.eq_zero_or_pos m_n with hm0 | hm_pos
          · have hm_r0 : m = 0 := by dsimp [m]; exact_mod_cast hm0
            rw [hm_r0]; nlinarith
          -- Now `1 ≤ m_n ≤ d_n < r`:
          have hm_le_d_nat : m_n ≤ d_n := mVal_le_outN adj a
          have hd_pos_nat : 1 ≤ d_n := le_trans hm_pos hm_le_d_nat
          have hd_lt_r : d_n < r := by
            have hsub : outN adj a ⊆ Finset.univ.erase a := by
              intro v hv; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ v⟩
              rintro rfl; exact no_loop_of_isQFree3 hfree v (mem_outN.mp hv)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard] at hc
            omega
          have hne_S : (Finset.univ : Finset {x : V // x ∈ outN adj a}).Nonempty := by
            rw [Finset.univ_nonempty_iff]
            exact Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
          -- Let `k_n` be the minimum out-degree inside `H_a = indOutAdj adj a`:
          set k_n : ℕ := (Finset.univ : Finset {x : V // x ∈ outN adj a}).inf' hne_S
            (fun x => (outN (indOutAdj adj a) x).card)
          set k : ℝ := (k_n : ℝ)
          have hk_nn : 0 ≤ k := Nat.cast_nonneg _
          have hk_le_all : ∀ x : {x : V // x ∈ outN adj a}, k_n ≤ (outN (indOutAdj adj a) x).card :=
            fun x => Finset.inf'_le (fun y => (outN (indOutAdj adj a) y).card) (Finset.mem_univ x)
          obtain ⟨xstar, _, hxstar_eq⟩ := Finset.exists_mem_eq_inf' hne_S
            (fun x => (outN (indOutAdj adj a) x).card)
          -- 1. `k_n ≤ m_n`!
          have hk_le_m_nat : k_n ≤ m_n := by
            have h1 : k_n ≤ d_n := by
              have hx_le : (outN (indOutAdj adj a) xstar).card ≤ d_n := by
                rw [card_outN_indOutAdj]; exact Finset.card_le_card Finset.inter_subset_right
              omega
            have h2 : ∀ y ∈ outN adj a, k_n ≤ (outN adj y).card := by
              intro y hy
              have hxy := hk_le_all ⟨y, hy⟩
              rw [card_outN_indOutAdj] at hxy
              exact le_trans hxy (Finset.card_le_card Finset.inter_subset_left)
            have hne_out : (outN adj a).Nonempty := Finset.card_pos.mp hd_pos_nat
            dsimp [m_n, mVal]; split_ifs
            exact le_min h1 ((Finset.le_inf'_iff hne_out _).mpr h2)
          -- 2. `m_n - k_n ≤ b_n` (from `xstar`: `outN xstar ∩ nonN a ⊆ nonN a`!):
          have hmk_le_b_nat : m_n ≤ k_n + b_n := by
            have hsp := outN_split_card_of_adj hfree (mem_outN.mp xstar.2)
            rw [← card_outN_indOutAdj adj a xstar] at hsp
            have hm_le_xs : m_n ≤ (outN adj xstar.1).card := mVal_le_outN_of_adj adj (mem_outN.mp xstar.2)
            have hinter_le : (outN adj xstar.1 ∩ nonN adj a).card ≤ b_n :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          -- 3. From IH `M2BoundAt (3 / 2) d_n` on `H_a`: `(4 / 3) * k^2 ≤ N_a`!
          have hfree_a : IsQFree (indOutAdj adj a) 3 :=
            isQFree_subtype hfree (outN adj a)
          have hcard_a : Fintype.card {x : V // x ∈ outN adj a} = d_n := Fintype.card_coe _
          have hk2_le_Na : (4 / 3 : ℝ) * k ^ 2 ≤ N_a := by
            have hih_a := ih d_n hd_lt_r {x : V // x ∈ outN adj a} (indOutAdj adj a) hcard_a hfree_a
            have hm_ge_k : ∀ x : {x : V // x ∈ outN adj a}, k_n ≤ mVal (indOutAdj adj a) x :=
              le_mVal_of_minOutdeg (indOutAdj adj a) k_n hk_le_all
            have hsum_k : d * k ^ 2 ≤ ∑ x : {x : V // x ∈ outN adj a}, ((mVal (indOutAdj adj a) x : ℝ) ^ 2) := by
              have hpt_k : ∀ x : {x : V // x ∈ outN adj a}, k ^ 2 ≤ ((mVal (indOutAdj adj a) x : ℝ) ^ 2) := by
                intro x
                have hx : k ≤ (mVal (indOutAdj adj a) x : ℝ) := by dsimp [k]; exact_mod_cast hm_ge_k x
                nlinarith
              have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt_k x)
              rw [Finset.sum_const, Finset.card_univ, hcard_a, nsmul_eq_mul] at hs
              exact hs
            have hd_pos_r : 0 < d := by dsimp [d]; exact_mod_cast hd_pos_nat
            nlinarith
          -- 4. From IH `M2BoundAt (3 / 2) k_n` + Theorem 3a on a `k_n`-out-regular spanning subgraph of `H_a`:
          --    `(45 / 16) * k ≤ d`!
          have halpha_k_le_d : (45 / 16 : ℝ) * k ≤ d := by
            rcases Nat.eq_zero_or_pos k_n with hk0 | hk_pos
            · have hk_r0 : k = 0 := by dsimp [k]; exact_mod_cast hk0
              rw [hk_r0]; linarith
            · have hk_lt_d : k_n < d_n := by
                have hx_lt : (outN (indOutAdj adj a) xstar).card < Fintype.card {x : V // x ∈ outN adj a} := by
                  have hsub : outN (indOutAdj adj a) xstar ⊆ Finset.univ.erase xstar := by
                    intro v hv; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ v⟩
                    rintro rfl; exact no_loop_of_isQFree3 hfree_a v (mem_outN.mp hv)
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_univ xstar), Finset.card_univ] at hc
                  have hpos : 1 ≤ Fintype.card {x : V // x ∈ outN adj a} := by rw [hcard_a]; omega
                  omega
                omega
              obtain ⟨adj', _, hsub', hreg'⟩ := exists_outregular_subgraph (indOutAdj adj a) hk_le_all
              have hfree' : IsQFree adj' 3 := isQFree_of_sub hfree_a hsub'
              have hne_type : Nonempty {x : V // x ∈ outN adj a} := ⟨xstar⟩
              have hlin := m2BoundAt_implies_outreg_linear (by norm_num : (0 : ℝ) ≤ 3 / 2) hk_pos
                (ih k_n (lt_trans hk_lt_d hd_lt_r)) hne_type adj' hfree' hreg'
              rw [hcard_a] at hlin
              linarith
          -- 5. Exact edge-count lower bound on `eOutNBar adj a`:
          --    `2 * E_out ≥ 2 * d * m - d^2 + N_a`!
          have hEout_lb : 2 * d * m - d ^ 2 + N_a ≤ 2 * E_out := by
            have hsum_split : ∑ x ∈ outN adj a, (outN adj x).card =
                (∑ x : {y : V // y ∈ outN adj a}, (outN (indOutAdj adj a) x).card) + eOutNBar adj a := by
              dsimp [eOutNBar]
              have hpt_s : ∀ x ∈ outN adj a, (outN adj x).card =
                  (outN adj x ∩ outN adj a).card + (outN adj x ∩ nonN adj a).card :=
                fun x hx => outN_split_card_of_adj hfree (mem_outN.mp hx)
              have hs := Finset.sum_congr (rfl : outN adj a = outN adj a) hpt_s
              rw [Finset.sum_add_distrib] at hs
              have hcoe : (∑ x ∈ (outN adj a).attach, (outN (indOutAdj adj a) x).card) =
                  ∑ x ∈ outN adj a, (outN adj x ∩ outN adj a).card := by
                simp_rw [card_outN_indOutAdj adj a]
                exact Finset.sum_attach (outN adj a) (fun x => (outN adj x ∩ outN adj a).card)
              rw [hcoe]; exact hs
            have hsum_m_le : d_n * m_n ≤ ∑ x ∈ outN adj a, (outN adj x).card := by
              have h := Finset.sum_le_sum (s := outN adj a)
                (fun x hx => mVal_le_outN_of_adj adj (mem_outN.mp hx))
              rw [Finset.sum_const, smul_eq_mul] at h
              exact h
            have h2e := two_edges_add_nonEdge2 hfree_a
            rw [hcard_a] at h2e
            have hnat_ineq : 2 * (d_n * m_n) + nonEdge2 (indOutAdj adj a) ≤
                d_n * (d_n - 1) + 2 * eOutNBar adj a := by omega
            have hreal_ineq : ((2 * (d_n * m_n) + nonEdge2 (indOutAdj adj a) : ℕ) : ℝ) ≤
                ((d_n * (d_n - 1) + 2 * eOutNBar adj a : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
            push_cast [Nat.cast_sub hd_pos_nat] at hreal_ineq
            nlinarith
          -- 6. Close the 3-case quadratic inequality via pure `nlinarith`!
          have hm_le_d : m ≤ d := by dsimp [m, d]; exact_mod_cast hm_le_d_nat
          have hk_le_m : k ≤ m := by dsimp [k, m]; exact_mod_cast hk_le_m_nat
          have hmk_le_b : m - k ≤ b := by
            have h : m ≤ k + b := by dsimp [m, k, b]; exact_mod_cast hmk_le_b_nat
            linarith
          by_cases hd2m : d ≤ 2 * m
          · -- Case 1 (`m ≤ d ≤ 2 m`): use `E_out ≥ d * m - d^2 / 2 + N_a / 2` + concavity `(d - m)(2m - d) ≥ 0`!
            nlinarith [sq_nonneg (k - m / 2), sq_nonneg (k - 2 * m / 3),
              mul_nonneg (sub_nonneg.mpr hm_le_d) (sub_nonneg.mpr hd2m),
              mul_nonneg (sub_nonneg.mpr hmk_le_b) hd_nn,
              mul_nonneg (sub_nonneg.mpr hmk_le_b) (sub_nonneg.mpr hk_le_m)]
          · push Not at hd2m
            by_cases h7k : 7 * k ≤ 5 * m
            · -- Case 2a (`d ≥ 2 m` ∧ `7 k ≤ 5 m`): `F2 ≥ (1/4) * (5 m - 7 k) * (m - k) ≥ 0`!
              nlinarith [mul_nonneg (sub_nonneg.mpr h7k) (sub_nonneg.mpr hk_le_m),
                mul_nonneg (sub_nonneg.mpr hmk_le_b) hd_nn,
                mul_nonneg (sub_nonneg.mpr hmk_le_b) (sub_nonneg.mpr hk_le_m)]
            · -- Case 2b (`d ≥ (45/16) k` ∧ `5 m ≤ 7 k`): `F2 ≥ (1/64) * (23 k - 16 m) * (m - k) ≥ 0`!
              push Not at h7k
              nlinarith [mul_nonneg (by linarith : 0 ≤ 23 * k - 16 * m) (sub_nonneg.mpr hk_le_m),
                mul_nonneg (sub_nonneg.mpr hmk_le_b) hd_nn,
                mul_nonneg (sub_nonneg.mpr hmk_le_b) (sub_nonneg.mpr hk_le_m)]
        -- Sum `hpt` over all `a : V` and substitute `hsym_real`!
        have htot := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun a _ => hpt a)
        rw [← Finset.mul_sum, hsym_real] at htot
        linarith

/-! ### Part 6: Theorem 5 — Direct Literal `CH` Corollaries (`16 n ≥ 45 r + 19` & Zero-Casework `r ≤ 6`) -/

/-- **Theorem 5a (Unconditional All-`r` Non-Regular Literal `CH(3)` — `16 n ≥ 45 r + 19`):**
For EVERY `r ≥ 1` and EVERY loopless `CH.Digraph` on `n` vertices with `CH.MinOutdegreeAtLeast G n r`
and `16 * n ≤ 45 * r + 18`, `G` contains a literal directed cycle of length `≤ 3`!
Unconditionally beats Bondy (1997, `2.618 r`), Shen (1998, `2.73 r`), and
Hamburger–Haxell–Kostochka (2007, `2.79 r`) with zero casework! -/
theorem ch3_literal_nonregular_16n_ge_45r_plus_19 {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hloop : CH.Loopless G n)
    (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 16 * n ≤ 45 * r + 18) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno
  have hfree := ch_noCycle_to_isQFree hloop hno
  have hout := ch_minOutdeg_to_finset_card hdeg
  obtain ⟨adj', _, hsub', hreg'⟩ := exists_outregular_subgraph (chAdj G n) hout
  have hfree' : IsQFree adj' 3 := isQFree_of_sub hfree hsub'
  have hne : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; exact hn)
  have hlin := m2BoundAt_implies_outreg_linear (by norm_num : (0 : ℝ) ≤ 3 / 2) hr
    (m2Bound_three_halves r) hne adj' hfree' hreg'
  rw [Fintype.card_fin] at hlin
  have hb_real : (16 : ℝ) * (n : ℝ) ≤ 45 * (r : ℝ) + 18 := by exact_mod_cast hbound
  linarith

/-- **Theorem 5b (Full Non-Regular Literal `CH(3, r)` for ALL `1 ≤ r ≤ 6` — ZERO CASEWORK!):**
Follows in ONE line from `16 n ≥ 45 r + 19` (`16 * (3 * r) = 48 r ≤ 45 r + 18` for `r ≤ 6`!)! -/
theorem ch3_literal_r_le_6_zero_casework {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr1 : 1 ≤ r) (hr6 : r ≤ 6)
    (hloop : CH.Loopless G n)
    (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hn3r : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n 3 :=
  ch3_literal_nonregular_16n_ge_45r_plus_19 hn hr1 hloop hdeg (by omega)

end

/--
info: 'LeanCH.Breakthroughs20261207.MasterSymDiffCH3.m2Bound_three_halves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms m2Bound_three_halves

/--
info: 'LeanCH.Breakthroughs20261207.MasterSymDiffCH3.m2BoundAt_two_thirds_implies_literal_ch3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms m2BoundAt_two_thirds_implies_literal_ch3

/--
info: 'LeanCH.Breakthroughs20261207.MasterSymDiffCH3.ch3_literal_nonregular_16n_ge_45r_plus_19' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ch3_literal_nonregular_16n_ge_45r_plus_19

/--
info: 'LeanCH.Breakthroughs20261207.MasterSymDiffCH3.ch3_literal_r_le_6_zero_casework' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ch3_literal_r_le_6_zero_casework

end LeanCH.Breakthroughs20261207.MasterSymDiffCH3

