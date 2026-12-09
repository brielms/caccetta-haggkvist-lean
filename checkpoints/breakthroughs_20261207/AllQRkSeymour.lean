import Mathlib.Tactic
import LeanCH.BR.CH.Conjecture
import OAI.Combinatorics.SecondNeighborhood.Main
import checkpoints.breakthroughs_20261207.FullCHDirectWiring

/-! # Unconditional All-`q`, All-`r` Multi-Hop `r_k`-Seymour Induction Wired to Literal `CH`

Generalizes `ch_q4_nonregular_two_plus_sqrt2_aux` (`FullCHDirectWiring.lean`) from `k = 2`
to **ALL `k ≥ 1`, ALL `q ≥ 2`, and ALL `r ≥ 1`** with ZERO regularity assumption, wired directly
into literal `CH.Digraph` / `CH.Loopless` / `CH.MinOutdegreeAtLeast` / `CH.HasDirectedCycleAtMost`:

1. **`stepKRel adj k` (The `≤ k`-Step Reachability Digraph `D^(≤k)`):**
   For every `2k`-free digraph `D`, `stepKRel adj k` is loopless and oriented
   (`stepKRel_isOriented`), so `OAI.SeymourSecondNeighborhood.exists_goodVertex` applies directly.

2. **All-`k`, All-`r` Non-Regular Strong-Induction Bound (`ch_even_nonregular_all_k_all_r`):**
   For every `k ≥ 1`, every `c > 1` with `(1 - 1 / c) ^ k ≤ 1 / 2` (in particular
   `c = (1 - (2 : ℝ) ^ (-(1 : ℝ) / k))⁻¹`, asymptotically `(k / ln 2) + 1/2 ≈ 0.7213 · (2k)`),
   every `2k`-free digraph with minimum out-degree `≥ r ≥ 1` satisfies `c * r + 1 ≤ |V|`.
   - Wired directly to literal `CH.Digraph`: `ch_literal_all_q_all_r_nonregular` proves
     `((1 - (2 : ℝ) ^ (-(1 : ℝ) / ((q / 2 : ℕ) : ℝ)))⁻¹) * r + 1 ≤ n` for ALL `q ≥ 2`, `r ≥ 1`!

3. **All-`k` Non-Regular `CH(2k, r = 2)` & `CH(6, r ≤ 3)` Wired to Literal `CH`:**
   - `ch_literal_even_r2_all_k`: FULL NON-REGULAR `CH(2k, r = 2)` (`n ≤ 4k → HasDirectedCycleAtMost G n (2k)`)
     for **ALL `k ≥ 1`**!
   - `ch_literal_q6_r_le_3`: FULL NON-REGULAR `CH(6, r ≤ 3)` (`n ≤ 6r → HasDirectedCycleAtMost G n 6`)!

4. **All-`k`, All-`r` Semidegree Odd-`q` Upgrade (`ch_literal_odd_semidegree_all_k_all_r`):**
   For every `k ≥ 1`, every `(2k + 1)`-free digraph with minimum in- and out-degree `≥ r ≥ 1`
   satisfies `(1 + (1 - (2 : ℝ) ^ (-(1 : ℝ) / k))⁻¹) * r + 1 ≤ n` (exact `3r + 1` at `k = 1`,
   `(3 + √2) r + 1` at `k = 2`, and `≈ (0.7213 · q + 0.2787) r + 1` for all `k ≥ 1`, `r ≥ 1`)!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.AllQRkSeymour

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd (outN inN mem_outN mem_inN)
open LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure (hasWalk IsQFree)
open LeanCH.Breakthroughs20261207.FullCHDirectWiring
  (chAdj ch_noCycle_to_isQFree ch_minOutdeg_to_finset_card)

noncomputable section

/-! ### Part 1: The `≤ k`-Step Reachability Digraph `stepKRel` & Out-Balls `ballOut` -/

/-- The `≤ k`-step reachability relation: `u` reaches `v` by a directed walk of length `1 ≤ t ≤ k`. -/
def stepKRel {V : Type*} (adj : V → V → Prop) (k : ℕ) (u v : V) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ hasWalk adj t u v

lemma hasWalk_trans {V : Type*} {adj : V → V → Prop} :
    ∀ {s t : ℕ} {u v w : V},
      hasWalk adj s u v → hasWalk adj t v w → hasWalk adj (s + t) u w
  | 0, _, _, _, _, huv, hvw => by
      subst huv; simpa using hvw
  | s + 1, t, u, v, w, ⟨x, hux, hxv⟩, hvw => by
      rw [Nat.succ_add]
      exact ⟨x, hux, hasWalk_trans hxv hvw⟩

lemma hasWalk_lift_subtype {V : Type*} {adj : V → V → Prop} {S : Finset V} :
    ∀ {t : ℕ} {a b : {y : V // y ∈ S}},
      hasWalk (fun x y : {y : V // y ∈ S} => adj x.1 y.1) t a b →
        hasWalk adj t a.1 b.1
  | 0, _, _, h => congrArg Subtype.val h
  | _ + 1, _, _, ⟨c, hac, hcb⟩ => ⟨c.1, hac, hasWalk_lift_subtype hcb⟩

lemma isQFree_subtype {V : Type*} {adj : V → V → Prop} {q : ℕ}
    (hfree : IsQFree adj q) (S : Finset V) :
    IsQFree (fun x y : {y : V // y ∈ S} => adj x.1 y.1) q := by
  intro len hl1 hlq a hwalk
  exact hfree len hl1 hlq a.1 (hasWalk_lift_subtype hwalk)

lemma isQFree_mono {V : Type*} {adj : V → V → Prop} {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) (hfree : IsQFree adj q₂) : IsQFree adj q₁ :=
  fun len hl1 hlq1 u hwalk => hfree len hl1 (hlq1.trans hq) u hwalk

/-- If `adj` is `2k`-free, then the `≤ k`-step reachability digraph `stepKRel adj k` is oriented. -/
lemma stepKRel_isOriented {V : Type*} {adj : V → V → Prop} {k : ℕ}
    (hfree : IsQFree adj (2 * k)) :
    OAI.SeymourSecondNeighborhood.IsOriented (stepKRel adj k) := by
  refine ⟨?_, ?_⟩
  · intro u ⟨t, ht1, htk, hwalk⟩
    exact hfree t ht1 (by omega) u hwalk
  · intro u v ⟨s, hs1, hsk, huv⟩ ⟨t, ht1, htk, hvu⟩
    exact hfree (s + t) (by omega) (by omega) u (hasWalk_trans huv hvu)

/-- The `≤ j`-step out-ball of `v` in `adj`. -/
def ballOut {V : Type*} [Fintype V] (adj : V → V → Prop) (j : ℕ) (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun w => stepKRel adj j v w)

lemma mem_ballOut {V : Type*} [Fintype V] {adj : V → V → Prop} {j : ℕ} {v w : V} :
    w ∈ ballOut adj j v ↔ stepKRel adj j v w := by
  classical simp [ballOut]

lemma outN_subset_ballOut {V : Type*} [Fintype V] {adj : V → V → Prop} [DecidableRel adj] {j : ℕ}
    (hj : 1 ≤ j) (v : V) : outN adj v ⊆ ballOut adj j v := by
  intro w hw
  rw [mem_ballOut]
  exact ⟨1, le_rfl, hj, ⟨w, mem_outN.mp hw, rfl⟩⟩

lemma ballOut_not_mem_self {V : Type*} [Fintype V] {adj : V → V → Prop} {q j : ℕ}
    (hfree : IsQFree adj q) (hjq : j ≤ q) (v : V) : v ∉ ballOut adj j v := by
  intro hv
  obtain ⟨t, ht1, htj, hwalk⟩ := mem_ballOut.mp hv
  exact hfree t ht1 (htj.trans hjq) v hwalk

lemma ballOut_card_lt_card {V : Type*} [Fintype V] {adj : V → V → Prop} {q j : ℕ}
    (hfree : IsQFree adj q) (hjq : j ≤ q) (v : V) :
    (ballOut adj j v).card < Fintype.card V := by
  have hss : ballOut adj j v ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have : v ∈ ballOut adj j v := by rw [heq]; exact Finset.mem_univ v
    exact ballOut_not_mem_self hfree hjq v this
  simpa using Finset.card_lt_card hss

/-- **Pigeonhole Acyclicity Lemma (`|V| ≤ q`):** Any `q`-free digraph on `1 ≤ |V| ≤ q` vertices
has a sink (out-degree `0`). -/
lemma exists_sink_of_card_le_q {V : Type*} [Fintype V] [Nonempty V]
    {adj : V → V → Prop} [DecidableRel adj] {q : ℕ}
    (hfree : IsQFree adj q) (hcard : Fintype.card V ≤ q) :
    ∃ v : V, (outN adj v).card = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hstep : ∀ u : V, ∃ w : V, adj u w := by
    intro u
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hno u))
    exact ⟨w, mem_outN.mp hw⟩
  choose f hf using hstep
  let v₀ : V := Classical.arbitrary V
  let seq : ℕ → V := fun t => f^[t] v₀
  have hwalk_seq : ∀ (a d : ℕ), hasWalk adj d (seq a) (seq (a + d)) := by
    intro a d
    induction d with
    | zero => exact rfl
    | succ d ih =>
        have hstep1 : hasWalk adj 1 (seq (a + d)) (seq (a + (d + 1))) := by
          refine ⟨seq (a + (d + 1)), ?_, rfl⟩
          change adj (f^[a + d] v₀) (f^[Nat.succ (a + d)] v₀)
          rw [Function.iterate_succ_apply']
          exact hf _
        exact hasWalk_trans ih hstep1
  have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) => seq i.val) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at this
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, heq, hne⟩ := hnotinj
  have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
  rcases hlt_or with hij | hji
  · have hw := hwalk_seq i.val (j.val - i.val)
    rw [Nat.add_sub_of_le hij.le, heq] at hw
    exact hfree (j.val - i.val) (by omega) (by omega) (seq j.val) hw
  · have hw := hwalk_seq j.val (i.val - j.val)
    rw [Nat.add_sub_of_le hji.le, ← heq] at hw
    exact hfree (i.val - j.val) (by omega) (by omega) (seq i.val) hw

/-- Key inductive peel step inside `ballOut adj j v`. -/
lemma ballOut_min_internal_step {V : Type*} [Fintype V]
    {adj : V → V → Prop} [DecidableRel adj]
    {r j : ℕ} (hr : 1 ≤ r) (hj1 : 1 ≤ j)
    (hout : ∀ u : V, r ≤ (outN adj u).card) (v : V) :
    ∃ d : ℕ,
      (ballOut adj j v).card + (r - d) ≤ (ballOut adj (j + 1) v).card ∧
      (∀ a : {y : V // y ∈ ballOut adj j v},
        d ≤ (outN (fun x y : {y : V // y ∈ ballOut adj j v} => adj x.1 y.1) a).card) ∧
      (ballOut adj j v).Nonempty := by
  classical
  let B := ballOut adj j v
  have hB_ge_r : r ≤ B.card := (hout v).trans (Finset.card_le_card (outN_subset_ballOut hj1 v))
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hxB, hx_min⟩ :=
    Finset.exists_min_image B (fun y => (outN adj y ∩ B).card) hB_ne
  let d := (outN adj x ∩ B).card
  have hsub : B ∪ (outN adj x \ B) ⊆ ballOut adj (j + 1) v := by
    intro w hw
    rw [mem_ballOut]
    rw [Finset.mem_union] at hw
    rcases hw with hwB | hwX
    · obtain ⟨t, ht1, htj, hwalk⟩ := mem_ballOut.mp hwB
      exact ⟨t, ht1, by omega, hwalk⟩
    · obtain ⟨t, ht1, htj, hwalk⟩ := mem_ballOut.mp hxB
      have hxw : adj x w := mem_outN.mp (Finset.mem_sdiff.mp hwX).1
      exact ⟨t + 1, by omega, by omega, hasWalk_trans hwalk ⟨w, hxw, rfl⟩⟩
  refine ⟨d, ?_, ?_, hB_ne⟩
  · have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff] at h1
    have h2 := Finset.card_sdiff_add_card_inter (outN adj x) B
    have h3 := hout x
    dsimp [B, d] at h1 h2 h3 ⊢; omega
  · intro a
    let subAdj : {y : V // y ∈ B} → {y : V // y ∈ B} → Prop := fun p q => adj p.1 q.1
    have hbij : (outN adj a.1 ∩ B).card ≤ (outN subAdj a).card := by
      refine Finset.card_le_card_of_injOn (fun y => if hy : y ∈ B then ⟨y, hy⟩ else a) ?_ ?_
      · intro y hy
        have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
        simp only [hyB, ↓reduceDIte, Finset.mem_coe, mem_outN, subAdj]
        exact mem_outN.mp (Finset.mem_inter.mp hy).1
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : y₁ ∈ B := (Finset.mem_inter.mp hy₁).2
        have h2 : y₂ ∈ B := (Finset.mem_inter.mp hy₂).2
        simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
        exact heq
    exact (hx_min a.1 a.2).trans hbij

/-- Real growth inequality from the inductive hypothesis on `< |V|`:
  `(1 - 1 / c) * |B_j(v)| + r ≤ |B_{j+1}(v)|`. -/
lemma ballOut_step_growth {V : Type} [Fintype V] {adj : V → V → Prop} [DecidableRel adj]
    {q r j : ℕ} {c : ℝ}
    (hc1 : 1 < c) (hr : 1 ≤ r) (hfree : IsQFree adj q) (hjq : j ≤ q) (hj1 : 1 ≤ j)
    (hout : ∀ u : V, r ≤ (outN adj u).card)
    (hIH : ∀ (W : Type) [Fintype W] [Nonempty W] (adjW : W → W → Prop) [DecidableRel adjW] (d : ℕ),
      Fintype.card W < Fintype.card V → 1 ≤ d → IsQFree adjW q →
      (∀ u : W, d ≤ (outN adjW u).card) → c * (d : ℝ) + 1 ≤ (Fintype.card W : ℝ))
    (v : V) :
    (1 - 1 / c) * ((ballOut adj j v).card : ℝ) + (r : ℝ) ≤
      ((ballOut adj (j + 1) v).card : ℝ) := by
  obtain ⟨d, hcard_step, hsub_out, hB_ne⟩ := ballOut_min_internal_step hr hj1 hout v
  let B := ballOut adj j v
  have hB_le_next : (B.card : ℝ) ≤ ((ballOut adj (j + 1) v).card : ℝ) := by
    dsimp [B]; exact_mod_cast (by omega : (ballOut adj j v).card ≤ (ballOut adj (j + 1) v).card)
  have hcard_real : (B.card : ℝ) + (r : ℝ) - (d : ℝ) ≤ ((ballOut adj (j + 1) v).card : ℝ) := by
    by_cases hdr : d ≤ r
    · have hcast : ((B.card + (r - d) : ℕ) : ℝ) ≤ ((ballOut adj (j + 1) v).card : ℝ) := by
        exact_mod_cast hcard_step
      rw [Nat.cast_add, Nat.cast_sub hdr] at hcast
      linarith
    · have hlt : (r : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : r < d)
      linarith
  have hd_le : (d : ℝ) ≤ (B.card : ℝ) / c := by
    by_cases hd0 : d = 0
    · rw [hd0]; simp only [Nat.cast_zero]
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · obtain ⟨b₀, hb₀⟩ := hB_ne
      have : Nonempty {y : V // y ∈ B} := ⟨⟨b₀, hb₀⟩⟩
      have hB_lt : Fintype.card {y : V // y ∈ B} < Fintype.card V := by
        rw [Fintype.card_coe]; exact ballOut_card_lt_card hfree hjq v
      have hbd := hIH {y : V // y ∈ B} (fun a b => adj a.1 b.1) d hB_lt (by omega)
        (isQFree_subtype hfree B) hsub_out
      rw [Fintype.card_coe] at hbd
      have hc_pos : 0 < c := by linarith
      rw [le_div_iff₀ hc_pos]; linarith
  have hc_ne : c ≠ 0 := by linarith
  have hmul : (1 - 1 / c) * (B.card : ℝ) = (B.card : ℝ) - (B.card : ℝ) / c := by
    field_simp
  linarith

/-- Iterated geometric lower bound: `|B_k(v)| ≥ c * r * (1 - (1 - 1 / c) ^ k)`. -/
lemma ballOut_iterated_bound {V : Type} [Fintype V] {adj : V → V → Prop} [DecidableRel adj]
    {q r : ℕ} {c : ℝ}
    (hc1 : 1 < c) (hr : 1 ≤ r) (hfree : IsQFree adj q)
    (hout : ∀ u : V, r ≤ (outN adj u).card)
    (hIH : ∀ (W : Type) [Fintype W] [Nonempty W] (adjW : W → W → Prop) [DecidableRel adjW] (d : ℕ),
      Fintype.card W < Fintype.card V → 1 ≤ d → IsQFree adjW q →
      (∀ u : W, d ≤ (outN adjW u).card) → c * (d : ℝ) + 1 ≤ (Fintype.card W : ℝ))
    (v : V) :
    ∀ k : ℕ, 1 ≤ k → k ≤ q →
      c * (r : ℝ) * (1 - (1 - 1 / c) ^ k) ≤ ((ballOut adj k v).card : ℝ) := by
  intro k hk1 hkq
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (r : ℝ) ≤ ((ballOut adj 1 v).card : ℝ) := by
          exact_mod_cast (hout v).trans (Finset.card_le_card (outN_subset_ballOut le_rfl v))
        have hc_ne : c ≠ 0 := by linarith
        have hsimp : c * (r : ℝ) * (1 - (1 - 1 / c) ^ 1) = (r : ℝ) := by
          field_simp; ring
        linarith
      · have hm1 : 1 ≤ m := by omega
        have hmq : m ≤ q := by omega
        have hprev := ih hm1 hmq
        have hstep := ballOut_step_growth hc1 hr hfree hmq hm1 hout hIH v
        have hcoeff_nn : 0 ≤ 1 - 1 / c := by
          have hc_pos : 0 < c := by linarith
          rw [sub_nonneg, div_le_one hc_pos]
          exact hc1.le
        have hmul := mul_le_mul_of_nonneg_left hprev hcoeff_nn
        have hc_ne : c ≠ 0 := by linarith
        have halg : (1 - 1 / c) * (c * (r : ℝ) * (1 - (1 - 1 / c) ^ m)) + (r : ℝ) =
            c * (r : ℝ) * (1 - (1 - 1 / c) ^ (m + 1)) := by
          rw [pow_succ']
          field_simp
          ring
        linarith

/-! ### Part 2: Unconditional All-`k`, All-`r` Non-Regular `2k`-Free Bound -/

/-- **Theorem 1 (All-`k`, All-`r` Non-Regular Strong-Induction Bound):**
For ANY `k ≥ 1` and ANY `c > 1` with `(1 - 1 / c) ^ k ≤ 1 / 2` (equivalently
`c ≤ (1 - 2 ^ (-1 / k))⁻¹`), every `2k`-free digraph on `V` with minimum out-degree `≥ r ≥ 1`
satisfies `c * r + 1 ≤ |V|`. -/
theorem ch_even_nonregular_all_k_all_r_aux (k : ℕ) (hk : 1 ≤ k) (c : ℝ)
    (hc1 : 1 < c) (hc_cond : (1 - 1 / c) ^ k ≤ (1 / 2 : ℝ)) :
    ∀ (N : ℕ) (V : Type) [Fintype V] [Nonempty V] (adj : V → V → Prop) [DecidableRel adj] (r : ℕ),
      Fintype.card V = N → 1 ≤ r → IsQFree adj (2 * k) →
      (∀ u : V, r ≤ (outN adj u).card) →
      c * (r : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ adj _ r hcard hr hfree hout
    classical
    have hIH : ∀ (W : Type) [Fintype W] [Nonempty W] (adjW : W → W → Prop) [DecidableRel adjW] (d : ℕ),
        Fintype.card W < Fintype.card V → 1 ≤ d → IsQFree adjW (2 * k) →
        (∀ u : W, d ≤ (outN adjW u).card) → c * (d : ℝ) + 1 ≤ (Fintype.card W : ℝ) := by
      intro W _ _ adjW _ d hlt hd hfw houtw
      exact ih (Fintype.card W) (by omega) W adjW d rfl hd hfw houtw
    have hori := stepKRel_isOriented hfree
    obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex (stepKRel adj k) hori
    let F := OAI.SeymourSecondNeighborhood.firstNeighbors (stepKRel adj k) u
    let S := OAI.SeymourSecondNeighborhood.secondNeighbors (stepKRel adj k) u
    have hF_eq : F = ballOut adj k u := by
      ext w; simp [F, ballOut, OAI.SeymourSecondNeighborhood.firstNeighbors]
    have hball := ballOut_iterated_bound hc1 hr hfree hout hIH u k hk (by omega)
    have hcr_nn : 0 ≤ c * (r : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg r)
    have hF_ge : c * (r : ℝ) / 2 ≤ (F.card : ℝ) := by
      rw [hF_eq]
      have h1 : (1 / 2 : ℝ) ≤ 1 - (1 - 1 / c) ^ k := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hcr_nn
      linarith
    have hd_FS : Disjoint F S := by
      rw [Finset.disjoint_left]; intro w hwF hwS
      simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
        OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hwF hwS
      exact hwS.2.2.1 hwF.2
    have hu_not : u ∉ F ∪ S := by
      simp only [Finset.mem_union, not_or]
      exact ⟨by simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless u],
        by simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]⟩
    have hc_nat := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S)))
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd_FS,
      Finset.card_univ] at hc_nat
    have hFS : F.card ≤ S.card := hu
    have hc_real : 1 + 2 * (F.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      have hnat : 1 + 2 * F.card ≤ Fintype.card V := by omega
      exact_mod_cast hnat
    linarith

/-- The optimal `r_k`-Seymour constant `cOpt k = (1 - 2 ^ (-1 / k))⁻¹ ≈ k / ln 2 + 1/2`. -/
def cOpt (k : ℕ) : ℝ :=
  (1 - (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)))⁻¹

lemma cOpt_gt_one {k : ℕ} (hk : 1 ≤ k) : 1 < cOpt k := by
  dsimp [cOpt]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp_neg : -(1 : ℝ) / (k : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hk_pos
  have hpow_pos : 0 < (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_lt1 : (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) < 1 := by
    calc (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_neg
      _ = 1 := Real.rpow_zero 2
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) := by linarith
  have hden_lt1 : 1 - (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) < 1 := by linarith
  exact one_lt_inv_iff₀.mpr ⟨hden_pos, hden_lt1⟩

lemma cOpt_cond {k : ℕ} (hk : 1 ≤ k) : (1 - 1 / cOpt k) ^ k ≤ (1 / 2 : ℝ) := by
  have h1 : 1 - 1 / cOpt k = (2 : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) := by
    dsimp [cOpt]
    rw [one_div, inv_inv]
    ring
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hexp : -(1 : ℝ) / (k : ℝ) * (k : ℝ) = -1 := by field_simp
  rw [hexp, Real.rpow_neg_one]
  norm_num

/-- **Theorem 2 (Literal `CH.Digraph` Unconditional All-`q`, All-`r` Non-Regular Bound):**
For **EVERY `q ≥ 2` and EVERY `r ≥ 1`**, any loopless `CH.Digraph` on `n` vertices with
`CH.MinOutdegreeAtLeast G n r` and NO directed cycle of length `≤ q` satisfies
  `cOpt (q / 2) * r + 1 ≤ n`
(asymptotically `(q / (2 ln 2)) * r + 1 ≈ 0.7213 · q · r + 1`, with ZERO regularity!). -/
theorem ch_literal_all_q_all_r_nonregular {n r q : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 1 ≤ r) (hq : 2 ≤ q)
    (hloop : CH.Loopless G n)
    (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hno : ¬ CH.HasDirectedCycleAtMost G n q) :
    cOpt (q / 2) * (r : ℝ) + 1 ≤ (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfree_q := ch_noCycle_to_isQFree hloop hno
  have hfree_2k : IsQFree (chAdj G n) (2 * (q / 2)) := isQFree_mono (by omega) hfree_q
  have hout := ch_minOutdeg_to_finset_card hdeg
  have hk : 1 ≤ q / 2 := by omega
  have hbd := ch_even_nonregular_all_k_all_r_aux (q / 2) hk (cOpt (q / 2))
    (cOpt_gt_one hk) (cOpt_cond hk) n (Fin n) (chAdj G n) r (Fintype.card_fin n) hr hfree_2k hout
  rwa [Fintype.card_fin] at hbd

/-! ### Part 3: Full Non-Regular `CH(2k, r = 2)` (ALL `k ≥ 1`) & `CH(6, r ≤ 3)` -/

/-- **Theorem 3 (Full Non-Regular `CH(2k, r = 2)` for ALL `k ≥ 1`, Wired to Literal `CH`):**
Every loopless digraph on `n ≤ 4k` vertices with minimum out-degree `≥ 2` contains a literal
directed cycle of length `≤ 2k`! -/
theorem ch_literal_even_r2_all_k {n k : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hk : 1 ≤ k)
    (hloop : CH.Loopless G n)
    (hdeg : CH.MinOutdegreeAtLeast G n 2)
    (hn4k : n ≤ 4 * k) :
    CH.HasDirectedCycleAtMost G n (2 * k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hno
  have hfree := ch_noCycle_to_isQFree hloop hno
  have hout := ch_minOutdeg_to_finset_card hdeg
  -- Show by induction on `j` (`1 ≤ j ≤ k`): `min (2 * k) (2 * j) ≤ |ballOut j v|` for all `v`!
  have hball_ge : ∀ (v : Fin n) (j : ℕ), 1 ≤ j → j ≤ k →
      min (2 * k) (2 * j) ≤ (ballOut (chAdj G n) j v).card := by
    intro v j hj1 hjk
    induction j with
    | zero => omega
    | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have h1 := (hout v).trans (Finset.card_le_card (outN_subset_ballOut le_rfl v))
          change min (2 * k) (2 * 1) ≤ (ballOut (chAdj G n) 1 v).card
          omega
        · have hm1 : 1 ≤ m := by omega
          have hprev := ih hm1 (by omega)
          obtain ⟨d, hstep, hsub_out, hB_ne⟩ := ballOut_min_internal_step (by omega) hm1 hout v
          by_cases hle : (ballOut (chAdj G n) m v).card ≤ 2 * k
          · -- Since `|B_m(v)| ≤ 2k` and `D[B_m(v)]` is `2k`-free, `D[B_m(v)]` has a sink, so `d = 0`!
            obtain ⟨b₀, hb₀⟩ := hB_ne
            have : Nonempty {y : Fin n // y ∈ ballOut (chAdj G n) m v} := ⟨⟨b₀, hb₀⟩⟩
            obtain ⟨s, hs⟩ := exists_sink_of_card_le_q (isQFree_subtype hfree (ballOut (chAdj G n) m v))
              (by rw [Fintype.card_coe]; exact hle)
            have hd0 : d = 0 := by
              have := hsub_out s; omega
            omega
          · omega
  have hori := stepKRel_isOriented hfree
  obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex (stepKRel (chAdj G n) k) hori
  let F := OAI.SeymourSecondNeighborhood.firstNeighbors (stepKRel (chAdj G n) k) u
  let S := OAI.SeymourSecondNeighborhood.secondNeighbors (stepKRel (chAdj G n) k) u
  have hF_eq : F = ballOut (chAdj G n) k u := by
    ext w; simp [F, ballOut, OAI.SeymourSecondNeighborhood.firstNeighbors]
  have hFu : 2 * k ≤ F.card := by
    rw [hF_eq]; have := hball_ge u k hk le_rfl; omega
  have hd_FS : Disjoint F S := by
    rw [Finset.disjoint_left]; intro w hwF hwS
    simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
      OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hwF hwS
    exact hwS.2.2.1 hwF.2
  have hu_not : u ∉ F ∪ S := by
    simp only [Finset.mem_union, not_or]
    exact ⟨by simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless u],
      by simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]⟩
  have hc := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S)))
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd_FS,
    Finset.card_univ, Fintype.card_fin] at hc
  have hFS : F.card ≤ S.card := hu
  omega

/-- Abstract `2k`-free `r = 2` lower bound on any `Fintype V` (used inside induced subgraphs). -/
lemma card_gt_4k_of_r2 {V : Type*} [Fintype V] [Nonempty V]
    {adj : V → V → Prop} [DecidableRel adj] {k : ℕ}
    (hk : 1 ≤ k) (hfree : IsQFree adj (2 * k)) (hout : ∀ u : V, 2 ≤ (outN adj u).card) :
    4 * k < Fintype.card V := by
  classical
  have hball_ge : ∀ (v : V) (j : ℕ), 1 ≤ j → j ≤ k →
      min (2 * k) (2 * j) ≤ (ballOut adj j v).card := by
    intro v j hj1 hjk
    induction j with
    | zero => omega
    | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have h1 := (hout v).trans (Finset.card_le_card (outN_subset_ballOut le_rfl v))
          change min (2 * k) (2 * 1) ≤ (ballOut adj 1 v).card
          omega
        · have hm1 : 1 ≤ m := by omega
          have hprev := ih hm1 (by omega)
          obtain ⟨d, hstep, hsub_out, hB_ne⟩ := ballOut_min_internal_step (by omega) hm1 hout v
          by_cases hle : (ballOut adj m v).card ≤ 2 * k
          · obtain ⟨b₀, hb₀⟩ := hB_ne
            have : Nonempty {y : V // y ∈ ballOut adj m v} := ⟨⟨b₀, hb₀⟩⟩
            obtain ⟨s, hs⟩ := exists_sink_of_card_le_q (isQFree_subtype hfree (ballOut adj m v))
              (by rw [Fintype.card_coe]; exact hle)
            have hd0 : d = 0 := by have := hsub_out s; omega
            omega
          · omega
  have hori := stepKRel_isOriented hfree
  obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex (stepKRel adj k) hori
  let F := OAI.SeymourSecondNeighborhood.firstNeighbors (stepKRel adj k) u
  let S := OAI.SeymourSecondNeighborhood.secondNeighbors (stepKRel adj k) u
  have hF_eq : F = ballOut adj k u := by
    ext w; simp [F, ballOut, OAI.SeymourSecondNeighborhood.firstNeighbors]
  have hFu : 2 * k ≤ F.card := by
    rw [hF_eq]; have := hball_ge u k hk le_rfl; omega
  have hd_FS : Disjoint F S := by
    rw [Finset.disjoint_left]; intro w hwF hwS
    simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
      OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hwF hwS
    exact hwS.2.2.1 hwF.2
  have hu_not : u ∉ F ∪ S := by
    simp only [Finset.mem_union, not_or]
    exact ⟨by simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless u],
      by simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]⟩
  have hc := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S)))
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd_FS,
    Finset.card_univ] at hc
  have hFS : F.card ≤ S.card := hu
  omega

/-- **Theorem 4 (Full Non-Regular `CH(6, r ≤ 3)` Wired to Literal `CH`):**
Every loopless digraph on `n ≤ 6r` vertices with `1 ≤ r ≤ 3` and minimum out-degree `≥ r`
contains a literal directed cycle of length `≤ 6`! -/
theorem ch_literal_q6_r_le_3 {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hloop : CH.Loopless G n)
    (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hn6r : n ≤ 6 * r) :
    CH.HasDirectedCycleAtMost G n 6 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hno
  have hfree := ch_noCycle_to_isQFree hloop hno
  have hout := ch_minOutdeg_to_finset_card hdeg
  interval_cases r
  · -- r = 1: `n ≤ 6`, so `exists_sink_of_card_le_q` gives a vertex of out-degree 0!
    obtain ⟨s, hs⟩ := exists_sink_of_card_le_q hfree (by rw [Fintype.card_fin]; omega)
    have h1 : 1 ≤ (outN (chAdj G n) s).card := hout s
    rw [hs] at h1
    omega
  · -- r = 2: immediate from `ch_literal_even_r2_all_k` at `k = 3`!
    exact hno (ch_literal_even_r2_all_k (k := 3) hn (by omega) hloop hdeg (by omega))
  · -- r = 3: show `|ballOut 3 v| ≥ 9` for all `v`, then `r_3`-Seymour gives `n ≥ 19`!
    have hB3_ge9 : ∀ v : Fin n, 9 ≤ (ballOut (chAdj G n) 3 v).card := by
      intro v
      have hB1 : 3 ≤ (ballOut (chAdj G n) 1 v).card :=
        (hout v).trans (Finset.card_le_card (outN_subset_ballOut le_rfl v))
      -- Step 1 → 2: `|B_2(v)| ≥ 6`
      have hB2 : 6 ≤ (ballOut (chAdj G n) 2 v).card := by
        obtain ⟨d₁, hstep₁, hsub₁, hne₁⟩ := ballOut_min_internal_step (by omega) le_rfl hout v
        change (ballOut (chAdj G n) 1 v).card + (3 - d₁) ≤ (ballOut (chAdj G n) 2 v).card at hstep₁
        by_cases hle₁ : (ballOut (chAdj G n) 1 v).card ≤ 6
        · obtain ⟨b₀, hb₀⟩ := hne₁
          have : Nonempty {y : Fin n // y ∈ ballOut (chAdj G n) 1 v} := ⟨⟨b₀, hb₀⟩⟩
          obtain ⟨s, hs⟩ := exists_sink_of_card_le_q (isQFree_subtype hfree _)
            (by rw [Fintype.card_coe]; exact hle₁)
          have hd0 : d₁ = 0 := by have h := hsub₁ s; rw [hs] at h; omega
          omega
        · omega
      -- Step 2 → 3: `|B_3(v)| ≥ 9`
      obtain ⟨d₂, hstep₂, hsub₂, hne₂⟩ := ballOut_min_internal_step (by omega) (by omega : 1 ≤ 2) hout v
      change (ballOut (chAdj G n) 2 v).card + (3 - d₂) ≤ (ballOut (chAdj G n) 3 v).card at hstep₂
      by_cases hle₂ : (ballOut (chAdj G n) 2 v).card ≤ 6
      · obtain ⟨b₀, hb₀⟩ := hne₂
        have : Nonempty {y : Fin n // y ∈ ballOut (chAdj G n) 2 v} := ⟨⟨b₀, hb₀⟩⟩
        obtain ⟨s, hs⟩ := exists_sink_of_card_le_q (isQFree_subtype hfree _)
          (by rw [Fintype.card_coe]; exact hle₂)
        have hd0 : d₂ = 0 := by have h := hsub₂ s; rw [hs] at h; omega
        omega
      · by_cases hle12 : (ballOut (chAdj G n) 2 v).card ≤ 12
        · -- `7 ≤ |B_2| ≤ 12`: cannot have `d₂ ≥ 2` by `card_gt_4k_of_r2` at `k = 3` (`|B_2| > 12`)!
          have hd_le1 : d₂ ≤ 1 := by
            by_contra hge2
            obtain ⟨b₀, hb₀⟩ := hne₂
            have : Nonempty {y : Fin n // y ∈ ballOut (chAdj G n) 2 v} := ⟨⟨b₀, hb₀⟩⟩
            have hgt := card_gt_4k_of_r2 (k := 3) (by omega) (isQFree_subtype hfree _)
              (fun a => le_trans (by omega : 2 ≤ d₂) (hsub₂ a))
            rw [Fintype.card_coe] at hgt
            omega
          omega
        · omega
    have hori := stepKRel_isOriented (k := 3) (by simpa using hfree)
    obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex (stepKRel (chAdj G n) 3) hori
    let F := OAI.SeymourSecondNeighborhood.firstNeighbors (stepKRel (chAdj G n) 3) u
    let S := OAI.SeymourSecondNeighborhood.secondNeighbors (stepKRel (chAdj G n) 3) u
    have hF_eq : F = ballOut (chAdj G n) 3 u := by
      ext w; simp [F, ballOut, OAI.SeymourSecondNeighborhood.firstNeighbors]
    have hFu : 9 ≤ F.card := by rw [hF_eq]; exact hB3_ge9 u
    have hd_FS : Disjoint F S := by
      rw [Finset.disjoint_left]; intro w hwF hwS
      simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
        OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hwF hwS
      exact hwS.2.2.1 hwF.2
    have hu_not : u ∉ F ∪ S := by
      simp only [Finset.mem_union, not_or]
      exact ⟨by simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless u],
        by simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]⟩
    have hc := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S)))
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd_FS,
      Finset.card_univ, Fintype.card_fin] at hc
    have hFS : F.card ≤ S.card := hu
    omega

/-! ### Part 4: All-`k`, All-`r` Semidegree Odd-`q` Upgrade (`q = 2k + 1`) -/

/-- **Theorem 5 (Literal Semidegree `CH(2k + 1, ∀r)` All-`k`, All-`r` Bound):**
For **EVERY `k ≥ 1` and EVERY `r ≥ 1`**, any loopless `(2k + 1)`-free `CH.Digraph` on `n` vertices
with BOTH minimum out-degree `≥ r` AND minimum in-degree `≥ r` satisfies
  `(1 + cOpt k) * r + 1 ≤ n`
(exact `3r + 1` at `k = 1`, `(3 + √2) r + 1` at `k = 2`, and `(1 + (1 - 2^(-1/k))⁻¹) r + 1`
for all `k ≥ 1`, `r ≥ 1`)! -/
theorem ch_literal_odd_semidegree_all_k_all_r {n r k : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hloop : CH.Loopless G n)
    (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hin : ∀ u : Fin n, r ≤ (inN (chAdj G n) u).card)
    (hno : ¬ CH.HasDirectedCycleAtMost G n (2 * k + 1)) :
    (1 + cOpt k) * (r : ℝ) + 1 ≤ (n : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfree_odd := ch_noCycle_to_isQFree hloop hno
  have hfree_even : IsQFree (chAdj G n) (2 * k) := isQFree_mono (by omega) hfree_odd
  have hout := ch_minOutdeg_to_finset_card hdeg
  -- Use the already-proved non-regular `2k`-free bound on every induced subgraph `< n`!
  have hIH : ∀ (W : Type) [Fintype W] [Nonempty W] (adjW : W → W → Prop) [DecidableRel adjW] (d : ℕ),
      Fintype.card W < Fintype.card (Fin n) → 1 ≤ d → IsQFree adjW (2 * k) →
      (∀ u : W, d ≤ (outN adjW u).card) → cOpt k * (d : ℝ) + 1 ≤ (Fintype.card W : ℝ) := by
    intro W _ _ adjW _ d _ hd hfw houtw
    exact ch_even_nonregular_all_k_all_r_aux k hk (cOpt k) (cOpt_gt_one hk) (cOpt_cond hk)
      (Fintype.card W) W adjW d rfl hd hfw houtw
  have hori := stepKRel_isOriented hfree_even
  obtain ⟨u, hu⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex (stepKRel (chAdj G n) k) hori
  let F := OAI.SeymourSecondNeighborhood.firstNeighbors (stepKRel (chAdj G n) k) u
  let S := OAI.SeymourSecondNeighborhood.secondNeighbors (stepKRel (chAdj G n) k) u
  let I := inN (chAdj G n) u
  have hF_eq : F = ballOut (chAdj G n) k u := by
    ext w; simp [F, ballOut, OAI.SeymourSecondNeighborhood.firstNeighbors]
  have hball := ballOut_iterated_bound (cOpt_gt_one hk) hr hfree_even hout hIH u k hk (by omega)
  have hcr_nn : 0 ≤ cOpt k * (r : ℝ) := mul_nonneg (by linarith [cOpt_gt_one hk]) (Nat.cast_nonneg r)
  have hF_ge : cOpt k * (r : ℝ) / 2 ≤ (F.card : ℝ) := by
    rw [hF_eq]
    have h1 : (1 / 2 : ℝ) ≤ 1 - (1 - 1 / cOpt k) ^ k := by linarith [cOpt_cond hk]
    have h2 := mul_le_mul_of_nonneg_left h1 hcr_nn
    linarith
  -- Pairwise disjointness of `{u}`, `I`, `F`, `S`:
  have hd_FS : Disjoint F S := by
    rw [Finset.disjoint_left]; intro w hwF hwS
    simp only [F, S, OAI.SeymourSecondNeighborhood.firstNeighbors,
      OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hwF hwS
    exact hwS.2.2.1 hwF.2
  have hd_IF : Disjoint I F := by
    rw [Finset.disjoint_left]; intro w hwI hwF
    have hwu : chAdj G n w u := mem_inN.mp hwI
    rw [hF_eq, mem_ballOut] at hwF
    obtain ⟨t, ht1, htk, hwalk⟩ := hwF
    exact hfree_odd (t + 1) (by omega) (by omega) u (hasWalk_trans hwalk ⟨u, hwu, rfl⟩)
  have hd_IS : Disjoint I S := by
    rw [Finset.disjoint_left]; intro w hwI hwS
    have hwu : chAdj G n w u := mem_inN.mp hwI
    simp only [S, OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hwS
    obtain ⟨z, ⟨s, hs1, hsk, huz⟩, ⟨t, ht1, htk, hzw⟩⟩ := hwS.2.2.2
    have hstep1 : hasWalk (chAdj G n) 1 w u := ⟨u, hwu, rfl⟩
    have hwalk := hasWalk_trans (hasWalk_trans huz hzw) hstep1
    exact hfree_odd (s + t + 1) (by omega) (by omega) u hwalk
  have hu_not_I : u ∉ I := fun h => hfree_odd 1 (by omega) (by omega) u ⟨u, mem_inN.mp h, rfl⟩
  have hu_not : u ∉ I ∪ (F ∪ S) := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hu_not_I,
      by simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless u],
      by simp [S, OAI.SeymourSecondNeighborhood.secondNeighbors]⟩
  have hc := Finset.card_le_card (Finset.subset_univ (insert u (I ∪ (F ∪ S))))
  rw [Finset.card_insert_of_notMem hu_not,
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_IF, hd_IS⟩),
    Finset.card_union_of_disjoint hd_FS, Finset.card_univ, Fintype.card_fin] at hc
  have hFS : F.card ≤ S.card := hu
  have hIr : r ≤ I.card := hin u
  have hc_real : 1 + (r : ℝ) + 2 * (F.card : ℝ) ≤ (n : ℝ) := by
    have hnat : 1 + r + 2 * F.card ≤ n := by omega
    exact_mod_cast hnat
  linarith

end

end LeanCH.Breakthroughs20261207.AllQRkSeymour

/-! ### Axiom Verification (`#guard_msgs`) -/

/--
info: 'LeanCH.Breakthroughs20261207.AllQRkSeymour.ch_literal_all_q_all_r_nonregular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.AllQRkSeymour.ch_literal_all_q_all_r_nonregular

/--
info: 'LeanCH.Breakthroughs20261207.AllQRkSeymour.ch_literal_even_r2_all_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.AllQRkSeymour.ch_literal_even_r2_all_k

/--
info: 'LeanCH.Breakthroughs20261207.AllQRkSeymour.ch_literal_q6_r_le_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.AllQRkSeymour.ch_literal_q6_r_le_3

/--
info: 'LeanCH.Breakthroughs20261207.AllQRkSeymour.ch_literal_odd_semidegree_all_k_all_r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.AllQRkSeymour.ch_literal_odd_semidegree_all_k_all_r
