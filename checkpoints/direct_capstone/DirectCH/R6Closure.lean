import checkpoints.direct_capstone.DirectCH.ResidualFlowCapstone

/-! # Standalone Computer-Free Closure of `r = 6` (`WMF-1`, Thomassé 6.35, `MF-1`, and Full Literal `CH(3)` for `r ≤ 6`)

Proves unconditionally, with ZERO regularity assumptions, ZERO strong-connectivity assumptions,
and ZERO computer search, that every finite `6`-out-regular `3`-free digraph admits a bounded
nonnegative potential `d* : V → [0, 6]` satisfying
`d*(v) - (1 / 6) ∑_{w ∈ N⁺(v)} d*(w) ≤ |N₂⁺(v)| - 6` for every `v ∈ V` (`r6_bounded_potential_six`).

Immediate 1-line corollaries via `DirectCH/ResidualFlowCapstone.lean`:
1. **`wmf1_of_r6`:** Unconditional `WMF-1` for all `6`-out-regular `3`-free digraphs.
2. **`thomasse635_of_r6`:** Unconditional Thomassé Conjecture 6.35 for all `6`-out-regular `3`-free digraphs.
3. **`mf1_of_r6_regular` & `eulerianTargetA_of_r6_regular`:** Unconditional `MF-1`, Sullivan Conjecture 6.15,
   and Thomassé–Král' Conjecture 6.16 for all `6`-regular `3`-free digraphs.
4. **`literal_CH3_of_r_le_six`:** Standalone computer-free full literal `CH(3)` for all `r ≤ 6`!
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.R6Closure

open Finset
open scoped Classical
open LeanCH.DirectCapstone
open LeanCH.DirectCapstone.ResidualFlow

noncomputable section

section CappedPotential

variable {V : Type*} [Fintype V]

/-! ## Section 1: Capped Greatest Fixed-Point Potential `d* : V → [0, 6]` -/

/-- One-step capped Bellman operator `Φ_6 : [0, 6]^V → [0, 6]^V`, zeroed on `V_bad`. -/
def capBellmanR6 (D : V → V → Prop) [DecidableRel D] (f : V → ℝ) (v : V) : ℝ :=
  if (secondOutN D v).card = 5 then 0
  else min (6 : ℝ) ((((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, f w) / 6)

private lemma capBellmanR6_mono {D : V → V → Prop} [DecidableRel D] {f g : V → ℝ}
    (hfg : ∀ v, f v ≤ g v) (v : V) :
    capBellmanR6 D f v ≤ capBellmanR6 D g v := by
  dsimp only [capBellmanR6]
  split_ifs
  · exact le_rfl
  · refine min_le_min le_rfl ?_
    have hsum : (∑ w ∈ outN D v, f w) ≤ ∑ w ∈ outN D v, g w := sum_le_sum fun w _ => hfg w
    linarith

/-- Iterated downward sequence `d_t := Φ_6^t(6)` converging to the greatest fixed point `d*`. -/
def dIterR6 (D : V → V → Prop) [DecidableRel D] (t : ℕ) : V → ℝ :=
  (capBellmanR6 D)^[t] (fun _ => 6)

/-- Greatest fixed-point potential `d* : V → [0, 6]` of `Φ_6`. -/
def dStarR6 (D : V → V → Prop) [DecidableRel D] (v : V) : ℝ :=
  ⨅ t : ℕ, dIterR6 D t v

private lemma dIterR6_succ (D : V → V → Prop) [DecidableRel D] (t : ℕ) (v : V) :
    dIterR6 D (t + 1) v = capBellmanR6 D (dIterR6 D t) v :=
  congrFun (Function.iterate_succ_apply' (capBellmanR6 D) t (fun _ => 6)) v

private lemma dIterR6_bounds {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) :
    ∀ (t : ℕ) (v : V), 0 ≤ dIterR6 D t v ∧ dIterR6 D t v ≤ 6
  | 0, _ => by dsimp only [dIterR6, Function.iterate_zero, id_eq]; norm_num
  | t + 1, v => by
      rw [dIterR6_succ]
      dsimp only [capBellmanR6]
      split_ifs with hv
      · norm_num
      · refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
        have hge6 : 6 ≤ (secondOutN D v).card := by
          have := r6_min_secondOutN hf hreg v; omega
        have hge6R : (6 : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hge6
        have hsum_nn : 0 ≤ ∑ w ∈ outN D v, dIterR6 D t w :=
          sum_nonneg fun w _ => (dIterR6_bounds hf hreg t w).1
        linarith

private lemma dIterR6_anti_step {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) :
    ∀ (t : ℕ) (v : V), dIterR6 D (t + 1) v ≤ dIterR6 D t v
  | 0, v => (dIterR6_bounds hf hreg 1 v).2
  | t + 1, v => by
      rw [dIterR6_succ D (t + 1), dIterR6_succ D t]
      exact capBellmanR6_mono (dIterR6_anti_step hf hreg t) v

private lemma dIterR6_antitone {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (v : V) :
    Antitone (fun t => dIterR6 D t v) :=
  antitone_nat_of_succ_le fun t => dIterR6_anti_step hf hreg t v

private lemma dIterR6_bddBelow {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (v : V) :
    BddBelow (Set.range fun t => dIterR6 D t v) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact (dIterR6_bounds hf hreg t v).1⟩

private lemma dIterR6_tendsto {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (v : V) :
    Filter.Tendsto (fun t => dIterR6 D t v) Filter.atTop (nhds (dStarR6 D v)) :=
  tendsto_atTop_ciInf (dIterR6_antitone hf hreg v) (dIterR6_bddBelow hf hreg v)

lemma dStarR6_nonneg {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (v : V) :
    0 ≤ dStarR6 D v :=
  le_ciInf fun t => (dIterR6_bounds hf hreg t v).1

lemma dStarR6_le_six {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (v : V) :
    dStarR6 D v ≤ 6 :=
  (ciInf_le (dIterR6_bddBelow hf hreg v) 0).trans (dIterR6_bounds hf hreg 0 v).2

lemma dStarR6_bad {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {v : V} (hv : (secondOutN D v).card = 5) :
    dStarR6 D v = 0 := by
  have hlhs : Filter.Tendsto (fun t => dIterR6 D (t + 1) v) Filter.atTop (nhds (dStarR6 D v)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (dIterR6_tendsto hf hreg v)
  have hconst : (fun t => dIterR6 D (t + 1) v) = fun _ => (0 : ℝ) := funext fun t => by
    rw [dIterR6_succ]; dsimp only [capBellmanR6]; simp only [hv, ↓reduceIte]
  exact tendsto_nhds_unique hlhs (hconst ▸ tendsto_const_nhds)

lemma dStarR6_good_eq {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {v : V} (hv : (secondOutN D v).card ≠ 5) :
    dStarR6 D v =
      min (6 : ℝ) ((((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, dStarR6 D w) / 6) := by
  have hlhs : Filter.Tendsto (fun t => dIterR6 D (t + 1) v) Filter.atTop (nhds (dStarR6 D v)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (dIterR6_tendsto hf hreg v)
  have heq : (fun t => dIterR6 D (t + 1) v) =
      fun t => min (6 : ℝ) ((((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, dIterR6 D t w) / 6) := by
    ext t; rw [dIterR6_succ]; dsimp only [capBellmanR6]; simp only [hv, ↓reduceIte]
  have hrhs : Filter.Tendsto
      (fun t => min (6 : ℝ) ((((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, dIterR6 D t w) / 6))
      Filter.atTop
      (nhds (min (6 : ℝ) ((((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, dStarR6 D w) / 6))) :=
    tendsto_const_nhds.min (((tendsto_finsetSum (outN D v) fun w _ => dIterR6_tendsto hf hreg w).div_const 6).const_add _)
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

lemma dStarR6_good_eq_of_lt_six {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {v : V}
    (hv : (secondOutN D v).card ≠ 5) (hlt : dStarR6 D v < 6) :
    dStarR6 D v = (((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, dStarR6 D w) / 6 := by
  have h := dStarR6_good_eq hf hreg hv
  by_cases hle : (((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, dStarR6 D w) / 6 ≤ 6
  · rw [min_eq_right hle] at h; exact h
  · rw [min_eq_left (le_of_not_ge hle)] at h; linarith

lemma dStarR6_good_ge_of_ge {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {v : V} {c : ℝ}
    (hv : (secondOutN D v).card ≠ 5) (hc6 : c ≤ 6)
    (hge : c ≤ (((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, dStarR6 D w) / 6) :
    c ≤ dStarR6 D v := by
  rw [dStarR6_good_eq hf hreg hv]
  exact le_min hc6 hge

/-- **Out-Closed `V_bad`-Free Lemma (6 lines, replaces strong connectivity!):**
Every out-closed vertex set `U` disjoint from `V_bad` satisfies `d* ≡ 6` identically on `U`. -/
lemma dStarR6_eq_six_of_outClosed_noBad {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {U : Finset V}
    (hclosed : ∀ x ∈ U, outN D x ⊆ U) (hnobad : ∀ x ∈ U, (secondOutN D x).card ≠ 5) :
    ∀ x ∈ U, dStarR6 D x = 6 := by
  have hiter : ∀ t, ∀ x ∈ U, dIterR6 D t x = 6 := by
    intro t
    induction t with
    | zero => intro x _; rfl
    | succ t ih =>
        intro x hx
        rw [dIterR6_succ]
        dsimp only [capBellmanR6]
        have hne5 := hnobad x hx
        simp only [hne5, ↓reduceIte]
        have hge6 : 6 ≤ (secondOutN D x).card := by
          have := r6_min_secondOutN hf hreg x; omega
        have hge6R : (6 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hge6
        have hsum : (∑ w ∈ outN D x, dIterR6 D t w) = 36 := by
          have h1 : ∀ w ∈ outN D x, dIterR6 D t w = 6 := fun w hw => ih w (hclosed x hx hw)
          rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, hreg x]; norm_num
        rw [hsum]
        exact min_eq_left (by linarith)
  intro x hx
  have hconst : (fun t => dIterR6 D t x) = fun _ => (6 : ℝ) := funext fun t => hiter t x hx
  exact tendsto_nhds_unique (dIterR6_tendsto hf hreg x) (hconst ▸ tendsto_const_nhds)

omit [Fintype V] in
private lemma sum_inter_add_sum_sdiff (A B : Finset V) (f : V → ℝ) :
    (∑ w ∈ A ∩ B, f w) + (∑ w ∈ A \ B, f w) = ∑ w ∈ A, f w := by
  have hdj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hcov : A ∩ B ∪ A \ B = A := by ext x; simp; tauto
  rw [← sum_union hdj, hcov]

/-- **Reusable No-Sink Minimum Lemma (`pinf_noSink_min_ge` with `M = 6` cap!):**
On any nonempty `C` with `δ⁺(D[C]) ≥ 1` and `C ∩ V_bad = ∅`, if every `x ∈ C` receives external
plus surplus input at least `c ≤ 5`, then `d*(x) ≥ (6 / 5) * c` for all `x ∈ C`! -/
lemma dStarR6_noSink_min_ge {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {C : Finset V}
    (hne : C.Nonempty) (hns : ∀ x ∈ C, (outN D x ∩ C).Nonempty)
    (hnobad : ∀ x ∈ C, (secondOutN D x).card ≠ 5) {c : ℝ} (hc5 : c ≤ 5)
    (hstep : ∀ x ∈ C,
      c ≤ (((secondOutN D x).card : ℝ) - 6) + (∑ w ∈ outN D x \ C, dStarR6 D w) / 6) :
    ∀ x ∈ C, (6 / 5 : ℝ) * c ≤ dStarR6 D x := by
  obtain ⟨x0, hx0C, hmin⟩ := C.exists_min_image (dStarR6 D) hne
  have hm_ge : (6 / 5 : ℝ) * c ≤ dStarR6 D x0 := by
    rcases (dStarR6_le_six hf hreg x0).lt_or_eq with hlt | heq6
    · have heq := dStarR6_good_eq_of_lt_six hf hreg (hnobad x0 hx0C) hlt
      have hsplit := (sum_inter_add_sum_sdiff (outN D x0) C (dStarR6 D)).symm
      obtain ⟨y0, hy0⟩ := hns x0 hx0C
      have hin_ge : dStarR6 D x0 ≤ ∑ w ∈ outN D x0 ∩ C, dStarR6 D w := by
        calc dStarR6 D x0 ≤ dStarR6 D y0 := hmin y0 (mem_inter.mp hy0).2
          _ ≤ ∑ w ∈ outN D x0 ∩ C, dStarR6 D w :=
              single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) hy0
      have hst := hstep x0 hx0C
      linarith
    · rw [heq6]; linarith
  intro x hx
  exact hm_ge.trans (hmin x hx)

/-- **Reusable Uncapped Sum-Balance Identity on `S ⊆ {v : d*(v) < 6}` (`eq:r6-sc-master`):**
`∑_{x ∈ S} (6 - d⁻_S(x)) d*(x) = 6 ∑_{x ∈ S} (|N₂⁺(x)| - 6) + ∑_{x ∈ S} ∑_{w ∈ N⁺(x) \ S} d*(w)`. -/
lemma dStarR6_sum_balance {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (S : Finset V)
    (hnobad : ∀ x ∈ S, (secondOutN D x).card ≠ 5)
    (hlt : ∀ x ∈ S, dStarR6 D x < 6) :
    ∑ x ∈ S, (6 - ((inN D x ∩ S).card : ℝ)) * dStarR6 D x =
      6 * (∑ x ∈ S, (((secondOutN D x).card : ℝ) - 6)) +
        ∑ x ∈ S, ∑ w ∈ outN D x \ S, dStarR6 D w := by
  have hpt : ∀ x ∈ S, 6 * dStarR6 D x =
      6 * (((secondOutN D x).card : ℝ) - 6) +
        (∑ w ∈ outN D x ∩ S, dStarR6 D w) +
        ∑ w ∈ outN D x \ S, dStarR6 D w := fun x hx => by
    have heq := dStarR6_good_eq_of_lt_six hf hreg (hnobad x hx) (hlt x hx)
    have hsplit := (sum_inter_add_sum_sdiff (outN D x) S (dStarR6 D)).symm
    linarith
  have hsum := sum_congr rfl hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hswap : (∑ x ∈ S, ∑ w ∈ outN D x ∩ S, dStarR6 D w) =
      ∑ w ∈ S, ((inN D w ∩ S).card : ℝ) * dStarR6 D w := by
    have hA : (∑ x ∈ S, ∑ w ∈ outN D x ∩ S, dStarR6 D w) =
        ∑ x ∈ S, ∑ w ∈ S, if D x w then dStarR6 D w else 0 :=
      sum_congr rfl fun x _ => by
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
        ext w; simp [mem_inter, mem_outN, and_comm]
    have hB : (∑ w ∈ S, ((inN D w ∩ S).card : ℝ) * dStarR6 D w) =
        ∑ w ∈ S, ∑ x ∈ S, if D x w then dStarR6 D w else 0 :=
      sum_congr rfl fun w _ => by
        have hset : inN D w ∩ S = S.filter (fun x => D x w) := by
          ext x; simp [mem_inter, mem_inN, and_comm]
        rw [hset, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [hA, hB, sum_comm]
  have hsub : (∑ x ∈ S, (6 - ((inN D x ∩ S).card : ℝ)) * dStarR6 D x) =
      6 * (∑ x ∈ S, dStarR6 D x) - ∑ x ∈ S, ((inN D x ∩ S).card : ℝ) * dStarR6 D x := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  linarith

/-! ## Section 2: Complete Disjoint Classification of `5`-Vertex `3`-Free Digraphs with `δ⁺ ≥ 1` -/

/-- Exact disjoint classification of any `5`-vertex `3`-free induced subdigraph `F` with `δ⁺(F) ≥ 1`:
* **Type B1:** chordless `C_4` plus source `y` sending `1 ≤ k ≤ 4` arcs to `C_4` (no arcs `C_4 → y`);
* **Type B2:** chordless `C_4` plus `y` with `cyc 2 → y → cyc 0` as the sole arcs between `y` and `C_4`;
* **Type B3:** `C_5` with `0`, `1` (`cyc 0 → cyc 2`), or `2` (`cyc 0 → cyc 2` and `cyc 1 → cyc 3`) chords. -/
lemma threeFree_card_five_noSink_classify {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {F : Finset V} (hcard : F.card = 5)
    (hns : ∀ x ∈ F, (outN D x ∩ F).Nonempty) :
    (∃ (cyc : Fin 4 → V) (y : V),
      Function.Injective cyc ∧ y ∉ univ.image cyc ∧ F = insert y (univ.image cyc) ∧
      (∀ i : Fin 4, D (cyc i) (cyc ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin 4, outN D (cyc i) ∩ F = {cyc ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩}) ∧
      (∀ i : Fin 4, ¬ D (cyc i) y) ∧
      (outN D y ∩ univ.image cyc).Nonempty) ∨
    (∃ (cyc : Fin 4 → V) (y : V),
      Function.Injective cyc ∧ y ∉ univ.image cyc ∧ F = insert y (univ.image cyc) ∧
      (∀ i : Fin 4, D (cyc i) (cyc ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩)) ∧
      D (cyc 2) y ∧ D y (cyc 0) ∧
      outN D y ∩ F = {cyc 0} ∧
      outN D (cyc 0) ∩ F = {cyc 1} ∧
      outN D (cyc 1) ∩ F = {cyc 2} ∧
      outN D (cyc 2) ∩ F = {cyc 3, y} ∧
      outN D (cyc 3) ∩ F = {cyc 0}) ∨
    (∃ (cyc : Fin 5 → V),
      Function.Injective cyc ∧ F = univ.image cyc ∧
      (∀ i : Fin 5, D (cyc i) (cyc ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin 5, outN D (cyc i) ∩ F =
        if D (cyc i) (cyc ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩)
        then {cyc ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩, cyc ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩}
        else {cyc ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩}) ∧
      ((∀ i : Fin 5, ¬ D (cyc i) (cyc ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩)) ∨
       (D (cyc 0) (cyc 2) ∧ ∀ i : Fin 5, i ≠ 0 → ¬ D (cyc i) (cyc ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩)) ∨
       (D (cyc 0) (cyc 2) ∧ D (cyc 1) (cyc 3) ∧
         ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → ¬ D (cyc i) (cyc ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩)))) := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  by_cases hC5 : ∃ cyc : Fin 5 → V, Function.Injective cyc ∧ (∀ i, cyc i ∈ F) ∧
      (∀ i : Fin 5, D (cyc i) (cyc ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩))
  · -- **Type B3 (`C_5`):** normalize chord positions by rotating `cyc`!
    right; right
    obtain ⟨cyc0, hinj0, hcycF0, hcycD0⟩ := hC5
    -- Helper: for any rotation `rot s`, all `C_5` properties hold.
    let rot : Fin 5 → Fin 5 → V := fun s i => cyc0 ⟨(i.1 + s.1) % 5, Nat.mod_lt _ (by omega)⟩
    have hrot_props : ∀ s : Fin 5,
        Function.Injective (rot s) ∧ F = univ.image (rot s) ∧
        (∀ i : Fin 5, D (rot s i) (rot s ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩)) ∧
        (∀ i : Fin 5, outN D (rot s i) ∩ F =
          if D (rot s i) (rot s ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩)
          then {rot s ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩, rot s ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩}
          else {rot s ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩}) := by
      intro s
      have hinj : Function.Injective (rot s) := fun a b h => by
        dsimp only [rot] at h
        have h1 := congrArg Fin.val (hinj0 h)
        dsimp only at h1
        exact Fin.ext (by omega)
      have hFeq : F = univ.image (rot s) :=
        (Finset.eq_of_subset_of_card_le
          (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hcycF0 _)
          (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hcard])).symm
      have hD : ∀ i : Fin 5, D (rot s i) (rot s ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) := fun i => by
        let k : Fin 5 := ⟨(i.1 + s.1) % 5, Nat.mod_lt _ (by omega)⟩
        have hnxt : (⟨((i.1 + 1) % 5 + s.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
            ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [k]; omega)
        dsimp only [rot]; rw [hnxt]; exact hcycD0 k
      refine ⟨hinj, hFeq, hD, fun i => ?_⟩
      let p1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin 5 := ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩
      let p3 : Fin 5 := ⟨(i.1 + 3) % 5, Nat.mod_lt _ (by omega)⟩
      let p4 : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
      have hp4_1 : (⟨(p4.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := Fin.ext (by dsimp [p4]; omega)
      have hp3_1 : (⟨(p3.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = p4 := Fin.ext (by dsimp [p3, p4]; omega)
      have hsub : outN D (rot s i) ∩ F ⊆ {rot s p1, rot s p2} := fun z hz => by
        have hzF := (mem_inter.mp hz).2
        rw [hFeq] at hzF; obtain ⟨j, _, rfl⟩ := mem_image.mp hzF
        have hiz : D (rot s i) (rot s j) := mem_outN.mp (mem_inter.mp hz).1
        have hne0 : j ≠ i := fun h => isQFree_irrefl (by omega) hf2 _ (h ▸ hiz)
        have hne4 : j ≠ p4 := fun h => isQFree_asymm (le_refl 2) hf2 (h ▸ hiz) (hp4_1 ▸ hD p4)
        have hne3 : j ≠ p3 := fun h => isQFree_no_tri hf (h ▸ hiz) (hp3_1 ▸ hD p3) (hp4_1 ▸ hD p4)
        have hj : j = p1 ∨ j = p2 := by
          have h0 : j.1 ≠ i.1 := fun h => hne0 (Fin.ext h)
          have h3 : j.1 ≠ p3.1 := fun h => hne3 (Fin.ext h)
          have h4 : j.1 ≠ p4.1 := fun h => hne4 (Fin.ext h)
          by_cases h1 : j.1 = p1.1
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext (by dsimp only [p1, p2, p3, p4] at *; omega))
        rcases hj with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      have hp1_mem : rot s p1 ∈ outN D (rot s i) ∩ F :=
        mem_inter.mpr ⟨mem_outN.mpr (hD i), hFeq.symm ▸ mem_image_of_mem (rot s) (mem_univ p1)⟩
      by_cases hP : D (rot s i) (rot s p2)
      · dsimp only [p2] at hP
        simp only [hP, ↓reduceIte]
        have hp2_mem : rot s p2 ∈ outN D (rot s i) ∩ F :=
          mem_inter.mpr ⟨mem_outN.mpr hP, hFeq.symm ▸ mem_image_of_mem (rot s) (mem_univ p2)⟩
        exact Finset.eq_of_subset_of_card_le hsub
          (card_le_card (insert_subset hp1_mem (singleton_subset_iff.mpr hp2_mem)))
      · dsimp only [p2] at hP
        simp only [hP, ↓reduceIte]
        ext z; constructor
        · intro hz
          rcases mem_insert.mp (hsub hz) with rfl | hz2
          · exact mem_singleton_self _
          · rw [mem_singleton.mp hz2] at hz; exact absurd (mem_outN.mp (mem_inter.mp hz).1) hP
        · intro hz; rw [mem_singleton.mp hz]; exact hp1_mem
    let P : Fin 5 → Prop := fun i => D (cyc0 i) (cyc0 ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩)
    have hno_consec : ∀ i : Fin 5, ¬ (P i ∧ P ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩) := by
      intro i ⟨h1, h2⟩
      let p2 : Fin 5 := ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩
      let p4 : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
      have hp22 : (⟨(p2.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = p4 := Fin.ext (by dsimp [p2, p4]; omega)
      have hp41 : (⟨(p4.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := Fin.ext (by dsimp [p4]; omega)
      exact isQFree_no_tri hf h1 (hp22 ▸ h2) (hp41 ▸ hcycD0 p4)
    have hrot_P : ∀ s i : Fin 5,
        D (rot s i) (rot s ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩) ↔
          P ⟨(i.1 + s.1) % 5, Nat.mod_lt _ (by omega)⟩ := fun s i => by
      dsimp only [rot, P]
      have hidx : (⟨((i.1 + 2) % 5 + s.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
          ⟨((i.1 + s.1) % 5 + 2) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
    by_cases h0 : ∀ i : Fin 5, ¬ P i
    · obtain ⟨h1, h2, h3, h4⟩ := hrot_props 0
      refine ⟨rot 0, h1, h2, h3, h4, Or.inl fun i => ?_⟩
      rw [hrot_P 0 i]; exact h0 _
    · push Not at h0
      obtain ⟨s0, hs0⟩ := h0
      by_cases h2 : ∃ j : Fin 5, j ≠ s0 ∧ P j
      · obtain ⟨j, hjs, hPj⟩ := h2
        have hstep : j.1 = (s0.1 + 1) % 5 ∨ s0.1 = (j.1 + 1) % 5 := by
          have hne2 : j ≠ ⟨(s0.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ := fun heq =>
            hno_consec s0 ⟨hs0, heq ▸ hPj⟩
          have hne3 : s0 ≠ ⟨(j.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ := fun heq =>
            hno_consec j ⟨hPj, heq ▸ hs0⟩
          have h1 : j.1 ≠ s0.1 := fun h => hjs (Fin.ext h)
          have h2' : j.1 ≠ (s0.1 + 2) % 5 := fun h => hne2 (Fin.ext h)
          have h3' : s0.1 ≠ (j.1 + 2) % 5 := fun h => hne3 (Fin.ext h)
          omega
        have hex_adj : ∃ s : Fin 5, P s ∧ P ⟨(s.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
          rcases hstep with hj | hs
          · exact ⟨s0, hs0, (Fin.ext hj : j = ⟨(s0.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) ▸ hPj⟩
          · exact ⟨j, hPj, (Fin.ext hs : s0 = ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) ▸ hs0⟩
        obtain ⟨s, hPs0, hPs1⟩ := hex_adj
        obtain ⟨h1, h2', h3, h4⟩ := hrot_props s
        refine ⟨rot s, h1, h2', h3, h4, Or.inr (Or.inr ⟨?_, ?_, fun i hi0 hi1 => ?_⟩)⟩
        · exact (hrot_P s 0).mpr ((Fin.ext (by dsimp only; omega) :
            (⟨((0 : Fin 5).1 + s.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = s).symm ▸ hPs0)
        · exact (hrot_P s 1).mpr ((Fin.ext (by dsimp only; omega) :
            (⟨((1 : Fin 5).1 + s.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
              ⟨(s.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) ▸ hPs1)
        · rw [hrot_P s i]
          intro hPi
          have hi_cases : i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 := by
            have hne0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
            have hne1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
            omega
          rcases hi_cases with h2i | h3i | h4i
          · have heq : (⟨(i.1 + s.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
                ⟨(s.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
            exact hno_consec s ⟨hPs0, heq ▸ hPi⟩
          · let s1 : Fin 5 := ⟨(s.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨(i.1 + s.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
                ⟨(s1.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [s1]; omega)
            exact hno_consec s1 ⟨hPs1, heq ▸ hPi⟩
          · let s4 : Fin 5 := ⟨(i.1 + s.1) % 5, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨(s4.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
                ⟨(s.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [s4]; omega)
            exact hno_consec s4 ⟨hPi, heq ▸ hPs1⟩
      · push Not at h2
        obtain ⟨h1, h2', h3, h4⟩ := hrot_props s0
        refine ⟨rot s0, h1, h2', h3, h4, Or.inr (Or.inl ⟨?_, fun i hi0 => ?_⟩)⟩
        · exact (hrot_P s0 0).mpr ((Fin.ext (by dsimp only; omega) :
            (⟨((0 : Fin 5).1 + s0.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = s0).symm ▸ hs0)
        · rw [hrot_P s0 i]
          apply h2
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact hi0 (Fin.ext (by omega))
  · -- **No `C_5` (`Type B1` or `Type B2`):** shortest cycle has length `4`.
    obtain ⟨L, cyc, hLge, hLle, hinj, hcycF, hcycD, _⟩ :=
      exists_min_cycle_in_noSink hf (Finset.card_pos.mp (by omega)) hns
    have hLeq : L = 4 := by
      by_contra hne4
      have hL5 : L = 5 := by omega
      subst hL5; exact hC5 ⟨cyc, hinj, hcycF, hcycD⟩
    subst hLeq
    let C4 : Finset V := univ.image cyc
    have hC4_card : C4.card = 4 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hC4_sub : C4 ⊆ F := fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hcycF i
    have hsdiff_card : (F \ C4).card = 1 := by rw [card_sdiff_of_subset hC4_sub, hcard, hC4_card]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hyF : y ∈ F := (mem_sdiff.mp (hy_eq ▸ mem_singleton_self y)).1
    have hy_notC4 : y ∉ C4 := (mem_sdiff.mp (hy_eq ▸ mem_singleton_self y)).2
    have hFeq : F = insert y C4 := by
      ext z; simp only [mem_insert]
      constructor
      · intro hz
        by_cases hC : z ∈ C4
        · exact Or.inr hC
        · left; exact mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hz, hC⟩)
      · rintro (rfl | hz); exact hyF; exact hC4_sub hz
    have hC4_out : ∀ i : Fin 4, outN D (cyc i) ∩ C4 = {cyc ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩} := by
      intro i
      let p1 : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin 4 := ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩
      let p3 : Fin 4 := ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩
      have hp3_1 : (⟨(p3.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := Fin.ext (by dsimp [p3]; omega)
      have hp2_1 : (⟨(p2.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = p3 := Fin.ext (by dsimp [p2, p3]; omega)
      ext z; simp only [mem_inter, mem_outN, mem_singleton]
      constructor
      · rintro ⟨hiz, hzC⟩
        obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
        have hne0 : j ≠ i := fun h => isQFree_irrefl (by omega) hf2 _ (h ▸ hiz)
        have hne3 : j ≠ p3 := fun h => isQFree_asymm (le_refl 2) hf2 (h ▸ hiz) (hp3_1 ▸ hcycD p3)
        have hne2 : j ≠ p2 := fun h => isQFree_no_tri hf (h ▸ hiz) (hp2_1 ▸ hcycD p2) (hp3_1 ▸ hcycD p3)
        have h0 : j.1 ≠ i.1 := fun h => hne0 (Fin.ext h)
        have h2 : j.1 ≠ p2.1 := fun h => hne2 (Fin.ext h)
        have h3 : j.1 ≠ p3.1 := fun h => hne3 (Fin.ext h)
        exact congrArg cyc (Fin.ext (by dsimp only [p1, p2, p3] at *; omega))
      · rintro rfl; exact ⟨hcycD i, mem_image_of_mem cyc (mem_univ p1)⟩
    have hy_out_ne : (outN D y ∩ C4).Nonempty := by
      obtain ⟨z0, hz0⟩ := hns y hyF
      have hz0F := (mem_inter.mp hz0).2; rw [hFeq] at hz0F
      rcases mem_insert.mp hz0F with hzy | hzC
      · rw [hzy] at hz0; exact absurd (mem_outN.mp (mem_inter.mp hz0).1) (isQFree_irrefl (by omega) hf2 y)
      · exact ⟨z0, mem_inter.mpr ⟨(mem_inter.mp hz0).1, hzC⟩⟩
    by_cases hsrc : ∀ i : Fin 4, ¬ D (cyc i) y
    · -- **Type B1:**
      left
      refine ⟨cyc, y, hinj, hy_notC4, hFeq, hcycD, fun i => ?_, hsrc, hy_out_ne⟩
      rw [hFeq]
      have hset : outN D (cyc i) ∩ insert y C4 = outN D (cyc i) ∩ C4 := by
        ext z; simp only [mem_inter, mem_outN, mem_insert]
        constructor
        · rintro ⟨hiz, rfl | hzC⟩; exact absurd hiz (hsrc i); exact ⟨hiz, hzC⟩
        · rintro ⟨hiz, hzC⟩; exact ⟨hiz, Or.inr hzC⟩
      rw [hset, hC4_out i]
    · -- **Type B2:** rotate `cyc` so `a = 2` and `b0 = 0`!
      right; left
      push Not at hsrc
      obtain ⟨a, ha_y⟩ := hsrc
      obtain ⟨z0, hz0⟩ := hy_out_ne
      obtain ⟨b0, _, rfl⟩ := mem_image.mp (mem_inter.mp hz0).2
      have hy_b0 : D y (cyc b0) := mem_outN.mp (mem_inter.mp hz0).1
      have hforce : ∀ i j : Fin 4, D (cyc i) y → D y (cyc j) → j.1 = (i.1 + 2) % 4 := by
        intro i j hiy hyj
        have hne0 : j ≠ i := fun h => isQFree_asymm (le_refl 2) hf2 hiy (h ▸ hyj)
        let p1 : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
        let p2 : Fin 4 := ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩
        let p3 : Fin 4 := ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩
        have hp3_1 : (⟨(p3.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := Fin.ext (by dsimp [p3]; omega)
        have hne3 : j ≠ p3 := fun h => isQFree_no_tri hf hiy (h ▸ hyj) (hp3_1 ▸ hcycD p3)
        have hne1 : j ≠ p1 := fun h => by
          let seq5 : Fin 5 → V := fun k =>
            match k.1 with
            | 0 => cyc i
            | 1 => y
            | 2 => cyc p1
            | 3 => cyc p2
            | _ => cyc p3
          have hC_ne : ∀ u v : Fin 4, u ≠ v → cyc u ≠ cyc v := fun u v hne heq => hne (hinj heq)
          have hy_ne : ∀ u : Fin 4, y ≠ cyc u := fun u heq => hy_notC4 (heq ▸ mem_image_of_mem cyc (mem_univ u))
          have hp01 : i ≠ p1 := fun h0 => by have := congrArg Fin.val h0; dsimp [p1] at this; omega
          have hp02 : i ≠ p2 := fun h0 => by have := congrArg Fin.val h0; dsimp [p2] at this; omega
          have hp03 : i ≠ p3 := fun h0 => by have := congrArg Fin.val h0; dsimp [p3] at this; omega
          have hp12 : p1 ≠ p2 := fun h0 => by have := congrArg Fin.val h0; dsimp [p1, p2] at this; omega
          have hp13 : p1 ≠ p3 := fun h0 => by have := congrArg Fin.val h0; dsimp [p1, p3] at this; omega
          have hp23 : p2 ≠ p3 := fun h0 => by have := congrArg Fin.val h0; dsimp [p2, p3] at this; omega
          have hinj5 : Function.Injective seq5 := fun r s heq => by
            by_contra hrs
            fin_cases r <;> fin_cases s <;> simp only [seq5] at heq
            all_goals try exact hrs rfl
            all_goals try exact (hy_ne _).symm heq
            all_goals try exact hy_ne _ heq
            all_goals try exact hC_ne _ _ hp01 heq
            all_goals try exact (hC_ne _ _ hp01).symm heq
            all_goals try exact hC_ne _ _ hp02 heq
            all_goals try exact (hC_ne _ _ hp02).symm heq
            all_goals try exact hC_ne _ _ hp03 heq
            all_goals try exact (hC_ne _ _ hp03).symm heq
            all_goals try exact hC_ne _ _ hp12 heq
            all_goals try exact (hC_ne _ _ hp12).symm heq
            all_goals try exact hC_ne _ _ hp13 heq
            all_goals try exact (hC_ne _ _ hp13).symm heq
            all_goals try exact hC_ne _ _ hp23 heq
            all_goals try exact (hC_ne _ _ hp23).symm heq
          have hmem5 : ∀ k : Fin 5, seq5 k ∈ F := fun k => by
            fin_cases k <;> simp only [seq5] <;> first | exact hcycF _ | exact hyF
          have hD5 : ∀ k : Fin 5, D (seq5 k) (seq5 ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) := fun k => by
            fin_cases k <;> dsimp only [seq5]
            · exact hiy
            · exact h ▸ hyj
            · exact (Fin.ext (by dsimp [p1, p2]; omega) : (⟨(p1.1 + 1) % 4, _⟩ : Fin 4) = p2) ▸ hcycD p1
            · exact (Fin.ext (by dsimp [p2, p3]; omega) : (⟨(p2.1 + 1) % 4, _⟩ : Fin 4) = p3) ▸ hcycD p2
            · exact hp3_1 ▸ hcycD p3
          exact hC5 ⟨seq5, hinj5, hmem5, hD5⟩
        have h0 : j.1 ≠ i.1 := fun h => hne0 (Fin.ext h)
        have h1 : j.1 ≠ p1.1 := fun h => hne1 (Fin.ext h)
        have h3 : j.1 ≠ p3.1 := fun h => hne3 (Fin.ext h)
        dsimp only [p1, p3] at *; omega
      have hb0_eq : b0.1 = (a.1 + 2) % 4 := hforce a b0 ha_y hy_b0
      -- Rotate `cyc` by `b0` so `cyc' 0 = cyc b0` and `cyc' 2 = cyc a`!
      let cyc' : Fin 4 → V := fun i => cyc ⟨(i.1 + b0.1) % 4, Nat.mod_lt _ (by omega)⟩
      have hinj' : Function.Injective cyc' := fun i j h => by
        dsimp only [cyc'] at h
        have hv := congrArg Fin.val (hinj h)
        dsimp only at hv
        exact Fin.ext (by omega)
      have hImg' : univ.image cyc' = C4 := by
        ext z; simp only [mem_image, mem_univ, true_and, C4]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨⟨(j.1 + 4 - b0.1) % 4, Nat.mod_lt _ (by omega)⟩, congrArg cyc (Fin.ext (by dsimp only; omega))⟩
      have hcyc'0 : cyc' 0 = cyc b0 := congrArg cyc (Fin.ext (by simp))
      have hcyc'2 : cyc' 2 = cyc a := congrArg cyc (Fin.ext (by dsimp only; omega))
      have hcyc'D : ∀ i : Fin 4, D (cyc' i) (cyc' ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩) := fun i => by
        let k : Fin 4 := ⟨(i.1 + b0.1) % 4, Nat.mod_lt _ (by omega)⟩
        have hnxt : (⟨((i.1 + 1) % 4 + b0.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
            ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [k]; omega)
        dsimp only [cyc']; rw [hnxt]; exact hcycD k
      have hy_out' : outN D y ∩ F = {cyc' 0} := by
        rw [hcyc'0]; ext z; simp only [mem_inter, mem_outN, mem_singleton]
        constructor
        · rintro ⟨hyz, hzF⟩
          rw [hFeq] at hzF
          rcases mem_insert.mp hzF with hzy | hzC
          · rw [hzy] at hyz; exact absurd hyz (isQFree_irrefl (by omega) hf2 y)
          · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
            have hj := hforce a j ha_y hyz
            exact congrArg cyc (Fin.ext (by omega))
        · rintro rfl; exact ⟨hy_b0, hcycF b0⟩
      have hno_y : ∀ i : Fin 4, i ≠ 2 → ¬ D (cyc' i) y := fun i hi2 hiy => by
        have h1 := hforce ⟨(i.1 + b0.1) % 4, Nat.mod_lt _ (by omega)⟩ b0 hiy hy_b0
        dsimp only at h1
        exact hi2 (Fin.ext (by omega))
      have hout_i : ∀ i : Fin 4, outN D (cyc' i) ∩ C4 = {cyc' ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩} := fun i => by
        let k : Fin 4 := ⟨(i.1 + b0.1) % 4, Nat.mod_lt _ (by omega)⟩
        have hnxt : (⟨((i.1 + 1) % 4 + b0.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
            ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [k]; omega)
        dsimp only [cyc']; rw [hnxt]; exact hC4_out k
      have hout_ne2 : ∀ i : Fin 4, i ≠ 2 →
          outN D (cyc' i) ∩ F = {cyc' ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩} := fun i hi2 => by
        rw [hFeq]
        have hset : outN D (cyc' i) ∩ insert y C4 = outN D (cyc' i) ∩ C4 := by
          ext z; simp only [mem_inter, mem_outN, mem_insert]
          constructor
          · rintro ⟨hiz, rfl | hzC⟩; exact absurd hiz (hno_y i hi2); exact ⟨hiz, hzC⟩
          · rintro ⟨hiz, hzC⟩; exact ⟨hiz, Or.inr hzC⟩
        rw [hset, hout_i i]
      have hout_2 : outN D (cyc' 2) ∩ F = {cyc' 3, y} := by
        rw [hFeq]
        have hset : outN D (cyc' 2) ∩ insert y C4 = insert y (outN D (cyc' 2) ∩ C4) := by
          ext z; simp only [mem_inter, mem_outN, mem_insert]
          constructor
          · rintro ⟨hiz, rfl | hzC⟩; exact Or.inl rfl; exact Or.inr ⟨hiz, hzC⟩
          · rintro (rfl | ⟨hiz, hzC⟩); exact ⟨hcyc'2.symm ▸ ha_y, Or.inl rfl⟩; exact ⟨hiz, Or.inr hzC⟩
        rw [hset, hout_i 2]
        ext z; simp only [mem_insert, mem_singleton]; tauto
      refine ⟨cyc', y, hinj', hImg'.symm ▸ hy_notC4, hImg'.symm ▸ hFeq, hcyc'D,
        hcyc'2.symm ▸ ha_y, hcyc'0.symm ▸ hy_b0, hy_out',
        hout_ne2 0 (by decide), hout_ne2 1 (by decide), hout_2, hout_ne2 3 (by decide)⟩

/-! ## Section 3: The `5`-Set Trap Theorem and `K_{4,5}`-Cycle Corollary -/

/-- Exterior out-neighborhood `N⁺(B) \ B`. -/
def extOutN (D : V → V → Prop) [DecidableRel D] (B : Finset V) : Finset V :=
  B.biUnion (outN D) \ B

/-- `5`-set trap family `T_5`: `|B| = 5`, `δ⁺(D[B]) ≥ 1`, and `|N⁺(B) \ B| ≤ 5`. -/
def IsTrap5 (D : V → V → Prop) [DecidableRel D] (B : Finset V) : Prop :=
  B.card = 5 ∧ (∀ w ∈ B, (outN D w ∩ B).Nonempty) ∧ (extOutN D B).card ≤ 5

/-- **5-Set Trap Lemma (`thm:r6-complete`(i), 100% Type-Free Proof!):**
Every `B ∈ T_5` with `E := N⁺(B) \ B` and `B₁ := {w ∈ B : d⁺_B(w) = 1}` satisfies:
1. `|E| = 5`,
2. `|B₁| ≥ 3` and `B₁ → E` is complete,
3. `e(E → B) = 0`,
4. `1 + |N⁺(E) \ E| ≤ |N₂⁺(w)|` for every `w ∈ B₁`,
5. `5 ≤ |N⁺(E) \ E|`,
6. `6 ≤ |N₂⁺(w)|` for every `w ∈ B` (`B ∩ V_bad = ∅`),
7. Either `E ∈ T_5`, or `6 ≤ |N⁺(E) \ E|` and `∀ w ∈ B₁, 7 ≤ |N₂⁺(w)|`. -/
lemma r6_trap5_struct {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {B : Finset V} (hB : IsTrap5 D B) :
    let E := extOutN D B
    let B1 := B.filter fun w => (outN D w ∩ B).card = 1
    E.card = 5 ∧
    3 ≤ B1.card ∧
    (∀ w ∈ B1, ∀ e ∈ E, D w e) ∧
    (∀ e ∈ E, ∀ w ∈ B, ¬ D e w) ∧
    (∀ w ∈ B1, 1 + (extOutN D E).card ≤ (secondOutN D w).card) ∧
    5 ≤ (extOutN D E).card ∧
    (∀ w ∈ B, 6 ≤ (secondOutN D w).card) ∧
    (IsTrap5 D E ∨ (6 ≤ (extOutN D E).card ∧ ∀ w ∈ B1, 7 ≤ (secondOutN D w).card)) := by
  intro E B1
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  obtain ⟨hB5, hBns, hEle5⟩ := hB
  have hBge2 : (B.filter fun w => 2 ≤ (outN D w ∩ B).card).card ≤ 2 :=
    (threeFree_card_five_noSink_props hf hB5 hBns).2.1
  have hB1_ge3 : 3 ≤ B1.card := by
    have hcov : B1 ∪ (B.filter fun w => 2 ≤ (outN D w ∩ B).card) = B := by
      ext w; simp only [mem_union, B1, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        have hpos := Finset.card_pos.mpr (hBns w hw)
        by_cases h1 : (outN D w ∩ B).card = 1
        · exact Or.inl ⟨hw, h1⟩
        · exact Or.inr ⟨hw, by omega⟩
    have hdj : Disjoint B1 (B.filter fun w => 2 ≤ (outN D w ∩ B).card) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc := congrArg Finset.card hcov
    rw [card_union_of_disjoint hdj, hB5] at hc; omega
  have hout_sdiff_sub : ∀ w ∈ B, outN D w \ B ⊆ E := fun w hw e he =>
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hw, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
  obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < B1.card)
  have hE_ge5 : 5 ≤ E.card := by
    have hsd := card_sdiff_add_card_inter (outN D w1) B
    rw [hreg w1, (mem_filter.mp hw1).2] at hsd
    have hle := card_le_card (hout_sdiff_sub w1 (mem_filter.mp hw1).1)
    omega
  have hE5 : E.card = 5 := by have hE_le5 : E.card ≤ 5 := hEle5; omega
  have hB1_allE : ∀ w ∈ B1, ∀ e ∈ E, D w e := fun w hw e he => by
    have hsd := card_sdiff_add_card_inter (outN D w) B
    rw [hreg w, (mem_filter.mp hw).2] at hsd
    have heq : outN D w \ B = E :=
      Finset.eq_of_subset_of_card_le (hout_sdiff_sub w (mem_filter.mp hw).1) (by omega)
    exact mem_outN.mp (mem_sdiff.mp (heq.symm ▸ he)).1
  have hno_EB : ∀ e ∈ E, ∀ w ∈ B, ¬ D e w := fun e he w hw hew => by
    by_cases hw1' : w ∈ B1
    · exact isQFree_asymm (le_refl 2) hf2 (hB1_allE w hw1' e he) hew
    · have hw_ge2 : 2 ≤ (outN D w ∩ B).card := by
        have hpos := Finset.card_pos.mpr (hBns w hw)
        have hne1 : (outN D w ∩ B).card ≠ 1 := fun h => hw1' (mem_filter.mpr ⟨hw, h⟩)
        omega
      have hex_z : ∃ z ∈ outN D w ∩ B, z ∈ B1 := by
        by_contra hall
        push Not at hall
        have hsub : outN D w ∩ B ⊆ (B.filter fun x => 2 ≤ (outN D x ∩ B).card).erase w := fun z hz => by
          have hzB := (mem_inter.mp hz).2
          have hzw : z ≠ w := fun h => by
            have h1 := mem_outN.mp (mem_inter.mp hz).1
            exact isQFree_irrefl (by omega) hf2 w (h ▸ h1)
          have hpos := Finset.card_pos.mpr (hBns z hzB)
          have hne1 : (outN D z ∩ B).card ≠ 1 := fun h => hall z hz (mem_filter.mpr ⟨hzB, h⟩)
          exact mem_erase.mpr ⟨hzw, mem_filter.mpr ⟨hzB, by omega⟩⟩
        have hw_mem : w ∈ B.filter fun x => 2 ≤ (outN D x ∩ B).card := mem_filter.mpr ⟨hw, hw_ge2⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem hw_mem] at hle; omega
      obtain ⟨z, hz, hz1⟩ := hex_z
      exact isQFree_no_tri hf hew (mem_outN.mp (mem_inter.mp hz).1) (hB1_allE z hz1 e he)
  have hB1_N2 : ∀ w ∈ B1, 1 + (extOutN D E).card ≤ (secondOutN D w).card := fun w hw => by
    have hwB : w ∈ B := (mem_filter.mp hw).1
    have hw1c : (outN D w ∩ B).card = 1 := (mem_filter.mp hw).2
    obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp hw1c
    have hw'm : w' ∈ outN D w ∩ B := hw' ▸ mem_singleton_self w'
    have hww' : D w w' := mem_outN.mp (mem_inter.mp hw'm).1
    have hw'B : w' ∈ B := (mem_inter.mp hw'm).2
    obtain ⟨w'', hw''⟩ := hBns w' hw'B
    have hw'w'' : D w' w'' := mem_outN.mp (mem_inter.mp hw'').1
    have hw''B : w'' ∈ B := (mem_inter.mp hw'').2
    have hw''_N2 : w'' ∈ secondOutN D w := by
      refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 hww' (h ▸ hw'w''), ?_, w', hww', hw'w''⟩
      intro hww''
      have hm : w'' ∈ outN D w ∩ B := mem_inter.mpr ⟨mem_outN.mpr hww'', hw''B⟩
      rw [hw', mem_singleton] at hm
      exact isQFree_irrefl (by omega) hf2 w' (hm ▸ hw'w'')
    have hFE_sub : extOutN D E ⊆ secondOutN D w := fun f hfE => by
      obtain ⟨hfU, hf_notE⟩ := mem_sdiff.mp hfE
      obtain ⟨e, heE, hef⟩ := mem_biUnion.mp hfU
      have hf_notB : f ∉ B := fun hfB => hno_EB e heE f hfB (mem_outN.mp hef)
      have hwe : D w e := hB1_allE w hw e heE
      refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hwB), ?_, e, hwe, mem_outN.mp hef⟩
      intro hwf
      have hf_inE : f ∈ E := hout_sdiff_sub w hwB (mem_sdiff.mpr ⟨mem_outN.mpr hwf, hf_notB⟩)
      exact hf_notE hf_inE
    have hw''_notFE : w'' ∉ extOutN D E := fun hm => by
      obtain ⟨e, heE, hew''⟩ := mem_biUnion.mp (mem_sdiff.mp hm).1
      exact hno_EB e heE w'' hw''B (mem_outN.mp hew'')
    have hsub : insert w'' (extOutN D E) ⊆ secondOutN D w :=
      insert_subset hw''_N2 hFE_sub
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hw''_notFE] at hle; omega
  have hFE_ge5 : 5 ≤ (extOutN D E).card := by
    by_cases hEsink : ∃ e0 ∈ E, outN D e0 ∩ E = ∅
    · obtain ⟨e0, he0E, he00⟩ := hEsink
      have hsub : outN D e0 ⊆ extOutN D E := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e0, he0E, hf0⟩, fun hfE => by
          have : f ∈ outN D e0 ∩ E := mem_inter.mpr ⟨hf0, hfE⟩
          rw [he00] at this; exact Finset.notMem_empty f this⟩
      have hle := card_le_card hsub; rw [hreg e0] at hle; omega
    · push Not at hEsink
      have hEge2 := (threeFree_card_five_noSink_props hf hE5 hEsink).2.1
      have hex_e1 : ∃ e1 ∈ E, (outN D e1 ∩ E).card = 1 := by
        by_contra hall
        push Not at hall
        have hsub : E ⊆ E.filter fun e => 2 ≤ (outN D e ∩ E).card := fun e he => by
          have hpos := Finset.card_pos.mpr (hEsink e he)
          exact mem_filter.mpr ⟨he, by have := hall e he; omega⟩
        have := card_le_card hsub; omega
      obtain ⟨e1, he1E, he1c⟩ := hex_e1
      have hsub : outN D e1 \ E ⊆ extOutN D E := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e1, he1E, (mem_sdiff.mp hf0).1⟩, (mem_sdiff.mp hf0).2⟩
      have hsd := card_sdiff_add_card_inter (outN D e1) E
      rw [hreg e1, he1c] at hsd
      have := card_le_card hsub; omega
  have hB_ge6 : ∀ w ∈ B, 6 ≤ (secondOutN D w).card := fun w hw => by
    by_cases hw1' : w ∈ B1
    · have := hB1_N2 w hw1'; omega
    · have hw_ge2 : 2 ≤ (outN D w ∩ B).card := by
        have hpos := Finset.card_pos.mpr (hBns w hw)
        have hne1 : (outN D w ∩ B).card ≠ 1 := fun h => hw1' (mem_filter.mpr ⟨hw, h⟩)
        omega
      let Ew := outN D w ∩ E
      have hEw_eq : outN D w \ B = Ew := by
        ext e; simp only [mem_sdiff, Ew, mem_inter]
        constructor
        · rintro ⟨hwe, heB⟩; exact ⟨hwe, hout_sdiff_sub w hw (mem_sdiff.mpr ⟨hwe, heB⟩)⟩
        · rintro ⟨hwe, heE⟩; exact ⟨hwe, (mem_sdiff.mp heE).2⟩
      have hsd := card_sdiff_add_card_inter (outN D w) B
      rw [hreg w, hEw_eq] at hsd
      have hEw_pos : 0 < Ew.card := by
        have hle4 : (outN D w ∩ B).card ≤ 4 := by
          have hsub : outN D w ∩ B ⊆ B.erase w := fun z hz =>
            mem_erase.mpr ⟨fun h => by
              have h1 := mem_outN.mp (mem_inter.mp hz).1
              exact isQFree_irrefl (by omega) hf2 w (h ▸ h1),
              (mem_inter.mp hz).2⟩
          have := card_le_card hsub; rw [card_erase_of_mem hw, hB5] at this; exact this
        omega
      by_cases hEw_sink : ∃ e0 ∈ Ew, outN D e0 ∩ Ew = ∅
      · obtain ⟨e0, he0, he00⟩ := hEw_sink
        have he0E : e0 ∈ E := (mem_inter.mp he0).2
        have hwe0 : D w e0 := mem_outN.mp (mem_inter.mp he0).1
        have hsub : outN D e0 ⊆ secondOutN D w := fun f hf0 => by
          have hf_notB : f ∉ B := fun hfB => hno_EB e0 he0E f hfB (mem_outN.mp hf0)
          refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hw), ?_, e0, hwe0, mem_outN.mp hf0⟩
          intro hwf
          have hfEw : f ∈ Ew := mem_inter.mpr ⟨mem_outN.mpr hwf, hout_sdiff_sub w hw (mem_sdiff.mpr ⟨mem_outN.mpr hwf, hf_notB⟩)⟩
          have : f ∈ outN D e0 ∩ Ew := mem_inter.mpr ⟨hf0, hfEw⟩
          rw [he00] at this; exact Finset.notMem_empty f this
        have := card_le_card hsub; rw [hreg e0] at this; exact this
      · push Not at hEw_sink
        have hEw_ge4 : 4 ≤ Ew.card := by
          by_contra hlt4
          obtain ⟨e0, he0, h0⟩ := threeFree_card_le_three_exists_sink hf (Finset.card_pos.mp hEw_pos) (by omega)
          exact Finset.not_nonempty_empty (h0 ▸ hEw_sink e0 he0)
        have hEw4 : Ew.card = 4 := by omega
        have hBw2 : (outN D w ∩ B).card = 2 := by omega
        -- `D[Ew]` has no sink on 4 vertices, so every `e0 ∈ Ew` has `d⁺_{Ew}(e0) = 1`!
        have heEw4 := threeFree_card_four_noSink_edges hf hEw4 hEw_sink
        obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < Ew.card)
        have he0_deg1 : (outN D e0 ∩ Ew).card = 1 := by
          have hge1 : ∀ e ∈ Ew, 1 ≤ (outN D e ∩ Ew).card := fun e he => Finset.card_pos.mpr (hEw_sink e he)
          have hsp := add_sum_erase Ew (fun e => (outN D e ∩ Ew).card) he0
          have hrest : 3 ≤ ∑ e ∈ Ew.erase e0, (outN D e ∩ Ew).card := by
            calc 3 = ∑ _e ∈ Ew.erase e0, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem he0, hEw4]
              _ ≤ ∑ e ∈ Ew.erase e0, (outN D e ∩ Ew).card := sum_le_sum fun e he => hge1 e (mem_erase.mp he).2
          have := hge1 e0 he0; omega
        have he0E : e0 ∈ E := (mem_inter.mp he0).2
        have hwe0 : D w e0 := mem_outN.mp (mem_inter.mp he0).1
        have hsub5 : outN D e0 \ Ew ⊆ secondOutN D w := fun f hf0 => by
          obtain ⟨hf0', hf_notEw⟩ := mem_sdiff.mp hf0
          have hf_notB : f ∉ B := fun hfB => hno_EB e0 he0E f hfB (mem_outN.mp hf0')
          refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hw), ?_, e0, hwe0, mem_outN.mp hf0'⟩
          intro hwf
          exact hf_notEw (mem_inter.mpr ⟨mem_outN.mpr hwf, hout_sdiff_sub w hw (mem_sdiff.mpr ⟨mem_outN.mpr hwf, hf_notB⟩)⟩)
        -- Also a sink `z*` of `outN D w ∩ B` (card 2) puts a vertex `b' ∈ B` into `secondOutN D w`!
        obtain ⟨zStar, hzStar, hzSink⟩ := threeFree_card_le_three_exists_sink hf
          (Finset.card_pos.mp (by omega : 0 < (outN D w ∩ B).card)) (by omega)
        obtain ⟨b', hb'⟩ := hBns zStar (mem_inter.mp hzStar).2
        have hb'B : b' ∈ B := (mem_inter.mp hb').2
        have hb'_N2 : b' ∈ secondOutN D w := by
          refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hzStar).1)
            (h ▸ mem_outN.mp (mem_inter.mp hb').1), ?_, zStar, mem_outN.mp (mem_inter.mp hzStar).1, mem_outN.mp (mem_inter.mp hb').1⟩
          intro hwb'
          have : b' ∈ outN D zStar ∩ (outN D w ∩ B) :=
            mem_inter.mpr ⟨(mem_inter.mp hb').1, mem_inter.mpr ⟨mem_outN.mpr hwb', hb'B⟩⟩
          rw [hzSink] at this; exact Finset.notMem_empty b' this
        have hb'_not5 : b' ∉ outN D e0 \ Ew := fun hm =>
          hno_EB e0 he0E b' hb'B (mem_outN.mp (mem_sdiff.mp hm).1)
        have hsub6 : insert b' (outN D e0 \ Ew) ⊆ secondOutN D w := insert_subset hb'_N2 hsub5
        have hsd0 := card_sdiff_add_card_inter (outN D e0) Ew
        rw [hreg e0, he0_deg1] at hsd0
        have hle := card_le_card hsub6
        rw [card_insert_of_notMem hb'_not5] at hle; omega
  have hdich : IsTrap5 D E ∨ (6 ≤ (extOutN D E).card ∧ ∀ w ∈ B1, 7 ≤ (secondOutN D w).card) := by
    by_cases hFE5 : (extOutN D E).card ≤ 5
    · left
      refine ⟨hE5, fun e he => ?_, hFE5⟩
      by_contra h0
      have hsub : outN D e ⊆ extOutN D E := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e, he, hf0⟩, fun hfE =>
          h0 ⟨f, mem_inter.mpr ⟨hf0, hfE⟩⟩⟩
      have := card_le_card hsub; rw [hreg e] at this; omega
    · right
      exact ⟨by omega, fun w hw => by have := hB1_N2 w hw; omega⟩
  exact ⟨hE5, hB1_ge3, hB1_allE, hno_EB, hB1_N2, hFE_ge5, hB_ge6, hdich⟩

/-- **Reusable `K_{4,5}` `4`-Cycle Floor (Parameterised by `μ ≤ 1`!):**
If every `B ∈ T_5` satisfies `∑_B d* ≥ 5 * μ` (for some `μ ≤ 1`), then EVERY `4`-vertex
no-sink finset `C4'` (a chordless `4`-cycle) with `|N⁺(C4') \ C4'| ≤ 5` satisfies
`d*(x) ≥ μ` for all `x ∈ C4'`. -/
lemma r6_k45_cycle_ge_mu {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {μ : ℝ} (hμ : μ ≤ 1)
    (hT5 : ∀ B : Finset V, IsTrap5 D B → 5 * μ ≤ ∑ w ∈ B, dStarR6 D w)
    {C4 : Finset V} (hC4 : C4.card = 4)
    (hns : ∀ x ∈ C4, (outN D x ∩ C4).Nonempty)
    (hE_le : (extOutN D C4).card ≤ 5) :
    ∀ x ∈ C4, μ ≤ dStarR6 D x := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  let E := extOutN D C4
  have hsum4 := threeFree_card_four_noSink_edges hf hC4 hns
  have hdeg1 : ∀ x ∈ C4, (outN D x ∩ C4).card = 1 := fun x hx => by
    have hge1 : ∀ z ∈ C4, 1 ≤ (outN D z ∩ C4).card := fun z hz => Finset.card_pos.mpr (hns z hz)
    have hsp := add_sum_erase C4 (fun z => (outN D z ∩ C4).card) hx
    have hrest : 3 ≤ ∑ z ∈ C4.erase x, (outN D z ∩ C4).card := by
      calc 3 = ∑ _z ∈ C4.erase x, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hx, hC4]
        _ ≤ ∑ z ∈ C4.erase x, (outN D z ∩ C4).card := sum_le_sum fun z hz => hge1 z (mem_erase.mp hz).2
    have := hge1 x hx; omega
  have hout_sdiff_sub : ∀ x ∈ C4, outN D x \ C4 ⊆ E := fun x hx e he =>
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < C4.card)
  have hE5 : E.card = 5 := by
    have hsd := card_sdiff_add_card_inter (outN D x0) C4
    rw [hreg x0, hdeg1 x0 hx0] at hsd
    have := card_le_card (hout_sdiff_sub x0 hx0)
    have hE_le5 : E.card ≤ 5 := hE_le; omega
  have hout_eq_E : ∀ x ∈ C4, outN D x \ C4 = E := fun x hx => by
    have hsd := card_sdiff_add_card_inter (outN D x) C4
    rw [hreg x, hdeg1 x hx] at hsd
    exact Finset.eq_of_subset_of_card_le (hout_sdiff_sub x hx) (by omega)
  have hno_EC : ∀ e ∈ E, ∀ x ∈ C4, ¬ D e x := fun e he x hx hex => by
    have hxe : D x e := mem_outN.mp (mem_sdiff.mp ((hout_eq_E x hx).symm ▸ he)).1
    exact isQFree_asymm (le_refl 2) hf2 hxe hex
  have hC4_N2 : ∀ x ∈ C4, 1 + (extOutN D E).card ≤ (secondOutN D x).card := fun x hx => by
    obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp (hdeg1 x hx)
    have hx'm : x' ∈ outN D x ∩ C4 := hx' ▸ mem_singleton_self x'
    obtain ⟨x'', hx''⟩ := hns x' (mem_inter.mp hx'm).2
    have hx''C : x'' ∈ C4 := (mem_inter.mp hx'').2
    have hx''_N2 : x'' ∈ secondOutN D x := by
      refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hx'm).1)
        (h ▸ mem_outN.mp (mem_inter.mp hx'').1), ?_, x', mem_outN.mp (mem_inter.mp hx'm).1, mem_outN.mp (mem_inter.mp hx'').1⟩
      intro hxx''
      have hm : x'' ∈ outN D x ∩ C4 := mem_inter.mpr ⟨mem_outN.mpr hxx'', hx''C⟩
      rw [hx', mem_singleton] at hm
      have h1 := mem_outN.mp (mem_inter.mp hx'').1
      exact isQFree_irrefl (by omega) hf2 x' (hm ▸ h1)
    have hFE_sub : extOutN D E ⊆ secondOutN D x := fun f hfE => by
      obtain ⟨hfU, hf_notE⟩ := mem_sdiff.mp hfE
      obtain ⟨e, heE, hef⟩ := mem_biUnion.mp hfU
      have hf_notC : f ∉ C4 := fun hfC => hno_EC e heE f hfC (mem_outN.mp hef)
      have hxe : D x e := mem_outN.mp (mem_sdiff.mp ((hout_eq_E x hx).symm ▸ heE)).1
      refine mem_secondOutN.mpr ⟨fun h => hf_notC (h ▸ hx), ?_, e, hxe, mem_outN.mp hef⟩
      intro hxf
      exact hf_notE (hout_sdiff_sub x hx (mem_sdiff.mpr ⟨mem_outN.mpr hxf, hf_notC⟩))
    have hx''_notFE : x'' ∉ extOutN D E := fun hm => by
      obtain ⟨e, heE, hex''⟩ := mem_biUnion.mp (mem_sdiff.mp hm).1
      exact hno_EC e heE x'' hx''C (mem_outN.mp hex'')
    have hle := card_le_card (insert_subset hx''_N2 hFE_sub)
    rw [card_insert_of_notMem hx''_notFE] at hle; omega
  have hFE_ge5 : 5 ≤ (extOutN D E).card := by
    by_cases hEsink : ∃ e0 ∈ E, outN D e0 ∩ E = ∅
    · obtain ⟨e0, he0E, he00⟩ := hEsink
      have hsub : outN D e0 ⊆ extOutN D E := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e0, he0E, hf0⟩, fun hfE => by
          have : f ∈ outN D e0 ∩ E := mem_inter.mpr ⟨hf0, hfE⟩
          rw [he00] at this; exact Finset.notMem_empty f this⟩
      have := card_le_card hsub; rw [hreg e0] at this; omega
    · push Not at hEsink
      have hEge2 := (threeFree_card_five_noSink_props hf hE5 hEsink).2.1
      have hex_e1 : ∃ e1 ∈ E, (outN D e1 ∩ E).card = 1 := by
        by_contra hall; push Not at hall
        have hsub : E ⊆ E.filter fun e => 2 ≤ (outN D e ∩ E).card := fun e he =>
          mem_filter.mpr ⟨he, by have := Finset.card_pos.mpr (hEsink e he); have := hall e he; omega⟩
        have := card_le_card hsub; omega
      obtain ⟨e1, he1E, he1c⟩ := hex_e1
      have hsub : outN D e1 \ E ⊆ extOutN D E := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e1, he1E, (mem_sdiff.mp hf0).1⟩, (mem_sdiff.mp hf0).2⟩
      have hsd := card_sdiff_add_card_inter (outN D e1) E
      rw [hreg e1, he1c] at hsd
      have := card_le_card hsub; omega
  have hC4_nobad : ∀ x ∈ C4, (secondOutN D x).card ≠ 5 := fun x hx => by
    have := hC4_N2 x hx; omega
  by_cases hE_trap : IsTrap5 D E
  · have hsumE := hT5 E hE_trap
    have hge := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < C4.card))
      hns hC4_nobad (c := (5 / 6 : ℝ) * μ) (by linarith) fun x hx => by
        rw [hout_eq_E x hx]
        have h6 : (6 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by
          have := hC4_N2 x hx; exact_mod_cast (by omega : 6 ≤ (secondOutN D x).card)
        linarith
    intro x hx; have := hge x hx; linarith
  · have hFE6 : 6 ≤ (extOutN D E).card := by
      by_contra hlt
      apply hE_trap
      refine ⟨hE5, fun e he => ?_, by omega⟩
      by_contra h0
      have hsub : outN D e ⊆ extOutN D E := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e, he, hf0⟩, fun hfE => h0 ⟨f, mem_inter.mpr ⟨hf0, hfE⟩⟩⟩
      have := card_le_card hsub; rw [hreg e] at this; omega
    have hge := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < C4.card))
      hns hC4_nobad (c := (1 : ℝ)) (by norm_num) fun x hx => by
        have h7 : (7 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by
          have := hC4_N2 x hx; exact_mod_cast (by omega : 7 ≤ (secondOutN D x).card)
        have hsum_nn : 0 ≤ ∑ w ∈ outN D x \ C4, dStarR6 D w :=
          sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
        linarith
    intro x hx; have := hge x hx; linarith

/-- **FLAGSHIP `5`-Set Trap Potential Floor (`thm:r6-complete`(ii), with `M = 6` `d*`!):**
Every `5`-set trap `B ∈ T_5` satisfies `∑_{w ∈ B} d*(w) ≥ 5`! -/
theorem r6_trap5_potential_floor {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) :
    ∀ B : Finset V, IsTrap5 D B → (5 : ℝ) ≤ ∑ w ∈ B, dStarR6 D w := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  by_contra hfail
  push Not at hfail
  obtain ⟨B0, hB0_trap, hB0_lt⟩ := hfail
  let T5 : Finset (Finset V) := Finset.univ.powerset.filter fun B => IsTrap5 D B
  have hB0_mem : B0 ∈ T5 := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ B0), hB0_trap⟩
  obtain ⟨Bmin, hBmin_mem, hBmin_le⟩ := T5.exists_min_image (fun B => ∑ w ∈ B, dStarR6 D w) ⟨B0, hB0_mem⟩
  let μ : ℝ := (∑ w ∈ Bmin, dStarR6 D w) / 5
  have hμ_lt : μ < 1 := by
    have hle := hBmin_le B0 hB0_mem
    dsimp only [μ]; linarith
  have hT5_ge : ∀ B : Finset V, IsTrap5 D B → 5 * μ ≤ ∑ w ∈ B, dStarR6 D w := fun B hB => by
    have hle := hBmin_le B (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ B), hB⟩)
    dsimp only [μ]; linarith
  let Mset : Finset (Finset V) := T5.filter fun B => ∑ w ∈ B, dStarR6 D w = 5 * μ
  have hBmin_M : Bmin ∈ Mset := mem_filter.mpr ⟨hBmin_mem, by dsimp only [μ]; ring⟩
  -- **Key Step:** For EVERY `B ∈ Mset`, its exterior `E := extOutN D B` ALSO belongs to `Mset`!
  have hM_step : ∀ B ∈ Mset, extOutN D B ∈ Mset := by
    intro B hBM
    have hB_trap : IsTrap5 D B := (mem_filter.mp (mem_filter.mp hBM).1).2
    have hB_sum : ∑ w ∈ B, dStarR6 D w = 5 * μ := (mem_filter.mp hBM).2
    have hB_lt6 : ∀ w ∈ B, dStarR6 D w < 6 := fun w hw => by
      have hle := single_le_sum (fun x _ => dStarR6_nonneg hf hreg x) hw
      linarith
    obtain ⟨hE5, hB1_ge3, hB1_allE, hno_EB, hB1_N2, _, hB_ge6, hdich⟩ := r6_trap5_struct hf hreg hB_trap
    let E := extOutN D B
    let B1 := B.filter fun w => (outN D w ∩ B).card = 1
    have hB_nobad : ∀ w ∈ B, (secondOutN D w).card ≠ 5 := fun w hw => by
      have := hB_ge6 w hw; omega
    have hout_sdiff_sub : ∀ w ∈ B, outN D w \ B ⊆ E := fun w hw e he =>
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hw, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
    have hout_B1_eq : ∀ w ∈ B1, outN D w \ B = E := fun w hw => by
      have hsd := card_sdiff_add_card_inter (outN D w) B
      rw [hreg w, (mem_filter.mp hw).2] at hsd
      exact Finset.eq_of_subset_of_card_le (hout_sdiff_sub w (mem_filter.mp hw).1) (by dsimp only [E]; omega)
    rcases hdich with hE_trap | ⟨_, hB1_Tplus⟩
    · -- **CASE II (`E ∈ T_5`):**
      obtain ⟨hF5, hE1_ge3, hE1_allF, hno_FE, _, _, hE_ge6, _⟩ := r6_trap5_struct hf hreg hE_trap
      let F := extOutN D E
      let E1 := E.filter fun e => (outN D e ∩ E).card = 1
      have hE_sum_ge : 5 * μ ≤ ∑ e ∈ E, dStarR6 D e := hT5_ge E hE_trap
      -- Helper: any `w ∈ B` with `d⁺_B(w) = 2` hits `E_1`, putting `F ∪ {e_0, b'} ⊆ N₂⁺(w)` (`|N₂⁺(w)| ≥ 7`), so `d*(w) ≥ 1`!
      have hdeg2_Tplus : ∀ w ∈ B, (outN D w ∩ B).card = 2 → 7 ≤ (secondOutN D w).card := fun w hw hdw2 => by
        let Ew := outN D w ∩ E
        have hEw_eq : outN D w \ B = Ew := by
          ext e; simp only [mem_sdiff, Ew, mem_inter]
          constructor
          · rintro ⟨hwe, heB⟩; exact ⟨hwe, hout_sdiff_sub w hw (mem_sdiff.mpr ⟨hwe, heB⟩)⟩
          · rintro ⟨hwe, heE⟩; exact ⟨hwe, (mem_sdiff.mp heE).2⟩
        have hEw4 : Ew.card = 4 := by
          have hsd := card_sdiff_add_card_inter (outN D w) B
          rw [hreg w, hdw2, hEw_eq] at hsd; omega
        -- `Ew ∩ E1` is nonempty since `|Ew| = 4, |E1| ≥ 3, |E| = 5`!
        have hEwE1_ne : (Ew ∩ E1).Nonempty := by
          have hu := card_union_add_card_inter Ew E1
          have hsub : Ew ∪ E1 ⊆ E := union_subset inter_subset_right (filter_subset _ _)
          have hle := card_le_card hsub
          have hE5' : E.card = 5 := hE5
          have hE1_ge3' : 3 ≤ E1.card := hE1_ge3
          exact Finset.card_pos.mp (by omega)
        obtain ⟨e1, he1⟩ := hEwE1_ne
        have he1E1 : e1 ∈ E1 := (mem_inter.mp he1).2
        have hwe1 : D w e1 := mem_outN.mp (mem_inter.mp (mem_inter.mp he1).1).1
        -- `F ⊆ secondOutN D w` (size 5, disjoint from `B ∪ E`)!
        have hF_sub_N2 : F ⊆ secondOutN D w := fun f hfF => by
          have hf_notE : f ∉ E := (mem_sdiff.mp hfF).2
          obtain ⟨e', he'E, he'f⟩ := mem_biUnion.mp (mem_sdiff.mp hfF).1
          have hf_notB : f ∉ B := fun hfB => hno_EB e' he'E f hfB (mem_outN.mp he'f)
          have he1f : D e1 f := hE1_allF e1 he1E1 f hfF
          refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hw), ?_, e1, hwe1, he1f⟩
          intro hwf
          exact hf_notE (hout_sdiff_sub w hw (mem_sdiff.mpr ⟨mem_outN.mpr hwf, hf_notB⟩))
        -- Unique missed `e0 ∈ E \ Ew` lies in `secondOutN D w ∩ E`!
        have hE_sdiff : (E \ Ew).card = 1 := by
          rw [card_sdiff_of_subset inter_subset_right, hE5, hEw4]
        obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hE_sdiff
        have he0E : e0 ∈ E := (mem_sdiff.mp (he0_eq ▸ mem_singleton_self e0)).1
        have he0_notEw : e0 ∉ Ew := (mem_sdiff.mp (he0_eq ▸ mem_singleton_self e0)).2
        -- `outN D w ∩ B` hits `B1` since `|B \ B1| ≤ 2` and `w ∉ B1`!
        have hBge2_le := (threeFree_card_five_noSink_props hf hB_trap.1 hB_trap.2.1).2.1
        have hex_z : ∃ z ∈ outN D w ∩ B, z ∈ B1 := by
          by_contra hall; push Not at hall
          have hsub : outN D w ∩ B ⊆ (B.filter fun x => 2 ≤ (outN D x ∩ B).card).erase w := fun z hz => by
            have hzB := (mem_inter.mp hz).2
            have hzw : z ≠ w := fun h => by
              have h1 := mem_outN.mp (mem_inter.mp hz).1
              exact isQFree_irrefl (by omega) hf2 w (h ▸ h1)
            have hpos := Finset.card_pos.mpr (hB_trap.2.1 z hzB)
            have hne1 : (outN D z ∩ B).card ≠ 1 := fun h => hall z hz (mem_filter.mpr ⟨hzB, h⟩)
            exact mem_erase.mpr ⟨hzw, mem_filter.mpr ⟨hzB, by omega⟩⟩
          have hw_mem : w ∈ B.filter fun x => 2 ≤ (outN D x ∩ B).card := mem_filter.mpr ⟨hw, by omega⟩
          have := card_le_card hsub; rw [card_erase_of_mem hw_mem] at this; omega
        obtain ⟨z1, hz1, hz1B1⟩ := hex_z
        have he0_N2 : e0 ∈ secondOutN D w := by
          refine mem_secondOutN.mpr ⟨fun h => (mem_sdiff.mp he0E).2 (h ▸ hw), ?_, z1,
            mem_outN.mp (mem_inter.mp hz1).1, hB1_allE z1 hz1B1 e0 he0E⟩
          intro hwe0; exact he0_notEw (mem_inter.mpr ⟨mem_outN.mpr hwe0, he0E⟩)
        -- Sink `z*` of `outN D w ∩ B` (card 2) puts `b' ∈ B` into `secondOutN D w`!
        obtain ⟨zStar, hzStar, hzSink⟩ := threeFree_card_le_three_exists_sink hf
          (Finset.card_pos.mp (by omega : 0 < (outN D w ∩ B).card)) (by omega)
        obtain ⟨b', hb'⟩ := hB_trap.2.1 zStar (mem_inter.mp hzStar).2
        have hb'B : b' ∈ B := (mem_inter.mp hb').2
        have hb'_N2 : b' ∈ secondOutN D w := by
          refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hzStar).1)
            (h ▸ mem_outN.mp (mem_inter.mp hb').1), ?_, zStar, mem_outN.mp (mem_inter.mp hzStar).1, mem_outN.mp (mem_inter.mp hb').1⟩
          intro hwb'
          have : b' ∈ outN D zStar ∩ (outN D w ∩ B) :=
            mem_inter.mpr ⟨(mem_inter.mp hb').1, mem_inter.mpr ⟨mem_outN.mpr hwb', hb'B⟩⟩
          rw [hzSink] at this; exact Finset.notMem_empty b' this
        have he0_notF : e0 ∉ F := fun h => (mem_sdiff.mp h).2 he0E
        have hb'_notF : b' ∉ F := fun h => by
          obtain ⟨e', he'E, he'b'⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
          exact hno_EB e' he'E b' hb'B (mem_outN.mp he'b')
        have hb'_ne_e0 : b' ≠ e0 := fun h => (mem_sdiff.mp he0E).2 (h ▸ hb'B)
        have hsub7 : insert b' (insert e0 F) ⊆ secondOutN D w :=
          insert_subset hb'_N2 (insert_subset he0_N2 hF_sub_N2)
        have hle := card_le_card hsub7
        rw [card_insert_of_notMem (by simp [hb'_ne_e0, hb'_notF]), card_insert_of_notMem he0_notF, hF5] at hle
        exact hle
      -- Now classify `B` into Type B1 / Type B2 / Type B3!
      rcases threeFree_card_five_noSink_classify hf hB_trap.1 hB_trap.2.1 with hB1_type | hB2_type | hB3_type
      · -- **Case II, Type B1 (`C4 ⊔ {y}`, source `y`):**
        obtain ⟨cyc, y, hinj, hy_notC4, hBeq, hcycD, hcycOut, _, hy_outC⟩ := hB1_type
        let C4 := univ.image cyc
        have hC4_card : C4.card = 4 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        have hC4_sub : C4 ⊆ B := fun z hz => hBeq.symm ▸ mem_insert_of_mem hz
        have hC4_B1 : ∀ x ∈ C4, x ∈ B1 := fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          exact mem_filter.mpr ⟨hC4_sub hx, by rw [hcycOut i, card_singleton]⟩
        have hC4_ns : ∀ x ∈ C4, (outN D x ∩ C4).Nonempty := fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          exact ⟨cyc ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩,
            mem_inter.mpr ⟨mem_outN.mpr (hcycD i), mem_image_of_mem cyc (mem_univ _)⟩⟩
        have hC4_sdiff : ∀ x ∈ C4, outN D x \ C4 = E := fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          have h1 : outN D (cyc i) ∩ C4 = outN D (cyc i) ∩ B := by
            rw [hcycOut i]; ext z; simp only [mem_inter, mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩
              have hzB : z ∈ B := hC4_sub h2
              have : z ∈ outN D (cyc i) ∩ B := mem_inter.mpr ⟨h1, hzB⟩
              rwa [hcycOut i, mem_singleton] at this
            · rintro rfl; exact ⟨mem_outN.mpr (hcycD i), mem_image_of_mem cyc (mem_univ _)⟩
          have hsdC : outN D (cyc i) \ C4 = outN D (cyc i) \ B := by
            ext z; simp only [mem_sdiff]
            constructor
            · rintro ⟨h1', h2⟩; refine ⟨h1', fun hzB => h2 ?_⟩
              have : z ∈ outN D (cyc i) ∩ B := mem_inter.mpr ⟨h1', hzB⟩
              rw [← h1] at this; exact (mem_inter.mp this).2
            · rintro ⟨h1', h2⟩; exact ⟨h1', fun hzC => h2 (hC4_sub hzC)⟩
          rw [hsdC, hout_B1_eq (cyc i) (hC4_B1 (cyc i) hx)]
        have hE_le30 : (∑ e ∈ E, dStarR6 D e) / 6 ≤ 5 := by
          have hle : ∑ e ∈ E, dStarR6 D e ≤ 30 := by
            calc ∑ e ∈ E, dStarR6 D e ≤ ∑ _e ∈ E, (6 : ℝ) := sum_le_sum fun e _ => dStarR6_le_six hf hreg e
              _ = 30 := by rw [sum_const, nsmul_eq_mul, hE5]; norm_num
          linarith
        have hC4_ge : ∀ x ∈ C4, (∑ e ∈ E, dStarR6 D e) / 5 ≤ dStarR6 D x := fun x hx => by
          have h := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < C4.card))
            hC4_ns (fun z hz => hB_nobad z (hC4_sub hz)) (c := (∑ e ∈ E, dStarR6 D e) / 6) hE_le30
            fun z hz => by
              rw [hC4_sdiff z hz]
              have h6 : (6 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hB_ge6 z (hC4_sub hz)
              linarith
          have hx' := h x hx; linarith
        have hyB : y ∈ B := hBeq.symm ▸ mem_insert_self y C4
        let Sy := outN D y ∩ C4
        have hSy_eq : outN D y ∩ B = Sy := by
          ext z; simp only [mem_inter, Sy, hBeq, mem_insert]
          constructor
          · rintro ⟨hyz, hzy | hzC⟩
            · have hyz' : D y z := mem_outN.mp hyz
              exact absurd (hzy ▸ hyz') (isQFree_irrefl (by omega) hf2 y)
            · exact ⟨hyz, hzC⟩
          · rintro ⟨hyz, hzC⟩; exact ⟨hyz, Or.inr hzC⟩
        have hk_ge1 : 1 ≤ Sy.card := Finset.card_pos.mpr hy_outC
        have hk_le4 : Sy.card ≤ 4 := (card_le_card inter_subset_right).trans hC4_card.le
        by_cases hk1 : Sy.card = 1
        · -- `k = 1`: `y ∈ B1`, so `y → E` is complete too, forcing `∑_E d* = 5 * μ` (`E ∈ Mset`)!
          have hyB1 : y ∈ B1 := mem_filter.mpr ⟨hyB, by rw [hSy_eq, hk1]⟩
          obtain ⟨b0, hb0⟩ := hy_outC
          have hy_ge : (∑ e ∈ E, dStarR6 D e) / 5 ≤ dStarR6 D y := by
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad y hyB) (hB_lt6 y hyB)
            have hsp := (sum_inter_add_sum_sdiff (outN D y) B (dStarR6 D)).symm
            have h6 : (6 : ℝ) ≤ ((secondOutN D y).card : ℝ) := by exact_mod_cast hB_ge6 y hyB
            have hb0_le : dStarR6 D b0 ≤ ∑ w ∈ outN D y ∩ B, dStarR6 D w :=
              single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) (hSy_eq.symm ▸ hb0)
            have hb0_ge := hC4_ge b0 (mem_inter.mp hb0).2
            rw [hout_B1_eq y hyB1] at hsp
            linarith
          have hsum_ge : ∑ e ∈ E, dStarR6 D e ≤ ∑ w ∈ B, dStarR6 D w := by
            rw [hBeq, sum_insert hy_notC4]
            have hC4_sum : 4 * ((∑ e ∈ E, dStarR6 D e) / 5) ≤ ∑ x ∈ C4, dStarR6 D x := by
              calc 4 * ((∑ e ∈ E, dStarR6 D e) / 5) = ∑ _x ∈ C4, ((∑ e ∈ E, dStarR6 D e) / 5) := by
                    rw [sum_const, nsmul_eq_mul, hC4_card]; norm_num
                _ ≤ ∑ x ∈ C4, dStarR6 D x := sum_le_sum hC4_ge
            linarith
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ E), hE_trap⟩, ?_⟩
          linarith
        · -- `k ∈ {2, 3, 4}`: show `7 ≤ |N₂⁺(y)|`, contradicting `∑_B d* = 5 * μ`!
          exfalso
          let Ey := outN D y ∩ E
          have hEy_eq : outN D y \ B = Ey := by
            ext e; simp only [mem_sdiff, Ey, mem_inter]
            constructor
            · rintro ⟨hye, heB⟩; exact ⟨hye, hout_sdiff_sub y hyB (mem_sdiff.mpr ⟨hye, heB⟩)⟩
            · rintro ⟨hye, heE⟩; exact ⟨hye, (mem_sdiff.mp heE).2⟩
          have hEy_card : Ey.card = 6 - Sy.card := by
            have hsd := card_sdiff_add_card_inter (outN D y) B
            rw [hreg y, hSy_eq, hEy_eq] at hsd; omega
          obtain ⟨b0, hb0⟩ := hy_outC
          have hE_sdiff_N2 : E \ Ey ⊆ secondOutN D y := fun e he => by
            obtain ⟨heE, he_notEy⟩ := mem_sdiff.mp he
            refine mem_secondOutN.mpr ⟨fun h => (mem_sdiff.mp heE).2 (h ▸ hyB), ?_, b0,
              mem_outN.mp (mem_inter.mp hb0).1, hB1_allE b0 (hC4_B1 b0 (mem_inter.mp hb0).2) e heE⟩
            intro hye; exact he_notEy (mem_inter.mpr ⟨mem_outN.mpr hye, heE⟩)
          have hE_sdiff_card : (E \ Ey).card = Sy.card - 1 := by
            rw [card_sdiff_of_subset inter_subset_right, hE5, hEy_card]; omega
          have hy_Tplus : 7 ≤ (secondOutN D y).card := by
            by_cases hhit : (Ey ∩ E1).Nonempty
            · obtain ⟨e1, he1⟩ := hhit
              have hF_sub : F ⊆ secondOutN D y := fun f hfF => by
                have hf_notE : f ∉ E := (mem_sdiff.mp hfF).2
                obtain ⟨e', he'E, he'f⟩ := mem_biUnion.mp (mem_sdiff.mp hfF).1
                have hf_notB : f ∉ B := fun hfB => hno_EB e' he'E f hfB (mem_outN.mp he'f)
                refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hyB), ?_, e1,
                  mem_outN.mp (mem_inter.mp (mem_inter.mp he1).1).1, hE1_allF e1 (mem_inter.mp he1).2 f hfF⟩
                intro hyf; exact hf_notE (hout_sdiff_sub y hyB (mem_sdiff.mpr ⟨mem_outN.mpr hyf, hf_notB⟩))
              have hdj : Disjoint (E \ Ey) F := by
                rw [Finset.disjoint_left]; intro z hz1 hz2
                exact (mem_sdiff.mp hz2).2 (mem_sdiff.mp hz1).1
              by_cases hk4 : Sy.card = 4
              · have hle := card_le_card (union_subset hE_sdiff_N2 hF_sub)
                rw [card_union_of_disjoint hdj, hE_sdiff_card, hF5] at hle; omega
              · -- `k ∈ {2, 3}`: `C4 \ Sy` is nonempty and `C4` is a 4-cycle, so some `cyc i ∈ Sy` has `cyc (i+1) ∉ Sy`!
                have hex_b : ∃ i : Fin 4, cyc i ∈ Sy ∧ cyc ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ ∉ Sy := by
                  by_contra hall; push Not at hall
                  obtain ⟨i0, _, rfl⟩ := mem_image.mp (mem_inter.mp hb0).2
                  have hwalk : ∀ m : ℕ, cyc ⟨(i0.1 + m) % 4, Nat.mod_lt _ (by omega)⟩ ∈ Sy := by
                    intro m; induction m with
                    | zero =>
                        have h0 : (⟨(i0.1 + 0) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i0 :=
                          Fin.ext (by dsimp only; omega)
                        rw [h0]; exact hb0
                    | succ m ih =>
                        have h1 := hall ⟨(i0.1 + m) % 4, Nat.mod_lt _ (by omega)⟩ ih
                        have heq : (⟨((i0.1 + m) % 4 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
                            ⟨(i0.1 + (m + 1)) % 4, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
                        rwa [heq] at h1
                  have hC4_sub_Sy : C4 ⊆ Sy := fun z hz => by
                    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
                    have hm := hwalk ((j.1 + 4 - i0.1) % 4)
                    have heq : (⟨(i0.1 + (j.1 + 4 - i0.1) % 4) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = j :=
                      Fin.ext (by dsimp only; omega)
                    rwa [heq] at hm
                  have := card_le_card hC4_sub_Sy; omega
                obtain ⟨i0, hi0S, hi1_notS⟩ := hex_b
                let b1 := cyc ⟨(i0.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
                have hb1C : b1 ∈ C4 := mem_image_of_mem cyc (mem_univ _)
                have hb1_N2 : b1 ∈ secondOutN D y := by
                  refine mem_secondOutN.mpr ⟨fun h => hy_notC4 (h ▸ hb1C), ?_, cyc i0,
                    mem_outN.mp (mem_inter.mp hi0S).1, hcycD i0⟩
                  intro hyb1; exact hi1_notS (mem_inter.mpr ⟨mem_outN.mpr hyb1, hb1C⟩)
                have hb1_notU : b1 ∉ (E \ Ey) ∪ F := fun hm => by
                  rcases mem_union.mp hm with h1 | h2
                  · exact (mem_sdiff.mp (mem_sdiff.mp h1).1).2 (hC4_sub hb1C)
                  · obtain ⟨e', he'E, he'b⟩ := mem_biUnion.mp (mem_sdiff.mp h2).1
                    exact hno_EB e' he'E b1 (hC4_sub hb1C) (mem_outN.mp he'b)
                have hle := card_le_card (insert_subset hb1_N2 (union_subset hE_sdiff_N2 hF_sub))
                rw [card_insert_of_notMem hb1_notU, card_union_of_disjoint hdj, hE_sdiff_card, hF5] at hle
                omega
            · -- `Ey ∩ E1 = ∅`: forces `|Ey| = 2` (`k = 4`), `Ey = E \ E1`, so `E` is Type B3 2-chord and every `e ∈ Ey` has `d⁺_E(e) = 2`!
              rw [Finset.not_nonempty_iff_eq_empty] at hhit
              have hdj : Disjoint Ey E1 := Finset.disjoint_iff_inter_eq_empty.mpr hhit
              have hle_u := card_le_card (union_subset inter_subset_right (filter_subset _ _) : Ey ∪ E1 ⊆ E)
              rw [card_union_of_disjoint hdj, hE5] at hle_u
              have hE1_3ge : 3 ≤ E1.card := hE1_ge3
              have hEy2 : Ey.card = 2 := by omega
              have hk4 : Sy.card = 4 := by omega
              have hE1_3 : E1.card = 3 := by omega
              obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < Ey.card)
              have he0E : e0 ∈ E := (mem_inter.mp he0).2
              -- Since `|E1| = 3`, `E` has `2` vertices of `d⁺_E ≥ 2`, so by `threeFree_card_five_noSink_classify`, `d⁺_E(e0) = 2`!
              have he0_deg2 : (outN D e0 ∩ E).card = 2 := by
                rcases threeFree_card_five_noSink_classify hf hE5 hE_trap.2.1 with h1 | h2 | h3
                · exfalso
                  obtain ⟨ecyc, ey, heinj, hey_notC, hEeq, _, heOut, _, _⟩ := h1
                  change E = insert ey (univ.image ecyc) at hEeq
                  have hsub : univ.image ecyc ⊆ E1 := fun z hz => by
                    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
                    exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_of_mem hz, by rw [heOut i, card_singleton]⟩
                  have := card_le_card hsub; rw [card_image_of_injective _ heinj, card_univ, Fintype.card_fin] at this; omega
                · exfalso
                  obtain ⟨ecyc, ey, heinj, hey_notC, hEeq, _, _, _, heyOut, he0Out, he1Out, _, he3Out⟩ := h2
                  change E = insert ey (univ.image ecyc) at hEeq
                  have hsub : insert ey {ecyc 0, ecyc 1, ecyc 3} ⊆ E1 := by
                    intro z hz
                    simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl | rfl
                    · exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_self _ _, by rw [heyOut, card_singleton]⟩
                    · exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_of_mem (mem_image_of_mem ecyc (mem_univ 0)), by rw [he0Out, card_singleton]⟩
                    · exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_of_mem (mem_image_of_mem ecyc (mem_univ 1)), by rw [he1Out, card_singleton]⟩
                    · exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_of_mem (mem_image_of_mem ecyc (mem_univ 3)), by rw [he3Out, card_singleton]⟩
                  have hne01 : ecyc 0 ≠ ecyc 1 := fun h => by have := heinj h; simp at this
                  have hne03 : ecyc 0 ≠ ecyc 3 := fun h => by have := heinj h; simp at this
                  have hne13 : ecyc 1 ≠ ecyc 3 := fun h => by have := heinj h; simp at this
                  have hney : ey ∉ ({ecyc 0, ecyc 1, ecyc 3} : Finset V) := fun h => by
                    simp only [mem_insert, mem_singleton] at h
                    rcases h with rfl | rfl | rfl <;> exact hey_notC (mem_image_of_mem ecyc (mem_univ _))
                  have hc4 : (insert ey ({ecyc 0, ecyc 1, ecyc 3} : Finset V)).card = 4 := by
                    rw [card_insert_of_notMem hney, card_insert_of_notMem (by simp [hne01, hne03]), card_pair hne13]
                  have := card_le_card hsub; omega
                · obtain ⟨ecyc, heinj, hEeq, _, heOut, _⟩ := h3
                  change E = univ.image ecyc at hEeq
                  rw [hEeq] at he0E
                  obtain ⟨i, _, rfl⟩ := mem_image.mp he0E
                  rw [heOut i]
                  split_ifs with hP
                  · have hne : ecyc ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ ≠
                        ecyc ⟨(i.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ := fun h => by
                      have := congrArg Fin.val (heinj h); dsimp only at this; omega
                    exact card_pair hne
                  · exfalso
                    have he0E1 : ecyc i ∈ E1 := mem_filter.mpr ⟨hEeq.symm ▸ mem_image_of_mem ecyc (mem_univ i),
                      by rw [heOut i]; simp only [hP, ↓reduceIte, card_singleton]⟩
                    exact Finset.disjoint_left.mp hdj he0 he0E1
              have hF4_sub : outN D e0 \ E ⊆ secondOutN D y := fun f hf0 => by
                obtain ⟨hf0', hf_notE⟩ := mem_sdiff.mp hf0
                have hf_notB : f ∉ B := fun hfB => hno_EB e0 he0E f hfB (mem_outN.mp hf0')
                refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hyB), ?_, e0,
                  mem_outN.mp (mem_inter.mp he0).1, mem_outN.mp hf0'⟩
                intro hyf; exact hf_notE (hout_sdiff_sub y hyB (mem_sdiff.mpr ⟨mem_outN.mpr hyf, hf_notB⟩))
              have hdj_EF : Disjoint (E \ Ey) (outN D e0 \ E) := by
                rw [Finset.disjoint_left]; intro z hz1 hz2
                exact (mem_sdiff.mp hz2).2 (mem_sdiff.mp hz1).1
              have hsd0 := card_sdiff_add_card_inter (outN D e0) E
              rw [hreg e0, he0_deg2] at hsd0
              have hle := card_le_card (union_subset hE_sdiff_N2 hF4_sub)
              rw [card_union_of_disjoint hdj_EF, hE_sdiff_card] at hle; omega
          have hy_gt : μ < dStarR6 D y := by
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad y hyB) (hB_lt6 y hyB)
            have h7R : (7 : ℝ) ≤ ((secondOutN D y).card : ℝ) := by exact_mod_cast hy_Tplus
            have hsum_nn : 0 ≤ ∑ w ∈ outN D y, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
          have hC4_sum : 4 * μ ≤ ∑ x ∈ C4, dStarR6 D x := by
            calc 4 * μ = ∑ _x ∈ C4, μ := by rw [sum_const, nsmul_eq_mul, hC4_card]; norm_num
              _ ≤ ∑ x ∈ C4, dStarR6 D x := sum_le_sum fun x hx => by have := hC4_ge x hx; linarith
          rw [hBeq, sum_insert hy_notC4] at hB_sum
          linarith
      · -- **Case II, Type B2:** `cyc 2 ∈ B \ B1` has `d⁺_B = 2`, so `d*(cyc 2) ≥ 1 > μ`, contradicting `∑_B d* = 5 * μ`!
        exfalso
        obtain ⟨cyc, y, hinj, hy_notC4, hBeq, _, h2y, _, hyOut, h0Out, h1Out, h2Out, h3Out⟩ := hB2_type
        have h2B : cyc 2 ∈ B := hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem cyc (mem_univ 2))
        have h2_deg2 : (outN D (cyc 2) ∩ B).card = 2 := by
          rw [h2Out]; exact card_pair (fun h => hy_notC4 (h ▸ mem_image_of_mem cyc (mem_univ 3)))
        have h2_Tplus := hdeg2_Tplus (cyc 2) h2B h2_deg2
        have h2_ge1 : (1 : ℝ) ≤ dStarR6 D (cyc 2) := by
          have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad (cyc 2) h2B) (hB_lt6 (cyc 2) h2B)
          have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 2)).card : ℝ) := by exact_mod_cast h2_Tplus
          have hnn : 0 ≤ ∑ w ∈ outN D (cyc 2), dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
          linarith
        have hB5 := hB_trap.1
        obtain ⟨w0, hw0B, hmin⟩ := B.exists_min_image (dStarR6 D) (Finset.card_pos.mp (by omega : 0 < B.card))
        have hm_ge : μ ≤ dStarR6 D w0 := by
          by_cases hw0_eq2 : w0 = cyc 2
          · rw [hw0_eq2]; linarith
          · have hw0B1 : w0 ∈ B1 := by
              refine mem_filter.mpr ⟨hw0B, ?_⟩
              rw [hBeq] at hw0B
              rcases mem_insert.mp hw0B with rfl | hC
              · rw [hyOut, card_singleton]
              · obtain ⟨i, _, rfl⟩ := mem_image.mp hC
                fin_cases i
                · change (outN D (cyc 0) ∩ B).card = 1; rw [h0Out, card_singleton]
                · change (outN D (cyc 1) ∩ B).card = 1; rw [h1Out, card_singleton]
                · exact absurd rfl hw0_eq2
                · change (outN D (cyc 3) ∩ B).card = 1; rw [h3Out, card_singleton]
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad w0 hw0B) (hB_lt6 w0 hw0B)
            have hsp := (sum_inter_add_sum_sdiff (outN D w0) B (dStarR6 D)).symm
            obtain ⟨z0, hz0⟩ := hB_trap.2.1 w0 hw0B
            have hin_ge : dStarR6 D w0 ≤ ∑ w ∈ outN D w0 ∩ B, dStarR6 D w :=
              (hmin z0 (mem_inter.mp hz0).2).trans (single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) hz0)
            rw [hout_B1_eq w0 hw0B1] at hsp
            have h6R : (6 : ℝ) ≤ ((secondOutN D w0).card : ℝ) := by exact_mod_cast hB_ge6 w0 hw0B
            linarith
        have hsum_gt : 5 * μ < ∑ w ∈ B, dStarR6 D w := by
          rw [← add_sum_erase B (dStarR6 D) h2B]
          have hrest : 4 * μ ≤ ∑ w ∈ B.erase (cyc 2), dStarR6 D w := by
            calc 4 * μ = ∑ _w ∈ B.erase (cyc 2), μ := by
                  rw [sum_const, nsmul_eq_mul, card_erase_of_mem h2B, hB_trap.1]; norm_num
              _ ≤ ∑ w ∈ B.erase (cyc 2), dStarR6 D w := sum_le_sum fun w hw => hm_ge.trans (hmin w (mem_erase.mp hw).2)
          linarith
        linarith
      · -- **Case II, Type B3:** 1-chord & 2-chord impossible (as `d⁺_B = 2 ⇒ d* ≥ 1 > μ`); 0-chord forces `E ∈ Mset`!
        obtain ⟨cyc, hinj, hBeq, hcycD, hcycOut, hchords⟩ := hB3_type
        rcases hchords with h0ch | ⟨h02, _⟩ | ⟨h02, _, _⟩
        · -- `0` chords: every `w ∈ B` is in `B1`, `inDeg_B = 1` everywhere, so `5 * ∑_B d* ≥ 5 * ∑_E d*`!
          have hallB1 : ∀ w ∈ B, w ∈ B1 := fun w hw => by
            rw [hBeq] at hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw
            refine mem_filter.mpr ⟨hBeq.symm ▸ mem_image_of_mem cyc (mem_univ i), ?_⟩
            rw [hcycOut i]; simp only [h0ch i, ↓reduceIte, card_singleton]
          have hbal := dStarR6_sum_balance hf hreg B hB_nobad hB_lt6
          have hin_ge1 : ∀ w ∈ B, 1 ≤ (inN D w ∩ B).card := fun w hw => by
            rw [hBeq] at hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw
            let p4 : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
            have hp4 : (⟨(p4.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := Fin.ext (by dsimp [p4]; omega)
            exact Finset.card_pos.mpr ⟨cyc p4, mem_inter.mpr ⟨mem_inN.mpr (hp4 ▸ hcycD p4),
              hBeq.symm ▸ mem_image_of_mem cyc (mem_univ p4)⟩⟩
          have hlhs_le : ∑ w ∈ B, (6 - ((inN D w ∩ B).card : ℝ)) * dStarR6 D w ≤ 5 * ∑ w ∈ B, dStarR6 D w := by
            rw [mul_sum]
            refine sum_le_sum fun w hw => ?_
            have h1 : (1 : ℝ) ≤ ((inN D w ∩ B).card : ℝ) := by exact_mod_cast hin_ge1 w hw
            have hnn := dStarR6_nonneg hf hreg w
            nlinarith
          have hsurp_nn : 0 ≤ ∑ w ∈ B, (((secondOutN D w).card : ℝ) - 6) :=
            sum_nonneg fun w hw => by
              have h6 : (6 : ℝ) ≤ ((secondOutN D w).card : ℝ) := by exact_mod_cast hB_ge6 w hw
              linarith
          have hext_eq : (∑ w ∈ B, ∑ e ∈ outN D w \ B, dStarR6 D e) = 5 * ∑ e ∈ E, dStarR6 D e := by
            have h1 : ∀ w ∈ B, (∑ e ∈ outN D w \ B, dStarR6 D e) = ∑ e ∈ E, dStarR6 D e := fun w hw => by
              rw [hout_B1_eq w (hallB1 w hw)]
            rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, hB_trap.1]; norm_num
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ E), hE_trap⟩, ?_⟩
          linarith
        · -- `1` chord (`cyc 0 → cyc 2`): `cyc 0` has `d⁺_B = 2 ⇒ d*(cyc 0) ≥ 1 > μ`, contradiction!
          exfalso
          have h0B : cyc 0 ∈ B := hBeq.symm ▸ mem_image_of_mem cyc (mem_univ 0)
          have h0_deg2 : (outN D (cyc 0) ∩ B).card = 2 := by
            have h02' : D (cyc 0) (cyc ⟨((0 : Fin 5).1 + 2) % 5, Nat.mod_lt _ (by omega)⟩) := h02
            rw [hcycOut 0]; simp only [h02', ↓reduceIte]
            exact card_pair fun h => by have := hinj h; simp at this
          have h0_ge1 : (1 : ℝ) ≤ dStarR6 D (cyc 0) := by
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad (cyc 0) h0B) (hB_lt6 (cyc 0) h0B)
            have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 0)).card : ℝ) := by exact_mod_cast hdeg2_Tplus (cyc 0) h0B h0_deg2
            have hnn : 0 ≤ ∑ w ∈ outN D (cyc 0), dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
          have hB5 := hB_trap.1
          obtain ⟨w0, hw0B, hmin⟩ := B.exists_min_image (dStarR6 D) (Finset.card_pos.mp (by omega : 0 < B.card))
          have hm_ge : μ ≤ dStarR6 D w0 := by
            by_cases hw01 : w0 ∈ B1
            · have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad w0 hw0B) (hB_lt6 w0 hw0B)
              have hsp := (sum_inter_add_sum_sdiff (outN D w0) B (dStarR6 D)).symm
              obtain ⟨z0, hz0⟩ := hB_trap.2.1 w0 hw0B
              have hin_ge : dStarR6 D w0 ≤ ∑ w ∈ outN D w0 ∩ B, dStarR6 D w :=
                (hmin z0 (mem_inter.mp hz0).2).trans (single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) hz0)
              rw [hout_B1_eq w0 hw01] at hsp
              have h6R : (6 : ℝ) ≤ ((secondOutN D w0).card : ℝ) := by exact_mod_cast hB_ge6 w0 hw0B
              linarith
            · have hw0_deg2 : (outN D w0 ∩ B).card = 2 := by
                rw [hBeq] at hw0B; obtain ⟨i, _, rfl⟩ := mem_image.mp hw0B
                rw [hcycOut i]; split_ifs with hP
                · exact card_pair fun h => by have := congrArg Fin.val (hinj h); dsimp only at this; omega
                · exfalso; exact hw01 (mem_filter.mpr ⟨hBeq.symm ▸ mem_image_of_mem cyc (mem_univ i),
                    by rw [hcycOut i]; simp only [hP, ↓reduceIte, card_singleton]⟩)
              have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad w0 hw0B) (hB_lt6 w0 hw0B)
              have h7R : (7 : ℝ) ≤ ((secondOutN D w0).card : ℝ) := by exact_mod_cast hdeg2_Tplus w0 hw0B hw0_deg2
              have hnn : 0 ≤ ∑ w ∈ outN D w0, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
              linarith
          have hsum_gt : 5 * μ < ∑ w ∈ B, dStarR6 D w := by
            rw [← add_sum_erase B (dStarR6 D) h0B]
            have hrest : 4 * μ ≤ ∑ w ∈ B.erase (cyc 0), dStarR6 D w := by
              calc 4 * μ = ∑ _w ∈ B.erase (cyc 0), μ := by
                    rw [sum_const, nsmul_eq_mul, card_erase_of_mem h0B, hB_trap.1]; norm_num
                _ ≤ ∑ w ∈ B.erase (cyc 0), dStarR6 D w := sum_le_sum fun w hw => hm_ge.trans (hmin w (mem_erase.mp hw).2)
            linarith
          linarith
        · -- `2` chords (`cyc 0 → cyc 2`, `cyc 1 → cyc 3`): identical (`cyc 0` has `d⁺_B = 2 ⇒ d*(cyc 0) ≥ 1 > μ`)!
          exfalso
          have h0B : cyc 0 ∈ B := hBeq.symm ▸ mem_image_of_mem cyc (mem_univ 0)
          have h0_deg2 : (outN D (cyc 0) ∩ B).card = 2 := by
            have h02' : D (cyc 0) (cyc ⟨((0 : Fin 5).1 + 2) % 5, Nat.mod_lt _ (by omega)⟩) := h02
            rw [hcycOut 0]; simp only [h02', ↓reduceIte]
            exact card_pair fun h => by have := hinj h; simp at this
          have h0_ge1 : (1 : ℝ) ≤ dStarR6 D (cyc 0) := by
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad (cyc 0) h0B) (hB_lt6 (cyc 0) h0B)
            have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 0)).card : ℝ) := by exact_mod_cast hdeg2_Tplus (cyc 0) h0B h0_deg2
            have hnn : 0 ≤ ∑ w ∈ outN D (cyc 0), dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
          have hB5 := hB_trap.1
          obtain ⟨w0, hw0B, hmin⟩ := B.exists_min_image (dStarR6 D) (Finset.card_pos.mp (by omega : 0 < B.card))
          have hm_ge : μ ≤ dStarR6 D w0 := by
            by_cases hw01 : w0 ∈ B1
            · have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad w0 hw0B) (hB_lt6 w0 hw0B)
              have hsp := (sum_inter_add_sum_sdiff (outN D w0) B (dStarR6 D)).symm
              obtain ⟨z0, hz0⟩ := hB_trap.2.1 w0 hw0B
              have hin_ge : dStarR6 D w0 ≤ ∑ w ∈ outN D w0 ∩ B, dStarR6 D w :=
                (hmin z0 (mem_inter.mp hz0).2).trans (single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) hz0)
              rw [hout_B1_eq w0 hw01] at hsp
              have h6R : (6 : ℝ) ≤ ((secondOutN D w0).card : ℝ) := by exact_mod_cast hB_ge6 w0 hw0B
              linarith
            · have hw0_deg2 : (outN D w0 ∩ B).card = 2 := by
                rw [hBeq] at hw0B; obtain ⟨i, _, rfl⟩ := mem_image.mp hw0B
                rw [hcycOut i]; split_ifs with hP
                · exact card_pair fun h => by have := congrArg Fin.val (hinj h); dsimp only at this; omega
                · exfalso; exact hw01 (mem_filter.mpr ⟨hBeq.symm ▸ mem_image_of_mem cyc (mem_univ i),
                    by rw [hcycOut i]; simp only [hP, ↓reduceIte, card_singleton]⟩)
              have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad w0 hw0B) (hB_lt6 w0 hw0B)
              have h7R : (7 : ℝ) ≤ ((secondOutN D w0).card : ℝ) := by exact_mod_cast hdeg2_Tplus w0 hw0B hw0_deg2
              have hnn : 0 ≤ ∑ w ∈ outN D w0, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
              linarith
          have hsum_gt : 5 * μ < ∑ w ∈ B, dStarR6 D w := by
            rw [← add_sum_erase B (dStarR6 D) h0B]
            have hrest : 4 * μ ≤ ∑ w ∈ B.erase (cyc 0), dStarR6 D w := by
              calc 4 * μ = ∑ _w ∈ B.erase (cyc 0), μ := by
                    rw [sum_const, nsmul_eq_mul, card_erase_of_mem h0B, hB_trap.1]; norm_num
                _ ≤ ∑ w ∈ B.erase (cyc 0), dStarR6 D w := sum_le_sum fun w hw => hm_ge.trans (hmin w (mem_erase.mp hw).2)
            linarith
          linarith
    · -- **CASE I (`E ∉ T_5`, so `B1 ⊆ T_+`):** Derive contradiction in all three types!
      exfalso
      rcases threeFree_card_five_noSink_classify hf hB_trap.1 hB_trap.2.1 with hB1_type | hB2_type | hB3_type
      · -- Case I, Type B1: `C4 ⊆ B1 ⊆ T_+ ⇒ d* ≥ 6/5` on `C4`, `d*(y) ≥ 1/5`, sum `≥ 5`!
        obtain ⟨cyc, y, hinj, hy_notC4, hBeq, hcycD, hcycOut, _, hy_outC⟩ := hB1_type
        let C4 := univ.image cyc
        have hC4_card : C4.card = 4 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        have hC4_sub : C4 ⊆ B := fun z hz => hBeq.symm ▸ mem_insert_of_mem hz
        have hC4_Tplus : ∀ x ∈ C4, 7 ≤ (secondOutN D x).card := fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          exact hB1_Tplus (cyc i) (mem_filter.mpr ⟨hC4_sub hx, by rw [hcycOut i, card_singleton]⟩)
        have hC4_ns : ∀ x ∈ C4, (outN D x ∩ C4).Nonempty := fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          exact ⟨cyc ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩,
            mem_inter.mpr ⟨mem_outN.mpr (hcycD i), mem_image_of_mem cyc (mem_univ _)⟩⟩
        have hC4_ge : ∀ x ∈ C4, (6 / 5 : ℝ) ≤ dStarR6 D x := fun x hx => by
          have h := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < C4.card))
            hC4_ns (fun z hz => hB_nobad z (hC4_sub hz)) (c := (1 : ℝ)) (by norm_num) fun z hz => by
              have h7R : (7 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hC4_Tplus z hz
              have hnn : 0 ≤ ∑ w ∈ outN D z \ C4, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
              linarith
          have hx' := h x hx; linarith
        obtain ⟨b0, hb0⟩ := hy_outC
        have hyB : y ∈ B := hBeq.symm ▸ mem_insert_self y C4
        have hy_ge : (1 / 5 : ℝ) ≤ dStarR6 D y := by
          have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad y hyB) (hB_lt6 y hyB)
          have h6R : (6 : ℝ) ≤ ((secondOutN D y).card : ℝ) := by exact_mod_cast hB_ge6 y hyB
          have hb0_le : dStarR6 D b0 ≤ ∑ w ∈ outN D y, dStarR6 D w :=
            single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) (mem_inter.mp hb0).1
          have hb0_ge := hC4_ge b0 (mem_inter.mp hb0).2
          linarith
        have hC4_sum : (24 / 5 : ℝ) ≤ ∑ x ∈ C4, dStarR6 D x := by
          calc (24 / 5 : ℝ) = ∑ _x ∈ C4, (6 / 5 : ℝ) := by rw [sum_const, nsmul_eq_mul, hC4_card]; norm_num
            _ ≤ ∑ x ∈ C4, dStarR6 D x := sum_le_sum hC4_ge
        rw [hBeq, sum_insert hy_notC4] at hB_sum
        linarith
      · -- Case I, Type B2: `B1 = {b0, b1, b3, y} ⊆ T_+`; `5 ∑_B d* - d*(b0) ≥ 24` and `d*(b0) ≥ 1`!
        obtain ⟨cyc, y, hinj, hy_notC4, hBeq, hcycD, h2y, hy0, hyOut, h0Out, h1Out, _, h3Out⟩ := hB2_type
        have hbal := dStarR6_sum_balance hf hreg B hB_nobad hB_lt6
        have h0B : cyc 0 ∈ B := hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem cyc (mem_univ 0))
        have h1B : cyc 1 ∈ B := hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem cyc (mem_univ 1))
        have h2B : cyc 2 ∈ B := hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem cyc (mem_univ 2))
        have h3B : cyc 3 ∈ B := hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem cyc (mem_univ 3))
        have hyB : y ∈ B := hBeq.symm ▸ mem_insert_self y _
        have hin_ge : ∀ w ∈ B, (if w = cyc 0 then (2 : ℕ) else 1) ≤ (inN D w ∩ B).card := fun w hw => by
          rw [hBeq] at hw
          rcases mem_insert.mp hw with hwy | hC
          · rw [hwy]
            have hney : y ≠ cyc 0 := fun h => hy_notC4 (h ▸ mem_image_of_mem cyc (mem_univ 0))
            simp only [hney, ↓reduceIte]
            exact Finset.card_pos.mpr ⟨cyc 2, mem_inter.mpr ⟨mem_inN.mpr h2y, h2B⟩⟩
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hC
            have h30 : D (cyc 3) (cyc 0) := hcycD 3
            have h01 : D (cyc 0) (cyc 1) := hcycD 0
            have h12 : D (cyc 1) (cyc 2) := hcycD 1
            have h23 : D (cyc 2) (cyc 3) := hcycD 2
            fin_cases i
            · change (if cyc 0 = cyc 0 then 2 else 1) ≤ (inN D (cyc 0) ∩ B).card
              simp only [↓reduceIte]
              have hne : cyc 3 ≠ y := fun h => hy_notC4 (h ▸ mem_image_of_mem cyc (mem_univ 3))
              have hsub : {cyc 3, y} ⊆ inN D (cyc 0) ∩ B :=
                insert_subset (mem_inter.mpr ⟨mem_inN.mpr h30, h3B⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inN.mpr hy0, hyB⟩))
              exact (card_pair hne).symm.le.trans (card_le_card hsub)
            · change (if cyc 1 = cyc 0 then 2 else 1) ≤ (inN D (cyc 1) ∩ B).card
              have hne : cyc 1 ≠ cyc 0 := fun h => by have := hinj h; simp at this
              simp only [hne, ↓reduceIte]
              exact Finset.card_pos.mpr ⟨cyc 0, mem_inter.mpr ⟨mem_inN.mpr h01, h0B⟩⟩
            · change (if cyc 2 = cyc 0 then 2 else 1) ≤ (inN D (cyc 2) ∩ B).card
              have hne : cyc 2 ≠ cyc 0 := fun h => by have := hinj h; simp at this
              simp only [hne, ↓reduceIte]
              exact Finset.card_pos.mpr ⟨cyc 1, mem_inter.mpr ⟨mem_inN.mpr h12, h1B⟩⟩
            · change (if cyc 3 = cyc 0 then 2 else 1) ≤ (inN D (cyc 3) ∩ B).card
              have hne : cyc 3 ≠ cyc 0 := fun h => by have := hinj h; simp at this
              simp only [hne, ↓reduceIte]
              exact Finset.card_pos.mpr ⟨cyc 2, mem_inter.mpr ⟨mem_inN.mpr h23, h2B⟩⟩
        have hlhs_le : ∑ w ∈ B, (6 - ((inN D w ∩ B).card : ℝ)) * dStarR6 D w ≤
            5 * (∑ w ∈ B, dStarR6 D w) - dStarR6 D (cyc 0) := by
          have h1 : ∑ w ∈ B, (6 - ((inN D w ∩ B).card : ℝ)) * dStarR6 D w ≤
              ∑ w ∈ B, (5 - (if w = cyc 0 then (1 : ℝ) else 0)) * dStarR6 D w :=
            sum_le_sum fun w hw => by
              have hge := hin_ge w hw
              have hnn := dStarR6_nonneg hf hreg w
              split_ifs at hge ⊢
              · have h2R : (2 : ℝ) ≤ ((inN D w ∩ B).card : ℝ) := by exact_mod_cast hge
                nlinarith
              · have h1R : (1 : ℝ) ≤ ((inN D w ∩ B).card : ℝ) := by exact_mod_cast hge
                nlinarith
          have h2 : (∑ w ∈ B, (5 - (if w = cyc 0 then (1 : ℝ) else 0)) * dStarR6 D w) =
              5 * (∑ w ∈ B, dStarR6 D w) - dStarR6 D (cyc 0) := by
            simp only [sub_mul, sum_sub_distrib, ← mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq', h0B, ↓reduceIte]
          linarith
        have h0_Tplus : 7 ≤ (secondOutN D (cyc 0)).card := hB1_Tplus (cyc 0) (mem_filter.mpr ⟨h0B, by rw [h0Out, card_singleton]⟩)
        have h1_Tplus : 7 ≤ (secondOutN D (cyc 1)).card := hB1_Tplus (cyc 1) (mem_filter.mpr ⟨h1B, by rw [h1Out, card_singleton]⟩)
        have h3_Tplus : 7 ≤ (secondOutN D (cyc 3)).card := hB1_Tplus (cyc 3) (mem_filter.mpr ⟨h3B, by rw [h3Out, card_singleton]⟩)
        have hy_Tplus : 7 ≤ (secondOutN D y).card := hB1_Tplus y (mem_filter.mpr ⟨hyB, by rw [hyOut, card_singleton]⟩)
        have h0_ge1 : (1 : ℝ) ≤ dStarR6 D (cyc 0) := by
          have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad (cyc 0) h0B) (hB_lt6 (cyc 0) h0B)
          have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 0)).card : ℝ) := by exact_mod_cast h0_Tplus
          have hnn : 0 ≤ ∑ w ∈ outN D (cyc 0), dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
          linarith
        have hsurp_ge4 : (4 : ℝ) ≤ ∑ w ∈ B, (((secondOutN D w).card : ℝ) - 6) := by
          have hsub4 : B.erase (cyc 2) ⊆ B := erase_subset _ _
          have hle := sum_le_sum_of_subset_of_nonneg (f := fun w => (((secondOutN D w).card : ℝ) - 6))
            hsub4 fun w hw _ => by
            have h6R : (6 : ℝ) ≤ ((secondOutN D w).card : ℝ) := by exact_mod_cast hB_ge6 w hw
            linarith
          have h4_ge : (4 : ℝ) ≤ ∑ w ∈ B.erase (cyc 2), (((secondOutN D w).card : ℝ) - 6) := by
            calc (4 : ℝ) = ∑ _w ∈ B.erase (cyc 2), (1 : ℝ) := by
                  rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem h2B, hB_trap.1]; norm_num
              _ ≤ ∑ w ∈ B.erase (cyc 2), (((secondOutN D w).card : ℝ) - 6) := sum_le_sum fun w hw => by
                  obtain ⟨hwne2, hwB⟩ := mem_erase.mp hw
                  rw [hBeq] at hwB
                  rcases mem_insert.mp hwB with hwy | hC
                  · rw [hwy]
                    have h7R : (7 : ℝ) ≤ ((secondOutN D y).card : ℝ) := by exact_mod_cast hy_Tplus
                    linarith
                  · obtain ⟨i, _, rfl⟩ := mem_image.mp hC
                    fin_cases i
                    · change (1 : ℝ) ≤ ((secondOutN D (cyc 0)).card : ℝ) - 6
                      have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 0)).card : ℝ) := by exact_mod_cast h0_Tplus
                      linarith
                    · change (1 : ℝ) ≤ ((secondOutN D (cyc 1)).card : ℝ) - 6
                      have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 1)).card : ℝ) := by exact_mod_cast h1_Tplus
                      linarith
                    · exact absurd rfl hwne2
                    · change (1 : ℝ) ≤ ((secondOutN D (cyc 3)).card : ℝ) - 6
                      have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 3)).card : ℝ) := by exact_mod_cast h3_Tplus
                      linarith
          linarith
        have hext_nn : 0 ≤ ∑ w ∈ B, ∑ e ∈ outN D w \ B, dStarR6 D e :=
          sum_nonneg fun _ _ => sum_nonneg fun e _ => dStarR6_nonneg hf hreg e
        linarith
      · -- Case I, Type B3: 0, 1, or 2 adjacent `+2` chords!
        obtain ⟨cyc, hinj, hBeq, hcycD, hcycOut, hchords⟩ := hB3_type
        have hbal := dStarR6_sum_balance hf hreg B hB_nobad hB_lt6
        have hmem_i : ∀ i : Fin 5, cyc i ∈ B := fun i => hBeq.symm ▸ mem_image_of_mem cyc (mem_univ i)
        have hin_ge1 : ∀ i : Fin 5, 1 ≤ (inN D (cyc i) ∩ B).card := fun i => by
          let p4 : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
          have hp4 : (⟨(p4.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := Fin.ext (by dsimp [p4]; omega)
          exact Finset.card_pos.mpr ⟨cyc p4, mem_inter.mpr ⟨mem_inN.mpr (hp4 ▸ hcycD p4), hmem_i p4⟩⟩
        rcases hchords with h0ch | ⟨h02, hrest0⟩ | ⟨h02, h13, hrest01⟩
        · -- `0` chords: all 5 in `B1 ⊆ T_+`, `5 ∑_B d* ≥ 30`!
          have hsurp_ge5 : (5 : ℝ) ≤ ∑ w ∈ B, (((secondOutN D w).card : ℝ) - 6) := by
            calc (5 : ℝ) = ∑ _w ∈ B, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hB_trap.1]; norm_num
              _ ≤ ∑ w ∈ B, (((secondOutN D w).card : ℝ) - 6) := sum_le_sum fun w hw => by
                  rw [hBeq] at hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw
                  have h1 := hB1_Tplus (cyc i) (mem_filter.mpr ⟨hmem_i i, by rw [hcycOut i]; simp only [h0ch i, ↓reduceIte, card_singleton]⟩)
                  have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc i)).card : ℝ) := by exact_mod_cast h1
                  linarith
          have hlhs_le : ∑ w ∈ B, (6 - ((inN D w ∩ B).card : ℝ)) * dStarR6 D w ≤ 5 * ∑ w ∈ B, dStarR6 D w := by
            rw [mul_sum]; refine sum_le_sum fun w hw => ?_
            rw [hBeq] at hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw
            have h1R : (1 : ℝ) ≤ ((inN D (cyc i) ∩ B).card : ℝ) := by exact_mod_cast hin_ge1 i
            have hnn := dStarR6_nonneg hf hreg (cyc i); nlinarith
          have hext_nn : 0 ≤ ∑ w ∈ B, ∑ e ∈ outN D w \ B, dStarR6 D e :=
            sum_nonneg fun _ _ => sum_nonneg fun e _ => dStarR6_nonneg hf hreg e
          linarith
        · -- `1` chord (`cyc 0 → cyc 2`): `B \ {cyc 0} ⊆ B1 ⊆ T_+`, `inDeg_B(cyc 2) ≥ 2`, `5 ∑_B d* - d*(cyc 2) ≥ 24`, `d*(cyc 2) ≥ 1`!
          have h2_in2 : 2 ≤ (inN D (cyc 2) ∩ B).card := by
            have hne : cyc 0 ≠ cyc 1 := fun h => by have := hinj h; simp at this
            have hsub : {cyc 0, cyc 1} ⊆ inN D (cyc 2) ∩ B :=
              insert_subset (mem_inter.mpr ⟨mem_inN.mpr h02, hmem_i 0⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inN.mpr (hcycD 1), hmem_i 1⟩))
            exact (card_pair hne).symm.le.trans (card_le_card hsub)
          have hrest_Tplus : ∀ i : Fin 5, i ≠ 0 → 7 ≤ (secondOutN D (cyc i)).card := fun i hi0 =>
            hB1_Tplus (cyc i) (mem_filter.mpr ⟨hmem_i i, by rw [hcycOut i]; simp only [hrest0 i hi0, ↓reduceIte, card_singleton]⟩)
          have h2_ge1 : (1 : ℝ) ≤ dStarR6 D (cyc 2) := by
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad (cyc 2) (hmem_i 2)) (hB_lt6 (cyc 2) (hmem_i 2))
            have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 2)).card : ℝ) := by exact_mod_cast hrest_Tplus 2 (by decide)
            have hnn : 0 ≤ ∑ w ∈ outN D (cyc 2), dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
          have hlhs_le : ∑ w ∈ B, (6 - ((inN D w ∩ B).card : ℝ)) * dStarR6 D w ≤
              5 * (∑ w ∈ B, dStarR6 D w) - dStarR6 D (cyc 2) := by
            have h1 : ∑ w ∈ B, (6 - ((inN D w ∩ B).card : ℝ)) * dStarR6 D w ≤
                ∑ w ∈ B, (5 - (if w = cyc 2 then (1 : ℝ) else 0)) * dStarR6 D w :=
              sum_le_sum fun w hw => by
                rw [hBeq] at hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw
                have hnn := dStarR6_nonneg hf hreg (cyc i)
                split_ifs with heq2
                · rw [heq2] at hnn ⊢
                  have h2R : (2 : ℝ) ≤ ((inN D (cyc 2) ∩ B).card : ℝ) := by exact_mod_cast h2_in2
                  nlinarith
                · have h1R : (1 : ℝ) ≤ ((inN D (cyc i) ∩ B).card : ℝ) := by exact_mod_cast hin_ge1 i
                  nlinarith
            have h2 : (∑ w ∈ B, (5 - (if w = cyc 2 then (1 : ℝ) else 0)) * dStarR6 D w) =
                5 * (∑ w ∈ B, dStarR6 D w) - dStarR6 D (cyc 2) := by
              simp only [sub_mul, sum_sub_distrib, ← mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq', hmem_i 2, ↓reduceIte]
            linarith
          have hsurp_ge4 : (4 : ℝ) ≤ ∑ w ∈ B, (((secondOutN D w).card : ℝ) - 6) := by
            have hle := sum_le_sum_of_subset_of_nonneg (f := fun w => (((secondOutN D w).card : ℝ) - 6))
              (erase_subset (cyc 0) B) fun w hw _ => by
              have h6R : (6 : ℝ) ≤ ((secondOutN D w).card : ℝ) := by exact_mod_cast hB_ge6 w hw
              linarith
            have h4 : (4 : ℝ) ≤ ∑ w ∈ B.erase (cyc 0), (((secondOutN D w).card : ℝ) - 6) := by
              calc (4 : ℝ) = ∑ _w ∈ B.erase (cyc 0), (1 : ℝ) := by
                    rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (hmem_i 0), hB_trap.1]; norm_num
                _ ≤ ∑ w ∈ B.erase (cyc 0), (((secondOutN D w).card : ℝ) - 6) := sum_le_sum fun w hw => by
                    obtain ⟨hne0, hwB⟩ := mem_erase.mp hw
                    rw [hBeq] at hwB; obtain ⟨i, _, rfl⟩ := mem_image.mp hwB
                    have hi0 : i ≠ 0 := fun h => hne0 (congrArg cyc h)
                    have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc i)).card : ℝ) := by exact_mod_cast hrest_Tplus i hi0
                    linarith
            linarith
          have hext_nn : 0 ≤ ∑ w ∈ B, ∑ e ∈ outN D w \ B, dStarR6 D e :=
            sum_nonneg fun _ _ => sum_nonneg fun e _ => dStarR6_nonneg hf hreg e
          linarith
        · -- `2` chords (`cyc 0 → cyc 2`, `cyc 1 → cyc 3`): `B1 = {cyc 2, cyc 3, cyc 4} ⊆ T_+`, `inDeg ≥ 2` at `cyc 2, cyc 3`!
          have h2_in2 : 2 ≤ (inN D (cyc 2) ∩ B).card := by
            have hne : cyc 0 ≠ cyc 1 := fun h => by have := hinj h; simp at this
            have hsub : {cyc 0, cyc 1} ⊆ inN D (cyc 2) ∩ B :=
              insert_subset (mem_inter.mpr ⟨mem_inN.mpr h02, hmem_i 0⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inN.mpr (hcycD 1), hmem_i 1⟩))
            exact (card_pair hne).symm.le.trans (card_le_card hsub)
          have h3_in2 : 2 ≤ (inN D (cyc 3) ∩ B).card := by
            have hne : cyc 1 ≠ cyc 2 := fun h => by have := hinj h; simp at this
            have hsub : {cyc 1, cyc 2} ⊆ inN D (cyc 3) ∩ B :=
              insert_subset (mem_inter.mpr ⟨mem_inN.mpr h13, hmem_i 1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inN.mpr (hcycD 2), hmem_i 2⟩))
            exact (card_pair hne).symm.le.trans (card_le_card hsub)
          have hrest_B1 : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → cyc i ∈ B1 := fun i hi0 hi1 =>
            mem_filter.mpr ⟨hmem_i i, by rw [hcycOut i]; simp only [hrest01 i hi0 hi1, ↓reduceIte, card_singleton]⟩
          have hrest_Tplus : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → 7 ≤ (secondOutN D (cyc i)).card := fun i hi0 hi1 =>
            hB1_Tplus (cyc i) (hrest_B1 i hi0 hi1)
          have h2_ge1 : (1 : ℝ) ≤ dStarR6 D (cyc 2) := by
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad (cyc 2) (hmem_i 2)) (hB_lt6 (cyc 2) (hmem_i 2))
            have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 2)).card : ℝ) := by exact_mod_cast hrest_Tplus 2 (by decide) (by decide)
            have hnn : 0 ≤ ∑ w ∈ outN D (cyc 2), dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
          have h3_ge1 : (1 : ℝ) ≤ dStarR6 D (cyc 3) := by
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hB_nobad (cyc 3) (hmem_i 3)) (hB_lt6 (cyc 3) (hmem_i 3))
            have h7R : (7 : ℝ) ≤ ((secondOutN D (cyc 3)).card : ℝ) := by exact_mod_cast hrest_Tplus 3 (by decide) (by decide)
            have hnn : 0 ≤ ∑ w ∈ outN D (cyc 3), dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
          have h23_ne : cyc 2 ≠ cyc 3 := fun h => by have := hinj h; simp at this
          have hlhs_le : ∑ w ∈ B, (6 - ((inN D w ∩ B).card : ℝ)) * dStarR6 D w ≤
              5 * (∑ w ∈ B, dStarR6 D w) - dStarR6 D (cyc 2) - dStarR6 D (cyc 3) := by
            have h1 : ∑ w ∈ B, (6 - ((inN D w ∩ B).card : ℝ)) * dStarR6 D w ≤
                ∑ w ∈ B, (5 - (if w = cyc 2 then (1 : ℝ) else 0) - (if w = cyc 3 then (1 : ℝ) else 0)) * dStarR6 D w :=
              sum_le_sum fun w hw => by
                rw [hBeq] at hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw
                have hnn := dStarR6_nonneg hf hreg (cyc i)
                by_cases h2e : cyc i = cyc 2
                · rw [h2e] at hnn ⊢
                  simp only [↓reduceIte, h23_ne]
                  have h2R : (2 : ℝ) ≤ ((inN D (cyc 2) ∩ B).card : ℝ) := by exact_mod_cast h2_in2
                  nlinarith
                · by_cases h3e : cyc i = cyc 3
                  · rw [h3e] at hnn ⊢
                    simp only [↓reduceIte, h23_ne.symm]
                    have h3R : (2 : ℝ) ≤ ((inN D (cyc 3) ∩ B).card : ℝ) := by exact_mod_cast h3_in2
                    nlinarith
                  · simp only [h2e, h3e, ↓reduceIte]
                    have h1R : (1 : ℝ) ≤ ((inN D (cyc i) ∩ B).card : ℝ) := by exact_mod_cast hin_ge1 i
                    nlinarith
            have h2 : (∑ w ∈ B, (5 - (if w = cyc 2 then (1 : ℝ) else 0) - (if w = cyc 3 then (1 : ℝ) else 0)) * dStarR6 D w) =
                5 * (∑ w ∈ B, dStarR6 D w) - dStarR6 D (cyc 2) - dStarR6 D (cyc 3) := by
              simp only [sub_mul, sum_sub_distrib, ← mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq',
                hmem_i 2, hmem_i 3, ↓reduceIte]
            linarith
          have hsurp_3 : (3 : ℝ) ≤ ∑ w ∈ B, (((secondOutN D w).card : ℝ) - 6) := by
            have hsub3 : {cyc 2, cyc 3, cyc 4} ⊆ B :=
              insert_subset (hmem_i 2) (insert_subset (hmem_i 3) (singleton_subset_iff.mpr (hmem_i 4)))
            have hle := sum_le_sum_of_subset_of_nonneg (f := fun w => (((secondOutN D w).card : ℝ) - 6))
              hsub3 fun w hw _ => by
              have h6R : (6 : ℝ) ≤ ((secondOutN D w).card : ℝ) := by exact_mod_cast hB_ge6 w hw
              linarith
            have hne24 : cyc 2 ≠ cyc 4 := fun h => by have := hinj h; simp at this
            have hne34 : cyc 3 ≠ cyc 4 := fun h => by have := hinj h; simp at this
            have h3 : (3 : ℝ) ≤ ∑ w ∈ ({cyc 2, cyc 3, cyc 4} : Finset V), (((secondOutN D w).card : ℝ) - 6) := by
              rw [sum_insert (by simp [h23_ne, hne24]), sum_insert (by simp [hne34]), sum_singleton]
              have ht2 : (7 : ℝ) ≤ ((secondOutN D (cyc 2)).card : ℝ) := by exact_mod_cast hrest_Tplus 2 (by decide) (by decide)
              have ht3 : (7 : ℝ) ≤ ((secondOutN D (cyc 3)).card : ℝ) := by exact_mod_cast hrest_Tplus 3 (by decide) (by decide)
              have ht4 : (7 : ℝ) ≤ ((secondOutN D (cyc 4)).card : ℝ) := by exact_mod_cast hrest_Tplus 4 (by decide) (by decide)
              linarith
            linarith
          by_cases h0_Tplus : 7 ≤ (secondOutN D (cyc 0)).card
          · -- `cyc 0 ∈ T_+`: `4` surplus vertices → `25 μ ≥ 24 + 2 = 26 > 25`!
            have hsub4 : {cyc 0, cyc 2, cyc 3, cyc 4} ⊆ B :=
              insert_subset (hmem_i 0) (insert_subset (hmem_i 2) (insert_subset (hmem_i 3) (singleton_subset_iff.mpr (hmem_i 4))))
            have hle := sum_le_sum_of_subset_of_nonneg (f := fun w => (((secondOutN D w).card : ℝ) - 6))
              hsub4 fun w hw _ => by
              have h6R : (6 : ℝ) ≤ ((secondOutN D w).card : ℝ) := by exact_mod_cast hB_ge6 w hw
              linarith
            have hne02 : cyc 0 ≠ cyc 2 := fun h => by have := hinj h; simp at this
            have hne03 : cyc 0 ≠ cyc 3 := fun h => by have := hinj h; simp at this
            have hne04 : cyc 0 ≠ cyc 4 := fun h => by have := hinj h; simp at this
            have hne24 : cyc 2 ≠ cyc 4 := fun h => by have := hinj h; simp at this
            have hne34 : cyc 3 ≠ cyc 4 := fun h => by have := hinj h; simp at this
            have h4 : (4 : ℝ) ≤ ∑ w ∈ ({cyc 0, cyc 2, cyc 3, cyc 4} : Finset V), (((secondOutN D w).card : ℝ) - 6) := by
              rw [sum_insert (by simp [hne02, hne03, hne04]), sum_insert (by simp [h23_ne, hne24]),
                sum_insert (by simp [hne34]), sum_singleton]
              have ht0 : (7 : ℝ) ≤ ((secondOutN D (cyc 0)).card : ℝ) := by exact_mod_cast h0_Tplus
              have ht2 : (7 : ℝ) ≤ ((secondOutN D (cyc 2)).card : ℝ) := by exact_mod_cast hrest_Tplus 2 (by decide) (by decide)
              have ht3 : (7 : ℝ) ≤ ((secondOutN D (cyc 3)).card : ℝ) := by exact_mod_cast hrest_Tplus 3 (by decide) (by decide)
              have ht4 : (7 : ℝ) ≤ ((secondOutN D (cyc 4)).card : ℝ) := by exact_mod_cast hrest_Tplus 4 (by decide) (by decide)
              linarith
            have hext_nn : 0 ≤ ∑ w ∈ B, ∑ e ∈ outN D w \ B, dStarR6 D e :=
              sum_nonneg fun _ _ => sum_nonneg fun e _ => dStarR6_nonneg hf hreg e
            linarith
          · -- `|N₂⁺(cyc 0)| = 6`: `E0 := outN D (cyc 0) \ B` is a `K_{4,5}` `4`-cycle ⇒ `d* ≥ μ` on `E0` & `e(B → E0) ≥ 19`!
            have h0_eq6 : (secondOutN D (cyc 0)).card = 6 := by have := hB_ge6 (cyc 0) (hmem_i 0); omega
            let E0 := outN D (cyc 0) \ B
            have h02' : D (cyc 0) (cyc ⟨((0 : Fin 5).1 + 2) % 5, Nat.mod_lt _ (by omega)⟩) := h02
            have h0_deg2 : (outN D (cyc 0) ∩ B).card = 2 := by
              rw [hcycOut 0]; simp only [h02', ↓reduceIte]
              exact card_pair fun h => by have := hinj h; simp at this
            have hE0_card : E0.card = 4 := by
              have hsd := card_sdiff_add_card_inter (outN D (cyc 0)) B
              rw [hreg (cyc 0), h0_deg2] at hsd; dsimp only [E0]; omega
            have hE0_subE : E0 ⊆ E := hout_sdiff_sub (cyc 0) (hmem_i 0)
            have hE_sdiff : (E \ E0).card = 1 := by rw [card_sdiff_of_subset hE0_subE, hE5, hE0_card]
            obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hE_sdiff
            have he0E : e0 ∈ E := (mem_sdiff.mp (he0_eq ▸ mem_singleton_self e0)).1
            have he0_notE0 : e0 ∉ E0 := (mem_sdiff.mp (he0_eq ▸ mem_singleton_self e0)).2
            have he0_N2 : e0 ∈ secondOutN D (cyc 0) := by
              refine mem_secondOutN.mpr ⟨fun h => (mem_sdiff.mp he0E).2 (h ▸ hmem_i 0), ?_, cyc 2, h02,
                hB1_allE (cyc 2) (hrest_B1 2 (by decide) (by decide)) e0 he0E⟩
              intro h0e0; exact he0_notE0 (mem_sdiff.mpr ⟨mem_outN.mpr h0e0, (mem_sdiff.mp he0E).2⟩)
            have hb3_N2 : cyc 3 ∈ secondOutN D (cyc 0) := by
              have hne03 : cyc 3 ≠ cyc 0 := fun h => by have := hinj h; simp at this
              refine mem_secondOutN.mpr ⟨hne03, ?_, cyc 2, h02, hcycD 2⟩
              intro h03
              have hm : cyc 3 ∈ outN D (cyc 0) ∩ B := mem_inter.mpr ⟨mem_outN.mpr h03, hmem_i 3⟩
              rw [hcycOut 0] at hm; simp only [h02', ↓reduceIte, mem_insert, mem_singleton] at hm
              rcases hm with h | h <;> (have := hinj h; simp at this)
            have hE0ext_sub : extOutN D E0 \ {e0} ⊆ secondOutN D (cyc 0) := fun f hf0 => by
              obtain ⟨hfU, hf_ne0⟩ := mem_sdiff.mp hf0
              obtain ⟨hfU', hf_notE0⟩ := mem_sdiff.mp hfU
              obtain ⟨e, heE0, hef⟩ := mem_biUnion.mp hfU'
              have hf_notB : f ∉ B := fun hfB => hno_EB e (hE0_subE heE0) f hfB (mem_outN.mp hef)
              refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hmem_i 0), ?_, e,
                mem_outN.mp (mem_sdiff.mp heE0).1, mem_outN.mp hef⟩
              intro h0f; exact hf_notE0 (mem_sdiff.mpr ⟨mem_outN.mpr h0f, hf_notB⟩)
            have hb3_notU : cyc 3 ∉ insert e0 (extOutN D E0 \ {e0}) := fun hm => by
              rcases mem_insert.mp hm with h1 | h2
              · exact (mem_sdiff.mp he0E).2 (h1 ▸ hmem_i 3)
              · obtain ⟨e, heE0, heb⟩ := mem_biUnion.mp (mem_sdiff.mp (mem_sdiff.mp h2).1).1
                exact hno_EB e (hE0_subE heE0) (cyc 3) (hmem_i 3) (mem_outN.mp heb)
            have he0_not_sd : e0 ∉ extOutN D E0 \ {e0} := fun hm => (mem_sdiff.mp hm).2 (mem_singleton_self e0)
            have hsd_le4 : (extOutN D E0 \ {e0}).card ≤ 4 := by
              have hle := card_le_card (insert_subset hb3_N2 (insert_subset he0_N2 hE0ext_sub))
              rw [card_insert_of_notMem hb3_notU, card_insert_of_notMem he0_not_sd, h0_eq6] at hle; omega
            have hE0ext_le5 : (extOutN D E0).card ≤ 5 := by
              have hsd := card_sdiff_add_card_inter (extOutN D E0) {e0}
              have hinter_le : (extOutN D E0 ∩ {e0}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
              omega
            have hE0_ns : ∀ e ∈ E0, (outN D e ∩ E0).Nonempty := fun e he => by
              by_contra h0
              have hsub : outN D e ⊆ extOutN D E0 := fun f hf0 =>
                mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e, he, hf0⟩, fun hfE0 => h0 ⟨f, mem_inter.mpr ⟨hf0, hfE0⟩⟩⟩
              have := card_le_card hsub; rw [hreg e] at this; omega
            have hE0_ge_μ : ∀ e ∈ E0, μ ≤ dStarR6 D e :=
              r6_k45_cycle_ge_mu hf hreg hμ_lt.le hT5_ge hE0_card hE0_ns hE0ext_le5
            -- Count `e(B → E0) ≥ 19` (`4` each from `cyc 0, 2, 3, 4` and `≥ 3` from `cyc 1`)!
            have h1_inter : 3 ≤ (outN D (cyc 1) \ B ∩ E0).card := by
              have h13' : D (cyc 1) (cyc ⟨((1 : Fin 5).1 + 2) % 5, Nat.mod_lt _ (by omega)⟩) := h13
              have h1_deg2 : (outN D (cyc 1) ∩ B).card = 2 := by
                rw [hcycOut 1]; simp only [h13', ↓reduceIte]
                exact card_pair fun h => by have := hinj h; simp at this
              have h1_sd4 : (outN D (cyc 1) \ B).card = 4 := by
                have hsd := card_sdiff_add_card_inter (outN D (cyc 1)) B
                rw [hreg (cyc 1), h1_deg2] at hsd; omega
              have hu := card_union_add_card_inter (outN D (cyc 1) \ B) E0
              have hle := card_le_card (union_subset (hout_sdiff_sub (cyc 1) (hmem_i 1)) hE0_subE)
              rw [h1_sd4, hE0_card] at hu
              rw [hE5] at hle
              omega
            have hμ_nn : 0 ≤ μ := by
              dsimp only [μ]; have : 0 ≤ ∑ w ∈ Bmin, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
              linarith
            have h19_μ : 19 * μ ≤ ∑ w ∈ B, ∑ e ∈ outN D w \ B, dStarR6 D e := by
              have hBsum : (∑ w ∈ B, ∑ e ∈ outN D w \ B, dStarR6 D e) =
                  ∑ i : Fin 5, ∑ e ∈ outN D (cyc i) \ B, dStarR6 D e := by
                rw [hBeq, sum_image (fun a _ b _ h => hinj h)]
              rw [hBsum, Fin.sum_univ_five]
              have h_all4 : ∀ i : Fin 5, E0 ⊆ outN D (cyc i) \ B → 4 * μ ≤ ∑ e ∈ outN D (cyc i) \ B, dStarR6 D e := fun i hsub => by
                calc 4 * μ = ∑ _e ∈ E0, μ := by rw [sum_const, nsmul_eq_mul, hE0_card]; norm_num
                  _ ≤ ∑ e ∈ E0, dStarR6 D e := sum_le_sum hE0_ge_μ
                  _ ≤ ∑ e ∈ outN D (cyc i) \ B, dStarR6 D e :=
                      sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => dStarR6_nonneg hf hreg e
              have h0_4 := h_all4 0 subset_rfl
              have h2_4 := h_all4 2 (by rw [hout_B1_eq (cyc 2) (hrest_B1 2 (by decide) (by decide))]; exact hE0_subE)
              have h3_4 := h_all4 3 (by rw [hout_B1_eq (cyc 3) (hrest_B1 3 (by decide) (by decide))]; exact hE0_subE)
              have h4_4 := h_all4 4 (by rw [hout_B1_eq (cyc 4) (hrest_B1 4 (by decide) (by decide))]; exact hE0_subE)
              have h1_3 : 3 * μ ≤ ∑ e ∈ outN D (cyc 1) \ B, dStarR6 D e := by
                calc 3 * μ ≤ ((outN D (cyc 1) \ B ∩ E0).card : ℝ) * μ :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast h1_inter) hμ_nn
                  _ = ∑ _e ∈ outN D (cyc 1) \ B ∩ E0, μ := by rw [sum_const, nsmul_eq_mul]
                  _ ≤ ∑ e ∈ outN D (cyc 1) \ B ∩ E0, dStarR6 D e :=
                      sum_le_sum fun e he => hE0_ge_μ e (mem_inter.mp he).2
                  _ ≤ ∑ e ∈ outN D (cyc 1) \ B, dStarR6 D e :=
                      sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => dStarR6_nonneg hf hreg e
              linarith
            linarith
  -- **Final 6-line contradiction via Out-Closed `V_bad`-Free Lemma!**
  let U : Finset V := Mset.biUnion id
  have hU_closed : ∀ x ∈ U, outN D x ⊆ U := fun x hx y hy => by
    obtain ⟨B, hBM, hxB⟩ := mem_biUnion.mp hx
    by_cases hyB : y ∈ B
    · exact mem_biUnion.mpr ⟨B, hBM, hyB⟩
    · exact mem_biUnion.mpr ⟨extOutN D B, hM_step B hBM,
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hxB, hy⟩, hyB⟩⟩
  have hU_nobad : ∀ x ∈ U, (secondOutN D x).card ≠ 5 := fun x hx => by
    obtain ⟨B, hBM, hxB⟩ := mem_biUnion.mp hx
    have hB_trap : IsTrap5 D B := (mem_filter.mp (mem_filter.mp hBM).1).2
    have hge6 := (r6_trap5_struct hf hreg hB_trap).2.2.2.2.2.2.1 x hxB
    omega
  have hU_six := dStarR6_eq_six_of_outClosed_noBad hf hreg hU_closed hU_nobad
  have hBmin_sum30 : ∑ w ∈ Bmin, dStarR6 D w = 30 := by
    have h1 : ∀ w ∈ Bmin, dStarR6 D w = 6 := fun w hw => hU_six w (mem_biUnion.mpr ⟨Bmin, hBmin_M, hw⟩)
    have hBmin5 : Bmin.card = 5 := (mem_filter.mp hBmin_mem).2.1
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, hBmin5]; norm_num
  have hBmin_eq5μ : ∑ w ∈ Bmin, dStarR6 D w = 5 * μ := (mem_filter.mp hBmin_M).2
  linarith

/-- **`K_{4,5}` `4`-Cycle Corollary (`thm:r6-complete`(ii) corollary):**
Every chordless `4`-cycle `C4'` with `|N⁺(C4') \ C4'| ≤ 5` satisfies `d*(x) ≥ 1` for all `x ∈ C4'`. -/
lemma r6_k45_cycle_ge_one {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {C4 : Finset V}
    (hC4 : C4.card = 4) (hns : ∀ x ∈ C4, (outN D x ∩ C4).Nonempty)
    (hE_le : (extOutN D C4).card ≤ 5) :
    ∀ x ∈ C4, (1 : ℝ) ≤ dStarR6 D x :=
  r6_k45_cycle_ge_mu hf hreg le_rfl (fun B hB => by simpa using r6_trap5_potential_floor hf hreg B hB) hC4 hns hE_le

/-! ## Section 4: Sink-SCC Case Closure (`|K| ∈ {4, 5, 6}`) and Unique-Tail Lemma -/

/-- Strong connectivity inside a finset `K`: every pair `a, b ∈ K` is joined by a directed walk staying inside `K`. -/
def IsSCIn (D : V → V → Prop) (K : Finset V) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∃ k : ℕ, hasWalk (fun x y => D x y ∧ x ∈ K ∧ y ∈ K) k a b

omit [Fintype V] in
/-- Any nonempty proper subset `S` of a strongly connected finset `K` has an outgoing arc into `K \ S`. -/
lemma exists_arc_leaving_proper_of_sc {D : V → V → Prop} {K S : Finset V}
    (hK_sc : IsSCIn D K) (hS_sub : S ⊆ K) (hS_ne : S.Nonempty) (hdiff_ne : (K \ S).Nonempty) :
    ∃ x ∈ S, ∃ y ∈ K \ S, D x y := by
  obtain ⟨a, haS⟩ := hS_ne
  obtain ⟨b, hbdiff⟩ := hdiff_ne
  obtain ⟨k, hwalk⟩ := hK_sc a (hS_sub haS) b (mem_sdiff.mp hbdiff).1
  have hstep : ∀ (m : ℕ) (u : V), u ∈ S →
      hasWalk (fun x y => D x y ∧ x ∈ K ∧ y ∈ K) m u b →
      ∃ x ∈ S, ∃ y ∈ K \ S, D x y := by
    intro m
    induction m with
    | zero =>
        intro u hu h0
        exact absurd (h0 ▸ hu) (mem_sdiff.mp hbdiff).2
    | succ m ih =>
        intro u hu ⟨w, ⟨huw, _, hwK⟩, hwb⟩
        by_cases hwS : w ∈ S
        · exact ih w hwS hwb
        · exact ⟨u, hu, w, mem_sdiff.mpr ⟨hwK, hwS⟩, huw⟩
  exact hstep k a haS hwalk

/-- Every vertex of a strongly connected finset `K` with `|K| ≥ 2` has at least one in-neighbor in `K`. -/
lemma inN_nonempty_of_sc {D : V → V → Prop} [DecidableRel D]
    {K : Finset V} (hK_ge2 : 2 ≤ K.card) (hK_sc : IsSCIn D K) :
    ∀ x ∈ K, (inN D x ∩ K).Nonempty := by
  intro x hx
  have hdiff : (K \ {x}).Nonempty := by
    have hc : (K \ {x}).card = K.card - 1 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx), card_singleton]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hdiff
  have hbK : b ∈ K := (mem_sdiff.mp hb).1
  have hbx : b ≠ x := fun h => (mem_sdiff.mp hb).2 (mem_singleton.mpr h)
  obtain ⟨k, hwalk⟩ := hK_sc b hbK x hx
  have hlast : ∀ (m : ℕ) (u : V), u ≠ x →
      hasWalk (fun p q => D p q ∧ p ∈ K ∧ q ∈ K) m u x →
      ∃ z ∈ K, D z x := by
    intro m
    induction m with
    | zero => intro u hne h0; exact absurd h0 hne
    | succ m ih =>
        intro u _ ⟨w, ⟨huw, huK, _⟩, hwx⟩
        by_cases hwx_eq : w = x
        · exact ⟨u, huK, hwx_eq ▸ huw⟩
        · exact ih w hwx_eq hwx
  obtain ⟨z, hzK, hzx⟩ := hlast k b hbx hwalk
  exact ⟨z, mem_inter.mpr ⟨mem_inN.mpr hzx, hzK⟩⟩

/-- Shared `k = 5` Type-B1 helper (used in both Case 1A and Case 2A):
If `B ∈ T_5` and `w0 ∈ B` satisfies `d⁺_B(w0) = 4`, then either `1 ≤ d*(w0)` (when `E ∈ T_5`),
or `4/5 ≤ d*(w0)` and `28/5 ≤ ∑_B d*` (when `E ∉ T_5`). -/
lemma r6_trap5_typeB1_k4_branch {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {B : Finset V}
    (hB : IsTrap5 D B) {w0 : V} (hw0B : w0 ∈ B) (hw0_deg4 : (outN D w0 ∩ B).card = 4) :
    (1 : ℝ) ≤ dStarR6 D w0 ∨
      ((4 / 5 : ℝ) ≤ dStarR6 D w0 ∧ (28 / 5 : ℝ) ≤ ∑ w ∈ B, dStarR6 D w) := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  obtain ⟨hE5, hB1_ge3, hB1_allE, hno_EB, _, _, hB_ge6, hdich⟩ := r6_trap5_struct hf hreg hB
  let E := extOutN D B
  let B1 := B.filter fun w => (outN D w ∩ B).card = 1
  let C4 := B.erase w0
  have hC4_card : C4.card = 4 := by rw [card_erase_of_mem hw0B, hB.1]
  have hw0_outC4 : outN D w0 ∩ B = C4 := by
    have hsub : outN D w0 ∩ B ⊆ C4 := fun z hz =>
      mem_erase.mpr ⟨fun h => by
        have h1 := mem_outN.mp (mem_inter.mp hz).1
        exact isQFree_irrefl (by omega) hf2 w0 (h ▸ h1), (mem_inter.mp hz).2⟩
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hw0_deg4, hC4_card])
  have hw0_allC4 : ∀ c ∈ C4, D w0 c := fun c hc =>
    mem_outN.mp (mem_inter.mp (hw0_outC4.symm ▸ hc)).1
  have hno_C4w0 : ∀ c ∈ C4, ¬ D c w0 := fun c hc => isQFree_asymm (le_refl 2) hf2 (hw0_allC4 c hc)
  have hC4_ns : ∀ c ∈ C4, (outN D c ∩ C4).Nonempty := fun c hc => by
    obtain ⟨z, hz⟩ := hB.2.1 c (mem_erase.mp hc).2
    have hzw0 : z ≠ w0 := fun h => hno_C4w0 c hc (h ▸ mem_outN.mp (mem_inter.mp hz).1)
    exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, mem_erase.mpr ⟨hzw0, (mem_inter.mp hz).2⟩⟩⟩
  have hC4_deg1 : ∀ c ∈ C4, (outN D c ∩ B).card = 1 := fun c hc => by
    have hsum4 := threeFree_card_four_noSink_edges hf hC4_card hC4_ns
    have hge1 : ∀ z ∈ C4, 1 ≤ (outN D z ∩ C4).card := fun z hz => Finset.card_pos.mpr (hC4_ns z hz)
    have hsp := add_sum_erase C4 (fun z => (outN D z ∩ C4).card) hc
    have hrest : 3 ≤ ∑ z ∈ C4.erase c, (outN D z ∩ C4).card := by
      calc 3 = ∑ _z ∈ C4.erase c, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hc, hC4_card]
        _ ≤ ∑ z ∈ C4.erase c, (outN D z ∩ C4).card := sum_le_sum fun z hz => hge1 z (mem_erase.mp hz).2
    have h1 : (outN D c ∩ C4).card = 1 := by have := hge1 c hc; omega
    have hset : outN D c ∩ B = outN D c ∩ C4 := by
      ext z; simp only [mem_inter, mem_outN, C4, mem_erase]
      constructor
      · rintro ⟨hcz, hzB⟩; exact ⟨hcz, fun h => hno_C4w0 c hc (h ▸ hcz), hzB⟩
      · rintro ⟨hcz, _, hzB⟩; exact ⟨hcz, hzB⟩
    rw [hset, h1]
  have hC4_B1 : ∀ c ∈ C4, c ∈ B1 := fun c hc => mem_filter.mpr ⟨(mem_erase.mp hc).2, hC4_deg1 c hc⟩
  have hout_sdiff_sub : ∀ w ∈ B, outN D w \ B ⊆ E := fun w hw e he =>
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hw, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
  rcases hdich with hE_trap | ⟨_, hB1_Tplus⟩
  · -- `E ∈ T_5`: `|N₂⁺(w0)| ≥ 7`, so `1 ≤ d*(w0)`!
    left
    obtain ⟨hF5, hE1_ge3, hE1_allF, _, _, _, _, _⟩ := r6_trap5_struct hf hreg hE_trap
    let F := extOutN D E
    let E1 := E.filter fun e => (outN D e ∩ E).card = 1
    let Ew := outN D w0 ∩ E
    have hEw_eq : outN D w0 \ B = Ew := by
      ext e; simp only [mem_sdiff, Ew, mem_inter]
      constructor
      · rintro ⟨hwe, heB⟩; exact ⟨hwe, hout_sdiff_sub w0 hw0B (mem_sdiff.mpr ⟨hwe, heB⟩)⟩
      · rintro ⟨hwe, heE⟩; exact ⟨hwe, (mem_sdiff.mp heE).2⟩
    have hEw2 : Ew.card = 2 := by
      have hsd := card_sdiff_add_card_inter (outN D w0) B
      rw [hreg w0, hw0_deg4, hEw_eq] at hsd; omega
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by omega : 0 < C4.card)
    have hE_sdiff_N2 : E \ Ew ⊆ secondOutN D w0 := fun e he => by
      obtain ⟨heE, he_notEw⟩ := mem_sdiff.mp he
      refine mem_secondOutN.mpr ⟨fun h => (mem_sdiff.mp heE).2 (h ▸ hw0B), ?_, c0,
        hw0_allC4 c0 hc0, hB1_allE c0 (hC4_B1 c0 hc0) e heE⟩
      intro hwe; exact he_notEw (mem_inter.mpr ⟨mem_outN.mpr hwe, heE⟩)
    have hE_sdiff_3 : (E \ Ew).card = 3 := by
      rw [card_sdiff_of_subset inter_subset_right, hE5, hEw2]
    have hw0_Tplus : 7 ≤ (secondOutN D w0).card := by
      by_cases hhit : (Ew ∩ E1).Nonempty
      · obtain ⟨e1, he1⟩ := hhit
        have hF_sub : F ⊆ secondOutN D w0 := fun f hfF => by
          have hf_notE : f ∉ E := (mem_sdiff.mp hfF).2
          obtain ⟨e', he'E, he'f⟩ := mem_biUnion.mp (mem_sdiff.mp hfF).1
          have hf_notB : f ∉ B := fun hfB => hno_EB e' he'E f hfB (mem_outN.mp he'f)
          refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hw0B), ?_, e1,
            mem_outN.mp (mem_inter.mp (mem_inter.mp he1).1).1, hE1_allF e1 (mem_inter.mp he1).2 f hfF⟩
          intro hwf; exact hf_notE (hout_sdiff_sub w0 hw0B (mem_sdiff.mpr ⟨mem_outN.mpr hwf, hf_notB⟩))
        have hdj : Disjoint (E \ Ew) F :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
        have hle := card_le_card (union_subset hE_sdiff_N2 hF_sub)
        rw [card_union_of_disjoint hdj, hE_sdiff_3, hF5] at hle; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hhit
        have hdj : Disjoint Ew E1 := Finset.disjoint_iff_inter_eq_empty.mpr hhit
        have hle_u := card_le_card (union_subset inter_subset_right (filter_subset _ _) : Ew ∪ E1 ⊆ E)
        rw [card_union_of_disjoint hdj, hE5] at hle_u
        have hE1_3ge : 3 ≤ E1.card := hE1_ge3
        have hE1_3 : E1.card = 3 := by omega
        obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < Ew.card)
        have he0E : e0 ∈ E := (mem_inter.mp he0).2
        have he0_deg2 : (outN D e0 ∩ E).card = 2 := by
          rcases threeFree_card_five_noSink_classify hf hE5 hE_trap.2.1 with h1 | h2 | h3
          · exfalso
            obtain ⟨ecyc, ey, heinj, _, hEeq, _, heOut, _, _⟩ := h1
            change E = insert ey (univ.image ecyc) at hEeq
            have hsub : univ.image ecyc ⊆ E1 := fun z hz => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp hz
              exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_of_mem hz, by rw [heOut i, card_singleton]⟩
            have := card_le_card hsub; rw [card_image_of_injective _ heinj, card_univ, Fintype.card_fin] at this; omega
          · exfalso
            obtain ⟨ecyc, ey, heinj, hey_notC, hEeq, _, _, _, heyOut, he0Out, he1Out, _, he3Out⟩ := h2
            change E = insert ey (univ.image ecyc) at hEeq
            have hsub : insert ey {ecyc 0, ecyc 1, ecyc 3} ⊆ E1 := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_self _ _, by rw [heyOut, card_singleton]⟩
              · exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_of_mem (mem_image_of_mem ecyc (mem_univ 0)), by rw [he0Out, card_singleton]⟩
              · exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_of_mem (mem_image_of_mem ecyc (mem_univ 1)), by rw [he1Out, card_singleton]⟩
              · exact mem_filter.mpr ⟨hEeq.symm ▸ mem_insert_of_mem (mem_image_of_mem ecyc (mem_univ 3)), by rw [he3Out, card_singleton]⟩
            have hne01 : ecyc 0 ≠ ecyc 1 := fun h => by have := heinj h; simp at this
            have hne03 : ecyc 0 ≠ ecyc 3 := fun h => by have := heinj h; simp at this
            have hne13 : ecyc 1 ≠ ecyc 3 := fun h => by have := heinj h; simp at this
            have hney : ey ∉ ({ecyc 0, ecyc 1, ecyc 3} : Finset V) := fun h => by
              simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl <;> exact hey_notC (mem_image_of_mem ecyc (mem_univ _))
            have hc4 : (insert ey ({ecyc 0, ecyc 1, ecyc 3} : Finset V)).card = 4 := by
              rw [card_insert_of_notMem hney, card_insert_of_notMem (by simp [hne01, hne03]), card_pair hne13]
            have := card_le_card hsub; omega
          · obtain ⟨ecyc, heinj, hEeq, _, heOut, _⟩ := h3
            change E = univ.image ecyc at hEeq
            rw [hEeq] at he0E; obtain ⟨i, _, rfl⟩ := mem_image.mp he0E
            rw [heOut i]; split_ifs with hP
            · exact card_pair fun h => by have := congrArg Fin.val (heinj h); dsimp only at this; omega
            · exfalso
              have he0E1 : ecyc i ∈ E1 := mem_filter.mpr ⟨hEeq.symm ▸ mem_image_of_mem ecyc (mem_univ i),
                by rw [heOut i]; simp only [hP, ↓reduceIte, card_singleton]⟩
              exact Finset.disjoint_left.mp hdj he0 he0E1
        have hF4_sub : outN D e0 \ E ⊆ secondOutN D w0 := fun f hf0 => by
          obtain ⟨hf0', hf_notE⟩ := mem_sdiff.mp hf0
          have hf_notB : f ∉ B := fun hfB => hno_EB e0 he0E f hfB (mem_outN.mp hf0')
          refine mem_secondOutN.mpr ⟨fun h => hf_notB (h ▸ hw0B), ?_, e0,
            mem_outN.mp (mem_inter.mp he0).1, mem_outN.mp hf0'⟩
          intro hwf; exact hf_notE (hout_sdiff_sub w0 hw0B (mem_sdiff.mpr ⟨mem_outN.mpr hwf, hf_notB⟩))
        have hdj_EF : Disjoint (E \ Ew) (outN D e0 \ E) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
        have hsd0 := card_sdiff_add_card_inter (outN D e0) E
        rw [hreg e0, he0_deg2] at hsd0
        have hle := card_le_card (union_subset hE_sdiff_N2 hF4_sub)
        rw [card_union_of_disjoint hdj_EF, hE_sdiff_3] at hle; omega
    refine dStarR6_good_ge_of_ge hf hreg (by omega) (by norm_num) ?_
    have h7R : (7 : ℝ) ≤ ((secondOutN D w0).card : ℝ) := by exact_mod_cast hw0_Tplus
    have hnn : 0 ≤ ∑ w ∈ outN D w0, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
    linarith
  · -- `E ∉ T_5`: `C4 ⊆ B1 ⊆ T_+`, so `d*(C4) ≥ 6/5`, `d*(w0) ≥ 4/5`, and `∑_B d* ≥ 28/5`!
    right
    have hC4_nobad : ∀ c ∈ C4, (secondOutN D c).card ≠ 5 := fun c hc => by
      have := hB_ge6 c (mem_erase.mp hc).2; omega
    have hC4_ge : ∀ c ∈ C4, (6 / 5 : ℝ) ≤ dStarR6 D c := fun c hc => by
      have h := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < C4.card))
        hC4_ns hC4_nobad (c := (1 : ℝ)) (by norm_num) fun z hz => by
          have h7R : (7 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hB1_Tplus z (hC4_B1 z hz)
          have hnn : 0 ≤ ∑ w ∈ outN D z \ C4, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
          linarith
      have hc' := h c hc; linarith
    have hC4_sum : (24 / 5 : ℝ) ≤ ∑ c ∈ C4, dStarR6 D c := by
      calc (24 / 5 : ℝ) = ∑ _c ∈ C4, (6 / 5 : ℝ) := by rw [sum_const, nsmul_eq_mul, hC4_card]; norm_num
        _ ≤ ∑ c ∈ C4, dStarR6 D c := sum_le_sum hC4_ge
    have hw0_ge : (4 / 5 : ℝ) ≤ dStarR6 D w0 := by
      have hne5 : (secondOutN D w0).card ≠ 5 := by have := hB_ge6 w0 hw0B; omega
      refine dStarR6_good_ge_of_ge hf hreg hne5 (by norm_num) ?_
      have h6R : (6 : ℝ) ≤ ((secondOutN D w0).card : ℝ) := by exact_mod_cast hB_ge6 w0 hw0B
      have hsub : C4 ⊆ outN D w0 := fun c hc => mem_outN.mpr (hw0_allC4 c hc)
      have hsum_le : (24 / 5 : ℝ) ≤ ∑ w ∈ outN D w0, dStarR6 D w :=
        hC4_sum.trans (sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => dStarR6_nonneg hf hreg w)
      linarith
    refine ⟨hw0_ge, ?_⟩
    rw [← add_sum_erase B (dStarR6 D) hw0B]
    change (28 / 5 : ℝ) ≤ dStarR6 D w0 + ∑ c ∈ C4, dStarR6 D c
    linarith

/-- **Lemma 3B.1 (`thm:r6-complete`(iii)(a)):**
Any `6`-vertex `3`-free induced subdigraph `H` with `δ⁺(H) ≥ 1` and `δ⁻(H) ≥ 1` satisfies:
1. `Δ⁺(H) ≤ 3`,
2. every `w ∈ H_3` has `d⁻_H(w) = 1` and an out-neighbor `y* ∈ N⁺_H(w) ∩ H_1`,
3. `|H_3| ≤ 2`,
4. `|H_3| ≤ |H_1|`,
5. `e(H) ≤ 12`. -/
lemma r6_sc6_struct {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) {H : Finset V} (hH6 : H.card = 6)
    (hH_out : ∀ x ∈ H, (outN D x ∩ H).Nonempty)
    (hH_in : ∀ x ∈ H, (inN D x ∩ H).Nonempty) :
    let H1 := H.filter fun x => (outN D x ∩ H).card = 1
    let H3 := H.filter fun x => (outN D x ∩ H).card = 3
    (∀ x ∈ H, (outN D x ∩ H).card ≤ 3) ∧
    (∀ w ∈ H3, (inN D w ∩ H).card = 1 ∧ ∃ yStar ∈ outN D w ∩ H, yStar ∈ H1) ∧
    H3.card ≤ 2 ∧
    H3.card ≤ H1.card ∧
    (∑ x ∈ H, (outN D x ∩ H).card) ≤ 12 := by
  intro H1 H3
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hmax3 : ∀ x ∈ H, (outN D x ∩ H).card ≤ 3 := fun x hx => by
    by_contra hgt
    have hge4 : 4 ≤ (outN D x ∩ H).card := by omega
    have hsub_er : outN D x ∩ H ⊆ H.erase x := fun y hy =>
      mem_erase.mpr ⟨fun h => by
        have h1 := mem_outN.mp (mem_inter.mp hy).1
        exact isQFree_irrefl (by omega) hf2 x (h ▸ h1), (mem_inter.mp hy).2⟩
    have hle5 : (outN D x ∩ H).card ≤ 5 := by
      have := card_le_card hsub_er; rw [card_erase_of_mem hx, hH6] at this; exact this
    by_cases h5 : (outN D x ∩ H).card = 5
    · have heq : outN D x ∩ H = H.erase x :=
        Finset.eq_of_subset_of_card_le hsub_er (by rw [card_erase_of_mem hx, hH6, h5])
      obtain ⟨z, hz⟩ := hH_in x hx
      have hzx : z ≠ x := fun h => by
        have h1 := mem_inN.mp (mem_inter.mp hz).1
        exact isQFree_irrefl (by omega) hf2 x (h ▸ h1)
      have hzm : z ∈ outN D x ∩ H := heq.symm ▸ mem_erase.mpr ⟨hzx, (mem_inter.mp hz).2⟩
      exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hzm).1) (mem_inN.mp (mem_inter.mp hz).1)
    · have h4 : (outN D x ∩ H).card = 4 := by omega
      have hsd1 : (H.erase x \ (outN D x ∩ H)).card = 1 := by
        rw [card_sdiff_of_subset hsub_er, card_erase_of_mem hx, hH6, h4]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsd1
      have hzH : z ∈ H := (mem_erase.mp (mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)).1).2
      have hzx : z ≠ x := (mem_erase.mp (mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)).1).1
      have hz_notOut : z ∉ outN D x ∩ H := (mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)).2
      obtain ⟨u, hu⟩ := hH_in x hx
      have huz : u = z := by
        have hux : u ≠ x := fun h => by
          have h1 := mem_inN.mp (mem_inter.mp hu).1
          exact isQFree_irrefl (by omega) hf2 x (h ▸ h1)
        have hu_notOut : u ∉ outN D x ∩ H := fun hm =>
          isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hm).1) (mem_inN.mp (mem_inter.mp hu).1)
        have hm : u ∈ H.erase x \ (outN D x ∩ H) := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hux, (mem_inter.mp hu).2⟩, hu_notOut⟩
        rw [hz_eq, mem_singleton] at hm; exact hm
      have hDzx : D z x := huz ▸ mem_inN.mp (mem_inter.mp hu).1
      obtain ⟨v, hv⟩ := hH_in z hzH
      have hvz : D v z := mem_inN.mp (mem_inter.mp hv).1
      have hvH : v ∈ H := (mem_inter.mp hv).2
      have hv_nez : v ≠ z := fun h => isQFree_irrefl (by omega) hf2 z (h ▸ hvz)
      have hv_nex : v ≠ x := fun h => hz_notOut (mem_inter.mpr ⟨mem_outN.mpr (h ▸ hvz), hzH⟩)
      have hv_inOut : v ∈ outN D x ∩ H := by
        by_contra hnot
        have hm : v ∈ H.erase x \ (outN D x ∩ H) := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv_nex, hvH⟩, hnot⟩
        rw [hz_eq, mem_singleton] at hm; exact hv_nez hm
      exact isQFree_no_tri hf (mem_outN.mp (mem_inter.mp hv_inOut).1) hvz hDzx
  -- Core local structure around any `w ∈ H3`!
  have hw_local : ∀ w ∈ H3,
      ∃ (y1 y2 yStar r1 r2 : V),
        H = {w, y1, y2, yStar, r1, r2} ∧
        outN D w ∩ H = {y1, y2, yStar} ∧
        yStar ∈ H1 ∧ outN D yStar ∩ H = {r1} ∧
        inN D w ∩ H = {r2} ∧ D r1 r2 ∧
        y2 ∉ H3 ∧ r1 ∉ H3 ∧ ¬ D r2 yStar ∧
        (y1 ∈ H3 → r1 ∈ H1 ∧ r1 ≠ yStar ∧ r2 ∉ H3) := by
    intro w hw
    have hwH : w ∈ H := (mem_filter.mp hw).1
    have hw3 : (outN D w ∩ H).card = 3 := (mem_filter.mp hw).2
    let A := outN D w ∩ H
    have hA3 : A.card = 3 := hw3
    obtain ⟨yStar, hyStarA, hyStar0⟩ := threeFree_card_le_three_exists_sink hf
      (Finset.card_pos.mp (by omega : 0 < A.card)) (by omega)
    let A2 := A.erase yStar
    have hA2_2 : A2.card = 2 := by rw [card_erase_of_mem hyStarA, hw3]
    obtain ⟨y2, hy2A2, hy20⟩ := threeFree_card_le_three_exists_sink hf
      (Finset.card_pos.mp (by omega : 0 < A2.card)) (by omega)
    let A1 := A2.erase y2
    have hA1_1 : A1.card = 1 := by rw [card_erase_of_mem hy2A2, hA2_2]
    obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hA1_1
    have hy1A1 : y1 ∈ A1 := hy1_eq ▸ mem_singleton_self y1
    have hy2A : y2 ∈ A := (mem_erase.mp hy2A2).2
    have hy2_nes : y2 ≠ yStar := (mem_erase.mp hy2A2).1
    have hy1A2 : y1 ∈ A2 := (mem_erase.mp hy1A1).2
    have hy1_ne2 : y1 ≠ y2 := (mem_erase.mp hy1A1).1
    have hy1A : y1 ∈ A := (mem_erase.mp hy1A2).2
    have hy1_nes : y1 ≠ yStar := (mem_erase.mp hy1A2).1
    have hAeq : A = {y1, y2, yStar} := by
      ext z; simp only [mem_insert, mem_singleton]
      constructor
      · intro hz
        by_cases hys : z = yStar
        · exact Or.inr (Or.inr hys)
        · by_cases hy2' : z = y2
          · exact Or.inr (Or.inl hy2')
          · left; exact mem_singleton.mp (hy1_eq ▸ mem_erase.mpr ⟨hy2', mem_erase.mpr ⟨hys, hz⟩⟩)
      · rintro (rfl | rfl | rfl) <;> assumption
    have hw_notA : w ∉ A := fun hm => isQFree_irrefl (by omega) hf2 w (mem_outN.mp (mem_inter.mp hm).1)
    let R := H \ insert w A
    have hsub_wA : insert w A ⊆ H := insert_subset hwH inter_subset_right
    have hR2 : R.card = 2 := by rw [card_sdiff_of_subset hsub_wA, card_insert_of_notMem hw_notA, hw3, hH6]
    have hysH : yStar ∈ H := (mem_inter.mp hyStarA).2
    have hys_subR : outN D yStar ∩ H ⊆ R := fun z hz => by
      have hzH := (mem_inter.mp hz).2
      have hysz := mem_outN.mp (mem_inter.mp hz).1
      refine mem_sdiff.mpr ⟨hzH, fun hm => ?_⟩
      rcases mem_insert.mp hm with rfl | hzA
      · exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hyStarA).1) hysz
      · have : z ∈ outN D yStar ∩ A := mem_inter.mpr ⟨(mem_inter.mp hz).1, hzA⟩
        rw [hyStar0] at this; exact Finset.notMem_empty z this
    have hys_deg1 : (outN D yStar ∩ H).card = 1 := by
      have hge1 := Finset.card_pos.mpr (hH_out yStar hysH)
      have hle2 : (outN D yStar ∩ H).card ≤ 2 := (card_le_card hys_subR).trans hR2.le
      by_contra hne1
      have h2 : (outN D yStar ∩ H).card = 2 := by omega
      have heqR : outN D yStar ∩ H = R := Finset.eq_of_subset_of_card_le hys_subR (by rw [h2, hR2])
      obtain ⟨z, hz⟩ := hH_in w hwH
      have hzw : D z w := mem_inN.mp (mem_inter.mp hz).1
      have hzH : z ∈ H := (mem_inter.mp hz).2
      have hz_notwA : z ∉ insert w A := fun hm => by
        rcases mem_insert.mp hm with hzw' | hzA
        · exact isQFree_irrefl (by omega) hf2 w (hzw' ▸ hzw)
        · exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hzA).1) hzw
      have hzR : z ∈ R := mem_sdiff.mpr ⟨hzH, hz_notwA⟩
      have hysz : D yStar z := mem_outN.mp (mem_inter.mp (heqR.symm ▸ hzR)).1
      exact isQFree_no_tri hf (mem_outN.mp (mem_inter.mp hyStarA).1) hysz hzw
    obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp hys_deg1
    have hr1_out : r1 ∈ outN D yStar ∩ H := hr1_eq ▸ mem_singleton_self r1
    have hr1R : r1 ∈ R := hys_subR hr1_out
    have hRer1 : (R.erase r1).card = 1 := by rw [card_erase_of_mem hr1R, hR2]
    obtain ⟨r2, hr2_eq⟩ := Finset.card_eq_one.mp hRer1
    have hr2_er : r2 ∈ R.erase r1 := hr2_eq ▸ mem_singleton_self r2
    have hr2R : r2 ∈ R := (mem_erase.mp hr2_er).2
    have hr2_ne1 : r2 ≠ r1 := (mem_erase.mp hr2_er).1
    have hReq : R = {r1, r2} := by
      ext z; simp only [mem_insert, mem_singleton]
      constructor
      · intro hz
        by_cases h1 : z = r1
        · exact Or.inl h1
        · right; exact mem_singleton.mp (hr2_eq ▸ mem_erase.mpr ⟨h1, hz⟩)
      · rintro (rfl | rfl) <;> assumption
    have hHeq : H = {w, y1, y2, yStar, r1, r2} := by
      ext z; simp only [mem_insert, mem_singleton]
      constructor
      · intro hz
        by_cases hm : z ∈ insert w A
        · rcases mem_insert.mp hm with rfl | hzA
          · exact Or.inl rfl
          · rw [hAeq] at hzA; simp only [mem_insert, mem_singleton] at hzA; tauto
        · have hzR : z ∈ R := mem_sdiff.mpr ⟨hz, hm⟩
          rw [hReq] at hzR; simp only [mem_insert, mem_singleton] at hzR; tauto
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hwH
        · exact (mem_inter.mp hy1A).2
        · exact (mem_inter.mp hy2A).2
        · exact hysH
        · exact (mem_sdiff.mp hr1R).1
        · exact (mem_sdiff.mp hr2R).1
    have hys_r1 : D yStar r1 := mem_outN.mp (mem_inter.mp hr1_out).1
    have hnot_r1w : ¬ D r1 w := isQFree_no_tri hf (mem_outN.mp (mem_inter.mp hyStarA).1) hys_r1
    have hin_w_eq : inN D w ∩ H = {r2} := by
      have hsub : inN D w ∩ H ⊆ {r2} := fun z hz => by
        have hzw := mem_inN.mp (mem_inter.mp hz).1
        have hzH := (mem_inter.mp hz).2
        have hzR : z ∈ R := mem_sdiff.mpr ⟨hzH, fun hm => by
          rcases mem_insert.mp hm with hzw' | hzA
          · exact isQFree_irrefl (by omega) hf2 w (hzw' ▸ hzw)
          · exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hzA).1) hzw⟩
        rw [hReq] at hzR
        rcases mem_insert.mp hzR with rfl | h2
        · exact absurd hzw hnot_r1w
        · exact h2
      exact Finset.eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact Finset.card_pos.mpr (hH_in w hwH))
    have hr2_w : D r2 w := mem_inN.mp (mem_inter.mp (hin_w_eq.symm ▸ mem_singleton_self r2)).1
    have hr2H : r2 ∈ H := (mem_sdiff.mp hr2R).1
    have hnot_Ar2 : ∀ a ∈ A, ¬ D a r2 := fun a ha har2 =>
      isQFree_no_tri hf hr2_w (mem_outN.mp (mem_inter.mp ha).1) har2
    have hr1_r2 : D r1 r2 := by
      obtain ⟨z, hz⟩ := hH_in r2 hr2H
      have hzr2 := mem_inN.mp (mem_inter.mp hz).1
      have hzH := (mem_inter.mp hz).2
      have hzr1 : z = r1 := by
        by_cases hm : z ∈ insert w A
        · exfalso
          rcases mem_insert.mp hm with rfl | hzA
          · exact isQFree_asymm (le_refl 2) hf2 hr2_w hzr2
          · exact hnot_Ar2 z hzA hzr2
        · have hzR : z ∈ R := mem_sdiff.mpr ⟨hzH, hm⟩
          rw [hReq] at hzR
          rcases mem_insert.mp hzR with rfl | h2
          · rfl
          · rw [mem_singleton.mp h2] at hzr2; exact absurd hzr2 (isQFree_irrefl (by omega) hf2 r2)
      exact hzr1 ▸ hzr2
    have hy2H : y2 ∈ H := (mem_inter.mp hy2A).2
    have hy2_sub : outN D y2 ∩ H ⊆ {yStar, r1} := fun z hz => by
      have hy2z := mem_outN.mp (mem_inter.mp hz).1
      have hzH := (mem_inter.mp hz).2
      rw [hHeq] at hzH; simp only [mem_insert, mem_singleton] at hzH ⊢
      rcases hzH with hzw | hzy1 | hzy2 | hzys | hzr1 | hzr2
      · exact absurd (hzw ▸ hy2z) (isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hy2A).1))
      · exfalso
        have : y1 ∈ outN D y2 ∩ A2 := mem_inter.mpr ⟨hzy1 ▸ (mem_inter.mp hz).1, hy1A2⟩
        rw [hy20] at this; exact Finset.notMem_empty y1 this
      · exact absurd (hzy2 ▸ hy2z) (isQFree_irrefl (by omega) hf2 y2)
      · exact Or.inl hzys
      · exact Or.inr hzr1
      · exact absurd (hzr2 ▸ hy2z) (hnot_Ar2 y2 hy2A)
    have hy2_notH3 : y2 ∉ H3 := fun hm => by
      have h3 := (mem_filter.mp hm).2
      have hle2 := (card_le_card hy2_sub).trans card_le_two
      omega
    have hnot_r1y2 : ¬ D r1 y2 := fun hr1y2 => by
      obtain ⟨z, hz⟩ := hH_out y2 hy2H
      have hz2 := hy2_sub hz
      rcases mem_insert.mp hz2 with hys | hr1'
      · exact isQFree_no_tri hf hys_r1 hr1y2 (hys ▸ mem_outN.mp (mem_inter.mp hz).1)
      · exact isQFree_asymm (le_refl 2) hf2 hr1y2 (mem_singleton.mp hr1' ▸ mem_outN.mp (mem_inter.mp hz).1)
    have hr1H : r1 ∈ H := (mem_sdiff.mp hr1R).1
    have hr1_sub : outN D r1 ∩ H ⊆ {r2, y1} := fun z hz => by
      have hr1z := mem_outN.mp (mem_inter.mp hz).1
      have hzH := (mem_inter.mp hz).2
      rw [hHeq] at hzH; simp only [mem_insert, mem_singleton] at hzH ⊢
      rcases hzH with hzw | hzy1 | hzy2 | hzys | hzr1 | hzr2
      · exact absurd (hzw ▸ hr1z) hnot_r1w
      · exact Or.inr hzy1
      · exact absurd (hzy2 ▸ hr1z) hnot_r1y2
      · exact absurd (hzys ▸ hr1z) (isQFree_asymm (le_refl 2) hf2 hys_r1)
      · exact absurd (hzr1 ▸ hr1z) (isQFree_irrefl (by omega) hf2 r1)
      · exact Or.inl hzr2
    have hr1_notH3 : r1 ∉ H3 := fun hm => by
      have h3 := (mem_filter.mp hm).2
      have hle2 := (card_le_card hr1_sub).trans card_le_two
      omega
    have hnot_r2ys : ¬ D r2 yStar := isQFree_no_tri hf hys_r1 hr1_r2
    have hy1_case : y1 ∈ H3 → r1 ∈ H1 ∧ r1 ≠ yStar ∧ r2 ∉ H3 := by
      intro hy1H3
      have hy1_3 := (mem_filter.mp hy1H3).2
      have hy1_sub : outN D y1 ∩ H ⊆ {y2, yStar, r1} := fun z hz => by
        have hy1z := mem_outN.mp (mem_inter.mp hz).1
        have hzH := (mem_inter.mp hz).2
        rw [hHeq] at hzH; simp only [mem_insert, mem_singleton] at hzH ⊢
        rcases hzH with hzw | hzy1 | hzy2 | hzys | hzr1 | hzr2
        · exact absurd (hzw ▸ hy1z) (isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hy1A).1))
        · exact absurd (hzy1 ▸ hy1z) (isQFree_irrefl (by omega) hf2 y1)
        · exact Or.inl hzy2
        · exact Or.inr (Or.inl hzys)
        · exact Or.inr (Or.inr hzr1)
        · exact absurd (hzr2 ▸ hy1z) (hnot_Ar2 y1 hy1A)
      have h3_card : ({y2, yStar, r1} : Finset V).card = 3 := by
        have hy2_ner1 : y2 ≠ r1 := fun h => (mem_sdiff.mp hr1R).2 (mem_insert_of_mem (h ▸ hy2A))
        have hys_ner1 : yStar ≠ r1 := fun h => (mem_sdiff.mp hr1R).2 (mem_insert_of_mem (h ▸ hyStarA))
        rw [card_insert_of_notMem (by simp [hy2_nes, hy2_ner1]), card_pair hys_ner1]
      have hy1_eq' : outN D y1 ∩ H = {y2, yStar, r1} :=
        Finset.eq_of_subset_of_card_le hy1_sub (by rw [hy1_3, h3_card])
      have hy1_r1 : D y1 r1 :=
        mem_outN.mp (mem_inter.mp (hy1_eq'.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self r1)))).1
      have hr1_eq_r2 : outN D r1 ∩ H = {r2} := by
        have hsub : outN D r1 ∩ H ⊆ {r2} := fun z hz => by
          rcases mem_insert.mp (hr1_sub hz) with hzr2 | hy1'
          · exact mem_singleton.mpr hzr2
          · exact absurd (mem_singleton.mp hy1' ▸ mem_outN.mp (mem_inter.mp hz).1)
              (isQFree_asymm (le_refl 2) hf2 hy1_r1)
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact Finset.card_pos.mpr (hH_out r1 hr1H))
      have hr1H1 : r1 ∈ H1 := mem_filter.mpr ⟨hr1H, by rw [hr1_eq_r2, card_singleton]⟩
      have hr1_neys : r1 ≠ yStar := fun h => (mem_sdiff.mp hr1R).2 (mem_insert_of_mem (h ▸ hyStarA))
      have hr2_sub : outN D r2 ∩ H ⊆ {w, y2} := fun z hz => by
        have hr2z := mem_outN.mp (mem_inter.mp hz).1
        have hzH := (mem_inter.mp hz).2
        rw [hHeq] at hzH; simp only [mem_insert, mem_singleton] at hzH ⊢
        rcases hzH with hzw | hzy1 | hzy2 | hzys | hzr1 | hzr2
        · exact Or.inl hzw
        · exact absurd (hzy1 ▸ hr2z) (isQFree_no_tri hf hy1_r1 hr1_r2)
        · exact Or.inr hzy2
        · exact absurd (hzys ▸ hr2z) hnot_r2ys
        · exact absurd (hzr1 ▸ hr2z) (isQFree_asymm (le_refl 2) hf2 hr1_r2)
        · exact absurd (hzr2 ▸ hr2z) (isQFree_irrefl (by omega) hf2 r2)
      have hr2_notH3 : r2 ∉ H3 := fun hm => by
        have h3 := (mem_filter.mp hm).2
        have hle2 := (card_le_card hr2_sub).trans card_le_two
        omega
      exact ⟨hr1H1, hr1_neys, hr2_notH3⟩
    exact ⟨y1, y2, yStar, r1, r2, hHeq, hAeq, mem_filter.mpr ⟨hysH, hys_deg1⟩, hr1_eq,
      hin_w_eq, hr1_r2, hy2_notH3, hr1_notH3, hnot_r2ys, hy1_case⟩
  have hH3_props : ∀ w ∈ H3, (inN D w ∩ H).card = 1 ∧ ∃ yStar ∈ outN D w ∩ H, yStar ∈ H1 := fun w hw => by
    obtain ⟨_, _, yStar, _, _, _, hAeq, hysH1, _, hinw, _, _, _, _, _⟩ := hw_local w hw
    exact ⟨by rw [hinw, card_singleton], yStar, hAeq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self yStar)), hysH1⟩
  have hH3_bounds : H3.card ≤ 2 ∧ H3.card ≤ H1.card := by
    by_cases hH3_ne : H3.Nonempty
    · obtain ⟨w, hw⟩ := hH3_ne
      obtain ⟨y1, y2, yStar, r1, r2, hHeq, _, hysH1, _, _, _, hy2n, hr1n, hnot_r2ys, hy1_case⟩ := hw_local w hw
      have hys_notH3 : yStar ∉ H3 := fun hm => by
        have h1 := (mem_filter.mp hysH1).2; have h3 := (mem_filter.mp hm).2; omega
      by_cases hy13 : y1 ∈ H3
      · obtain ⟨hr1H1, hr1_neys, hr2n⟩ := hy1_case hy13
        have hsub : H3 ⊆ {w, y1} := fun z hz => by
          have hzH := (mem_filter.mp hz).1
          rw [hHeq] at hzH; simp only [mem_insert, mem_singleton] at hzH ⊢
          rcases hzH with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz hy2n
          · exact absurd hz hys_notH3
          · exact absurd hz hr1n
          · exact absurd hz hr2n
        have hH1_sub : {r1, yStar} ⊆ H1 := insert_subset hr1H1 (singleton_subset_iff.mpr hysH1)
        have hle2 := (card_le_card hsub).trans card_le_two
        have hge2 : 2 ≤ H1.card := (card_pair hr1_neys).symm.le.trans (card_le_card hH1_sub)
        exact ⟨hle2, by omega⟩
      · have hsub : H3 ⊆ {w, r2} := fun z hz => by
          have hzH := (mem_filter.mp hz).1
          rw [hHeq] at hzH; simp only [mem_insert, mem_singleton] at hzH ⊢
          rcases hzH with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz hy13
          · exact absurd hz hy2n
          · exact absurd hz hys_notH3
          · exact absurd hz hr1n
          · exact Or.inr rfl
        have hle2 := (card_le_card hsub).trans card_le_two
        by_cases hr23 : r2 ∈ H3
        · obtain ⟨_, yStar2, hy2_out, hy2H1⟩ := hH3_props r2 hr23
          have hne : yStar2 ≠ yStar := fun h => hnot_r2ys (h ▸ mem_outN.mp (mem_inter.mp hy2_out).1)
          have hge2 : 2 ≤ H1.card := (card_pair hne).symm.le.trans
            (card_le_card (insert_subset hy2H1 (singleton_subset_iff.mpr hysH1)))
          exact ⟨hle2, by omega⟩
        · have hsub1 : H3 ⊆ {w} := fun z hz => by
            rcases mem_insert.mp (hsub hz) with hzw | hr2'
            · exact mem_singleton.mpr hzw
            · exact absurd (mem_singleton.mp hr2' ▸ hz) hr23
          have hle1 : H3.card ≤ 1 := (card_le_card hsub1).trans (by simp)
          have hge1 : 1 ≤ H1.card := Finset.card_pos.mpr ⟨yStar, hysH1⟩
          exact ⟨by omega, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hH3_ne
      rw [hH3_ne, card_empty]; omega
  have he_le12 : (∑ x ∈ H, (outN D x ∩ H).card) ≤ 12 := by
    let H2 := H.filter fun x => (outN D x ∩ H).card = 2
    have hcov : H = H1 ∪ (H2 ∪ H3) := by
      ext x; simp only [mem_union, H1, H2, H3, mem_filter]
      constructor
      · intro hx
        have hge1 := Finset.card_pos.mpr (hH_out x hx)
        have hle3 := hmax3 x hx
        have hcases : (outN D x ∩ H).card = 1 ∨ (outN D x ∩ H).card = 2 ∨ (outN D x ∩ H).card = 3 := by omega
        rcases hcases with h1 | h2 | h3
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr (Or.inl ⟨hx, h2⟩)
        · exact Or.inr (Or.inr ⟨hx, h3⟩)
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdj23 : Disjoint H2 H3 := Finset.disjoint_left.mpr fun x h2 h3 => by
      have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
    have hdj1 : Disjoint H1 (H2 ∪ H3) := Finset.disjoint_left.mpr fun x h1 h23 => by
      have := (mem_filter.mp h1).2
      rcases mem_union.mp h23 with h2 | h3
      · have := (mem_filter.mp h2).2; omega
      · have := (mem_filter.mp h3).2; omega
    have hcard_sp : H.card = H1.card + (H2.card + H3.card) := by
      conv_lhs => rw [hcov]
      rw [card_union_of_disjoint hdj1, card_union_of_disjoint hdj23]
    have hsum_sp : (∑ x ∈ H, (outN D x ∩ H).card) = H1.card + 2 * H2.card + 3 * H3.card := by
      have s1 : ∑ x ∈ H1, (outN D x ∩ H).card = H1.card := by
        rw [sum_congr rfl fun x hx => (mem_filter.mp hx).2, sum_const, smul_eq_mul, mul_one]
      have s2 : ∑ x ∈ H2, (outN D x ∩ H).card = 2 * H2.card := by
        rw [sum_congr rfl fun x hx => (mem_filter.mp hx).2, sum_const, smul_eq_mul]; ring
      have s3 : ∑ x ∈ H3, (outN D x ∩ H).card = 3 * H3.card := by
        rw [sum_congr rfl fun x hx => (mem_filter.mp hx).2, sum_const, smul_eq_mul]; ring
      rw [Finset.sum_congr hcov fun _ _ => rfl, sum_union hdj1, sum_union hdj23, s1, s2, s3]
      ring
    omega
  exact ⟨hmax3, hH3_props, hH3_bounds.1, hH3_bounds.2, he_le12⟩

/-- **Lemma 3B.2 (Unique-Tail Lemma, `thm:r6-complete`(iii)(b)):**
In a `6`-vertex `3`-free `H = N⁺(u)` with `δ⁺(H) ≥ 1, δ⁻(H) ≥ 1` and `B = N₂⁺(u)` (`|B| = 5`):
1. Every arc `b → z` (`b ∈ B, z ∈ H`) forces `z ∈ H_2`, `N⁺_H(z) ⊆ H \ H_1`, `z → B \ {b}` complete,
   and `b` is the unique in-neighbor of `z` in `B`.
2. At most ONE vertex `b0 ∈ B` sends ANY arc into `H`. -/
lemma r6_sc6_unique_tail {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {H B : Finset V}
    (hH6 : H.card = 6) (hB5 : B.card = 5) (_hHB_disj : Disjoint H B)
    (hout_H_sub : ∀ x ∈ H, outN D x ⊆ H ∪ B)
    (hH_out : ∀ x ∈ H, (outN D x ∩ H).Nonempty)
    (hH_in : ∀ x ∈ H, (inN D x ∩ H).Nonempty) :
    (∀ b ∈ B, ∀ z ∈ H, D b z →
      (outN D z ∩ H).card = 2 ∧
      (∀ y ∈ outN D z ∩ H, 2 ≤ (outN D y ∩ H).card) ∧
      (∀ b' ∈ B, b' ≠ b → D z b') ∧
      (∀ b' ∈ B, D b' z → b' = b)) ∧
    (∀ b1 ∈ B, ∀ b2 ∈ B, ∀ z1 ∈ H, ∀ z2 ∈ H, D b1 z1 → D b2 z2 → b1 = b2) := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  obtain ⟨hmax3, hH3_props, _, _, _⟩ := r6_sc6_struct hf hH6 hH_out hH_in
  have hout_sdiff_B : ∀ x ∈ H, outN D x \ H ⊆ B := fun x hx w hw => by
    rcases mem_union.mp (hout_H_sub x hx (mem_sdiff.mp hw).1) with h1 | h2
    · exact absurd h1 (mem_sdiff.mp hw).2
    · exact h2
  have hmiss_ge2 : ∀ b ∈ B, ∀ x ∈ H, ¬ D x b → 2 ≤ (outN D x ∩ H).card := fun b hb x hx hnot => by
    have hsub : outN D x \ H ⊆ B.erase b := fun w hw =>
      mem_erase.mpr ⟨fun h => hnot (h ▸ mem_outN.mp (mem_sdiff.mp hw).1), hout_sdiff_B x hx hw⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hb, hB5] at hle
    have hsd := card_sdiff_add_card_inter (outN D x) H
    rw [hreg x] at hsd; omega
  have hpart1 : ∀ b ∈ B, ∀ z ∈ H, D b z →
      (outN D z ∩ H).card = 2 ∧
      (∀ y ∈ outN D z ∩ H, 2 ≤ (outN D y ∩ H).card) ∧
      (∀ b' ∈ B, b' ≠ b → D z b') ∧
      (∀ b' ∈ B, D b' z → b' = b) := by
    intro b hb z hz hbz
    have hnot_zb : ¬ D z b := isQFree_asymm (le_refl 2) hf2 hbz
    have hz_ge2 : 2 ≤ (outN D z ∩ H).card := hmiss_ge2 b hb z hz hnot_zb
    have hy_ge2 : ∀ y ∈ outN D z ∩ H, 2 ≤ (outN D y ∩ H).card := fun y hy =>
      hmiss_ge2 b hb y (mem_inter.mp hy).2 (isQFree_no_tri hf hbz (mem_outN.mp (mem_inter.mp hy).1))
    have hz_ne3 : (outN D z ∩ H).card ≠ 3 := fun hz3 => by
      obtain ⟨_, yStar, hyStar, hyStar1⟩ := hH3_props z (mem_filter.mpr ⟨hz, hz3⟩)
      have h1 := (mem_filter.mp hyStar1).2
      have h2 := hy_ge2 yStar hyStar
      omega
    have hz2 : (outN D z ∩ H).card = 2 := by have := hmax3 z hz; omega
    have hsd_eq : outN D z \ H = B.erase b := by
      have hsub : outN D z \ H ⊆ B.erase b := fun w hw =>
        mem_erase.mpr ⟨fun h => hnot_zb (h ▸ mem_outN.mp (mem_sdiff.mp hw).1), hout_sdiff_B z hz hw⟩
      have hsd := card_sdiff_add_card_inter (outN D z) H
      rw [hreg z, hz2] at hsd
      exact Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hb, hB5]; omega)
    have hall_b' : ∀ b' ∈ B, b' ≠ b → D z b' := fun b' hb' hne =>
      mem_outN.mp (mem_sdiff.mp (hsd_eq.symm ▸ mem_erase.mpr ⟨hne, hb'⟩)).1
    have huniq : ∀ b' ∈ B, D b' z → b' = b := fun b' hb' hb'z => by
      by_contra hne
      exact isQFree_asymm (le_refl 2) hf2 (hall_b' b' hb' hne) hb'z
    exact ⟨hz2, hy_ge2, hall_b', huniq⟩
  refine ⟨hpart1, ?_⟩
  intro b1 hb1 b2 hb2 z1 hz1 z2 hz2 h1 h2
  by_contra hne
  obtain ⟨hz1_2, hy1_ge2, _, huniq1⟩ := hpart1 b1 hb1 z1 hz1 h1
  obtain ⟨hz2_2, hy2_ge2, _, _⟩ := hpart1 b2 hb2 z2 hz2 h2
  have hz12 : z1 ≠ z2 := fun h => hne (huniq1 b2 hb2 (h ▸ h2)).symm
  let H1 := H.filter fun x => (outN D x ∩ H).card = 1
  have hH1_ne : H1.Nonempty := by
    obtain ⟨x0, hx0H, hx0le⟩ := r6_exists_deg_le_one hf hH6
    have hge1 := Finset.card_pos.mpr (hH_out x0 hx0H)
    exact ⟨x0, mem_filter.mpr ⟨hx0H, by omega⟩⟩
  let S1 := insert z1 (outN D z1 ∩ H)
  let S2 := insert z2 (outN D z2 ∩ H)
  have hS1_3 : S1.card = 3 := by
    rw [card_insert_of_notMem (fun hm => isQFree_irrefl (by omega) hf2 z1 (mem_outN.mp (mem_inter.mp hm).1)), hz1_2]
  have hS2_3 : S2.card = 3 := by
    rw [card_insert_of_notMem (fun hm => isQFree_irrefl (by omega) hf2 z2 (mem_outN.mp (mem_inter.mp hm).1)), hz2_2]
  have hS1_sub : S1 ⊆ H \ H1 := fun x hx => by
    rcases mem_insert.mp hx with rfl | hxO
    · exact mem_sdiff.mpr ⟨hz1, fun hm => by have := (mem_filter.mp hm).2; omega⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp hxO).2, fun hm => by have := (mem_filter.mp hm).2; have := hy1_ge2 x hxO; omega⟩
  have hS2_sub : S2 ⊆ H \ H1 := fun x hx => by
    rcases mem_insert.mp hx with rfl | hxO
    · exact mem_sdiff.mpr ⟨hz2, fun hm => by have := (mem_filter.mp hm).2; omega⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp hxO).2, fun hm => by have := (mem_filter.mp hm).2; have := hy2_ge2 x hxO; omega⟩
  have hS12_ne : (S1 ∩ S2).Nonempty := by
    have hu := card_union_add_card_inter S1 S2
    have hle := card_le_card (union_subset hS1_sub hS2_sub)
    have hsd : (H \ H1).card ≤ 5 := by
      rw [card_sdiff_of_subset (filter_subset _ _), hH6]
      have hpos : 0 < H1.card := Finset.card_pos.mpr hH1_ne
      dsimp only [H1] at hpos ⊢; omega
    exact Finset.card_pos.mp (by omega)
  obtain ⟨w, hw⟩ := hS12_ne
  have hwS1 : w ∈ S1 := (mem_inter.mp hw).1
  have hwS2 : w ∈ S2 := (mem_inter.mp hw).2
  have hwH : w ∈ H := (mem_sdiff.mp (hS1_sub hwS1)).1
  have hnot_wb1 : ¬ D w b1 := by
    rcases mem_insert.mp hwS1 with rfl | hwO
    · exact isQFree_asymm (le_refl 2) hf2 h1
    · exact isQFree_no_tri hf h1 (mem_outN.mp (mem_inter.mp hwO).1)
  have hnot_wb2 : ¬ D w b2 := by
    rcases mem_insert.mp hwS2 with rfl | hwO
    · exact isQFree_asymm (le_refl 2) hf2 h2
    · exact isQFree_no_tri hf h2 (mem_outN.mp (mem_inter.mp hwO).1)
  have hw_deg3 : (outN D w ∩ H).card = 3 := by
    have hsub : outN D w \ H ⊆ (B.erase b1).erase b2 := fun x hx =>
      mem_erase.mpr ⟨fun h => hnot_wb2 (h ▸ mem_outN.mp (mem_sdiff.mp hx).1),
        mem_erase.mpr ⟨fun h => hnot_wb1 (h ▸ mem_outN.mp (mem_sdiff.mp hx).1), hout_sdiff_B w hwH hx⟩⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, hb2⟩), card_erase_of_mem hb1, hB5] at hle
    have hsd := card_sdiff_add_card_inter (outN D w) H
    rw [hreg w] at hsd
    have := hmax3 w hwH; omega
  have hw_nez1 : w ≠ z1 := fun h => by rw [h] at hw_deg3; omega
  have hw_nez2 : w ≠ z2 := fun h => by rw [h] at hw_deg3; omega
  have hz1w : D z1 w := by
    rcases mem_insert.mp hwS1 with h | hwO
    · exact absurd h hw_nez1
    · exact mem_outN.mp (mem_inter.mp hwO).1
  have hz2w : D z2 w := by
    rcases mem_insert.mp hwS2 with h | hwO
    · exact absurd h hw_nez2
    · exact mem_outN.mp (mem_inter.mp hwO).1
  have hin2 : 2 ≤ (inN D w ∩ H).card := by
    have hsub : {z1, z2} ⊆ inN D w ∩ H :=
      insert_subset (mem_inter.mpr ⟨mem_inN.mpr hz1w, hz1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inN.mpr hz2w, hz2⟩))
    exact (card_pair hz12).symm.le.trans (card_le_card hsub)
  have hin1 := (hH3_props w (mem_filter.mpr ⟨hwH, hw_deg3⟩)).1
  omega

/-- **Case 1 (`|K| = 4`, `H = K ⊔ {y1, y2}`):** `6 ≤ ∑_{v ∈ H} d*(v)` whenever `d* < 6` on `H`. -/
lemma r6_case1_sum_ge_six {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {H B K : Finset V}
    (hH6 : H.card = 6) (hB5 : B.card = 5) (hHB_disj : Disjoint H B)
    (hout_H_sub : ∀ x ∈ H, outN D x ⊆ H ∪ B)
    (hH_ns : ∀ x ∈ H, (outN D x ∩ H).Nonempty)
    (hH_ge6 : ∀ x ∈ H, 6 ≤ (secondOutN D x).card)
    (hH_lt6 : ∀ x ∈ H, dStarR6 D x < 6)
    (hK_sub : K ⊆ H) (hK4 : K.card = 4)
    (hK_closed : ∀ x ∈ K, outN D x ∩ H ⊆ K) (hK_sc : IsSCIn D K) :
    (6 : ℝ) ≤ ∑ v ∈ H, dStarR6 D v := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hH_nobad : ∀ x ∈ H, (secondOutN D x).card ≠ 5 := fun x hx => by have := hH_ge6 x hx; omega
  have hK_ns : ∀ x ∈ K, (outN D x ∩ K).Nonempty := fun x hx => by
    obtain ⟨z, hz⟩ := hH_ns x (hK_sub hx)
    exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hK_closed x hx hz⟩⟩
  have hK_deg1 : ∀ x ∈ K, (outN D x ∩ K).card = 1 := fun x hx => by
    have hsum4 := threeFree_card_four_noSink_edges hf hK4 hK_ns
    have hge1 : ∀ z ∈ K, 1 ≤ (outN D z ∩ K).card := fun z hz => Finset.card_pos.mpr (hK_ns z hz)
    have hsp := add_sum_erase K (fun z => (outN D z ∩ K).card) hx
    have hrest : 3 ≤ ∑ z ∈ K.erase x, (outN D z ∩ K).card := by
      calc 3 = ∑ _z ∈ K.erase x, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hx, hK4]
        _ ≤ ∑ z ∈ K.erase x, (outN D z ∩ K).card := sum_le_sum fun z hz => hge1 z (mem_erase.mp hz).2
    have := hge1 x hx; omega
  have hout_K_sdiff : ∀ x ∈ K, outN D x \ K = B := fun x hx => by
    have hsub : outN D x \ K ⊆ B := fun w hw => by
      rcases mem_union.mp (hout_H_sub x (hK_sub hx) (mem_sdiff.mp hw).1) with hwH | hwB
      · exact absurd (hK_closed x hx (mem_inter.mpr ⟨(mem_sdiff.mp hw).1, hwH⟩)) (mem_sdiff.mp hw).2
      · exact hwB
    have hsd := card_sdiff_add_card_inter (outN D x) K
    rw [hreg x, hK_deg1 x hx] at hsd
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hB5]; omega)
  have hK_allB : ∀ x ∈ K, ∀ b ∈ B, D x b := fun x hx b hb =>
    mem_outN.mp (mem_sdiff.mp ((hout_K_sdiff x hx).symm ▸ hb)).1
  have hdiff2 : (H \ K).card = 2 := by rw [card_sdiff_of_subset hK_sub, hH6, hK4]
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (H \ K).card)
  have hdiff_eq : H \ K = {u1, u2} :=
    (Finset.eq_of_subset_of_card_le (insert_subset hu1 (singleton_subset_iff.mpr hu2))
      (by rw [card_pair hu12, hdiff2])).symm
  -- Order `{y1, y2} = H \ K` so `¬ D y2 y1`!
  have hex_ord : ∃ y1 y2 : V, y1 ≠ y2 ∧ H \ K = {y1, y2} ∧ ¬ D y2 y1 := by
    by_cases h21 : D u2 u1
    · exact ⟨u2, u1, hu12.symm, by rw [hdiff_eq]; ext z; simp [or_comm], isQFree_asymm (le_refl 2) hf2 h21⟩
    · exact ⟨u1, u2, hu12, hdiff_eq, h21⟩
  obtain ⟨y1, y2, hy12, hHK_eq, hnot_21⟩ := hex_ord
  have hy1_diff : y1 ∈ H \ K := hHK_eq.symm ▸ mem_insert_self y1 {y2}
  have hy2_diff : y2 ∈ H \ K := hHK_eq.symm ▸ mem_insert_of_mem (mem_singleton_self y2)
  have hy1H : y1 ∈ H := (mem_sdiff.mp hy1_diff).1
  have hy2H : y2 ∈ H := (mem_sdiff.mp hy2_diff).1
  have hy1_notK : y1 ∉ K := (mem_sdiff.mp hy1_diff).2
  have hy2_notK : y2 ∉ K := (mem_sdiff.mp hy2_diff).2
  have hH_eq : H = insert y1 (insert y2 K) := by
    ext z; simp only [mem_insert]
    constructor
    · intro hz
      by_cases hzK : z ∈ K
      · exact Or.inr (Or.inr hzK)
      · have hzd : z ∈ H \ K := mem_sdiff.mpr ⟨hz, hzK⟩
        rw [hHK_eq] at hzd; simp only [mem_insert, mem_singleton] at hzd; tauto
    · rintro (rfl | rfl | hzK); exact hy1H; exact hy2H; exact hK_sub hzK
  have hy2_outK : outN D y2 ∩ H = outN D y2 ∩ K := by
    ext z; simp only [mem_inter, mem_outN, hH_eq, mem_insert]
    constructor
    · rintro ⟨h2z, hzy1 | hzy2 | hzK⟩
      · exact absurd (hzy1 ▸ h2z) hnot_21
      · exact absurd (hzy2 ▸ h2z) (isQFree_irrefl (by omega) hf2 y2)
      · exact ⟨h2z, hzK⟩
    · rintro ⟨h2z, hzK⟩; exact ⟨h2z, Or.inr (Or.inr hzK)⟩
  have hy2_outK_ne : (outN D y2 ∩ K).Nonempty := by rw [← hy2_outK]; exact hH_ns y2 hy2H
  -- `e(B → H) = 0`:
  have hno_BH : ∀ b ∈ B, ∀ x ∈ H, ¬ D b x := fun b hb x hx hbx => by
    rw [hH_eq] at hx
    rcases mem_insert.mp hx with hxy1 | h2K
    · rw [hxy1] at hbx
      by_cases h1K : (outN D y1 ∩ K).Nonempty
      · obtain ⟨k0, hk0⟩ := h1K
        exact isQFree_no_tri hf hbx (mem_outN.mp (mem_inter.mp hk0).1) (hK_allB k0 (mem_inter.mp hk0).2 b hb)
      · -- `outN D y1 ∩ H = {y2}`, so `y1 → B` is complete!
        have hsub : outN D y1 ∩ H ⊆ {y2} := fun z hz => by
          have hzH := (mem_inter.mp hz).2; rw [hH_eq] at hzH
          rcases mem_insert.mp hzH with h1 | h2K'
          · rw [h1] at hz; exact absurd (mem_outN.mp (mem_inter.mp hz).1) (isQFree_irrefl (by omega) hf2 y1)
          · rcases mem_insert.mp h2K' with h2 | hzK
            · exact mem_singleton.mpr h2
            · exact absurd ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hzK⟩⟩ h1K
        have h1_le : (outN D y1 ∩ H).card ≤ 1 := (card_le_card hsub).trans (by simp)
        have hsd := card_sdiff_add_card_inter (outN D y1) H
        have hsubB : outN D y1 \ H ⊆ B := fun w hw => by
          rcases mem_union.mp (hout_H_sub y1 hy1H (mem_sdiff.mp hw).1) with h1 | h2
          · exact absurd h1 (mem_sdiff.mp hw).2
          · exact h2
        rw [hreg y1] at hsd
        have heqB : outN D y1 \ H = B := Finset.eq_of_subset_of_card_le hsubB (by rw [hB5]; omega)
        have hy1b : D y1 b := mem_outN.mp (mem_sdiff.mp (heqB.symm ▸ hb)).1
        exact isQFree_asymm (le_refl 2) hf2 hy1b hbx
    · rcases mem_insert.mp h2K with rfl | hxK
      · obtain ⟨k0, hk0⟩ := hy2_outK_ne
        exact isQFree_no_tri hf hbx (mem_outN.mp (mem_inter.mp hk0).1) (hK_allB k0 (mem_inter.mp hk0).2 b hb)
      · exact isQFree_asymm (le_refl 2) hf2 (hK_allB x hxK b hb) hbx
  have hsum_H : (∑ v ∈ H, dStarR6 D v) = dStarR6 D y1 + dStarR6 D y2 + ∑ x ∈ K, dStarR6 D x := by
    rw [hH_eq, sum_insert (by simp [hy12, hy1_notK]), sum_insert hy2_notK]; ring
  by_cases hB_trap : IsTrap5 D B
  · -- **Subcase 1A (`B ∈ T_5`):** prove `1 ≤ d*(v)` for EVERY `v ∈ H`!
    obtain ⟨hE5, hB1_ge3, hB1_allE, _, _, _, _, _⟩ := r6_trap5_struct hf hreg hB_trap
    let E := extOutN D B
    let B1 := B.filter fun w => (outN D w ∩ B).card = 1
    have hB_floor : (5 : ℝ) ≤ ∑ w ∈ B, dStarR6 D w := r6_trap5_potential_floor hf hreg B hB_trap
    have hK_ge1 : ∀ x ∈ K, (1 : ℝ) ≤ dStarR6 D x := fun x hx => by
      have h := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < K.card))
        hK_ns (fun z hz => hH_nobad z (hK_sub hz)) (c := (5 / 6 : ℝ)) (by norm_num) fun z hz => by
          rw [hout_K_sdiff z hz]
          have h6R : (6 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hH_ge6 z (hK_sub hz)
          linarith
      have hx' := h x hx; linarith
    -- Helper: for any `y ∈ H \ K` with `2 ≤ |outN D y ∩ H| ≤ 4` and `(outN D y ∩ K).Nonempty`, `7 ≤ |N₂⁺(y)|`!
    have hy_mid_Tplus : ∀ y ∈ H, y ∉ K → 2 ≤ (outN D y ∩ H).card → (outN D y ∩ H).card ≤ 4 →
        (outN D y ∩ K).Nonempty → (outN D y ∩ K).card ≤ 3 ∨ (outN D y ∩ H).card ≥ 3 →
        7 ≤ (secondOutN D y).card := by
      intro y hyH hy_notK hge2 hle4 hyK_ne hcard_alt
      let Sy := outN D y ∩ B
      have hSy_eq : outN D y \ H = Sy := by
        ext w; simp only [mem_sdiff, Sy, mem_inter]
        constructor
        · rintro ⟨hyw, hwH⟩
          rcases mem_union.mp (hout_H_sub y hyH hyw) with h1 | h2
          · exact absurd h1 hwH
          · exact ⟨hyw, h2⟩
        · rintro ⟨hyw, hwB⟩; exact ⟨hyw, fun hwH => Finset.disjoint_left.mp hHB_disj hwH hwB⟩
      have hSy_card : Sy.card = 6 - (outN D y ∩ H).card := by
        have hsd := card_sdiff_add_card_inter (outN D y) H
        rw [hreg y, hSy_eq] at hsd; omega
      obtain ⟨k0, hk0⟩ := hyK_ne
      have hB_sdiff_N2 : B \ Sy ⊆ secondOutN D y := fun b hb => by
        obtain ⟨hbB, hb_notSy⟩ := mem_sdiff.mp hb
        refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj hyH (h ▸ hbB), ?_, k0,
          mem_outN.mp (mem_inter.mp hk0).1, hK_allB k0 (mem_inter.mp hk0).2 b hbB⟩
        intro hyb; exact hb_notSy (mem_inter.mpr ⟨mem_outN.mpr hyb, hbB⟩)
      have hB_sdiff_card : (B \ Sy).card = (outN D y ∩ H).card - 1 := by
        rw [card_sdiff_of_subset inter_subset_right, hB5, hSy_card]; omega
      have hE_disj_HB : ∀ e ∈ E, e ∉ H ∧ e ∉ B := fun e he => by
        obtain ⟨heU, he_notB⟩ := mem_sdiff.mp he
        obtain ⟨b, hbB, hbe⟩ := mem_biUnion.mp heU
        exact ⟨fun heH => hno_BH b hbB e heH (mem_outN.mp hbe), he_notB⟩
      by_cases hhit : (Sy ∩ B1).Nonempty
      · obtain ⟨b1, hb1⟩ := hhit
        have hE_sub_N2 : E ⊆ secondOutN D y := fun e he => by
          obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e he
          refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hyH), ?_, b1,
            mem_outN.mp (mem_inter.mp (mem_inter.mp hb1).1).1, hB1_allE b1 (mem_inter.mp hb1).2 e he⟩
          intro hye
          rcases mem_union.mp (hout_H_sub y hyH (mem_outN.mpr hye)) with h1 | h2
          · exact he_notH h1
          · exact he_notB h2
        have hdj_BE : Disjoint (B \ Sy) E :=
          Finset.disjoint_left.mpr fun z h1 h2 => (hE_disj_HB z h2).2 (mem_sdiff.mp h1).1
        by_cases hge3 : 3 ≤ (outN D y ∩ H).card
        · have hle := card_le_card (union_subset hB_sdiff_N2 hE_sub_N2)
          rw [card_union_of_disjoint hdj_BE, hB_sdiff_card, hE5] at hle; omega
        · have hK_lt4 : (outN D y ∩ K).card ≤ 3 := by rcases hcard_alt with h | h; exact h; omega
          have hdiffK_ne : (K \ (outN D y ∩ K)).Nonempty := by
            rw [← Finset.card_pos, card_sdiff_of_subset inter_subset_right, hK4]; omega
          obtain ⟨x0, hx0, x1, hx1, hx01⟩ :=
            exists_arc_leaving_proper_of_sc hK_sc inter_subset_right ⟨k0, hk0⟩ hdiffK_ne
          have hx1K : x1 ∈ K := (mem_sdiff.mp hx1).1
          have hx1_N2 : x1 ∈ secondOutN D y := by
            refine mem_secondOutN.mpr ⟨fun h => hy_notK (h ▸ hx1K), ?_, x0,
              mem_outN.mp (mem_inter.mp hx0).1, hx01⟩
            intro hyx1; exact (mem_sdiff.mp hx1).2 (mem_inter.mpr ⟨mem_outN.mpr hyx1, hx1K⟩)
          have hx1_notU : x1 ∉ (B \ Sy) ∪ E := fun hm => by
            rcases mem_union.mp hm with h1 | h2
            · exact Finset.disjoint_left.mp hHB_disj (hK_sub hx1K) (mem_sdiff.mp h1).1
            · exact (hE_disj_HB x1 h2).1 (hK_sub hx1K)
          have hle := card_le_card (insert_subset hx1_N2 (union_subset hB_sdiff_N2 hE_sub_N2))
          rw [card_insert_of_notMem hx1_notU, card_union_of_disjoint hdj_BE, hB_sdiff_card, hE5] at hle; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hhit
        have hdj : Disjoint Sy B1 := Finset.disjoint_iff_inter_eq_empty.mpr hhit
        have hle_u := card_le_card (union_subset inter_subset_right (filter_subset _ _) : Sy ∪ B1 ⊆ B)
        rw [card_union_of_disjoint hdj, hB5] at hle_u
        have hB1_3ge : 3 ≤ B1.card := hB1_ge3
        have hSy2 : Sy.card = 2 := by omega
        have hB1_3 : B1.card = 3 := by omega
        obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
        have hb0B : b0 ∈ B := (mem_inter.mp hb0).2
        have hb0_deg2 : (outN D b0 ∩ B).card = 2 := by
          rcases threeFree_card_five_noSink_classify hf hB5 hB_trap.2.1 with h1 | h2 | h3
          · exfalso
            obtain ⟨bcyc, by0, hbinj, _, hBeq, _, hbOut, _, _⟩ := h1
            have hsub : univ.image bcyc ⊆ B1 := fun z hz => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp hz
              exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_of_mem hz, by rw [hbOut i, card_singleton]⟩
            have := card_le_card hsub; rw [card_image_of_injective _ hbinj, card_univ, Fintype.card_fin] at this; omega
          · exfalso
            obtain ⟨bcyc, by0, hbinj, hby_notC, hBeq, _, _, _, hbyOut, hb0Out, hb1Out, _, hb3Out⟩ := h2
            have hsub : insert by0 {bcyc 0, bcyc 1, bcyc 3} ⊆ B1 := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_self _ _, by rw [hbyOut, card_singleton]⟩
              · exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem bcyc (mem_univ 0)), by rw [hb0Out, card_singleton]⟩
              · exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem bcyc (mem_univ 1)), by rw [hb1Out, card_singleton]⟩
              · exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem bcyc (mem_univ 3)), by rw [hb3Out, card_singleton]⟩
            have hne01 : bcyc 0 ≠ bcyc 1 := fun h => by have := hbinj h; simp at this
            have hne03 : bcyc 0 ≠ bcyc 3 := fun h => by have := hbinj h; simp at this
            have hne13 : bcyc 1 ≠ bcyc 3 := fun h => by have := hbinj h; simp at this
            have hney : by0 ∉ ({bcyc 0, bcyc 1, bcyc 3} : Finset V) := fun h => by
              simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl <;> exact hby_notC (mem_image_of_mem bcyc (mem_univ _))
            have hc4 : (insert by0 ({bcyc 0, bcyc 1, bcyc 3} : Finset V)).card = 4 := by
              rw [card_insert_of_notMem hney, card_insert_of_notMem (by simp [hne01, hne03]), card_pair hne13]
            have := card_le_card hsub; omega
          · obtain ⟨bcyc, hbinj, hBeq, _, hbOut, _⟩ := h3
            rw [hBeq] at hb0B; obtain ⟨i, _, rfl⟩ := mem_image.mp hb0B
            rw [hbOut i]; split_ifs with hP
            · exact card_pair fun h => by have := congrArg Fin.val (hbinj h); dsimp only at this; omega
            · exfalso
              have hb0B1 : bcyc i ∈ B1 := mem_filter.mpr ⟨hBeq.symm ▸ mem_image_of_mem bcyc (mem_univ i),
                by rw [hbOut i]; simp only [hP, ↓reduceIte, card_singleton]⟩
              exact Finset.disjoint_left.mp hdj hb0 hb0B1
        have hE4_sub : outN D b0 \ B ⊆ secondOutN D y := fun e he => by
          have heE : e ∈ E := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b0, hb0B, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
          obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e heE
          refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hyH), ?_, b0,
            mem_outN.mp (mem_inter.mp hb0).1, mem_outN.mp (mem_sdiff.mp he).1⟩
          intro hye
          rcases mem_union.mp (hout_H_sub y hyH (mem_outN.mpr hye)) with h1 | h2
          · exact he_notH h1
          · exact he_notB h2
        have hdj_BE4 : Disjoint (B \ Sy) (outN D b0 \ B) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
        have hsd0 := card_sdiff_add_card_inter (outN D b0) B
        rw [hreg b0, hb0_deg2] at hsd0
        have hle := card_le_card (union_subset hB_sdiff_N2 hE4_sub)
        rw [card_union_of_disjoint hdj_BE4, hB_sdiff_card] at hle; omega
    -- Now prove `1 ≤ d*(y2)`:
    have hy2_ge1 : (1 : ℝ) ≤ dStarR6 D y2 := by
      have hk2_ge1 : 1 ≤ (outN D y2 ∩ H).card := Finset.card_pos.mpr (hH_ns y2 hy2H)
      have hk2_le4 : (outN D y2 ∩ H).card ≤ 4 := by
        rw [hy2_outK]; exact (card_le_card inter_subset_right).trans hK4.le
      by_cases hk1 : (outN D y2 ∩ H).card = 1
      · have hsdB : outN D y2 \ H = B := by
          have hsub : outN D y2 \ H ⊆ B := fun w hw => by
            rcases mem_union.mp (hout_H_sub y2 hy2H (mem_sdiff.mp hw).1) with h1 | h2
            · exact absurd h1 (mem_sdiff.mp hw).2
            · exact h2
          have hsd := card_sdiff_add_card_inter (outN D y2) H
          rw [hreg y2, hk1] at hsd
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hB5]; omega)
        have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y2 hy2H) (hH_lt6 y2 hy2H)
        have hsp := (sum_inter_add_sum_sdiff (outN D y2) H (dStarR6 D)).symm
        obtain ⟨k0, hk0⟩ := hy2_outK_ne
        have hin_ge1 : (1 : ℝ) ≤ ∑ w ∈ outN D y2 ∩ H, dStarR6 D w :=
          (hK_ge1 k0 (mem_inter.mp hk0).2).trans
            (single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) (hy2_outK.symm ▸ hk0))
        rw [hsdB] at hsp
        have h6R : (6 : ℝ) ≤ ((secondOutN D y2).card : ℝ) := by exact_mod_cast hH_ge6 y2 hy2H
        linarith
      · have h7 := hy_mid_Tplus y2 hy2H hy2_notK (by omega) hk2_le4 hy2_outK_ne
          (by by_cases h3 : (outN D y2 ∩ H).card ≥ 3; exact Or.inr h3; left; rw [← hy2_outK]; omega)
        have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y2 hy2H) (hH_lt6 y2 hy2H)
        have h7R : (7 : ℝ) ≤ ((secondOutN D y2).card : ℝ) := by exact_mod_cast h7
        have hnn : 0 ≤ ∑ w ∈ outN D y2, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
        linarith
    -- Now prove `1 ≤ d*(y1)` (which handles `k1 ∈ {1, 2, 3, 4, 5}`):
    have hy1_ge1 : (1 : ℝ) ≤ dStarR6 D y1 := by
      have hk1_ge1 : 1 ≤ (outN D y1 ∩ H).card := Finset.card_pos.mpr (hH_ns y1 hy1H)
      have h1_sub_rest : outN D y1 ∩ H ⊆ insert y2 K := fun z hz => by
        have hzH := (mem_inter.mp hz).2; rw [hH_eq] at hzH
        rcases mem_insert.mp hzH with hzy1 | h2K
        · have h1 := mem_outN.mp (mem_inter.mp hz).1
          exact absurd (hzy1 ▸ h1) (isQFree_irrefl (by omega) hf2 y1)
        · exact h2K
      have hk1_le5 : (outN D y1 ∩ H).card ≤ 5 := by
        have hle := card_le_card h1_sub_rest
        rw [card_insert_of_notMem hy2_notK, hK4] at hle; exact hle
      have hrest_ge1 : ∀ z ∈ outN D y1 ∩ H, (1 : ℝ) ≤ dStarR6 D z := fun z hz => by
        rcases mem_insert.mp (h1_sub_rest hz) with rfl | hzK
        · exact hy2_ge1
        · exact hK_ge1 z hzK
      by_cases hk1_eq1 : (outN D y1 ∩ H).card = 1
      · have hsdB : outN D y1 \ H = B := by
          have hsub : outN D y1 \ H ⊆ B := fun w hw => by
            rcases mem_union.mp (hout_H_sub y1 hy1H (mem_sdiff.mp hw).1) with h1 | h2
            · exact absurd h1 (mem_sdiff.mp hw).2
            · exact h2
          have hsd := card_sdiff_add_card_inter (outN D y1) H
          rw [hreg y1, hk1_eq1] at hsd
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hB5]; omega)
        have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y1 hy1H) (hH_lt6 y1 hy1H)
        have hsp := (sum_inter_add_sum_sdiff (outN D y1) H (dStarR6 D)).symm
        obtain ⟨z0, hz0⟩ := hH_ns y1 hy1H
        have hin_ge1 : (1 : ℝ) ≤ ∑ w ∈ outN D y1 ∩ H, dStarR6 D w :=
          (hrest_ge1 z0 hz0).trans (single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) hz0)
        rw [hsdB] at hsp
        have h6R : (6 : ℝ) ≤ ((secondOutN D y1).card : ℝ) := by exact_mod_cast hH_ge6 y1 hy1H
        linarith
      · by_cases hk1_le4 : (outN D y1 ∩ H).card ≤ 4
        · have hy1K_ne : (outN D y1 ∩ K).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hsub : outN D y1 ∩ H ⊆ {y2} := fun z hz => by
              rcases mem_insert.mp (h1_sub_rest hz) with hzy2 | hzK
              · exact mem_singleton.mpr hzy2
              · have : z ∈ outN D y1 ∩ K := mem_inter.mpr ⟨(mem_inter.mp hz).1, hzK⟩
                rw [hemp] at this; exact False.elim (Finset.notMem_empty z this)
            have hle1 : (outN D y1 ∩ H).card ≤ 1 := (card_le_card hsub).trans (by simp)
            omega
          have h7 := hy_mid_Tplus y1 hy1H hy1_notK (by omega) hk1_le4 hy1K_ne
            (by by_cases h3 : (outN D y1 ∩ H).card ≥ 3; exact Or.inr h3
                left; have := card_le_card (fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hK_sub (mem_inter.mp hz).2⟩ :
                  outN D y1 ∩ K ⊆ outN D y1 ∩ H); omega)
          have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y1 hy1H) (hH_lt6 y1 hy1H)
          have h7R : (7 : ℝ) ≤ ((secondOutN D y1).card : ℝ) := by exact_mod_cast h7
          have hnn : 0 ≤ ∑ w ∈ outN D y1, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
          linarith
        · -- `k1 = 5`: `outN D y1 ∩ H = insert y2 K`, `outN D y1 \ H = {w0}`!
          have hk1_5 : (outN D y1 ∩ H).card = 5 := by omega
          have h1_eq : outN D y1 ∩ H = insert y2 K :=
            Finset.eq_of_subset_of_card_le h1_sub_rest (by rw [card_insert_of_notMem hy2_notK, hK4, hk1_5])
          have hsd1 : (outN D y1 \ H).card = 1 := by
            have hsd := card_sdiff_add_card_inter (outN D y1) H; rw [hreg y1, hk1_5] at hsd; omega
          obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hsd1
          have hw0_m : w0 ∈ outN D y1 \ H := hw0_eq ▸ mem_singleton_self w0
          have hw0B : w0 ∈ B := by
            rcases mem_union.mp (hout_H_sub y1 hy1H (mem_sdiff.mp hw0_m).1) with h1 | h2
            · exact absurd h1 (mem_sdiff.mp hw0_m).2
            · exact h2
          by_cases hdeg4 : (outN D w0 ∩ B).card = 4
          · rcases r6_trap5_typeB1_k4_branch hf hreg hB_trap hw0B hdeg4 with hw0_ge1 | ⟨hw0_ge, hB_28⟩
            · have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y1 hy1H) (hH_lt6 y1 hy1H)
              have hsp := (sum_inter_add_sum_sdiff (outN D y1) H (dStarR6 D)).symm
              rw [hw0_eq, sum_singleton] at hsp
              have hin5 : (5 : ℝ) ≤ ∑ w ∈ outN D y1 ∩ H, dStarR6 D w := by
                calc (5 : ℝ) = ∑ _w ∈ outN D y1 ∩ H, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hk1_5]; norm_num
                  _ ≤ ∑ w ∈ outN D y1 ∩ H, dStarR6 D w := sum_le_sum hrest_ge1
              have h6R : (6 : ℝ) ≤ ((secondOutN D y1).card : ℝ) := by exact_mod_cast hH_ge6 y1 hy1H
              linarith
            · -- Boost `K` to `28/25`!
              have hK_boost : ∀ x ∈ K, (28 / 25 : ℝ) ≤ dStarR6 D x := fun x hx => by
                have h := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < K.card))
                  hK_ns (fun z hz => hH_nobad z (hK_sub hz)) (c := (28 / 30 : ℝ)) (by norm_num) fun z hz => by
                    rw [hout_K_sdiff z hz]
                    have h6R : (6 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hH_ge6 z (hK_sub hz)
                    linarith
                have hx' := h x hx; linarith
              have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y1 hy1H) (hH_lt6 y1 hy1H)
              have hsp := (sum_inter_add_sum_sdiff (outN D y1) H (dStarR6 D)).symm
              rw [h1_eq, sum_insert hy2_notK, hw0_eq, sum_singleton] at hsp
              have hKsum : 4 * (28 / 25 : ℝ) ≤ ∑ x ∈ K, dStarR6 D x := by
                calc 4 * (28 / 25 : ℝ) = ∑ _x ∈ K, (28 / 25 : ℝ) := by rw [sum_const, nsmul_eq_mul, hK4]; norm_num
                  _ ≤ ∑ x ∈ K, dStarR6 D x := sum_le_sum hK_boost
              have h6R : (6 : ℝ) ≤ ((secondOutN D y1).card : ℝ) := by exact_mod_cast hH_ge6 y1 hy1H
              linarith
          · -- `(outN D w0 ∩ B).card ≤ 3`: `|B \ {w0}| = 4` + `|outN D w0 \ B| ≥ 3` → `7 ≤ |N₂⁺(y1)|`!
            have hw0_le3 : (outN D w0 ∩ B).card ≤ 3 := by
              have hsub : outN D w0 ∩ B ⊆ B.erase w0 := fun z hz =>
                mem_erase.mpr ⟨fun h => by
                  have h1 := mem_outN.mp (mem_inter.mp hz).1
                  exact isQFree_irrefl (by omega) hf2 w0 (h ▸ h1), (mem_inter.mp hz).2⟩
              have := card_le_card hsub; rw [card_erase_of_mem hw0B, hB5] at this; omega
            obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
            have hy1_k0 : D y1 k0 := mem_outN.mp (mem_inter.mp (h1_eq.symm ▸ mem_insert_of_mem hk0)).1
            have hB4_sub : B.erase w0 ⊆ secondOutN D y1 := fun b hb => by
              obtain ⟨hbne, hbB⟩ := mem_erase.mp hb
              refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj hy1H (h ▸ hbB), ?_, k0,
                hy1_k0, hK_allB k0 hk0 b hbB⟩
              intro hy1b
              have hm : b ∈ outN D y1 \ H := mem_sdiff.mpr ⟨mem_outN.mpr hy1b, fun h => Finset.disjoint_left.mp hHB_disj h hbB⟩
              rw [hw0_eq, mem_singleton] at hm; exact hbne hm
            have hE3_sub : outN D w0 \ B ⊆ secondOutN D y1 := fun e he => by
              have he_notH : e ∉ H := fun heH => hno_BH w0 hw0B e heH (mem_outN.mp (mem_sdiff.mp he).1)
              have he_notB : e ∉ B := (mem_sdiff.mp he).2
              refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hy1H), ?_, w0,
                mem_outN.mp (mem_sdiff.mp hw0_m).1, mem_outN.mp (mem_sdiff.mp he).1⟩
              intro hy1e
              rcases mem_union.mp (hout_H_sub y1 hy1H (mem_outN.mpr hy1e)) with h1 | h2
              · exact he_notH h1
              · exact he_notB h2
            have hdj : Disjoint (B.erase w0) (outN D w0 \ B) :=
              Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_erase.mp h1).2
            have hsd0 := card_sdiff_add_card_inter (outN D w0) B
            rw [hreg w0] at hsd0
            have h7 : 7 ≤ (secondOutN D y1).card := by
              have hle := card_le_card (union_subset hB4_sub hE3_sub)
              rw [card_union_of_disjoint hdj, card_erase_of_mem hw0B, hB5] at hle; omega
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y1 hy1H) (hH_lt6 y1 hy1H)
            have h7R : (7 : ℝ) ≤ ((secondOutN D y1).card : ℝ) := by exact_mod_cast h7
            have hnn : 0 ≤ ∑ w ∈ outN D y1, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
    have hK_sum : (4 : ℝ) ≤ ∑ x ∈ K, dStarR6 D x := by
      calc (4 : ℝ) = ∑ _x ∈ K, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hK4]; norm_num
        _ ≤ ∑ x ∈ K, dStarR6 D x := sum_le_sum hK_ge1
    linarith
  · -- **Subcase 1B (`B ∉ T_5`, so `6 ≤ |extOutN D B|`):** `∑_K ≥ 24/5`, `d*(y2) ≥ 4/5`, `d*(y1) ≥ 11/15`!
    have hE_ge6 : 6 ≤ (extOutN D B).card := by
      by_contra hlt
      apply hB_trap
      refine ⟨hB5, fun b hb => ?_, by omega⟩
      by_contra h0
      have hsub : outN D b ⊆ extOutN D B := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b, hb, hf0⟩, fun hfB => h0 ⟨f, mem_inter.mpr ⟨hf0, hfB⟩⟩⟩
      have := card_le_card hsub; rw [hreg b] at this; omega
    have hE_disj_HB : ∀ e ∈ extOutN D B, e ∉ H ∧ e ∉ B := fun e he => by
      obtain ⟨heU, he_notB⟩ := mem_sdiff.mp he
      obtain ⟨b, hbB, hbe⟩ := mem_biUnion.mp heU
      exact ⟨fun heH => hno_BH b hbB e heH (mem_outN.mp hbe), he_notB⟩
    have hK_Tplus : ∀ x ∈ K, 7 ≤ (secondOutN D x).card := fun x hx => by
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp (hK_deg1 x hx)
      have hx'm : x' ∈ outN D x ∩ K := hx' ▸ mem_singleton_self x'
      obtain ⟨x'', hx''⟩ := hK_ns x' (mem_inter.mp hx'm).2
      have hx''K : x'' ∈ K := (mem_inter.mp hx'').2
      have hx''_N2 : x'' ∈ secondOutN D x := by
        refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hx'm).1)
          (h ▸ mem_outN.mp (mem_inter.mp hx'').1), ?_, x', mem_outN.mp (mem_inter.mp hx'm).1, mem_outN.mp (mem_inter.mp hx'').1⟩
        intro hxx''
        have hm : x'' ∈ outN D x ∩ K := mem_inter.mpr ⟨mem_outN.mpr hxx'', hx''K⟩
        rw [hx', mem_singleton] at hm
        have h1 := mem_outN.mp (mem_inter.mp hx'').1
        exact isQFree_irrefl (by omega) hf2 x' (hm ▸ h1)
      have hE_sub : extOutN D B ⊆ secondOutN D x := fun e he => by
        obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e he
        obtain ⟨b, hbB, hbe⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
        refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hK_sub hx), ?_, b, hK_allB x hx b hbB, mem_outN.mp hbe⟩
        intro hxe
        rcases mem_union.mp (hout_H_sub x (hK_sub hx) (mem_outN.mpr hxe)) with h1 | h2
        · exact he_notH h1
        · exact he_notB h2
      have hx''_notE : x'' ∉ extOutN D B := fun hm => (hE_disj_HB x'' hm).1 (hK_sub hx''K)
      have hle := card_le_card (insert_subset hx''_N2 hE_sub)
      rw [card_insert_of_notMem hx''_notE] at hle; omega
    have hK_ge : ∀ x ∈ K, (6 / 5 : ℝ) ≤ dStarR6 D x := fun x hx => by
      have h := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < K.card))
        hK_ns (fun z hz => hH_nobad z (hK_sub hz)) (c := (1 : ℝ)) (by norm_num) fun z hz => by
          have h7R : (7 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hK_Tplus z hz
          have hnn : 0 ≤ ∑ w ∈ outN D z \ K, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
          linarith
      have hx' := h x hx; linarith
    -- Helper: for any `y ∈ H \ K` with `3 ≤ |outN D y ∩ B|`, we have `4/5 ≤ d*(y)`!
    have hy_sge3 : ∀ y ∈ H, y ∉ K → 3 ≤ (outN D y ∩ B).card → (4 / 5 : ℝ) ≤ dStarR6 D y := by
      intro y hyH hy_notK hs_ge3
      let Sy := outN D y ∩ B
      have hSy_eq : outN D y \ H = Sy := by
        ext w; simp only [mem_sdiff, Sy, mem_inter]
        constructor
        · rintro ⟨hyw, hwH⟩
          rcases mem_union.mp (hout_H_sub y hyH hyw) with h1 | h2
          · exact absurd h1 hwH
          · exact ⟨hyw, h2⟩
        · rintro ⟨hyw, hwB⟩; exact ⟨hyw, fun hwH => Finset.disjoint_left.mp hHB_disj hwH hwB⟩
      have hSy_ge3 : 3 ≤ Sy.card := hs_ge3
      have hHdeg_le3 : (outN D y ∩ H).card ≤ 3 := by
        have hsd := card_sdiff_add_card_inter (outN D y) H; rw [hreg y, hSy_eq] at hsd; omega
      -- Every `y ∈ H \ K` with `|outN D y ∩ H| ≤ 3` puts at least `1` vertex of `K` into `secondOutN D y ∩ H`!
      have hex_hN2 : ∃ z ∈ H, z ∈ secondOutN D y := by
        by_cases hyK_ne : (outN D y ∩ K).Nonempty
        · have hyK_le3 : (outN D y ∩ K).card ≤ 3 :=
            (card_le_card (fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, hK_sub (mem_inter.mp hz).2⟩ :
              outN D y ∩ K ⊆ outN D y ∩ H)).trans hHdeg_le3
          have hdiff_ne : (K \ (outN D y ∩ K)).Nonempty := by
            rw [← Finset.card_pos, card_sdiff_of_subset inter_subset_right, hK4]; omega
          obtain ⟨x0, hx0, x1, hx1, hx01⟩ :=
            exists_arc_leaving_proper_of_sc hK_sc inter_subset_right hyK_ne hdiff_ne
          have hx1K : x1 ∈ K := (mem_sdiff.mp hx1).1
          refine ⟨x1, hK_sub hx1K, mem_secondOutN.mpr ⟨fun h => hy_notK (h ▸ hx1K), ?_, x0,
            mem_outN.mp (mem_inter.mp hx0).1, hx01⟩⟩
          intro hyx1; exact (mem_sdiff.mp hx1).2 (mem_inter.mpr ⟨mem_outN.mpr hyx1, hx1K⟩)
        · -- `outN D y ∩ K = ∅`, so `y = y1`, `y1 → y2 → k0 ∈ K`!
          rw [Finset.not_nonempty_iff_eq_empty] at hyK_ne
          obtain ⟨z0, hz0⟩ := hH_ns y hyH
          have hz0_eq : z0 = y2 := by
            have hz0H := (mem_inter.mp hz0).2; rw [hH_eq] at hz0H
            rcases mem_insert.mp hz0H with h1 | h2K
            · have hy1_eq : y = y1 := by
                rw [hH_eq] at hyH
                rcases mem_insert.mp hyH with rfl | h2'
                · rfl
                · rcases mem_insert.mp h2' with rfl | hK'
                  · exfalso; rw [hyK_ne] at hy2_outK_ne; exact Finset.not_nonempty_empty hy2_outK_ne
                  · exact absurd hK' hy_notK
              rw [h1, ← hy1_eq] at hz0; exact absurd (mem_outN.mp (mem_inter.mp hz0).1) (isQFree_irrefl (by omega) hf2 y)
            · rcases mem_insert.mp h2K with h2 | hzK
              · exact h2
              · have : z0 ∈ outN D y ∩ K := mem_inter.mpr ⟨(mem_inter.mp hz0).1, hzK⟩
                rw [hyK_ne] at this; exact False.elim (Finset.notMem_empty z0 this)
          have hyy2 : D y y2 := hz0_eq ▸ mem_outN.mp (mem_inter.mp hz0).1
          obtain ⟨k0, hk0⟩ := hy2_outK_ne
          have hk0K : k0 ∈ K := (mem_inter.mp hk0).2
          refine ⟨k0, hK_sub hk0K, mem_secondOutN.mpr ⟨fun h => hy_notK (h ▸ hk0K), ?_, y2, hyy2, mem_outN.mp (mem_inter.mp hk0).1⟩⟩
          intro hyk0
          have : k0 ∈ outN D y ∩ K := mem_inter.mpr ⟨mem_outN.mpr hyk0, hk0K⟩
          rw [hyK_ne] at this; exact Finset.notMem_empty k0 this
      obtain ⟨zH, hzHH, hzH_N2⟩ := hex_hN2
      by_cases hs5 : Sy.card = 5
      · have hSyB : Sy = B := Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hs5, hB5])
        have hE_sub : extOutN D B ⊆ secondOutN D y := fun e he => by
          obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e he
          obtain ⟨b, hbB, hbe⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
          refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hyH), ?_, b,
            mem_outN.mp (mem_inter.mp (hSyB.symm ▸ hbB)).1, mem_outN.mp hbe⟩
          intro hye
          rcases mem_union.mp (hout_H_sub y hyH (mem_outN.mpr hye)) with h1 | h2
          · exact he_notH h1
          · exact he_notB h2
        have hzH_notE : zH ∉ extOutN D B := fun hm => (hE_disj_HB zH hm).1 hzHH
        have h7 : 7 ≤ (secondOutN D y).card := by
          have hle := card_le_card (insert_subset hzH_N2 hE_sub)
          rw [card_insert_of_notMem hzH_notE] at hle; omega
        have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y hyH) (hH_lt6 y hyH)
        have h7R : (7 : ℝ) ≤ ((secondOutN D y).card : ℝ) := by exact_mod_cast h7
        have hnn : 0 ≤ ∑ w ∈ outN D y, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
        linarith
      · by_cases hsink : ∃ wStar ∈ Sy, outN D wStar ∩ Sy = ∅
        · obtain ⟨wStar, hwStar, hwStar0⟩ := hsink
          have hwStarB : wStar ∈ B := (mem_inter.mp hwStar).2
          have hsub6 : outN D wStar ⊆ secondOutN D y := fun f hf0 => by
            have hf_notH : f ∉ H := fun hfH => hno_BH wStar hwStarB f hfH (mem_outN.mp hf0)
            refine mem_secondOutN.mpr ⟨fun h => hf_notH (h ▸ hyH), ?_, wStar,
              mem_outN.mp (mem_inter.mp hwStar).1, mem_outN.mp hf0⟩
            intro hyf
            rcases mem_union.mp (hout_H_sub y hyH (mem_outN.mpr hyf)) with h1 | h2
            · exact hf_notH h1
            · have : f ∈ outN D wStar ∩ Sy := mem_inter.mpr ⟨hf0, mem_inter.mpr ⟨mem_outN.mpr hyf, h2⟩⟩
              rw [hwStar0] at this; exact Finset.notMem_empty f this
          have hzH_not6 : zH ∉ outN D wStar := fun hm => hno_BH wStar hwStarB zH hzHH (mem_outN.mp hm)
          have h7 : 7 ≤ (secondOutN D y).card := by
            have hle := card_le_card (insert_subset hzH_N2 hsub6)
            rw [card_insert_of_notMem hzH_not6, hreg wStar] at hle; exact hle
          have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y hyH) (hH_lt6 y hyH)
          have h7R : (7 : ℝ) ≤ ((secondOutN D y).card : ℝ) := by exact_mod_cast h7
          have hnn : 0 ≤ ∑ w ∈ outN D y, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
          linarith
        · push Not at hsink
          have hs4 : Sy.card = 4 := by
            have hle4 : Sy.card ≤ 4 := by
              have := (card_le_card inter_subset_right : Sy.card ≤ B.card); omega
            by_contra hne4
            have h3 : Sy.card = 3 := by omega
            obtain ⟨wStar, hwStar, h0⟩ := threeFree_card_le_three_exists_sink hf
              (Finset.card_pos.mp (by omega : 0 < Sy.card)) (by omega)
            exact Finset.not_nonempty_empty (h0 ▸ hsink wStar hwStar)
          by_cases hExt5 : (extOutN D Sy).card ≤ 5
          · -- `Sy` is a `K_{4,5}` `4`-cycle ⇒ `d*(Sy) ≥ 1`, AND `y` hits `K` (`d* ≥ 6/5`)!
            have hSy_ge1 : ∀ w ∈ Sy, (1 : ℝ) ≤ dStarR6 D w := r6_k45_cycle_ge_one hf hreg hs4 hsink hExt5
            have hHdeg2 : (outN D y ∩ H).card = 2 := by
              have hsd := card_sdiff_add_card_inter (outN D y) H; rw [hreg y, hSy_eq, hs4] at hsd; omega
            have hyK_ne : (outN D y ∩ K).Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hsub : outN D y ∩ H ⊆ ({y1, y2} : Finset V).erase y := fun z hz => by
                have hzH := (mem_inter.mp hz).2
                have hz_notK : z ∉ K := fun hzK => by
                  have : z ∈ outN D y ∩ K := mem_inter.mpr ⟨(mem_inter.mp hz).1, hzK⟩
                  rw [hemp] at this; exact Finset.notMem_empty z this
                have hzy : z ≠ y := fun h => by
                  have h1 := mem_outN.mp (mem_inter.mp hz).1
                  exact isQFree_irrefl (by omega) hf2 y (h ▸ h1)
                exact mem_erase.mpr ⟨hzy, hHK_eq ▸ mem_sdiff.mpr ⟨hzH, hz_notK⟩⟩
              have hy_mem : y ∈ ({y1, y2} : Finset V) := hHK_eq ▸ mem_sdiff.mpr ⟨hyH, hy_notK⟩
              have hle := card_le_card hsub; rw [card_erase_of_mem hy_mem, card_pair hy12] at hle; omega
            obtain ⟨k0, hk0⟩ := hyK_ne
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y hyH) (hH_lt6 y hyH)
            have hsp := (sum_inter_add_sum_sdiff (outN D y) H (dStarR6 D)).symm
            rw [hSy_eq] at hsp
            have hin_ge : (6 / 5 : ℝ) ≤ ∑ w ∈ outN D y ∩ H, dStarR6 D w :=
              (hK_ge k0 (mem_inter.mp hk0).2).trans
                (single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) (mem_inter.mpr ⟨(mem_inter.mp hk0).1, hK_sub (mem_inter.mp hk0).2⟩))
            have hSy_sum : (4 : ℝ) ≤ ∑ w ∈ Sy, dStarR6 D w := by
              calc (4 : ℝ) = ∑ _w ∈ Sy, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hs4]; norm_num
                _ ≤ ∑ w ∈ Sy, dStarR6 D w := sum_le_sum hSy_ge1
            have h6R : (6 : ℝ) ≤ ((secondOutN D y).card : ℝ) := by exact_mod_cast hH_ge6 y hyH
            linarith
          · have hExt6 : 6 ≤ (extOutN D Sy).card := by omega
            have hsub6 : extOutN D Sy ⊆ secondOutN D y := fun f hf0 => by
              obtain ⟨hfU, hf_notSy⟩ := mem_sdiff.mp hf0
              obtain ⟨w, hwSy, hwf⟩ := mem_biUnion.mp hfU
              have hf_notH : f ∉ H := fun hfH => hno_BH w (mem_inter.mp hwSy).2 f hfH (mem_outN.mp hwf)
              refine mem_secondOutN.mpr ⟨fun h => hf_notH (h ▸ hyH), ?_, w,
                mem_outN.mp (mem_inter.mp hwSy).1, mem_outN.mp hwf⟩
              intro hyf
              rcases mem_union.mp (hout_H_sub y hyH (mem_outN.mpr hyf)) with h1 | h2
              · exact hf_notH h1
              · exact hf_notSy (mem_inter.mpr ⟨mem_outN.mpr hyf, h2⟩)
            have hzH_not6 : zH ∉ extOutN D Sy := fun hm => by
              obtain ⟨w, hwSy, hwz⟩ := mem_biUnion.mp (mem_sdiff.mp hm).1
              exact hno_BH w (mem_inter.mp hwSy).2 zH hzHH (mem_outN.mp hwz)
            have h7 : 7 ≤ (secondOutN D y).card := by
              have hle := card_le_card (insert_subset hzH_N2 hsub6)
              rw [card_insert_of_notMem hzH_not6] at hle; omega
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y hyH) (hH_lt6 y hyH)
            have h7R : (7 : ℝ) ≤ ((secondOutN D y).card : ℝ) := by exact_mod_cast h7
            have hnn : 0 ≤ ∑ w ∈ outN D y, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
    -- Now `d*(y2) ≥ 4/5` and `d*(y1) ≥ 11/15`:
    have hy2_ge : (4 / 5 : ℝ) ≤ dStarR6 D y2 := by
      by_cases hs3 : 3 ≤ (outN D y2 ∩ B).card
      · exact hy_sge3 y2 hy2H hy2_notK hs3
      · have hSy_eq : outN D y2 \ H = outN D y2 ∩ B := by
          ext w; simp only [mem_sdiff, mem_inter]
          constructor
          · rintro ⟨h1, h2⟩
            rcases mem_union.mp (hout_H_sub y2 hy2H h1) with hH | hB; exact absurd hH h2; exact ⟨h1, hB⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun hH => Finset.disjoint_left.mp hHB_disj hH h2⟩
        have hsd := card_sdiff_add_card_inter (outN D y2) H
        rw [hreg y2, hSy_eq, hy2_outK] at hsd
        have hK_eq : outN D y2 ∩ K = K :=
          Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hK4]; omega)
        have hK_sub_out : K ⊆ outN D y2 := fun x hx => (mem_inter.mp (hK_eq.symm ▸ hx)).1
        have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y2 hy2H) (hH_lt6 y2 hy2H)
        have hKsum : (24 / 5 : ℝ) ≤ ∑ w ∈ outN D y2, dStarR6 D w := by
          calc (24 / 5 : ℝ) = ∑ _x ∈ K, (6 / 5 : ℝ) := by rw [sum_const, nsmul_eq_mul, hK4]; norm_num
            _ ≤ ∑ x ∈ K, dStarR6 D x := sum_le_sum hK_ge
            _ ≤ ∑ w ∈ outN D y2, dStarR6 D w :=
                sum_le_sum_of_subset_of_nonneg hK_sub_out fun w _ _ => dStarR6_nonneg hf hreg w
        have h6R : (6 : ℝ) ≤ ((secondOutN D y2).card : ℝ) := by exact_mod_cast hH_ge6 y2 hy2H
        linarith
    have hy1_ge : (11 / 15 : ℝ) ≤ dStarR6 D y1 := by
      by_cases hs3 : 3 ≤ (outN D y1 ∩ B).card
      · have := hy_sge3 y1 hy1H hy1_notK hs3; linarith
      · have hSy_eq : outN D y1 \ H = outN D y1 ∩ B := by
          ext w; simp only [mem_sdiff, mem_inter]
          constructor
          · rintro ⟨h1, h2⟩
            rcases mem_union.mp (hout_H_sub y1 hy1H h1) with hH | hB; exact absurd hH h2; exact ⟨h1, hB⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun hH => Finset.disjoint_left.mp hHB_disj hH h2⟩
        have hsd := card_sdiff_add_card_inter (outN D y1) H
        rw [hreg y1, hSy_eq] at hsd
        have h1_sub_rest : outN D y1 ∩ H ⊆ insert y2 K := fun z hz => by
          have hzH := (mem_inter.mp hz).2; rw [hH_eq] at hzH
          rcases mem_insert.mp hzH with hzy1 | h2K
          · have h1 := mem_outN.mp (mem_inter.mp hz).1
            exact absurd (hzy1 ▸ h1) (isQFree_irrefl (by omega) hf2 y1)
          · exact h2K
        have hge4 : 4 ≤ (outN D y1 ∩ H).card := by omega
        have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad y1 hy1H) (hH_lt6 y1 hy1H)
        have h6R : (6 : ℝ) ≤ ((secondOutN D y1).card : ℝ) := by exact_mod_cast hH_ge6 y1 hy1H
        by_cases h12 : y2 ∈ outN D y1 ∩ H
        · have hK3 : 3 ≤ (outN D y1 ∩ K).card := by
            have hsub : (outN D y1 ∩ H).erase y2 ⊆ outN D y1 ∩ K := fun z hz => by
              obtain ⟨hzne, hzH⟩ := mem_erase.mp hz
              rcases mem_insert.mp (h1_sub_rest hzH) with h2 | hzK
              · exact absurd h2 hzne
              · exact mem_inter.mpr ⟨(mem_inter.mp hzH).1, hzK⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem h12] at hle; omega
          have hsub_u : insert y2 (outN D y1 ∩ K) ⊆ outN D y1 :=
            insert_subset (mem_inter.mp h12).1 inter_subset_left
          have hnot : y2 ∉ outN D y1 ∩ K := fun hm => hy2_notK (mem_inter.mp hm).2
          have hsum_ge : (22 / 5 : ℝ) ≤ ∑ w ∈ outN D y1, dStarR6 D w := by
            calc (22 / 5 : ℝ) = (4 / 5 : ℝ) + 3 * (6 / 5 : ℝ) := by norm_num
              _ ≤ dStarR6 D y2 + ((outN D y1 ∩ K).card : ℝ) * (6 / 5 : ℝ) := by
                  have h3R : (3 : ℝ) ≤ ((outN D y1 ∩ K).card : ℝ) := by exact_mod_cast hK3
                  linarith
              _ = dStarR6 D y2 + ∑ _x ∈ outN D y1 ∩ K, (6 / 5 : ℝ) := by rw [sum_const, nsmul_eq_mul]
              _ ≤ dStarR6 D y2 + ∑ x ∈ outN D y1 ∩ K, dStarR6 D x :=
                  add_le_add le_rfl (sum_le_sum fun x hx => hK_ge x (mem_inter.mp hx).2)
              _ = ∑ w ∈ insert y2 (outN D y1 ∩ K), dStarR6 D w := (sum_insert hnot).symm
              _ ≤ ∑ w ∈ outN D y1, dStarR6 D w :=
                  sum_le_sum_of_subset_of_nonneg hsub_u fun w _ _ => dStarR6_nonneg hf hreg w
          linarith
        · have hsubK : outN D y1 ∩ H ⊆ K := fun z hz => by
            rcases mem_insert.mp (h1_sub_rest hz) with rfl | hzK
            · exact absurd hz h12
            · exact hzK
          have heqK : outN D y1 ∩ H = K := Finset.eq_of_subset_of_card_le hsubK (by rw [hK4]; omega)
          have hK_sub_out : K ⊆ outN D y1 := fun x hx => (mem_inter.mp (heqK.symm ▸ hx)).1
          have hsum_ge : (24 / 5 : ℝ) ≤ ∑ w ∈ outN D y1, dStarR6 D w := by
            calc (24 / 5 : ℝ) = ∑ _x ∈ K, (6 / 5 : ℝ) := by rw [sum_const, nsmul_eq_mul, hK4]; norm_num
              _ ≤ ∑ x ∈ K, dStarR6 D x := sum_le_sum hK_ge
              _ ≤ ∑ w ∈ outN D y1, dStarR6 D w :=
                  sum_le_sum_of_subset_of_nonneg hK_sub_out fun w _ _ => dStarR6_nonneg hf hreg w
          linarith
    have hK_sum : (24 / 5 : ℝ) ≤ ∑ x ∈ K, dStarR6 D x := by
      calc (24 / 5 : ℝ) = ∑ _x ∈ K, (6 / 5 : ℝ) := by rw [sum_const, nsmul_eq_mul, hK4]; norm_num
        _ ≤ ∑ x ∈ K, dStarR6 D x := sum_le_sum hK_ge
    linarith

/-- **Case 2 (`|K| = 5`, `H = K ⊔ {v}`):** `6 ≤ ∑_{w ∈ H} d*(w)` whenever `d* < 6` on `H`. -/
lemma r6_case2_sum_ge_six {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {H B K : Finset V}
    (hH6 : H.card = 6) (hB5 : B.card = 5) (hHB_disj : Disjoint H B)
    (hout_H_sub : ∀ x ∈ H, outN D x ⊆ H ∪ B)
    (hH_ns : ∀ x ∈ H, (outN D x ∩ H).Nonempty)
    (hH_ge6 : ∀ x ∈ H, 6 ≤ (secondOutN D x).card)
    (hH_lt6 : ∀ x ∈ H, dStarR6 D x < 6)
    (hK_sub : K ⊆ H) (hK5 : K.card = 5)
    (hK_closed : ∀ x ∈ K, outN D x ∩ H ⊆ K) (hK_sc : IsSCIn D K) :
    (6 : ℝ) ≤ ∑ w ∈ H, dStarR6 D w := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hH_nobad : ∀ x ∈ H, (secondOutN D x).card ≠ 5 := fun x hx => by have := hH_ge6 x hx; omega
  have hK_ns : ∀ x ∈ K, (outN D x ∩ K).Nonempty := fun x hx => by
    obtain ⟨z, hz⟩ := hH_ns x (hK_sub hx)
    exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hK_closed x hx hz⟩⟩
  have hK_in : ∀ x ∈ K, (inN D x ∩ K).Nonempty := inN_nonempty_of_sc (by omega) hK_sc
  have hdiff1 : (H \ K).card = 1 := by rw [card_sdiff_of_subset hK_sub, hH6, hK5]
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hvH : v ∈ H := (mem_sdiff.mp (hv_eq ▸ mem_singleton_self v)).1
  have hv_notK : v ∉ K := (mem_sdiff.mp (hv_eq ▸ mem_singleton_self v)).2
  have hH_eq : H = insert v K := by
    ext z; simp only [mem_insert]
    constructor
    · intro hz
      by_cases hzK : z ∈ K
      · exact Or.inr hzK
      · left; exact mem_singleton.mp (hv_eq ▸ mem_sdiff.mpr ⟨hz, hzK⟩)
    · rintro (rfl | hzK); exact hvH; exact hK_sub hzK
  -- Since `K` is strongly connected on `5` vertices, `K` cannot be Type B1, so `Δ⁺(K) ≤ 2`!
  have hK_max2 : ∀ x ∈ K, (outN D x ∩ K).card ≤ 2 := by
    rcases threeFree_card_five_noSink_classify hf hK5 hK_ns with h1 | h2 | h3
    · exfalso
      obtain ⟨cyc, y, _, hy_notC, hKeq, _, _, hno_Cy, _⟩ := h1
      have hyK : y ∈ K := hKeq.symm ▸ mem_insert_self y _
      obtain ⟨z, hz⟩ := hK_in y hyK
      have hzK := (mem_inter.mp hz).2; rw [hKeq] at hzK
      rcases mem_insert.mp hzK with hzy | hzC
      · have h1' := mem_inN.mp (mem_inter.mp hz).1
        exact isQFree_irrefl (by omega) hf2 y (hzy ▸ h1')
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
        exact hno_Cy i (mem_inN.mp (mem_inter.mp hz).1)
    · obtain ⟨cyc, y, _, _, hKeq, _, _, _, hyOut, h0Out, h1Out, h2Out, h3Out⟩ := h2
      intro x hx; rw [hKeq] at hx
      rcases mem_insert.mp hx with rfl | hxC
      · rw [hyOut, card_singleton]; omega
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hxC
        fin_cases i
        · change (outN D (cyc 0) ∩ K).card ≤ 2; rw [h0Out, card_singleton]; omega
        · change (outN D (cyc 1) ∩ K).card ≤ 2; rw [h1Out, card_singleton]; omega
        · change (outN D (cyc 2) ∩ K).card ≤ 2; rw [h2Out]; exact card_le_two
        · change (outN D (cyc 3) ∩ K).card ≤ 2; rw [h3Out, card_singleton]; omega
    · obtain ⟨cyc, _, hKeq, _, hOut, _⟩ := h3
      intro x hx; rw [hKeq] at hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      rw [hOut i]; split_ifs
      · exact card_le_two
      · rw [card_singleton]; omega
  let K1 := K.filter fun x => (outN D x ∩ K).card = 1
  have hKge2_le : (K.filter fun x => 2 ≤ (outN D x ∩ K).card).card ≤ 2 :=
    (threeFree_card_five_noSink_props hf hK5 hK_ns).2.1
  have hK1_ge3 : 3 ≤ K1.card := by
    have hcov : K1 ∪ (K.filter fun x => 2 ≤ (outN D x ∩ K).card) = K := by
      ext x; simp only [mem_union, K1, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx; have hpos := Finset.card_pos.mpr (hK_ns x hx)
        by_cases h1 : (outN D x ∩ K).card = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hdj : Disjoint K1 (K.filter fun x => 2 ≤ (outN D x ∩ K).card) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc := congrArg Finset.card hcov; rw [card_union_of_disjoint hdj, hK5] at hc; omega
  have hout_K_sdiff_sub : ∀ x ∈ K, outN D x \ K ⊆ B := fun x hx w hw => by
    rcases mem_union.mp (hout_H_sub x (hK_sub hx) (mem_sdiff.mp hw).1) with hwH | hwB
    · exact absurd (hK_closed x hx (mem_inter.mpr ⟨(mem_sdiff.mp hw).1, hwH⟩)) (mem_sdiff.mp hw).2
    · exact hwB
  have hout_K1_eq : ∀ x ∈ K1, outN D x \ K = B := fun x hx => by
    have hsd := card_sdiff_add_card_inter (outN D x) K
    rw [hreg x, (mem_filter.mp hx).2] at hsd
    exact Finset.eq_of_subset_of_card_le (hout_K_sdiff_sub x (mem_filter.mp hx).1) (by rw [hB5]; omega)
  have hK1_allB : ∀ x ∈ K1, ∀ b ∈ B, D x b := fun x hx b hb =>
    mem_outN.mp (mem_sdiff.mp ((hout_K1_eq x hx).symm ▸ hb)).1
  -- Every `x ∈ K \ K1` hits `K1`:
  have hK2_hits_K1 : ∀ x ∈ K, x ∉ K1 → ∃ z ∈ outN D x ∩ K, z ∈ K1 := fun x hx hx1 => by
    have h2 : (outN D x ∩ K).card = 2 := by
      have hpos := Finset.card_pos.mpr (hK_ns x hx)
      have hne1 : (outN D x ∩ K).card ≠ 1 := fun h => hx1 (mem_filter.mpr ⟨hx, h⟩)
      have := hK_max2 x hx; omega
    by_contra hall; push Not at hall
    have hsub : outN D x ∩ K ⊆ (K.filter fun z => 2 ≤ (outN D z ∩ K).card).erase x := fun z hz => by
      have hzK := (mem_inter.mp hz).2
      have hzx : z ≠ x := fun h => by
        have h1 := mem_outN.mp (mem_inter.mp hz).1
        exact isQFree_irrefl (by omega) hf2 x (h ▸ h1)
      have hpos := Finset.card_pos.mpr (hK_ns z hzK)
      have hne1 : (outN D z ∩ K).card ≠ 1 := fun h => hall z hz (mem_filter.mpr ⟨hzK, h⟩)
      exact mem_erase.mpr ⟨hzx, mem_filter.mpr ⟨hzK, by omega⟩⟩
    have hx_mem : x ∈ K.filter fun z => 2 ≤ (outN D z ∩ K).card := mem_filter.mpr ⟨hx, by omega⟩
    have := card_le_card hsub; rw [card_erase_of_mem hx_mem] at this; omega
  have hno_BK : ∀ b ∈ B, ∀ x ∈ K, ¬ D b x := fun b hb x hx hbx => by
    by_cases hx1 : x ∈ K1
    · exact isQFree_asymm (le_refl 2) hf2 (hK1_allB x hx1 b hb) hbx
    · obtain ⟨z, hz, hz1⟩ := hK2_hits_K1 x hx hx1
      exact isQFree_no_tri hf hbx (mem_outN.mp (mem_inter.mp hz).1) (hK1_allB z hz1 b hb)
  by_cases hB_trap : IsTrap5 D B
  · -- **Subcase 2A (`B ∈ T_5`):** prove `e(B → v) = 0`, `d*(K) ≥ 1`, and `d*(v) ≥ 1`!
    obtain ⟨hE5, hB1_ge3, hB1_allE, _, _, _, _, _⟩ := r6_trap5_struct hf hreg hB_trap
    let E := extOutN D B
    let B1 := B.filter fun w => (outN D w ∩ B).card = 1
    have hv_outK : outN D v ∩ H = outN D v ∩ K := by
      ext z; simp only [mem_inter, mem_outN, hH_eq, mem_insert]
      constructor
      · rintro ⟨hvz, hzv | hzK⟩
        · exact absurd (hzv ▸ hvz) (isQFree_irrefl (by omega) hf2 v)
        · exact ⟨hvz, hzK⟩
      · rintro ⟨hvz, hzK⟩; exact ⟨hvz, Or.inr hzK⟩
    have hno_Bv : ∀ b ∈ B, ¬ D b v := fun b0 hb0 hb0v => by
      have hvE : v ∈ E := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b0, hb0, mem_outN.mpr hb0v⟩,
        fun hvB => Finset.disjoint_left.mp hHB_disj hvH hvB⟩
      have hSv_sub : outN D v \ H ⊆ B \ B1 := fun w hw => by
        have hwB : w ∈ B := by
          rcases mem_union.mp (hout_H_sub v hvH (mem_sdiff.mp hw).1) with h1 | h2
          · exact absurd h1 (mem_sdiff.mp hw).2
          · exact h2
        exact mem_sdiff.mpr ⟨hwB, fun hw1 =>
          isQFree_asymm (le_refl 2) hf2 (hB1_allE w hw1 v hvE) (mem_outN.mp (mem_sdiff.mp hw).1)⟩
      have hsd := card_sdiff_add_card_inter (outN D v) H
      have hle2 : (outN D v \ H).card ≤ 2 := by
        have := card_le_card hSv_sub
        rw [card_sdiff_of_subset (filter_subset _ _), hB5] at this
        have hB1_3 : 3 ≤ B1.card := hB1_ge3; omega
      rw [hreg v, hv_outK] at hsd
      have hvk_ge4 : 4 ≤ (outN D v ∩ K).card := by omega
      have hhit : ((outN D v ∩ K) ∩ K1).Nonempty := by
        have hu := card_union_add_card_inter (outN D v ∩ K) K1
        have hle := card_le_card (union_subset inter_subset_right (filter_subset _ _) : (outN D v ∩ K) ∪ K1 ⊆ K)
        rw [hK5] at hle; exact Finset.card_pos.mp (by omega)
      obtain ⟨x0, hx0⟩ := hhit
      exact isQFree_no_tri hf (mem_outN.mp (mem_inter.mp (mem_inter.mp hx0).1).1)
        (hK1_allB x0 (mem_inter.mp hx0).2 b0 hb0) hb0v
    have hE_disj_HB : ∀ e ∈ E, e ∉ H ∧ e ∉ B := fun e he => by
      obtain ⟨heU, he_notB⟩ := mem_sdiff.mp he
      obtain ⟨b, hbB, hbe⟩ := mem_biUnion.mp heU
      refine ⟨fun heH => ?_, he_notB⟩
      rw [hH_eq] at heH
      rcases mem_insert.mp heH with rfl | heK
      · exact hno_Bv b hbB (mem_outN.mp hbe)
      · exact hno_BK b hbB e heK (mem_outN.mp hbe)
    -- Every `x ∈ K \ K1` satisfies `7 ≤ |N₂⁺(x)|`:
    have hK2_Tplus : ∀ x ∈ K, x ∉ K1 → 7 ≤ (secondOutN D x).card := fun x hx hx1 => by
      have hx2 : (outN D x ∩ K).card = 2 := by
        have hpos := Finset.card_pos.mpr (hK_ns x hx)
        have hne1 : (outN D x ∩ K).card ≠ 1 := fun h => hx1 (mem_filter.mpr ⟨hx, h⟩)
        have := hK_max2 x hx; omega
      let Sx := outN D x \ K
      have hSx_sub : Sx ⊆ B := hout_K_sdiff_sub x hx
      have hSx4 : Sx.card = 4 := by
        have hsd := card_sdiff_add_card_inter (outN D x) K; rw [hreg x, hx2] at hsd; dsimp only [Sx]; omega
      have hhit : (Sx ∩ B1).Nonempty := by
        have hu := card_union_add_card_inter Sx B1
        have hle := card_le_card (union_subset hSx_sub (filter_subset _ _) : Sx ∪ B1 ⊆ B)
        rw [hB5] at hle; have hB1_3 : 3 ≤ B1.card := hB1_ge3; exact Finset.card_pos.mp (by omega)
      obtain ⟨b1, hb1⟩ := hhit
      have hE_sub : E ⊆ secondOutN D x := fun e he => by
        obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e he
        refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hK_sub hx), ?_, b1,
          mem_outN.mp (mem_sdiff.mp (mem_inter.mp hb1).1).1, hB1_allE b1 (mem_inter.mp hb1).2 e he⟩
        intro hxe
        rcases mem_union.mp (hout_H_sub x (hK_sub hx) (mem_outN.mpr hxe)) with h1 | h2
        · exact he_notH h1
        · exact he_notB h2
      have hBsd1 : (B \ Sx).card = 1 := by rw [card_sdiff_of_subset hSx_sub, hB5, hSx4]
      obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp hBsd1
      have hb0B : b0 ∈ B := (mem_sdiff.mp (hb0_eq ▸ mem_singleton_self b0)).1
      have hb0_notSx : b0 ∉ Sx := (mem_sdiff.mp (hb0_eq ▸ mem_singleton_self b0)).2
      obtain ⟨z1, hz1, hz1K1⟩ := hK2_hits_K1 x hx hx1
      have hb0_N2 : b0 ∈ secondOutN D x := by
        refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj (hK_sub hx) (h ▸ hb0B), ?_, z1,
          mem_outN.mp (mem_inter.mp hz1).1, hK1_allB z1 hz1K1 b0 hb0B⟩
        intro hxb0; exact hb0_notSx (mem_sdiff.mpr ⟨mem_outN.mpr hxb0, fun h => Finset.disjoint_left.mp hHB_disj (hK_sub h) hb0B⟩)
      obtain ⟨zStar, hzStar, hzSink⟩ := threeFree_card_le_three_exists_sink hf
        (Finset.card_pos.mp (by omega : 0 < (outN D x ∩ K).card)) (by omega)
      obtain ⟨k', hk'⟩ := hK_ns zStar (mem_inter.mp hzStar).2
      have hk'K : k' ∈ K := (mem_inter.mp hk').2
      have hk'_N2 : k' ∈ secondOutN D x := by
        refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hzStar).1)
          (h ▸ mem_outN.mp (mem_inter.mp hk').1), ?_, zStar, mem_outN.mp (mem_inter.mp hzStar).1, mem_outN.mp (mem_inter.mp hk').1⟩
        intro hxk'
        have : k' ∈ outN D zStar ∩ (outN D x ∩ K) := mem_inter.mpr ⟨(mem_inter.mp hk').1, mem_inter.mpr ⟨mem_outN.mpr hxk', hk'K⟩⟩
        rw [hzSink] at this; exact Finset.notMem_empty k' this
      have hb0_notE : b0 ∉ E := fun hm => (hE_disj_HB b0 hm).2 hb0B
      have hk'_notE : k' ∉ E := fun hm => (hE_disj_HB k' hm).1 (hK_sub hk'K)
      have hk'_neb0 : k' ≠ b0 := fun h => Finset.disjoint_left.mp hHB_disj (hK_sub hk'K) (h ▸ hb0B)
      have hle := card_le_card (insert_subset hk'_N2 (insert_subset hb0_N2 hE_sub))
      rw [card_insert_of_notMem (by simp [hk'_neb0, hk'_notE]), card_insert_of_notMem hb0_notE, hE5] at hle
      exact hle
    have hK_floor_of_B : ∀ c : ℝ, c ≤ 1 → (6 * c ≤ ∑ w ∈ B, dStarR6 D w) →
        ∀ x ∈ K, (6 / 5 : ℝ) * c ≤ dStarR6 D x := fun c hc1 hBge =>
      dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < K.card))
        hK_ns (fun z hz => hH_nobad z (hK_sub hz)) (c := c) (by linarith) fun z hz => by
          by_cases hz1 : z ∈ K1
          · rw [hout_K1_eq z hz1]
            have h6R : (6 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hH_ge6 z (hK_sub hz)
            linarith
          · have h7R : (7 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hK2_Tplus z hz hz1
            have hnn : 0 ≤ ∑ w ∈ outN D z \ K, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
    have hB_floor : (5 : ℝ) ≤ ∑ w ∈ B, dStarR6 D w := r6_trap5_potential_floor hf hreg B hB_trap
    have hK_ge1 : ∀ x ∈ K, (1 : ℝ) ≤ dStarR6 D x := fun x hx => by
      have := hK_floor_of_B (5 / 6 : ℝ) (by norm_num) (by linarith) x hx; linarith
    -- Prove `1 ≤ d*(v)`:
    have hv_ge1 : (1 : ℝ) ≤ dStarR6 D v := by
      let Kv := outN D v ∩ K
      let Sv := outN D v ∩ B
      have hSv_eq : outN D v \ H = Sv := by
        ext w; simp only [mem_sdiff, Sv, mem_inter]
        constructor
        · rintro ⟨h1, h2⟩
          rcases mem_union.mp (hout_H_sub v hvH h1) with hH | hB; exact absurd hH h2; exact ⟨h1, hB⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun hH => Finset.disjoint_left.mp hHB_disj hH h2⟩
      have hkv_ge1 : 1 ≤ Kv.card := by dsimp only [Kv]; rw [← hv_outK]; exact Finset.card_pos.mpr (hH_ns v hvH)
      have hkv_le5 : Kv.card ≤ 5 := (card_le_card inter_subset_right).trans hK5.le
      have hSv_card : Sv.card = 6 - Kv.card := by
        have hsd := card_sdiff_add_card_inter (outN D v) H; rw [hreg v, hv_outK, hSv_eq] at hsd; dsimp only [Kv]; omega
      by_cases hkv1 : Kv.card = 1
      · have hSvB : Sv = B := Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hB5]; omega)
        have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad v hvH) (hH_lt6 v hvH)
        have hsp := (sum_inter_add_sum_sdiff (outN D v) H (dStarR6 D)).symm
        obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < Kv.card)
        have hin1 : (1 : ℝ) ≤ ∑ w ∈ outN D v ∩ H, dStarR6 D w :=
          (hK_ge1 k0 (mem_inter.mp hk0).2).trans
            (single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) (hv_outK.symm ▸ hk0))
        rw [hSv_eq, hSvB] at hsp
        have h6R : (6 : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hH_ge6 v hvH
        linarith
      · by_cases hkv5 : Kv.card = 5
        · have hKv_eq : Kv = K := Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hK5, hkv5])
          have hSv1 : Sv.card = 1 := by omega
          obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hSv1
          have hw0_m : w0 ∈ Sv := hw0_eq ▸ mem_singleton_self w0
          have hw0B : w0 ∈ B := (mem_inter.mp hw0_m).2
          by_cases hdeg4 : (outN D w0 ∩ B).card = 4
          · rcases r6_trap5_typeB1_k4_branch hf hreg hB_trap hw0B hdeg4 with hw0_ge1 | ⟨hw0_ge, hB_28⟩
            · have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad v hvH) (hH_lt6 v hvH)
              have hsp := (sum_inter_add_sum_sdiff (outN D v) H (dStarR6 D)).symm
              rw [hv_outK, show outN D v ∩ K = K from hKv_eq, hSv_eq, hw0_eq, sum_singleton] at hsp
              have hKsum5 : (5 : ℝ) ≤ ∑ x ∈ K, dStarR6 D x := by
                calc (5 : ℝ) = ∑ _x ∈ K, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hK5]; norm_num
                  _ ≤ ∑ x ∈ K, dStarR6 D x := sum_le_sum hK_ge1
              have h6R : (6 : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hH_ge6 v hvH
              linarith
            · have hK_boost : ∀ x ∈ K, (28 / 25 : ℝ) ≤ dStarR6 D x := fun x hx => by
                have := hK_floor_of_B (28 / 30 : ℝ) (by norm_num) (by linarith) x hx; linarith
              have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad v hvH) (hH_lt6 v hvH)
              have hsp := (sum_inter_add_sum_sdiff (outN D v) H (dStarR6 D)).symm
              rw [hv_outK, show outN D v ∩ K = K from hKv_eq, hSv_eq, hw0_eq, sum_singleton] at hsp
              have hKsum : 5 * (28 / 25 : ℝ) ≤ ∑ x ∈ K, dStarR6 D x := by
                calc 5 * (28 / 25 : ℝ) = ∑ _x ∈ K, (28 / 25 : ℝ) := by rw [sum_const, nsmul_eq_mul, hK5]; norm_num
                  _ ≤ ∑ x ∈ K, dStarR6 D x := sum_le_sum hK_boost
              have h6R : (6 : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hH_ge6 v hvH
              linarith
          · have hw0_le3 : (outN D w0 ∩ B).card ≤ 3 := by
              have hsub : outN D w0 ∩ B ⊆ B.erase w0 := fun z hz =>
                mem_erase.mpr ⟨fun h => by
                  have h1 := mem_outN.mp (mem_inter.mp hz).1
                  exact isQFree_irrefl (by omega) hf2 w0 (h ▸ h1), (mem_inter.mp hz).2⟩
              have := card_le_card hsub; rw [card_erase_of_mem hw0B, hB5] at this; omega
            obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < K1.card)
            have hvk0 : D v k0 := mem_outN.mp (mem_inter.mp (hKv_eq.symm ▸ (mem_filter.mp hk0).1)).1
            have hB4_sub : B.erase w0 ⊆ secondOutN D v := fun b hb => by
              obtain ⟨hbne, hbB⟩ := mem_erase.mp hb
              refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj hvH (h ▸ hbB), ?_, k0,
                hvk0, hK1_allB k0 hk0 b hbB⟩
              intro hvb
              have hm : b ∈ Sv := mem_inter.mpr ⟨mem_outN.mpr hvb, hbB⟩
              rw [hw0_eq, mem_singleton] at hm; exact hbne hm
            have hE3_sub : outN D w0 \ B ⊆ secondOutN D v := fun e he => by
              have heE : e ∈ E := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w0, hw0B, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
              obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e heE
              refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hvH), ?_, w0,
                mem_outN.mp (mem_inter.mp hw0_m).1, mem_outN.mp (mem_sdiff.mp he).1⟩
              intro hve
              rcases mem_union.mp (hout_H_sub v hvH (mem_outN.mpr hve)) with h1 | h2
              · exact he_notH h1
              · exact he_notB h2
            have hdj : Disjoint (B.erase w0) (outN D w0 \ B) :=
              Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_erase.mp h1).2
            have hsd0 := card_sdiff_add_card_inter (outN D w0) B; rw [hreg w0] at hsd0
            have h7 : 7 ≤ (secondOutN D v).card := by
              have hle := card_le_card (union_subset hB4_sub hE3_sub)
              rw [card_union_of_disjoint hdj, card_erase_of_mem hw0B, hB5] at hle; omega
            have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad v hvH) (hH_lt6 v hvH)
            have h7R : (7 : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast h7
            have hnn : 0 ≤ ∑ w ∈ outN D v, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
        · -- `k_v ∈ {2, 3, 4}`: prove `7 ≤ |N₂⁺(v)|`!
          have hv_Tplus : 7 ≤ (secondOutN D v).card := by
            by_cases hkv2 : Kv.card = 2
            · have hSv4 : Sv.card = 4 := by omega
              have hhitB : (Sv ∩ B1).Nonempty := by
                have hu := card_union_add_card_inter Sv B1
                have hle := card_le_card (union_subset inter_subset_right (filter_subset _ _) : Sv ∪ B1 ⊆ B)
                rw [hB5] at hle; have hB1_3 : 3 ≤ B1.card := hB1_ge3; exact Finset.card_pos.mp (by omega)
              obtain ⟨b1, hb1⟩ := hhitB
              have hE_sub : E ⊆ secondOutN D v := fun e he => by
                obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e he
                refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hvH), ?_, b1,
                  mem_outN.mp (mem_inter.mp (mem_inter.mp hb1).1).1, hB1_allE b1 (mem_inter.mp hb1).2 e he⟩
                intro hve
                rcases mem_union.mp (hout_H_sub v hvH (mem_outN.mpr hve)) with h1 | h2
                · exact he_notH h1
                · exact he_notB h2
              by_cases hhitK1 : (Kv ∩ K1).Nonempty
              · obtain ⟨k0, hk0⟩ := hhitK1
                have hBsd1 : (B \ Sv).card = 1 := by rw [card_sdiff_of_subset inter_subset_right, hB5, hSv4]
                obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp hBsd1
                have hb0B : b0 ∈ B := (mem_sdiff.mp (hb0_eq ▸ mem_singleton_self b0)).1
                have hb0_notSv : b0 ∉ Sv := (mem_sdiff.mp (hb0_eq ▸ mem_singleton_self b0)).2
                have hb0_N2 : b0 ∈ secondOutN D v := by
                  refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj hvH (h ▸ hb0B), ?_, k0,
                    mem_outN.mp (mem_inter.mp (mem_inter.mp hk0).1).1, hK1_allB k0 (mem_inter.mp hk0).2 b0 hb0B⟩
                  intro hvb0; exact hb0_notSv (mem_inter.mpr ⟨mem_outN.mpr hvb0, hb0B⟩)
                have hdiffK_ne : (K \ Kv).Nonempty := by
                  rw [← Finset.card_pos, card_sdiff_of_subset inter_subset_right, hK5, hkv2]; omega
                obtain ⟨x0, hx0, x1, hx1, hx01⟩ :=
                  exists_arc_leaving_proper_of_sc hK_sc inter_subset_right
                    (Finset.card_pos.mp (by omega : 0 < Kv.card)) hdiffK_ne
                have hx1K : x1 ∈ K := (mem_sdiff.mp hx1).1
                have hx1_N2 : x1 ∈ secondOutN D v := by
                  refine mem_secondOutN.mpr ⟨fun h => hv_notK (h ▸ hx1K), ?_, x0,
                    mem_outN.mp (mem_inter.mp hx0).1, hx01⟩
                  intro hvx1; exact (mem_sdiff.mp hx1).2 (mem_inter.mpr ⟨mem_outN.mpr hvx1, hx1K⟩)
                have hb0_notE : b0 ∉ E := fun hm => (hE_disj_HB b0 hm).2 hb0B
                have hx1_notE : x1 ∉ E := fun hm => (hE_disj_HB x1 hm).1 (hK_sub hx1K)
                have hx1_neb0 : x1 ≠ b0 := fun h => Finset.disjoint_left.mp hHB_disj (hK_sub hx1K) (h ▸ hb0B)
                have hle := card_le_card (insert_subset hx1_N2 (insert_subset hb0_N2 hE_sub))
                rw [card_insert_of_notMem (by simp [hx1_neb0, hx1_notE]), card_insert_of_notMem hb0_notE, hE5] at hle
                exact hle
              · -- `Kv ∩ K1 = ∅`: `|K1| = 3`, so `K` is Type B3 2-chord and `Kv = {cyc 0, cyc 1}`, putting `{cyc 2, cyc 3} ⊆ N₂⁺(v)`!
                rw [Finset.not_nonempty_iff_eq_empty] at hhitK1
                have hdjK : Disjoint Kv K1 := Finset.disjoint_iff_inter_eq_empty.mpr hhitK1
                have hleK := card_le_card (union_subset inter_subset_right (filter_subset _ _) : Kv ∪ K1 ⊆ K)
                rw [card_union_of_disjoint hdjK, hK5, hkv2] at hleK
                have hK1_3 : K1.card = 3 := by omega
                rcases threeFree_card_five_noSink_classify hf hK5 hK_ns with h1 | h2 | h3
                · exfalso
                  obtain ⟨cyc, _, hinj, _, hKeq, _, hOut, _, _⟩ := h1
                  have hsub : univ.image cyc ⊆ K1 := fun z hz => by
                    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
                    exact mem_filter.mpr ⟨hKeq.symm ▸ mem_insert_of_mem hz, by rw [hOut i, card_singleton]⟩
                  have := card_le_card hsub; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; omega
                · exfalso
                  obtain ⟨cyc, y, hinj, hy_notC, hKeq, _, _, _, hyOut, h0Out, h1Out, _, h3Out⟩ := h2
                  have hsub : insert y {cyc 0, cyc 1, cyc 3} ⊆ K1 := by
                    intro z hz; simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl | rfl
                    · exact mem_filter.mpr ⟨hKeq.symm ▸ mem_insert_self _ _, by rw [hyOut, card_singleton]⟩
                    · exact mem_filter.mpr ⟨hKeq.symm ▸ mem_insert_of_mem (mem_image_of_mem cyc (mem_univ 0)), by rw [h0Out, card_singleton]⟩
                    · exact mem_filter.mpr ⟨hKeq.symm ▸ mem_insert_of_mem (mem_image_of_mem cyc (mem_univ 1)), by rw [h1Out, card_singleton]⟩
                    · exact mem_filter.mpr ⟨hKeq.symm ▸ mem_insert_of_mem (mem_image_of_mem cyc (mem_univ 3)), by rw [h3Out, card_singleton]⟩
                  have hne01 : cyc 0 ≠ cyc 1 := fun h => by have := hinj h; simp at this
                  have hne03 : cyc 0 ≠ cyc 3 := fun h => by have := hinj h; simp at this
                  have hne13 : cyc 1 ≠ cyc 3 := fun h => by have := hinj h; simp at this
                  have hney : y ∉ ({cyc 0, cyc 1, cyc 3} : Finset V) := fun h => by
                    simp only [mem_insert, mem_singleton] at h
                    rcases h with rfl | rfl | rfl <;> exact hy_notC (mem_image_of_mem cyc (mem_univ _))
                  have hc4 : (insert y ({cyc 0, cyc 1, cyc 3} : Finset V)).card = 4 := by
                    rw [card_insert_of_notMem hney, card_insert_of_notMem (by simp [hne01, hne03]), card_pair hne13]
                  have := card_le_card hsub; omega
                · obtain ⟨cyc, hinj, hKeq, hcycD, hOut, hchords⟩ := h3
                  have hmem_i : ∀ i : Fin 5, cyc i ∈ K := fun i => hKeq.symm ▸ mem_image_of_mem cyc (mem_univ i)
                  rcases hchords with h0ch | ⟨_, hrest0⟩ | ⟨_, h13, hrest01⟩
                  · exfalso
                    have hsub : K ⊆ K1 := fun z hz => by
                      rw [hKeq] at hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
                      exact mem_filter.mpr ⟨hmem_i i, by rw [hOut i]; simp only [h0ch i, ↓reduceIte, card_singleton]⟩
                    have := card_le_card hsub; omega
                  · exfalso
                    have hsub : K.erase (cyc 0) ⊆ K1 := fun z hz => by
                      obtain ⟨hne0, hzK⟩ := mem_erase.mp hz
                      rw [hKeq] at hzK; obtain ⟨i, _, rfl⟩ := mem_image.mp hzK
                      have hi0 : i ≠ 0 := fun h => hne0 (congrArg cyc h)
                      exact mem_filter.mpr ⟨hmem_i i, by rw [hOut i]; simp only [hrest0 i hi0, ↓reduceIte, card_singleton]⟩
                    have := card_le_card hsub; rw [card_erase_of_mem (hmem_i 0), hK5] at this; omega
                  · have h234_K1 : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → cyc i ∈ K1 := fun i hi0 hi1 =>
                      mem_filter.mpr ⟨hmem_i i, by rw [hOut i]; simp only [hrest01 i hi0 hi1, ↓reduceIte, card_singleton]⟩
                    have hKv_sub : Kv ⊆ {cyc 0, cyc 1} := fun z hz => by
                      have hzK := (mem_inter.mp hz).2
                      rw [hKeq] at hzK; obtain ⟨i, _, rfl⟩ := mem_image.mp hzK
                      by_cases hi0 : i = 0
                      · subst hi0; exact mem_insert_self _ _
                      · by_cases hi1 : i = 1
                        · subst hi1; exact mem_insert_of_mem (mem_singleton_self _)
                        · exact absurd (h234_K1 i hi0 hi1) (Finset.disjoint_left.mp hdjK hz)
                    have hne01 : cyc 0 ≠ cyc 1 := fun h => by have := hinj h; simp at this
                    have hKv_eq : Kv = {cyc 0, cyc 1} :=
                      Finset.eq_of_subset_of_card_le hKv_sub (by rw [card_pair hne01, hkv2])
                    have hv_c1 : D v (cyc 1) := mem_outN.mp (mem_inter.mp (hKv_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
                    have hc2_N2 : cyc 2 ∈ secondOutN D v := by
                      refine mem_secondOutN.mpr ⟨fun h => hv_notK (h ▸ hmem_i 2), ?_, cyc 1, hv_c1, hcycD 1⟩
                      intro hv2
                      have hm : cyc 2 ∈ Kv := mem_inter.mpr ⟨mem_outN.mpr hv2, hmem_i 2⟩
                      rw [hKv_eq] at hm; simp only [mem_insert, mem_singleton] at hm
                      rcases hm with h | h <;> (have := hinj h; simp at this)
                    have hc3_N2 : cyc 3 ∈ secondOutN D v := by
                      refine mem_secondOutN.mpr ⟨fun h => hv_notK (h ▸ hmem_i 3), ?_, cyc 1, hv_c1, h13⟩
                      intro hv3
                      have hm : cyc 3 ∈ Kv := mem_inter.mpr ⟨mem_outN.mpr hv3, hmem_i 3⟩
                      rw [hKv_eq] at hm; simp only [mem_insert, mem_singleton] at hm
                      rcases hm with h | h <;> (have := hinj h; simp at this)
                    have h23_ne : cyc 2 ≠ cyc 3 := fun h => by have := hinj h; simp at this
                    have hc2_notE : cyc 2 ∉ E := fun hm => (hE_disj_HB (cyc 2) hm).1 (hK_sub (hmem_i 2))
                    have hc3_notE : cyc 3 ∉ E := fun hm => (hE_disj_HB (cyc 3) hm).1 (hK_sub (hmem_i 3))
                    have hle := card_le_card (insert_subset hc2_N2 (insert_subset hc3_N2 hE_sub))
                    rw [card_insert_of_notMem (by simp [h23_ne, hc2_notE]), card_insert_of_notMem hc3_notE, hE5] at hle
                    exact hle
            · -- `k_v ∈ {3, 4}`: `Kv` hits `K1` (`3 + 3 > 5`), putting `B \ Sv` (size `k_v - 1 ≥ 2`) in `N₂⁺(v)`!
              have hhitK1 : (Kv ∩ K1).Nonempty := by
                have hu := card_union_add_card_inter Kv K1
                have hle := card_le_card (union_subset inter_subset_right (filter_subset _ _) : Kv ∪ K1 ⊆ K)
                rw [hK5] at hle; exact Finset.card_pos.mp (by omega)
              obtain ⟨k0, hk0⟩ := hhitK1
              have hBsd_N2 : B \ Sv ⊆ secondOutN D v := fun b hb => by
                obtain ⟨hbB, hb_notSv⟩ := mem_sdiff.mp hb
                refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj hvH (h ▸ hbB), ?_, k0,
                  mem_outN.mp (mem_inter.mp (mem_inter.mp hk0).1).1, hK1_allB k0 (mem_inter.mp hk0).2 b hbB⟩
                intro hvb; exact hb_notSv (mem_inter.mpr ⟨mem_outN.mpr hvb, hbB⟩)
              have hBsd_card : (B \ Sv).card = Kv.card - 1 := by
                rw [card_sdiff_of_subset inter_subset_right, hB5, hSv_card]; omega
              by_cases hhitB : (Sv ∩ B1).Nonempty
              · obtain ⟨b1, hb1⟩ := hhitB
                have hE_sub : E ⊆ secondOutN D v := fun e he => by
                  obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e he
                  refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hvH), ?_, b1,
                    mem_outN.mp (mem_inter.mp (mem_inter.mp hb1).1).1, hB1_allE b1 (mem_inter.mp hb1).2 e he⟩
                  intro hve
                  rcases mem_union.mp (hout_H_sub v hvH (mem_outN.mpr hve)) with h1 | h2
                  · exact he_notH h1
                  · exact he_notB h2
                have hdj : Disjoint (B \ Sv) E :=
                  Finset.disjoint_left.mpr fun z h1 h2 => (hE_disj_HB z h2).2 (mem_sdiff.mp h1).1
                have hle := card_le_card (union_subset hBsd_N2 hE_sub)
                rw [card_union_of_disjoint hdj, hBsd_card, hE5] at hle; omega
              · rw [Finset.not_nonempty_iff_eq_empty] at hhitB
                have hdj : Disjoint Sv B1 := Finset.disjoint_iff_inter_eq_empty.mpr hhitB
                have hle_u := card_le_card (union_subset inter_subset_right (filter_subset _ _) : Sv ∪ B1 ⊆ B)
                rw [card_union_of_disjoint hdj, hB5] at hle_u
                have hB1_3ge : 3 ≤ B1.card := hB1_ge3
                have hSv2 : Sv.card = 2 := by omega
                have hB1_3 : B1.card = 3 := by omega
                obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < Sv.card)
                have hb0B : b0 ∈ B := (mem_inter.mp hb0).2
                have hb0_deg2 : (outN D b0 ∩ B).card = 2 := by
                  rcases threeFree_card_five_noSink_classify hf hB5 hB_trap.2.1 with h1 | h2 | h3
                  · exfalso
                    obtain ⟨bcyc, _, hbinj, _, hBeq, _, hbOut, _, _⟩ := h1
                    have hsub : univ.image bcyc ⊆ B1 := fun z hz => by
                      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
                      exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_of_mem hz, by rw [hbOut i, card_singleton]⟩
                    have := card_le_card hsub; rw [card_image_of_injective _ hbinj, card_univ, Fintype.card_fin] at this; omega
                  · exfalso
                    obtain ⟨bcyc, by0, hbinj, hby_notC, hBeq, _, _, _, hbyOut, hb0Out, hb1Out, _, hb3Out⟩ := h2
                    have hsub : insert by0 {bcyc 0, bcyc 1, bcyc 3} ⊆ B1 := by
                      intro z hz; simp only [mem_insert, mem_singleton] at hz
                      rcases hz with rfl | rfl | rfl | rfl
                      · exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_self _ _, by rw [hbyOut, card_singleton]⟩
                      · exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem bcyc (mem_univ 0)), by rw [hb0Out, card_singleton]⟩
                      · exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem bcyc (mem_univ 1)), by rw [hb1Out, card_singleton]⟩
                      · exact mem_filter.mpr ⟨hBeq.symm ▸ mem_insert_of_mem (mem_image_of_mem bcyc (mem_univ 3)), by rw [hb3Out, card_singleton]⟩
                    have hne01 : bcyc 0 ≠ bcyc 1 := fun h => by have := hbinj h; simp at this
                    have hne03 : bcyc 0 ≠ bcyc 3 := fun h => by have := hbinj h; simp at this
                    have hne13 : bcyc 1 ≠ bcyc 3 := fun h => by have := hbinj h; simp at this
                    have hney : by0 ∉ ({bcyc 0, bcyc 1, bcyc 3} : Finset V) := fun h => by
                      simp only [mem_insert, mem_singleton] at h
                      rcases h with rfl | rfl | rfl <;> exact hby_notC (mem_image_of_mem bcyc (mem_univ _))
                    have hc4 : (insert by0 ({bcyc 0, bcyc 1, bcyc 3} : Finset V)).card = 4 := by
                      rw [card_insert_of_notMem hney, card_insert_of_notMem (by simp [hne01, hne03]), card_pair hne13]
                    have := card_le_card hsub; omega
                  · obtain ⟨bcyc, hbinj, hBeq, _, hbOut, _⟩ := h3
                    rw [hBeq] at hb0B; obtain ⟨i, _, rfl⟩ := mem_image.mp hb0B
                    rw [hbOut i]; split_ifs with hP
                    · exact card_pair fun h => by have := congrArg Fin.val (hbinj h); dsimp only at this; omega
                    · exfalso
                      have hb0B1 : bcyc i ∈ B1 := mem_filter.mpr ⟨hBeq.symm ▸ mem_image_of_mem bcyc (mem_univ i),
                        by rw [hbOut i]; simp only [hP, ↓reduceIte, card_singleton]⟩
                      exact Finset.disjoint_left.mp hdj hb0 hb0B1
                have hE4_sub : outN D b0 \ B ⊆ secondOutN D v := fun e he => by
                  have heE : e ∈ E := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b0, hb0B, (mem_sdiff.mp he).1⟩, (mem_sdiff.mp he).2⟩
                  obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e heE
                  refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hvH), ?_, b0,
                    mem_outN.mp (mem_inter.mp hb0).1, mem_outN.mp (mem_sdiff.mp he).1⟩
                  intro hve
                  rcases mem_union.mp (hout_H_sub v hvH (mem_outN.mpr hve)) with h1 | h2
                  · exact he_notH h1
                  · exact he_notB h2
                have hdj_BE4 : Disjoint (B \ Sv) (outN D b0 \ B) :=
                  Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
                have hsd0 := card_sdiff_add_card_inter (outN D b0) B; rw [hreg b0, hb0_deg2] at hsd0
                have hle := card_le_card (union_subset hBsd_N2 hE4_sub)
                rw [card_union_of_disjoint hdj_BE4, hBsd_card] at hle; omega
          have heq := dStarR6_good_eq_of_lt_six hf hreg (hH_nobad v hvH) (hH_lt6 v hvH)
          have h7R : (7 : ℝ) ≤ ((secondOutN D v).card : ℝ) := by exact_mod_cast hv_Tplus
          have hnn : 0 ≤ ∑ w ∈ outN D v, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
          linarith
    rw [hH_eq, sum_insert hv_notK]
    have hKsum5 : (5 : ℝ) ≤ ∑ x ∈ K, dStarR6 D x := by
      calc (5 : ℝ) = ∑ _x ∈ K, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hK5]; norm_num
        _ ≤ ∑ x ∈ K, dStarR6 D x := sum_le_sum hK_ge1
    linarith
  · -- **Subcase 2B (`B ∉ T_5`, so `6 ≤ |extOutN D B|`):** `∑_K d* ≥ 6` already without `v`!
    have hE_ge6 : 6 ≤ (extOutN D B).card := by
      by_contra hlt
      apply hB_trap
      refine ⟨hB5, fun b hb => ?_, by omega⟩
      by_contra h0
      have hsub : outN D b ⊆ extOutN D B := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b, hb, hf0⟩, fun hfB => h0 ⟨f, mem_inter.mpr ⟨hf0, hfB⟩⟩⟩
      have := card_le_card hsub; rw [hreg b] at this; omega
    have hK1_Tplus : ∀ x ∈ K1, 7 ≤ (secondOutN D x).card := fun x hx => by
      have hxK : x ∈ K := (mem_filter.mp hx).1
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp (mem_filter.mp hx).2
      have hx'm : x' ∈ outN D x ∩ K := hx' ▸ mem_singleton_self x'
      obtain ⟨x'', hx''⟩ := hK_ns x' (mem_inter.mp hx'm).2
      have hx''K : x'' ∈ K := (mem_inter.mp hx'').2
      have hx''_N2 : x'' ∈ secondOutN D x := by
        refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hx'm).1)
          (h ▸ mem_outN.mp (mem_inter.mp hx'').1), ?_, x', mem_outN.mp (mem_inter.mp hx'm).1, mem_outN.mp (mem_inter.mp hx'').1⟩
        intro hxx''
        have hm : x'' ∈ outN D x ∩ K := mem_inter.mpr ⟨mem_outN.mpr hxx'', hx''K⟩
        rw [hx', mem_singleton] at hm
        have h1 := mem_outN.mp (mem_inter.mp hx'').1
        exact isQFree_irrefl (by omega) hf2 x' (hm ▸ h1)
      have hE_sub : extOutN D B ⊆ secondOutN D x := fun e he => by
        obtain ⟨heU, he_notB⟩ := mem_sdiff.mp he
        obtain ⟨b, hbB, hbe⟩ := mem_biUnion.mp heU
        have he_notK : e ∉ K := fun heK => hno_BK b hbB e heK (mem_outN.mp hbe)
        refine mem_secondOutN.mpr ⟨fun h => he_notK (h ▸ hxK), ?_, b, hK1_allB x hx b hbB, mem_outN.mp hbe⟩
        intro hxe
        rcases mem_union.mp (hout_H_sub x (hK_sub hxK) (mem_outN.mpr hxe)) with h1 | h2
        · exact he_notK (hK_closed x hxK (mem_inter.mpr ⟨mem_outN.mpr hxe, h1⟩))
        · exact he_notB h2
      have hx''_notE : x'' ∉ extOutN D B := fun hm => by
        obtain ⟨b, hbB, hbx⟩ := mem_biUnion.mp (mem_sdiff.mp hm).1
        exact hno_BK b hbB x'' hx''K (mem_outN.mp hbx)
      have hle := card_le_card (insert_subset hx''_N2 hE_sub)
      rw [card_insert_of_notMem hx''_notE] at hle; omega
    have hbal := dStarR6_sum_balance hf hreg K (fun x hx => hH_nobad x (hK_sub hx)) (fun x hx => hH_lt6 x (hK_sub hx))
    have hlhs_le : ∑ x ∈ K, (6 - ((inN D x ∩ K).card : ℝ)) * dStarR6 D x ≤ 5 * ∑ x ∈ K, dStarR6 D x := by
      rw [mul_sum]; refine sum_le_sum fun x hx => ?_
      have h1R : (1 : ℝ) ≤ ((inN D x ∩ K).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hK_in x hx)
      have hnn := dStarR6_nonneg hf hreg x; nlinarith
    have hK_sum_ge6 : (6 : ℝ) ≤ ∑ x ∈ K, dStarR6 D x := by
      by_cases hall7 : ∀ x ∈ K, 7 ≤ (secondOutN D x).card
      · have hsurp5 : (5 : ℝ) ≤ ∑ x ∈ K, (((secondOutN D x).card : ℝ) - 6) := by
          calc (5 : ℝ) = ∑ _x ∈ K, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hK5]; norm_num
            _ ≤ ∑ x ∈ K, (((secondOutN D x).card : ℝ) - 6) := sum_le_sum fun x hx => by
                have h7R : (7 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hall7 x hx
                linarith
        have hext_nn : 0 ≤ ∑ x ∈ K, ∑ w ∈ outN D x \ K, dStarR6 D w :=
          sum_nonneg fun _ _ => sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
        linarith
      · push Not at hall7
        obtain ⟨x0, hx0K, hx0_lt7⟩ := hall7
        have hx0_eq6 : (secondOutN D x0).card = 6 := by have := hH_ge6 x0 (hK_sub hx0K); omega
        have hx0_notK1 : x0 ∉ K1 := fun h => by have := hK1_Tplus x0 h; omega
        have hx0_deg2 : (outN D x0 ∩ K).card = 2 := by
          have hpos := Finset.card_pos.mpr (hK_ns x0 hx0K)
          have hne1 : (outN D x0 ∩ K).card ≠ 1 := fun h => hx0_notK1 (mem_filter.mpr ⟨hx0K, h⟩)
          have := hK_max2 x0 hx0K; omega
        let S0 := outN D x0 \ K
        have hS0_subB : S0 ⊆ B := hout_K_sdiff_sub x0 hx0K
        have hS0_4 : S0.card = 4 := by
          have hsd := card_sdiff_add_card_inter (outN D x0) K; rw [hreg x0, hx0_deg2] at hsd; dsimp only [S0]; omega
        have hBsd1 : (B \ S0).card = 1 := by rw [card_sdiff_of_subset hS0_subB, hB5, hS0_4]
        obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp hBsd1
        have hb0B : b0 ∈ B := (mem_sdiff.mp (hb0_eq ▸ mem_singleton_self b0)).1
        have hb0_notS0 : b0 ∉ S0 := (mem_sdiff.mp (hb0_eq ▸ mem_singleton_self b0)).2
        obtain ⟨z1, hz1, hz1K1⟩ := hK2_hits_K1 x0 hx0K hx0_notK1
        have hb0_N2 : b0 ∈ secondOutN D x0 := by
          refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj (hK_sub hx0K) (h ▸ hb0B), ?_, z1,
            mem_outN.mp (mem_inter.mp hz1).1, hK1_allB z1 hz1K1 b0 hb0B⟩
          intro hx0b0; exact hb0_notS0 (mem_sdiff.mpr ⟨mem_outN.mpr hx0b0, fun h => Finset.disjoint_left.mp hHB_disj (hK_sub h) hb0B⟩)
        obtain ⟨zStar, hzStar, hzSink⟩ := threeFree_card_le_three_exists_sink hf
          (Finset.card_pos.mp (by omega : 0 < (outN D x0 ∩ K).card)) (by omega)
        obtain ⟨k', hk'⟩ := hK_ns zStar (mem_inter.mp hzStar).2
        have hk'K : k' ∈ K := (mem_inter.mp hk').2
        have hk'_N2 : k' ∈ secondOutN D x0 := by
          refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hzStar).1)
            (h ▸ mem_outN.mp (mem_inter.mp hk').1), ?_, zStar, mem_outN.mp (mem_inter.mp hzStar).1, mem_outN.mp (mem_inter.mp hk').1⟩
          intro hx0k'
          have : k' ∈ outN D zStar ∩ (outN D x0 ∩ K) := mem_inter.mpr ⟨(mem_inter.mp hk').1, mem_inter.mpr ⟨mem_outN.mpr hx0k', hk'K⟩⟩
          rw [hzSink] at this; exact Finset.notMem_empty k' this
        have hS0ext_sub : extOutN D S0 \ {b0} ⊆ secondOutN D x0 := fun f hf0 => by
          obtain ⟨hfU, hf_neb0⟩ := mem_sdiff.mp hf0
          obtain ⟨hfU', hf_notS0⟩ := mem_sdiff.mp hfU
          obtain ⟨w, hwS0, hwf⟩ := mem_biUnion.mp hfU'
          have hf_notK : f ∉ K := fun hfK => hno_BK w (hS0_subB hwS0) f hfK (mem_outN.mp hwf)
          refine mem_secondOutN.mpr ⟨fun h => hf_notK (h ▸ hx0K), ?_, w,
            mem_outN.mp (mem_sdiff.mp hwS0).1, mem_outN.mp hwf⟩
          intro hx0f
          exact hf_notS0 (mem_sdiff.mpr ⟨mem_outN.mpr hx0f, hf_notK⟩)
        have hb0_not_sd : b0 ∉ extOutN D S0 \ {b0} := fun hm => (mem_sdiff.mp hm).2 (mem_singleton_self b0)
        have hk'_notU : k' ∉ insert b0 (extOutN D S0 \ {b0}) := fun hm => by
          rcases mem_insert.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp hHB_disj (hK_sub hk'K) (h1 ▸ hb0B)
          · obtain ⟨w, hwS0, hwk⟩ := mem_biUnion.mp (mem_sdiff.mp (mem_sdiff.mp h2).1).1
            exact hno_BK w (hS0_subB hwS0) k' hk'K (mem_outN.mp hwk)
        have hS0ext_le5 : (extOutN D S0).card ≤ 5 := by
          have hle := card_le_card (insert_subset hk'_N2 (insert_subset hb0_N2 hS0ext_sub))
          rw [card_insert_of_notMem hk'_notU, card_insert_of_notMem hb0_not_sd, hx0_eq6] at hle
          have hsd := card_sdiff_add_card_inter (extOutN D S0) {b0}
          have hinter_le : (extOutN D S0 ∩ {b0}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
          omega
        have hS0_ns : ∀ w ∈ S0, (outN D w ∩ S0).Nonempty := fun w hw => by
          by_contra h0
          have hsub : outN D w ⊆ extOutN D S0 := fun f hf0 =>
            mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hw, hf0⟩, fun hfS => h0 ⟨f, mem_inter.mpr ⟨hf0, hfS⟩⟩⟩
          have := card_le_card hsub; rw [hreg w] at this; omega
        have hS0_ge1 : ∀ w ∈ S0, (1 : ℝ) ≤ dStarR6 D w := r6_k45_cycle_ge_one hf hreg hS0_4 hS0_ns hS0ext_le5
        have hsurp3 : (3 : ℝ) ≤ ∑ x ∈ K, (((secondOutN D x).card : ℝ) - 6) := by
          have hle := sum_le_sum_of_subset_of_nonneg (f := fun x => (((secondOutN D x).card : ℝ) - 6))
            (show K1 ⊆ K from filter_subset _ _) fun x hx _ => by
              have h6R : (6 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hH_ge6 x (hK_sub hx)
              linarith
          have h3 : (3 : ℝ) ≤ ∑ x ∈ K1, (((secondOutN D x).card : ℝ) - 6) := by
            calc (3 : ℝ) ≤ (K1.card : ℝ) := by exact_mod_cast hK1_ge3
              _ = ∑ _x ∈ K1, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
              _ ≤ ∑ x ∈ K1, (((secondOutN D x).card : ℝ) - 6) := sum_le_sum fun x hx => by
                  have h7R : (7 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hK1_Tplus x hx
                  linarith
          linarith
        have hext_ge15 : (15 : ℝ) ≤ ∑ x ∈ K, ∑ w ∈ outN D x \ K, dStarR6 D w := by
          -- Every `x ∈ K` hits at least `3` vertices of `S0` (in fact `≥ 19` total, `15` already gives `6*3 + 15 = 33 > 30`!)
          calc (15 : ℝ) = ∑ _x ∈ K, (3 : ℝ) := by rw [sum_const, nsmul_eq_mul, hK5]; norm_num
            _ ≤ ∑ x ∈ K, ∑ w ∈ outN D x \ K, dStarR6 D w := sum_le_sum fun x hx => by
                have hx_sd_ge4 : 4 ≤ (outN D x \ K).card := by
                  have hsd := card_sdiff_add_card_inter (outN D x) K; have := hK_max2 x hx; rw [hreg x] at hsd; omega
                have hinter3 : 3 ≤ (outN D x \ K ∩ S0).card := by
                  have hu := card_union_add_card_inter (outN D x \ K) S0
                  have hle := card_le_card (union_subset (hout_K_sdiff_sub x hx) hS0_subB)
                  rw [hB5] at hle; rw [hS0_4] at hu; omega
                calc (3 : ℝ) ≤ ((outN D x \ K ∩ S0).card : ℝ) := by exact_mod_cast hinter3
                  _ = ∑ _w ∈ outN D x \ K ∩ S0, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
                  _ ≤ ∑ w ∈ outN D x \ K ∩ S0, dStarR6 D w := sum_le_sum fun w hw => hS0_ge1 w (mem_inter.mp hw).2
                  _ ≤ ∑ w ∈ outN D x \ K, dStarR6 D w :=
                      sum_le_sum_of_subset_of_nonneg inter_subset_left fun w _ _ => dStarR6_nonneg hf hreg w
        linarith
    rw [hH_eq, sum_insert hv_notK]
    have hv_nn := dStarR6_nonneg hf hreg v
    linarith

/-- **Case 3 (`|K| = 6`, `H` strongly connected on `6` vertices — Subcases 3A, 3B-ii, 3B-i):**
`6 ≤ ∑_{v ∈ H} d*(v)` whenever `d* < 6` on `H`. -/
lemma r6_case3_sum_ge_six {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {H B : Finset V}
    (hH6 : H.card = 6) (hB5 : B.card = 5) (hHB_disj : Disjoint H B)
    (hout_H_sub : ∀ x ∈ H, outN D x ⊆ H ∪ B)
    (hH_ns : ∀ x ∈ H, (outN D x ∩ H).Nonempty)
    (hH_ge6 : ∀ x ∈ H, 6 ≤ (secondOutN D x).card)
    (hH_lt6 : ∀ x ∈ H, dStarR6 D x < 6)
    (hH_sc : IsSCIn D H) :
    (6 : ℝ) ≤ ∑ v ∈ H, dStarR6 D v := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  have hH_nobad : ∀ x ∈ H, (secondOutN D x).card ≠ 5 := fun x hx => by have := hH_ge6 x hx; omega
  have hH_in : ∀ x ∈ H, (inN D x ∩ H).Nonempty := inN_nonempty_of_sc (by omega) hH_sc
  obtain ⟨hmax3, hH3_props, hH3_le2, hH3_le_H1, heH_le12⟩ := r6_sc6_struct hf hH6 hH_ns hH_in
  obtain ⟨hUT1, hUT2⟩ := r6_sc6_unique_tail hf hreg hH6 hB5 hHB_disj hout_H_sub hH_ns hH_in
  let H1 := H.filter fun x => (outN D x ∩ H).card = 1
  let H2 := H.filter fun x => (outN D x ∩ H).card = 2
  let H3 := H.filter fun x => (outN D x ∩ H).card = 3
  have hout_sdiff_B : ∀ x ∈ H, outN D x \ H ⊆ B := fun x hx w hw => by
    rcases mem_union.mp (hout_H_sub x hx (mem_sdiff.mp hw).1) with h1 | h2
    · exact absurd h1 (mem_sdiff.mp hw).2
    · exact h2
  have hout_H1_eq : ∀ x ∈ H1, outN D x \ H = B := fun x hx => by
    have hsd := card_sdiff_add_card_inter (outN D x) H
    rw [hreg x, (mem_filter.mp hx).2] at hsd
    exact Finset.eq_of_subset_of_card_le (hout_sdiff_B x (mem_filter.mp hx).1) (by rw [hB5]; omega)
  have hH1_allB : ∀ x ∈ H1, ∀ b ∈ B, D x b := fun x hx b hb =>
    mem_outN.mp (mem_sdiff.mp ((hout_H1_eq x hx).symm ▸ hb)).1
  have hH1_ne : H1.Nonempty := by
    obtain ⟨x0, hx0H, hx0le⟩ := r6_exists_deg_le_one hf hH6
    have hge1 := Finset.card_pos.mpr (hH_ns x0 hx0H)
    exact ⟨x0, mem_filter.mpr ⟨hx0H, by omega⟩⟩
  -- Helper: any `x ∈ H2` puts at least `1` vertex of `H` into `secondOutN D x ∩ H` (by SC of `H`)!
  have hH2_ex_N2H : ∀ x ∈ H2, ∃ z ∈ H, z ∈ secondOutN D x := fun x hx => by
    have hxH : x ∈ H := (mem_filter.mp hx).1
    have hx2 : (outN D x ∩ H).card = 2 := (mem_filter.mp hx).2
    let Ax := insert x (outN D x ∩ H)
    have hx_notO : x ∉ outN D x ∩ H := fun hm => isQFree_irrefl (by omega) hf2 x (mem_outN.mp (mem_inter.mp hm).1)
    have hAx_sub : Ax ⊆ H := insert_subset hxH inter_subset_right
    have hAx3 : Ax.card = 3 := by rw [card_insert_of_notMem hx_notO, hx2]
    have hdiff_ne : (H \ Ax).Nonempty := by
      rw [← Finset.card_pos, card_sdiff_of_subset hAx_sub, hH6, hAx3]; omega
    obtain ⟨y, hyAx, z, hzdiff, hyz⟩ :=
      exists_arc_leaving_proper_of_sc hH_sc hAx_sub ⟨x, mem_insert_self x _⟩ hdiff_ne
    have hzH : z ∈ H := (mem_sdiff.mp hzdiff).1
    have hz_notAx : z ∉ Ax := (mem_sdiff.mp hzdiff).2
    have hyO : y ∈ outN D x ∩ H := by
      rcases mem_insert.mp hyAx with rfl | hyO'
      · exfalso; exact hz_notAx (mem_insert_of_mem (mem_inter.mpr ⟨mem_outN.mpr hyz, hzH⟩))
      · exact hyO'
    refine ⟨z, hzH, mem_secondOutN.mpr ⟨fun h => hz_notAx (h ▸ mem_insert_self x _), ?_, y,
      mem_outN.mp (mem_inter.mp hyO).1, hyz⟩⟩
    intro hxz; exact hz_notAx (mem_insert_of_mem (mem_inter.mpr ⟨mem_outN.mpr hxz, hzH⟩))
  -- Master balance inequality `5 ∑_H d* ≥ 6 ∑_H (|N₂⁺| - 6) + ∑_{x ∈ H} ∑_{w ∈ outN x \ H} d*(w)`!
  have hbal := dStarR6_sum_balance hf hreg H hH_nobad hH_lt6
  have hlhs_le : ∑ x ∈ H, (6 - ((inN D x ∩ H).card : ℝ)) * dStarR6 D x ≤ 5 * ∑ x ∈ H, dStarR6 D x := by
    rw [mul_sum]; refine sum_le_sum fun x hx => ?_
    have h1R : (1 : ℝ) ≤ ((inN D x ∩ H).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hH_in x hx)
    have hnn := dStarR6_nonneg hf hreg x; nlinarith
  -- Helper: counting `∑_{x ∈ H} (outN D x \ H ∩ S).card` for any `4`-subset `S = B.erase b0`:
  have hsum_out_sdiff : (∑ x ∈ H, (outN D x \ H).card) = 36 - ∑ x ∈ H, (outN D x ∩ H).card := by
    have hadd : (∑ x ∈ H, (outN D x \ H).card) + (∑ x ∈ H, (outN D x ∩ H).card) = 36 := by
      rw [← sum_add_distrib]
      have h6 : ∀ x ∈ H, (outN D x \ H).card + (outN D x ∩ H).card = 6 := fun x _ => by
        rw [card_sdiff_add_card_inter, hreg x]
      rw [sum_congr rfl h6, sum_const, smul_eq_mul, hH6]
    omega
  have hsum_to_B4 : ∀ b0 ∈ B,
      (∑ x ∈ H, (outN D x \ H ∩ B.erase b0).card) + (inN D b0 ∩ H).card =
        ∑ x ∈ H, (outN D x \ H).card := fun b0 hb0 => by
    have hpt : ∀ x ∈ H, (outN D x \ H ∩ B.erase b0).card + (if D x b0 then 1 else 0) = (outN D x \ H).card := fun x hx => by
      by_cases hxb0 : D x b0
      · have hb0_sd : b0 ∈ outN D x \ H :=
          mem_sdiff.mpr ⟨mem_outN.mpr hxb0, fun h => Finset.disjoint_left.mp hHB_disj h hb0⟩
        have hset : outN D x \ H ∩ B.erase b0 = (outN D x \ H).erase b0 := by
          ext w; simp only [mem_inter, mem_erase]
          constructor
          · rintro ⟨hw1, hwne, _⟩; exact ⟨hwne, hw1⟩
          · rintro ⟨hwne, hw1⟩; exact ⟨hw1, hwne, hout_sdiff_B x hx hw1⟩
        rw [hset, card_erase_of_mem hb0_sd]; simp only [hxb0, ↓reduceIte]
        have hpos : 1 ≤ (outN D x \ H).card := Finset.card_pos.mpr ⟨b0, hb0_sd⟩; omega
      · have hset : outN D x \ H ∩ B.erase b0 = outN D x \ H := by
          ext w; simp only [mem_inter, mem_erase]
          constructor
          · rintro ⟨hw1, _⟩; exact hw1
          · intro hw1; exact ⟨hw1, fun h => hxb0 (h ▸ mem_outN.mp (mem_sdiff.mp hw1).1), hout_sdiff_B x hx hw1⟩
        rw [hset]; simp only [hxb0, ↓reduceIte, add_zero]
    have hsum := sum_congr rfl hpt
    rw [sum_add_distrib] at hsum
    have hin_eq : (∑ x ∈ H, if D x b0 then 1 else 0) = (inN D b0 ∩ H).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext x; simp [mem_inter, mem_inN, and_comm]
    omega
  by_cases hB_trap : IsTrap5 D B
  · -- **Subcase 3A (`B ∈ T_5`):** `e(B → H) = 0` via Unique-Tail (`|B1| ≥ 3 > 1`), `H \ H1 ⊆ T_+`, `d* ≥ 1` on `H`!
    obtain ⟨hE5, hB1_ge3, hB1_allE, _, _, _, _, _⟩ := r6_trap5_struct hf hreg hB_trap
    let E := extOutN D B
    let B1 := B.filter fun w => (outN D w ∩ B).card = 1
    have hno_BH : ∀ b ∈ B, ∀ z ∈ H, ¬ D b z := fun b hb z hz hbz => by
      have hzE : z ∈ E := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b, hb, mem_outN.mpr hbz⟩,
        fun hzB => Finset.disjoint_left.mp hHB_disj hz hzB⟩
      have hB1_3 : 3 ≤ B1.card := hB1_ge3
      obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < B1.card)
      exact hb12 (hUT2 b1 (mem_filter.mp hb1).1 b2 (mem_filter.mp hb2).1 z hz z hz
        (hB1_allE b1 hb1 z hzE) (hB1_allE b2 hb2 z hzE))
    have hE_disj_HB : ∀ e ∈ E, e ∉ H ∧ e ∉ B := fun e he => by
      obtain ⟨heU, he_notB⟩ := mem_sdiff.mp he
      obtain ⟨b, hbB, hbe⟩ := mem_biUnion.mp heU
      exact ⟨fun heH => hno_BH b hbB e heH (mem_outN.mp hbe), he_notB⟩
    have hnonH1_Tplus : ∀ x ∈ H, x ∉ H1 → 7 ≤ (secondOutN D x).card := fun x hx hx1 => by
      let Sx := outN D x \ H
      have hSx_sub : Sx ⊆ B := hout_sdiff_B x hx
      have hdx_ge2 : 2 ≤ (outN D x ∩ H).card := by
        have hpos := Finset.card_pos.mpr (hH_ns x hx)
        have hne1 : (outN D x ∩ H).card ≠ 1 := fun h => hx1 (mem_filter.mpr ⟨hx, h⟩)
        omega
      have hdx_le3 : (outN D x ∩ H).card ≤ 3 := hmax3 x hx
      have hSx_ge3 : 3 ≤ Sx.card := by
        have hsd := card_sdiff_add_card_inter (outN D x) H; rw [hreg x] at hsd; dsimp only [Sx]; omega
      have hhit : (Sx ∩ B1).Nonempty := by
        have hu := card_union_add_card_inter Sx B1
        have hle := card_le_card (union_subset hSx_sub (filter_subset _ _) : Sx ∪ B1 ⊆ B)
        rw [hB5] at hle; have hB1_3 : 3 ≤ B1.card := hB1_ge3; exact Finset.card_pos.mp (by omega)
      obtain ⟨b1, hb1⟩ := hhit
      have hE_sub : E ⊆ secondOutN D x := fun e he => by
        obtain ⟨he_notH, he_notB⟩ := hE_disj_HB e he
        refine mem_secondOutN.mpr ⟨fun h => he_notH (h ▸ hx), ?_, b1,
          mem_outN.mp (mem_sdiff.mp (mem_inter.mp hb1).1).1, hB1_allE b1 (mem_inter.mp hb1).2 e he⟩
        intro hxe
        rcases mem_union.mp (hout_H_sub x hx (mem_outN.mpr hxe)) with h1 | h2
        · exact he_notH h1
        · exact he_notB h2
      by_cases hdx3 : (outN D x ∩ H).card = 3
      · -- `x ∈ H3`: `y* ∈ outN_H(x) ∩ H1` puts ALL `2` vertices of `B \ Sx` into `secondOutN D x`!
        obtain ⟨_, yStar, hyStar, hyStarH1⟩ := hH3_props x (mem_filter.mpr ⟨hx, hdx3⟩)
        have hBsd_sub : B \ Sx ⊆ secondOutN D x := fun b hb => by
          obtain ⟨hbB, hb_notSx⟩ := mem_sdiff.mp hb
          refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj hx (h ▸ hbB), ?_, yStar,
            mem_outN.mp (mem_inter.mp hyStar).1, hH1_allB yStar hyStarH1 b hbB⟩
          intro hxb; exact hb_notSx (mem_sdiff.mpr ⟨mem_outN.mpr hxb, fun h => Finset.disjoint_left.mp hHB_disj h hbB⟩)
        have hdj : Disjoint (B \ Sx) E :=
          Finset.disjoint_left.mpr fun z h1 h2 => (hE_disj_HB z h2).2 (mem_sdiff.mp h1).1
        have hSx3 : Sx.card = 3 := by
          have hsd := card_sdiff_add_card_inter (outN D x) H; rw [hreg x, hdx3] at hsd; dsimp only [Sx]; omega
        have hle := card_le_card (union_subset hBsd_sub hE_sub)
        rw [card_union_of_disjoint hdj, card_sdiff_of_subset hSx_sub, hB5, hSx3, hE5] at hle; omega
      · -- `x ∈ H2`: `|Sx| = 4`, unique `b_x ∈ B \ Sx`!
        have hdx2 : (outN D x ∩ H).card = 2 := by omega
        have hSx4 : Sx.card = 4 := by
          have hsd := card_sdiff_add_card_inter (outN D x) H; rw [hreg x, hdx2] at hsd; dsimp only [Sx]; omega
        have hBsd1 : (B \ Sx).card = 1 := by rw [card_sdiff_of_subset hSx_sub, hB5, hSx4]
        obtain ⟨bx, hbx_eq⟩ := Finset.card_eq_one.mp hBsd1
        have hbxB : bx ∈ B := (mem_sdiff.mp (hbx_eq ▸ mem_singleton_self bx)).1
        have hbx_notSx : bx ∉ Sx := (mem_sdiff.mp (hbx_eq ▸ mem_singleton_self bx)).2
        by_cases hhit_bx : ∃ y ∈ outN D x ∩ H, D y bx
        · obtain ⟨y, hy, hybx⟩ := hhit_bx
          obtain ⟨zH, hzHH, hzH_N2⟩ := hH2_ex_N2H x (mem_filter.mpr ⟨hx, hdx2⟩)
          have hbx_N2 : bx ∈ secondOutN D x := by
            refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hHB_disj hx (h ▸ hbxB), ?_, y,
              mem_outN.mp (mem_inter.mp hy).1, hybx⟩
            intro hxbx; exact hbx_notSx (mem_sdiff.mpr ⟨mem_outN.mpr hxbx, fun h => Finset.disjoint_left.mp hHB_disj h hbxB⟩)
          have hbx_notE : bx ∉ E := fun hm => (hE_disj_HB bx hm).2 hbxB
          have hzH_notE : zH ∉ E := fun hm => (hE_disj_HB zH hm).1 hzHH
          have hzH_nebx : zH ≠ bx := fun h => Finset.disjoint_left.mp hHB_disj hzHH (h ▸ hbxB)
          have hle := card_le_card (insert_subset hzH_N2 (insert_subset hbx_N2 hE_sub))
          rw [card_insert_of_notMem (by simp [hzH_nebx, hzH_notE]), card_insert_of_notMem hbx_notE, hE5] at hle
          exact hle
        · push Not at hhit_bx
          obtain ⟨yStar, hyStar, hySink⟩ := threeFree_card_le_three_exists_sink hf
            (Finset.card_pos.mp (by omega : 0 < (outN D x ∩ H).card)) (by omega)
          have hyStarH : yStar ∈ H := (mem_inter.mp hyStar).2
          have hyStar_ge2 : 2 ≤ (outN D yStar ∩ H).card := by
            have hsub : outN D yStar \ H ⊆ B.erase bx := fun w hw =>
              mem_erase.mpr ⟨fun h => hhit_bx yStar hyStar (h ▸ mem_outN.mp (mem_sdiff.mp hw).1), hout_sdiff_B yStar hyStarH hw⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hbxB, hB5] at hle
            have hsd := card_sdiff_add_card_inter (outN D yStar) H; rw [hreg yStar] at hsd; omega
          have hy_sub_N2 : outN D yStar ∩ H ⊆ secondOutN D x := fun z hz => by
            have hyz := mem_outN.mp (mem_inter.mp hz).1
            have hzH := (mem_inter.mp hz).2
            refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hyStar).1) (h ▸ hyz),
              ?_, yStar, mem_outN.mp (mem_inter.mp hyStar).1, hyz⟩
            intro hxz
            have : z ∈ outN D yStar ∩ (outN D x ∩ H) := mem_inter.mpr ⟨(mem_inter.mp hz).1, mem_inter.mpr ⟨mem_outN.mpr hxz, hzH⟩⟩
            rw [hySink] at this; exact Finset.notMem_empty z this
          have hdj : Disjoint (outN D yStar ∩ H) E :=
            Finset.disjoint_left.mpr fun z h1 h2 => (hE_disj_HB z h2).1 (mem_inter.mp h1).2
          have hle := card_le_card (union_subset hy_sub_N2 hE_sub)
          rw [card_union_of_disjoint hdj, hE5] at hle; omega
    have hB_floor : (5 : ℝ) ≤ ∑ w ∈ B, dStarR6 D w := r6_trap5_potential_floor hf hreg B hB_trap
    have hH_ge1 : ∀ x ∈ H, (1 : ℝ) ≤ dStarR6 D x := fun x hx => by
      have h := dStarR6_noSink_min_ge hf hreg (Finset.card_pos.mp (by omega : 0 < H.card))
        hH_ns hH_nobad (c := (5 / 6 : ℝ)) (by norm_num) fun z hz => by
          by_cases hz1 : z ∈ H1
          · rw [hout_H1_eq z hz1]
            have h6R : (6 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hH_ge6 z hz
            linarith
          · have h7R : (7 : ℝ) ≤ ((secondOutN D z).card : ℝ) := by exact_mod_cast hnonH1_Tplus z hz hz1
            have hnn : 0 ≤ ∑ w ∈ outN D z \ H, dStarR6 D w := sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
            linarith
      have hx' := h x hx; linarith
    calc (6 : ℝ) = ∑ _x ∈ H, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hH6]; norm_num
      _ ≤ ∑ x ∈ H, dStarR6 D x := sum_le_sum hH_ge1
  · -- **Subcase 3B (`B ∉ T_5`, so `6 ≤ |extOutN D B|`):** split on `|Eext| ≤ 5` vs `6 ≤ |Eext|`!
    have hE_ge6 : 6 ≤ (extOutN D B).card := by
      by_contra hlt
      apply hB_trap
      refine ⟨hB5, fun b hb => ?_, by omega⟩
      by_contra h0
      have hsub : outN D b ⊆ extOutN D B := fun f hf0 =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b, hb, hf0⟩, fun hfB => h0 ⟨f, mem_inter.mpr ⟨hf0, hfB⟩⟩⟩
      have := card_le_card hsub; rw [hreg b] at this; omega
    let Eext := extOutN D B \ H
    let EH := extOutN D B ∩ H
    by_cases hEext_le5 : Eext.card ≤ 5
    · -- **Subcase 3B-ii (`|Eext| ≤ 5`, so `EH ≠ ∅`):** unique tail `b0`, `B' = B \ {b0}` is `K_{4,5}`, `5 ∑ d* ≥ 6*2 + 21 = 33`!
      have hEH_ne : EH.Nonempty := by
        have hsd := card_sdiff_add_card_inter (extOutN D B) H
        dsimp only [Eext, EH] at hEext_le5 ⊢
        exact Finset.card_pos.mp (by omega)
      obtain ⟨z0, hz0⟩ := hEH_ne
      have hz0H : z0 ∈ H := (mem_inter.mp hz0).2
      obtain ⟨b0, hb0B, hb0z0⟩ := mem_biUnion.mp (mem_sdiff.mp (mem_inter.mp hz0).1).1
      have hDb0z0 : D b0 z0 := mem_outN.mp hb0z0
      obtain ⟨hz0_2, hz0_out_ge2, hz0_allB', _⟩ := hUT1 b0 hb0B z0 hz0H hDb0z0
      let B' := B.erase b0
      have hB'4 : B'.card = 4 := by rw [card_erase_of_mem hb0B, hB5]
      have hno_B'b0 : ∀ w ∈ B', ¬ D w b0 := fun w hw =>
        isQFree_no_tri hf hDb0z0 (hz0_allB' w (mem_erase.mp hw).2 (mem_erase.mp hw).1)
      have hno_B'H : ∀ w ∈ B', ∀ h ∈ H, ¬ D w h := fun w hw h hh hwh =>
        (mem_erase.mp hw).1 (hUT2 w (mem_erase.mp hw).2 b0 hb0B h hh z0 hz0H hwh hDb0z0)
      have hB'ext_sub : extOutN D B' ⊆ Eext := fun f hf0 => by
        obtain ⟨hfU, hf_notB'⟩ := mem_sdiff.mp hf0
        obtain ⟨w, hwB', hwf⟩ := mem_biUnion.mp hfU
        have hf_notB : f ∉ B := fun hfB => by
          by_cases hfb0 : f = b0
          · exact hno_B'b0 w hwB' (hfb0 ▸ mem_outN.mp hwf)
          · exact hf_notB' (mem_erase.mpr ⟨hfb0, hfB⟩)
        have hf_notH : f ∉ H := fun hfH => hno_B'H w hwB' f hfH (mem_outN.mp hwf)
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, (mem_erase.mp hwB').2, hwf⟩, hf_notB⟩, hf_notH⟩
      have hB'ext_le5 : (extOutN D B').card ≤ 5 := (card_le_card hB'ext_sub).trans hEext_le5
      have hB'_ns : ∀ w ∈ B', (outN D w ∩ B').Nonempty := fun w hw => by
        by_contra h0
        have hsub : outN D w ⊆ extOutN D B' := fun f hf0 =>
          mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hw, hf0⟩, fun hfB' => h0 ⟨f, mem_inter.mpr ⟨hf0, hfB'⟩⟩⟩
        have := card_le_card hsub; rw [hreg w] at this; omega
      have hB'_ge1 : ∀ w ∈ B', (1 : ℝ) ≤ dStarR6 D w := r6_k45_cycle_ge_one hf hreg hB'4 hB'_ns hB'ext_le5
      -- `B' → Eext` is complete and `Eext.card = 5`!
      have hB'_deg1 : ∀ w ∈ B', (outN D w ∩ B').card = 1 := fun w hw => by
        have hsum4 := threeFree_card_four_noSink_edges hf hB'4 hB'_ns
        have hge1 : ∀ u ∈ B', 1 ≤ (outN D u ∩ B').card := fun u hu => Finset.card_pos.mpr (hB'_ns u hu)
        have hsp := add_sum_erase B' (fun u => (outN D u ∩ B').card) hw
        have hrest : 3 ≤ ∑ u ∈ B'.erase w, (outN D u ∩ B').card := by
          calc 3 = ∑ _u ∈ B'.erase w, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hw, hB'4]
            _ ≤ ∑ u ∈ B'.erase w, (outN D u ∩ B').card := sum_le_sum fun u hu => hge1 u (mem_erase.mp hu).2
        have := hge1 w hw; omega
      obtain ⟨w0, hw0B'⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
      have hEext5 : Eext.card = 5 := by
        have hsd := card_sdiff_add_card_inter (outN D w0) B'
        rw [hreg w0, hB'_deg1 w0 hw0B'] at hsd
        have hsub : outN D w0 \ B' ⊆ extOutN D B' := fun f hf0 =>
          mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w0, hw0B', (mem_sdiff.mp hf0).1⟩, (mem_sdiff.mp hf0).2⟩
        have hle := (card_le_card hsub).trans (card_le_card hB'ext_sub)
        omega
      have hB'_allEext : ∀ w ∈ B', ∀ f ∈ Eext, D w f := fun w hw f hf0 => by
        have hsd := card_sdiff_add_card_inter (outN D w) B'
        rw [hreg w, hB'_deg1 w hw] at hsd
        have hsub : outN D w \ B' ⊆ Eext := fun g hg =>
          hB'ext_sub (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w, hw, (mem_sdiff.mp hg).1⟩, (mem_sdiff.mp hg).2⟩)
        have heq : outN D w \ B' = Eext := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact mem_outN.mp (mem_sdiff.mp (heq.symm ▸ hf0)).1
      -- Every `x ∈ H` hits `B'` (`|outN x \ H| ≥ 3 > 1`), so `Eext ⊆ secondOutN D x \ H`!
      have hEext_sub_N2 : ∀ x ∈ H, Eext ⊆ secondOutN D x := fun x hx f hf0 => by
        have hsd_ge3 : 3 ≤ (outN D x \ H).card := by
          have hsd := card_sdiff_add_card_inter (outN D x) H; have := hmax3 x hx; rw [hreg x] at hsd; omega
        have hhit : (outN D x \ H ∩ B').Nonempty := by
          have hu := card_union_add_card_inter (outN D x \ H) B'
          have hB'_sub : B' ⊆ B := erase_subset b0 B
          have hle := card_le_card (union_subset (hout_sdiff_B x hx) hB'_sub)
          rw [hB5] at hle; rw [hB'4] at hu; exact Finset.card_pos.mp (by omega)
        obtain ⟨w, hw⟩ := hhit
        have hf_notH : f ∉ H := (mem_sdiff.mp hf0).2
        have hf_notB : f ∉ B := (mem_sdiff.mp (mem_sdiff.mp hf0).1).2
        refine mem_secondOutN.mpr ⟨fun h => hf_notH (h ▸ hx), ?_, w,
          mem_outN.mp (mem_sdiff.mp (mem_inter.mp hw).1).1, hB'_allEext w (mem_inter.mp hw).2 f hf0⟩
        intro hxf
        rcases mem_union.mp (hout_H_sub x hx (mem_outN.mpr hxf)) with h1 | h2
        · exact hf_notH h1
        · exact hf_notB h2
      -- `z0 ∈ H2` has `7 ≤ |N₂⁺(z0)|`!
      have hz0_Tplus : 7 ≤ (secondOutN D z0).card := by
        obtain ⟨yStar, hyStar, hySink⟩ := threeFree_card_le_three_exists_sink hf
          (Finset.card_pos.mp (by omega : 0 < (outN D z0 ∩ H).card)) (by omega)
        have hy_ge2 : 2 ≤ (outN D yStar ∩ H).card := hz0_out_ge2 yStar hyStar
        have hy_sub : outN D yStar ∩ H ⊆ secondOutN D z0 := fun q hq => by
          have hyq := mem_outN.mp (mem_inter.mp hq).1
          refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 (mem_outN.mp (mem_inter.mp hyStar).1) (h ▸ hyq),
            ?_, yStar, mem_outN.mp (mem_inter.mp hyStar).1, hyq⟩
          intro hz0q
          have : q ∈ outN D yStar ∩ (outN D z0 ∩ H) :=
            mem_inter.mpr ⟨(mem_inter.mp hq).1, mem_inter.mpr ⟨mem_outN.mpr hz0q, (mem_inter.mp hq).2⟩⟩
          rw [hySink] at this; exact Finset.notMem_empty q this
        have hdj : Disjoint (outN D yStar ∩ H) Eext :=
          Finset.disjoint_left.mpr fun q h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
        have hle := card_le_card (union_subset hy_sub (hEext_sub_N2 z0 hz0H))
        rw [card_union_of_disjoint hdj, hEext5] at hle; omega
      -- Pick `x* ∈ H1` pointing to `y ∈ H \ H1`: `x* ≠ z0` and `7 ≤ |N₂⁺(x*)|`!
      have hdiff_ne : (H \ H1).Nonempty := ⟨z0, mem_sdiff.mpr ⟨hz0H, fun hm => by have := (mem_filter.mp hm).2; omega⟩⟩
      obtain ⟨xStar, hxStar1, y, hydiff, hxSy⟩ :=
        exists_arc_leaving_proper_of_sc hH_sc (filter_subset _ _) hH1_ne hdiff_ne
      have hxStarH : xStar ∈ H := (mem_filter.mp hxStar1).1
      have hyH : y ∈ H := (mem_sdiff.mp hydiff).1
      have hy_ge2 : 2 ≤ (outN D y ∩ H).card := by
        have hpos := Finset.card_pos.mpr (hH_ns y hyH)
        have hne1 : (outN D y ∩ H).card ≠ 1 := fun h => (mem_sdiff.mp hydiff).2 (mem_filter.mpr ⟨hyH, h⟩)
        omega
      have hxStar_out_eq : outN D xStar ∩ H = {y} :=
        Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_outN.mpr hxSy, hyH⟩))
          (by rw [(mem_filter.mp hxStar1).2, card_singleton]) |>.symm
      have hxStar_Tplus : 7 ≤ (secondOutN D xStar).card := by
        have hy_sub : outN D y ∩ H ⊆ secondOutN D xStar := fun q hq => by
          have hyq := mem_outN.mp (mem_inter.mp hq).1
          refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 hxSy (h ▸ hyq), ?_, y, hxSy, hyq⟩
          intro hxSq
          have hm : q ∈ outN D xStar ∩ H := mem_inter.mpr ⟨mem_outN.mpr hxSq, (mem_inter.mp hq).2⟩
          rw [hxStar_out_eq, mem_singleton] at hm
          exact isQFree_irrefl (by omega) hf2 y (hm ▸ hyq)
        have hdj : Disjoint (outN D y ∩ H) Eext :=
          Finset.disjoint_left.mpr fun q h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
        have hle := card_le_card (union_subset hy_sub (hEext_sub_N2 xStar hxStarH))
        rw [card_union_of_disjoint hdj, hEext5] at hle; omega
      have hxStar_nez0 : xStar ≠ z0 := fun h => by
        have h1 := (mem_filter.mp hxStar1).2; rw [h] at h1; omega
      have hsurp_ge2 : (2 : ℝ) ≤ ∑ x ∈ H, (((secondOutN D x).card : ℝ) - 6) := by
        have hsub2 : {xStar, z0} ⊆ H := insert_subset hxStarH (singleton_subset_iff.mpr hz0H)
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun x => (((secondOutN D x).card : ℝ) - 6))
          hsub2 fun x hx _ => by
            have h6R : (6 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hH_ge6 x hx
            linarith
        have h2 : (2 : ℝ) ≤ ∑ x ∈ ({xStar, z0} : Finset V), (((secondOutN D x).card : ℝ) - 6) := by
          rw [sum_pair hxStar_nez0]
          have h1R : (7 : ℝ) ≤ ((secondOutN D xStar).card : ℝ) := by exact_mod_cast hxStar_Tplus
          have h2R : (7 : ℝ) ≤ ((secondOutN D z0).card : ℝ) := by exact_mod_cast hz0_Tplus
          linarith
        linarith
      -- `|inN b0 ∩ H| ≤ 3` (misses `{z0} ∪ outN_H(z0)` of size 3), so `e(H → B') ≥ 36 - 12 - 3 = 21`!
      have hin_b0_le3 : (inN D b0 ∩ H).card ≤ 3 := by
        let Sz0 := insert z0 (outN D z0 ∩ H)
        have hz0_notO : z0 ∉ outN D z0 ∩ H := fun hm => isQFree_irrefl (by omega) hf2 z0 (mem_outN.mp (mem_inter.mp hm).1)
        have hSz0_sub : Sz0 ⊆ H := insert_subset hz0H inter_subset_right
        have hSz0_3 : Sz0.card = 3 := by rw [card_insert_of_notMem hz0_notO, hz0_2]
        have hsub : inN D b0 ∩ H ⊆ H \ Sz0 := fun x hx => by
          refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hm => ?_⟩
          rcases mem_insert.mp hm with rfl | hxO
          · exact isQFree_asymm (le_refl 2) hf2 hDb0z0 (mem_inN.mp (mem_inter.mp hx).1)
          · exact isQFree_no_tri hf hDb0z0 (mem_outN.mp (mem_inter.mp hxO).1) (mem_inN.mp (mem_inter.mp hx).1)
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset hSz0_sub, hH6, hSz0_3] at hle; exact hle
      have he_HB'_ge21 : 21 ≤ ∑ x ∈ H, (outN D x \ H ∩ B').card := by
        have h1 : (∑ x ∈ H, (outN D x \ H ∩ B').card) + (inN D b0 ∩ H).card =
            ∑ x ∈ H, (outN D x \ H).card := hsum_to_B4 b0 hb0B
        omega
      have hext_ge21 : (21 : ℝ) ≤ ∑ x ∈ H, ∑ w ∈ outN D x \ H, dStarR6 D w := by
        calc (21 : ℝ) ≤ ((∑ x ∈ H, (outN D x \ H ∩ B').card : ℕ) : ℝ) := by exact_mod_cast he_HB'_ge21
          _ = ∑ x ∈ H, ((outN D x \ H ∩ B').card : ℝ) := by push_cast; rfl
          _ ≤ ∑ x ∈ H, ∑ w ∈ outN D x \ H, dStarR6 D w := sum_le_sum fun x _ => by
              calc ((outN D x \ H ∩ B').card : ℝ) = ∑ _w ∈ outN D x \ H ∩ B', (1 : ℝ) := by
                    rw [sum_const, nsmul_eq_mul, mul_one]
                _ ≤ ∑ w ∈ outN D x \ H ∩ B', dStarR6 D w := sum_le_sum fun w hw => hB'_ge1 w (mem_inter.mp hw).2
                _ ≤ ∑ w ∈ outN D x \ H, dStarR6 D w :=
                    sum_le_sum_of_subset_of_nonneg inter_subset_left fun w _ _ => dStarR6_nonneg hf hreg w
      linarith
    · -- **Subcase 3B-i (`6 ≤ |Eext|`):** split on whether `B` contains a `K_{4,5}` `4`-cycle!
      have hEext_ge6 : 6 ≤ Eext.card := by omega
      -- Every `x ∈ H1` with `outN_H(x) = {y}` has `6 + d⁺_H(y) ≤ |N₂⁺(x)|`!
      have hH1_N2 : ∀ x ∈ H1, ∀ y ∈ outN D x ∩ H, 6 + (outN D y ∩ H).card ≤ (secondOutN D x).card := by
        intro x hx1 y hy
        have hxH : x ∈ H := (mem_filter.mp hx1).1
        have hyH : y ∈ H := (mem_inter.mp hy).2
        have hxy : D x y := mem_outN.mp (mem_inter.mp hy).1
        have hx_out_eq : outN D x ∩ H = {y} :=
          (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hy)
            (by rw [(mem_filter.mp hx1).2, card_singleton])).symm
        have hy_sub : outN D y ∩ H ⊆ secondOutN D x := fun q hq => by
          have hyq := mem_outN.mp (mem_inter.mp hq).1
          refine mem_secondOutN.mpr ⟨fun h => isQFree_asymm (le_refl 2) hf2 hxy (h ▸ hyq), ?_, y, hxy, hyq⟩
          intro hxq
          have hm : q ∈ outN D x ∩ H := mem_inter.mpr ⟨mem_outN.mpr hxq, (mem_inter.mp hq).2⟩
          rw [hx_out_eq, mem_singleton] at hm
          exact isQFree_irrefl (by omega) hf2 y (hm ▸ hyq)
        have hEext_sub : Eext ⊆ secondOutN D x := fun f hf0 => by
          have hf_notH : f ∉ H := (mem_sdiff.mp hf0).2
          have hf_notB : f ∉ B := (mem_sdiff.mp (mem_sdiff.mp hf0).1).2
          obtain ⟨b, hbB, hbf⟩ := mem_biUnion.mp (mem_sdiff.mp (mem_sdiff.mp hf0).1).1
          refine mem_secondOutN.mpr ⟨fun h => hf_notH (h ▸ hxH), ?_, b, hH1_allB x hx1 b hbB, mem_outN.mp hbf⟩
          intro hxf
          rcases mem_union.mp (hout_H_sub x hxH (mem_outN.mpr hxf)) with h1 | h2
          · exact hf_notH h1
          · exact hf_notB h2
        have hdj : Disjoint (outN D y ∩ H) Eext :=
          Finset.disjoint_left.mpr fun q h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
        have hle := card_le_card (union_subset hy_sub hEext_sub)
        rw [card_union_of_disjoint hdj] at hle; omega
      by_cases hK45 : ∃ C4 ⊆ B, C4.card = 4 ∧ (∀ w ∈ C4, (outN D w ∩ C4).Nonempty) ∧ (extOutN D C4).card ≤ 5
      · -- Branch 1: `B` contains a `K_{4,5}` `4`-cycle `C4`: `e(H → C4) ≥ 18` and `∑_H (|N₂⁺| - 6) ≥ 2`!
        obtain ⟨C4, hC4_sub, hC4_4, hC4_ns, hC4_ext⟩ := hK45
        have hC4_ge1 : ∀ w ∈ C4, (1 : ℝ) ≤ dStarR6 D w := r6_k45_cycle_ge_one hf hreg hC4_4 hC4_ns hC4_ext
        have hBsd1 : (B \ C4).card = 1 := by rw [card_sdiff_of_subset hC4_sub, hB5, hC4_4]
        obtain ⟨b1, hb1_eq⟩ := Finset.card_eq_one.mp hBsd1
        have hb1B : b1 ∈ B := (mem_sdiff.mp (hb1_eq ▸ mem_singleton_self b1)).1
        have hC4_eq_er : C4 = B.erase b1 := by
          ext w; simp only [mem_erase]
          constructor
          · intro hw; exact ⟨fun h => (mem_sdiff.mp (hb1_eq ▸ mem_singleton_self b1)).2 (h ▸ hw), hC4_sub hw⟩
          · rintro ⟨hne, hwB⟩
            by_contra hnot
            have hm : w ∈ B \ C4 := mem_sdiff.mpr ⟨hwB, hnot⟩
            rw [hb1_eq, mem_singleton] at hm; exact hne hm
        have hin_b1_le6 : (inN D b1 ∩ H).card ≤ 6 := (card_le_card inter_subset_right).trans hH6.le
        have he_HC4_ge18 : 18 ≤ ∑ x ∈ H, (outN D x \ H ∩ C4).card := by
          rw [hC4_eq_er]; have h1 := hsum_to_B4 b1 hb1B; omega
        have hext_ge18 : (18 : ℝ) ≤ ∑ x ∈ H, ∑ w ∈ outN D x \ H, dStarR6 D w := by
          calc (18 : ℝ) ≤ ((∑ x ∈ H, (outN D x \ H ∩ C4).card : ℕ) : ℝ) := by exact_mod_cast he_HC4_ge18
            _ = ∑ x ∈ H, ((outN D x \ H ∩ C4).card : ℝ) := by push_cast; rfl
            _ ≤ ∑ x ∈ H, ∑ w ∈ outN D x \ H, dStarR6 D w := sum_le_sum fun x _ => by
                calc ((outN D x \ H ∩ C4).card : ℝ) = ∑ _w ∈ outN D x \ H ∩ C4, (1 : ℝ) := by
                      rw [sum_const, nsmul_eq_mul, mul_one]
                  _ ≤ ∑ w ∈ outN D x \ H ∩ C4, dStarR6 D w := sum_le_sum fun w hw => hC4_ge1 w (mem_inter.mp hw).2
                  _ ≤ ∑ w ∈ outN D x \ H, dStarR6 D w :=
                      sum_le_sum_of_subset_of_nonneg inter_subset_left fun w _ _ => dStarR6_nonneg hf hreg w
        have hsurp_ge2 : (2 : ℝ) ≤ ∑ x ∈ H, (((secondOutN D x).card : ℝ) - 6) := by
          by_cases hdiff_ne : (H \ H1).Nonempty
          · obtain ⟨xStar, hxStar1, y, hydiff, hxSy⟩ :=
              exists_arc_leaving_proper_of_sc hH_sc (filter_subset _ _) hH1_ne hdiff_ne
            have hxStarH : xStar ∈ H := (mem_filter.mp hxStar1).1
            have hyH : y ∈ H := (mem_sdiff.mp hydiff).1
            have hy_ge2 : 2 ≤ (outN D y ∩ H).card := by
              have hpos := Finset.card_pos.mpr (hH_ns y hyH)
              have hne1 : (outN D y ∩ H).card ≠ 1 := fun h => (mem_sdiff.mp hydiff).2 (mem_filter.mpr ⟨hyH, h⟩)
              omega
            have h8 := hH1_N2 xStar hxStar1 y (mem_inter.mpr ⟨mem_outN.mpr hxSy, hyH⟩)
            have hle := single_le_sum (f := fun x => (((secondOutN D x).card : ℝ) - 6))
              (fun x hx => by have h6R : (6 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hH_ge6 x hx
                              linarith) hxStarH
            have h8R : (8 : ℝ) ≤ ((secondOutN D xStar).card : ℝ) := by exact_mod_cast (by omega : 8 ≤ (secondOutN D xStar).card)
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hdiff_ne
            have hH1_eq : H1 = H := Finset.Subset.antisymm (filter_subset _ _) hdiff_ne
            calc (2 : ℝ) ≤ 6 := by norm_num
              _ = ∑ _x ∈ H, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hH6]; norm_num
              _ ≤ ∑ x ∈ H, (((secondOutN D x).card : ℝ) - 6) := sum_le_sum fun x hx => by
                  obtain ⟨y, hy⟩ := hH_ns x hx
                  have hy1 := Finset.card_pos.mpr (hH_ns y (mem_inter.mp hy).2)
                  have h7 := hH1_N2 x (hH1_eq.symm ▸ hx) y hy
                  have h7R : (7 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast (by omega : 7 ≤ (secondOutN D x).card)
                  linarith
        linarith
      · -- Branch 2: `B` has NO `K_{4,5}` `4`-cycle: every `x ∈ H1 ∪ H2` has `7 ≤ |N₂⁺(x)|` and `∑_H (|N₂⁺| - 6) ≥ 5`!
        have hH1_Tplus : ∀ x ∈ H1, 7 ≤ (secondOutN D x).card := fun x hx1 => by
          obtain ⟨y, hy⟩ := hH_ns x (mem_filter.mp hx1).1
          have hy1 := Finset.card_pos.mpr (hH_ns y (mem_inter.mp hy).2)
          have := hH1_N2 x hx1 y hy; omega
        have hH2_Tplus : ∀ x ∈ H2, 7 ≤ (secondOutN D x).card := fun x hx2 => by
          have hxH : x ∈ H := (mem_filter.mp hx2).1
          have hdx2 : (outN D x ∩ H).card = 2 := (mem_filter.mp hx2).2
          let Sx := outN D x \ H
          have hSx_sub : Sx ⊆ B := hout_sdiff_B x hxH
          have hSx4 : Sx.card = 4 := by
            have hsd := card_sdiff_add_card_inter (outN D x) H; rw [hreg x, hdx2] at hsd; dsimp only [Sx]; omega
          obtain ⟨zH, hzHH, hzH_N2⟩ := hH2_ex_N2H x hx2
          have hex_6out : ∃ W : Finset V, 6 ≤ W.card ∧ W ⊆ secondOutN D x ∧ ∀ f ∈ W, f ∉ H := by
            by_cases hhitH : ∃ b0 ∈ Sx, ∃ z ∈ H, D b0 z
            · obtain ⟨b0, hb0Sx, z, hzH, hb0z⟩ := hhitH
              have hb0B : b0 ∈ B := hSx_sub hb0Sx
              obtain ⟨_, _, hz_allB', _⟩ := hUT1 b0 hb0B z hzH hb0z
              let T := Sx.erase b0
              have hT3 : T.card = 3 := by rw [card_erase_of_mem hb0Sx, hSx4]
              obtain ⟨wStar, hwStarT, hwStar0⟩ := threeFree_card_le_three_exists_sink hf
                (Finset.card_pos.mp (by omega : 0 < T.card)) (by omega)
              have hwStarSx : wStar ∈ Sx := (mem_erase.mp hwStarT).2
              have hwStar_neb0 : wStar ≠ b0 := (mem_erase.mp hwStarT).1
              have hwStarB : wStar ∈ B := hSx_sub hwStarSx
              have hno_wH : ∀ h ∈ H, ¬ D wStar h := fun h hh hwh =>
                hwStar_neb0 (hUT2 wStar hwStarB b0 hb0B h hh z hzH hwh hb0z)
              have hno_wb0 : ¬ D wStar b0 :=
                isQFree_no_tri hf hb0z (hz_allB' wStar hwStarB hwStar_neb0)
              refine ⟨outN D wStar, by rw [hreg wStar], fun f hf0 => ?_, fun f hf0 hfH => hno_wH f hfH (mem_outN.mp hf0)⟩
              have hf_notH : f ∉ H := fun hfH => hno_wH f hfH (mem_outN.mp hf0)
              refine mem_secondOutN.mpr ⟨fun h => hf_notH (h ▸ hxH), ?_, wStar,
                mem_outN.mp (mem_sdiff.mp hwStarSx).1, mem_outN.mp hf0⟩
              intro hxf
              have hfSx : f ∈ Sx := mem_sdiff.mpr ⟨mem_outN.mpr hxf, hf_notH⟩
              by_cases hfb0 : f = b0
              · exact hno_wb0 (hfb0 ▸ mem_outN.mp hf0)
              · have : f ∈ outN D wStar ∩ T := mem_inter.mpr ⟨hf0, mem_erase.mpr ⟨hfb0, hfSx⟩⟩
                rw [hwStar0] at this; exact Finset.notMem_empty f this
            · push Not at hhitH
              by_cases hsink : ∃ wStar ∈ Sx, outN D wStar ∩ Sx = ∅
              · obtain ⟨wStar, hwStarSx, hwStar0⟩ := hsink
                refine ⟨outN D wStar, by rw [hreg wStar], fun f hf0 => ?_,
                  fun f hf0 hfH => hhitH wStar hwStarSx f hfH (mem_outN.mp hf0)⟩
                have hf_notH : f ∉ H := fun hfH => hhitH wStar hwStarSx f hfH (mem_outN.mp hf0)
                refine mem_secondOutN.mpr ⟨fun h => hf_notH (h ▸ hxH), ?_, wStar,
                  mem_outN.mp (mem_sdiff.mp hwStarSx).1, mem_outN.mp hf0⟩
                intro hxf
                have : f ∈ outN D wStar ∩ Sx := mem_inter.mpr ⟨hf0, mem_sdiff.mpr ⟨mem_outN.mpr hxf, hf_notH⟩⟩
                rw [hwStar0] at this; exact Finset.notMem_empty f this
              · push Not at hsink
                have hExt6 : 6 ≤ (extOutN D Sx).card := by
                  by_contra hlt; exact hK45 ⟨Sx, hSx_sub, hSx4, hsink, by omega⟩
                refine ⟨extOutN D Sx, hExt6, fun f hf0 => ?_, fun f hf0 hfH => ?_⟩
                · obtain ⟨hfU, hf_notSx⟩ := mem_sdiff.mp hf0
                  obtain ⟨w, hwSx, hwf⟩ := mem_biUnion.mp hfU
                  have hf_notH : f ∉ H := fun hfH => hhitH w hwSx f hfH (mem_outN.mp hwf)
                  refine mem_secondOutN.mpr ⟨fun h => hf_notH (h ▸ hxH), ?_, w,
                    mem_outN.mp (mem_sdiff.mp hwSx).1, mem_outN.mp hwf⟩
                  intro hxf; exact hf_notSx (mem_sdiff.mpr ⟨mem_outN.mpr hxf, hf_notH⟩)
                · obtain ⟨w, hwSx, hwf⟩ := mem_biUnion.mp (mem_sdiff.mp hf0).1
                  exact hhitH w hwSx f hfH (mem_outN.mp hwf)
          obtain ⟨W, hW6, hW_sub, hW_notH⟩ := hex_6out
          have hle := card_le_card (insert_subset hzH_N2 hW_sub)
          rw [card_insert_of_notMem (fun hm => hW_notH zH hm hzHH)] at hle; omega
        -- Combine `|H1 ∪ H2| = 6 - |H3|` with `|H3| ≤ 2`:
        have hcov : (H1 ∪ H2) ∪ H3 = H := by
          ext x; simp only [mem_union, H1, H2, H3, mem_filter]
          constructor
          · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have h1 := Finset.card_pos.mpr (hH_ns x hx)
            have h3 := hmax3 x hx
            have hcases : (outN D x ∩ H).card = 1 ∨ (outN D x ∩ H).card = 2 ∨ (outN D x ∩ H).card = 3 := by omega
            rcases hcases with c1 | c2 | c3
            · exact Or.inl (Or.inl ⟨hx, c1⟩)
            · exact Or.inl (Or.inr ⟨hx, c2⟩)
            · exact Or.inr ⟨hx, c3⟩
        have hdj12_3 : Disjoint (H1 ∪ H2) H3 := Finset.disjoint_left.mpr fun x h12 h3 => by
          have := (mem_filter.mp h3).2
          rcases mem_union.mp h12 with h1 | h2
          · have := (mem_filter.mp h1).2; omega
          · have := (mem_filter.mp h2).2; omega
        have h12_card : (H1 ∪ H2).card + H3.card = 6 := by
          have := congrArg Finset.card hcov; rw [card_union_of_disjoint hdj12_3, hH6] at this; exact this
        have h12_Tplus : ∀ x ∈ H1 ∪ H2, 7 ≤ (secondOutN D x).card := fun x hx => by
          rcases mem_union.mp hx with h1 | h2; exact hH1_Tplus x h1; exact hH2_Tplus x h2
        have h12_sub : H1 ∪ H2 ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
        have hsurp_ge5 : (5 : ℝ) ≤ ∑ x ∈ H, (((secondOutN D x).card : ℝ) - 6) := by
          have hle_sub := sum_le_sum_of_subset_of_nonneg (f := fun x => (((secondOutN D x).card : ℝ) - 6))
            h12_sub fun x hx _ => by
              have h6R : (6 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast hH_ge6 x hx
              linarith
          by_cases hH3_le1 : H3.card ≤ 1
          · have h12_ge5 : 5 ≤ (H1 ∪ H2).card := by omega
            have h5 : (5 : ℝ) ≤ ∑ x ∈ H1 ∪ H2, (((secondOutN D x).card : ℝ) - 6) := by
              calc (5 : ℝ) ≤ ((H1 ∪ H2).card : ℝ) := by exact_mod_cast h12_ge5
                _ = ∑ _x ∈ H1 ∪ H2, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
                _ ≤ ∑ x ∈ H1 ∪ H2, (((secondOutN D x).card : ℝ) - 6) := sum_le_sum fun x hx => by
                    have h7R : (7 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by exact_mod_cast h12_Tplus x hx
                    linarith
            linarith
          · have hH3_2 : H3.card = 2 := by have hle2 : H3.card ≤ 2 := hH3_le2; omega
            have h12_4 : (H1 ∪ H2).card = 4 := by omega
            have hdiff_ne : (H \ H1).Nonempty := by
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < H3.card)
              exact ⟨w, mem_sdiff.mpr ⟨(mem_filter.mp hw).1, fun hm => by
                have := (mem_filter.mp hm).2; have := (mem_filter.mp hw).2; omega⟩⟩
            obtain ⟨xStar, hxStar1, y, hydiff, hxSy⟩ :=
              exists_arc_leaving_proper_of_sc hH_sc (filter_subset _ _) hH1_ne hdiff_ne
            have hyH : y ∈ H := (mem_sdiff.mp hydiff).1
            have hy_ge2 : 2 ≤ (outN D y ∩ H).card := by
              have hpos := Finset.card_pos.mpr (hH_ns y hyH)
              have hne1 : (outN D y ∩ H).card ≠ 1 := fun h => (mem_sdiff.mp hydiff).2 (mem_filter.mpr ⟨hyH, h⟩)
              omega
            have h8 := hH1_N2 xStar hxStar1 y (mem_inter.mpr ⟨mem_outN.mpr hxSy, hyH⟩)
            have hxStar_12 : xStar ∈ H1 ∪ H2 := mem_union_left H2 hxStar1
            have h5 : (5 : ℝ) ≤ ∑ x ∈ H1 ∪ H2, (((secondOutN D x).card : ℝ) - 6) := by
              rw [← add_sum_erase (H1 ∪ H2) (fun x => (((secondOutN D x).card : ℝ) - 6)) hxStar_12]
              have hrest3 : (3 : ℝ) ≤ ∑ x ∈ (H1 ∪ H2).erase xStar, (((secondOutN D x).card : ℝ) - 6) := by
                calc (3 : ℝ) = ∑ _x ∈ (H1 ∪ H2).erase xStar, (1 : ℝ) := by
                      rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hxStar_12, h12_4]; norm_num
                  _ ≤ ∑ x ∈ (H1 ∪ H2).erase xStar, (((secondOutN D x).card : ℝ) - 6) := sum_le_sum fun x hx => by
                      have h7R : (7 : ℝ) ≤ ((secondOutN D x).card : ℝ) := by
                        exact_mod_cast h12_Tplus x (mem_erase.mp hx).2
                      linarith
              have h8R : (8 : ℝ) ≤ ((secondOutN D xStar).card : ℝ) := by exact_mod_cast (by omega : 8 ≤ (secondOutN D xStar).card)
              linarith
            linarith
        have hext_nn : 0 ≤ ∑ x ∈ H, ∑ w ∈ outN D x \ H, dStarR6 D w :=
          sum_nonneg fun _ _ => sum_nonneg fun w _ => dStarR6_nonneg hf hreg w
        linarith

/-- **Complete Unconditional Return-Time Closure on `V_bad` (`thm:r6-complete`(iv)):**
For EVERY finite `6`-out-regular `3`-free digraph `D` and EVERY `u ∈ V_bad` (`|N₂⁺(u)| = 5`),
`6 ≤ ∑_{v ∈ N⁺(u)} d*(v)`. -/
theorem r6_dStar_vbad_sum_ge_six {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {u : V} (hu : (secondOutN D u).card = 5) :
    (6 : ℝ) ≤ ∑ v ∈ outN D u, dStarR6 D v := by
  have hf2 : IsQFree D 2 := fun k hk h => hf k hk (by omega)
  let H := outN D u
  let B := secondOutN D u
  have hH6 : H.card = 6 := hreg u
  have hB5 : B.card = 5 := hu
  -- **1-line cap kill:** if ANY `v ∈ H` attains the cap `6`, the sum is already `≥ 6`!
  by_cases hcap : ∃ v ∈ H, (6 : ℝ) ≤ dStarR6 D v
  · obtain ⟨v0, hv0H, hv06⟩ := hcap
    exact hv06.trans (single_le_sum (fun w _ => dStarR6_nonneg hf hreg w) hv0H)
  · push Not at hcap
    have hH_lt6 : ∀ v ∈ H, dStarR6 D v < 6 := hcap
    have hHB_disj : Disjoint H B :=
      Finset.disjoint_left.mpr fun w hwH hwB => (mem_secondOutN.mp hwB).2.1 (mem_outN.mp hwH)
    have hout_H_sub : ∀ x ∈ H, outN D x ⊆ H ∪ B := fun x hx w hw => by
      by_cases hwH : w ∈ H
      · exact mem_union_left B hwH
      · refine mem_union_right H (mem_secondOutN.mpr ⟨fun h => ?_, fun h => hwH (mem_outN.mpr h),
          x, mem_outN.mp hx, mem_outN.mp hw⟩)
        exact isQFree_asymm (le_refl 2) hf2 (mem_outN.mp hx) (h ▸ mem_outN.mp hw)
    have hH_ns : ∀ x ∈ H, (outN D x ∩ H).Nonempty := fun x hx => by
      by_contra h0
      have hsub : outN D x ⊆ B := fun w hw => by
        rcases mem_union.mp (hout_H_sub x hx hw) with hwH | hwB
        · exact False.elim (h0 ⟨w, mem_inter.mpr ⟨hw, hwH⟩⟩)
        · exact hwB
      have := card_le_card hsub; rw [hreg x, hB5] at this; omega
    have hH_ge6 : ∀ x ∈ H, 6 ≤ (secondOutN D x).card := fun x hx =>
      r6_vbad_independent hf hreg hu (mem_outN.mp hx)
    -- Extract a sink strongly connected component `K ⊆ H`!
    let FK : Finset (Finset V) := H.powerset.filter fun K => K.Nonempty ∧ ∀ x ∈ K, outN D x ∩ H ⊆ K
    have hH_in_FK : H ∈ FK := mem_filter.mpr ⟨mem_powerset.mpr subset_rfl,
      Finset.card_pos.mp (by omega : 0 < H.card), fun _ _ => inter_subset_right⟩
    obtain ⟨K, hK_FK, hK_min⟩ := FK.exists_min_image Finset.card ⟨H, hH_in_FK⟩
    obtain ⟨hK_pow, hK_ne, hK_closed⟩ := mem_filter.mp hK_FK
    have hK_sub : K ⊆ H := mem_powerset.mp hK_pow
    have hK_sc : IsSCIn D K := by
      intro a ha b hb
      let R : Finset V := K.filter fun z => ∃ k : ℕ, hasWalk (fun x y => D x y ∧ x ∈ K ∧ y ∈ K) k a z
      have hR_sub : R ⊆ K := filter_subset _ _
      have hR_ne : R.Nonempty := ⟨a, mem_filter.mpr ⟨ha, 0, rfl⟩⟩
      have hsnoc : ∀ {m : ℕ} {p q r : V},
          hasWalk (fun x y => D x y ∧ x ∈ K ∧ y ∈ K) m p q →
          D q r → q ∈ K → r ∈ K →
          hasWalk (fun x y => D x y ∧ x ∈ K ∧ y ∈ K) (m + 1) p r := by
        intro m; induction m with
        | zero => intro p q r h0 hqr hqK hrK; subst h0; exact ⟨r, ⟨hqr, hqK, hrK⟩, rfl⟩
        | succ m ih => intro p q r ⟨w, hpw, hwq⟩ hqr hqK hrK; exact ⟨w, hpw, ih hwq hqr hqK hrK⟩
      have hR_closed : ∀ x ∈ R, outN D x ∩ H ⊆ R := fun x hx y hy => by
        obtain ⟨hxK, k, hwalk⟩ := mem_filter.mp hx
        have hyK : y ∈ K := hK_closed x hxK hy
        exact mem_filter.mpr ⟨hyK, k + 1, hsnoc hwalk (mem_outN.mp (mem_inter.mp hy).1) hxK hyK⟩
      have hR_FK : R ∈ FK := mem_filter.mpr ⟨mem_powerset.mpr (hR_sub.trans hK_sub), hR_ne, hR_closed⟩
      have hReq : R = K := Finset.eq_of_subset_of_card_le hR_sub (hK_min R hR_FK)
      have hbR : b ∈ R := hReq.symm ▸ hb
      exact (mem_filter.mp hbR).2
    have hK_ns : ∀ x ∈ K, (outN D x ∩ K).Nonempty := fun x hx => by
      obtain ⟨z, hz⟩ := hH_ns x (hK_sub hx)
      exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).1, hK_closed x hx hz⟩⟩
    have hK_ge4 : 4 ≤ K.card := by
      by_contra hlt
      obtain ⟨x0, hx0K, h0⟩ := threeFree_card_le_three_exists_sink hf hK_ne (by omega)
      exact Finset.not_nonempty_empty (h0 ▸ hK_ns x0 hx0K)
    have hK_le6 : K.card ≤ 6 := (card_le_card hK_sub).trans hH6.le
    have hK_cases : K.card = 4 ∨ K.card = 5 ∨ K.card = 6 := by omega
    rcases hK_cases with hK4 | hK5 | hK6
    · exact r6_case1_sum_ge_six hf hreg hH6 hB5 hHB_disj hout_H_sub hH_ns hH_ge6 hH_lt6 hK_sub hK4 hK_closed hK_sc
    · exact r6_case2_sum_ge_six hf hreg hH6 hB5 hHB_disj hout_H_sub hH_ns hH_ge6 hH_lt6 hK_sub hK5 hK_closed hK_sc
    · have hK_eq_H : K = H := Finset.eq_of_subset_of_card_le hK_sub (by rw [hH6, hK6])
      have hH_sc : IsSCIn D H := hK_eq_H ▸ hK_sc
      exact r6_case3_sum_ge_six hf hreg hH6 hB5 hHB_disj hout_H_sub hH_ns hH_ge6 hH_lt6 hH_sc

/-! ## Section 5: Flagship `r = 6` Theorems & Standalone Computer-Free Full Literal `CH(3)` for `r ≤ 6` -/

/-- **MASTER `r = 6` BOUNDED POTENTIAL THEOREM (`M = 6`):**
Every finite `6`-out-regular `3`-free digraph `D` (ZERO regularity, ZERO strong connectivity!)
admits the bounded nonnegative potential `d* : V → [0, 6]` satisfying
`d*(v) - (1 / 6) ∑_{w ∈ N⁺(v)} d*(w) ≤ |N₂⁺(v)| - 6` for every `v ∈ V`! -/
theorem r6_bounded_potential_six {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) :
    (∀ v, 0 ≤ dStarR6 D v) ∧
    (∀ v, dStarR6 D v ≤ 6) ∧
    (∀ v, dStarR6 D v - (∑ w ∈ outN D v, dStarR6 D w) / (6 : ℝ) ≤
      ((secondOutN D v).card : ℝ) - (6 : ℝ)) := by
  refine ⟨dStarR6_nonneg hf hreg, dStarR6_le_six hf hreg, fun v => ?_⟩
  by_cases hv : (secondOutN D v).card = 5
  · rw [dStarR6_bad hf hreg hv, hv]
    have hge6 := r6_dStar_vbad_sum_ge_six hf hreg hv
    norm_num
    linarith
  · have heq := dStarR6_good_eq hf hreg hv
    have hle : dStarR6 D v ≤ (((secondOutN D v).card : ℝ) - 6) + (∑ w ∈ outN D v, dStarR6 D w) / 6 := by
      rw [heq]; exact min_le_right _ _
    linarith

/-- **Unconditional `WMF-1` for ALL Non-Regular `6`-Out-Regular `3`-Free Digraphs!** -/
theorem wmf1_of_r6 {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {α : V → ℝ} (hst : IsStationary D 6 α) :
    WMF1 D α := by
  obtain ⟨hlo, hhi, hineq⟩ := r6_bounded_potential_six hf hreg
  exact wmf1_of_bounded_potential (by omega : 0 < 6) hreg hst (M := 6) (by norm_num) (dStarR6 D) hlo hhi hineq

/-- **Unconditional `TargetB` for ALL Non-Regular `6`-Out-Regular `3`-Free Digraphs!** -/
theorem targetB_of_r6 {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {α : V → ℝ} (hst : IsStationary D 6 α) :
    TargetB D 6 α := by
  obtain ⟨hlo, hhi, hineq⟩ := r6_bounded_potential_six hf hreg
  exact targetB_of_bounded_potential (by omega : 0 < 6) hst (dStarR6 D) hlo hhi hineq

/-- **Unconditional `TargetC` for ALL Non-Regular `6`-Out-Regular `3`-Free Digraphs!** -/
theorem targetC_of_r6 {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) {α : V → ℝ} (hst : IsStationary D 6 α) :
    TargetC D 6 α := by
  obtain ⟨hlo, hhi, hineq⟩ := r6_bounded_potential_six hf hreg
  exact targetC_of_bounded_potential (by omega : 0 < 6) hreg hst (dStarR6 D) hlo hhi hineq

/-- **Unconditional Thomassé Conjecture 6.35 for ALL Non-Regular `6`-Out-Regular `3`-Free Digraphs!**
`∑ v, max 0 (d⁻(v) - 6) + ∑ v, (|N₂⁺(v)| - 6) ≥ 0`. -/
theorem thomasse635_of_r6 {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) :
    (0 : ℝ) ≤ (∑ v, max (0 : ℝ) (((inN D v).card : ℝ) - (6 : ℝ))) +
      ∑ v, (((secondOutN D v).card : ℝ) - (6 : ℝ)) := by
  obtain ⟨hlo, hhi, hineq⟩ := r6_bounded_potential_six hf hreg
  have h := thomasse635_of_bounded_potential (by omega : 0 < 6) (dStarR6 D) hlo hhi hineq
  have h1 : ((6 : ℝ) / ((6 : ℕ) : ℝ)) = 1 := by norm_num
  rw [h1, one_mul] at h
  simpa using h

/-- **Unconditional `MF-1` for ALL `6`-Regular `3`-Free Digraphs!** -/
theorem mf1_of_r6_regular [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (hin : ∀ v, (inN D v).card = 6) :
    MF1 D := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  let α : V → ℝ := fun _ => (1 : ℝ) / (Fintype.card V : ℝ)
  have hst : IsStationary D 6 α := by
    refine ⟨fun _ => by dsimp only [α]; positivity, ?_, fun v => ?_⟩
    · dsimp only [α]; rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hN_pos.ne']
    · dsimp only [α]; rw [sum_const, nsmul_eq_mul, hin v]
  have hw := wmf1_of_r6 hf hreg hst
  intro U
  have hU := hw U
  dsimp only [α] at hU
  rw [← mul_sum, ← mul_sum] at hU
  have hpos : (0 : ℝ) < (1 : ℝ) / (Fintype.card V : ℝ) := by positivity
  have hleR : (∑ u ∈ U, ((outN D u ∩ U).card : ℝ)) ≤ ∑ u ∈ U, ((secondOutN D u).card : ℝ) :=
    le_of_mul_le_mul_left hU hpos
  exact_mod_cast hleR

/-- **Unconditional Sullivan Conjecture 6.15 (`EulerianTargetA`) for ALL `6`-Regular `3`-Free Digraphs!** -/
theorem eulerianTargetA_of_r6_regular [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (hin : ∀ v, (inN D v).card = 6) :
    EulerianTargetA D :=
  eulerianTargetA_of_mf1 (mf1_of_r6_regular hf hreg hin)

/-- **Unconditional Thomassé–Král' Conjecture 6.16 for ALL `6`-Regular `3`-Free Digraphs!** -/
theorem thomasse_kral_of_r6_regular [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D 3) (hreg : IsOutRegular D 6) (hin : ∀ v, (inN D v).card = 6) :
    3 * (∑ v, (outN D v).card) + Fintype.card V ≤ Fintype.card V * Fintype.card V :=
  thomasse_kral_of_eulerianTargetA hf (fun v => by rw [hreg v, hin v])
    (eulerianTargetA_of_r6_regular hf hreg hin)

end CappedPotential

/-- **FLAGSHIP STANDALONE COMPUTER-FREE CLOSURE OF FULL LITERAL `CH(3)` FOR ALL `r ≤ 6`!**
Every finite loopless digraph on `n ≤ 3r` vertices with minimum out-degree `r ∈ {1, 2, 3, 4, 5, 6}`
contains a directed cycle of length at most `⌈n / r⌉`! -/
theorem literal_CH3_of_r_le_six {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hr6 : r ≤ 6)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hsize : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases hr5 : r ≤ 5
  · exact literal_CH3_of_r_le_five hn hr hr5 hloop hdeg hsize
  have hr_eq : r = 6 := by omega
  subst hr_eq
  refine literal_CH3_of_bounded_potential hn hr hloop hdeg hsize ?_
  intro D' hdec hfree' hreg'
  obtain ⟨hlo, hhi, hineq⟩ := r6_bounded_potential_six hfree' hreg'
  refine ⟨6, dStarR6 D', hlo, hhi, fun v => ?_⟩
  have hv := hineq v
  have hsec :
      @secondOutN (Fin n) (Fin.fintype n) (fun a b => Classical.propDecidable (a = b)) D' hdec v =
      @secondOutN (Fin n) (Fin.fintype n) (instDecidableEqFin n) D' hdec v :=
    congrArg (fun d => @secondOutN (Fin n) (Fin.fintype n) d D' hdec v) (Subsingleton.elim _ _)
  rw [hsec] at hv
  have h6 : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
  rw [h6]
  exact hv

end

/-! ## Section 6: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.R6Closure.r6_trap5_potential_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms r6_trap5_potential_floor

/--
info: 'LeanCH.DirectCapstone.R6Closure.r6_dStar_vbad_sum_ge_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms r6_dStar_vbad_sum_ge_six

/--
info: 'LeanCH.DirectCapstone.R6Closure.r6_bounded_potential_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms r6_bounded_potential_six

/-- info: 'LeanCH.DirectCapstone.R6Closure.wmf1_of_r6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wmf1_of_r6

/-- info: 'LeanCH.DirectCapstone.R6Closure.targetB_of_r6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms targetB_of_r6

/-- info: 'LeanCH.DirectCapstone.R6Closure.targetC_of_r6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms targetC_of_r6

/-- info: 'LeanCH.DirectCapstone.R6Closure.thomasse635_of_r6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thomasse635_of_r6

/--
info: 'LeanCH.DirectCapstone.R6Closure.mf1_of_r6_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mf1_of_r6_regular

/--
info: 'LeanCH.DirectCapstone.R6Closure.eulerianTargetA_of_r6_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerianTargetA_of_r6_regular

/--
info: 'LeanCH.DirectCapstone.R6Closure.thomasse_kral_of_r6_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms thomasse_kral_of_r6_regular

/--
info: 'LeanCH.DirectCapstone.R6Closure.literal_CH3_of_r_le_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_r_le_six

end LeanCH.DirectCapstone.R6Closure
