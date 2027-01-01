import LeanCH.CFZ.Relations
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Minimal Counterexample, Slots, Hall Matching, and the Dimension Inequality (CFZ Section 3, General `k`)

This file formalizes Section 3 of Chang–Feng–Zhao (arXiv:2612.38920) directly for an arbitrary
`k ≥ 1` compatible family `(A, B_0, ..., B_{k-1})` on a finite nonempty set `V`:

* `MinimalCounterexample A B`: violates `KRelIneq k` at every `i ∈ V` with minimal `|A| + ∑ t, |B t|`;
* Lemma 3.1(`k`) (`exists_deletion_gain`): deleting pairs from `A` and `B` yields a vertex `i`
  losing at least `ε_i` more pairs (with `A` weighted by `k`) than lost from `∑ t, |C_t(i)|`;
* Slots `Slot V k = (Fin k × V) ⊕ (Fin k × V)`, targets `Target V k = Fin k × V`, and Lemma 3.2(`k`);
* Lemma 3.3(`k`) (`exists_slot_matching`): Hall matching `μ : T°_i → S°_i`;
* Lemma 3.4(`k`) (`dim_ineq` and `dim_ineq_strict`): the subspace dimension inequality over any field `K`.
-/

open scoped BigOperators
open Finset

namespace LeanCH.CFZ

section MinimalCounterexample

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Total cardinality `|A| + ∑ t, |B t|` of a family of relations on `V`. -/
noncomputable def familyCard (A : V → V → Prop) (B : Fin k → V → V → Prop) : ℕ :=
  (∑ i : V, (relSet A i).card) + ∑ t : Fin k, ∑ i : V, (relSet (B t) i).card

/-- Surplus `ε_i = k |A(i)| + ∑ t |B_t(i)| - ∑ t (|C_t(i)| + 1)` as an integer. -/
noncomputable def epsInt (A : V → V → Prop) (B : Fin k → V → V → Prop) (i : V) : ℤ :=
  (k * (relSet A i).card + ∑ t : Fin k, (relSet (B t) i).card : ℕ) -
  (∑ t : Fin k, ((relSet (CRel A (B t)) i).card + 1) : ℕ)

/-- A minimal counterexample to `KRelIneq k` on `V`: `CompatFamily A B`, `ε_i ≥ 1` for all `i`,
and every strictly smaller compatible reflexive sub-family satisfies the inequality at some `i`. -/
structure MinimalCounterexample (A : V → V → Prop) (B : Fin k → V → V → Prop) : Prop where
  nonempty : Nonempty V
  compat : CompatFamily A B
  violates : ∀ i : V,
    ∑ t : Fin k, ((relSet (CRel A (B t)) i).card + 1) <
    k * (relSet A i).card + ∑ t : Fin k, (relSet (B t) i).card
  minimal : ∀ (A' : V → V → Prop) (B' : Fin k → V → V → Prop),
    CompatFamily A' B' →
    familyCard A' B' < familyCard A B →
    ∃ i : V,
      k * (relSet A' i).card + ∑ t : Fin k, (relSet (B' t) i).card ≤
      ∑ t : Fin k, ((relSet (CRel A' (B' t)) i).card + 1)

/-- If `KRelIneq k` fails, there exists a finite nonempty `V` and a `MinimalCounterexample A B`. -/
lemma exists_minimalCounterexample_of_not_kRelIneq (hnot : ¬ KRelIneq k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (A : V → V → Prop) (B : Fin k → V → V → Prop),
      MinimalCounterexample A B := by
  classical
  unfold KRelIneq at hnot
  push Not at hnot
  rcases hnot with ⟨V, hFin, hNe, A0, B0, hCompat0, hViol0⟩
  let P : ℕ → Prop := fun m =>
    ∃ (A : V → V → Prop) (B : Fin k → V → V → Prop),
      CompatFamily A B ∧
      (∀ i : V, ∑ t : Fin k, ((relSet (CRel A (B t)) i).card + 1) <
        k * (relSet A i).card + ∑ t : Fin k, (relSet (B t) i).card) ∧
      familyCard A B = m
  have hex : ∃ m, P m := ⟨familyCard A0 B0, A0, B0, hCompat0, hViol0, rfl⟩
  let m0 := Nat.find hex
  obtain ⟨A, B, hC, hV, hCard⟩ := Nat.find_spec hex
  refine ⟨V, hFin, Classical.decEq V, A, B, hNe, hC, hV, ?_⟩
  intro A' B' hC' hlt
  by_contra hnone
  push Not at hnone
  have hP' : P (familyCard A' B') := ⟨A', B', hC', hnone, rfl⟩
  have hle := Nat.find_min' hex hP'
  omega

/-- Natural-number surplus `ε_i ≥ 1` for a minimal counterexample. -/
noncomputable def epsNat (A : V → V → Prop) (B : Fin k → V → V → Prop) (i : V) : ℕ :=
  (k * (relSet A i).card + ∑ t : Fin k, (relSet (B t) i).card) -
  ∑ t : Fin k, ((relSet (CRel A (B t)) i).card + 1)

omit [DecidableEq V] in
lemma epsNat_pos {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (i : V) : 1 ≤ epsNat A B i := by
  have h := hM.violates i
  unfold epsNat
  omega

omit [DecidableEq V] in
lemma epsNat_add_eq {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (i : V) :
    epsNat A B i + ∑ t : Fin k, ((relSet (CRel A (B t)) i).card + 1) =
    k * (relSet A i).card + ∑ t : Fin k, (relSet (B t) i).card := by
  have h := hM.violates i
  unfold epsNat
  omega

/-- CFZ Lemma 3.1(`k`): deleting at least one pair from `(A, B)` yields a vertex `i` with
`k |A(i) \ A'(i)| + ∑ t |B_t(i) \ B'_t(i)| ≥ |C(i) \ C'(i)| + ε_i`. -/
lemma MinimalCounterexample.exists_deletion_gain {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B)
    (A' : V → V → Prop) (B' : Fin k → V → V → Prop)
    (hreflA' : ∀ i, A' i i) (hreflB' : ∀ t i, B' t i i)
    (hsubA : ∀ i j, A' i j → A i j) (hsubB : ∀ t i j, B' t i j → B t i j)
    (hne : (∃ i j, A i j ∧ ¬ A' i j) ∨ (∃ t i j, B t i j ∧ ¬ B' t i j)) :
    ∃ i : V,
      (∑ t : Fin k, (relSet (CRel A (B t)) i \ relSet (CRel A' (B' t)) i).card) + epsNat A B i ≤
      k * (relSet A i \ relSet A' i).card + ∑ t : Fin k, (relSet (B t) i \ relSet (B' t) i).card := by
  classical
  have hCompat' : CompatFamily A' B' :=
    ⟨hreflA', hreflB', fun t i j h1 h2 => hM.compat.antisymm t i j (hsubA i j h1) (hsubB t j i h2)⟩
  have hlt_card : familyCard A' B' < familyCard A B := by
    have hleA : ∀ i, (relSet A' i).card ≤ (relSet A i).card := fun i =>
      Finset.card_le_card (relSet_mono hsubA i)
    have hleB : ∀ t i, (relSet (B' t) i).card ≤ (relSet (B t) i).card := fun t i =>
      Finset.card_le_card (relSet_mono (hsubB t) i)
    unfold familyCard
    rcases hne with ⟨i0, j0, hA0, hnA0⟩ | ⟨t0, i0, j0, hB0, hnB0⟩
    · have hlt0 : (relSet A' i0).card < (relSet A i0).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨relSet_mono hsubA i0, fun heq => by
          have : j0 ∈ relSet A' i0 := by rw [heq]; exact mem_relSet.mpr hA0
          exact hnA0 (mem_relSet.mp this)⟩)
      have hsumA : ∑ i : V, (relSet A' i).card < ∑ i : V, (relSet A i).card :=
        Finset.sum_lt_sum (fun i _ => hleA i) ⟨i0, Finset.mem_univ i0, hlt0⟩
      have hsumB : ∑ t : Fin k, ∑ i : V, (relSet (B' t) i).card ≤
          ∑ t : Fin k, ∑ i : V, (relSet (B t) i).card :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => hleB t i
      omega
    · have hlt0 : (relSet (B' t0) i0).card < (relSet (B t0) i0).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨relSet_mono (hsubB t0) i0, fun heq => by
          have : j0 ∈ relSet (B' t0) i0 := by rw [heq]; exact mem_relSet.mpr hB0
          exact hnB0 (mem_relSet.mp this)⟩)
      have hsumBt0 : ∑ i : V, (relSet (B' t0) i).card < ∑ i : V, (relSet (B t0) i).card :=
        Finset.sum_lt_sum (fun i _ => hleB t0 i) ⟨i0, Finset.mem_univ i0, hlt0⟩
      have hsumB : ∑ t : Fin k, ∑ i : V, (relSet (B' t) i).card <
          ∑ t : Fin k, ∑ i : V, (relSet (B t) i).card :=
        Finset.sum_lt_sum (fun t _ => Finset.sum_le_sum fun i _ => hleB t i)
          ⟨t0, Finset.mem_univ t0, hsumBt0⟩
      have hsumA : ∑ i : V, (relSet A' i).card ≤ ∑ i : V, (relSet A i).card :=
        Finset.sum_le_sum fun i _ => hleA i
      omega
  obtain ⟨i, hi⟩ := hM.minimal A' B' hCompat' hlt_card
  refine ⟨i, ?_⟩
  have hsubC : ∀ t, relSet (CRel A' (B' t)) i ⊆ relSet (CRel A (B t)) i := fun t =>
    relSet_mono (fun u v h => by
      rcases h with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
      · exact Or.inl ⟨w, hsubA u w h1, hsubB t w v h2⟩
      · exact Or.inr ⟨w, hsubB t u w h1, hsubA w v h2⟩) i
  have hsdiffA : (relSet A i \ relSet A' i).card + (relSet A' i).card = (relSet A i).card :=
    Finset.card_sdiff_add_card_eq_card (relSet_mono hsubA i)
  have hsdiffB : ∀ t, (relSet (B t) i \ relSet (B' t) i).card + (relSet (B' t) i).card =
      (relSet (B t) i).card := fun t =>
    Finset.card_sdiff_add_card_eq_card (relSet_mono (hsubB t) i)
  have hsdiffC : ∀ t, (relSet (CRel A (B t)) i \ relSet (CRel A' (B' t)) i).card +
      (relSet (CRel A' (B' t)) i).card = (relSet (CRel A (B t)) i).card := fun t =>
    Finset.card_sdiff_add_card_eq_card (hsubC t)
  have hsumB_diff : (∑ t : Fin k, (relSet (B t) i \ relSet (B' t) i).card) +
      (∑ t : Fin k, (relSet (B' t) i).card) = ∑ t : Fin k, (relSet (B t) i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => hsdiffB t
  have hsumC_diff : (∑ t : Fin k, (relSet (CRel A (B t)) i \ relSet (CRel A' (B' t)) i).card) +
      (∑ t : Fin k, ((relSet (CRel A' (B' t)) i).card + 1)) =
      ∑ t : Fin k, ((relSet (CRel A (B t)) i).card + 1) := by
    have h1 : (∑ t : Fin k, (relSet (CRel A (B t)) i \ relSet (CRel A' (B' t)) i).card) +
        (∑ t : Fin k, (relSet (CRel A' (B' t)) i).card) =
        ∑ t : Fin k, (relSet (CRel A (B t)) i).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => hsdiffC t
    simp only [Finset.sum_add_distrib]
    omega
  have heps := epsNat_add_eq hM i
  have hA_mul : k * (relSet A i \ relSet A' i).card + k * (relSet A' i).card =
      k * (relSet A i).card := by
    rw [← mul_add, hsdiffA]
  omega

/-! ### Section 3.2: Slots, Targets, and Hall's Matching (Lemma 3.2 & Lemma 3.3 for General `k`) -/

/-- Slots for the `k`-relation system:
`Sum.inl (a, j)` = `a`-th copy of `A`-slot at vertex `j`;
`Sum.inr (t, j)` = `B_t`-slot at vertex `j`. -/
abbrev Slot (V : Type*) (k : ℕ) := (Fin k × V) ⊕ (Fin k × V)

/-- Targets `(t, y)` for the `k`-relation system (`t ∈ Fin k`, `y ∈ V`). -/
abbrev Target (V : Type*) (k : ℕ) := Fin k × V

/-- Bipartite adjacency `s ∼ (t, y)` between slots and targets:
* `A`-slot `(a, j)` is adjacent to `(t, y)` iff `B t j y` (independent of `a`!);
* `B`-slot `(t', j)` is adjacent to `(t, y)` iff `t' = t ∧ A j y`. -/
def slotAdj (A : V → V → Prop) (B : Fin k → V → V → Prop) :
    Slot V k → Target V k → Prop
  | Sum.inl (_, j), (t, y) => B t j y
  | Sum.inr (t', j), (t, y) => t' = t ∧ A j y

/-- The set `S_i` of slots belonging to vertex `i`. -/
noncomputable def slotsAt (A : V → V → Prop) (B : Fin k → V → V → Prop) (i : V) :
    Finset (Slot V k) := by
  classical
  exact Finset.univ.filter fun
    | Sum.inl (_, j) => A i j
    | Sum.inr (t, j) => B t i j

/-- The set `S°_i` of off-diagonal slots belonging to vertex `i`. -/
noncomputable def offSlotsAt (A : V → V → Prop) (B : Fin k → V → V → Prop) (i : V) :
    Finset (Slot V k) := by
  classical
  exact Finset.univ.filter fun
    | Sum.inl (_, j) => OffDiag A i j
    | Sum.inr (t, j) => OffDiag (B t) i j

/-- The target set `T_i = {(t, y) | C_t i y}`. -/
noncomputable def targetsAt (A : V → V → Prop) (B : Fin k → V → V → Prop) (i : V) :
    Finset (Target V k) := by
  classical
  exact Finset.univ.filter fun p => CRel A (B p.1) i p.2

/-- The off-diagonal target set `T°_i = {(t, y) | C°_t i y}`. -/
noncomputable def offTargetsAt (A : V → V → Prop) (B : Fin k → V → V → Prop) (i : V) :
    Finset (Target V k) := by
  classical
  exact Finset.univ.filter fun p => OffDiag (CRel A (B p.1)) i p.2

omit [DecidableEq V] in
lemma mem_slotsAt {A : V → V → Prop} {B : Fin k → V → V → Prop} {i : V} {s : Slot V k} :
    s ∈ slotsAt A B i ↔ match s with | Sum.inl (_, j) => A i j | Sum.inr (t, j) => B t i j := by
  classical simp [slotsAt]

omit [DecidableEq V] in
lemma mem_offSlotsAt {A : V → V → Prop} {B : Fin k → V → V → Prop} {i : V} {s : Slot V k} :
    s ∈ offSlotsAt A B i ↔
      match s with | Sum.inl (_, j) => OffDiag A i j | Sum.inr (t, j) => OffDiag (B t) i j := by
  classical simp [offSlotsAt]

omit [DecidableEq V] in
lemma mem_targetsAt {A : V → V → Prop} {B : Fin k → V → V → Prop} {i : V} {p : Target V k} :
    p ∈ targetsAt A B i ↔ CRel A (B p.1) i p.2 := by
  classical simp [targetsAt]

omit [DecidableEq V] in
lemma mem_offTargetsAt {A : V → V → Prop} {B : Fin k → V → V → Prop} {i : V} {p : Target V k} :
    p ∈ offTargetsAt A B i ↔ OffDiag (CRel A (B p.1)) i p.2 := by
  classical simp [offTargetsAt]

omit [DecidableEq V] in
lemma card_slotsAt (A : V → V → Prop) (B : Fin k → V → V → Prop) (i : V) :
    (slotsAt A B i).card = k * (relSet A i).card + ∑ t : Fin k, (relSet (B t) i).card := by
  classical
  have h1 : (slotsAt A B i).card = ∑ s : Slot V k, if s ∈ slotsAt A B i then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext s; simp
  rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [mem_slotsAt]
  have hA : ∑ _a : Fin k, ∑ j : V, (if A i j then 1 else 0) = k * (relSet A i).card := by
    have hinner : ∑ j : V, (if A i j then 1 else 0) = (relSet A i).card := by
      rw [relSet, Finset.card_filter]
    simp [hinner]
  have hB : ∑ t : Fin k, ∑ j : V, (if B t i j then 1 else 0) =
      ∑ t : Fin k, (relSet (B t) i).card := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [relSet, Finset.card_filter]
  rw [hA, hB]

omit [DecidableEq V] in
lemma card_targetsAt (A : V → V → Prop) (B : Fin k → V → V → Prop) (i : V) :
    (targetsAt A B i).card = ∑ t : Fin k, (relSet (CRel A (B t)) i).card := by
  classical
  have h1 : (targetsAt A B i).card = ∑ p : Target V k, if p ∈ targetsAt A B i then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext p; simp
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mem_targetsAt]
  rw [relSet, Finset.card_filter]

omit [DecidableEq V] in
/-- CFZ Lemma 3.2(`k`): `N(S_i) = T_i` (when `k ≥ 1`). -/
lemma slotNbrs_all {A : V → V → Prop} {B : Fin k → V → V → Prop} (hk : 0 < k) (i : V)
    (p : Target V k) :
    (∃ s ∈ slotsAt A B i, slotAdj A B s p) ↔ p ∈ targetsAt A B i := by
  classical
  rcases p with ⟨t, y⟩
  simp only [mem_slotsAt, mem_targetsAt]
  constructor
  · rintro ⟨s, hs, hadj⟩
    rcases s with ⟨a, j⟩ | ⟨t', j⟩
    · exact Or.inl ⟨j, hs, hadj⟩
    · rcases hadj with ⟨rfl, hAjy⟩
      exact Or.inr ⟨j, hs, hAjy⟩
  · rintro (⟨j, hAij, hBjy⟩ | ⟨j, hBij, hAjy⟩)
    · exact ⟨Sum.inl (⟨0, hk⟩, j), hAij, hBjy⟩
    · exact ⟨Sum.inr (t, j), hBij, rfl, hAjy⟩

omit [DecidableEq V] in
/-- CFZ Lemma 3.2(`k`): `N(S°_i) = T°_i` (when `k ≥ 1` and `CompatFamily A B`). -/
lemma slotNbrs_offDiag {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hAB : CompatFamily A B) (hk : 0 < k) (i : V) (p : Target V k) :
    (∃ s ∈ offSlotsAt A B i, slotAdj A B s p) ↔ p ∈ offTargetsAt A B i := by
  classical
  rcases p with ⟨t, y⟩
  simp only [mem_offSlotsAt, mem_offTargetsAt]
  rw [(hAB.compatible t).offDiag_cRel_iff]
  constructor
  · rintro ⟨s, hs, hadj⟩
    rcases s with ⟨a, j⟩ | ⟨t', j⟩
    · exact Or.inl ⟨j, hs, hadj⟩
    · rcases hadj with ⟨rfl, hAjy⟩
      exact Or.inr ⟨j, hs, hAjy⟩
  · rintro (⟨j, hAij, hBjy⟩ | ⟨j, hBij, hAjy⟩)
    · exact ⟨Sum.inl (⟨0, hk⟩, j), hAij, hBjy⟩
    · exact ⟨Sum.inr (t, j), hBij, rfl, hAjy⟩

/-- CFZ Lemma 3.3(`k`): Hall's theorem gives an injective matching `μ : T°_i → S°_i`
with `μ(p) ∼ p` for every `p ∈ T°_i`. -/
lemma MinimalCounterexample.exists_slot_matching {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (hk : 0 < k) (i : V) :
    ∃ μ : {p : Target V k // p ∈ offTargetsAt A B i} → Slot V k,
      Function.Injective μ ∧
      ∀ p, μ p ∈ offSlotsAt A B i ∧ slotAdj A B (μ p) p.1 := by
  classical
  let nbrs : {p : Target V k // p ∈ offTargetsAt A B i} → Finset (Slot V k) :=
    fun p => (offSlotsAt A B i).filter (fun s => slotAdj A B s p.1)
  have hHall : ∀ T : Finset {p : Target V k // p ∈ offTargetsAt A B i},
      T.card ≤ (T.biUnion nbrs).card := by
    intro T
    by_cases hT : T.Nonempty
    · let ST := T.biUnion nbrs
      let A' : V → V → Prop := fun u j => A u j ∧ ¬ (u = i ∧ ∃ a : Fin k, Sum.inl (a, j) ∈ ST)
      let B' : Fin k → V → V → Prop := fun t u j => B t u j ∧ ¬ (u = i ∧ Sum.inr (t, j) ∈ ST)
      have hreflA' : ∀ u, A' u u := fun u => ⟨hM.compat.reflA u, by
        rintro ⟨rfl, a, ha⟩
        rcases Finset.mem_biUnion.mp ha with ⟨p, _, hp⟩
        simp only [nbrs, mem_filter, mem_offSlotsAt, OffDiag] at hp
        exact hp.1.2 rfl⟩
      have hreflB' : ∀ t u, B' t u u := fun t u => ⟨hM.compat.reflB t u, by
        rintro ⟨rfl, ha⟩
        rcases Finset.mem_biUnion.mp ha with ⟨p, _, hp⟩
        simp only [nbrs, mem_filter, mem_offSlotsAt, OffDiag] at hp
        exact hp.1.2 rfl⟩
      -- Note: `Sum.inl (a, j) ∈ ST` is independent of `a`!
      have hA_indep : ∀ a₁ a₂ j, Sum.inl (a₁, j) ∈ ST ↔ Sum.inl (a₂, j) ∈ ST := by
        intro a₁ a₂ j
        simp only [ST, Finset.mem_biUnion]
        refine exists_congr fun p => and_congr_right fun _ => ?_
        dsimp only [nbrs]
        rw [Finset.mem_filter, Finset.mem_filter, mem_offSlotsAt, mem_offSlotsAt]
        rcases p.1 with ⟨t, y⟩
        rfl
      have hST_ne : ST.Nonempty := by
        obtain ⟨p0, hp0⟩ := hT
        obtain ⟨s0, hs0, hadj0⟩ := (slotNbrs_offDiag hM.compat hk i p0.1).mpr p0.2
        exact ⟨s0, Finset.mem_biUnion.mpr ⟨p0, hp0, Finset.mem_filter.mpr ⟨hs0, hadj0⟩⟩⟩
      have hne : (∃ u j, A u j ∧ ¬ A' u j) ∨ (∃ t u j, B t u j ∧ ¬ B' t u j) := by
        obtain ⟨s0, hs0⟩ := hST_ne
        rcases Finset.mem_biUnion.mp hs0 with ⟨p0, _, hp0⟩
        simp only [nbrs, mem_filter, mem_offSlotsAt] at hp0
        rcases s0 with ⟨a, j⟩ | ⟨t, j⟩
        · exact Or.inl ⟨i, j, hp0.1.1, fun h => h.2 ⟨rfl, a, hs0⟩⟩
        · exact Or.inr ⟨t, i, j, hp0.1.1, fun h => h.2 ⟨rfl, hs0⟩⟩
      obtain ⟨u, hu⟩ := hM.exists_deletion_gain A' B' hreflA' hreflB'
        (fun _ _ h => h.1) (fun _ _ _ h => h.1) hne
      -- Only pairs at vertex `i` were deleted, so `u = i`!
      have hui : u = i := by
        by_contra hne_ui
        have hzeroA : (relSet A u \ relSet A' u).card = 0 := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          intro j hj; rw [mem_relSet] at hj ⊢; exact ⟨hj, fun h => hne_ui h.1⟩
        have hzeroB : ∀ t, (relSet (B t) u \ relSet (B' t) u).card = 0 := fun t => by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          intro j hj; rw [mem_relSet] at hj ⊢; exact ⟨hj, fun h => hne_ui h.1⟩
        simp only [hzeroA, hzeroB, mul_zero, Finset.sum_const_zero, add_zero] at hu
        have hpos := epsNat_pos hM u
        omega
      subst u
      -- Every `p ∈ T` is lost from `CRel A' (B' p.1) i`!
      have hT_lost : ∀ p ∈ T, ¬ CRel A' (B' p.1.1) i p.1.2 := by
        intro p hp hC'
        have hp_off : OffDiag (CRel A (B p.1.1)) i p.1.2 := mem_offTargetsAt.mp p.2
        rcases hC' with ⟨j, hAij, hBjy⟩ | ⟨j, hBij, hAjy⟩
        · by_cases hij : i = j
          · subst hij
            have hmem : Sum.inr (p.1.1, p.1.2) ∈ ST :=
              Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
                ⟨mem_offSlotsAt.mpr ⟨hBjy.1, hp_off.2⟩, rfl, hM.compat.reflA _⟩⟩
            exact hBjy.2 ⟨rfl, hmem⟩
          · have hmem : Sum.inl (⟨0, hk⟩, j) ∈ ST :=
              Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
                ⟨mem_offSlotsAt.mpr ⟨hAij.1, hij⟩, hBjy.1⟩⟩
            exact hAij.2 ⟨rfl, ⟨0, hk⟩, hmem⟩
        · by_cases hij : i = j
          · subst hij
            have hmem : Sum.inl (⟨0, hk⟩, p.1.2) ∈ ST :=
              Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
                ⟨mem_offSlotsAt.mpr ⟨hAjy.1, hp_off.2⟩, hM.compat.reflB _ _⟩⟩
            exact hAjy.2 ⟨rfl, ⟨0, hk⟩, hmem⟩
          · have hmem : Sum.inr (p.1.1, j) ∈ ST :=
              Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
                ⟨mem_offSlotsAt.mpr ⟨hBij.1, hij⟩, rfl, hAjy.1⟩⟩
            exact hBij.2 ⟨rfl, hmem⟩
      -- Count `|ST|` = `k * |A(i) \ A'(i)| + ∑ t, |B_t(i) \ B'_t(i)|`.
      have hST_card : ST.card =
          k * (relSet A i \ relSet A' i).card +
          ∑ t : Fin k, (relSet (B t) i \ relSet (B' t) i).card := by
        have h1 : ST.card = ∑ s : Slot V k, if s ∈ ST then 1 else 0 := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext s; simp
        rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hA_iff : ∀ (a : Fin k) (j : V),
            Sum.inl (a, j) ∈ ST ↔ j ∈ relSet A i \ relSet A' i := by
          intro a j
          rw [Finset.mem_sdiff, mem_relSet, mem_relSet]
          constructor
          · intro hs
            rcases Finset.mem_biUnion.mp hs with ⟨p, _, hp⟩
            simp only [nbrs, Finset.mem_filter, mem_offSlotsAt] at hp
            exact ⟨hp.1.1, fun h => h.2 ⟨rfl, a, hs⟩⟩
          · rintro ⟨hAij, h⟩
            by_contra hnot
            exact h ⟨hAij, fun ⟨_, a', ha'⟩ => hnot ((hA_indep a a' j).mpr ha')⟩
        have hB_iff : ∀ (t : Fin k) (j : V),
            Sum.inr (t, j) ∈ ST ↔ j ∈ relSet (B t) i \ relSet (B' t) i := by
          intro t j
          rw [Finset.mem_sdiff, mem_relSet, mem_relSet]
          constructor
          · intro hs
            rcases Finset.mem_biUnion.mp hs with ⟨p, _, hp⟩
            simp only [nbrs, Finset.mem_filter, mem_offSlotsAt] at hp
            exact ⟨hp.1.1, fun h => h.2 ⟨rfl, hs⟩⟩
          · rintro ⟨hBij, h⟩
            by_contra hnot
            exact h ⟨hBij, fun ⟨_, ha⟩ => hnot ha⟩
        simp_rw [hA_iff, hB_iff]
        have hA_sum : ∑ _a : Fin k, ∑ j : V, (if j ∈ relSet A i \ relSet A' i then 1 else 0) =
            k * (relSet A i \ relSet A' i).card := by
          have hin : ∑ j : V, (if j ∈ relSet A i \ relSet A' i then 1 else 0) =
              (relSet A i \ relSet A' i).card := by
            rw [← Finset.card_filter]; congr 1; ext j; simp
          rw [Finset.sum_congr rfl fun _ _ => hin, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        have hB_sum : ∑ t : Fin k, ∑ j : V, (if j ∈ relSet (B t) i \ relSet (B' t) i then 1 else 0) =
            ∑ t : Fin k, (relSet (B t) i \ relSet (B' t) i).card := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.card_filter]; congr 1; ext j; simp
        rw [hA_sum, hB_sum]
      -- Lower bound `∑ t |C_t(i) \ C'_t(i)| ≥ |T|`.
      have hT_le_lost : T.card ≤
          ∑ t : Fin k, (relSet (CRel A (B t)) i \ relSet (CRel A' (B' t)) i).card := by
        let lostAll : Finset (Target V k) := Finset.univ.filter fun p =>
          p.2 ∈ relSet (CRel A (B p.1)) i \ relSet (CRel A' (B' p.1)) i
        have hT_sub : T.image Subtype.val ⊆ lostAll := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨q, hqT, rfl⟩
          have hq_off : OffDiag (CRel A (B q.1.1)) i q.1.2 := mem_offTargetsAt.mp q.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_sdiff.mpr ⟨mem_relSet.mpr hq_off.1, fun hc =>
              hT_lost q hqT (mem_relSet.mp hc)⟩⟩
        have hcard_lost : lostAll.card =
            ∑ t : Fin k, (relSet (CRel A (B t)) i \ relSet (CRel A' (B' t)) i).card := by
          have h1 : lostAll.card = ∑ p : Target V k, if p ∈ lostAll then 1 else 0 := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext p; simp
          rw [h1, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.card_filter]; congr 1; ext y; simp [lostAll]
        calc T.card = (T.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ lostAll.card := Finset.card_le_card hT_sub
          _ = _ := hcard_lost
      have heps_pos := epsNat_pos hM i
      change T.card ≤ ST.card
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      simp [hT]
  obtain ⟨μ, hμinj, hμmem⟩ := Finset.all_card_le_biUnion_card_iff_exists_injective nbrs |>.mp hHall
  exact ⟨μ, hμinj, fun p => by
    have h := hμmem p
    simp only [nbrs, mem_filter] at h
    exact h⟩

/-! ### Section 3.3: The Subspace Dimension Inequality (CFZ Lemma 3.4 for General `k`) -/

section DimIneq

variable {K : Type*} [Field K]

/-- Standard basis vector `e_i` in `J → K` for `i : V` (zero if `i ∉ J`). -/
def stdVec (K : Type*) [Field K] (J : Finset V) (i : V) : (J → K) :=
  fun x => if x.1 = i then 1 else 0

/-- Coordinate-sum-zero hyperplane `H(T) ⊆ (J → K)` for `T ⊆ J`. -/
def zeroSumSub (K : Type*) [Field K] (J T : Finset V) : Submodule K (J → K) where
  carrier := {u | (∀ x : J, x.1 ∉ T → u x = 0) ∧ ∑ x : J, u x = 0}
  add_mem' {a b} ha hb := ⟨fun x hx => by simp [ha.1 x hx, hb.1 x hx], by
    change ∑ x : J, (a x + b x) = 0
    rw [Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' c u hu := ⟨fun x hx => by simp [hu.1 x hx], by
    change ∑ x : J, c * u x = 0
    rw [← Finset.mul_sum, hu.2, mul_zero]⟩

/-- Coordinate subspace `K^T ⊆ (J → K)` for `T ⊆ J`. -/
def coordSub (K : Type*) [Field K] (J T : Finset V) : Submodule K (J → K) where
  carrier := {u | ∀ x : J, x.1 ∉ T → u x = 0}
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := rfl
  smul_mem' c u hu x hx := by simp [hu x hx]

omit [Fintype V] in
lemma stdVec_mem_coordSub {J T : Finset V} {i : V} (hi : i ∈ T) :
    stdVec K J i ∈ coordSub K J T := by
  intro x hx
  simp only [stdVec]
  split_ifs with h
  · exact (hx (h ▸ hi)).elim
  · rfl

omit [Fintype V] in
lemma stdVec_not_mem_zeroSumSub {J T : Finset V} {i : V} (hiJ : i ∈ J) :
    stdVec K J i ∉ zeroSumSub K J T := by
  intro hmem
  have hsum := hmem.2
  have h1 : ∑ x : J, stdVec K J i x = (1 : K) := by
    rw [Finset.sum_eq_single ⟨i, hiJ⟩]
    · simp [stdVec]
    · intro x _ hxne
      simp [stdVec, Subtype.ext_iff.not.mp hxne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1] at hsum
  exact one_ne_zero hsum

omit [Fintype V] in
lemma finrank_coordSub {J T : Finset V} (hTJ : T ⊆ J) :
    Module.finrank K (coordSub K J T) = T.card := by
  let e : coordSub K J T ≃ₗ[K] (T → K) :=
    { toFun := fun u x => u.1 ⟨x.1, hTJ x.2⟩
      invFun := fun f => ⟨fun y => if hy : y.1 ∈ T then f ⟨y.1, hy⟩ else 0,
        fun y hy => by simp [hy]⟩
      left_inv := fun u => by
        ext ⟨y, hyJ⟩
        by_cases hyT : y ∈ T
        · simp [hyT]
        · simp [hyT, u.2 ⟨y, hyJ⟩ hyT]
      right_inv := fun f => by ext ⟨x, hxT⟩; simp [hxT]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

omit [Fintype V] in
lemma coordSub_eq_span_stdVec {J T : Finset V} (hTJ : T ⊆ J) :
    coordSub K J T = Submodule.span K (stdVec K J '' (T : Set V)) := by
  apply le_antisymm
  · intro u hu
    have hu_eq' : u = ∑ x ∈ T.attach, u ⟨x.1, hTJ x.2⟩ • stdVec K J x.1 := by
      ext ⟨y, hyJ⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdVec]
      by_cases hyT : y ∈ T
      · rw [Finset.sum_eq_single ⟨y, hyT⟩]
        · simp
        · intro z _ hne
          have : y ≠ z.1 := fun h => hne (Subtype.ext h.symm)
          simp [this]
        · intro h; exact (h (Finset.mem_attach _ _)).elim
      · rw [hu ⟨y, hyJ⟩ hyT, Finset.sum_eq_zero]
        intro z _
        have : y ≠ z.1 := fun h => hyT (h ▸ z.2)
        simp [this]
    rw [hu_eq']
    refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨x.1, x.2, rfl⟩
  · rw [Submodule.span_le]
    rintro v ⟨i, hiT, rfl⟩
    exact stdVec_mem_coordSub hiT

omit [Fintype V] in
lemma finrank_zeroSumSub {J T : Finset V} (hTJ : T ⊆ J) (hTne : T.Nonempty) :
    Module.finrank K (zeroSumSub K J T) + 1 = T.card := by
  let φ : coordSub K J T →ₗ[K] K :=
    { toFun := fun u => ∑ x : J, u.1 x
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c u => by
        change ∑ x : J, c * u.1 x = c * ∑ x : J, u.1 x
        rw [Finset.mul_sum] }
  have hsurj : Function.Surjective φ := by
    obtain ⟨i0, hi0⟩ := hTne
    intro c
    refine ⟨⟨c • stdVec K J i0, Submodule.smul_mem _ c (stdVec_mem_coordSub hi0)⟩, ?_⟩
    change ∑ x : J, c * stdVec K J i0 x = c
    rw [← Finset.mul_sum, Finset.sum_eq_single (⟨i0, hTJ hi0⟩ : J)]
    · simp [stdVec]
    · intro x _ hne; simp [stdVec, Subtype.ext_iff.not.mp hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K (zeroSumSub K J T) := by
    let e : LinearMap.ker φ ≃ₗ[K] zeroSumSub K J T :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by simpa [φ] using x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, by simpa [φ] using y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hker,
    finrank_coordSub hTJ] at hrn
  omega

/-- Adding a single vector `v` to a subspace increases `finrank` by `1` if `v ∉ U` and `0` if `v ∈ U`. -/
lemma finrank_sup_span_singleton_of_not_mem {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (U : Submodule K E) {v : E} (hv : v ∉ U) :
    Module.finrank K (↥(U ⊔ Submodule.span K {v})) = Module.finrank K U + 1 := by
  have hinf : U ⊓ Submodule.span K {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxv⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxv
    rcases hxv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have h1 : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h1] at hv
      exact hv (Submodule.smul_mem U c⁻¹ hxU)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {v})
  rw [hinf, finrank_bot, add_zero] at hmod
  have hv0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
  rw [finrank_span_singleton hv0] at hmod
  exact hmod

lemma finrank_sup_span_singleton_le {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (U : Submodule K E) (v : E) :
    Module.finrank K (↥(U ⊔ Submodule.span K {v})) ≤ Module.finrank K U + 1 := by
  by_cases hv : v ∈ U
  · have hle : U ⊔ Submodule.span K {v} = U := sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv)
    rw [hle]; omega
  · rw [finrank_sup_span_singleton_of_not_mem U hv]

/-- `J_s = {i ∈ J | s ∈ S_i}`. -/
noncomputable def Jslot (A : V → V → Prop) (B : Fin k → V → V → Prop) (J : Finset V)
    (s : Slot V k) : Finset V := by
  classical exact J.filter (fun i => s ∈ slotsAt A B i)

lemma Jslot_subset (A : V → V → Prop) (B : Fin k → V → V → Prop) (J : Finset V) (s : Slot V k) :
    Jslot A B J s ⊆ J := by
  classical exact Finset.filter_subset _ _

/-- `J^p = {i ∈ J | p ∈ T_i}`. -/
noncomputable def Jtarget (A : V → V → Prop) (B : Fin k → V → V → Prop) (J : Finset V)
    (p : Target V k) : Finset V := by
  classical exact J.filter (fun i => p ∈ targetsAt A B i)

lemma Jtarget_subset (A : V → V → Prop) (B : Fin k → V → V → Prop) (J : Finset V) (p : Target V k) :
    Jtarget A B J p ⊆ J := by
  classical exact Finset.filter_subset _ _

/-- Target span `W_p = ∑_{s ∼ p} U_s` in Lemma 3.4(`k`). -/
def targetSup (A : V → V → Prop) (B : Fin k → V → V → Prop) {J : Finset V}
    (U : Slot V k → Submodule K (J → K)) (p : Target V k) : Submodule K (J → K) :=
  ⨆ (s : Slot V k) (_ : slotAdj A B s p), U s

/-- CFZ Lemma 3.4(`k`) — the generalized subspace dimension inequality over any field `K`! -/
theorem MinimalCounterexample.dim_ineq {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hM : MinimalCounterexample A B) (hk : 0 < k) (J : Finset V) (_hJ : J.Nonempty)
    (U : Slot V k → Submodule K (J → K))
    (hU : ∀ s, U s ≤ zeroSumSub K J (Jslot A B J s)) :
    (∑ s : Slot V k, (Module.finrank K (U s) : ℤ)) -
      (∑ p : Target V k, (Module.finrank K (targetSup A B U p) : ℤ)) ≤
      (∑ i ∈ J, epsNat A B i : ℕ) ∧
    ((∃ s : Slot V k, U s ≠ zeroSumSub K J (Jslot A B J s)) →
      (∑ s : Slot V k, (Module.finrank K (U s) : ℤ)) -
        (∑ p : Target V k, (Module.finrank K (targetSup A B U p) : ℤ)) <
        (∑ i ∈ J, epsNat A B i : ℕ)) := by
  classical
  let W : Target V k → Submodule K (J → K) := targetSup A B U
  -- Incidences `Inc = {(i, s) | i ∈ J ∧ s ∈ S_i}`, initial `Inc₀ = diagonal slots`.
  let Inc : Finset (V × Slot V k) := Finset.univ.filter fun x => x.1 ∈ J ∧ x.2 ∈ slotsAt A B x.1
  let Inc₀ : Finset (V × Slot V k) :=
    (J.biUnion fun i => (Finset.univ : Finset (Fin k)).image fun a => (i, Sum.inl (a, i))) ∪
    (J.biUnion fun i => (Finset.univ : Finset (Fin k)).image fun t => (i, Sum.inr (t, i)))
  have hInc₀_sub : Inc₀ ⊆ Inc := by
    intro ⟨i, s⟩ hx
    simp only [Inc₀, mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hx
    simp only [Inc, mem_filter, mem_univ, true_and, mem_slotsAt]
    rcases hx with ⟨i', hi', a, heq⟩ | ⟨i', hi', t, heq⟩
    · rcases Prod.mk.inj heq with ⟨h1, h2⟩; subst h1; subst h2; exact ⟨hi', hM.compat.reflA i'⟩
    · rcases Prod.mk.inj heq with ⟨h1, h2⟩; subst h1; subst h2; exact ⟨hi', hM.compat.reflB t i'⟩
  -- For `M` with `Inc₀ ⊆ M ⊆ Inc`, define `UM M s`, `WM M p`, `β M`.
  let UM : Finset (V × Slot V k) → Slot V k → Submodule K (J → K) := fun M s =>
    U s ⊔ Submodule.span K (((M.filter fun x => x.2 = s).image (fun x => stdVec K J x.1) :
      Finset (J → K)) : Set (J → K))
  let WM : Finset (V × Slot V k) → Target V k → Submodule K (J → K) := fun M p =>
    W p ⊔ Submodule.span K {stdVec K J p.2} ⊔
      Submodule.span K ((((M \ Inc₀).filter fun x => slotAdj A B x.2 p).image
        (fun x => stdVec K J x.1) : Finset (J → K)) : Set (J → K))
  let β : Finset (V × Slot V k) → ℤ := fun M =>
    (∑ s : Slot V k, (Module.finrank K (UM M s) : ℤ)) -
    (∑ p : Target V k, (Module.finrank K (WM M p) : ℤ))
  -- Missing incidences `Miss(M) = {(i, s) ∈ Inc | e_i ∉ UM M s}`.
  let Miss : Finset (V × Slot V k) → Finset (V × Slot V k) := fun M =>
    Inc.filter fun x => stdVec K J x.1 ∉ UM M x.2
  -- Associated sub-relations `AM M` and `BM M`:
  -- `(i, j) ∈ AM M` iff `(i, j) ∈ A` and (`i ∈ J → ∃ a, e_i ∈ UM M (inl (a, j))`);
  -- `(i, j) ∈ BM M t` iff `(i, j) ∈ B t` and (`i ∈ J → e_i ∈ UM M (inr (t, j))`).
  let AM : Finset (V × Slot V k) → V → V → Prop := fun M i j =>
    A i j ∧ (i ∈ J → ∃ a : Fin k, stdVec K J i ∈ UM M (Sum.inl (a, j)))
  let BM : Finset (V × Slot V k) → Fin k → V → V → Prop := fun M t i j =>
    B t i j ∧ (i ∈ J → stdVec K J i ∈ UM M (Sum.inr (t, j)))
  -- Helper: `UM M s ≤ WM M p` whenever `slotAdj A B s p` and diagonal entries already in `WM M p`.
  have hmem_UM_of_M : ∀ {M i s}, (i, s) ∈ M → stdVec K J i ∈ UM M s := by
    intro M i s hM_mem
    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, s), Finset.mem_filter.mpr ⟨hM_mem, rfl⟩, rfl⟩)
  -- Claim A: for `Inc₀ ⊆ M ⊆ Inc`, `i ∈ J`, `p = (t, y)`:
  -- (A1) if `AM M i y` or `BM M t i y`, then `e_i ∈ WM M (t, y)`.
  have hClaimA1 : ∀ M, Inc₀ ⊆ M → M ⊆ Inc → ∀ i ∈ J, ∀ t y,
      (AM M i y ∨ BM M t i y) → stdVec K J i ∈ WM M (t, y) := by
    intro M hsub0 hsubInc i hiJ t y hor
    have hUM_sub : ∀ s, slotAdj A B s (t, y) →
        (∀ h, (h, s) ∈ Inc₀ → h = y) → UM M s ≤ WM M (t, y) := by
      intro s hadj hdiag
      refine sup_le ?_ ?_
      · exact (le_iSup₂ (f := fun s (_ : slotAdj A B s (t, y)) => U s) s hadj).trans
          (le_sup_left.trans le_sup_left)
      · rw [Submodule.span_le]
        intro v hv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨⟨h, s'⟩, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hM_mem, hs'⟩
        subst hs'
        by_cases h0 : (h, s') ∈ Inc₀
        · rw [hdiag h h0]
          exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))
        · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(h, s'), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hM_mem, h0⟩, hadj⟩, rfl⟩)
    rcases hor with ⟨_, hA⟩ | ⟨_, hB⟩
    · obtain ⟨a, ha⟩ := hA hiJ
      have hdiag : ∀ h, (h, Sum.inl (a, y)) ∈ Inc₀ → h = y := by
        intro h hh
        simp only [Inc₀, mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hh
        rcases hh with ⟨i', _, a', heq⟩ | ⟨i', _, t', heq⟩
        · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          exact (Prod.mk.inj (Sum.inl.inj h2)).2
        · exact (Sum.inl_ne_inr (Prod.mk.inj heq).2.symm).elim
      exact hUM_sub (Sum.inl (a, y)) (hM.compat.reflB t y) hdiag ha
    · have hdiag : ∀ h, (h, Sum.inr (t, y)) ∈ Inc₀ → h = y := by
        intro h hh
        simp only [Inc₀, mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hh
        rcases hh with ⟨i', _, a', heq⟩ | ⟨i', _, t', heq⟩
        · exact (Sum.inl_ne_inr (Prod.mk.inj heq).2).elim
        · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          exact (Prod.mk.inj (Sum.inr.inj h2)).2
      exact hUM_sub (Sum.inr (t, y)) ⟨rfl, hM.compat.reflA y⟩ hdiag (hB hiJ)
  -- Claim A (full): for `i ∈ J` and `CRel (AM M) (BM M t) i y`, `e_i ∈ WM M (t, y)`.
  have hClaimA : ∀ M, Inc₀ ⊆ M → M ⊆ Inc → ∀ i ∈ J, ∀ t y,
      CRel (AM M) (BM M t) i y → stdVec K J i ∈ WM M (t, y) := by
    intro M hsub0 hsubInc i hiJ t y hC
    have hUM_sub_j : ∀ s j, slotAdj A B s (t, y) →
        (∀ h, (h, s) ∈ Inc₀ → h = j) →
        (j ∈ J → stdVec K J j ∈ WM M (t, y)) →
        UM M s ≤ WM M (t, y) := by
      intro s j hadj hdiag hj_in
      refine sup_le ?_ ?_
      · exact (le_iSup₂ (f := fun s (_ : slotAdj A B s (t, y)) => U s) s hadj).trans
          (le_sup_left.trans le_sup_left)
      · rw [Submodule.span_le]
        intro v hv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨⟨h, s'⟩, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hM_mem, hs'⟩
        subst hs'
        by_cases h0 : (h, s') ∈ Inc₀
        · have hhJ : h ∈ J := (Finset.mem_filter.mp (hsubInc hM_mem)).2.1
          rw [hdiag h h0] at hhJ ⊢
          exact hj_in hhJ
        · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(h, s'), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hM_mem, h0⟩, hadj⟩, rfl⟩)
    rcases hC with ⟨j, hAij, hBjy⟩ | ⟨j, hBij, hAjy⟩
    · obtain ⟨a, ha⟩ := hAij.2 hiJ
      have hdiag : ∀ h, (h, Sum.inl (a, j)) ∈ Inc₀ → h = j := by
        intro h hh
        simp only [Inc₀, mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hh
        rcases hh with ⟨i', _, a', heq⟩ | ⟨i', _, t', heq⟩
        · rcases Prod.mk.inj heq with ⟨rfl, h2⟩; exact (Prod.mk.inj (Sum.inl.inj h2)).2
        · exact (Sum.inl_ne_inr (Prod.mk.inj heq).2.symm).elim
      exact hUM_sub_j (Sum.inl (a, j)) j hBjy.1 hdiag
        (fun hjJ => hClaimA1 M hsub0 hsubInc j hjJ t y (Or.inr hBjy)) ha
    · have hdiag : ∀ h, (h, Sum.inr (t, j)) ∈ Inc₀ → h = j := by
        intro h hh
        simp only [Inc₀, mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hh
        rcases hh with ⟨i', _, a', heq⟩ | ⟨i', _, t', heq⟩
        · exact (Sum.inl_ne_inr (Prod.mk.inj heq).2).elim
        · rcases Prod.mk.inj heq with ⟨rfl, h2⟩; exact (Prod.mk.inj (Sum.inr.inj h2)).2
      exact hUM_sub_j (Sum.inr (t, j)) j ⟨rfl, hAjy.1⟩ hdiag
        (fun hjJ => hClaimA1 M hsub0 hsubInc j hjJ t y (Or.inl hAjy)) (hBij.2 hiJ)
  -- Claim B: if `Inc₀ ⊆ M ⊆ Inc` and `Miss M` is nonempty, there is `M' ⊃ M` (`M' ⊆ Inc`) with `β M' ≥ β M + 1`.
  have hClaimB : ∀ M, Inc₀ ⊆ M → M ⊆ Inc → (Miss M).Nonempty →
      ∃ M', M ⊂ M' ∧ M' ⊆ Inc ∧ β M + 1 ≤ β M' := by
    intro M hsub0 hsubInc hMiss
    have hreflAM : ∀ i, AM M i i := fun i => ⟨hM.compat.reflA i, fun hiJ =>
      ⟨⟨0, hk⟩, hmem_UM_of_M (hsub0 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, hiJ, Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩⟩)))⟩⟩
    have hreflBM : ∀ t i, BM M t i i := fun t i => ⟨hM.compat.reflB t i, fun hiJ =>
      hmem_UM_of_M (hsub0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, hiJ, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩)))⟩
    by_cases hdel : (∃ i j, A i j ∧ ¬ AM M i j) ∨ (∃ t i j, B t i j ∧ ¬ BM M t i j)
    · -- Case 1: `(AM M, BM M) ≠ (A, B)`. Apply Lemma 3.1(`k`)!
      obtain ⟨i, hi⟩ := hM.exists_deletion_gain (AM M) (BM M) hreflAM hreflBM
        (fun _ _ h => h.1) (fun _ _ _ h => h.1) hdel
      -- Since `ε_i ≥ 1`, some pair at `i` was deleted, hence `i ∈ J`.
      have hiJ : i ∈ J := by
        by_contra hniJ
        have hA0 : (relSet A i \ relSet (AM M) i).card = 0 := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          intro j hj; rw [mem_relSet] at hj ⊢; exact ⟨hj, fun h => (hniJ h).elim⟩
        have hB0 : ∀ t, (relSet (B t) i \ relSet (BM M t) i).card = 0 := fun t => by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          intro j hj; rw [mem_relSet] at hj ⊢; exact ⟨hj, fun h => (hniJ h).elim⟩
        simp only [hA0, hB0, mul_zero, Finset.sum_const_zero, add_zero] at hi
        have := epsNat_pos hM i; omega
      -- Let `S*` be the set of slots at `i` corresponding to deleted pairs `(i, j)`.
      let Sstar : Finset (Slot V k) := Finset.univ.filter fun
        | Sum.inl (_, j) => j ∈ relSet A i \ relSet (AM M) i
        | Sum.inr (t, j) => j ∈ relSet (B t) i \ relSet (BM M t) i
      have hSstar_card : Sstar.card =
          k * (relSet A i \ relSet (AM M) i).card +
          ∑ t : Fin k, (relSet (B t) i \ relSet (BM M t) i).card := by
        have h1 : Sstar.card = ∑ s : Slot V k, if s ∈ Sstar then 1 else 0 := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext s; simp
        rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Sstar, mem_filter, mem_univ, true_and]
        have hA : ∑ _a : Fin k, ∑ j : V, (if j ∈ relSet A i \ relSet (AM M) i then 1 else 0) =
            k * (relSet A i \ relSet (AM M) i).card := by
          have hin : ∑ j : V, (if j ∈ relSet A i \ relSet (AM M) i then 1 else 0) =
              (relSet A i \ relSet (AM M) i).card := by
            rw [← Finset.card_filter]; congr 1; ext j; simp
          rw [Finset.sum_congr rfl fun _ _ => hin, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        have hB : ∑ t : Fin k, ∑ j : V, (if j ∈ relSet (B t) i \ relSet (BM M t) i then 1 else 0) =
            ∑ t : Fin k, (relSet (B t) i \ relSet (BM M t) i).card := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.card_filter]; congr 1; ext j; simp
        rw [hA, hB]
      have hSstar_miss : ∀ s ∈ Sstar, (i, s) ∈ Miss M := by
        intro s hs
        rcases s with ⟨a, j⟩ | ⟨t, j⟩
        · simp only [Sstar, mem_filter, mem_univ, true_and, mem_sdiff, mem_relSet, AM,
            not_and] at hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ,
            mem_slotsAt.mpr hs.1⟩, fun h => hs.2 hs.1 fun _ => ⟨a, h⟩⟩
        · simp only [Sstar, mem_filter, mem_univ, true_and, mem_sdiff, mem_relSet, BM,
            not_and] at hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ,
            mem_slotsAt.mpr hs.1⟩, fun h => hs.2 hs.1 fun _ => h⟩
      let addSet := Sstar.image (fun s => (i, s))
      let M' := M ∪ addSet
      have hadd_disj : Disjoint M addSet := by
        rw [Finset.disjoint_right]
        intro x hx hxM
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        exact (Finset.mem_filter.mp (hSstar_miss s hs)).2 (hmem_UM_of_M hxM)
      have hSstar_ne : Sstar.Nonempty := by
        rw [← Finset.card_pos, hSstar_card]
        have := epsNat_pos hM i; omega
      have hM_ssub : M ⊂ M' := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => by
        obtain ⟨s, hs⟩ := hSstar_ne
        have : (i, s) ∈ M := by rw [heq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
        exact (Finset.mem_filter.mp (hSstar_miss s hs)).2 (hmem_UM_of_M this)⟩
      have hM'_sub : M' ⊆ Inc := Finset.union_subset hsubInc (by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        exact (Finset.mem_filter.mp (hSstar_miss s hs)).1)
      -- Compare `∑ finrank (UM M' s)` with `∑ finrank (UM M s)`.
      have hUM_step : ∀ s : Slot V k,
          Module.finrank K (UM M' s) = Module.finrank K (UM M s) + if s ∈ Sstar then 1 else 0 := by
        intro s
        by_cases hs : s ∈ Sstar
        · have heq : UM M' s = UM M s ⊔ Submodule.span K {stdVec K J i} := by
            simp only [UM, M', addSet, Finset.filter_union, Finset.image_union, Finset.coe_union,
              Submodule.span_union, sup_assoc]
            congr 1
            have hf : (Sstar.image (fun s' => (i, s'))).filter (fun x => x.2 = s) = {(i, s)} := by
              ext ⟨u, s'⟩
              simp only [mem_filter, mem_image, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨s'', _, rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
              · rintro ⟨hu, hs'⟩; subst u; subst s'; exact ⟨⟨s, hs, rfl, rfl⟩, rfl⟩
            rw [hf, Finset.image_singleton, Finset.coe_singleton]
          rw [heq]
          simp only [hs, ite_true]
          exact finrank_sup_span_singleton_of_not_mem (UM M s) (Finset.mem_filter.mp (hSstar_miss s hs)).2
        · have heq : UM M' s = UM M s := by
            simp only [UM, M', addSet, Finset.filter_union]
            have hf : (Sstar.image (fun s' => (i, s'))).filter (fun x => x.2 = s) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x hx; rcases Finset.mem_image.mp hx with ⟨s', hs', rfl⟩
              exact fun h => hs (h ▸ hs')
            rw [hf, Finset.union_empty]
          rw [heq]
          simp only [hs, ite_false, add_zero]
      have hsumU : (∑ s : Slot V k, (Module.finrank K (UM M' s) : ℤ)) =
          (∑ s : Slot V k, (Module.finrank K (UM M s) : ℤ)) + (Sstar.card : ℤ) := by
        have h1 : ∑ s : Slot V k, Module.finrank K (UM M' s) =
            (∑ s : Slot V k, Module.finrank K (UM M s)) + Sstar.card := by
          simp_rw [hUM_step, Finset.sum_add_distrib]
          congr 1
          rw [← Finset.card_filter]; congr 1; ext s; simp
        exact_mod_cast h1
      -- Compare `∑ finrank (WM M' p)` with `∑ finrank (WM M p)`.
      have hWM_step : ∀ p : Target V k,
          Module.finrank K (WM M' p) ≤ Module.finrank K (WM M p) +
            if p.2 ∈ relSet (CRel A (B p.1)) i \ relSet (CRel (AM M) (BM M p.1)) i then 1 else 0 := by
        intro p
        have hM'_sdiff : M' \ Inc₀ = (M \ Inc₀) ∪ (addSet \ Inc₀) := Finset.union_sdiff_distrib _ _ _
        by_cases hreach : ∃ s ∈ Sstar, slotAdj A B s p
        · have hp_in_C : CRel A (B p.1) i p.2 := by
            rcases hreach with ⟨s, hs, hadj⟩
            have hs_slot := (Finset.mem_filter.mp (Finset.mem_filter.mp (hSstar_miss s hs)).1).2.2
            exact mem_targetsAt.mp ((slotNbrs_all hk i p).mp ⟨s, hs_slot, hadj⟩)
          have hWM_le : WM M' p ≤ WM M p ⊔ Submodule.span K {stdVec K J i} := by
            simp only [WM, hM'_sdiff, Finset.filter_union, Finset.image_union, Finset.coe_union,
              Submodule.span_union]
            refine sup_le (le_sup_left.trans le_sup_left) (sup_le (le_sup_right.trans le_sup_left) ?_)
            rw [Submodule.span_le]
            intro v hv
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨x, hx, rfl⟩
            have hx_add := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
            rcases Finset.mem_image.mp hx_add with ⟨s, _, rfl⟩
            exact Submodule.mem_sup_right (Submodule.subset_span rfl)
          by_cases hCM : CRel (AM M) (BM M p.1) i p.2
          · have hmem : stdVec K J i ∈ WM M p := hClaimA M hsub0 hsubInc i hiJ p.1 p.2 hCM
            have hle' : WM M' p ≤ WM M p := hWM_le.trans (sup_le le_rfl
              (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hmem))
            exact (Submodule.finrank_mono hle').trans (Nat.le_add_right _ _)
          · have hmem_diff : p.2 ∈ relSet (CRel A (B p.1)) i \ relSet (CRel (AM M) (BM M p.1)) i :=
              Finset.mem_sdiff.mpr ⟨mem_relSet.mpr hp_in_C, fun h => hCM (mem_relSet.mp h)⟩
            simp only [hmem_diff, ite_true]
            exact (Submodule.finrank_mono hWM_le).trans (finrank_sup_span_singleton_le _ _)
        · push Not at hreach
          have heq : WM M' p = WM M p := by
            simp only [WM, hM'_sdiff, Finset.filter_union]
            have hf : (addSet \ Inc₀).filter (fun x => slotAdj A B x.2 p) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x hx
              rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1 with ⟨s, hs, rfl⟩
              exact hreach s hs
            rw [hf, Finset.union_empty]
          rw [heq]; exact Nat.le_add_right _ _
      have hsumW : (∑ p : Target V k, (Module.finrank K (WM M' p) : ℤ)) ≤
          (∑ p : Target V k, (Module.finrank K (WM M p) : ℤ)) +
          (∑ t : Fin k, (relSet (CRel A (B t)) i \ relSet (CRel (AM M) (BM M t)) i).card : ℕ) := by
        have h1 : ∑ p : Target V k, Module.finrank K (WM M' p) ≤
            (∑ p : Target V k, Module.finrank K (WM M p)) +
            ∑ p : Target V k,
              (if p.2 ∈ relSet (CRel A (B p.1)) i \ relSet (CRel (AM M) (BM M p.1)) i then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun p _ => hWM_step p
        have h2 : ∑ p : Target V k,
            (if p.2 ∈ relSet (CRel A (B p.1)) i \ relSet (CRel (AM M) (BM M p.1)) i then 1 else 0) =
            ∑ t : Fin k, (relSet (CRel A (B t)) i \ relSet (CRel (AM M) (BM M t)) i).card := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.card_filter]; congr 1; ext y; simp
        rw [h2] at h1
        exact_mod_cast h1
      refine ⟨M', hM_ssub, hM'_sub, ?_⟩
      dsimp only [β]
      have hgain : (∑ t : Fin k, (relSet (CRel A (B t)) i \ relSet (CRel (AM M) (BM M t)) i).card : ℤ) +
          (epsNat A B i : ℤ) ≤ (Sstar.card : ℤ) := by
        rw [hSstar_card]; exact_mod_cast hi
      have heps1 : (1 : ℤ) ≤ (epsNat A B i : ℤ) := by exact_mod_cast epsNat_pos hM i
      push_cast at hsumW
      linarith
    · -- Case 2: `(AM M, BM M) = (A, B)`, yet `Miss M` is nonempty!
      -- Pick any `(i, s) ∈ Miss M` and set `M' = insert (i, s) M`. Then `dim UM` jumps by +1
      -- while `dim WM` increases by 0 (since every `p ∼ s` has `CRel (AM M) (BM M p.1) i p.2`)!
      push Not at hdel
      obtain ⟨⟨i, s⟩, his⟩ := hMiss
      have his_Inc : (i, s) ∈ Inc := (Finset.mem_filter.mp his).1
      have his_not : stdVec K J i ∉ UM M s := (Finset.mem_filter.mp his).2
      have hiJ : i ∈ J := (Finset.mem_filter.mp his_Inc).2.1
      have hs_slot : s ∈ slotsAt A B i := (Finset.mem_filter.mp his_Inc).2.2
      let M' := insert (i, s) M
      have hnot_M : (i, s) ∉ M := fun hm => his_not (hmem_UM_of_M hm)
      have hM_ssub : M ⊂ M' := Finset.ssubset_insert hnot_M
      have hM'_sub : M' ⊆ Inc := Finset.insert_subset his_Inc hsubInc
      have hUM_step : ∀ s' : Slot V k,
          Module.finrank K (UM M' s') = Module.finrank K (UM M s') + if s' = s then 1 else 0 := by
        intro s'
        by_cases hss : s' = s
        · subst hss
          have heq : UM M' s' = UM M s' ⊔ Submodule.span K {stdVec K J i} := by
            simp only [UM, M', Finset.filter_insert, ite_true, Finset.image_insert,
              Finset.coe_insert, Submodule.span_insert]
            ac_rfl
          rw [heq]
          simp only [ite_true]
          exact finrank_sup_span_singleton_of_not_mem (UM M s') his_not
        · have heq : UM M' s' = UM M s' := by
            simp only [UM, M', Finset.filter_insert, Ne.symm hss, ite_false]
          rw [heq]
          simp only [hss, ite_false, add_zero]
      have hWM_eq : ∀ p : Target V k, WM M' p = WM M p := by
        intro p
        apply le_antisymm
        · -- Every generator of `WM M' p` lies in `WM M p`.
          simp only [WM, M']
          refine sup_le (le_sup_left) ?_
          rw [Submodule.span_le]
          intro v hv
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨x, hx, rfl⟩
          rcases Finset.mem_filter.mp hx with ⟨hx_sdiff, hadj⟩
          rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hx_ins, hx_not0⟩
          rcases Finset.mem_insert.mp hx_ins with rfl | hxM
          · -- `x = (i, s)` with `slotAdj A B s p`: since `(AM M, BM M) = (A, B)`, `CRel (AM M) (BM M p.1) i p.2`!
            have hCp : CRel A (B p.1) i p.2 := mem_targetsAt.mp ((slotNbrs_all hk i p).mp ⟨s, hs_slot, hadj⟩)
            have hCM : CRel (AM M) (BM M p.1) i p.2 := by
              rcases hCp with ⟨j, hAij, hBjy⟩ | ⟨j, hBij, hAjy⟩
              · exact Or.inl ⟨j, hdel.1 i j hAij, hdel.2 p.1 j p.2 hBjy⟩
              · exact Or.inr ⟨j, hdel.2 p.1 i j hBij, hdel.1 j p.2 hAjy⟩
            exact hClaimA M hsub0 hsubInc i hiJ p.1 p.2 hCM
          · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hxM, hx_not0⟩, hadj⟩, rfl⟩)))
        · simp only [WM]
          refine sup_le le_sup_left (le_sup_right.trans' ?_)
          exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image
            (Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) Subset.rfl))))
      refine ⟨M', hM_ssub, hM'_sub, ?_⟩
      dsimp only [β]
      have hUsum : (∑ s' : Slot V k, (Module.finrank K (UM M' s') : ℤ)) =
          (∑ s' : Slot V k, (Module.finrank K (UM M s') : ℤ)) + 1 := by
        have h1 : ∑ s' : Slot V k, Module.finrank K (UM M' s') =
            (∑ s' : Slot V k, Module.finrank K (UM M s')) + 1 := by
          simp_rw [hUM_step, Finset.sum_add_distrib]
          simp
        exact_mod_cast h1
      have hWsum : (∑ p : Target V k, (Module.finrank K (WM M' p) : ℤ)) =
          ∑ p : Target V k, (Module.finrank K (WM M p) : ℤ) := by
        refine Finset.sum_congr rfl fun p _ => by rw [hWM_eq p]
      linarith
  -- Iterate Claim B starting from any `M` (`Inc₀ ⊆ M ⊆ Inc`) by strong induction on `(Inc \ M).card`.
  have hIter : ∀ M, Inc₀ ⊆ M → M ⊆ Inc →
      ∃ Mf, Inc₀ ⊆ Mf ∧ Mf ⊆ Inc ∧ Miss Mf = ∅ ∧ β M ≤ β Mf ∧
        ((Miss M).Nonempty → β M + 1 ≤ β Mf) := by
    intro M
    suffices h : ∀ d : ℕ, ∀ M, (Inc \ M).card = d → Inc₀ ⊆ M → M ⊆ Inc →
        ∃ Mf, Inc₀ ⊆ Mf ∧ Mf ⊆ Inc ∧ Miss Mf = ∅ ∧ β M ≤ β Mf ∧
          ((Miss M).Nonempty → β M + 1 ≤ β Mf) from fun h0 hInc => h _ M rfl h0 hInc
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro M hd h0 hInc
      by_cases hne : (Miss M).Nonempty
      · obtain ⟨M', hssub, hM'Inc, hβ⟩ := hClaimB M h0 hInc hne
        have hlt : (Inc \ M').card < d := by
          have h1 := Finset.card_sdiff_add_card_eq_card hInc
          have h2 := Finset.card_sdiff_add_card_eq_card hM'Inc
          have h3 := Finset.card_lt_card hssub
          omega
        obtain ⟨Mf, hf0, hfInc, hfMiss, hfβ, _⟩ := ih _ hlt M' rfl (h0.trans hssub.subset) hM'Inc
        exact ⟨Mf, hf0, hfInc, hfMiss, by linarith, fun _ => by linarith⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨M, h0, hInc, hne, le_rfl, fun h => (Finset.not_nonempty_empty (hne ▸ h)).elim⟩
  -- For `s = inl (a, j)` or `inr (t, j)`: `UM Inc₀ s = U s ⊔ span{e_j}` if `j ∈ J`, else `U s`.
  have hUM0 : ∀ s : Slot V k, Module.finrank K (UM Inc₀ s) =
      Module.finrank K (U s) +
        match s with
        | Sum.inl (_, j) => if j ∈ J then 1 else 0
        | Sum.inr (_, j) => if j ∈ J then 1 else 0 := by
    intro s
    rcases s with ⟨a, j⟩ | ⟨t, j⟩
    · dsimp only
      by_cases hj : j ∈ J
      · have heq : UM Inc₀ (Sum.inl (a, j)) = U (Sum.inl (a, j)) ⊔ Submodule.span K {stdVec K J j} := by
          simp only [UM]
          congr 1
          have hf : Inc₀.filter (fun x => x.2 = Sum.inl (a, j)) = {(j, Sum.inl (a, j))} := by
            ext ⟨u, s'⟩
            simp only [Inc₀, mem_filter, mem_union, mem_biUnion, mem_image, mem_univ, true_and,
              mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨(⟨i', hi', a', rfl, rfl⟩ | ⟨i', hi', t', rfl, rfl⟩), h2⟩
              · rcases Prod.mk.inj (Sum.inl.inj h2) with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
              · exact (Sum.inl_ne_inr h2.symm).elim
            · rintro ⟨hu, hs'⟩; subst u; subst s'; exact ⟨Or.inl ⟨j, hj, a, rfl, rfl⟩, rfl⟩
          rw [hf, Finset.image_singleton, Finset.coe_singleton]
        rw [heq]; simp only [hj, ite_true]
        exact finrank_sup_span_singleton_of_not_mem _ fun hmem =>
          stdVec_not_mem_zeroSumSub hj (hU _ hmem)
      · have heq : UM Inc₀ (Sum.inl (a, j)) = U (Sum.inl (a, j)) := by
          simp only [UM]
          have hf : Inc₀.filter (fun x => x.2 = Sum.inl (a, j)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro ⟨u, s'⟩ hx h2
            simp only [Inc₀, mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hx
            rcases hx with ⟨i', hi', a', heq⟩ | ⟨i', hi', t', heq⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hj ((Prod.mk.inj (Sum.inl.inj h2)).2 ▸ hi')
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact Sum.inl_ne_inr h2.symm
          rw [hf, Finset.image_empty, Finset.coe_empty, Submodule.span_empty, sup_bot_eq]
        rw [heq]; simp only [hj, ite_false, add_zero]
    · dsimp only
      by_cases hj : j ∈ J
      · have heq : UM Inc₀ (Sum.inr (t, j)) = U (Sum.inr (t, j)) ⊔ Submodule.span K {stdVec K J j} := by
          simp only [UM]
          congr 1
          have hf : Inc₀.filter (fun x => x.2 = Sum.inr (t, j)) = {(j, Sum.inr (t, j))} := by
            ext ⟨u, s'⟩
            simp only [Inc₀, mem_filter, mem_union, mem_biUnion, mem_image, mem_univ, true_and,
              mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨(⟨i', hi', a', rfl, rfl⟩ | ⟨i', hi', t', rfl, rfl⟩), h2⟩
              · exact (Sum.inl_ne_inr h2).elim
              · rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
            · rintro ⟨hu, hs'⟩; subst u; subst s'; exact ⟨Or.inr ⟨j, hj, t, rfl, rfl⟩, rfl⟩
          rw [hf, Finset.image_singleton, Finset.coe_singleton]
        rw [heq]; simp only [hj, ite_true]
        exact finrank_sup_span_singleton_of_not_mem _ fun hmem =>
          stdVec_not_mem_zeroSumSub hj (hU _ hmem)
      · have heq : UM Inc₀ (Sum.inr (t, j)) = U (Sum.inr (t, j)) := by
          simp only [UM]
          have hf : Inc₀.filter (fun x => x.2 = Sum.inr (t, j)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro ⟨u, s'⟩ hx h2
            simp only [Inc₀, mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hx
            rcases hx with ⟨i', hi', a', heq⟩ | ⟨i', hi', t', heq⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact Sum.inl_ne_inr h2
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hj ((Prod.mk.inj (Sum.inr.inj h2)).2 ▸ hi')
          rw [hf, Finset.image_empty, Finset.coe_empty, Submodule.span_empty, sup_bot_eq]
        rw [heq]; simp only [hj, ite_false, add_zero]
  -- Compute initial value `β Inc₀ = β₀ + k * |J|`.
  have hβ_init : β Inc₀ =
      ((∑ s : Slot V k, (Module.finrank K (U s) : ℤ)) -
       (∑ p : Target V k, (Module.finrank K (W p) : ℤ))) + (k * J.card : ℕ) := by
    have hWM0 : ∀ p : Target V k, Module.finrank K (WM Inc₀ p) =
        Module.finrank K (W p) + if p.2 ∈ J then 1 else 0 := by
      intro p
      have hWsub : W p ≤ zeroSumSub K J (Jtarget A B J p) := by
        refine iSup₂_le fun s hs => (hU s).trans ?_
        intro u hu
        refine ⟨fun x hx => hu.1 x fun hxJs => hx ?_, hu.2⟩
        simp only [Jslot, Jtarget, mem_filter] at hxJs ⊢
        exact ⟨hxJs.1, (slotNbrs_all hk x.1 p).mp ⟨s, hxJs.2, hs⟩⟩
      have heq : WM Inc₀ p = W p ⊔ Submodule.span K {stdVec K J p.2} := by
        simp [WM]
      rw [heq]
      by_cases hy : p.2 ∈ J
      · simp only [hy, ite_true]
        exact finrank_sup_span_singleton_of_not_mem _ fun hmem =>
          stdVec_not_mem_zeroSumSub hy (hWsub hmem)
      · simp only [hy, ite_false, add_zero]
        have hz : stdVec K J p.2 = 0 := by
          ext ⟨x, hxJ⟩; simp [stdVec, ne_of_mem_of_not_mem hxJ hy]
        rw [hz, Submodule.span_zero_singleton, sup_bot_eq]
    have hJsum : ∑ j : V, (if j ∈ J then 1 else 0) = J.card := by
      rw [← Finset.card_filter]; congr 1; ext j; simp
    have hsumU0 : ∑ s : Slot V k, Module.finrank K (UM Inc₀ s) =
        (∑ s : Slot V k, Module.finrank K (U s)) + 2 * k * J.card := by
      simp_rw [hUM0, Finset.sum_add_distrib]
      congr 1
      rw [Fintype.sum_sum_type]
      dsimp only
      rw [Fintype.sum_prod_type]
      simp only [hJsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hsumW0 : ∑ p : Target V k, Module.finrank K (WM Inc₀ p) =
        (∑ p : Target V k, Module.finrank K (W p)) + k * J.card := by
      simp_rw [hWM0, Finset.sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [hJsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp only [β]
    have hU0z : (∑ s : Slot V k, (Module.finrank K (UM Inc₀ s) : ℤ)) =
        (∑ s : Slot V k, (Module.finrank K (U s) : ℤ)) + (2 * k * J.card : ℕ) := by
      exact_mod_cast hsumU0
    have hW0z : (∑ p : Target V k, (Module.finrank K (WM Inc₀ p) : ℤ)) =
        (∑ p : Target V k, (Module.finrank K (W p) : ℤ)) + (k * J.card : ℕ) := by
      exact_mod_cast hsumW0
    push_cast at hU0z hW0z ⊢
    linarith
  -- Run iteration to obtain `Mf` with `Miss Mf = ∅`, then compute `β Mf = k * |J| + ε(J)`.
  obtain ⟨Mf, hMf0, hMfInc, hMfMiss, hβ_le, hβ_strict⟩ := hIter Inc₀ Subset.rfl hInc₀_sub
  have hUMf : ∀ s : Slot V k, UM Mf s = coordSub K J (Jslot A B J s) := by
    intro s
    apply le_antisymm
    · refine sup_le ((hU s).trans fun u hu => hu.1) ?_
      rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨⟨i, s'⟩, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hM_mem, rfl⟩
      have hInc_mem := Finset.mem_filter.mp (hMfInc hM_mem)
      exact stdVec_mem_coordSub (Finset.mem_filter.mpr hInc_mem.2)
    · rw [coordSub_eq_span_stdVec (Jslot_subset A B J s), Submodule.span_le]
      rintro v ⟨i, hiJs, rfl⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hiJs) with ⟨hiJ, hs_slot⟩
      by_contra hnot
      have hmem : (i, s) ∈ Miss Mf :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ, hs_slot⟩, hnot⟩
      rw [hMfMiss] at hmem; exact Finset.notMem_empty _ hmem
  have hWMf : ∀ p : Target V k, WM Mf p = coordSub K J (Jtarget A B J p) := by
    intro p
    apply le_antisymm
    · refine sup_le (sup_le ?_ ?_) ?_
      · refine iSup₂_le fun s hs => (hU s).trans fun u hu x hx => hu.1 x fun hxJs => hx ?_
        simp only [Jslot, Jtarget, mem_filter] at hxJs ⊢
        exact ⟨hxJs.1, (slotNbrs_all hk x.1 p).mp ⟨s, hxJs.2, hs⟩⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        by_cases hy : p.2 ∈ J
        · exact stdVec_mem_coordSub (Finset.mem_filter.mpr ⟨hy,
            mem_targetsAt.mpr ((hM.compat.compatible p.1).refl_cRel _)⟩)
        · intro ⟨x, hxJ⟩ _; simp [stdVec, ne_of_mem_of_not_mem hxJ hy]
      · rw [Submodule.span_le]
        intro v hv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨⟨i, s⟩, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hx_sdiff, hadj⟩
        have hInc_mem := Finset.mem_filter.mp (hMfInc (Finset.mem_sdiff.mp hx_sdiff).1)
        exact stdVec_mem_coordSub (Finset.mem_filter.mpr ⟨hInc_mem.2.1,
          (slotNbrs_all hk i p).mp ⟨s, hInc_mem.2.2, hadj⟩⟩)
    · rw [coordSub_eq_span_stdVec (Jtarget_subset A B J p), Submodule.span_le]
      rintro v ⟨i, hiJp, rfl⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hiJp) with ⟨hiJ, hp_t⟩
      -- Since `Miss Mf = ∅`, `AM Mf = A` and `BM Mf = B`, so Claim A gives `e_i ∈ WM Mf p`!
      have hAMf : ∀ u v, A u v → AM Mf u v := fun u v hAuv => ⟨hAuv, fun huJ => ⟨⟨0, hk⟩, by
        rw [hUMf]
        exact stdVec_mem_coordSub (Finset.mem_filter.mpr ⟨huJ, mem_slotsAt.mpr hAuv⟩)⟩⟩
      have hBMf : ∀ t u v, B t u v → BM Mf t u v := fun t u v hBuv => ⟨hBuv, fun huJ => by
        rw [hUMf]
        exact stdVec_mem_coordSub (Finset.mem_filter.mpr ⟨huJ, mem_slotsAt.mpr hBuv⟩)⟩
      have hC : CRel (AM Mf) (BM Mf p.1) i p.2 := by
        have hp_c := mem_targetsAt.mp hp_t
        rcases hp_c with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
        · exact Or.inl ⟨j, hAMf i j h1, hBMf p.1 j p.2 h2⟩
        · exact Or.inr ⟨j, hBMf p.1 i j h1, hAMf j p.2 h2⟩
      exact hClaimA Mf hMf0 hMfInc i hiJ p.1 p.2 hC
  -- Double-count `β Mf = ∑_{i ∈ J} (|S_i| - |T_i|) = k * |J| + ∑_{i ∈ J} ε_i`.
  have hβ_final : β Mf = (k * J.card : ℕ) + (∑ i ∈ J, epsNat A B i : ℕ) := by
    have hUsum : ∑ s : Slot V k, Module.finrank K (UM Mf s) = ∑ i ∈ J, (slotsAt A B i).card := by
      have hcard_s : ∀ s : Slot V k, Module.finrank K (UM Mf s) = (Jslot A B J s).card := fun s => by
        rw [hUMf s, finrank_coordSub (Jslot_subset A B J s)]
      simp_rw [hcard_s, Jslot, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]; congr 1; ext s; simp
    have hWsum : ∑ p : Target V k, Module.finrank K (WM Mf p) = ∑ i ∈ J, (targetsAt A B i).card := by
      have hcard_p : ∀ p : Target V k, Module.finrank K (WM Mf p) = (Jtarget A B J p).card := fun p => by
        rw [hWMf p, finrank_coordSub (Jtarget_subset A B J p)]
      simp_rw [hcard_p, Jtarget, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]; congr 1; ext p; simp
    have hnat : ∑ i ∈ J, (slotsAt A B i).card =
        (∑ i ∈ J, (targetsAt A B i).card) + k * J.card + ∑ i ∈ J, epsNat A B i := by
      have hper : ∀ i ∈ J, (slotsAt A B i).card = (targetsAt A B i).card + k + epsNat A B i := by
        intro i _
        rw [card_slotsAt, card_targetsAt]
        have heps := epsNat_add_eq hM i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at heps
        omega
      calc ∑ i ∈ J, (slotsAt A B i).card
          = ∑ i ∈ J, ((targetsAt A B i).card + k + epsNat A B i) := Finset.sum_congr rfl hper
        _ = (∑ i ∈ J, (targetsAt A B i).card) + (∑ _i ∈ J, k) + ∑ i ∈ J, epsNat A B i := by
            simp [Finset.sum_add_distrib]
        _ = (∑ i ∈ J, (targetsAt A B i).card) + k * J.card + ∑ i ∈ J, epsNat A B i := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [β]
    have hUz : (∑ s : Slot V k, (Module.finrank K (UM Mf s) : ℤ)) =
        ∑ i ∈ J, ((slotsAt A B i).card : ℤ) := by exact_mod_cast hUsum
    have hWz : (∑ p : Target V k, (Module.finrank K (WM Mf p) : ℤ)) =
        ∑ i ∈ J, ((targetsAt A B i).card : ℤ) := by exact_mod_cast hWsum
    have hnz : (∑ i ∈ J, ((slotsAt A B i).card : ℤ)) =
        (∑ i ∈ J, ((targetsAt A B i).card : ℤ)) + (k * J.card : ℕ) + (∑ i ∈ J, epsNat A B i : ℕ) := by
      exact_mod_cast hnat
    linarith
  refine ⟨by linarith, ?_⟩
  rintro ⟨s0, hs0⟩
  -- If `U s0 ≠ H(J_{s0})`, then `J_{s0}` is nonempty and `finrank (UM Inc₀ s0) < |J_{s0}|`,
  -- so `Miss Inc₀` is nonempty!
  have hlt_U : Module.finrank K (U s0) < Module.finrank K (zeroSumSub K J (Jslot A B J s0)) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hU s0) hs0)
  have hJs0_ne : (Jslot A B J s0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hbot : zeroSumSub K J (Jslot A B J s0) = ⊥ := by
      rw [eq_bot_iff]; intro u hu; ext x; exact hu.1 x (by simp [hemp])
    rw [hbot, finrank_bot] at hlt_U; omega
  have hH_card := finrank_zeroSumSub (K := K) (Jslot_subset A B J s0) hJs0_ne
  -- Show `UM Inc₀ s0 < coordSub K J (Jslot A B J s0)`, hence some `e_i ∉ UM Inc₀ s0`.
  have hUM0_le : Module.finrank K (UM Inc₀ s0) < (Jslot A B J s0).card := by
    have hstep : Module.finrank K (UM Inc₀ s0) ≤ Module.finrank K (U s0) + 1 := by
      rw [hUM0 s0]
      rcases s0 with ⟨a, j⟩ | ⟨t, j⟩ <;> dsimp only <;> split_ifs <;> omega
    omega
  have hMiss0 : (Miss Inc₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcoord_le : coordSub K J (Jslot A B J s0) ≤ UM Inc₀ s0 := by
      rw [coordSub_eq_span_stdVec (Jslot_subset A B J s0), Submodule.span_le]
      rintro v ⟨i, hiJs, rfl⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hiJs) with ⟨hiJ, hs_slot⟩
      by_contra hnot
      have hmem : (i, s0) ∈ Miss Inc₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ, hs_slot⟩, hnot⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    have hge := Submodule.finrank_mono hcoord_le
    rw [finrank_coordSub (Jslot_subset A B J s0)] at hge
    omega
  have hstrict := hβ_strict hMiss0
  dsimp only [W] at hβ_init
  linarith

end DimIneq

end MinimalCounterexample

end LeanCH.CFZ
