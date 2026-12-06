import checkpoints.shen_extension.CapstoneEvenQAndQ4IsoClosure

/-!
# Unconditional `Trade` Saturation, All-`q` `k = 1` Proper-Overlap Closure,
# and `q = 3` `(3, 1)` Complete Frontier Closure
# (`CapstoneTradeAndQ3SatClosure.lean`)

Complete, clean, `autoImplicit = false` Lean 4.35.0 module extending
`CapstoneEvenQAndQ4IsoClosure` (Module #19) across Strike 8:

## Headline Results (16 Public Theorems)
1. **Universal `Marked` Period `≥ 3` & Unconditional `m = 1` (`singleton_trade`) Saturation (Prong 8B):**
   - `marked_inter_not_subset`, `marked_no_period_two`, `marked_minimalPeriod_ge_three`:
     On EVERY periodic orbit of `repairGo` with `Marked` steps (MIXED `Iso` AND `Trade`, ALL `q ≥ 2`,
     ALL `m ≥ 1`), `∃ y ∈ B ∩ C, y ∉ A`, `C ≠ A`, and **`3 ≤ Function.minimalPeriod go a.val`**.
   - `capstone_singleton_trade_saturated`: On **EVERY `m = 1` (`|gone a| = 1`, pure `singleton_trade`)
     periodic orbit of `repairGo`** (ALL `q ≥ 2`), **`BRsub.Sat q E X.V ∧ E = X.D`** holds
     100% unconditionally!
   - `singleton_trade_exact_margins`: Exact strict heavy-margin inequalities, cross-balance identity,
     and explicit non-twin private contacts for every `m = 1` `Trade` step.
2. **Universal All-`q` (Even OR Odd!) `k = 1, d ≥ 3, B d ≠ B 0` Closure (`IsoOrbit.k1_d3_proper_smallRow`):**
   - `IsoOrbit.k1_d3_next_block_ne_plus` / `_minus`: Proves `B (d + 1) ≠ B 1` WITHOUT `Even q`!
   - `IsoOrbit.k1_d3_proper_smallRow`: Eliminates EVERY `k = 1` `IsoOrbit` with minimal return `d ≥ 3`
     and proper overlap `B d ≠ B 0` for **ALL `q ≥ 2` (even OR odd!)**, both `M ≠ V` and `M = V`!
3. **`q = 3, (m, k) = (3, 1)` Closure & Exact Frontier (`IsoOrbit.q3_k1_d2_smallRow`, `IsoOrbit.q3_k1_frontier`):**
   - `smallRow_of_disjoint_unit_out_pairs`: Pure `ℚ`-arithmetic proof closing any host with `d ≥ q`
     disjoint unit-out-degree pairs (`outN D V (a t) ⊆ {b t}`).
   - `IsoOrbit.q3_k1_d2_r_endpoint` & `IsoOrbit.q3_k1_d2_smallRow`: 100% unconditional closure of
     `q = 3, (3, 1), d = 2` (killing `r 0 = 1` via the 8-line `w₃` 2-cycle/3-cycle obstruction).
   - `IsoOrbit.q3_k1_d3_eq_block_arcs`, `_smallRow_of_no_exit`, `_smallRow_of_no_entry`, `_smallRow_of_full`,
     and `IsoOrbit.q3_k1_frontier`: Closes 100% of `q = 3, (3, 1)` EXCEPT `d ≥ 3, B d = B 0, r ≡ 1`
     with `M ⊂ V` and simultaneous exterior exit (`f 0 0 → w₁`) AND entry (`w₂ → f 0 2`) witnesses.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatChildExchange FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation
open CapstoneIsoOrbitBridge CapstoneAllIsoSatAndEvenQClosure

/-! ### 1. Universal `Marked` Period `≥ 3`, Unconditional `m = 1` `Trade` Saturation & Exact Margins -/

section MarkedAndSingletonTrade

/-- On EVERY `Marked E A B C` step (whether `Iso` or `Trade`!), `(B ∩ C) \ A` is nonempty:
the marked head `y ∈ B ∩ C` CANNOT lie in `A`, since `FullCycleTransfer.Pairing` fixes `B ∩ A`. -/
theorem marked_inter_not_subset {E : CH.Digraph} {A B C : Finset ℕ}
    (hMark : Marked E A B C) : ∃ y ∈ B ∩ C, y ∉ A := by
  obtain ⟨b, _, y, hy, r, hby, hbr, p, hr⟩ := hMark
  refine ⟨y, hy, fun hyA => ?_⟩
  have hyB : y ∈ B := (mem_inter.mp hy).1
  have hfix : p.label y = y := by
    rw [p.label_apply hyB]
    exact p.fixed ⟨y, hyB⟩ hyA
  have hry : r = y := hr.symm.trans hfix
  rw [hry] at hbr
  exact Bool.noConfusion (hby.symm.trans hbr)

/-- On EVERY `Marked E A B C` step (whether `Iso` or `Trade`!), `C ≠ A`. -/
theorem marked_no_period_two {E : CH.Digraph} {A B C : Finset ℕ}
    (hMark : Marked E A B C) : C ≠ A := by
  intro hCA
  obtain ⟨y, hy, hyNotA⟩ := marked_inter_not_subset hMark
  rw [hCA] at hy
  exact hyNotA (mem_inter.mp hy).2

/-- On EVERY periodic orbit of `go : PairedFamilyLoop.State F → PairedFamilyLoop.State F`
with `join` and `Marked` steps (MIXED `Iso` AND `Trade`, ALL `q ≥ 2`, ALL `m ≥ 1`!),
`3 ≤ Function.minimalPeriod go a.val`. -/
theorem marked_minimalPeriod_ge_three {F : MarkedCyclePeeling.Family} {E : CH.Digraph}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (hMark : ∀ s, Marked E (PairedFamilyLoop.previous s) (PairedFamilyLoop.current s)
      (PairedFamilyLoop.current (go s)))
    (a : Function.periodicPts go) :
    3 ≤ Function.minimalPeriod go a.val := by
  have hper_pos : 0 < Function.minimalPeriod go a.val :=
    Function.minimalPeriod_pos_of_mem_periodicPts a.property
  have hne1 : Function.minimalPeriod go a.val ≠ 1 := by
    intro h1
    have hfix : go a.val = a.val := by
      have h := Function.isPeriodicPt_minimalPeriod go a.val
      rw [h1] at h
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one] using h
    have hdiff : PairedFamilyLoop.previous a.val ≠ PairedFamilyLoop.current a.val :=
      (mem_filter.mp a.val.property).2
    exact hdiff ((congrArg PairedFamilyLoop.previous hfix).symm.trans (join a.val))
  have hne2 : Function.minimalPeriod go a.val ≠ 2 := by
    intro h2
    have hfix2 : go (go a.val) = a.val := by
      have h := Function.isPeriodicPt_minimalPeriod go a.val
      rw [h2] at h
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply,
        Function.iterate_zero, id_eq] using h
    have hCA : PairedFamilyLoop.current (go a.val) = PairedFamilyLoop.previous a.val :=
      (join (go a.val)).symm.trans (congrArg PairedFamilyLoop.previous hfix2)
    exact marked_no_period_two (hMark a.val) hCA
  omega

/-- **HEADLINE THEOREM 1 (100% Unconditional `m = 1` `Trade` Saturation):**
On EVERY `m = 1` (`|RawRepairAlternative.gone a.val| = 1`, pure `singleton_trade`) periodic orbit
of `repairGo` (ALL `q ≥ 2`, ALL `P ≥ 3`), `BRsub.Sat q E X.V` AND `∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v`! -/
theorem capstone_singleton_trade_saturated {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (hCycle : ∀ s : PairedFamilyLoop.State F,
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.previous s) ∧
      Cycle (FirstPacketBarrier.graph X.D F) X.V q (PairedFamilyLoop.current s))
    (hMark : ∀ s : PairedFamilyLoop.State F,
      Marked (FirstPacketBarrier.graph X.D F) (PairedFamilyLoop.previous s)
        (PairedFamilyLoop.current s) (PairedFamilyLoop.current (go s)))
    (a : Function.periodicPts go)
    (hOneA : (RawRepairAlternative.gone a.val).card = 1)
    (hOneB : (RawRepairAlternative.gone (go a.val)).card = 1) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v := by
  intro E
  rcases FlatOrbitSaturation.frontier X hq go join sat with
    hsat | ⟨u, _, v, _, _, _, halt⟩
  · exact hsat
  · exfalso
    let A := PairedFamilyLoop.previous a.val
    let B := PairedFamilyLoop.current a.val
    let C := PairedFamilyLoop.current (go a.val)
    have hprevB : PairedFamilyLoop.previous (go a.val) = B := join a.val
    have hB_eq : RawRepairAlternative.gone (go a.val) = B \ C := by
      simp only [RawRepairAlternative.gone, hprevB]
      rfl
    have hcardA : A.card = q + 1 := (hCycle a.val).1.size
    have hcardB : B.card = q + 1 := (hCycle a.val).2.size
    have hcardBA : (B \ A).card = 1 := by
      have h1 := card_sdiff_add_card_inter A B
      have h2 := card_sdiff_add_card_inter B A
      rw [inter_comm B A, hcardB] at h2
      rw [hcardA] at h1
      change (A \ B).card = 1 at hOneA
      omega
    have hcardBC : (B \ C).card = 1 := by rwa [hB_eq] at hOneB
    -- Build the periodic point b = go a.val
    have hb_mem : go a.val ∈ Function.periodicPts go := by
      obtain ⟨k, hk_pos, hka⟩ := a.property
      refine ⟨k, hk_pos, ?_⟩
      change go^[k] (go a.val) = go a.val
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact congrArg go hka
    let b : Function.periodicPts go := ⟨go a.val, hb_mem⟩
    have ha_alt := halt a
    have hb_alt := halt b
    -- Helper: any label w with w ∈ B \ A and w ∈ B \ C forces B \ C = B \ A, contradicting hMark!
    have kill_common : ∀ w, w ∈ B \ A → w ∈ B \ C → False := by
      intro w hwBA hwBC
      have hBA_eq : B \ A = {w} :=
        (card_eq_one.mp hcardBA).elim fun x hx => by
          have hxw : w = x := mem_singleton.mp (hx ▸ hwBA)
          rwa [hxw]
      have hBC_eq : B \ C = {w} :=
        (card_eq_one.mp hcardBC).elim fun x hx => by
          have hxw : w = x := mem_singleton.mp (hx ▸ hwBC)
          rwa [hxw]
      obtain ⟨y, hyBC, hyNotA⟩ := marked_inter_not_subset (hMark a.val)
      have hyB : y ∈ B := (mem_inter.mp hyBC).1
      have hyC : y ∈ C := (mem_inter.mp hyBC).2
      have hyBA : y ∈ B \ A := mem_sdiff.mpr ⟨hyB, hyNotA⟩
      have hyw : y = w := mem_singleton.mp (hBA_eq ▸ hyBA)
      have hwNotC : w ∉ C := (mem_sdiff.mp (hBC_eq.symm ▸ mem_singleton_self w)).2
      exact hwNotC (hyw ▸ hyC)
    by_cases huA : u ∈ A
    · have hvNotA : v ∉ A := ha_alt.2.1.mp huA
      have hvB : v ∈ B := ha_alt.2.2.2.mpr hvNotA
      have hvNotC : v ∉ C := by
        have hvB' : v ∈ PairedFamilyLoop.previous b.val := by rwa [show PairedFamilyLoop.previous b.val = B from hprevB]
        exact fun hvC => hb_alt.2.2.2.mp hvC hvB'
      exact kill_common v (mem_sdiff.mpr ⟨hvB, hvNotA⟩) (mem_sdiff.mpr ⟨hvB, hvNotC⟩)
    · have huB : u ∈ B := ha_alt.2.2.1.mpr huA
      have huNotC : u ∉ C := by
        have huB' : u ∈ PairedFamilyLoop.previous b.val := by rwa [show PairedFamilyLoop.previous b.val = B from hprevB]
        exact fun huC => hb_alt.2.2.1.mp huC huB'
      exact kill_common u (mem_sdiff.mpr ⟨huB, huA⟩) (mem_sdiff.mpr ⟨huB, huNotC⟩)

/-- **EXACT `m = 1` (`singleton_trade`) STRUCTURAL & MARGIN LAWS:**
For any `m = 1` `Trade` comparison (`S = V \ {a}`, `T = V \ {b}`, `a ≠ b`, flat positive laws
`pS, zS` on `S`, `pT, zT` on `T`, and strict parent row/column laws `c > 1`), proves:
1. All four strict heavy margins (`1 < q * realInW E S pS a`, `1 < q * realOutW E S zS a`,
   `1 < q * realInW E T pT b`, `1 < q * realOutW E T zT b`).
2. The exact cross-balance identity `zT a * (q * realInW E S pS a - 1) = pS b * (q * realOutW E T zT b - 1)`.
3. Explicit non-twin private contacts for BOTH `b` and `a` inside `V \ {a, b}`. -/
theorem singleton_trade_exact_margins {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {a b : ℕ} {pS zS pT zT x t : ℕ → ℝ} {c : ℝ}
    (hq : 2 ≤ q) (free : QFree E V q)
    (haV : a ∈ V) (hbV : b ∈ V) (hab : a ≠ b)
    (high : 1 < c)
    (xp : ∀ i ∈ V, 0 < x i) (tp : ∀ i ∈ V, 0 < t i)
    (xm : realMass V x = 1) (tm : realMass V t = 1)
    (rows : ∀ i ∈ V, realRow q E V x i = c) (cols : ∀ i ∈ V, realCol q E V t i = c)
    (hpmS : realMass (V \ {a}) pS = 1) (hzmS : realMass (V \ {a}) zS = 1)
    (hpmT : realMass (V \ {b}) pT = 1) (hzmT : realMass (V \ {b}) zT = 1)
    (hpS : ∀ i ∈ V \ {a}, 0 < pS i ∧ realCol q E (V \ {a}) pS i = 1)
    (hzS : ∀ i ∈ V \ {a}, 0 < zS i ∧ realRow q E (V \ {a}) zS i = 1)
    (hpT : ∀ i ∈ V \ {b}, 0 < pT i ∧ realCol q E (V \ {b}) pT i = 1)
    (hzT : ∀ i ∈ V \ {b}, 0 < zT i ∧ realRow q E (V \ {b}) zT i = 1) :
    let S := V \ {a}
    let T := V \ {b}
    1 < (q : ℝ) * realInW E S pS a ∧
    1 < (q : ℝ) * realOutW E S zS a ∧
    1 < (q : ℝ) * realInW E T pT b ∧
    1 < (q : ℝ) * realOutW E T zT b ∧
    zT a * ((q : ℝ) * realInW E S pS a - 1) = pS b * ((q : ℝ) * realOutW E T zT b - 1) ∧
    (∃ u ∈ V \ {a, b}, (E b u = true ∧ E a u = false) ∨ (E u b = true ∧ E u a = false)) ∧
    (∃ v ∈ V \ {a, b}, (E a v = true ∧ E b v = false) ∨ (E v a = true ∧ E v b = false)) := by
  classical
  intro S T
  have hVS : V \ S = {a} := by
    ext u; simp only [S, mem_sdiff, mem_singleton]; constructor
    · rintro ⟨huV, hnot⟩; by_contra hne; exact hnot ⟨huV, hne⟩
    · rintro rfl; exact ⟨haV, fun h => h.2 rfl⟩
  have hVT : V \ T = {b} := by
    ext u; simp only [T, mem_sdiff, mem_singleton]; constructor
    · rintro ⟨huV, hnot⟩; by_contra hne; exact hnot ⟨huV, hne⟩
    · rintro rfl; exact ⟨hbV, fun h => h.2 rfl⟩
  have hST : S \ T = {b} := by
    ext u; simp only [S, T, mem_sdiff, mem_singleton]; constructor
    · rintro ⟨⟨huV, hua⟩, hnot⟩; by_contra hub; exact hnot ⟨huV, hub⟩
    · rintro rfl; exact ⟨⟨hbV, hab.symm⟩, fun h => h.2 rfl⟩
  have hTS : T \ S = {a} := by
    ext u; simp only [S, T, mem_sdiff, mem_singleton]; constructor
    · rintro ⟨⟨huV, hub⟩, hnot⟩; by_contra hua; exact hnot ⟨huV, hua⟩
    · rintro rfl; exact ⟨⟨haV, hab⟩, fun h => h.2 rfl⟩
  have hcover : V ⊆ S ∪ T := by
    intro u huV
    by_cases hua : u = a
    · exact mem_union_right _ (mem_sdiff.mpr ⟨huV, fun hub => hab (hua.symm.trans (mem_singleton.mp hub))⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨huV, fun h => hua (mem_singleton.mp h)⟩)
  -- Four parent bills via FlatChildExchange.exchange!
  have hbillS_in : x a * ((q : ℝ) * realInW E S pS a - 1) = c - 1 := by
    have h := FlatChildExchange.exchange hpmS xm (fun i hi => (hpS i hi).2) rows
    rw [sdiff_eq_empty_iff_subset.mpr sdiff_subset, sum_empty, sub_zero, hVS, sum_singleton] at h
    exact h
  have hbillS_out : t a * ((q : ℝ) * realOutW E S zS a - 1) = c - 1 := by
    have h := FlatChildExchange.exchange tm hzmS cols (fun i hi => (hzS i hi).2)
    rw [sdiff_eq_empty_iff_subset.mpr sdiff_subset, sum_empty, zero_sub, hVS, sum_singleton] at h
    linarith
  have hbillT_in : x b * ((q : ℝ) * realInW E T pT b - 1) = c - 1 := by
    have h := FlatChildExchange.exchange hpmT xm (fun i hi => (hpT i hi).2) rows
    rw [sdiff_eq_empty_iff_subset.mpr sdiff_subset, sum_empty, sub_zero, hVT, sum_singleton] at h
    exact h
  have hbillT_out : t b * ((q : ℝ) * realOutW E T zT b - 1) = c - 1 := by
    have h := FlatChildExchange.exchange tm hzmT cols (fun i hi => (hzT i hi).2)
    rw [sdiff_eq_empty_iff_subset.mpr sdiff_subset, sum_empty, zero_sub, hVT, sum_singleton] at h
    linarith
  have hinS : 1 < (q : ℝ) * realInW E S pS a := by
    have hpos : 0 < x a * ((q : ℝ) * realInW E S pS a - 1) := by linarith
    have hsub : 0 < (q : ℝ) * realInW E S pS a - 1 :=
      (mul_pos_iff_of_pos_left (xp a haV)).mp hpos
    linarith
  have houtS : 1 < (q : ℝ) * realOutW E S zS a := by
    have hpos : 0 < t a * ((q : ℝ) * realOutW E S zS a - 1) := by linarith
    have hsub : 0 < (q : ℝ) * realOutW E S zS a - 1 :=
      (mul_pos_iff_of_pos_left (tp a haV)).mp hpos
    linarith
  have hinT : 1 < (q : ℝ) * realInW E T pT b := by
    have hpos : 0 < x b * ((q : ℝ) * realInW E T pT b - 1) := by linarith
    have hsub : 0 < (q : ℝ) * realInW E T pT b - 1 :=
      (mul_pos_iff_of_pos_left (xp b hbV)).mp hpos
    linarith
  have houtT : 1 < (q : ℝ) * realOutW E T zT b := by
    have hpos : 0 < t b * ((q : ℝ) * realOutW E T zT b - 1) := by linarith
    have hsub : 0 < (q : ℝ) * realOutW E T zT b - 1 :=
      (mul_pos_iff_of_pos_left (tp b hbV)).mp hpos
    linarith
  have hcross : zT a * ((q : ℝ) * realInW E S pS a - 1) = pS b * ((q : ℝ) * realOutW E T zT b - 1) := by
    have h := FlatChildExchange.exchange hpmS hzmT (fun i hi => (hpS i hi).2) (fun i hi => (hzT i hi).2)
    rw [hTS, hST, sum_singleton, sum_singleton, sub_self] at h
    linarith
  -- Construct the explicit swap equivalence e : ↥S ≃ ↥T sending b ↦ a and fixing S ∩ T!
  let toT : ↥S → ↥T := fun i =>
    if h : (i : ℕ) = b then ⟨a, mem_sdiff.mpr ⟨haV, fun ha => hab (mem_singleton.mp ha)⟩⟩
    else ⟨i, mem_sdiff.mpr ⟨(mem_sdiff.mp i.property).1, fun hb => h (mem_singleton.mp hb)⟩⟩
  let toS : ↥T → ↥S := fun j =>
    if h : (j : ℕ) = a then ⟨b, mem_sdiff.mpr ⟨hbV, fun hb => hab.symm (mem_singleton.mp hb)⟩⟩
    else ⟨j, mem_sdiff.mpr ⟨(mem_sdiff.mp j.property).1, fun ha => h (mem_singleton.mp ha)⟩⟩
  let e : ↥S ≃ ↥T := {
    toFun := toT
    invFun := toS
    left_inv := fun i => by
      dsimp only [toT, toS]
      by_cases h : (i : ℕ) = b
      · rw [dite_eq_left h, dite_eq_left rfl]; exact Subtype.ext h.symm
      · have hne : (i : ℕ) ≠ a := fun ha => (mem_sdiff.mp i.property).2 (mem_singleton.mpr ha)
        rw [dite_eq_right h, dite_eq_right hne]
    right_inv := fun j => by
      dsimp only [toT, toS]
      by_cases h : (j : ℕ) = a
      · rw [dite_eq_left h, dite_eq_left rfl]; exact Subtype.ext h.symm
      · have hne : (j : ℕ) ≠ b := fun hb => (mem_sdiff.mp j.property).2 (mem_singleton.mpr hb)
        rw [dite_eq_right h, dite_eq_right hne] }
  have hfix : ∀ i : ↥S, (i : ℕ) ∈ T → (e i : ℕ) = i := by
    intro i hiT
    have hneb : (i : ℕ) ≠ b := fun hb => (mem_sdiff.mp hiT).2 (mem_singleton.mpr hb)
    change (toT i : ℕ) = i
    dsimp only [toT]
    rw [dite_eq_right hneb]
  have hpat := FlatChildExchange.compare_blocks hq high (fun i hi => (xp i hi).le) hcover
    hpmS hpmT hzmS hzmT hpS hpT hzS hzT
    (by rw [hVS, sum_singleton]; exact hbillS_in)
    (by rw [hVT, sum_singleton]; exact hbillT_in) e hfix
  obtain ⟨⟨i₁, j₁, h1t, h1f⟩, ⟨i₂, j₂, h2f, h2t⟩⟩ :=
    FlatChildExchange.singleton_trade free hq sdiff_subset sdiff_subset hST hTS e hpat
  have hval_b : ∀ k : ↥S, (k : ℕ) = b → (e k : ℕ) = a := by
    intro k hk
    change (toT k : ℕ) = a
    dsimp only [toT]
    rw [dite_eq_left hk]
  have hval_nb : ∀ k : ↥S, (k : ℕ) ≠ b → (e k : ℕ) = k := by
    intro k hk
    change (toT k : ℕ) = k
    dsimp only [toT]
    rw [dite_eq_right hk]
  have hex_loss : ∃ u ∈ V \ {a, b}, (E b u = true ∧ E a u = false) ∨ (E u b = true ∧ E u a = false) := by
    by_cases hi : (i₁ : ℕ) = b
    · by_cases hj : (j₁ : ℕ) = b
      · rw [hi, hj] at h1t
        exact (free b 1 (by omega) (by omega) (Walk.step hbV h1t (Walk.refl _))).elim
      · have huV : (j₁ : ℕ) ∈ V \ {a, b} := by
          refine mem_sdiff.mpr ⟨(mem_sdiff.mp j₁.property).1, fun h => ?_⟩
          rcases mem_insert.mp h with ha' | hb'
          · exact (mem_sdiff.mp j₁.property).2 (mem_singleton.mpr ha')
          · exact hj (mem_singleton.mp hb')
        refine ⟨j₁, huV, Or.inl ⟨?_, ?_⟩⟩
        · rwa [hi] at h1t
        · rw [hval_b i₁ hi, hval_nb j₁ hj] at h1f; exact h1f
    · by_cases hj : (j₁ : ℕ) = b
      · have huV : (i₁ : ℕ) ∈ V \ {a, b} := by
          refine mem_sdiff.mpr ⟨(mem_sdiff.mp i₁.property).1, fun h => ?_⟩
          rcases mem_insert.mp h with ha' | hb'
          · exact (mem_sdiff.mp i₁.property).2 (mem_singleton.mpr ha')
          · exact hi (mem_singleton.mp hb')
        refine ⟨i₁, huV, Or.inr ⟨?_, ?_⟩⟩
        · rwa [hj] at h1t
        · rw [hval_nb i₁ hi, hval_b j₁ hj] at h1f; exact h1f
      · rw [hval_nb i₁ hi, hval_nb j₁ hj] at h1f
        exact Bool.noConfusion (h1t.symm.trans h1f)
  have hex_gain : ∃ v ∈ V \ {a, b}, (E a v = true ∧ E b v = false) ∨ (E v a = true ∧ E v b = false) := by
    by_cases hi : (i₂ : ℕ) = b
    · by_cases hj : (j₂ : ℕ) = b
      · rw [hval_b i₂ hi, hval_b j₂ hj] at h2t
        exact (free a 1 (by omega) (by omega) (Walk.step haV h2t (Walk.refl _))).elim
      · have hvV' : (j₂ : ℕ) ∈ V \ {a, b} := by
          refine mem_sdiff.mpr ⟨(mem_sdiff.mp j₂.property).1, fun h => ?_⟩
          rcases mem_insert.mp h with ha' | hb'
          · exact (mem_sdiff.mp j₂.property).2 (mem_singleton.mpr ha')
          · exact hj (mem_singleton.mp hb')
        refine ⟨j₂, hvV', Or.inl ⟨?_, ?_⟩⟩
        · rw [hval_b i₂ hi, hval_nb j₂ hj] at h2t; exact h2t
        · rwa [hi] at h2f
    · by_cases hj : (j₂ : ℕ) = b
      · have hvV' : (i₂ : ℕ) ∈ V \ {a, b} := by
          refine mem_sdiff.mpr ⟨(mem_sdiff.mp i₂.property).1, fun h => ?_⟩
          rcases mem_insert.mp h with ha' | hb'
          · exact (mem_sdiff.mp i₂.property).2 (mem_singleton.mpr ha')
          · exact hi (mem_singleton.mp hb')
        refine ⟨i₂, hvV', Or.inr ⟨?_, ?_⟩⟩
        · rw [hval_nb i₂ hi, hval_b j₂ hj] at h2t; exact h2t
        · rwa [hj] at h2f
      · rw [hval_nb i₂ hi, hval_nb j₂ hj] at h2t
        exact Bool.noConfusion (h2t.symm.trans h2f)
  exact ⟨hinS, houtS, hinT, houtT, hcross, hex_loss, hex_gain⟩

end MarkedAndSingletonTrade

end LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure

namespace LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation

/-! ### 2. Universal All-`q` (Even AND Odd!) `k = 1, d ≥ 3, B d ≠ B 0` Closure -/

section AllQK1D3Proper

variable {q P m : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

private theorem shiftBy21 {q' P' m' k' : ℕ} {E' : CH.Digraph} {V' : Finset ℕ}
    {C' B' I' : ℕ → Finset ℕ} {f' : ℕ → ℕ → ℕ} {r' : ℕ → ℕ}
    (O : IsoOrbit q' P' m' k' E' V' C' B' I' f' r') (t₀ : ℕ) :
    IsoOrbit q' P' m' k' E' V' (fun t => C' (t + t₀)) (fun t => B' (t + t₀))
      (fun t => I' (t + t₀)) (fun t => f' (t + t₀)) (fun t => r' (t + t₀)) where
  hq := O.hq
  hP_pos := O.hP_pos
  hk := O.hk
  hkm := O.hkm
  hsum := O.hsum
  free := O.free
  C_per := fun t => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.C_per]
  B_per := fun t => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.B_per]
  I_per := fun t => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.I_per]
  f_per := fun t i => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.f_per]
  r_per := fun t => by rw [show t + P' + t₀ = (t + t₀) + P' by omega, O.r_per]
  cycle := fun t => O.cycle (t + t₀)
  B_eq := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.B_eq (t + t₀)
  I_eq := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_eq (t + t₀)
  B_card := fun t => O.B_card (t + t₀)
  I_card := fun t => O.I_card (t + t₀)
  disj_I := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.disj_I (t + t₀)
  chain := fun t => O.chain (t + t₀)
  r_bound := fun t => O.r_bound (t + t₀)
  I_subinterval := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_subinterval (t + t₀)
  I_mem_subinterval := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_mem_subinterval (t + t₀)
  bridge_out := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.bridge_out (t + t₀)
  bridge_in := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.bridge_in (t + t₀)
  twin := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.twin (t + t₀)

private theorem twin_range21 {q' P' m' k' : ℕ} {E' : CH.Digraph} {V' : Finset ℕ}
    {C' B' I' : ℕ → Finset ℕ} {f' : ℕ → ℕ → ℕ} {r' : ℕ → ℕ}
    (O : IsoOrbit q' P' m' k' E' V' C' B' I' f' r')
    {z : ℕ} (hzV : z ∈ V') {a b : ℕ} (hab : a ≤ b)
    (hout : ∀ s, a ≤ s → s ≤ b → z ∉ B' s) :
    ∀ i < m', E' (f' a i) z = E' (f' b i) z ∧ E' z (f' a i) = E' z (f' b i) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
    intro _ _
    exact ⟨rfl, rfl⟩
  | succ b ih =>
    intro i hi
    by_cases heq : a = b + 1
    · rw [heq]; exact ⟨rfl, rfl⟩
    · have hprev := ih (by omega) (fun s hs1 hs2 => hout s hs1 (by omega)) i hi
      have hstep := O.twin b z hzV (hout b (by omega) (by omega)) (hout (b + 1) (by omega) le_rfl) i hi
      exact ⟨hprev.1.trans hstep.1, hprev.2.trans hstep.2⟩

/-- Kills two-component proper overlaps at `k = 1`, minimal `d ≥ 3` (ALL `q ≥ 2`, even or odd). -/
private theorem k1_d3_no_both21 (O : IsoOrbit q P m 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hplus : r (d - 1) + 1 < m ∧ ∀ u < m - (r (d - 1) + 1), f 0 u = f d (r (d - 1) + 1 + u))
    (hminus : 1 ≤ r (d - 1) ∧ ∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u) : False := by
  have hq := O.hq
  have hsum := O.hsum
  have hr0b := O.r_bound 0
  let r' := r (d - 1)
  change r' + 1 < m ∧ ∀ u < m - (r' + 1), f 0 u = f d (r' + 1 + u) at hplus
  change 1 ≤ r' ∧ ∀ u < r', f 0 (m - r' + u) = f d u at hminus
  let i₂ := m - 2 - r'
  have hy_idx_lt : i₂ + 1 < m := by omega
  have hy_notd : f 0 (i₂ + 1) ∉ B d := by
    intro hmem
    obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
    rw [O.B_card d] at hj
    by_cases hj_lo : j < r'
    · have := O.f_inj 0 (by omega) hy_idx_lt ((hminus.2 j hj_lo).trans hfj)
      omega
    · by_cases hj_eq : j = r'
      · rw [hj_eq] at hfj
        have hI : f d r' ∈ I (d - 1) := by
          have h := O.I_subinterval (d - 1) 0 (by omega)
          simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
        have hBd := O.minimal_d3_I_inter_eq_block hd3 hmin
          ⟨f d r', mem_inter.mpr ⟨hI, by rw [hfj]; exact O.f_mem 0 hy_idx_lt⟩⟩
        have h00 : f 0 0 = f d (r' + 1) := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
        have hchain := chain_unique (O.chain d) (hBd.symm ▸ O.chain 0) (r' + 1) (by rw [O.B_card d]; omega)
        have := O.f_inj 0 (by omega) (by omega) (h00.trans hchain)
        omega
      · have := O.f_inj 0 (by omega) hy_idx_lt ((hplus.2 (j - (r' + 1)) (by omega)).trans
          (by simpa only [show r' + 1 + (j - (r' + 1)) = j by omega] using hfj))
        omega
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hy_out : ∀ s, 1 ≤ s → s ≤ d → f 0 (i₂ + 1) ∉ B s := by
    intro s hs1 hsd
    by_cases hsd' : s = d
    · rw [hsd']; exact hy_notd
    · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 hy_idx_lt)
  have hi2_eq : f 0 i₂ = f d (m - 1) := by
    simpa only [show r' + 1 + i₂ = m - 1 by omega] using hplus.2 i₂ (by omega)
  have hi22_eq : f 0 (i₂ + 2) = f d 0 := by
    simpa only [show m - r' + 0 = i₂ + 2 by omega] using hminus.2 0 hminus.1
  have harc_d_y : E (f d (m - 1)) (f 0 (i₂ + 1)) = true := by
    rw [← hi2_eq]
    exact ((O.chain 0).edge i₂ (by rw [O.B_card 0]; omega) (i₂ + 1) (by rw [O.B_card 0]; exact hy_idx_lt)).mpr rfl
  have harc_y_d : E (f 0 (i₂ + 1)) (f d 0) = true := by
    rw [← hi22_eq]
    exact ((O.chain 0).edge (i₂ + 1) (by rw [O.B_card 0]; exact hy_idx_lt) (i₂ + 2) (by rw [O.B_card 0]; omega)).mpr rfl
  have harc_1_y : E (f 1 (m - 1)) (f 0 (i₂ + 1)) = true :=
    (twin_range21 O (O.f_mem_V 0 hy_idx_lt) (by omega : 1 ≤ d) hy_out (m - 1) (by omega)).1.trans harc_d_y
  have harc_y_1 : E (f 0 (i₂ + 1)) (f 1 0) = true :=
    (twin_range21 O (O.f_mem_V 0 hy_idx_lt) (by omega : 1 ≤ d) hy_out 0 (by omega)).2.trans harc_y_d
  by_cases hlt : r 0 < r'
  · have w1 : Walk E V (f 0 0) (f 0 (i₂ + 1)) (i₂ + 1) := by
      simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (i₂ + 1)) hy_idx_lt
    have w2 : Walk E V (f 1 0) (f 1 (r 0)) (r 0) := by
      simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le (r 0)) (by omega)
    have hbr0 : E (f 1 (r 0)) (f 0 0) = true := by
      have h := O.bridge_in 0; simpa only [show r 0 + 1 - 1 = r 0 by omega] using h
    have cyc : Walk E V (f 0 0) (f 0 0) ((i₂ + 1 + 1) + (r 0 + 1)) :=
      (w1.snoc (O.f_mem_V 1 (by omega)) harc_y_1).append (w2.snoc (O.f_mem_V 0 (by omega)) hbr0)
    exact O.free (f 0 0) _ (by omega) (by omega) cyc
  · by_cases hgt : r' < r 0
    · have w1 : Walk E V (f 0 (i₂ + 1)) (f 0 (m - 1)) (m - 1 - (i₂ + 1)) := O.block_walk 0 (by omega) (by omega)
      have w2 : Walk E V (f 1 (r 0)) (f 1 (m - 1)) (m - 1 - r 0) := O.block_walk 1 (by omega) (by omega)
      have cyc : Walk E V (f 0 (i₂ + 1)) (f 0 (i₂ + 1)) ((m - 1 - (i₂ + 1) + 1) + (m - 1 - r 0 + 1)) :=
        (w1.snoc (O.f_mem_V 1 (by omega)) (O.bridge_out 0)).append
          (w2.snoc (O.f_mem_V 0 hy_idx_lt) harc_1_y)
      exact O.free (f 0 (i₂ + 1)) _ (by omega) (by omega) cyc
    · have hr0_eq : r 0 = r' := by omega
      have hfm1_eq : f 0 (m - 1) = f d (r' - 1) := by
        simpa only [show m - r' + (r' - 1) = m - 1 by omega] using hminus.2 (r' - 1) (by omega)
      have hf00_eq : f 0 0 = f d (r' + 1) := by
        simpa only [Nat.add_zero] using hplus.2 0 (by omega)
      have hf1r_out : ∀ s, 2 ≤ s → s ≤ d → f 1 r' ∉ B s := fun s hs1 hs2 =>
        disjoint_left.mp (hdisj_lt 1 s (by omega) (by omega)) (O.f_mem 1 (by omega))
      have hbr_out0 : E (f d (r' - 1)) (f 1 r') = true := by
        rw [← hfm1_eq, ← hr0_eq]; exact O.bridge_out 0
      have hbr_in0 : E (f 1 r') (f d (r' + 1)) = true := by
        rw [← hf00_eq]
        have h := O.bridge_in 0; simpa only [hr0_eq, show r' + 1 - 1 = r' by omega] using h
      have h2_out : E (f 2 (r' - 1)) (f 1 r') = true :=
        (twin_range21 O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d) hf1r_out (r' - 1) (by omega)).1.trans hbr_out0
      have h2_in : E (f 1 r') (f 2 (r' + 1)) = true :=
        (twin_range21 O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d) hf1r_out (r' + 1) (by omega)).2.trans hbr_in0
      have hf2m_out : f 2 (r' - 1) ∉ B 0 ∧ f 2 (r' - 1) ∉ B 1 :=
        ⟨disjoint_right.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 2 (by omega)),
         disjoint_right.mp (hdisj_lt 1 2 (by omega) (by omega)) (O.f_mem 2 (by omega))⟩
      have hf2p_out : f 2 (r' + 1) ∉ B 0 ∧ f 2 (r' + 1) ∉ B 1 :=
        ⟨disjoint_right.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 2 (by omega)),
         disjoint_right.mp (hdisj_lt 1 2 (by omega) (by omega)) (O.f_mem 2 (by omega))⟩
      have hf0r_out : f 0 r' ∉ B 1 ∧ f 0 r' ∉ B 2 :=
        ⟨disjoint_left.mp (hdisj_lt 0 1 (by omega) (by omega)) (O.f_mem 0 (by omega)),
         disjoint_left.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 0 (by omega))⟩
      have harc_left : E (f 1 (r' - 1)) (f 0 r') = true :=
        (O.twin 1 _ (O.f_mem_V 0 (by omega)) hf0r_out.1 hf0r_out.2 (r' - 1) (by omega)).1.trans
          ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hf2m_out.1 hf2m_out.2 r' (by omega)).2.trans h2_out)
      have harc_right : E (f 0 r') (f 1 (r' + 1)) = true :=
        (O.twin 1 _ (O.f_mem_V 0 (by omega)) hf0r_out.1 hf0r_out.2 (r' + 1) (by omega)).2.trans
          ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hf2p_out.1 hf2p_out.2 r' (by omega)).1.trans h2_in)
      by_cases hcmp : r' < i₂ + 1
      · have w1 : Walk E V (f 0 r') (f 0 (i₂ + 1)) (i₂ + 1 - r') := O.block_walk 0 (by omega) hy_idx_lt
        have w2 : Walk E V (f 1 0) (f 1 (r' - 1)) (r' - 1) := by
          simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le (r' - 1)) (by omega)
        have cyc : Walk E V (f 0 r') (f 0 r') ((i₂ + 1 - r' + 1) + (r' - 1 + 1)) :=
          (w1.snoc (O.f_mem_V 1 (by omega)) harc_y_1).append (w2.snoc (O.f_mem_V 0 (by omega)) harc_left)
        exact O.free (f 0 r') _ (by omega) (by omega) cyc
      · by_cases hgt2 : i₂ + 1 < r'
        · have w1 : Walk E V (f 0 (i₂ + 1)) (f 0 r') (r' - (i₂ + 1)) := O.block_walk 0 (by omega) (by omega)
          have w2 : Walk E V (f 1 (r' + 1)) (f 1 (m - 1)) (m - 1 - (r' + 1)) := O.block_walk 1 (by omega) (by omega)
          have cyc : Walk E V (f 0 (i₂ + 1)) (f 0 (i₂ + 1)) ((r' - (i₂ + 1) + 1) + (m - 1 - (r' + 1) + 1)) :=
            (w1.snoc (O.f_mem_V 1 (by omega)) harc_right).append (w2.snoc (O.f_mem_V 0 hy_idx_lt) harc_1_y)
          exact O.free (f 0 (i₂ + 1)) _ (by omega) (by omega) cyc
        · have heq_idx : r' = i₂ + 1 := by omega
          have harc_right' : E (f 0 (i₂ + 1)) (f 1 (r' + 1)) = true := by
            rw [← heq_idx]; exact harc_right
          have hbad : E (f 0 (i₂ + 1)) (f d (r' + 1)) = true :=
            ((twin_range21 O (O.f_mem_V 0 hy_idx_lt) (by omega : 1 ≤ d) hy_out (r' + 1) (by omega)).2).symm.trans harc_right'
          rw [← hf00_eq] at hbad
          have := ((O.chain 0).edge (i₂ + 1) (by rw [O.B_card 0]; exact hy_idx_lt)
            0 (by rw [O.B_card 0]; omega)).mp hbad
          omega

/-- Constant-`r` Master Lemma (Case `+`, ALL `q ≥ 2`, even or odd). -/
private theorem k1_d3_plus_const_r21 (O : IsoOrbit q P m 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hneq : B d ≠ B 0)
    (hplus : r (d - 1) + 1 < m ∧ ∀ u < m - (r (d - 1) + 1), f 0 u = f d (r (d - 1) + 1 + u)) :
    (∀ j ≤ r (d - 1), f d j ∉ B 0) ∧
    (∀ i, m - 1 - r (d - 1) ≤ i → i < m → f 0 i ∉ B d) ∧
    (∀ s < d, r s = r (d - 1)) := by
  have hq := O.hq
  have hsum := O.hsum
  let r' := r (d - 1)
  change r' + 1 < m ∧ ∀ u < m - (r' + 1), f 0 u = f d (r' + 1 + u) at hplus
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hfd_not0 : ∀ j ≤ r', f d j ∉ B 0 := by
    intro j hj hmem
    by_cases hjeq : j = r'
    · rw [hjeq] at hmem
      have hI : f d r' ∈ I (d - 1) := by
        have h := O.I_subinterval (d - 1) 0 (by omega)
        simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
      exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨f d r', mem_inter.mpr ⟨hI, hmem⟩⟩)
    · have hfd0 : f d 0 ∈ B 0 := O.minimal_d3_prefix_of_le_rk hd3 hmin (by omega) hmem 0 (Nat.zero_le _)
      obtain ⟨i₁, hi₁, hfi₁⟩ := (O.chain 0).index hfd0
      rw [O.B_card 0] at hi₁
      have hi1_ge : m - 1 - r' ≤ i₁ := by
        by_contra! hlt
        have heq := hplus.2 i₁ (by omega)
        have := O.f_inj d (by omega) (by omega) (heq.symm.trans hfi₁)
        omega
      have hw_ex_I : f d r' ∈ I (d - 1) := by
        have h := O.I_subinterval (d - 1) 0 (by omega)
        simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
      have hw_ex_not0 : f d r' ∉ B 0 := fun h0 =>
        hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨f d r', mem_inter.mpr ⟨hw_ex_I, h0⟩⟩)
      have hw_out : ∀ s, 0 ≤ s → s ≤ d - 1 → f d r' ∉ B s := by
        intro s _ hs
        by_cases hs0 : s = 0
        · rw [hs0]; exact hw_ex_not0
        · exact disjoint_right.mp (hdisj_lt s d (by omega) (by omega)) (O.f_mem d (by omega))
      have hex_0 : E (f 0 (m - 1)) (f d r') = true := by
        have hbr : E (f (d - 1) (m - 1)) (f d r') = true := by
          simpa only [show d - 1 + 1 = d by omega] using O.bridge_out (d - 1)
        exact (twin_range21 O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1)) hw_out (m - 1) (by omega)).1.trans hbr
      have hall_tail : ∀ u ≤ m - 1 - i₁, u < r' ∧ f 0 (i₁ + u) = f d u := by
        intro u
        induction u with
        | zero => intro _; exact ⟨by omega, by simpa only [Nat.add_zero] using hfi₁⟩
        | succ u ih =>
          intro hu
          obtain ⟨hu_lt, hfu⟩ := ih (by omega)
          have hmem_nxt : f 0 (i₁ + (u + 1)) ∈ B d := by
            by_contra hnotd
            have hy_not : ∀ s, 1 ≤ s → s ≤ d → f 0 (i₁ + (u + 1)) ∉ B s := by
              intro s hs1 hsd
              by_cases hsd' : s = d
              · rw [hsd']; exact hnotd
              · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 (by omega))
            have harc_d : E (f d u) (f 0 (i₁ + (u + 1))) = true := by
              rw [← hfu]
              exact ((O.chain 0).edge (i₁ + u) (by rw [O.B_card 0]; omega)
                (i₁ + (u + 1)) (by rw [O.B_card 0]; omega)).mpr (by omega)
            have harc_1 : E (f 1 u) (f 0 (i₁ + (u + 1))) = true :=
              (twin_range21 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d) hy_not u (by omega)).1.trans harc_d
            have hret_1 : E (f d r') (f 1 0) = true := by
              have hbr : E (f d r') (f (d - 1) 0) = true := by
                have h := O.bridge_in (d - 1)
                simpa only [show d - 1 + 1 = d by omega, show r (d - 1) + 1 - 1 = r' by omega] using h
              exact (twin_range21 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
                (fun s hs1 hs2 => hw_out s (by omega) hs2) 0 (by omega)).2.trans hbr
            have w1 : Walk E V (f 0 (i₁ + (u + 1))) (f 0 (m - 1)) (m - 1 - (i₁ + (u + 1))) :=
              O.block_walk 0 (by omega) (by omega)
            have w2 : Walk E V (f 1 0) (f 1 u) u := by
              simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le u) (by omega)
            have cyc : Walk E V (f 0 (i₁ + (u + 1))) (f 0 (i₁ + (u + 1)))
                (((m - 1 - (i₁ + (u + 1)) + 1) + 1) + (u + 1)) :=
              ((w1.snoc (O.f_mem_V d (by omega)) hex_0).snoc (O.f_mem_V 1 (by omega)) hret_1).append
                (w2.snoc (O.f_mem_V 0 (by omega)) harc_1)
            exact O.free (f 0 (i₁ + (u + 1))) _ (by omega) (by omega) cyc
          obtain ⟨idx, hidx, hidxEq⟩ := (O.chain d).index hmem_nxt
          rw [O.B_card d] at hidx
          have harc : E (f d u) (f d idx) = true := by
            rw [hidxEq, ← hfu]
            exact ((O.chain 0).edge (i₁ + u) (by rw [O.B_card 0]; omega)
              (i₁ + (u + 1)) (by rw [O.B_card 0]; omega)).mpr (by omega)
          have hstep := ((O.chain d).edge u (by rw [O.B_card d]; omega) idx (by rw [O.B_card d]; exact hidx)).mp harc
          have hlt_r' : u + 1 < r' := by
            by_contra hge
            have hu1 : u + 1 = r' := by omega
            exact hw_ex_not0 (by rw [← hu1, ← hstep, hidxEq]; exact O.f_mem 0 (by omega))
          exact ⟨hlt_r', hidxEq.symm.trans (congrArg (f d) hstep)⟩
      have hfm1_eq := (hall_tail (m - 1 - i₁) le_rfl).2
      rw [Nat.add_sub_cancel' (by omega : i₁ ≤ m - 1)] at hfm1_eq
      have harc_ex : E (f d (m - 1 - i₁)) (f d r') = true := hfm1_eq ▸ hex_0
      have hstep_r' := ((O.chain d).edge (m - 1 - i₁) (by rw [O.B_card d]; omega)
        r' (by rw [O.B_card d]; omega)).mp harc_ex
      have hminus : 1 ≤ r' ∧ ∀ u < r', f 0 (m - r' + u) = f d u := by
        refine ⟨by omega, fun u hu => ?_⟩
        have h := (hall_tail u (by omega)).2
        simpa only [show i₁ = m - r' by omega] using h
      exact O.k1_d3_no_both21 hd3 hmin hplus hminus
  have hf0_notd : ∀ i, m - 1 - r' ≤ i → i < m → f 0 i ∉ B d := by
    intro i hi1 hi2 hmem
    obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
    rw [O.B_card d] at hj
    by_cases hjr : j ≤ r'
    · exact hfd_not0 j hjr (by rw [hfj]; exact O.f_mem 0 hi2)
    · have heq := hplus.2 (j - (r' + 1)) (by omega)
      rw [show r' + 1 + (j - (r' + 1)) = j by omega] at heq
      have := O.f_inj 0 (by omega) hi2 (heq.trans hfj)
      omega
  have hr_le : ∀ s < d, r s ≤ r' := by
    intro s hs
    by_cases hsd : s = d - 1
    · rw [hsd]
    · by_contra! hgt
      have hrs_b := O.r_bound s
      have hbr_s : E (f s (m - 1)) (f (s + 1) (r s)) = true := O.bridge_out s
      have hout1 : ∀ u, 0 ≤ u → u ≤ s → f (s + 1) (r s) ∉ B u := fun u _ hu =>
        disjoint_left.mp (hdisj_lt u (s + 1) (by omega) (by omega)).symm (O.f_mem (s + 1) (by omega))
      have harc0 : E (f 0 (m - 1)) (f (s + 1) (r s)) = true :=
        (twin_range21 O (O.f_mem_V (s + 1) (by omega)) (Nat.zero_le s) hout1 (m - 1) (by omega)).1.trans hbr_s
      have hout2 : ∀ u, s + 1 ≤ u → u ≤ d → f 0 (m - 1) ∉ B u := by
        intro u hu1 hu2
        by_cases hud : u = d
        · rw [hud]; exact hf0_notd (m - 1) (by omega) (by omega)
        · exact disjoint_left.mp (hdisj_lt 0 u (by omega) (by omega)) (O.f_mem 0 (by omega))
      have harc_d : E (f 0 (m - 1)) (f d (r s)) = true :=
        ((twin_range21 O (O.f_mem_V 0 (by omega)) (by omega : s + 1 ≤ d) hout2 (r s) (by omega)).2).symm.trans harc0
      have heq := hplus.2 (r s - (r' + 1)) (by omega)
      rw [show r' + 1 + (r s - (r' + 1)) = r s by omega] at heq
      rw [← heq] at harc_d
      have := ((O.chain 0).edge (m - 1) (by rw [O.B_card 0]; omega)
        (r s - (r' + 1)) (by rw [O.B_card 0]; omega)).mp harc_d
      omega
  have hr_eq_pos : ∀ s, 1 ≤ s → s < d → r s = r' := by
    intro s hs1 hsd
    by_cases hlast : s = d - 1
    · rw [hlast]
    · have hrs_le := hr_le s hsd
      have hrs_b := O.r_bound s
      have hbr_s : E (f (s + 1) (r s)) (f s 0) = true := by
        have h := O.bridge_in s; simpa only [show r s + 1 - 1 = r s by omega] using h
      have hout1 : ∀ u, s + 1 ≤ u → u ≤ d → f s 0 ∉ B u := fun u hu1 hu2 =>
        disjoint_left.mp (hdisj_lt s u (by omega) (by omega)) (O.f_mem s (by omega))
      have harc_d : E (f d (r s)) (f s 0) = true :=
        ((twin_range21 O (O.f_mem_V s (by omega)) (by omega : s + 1 ≤ d) hout1 (r s) (by omega)).1).symm.trans hbr_s
      have hout2 : ∀ u, 0 ≤ u → u ≤ s → f d (r s) ∉ B u := by
        intro u _ hu
        by_cases hu0 : u = 0
        · rw [hu0]; exact hfd_not0 (r s) hrs_le
        · exact disjoint_left.mp (hdisj_lt u d (by omega) (by omega)).symm (O.f_mem d (by omega))
      have harc_0 : E (f d (r s)) (f 0 0) = true :=
        (twin_range21 O (O.f_mem_V d (by omega)) (Nat.zero_le s) hout2 0 (by omega)).2.trans harc_d
      have h00 : f 0 0 = f d (r' + 1) := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
      rw [h00] at harc_0
      have := ((O.chain d).edge (r s) (by rw [O.B_card d]; omega)
        (r' + 1) (by rw [O.B_card d]; exact hplus.1)).mp harc_0
      omega
  have hr0_eq : r 0 = r' := by
    have hr0_le := hr_le 0 (by omega)
    have hr0b := O.r_bound 0
    have hbr0 : E (f 1 (r 0)) (f 0 0) = true := by
      have h := O.bridge_in 0; simpa only [show r 0 + 1 - 1 = r 0 by omega] using h
    have hf00_out : ∀ u, 1 ≤ u → u ≤ d - 1 → f 0 0 ∉ B u := fun u hu1 hu2 =>
      disjoint_left.mp (hdisj_lt 0 u (by omega) (by omega)) (O.f_mem 0 (by omega))
    have h1 : E (f (d - 1) (r 0)) (f 0 0) = true :=
      ((twin_range21 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d - 1) hf00_out (r 0) (by omega)).1).symm.trans hbr0
    have hdm1_not0 : f (d - 1) (r 0) ∉ B 0 :=
      disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
    have hdm1_not1 : f (d - 1) (r 0) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
    have h2 : E (f (d - 1) (r 0)) (f 1 0) = true :=
      ((O.twin 0 _ (O.f_mem_V (d - 1) (by omega)) hdm1_not0 hdm1_not1 0 (by omega)).2).symm.trans h1
    have hf10_notdm1 : f 1 0 ∉ B (d - 1) :=
      disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)) (O.f_mem 1 (by omega))
    have hf10_notd : f 1 0 ∉ B d :=
      disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
    have h3 : E (f d (r 0)) (f 1 0) = true := by
      have ht := O.twin (d - 1) _ (O.f_mem_V 1 (by omega)) hf10_notdm1
        (by simpa only [show d - 1 + 1 = d by omega] using hf10_notd) (r 0) (by omega)
      rw [show d - 1 + 1 = d by omega] at ht
      exact ht.1.symm.trans h2
    have hfd_not0' : f d (r 0) ∉ B 0 := hfd_not0 (r 0) hr0_le
    have hfd_not1 : f d (r 0) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)).symm (O.f_mem d (by omega))
    have h4 : E (f d (r 0)) (f 0 0) = true :=
      (O.twin 0 _ (O.f_mem_V d (by omega)) hfd_not0' hfd_not1 0 (by omega)).2.trans h3
    have h00 : f 0 0 = f d (r' + 1) := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
    rw [h00] at h4
    have := ((O.chain d).edge (r 0) (by rw [O.B_card d]; omega)
      (r' + 1) (by rw [O.B_card d]; exact hplus.1)).mp h4
    omega
  refine ⟨hfd_not0, hf0_notd, fun s hs => ?_⟩
  by_cases hs0 : s = 0
  · rw [hs0]; exact hr0_eq
  · exact hr_eq_pos s (by omega) hs

/-- Dual Constant-`r` Master Lemma (Case `-`, ALL `q ≥ 2`, even or odd). -/
private theorem k1_d3_minus_const_r21 (O : IsoOrbit q P m 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hneq : B d ≠ B 0)
    (hminus : 1 ≤ r (d - 1) ∧ ∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u) :
    (∀ j, r (d - 1) ≤ j → j < m → f d j ∉ B 0) ∧
    (∀ i < m - r (d - 1), f 0 i ∉ B d) ∧
    (∀ s < d, r s = r (d - 1)) := by
  have hq := O.hq
  have hsum := O.hsum
  let r' := r (d - 1)
  change 1 ≤ r' ∧ ∀ u < r', f 0 (m - r' + u) = f d u at hminus
  have hr'b := O.r_bound (d - 1)
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hfd_not0 : ∀ j, r' ≤ j → j < m → f d j ∉ B 0 := by
    intro j hj1 hj2 hmem
    by_cases hjeq : j = r'
    · rw [hjeq] at hmem
      have hI : f d r' ∈ I (d - 1) := by
        have h := O.I_subinterval (d - 1) 0 (by omega)
        simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
      exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨f d r', mem_inter.mpr ⟨hI, hmem⟩⟩)
    · have hfdm : f d (m - 1) ∈ B 0 :=
        O.minimal_d3_suffix_of_ge_r hd3 hmin hj1 hj2 hmem (m - 1) (by omega) (by omega)
      obtain ⟨i₂, hi₂, hfi₂⟩ := (O.chain 0).index hfdm
      rw [O.B_card 0] at hi₂
      have hi2_lt : i₂ < m - r' := by
        by_contra! hge
        have heq := hminus.2 (i₂ - (m - r')) (by omega)
        rw [show m - r' + (i₂ - (m - r')) = i₂ by omega] at heq
        have := O.f_inj d (by omega) (by omega) (heq.symm.trans hfi₂)
        omega
      have hw_ret_I : f d r' ∈ I (d - 1) := by
        have h := O.I_subinterval (d - 1) 0 (by omega)
        simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
      have hw_ret_not0 : f d r' ∉ B 0 := fun h0 =>
        hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨f d r', mem_inter.mpr ⟨hw_ret_I, h0⟩⟩)
      have hw_out : ∀ s, 0 ≤ s → s ≤ d - 1 → f d r' ∉ B s := by
        intro s _ hs
        by_cases hs0 : s = 0
        · rw [hs0]; exact hw_ret_not0
        · exact disjoint_right.mp (hdisj_lt s d (by omega) (by omega)) (O.f_mem d (by omega))
      have hret_0 : E (f d r') (f 0 0) = true := by
        have hbr : E (f d r') (f (d - 1) 0) = true := by
          have h := O.bridge_in (d - 1)
          simpa only [show d - 1 + 1 = d by omega, show r (d - 1) + 1 - 1 = r' by omega] using h
        exact (twin_range21 O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1)) hw_out 0 (by omega)).2.trans hbr
      have hall_head : ∀ u ≤ i₂, r' < m - 1 - u ∧ f 0 (i₂ - u) = f d (m - 1 - u) := by
        intro u
        induction u with
        | zero => intro _; exact ⟨by omega, by simpa only [Nat.sub_zero] using hfi₂⟩
        | succ u ih =>
          intro hu
          obtain ⟨hu_gt, hfu⟩ := ih (by omega)
          have hmem_prev : f 0 (i₂ - (u + 1)) ∈ B d := by
            by_contra hnotd
            have hy_not : ∀ s, 1 ≤ s → s ≤ d → f 0 (i₂ - (u + 1)) ∉ B s := by
              intro s hs1 hsd
              by_cases hsd' : s = d
              · rw [hsd']; exact hnotd
              · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 (by omega))
            have harc_d : E (f 0 (i₂ - (u + 1))) (f d (m - 1 - u)) = true := by
              rw [← hfu]
              exact ((O.chain 0).edge (i₂ - (u + 1)) (by rw [O.B_card 0]; omega)
                (i₂ - u) (by rw [O.B_card 0]; omega)).mpr (by omega)
            have harc_1 : E (f 0 (i₂ - (u + 1))) (f 1 (m - 1 - u)) = true :=
              (twin_range21 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d) hy_not (m - 1 - u) (by omega)).2.trans harc_d
            have hex_1 : E (f 1 (m - 1)) (f d r') = true := by
              have hbr : E (f (d - 1) (m - 1)) (f d r') = true := by
                simpa only [show d - 1 + 1 = d by omega] using O.bridge_out (d - 1)
              exact (twin_range21 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
                (fun s hs1 hs2 => hw_out s (by omega) hs2) (m - 1) (by omega)).1.trans hbr
            have w1 : Walk E V (f 0 0) (f 0 (i₂ - (u + 1))) (i₂ - (u + 1)) := by
              simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (i₂ - (u + 1))) (by omega)
            have w2 : Walk E V (f 1 (m - 1 - u)) (f 1 (m - 1)) u := by
              simpa only [show m - 1 - (m - 1 - u) = u by omega] using
                O.block_walk 1 (a := m - 1 - u) (b := m - 1) (by omega) (by omega)
            have cyc : Walk E V (f 0 0) (f 0 0) (((i₂ - (u + 1) + 1) + (u + 1)) + 1) :=
              ((w1.snoc (O.f_mem_V 1 (by omega)) harc_1).append
                (w2.snoc (O.f_mem_V d (by omega)) hex_1)).snoc (O.f_mem_V 0 (by omega)) hret_0
            exact O.free (f 0 0) _ (by omega) (by omega) cyc
          obtain ⟨idx, hidx, hidxEq⟩ := (O.chain d).index hmem_prev
          rw [O.B_card d] at hidx
          have harc : E (f d idx) (f d (m - 1 - u)) = true := by
            rw [hidxEq, ← hfu]
            exact ((O.chain 0).edge (i₂ - (u + 1)) (by rw [O.B_card 0]; omega)
              (i₂ - u) (by rw [O.B_card 0]; omega)).mpr (by omega)
          have hstep := ((O.chain d).edge idx (by rw [O.B_card d]; exact hidx)
            (m - 1 - u) (by rw [O.B_card d]; omega)).mp harc
          have hidx_val : idx = m - 1 - (u + 1) := by omega
          have hgt_r' : r' < m - 1 - (u + 1) := by
            by_contra hle
            have hu1 : m - 1 - (u + 1) = r' := by omega
            exact hw_ret_not0 (by rw [← hu1, ← hidx_val, hidxEq]; exact O.f_mem 0 (by omega))
          exact ⟨hgt_r', hidxEq.symm.trans (congrArg (f d) hidx_val)⟩
      have hf00_eq := (hall_head i₂ le_rfl).2
      rw [Nat.sub_self] at hf00_eq
      have harc_ret : E (f d r') (f d (m - 1 - i₂)) = true := hf00_eq ▸ hret_0
      have hstep_r' := ((O.chain d).edge r' (by rw [O.B_card d]; omega)
        (m - 1 - i₂) (by rw [O.B_card d]; omega)).mp harc_ret
      have hplus : r' + 1 < m ∧ ∀ u < m - (r' + 1), f 0 u = f d (r' + 1 + u) := by
        refine ⟨by omega, fun u hu => ?_⟩
        have h := (hall_head (i₂ - u) (Nat.sub_le i₂ u)).2
        simpa only [show i₂ - (i₂ - u) = u by omega,
          show m - 1 - (i₂ - u) = r' + 1 + u by omega] using h
      exact O.k1_d3_no_both21 hd3 hmin hplus hminus
  have hf0_notd : ∀ i < m - r', f 0 i ∉ B d := by
    intro i hi hmem
    obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
    rw [O.B_card d] at hj
    by_cases hjr : r' ≤ j
    · exact hfd_not0 j hjr hj (by rw [hfj]; exact O.f_mem 0 (by omega))
    · have heq := hminus.2 j (by omega)
      have := O.f_inj 0 (by omega) (by omega) (heq.trans hfj)
      omega
  have hr_ge : ∀ s < d, r' ≤ r s := by
    intro s hs
    by_cases hsd : s = d - 1
    · rw [hsd]
    · by_contra! hlt
      have hrs_b := O.r_bound s
      have hbr_s : E (f (s + 1) (r s)) (f s 0) = true := by
        have h := O.bridge_in s; simpa only [show r s + 1 - 1 = r s by omega] using h
      have hout1 : ∀ u, 0 ≤ u → u ≤ s → f (s + 1) (r s) ∉ B u := fun u _ hu =>
        disjoint_left.mp (hdisj_lt u (s + 1) (by omega) (by omega)).symm (O.f_mem (s + 1) (by omega))
      have harc0 : E (f (s + 1) (r s)) (f 0 0) = true :=
        (twin_range21 O (O.f_mem_V (s + 1) (by omega)) (Nat.zero_le s) hout1 0 (by omega)).2.trans hbr_s
      have hout2 : ∀ u, s + 1 ≤ u → u ≤ d → f 0 0 ∉ B u := by
        intro u hu1 hu2
        by_cases hud : u = d
        · rw [hud]; exact hf0_notd 0 (by omega)
        · exact disjoint_left.mp (hdisj_lt 0 u (by omega) (by omega)) (O.f_mem 0 (by omega))
      have harc_d : E (f d (r s)) (f 0 0) = true :=
        ((twin_range21 O (O.f_mem_V 0 (by omega)) (by omega : s + 1 ≤ d) hout2 (r s) (by omega)).1).symm.trans harc0
      have heq := hminus.2 (r s) hlt
      rw [← heq] at harc_d
      have := ((O.chain 0).edge (m - r' + r s) (by rw [O.B_card 0]; omega)
        0 (by rw [O.B_card 0]; omega)).mp harc_d
      omega
  have hr_eq_pos : ∀ s, 1 ≤ s → s < d → r s = r' := by
    intro s hs1 hsd
    by_cases hlast : s = d - 1
    · rw [hlast]
    · have hrs_ge := hr_ge s hsd
      have hrs_b := O.r_bound s
      have hbr_s : E (f s (m - 1)) (f (s + 1) (r s)) = true := O.bridge_out s
      have hout1 : ∀ u, s + 1 ≤ u → u ≤ d → f s (m - 1) ∉ B u := fun u hu1 hu2 =>
        disjoint_left.mp (hdisj_lt s u (by omega) (by omega)) (O.f_mem s (by omega))
      have harc_d : E (f s (m - 1)) (f d (r s)) = true :=
        ((twin_range21 O (O.f_mem_V s (by omega)) (by omega : s + 1 ≤ d) hout1 (r s) (by omega)).2).symm.trans hbr_s
      have hout2 : ∀ u, 0 ≤ u → u ≤ s → f d (r s) ∉ B u := by
        intro u _ hu
        by_cases hu0 : u = 0
        · rw [hu0]; exact hfd_not0 (r s) hrs_ge (by omega)
        · exact disjoint_left.mp (hdisj_lt u d (by omega) (by omega)).symm (O.f_mem d (by omega))
      have harc_0 : E (f 0 (m - 1)) (f d (r s)) = true :=
        (twin_range21 O (O.f_mem_V d (by omega)) (Nat.zero_le s) hout2 (m - 1) (by omega)).1.trans harc_d
      have hfm1 : f 0 (m - 1) = f d (r' - 1) := by
        simpa only [show m - r' + (r' - 1) = m - 1 by omega] using hminus.2 (r' - 1) (by omega)
      rw [hfm1] at harc_0
      have := ((O.chain d).edge (r' - 1) (by rw [O.B_card d]; omega)
        (r s) (by rw [O.B_card d]; omega)).mp harc_0
      omega
  have hr0_eq : r 0 = r' := by
    have hr0_ge := hr_ge 0 (by omega)
    have hr0b := O.r_bound 0
    have hbr0 : E (f 0 (m - 1)) (f 1 (r 0)) = true := O.bridge_out 0
    have hfm1_out : ∀ u, 1 ≤ u → u ≤ d - 1 → f 0 (m - 1) ∉ B u := fun u hu1 hu2 =>
      disjoint_left.mp (hdisj_lt 0 u (by omega) (by omega)) (O.f_mem 0 (by omega))
    have h1 : E (f 0 (m - 1)) (f (d - 1) (r 0)) = true :=
      ((twin_range21 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d - 1) hfm1_out (r 0) (by omega)).2).symm.trans hbr0
    have hdm1_not0 : f (d - 1) (r 0) ∉ B 0 :=
      disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
    have hdm1_not1 : f (d - 1) (r 0) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
    have h2 : E (f 1 (m - 1)) (f (d - 1) (r 0)) = true :=
      ((O.twin 0 _ (O.f_mem_V (d - 1) (by omega)) hdm1_not0 hdm1_not1 (m - 1) (by omega)).1).symm.trans h1
    have hf1m_notdm1 : f 1 (m - 1) ∉ B (d - 1) :=
      disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)) (O.f_mem 1 (by omega))
    have hf1m_notd : f 1 (m - 1) ∉ B d :=
      disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
    have h3 : E (f 1 (m - 1)) (f d (r 0)) = true := by
      have ht := O.twin (d - 1) _ (O.f_mem_V 1 (by omega)) hf1m_notdm1
        (by simpa only [show d - 1 + 1 = d by omega] using hf1m_notd) (r 0) (by omega)
      rw [show d - 1 + 1 = d by omega] at ht
      exact ht.2.symm.trans h2
    have hfd_not0' : f d (r 0) ∉ B 0 := hfd_not0 (r 0) hr0_ge (by omega)
    have hfd_not1 : f d (r 0) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)).symm (O.f_mem d (by omega))
    have h4 : E (f 0 (m - 1)) (f d (r 0)) = true :=
      (O.twin 0 _ (O.f_mem_V d (by omega)) hfd_not0' hfd_not1 (m - 1) (by omega)).1.trans h3
    have hfm1 : f 0 (m - 1) = f d (r' - 1) := by
      simpa only [show m - r' + (r' - 1) = m - 1 by omega] using hminus.2 (r' - 1) (by omega)
    rw [hfm1] at h4
    have := ((O.chain d).edge (r' - 1) (by rw [O.B_card d]; omega)
      (r 0) (by rw [O.B_card d]; omega)).mp h4
    omega
  refine ⟨hfd_not0, hf0_notd, fun s hs => ?_⟩
  by_cases hs0 : s = 0
  · rw [hs0]; exact hr0_eq
  · exact hr_eq_pos s (by omega) hs

/-- **ALL-`q` (EVEN OR ODD!) NON-EQUAL NEXT RETURN BLOCK (CASE `+`):**
At `k = 1`, minimal return `d ≥ 3`, ANY proper Case `+` overlap (`B d ≠ B 0`) unconditionally
forces `B (d + 1) ≠ B 1` — ZERO `Even q` hypothesis! -/
theorem k1_d3_next_block_ne_plus (O : IsoOrbit q P m 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hneq : B d ≠ B 0)
    (hplus : r (d - 1) + 1 < m ∧ ∀ u < m - (r (d - 1) + 1), f 0 u = f d (r (d - 1) + 1 + u)) :
    B (d + 1) ≠ B 1 := by
  intro hBd1
  have hq := O.hq
  have hsum := O.hsum
  let r' := r (d - 1)
  change r' + 1 < m ∧ ∀ u < m - (r' + 1), f 0 u = f d (r' + 1 + u) at hplus
  obtain ⟨hfd_not0, _, hr_const⟩ := O.k1_d3_plus_const_r21 hd3 hmin hneq hplus
  have hr0 : r 0 = r' := hr_const 0 (by omega)
  have hf_eq : ∀ i < m, f (d + 1) i = f 1 i := fun i hi =>
    chain_unique (O.chain (d + 1)) (hBd1.symm ▸ O.chain 1) i (by rw [O.B_card (d + 1)]; exact hi)
  let O1 := shiftBy21 O 1
  have hdisj1 : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B (s + 1)) (B (t + 1)) := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · simpa only [show s + 1 + (t - s) = t + 1 by omega] using hmin (s + 1) (t - s) (by omega) (by omega)
    · have h := hmin (t + 1) (s - t) (by omega) (by omega)
      rw [show t + 1 + (s - t) = s + 1 by omega] at h
      exact h.symm
  have hmid := (O1.minimal_return_eq_even_q_false hd3 (by simpa only [Nat.zero_add] using hBd1) hdisj1).1
  rw [show d - 1 + 1 = d by omega] at hmid
  have hrdb := O.r_bound d
  by_cases hle : r d ≤ r'
  · -- Cycle: f 0 0 →* f 0 (m - 2 - r') (= f d (m - 1)) → f 1 (r d) →* f 1 r' → f 0 0, len m - r d ≤ q!
    have hm2_eq : f 0 (m - 2 - r') = f d (m - 1) := by
      simpa only [show r' + 1 + (m - 2 - r') = m - 1 by omega] using hplus.2 (m - 2 - r') (by omega)
    have harc_out : E (f 0 (m - 2 - r')) (f 1 (r d)) = true := by
      rw [hm2_eq, ← hf_eq (r d) (by omega)]
      exact O.bridge_out d
    have hbr0 : E (f 1 r') (f 0 0) = true := by
      have h := O.bridge_in 0; simpa only [hr0, show r' + 1 - 1 = r' by omega] using h
    have w1 : Walk E V (f 0 0) (f 0 (m - 2 - r')) (m - 2 - r') := by
      simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (m - 2 - r')) (by omega)
    have w2 : Walk E V (f 1 (r d)) (f 1 r') (r' - r d) := O.block_walk 1 hle (by omega)
    have cyc : Walk E V (f 0 0) (f 0 0) ((m - 2 - r' + 1) + (r' - r d + 1)) :=
      (w1.snoc (O.f_mem_V 1 (by omega)) harc_out).append (w2.snoc (O.f_mem_V 0 (by omega)) hbr0)
    exact O.free (f 0 0) _ (by omega) (by omega) cyc
  · -- r' < r d: since 2 * r d + 1 = m, r d < m - 1 - r', so twin 0 + Chain (B d) kills!
    have hbr_in : E (f 1 (r d)) (f d 0) = true := by
      rw [← hf_eq (r d) (by omega)]
      have h := O.bridge_in d; simpa only [show r d + 1 - 1 = r d by omega] using h
    have hfd0_not0 : f d 0 ∉ B 0 := hfd_not0 0 (Nat.zero_le _)
    have hfd0_not1 : f d 0 ∉ B 1 := by
      have hdisj := hmin 1 (d - 1) (by omega) (by omega)
      rw [show 1 + (d - 1) = d by omega] at hdisj
      exact disjoint_left.mp hdisj.symm (O.f_mem d (by omega))
    have harc0 : E (f 0 (r d)) (f d 0) = true :=
      (O.twin 0 _ (O.f_mem_V d (by omega)) hfd0_not0 hfd0_not1 (r d) (by omega)).1.trans hbr_in
    have heq := hplus.2 (r d) (by omega)
    rw [heq] at harc0
    have := ((O.chain d).edge (r' + 1 + r d) (by rw [O.B_card d]; omega)
      0 (by rw [O.B_card d]; omega)).mp harc0
    omega

/-- **ALL-`q` (EVEN OR ODD!) NON-EQUAL NEXT RETURN BLOCK (CASE `-`):**
Exact dual of `k1_d3_next_block_ne_plus`: ZERO `Even q` hypothesis! -/
theorem k1_d3_next_block_ne_minus (O : IsoOrbit q P m 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hneq : B d ≠ B 0)
    (hminus : 1 ≤ r (d - 1) ∧ ∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u) :
    B (d + 1) ≠ B 1 := by
  intro hBd1
  have hq := O.hq
  have hsum := O.hsum
  let r' := r (d - 1)
  change 1 ≤ r' ∧ ∀ u < r', f 0 (m - r' + u) = f d u at hminus
  have hr'b := O.r_bound (d - 1)
  obtain ⟨hfd_not0, _, hr_const⟩ := O.k1_d3_minus_const_r21 hd3 hmin hneq hminus
  have hr0 : r 0 = r' := hr_const 0 (by omega)
  have hf_eq : ∀ i < m, f (d + 1) i = f 1 i := fun i hi =>
    chain_unique (O.chain (d + 1)) (hBd1.symm ▸ O.chain 1) i (by rw [O.B_card (d + 1)]; exact hi)
  let O1 := shiftBy21 O 1
  have hdisj1 : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B (s + 1)) (B (t + 1)) := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · simpa only [show s + 1 + (t - s) = t + 1 by omega] using hmin (s + 1) (t - s) (by omega) (by omega)
    · have h := hmin (t + 1) (s - t) (by omega) (by omega)
      rw [show t + 1 + (s - t) = s + 1 by omega] at h
      exact h.symm
  have hmid := (O1.minimal_return_eq_even_q_false hd3 (by simpa only [Nat.zero_add] using hBd1) hdisj1).1
  rw [show d - 1 + 1 = d by omega] at hmid
  have hrdb := O.r_bound d
  by_cases hge : r' ≤ r d
  · -- Cycle: f 0 (m - r') →* f 0 (m - 1) → f 1 r' →* f 1 (r d) → f 0 (m - r'), len r d + 1 ≤ q!
    have hm0_eq : f 0 (m - r') = f d 0 := by simpa only [Nat.add_zero] using hminus.2 0 hminus.1
    have harc_in : E (f 1 (r d)) (f 0 (m - r')) = true := by
      rw [hm0_eq, ← hf_eq (r d) (by omega)]
      have h := O.bridge_in d; simpa only [show r d + 1 - 1 = r d by omega] using h
    have hbr0 : E (f 0 (m - 1)) (f 1 r') = true := by simpa only [hr0] using O.bridge_out 0
    have w1 : Walk E V (f 0 (m - r')) (f 0 (m - 1)) (m - 1 - (m - r')) := O.block_walk 0 (by omega) (by omega)
    have w2 : Walk E V (f 1 r') (f 1 (r d)) (r d - r') := O.block_walk 1 hge (by omega)
    have cyc : Walk E V (f 0 (m - r')) (f 0 (m - r')) ((m - 1 - (m - r') + 1) + (r d - r' + 1)) :=
      (w1.snoc (O.f_mem_V 1 (by omega)) hbr0).append (w2.snoc (O.f_mem_V 0 (by omega)) harc_in)
    exact O.free (f 0 (m - r')) _ (by omega) (by omega) cyc
  · -- r d < r': since 2 * r d + 1 = m, m - r' ≤ r d, so twin 0 + Chain (B d) kills!
    have hbr_out : E (f d (m - 1)) (f 1 (r d)) = true := by
      rw [← hf_eq (r d) (by omega)]; exact O.bridge_out d
    have hfdm_not0 : f d (m - 1) ∉ B 0 := hfd_not0 (m - 1) (by omega) (by omega)
    have hfdm_not1 : f d (m - 1) ∉ B 1 := by
      have hdisj := hmin 1 (d - 1) (by omega) (by omega)
      rw [show 1 + (d - 1) = d by omega] at hdisj
      exact disjoint_left.mp hdisj.symm (O.f_mem d (by omega))
    have harc0 : E (f d (m - 1)) (f 0 (r d)) = true :=
      (O.twin 0 _ (O.f_mem_V d (by omega)) hfdm_not0 hfdm_not1 (r d) (by omega)).2.trans hbr_out
    have heq := hminus.2 (r d - (m - r')) (by omega)
    rw [show m - r' + (r d - (m - r')) = r d by omega] at heq
    rw [heq] at harc0
    have := ((O.chain d).edge (m - 1) (by rw [O.B_card d]; omega)
      (r d - (m - r')) (by rw [O.B_card d]; omega)).mp harc0
    omega

/-- All-`q` (even OR odd!) step propagation for `k = 1`, minimal `d ≥ 3`, proper Case `+` overlap. -/
private theorem k1_d3_proper_step_plus (O : IsoOrbit q P m 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hneq : B d ≠ B 0)
    (hplus : r (d - 1) + 1 < m ∧ ∀ u < m - (r (d - 1) + 1), f 0 u = f d (r (d - 1) + 1 + u)) :
    r (d - 1) = 0 ∧ (∀ s < d, r s = 0) ∧ r d = 0 ∧
    f (d + 1) 0 = f 0 (m - 1) ∧ (∀ i < m - 1, f 1 i = f (d + 1) (i + 1)) ∧ B (d + 1) ≠ B 1 := by
  classical
  have hq := O.hq
  have hsum := O.hsum
  have hm2 : 2 ≤ m := by omega
  let r' := r (d - 1)
  change r' + 1 < m ∧ ∀ u < m - (r' + 1), f 0 u = f d (r' + 1 + u) at hplus
  have hrdb := O.r_bound d
  obtain ⟨hfd_not0, hf0_notd, hr_const⟩ := O.k1_d3_plus_const_r21 hd3 hmin hneq hplus
  have hBd1_ne : B (d + 1) ≠ B 1 := O.k1_d3_next_block_ne_plus hd3 hmin hneq hplus
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hwd_eq : f (d + 1) (r d) = f 0 (m - 1 - r') := by
    let wd := f (d + 1) (r d)
    have hwd_Id : wd ∈ I d := by simpa only [Nat.add_zero] using O.I_subinterval d 0 (by omega)
    have hwd_not1 : wd ∉ B 1 := by
      intro hmem
      let O1 := shiftBy21 O 1
      have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
        intro s Δ h1 h2
        simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
      have hI1 : (I (d - 1 + 1) ∩ B (0 + 1)).Nonempty :=
        ⟨wd, mem_inter.mpr ⟨by simpa only [show d - 1 + 1 = d by omega] using hwd_Id,
          by simpa only [Nat.zero_add] using hmem⟩⟩
      exact hBd1_ne (by simpa only [Nat.zero_add] using O1.minimal_d3_I_inter_eq_block hd3 hmin1 hI1)
    have hwd_B0 : wd ∈ B 0 := by
      by_contra hwd_not0
      have hout : ∀ s, 0 ≤ s → s ≤ d → wd ∉ B s := by
        intro s _ hs
        by_cases hs0 : s = 0
        · rw [hs0]; exact hwd_not0
        · by_cases hs1 : s = 1
          · rw [hs1]; exact hwd_not1
          · exact disjoint_left.mp (hdisj_lt s (d + 1) (by omega) (by omega)).symm (O.f_mem (d + 1) (by omega))
      have hbr_d : E wd (f d 0) = true := by
        have h := O.bridge_in d; simpa only [show r d + 1 - 1 = r d by omega] using h
      have h00_arc : E wd (f 0 0) = true :=
        (twin_range21 O (O.f_mem_V (d + 1) (by omega)) (Nat.zero_le d) hout 0 (by omega)).2.trans hbr_d
      have h00_eq : f 0 0 = f d (r' + 1) := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
      rw [h00_eq] at h00_arc
      have hsame := card_le_one.mp ((O.cycle d).heads _ (O.I_sub_C d hwd_Id)).le
        (f d (r' + 1)) (mem_outN.mpr ⟨O.f_mem_C d hplus.1, h00_arc⟩)
        (f d 0) (mem_outN.mpr ⟨O.f_mem_C d (by omega), hbr_d⟩)
      have := O.f_inj d hplus.1 (by omega) hsame
      omega
    obtain ⟨idx, hidx, hidxEq⟩ := (O.chain 0).index hwd_B0
    rw [O.B_card 0] at hidx
    have hi2_eq : f 0 (m - 2 - r') = f d (m - 1) := by
      simpa only [show r' + 1 + (m - 2 - r') = m - 1 by omega] using hplus.2 (m - 2 - r') (by omega)
    have harc : E (f 0 (m - 2 - r')) (f 0 idx) = true := by
      rw [hi2_eq, hidxEq]; exact O.bridge_out d
    have hstep := ((O.chain 0).edge (m - 2 - r') (by rw [O.B_card 0]; omega)
      idx (by rw [O.B_card 0]; exact hidx)).mp harc
    exact hidxEq.symm.trans (congrArg (f 0) (by omega : idx = m - 1 - r'))
  have hr'_0 : r' = 0 := by
    by_contra hr'_ne
    have hr'_pos : 1 ≤ r' := by omega
    let i₂ := m - 2 - r'
    by_cases hall : ∀ u ≤ r', r d + u < m ∧ f 0 (i₂ + 1 + u) = f (d + 1) (r d + u)
    · have hfm1_eq : f 0 (m - 1) = f (d + 1) (r d + r') := by
        have h := (hall r' le_rfl).2
        simpa only [show i₂ + 1 + r' = m - 1 by omega] using h
      have hrdr_lt : r d + r' < m := (hall r' le_rfl).1
      have hr0_eq : r 0 = r' := hr_const 0 (by omega)
      by_cases hz_in : f 1 r' ∈ B (d + 1)
      · obtain ⟨j, hj, hfj⟩ := (O.chain (d + 1)).index hz_in
        rw [O.B_card (d + 1)] at hj
        have harc : E (f (d + 1) (r d + r')) (f (d + 1) j) = true := by
          rw [hfj, ← hfm1_eq]
          have h := O.bridge_out 0; rwa [hr0_eq] at h
        have hjeq := ((O.chain (d + 1)).edge (r d + r') (by rw [O.B_card (d + 1)]; exact hrdr_lt)
          j (by rw [O.B_card (d + 1)]; exact hj)).mp harc
        let O1 := shiftBy21 O 1
        have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
          intro s Δ h1 h2
          simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
        have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
          ⟨f 1 r', mem_inter.mpr ⟨by rw [Nat.zero_add]; exact O.f_mem 1 (by omega), hz_in⟩⟩
        have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
        have hplus1 : r d + 1 < m ∧ ∀ u < m - (r d + 1), f 1 u = f (d + 1) (r d + 1 + u) := by
          rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
          · simpa only [show d - 1 + 1 = d by omega, Nat.zero_add] using h1
          · exfalso
            have hnot1 := (O1.k1_d3_minus_const_r21 hd3 hmin1 hneq1 h2).1 j
              (by rw [show d - 1 + 1 = d by omega]; omega) hj
            exact hnot1 (by rw [Nat.zero_add, hfj]; exact O.f_mem 1 (by omega))
        have h10_eq : f 1 0 = f (d + 1) (r d + 1) := by simpa only [Nat.add_zero] using hplus1.2 0 (by omega)
        have h0_eq : f 0 (i₂ + 2) = f (d + 1) (r d + 1) := by
          simpa only [show i₂ + 1 + 1 = i₂ + 2 by omega] using (hall 1 hr'_pos).2
        exact disjoint_left.mp (O.disjoint_adj 0) (O.f_mem 0 (i := i₂ + 2) (by omega))
          (by rw [h0_eq, ← h10_eq]; exact O.f_mem 1 (by omega))
      · have hz_notd : f 1 r' ∉ B d := disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
        have harc_d1 : E (f (d + 1) (r d + r')) (f 1 r') = true := by
          rw [← hfm1_eq]; have h := O.bridge_out 0; rwa [hr0_eq] at h
        have harc_d : E (f d (r d + r')) (f 1 r') = true :=
          (O.twin d _ (O.f_mem_V 1 (by omega)) hz_notd hz_in (r d + r') hrdr_lt).1.trans harc_d1
        by_cases hrd0 : r d = 0
        · rw [hrd0, Nat.zero_add] at harc_d
          have hI : f d r' ∈ I (d - 1) := by
            have h := O.I_subinterval (d - 1) 0 (by omega)
            simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
          have hout : ∀ s, 1 ≤ s → s ≤ d - 1 → f d r' ∉ B s := fun s hs1 hs2 =>
            disjoint_left.mp (hdisj_lt s d (by omega) (by omega)).symm (O.f_mem d (by omega))
          have harc_dm1 : E (f d r') (f (d - 1) r') = true :=
            ((twin_range21 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1) hout r' (by omega)).2).symm.trans harc_d
          have hbr_dm1 : E (f d r') (f (d - 1) 0) = true := by
            have h := O.bridge_in (d - 1)
            simpa only [show d - 1 + 1 = d by omega, show r (d - 1) + 1 - 1 = r' by omega] using h
          have hsame := card_le_one.mp ((O.cycle (d - 1)).heads _ (O.I_sub_C (d - 1) hI)).le
            (f (d - 1) r') (mem_outN.mpr ⟨O.f_mem_C (d - 1) (by omega), harc_dm1⟩)
            (f (d - 1) 0) (mem_outN.mpr ⟨O.f_mem_C (d - 1) (by omega), hbr_dm1⟩)
          have := O.f_inj (d - 1) (by omega) (by omega) hsame
          omega
        · have heq := hplus.2 (r d - 1) (by omega)
          rw [show r' + 1 + (r d - 1) = r d + r' by omega] at heq
          rw [← heq] at harc_d
          have hz_I0 : f 1 r' ∈ I 0 := by
            have h := O.I_subinterval 0 0 (by omega); simpa only [hr0_eq, Nat.add_zero] using h
          have hbr0 : E (f 0 (m - 1)) (f 1 r') = true := by simpa only [hr0_eq] using O.bridge_out 0
          have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hz_I0)).le
            (f 0 (r d - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), harc_d⟩)
            (f 0 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), hbr0⟩)
          have := O.f_inj 0 (by omega) (by omega) hsame
          omega
    · have hex_u : ∃ u < r', r d + u < m ∧ f 0 (i₂ + 1 + u) = f (d + 1) (r d + u) ∧
          f 0 (i₂ + 2 + u) ∉ B (d + 1) := by
        have find : ∀ n ≤ r', (r d + n < m ∧ f 0 (i₂ + 1 + n) = f (d + 1) (r d + n)) ∨
            ∃ u < n, r d + u < m ∧ f 0 (i₂ + 1 + u) = f (d + 1) (r d + u) ∧
              f 0 (i₂ + 2 + u) ∉ B (d + 1) := by
          intro n
          induction n with
          | zero => intro _; exact Or.inl ⟨by omega, by simpa only [Nat.add_zero, show i₂ + 1 = m - 1 - r' by omega] using hwd_eq.symm⟩
          | succ n ih =>
            intro hn
            rcases ih (by omega) with ⟨hrn_lt, hfn⟩ | ⟨u, hu, h1, h2, h3⟩
            · by_cases hmem : f 0 (i₂ + 2 + n) ∈ B (d + 1)
              · obtain ⟨j, hj, hfj⟩ := (O.chain (d + 1)).index hmem
                rw [O.B_card (d + 1)] at hj
                have harc : E (f (d + 1) (r d + n)) (f (d + 1) j) = true := by
                  rw [hfj, ← hfn]
                  exact ((O.chain 0).edge (i₂ + 1 + n) (by rw [O.B_card 0]; omega)
                    (i₂ + 2 + n) (by rw [O.B_card 0]; omega)).mpr (by omega)
                have hstep := ((O.chain (d + 1)).edge (r d + n) (by rw [O.B_card (d + 1)]; exact hrn_lt)
                  j (by rw [O.B_card (d + 1)]; exact hj)).mp harc
                exact Or.inl ⟨by omega, by
                  rw [show i₂ + 1 + (n + 1) = i₂ + 2 + n by omega, show r d + (n + 1) = j by omega]
                  exact hfj.symm⟩
              · exact Or.inr ⟨n, by omega, hrn_lt, hfn, hmem⟩
            · exact Or.inr ⟨u, by omega, h1, h2, h3⟩
        by_contra hnone
        apply hall
        intro u hu
        rcases find u hu with hok | ⟨u', hu', h1, h2, h3⟩
        · exact hok
        · exact (hnone ⟨u', by omega, h1, h2, h3⟩).elim
      obtain ⟨u, hu_lt, hrdu_lt, hfu, hx_notd1⟩ := hex_u
      have hx_notd : f 0 (i₂ + 2 + u) ∉ B d := hf0_notd (i₂ + 2 + u) (by omega) (by omega)
      have harc_d1 : E (f (d + 1) (r d + u)) (f 0 (i₂ + 2 + u)) = true := by
        rw [← hfu]
        exact ((O.chain 0).edge (i₂ + 1 + u) (by rw [O.B_card 0]; omega)
          (i₂ + 2 + u) (by rw [O.B_card 0]; omega)).mpr (by omega)
      have harc_d : E (f d (r d + u)) (f 0 (i₂ + 2 + u)) = true :=
        (O.twin d _ (O.f_mem_V 0 (by omega)) hx_notd hx_notd1 (r d + u) hrdu_lt).1.trans harc_d1
      by_cases hge : r' + 1 ≤ r d + u
      · have heq := hplus.2 (r d + u - (r' + 1)) (by omega)
        rw [show r' + 1 + (r d + u - (r' + 1)) = r d + u by omega] at heq
        rw [← heq] at harc_d
        have := ((O.chain 0).edge (r d + u - (r' + 1)) (by rw [O.B_card 0]; omega)
          (i₂ + 2 + u) (by rw [O.B_card 0]; omega)).mp harc_d
        omega
      · by_cases heq_r' : r d + u = r'
        · rw [heq_r'] at harc_d
          have hI : f d r' ∈ I (d - 1) := by
            have h := O.I_subinterval (d - 1) 0 (by omega)
            simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
          have hout : ∀ s, 0 ≤ s → s ≤ d - 1 → f d r' ∉ B s := by
            intro s _ hs
            by_cases hs0 : s = 0
            · rw [hs0]; exact hfd_not0 r' le_rfl
            · exact disjoint_left.mp (hdisj_lt s d (by omega) (by omega)).symm (O.f_mem d (by omega))
          have harc_dm1 : E (f d r') (f (d - 1) (i₂ + 2 + u)) = true :=
            ((twin_range21 O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1)) hout (i₂ + 2 + u) (by omega)).2).symm.trans harc_d
          have hbr_dm1 : E (f d r') (f (d - 1) 0) = true := by
            have h := O.bridge_in (d - 1)
            simpa only [show d - 1 + 1 = d by omega, show r (d - 1) + 1 - 1 = r' by omega] using h
          have hsame := card_le_one.mp ((O.cycle (d - 1)).heads _ (O.I_sub_C (d - 1) hI)).le
            (f (d - 1) (i₂ + 2 + u)) (mem_outN.mpr ⟨O.f_mem_C (d - 1) (by omega), harc_dm1⟩)
            (f (d - 1) 0) (mem_outN.mpr ⟨O.f_mem_C (d - 1) (by omega), hbr_dm1⟩)
          have := O.f_inj (d - 1) (by omega) (by omega) hsame
          omega
        · have hrdu_lt_r' : r d + u < r' := by omega
          have hdisj1_d1 : Disjoint (B 1) (B (d + 1)) := by
            apply disjoint_left.mpr
            intro v hv1 hvd1
            let O1 := shiftBy21 O 1
            have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
              intro s Δ h1 h2
              simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
            have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
              ⟨v, mem_inter.mpr ⟨by simpa only [Nat.zero_add] using hv1, hvd1⟩⟩
            have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
            rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
            · have hr_eq := (O1.k1_d3_plus_const_r21 hd3 hmin1 hneq1 h1).2.2 (d - 2) (by omega)
              rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_eq
              omega
            · have hr_eq := (O1.k1_d3_minus_const_r21 hd3 hmin1 hneq1 h2).2.2 (d - 2) (by omega)
              rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_eq
              omega
          let y := f (d + 1) (r d + u + 1)
          have hy_not0 : y ∉ B 0 := by
            intro hy0
            obtain ⟨j, hj, hfj⟩ := (O.chain 0).index hy0
            rw [O.B_card 0] at hj
            have harc : E (f 0 (i₂ + 1 + u)) (f 0 j) = true := by
              rw [hfu, hfj]
              exact ((O.chain (d + 1)).edge (r d + u) (by rw [O.B_card (d + 1)]; exact hrdu_lt)
                (r d + u + 1) (by rw [O.B_card (d + 1)]; omega)).mpr rfl
            have hstep := ((O.chain 0).edge (i₂ + 1 + u) (by rw [O.B_card 0]; omega)
              j (by rw [O.B_card 0]; exact hj)).mp harc
            exact hx_notd1 (by rw [show i₂ + 2 + u = j by omega, hfj]; exact O.f_mem (d + 1) (by omega))
          have hy_not1 : y ∉ B 1 := disjoint_left.mp hdisj1_d1.symm (O.f_mem (d + 1) (by omega))
          have harc_0y : E (f 0 (i₂ + 1 + u)) y = true := by
            rw [hfu]
            exact ((O.chain (d + 1)).edge (r d + u) (by rw [O.B_card (d + 1)]; exact hrdu_lt)
              (r d + u + 1) (by rw [O.B_card (d + 1)]; omega)).mpr rfl
          have harc_1y : E (f 1 (i₂ + 1 + u)) y = true :=
            ((O.twin 0 _ (O.f_mem_V (d + 1) (by omega)) hy_not0 hy_not1 (i₂ + 1 + u) (by omega)).1).symm.trans harc_0y
          have hf1_notd : f 1 (i₂ + 1 + u) ∉ B d :=
            disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
          have hf1_notd1 : f 1 (i₂ + 1 + u) ∉ B (d + 1) :=
            disjoint_left.mp hdisj1_d1 (O.f_mem 1 (by omega))
          have harc_1_fd : E (f 1 (i₂ + 1 + u)) (f d (r d + u + 1)) = true :=
            (O.twin d _ (O.f_mem_V 1 (by omega)) hf1_notd hf1_notd1 (r d + u + 1) (by omega)).2.trans harc_1y
          have hfd_not0' : f d (r d + u + 1) ∉ B 0 := hfd_not0 (r d + u + 1) (by omega)
          have hfd_not1 : f d (r d + u + 1) ∉ B 1 :=
            disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)).symm (O.f_mem d (by omega))
          have harc_0_fd : E (f 0 (i₂ + 1 + u)) (f d (r d + u + 1)) = true :=
            (O.twin 0 _ (O.f_mem_V d (by omega)) hfd_not0' hfd_not1 (i₂ + 1 + u) (by omega)).1.trans harc_1_fd
          have w1 : Walk E V (f 0 0) (f 0 (i₂ + 1 + u)) (i₂ + 1 + u) := by
            simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (i₂ + 1 + u)) (by omega)
          have h00_eq : f 0 0 = f d (r' + 1) := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
          have w2 : Walk E V (f d (r d + u + 1)) (f 0 0) (r' + 1 - (r d + u + 1)) := by
            simpa only [← h00_eq] using O.block_walk d (a := r d + u + 1) (b := r' + 1) (by omega) hplus.1
          have cyc : Walk E V (f 0 0) (f 0 0) ((i₂ + 1 + u + 1) + (r' + 1 - (r d + u + 1))) :=
            (w1.snoc (O.f_mem_V d (by omega)) harc_0_fd).append w2
          exact O.free (f 0 0) _ (by omega) (by omega) cyc
  have hr_all0 : ∀ s < d, r s = 0 := fun s hs => (hr_const s hs).trans hr'_0
  rw [hr'_0, Nat.sub_zero] at hwd_eq
  have hf10_B : f 1 0 ∈ B (d + 1) := by
    by_contra hf10_not
    have hf10_notd : f 1 0 ∉ B d := disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
    have hbr0 : E (f (d + 1) (r d)) (f 1 0) = true := by
      rw [hwd_eq]; have h := O.bridge_out 0; rwa [hr_all0 0 (by omega)] at h
    have harc_d : E (f d (r d)) (f 1 0) = true :=
      (O.twin d _ (O.f_mem_V 1 (by omega)) hf10_notd hf10_not (r d) (by omega)).1.trans hbr0
    by_cases hrd0 : r d = 0
    · rw [hrd0] at hwd_eq
      let y := f (d + 1) 1
      have hy_not0 : y ∉ B 0 := by
        intro hy0
        obtain ⟨j, hj, hfj⟩ := (O.chain 0).index hy0
        rw [O.B_card 0] at hj
        have harc : E (f 0 (m - 1)) (f 0 j) = true := by
          rw [← hwd_eq, hfj]
          exact ((O.chain (d + 1)).edge 0 (by rw [O.B_card (d + 1)]; omega)
            1 (by rw [O.B_card (d + 1)]; omega)).mpr rfl
        have := ((O.chain 0).edge (m - 1) (by rw [O.B_card 0]; omega) j (by rw [O.B_card 0]; exact hj)).mp harc
        omega
      have hy_not1 : y ∉ B 1 := by
        intro hy1
        let O1 := shiftBy21 O 1
        have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
          intro s Δ h1 h2
          simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
        have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
          ⟨y, mem_inter.mpr ⟨by simpa only [Nat.zero_add] using hy1, O.f_mem (d + 1) (by omega)⟩⟩
        have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
        rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
        · have h10 := h1.2 0 (by rw [show d - 1 + 1 = d by omega, hrd0]; omega)
          rw [show d - 1 + 1 = d by omega, hrd0, Nat.zero_add, Nat.add_zero] at h10
          exact hf10_not (by rw [h10]; exact O.f_mem (d + 1) (by omega))
        · have hpos := h2.1
          rw [show d - 1 + 1 = d by omega, hrd0] at hpos; omega
      have hy_out : ∀ s, 0 ≤ s → s ≤ d - 1 → y ∉ B s := by
        intro s _ hs
        by_cases hs0 : s = 0
        · rw [hs0]; exact hy_not0
        · by_cases hs1 : s = 1
          · rw [hs1]; exact hy_not1
          · exact disjoint_left.mp (hdisj_lt s (d + 1) (by omega) (by omega)).symm (O.f_mem (d + 1) (by omega))
      have harc_0y : E (f 0 (m - 1)) y = true := by
        rw [← hwd_eq]
        exact ((O.chain (d + 1)).edge 0 (by rw [O.B_card (d + 1)]; omega)
          1 (by rw [O.B_card (d + 1)]; omega)).mpr rfl
      have harc_dm1_y : E (f (d - 1) (m - 1)) y = true :=
        ((twin_range21 O (O.f_mem_V (d + 1) (by omega)) (Nat.zero_le (d - 1)) hy_out (m - 1) (by omega)).1).symm.trans harc_0y
      have hdm1_notd : f (d - 1) (m - 1) ∉ B d :=
        disjoint_left.mp (hdisj_lt (d - 1) d (by omega) (by omega)) (O.f_mem (d - 1) (by omega))
      have hdm1_notd1 : f (d - 1) (m - 1) ∉ B (d + 1) :=
        disjoint_left.mp (hdisj_lt (d - 1) (d + 1) (by omega) (by omega)) (O.f_mem (d - 1) (by omega))
      have harc_dm1_fd1 : E (f (d - 1) (m - 1)) (f d 1) = true :=
        (O.twin d _ (O.f_mem_V (d - 1) (by omega)) hdm1_notd hdm1_notd1 1 (by omega)).2.trans harc_dm1_y
      have h00_eq : f 0 0 = f d 1 := by
        simpa only [hr'_0, Nat.zero_add, Nat.add_zero] using hplus.2 0 (by omega)
      rw [← h00_eq] at harc_dm1_fd1
      have hdm1_not0 : f (d - 1) (m - 1) ∉ B 0 :=
        disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
      have hdm1_not1 : f (d - 1) (m - 1) ∉ B 1 :=
        disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
      have harc_dm1_10 : E (f (d - 1) (m - 1)) (f 1 0) = true :=
        ((O.twin 0 _ (O.f_mem_V (d - 1) (by omega)) hdm1_not0 hdm1_not1 0 (by omega)).2).symm.trans harc_dm1_fd1
      have hf10_notdm1 : f 1 0 ∉ B (d - 1) :=
        disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)) (O.f_mem 1 (by omega))
      have harc_d_10 : E (f d (m - 1)) (f 1 0) = true := by
        have ht := O.twin (d - 1) _ (O.f_mem_V 1 (by omega)) hf10_notdm1
          (by simpa only [show d - 1 + 1 = d by omega] using hf10_notd) (m - 1) (by omega)
        rw [show d - 1 + 1 = d by omega] at ht
        exact ht.1.symm.trans harc_dm1_10
      have hm2_eq : f 0 (m - 2) = f d (m - 1) := by
        simpa only [hr'_0, Nat.zero_add, show 1 + (m - 2) = m - 1 by omega] using hplus.2 (m - 2) (by omega)
      rw [← hm2_eq] at harc_d_10
      have hf10_I0 : f 1 0 ∈ I 0 := by
        have h := O.I_subinterval 0 0 (by omega); simpa only [hr_all0 0 (by omega), Nat.add_zero] using h
      have hbr0' : E (f 0 (m - 1)) (f 1 0) = true := by simpa only [hr_all0 0 (by omega)] using O.bridge_out 0
      have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hf10_I0)).le
        (f 0 (m - 2)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), harc_d_10⟩)
        (f 0 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
    · have heq := hplus.2 (r d - 1) (by omega)
      rw [hr'_0, Nat.zero_add, show 1 + (r d - 1) = r d by omega] at heq
      rw [← heq] at harc_d
      have hf10_I0 : f 1 0 ∈ I 0 := by
        have h := O.I_subinterval 0 0 (by omega); simpa only [hr_all0 0 (by omega), Nat.add_zero] using h
      have hbr0' : E (f 0 (m - 1)) (f 1 0) = true := by simpa only [hr_all0 0 (by omega)] using O.bridge_out 0
      have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hf10_I0)).le
        (f 0 (r d - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), harc_d⟩)
        (f 0 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
  obtain ⟨j10, hj10, hfj10⟩ := (O.chain (d + 1)).index hf10_B
  rw [O.B_card (d + 1)] at hj10
  have harc_wd_10 : E (f (d + 1) (r d)) (f (d + 1) j10) = true := by
    rw [hwd_eq, hfj10]; have h := O.bridge_out 0; rwa [hr_all0 0 (by omega)] at h
  have hj10_eq : j10 = r d + 1 :=
    ((O.chain (d + 1)).edge (r d) (by rw [O.B_card (d + 1)]; omega) j10 (by rw [O.B_card (d + 1)]; exact hj10)).mp harc_wd_10
  let O1 := shiftBy21 O 1
  have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
    intro s Δ h1 h2
    simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
  have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
    ⟨f 1 0, mem_inter.mpr ⟨by rw [Nat.zero_add]; exact O.f_mem 1 (by omega), hf10_B⟩⟩
  have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
  have hplus1 : r (d - 1 + 1) + 1 < m ∧
      ∀ u < m - (r (d - 1 + 1) + 1), f (0 + 1) u = f (d + 1) (r (d - 1 + 1) + 1 + u) := by
    rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
    · exact h1
    · exfalso
      have hnot1 := (O1.k1_d3_minus_const_r21 hd3 hmin1 hneq1 h2).1 j10
        (by rw [show d - 1 + 1 = d by omega]; omega) hj10
      exact hnot1 (by rw [Nat.zero_add, hfj10]; exact O.f_mem 1 (by omega))
  have hrd_eq : r d = 0 := by
    have hr_const1 := (O1.k1_d3_plus_const_r21 hd3 hmin1 hneq1 hplus1).2.2 (d - 2) (by omega)
    rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_const1
    exact hr_const1.symm.trans hr'_0
  rw [hrd_eq] at hwd_eq
  refine ⟨hr'_0, hr_all0, hrd_eq, hwd_eq, fun i hi => ?_, hBd1_ne⟩
  have h := hplus1.2 i (by rw [show d - 1 + 1 = d by omega, hrd_eq]; omega)
  simpa only [show d - 1 + 1 = d by omega, hrd_eq, Nat.zero_add, show 1 + i = i + 1 by omega] using h

/-- Dual all-`q` (even OR odd!) step propagation for `k = 1`, minimal `d ≥ 3`, proper Case `-` overlap. -/
private theorem k1_d3_proper_step_minus (O : IsoOrbit q P m 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hneq : B d ≠ B 0)
    (hminus : 1 ≤ r (d - 1) ∧ ∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u) :
    r (d - 1) = m - 1 ∧ (∀ s < d, r s = m - 1) ∧ r d = m - 1 ∧
    f (d + 1) (m - 1) = f 0 0 ∧ (∀ i < m - 1, f 1 (i + 1) = f (d + 1) i) ∧ B (d + 1) ≠ B 1 := by
  classical
  have hq := O.hq
  have hsum := O.hsum
  have hm2 : 2 ≤ m := by omega
  let r' := r (d - 1)
  change 1 ≤ r' ∧ ∀ u < r', f 0 (m - r' + u) = f d u at hminus
  have hr'b := O.r_bound (d - 1)
  have hrdb := O.r_bound d
  obtain ⟨hfd_not0, hf0_notd, hr_const⟩ := O.k1_d3_minus_const_r21 hd3 hmin hneq hminus
  have hBd1_ne : B (d + 1) ≠ B 1 := O.k1_d3_next_block_ne_minus hd3 hmin hneq hminus
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hwd_eq : f (d + 1) (r d) = f 0 (m - 1 - r') := by
    let wd := f (d + 1) (r d)
    have hwd_Id : wd ∈ I d := by simpa only [Nat.add_zero] using O.I_subinterval d 0 (by omega)
    have hwd_not1 : wd ∉ B 1 := by
      intro hmem
      let O1 := shiftBy21 O 1
      have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
        intro s Δ h1 h2
        simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
      have hI1 : (I (d - 1 + 1) ∩ B (0 + 1)).Nonempty :=
        ⟨wd, mem_inter.mpr ⟨by simpa only [show d - 1 + 1 = d by omega] using hwd_Id,
          by simpa only [Nat.zero_add] using hmem⟩⟩
      exact hBd1_ne (by simpa only [Nat.zero_add] using O1.minimal_d3_I_inter_eq_block hd3 hmin1 hI1)
    have hwd_B0 : wd ∈ B 0 := by
      by_contra hwd_not0
      have hout : ∀ s, 0 ≤ s → s ≤ d → wd ∉ B s := by
        intro s _ hs
        by_cases hs0 : s = 0
        · rw [hs0]; exact hwd_not0
        · by_cases hs1 : s = 1
          · rw [hs1]; exact hwd_not1
          · exact disjoint_left.mp (hdisj_lt s (d + 1) (by omega) (by omega)).symm (O.f_mem (d + 1) (by omega))
      have hm1_arc : E (f 0 (m - 1)) wd = true :=
        (twin_range21 O (O.f_mem_V (d + 1) (by omega)) (Nat.zero_le d) hout (m - 1) (by omega)).1.trans (O.bridge_out d)
      have hfm1_eq : f 0 (m - 1) = f d (r' - 1) := by
        simpa only [show m - r' + (r' - 1) = m - 1 by omega] using hminus.2 (r' - 1) (by omega)
      rw [hfm1_eq] at hm1_arc
      have hsame := card_le_one.mp ((O.cycle d).incoming _ (O.I_sub_C d hwd_Id)).le
        (f d (r' - 1)) (mem_inN.mpr ⟨O.f_mem_C d (by omega), hm1_arc⟩)
        (f d (m - 1)) (mem_inN.mpr ⟨O.f_mem_C d (by omega), O.bridge_out d⟩)
      have := O.f_inj d (by omega) (by omega) hsame
      omega
    obtain ⟨idx, hidx, hidxEq⟩ := (O.chain 0).index hwd_B0
    rw [O.B_card 0] at hidx
    have hi1_eq : f 0 (m - r') = f d 0 := by
      simpa only [Nat.add_zero] using hminus.2 0 hminus.1
    have harc : E (f 0 idx) (f 0 (m - r')) = true := by
      rw [hi1_eq, hidxEq]
      have h := O.bridge_in d; simpa only [show r d + 1 - 1 = r d by omega] using h
    have hstep := ((O.chain 0).edge idx (by rw [O.B_card 0]; exact hidx)
      (m - r') (by rw [O.B_card 0]; omega)).mp harc
    exact hidxEq.symm.trans (congrArg (f 0) (by omega : idx = m - 1 - r'))
  have hr'_m : r' = m - 1 := by
    by_contra hr'_ne
    have hr'_lt : r' + 1 < m := by omega
    let i₁ := m - r'
    by_cases hall : ∀ u ≤ i₁ - 1, u ≤ r d ∧ f 0 (i₁ - 1 - u) = f (d + 1) (r d - u)
    · have hf00_eq : f 0 0 = f (d + 1) (r d - (i₁ - 1)) := by
        have h := (hall (i₁ - 1) le_rfl).2
        simpa only [Nat.sub_self] using h
      have hle_rd : i₁ - 1 ≤ r d := (hall (i₁ - 1) le_rfl).1
      have hr0_eq : r 0 = r' := hr_const 0 (by omega)
      by_cases hz_in : f 1 r' ∈ B (d + 1)
      · obtain ⟨j, hj, hfj⟩ := (O.chain (d + 1)).index hz_in
        rw [O.B_card (d + 1)] at hj
        have harc : E (f (d + 1) j) (f (d + 1) (r d - (i₁ - 1))) = true := by
          rw [hfj, ← hf00_eq]
          have h := O.bridge_in 0; simpa only [hr0_eq, show r' + 1 - 1 = r' by omega] using h
        have hjeq := ((O.chain (d + 1)).edge j (by rw [O.B_card (d + 1)]; exact hj)
          (r d - (i₁ - 1)) (by rw [O.B_card (d + 1)]; omega)).mp harc
        let O1 := shiftBy21 O 1
        have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
          intro s Δ h1 h2
          simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
        have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
          ⟨f 1 r', mem_inter.mpr ⟨by rw [Nat.zero_add]; exact O.f_mem 1 (by omega), hz_in⟩⟩
        have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
        have hminus1 : 1 ≤ r d ∧ ∀ u < r d, f 1 (m - r d + u) = f (d + 1) u := by
          rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
          · exfalso
            have hnot1 := (O1.k1_d3_plus_const_r21 hd3 hmin1 hneq1 h1).1 j
              (by rw [show d - 1 + 1 = d by omega]; omega)
            exact hnot1 (by rw [Nat.zero_add, hfj]; exact O.f_mem 1 (by omega))
          · simpa only [show d - 1 + 1 = d by omega, Nat.zero_add] using h2
        have h1m_eq : f 1 (m - 1) = f (d + 1) (r d - 1) := by
          simpa only [show m - r d + (r d - 1) = m - 1 by omega] using hminus1.2 (r d - 1) (by omega)
        have h0_eq : f 0 (i₁ - 2) = f (d + 1) (r d - 1) := by
          simpa only [show i₁ - 1 - 1 = i₁ - 2 by omega] using (hall 1 (by omega)).2
        exact disjoint_left.mp (O.disjoint_adj 0) (O.f_mem 0 (i := i₁ - 2) (by omega))
          (by rw [h0_eq, ← h1m_eq]; exact O.f_mem 1 (by omega))
      · have hz_notd : f 1 r' ∉ B d := disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
        have harc_d1 : E (f 1 r') (f (d + 1) (r d - (i₁ - 1))) = true := by
          rw [← hf00_eq]; have h := O.bridge_in 0; simpa only [hr0_eq, show r' + 1 - 1 = r' by omega] using h
        have harc_d : E (f 1 r') (f d (r d - (i₁ - 1))) = true :=
          (O.twin d _ (O.f_mem_V 1 (by omega)) hz_notd hz_in (r d - (i₁ - 1)) (by omega)).2.trans harc_d1
        by_cases hrdm : r d = m - 1
        · rw [hrdm, show m - 1 - (i₁ - 1) = r' by omega] at harc_d
          have hI : f d r' ∈ I (d - 1) := by
            have h := O.I_subinterval (d - 1) 0 (by omega)
            simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
          have hout : ∀ s, 1 ≤ s → s ≤ d - 1 → f d r' ∉ B s := fun s hs1 hs2 =>
            disjoint_left.mp (hdisj_lt s d (by omega) (by omega)).symm (O.f_mem d (by omega))
          have harc_dm1 : E (f (d - 1) r') (f d r') = true :=
            ((twin_range21 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1) hout r' (by omega)).1).symm.trans harc_d
          have hbr_dm1 : E (f (d - 1) (m - 1)) (f d r') = true := by
            simpa only [show d - 1 + 1 = d by omega] using O.bridge_out (d - 1)
          have hsame := card_le_one.mp ((O.cycle (d - 1)).incoming _ (O.I_sub_C (d - 1) hI)).le
            (f (d - 1) r') (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), harc_dm1⟩)
            (f (d - 1) (m - 1)) (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), hbr_dm1⟩)
          have := O.f_inj (d - 1) (by omega) (by omega) hsame
          omega
        · have heq := hminus.2 (r d - (i₁ - 1)) (by omega)
          rw [show m - r' + (r d - (i₁ - 1)) = r d + 1 by omega] at heq
          rw [← heq] at harc_d
          have hz_I0 : f 1 r' ∈ I 0 := by
            have h := O.I_subinterval 0 0 (by omega); simpa only [hr0_eq, Nat.add_zero] using h
          have hbr0 : E (f 1 r') (f 0 0) = true := by
            have h := O.bridge_in 0; simpa only [hr0_eq, show r' + 1 - 1 = r' by omega] using h
          have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hz_I0)).le
            (f 0 (r d + 1)) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), harc_d⟩)
            (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), hbr0⟩)
          have := O.f_inj 0 (by omega) (by omega) hsame
          omega
    · have hex_u : ∃ u < i₁ - 1, u ≤ r d ∧ f 0 (i₁ - 1 - u) = f (d + 1) (r d - u) ∧
          f 0 (i₁ - 2 - u) ∉ B (d + 1) := by
        have find : ∀ n ≤ i₁ - 1, (n ≤ r d ∧ f 0 (i₁ - 1 - n) = f (d + 1) (r d - n)) ∨
            ∃ u < n, u ≤ r d ∧ f 0 (i₁ - 1 - u) = f (d + 1) (r d - u) ∧
              f 0 (i₁ - 2 - u) ∉ B (d + 1) := by
          intro n
          induction n with
          | zero => intro _; exact Or.inl ⟨Nat.zero_le _, by simpa only [Nat.sub_zero, show i₁ - 1 = m - 1 - r' by omega] using hwd_eq.symm⟩
          | succ n ih =>
            intro hn
            rcases ih (by omega) with ⟨hn_le, hfn⟩ | ⟨u, hu, h1, h2, h3⟩
            · by_cases hmem : f 0 (i₁ - 2 - n) ∈ B (d + 1)
              · obtain ⟨j, hj, hfj⟩ := (O.chain (d + 1)).index hmem
                rw [O.B_card (d + 1)] at hj
                have harc : E (f (d + 1) j) (f (d + 1) (r d - n)) = true := by
                  rw [hfj, ← hfn]
                  exact ((O.chain 0).edge (i₁ - 2 - n) (by rw [O.B_card 0]; omega)
                    (i₁ - 1 - n) (by rw [O.B_card 0]; omega)).mpr (by omega)
                have hstep := ((O.chain (d + 1)).edge j (by rw [O.B_card (d + 1)]; exact hj)
                  (r d - n) (by rw [O.B_card (d + 1)]; omega)).mp harc
                exact Or.inl ⟨by omega, by
                  rw [show i₁ - 1 - (n + 1) = i₁ - 2 - n by omega, show r d - (n + 1) = j by omega]
                  exact hfj.symm⟩
              · exact Or.inr ⟨n, by omega, hn_le, hfn, hmem⟩
            · exact Or.inr ⟨u, by omega, h1, h2, h3⟩
        by_contra hnone
        apply hall
        intro u hu
        rcases find u hu with hok | ⟨u', hu', h1, h2, h3⟩
        · exact hok
        · exact (hnone ⟨u', by omega, h1, h2, h3⟩).elim
      obtain ⟨u, hu_lt, hu_le_rd, hfu, hx_notd1⟩ := hex_u
      have hx_notd : f 0 (i₁ - 2 - u) ∉ B d := hf0_notd (i₁ - 2 - u) (by omega)
      have harc_d1 : E (f 0 (i₁ - 2 - u)) (f (d + 1) (r d - u)) = true := by
        rw [← hfu]
        exact ((O.chain 0).edge (i₁ - 2 - u) (by rw [O.B_card 0]; omega)
          (i₁ - 1 - u) (by rw [O.B_card 0]; omega)).mpr (by omega)
      have harc_d : E (f 0 (i₁ - 2 - u)) (f d (r d - u)) = true :=
        (O.twin d _ (O.f_mem_V 0 (by omega)) hx_notd hx_notd1 (r d - u) (by omega)).2.trans harc_d1
      by_cases hlt_r' : r d - u < r'
      · have heq := hminus.2 (r d - u) hlt_r'
        rw [← heq] at harc_d
        have := ((O.chain 0).edge (i₁ - 2 - u) (by rw [O.B_card 0]; omega)
          (m - r' + (r d - u)) (by rw [O.B_card 0]; omega)).mp harc_d
        omega
      · by_cases heq_r' : r d - u = r'
        · rw [heq_r'] at harc_d
          have hI : f d r' ∈ I (d - 1) := by
            have h := O.I_subinterval (d - 1) 0 (by omega)
            simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
          have hout : ∀ s, 0 ≤ s → s ≤ d - 1 → f d r' ∉ B s := by
            intro s _ hs
            by_cases hs0 : s = 0
            · rw [hs0]; exact hfd_not0 r' le_rfl (by omega)
            · exact disjoint_left.mp (hdisj_lt s d (by omega) (by omega)).symm (O.f_mem d (by omega))
          have harc_dm1 : E (f (d - 1) (i₁ - 2 - u)) (f d r') = true :=
            ((twin_range21 O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1)) hout (i₁ - 2 - u) (by omega)).1).symm.trans harc_d
          have hbr_dm1 : E (f (d - 1) (m - 1)) (f d r') = true := by
            simpa only [show d - 1 + 1 = d by omega] using O.bridge_out (d - 1)
          have hsame := card_le_one.mp ((O.cycle (d - 1)).incoming _ (O.I_sub_C (d - 1) hI)).le
            (f (d - 1) (i₁ - 2 - u)) (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), harc_dm1⟩)
            (f (d - 1) (m - 1)) (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), hbr_dm1⟩)
          have := O.f_inj (d - 1) (by omega) (by omega) hsame
          omega
        · have hrdu_gt_r' : r' < r d - u := by omega
          have hdisj1_d1 : Disjoint (B 1) (B (d + 1)) := by
            apply disjoint_left.mpr
            intro v hv1 hvd1
            let O1 := shiftBy21 O 1
            have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
              intro s Δ h1 h2
              simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
            have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
              ⟨v, mem_inter.mpr ⟨by simpa only [Nat.zero_add] using hv1, hvd1⟩⟩
            have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
            rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
            · have hr_eq := (O1.k1_d3_plus_const_r21 hd3 hmin1 hneq1 h1).2.2 (d - 2) (by omega)
              rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_eq
              omega
            · have hr_eq := (O1.k1_d3_minus_const_r21 hd3 hmin1 hneq1 h2).2.2 (d - 2) (by omega)
              rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_eq
              omega
          let y := f (d + 1) (r d - u - 1)
          have hy_not0 : y ∉ B 0 := by
            intro hy0
            obtain ⟨j, hj, hfj⟩ := (O.chain 0).index hy0
            rw [O.B_card 0] at hj
            have harc : E (f 0 j) (f 0 (i₁ - 1 - u)) = true := by
              rw [hfu, hfj]
              exact ((O.chain (d + 1)).edge (r d - u - 1) (by rw [O.B_card (d + 1)]; omega)
                (r d - u) (by rw [O.B_card (d + 1)]; omega)).mpr (by omega)
            have hstep := ((O.chain 0).edge j (by rw [O.B_card 0]; exact hj)
              (i₁ - 1 - u) (by rw [O.B_card 0]; omega)).mp harc
            exact hx_notd1 (by rw [show i₁ - 2 - u = j by omega, hfj]; exact O.f_mem (d + 1) (by omega))
          have hy_not1 : y ∉ B 1 := disjoint_left.mp hdisj1_d1.symm (O.f_mem (d + 1) (by omega))
          have harc_y0 : E y (f 0 (i₁ - 1 - u)) = true := by
            rw [hfu]
            exact ((O.chain (d + 1)).edge (r d - u - 1) (by rw [O.B_card (d + 1)]; omega)
              (r d - u) (by rw [O.B_card (d + 1)]; omega)).mpr (by omega)
          have harc_y1 : E y (f 1 (i₁ - 1 - u)) = true :=
            ((O.twin 0 _ (O.f_mem_V (d + 1) (by omega)) hy_not0 hy_not1 (i₁ - 1 - u) (by omega)).2).symm.trans harc_y0
          have hf1_notd : f 1 (i₁ - 1 - u) ∉ B d :=
            disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
          have hf1_notd1 : f 1 (i₁ - 1 - u) ∉ B (d + 1) :=
            disjoint_left.mp hdisj1_d1 (O.f_mem 1 (by omega))
          have harc_fd_1 : E (f d (r d - u - 1)) (f 1 (i₁ - 1 - u)) = true :=
            (O.twin d _ (O.f_mem_V 1 (by omega)) hf1_notd hf1_notd1 (r d - u - 1) (by omega)).1.trans harc_y1
          have hfd_not0' : f d (r d - u - 1) ∉ B 0 := hfd_not0 (r d - u - 1) (by omega) (by omega)
          have hfd_not1 : f d (r d - u - 1) ∉ B 1 :=
            disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)).symm (O.f_mem d (by omega))
          have harc_fd_0 : E (f d (r d - u - 1)) (f 0 (i₁ - 1 - u)) = true :=
            (O.twin 0 _ (O.f_mem_V d (by omega)) hfd_not0' hfd_not1 (i₁ - 1 - u) (by omega)).2.trans harc_fd_1
          have hfm1_eq : f 0 (m - 1) = f d (r' - 1) := by
            simpa only [show m - r' + (r' - 1) = m - 1 by omega] using hminus.2 (r' - 1) (by omega)
          have w1 : Walk E V (f 0 (i₁ - 1 - u)) (f 0 (m - 1)) (m - 1 - (i₁ - 1 - u)) :=
            O.block_walk 0 (by omega) (by omega)
          have w2 : Walk E V (f 0 (m - 1)) (f d (r d - u - 1)) (r d - u - 1 - (r' - 1)) := by
            simpa only [← hfm1_eq] using O.block_walk d (a := r' - 1) (b := r d - u - 1) (by omega) (by omega)
          have cyc : Walk E V (f 0 (i₁ - 1 - u)) (f 0 (i₁ - 1 - u))
              ((m - 1 - (i₁ - 1 - u)) + (r d - u - 1 - (r' - 1) + 1)) :=
            w1.append (w2.snoc (O.f_mem_V 0 (by omega)) harc_fd_0)
          exact O.free (f 0 (i₁ - 1 - u)) _ (by omega) (by omega) cyc
  have hr_allm : ∀ s < d, r s = m - 1 := fun s hs => (hr_const s hs).trans hr'_m
  rw [hr'_m, Nat.sub_self] at hwd_eq
  have hf1m_B : f 1 (m - 1) ∈ B (d + 1) := by
    by_contra hf1m_not
    have hf1m_notd : f 1 (m - 1) ∉ B d := disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
    have hbr0 : E (f 1 (m - 1)) (f (d + 1) (r d)) = true := by
      rw [hwd_eq]
      have h := O.bridge_in 0; simpa only [hr_allm 0 (by omega), show m - 1 + 1 - 1 = m - 1 by omega] using h
    have harc_d : E (f 1 (m - 1)) (f d (r d)) = true :=
      (O.twin d _ (O.f_mem_V 1 (by omega)) hf1m_notd hf1m_not (r d) (by omega)).2.trans hbr0
    by_cases hrdm : r d = m - 1
    · rw [hrdm] at hwd_eq
      let y := f (d + 1) (m - 2)
      have hy_not0 : y ∉ B 0 := by
        intro hy0
        obtain ⟨j, hj, hfj⟩ := (O.chain 0).index hy0
        rw [O.B_card 0] at hj
        have harc : E (f 0 j) (f 0 0) = true := by
          rw [← hwd_eq, hfj]
          exact ((O.chain (d + 1)).edge (m - 2) (by rw [O.B_card (d + 1)]; omega)
            (m - 1) (by rw [O.B_card (d + 1)]; omega)).mpr (by omega)
        have := ((O.chain 0).edge j (by rw [O.B_card 0]; exact hj) 0 (by rw [O.B_card 0]; omega)).mp harc
        omega
      have hy_not1 : y ∉ B 1 := by
        intro hy1
        let O1 := shiftBy21 O 1
        have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
          intro s Δ h1 h2
          simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
        have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
          ⟨y, mem_inter.mpr ⟨by simpa only [Nat.zero_add] using hy1, O.f_mem (d + 1) (by omega)⟩⟩
        have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
        rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
        · have hlt := h1.1; rw [show d - 1 + 1 = d by omega, hrdm] at hlt; omega
        · have h1m := h2.2 (m - 2) (by rw [show d - 1 + 1 = d by omega, hrdm]; omega)
          rw [show d - 1 + 1 = d by omega, hrdm, Nat.zero_add, show m - (m - 1) + (m - 2) = m - 1 by omega] at h1m
          exact hf1m_not (by rw [h1m]; exact O.f_mem (d + 1) (by omega))
      have hy_out : ∀ s, 0 ≤ s → s ≤ d - 1 → y ∉ B s := by
        intro s _ hs
        by_cases hs0 : s = 0
        · rw [hs0]; exact hy_not0
        · by_cases hs1 : s = 1
          · rw [hs1]; exact hy_not1
          · exact disjoint_left.mp (hdisj_lt s (d + 1) (by omega) (by omega)).symm (O.f_mem (d + 1) (by omega))
      have harc_y0 : E y (f 0 0) = true := by
        rw [← hwd_eq]
        exact ((O.chain (d + 1)).edge (m - 2) (by rw [O.B_card (d + 1)]; omega)
          (m - 1) (by rw [O.B_card (d + 1)]; omega)).mpr (by omega)
      have harc_y_dm1 : E y (f (d - 1) 0) = true :=
        ((twin_range21 O (O.f_mem_V (d + 1) (by omega)) (Nat.zero_le (d - 1)) hy_out 0 (by omega)).2).symm.trans harc_y0
      have hdm1_notd : f (d - 1) 0 ∉ B d :=
        disjoint_left.mp (hdisj_lt (d - 1) d (by omega) (by omega)) (O.f_mem (d - 1) (by omega))
      have hdm1_notd1 : f (d - 1) 0 ∉ B (d + 1) :=
        disjoint_left.mp (hdisj_lt (d - 1) (d + 1) (by omega) (by omega)) (O.f_mem (d - 1) (by omega))
      have harc_fdm2_dm1 : E (f d (m - 2)) (f (d - 1) 0) = true :=
        (O.twin d _ (O.f_mem_V (d - 1) (by omega)) hdm1_notd hdm1_notd1 (m - 2) (by omega)).1.trans harc_y_dm1
      have hfm1_eq : f 0 (m - 1) = f d (m - 2) := by
        simpa only [hr'_m, show m - (m - 1) + (m - 2) = m - 1 by omega] using hminus.2 (m - 2) (by omega)
      rw [← hfm1_eq] at harc_fdm2_dm1
      have hdm1_not0 : f (d - 1) 0 ∉ B 0 :=
        disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
      have hdm1_not1 : f (d - 1) 0 ∉ B 1 :=
        disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
      have harc_1m_dm1 : E (f 1 (m - 1)) (f (d - 1) 0) = true :=
        ((O.twin 0 _ (O.f_mem_V (d - 1) (by omega)) hdm1_not0 hdm1_not1 (m - 1) (by omega)).1).symm.trans harc_fdm2_dm1
      have hf1m_notdm1 : f 1 (m - 1) ∉ B (d - 1) :=
        disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)) (O.f_mem 1 (by omega))
      have harc_1m_d0 : E (f 1 (m - 1)) (f d 0) = true := by
        have ht := O.twin (d - 1) _ (O.f_mem_V 1 (by omega)) hf1m_notdm1
          (by simpa only [show d - 1 + 1 = d by omega] using hf1m_notd) 0 (by omega)
        rw [show d - 1 + 1 = d by omega] at ht
        exact ht.2.symm.trans harc_1m_dm1
      have h01_eq : f 0 1 = f d 0 := by
        simpa only [hr'_m, show m - (m - 1) + 0 = 1 by omega] using hminus.2 0 (by omega)
      rw [← h01_eq] at harc_1m_d0
      have hf1m_I0 : f 1 (m - 1) ∈ I 0 := by
        have h := O.I_subinterval 0 0 (by omega); simpa only [hr_allm 0 (by omega), Nat.add_zero] using h
      have hbr0' : E (f 1 (m - 1)) (f 0 0) = true := by
        have h := O.bridge_in 0; simpa only [hr_allm 0 (by omega), show m - 1 + 1 - 1 = m - 1 by omega] using h
      have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hf1m_I0)).le
        (f 0 1) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), harc_1m_d0⟩)
        (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
    · have heq := hminus.2 (r d) (by omega)
      rw [hr'_m, show m - (m - 1) + r d = r d + 1 by omega] at heq
      rw [← heq] at harc_d
      have hf1m_I0 : f 1 (m - 1) ∈ I 0 := by
        have h := O.I_subinterval 0 0 (by omega); simpa only [hr_allm 0 (by omega), Nat.add_zero] using h
      have hbr0' : E (f 1 (m - 1)) (f 0 0) = true := by
        have h := O.bridge_in 0; simpa only [hr_allm 0 (by omega), show m - 1 + 1 - 1 = m - 1 by omega] using h
      have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hf1m_I0)).le
        (f 0 (r d + 1)) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), harc_d⟩)
        (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
  obtain ⟨j1m, hj1m, hfj1m⟩ := (O.chain (d + 1)).index hf1m_B
  rw [O.B_card (d + 1)] at hj1m
  have harc_1m_wd : E (f (d + 1) j1m) (f (d + 1) (r d)) = true := by
    rw [hwd_eq, hfj1m]
    have h := O.bridge_in 0; simpa only [hr_allm 0 (by omega), show m - 1 + 1 - 1 = m - 1 by omega] using h
  have hj1m_eq : r d = j1m + 1 :=
    ((O.chain (d + 1)).edge j1m (by rw [O.B_card (d + 1)]; exact hj1m)
      (r d) (by rw [O.B_card (d + 1)]; omega)).mp harc_1m_wd
  let O1 := shiftBy21 O 1
  have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
    intro s Δ h1 h2
    simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
  have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
    ⟨f 1 (m - 1), mem_inter.mpr ⟨by rw [Nat.zero_add]; exact O.f_mem 1 (by omega), hf1m_B⟩⟩
  have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
  have hminus1 : 1 ≤ r (d - 1 + 1) ∧
      ∀ u < r (d - 1 + 1), f (0 + 1) (m - r (d - 1 + 1) + u) = f (d + 1) u := by
    rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
    · exfalso
      have hnot1 := (O1.k1_d3_plus_const_r21 hd3 hmin1 hneq1 h1).1 j1m
        (by rw [show d - 1 + 1 = d by omega]; omega)
      exact hnot1 (by rw [Nat.zero_add, hfj1m]; exact O.f_mem 1 (by omega))
    · exact h2
  have hrd_eq : r d = m - 1 := by
    have hr_const1 := (O1.k1_d3_minus_const_r21 hd3 hmin1 hneq1 hminus1).2.2 (d - 2) (by omega)
    rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_const1
    exact hr_const1.symm.trans hr'_m
  rw [hrd_eq] at hwd_eq
  refine ⟨hr'_m, hr_allm, hrd_eq, hwd_eq, fun i hi => ?_, hBd1_ne⟩
  have h := hminus1.2 i (by rw [show d - 1 + 1 = d by omega, hrd_eq]; omega)
  simpa only [show d - 1 + 1 = d by omega, hrd_eq, Nat.zero_add, show m - (m - 1) + i = i + 1 by omega] using h

/-- **HEADLINE THEOREM 2 (100% Unconditional All-`q` `k = 1, d ≥ 3, B d ≠ B 0` Closure!):**
For **EVERY `q ≥ 2` (EVEN OR ODD!)**, EVERY `P ≥ 3`, EVERY `O : IsoOrbit q P m 1 E V C B I f r`
with minimal return `d ≥ 3`, `(B 0 ∩ B d).Nonempty`, and `B d ≠ B 0`, `WeightedSD.SmallRow q E V`
holds unconditionally (both `M ≠ V` and `M = V`) — completely removing `Even q`! -/
theorem k1_d3_proper_smallRow (O : IsoOrbit q P m 1 E V C B I f r)
    (small : WeightedSD.SmallerSmallRow q V.card)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hne : (B 0 ∩ B d).Nonempty) (hBd : B d ≠ B 0) : WeightedSD.SmallRow q E V := by
  have hq := O.hq
  have hsum := O.hsum
  have hm2 : 2 ≤ m := by omega
  rcases (O.minimal_d3_proper_overlap_endpoints hd3 hmin hne hBd).2 with hplus0 | hminus0
  · have hind : ∀ t, B (t + d) ≠ B t ∧ r (t + d - 1) = 0 ∧
        (∀ i < m - 1, f t i = f (t + d) (i + 1)) := by
      intro t
      induction t with
      | zero =>
        have hst := O.k1_d3_proper_step_plus hd3 hmin hBd hplus0
        refine ⟨by simpa only [Nat.zero_add] using hBd, by simpa only [Nat.zero_add] using hst.1, fun i hi => ?_⟩
        have h := hplus0.2 i (by rw [hst.1]; omega)
        simpa only [hst.1, Nat.zero_add, show 1 + i = i + 1 by omega] using h
      | succ t ih =>
        obtain ⟨hneq_t, hrt_0, hsh_t⟩ := ih
        let Ot := shiftBy21 O t
        have hmint : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t)) (B (s + Δ + t)) := by
          intro s Δ h1 h2
          simpa only [show s + Δ + t = s + t + Δ by omega] using hmin (s + t) Δ h1 h2
        have hneq_t' : B (d + t) ≠ B (0 + t) := by simpa only [Nat.zero_add, Nat.add_comm d t] using hneq_t
        have hrt_0' : r (d - 1 + t) = 0 := by simpa only [show d - 1 + t = t + d - 1 by omega] using hrt_0
        have hplust : r (d - 1 + t) + 1 < m ∧
            ∀ u < m - (r (d - 1 + t) + 1), f (0 + t) u = f (d + t) (r (d - 1 + t) + 1 + u) := by
          refine ⟨by omega, fun u hu => ?_⟩
          rw [hrt_0', Nat.zero_add, show 1 + u = u + 1 by omega, Nat.add_comm d t]
          exact hsh_t u (by omega)
        have hst := Ot.k1_d3_proper_step_plus hd3 hmint hneq_t' hplust
        refine ⟨by simpa only [show d + 1 + t = t + 1 + d by omega, show 1 + t = t + 1 by omega] using hst.2.2.2.2.2,
          by simpa only [show d + t = t + 1 + d - 1 by omega] using hst.2.2.1, fun i hi => ?_⟩
        simpa only [show 1 + t = t + 1 by omega, show d + 1 + t = t + 1 + d by omega] using hst.2.2.2.2.1 i hi
    have hglob : ∀ t, r t = 0 ∧ (∀ i < m - 1, f t i = f (t + d) (i + 1)) ∧
        f (t + d + 1) 0 = f t (m - 1) := by
      intro t
      obtain ⟨hneq_t, hrt_0, hsh_t⟩ := hind t
      let Ot := shiftBy21 O t
      have hmint : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t)) (B (s + Δ + t)) := by
        intro s Δ h1 h2
        simpa only [show s + Δ + t = s + t + Δ by omega] using hmin (s + t) Δ h1 h2
      have hneq_t' : B (d + t) ≠ B (0 + t) := by simpa only [Nat.zero_add, Nat.add_comm d t] using hneq_t
      have hrt_0' : r (d - 1 + t) = 0 := by simpa only [show d - 1 + t = t + d - 1 by omega] using hrt_0
      have hplust : r (d - 1 + t) + 1 < m ∧
          ∀ u < m - (r (d - 1 + t) + 1), f (0 + t) u = f (d + t) (r (d - 1 + t) + 1 + u) := by
        refine ⟨by omega, fun u hu => ?_⟩
        rw [hrt_0', Nat.zero_add, show 1 + u = u + 1 by omega, Nat.add_comm d t]
        exact hsh_t u (by omega)
      have hst := Ot.k1_d3_proper_step_plus hd3 hmint hneq_t' hplust
      refine ⟨by simpa only [Nat.zero_add] using hst.2.1 0 (by omega), hsh_t, ?_⟩
      simpa only [Nat.zero_add, show d + 1 + t = t + d + 1 by omega] using hst.2.2.2.1
    exact O.k1_smallRow_of_global_unit_shift_plus small (by omega) hmin hglob
  · have hind : ∀ t, B (t + d) ≠ B t ∧ r (t + d - 1) = m - 1 ∧
        (∀ i < m - 1, f t (i + 1) = f (t + d) i) := by
      intro t
      induction t with
      | zero =>
        have hst := O.k1_d3_proper_step_minus hd3 hmin hBd hminus0
        refine ⟨by simpa only [Nat.zero_add] using hBd, by simpa only [Nat.zero_add] using hst.1, fun i hi => ?_⟩
        have h := hminus0.2 i (by rw [hst.1]; exact hi)
        simpa only [hst.1, show m - (m - 1) + i = i + 1 by omega, Nat.zero_add] using h
      | succ t ih =>
        obtain ⟨hneq_t, hrt_m, hsh_t⟩ := ih
        let Ot := shiftBy21 O t
        have hmint : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t)) (B (s + Δ + t)) := by
          intro s Δ h1 h2
          simpa only [show s + Δ + t = s + t + Δ by omega] using hmin (s + t) Δ h1 h2
        have hneq_t' : B (d + t) ≠ B (0 + t) := by simpa only [Nat.zero_add, Nat.add_comm d t] using hneq_t
        have hrt_m' : r (d - 1 + t) = m - 1 := by simpa only [show d - 1 + t = t + d - 1 by omega] using hrt_m
        have hminust : 1 ≤ r (d - 1 + t) ∧
            ∀ u < r (d - 1 + t), f (0 + t) (m - r (d - 1 + t) + u) = f (d + t) u := by
          refine ⟨by omega, fun u hu => ?_⟩
          rw [hrt_m', Nat.zero_add, show m - (m - 1) + u = u + 1 by omega, Nat.add_comm d t]
          exact hsh_t u (by omega)
        have hst := Ot.k1_d3_proper_step_minus hd3 hmint hneq_t' hminust
        refine ⟨by simpa only [show d + 1 + t = t + 1 + d by omega, show 1 + t = t + 1 by omega] using hst.2.2.2.2.2,
          by simpa only [show d + t = t + 1 + d - 1 by omega] using hst.2.2.1, fun i hi => ?_⟩
        simpa only [show 1 + t = t + 1 by omega, show d + 1 + t = t + 1 + d by omega] using hst.2.2.2.2.1 i hi
    have hglob : ∀ t, r t = m - 1 ∧ (∀ i < m - 1, f t (i + 1) = f (t + d) i) ∧
        f (t + d + 1) (m - 1) = f t 0 := by
      intro t
      obtain ⟨hneq_t, hrt_m, hsh_t⟩ := hind t
      let Ot := shiftBy21 O t
      have hmint : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t)) (B (s + Δ + t)) := by
        intro s Δ h1 h2
        simpa only [show s + Δ + t = s + t + Δ by omega] using hmin (s + t) Δ h1 h2
      have hneq_t' : B (d + t) ≠ B (0 + t) := by simpa only [Nat.zero_add, Nat.add_comm d t] using hneq_t
      have hrt_m' : r (d - 1 + t) = m - 1 := by simpa only [show d - 1 + t = t + d - 1 by omega] using hrt_m
      have hminust : 1 ≤ r (d - 1 + t) ∧
          ∀ u < r (d - 1 + t), f (0 + t) (m - r (d - 1 + t) + u) = f (d + t) u := by
        refine ⟨by omega, fun u hu => ?_⟩
        rw [hrt_m', Nat.zero_add, show m - (m - 1) + u = u + 1 by omega, Nat.add_comm d t]
        exact hsh_t u (by omega)
      have hst := Ot.k1_d3_proper_step_minus hd3 hmint hneq_t' hminust
      refine ⟨by simpa only [Nat.zero_add] using hst.2.1 0 (by omega), hsh_t, ?_⟩
      simpa only [Nat.zero_add, show d + 1 + t = t + d + 1 by omega] using hst.2.2.2.1
    exact O.k1_smallRow_of_global_unit_shift_minus small (by omega) hmin hglob

end AllQK1D3Proper

end LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit


/-! ### 3. Complete `q = 3, (m, k) = (3, 1)` Closure & Exact Frontier -/

namespace LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure

open Finset BRq2 BRq3 BR45 WeightedSD

/-- **UNIVERSAL DISJOINT UNIT-OUT-PAIR `SmallRow` CRITERION (ALL `q ≥ 1`):**
If `V` contains `d ≥ q` pairwise-disjoint pairs `(a t, b t)` (`t < d`) such that each `a t` has
at most one out-neighbor in `V` — namely `b t` — then `WeightedSD.SmallRow q D V` holds by pure
`ℚ`-arithmetic (zero graph assumptions beyond the unit-out property!). -/
theorem smallRow_of_disjoint_unit_out_pairs {q d : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    {a b : ℕ → ℕ}
    (hq : 1 ≤ q) (hd : q ≤ d)
    (haV : ∀ t < d, a t ∈ V) (hbV : ∀ t < d, b t ∈ V)
    (ha_inj : ∀ s < d, ∀ t < d, a s = a t → s = t)
    (hb_inj : ∀ s < d, ∀ t < d, b s = b t → s = t)
    (hab_disj : ∀ s < d, ∀ t < d, a s ≠ b t)
    (hout : ∀ t < d, ∀ u ∈ V, D (a t) u = true → u = b t) :
    WeightedSD.SmallRow q D V := by
  classical
  intro w hw _
  by_contra hno
  have hgt : ∀ v ∈ V, mass V w < WeightedSD.row q D V w v := by
    intro v hv
    by_contra hle
    exact hno ⟨v, hv, le_of_not_gt hle⟩
  have hout_le : ∀ t < d, outW D V w (a t) ≤ w (b t) := by
    intro t ht
    calc outW D V w (a t)
        ≤ ∑ u ∈ V, (if u = b t then w u else 0) := by
          apply Finset.sum_le_sum
          intro u huV
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (hout t ht u huV h1)).elim
          · exact hw u huV
          · exact le_rfl
      _ = w (b t) := by
          rw [Finset.sum_eq_single (b t)]
          · split_ifs with h
            · rfl
            · exact (h rfl).elim
          · intro u _ hne
            split_ifs with h
            · exact (hne h).elim
            · rfl
          · intro hnot
            exact (hnot (hbV t ht)).elim
  have hsum_lt : (∑ _t ∈ range d, mass V w) < ∑ t ∈ range d, (w (a t) + (q : ℚ) * w (b t)) := by
    apply Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (by omega)⟩
    intro t ht
    have ht' : t < d := mem_range.mp ht
    have h1 := hgt (a t) (haV t ht')
    have h2 := hout_le t ht'
    have h3 : (q : ℚ) * outW D V w (a t) ≤ (q : ℚ) * w (b t) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q)
    dsimp only [WeightedSD.row] at h1
    linarith
  have hlhs : (∑ _t ∈ range d, mass V w) = (d : ℚ) * mass V w := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let A := (range d).image a
  let B := (range d).image b
  have hA_sub : A ⊆ V := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact haV t (mem_range.mp ht)
  have hB_sub : B ⊆ V := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact hbV t (mem_range.mp ht)
  have hAB_disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hxA
    obtain ⟨t, ht, hst⟩ := mem_image.mp hxB
    exact hab_disj s (mem_range.mp hs) t (mem_range.mp ht) hst.symm
  have hsumA : (∑ t ∈ range d, w (a t)) = ∑ x ∈ A, w x :=
    (Finset.sum_image (fun s hs t ht h => ha_inj s (mem_range.mp hs) t (mem_range.mp ht) h)).symm
  have hsumB : (∑ t ∈ range d, w (b t)) = ∑ x ∈ B, w x :=
    (Finset.sum_image (fun s hs t ht h => hb_inj s (mem_range.mp hs) t (mem_range.mp ht) h)).symm
  have hrhs : (∑ t ∈ range d, (w (a t) + (q : ℚ) * w (b t))) =
      (∑ x ∈ A, w x) + (q : ℚ) * (∑ x ∈ B, w x) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumA, hsumB]
  rw [hlhs, hrhs] at hsum_lt
  have hSA_nn : 0 ≤ ∑ x ∈ A, w x := Finset.sum_nonneg (fun x hx => hw x (hA_sub hx))
  have hSB_nn : 0 ≤ ∑ x ∈ B, w x := Finset.sum_nonneg (fun x hx => hw x (hB_sub hx))
  have hAB_sub : A ∪ B ⊆ V := union_subset hA_sub hB_sub
  have hSASB_le : (∑ x ∈ A, w x) + (∑ x ∈ B, w x) ≤ mass V w := by
    rw [← Finset.sum_union hAB_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hAB_sub (fun v hv _ => hw v hv)
  have h1d : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hqd : (q : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hSA_le : (∑ x ∈ A, w x) ≤ (d : ℚ) * (∑ x ∈ A, w x) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1d hSA_nn
  have hSB_le : (q : ℚ) * (∑ x ∈ B, w x) ≤ (d : ℚ) * (∑ x ∈ B, w x) :=
    mul_le_mul_of_nonneg_right hqd hSB_nn
  have hM_le : (d : ℚ) * ((∑ x ∈ A, w x) + (∑ x ∈ B, w x)) ≤ (d : ℚ) * mass V w :=
    mul_le_mul_of_nonneg_left hSASB_le (Nat.cast_nonneg d)
  linarith

end LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure

namespace LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation
open CapstoneTradeAndQ3SatClosure

section Q3K1Closure

variable {q P m : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

/-- All-`q` `k = 1, d = 2` unit-shift step propagation (Case `+`: `r 0 = 0`, `f 0 0 ∈ B 2`). -/
private theorem k1_d2_step_plus21 (O : IsoOrbit q P m 1 E V C B I f r)
    (h0 : f 0 0 ∈ B 2) (hr0 : r 0 = 0) :
    r 1 = 0 ∧ r 2 = 0 ∧ (∀ i < m - 1, f 0 i = f 2 (i + 1)) ∧ f 3 0 = f 0 (m - 1) ∧ f 1 0 ∈ B 3 := by
  have hq := O.hq
  have hsum := O.hsum
  have hm2 : 2 ≤ m := by omega
  obtain ⟨_, hf0_eq, hr01, h0_u2, _⟩ := O.step_two_case_plus_pin 0 h0
  change f 0 0 = f 2 (r 1 + 1) at hf0_eq
  change r 0 = r 1 at hr01
  change f 0 (m - 1 - r 1) = f 3 (r 2) at h0_u2
  have hr1 : r 1 = 0 := hr01.symm.trans hr0
  rw [hr1, Nat.zero_add] at hf0_eq
  rw [hr1, Nat.sub_zero] at h0_u2
  have hr2 : r 2 = 0 := by
    by_cases hf10_3 : f 1 0 ∈ B 3
    · have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 0, mem_inter.mpr ⟨O.f_mem 1 (by omega), hf10_3⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    · have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hbr0 : E (f 3 (r 2)) (f 1 0) = true := by
        rw [← h0_u2]; have h := O.bridge_out 0; rwa [hr0] at h
      have h2_10 : E (f 2 (r 2)) (f 1 0) = true :=
        (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_3 (r 2) (by have := O.r_bound 2; omega)).1.trans hbr0
      by_contra hr2_ne
      have hr2_pos : 1 ≤ r 2 := by omega
      have hr2b := O.r_bound 2
      by_cases hmem0 : f 2 (r 2) ∈ B 0
      · obtain ⟨idx, hidx, hidxEq⟩ := (O.chain 0).index hmem0
        rw [O.B_card 0] at hidx
        have hmem2 : f 0 idx ∈ B 2 := by rw [hidxEq]; exact O.f_mem 2 (by omega)
        rcases O.step_two_mem_component 0 hidx hmem2 with ⟨_, hlt, heq⟩ | ⟨_, hbad, _⟩
        · change idx + r 1 + 1 < m at hlt
          change f 0 idx = f 2 (idx + r 1 + 1) at heq
          rw [hr1] at hlt heq
          rw [← hidxEq] at h2_10
          have hf10_I0 : f 1 0 ∈ I 0 := by
            have h := O.I_subinterval 0 0 (by omega); simpa only [hr0, Nat.add_zero] using h
          have hbr0' : E (f 0 (m - 1)) (f 1 0) = true := by simpa only [hr0] using O.bridge_out 0
          have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hf10_I0)).le
            (f 0 idx) (mem_inN.mpr ⟨O.f_mem_C 0 hidx, h2_10⟩)
            (f 0 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
          have := O.f_inj 0 hidx (by omega) hsame
          omega
        · change m ≤ idx + r 1 at hbad; rw [hr1] at hbad; omega
      · have hnot1 : f 2 (r 2) ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.f_mem 2 (by omega))
        have harc0 : E (f 2 (r 2)) (f 2 1) = true := by
          rw [← hf0_eq]
          exact (O.twin 0 _ (O.f_mem_V 2 (by omega)) hmem0 hnot1 0 (by omega)).2.trans h2_10
        have := ((O.chain 2).edge (r 2) (by rw [O.B_card 2]; omega) 1 (by rw [O.B_card 2]; omega)).mp harc0
        omega
  rw [hr2] at h0_u2
  have hm2_B2 : f 0 (m - 2) ∈ B 2 := by
    by_contra hnot2
    have hnot3 : f 0 (m - 2) ∉ B 3 := by
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hmem
      rw [O.B_card 3] at hj
      have harc : E (f 3 j) (f 3 0) = true := by
        rw [hfj, ← h0_u2]
        exact ((O.chain 0).edge (m - 2) (by rw [O.B_card 0]; omega) (m - 1) (by rw [O.B_card 0]; omega)).mpr (by omega)
      have := ((O.chain 3).edge j (by rw [O.B_card 3]; exact hj) 0 (by rw [O.B_card 3]; omega)).mp harc
      omega
    have harc3 : E (f 0 (m - 2)) (f 3 0) = true := by
      rw [← h0_u2]
      exact ((O.chain 0).edge (m - 2) (by rw [O.B_card 0]; omega) (m - 1) (by rw [O.B_card 0]; omega)).mpr (by omega)
    have harc2 : E (f 0 (m - 2)) (f 2 0) = true :=
      (O.twin 2 _ (O.f_mem_V 0 (by omega)) hnot2 hnot3 0 (by omega)).2.trans harc3
    have hf20_I1 : f 2 0 ∈ I 1 := by
      have h := O.I_subinterval 1 0 (by omega); simpa only [hr1, Nat.add_zero] using h
    have hf20_not0 : f 2 0 ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hf20_I1
    have hf20_not1 : f 2 0 ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hf20_I1)
    have harc1 : E (f 1 (m - 2)) (f 2 0) = true :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hf20_not0 hf20_not1 (m - 2) (by omega)).1).symm.trans harc2
    have hbr1 : E (f 1 (m - 1)) (f 2 0) = true := by simpa only [hr1] using O.bridge_out 1
    have hsame := card_le_one.mp ((O.cycle 1).incoming _ (O.I_sub_C 1 hf20_I1)).le
      (f 1 (m - 2)) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), harc1⟩)
      (f 1 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), hbr1⟩)
    have := O.f_inj 1 (by omega) (by omega) hsame
    omega
  have hshift : ∀ i < m - 1, f 0 i = f 2 (i + 1) := by
    have hall_B2 : ∀ i < m - 1, f 0 i ∈ B 2 := by
      intro i hi
      by_contra hnot
      have climb : ∀ rem t, rem = m - 2 - t → t < m - 2 → f 0 t ∉ B 2 →
          ∃ t', t' < m - 2 ∧ f 0 t' ∉ B 2 ∧ f 0 (t' + 1) ∈ B 2 := by
        intro rem
        induction rem with
        | zero => intro t hrem ht _; omega
        | succ rem ih =>
          intro t hrem ht ht_out
          by_cases hnxt : f 0 (t + 1) ∈ B 2
          · exact ⟨t, ht, ht_out, hnxt⟩
          · have hne : t + 1 ≠ m - 2 := fun h => hnxt (by rw [h]; exact hm2_B2)
            exact ih (t + 1) (by omega) (by omega) hnxt
      have hi_lt : i < m - 2 := by
        by_contra hge
        have : i = m - 2 := by omega
        exact hnot (by rw [this]; exact hm2_B2)
      obtain ⟨t', ht'_lt, ht'_out, ht'1_in⟩ := climb (m - 2 - i) i rfl hi_lt hnot
      rcases O.step_two_mem_component 0 (by omega) ht'1_in with ⟨_, hlt, heq⟩ | ⟨_, hbad, _⟩
      · change t' + 1 + r 1 + 1 < m at hlt
        change f 0 (t' + 1) = f 2 (t' + 1 + r 1 + 1) at heq
        rw [hr1] at hlt heq
        have hbd := (O.step_two_left_boundary 0 (by omega : 0 < t' + 1) (by omega) hlt
          (by simpa only [Nat.add_sub_cancel] using ht'_out) heq).1
        omega
      · change m ≤ t' + 1 + r 1 at hbad; rw [hr1] at hbad; omega
    intro i hi
    rcases O.step_two_mem_component 0 (by omega) (hall_B2 i hi) with ⟨_, _, heq⟩ | ⟨_, hbad, _⟩
    · change f 0 i = f 2 (i + r 1 + 1) at heq
      simpa only [hr1, Nat.add_zero] using heq
    · change m ≤ i + r 1 at hbad; rw [hr1] at hbad; omega
  have hf10_B3 : f 1 0 ∈ B 3 := by
    by_contra hf10_not3
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      rcases O.step_two_overlap_hits_endpoint 1 hx1 hx3 with h10 | h1m
      · exact hf10_not3 h10
      · have hpos := ((O.step_two_endpoint_pinning 1).2 h1m).1
        change 1 ≤ r 2 at hpos; omega
    let w3 := f 4 (r 3)
    have hr3b := O.r_bound 3
    have hw3_I3 : w3 ∈ I 3 := by simpa only [Nat.add_zero] using O.I_subinterval 3 0 (by omega)
    have hw3_not2 : w3 ∉ B 2 := disjoint_left.mp (O.I_disjoint_prev_B 2) hw3_I3
    have hw3_not3 : w3 ∉ B 3 := disjoint_left.mp (O.disjoint_adj 3).symm (O.I_subset_next_B 3 hw3_I3)
    have hw3_not0 : w3 ∉ B 0 := by
      intro hmem
      obtain ⟨i, hi, hfi⟩ := (O.chain 0).index hmem
      rw [O.B_card 0] at hi
      by_cases him : i = m - 1
      · rw [him] at hfi
        exact hw3_not3 (by rw [← hfi, h0_u2]; exact O.f_mem 3 (by omega))
      · exact hw3_not2 (by rw [← hfi, hshift i (by omega)]; exact O.f_mem 2 (by omega))
    have hw3_not1 : w3 ∉ B 1 := by
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain 1).index hmem
      rw [O.B_card 1] at hj
      have hbr3 : E w3 (f 0 (m - 1)) = true := by
        have h := O.bridge_in 3; rw [show r 3 + 1 - 1 = r 3 by omega, ← h0_u2] at h; exact h
      rw [← hfj] at hbr3
      by_cases hjm : j = m - 1
      · rw [hjm] at hfj
        have hf31_not0 : f 3 1 ∉ B 0 := by
          intro h0'
          obtain ⟨i, hi, hfi⟩ := (O.chain 0).index h0'
          rw [O.B_card 0] at hi
          by_cases him : i = m - 1
          · rw [him] at hfi
            have := O.f_inj 3 (by omega) (by omega) (h0_u2.symm.trans hfi)
            omega
          · have ha2 : f 0 i ∈ B 2 := by rw [hshift i (by omega)]; exact O.f_mem 2 (by omega)
            exact disjoint_left.mp (O.disjoint_adj 2) ha2 (by rw [hfi]; exact O.f_mem 3 (by omega))
        have hf31_not1 : f 3 1 ∉ B 1 := disjoint_left.mp hdisj13.symm (O.f_mem 3 (by omega))
        have harc0 : E (f 0 (m - 1)) (f 3 1) = true := by
          rw [h0_u2]
          exact ((O.chain 3).edge 0 (by rw [O.B_card 3]; omega) 1 (by rw [O.B_card 3]; omega)).mpr rfl
        have harc1 : E w3 (f 3 1) = true := by
          rw [← hfj]
          exact ((O.twin 0 _ (O.f_mem_V 3 (by omega)) hf31_not0 hf31_not1 (m - 1) (by omega)).1).symm.trans harc0
        have hbr3' : E w3 (f 3 0) = true := by
          have h := O.bridge_in 3; simpa only [show r 3 + 1 - 1 = r 3 by omega] using h
        have hsame := card_le_one.mp ((O.cycle 3).heads _ (O.I_sub_C 3 hw3_I3)).le
          (f 3 1) (mem_outN.mpr ⟨O.f_mem_C 3 (by omega), harc1⟩)
          (f 3 0) (mem_outN.mpr ⟨O.f_mem_C 3 (by omega), hbr3'⟩)
        have := O.f_inj 3 (by omega) (by omega) hsame
        omega
      · have hbr0 : E (f 0 (m - 1)) (f 1 0) = true := by simpa only [hr0] using O.bridge_out 0
        have w1 : Walk E V (f 1 0) (f 1 j) j := by
          simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le j) hj
        have cyc : Walk E V (f 0 (m - 1)) (f 0 (m - 1)) ((j + 1) + 1) :=
          Walk.step (O.f_mem_V 1 (by omega)) hbr0 (w1.snoc (O.f_mem_V 0 (by omega)) hbr3)
        exact O.free (f 0 (m - 1)) _ (by omega) (by omega) cyc
    have hout : ∀ s, 0 ≤ s → s ≤ 3 → w3 ∉ B s := by
      intro s _ hs
      interval_cases s
      · exact hw3_not0
      · exact hw3_not1
      · exact hw3_not2
      · exact hw3_not3
    have harc_30_w3 : E (f 3 0) w3 = true := by
      rw [← h0_u2]
      exact (twin_range21 O (O.f_mem_V 4 (by omega)) (by omega : 0 ≤ 3) hout (m - 1) (by omega)).1.trans
        (O.bridge_out 3)
    have hbr3' : E w3 (f 3 0) = true := by
      have h := O.bridge_in 3; simpa only [show r 3 + 1 - 1 = r 3 by omega] using h
    have cyc : Walk E V (f 3 0) (f 3 0) 2 :=
      Walk.step (O.f_mem_V 4 (by omega)) harc_30_w3
        (Walk.step (O.f_mem_V 3 (by omega)) hbr3' (Walk.refl _))
    exact O.free (f 3 0) 2 (by omega) (by omega) cyc
  exact ⟨hr1, hr2, hshift, h0_u2.symm, hf10_B3⟩

/-- Dual all-`q` `k = 1, d = 2` unit-shift step propagation (Case `-`: `r 0 = m - 1`, `f 0 (m - 1) ∈ B 2`). -/
private theorem k1_d2_step_minus21 (O : IsoOrbit q P m 1 E V C B I f r)
    (hm1 : f 0 (m - 1) ∈ B 2) (hr0 : r 0 = m - 1) :
    r 1 = m - 1 ∧ r 2 = m - 1 ∧ (∀ i < m - 1, f 0 (i + 1) = f 2 i) ∧
    f 3 (m - 1) = f 0 0 ∧ f 1 (m - 1) ∈ B 3 := by
  have hq := O.hq
  have hsum := O.hsum
  have hm2 : 2 ≤ m := by omega
  obtain ⟨_, hfm1_eq, hr01, h0_u2, _⟩ := O.step_two_case_minus_pin 0 hm1
  change f 0 (m - 1) = f 2 (r 1 - 1) at hfm1_eq
  change r 0 = r 1 at hr01
  change f 0 (m - 1 - r 1) = f 3 (r 2) at h0_u2
  have hr1 : r 1 = m - 1 := hr01.symm.trans hr0
  rw [hr1, show m - 1 - 1 = m - 2 by omega] at hfm1_eq
  rw [hr1, Nat.sub_self] at h0_u2
  have hr2 : r 2 = m - 1 := by
    by_cases hf1m_3 : f 1 (m - 1) ∈ B 3
    · have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 (m - 1), mem_inter.mpr ⟨O.f_mem 1 (by omega), hf1m_3⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    · have hf1m_not2 : f 1 (m - 1) ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hbr0 : E (f 1 (m - 1)) (f 3 (r 2)) = true := by
        rw [← h0_u2]
        have h := O.bridge_in 0; simpa only [hr0, show m - 1 + 1 - 1 = m - 1 by omega] using h
      have h1m_2 : E (f 1 (m - 1)) (f 2 (r 2)) = true :=
        (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1m_not2 hf1m_3 (r 2) (by have := O.r_bound 2; omega)).2.trans hbr0
      by_contra hr2_ne
      have hr2b := O.r_bound 2
      have hr2_lt : r 2 < m - 1 := by omega
      by_cases hmem0 : f 2 (r 2) ∈ B 0
      · obtain ⟨idx, hidx, hidxEq⟩ := (O.chain 0).index hmem0
        rw [O.B_card 0] at hidx
        have hmem2 : f 0 idx ∈ B 2 := by rw [hidxEq]; exact O.f_mem 2 (by omega)
        rcases O.step_two_mem_component 0 hidx hmem2 with ⟨_, hbad, _⟩ | ⟨_, hge, heq⟩
        · change idx + r 1 + 1 < m at hbad; rw [hr1] at hbad; omega
        · change m ≤ idx + r 1 at hge
          change f 0 idx = f 2 (idx + r 1 - m) at heq
          rw [hr1] at hge heq
          rw [← hidxEq] at h1m_2
          have hf1m_I0 : f 1 (m - 1) ∈ I 0 := by
            have h := O.I_subinterval 0 0 (by omega); simpa only [hr0, Nat.add_zero] using h
          have hbr0' : E (f 1 (m - 1)) (f 0 0) = true := by
            have h := O.bridge_in 0; simpa only [hr0, show m - 1 + 1 - 1 = m - 1 by omega] using h
          have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hf1m_I0)).le
            (f 0 idx) (mem_outN.mpr ⟨O.f_mem_C 0 hidx, h1m_2⟩)
            (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
          have := O.f_inj 0 hidx (by omega) hsame
          omega
      · have hnot1 : f 2 (r 2) ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.f_mem 2 (by omega))
        have harc0 : E (f 2 (m - 2)) (f 2 (r 2)) = true := by
          rw [← hfm1_eq]
          exact (O.twin 0 _ (O.f_mem_V 2 (by omega)) hmem0 hnot1 (m - 1) (by omega)).1.trans h1m_2
        have := ((O.chain 2).edge (m - 2) (by rw [O.B_card 2]; omega)
          (r 2) (by rw [O.B_card 2]; omega)).mp harc0
        omega
  rw [hr2] at h0_u2
  have h1_B2 : f 0 1 ∈ B 2 := by
    by_contra hnot2
    have hnot3 : f 0 1 ∉ B 3 := by
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hmem
      rw [O.B_card 3] at hj
      have harc : E (f 3 (m - 1)) (f 3 j) = true := by
        rw [hfj, ← h0_u2]
        exact ((O.chain 0).edge 0 (by rw [O.B_card 0]; omega) 1 (by rw [O.B_card 0]; omega)).mpr rfl
      have := ((O.chain 3).edge (m - 1) (by rw [O.B_card 3]; omega) j (by rw [O.B_card 3]; exact hj)).mp harc
      omega
    have harc3 : E (f 3 (m - 1)) (f 0 1) = true := by
      rw [← h0_u2]
      exact ((O.chain 0).edge 0 (by rw [O.B_card 0]; omega) 1 (by rw [O.B_card 0]; omega)).mpr rfl
    have harc2 : E (f 2 (m - 1)) (f 0 1) = true :=
      (O.twin 2 _ (O.f_mem_V 0 (by omega)) hnot2 hnot3 (m - 1) (by omega)).1.trans harc3
    have hf2m_I1 : f 2 (m - 1) ∈ I 1 := by
      have h := O.I_subinterval 1 0 (by omega); simpa only [hr1, Nat.add_zero] using h
    have hf2m_not0 : f 2 (m - 1) ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hf2m_I1
    have hf2m_not1 : f 2 (m - 1) ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hf2m_I1)
    have harc1 : E (f 2 (m - 1)) (f 1 1) = true :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hf2m_not0 hf2m_not1 1 (by omega)).2).symm.trans harc2
    have hbr1 : E (f 2 (m - 1)) (f 1 0) = true := by
      have h := O.bridge_in 1; simpa only [hr1, show m - 1 + 1 - 1 = m - 1 by omega] using h
    have hsame := card_le_one.mp ((O.cycle 1).heads _ (O.I_sub_C 1 hf2m_I1)).le
      (f 1 1) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), harc1⟩)
      (f 1 0) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), hbr1⟩)
    have := O.f_inj 1 (by omega) (by omega) hsame
    omega
  have hshift : ∀ i < m - 1, f 0 (i + 1) = f 2 i := by
    have hall_B2 : ∀ i, 1 ≤ i → i < m → f 0 i ∈ B 2 := by
      intro i hi1 hi2
      by_contra hnot
      have desc : ∀ t, 1 < t → t < m → f 0 t ∉ B 2 →
          ∃ t', 1 < t' ∧ t' < m ∧ f 0 (t' - 1) ∈ B 2 ∧ f 0 t' ∉ B 2 := by
        intro t
        induction t with
        | zero => intro h; omega
        | succ t ih =>
          intro ht1 ht2 ht_out
          by_cases hprev : f 0 t ∈ B 2
          · exact ⟨t + 1, ht1, ht2, by simpa only [Nat.add_sub_cancel] using hprev, ht_out⟩
          · have hne : t ≠ 1 := fun h => hprev (by rw [h]; exact h1_B2)
            exact ih (by omega) (by omega) hprev
      have hi_gt : 1 < i := by
        by_contra hle
        have : i = 1 := by omega
        exact hnot (by rw [this]; exact h1_B2)
      obtain ⟨t', ht'_gt, ht'_lt, ht'1_in, ht'_out⟩ := desc i hi_gt hi2 hnot
      rcases O.step_two_mem_component 0 (by omega) ht'1_in with ⟨_, hbad, _⟩ | ⟨_, hge, heq⟩
      · change t' - 1 + r 1 + 1 < m at hbad; rw [hr1] at hbad; omega
      · change m ≤ t' - 1 + r 1 at hge
        change f 0 (t' - 1) = f 2 (t' - 1 + r 1 - m) at heq
        rw [hr1] at hge heq
        have hbd := (O.step_two_right_boundary 0 (by omega : t' - 1 + 1 < m) (by omega)
          (by simpa only [show t' - 1 + 1 = t' by omega] using ht'_out) heq).1
        omega
    intro i hi
    rcases O.step_two_mem_component 0 (by omega) (hall_B2 (i + 1) (by omega) (by omega)) with ⟨_, hbad, _⟩ | ⟨_, _, heq⟩
    · change i + 1 + r 1 + 1 < m at hbad; rw [hr1] at hbad; omega
    · change f 0 (i + 1) = f 2 (i + 1 + r 1 - m) at heq
      simpa only [hr1, show i + 1 + (m - 1) - m = i by omega] using heq
  have hf1m_B3 : f 1 (m - 1) ∈ B 3 := by
    by_contra hf1m_not3
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      rcases O.step_two_overlap_hits_endpoint 1 hx1 hx3 with h10 | h1m
      · have hlt := ((O.step_two_endpoint_pinning 1).1 h10).1
        change r 2 + 1 < m at hlt; omega
      · exact hf1m_not3 h1m
    let w3 := f 4 (r 3)
    have hr3b := O.r_bound 3
    have hw3_I3 : w3 ∈ I 3 := by simpa only [Nat.add_zero] using O.I_subinterval 3 0 (by omega)
    have hw3_not2 : w3 ∉ B 2 := disjoint_left.mp (O.I_disjoint_prev_B 2) hw3_I3
    have hw3_not3 : w3 ∉ B 3 := disjoint_left.mp (O.disjoint_adj 3).symm (O.I_subset_next_B 3 hw3_I3)
    have hw3_not0 : w3 ∉ B 0 := by
      intro hmem
      obtain ⟨i, hi, hfi⟩ := (O.chain 0).index hmem
      rw [O.B_card 0] at hi
      by_cases hi0 : i = 0
      · rw [hi0] at hfi
        exact hw3_not3 (by rw [← hfi, h0_u2]; exact O.f_mem 3 (by omega))
      · have h1 := hshift (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h1
        exact hw3_not2 (by rw [← hfi, h1]; exact O.f_mem 2 (by omega))
    have hw3_not1 : w3 ∉ B 1 := by
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain 1).index hmem
      rw [O.B_card 1] at hj
      have hbr3 : E (f 0 0) w3 = true := by rw [h0_u2]; exact O.bridge_out 3
      rw [← hfj] at hbr3
      by_cases hj0 : j = 0
      · rw [hj0] at hfj
        have hf3m2_not0 : f 3 (m - 2) ∉ B 0 := by
          intro h0'
          obtain ⟨i, hi, hfi⟩ := (O.chain 0).index h0'
          rw [O.B_card 0] at hi
          by_cases hi0 : i = 0
          · rw [hi0] at hfi
            have := O.f_inj 3 (by omega) (by omega) (h0_u2.symm.trans hfi)
            omega
          · have h1 := hshift (i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at h1
            have ha2 : f 0 i ∈ B 2 := by rw [h1]; exact O.f_mem 2 (by omega)
            exact disjoint_left.mp (O.disjoint_adj 2) ha2 (by rw [hfi]; exact O.f_mem 3 (by omega))
        have hf3m2_not1 : f 3 (m - 2) ∉ B 1 := disjoint_left.mp hdisj13.symm (O.f_mem 3 (by omega))
        have harc0 : E (f 3 (m - 2)) (f 0 0) = true := by
          rw [h0_u2]
          exact ((O.chain 3).edge (m - 2) (by rw [O.B_card 3]; omega) (m - 1) (by rw [O.B_card 3]; omega)).mpr (by omega)
        have harc1 : E (f 3 (m - 2)) w3 = true := by
          rw [← hfj]
          exact ((O.twin 0 _ (O.f_mem_V 3 (by omega)) hf3m2_not0 hf3m2_not1 0 (by omega)).2).symm.trans harc0
        have hsame := card_le_one.mp ((O.cycle 3).incoming _ (O.I_sub_C 3 hw3_I3)).le
          (f 3 (m - 2)) (mem_inN.mpr ⟨O.f_mem_C 3 (by omega), harc1⟩)
          (f 3 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 3 (by omega), O.bridge_out 3⟩)
        have := O.f_inj 3 (by omega) (by omega) hsame
        omega
      · have hbr0 : E (f 1 (m - 1)) (f 0 0) = true := by
          have h := O.bridge_in 0; simpa only [hr0, show m - 1 + 1 - 1 = m - 1 by omega] using h
        have w1 : Walk E V (f 1 j) (f 1 (m - 1)) (m - 1 - j) := O.block_walk 1 (by omega) (by omega)
        have cyc : Walk E V (f 0 0) (f 0 0) ((m - 1 - j + 1) + 1) :=
          Walk.step (O.f_mem_V 1 hj) hbr3 (w1.snoc (O.f_mem_V 0 (by omega)) hbr0)
        exact O.free (f 0 0) _ (by omega) (by omega) cyc
    have hout : ∀ s, 0 ≤ s → s ≤ 3 → w3 ∉ B s := by
      intro s _ hs
      interval_cases s
      · exact hw3_not0
      · exact hw3_not1
      · exact hw3_not2
      · exact hw3_not3
    have harc_w3_3m : E w3 (f 3 (m - 1)) = true := by
      rw [← h0_u2]
      have hbr3' : E w3 (f 3 0) = true := by
        have h := O.bridge_in 3; simpa only [show r 3 + 1 - 1 = r 3 by omega] using h
      exact (twin_range21 O (O.f_mem_V 4 (by omega)) (by omega : 0 ≤ 3) hout 0 (by omega)).2.trans hbr3'
    have cyc : Walk E V (f 3 (m - 1)) (f 3 (m - 1)) 2 :=
      Walk.step (O.f_mem_V 4 (by omega)) (O.bridge_out 3)
        (Walk.step (O.f_mem_V 3 (by omega)) harc_w3_3m (Walk.refl _))
    exact O.free (f 3 (m - 1)) 2 (by omega) (by omega) cyc
  exact ⟨hr1, hr2, hshift, h0_u2.symm, hf1m_B3⟩

/-- **UNCONDITIONAL `q = 3, (3, 1), d = 2` ENDPOINT PINNING:**
At `q = 3, m = 3, k = 1`, if `(B 0 ∩ B 2).Nonempty`, then `r 0 ≠ 1` (hence `r 0 = 0 ∨ r 0 = 2`).
The middle offset `r 0 = 1` forces `B 0 = {f 2 2, f 3 1, f 2 0}`, `f 3 0 → f 1 1 → f 3 2`,
`w₃ := f 4 (r 3) ∉ B 0 ∪ B 1 ∪ B 2 ∪ B 3`, and the 2-cycle `f 2 0 (= f 0 2) ↔ w₃`! -/
theorem q3_k1_d2_r_endpoint (O : IsoOrbit 3 P 3 1 E V C B I f r)
    (h02 : (B 0 ∩ B 2).Nonempty) : r 0 = 0 ∨ r 0 = 2 := by
  have hr0b := O.r_bound 0
  by_contra hmid
  have hr0 : r 0 = 1 := by omega
  have hdisj13 : Disjoint (B 1) (B 3) := by
    apply disjoint_left.mpr
    intro x hx1 hx3
    have hbad := O.no_both_step_two_middle_offset h02 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩
    omega
  obtain ⟨_, hr01, h0_u2, _⟩ := O.step_two_r_eq_and_step_three_pin 0 h02
  change r 0 = r 1 at hr01
  change f 0 (3 - 1 - r 1) = f 3 (r 2) at h0_u2
  have hr1 : r 1 = 1 := hr01.symm.trans hr0
  rw [hr1] at h0_u2
  change f 0 1 = f 3 (r 2) at h0_u2
  have hr2b := O.r_bound 2
  have hw2_I : f 3 (r 2) ∈ I 2 := by simpa only [Nat.add_zero] using O.I_subinterval 2 0 (by omega)
  have hw2_not1 : f 3 (r 2) ∉ B 1 := disjoint_left.mp (O.I_disjoint_prev_B 1) hw2_I
  have hw2_not2 : f 3 (r 2) ∉ B 2 :=
    disjoint_left.mp (O.disjoint_adj 2).symm (O.I_subset_next_B 2 hw2_I)
  have harc_a_10 : E (f 3 (r 2)) (f 1 0) = true := by
    have hbr := O.bridge_in 2; rw [show r 2 + 1 - 1 = r 2 by omega] at hbr
    exact (O.twin 1 _ (O.f_mem_V 3 (by omega)) hw2_not1 hw2_not2 0 (by omega)).2.trans hbr
  have harc_1m_a : E (f 1 2) (f 3 (r 2)) = true :=
    (O.twin 1 _ (O.f_mem_V 3 (by omega)) hw2_not1 hw2_not2 2 (by omega)).1.trans (O.bridge_out 2)
  have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
  have hf10_not3 : f 1 0 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
  have hf12_not2 : f 1 2 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
  have hf12_not3 : f 1 2 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
  have h2_10 : E (f 2 (r 2)) (f 1 0) = true :=
    (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_not3 (r 2) (by omega)).1.trans harc_a_10
  have h12_2 : E (f 1 2) (f 2 (r 2)) = true :=
    (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf12_not2 hf12_not3 (r 2) (by omega)).2.trans harc_1m_a
  have hr2 : r 2 = 1 := by
    by_cases hmem0 : f 2 (r 2) ∈ B 0
    · obtain ⟨idx, hidx, hidxEq⟩ := (O.chain 0).index hmem0
      rw [O.B_card 0] at hidx
      have hmem2 : f 0 idx ∈ B 2 := by rw [hidxEq]; exact O.f_mem 2 (by omega)
      rcases O.step_two_mem_component 0 hidx hmem2 with ⟨_, hlt, heq⟩ | ⟨_, hge, heq⟩
      · change idx + r 1 + 1 < 3 at hlt
        change f 0 idx = f 2 (idx + r 1 + 1) at heq
        rw [hr1] at hlt heq
        have hidx0 : idx = 0 := by omega
        rw [hidx0] at hidxEq
        rw [← hidxEq] at h2_10
        have hbr0 : E (f 1 1) (f 0 0) = true := by
          have h := O.bridge_in 0; simpa only [hr0] using h
        have cyc : Walk E V (f 0 0) (f 0 0) 3 :=
          Walk.step (O.f_mem_V 1 (by omega)) h2_10
            (Walk.step (O.f_mem_V 1 (by omega))
              (((O.chain 1).edge 0 (by rw [O.B_card 1]; omega) 1 (by rw [O.B_card 1]; omega)).mpr rfl)
              (Walk.step (O.f_mem_V 0 (by omega)) hbr0 (Walk.refl _)))
        exact (O.free (f 0 0) 3 (by omega) le_rfl cyc).elim
      · change 3 ≤ idx + r 1 at hge
        change f 0 idx = f 2 (idx + r 1 - 3) at heq
        rw [hr1] at hge heq
        have hidx2 : idx = 2 := by omega
        rw [hidx2] at hidxEq
        rw [← hidxEq] at h12_2
        have hbr0 : E (f 0 2) (f 1 1) = true := by simpa only [hr0] using O.bridge_out 0
        have cyc : Walk E V (f 0 2) (f 0 2) 3 :=
          Walk.step (O.f_mem_V 1 (by omega)) hbr0
            (Walk.step (O.f_mem_V 1 (by omega))
              (((O.chain 1).edge 1 (by rw [O.B_card 1]; omega) 2 (by rw [O.B_card 1]; omega)).mpr rfl)
              (Walk.step (O.f_mem_V 0 (by omega)) h12_2 (Walk.refl _)))
        exact (O.free (f 0 2) 3 (by omega) le_rfl cyc).elim
    · have hnot1 : f 2 (r 2) ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.f_mem 2 (by omega))
      obtain ⟨x, hx⟩ := h02
      obtain ⟨hx0, hx2⟩ := mem_inter.mp hx
      rcases O.step_two_overlap_hits_endpoint 0 hx0 hx2 with h0 | hm1
      · obtain ⟨_, hf0_eq, _⟩ := (O.step_two_endpoint_pinning 0).1 h0
        change f 0 0 = f 2 (r 1 + 1) at hf0_eq; rw [hr1] at hf0_eq
        have h00 : E (f 2 (r 2)) (f 2 2) = true := by
          rw [← hf0_eq]
          exact (O.twin 0 _ (O.f_mem_V 2 (by omega)) hmem0 hnot1 0 (by omega)).2.trans h2_10
        have := ((O.chain 2).edge (r 2) (by rw [O.B_card 2]; omega) 2 (by rw [O.B_card 2]; omega)).mp h00
        omega
      · obtain ⟨_, hfm1_eq, _⟩ := (O.step_two_endpoint_pinning 0).2 hm1
        change f 0 2 = f 2 (r 1 - 1) at hfm1_eq; rw [hr1] at hfm1_eq
        have hm1' : E (f 2 0) (f 2 (r 2)) = true := by
          rw [← hfm1_eq]
          exact (O.twin 0 _ (O.f_mem_V 2 (by omega)) hmem0 hnot1 2 (by omega)).1.trans h12_2
        have := ((O.chain 2).edge 0 (by rw [O.B_card 2]; omega) (r 2) (by rw [O.B_card 2]; omega)).mp hm1'
        omega
  rw [hr2] at h0_u2
  -- Show f 0 2 ∈ B 2 ∨ B 3 and f 0 0 ∈ B 2 ∨ B 3!
  have hz_in : f 0 2 ∈ B 2 ∨ f 0 2 ∈ B 3 := by
    by_contra hnot
    have hnot2 : f 0 2 ∉ B 2 := fun h => hnot (Or.inl h)
    have hnot3 : f 0 2 ∉ B 3 := fun h => hnot (Or.inr h)
    have harc3 : E (f 3 1) (f 0 2) = true := by
      rw [← h0_u2]; exact ((O.chain 0).edge 1 (by rw [O.B_card 0]; omega) 2 (by rw [O.B_card 0]; omega)).mpr rfl
    have harc2 : E (f 2 1) (f 0 2) = true :=
      (O.twin 2 _ (O.f_mem_V 0 (by omega)) hnot2 hnot3 1 (by omega)).1.trans harc3
    have hw_I : f 2 1 ∈ I 1 := by simpa only [hr1, Nat.add_zero] using O.I_subinterval 1 0 (by omega)
    have hw_not0 : f 2 1 ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hw_I
    have hw_not1 : f 2 1 ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hw_I)
    have harc1 : E (f 2 1) (f 1 2) = true :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hw_not0 hw_not1 2 (by omega)).2).symm.trans harc2
    have hbr1 : E (f 2 1) (f 1 0) = true := by have h := O.bridge_in 1; simpa only [hr1] using h
    have hsame := card_le_one.mp ((O.cycle 1).heads _ (O.I_sub_C 1 hw_I)).le
      (f 1 2) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), harc1⟩)
      (f 1 0) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), hbr1⟩)
    have := O.f_inj 1 (by omega) (by omega) hsame
    omega
  have hy_in : f 0 0 ∈ B 2 ∨ f 0 0 ∈ B 3 := by
    by_contra hnot
    have hnot2 : f 0 0 ∉ B 2 := fun h => hnot (Or.inl h)
    have hnot3 : f 0 0 ∉ B 3 := fun h => hnot (Or.inr h)
    have harc3 : E (f 0 0) (f 3 1) = true := by
      rw [← h0_u2]; exact ((O.chain 0).edge 0 (by rw [O.B_card 0]; omega) 1 (by rw [O.B_card 0]; omega)).mpr rfl
    have harc2 : E (f 0 0) (f 2 1) = true :=
      (O.twin 2 _ (O.f_mem_V 0 (by omega)) hnot2 hnot3 1 (by omega)).2.trans harc3
    have hw_I : f 2 1 ∈ I 1 := by simpa only [hr1, Nat.add_zero] using O.I_subinterval 1 0 (by omega)
    have hw_not0 : f 2 1 ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hw_I
    have hw_not1 : f 2 1 ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hw_I)
    have harc1 : E (f 1 0) (f 2 1) = true :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hw_not0 hw_not1 0 (by omega)).1).symm.trans harc2
    have hbr1 : E (f 1 2) (f 2 1) = true := by simpa only [hr1] using O.bridge_out 1
    have hsame := card_le_one.mp ((O.cycle 1).incoming _ (O.I_sub_C 1 hw_I)).le
      (f 1 0) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), harc1⟩)
      (f 1 2) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), hbr1⟩)
    have := O.f_inj 1 (by omega) (by omega) hsame
    omega
  have hf11_not2 : f 1 1 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
  have hf11_not3 : f 1 1 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
  have hf11_I0 : f 1 1 ∈ I 0 := by simpa only [hr0, Nat.add_zero] using O.I_subinterval 0 0 (by omega)
  have h0_imp_2 : f 0 0 ∈ B 2 → f 0 2 ∈ B 2 := by
    intro h0
    obtain ⟨_, hf0_eq, _⟩ := (O.step_two_endpoint_pinning 0).1 h0
    change f 0 0 = f 2 (r 1 + 1) at hf0_eq; rw [hr1] at hf0_eq
    have hz_not3 : f 0 2 ∉ B 3 := by
      intro hz3
      obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hz3
      rw [O.B_card 3] at hj
      have harc : E (f 3 1) (f 3 j) = true := by
        rw [hfj, ← h0_u2]; exact ((O.chain 0).edge 1 (by rw [O.B_card 0]; omega) 2 (by rw [O.B_card 0]; omega)).mpr rfl
      have hjeq : j = 2 := ((O.chain 3).edge 1 (by rw [O.B_card 3]; omega) j (by rw [O.B_card 3]; exact hj)).mp harc
      have hzeq : f 0 2 = f 3 2 := hfj.symm.trans (congrArg (f 3) hjeq)
      have hbr0 : E (f 1 1) (f 2 2) = true := by
        have h := O.bridge_in 0; rw [hr0, hf0_eq] at h; exact h
      have harc3 : E (f 1 1) (f 0 2) = true := by
        rw [hzeq]; exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf11_not2 hf11_not3 2 (by omega)).2).symm.trans hbr0
      have hbr0' : E (f 1 1) (f 0 0) = true := by have h := O.bridge_in 0; simpa only [hr0] using h
      have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hf11_I0)).le
        (f 0 2) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), harc3⟩)
        (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
    exact hz_in.resolve_right hz_not3
  have h2_imp_0 : f 0 2 ∈ B 2 → f 0 0 ∈ B 2 := by
    intro h2
    obtain ⟨_, hfm1_eq, _⟩ := (O.step_two_endpoint_pinning 0).2 h2
    change f 0 2 = f 2 (r 1 - 1) at hfm1_eq; rw [hr1] at hfm1_eq
    have hy_not3 : f 0 0 ∉ B 3 := by
      intro hy3
      obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hy3
      rw [O.B_card 3] at hj
      have harc : E (f 3 j) (f 3 1) = true := by
        rw [hfj, ← h0_u2]; exact ((O.chain 0).edge 0 (by rw [O.B_card 0]; omega) 1 (by rw [O.B_card 0]; omega)).mpr rfl
      have hjeq := ((O.chain 3).edge j (by rw [O.B_card 3]; exact hj) 1 (by rw [O.B_card 3]; omega)).mp harc
      have hyeq : f 0 0 = f 3 0 := hfj.symm.trans (congrArg (f 3) (by omega : j = 0))
      have hbr0 : E (f 2 0) (f 1 1) = true := by
        have h := O.bridge_out 0; rw [hr0, hfm1_eq] at h; exact h
      have harc3 : E (f 0 0) (f 1 1) = true := by
        rw [hyeq]; exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf11_not2 hf11_not3 0 (by omega)).1).symm.trans hbr0
      have hbr0' : E (f 0 2) (f 1 1) = true := by simpa only [hr0] using O.bridge_out 0
      have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hf11_I0)).le
        (f 0 0) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), harc3⟩)
        (f 0 2) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
    exact hy_in.resolve_right hy_not3
  obtain ⟨x, hx⟩ := h02
  obtain ⟨hx0, hx2⟩ := mem_inter.mp hx
  have hboth : f 0 0 ∈ B 2 ∧ f 0 2 ∈ B 2 := by
    rcases O.step_two_overlap_hits_endpoint 0 hx0 hx2 with h0 | h2
    · exact ⟨h0, h0_imp_2 h0⟩
    · exact ⟨h2_imp_0 h2, h2⟩
  obtain ⟨_, hf00_eq, _⟩ := (O.step_two_endpoint_pinning 0).1 hboth.1
  obtain ⟨_, hf02_eq, _⟩ := (O.step_two_endpoint_pinning 0).2 hboth.2
  change f 0 0 = f 2 (r 1 + 1) at hf00_eq
  change f 0 2 = f 2 (r 1 - 1) at hf02_eq
  rw [hr1] at hf00_eq hf02_eq
  -- Now B 0 = {f 2 2, f 3 1, f 2 0} ⊆ B 2 ∪ B 3! Deduce f 3 0, f 3 2 ∉ B 0 ∪ B 1!
  have hf30_not0 : f 3 0 ∉ B 0 := by
    intro hmem
    obtain ⟨i, hi, hfi⟩ := (O.chain 0).index hmem
    rw [O.B_card 0] at hi
    interval_cases i
    · exact disjoint_left.mp (O.disjoint_adj 2) (by rw [← hfi, hf00_eq]; exact O.f_mem 2 (by omega))
        (O.f_mem 3 (by omega))
    · have := O.f_inj 3 (by omega) (by omega) (h0_u2.symm.trans hfi); omega
    · exact disjoint_left.mp (O.disjoint_adj 2) (by rw [← hfi, hf02_eq]; exact O.f_mem 2 (by omega))
        (O.f_mem 3 (by omega))
  have hf32_not0 : f 3 2 ∉ B 0 := by
    intro hmem
    obtain ⟨i, hi, hfi⟩ := (O.chain 0).index hmem
    rw [O.B_card 0] at hi
    interval_cases i
    · exact disjoint_left.mp (O.disjoint_adj 2) (by rw [← hfi, hf00_eq]; exact O.f_mem 2 (by omega))
        (O.f_mem 3 (by omega))
    · have := O.f_inj 3 (by omega) (by omega) (h0_u2.symm.trans hfi); omega
    · exact disjoint_left.mp (O.disjoint_adj 2) (by rw [← hfi, hf02_eq]; exact O.f_mem 2 (by omega))
        (O.f_mem 3 (by omega))
  have hf30_not1 : f 3 0 ∉ B 1 := disjoint_left.mp hdisj13.symm (O.f_mem 3 (by omega))
  have hf32_not1 : f 3 2 ∉ B 1 := disjoint_left.mp hdisj13.symm (O.f_mem 3 (by omega))
  have harc_30_11 : E (f 3 0) (f 1 1) = true := by
    have hch : E (f 3 0) (f 0 1) = true := by
      rw [h0_u2]; exact ((O.chain 3).edge 0 (by rw [O.B_card 3]; omega) 1 (by rw [O.B_card 3]; omega)).mpr rfl
    exact ((O.twin 0 _ (O.f_mem_V 3 (by omega)) hf30_not0 hf30_not1 1 (by omega)).2).symm.trans hch
  have harc_11_32 : E (f 1 1) (f 3 2) = true := by
    have hch : E (f 0 1) (f 3 2) = true := by
      rw [h0_u2]; exact ((O.chain 3).edge 1 (by rw [O.B_card 3]; omega) 2 (by rw [O.B_card 3]; omega)).mpr rfl
    exact ((O.twin 0 _ (O.f_mem_V 3 (by omega)) hf32_not0 hf32_not1 1 (by omega)).1).symm.trans hch
  -- Now kill via w3 := f 4 (r 3) ∈ I 3!
  let w3 := f 4 (r 3)
  have hr3b := O.r_bound 3
  have hw3_I3 : w3 ∈ I 3 := by simpa only [Nat.add_zero] using O.I_subinterval 3 0 (by omega)
  have hw3_not2 : w3 ∉ B 2 := disjoint_left.mp (O.I_disjoint_prev_B 2) hw3_I3
  have hw3_not3 : w3 ∉ B 3 := disjoint_left.mp (O.disjoint_adj 3).symm (O.I_subset_next_B 3 hw3_I3)
  have hw3_not0 : w3 ∉ B 0 := by
    intro hmem
    obtain ⟨i, hi, hfi⟩ := (O.chain 0).index hmem
    rw [O.B_card 0] at hi
    interval_cases i
    · exact hw3_not2 (by rw [← hfi, hf00_eq]; exact O.f_mem 2 (by omega))
    · exact hw3_not3 (by rw [← hfi, h0_u2]; exact O.f_mem 3 (by omega))
    · exact hw3_not2 (by rw [← hfi, hf02_eq]; exact O.f_mem 2 (by omega))
  have hw3_not1 : w3 ∉ B 1 := by
    intro hmem
    obtain ⟨j, hj, hfj⟩ := (O.chain 1).index hmem
    rw [O.B_card 1] at hj
    interval_cases j
    · -- w3 = f 1 0: 3-cycle f 1 0 → f 1 1 → f 3 2 → f 1 0!
      have hbr3 : E (f 3 2) (f 1 0) = true := by rw [hfj]; exact O.bridge_out 3
      have cyc : Walk E V (f 1 0) (f 1 0) 3 :=
        Walk.step (O.f_mem_V 1 (by omega))
          (((O.chain 1).edge 0 (by rw [O.B_card 1]; omega) 1 (by rw [O.B_card 1]; omega)).mpr rfl)
          (Walk.step (O.f_mem_V 3 (by omega)) harc_11_32
            (Walk.step (O.f_mem_V 1 (by omega)) hbr3 (Walk.refl _)))
      exact O.free (f 1 0) 3 (by omega) le_rfl cyc
    · -- w3 = f 1 1: 2-cycle f 1 1 → f 3 2 → f 1 1!
      have hbr3 : E (f 3 2) (f 1 1) = true := by rw [hfj]; exact O.bridge_out 3
      have cyc : Walk E V (f 1 1) (f 1 1) 2 :=
        Walk.step (O.f_mem_V 3 (by omega)) harc_11_32
          (Walk.step (O.f_mem_V 1 (by omega)) hbr3 (Walk.refl _))
      exact O.free (f 1 1) 2 (by omega) (by omega) cyc
    · -- w3 = f 1 2: 3-cycle f 1 1 → f 1 2 → f 3 0 → f 1 1!
      have hbr3 : E (f 1 2) (f 3 0) = true := by
        rw [hfj]; have h := O.bridge_in 3; simpa only [show r 3 + 1 - 1 = r 3 by omega] using h
      have cyc : Walk E V (f 1 1) (f 1 1) 3 :=
        Walk.step (O.f_mem_V 1 (by omega))
          (((O.chain 1).edge 1 (by rw [O.B_card 1]; omega) 2 (by rw [O.B_card 1]; omega)).mpr rfl)
          (Walk.step (O.f_mem_V 3 (by omega)) hbr3
            (Walk.step (O.f_mem_V 1 (by omega)) harc_30_11 (Walk.refl _)))
      exact O.free (f 1 1) 3 (by omega) le_rfl cyc
  have hout : ∀ s, 0 ≤ s → s ≤ 3 → w3 ∉ B s := by
    intro s _ hs
    interval_cases s
    · exact hw3_not0
    · exact hw3_not1
    · exact hw3_not2
    · exact hw3_not3
  have harc_20_w3 : E (f 2 0) w3 = true := by
    rw [← hf02_eq]
    exact (twin_range21 O (O.f_mem_V 4 (by omega)) (by omega : 0 ≤ 3) hout 2 (by omega)).1.trans (O.bridge_out 3)
  have harc_w3_20 : E w3 (f 2 0) = true := by
    have hbr3 : E w3 (f 3 0) = true := by
      have h := O.bridge_in 3; simpa only [show r 3 + 1 - 1 = r 3 by omega] using h
    exact (O.twin 2 w3 (O.f_mem_V 4 (by omega)) hw3_not2 hw3_not3 0 (by omega)).2.trans hbr3
  have cyc : Walk E V (f 2 0) (f 2 0) 2 :=
    Walk.step (O.f_mem_V 4 (by omega)) harc_20_w3
      (Walk.step (O.f_mem_V 2 (by omega)) harc_w3_20 (Walk.refl _))
  exact O.free (f 2 0) 2 (by omega) (by omega) cyc

/-- **HEADLINE THEOREM 3 (100% Unconditional `q = 3, (3, 1), d = 2` Closure!):**
Every `q = 3, (m, k) = (3, 1)` `IsoOrbit` with `(B 0 ∩ B 2).Nonempty` satisfies
`WeightedSD.SmallRow 3 E V` unconditionally! -/
theorem q3_k1_d2_smallRow (O : IsoOrbit 3 P 3 1 E V C B I f r)
    (small : WeightedSD.SmallerSmallRow 3 V.card)
    (h02 : (B 0 ∩ B 2).Nonempty) : WeightedSD.SmallRow 3 E V := by
  have hmin2 : ∀ s Δ, 1 ≤ Δ → Δ < 2 → Disjoint (B s) (B (s + Δ)) := by
    intro s Δ h1 h2
    have hΔ : Δ = 1 := by omega
    rw [hΔ]; exact O.disjoint_adj s
  obtain ⟨x, hx⟩ := h02
  obtain ⟨hx0, hx2⟩ := mem_inter.mp hx
  rcases O.q3_k1_d2_r_endpoint ⟨x, hx⟩ with hr0 | hr0
  · have h0 : f 0 0 ∈ B 2 := by
      rcases O.step_two_overlap_hits_endpoint 0 hx0 hx2 with h0 | hm1
      · exact h0
      · have hpos := ((O.step_two_endpoint_pinning 0).2 hm1).1
        have heq := (O.step_two_r_eq_and_step_three_pin 0 ⟨x, hx⟩).2.1
        change 1 ≤ r 1 at hpos; change r 0 = r 1 at heq; omega
    have hind : ∀ t, r t = 0 ∧ f t 0 ∈ B (t + 2) := by
      intro t
      induction t with
      | zero => exact ⟨hr0, h0⟩
      | succ t ih =>
        let O' := shiftBy21 O t
        have hstep := O'.k1_d2_step_plus21 (by simpa only [Nat.zero_add, Nat.add_comm 2 t] using ih.2)
          (by simpa only [Nat.zero_add] using ih.1)
        refine ⟨by simpa only [Nat.add_comm 1 t] using hstep.1, ?_⟩
        simpa only [show 1 + t = t + 1 by omega, show 3 + t = t + 1 + 2 by omega] using hstep.2.2.2.2
    have hglob : ∀ t, r t = 0 ∧ (∀ i < 3 - 1, f t i = f (t + 2) (i + 1)) ∧
        f (t + 2 + 1) 0 = f t (3 - 1) := by
      intro t
      let O' := shiftBy21 O t
      have hstep := O'.k1_d2_step_plus21
        (by simpa only [Nat.zero_add, Nat.add_comm 2 t] using (hind t).2)
        (by simpa only [Nat.zero_add] using (hind t).1)
      refine ⟨(hind t).1, fun i hi => ?_, ?_⟩
      · simpa only [Nat.zero_add, Nat.add_comm 2 t] using hstep.2.2.1 i hi
      · simpa only [Nat.zero_add, show 3 + t = t + 2 + 1 by omega] using hstep.2.2.2.1
    exact O.k1_smallRow_of_global_unit_shift_plus small le_rfl hmin2 hglob
  · have hm1 : f 0 2 ∈ B 2 := by
      rcases O.step_two_overlap_hits_endpoint 0 hx0 hx2 with h0 | hm1
      · have hlt := ((O.step_two_endpoint_pinning 0).1 h0).1
        have heq := (O.step_two_r_eq_and_step_three_pin 0 ⟨x, hx⟩).2.1
        change r 1 + 1 < 3 at hlt; change r 0 = r 1 at heq; omega
      · exact hm1
    have hind : ∀ t, r t = 2 ∧ f t 2 ∈ B (t + 2) := by
      intro t
      induction t with
      | zero => exact ⟨hr0, hm1⟩
      | succ t ih =>
        let O' := shiftBy21 O t
        have hstep := O'.k1_d2_step_minus21 (by simpa only [Nat.zero_add, Nat.add_comm 2 t] using ih.2)
          (by simpa only [Nat.zero_add] using ih.1)
        refine ⟨by simpa only [Nat.add_comm 1 t] using hstep.1, ?_⟩
        simpa only [show 1 + t = t + 1 by omega, show 3 + t = t + 1 + 2 by omega] using hstep.2.2.2.2
    have hglob : ∀ t, r t = 3 - 1 ∧ (∀ i < 3 - 1, f t (i + 1) = f (t + 2) i) ∧
        f (t + 2 + 1) (3 - 1) = f t 0 := by
      intro t
      let O' := shiftBy21 O t
      have hstep := O'.k1_d2_step_minus21
        (by simpa only [Nat.zero_add, Nat.add_comm 2 t] using (hind t).2)
        (by simpa only [Nat.zero_add] using (hind t).1)
      refine ⟨(hind t).1, fun i hi => ?_, ?_⟩
      · simpa only [Nat.zero_add, Nat.add_comm 2 t] using hstep.2.2.1 i hi
      · simpa only [Nat.zero_add, show 3 + t = t + 2 + 1 by omega] using hstep.2.2.2.1
    exact O.k1_smallRow_of_global_unit_shift_minus small le_rfl hmin2 hglob

/-- **COMPLETE INTER-BLOCK ARC STRUCTURE AT `q = 3, (3, 1), d ≥ 3, B d = B 0`:**
Forces `∀ s < d, r s = 1` AND all seven inter-block arc identities (`c_s → b_t`, `b_s → a_t`,
`a_s ↛ a_t, b_t, c_t`, `b_s ↛ c_t`, `c_s ↛ c_t`) for every `s ≠ t < d`! -/
theorem q3_k1_d3_eq_block_arcs (O : IsoOrbit 3 P 3 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hBd : B d = B 0) :
    (∀ s < d, r s = 1) ∧
    ∀ s < d, ∀ t < d, s ≠ t →
      E (f s 2) (f t 1) = true ∧ E (f s 1) (f t 0) = true ∧
      E (f s 0) (f t 0) = false ∧ E (f s 0) (f t 1) = false ∧
      E (f s 0) (f t 2) = false ∧ E (f s 1) (f t 2) = false ∧
      E (f s 2) (f t 2) = false := by
  have hdisj_d : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B s) (B t) := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · simpa only [Nat.add_sub_cancel' hlt.le] using hmin s (t - s) (by omega) (by omega)
    · have h := hmin t (s - t) (by omega) (by omega)
      rw [Nat.add_sub_cancel' (by omega : t ≤ s)] at h
      exact h.symm
  have hmid := (O.minimal_return_eq_even_q_false hd3 hBd hdisj_d).1
  have hrdm1 : r (d - 1) = 1 := by omega
  have hfd_eq : ∀ i < 3, f d i = f 0 i := fun i hi =>
    chain_unique (O.chain d) (hBd.symm ▸ O.chain 0) i (by rw [O.B_card d]; exact hi)
  have hf01_out : ∀ u, 1 ≤ u → u ≤ d - 1 → f 0 1 ∉ B u := fun u hu1 hu2 =>
    disjoint_left.mp (hdisj_d 0 (by omega) u (by omega) (by omega)) (O.f_mem 0 (by omega))
  have hdm1_out : E (f (d - 1) 2) (f 0 1) = true := by
    have h := O.bridge_out (d - 1)
    rw [show d - 1 + 1 = d by omega, hrdm1, hfd_eq 1 (by omega)] at h
    exact h
  have hdm1_in : E (f 0 1) (f (d - 1) 0) = true := by
    have h := O.bridge_in (d - 1)
    rw [show d - 1 + 1 = d by omega, hrdm1, hfd_eq 1 (by omega)] at h
    exact h
  -- For every 0 ≤ s < t < d: E (f s 1) (f t 0) = true and E (f t 2) (f s 1) = true!
  have hlt_arcs : ∀ s < d, ∀ t < d, s < t →
      E (f s 1) (f t 0) = true ∧ E (f t 2) (f s 1) = true := by
    intro s hs t ht hst
    have ht_out0 : E (f t 2) (f 0 1) = true :=
      (twin_range21 O (O.f_mem_V 0 (by omega)) (by omega : t ≤ d - 1)
        (fun u hu1 hu2 => hf01_out u (by omega) hu2) 2 (by omega)).1.trans hdm1_out
    have h0_int : E (f 0 1) (f t 0) = true :=
      (twin_range21 O (O.f_mem_V 0 (by omega)) (by omega : t ≤ d - 1)
        (fun u hu1 hu2 => hf01_out u (by omega) hu2) 0 (by omega)).2.trans hdm1_in
    have hft0_out : ∀ u, 0 ≤ u → u ≤ s → f t 0 ∉ B u := fun u _ hus =>
      disjoint_left.mp (hdisj_d u (by omega) t ht (by omega)).symm (O.f_mem t (by omega))
    have hft2_out : ∀ u, 0 ≤ u → u ≤ s → f t 2 ∉ B u := fun u _ hus =>
      disjoint_left.mp (hdisj_d u (by omega) t ht (by omega)).symm (O.f_mem t (by omega))
    exact ⟨((twin_range21 O (O.f_mem_V t (by omega)) (Nat.zero_le s) hft0_out 1 (by omega)).1).symm.trans h0_int,
      ((twin_range21 O (O.f_mem_V t (by omega)) (Nat.zero_le s) hft2_out 1 (by omega)).2).symm.trans ht_out0⟩
  -- Deduce r s = 1 for ALL s < d!
  have hr_all : ∀ s < d, r s = 1 := by
    intro s hs
    by_cases hlast : s = d - 1
    · rw [hlast]; exact hrdm1
    · have hrsb := O.r_bound s
      obtain ⟨hs1_t0, ht2_s1⟩ := hlt_arcs s hs (s + 1) (by omega) (by omega)
      by_cases h0 : r s = 0
      · have hbr : E (f (s + 1) 0) (f s 0) = true := by
          have h := O.bridge_in s; simpa only [h0] using h
        have cyc : Walk E V (f s 0) (f s 0) 3 :=
          Walk.step (O.f_mem_V s (by omega))
            (((O.chain s).edge 0 (by rw [O.B_card s]; omega) 1 (by rw [O.B_card s]; omega)).mpr rfl)
            (Walk.step (O.f_mem_V (s + 1) (by omega)) hs1_t0
              (Walk.step (O.f_mem_V s (by omega)) hbr (Walk.refl _)))
        exact (O.free (f s 0) 3 (by omega) le_rfl cyc).elim
      · by_cases h2 : r s = 2
        · have hbr : E (f s 2) (f (s + 1) 2) = true := by simpa only [h2] using O.bridge_out s
          have cyc : Walk E V (f s 1) (f s 1) 3 :=
            Walk.step (O.f_mem_V s (by omega))
              (((O.chain s).edge 1 (by rw [O.B_card s]; omega) 2 (by rw [O.B_card s]; omega)).mpr rfl)
              (Walk.step (O.f_mem_V (s + 1) (by omega)) hbr
                (Walk.step (O.f_mem_V s (by omega)) ht2_s1 (Walk.refl _)))
          exact (O.free (f s 1) 3 (by omega) le_rfl cyc).elim
        · omega
  -- Now get the reverse direction for 0 ≤ s < t < d via bridge s + twin (s+1..t)!
  have hgt_arcs : ∀ s < d, ∀ t < d, s < t →
      E (f s 2) (f t 1) = true ∧ E (f t 1) (f s 0) = true := by
    intro s hs t ht hst
    have hbr_out : E (f s 2) (f (s + 1) 1) = true := by
      simpa only [hr_all s hs] using O.bridge_out s
    have hbr_in : E (f (s + 1) 1) (f s 0) = true := by
      have h := O.bridge_in s; simpa only [hr_all s hs] using h
    have hfs2_out : ∀ u, s + 1 ≤ u → u ≤ t → f s 2 ∉ B u := fun u hu1 hu2 =>
      disjoint_left.mp (hdisj_d s hs u (by omega) (by omega)) (O.f_mem s (by omega))
    have hfs0_out : ∀ u, s + 1 ≤ u → u ≤ t → f s 0 ∉ B u := fun u hu1 hu2 =>
      disjoint_left.mp (hdisj_d s hs u (by omega) (by omega)) (O.f_mem s (by omega))
    exact ⟨((twin_range21 O (O.f_mem_V s (by omega)) (by omega : s + 1 ≤ t) hfs2_out 1 (by omega)).2).symm.trans hbr_out,
      ((twin_range21 O (O.f_mem_V s (by omega)) (by omega : s + 1 ≤ t) hfs0_out 1 (by omega)).1).symm.trans hbr_in⟩
  have hcb_ba : ∀ s < d, ∀ t < d, s ≠ t →
      E (f s 2) (f t 1) = true ∧ E (f s 1) (f t 0) = true := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · exact ⟨(hgt_arcs s hs t ht hlt).1, (hlt_arcs s hs t ht hlt).1⟩
    · have hgt : t < s := by omega
      exact ⟨(hlt_arcs t ht s hs hgt).2, (hgt_arcs t ht s hs hgt).2⟩
  refine ⟨hr_all, fun s hs t ht hne => ?_⟩
  obtain ⟨hcs_bt, hbs_at⟩ := hcb_ba s hs t ht hne
  obtain ⟨hct_bs, hbt_as⟩ := hcb_ba t ht s hs hne.symm
  have ha00 : E (f s 0) (f t 0) = false := by
    cases h : E (f s 0) (f t 0)
    · rfl
    · exfalso
      have cyc : Walk E V (f s 0) (f s 0) 3 :=
        Walk.step (O.f_mem_V t (by omega)) h
          (Walk.step (O.f_mem_V t (by omega))
            (((O.chain t).edge 0 (by rw [O.B_card t]; omega) 1 (by rw [O.B_card t]; omega)).mpr rfl)
            (Walk.step (O.f_mem_V s (by omega)) hbt_as (Walk.refl _)))
      exact O.free (f s 0) 3 (by omega) le_rfl cyc
  have ha01 : E (f s 0) (f t 1) = false := by
    cases h : E (f s 0) (f t 1)
    · rfl
    · exfalso
      have cyc : Walk E V (f s 0) (f s 0) 2 :=
        Walk.step (O.f_mem_V t (by omega)) h
          (Walk.step (O.f_mem_V s (by omega)) hbt_as (Walk.refl _))
      exact O.free (f s 0) 2 (by omega) (by omega) cyc
  have ha02 : E (f s 0) (f t 2) = false := by
    cases h : E (f s 0) (f t 2)
    · rfl
    · exfalso
      have hu_ex : ∃ u < d, u ≠ s ∧ u ≠ t := by
        by_cases h0 : 0 ≠ s ∧ 0 ≠ t
        · exact ⟨0, by omega, h0⟩
        · by_cases h1 : 1 ≠ s ∧ 1 ≠ t
          · exact ⟨1, by omega, h1⟩
          · exact ⟨2, by omega, by omega, by omega⟩
      obtain ⟨u, hu, hus, hut⟩ := hu_ex
      have hct_bu : E (f t 2) (f u 1) = true := (hcb_ba t ht u hu hut.symm).1
      have hbu_as : E (f u 1) (f s 0) = true := (hcb_ba u hu s hs hus).2
      have cyc : Walk E V (f s 0) (f s 0) 3 :=
        Walk.step (O.f_mem_V t (by omega)) h
          (Walk.step (O.f_mem_V u (by omega)) hct_bu
            (Walk.step (O.f_mem_V s (by omega)) hbu_as (Walk.refl _)))
      exact O.free (f s 0) 3 (by omega) le_rfl cyc
  have hb12 : E (f s 1) (f t 2) = false := by
    cases h : E (f s 1) (f t 2)
    · rfl
    · exfalso
      have cyc : Walk E V (f s 1) (f s 1) 2 :=
        Walk.step (O.f_mem_V t (by omega)) h
          (Walk.step (O.f_mem_V s (by omega)) hct_bs (Walk.refl _))
      exact O.free (f s 1) 2 (by omega) (by omega) cyc
  have hc22 : E (f s 2) (f t 2) = false := by
    cases h : E (f s 2) (f t 2)
    · rfl
    · exfalso
      have cyc : Walk E V (f s 2) (f s 2) 3 :=
        Walk.step (O.f_mem_V t (by omega)) h
          (Walk.step (O.f_mem_V s (by omega)) hct_bs
            (Walk.step (O.f_mem_V s (by omega))
              (((O.chain s).edge 1 (by rw [O.B_card s]; omega) 2 (by rw [O.B_card s]; omega)).mpr rfl)
              (Walk.refl _)))
      exact O.free (f s 2) 3 (by omega) le_rfl cyc
  exact ⟨hcs_bt, hbs_at, ha00, ha01, ha02, hb12, hc22⟩

/-- At `q = 3, (3, 1), d ≥ 3, B d = B 0`, if `f 0 0` has no out-neighbor outside `M = ⋃_{s<d} B s`,
then every `f t 0` (`t < d`) has `outN E V (f t 0) ⊆ {f t 1}`, immediately forcing `SmallRow 3 E V`! -/
theorem q3_k1_d3_eq_block_smallRow_of_no_exit (O : IsoOrbit 3 P 3 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hBd : B d = B 0)
    (hno_exit : ∀ w ∈ V \ (range d).biUnion B, E (f 0 0) w = false) :
    WeightedSD.SmallRow 3 E V := by
  have hdisj_d : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B s) (B t) := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · simpa only [Nat.add_sub_cancel' hlt.le] using hmin s (t - s) (by omega) (by omega)
    · have h := hmin t (s - t) (by omega) (by omega)
      rw [Nat.add_sub_cancel' (by omega : t ≤ s)] at h
      exact h.symm
  have harcs := (O.q3_k1_d3_eq_block_arcs hd3 hmin hBd).2
  apply smallRow_of_disjoint_unit_out_pairs (q := 3) (d := d)
    (a := fun t => f t 0) (b := fun t => f t 1) (by omega) hd3
    (fun t _ => O.f_mem_V t (by omega)) (fun t _ => O.f_mem_V t (by omega))
  · intro s hs t ht heq
    by_contra hne
    exact disjoint_left.mp (hdisj_d s hs t ht hne) (O.f_mem s (i := 0) (by omega)) (by rw [heq]; exact O.f_mem t (i := 0) (by omega))
  · intro s hs t ht heq
    by_contra hne
    exact disjoint_left.mp (hdisj_d s hs t ht hne) (O.f_mem s (i := 1) (by omega)) (by rw [heq]; exact O.f_mem t (i := 1) (by omega))
  · intro s hs t ht heq
    by_cases hst : s = t
    · rw [hst] at heq
      have := O.f_inj t (by omega) (by omega) heq; omega
    · exact disjoint_left.mp (hdisj_d s hs t ht hst) (O.f_mem s (i := 0) (by omega)) (by rw [heq]; exact O.f_mem t (i := 1) (by omega))
  · intro t ht u huV harc
    by_cases huM : u ∈ (range d).biUnion B
    · obtain ⟨s, hs, hus⟩ := mem_biUnion.mp huM
      rw [mem_range] at hs
      obtain ⟨j, hj, rfl⟩ := (O.chain s).index hus
      rw [O.B_card s] at hj
      by_cases hst : s = t
      · rw [hst] at harc
        have hj1 := ((O.chain t).edge 0 (by rw [O.B_card t]; omega) j (by rw [O.B_card t]; exact hj)).mp harc
        rw [hst, show j = 1 by omega]
      · exfalso
        have hts := harcs t ht s hs (Ne.symm hst)
        interval_cases j
        · exact Bool.noConfusion (harc.symm.trans hts.2.2.1)
        · exact Bool.noConfusion (harc.symm.trans hts.2.2.2.1)
        · exact Bool.noConfusion (harc.symm.trans hts.2.2.2.2.1)
    · exfalso
      have hout_u : ∀ s, 0 ≤ s → s ≤ t → u ∉ B s := fun s _ hst hmem =>
        huM (mem_biUnion.mpr ⟨s, mem_range.mpr (by omega), hmem⟩)
      have h0 : E (f 0 0) u = true :=
        (twin_range21 O huV (Nat.zero_le t) hout_u 0 (by omega)).1.trans harc
      exact Bool.noConfusion (h0.symm.trans (hno_exit u (mem_sdiff.mpr ⟨huV, huM⟩)))

/-- Dual of `q3_k1_d3_eq_block_smallRow_of_no_exit`: if `f 0 2` has no in-neighbor outside
`M = ⋃_{s<d} B s`, then `E^rev` has `d ≥ 3` disjoint unit-out pairs `(f t 2, f t 1)`, yielding
`SmallRow 3 E^rev V` and hence `SmallRow 3 E V` via `smallRow_reverse_of_smaller`! -/
theorem q3_k1_d3_eq_block_smallRow_of_no_entry (O : IsoOrbit 3 P 3 1 E V C B I f r)
    (small : WeightedSD.SmallerSmallRow 3 V.card)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hBd : B d = B 0)
    (hno_entry : ∀ w ∈ V \ (range d).biUnion B, E w (f 0 2) = false) :
    WeightedSD.SmallRow 3 E V := by
  have hdisj_d : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B s) (B t) := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · simpa only [Nat.add_sub_cancel' hlt.le] using hmin s (t - s) (by omega) (by omega)
    · have h := hmin t (s - t) (by omega) (by omega)
      rw [Nat.add_sub_cancel' (by omega : t ≤ s)] at h
      exact h.symm
  have harcs := (O.q3_k1_d3_eq_block_arcs hd3 hmin hBd).2
  have hrev : WeightedSD.SmallRow 3 (fun x y => E y x) V := by
    apply smallRow_of_disjoint_unit_out_pairs (q := 3) (d := d)
      (a := fun t => f t 2) (b := fun t => f t 1) (by omega) hd3
      (fun t _ => O.f_mem_V t (by omega)) (fun t _ => O.f_mem_V t (by omega))
    · intro s hs t ht heq
      by_contra hne
      exact disjoint_left.mp (hdisj_d s hs t ht hne) (O.f_mem s (i := 2) (by omega)) (by rw [heq]; exact O.f_mem t (i := 2) (by omega))
    · intro s hs t ht heq
      by_contra hne
      exact disjoint_left.mp (hdisj_d s hs t ht hne) (O.f_mem s (i := 1) (by omega)) (by rw [heq]; exact O.f_mem t (i := 1) (by omega))
    · intro s hs t ht heq
      by_cases hst : s = t
      · rw [hst] at heq
        have := O.f_inj t (by omega) (by omega) heq; omega
      · exact disjoint_left.mp (hdisj_d s hs t ht hst) (O.f_mem s (i := 2) (by omega)) (by rw [heq]; exact O.f_mem t (i := 1) (by omega))
    · intro t ht u huV harc
      change E u (f t 2) = true at harc
      by_cases huM : u ∈ (range d).biUnion B
      · obtain ⟨s, hs, hus⟩ := mem_biUnion.mp huM
        rw [mem_range] at hs
        obtain ⟨j, hj, rfl⟩ := (O.chain s).index hus
        rw [O.B_card s] at hj
        by_cases hst : s = t
        · rw [hst] at harc
          have hj1 := ((O.chain t).edge j (by rw [O.B_card t]; exact hj) 2 (by rw [O.B_card t]; omega)).mp harc
          rw [hst, show j = 1 by omega]
        · exfalso
          have hst_arcs := harcs s hs t ht hst
          interval_cases j
          · exact Bool.noConfusion (harc.symm.trans hst_arcs.2.2.2.2.1)
          · exact Bool.noConfusion (harc.symm.trans hst_arcs.2.2.2.2.2.1)
          · exact Bool.noConfusion (harc.symm.trans hst_arcs.2.2.2.2.2.2)
      · exfalso
        have hout_u : ∀ s, 0 ≤ s → s ≤ t → u ∉ B s := fun s _ hst hmem =>
          huM (mem_biUnion.mpr ⟨s, mem_range.mpr (by omega), hmem⟩)
        have h0 : E u (f 0 2) = true :=
          (twin_range21 O huV (Nat.zero_le t) hout_u 2 (by omega)).2.trans harc
        exact Bool.noConfusion (h0.symm.trans (hno_entry u (mem_sdiff.mpr ⟨huV, huM⟩)))
  exact WeightedSD.smallRow_reverse_of_smaller small O.free.reverse hrev

/-- Immediate corollary: when `M = ⋃_{s<d} B s = V`, `q = 3, (3, 1), d ≥ 3, B d = B 0` satisfies
`SmallRow 3 E V` unconditionally! -/
theorem q3_k1_d3_eq_block_smallRow_of_full (O : IsoOrbit 3 P 3 1 E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hBd : B d = B 0)
    (hfull : (range d).biUnion B = V) :
    WeightedSD.SmallRow 3 E V :=
  O.q3_k1_d3_eq_block_smallRow_of_no_exit hd3 hmin hBd fun w hw => by
    rw [hfull, sdiff_self] at hw
    exact (notMem_empty w hw).elim

/-- **HEADLINE THEOREM 4 (EXACT `q = 3, (3, 1)` FRONTIER DICHOTOMY):**
Closes 100% of `q = 3, (m, k) = (3, 1)` `IsoOrbit`s (`d = 2`, ALL `d ≥ 3` with `B d ≠ B 0`,
ALL `M = V`, and ALL `B d = B 0` lacking either an exterior exit from `f t₀ 0` OR an exterior
entry to `f t₀ 2`), leaving ONLY `d ≥ 3, B (t₀ + d) = B t₀, r ≡ 1` with `M ⊂ V` and simultaneous
exterior exit (`f t₀ 0 → w₁`) and entry (`w₂ → f t₀ 2`) witnesses! -/
theorem q3_k1_frontier (O : IsoOrbit 3 P 3 1 E V C B I f r)
    (small : WeightedSD.SmallerSmallRow 3 V.card) :
    WeightedSD.SmallRow 3 E V ∨
      ∃ d, 3 ≤ d ∧ (∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ))) ∧
        ∃ t₀, B (t₀ + d) = B t₀ ∧ (∀ s < d, r (s + t₀) = 1) ∧
          (∃ w₁ ∈ V \ (range d).biUnion (fun s => B (s + t₀)), E (f t₀ 0) w₁ = true) ∧
          (∃ w₂ ∈ V \ (range d).biUnion (fun s => B (s + t₀)), E w₂ (f t₀ 2) = true) := by
  classical
  have hP3 := O.period_ge_three
  have hex : ∃ d, 1 ≤ d ∧ ∃ t, (B t ∩ B (t + d)).Nonempty :=
    ⟨P, by omega, 0, ⟨f 0 0, mem_inter.mpr ⟨O.f_mem 0 (by omega), by
      rw [O.B_per 0]; exact O.f_mem 0 (by omega)⟩⟩⟩
  let d := Nat.find hex
  obtain ⟨hd1, t₀, ht₀⟩ := Nat.find_spec hex
  change (B t₀ ∩ B (t₀ + d)).Nonempty at ht₀
  have hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)) := by
    intro s Δ hΔ1 hΔd
    apply disjoint_left.mpr
    intro x hxs hxsΔ
    exact Nat.find_min hex hΔd ⟨hΔ1, s, ⟨x, mem_inter.mpr ⟨hxs, hxsΔ⟩⟩⟩
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd_eq : d = 1 := by omega
    rw [hd_eq] at ht₀
    obtain ⟨x, hx⟩ := ht₀
    exact disjoint_left.mp (O.disjoint_adj t₀) (mem_inter.mp hx).1 (mem_inter.mp hx).2
  let O' := shiftBy21 O t₀
  have hne' : (B (0 + t₀) ∩ B (d + t₀)).Nonempty := by
    simpa only [Nat.zero_add, Nat.add_comm d t₀] using ht₀
  by_cases hd_eq2 : d = 2
  · rw [hd_eq2] at hne'
    exact Or.inl (O'.q3_k1_d2_smallRow small hne')
  · have hd3 : 3 ≤ d := by omega
    have hmin' : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t₀)) (B (s + Δ + t₀)) := by
      intro s Δ h1 h2
      simpa only [show s + Δ + t₀ = s + t₀ + Δ by omega] using hmin (s + t₀) Δ h1 h2
    by_cases hBd : B (d + t₀) = B (0 + t₀)
    · by_cases hno_ex : ∀ w ∈ V \ (range d).biUnion (fun s => B (s + t₀)), E (f (0 + t₀) 0) w = false
      · exact Or.inl (O'.q3_k1_d3_eq_block_smallRow_of_no_exit hd3 hmin' hBd hno_ex)
      · by_cases hno_en : ∀ w ∈ V \ (range d).biUnion (fun s => B (s + t₀)), E w (f (0 + t₀) 2) = false
        · exact Or.inl (O'.q3_k1_d3_eq_block_smallRow_of_no_entry small hd3 hmin' hBd hno_en)
        · have hex1 : ∃ w₁ ∈ V \ (range d).biUnion (fun s => B (s + t₀)), E (f t₀ 0) w₁ = true := by
            by_contra hnone
            apply hno_ex
            intro w hw
            cases h : E (f (0 + t₀) 0) w
            · rfl
            · rw [Nat.zero_add] at h
              exact (hnone ⟨w, hw, h⟩).elim
          have hex2 : ∃ w₂ ∈ V \ (range d).biUnion (fun s => B (s + t₀)), E w₂ (f t₀ 2) = true := by
            by_contra hnone
            apply hno_en
            intro w hw
            cases h : E w (f (0 + t₀) 2)
            · rfl
            · rw [Nat.zero_add] at h
              exact (hnone ⟨w, hw, h⟩).elim
          have hr_eq := (O'.q3_k1_d3_eq_block_arcs hd3 hmin' hBd).1
          have hBd' : B (t₀ + d) = B t₀ := by simpa only [Nat.zero_add, Nat.add_comm d t₀] using hBd
          exact Or.inr ⟨d, hd3, hmin, t₀, hBd', hr_eq, hex1, hex2⟩
    · exact Or.inl (O'.k1_d3_proper_smallRow small hd3 hmin' hne' hBd)

end Q3K1Closure

end LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit


#print axioms LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure.marked_inter_not_subset
#print axioms LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure.marked_no_period_two
#print axioms LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure.marked_minimalPeriod_ge_three
#print axioms LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure.capstone_singleton_trade_saturated
#print axioms LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure.singleton_trade_exact_margins
#print axioms LeanCH.BR.Closure.CapstoneTradeAndQ3SatClosure.smallRow_of_disjoint_unit_out_pairs
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.k1_d3_next_block_ne_plus
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.k1_d3_next_block_ne_minus
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.k1_d3_proper_smallRow
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_d2_r_endpoint
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_d2_smallRow
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_d3_eq_block_arcs
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_d3_eq_block_smallRow_of_no_exit
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_d3_eq_block_smallRow_of_no_entry
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_d3_eq_block_smallRow_of_full
#print axioms LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit.q3_k1_frontier
