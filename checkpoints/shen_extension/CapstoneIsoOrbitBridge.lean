import checkpoints.shen_extension.FlatOrbitSaturation

/-!
# Capstone All-`Iso` Orbit Bridge, Step-2 Overlap Theory, `P ∈ {3, 4}` Even-`q` & Saturation Closure,
# and Universal Uniform-Module `SmallRow` Contraction (`CapstoneIsoOrbitBridge.lean`)

Complete, zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
module bridging Capstone's Factor 2a all-`Iso` periodic orbit directly to general (non-disjoint)
`IsoOrbit` structure, minimal-return even-`q` elimination, step-2 overlap classification,
unconditional `P = 3` and `P = 4` pairwise disjointness / even-`q` / saturation closure, and
universal uniform-module `SmallRow` contraction (eliminating the rolling circulant obstruction
family `C_{d*q + 1}(1, q + 1, …, (d - 1)*q + 1)`).

## Main Results (All-`q`, All `1 ≤ k ≤ m`, `m + k = q + 1`)
1. `chain_unique` & `copy_aligns_chains`:
   Uniqueness of induced directed-path ordering (`Chain E L f`), implying that ANY `Copy E V L R`
   between induced chains automatically aligns `fL i ↦ fR i` for all `i < L.card`.
2. `IsoOrbit` & `isoOrbit_of_capstone`:
   General (non-disjoint) periodic all-`Iso` orbit structure and direct constructor from Capstone's
   `PairedFamilyLoop.State F` / `repairGo` periodic orbit data, with automatic `3 ≤ P`
   (`IsoOrbit.period_ge_three`) and `Disjoint (I (t + 1)) (B t)` (`IsoOrbit.I_disjoint_prev_B`).
3. `IsoOrbit.minimal_return_eq_even_q_false` & `IsoOrbit.disjoint_even_q_false`:
   ANY minimal equal-block return loop `3 ≤ d`, `B d = B 0`, `B 0, …, B (d - 1)` pairwise disjoint
   (including figure-eight sub-orbits and all `DisjointOffsetOrbit`s!) forces
   `2 * r (d - 1) + (q + 1) = 2 * m`, hence `¬ Even q`.
4. `IsoOrbit.step_two_no_interior_overlap`, `IsoOrbit.step_two_overlap_hits_endpoint`,
   `IsoOrbit.step_two_endpoint_pinning`, `IsoOrbit.disjoint_step_two_of_disjoint_step_three`:
   - Every maximal contiguous overlap interval `[i₁, i₂]` of `B t ∩ B (t + 2)` must hit an
     endpoint (`i₁ = 0 ∨ i₂ = m - 1`).
   - `f t 0 ∈ B (t + 2)` forces `f t 0 = f (t + 2) (r (t + 1) + k)` AND
     `f (t + 3) (r (t + 2) + k - 1) ∈ B t`.
   - `f t (m - 1) ∈ B (t + 2)` forces `f t (m - 1) = f (t + 2) (r (t + 1) - 1)` AND
     `f (t + 3) (r (t + 2)) ∈ B t`.
   - Consequently `Disjoint (B t) (B (t + 3)) → Disjoint (B t) (B (t + 2))`.
5. Unconditional `P = 3` and `P = 4` Closure (ZERO pairwise-disjointness assumption!):
   - `IsoOrbit.pairwise_disjoint_P3`, `IsoOrbit.even_q_false_P3`.
   - `IsoOrbit.pairwise_disjoint_P4`, `IsoOrbit.even_q_false_P4`.
   - `capstone_saturated_of_disjoint_step_two` & `capstone_P4_saturated`:
     Connects directly to `FlatOrbitSaturation.frontier`: on any all-`Iso` periodic orbit where
     `Disjoint (B 0) (B 2)` (in particular, unconditionally at `P = 4`!), `BRsub.Sat q E X.V` and
     `∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v` hold.
6. Universal Uniform-Module `SmallRow` Contraction (Killing All Rolling Circulants `M_{d, q}`):
   - `smallRow_of_proper_uniform_module`: ANY proper uniform module `M ⊂ V` (`2 ≤ M.card`, `M ≠ V`)
     in a `QFree E V q` host with `SmallerSmallRow q V.card` immediately forces `SmallRow q E V`!
   - `smallRow_of_inRegular_host` & `smallRow_of_uniform_inRegular_module`:
     Any `d`-in-regular uniform module `M ⊆ V` with `1 + q * d ≤ M.card` (whether `M = V` or
     `M ⊂ V`!) forces `SmallRow q E V`.
   - `IsoOrbit.uniform_of_shift_connected` & `IsoOrbit.smallRow_of_shift_connected_orbit`:
     Whenever `B t ⊆ M` and the twin-shift relation `f t i ↦ f (t + 1) i` connects all vertices
     of `M` (as in every `k = 1` rolling circulant `C_{d*q + 1}(1, q + 1, …, (d - 1)*q + 1)`!),
     `M` is a uniform module in `V`, forcing `SmallRow q E V` when `M ≠ V` or `M` is `d`-in-regular.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.CapstoneIsoOrbitBridge

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation

/-! ### 1. Chain Uniqueness, Automatic `Copy` Alignment, and Cycle Bridges -/

private lemma chain_walk {E : CH.Digraph} {L : Finset ℕ} {fn : ℕ → ℕ}
    (hc : Chain E L fn) {a b : ℕ} (hab : a ≤ b) (hb : b < L.card) :
    Walk E L (fn a) (fn b) (b - a) := by
  apply BRq2.walk_between (m := b) _ hab le_rfl
  intro j hj
  exact ⟨hc.mem (by omega), (hc.edge j (by omega) (j + 1) (by omega)).mpr rfl⟩

/-- The directed-path indexing of an induced chain `L` is unique on `0 .. L.card - 1`. -/
theorem chain_unique {E : CH.Digraph} {L : Finset ℕ} {f g : ℕ → ℕ}
    (hf : Chain E L f) (hg : Chain E L g) :
    ∀ i < L.card, f i = g i := by
  intro i
  induction i with
  | zero =>
    intro h0
    obtain ⟨j, hj, hfj⟩ := hf.index (hg.mem h0)
    cases j with
    | zero => exact hfj
    | succ j' =>
      have harc : E (f j') (g 0) = true := hfj ▸ (hf.edge j' (by omega) (j' + 1) hj).mpr rfl
      obtain ⟨r, hr, hgr⟩ := hg.index (hf.mem (by omega : j' < L.card))
      rw [← hgr] at harc
      have := (hg.edge r hr 0 h0).mp harc
      omega
  | succ i ih =>
    intro hi
    have hprev : f i = g i := ih (by omega)
    have harc : E (g i) (f (i + 1)) = true :=
      hprev ▸ (hf.edge i (by omega) (i + 1) hi).mpr rfl
    obtain ⟨j, hj, hgj⟩ := hg.index (hf.mem hi)
    rw [← hgj] at harc
    have hjeq : j = i + 1 := (hg.edge i (by omega) j hj).mp harc
    exact hgj.symm.trans (congrArg g hjeq)

/-- Any `Copy E V L R` between two induced chains automatically aligns their chain indices. -/
theorem copy_aligns_chains {E : CH.Digraph} {V L R : Finset ℕ} {fL fR : ℕ → ℕ}
    (c : Copy E V L R) (hL : Chain E L fL) (hR : Chain E R fR) :
    L.card = R.card ∧ ∀ i (hi : i < L.card), (c.equiv ⟨fL i, hL.mem hi⟩ : ℕ) = fR i := by
  classical
  have hcard : L.card = R.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr c.equiv
  let g : ℕ → ℕ := fun i => if hi : i < L.card then (c.equiv ⟨fL i, hL.mem hi⟩ : ℕ) else 0
  have hg_val : ∀ i (hi : i < L.card), g i = (c.equiv ⟨fL i, hL.mem hi⟩ : ℕ) := by
    intro i hi
    simp only [g, hi, ↓reduceDIte]
  have hg_chain : Chain E R g := by
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hiL : i < L.card := by omega
        rw [hg_val i hiL]
        exact (c.equiv ⟨fL i, hL.mem hiL⟩).property
      · intro hxR
        let u : ↥L := c.equiv.symm ⟨x, hxR⟩
        obtain ⟨i, hi, hfi⟩ := hL.index u.property
        refine ⟨i, by omega, ?_⟩
        rw [hg_val i hi]
        have hu : (⟨fL i, hL.mem hi⟩ : ↥L) = u := Subtype.ext hfi
        rw [hu]
        exact congrArg Subtype.val (c.equiv.apply_symm_apply ⟨x, hxR⟩)
    · intro i hi j hj heq
      have hiL : i < L.card := by have := mem_range.mp hi; omega
      have hjL : j < L.card := by have := mem_range.mp hj; omega
      rw [hg_val i hiL, hg_val j hjL] at heq
      have hsub : (⟨fL i, hL.mem hiL⟩ : ↥L) = ⟨fL j, hL.mem hjL⟩ :=
        c.equiv.injective (Subtype.ext heq)
      exact hL.injective (mem_range.mpr hiL) (mem_range.mpr hjL) (congrArg Subtype.val hsub)
    · intro i hi j hj
      have hiL : i < L.card := by omega
      have hjL : j < L.card := by omega
      rw [hg_val i hiL, hg_val j hjL]
      have harcs := (c.arcs ⟨fL i, hL.mem hiL⟩ ⟨fL j, hL.mem hjL⟩).symm
      rw [harcs]
      exact hL.edge i hiL j hjL
  refine ⟨hcard, fun i hi => ?_⟩
  have huniq := chain_unique hg_chain hR i (by omega)
  exact (hg_val i hi).symm.trans huniq

/-- Any nonempty sub-chain `I ⊆ L` inside `Chain E L f` is a contiguous sub-interval `j ↦ f (r + j)`. -/
theorem chain_subinterval {E : CH.Digraph} {L I : Finset ℕ} {f g : ℕ → ℕ}
    (hL : Chain E L f) (hI : Chain E I g) (hsub : I ⊆ L) (hne : I.Nonempty) :
    ∃ r, r + I.card ≤ L.card ∧ ∀ j < I.card, g j = f (r + j) := by
  have hkpos : 0 < I.card := card_pos.mpr hne
  obtain ⟨r, hr, hr0⟩ := hL.index (hsub (hI.mem hkpos))
  have step : ∀ j, j < I.card → r + j < L.card ∧ g j = f (r + j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨by omega, hr0.symm⟩
    | succ j ih =>
      intro hj
      obtain ⟨hrj, hgj⟩ := ih (by omega)
      have harc : E (g j) (g (j + 1)) = true :=
        (hI.edge j (by omega) (j + 1) hj).mpr rfl
      obtain ⟨idx, hidx, hidxEq⟩ := hL.index (hsub (hI.mem hj))
      rw [hgj, ← hidxEq] at harc
      have heq : idx = (r + j) + 1 := (hL.edge (r + j) hrj idx hidx).mp harc
      exact ⟨by omega, by rw [← hidxEq, heq]; rfl⟩
  have hlast := (step (I.card - 1) (by omega)).1
  exact ⟨r, by omega, fun j hj => (step j hj).2⟩

/-- In a `(q + 1)`-cycle `A` partitioned into chains `A \ B` (`g`) and `A ∩ B` (`h`),
the exact bridges are `g (m - 1) → h 0` and `h (k - 1) → g 0`. -/
theorem cycle_chain_bridges {q : ℕ} {E : CH.Digraph} {V A B : Finset ℕ} {g h : ℕ → ℕ}
    (ca : Cycle E V q A)
    (hG : Chain E (A \ B) g) (hH : Chain E (A ∩ B) h)
    (hm : 0 < (A \ B).card) (hk : 0 < (A ∩ B).card) :
    E (g ((A \ B).card - 1)) (h 0) = true ∧ E (h ((A ∩ B).card - 1)) (g 0) = true := by
  let m := (A \ B).card
  let k := (A ∩ B).card
  constructor
  · have hgm_sd : g (m - 1) ∈ A \ B := hG.mem (by omega)
    have hgm_A : g (m - 1) ∈ A := (mem_sdiff.mp hgm_sd).1
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (outN E A (g (m - 1))).card by
      rw [ca.heads (g (m - 1)) hgm_A]; decide)
    obtain ⟨hvA, hgv⟩ := mem_outN.mp hv
    have hvB : v ∈ B := by
      by_contra hvnotB
      obtain ⟨j, hj, hgj⟩ := hG.index (mem_sdiff.mpr ⟨hvA, hvnotB⟩)
      rw [← hgj] at hgv
      have := (hG.edge (m - 1) (by omega) j hj).mp hgv
      omega
    obtain ⟨j, hj, hhj⟩ := hH.index (mem_inter.mpr ⟨hvA, hvB⟩)
    rw [← hhj] at hgv hvA
    have hj0 : j = 0 := by
      by_contra hne
      have hprev_mem : h (j - 1) ∈ A ∩ B := hH.mem (by omega)
      have hprev_arc : E (h (j - 1)) (h j) = true :=
        (hH.edge (j - 1) (by omega) j hj).mpr (by omega)
      have heq := card_le_one.mp (ca.incoming (h j) hvA).le
        (g (m - 1)) (mem_inN.mpr ⟨hgm_A, hgv⟩)
        (h (j - 1)) (mem_inN.mpr ⟨(mem_inter.mp hprev_mem).1, hprev_arc⟩)
      exact (mem_sdiff.mp hgm_sd).2 (heq ▸ (mem_inter.mp hprev_mem).2)
    simpa only [hj0] using hgv
  · have hhk_in : h (k - 1) ∈ A ∩ B := hH.mem (by omega)
    have hhk_A : h (k - 1) ∈ A := (mem_inter.mp hhk_in).1
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (outN E A (h (k - 1))).card by
      rw [ca.heads (h (k - 1)) hhk_A]; decide)
    obtain ⟨hvA, hhv⟩ := mem_outN.mp hv
    have hvnotB : v ∉ B := by
      intro hvB
      obtain ⟨j, hj, hhj⟩ := hH.index (mem_inter.mpr ⟨hvA, hvB⟩)
      rw [← hhj] at hhv
      have := (hH.edge (k - 1) (by omega) j hj).mp hhv
      omega
    obtain ⟨j, hj, hgj⟩ := hG.index (mem_sdiff.mpr ⟨hvA, hvnotB⟩)
    rw [← hgj] at hhv hvA
    have hj0 : j = 0 := by
      by_contra hne
      have hprev_mem : g (j - 1) ∈ A \ B := hG.mem (by omega)
      have hprev_arc : E (g (j - 1)) (g j) = true :=
        (hG.edge (j - 1) (by omega) j hj).mpr (by omega)
      have heq := card_le_one.mp (ca.incoming (g j) hvA).le
        (h (k - 1)) (mem_inN.mpr ⟨hhk_A, hhv⟩)
        (g (j - 1)) (mem_inN.mpr ⟨(mem_sdiff.mp hprev_mem).1, hprev_arc⟩)
      exact (mem_sdiff.mp hprev_mem).2 (heq ▸ (mem_inter.mp hhk_in).2)
    simpa only [hj0] using hhv

/-! ### 2. General (Non-Disjoint) `IsoOrbit` & Direct Capstone Constructor -/

/-- A general periodic all-`Iso` orbit of `(q + 1)`-cycles `C t`, private blocks `B t = C t \ C (t + 1)`
of size `m`, overlap intervals `I t = C t ∩ C (t + 1)` of size `k` (`1 ≤ k ≤ m`, `m + k = q + 1`),
induced chains `f t`, offsets `r t`, and adjacent twin contacts — WITHOUT assuming non-adjacent blocks
are disjoint. -/
structure IsoOrbit (q P m k : ℕ) (E : CH.Digraph) (V : Finset ℕ)
    (C B I : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) (r : ℕ → ℕ) : Prop where
  hq : 2 ≤ q
  hP_pos : 1 ≤ P
  hk : 1 ≤ k
  hkm : k ≤ m
  hsum : m + k = q + 1
  free : QFree E V q
  C_per : ∀ t, C (t + P) = C t
  B_per : ∀ t, B (t + P) = B t
  I_per : ∀ t, I (t + P) = I t
  f_per : ∀ t i, f (t + P) i = f t i
  r_per : ∀ t, r (t + P) = r t
  cycle : ∀ t, Cycle E V q (C t)
  B_eq : ∀ t, B t = C t \ C (t + 1)
  I_eq : ∀ t, I t = C t ∩ C (t + 1)
  B_card : ∀ t, (B t).card = m
  I_card : ∀ t, (I t).card = k
  disj_I : ∀ t, Disjoint (I t) (I (t + 1))
  chain : ∀ t, Chain E (B t) (f t)
  r_bound : ∀ t, r t + k ≤ m
  I_subinterval : ∀ t, ∀ j < k, f (t + 1) (r t + j) ∈ I t
  I_mem_subinterval : ∀ t, ∀ x ∈ I t, ∃ j < k, x = f (t + 1) (r t + j)
  bridge_out : ∀ t, E (f t (m - 1)) (f (t + 1) (r t)) = true
  bridge_in : ∀ t, E (f (t + 1) (r t + k - 1)) (f t 0) = true
  twin : ∀ t z, z ∈ V → z ∉ B t → z ∉ B (t + 1) → ∀ i < m,
    E (f t i) z = E (f (t + 1) i) z ∧ E z (f t i) = E z (f (t + 1) i)

private lemma iterate_add_period {α : Type*} (go : α → α) {x : α} {P : ℕ}
    (hper : go^[P] x = x) (t : ℕ) : go^[t + P] x = go^[t] x := by
  rw [Function.iterate_add_apply, hper]

private lemma iterate_mul_period {α : Type*} (go : α → α) {x : α} {P : ℕ}
    (hper : go^[P] x = x) (n : ℕ) : go^[n * P] x = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, iterate_add_period go hper, ih]

private lemma iterate_mod_period {α : Type*} (go : α → α) {x : α} {P : ℕ}
    (hper : go^[P] x = x) (t : ℕ) : go^[t % P] x = go^[t] x := by
  have hdiv : t = t % P + (t / P) * P := by
    have := Nat.div_add_mod t P
    rw [Nat.mul_comm] at this
    omega
  conv_rhs => rw [hdiv]
  rw [Function.iterate_add_apply, iterate_mul_period go hper]

/-- Direct bridge from Capstone's periodic `repairGo` all-`Iso` orbit (`hFlatOffset`,
`hFlatOrderedStep`, `FlatExchangeTriangle.copy_of_iso`) to a periodic `IsoOrbit`. -/
theorem isoOrbit_of_capstone {F : Finset (Finset ℕ)} {q m : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (free : QFree E V q)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) :
    let P := Function.minimalPeriod go a.val
    let k := q + 1 - m
    let C : ℕ → Finset ℕ := fun t => PairedFamilyLoop.previous (go^[t] a.val)
    let B : ℕ → Finset ℕ := fun t => RawRepairAlternative.gone (go^[t] a.val)
    let I : ℕ → Finset ℕ := fun t => C t ∩ C (t + 1)
    ∃ f r, IsoOrbit q P m k E V C B I f r := by
  classical
  intro P k C B I
  have hP_pos : 1 ≤ P := Function.minimalPeriod_pos_of_mem_periodicPts a.property
  have hret : go^[P] a.val = a.val := Function.isPeriodicPt_minimalPeriod go a.val
  have hnext_C : ∀ t, C (t + 1) = PairedFamilyLoop.current (go^[t] a.val) := by
    intro t
    dsimp only [C]
    rw [Function.iterate_succ_apply', join]
  have hB_eq : ∀ t, B t = C t \ C (t + 1) := by
    intro t
    dsimp only [B, RawRepairAlternative.gone]
    rw [hnext_C t]
  have hI_eq : ∀ t, I t = C t ∩ C (t + 1) := fun _ => rfl
  have hC_mod : ∀ t, C (t % P) = C t := fun t =>
    congrArg PairedFamilyLoop.previous (iterate_mod_period go hret t)
  have hB_mod : ∀ t, B (t % P) = B t := fun t =>
    congrArg RawRepairAlternative.gone (iterate_mod_period go hret t)
  have hI_mod : ∀ t, I (t % P) = I t := by
    intro t
    dsimp only [I]
    have h1 : C (t % P) = C t := hC_mod t
    have h2 : C (t % P + 1) = C (t + 1) := by
      rw [hnext_C, hnext_C, iterate_mod_period go hret t]
    rw [h1, h2]
  have hC_per : ∀ t, C (t + P) = C t := fun t => by
    rw [← hC_mod (t + P), Nat.add_mod_right, hC_mod]
  have hB_per : ∀ t, B (t + P) = B t := fun t => by
    rw [← hB_mod (t + P), Nat.add_mod_right, hB_mod]
  have hI_per : ∀ t, I (t + P) = I t := fun t => by
    rw [← hI_mod (t + P), Nat.add_mod_right, hI_mod]
  have hI_card : ∀ t, (I t).card = k := by
    intro t
    have hcnt := card_sdiff_add_card_inter (C t) (C (t + 1))
    rw [← hB_eq t, hConst t, (hCycle t).size] at hcnt
    dsimp only [k, I]
    omega
  have hk_pos : 1 ≤ k := by
    have hne := (hStep 0).2.1
    rw [← hnext_C 0] at hne
    have hpos := card_pos.mpr hne
    rw [show (C 0 ∩ C 1).card = k from hI_card 0] at hpos
    exact hpos
  have hm_le_q : m ≤ q := by
    have hcnt := card_sdiff_add_card_inter (C 0) (C 1)
    rw [← hB_eq 0, hConst 0, (hCycle 0).size] at hcnt
    have hne := (hStep 0).2.1
    rw [← hnext_C 0] at hne
    have hpos := card_pos.mpr hne
    omega
  have hsum : m + k = q + 1 := by dsimp only [k]; omega
  have hkm : k ≤ m := by dsimp only [k]; omega
  have hdisj_I : ∀ t, Disjoint (I t) (I (t + 1)) := by
    intro t
    have hd := (hStep t).1
    rw [← hnext_C t, ← hnext_C (t + 1)] at hd
    exact hd
  have hI_sub_B : ∀ t, I t ⊆ B (t + 1) := by
    intro t x hx
    rw [hB_eq (t + 1), mem_sdiff]
    refine ⟨(mem_inter.mp hx).2, fun hxc2 => ?_⟩
    exact disjoint_left.mp (hdisj_I t) hx (mem_inter.mpr ⟨(mem_inter.mp hx).2, hxc2⟩)
  -- Choose canonical chain f0 t on B t and g0 t on I t, then periodize via t % P.
  have hchainB0 : ∀ t, ∃ fn, Chain E (B t) fn := by
    intro t
    have h := (hStep t).2.2.1
    rw [← hnext_C t, ← hB_eq t] at h
    exact h
  have hchainI0 : ∀ t, ∃ gn, Chain E (I t) gn := by
    intro t
    have h := (hStep t).2.2.2.1
    rw [← hnext_C t] at h
    exact h
  choose f0 hf0 using hchainB0
  choose g0 hg0 using hchainI0
  let f : ℕ → ℕ → ℕ := fun t => f0 (t % P)
  let g : ℕ → ℕ → ℕ := fun t => g0 (t % P)
  have hf_chain : ∀ t, Chain E (B t) (f t) := fun t => by
    have := hf0 (t % P)
    rwa [hB_mod t] at this
  have hg_chain : ∀ t, Chain E (I t) (g t) := fun t => by
    have := hg0 (t % P)
    rwa [hI_mod t] at this
  have hsub_r : ∀ t, ∃ rt, rt + k ≤ m ∧ ∀ j < k, g t j = f (t + 1) (rt + j) := by
    intro t
    have hne : (I t).Nonempty := card_pos.mp (by rw [hI_card t]; omega)
    obtain ⟨rt, hrb, hreq⟩ := chain_subinterval (hf_chain (t + 1)) (hg_chain t) (hI_sub_B t) hne
    rw [hI_card t, hConst (t + 1)] at hrb
    rw [hI_card t] at hreq
    exact ⟨rt, hrb, hreq⟩
  choose r0 hr0_bound hr0_eq using hsub_r
  let r : ℕ → ℕ := fun t => r0 (t % P)
  have hr_bound : ∀ t, r t + k ≤ m := fun t => hr0_bound (t % P)
  have hr_eq : ∀ t, ∀ j < k, g t j = f (t + 1) (r t + j) := by
    intro t j hj
    have heq := hr0_eq (t % P) j hj
    have hnext_mod : (t % P + 1) % P = (t + 1) % P := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hf_eq : f (t % P + 1) = f (t + 1) := by
      dsimp only [f]
      rw [hnext_mod]
    have hg_eq : g (t % P) = g t := by
      dsimp only [g]
      rw [Nat.mod_mod]
    rw [hg_eq, hf_eq] at heq
    exact heq
  refine ⟨f, r, ?_⟩
  refine {
    hq := hq
    hP_pos := hP_pos
    hk := hk_pos
    hkm := hkm
    hsum := hsum
    free := free
    C_per := hC_per
    B_per := hB_per
    I_per := hI_per
    f_per := fun t i => by dsimp only [f]; rw [Nat.add_mod_right]
    r_per := fun t => by dsimp only [r]; rw [Nat.add_mod_right]
    cycle := hCycle
    B_eq := hB_eq
    I_eq := hI_eq
    B_card := hConst
    I_card := hI_card
    disj_I := hdisj_I
    chain := hf_chain
    r_bound := hr_bound
    I_subinterval := fun t j hj => by
      rw [← hr_eq t j hj]
      exact (hg_chain t).mem (by rw [hI_card t]; exact hj)
    I_mem_subinterval := fun t x hx => by
      obtain ⟨j, hj, hgj⟩ := (hg_chain t).index hx
      rw [hI_card t] at hj
      exact ⟨j, hj, hgj.symm.trans (hr_eq t j hj)⟩
    bridge_out := fun t => by
      have hb := cycle_chain_bridges (hCycle t) (hB_eq t ▸ hf_chain t) (hg_chain t)
        (by rw [← hB_eq t, hConst t]; omega) (by rw [hI_card t]; omega)
      have h1 := hb.1
      rw [← hB_eq t, hConst t, hr_eq t 0 (by omega), Nat.add_zero] at h1
      exact h1
    bridge_in := fun t => by
      have hb := cycle_chain_bridges (hCycle t) (hB_eq t ▸ hf_chain t) (hg_chain t)
        (by rw [← hB_eq t, hConst t]; omega) (by rw [hI_card t]; omega)
      have h2 := hb.2
      rw [show (C t ∩ C (t + 1)).card = k from hI_card t, hr_eq t (k - 1) (by omega),
        show r t + (k - 1) = r t + k - 1 by omega] at h2
      exact h2
    twin := fun t z hz hnotBt hnotBt1 i hi => by
      have hcopy_ne := (hStep t).2.2.2.2
      rw [← hnext_C t, ← hnext_C (t + 1), ← hB_eq t, ← hB_eq (t + 1)] at hcopy_ne
      obtain ⟨c⟩ := hcopy_ne
      have halign := (copy_aligns_chains c (hf_chain (t + 1)) (hf_chain t)).2 i
        (by rw [hConst (t + 1)]; exact hi)
      have hmem : z ∈ V \ (B (t + 1) ∪ B t) :=
        mem_sdiff.mpr ⟨hz, fun hu => (mem_union.mp hu).elim hnotBt1 hnotBt⟩
      have hcon := c.contacts z hmem ⟨f (t + 1) i, (hf_chain (t + 1)).mem (by rw [hConst (t + 1)]; exact hi)⟩
      have hcon1 : E z (f (t + 1) i) = E z (f t i) := by
        simpa only [halign] using hcon.1
      have hcon2 : E (f (t + 1) i) z = E (f t i) z := by
        simpa only [halign] using hcon.2
      exact ⟨hcon2.symm, hcon1.symm⟩
  }

namespace IsoOrbit

variable {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

lemma hm_pos (O : IsoOrbit q P m k E V C B I f r) : 1 ≤ m := le_trans O.hk O.hkm

lemma B_sub_C (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) : B t ⊆ C t := by
  rw [O.B_eq t]; exact sdiff_subset

lemma B_sub_V (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) : B t ⊆ V :=
  (O.B_sub_C t).trans (O.cycle t).sub

lemma I_sub_C (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) : I t ⊆ C t := by
  rw [O.I_eq t]; exact inter_subset_left

lemma I_sub_C_next (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) : I t ⊆ C (t + 1) := by
  rw [O.I_eq t]; exact inter_subset_right

lemma f_mem (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) {i : ℕ} (hi : i < m) :
    f t i ∈ B t :=
  (O.chain t).mem ((O.B_card t).symm ▸ hi)

lemma f_mem_C (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) {i : ℕ} (hi : i < m) :
    f t i ∈ C t :=
  O.B_sub_C t (O.f_mem t hi)

lemma f_mem_V (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) {i : ℕ} (hi : i < m) :
    f t i ∈ V :=
  O.B_sub_V t (O.f_mem t hi)

lemma f_inj (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) {i j : ℕ}
    (hi : i < m) (hj : j < m) (heq : f t i = f t j) : i = j :=
  (O.chain t).injective
    (mem_range.mpr ((O.B_card t).symm ▸ hi))
    (mem_range.mpr ((O.B_card t).symm ▸ hj))
    heq

lemma block_walk (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b < m) : Walk E V (f t a) (f t b) (b - a) :=
  (chain_walk (O.chain t) hab ((O.B_card t).symm ▸ hb)).mono (O.B_sub_V t)

/-- Cyclic shift of an `IsoOrbit` by `1` step. -/
theorem shift (O : IsoOrbit q P m k E V C B I f r) :
    IsoOrbit q P m k E V (fun t => C (t + 1)) (fun t => B (t + 1))
      (fun t => I (t + 1)) (fun t => f (t + 1)) (fun t => r (t + 1)) where
  hq := O.hq
  hP_pos := O.hP_pos
  hk := O.hk
  hkm := O.hkm
  hsum := O.hsum
  free := O.free
  C_per := fun t => by rw [show t + P + 1 = (t + 1) + P by omega, O.C_per]
  B_per := fun t => by rw [show t + P + 1 = (t + 1) + P by omega, O.B_per]
  I_per := fun t => by rw [show t + P + 1 = (t + 1) + P by omega, O.I_per]
  f_per := fun t i => by rw [show t + P + 1 = (t + 1) + P by omega, O.f_per]
  r_per := fun t => by rw [show t + P + 1 = (t + 1) + P by omega, O.r_per]
  cycle := fun t => O.cycle (t + 1)
  B_eq := fun t => O.B_eq (t + 1)
  I_eq := fun t => O.I_eq (t + 1)
  B_card := fun t => O.B_card (t + 1)
  I_card := fun t => O.I_card (t + 1)
  disj_I := fun t => O.disj_I (t + 1)
  chain := fun t => O.chain (t + 1)
  r_bound := fun t => O.r_bound (t + 1)
  I_subinterval := fun t => O.I_subinterval (t + 1)
  I_mem_subinterval := fun t => O.I_mem_subinterval (t + 1)
  bridge_out := fun t => O.bridge_out (t + 1)
  bridge_in := fun t => O.bridge_in (t + 1)
  twin := fun t => O.twin (t + 1)

/-- Adjacent blocks `B t` and `B (t + 1)` are always disjoint. -/
theorem disjoint_adj (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) :
    Disjoint (B t) (B (t + 1)) := by
  apply disjoint_left.mpr
  intro x hxt hxt1
  rw [O.B_eq t] at hxt
  exact (mem_sdiff.mp hxt).2 (O.B_sub_C (t + 1) hxt1)

/-- `I t ⊆ B (t + 1)` always (from `Disjoint (I t) (I (t + 1))`). -/
theorem I_subset_next_B (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) :
    I t ⊆ B (t + 1) := by
  intro x hx
  rw [O.B_eq (t + 1), mem_sdiff]
  refine ⟨O.I_sub_C_next t hx, fun hxc2 => ?_⟩
  exact disjoint_left.mp (O.disj_I t) hx (O.I_eq (t + 1) ▸ mem_inter.mpr ⟨O.I_sub_C_next t hx, hxc2⟩)

/-- `I (t + 1)` is ALWAYS disjoint from `B t` (a 3-line consequence of `Disjoint (I t) (I (t + 1))`). -/
theorem I_disjoint_prev_B (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) :
    Disjoint (I (t + 1)) (B t) := by
  apply disjoint_left.mpr
  intro x hxI hxB
  have hxC0 : x ∈ C t := O.B_sub_C t hxB
  have hxC1 : x ∈ C (t + 1) := O.I_sub_C (t + 1) hxI
  have hxIt : x ∈ I t := O.I_eq t ▸ mem_inter.mpr ⟨hxC0, hxC1⟩
  exact disjoint_left.mp (O.disj_I t) hxIt hxI

/-- Every `IsoOrbit` has period `3 ≤ P` (4-line proof from `disjoint_adj` and `I_disjoint_prev_B`). -/
theorem period_ge_three (O : IsoOrbit q P m k E V C B I f r) : 3 ≤ P := by
  have hP1 := O.hP_pos
  have hm := O.hm_pos
  have hk := O.hk
  by_contra hlt
  have h12 : P = 1 ∨ P = 2 := by omega
  rcases h12 with h1 | h2
  · have hB01 : B 1 = B 0 := by
      simpa only [Nat.zero_add, h1] using O.B_per 0
    have hmem : f 0 0 ∈ B 0 := O.f_mem 0 (by omega)
    exact disjoint_left.mp (O.disjoint_adj 0) hmem (hB01.symm ▸ hmem)
  · have hB02 : B 2 = B 0 := by
      simpa only [Nat.zero_add, h2] using O.B_per 0
    have hxI1 : f 2 (r 1) ∈ I 1 := by
      simpa only [Nat.add_zero] using O.I_subinterval 1 0 (by omega)
    have hxB0 : f 2 (r 1) ∈ B 0 := hB02 ▸ O.I_subset_next_B 1 hxI1
    exact disjoint_left.mp (O.I_disjoint_prev_B 0) hxI1 hxB0

/-! ### 3. Minimal Equal-Block Return Loop → `Even q → False` -/

private lemma twin_propagation_prefix (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hdisj : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B s) (B t))
    {z : ℕ} (hz : z ∈ B 0) :
    ∀ s, 1 ≤ s → s < d → ∀ i < m,
      E (f s i) z = E (f 1 i) z ∧ E z (f s i) = E z (f 1 i) := by
  intro s hs1 hsd
  induction s with
  | zero => omega
  | succ s ih =>
    intro i hi
    by_cases hs0 : s = 0
    · rw [hs0]; exact ⟨rfl, rfl⟩
    · have hprev := ih (by omega) (by omega) i hi
      have hns : z ∉ B s := disjoint_left.mp (hdisj 0 (by omega) s (by omega) (by omega)) hz
      have hns1 : z ∉ B (s + 1) := disjoint_left.mp (hdisj 0 (by omega) (s + 1) hsd (by omega)) hz
      have hstep := O.twin s z (O.B_sub_V 0 hz) hns hns1 i hi
      exact ⟨hstep.1.symm.trans hprev.1, hstep.2.symm.trans hprev.2⟩

private lemma mutual_bridge_squeeze (O : IsoOrbit q P m k E V C B I f r)
    {a b ra rb : ℕ} (hra : ra + k ≤ m) (hrb : rb + k ≤ m)
    (hab_out : E (f a (m - 1)) (f b ra) = true)
    (hab_in : E (f b (ra + k - 1)) (f a 0) = true)
    (hba_out : E (f b (m - 1)) (f a rb) = true)
    (hba_in : E (f a (rb + k - 1)) (f b 0) = true) :
    rb + ra + k = m := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hge : m ≤ rb + ra + k := by
    have w1 : Walk E V (f a 0) (f a (rb + k - 1)) (rb + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk a (Nat.zero_le _) (by omega)
    have w2 : Walk E V (f b 0) (f b (ra + k - 1)) (ra + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk b (Nat.zero_le _) (by omega)
    have cyc : Walk E V (f a 0) (f a 0) ((rb + k - 1 + 1) + (ra + k - 1 + 1)) :=
      (w1.snoc (O.f_mem_V b (by omega)) hba_in).append
        (w2.snoc (O.f_mem_V a (by omega)) hab_in)
    by_contra! hlt
    exact O.free (f a 0) _ (by omega) (by omega) cyc
  have hle : rb + ra + k ≤ m := by
    have w1 : Walk E V (f a rb) (f a (m - 1)) (m - 1 - rb) :=
      O.block_walk a (by omega) (by omega)
    have w2 : Walk E V (f b ra) (f b (m - 1)) (m - 1 - ra) :=
      O.block_walk b (by omega) (by omega)
    have cyc : Walk E V (f a rb) (f a rb) ((m - 1 - rb + 1) + (m - 1 - ra + 1)) :=
      (w1.snoc (O.f_mem_V b (by omega)) hab_out).append
        (w2.snoc (O.f_mem_V a (by omega)) hba_out)
    by_contra! hgt
    exact O.free (f a rb) _ (by omega) (by omega) cyc
  omega

/-- ANY equal-block return loop `3 ≤ d`, `B d = B 0`, with `B 0, …, B (d - 1)` pairwise disjoint
(including figure-eight sub-orbits and all pairwise-disjoint orbits!) forces
`2 * r (d - 1) + (q + 1) = 2 * m` and therefore `¬ Even q`. -/
theorem minimal_return_eq_even_q_false (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d) (hBd : B d = B 0)
    (hdisj : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B s) (B t)) :
    2 * r (d - 1) + (q + 1) = 2 * m ∧ ¬ Even q := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hrb := O.r_bound (d - 1)
  -- Since B d = B 0, chain_unique aligns f d i = f 0 i for all i < m.
  have hfd : ∀ i < m, f d i = f 0 i := fun i hi =>
    chain_unique (hBd ▸ O.chain d) (O.chain 0) i ((O.B_card 0).symm ▸ hi)
  have hd_succ : d - 1 + 1 = d := by omega
  let r' := r (d - 1)
  -- Bridges from B (d - 1) to B 0 (= B d) at offset r'.
  have hdm1_0_out : E (f (d - 1) (m - 1)) (f 0 r') = true := by
    have h := O.bridge_out (d - 1)
    rw [hd_succ, hfd r' (by omega)] at h
    exact h
  have hdm1_0_in : E (f 0 (r' + k - 1)) (f (d - 1) 0) = true := by
    have h := O.bridge_in (d - 1)
    rw [hd_succ, hfd (r' + k - 1) (by omega)] at h
    exact h
  -- Propagate B (d - 1) → B 0 across B 0 ↔ B 1 via twin 0 (since B (d - 1) ∩ (B 0 ∪ B 1) = ∅).
  have hdm1_1_out : E (f (d - 1) (m - 1)) (f 1 r') = true := by
    have hz := O.f_mem (d - 1) (by omega : m - 1 < m)
    have h0 : f (d - 1) (m - 1) ∉ B 0 :=
      disjoint_left.mp (hdisj (d - 1) (by omega) 0 (by omega) (by omega)) hz
    have h1 : f (d - 1) (m - 1) ∉ B 1 :=
      disjoint_left.mp (hdisj (d - 1) (by omega) 1 (by omega) (by omega)) hz
    exact ((O.twin 0 _ (O.B_sub_V (d - 1) hz) h0 h1 r' (by omega)).2).symm.trans hdm1_0_out
  have hdm1_1_in : E (f 1 (r' + k - 1)) (f (d - 1) 0) = true := by
    have hz := O.f_mem (d - 1) (by omega : 0 < m)
    have h0 : f (d - 1) 0 ∉ B 0 :=
      disjoint_left.mp (hdisj (d - 1) (by omega) 0 (by omega) (by omega)) hz
    have h1 : f (d - 1) 0 ∉ B 1 :=
      disjoint_left.mp (hdisj (d - 1) (by omega) 1 (by omega) (by omega)) hz
    exact ((O.twin 0 _ (O.B_sub_V (d - 1) hz) h0 h1 (r' + k - 1) (by omega)).1).symm.trans hdm1_0_in
  -- Propagate B (d - 1) → B 0 down to B 1 → B 0 via twin_propagation_prefix on B 0.
  have h1_0_out : E (f 1 (m - 1)) (f 0 r') = true :=
    ((O.twin_propagation_prefix hdisj (O.f_mem 0 (by omega : r' < m)) (d - 1) (by omega) (by omega)
      (m - 1) (by omega)).1).symm.trans hdm1_0_out
  have h1_0_in : E (f 0 (r' + k - 1)) (f 1 0) = true :=
    ((O.twin_propagation_prefix hdisj (O.f_mem 0 (by omega : r' + k - 1 < m)) (d - 1) (by omega) (by omega)
      0 (by omega)).2).symm.trans hdm1_0_in
  -- Propagate B 1 → B 0 (= B d) across B (d - 1) ↔ B d via twin (d - 1) (since B 1 ∩ (B (d - 1) ∪ B d) = ∅).
  have h1_dm1_out : E (f 1 (m - 1)) (f (d - 1) r') = true := by
    have hz := O.f_mem 1 (by omega : m - 1 < m)
    have hdm : f 1 (m - 1) ∉ B (d - 1) :=
      disjoint_left.mp (hdisj 1 (by omega) (d - 1) (by omega) (by omega)) hz
    have hdd : f 1 (m - 1) ∉ B (d - 1 + 1) := by
      rw [hd_succ, hBd]
      exact disjoint_left.mp (hdisj 1 (by omega) 0 (by omega) (by omega)) hz
    have ht := (O.twin (d - 1) _ (O.B_sub_V 1 hz) hdm hdd r' (by omega)).2
    rw [hd_succ, hfd r' (by omega)] at ht
    exact ht.trans h1_0_out
  have h1_dm1_in : E (f (d - 1) (r' + k - 1)) (f 1 0) = true := by
    have hz := O.f_mem 1 (by omega : 0 < m)
    have hdm : f 1 0 ∉ B (d - 1) :=
      disjoint_left.mp (hdisj 1 (by omega) (d - 1) (by omega) (by omega)) hz
    have hdd : f 1 0 ∉ B (d - 1 + 1) := by
      rw [hd_succ, hBd]
      exact disjoint_left.mp (hdisj 1 (by omega) 0 (by omega) (by omega)) hz
    have ht := (O.twin (d - 1) _ (O.B_sub_V 1 hz) hdm hdd (r' + k - 1) (by omega)).1
    rw [hd_succ, hfd (r' + k - 1) (by omega)] at ht
    exact ht.trans h1_0_in
  -- Squeeze B (d - 1) and B 1.
  have hsq : r' + r' + k = m :=
    O.mutual_bridge_squeeze hrb hrb hdm1_1_out hdm1_1_in h1_dm1_out h1_dm1_in
  have hpar : 2 * r' + (q + 1) = 2 * m := by omega
  refine ⟨hpar, ?_⟩
  rintro ⟨t, ht⟩
  omega

/-- Any pairwise-disjoint `IsoOrbit` contradicts `Even q`. -/
theorem disjoint_even_q_false (O : IsoOrbit q P m k E V C B I f r)
    (hdisj : ∀ s < P, ∀ t < P, s ≠ t → Disjoint (B s) (B t)) :
    ¬ Even q :=
  (O.minimal_return_eq_even_q_false O.period_ge_three (by simpa only [Nat.zero_add] using O.B_per 0) hdisj).2

/-! ### 4. Step-2 Overlap Theory & Unconditional `P = 3`, `P = 4` Closure -/

/-- On any contiguous interval `[i₁, i₂]` of `B t` lying inside `B (t + 2)`, the induced chain
`B (t + 2)` shifts all indices by a constant offset `j₁ - i₁`. -/
theorem step_two_interval_shift (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) (hi₂ : i₂ < m)
    (hmem : ∀ i, i₁ ≤ i → i ≤ i₂ → f t i ∈ B (t + 2)) :
    ∃ j₁, j₁ + (i₂ - i₁) < m ∧ ∀ u ≤ i₂ - i₁, f t (i₁ + u) = f (t + 2) (j₁ + u) := by
  obtain ⟨j₁, hj₁, hfj₁⟩ := (O.chain (t + 2)).index (hmem i₁ le_rfl hle)
  rw [O.B_card (t + 2)] at hj₁
  have step : ∀ u, u ≤ i₂ - i₁ → j₁ + u < m ∧ f t (i₁ + u) = f (t + 2) (j₁ + u) := by
    intro u
    induction u with
    | zero =>
      intro _
      exact ⟨by omega, hfj₁.symm⟩
    | succ u ih =>
      intro hu
      obtain ⟨hju, hfu⟩ := ih (by omega)
      have harc : E (f t (i₁ + u)) (f t (i₁ + u + 1)) = true :=
        ((O.chain t).edge (i₁ + u) (by rw [O.B_card t]; omega) (i₁ + u + 1)
          (by rw [O.B_card t]; omega)).mpr rfl
      obtain ⟨idx, hidx, hidxEq⟩ := (O.chain (t + 2)).index (hmem (i₁ + u + 1) (by omega) (by omega))
      rw [O.B_card (t + 2)] at hidx
      rw [hfu, ← hidxEq] at harc
      have heq : idx = j₁ + u + 1 :=
        ((O.chain (t + 2)).edge (j₁ + u) (by rw [O.B_card (t + 2)]; exact hju) idx
          (by rw [O.B_card (t + 2)]; exact hidx)).mp harc
      exact ⟨by omega, by rw [← add_assoc, ← add_assoc, ← hidxEq, heq]⟩
  exact ⟨j₁, (step (i₂ - i₁) le_rfl).1, fun u hu => (step u hu).2⟩

/-- Left-boundary squeeze for `B t ∩ B (t + 2)`: if `0 < i₁`, `f t (i₁ - 1) ∉ B (t + 2)`, and
`f t i₁ = f (t + 2) j₁`, then `j₁ ≤ i₁`, and if `j₁ = i₁` then `r t + k ≤ i₁`. -/
theorem step_two_left_boundary (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    {i₁ j₁ : ℕ} (hi₁_pos : 0 < i₁) (hi₁ : i₁ < m) (hj₁ : j₁ < m)
    (hout : f t (i₁ - 1) ∉ B (t + 2)) (heq : f t i₁ = f (t + 2) j₁) :
    j₁ ≤ i₁ ∧ (j₁ = i₁ → r t + k ≤ i₁) := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hrt := O.r_bound t
  have hrt1 := O.r_bound (t + 1)
  -- Arc y = f t (i₁ - 1) → f (t + 1) j₁ via twin (t + 1).
  have hy_mem : f t (i₁ - 1) ∈ B t := O.f_mem t (by omega)
  have hy_not1 : f t (i₁ - 1) ∉ B (t + 1) := disjoint_left.mp (O.disjoint_adj t) hy_mem
  have hy_arc2 : E (f t (i₁ - 1)) (f (t + 2) j₁) = true := by
    rw [← heq]
    exact ((O.chain t).edge (i₁ - 1) (by rw [O.B_card t]; omega) i₁
      (by rw [O.B_card t]; exact hi₁)).mpr (by omega)
  have hy_arc1 : E (f t (i₁ - 1)) (f (t + 1) j₁) = true :=
    (O.twin (t + 1) (f t (i₁ - 1)) (O.B_sub_V t hy_mem) hy_not1 hout j₁ hj₁).2.trans hy_arc2
  -- Arc w_ret = f (t + 2) (r (t + 1) + k - 1) → f t 0 via twin t (since w_ret ∈ I (t + 1)).
  have hw_I : f (t + 2) (r (t + 1) + k - 1) ∈ I (t + 1) := by
    have h := O.I_subinterval (t + 1) (k - 1) (by omega)
    simpa only [show r (t + 1) + (k - 1) = r (t + 1) + k - 1 by omega] using h
  have hw_not0 : f (t + 2) (r (t + 1) + k - 1) ∉ B t :=
    disjoint_left.mp (O.I_disjoint_prev_B t) hw_I
  have hw_not1 : f (t + 2) (r (t + 1) + k - 1) ∉ B (t + 1) :=
    disjoint_left.mp (O.disjoint_adj (t + 1)).symm (O.I_subset_next_B (t + 1) hw_I)
  have hw_arc0 : E (f (t + 2) (r (t + 1) + k - 1)) (f t 0) = true :=
    (O.twin t _ (O.f_mem_V (t + 2) (by omega)) hw_not0 hw_not1 0 (by omega)).2.trans (O.bridge_in (t + 1))
  constructor
  · -- 6-piece closed walk of length m + k + i₁ - j₁ = (q + 1) + (i₁ - j₁).
    by_contra! hgt
    have w1 : Walk E V (f t 0) (f t (i₁ - 1)) (i₁ - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk t (Nat.zero_le _) (by omega)
    have w2 : Walk E V (f (t + 1) j₁) (f (t + 1) (m - 1)) (m - 1 - j₁) :=
      O.block_walk (t + 1) (by omega) (by omega)
    have w3 : Walk E V (f (t + 2) (r (t + 1))) (f (t + 2) (r (t + 1) + k - 1)) (k - 1) := by
      simpa only [show r (t + 1) + k - 1 - r (t + 1) = k - 1 by omega] using
        O.block_walk (t + 2) (a := r (t + 1)) (b := r (t + 1) + k - 1) (by omega) (by omega)
    have cyc : Walk E V (f t 0) (f t 0)
        (((i₁ - 1 + 1) + (m - 1 - j₁ + 1)) + (k - 1 + 1)) :=
      ((w1.snoc (O.f_mem_V (t + 1) hj₁) hy_arc1).append
        (w2.snoc (O.f_mem_V (t + 2) (by omega)) (O.bridge_out (t + 1)))).append
        (w3.snoc (O.f_mem_V t (by omega)) hw_arc0)
    exact O.free (f t 0) _ (by omega) (by omega) cyc
  · -- When j₁ = i₁, 4-piece C t closed walk of length r t + k ≤ m ≤ q if i₁ < r t + k.
    intro heq_idx
    by_contra! hlt
    have w1 : Walk E V (f t 0) (f t (i₁ - 1)) (i₁ - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk t (Nat.zero_le _) (by omega)
    have w2 : Walk E V (f (t + 1) j₁) (f (t + 1) (r t + k - 1)) (r t + k - 1 - j₁) :=
      O.block_walk (t + 1) (by omega) (by omega)
    have cyc : Walk E V (f t 0) (f t 0) ((i₁ - 1 + 1) + (r t + k - 1 - j₁ + 1)) :=
      (w1.snoc (O.f_mem_V (t + 1) hj₁) hy_arc1).append
        (w2.snoc (O.f_mem_V t (by omega)) (O.bridge_in t))
    exact O.free (f t 0) _ (by omega) (by omega) cyc

/-- Right-boundary squeeze for `B t ∩ B (t + 2)`: if `i₂ + 1 < m`, `f t (i₂ + 1) ∉ B (t + 2)`, and
`f t i₂ = f (t + 2) j₂`, then `i₂ ≤ j₂`, and if `j₂ = i₂` then `i₂ < r t`. -/
theorem step_two_right_boundary (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    {i₂ j₂ : ℕ} (hi₂ : i₂ + 1 < m) (hj₂ : j₂ < m)
    (hout : f t (i₂ + 1) ∉ B (t + 2)) (heq : f t i₂ = f (t + 2) j₂) :
    i₂ ≤ j₂ ∧ (j₂ = i₂ → i₂ < r t) := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hrt := O.r_bound t
  have hrt1 := O.r_bound (t + 1)
  -- Arc f (t + 1) j₂ → y' = f t (i₂ + 1) via twin (t + 1).
  have hy_mem : f t (i₂ + 1) ∈ B t := O.f_mem t hi₂
  have hy_not1 : f t (i₂ + 1) ∉ B (t + 1) := disjoint_left.mp (O.disjoint_adj t) hy_mem
  have hy_arc2 : E (f (t + 2) j₂) (f t (i₂ + 1)) = true := by
    rw [← heq]
    exact ((O.chain t).edge i₂ (by rw [O.B_card t]; omega) (i₂ + 1)
      (by rw [O.B_card t]; exact hi₂)).mpr rfl
  have hy_arc1 : E (f (t + 1) j₂) (f t (i₂ + 1)) = true :=
    (O.twin (t + 1) (f t (i₂ + 1)) (O.B_sub_V t hy_mem) hy_not1 hout j₂ hj₂).1.trans hy_arc2
  -- Arc f t (m - 1) → w_ex = f (t + 2) (r (t + 1)) via twin t (since w_ex ∈ I (t + 1)).
  have hw_I : f (t + 2) (r (t + 1)) ∈ I (t + 1) := by
    simpa only [Nat.add_zero] using O.I_subinterval (t + 1) 0 (by omega)
  have hw_not0 : f (t + 2) (r (t + 1)) ∉ B t :=
    disjoint_left.mp (O.I_disjoint_prev_B t) hw_I
  have hw_not1 : f (t + 2) (r (t + 1)) ∉ B (t + 1) :=
    disjoint_left.mp (O.disjoint_adj (t + 1)).symm (O.I_subset_next_B (t + 1) hw_I)
  have hw_arc0 : E (f t (m - 1)) (f (t + 2) (r (t + 1))) = true :=
    (O.twin t _ (O.f_mem_V (t + 2) (by omega)) hw_not0 hw_not1 (m - 1) (by omega)).1.trans
      (O.bridge_out (t + 1))
  constructor
  · -- 6-piece closed walk of length m + k + j₂ - i₂ = (q + 1) + (j₂ - i₂).
    by_contra! hlt
    have w1 : Walk E V (f t (i₂ + 1)) (f t (m - 1)) (m - 1 - (i₂ + 1)) :=
      O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f (t + 2) (r (t + 1))) (f (t + 2) (r (t + 1) + k - 1)) (k - 1) := by
      simpa only [show r (t + 1) + k - 1 - r (t + 1) = k - 1 by omega] using
        O.block_walk (t + 2) (a := r (t + 1)) (b := r (t + 1) + k - 1) (by omega) (by omega)
    have w3 : Walk E V (f (t + 1) 0) (f (t + 1) j₂) j₂ := by
      simpa only [Nat.sub_zero] using O.block_walk (t + 1) (Nat.zero_le _) hj₂
    have cyc : Walk E V (f t (i₂ + 1)) (f t (i₂ + 1))
        (((m - 1 - (i₂ + 1) + 1) + (k - 1 + 1)) + (j₂ + 1)) :=
      ((w1.snoc (O.f_mem_V (t + 2) (by omega)) hw_arc0).append
        (w2.snoc (O.f_mem_V (t + 1) (by omega)) (O.bridge_in (t + 1)))).append
        (w3.snoc (O.f_mem_V t hi₂) hy_arc1)
    exact O.free (f t (i₂ + 1)) _ (by omega) (by omega) cyc
  · -- When j₂ = i₂, 4-piece C t closed walk of length m - r t ≤ m ≤ q if r t ≤ i₂.
    intro heq_idx
    by_contra! hge
    have w1 : Walk E V (f t (i₂ + 1)) (f t (m - 1)) (m - 1 - (i₂ + 1)) :=
      O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f (t + 1) (r t)) (f (t + 1) j₂) (j₂ - r t) :=
      O.block_walk (t + 1) (by omega) hj₂
    have cyc : Walk E V (f t (i₂ + 1)) (f t (i₂ + 1)) ((m - 1 - (i₂ + 1) + 1) + (j₂ - r t + 1)) :=
      (w1.snoc (O.f_mem_V (t + 1) (by omega)) (O.bridge_out t)).append
        (w2.snoc (O.f_mem_V t hi₂) hy_arc1)
    exact O.free (f t (i₂ + 1)) _ (by omega) (by omega) cyc

/-- No interior maximal contiguous interval of `B t ∩ B (t + 2)` can exist. -/
theorem step_two_no_interior_overlap (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    {i₁ i₂ : ℕ} (hi₁_pos : 0 < i₁) (hle : i₁ ≤ i₂) (hi₂ : i₂ + 1 < m)
    (hleft : f t (i₁ - 1) ∉ B (t + 2)) (hright : f t (i₂ + 1) ∉ B (t + 2))
    (hmem : ∀ i, i₁ ≤ i → i ≤ i₂ → f t i ∈ B (t + 2)) : False := by
  have hk := O.hk
  obtain ⟨j₁, hj₁_end, hshift⟩ := O.step_two_interval_shift t hle (by omega) hmem
  have heq1 : f t i₁ = f (t + 2) j₁ := by
    simpa only [Nat.add_zero] using hshift 0 (Nat.zero_le _)
  have heq2 : f t i₂ = f (t + 2) (j₁ + (i₂ - i₁)) := by
    simpa only [Nat.add_sub_cancel' hle] using hshift (i₂ - i₁) le_rfl
  obtain ⟨hL1, hL2⟩ := O.step_two_left_boundary t hi₁_pos (by omega) (by omega) hleft heq1
  obtain ⟨hR1, hR2⟩ := O.step_two_right_boundary t hi₂ hj₁_end hright heq2
  have hj1_eq : j₁ = i₁ := by omega
  have hj2_eq : j₁ + (i₂ - i₁) = i₂ := by omega
  have h1 := hL2 hj1_eq
  have h2 := hR2 hj2_eq
  omega

/-- Any nonempty overlap `B t ∩ B (t + 2)` must contain an endpoint `f t 0` or `f t (m - 1)`. -/
theorem step_two_overlap_hits_endpoint (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    {x : ℕ} (hx0 : x ∈ B t) (hx2 : x ∈ B (t + 2)) :
    f t 0 ∈ B (t + 2) ∨ f t (m - 1) ∈ B (t + 2) := by
  classical
  obtain ⟨i₀, hi₀, hfi₀⟩ := (O.chain t).index hx0
  rw [O.B_card t] at hi₀
  have hmem0 : f t i₀ ∈ B (t + 2) := hfi₀.symm ▸ hx2
  -- Left-extend from i₀ to minimal i₁ with [i₁, i₀] ⊆ B (t + 2).
  have exL : ∀ n, n ≤ i₀ → (∀ i, n ≤ i → i ≤ i₀ → f t i ∈ B (t + 2)) →
      ∃ i₁ ≤ i₀, (i₁ = 0 ∨ f t (i₁ - 1) ∉ B (t + 2)) ∧
        ∀ i, i₁ ≤ i → i ≤ i₀ → f t i ∈ B (t + 2) := by
    intro n
    induction n with
    | zero =>
      intro _ hall
      exact ⟨0, Nat.zero_le _, Or.inl rfl, hall⟩
    | succ n ih =>
      intro hn hall
      by_cases hprev : f t n ∈ B (t + 2)
      · exact ih (by omega) (fun i hi1 hi2 => by
          by_cases hni : i = n
          · rw [hni]; exact hprev
          · exact hall i (by omega) hi2)
      · exact ⟨n + 1, hn, Or.inr (by simpa only [Nat.add_sub_cancel] using hprev), hall⟩
  -- Right-extend from i₀ to maximal i₂ with [i₀, i₂] ⊆ B (t + 2).
  have exR : ∀ d, i₀ + d < m → (∀ i, i₀ ≤ i → i ≤ i₀ + d → f t i ∈ B (t + 2)) →
      ∃ i₂, i₀ ≤ i₂ ∧ i₂ < m ∧ (i₂ + 1 = m ∨ f t (i₂ + 1) ∉ B (t + 2)) ∧
        ∀ i, i₀ ≤ i → i ≤ i₂ → f t i ∈ B (t + 2) := by
    intro d
    -- Induct on remaining room `rem = m - 1 - (i₀ + d)`.
    have aux : ∀ rem d', rem = m - 1 - (i₀ + d') → i₀ + d' < m →
        (∀ i, i₀ ≤ i → i ≤ i₀ + d' → f t i ∈ B (t + 2)) →
        ∃ i₂, i₀ ≤ i₂ ∧ i₂ < m ∧ (i₂ + 1 = m ∨ f t (i₂ + 1) ∉ B (t + 2)) ∧
          ∀ i, i₀ ≤ i → i ≤ i₂ → f t i ∈ B (t + 2) := by
      intro rem
      induction rem with
      | zero =>
        intro d' hrem hd' hall
        exact ⟨i₀ + d', by omega, hd', Or.inl (by omega), hall⟩
      | succ rem ih =>
        intro d' hrem hd' hall
        by_cases hnxt : f t (i₀ + d' + 1) ∈ B (t + 2)
        · exact ih (d' + 1) (by omega) (by omega) (fun i hi1 hi2 => by
            by_cases hie : i = i₀ + d' + 1
            · rw [hie]; exact hnxt
            · exact hall i hi1 (by omega))
        · exact ⟨i₀ + d', by omega, hd', Or.inr hnxt, hall⟩
    exact aux (m - 1 - (i₀ + d)) d rfl
  obtain ⟨i₁, hi₁_le, hLcase, hLmem⟩ := exL i₀ le_rfl (fun i h1 h2 => by
    have : i = i₀ := by omega
    rw [this]; exact hmem0)
  obtain ⟨i₂, hi₂_ge, hi₂_lt, hRcase, hRmem⟩ := exR 0 (by omega) (fun i h1 h2 => by
    have : i = i₀ := by omega
    rw [this]; exact hmem0)
  have hboth : ∀ i, i₁ ≤ i → i ≤ i₂ → f t i ∈ B (t + 2) := by
    intro i h1 h2
    by_cases hle : i ≤ i₀
    · exact hLmem i h1 hle
    · exact hRmem i (by omega) h2
  rcases hLcase with rfl | hLout
  · exact Or.inl (hboth 0 le_rfl (by omega))
  · rcases hRcase with hRend | hRout
    · exact Or.inr (hboth (m - 1) (by omega) (by omega))
    · by_cases hi₁0 : i₁ = 0
      · exact Or.inl (hboth 0 (by omega) (by omega))
      · by_cases hi₂end : i₂ + 1 = m
        · exact Or.inr (hboth (m - 1) (by omega) (by omega))
        · exfalso
          exact O.step_two_no_interior_overlap t (by omega) (by omega) (by omega) hLout hRout hboth

/-- Endpoint pinning for `B t ∩ B (t + 2)`:
- `f t 0 ∈ B (t + 2)` forces `f t 0 = f (t + 2) (r (t + 1) + k)` AND `f (t + 3) (r (t + 2) + k - 1) ∈ B t`.
- `f t (m - 1) ∈ B (t + 2)` forces `f t (m - 1) = f (t + 2) (r (t + 1) - 1)` AND `f (t + 3) (r (t + 2)) ∈ B t`. -/
theorem step_two_endpoint_pinning (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) :
    (f t 0 ∈ B (t + 2) →
      r (t + 1) + k < m ∧ f t 0 = f (t + 2) (r (t + 1) + k) ∧
      f (t + 3) (r (t + 2) + k - 1) ∈ B t) ∧
    (f t (m - 1) ∈ B (t + 2) →
      1 ≤ r (t + 1) ∧ f t (m - 1) = f (t + 2) (r (t + 1) - 1) ∧
      f (t + 3) (r (t + 2)) ∈ B t) := by
  have hm := O.hm_pos
  have hk := O.hk
  have hrt1 := O.r_bound (t + 1)
  have hrt2 := O.r_bound (t + 2)
  constructor
  · intro h0
    obtain ⟨j, hj, hfj⟩ := (O.chain (t + 2)).index h0
    rw [O.B_card (t + 2)] at hj
    -- w_ret = f (t + 2) (r (t + 1) + k - 1) ∈ I (t + 1) has arc to f t 0 via twin t.
    have hw_I : f (t + 2) (r (t + 1) + k - 1) ∈ I (t + 1) := by
      have h := O.I_subinterval (t + 1) (k - 1) (by omega)
      simpa only [show r (t + 1) + (k - 1) = r (t + 1) + k - 1 by omega] using h
    have hw_not0 : f (t + 2) (r (t + 1) + k - 1) ∉ B t :=
      disjoint_left.mp (O.I_disjoint_prev_B t) hw_I
    have hw_not1 : f (t + 2) (r (t + 1) + k - 1) ∉ B (t + 1) :=
      disjoint_left.mp (O.disjoint_adj (t + 1)).symm (O.I_subset_next_B (t + 1) hw_I)
    have harc : E (f (t + 2) (r (t + 1) + k - 1)) (f (t + 2) j) = true := by
      rw [hfj]
      exact (O.twin t _ (O.f_mem_V (t + 2) (by omega)) hw_not0 hw_not1 0 (by omega)).2.trans
        (O.bridge_in (t + 1))
    have hjeq : j = r (t + 1) + k := by
      have := ((O.chain (t + 2)).edge (r (t + 1) + k - 1) (by rw [O.B_card (t + 2)]; omega)
        j (by rw [O.B_card (t + 2)]; exact hj)).mp harc
      omega
    have hf0_eq : f t 0 = f (t + 2) (r (t + 1) + k) := hfj.symm.trans (congrArg (f (t + 2)) hjeq)
    refine ⟨by omega, hf0_eq, ?_⟩
    -- Now show w₂ = f (t + 3) (r (t + 2) + k - 1) ∈ B t; otherwise twin gives chord in C (t + 2)!
    by_contra hw2_not0
    have hw2_I : f (t + 3) (r (t + 2) + k - 1) ∈ I (t + 2) := by
      have h := O.I_subinterval (t + 2) (k - 1) (by omega)
      simpa only [show r (t + 2) + (k - 1) = r (t + 2) + k - 1 by omega] using h
    have hw2_not1 : f (t + 3) (r (t + 2) + k - 1) ∉ B (t + 1) :=
      disjoint_left.mp (O.I_disjoint_prev_B (t + 1)) hw2_I
    have hw2_not2 : f (t + 3) (r (t + 2) + k - 1) ∉ B (t + 2) :=
      disjoint_left.mp (O.disjoint_adj (t + 2)).symm (O.I_subset_next_B (t + 2) hw2_I)
    have hw2_V : f (t + 3) (r (t + 2) + k - 1) ∈ V := O.f_mem_V (t + 3) (by omega)
    have harc_w2_1 : E (f (t + 3) (r (t + 2) + k - 1)) (f (t + 1) 0) = true :=
      (O.twin (t + 1) _ hw2_V hw2_not1 hw2_not2 0 (by omega)).2.trans (O.bridge_in (t + 2))
    have harc_w2_0 : E (f (t + 3) (r (t + 2) + k - 1)) (f t 0) = true :=
      (O.twin t _ hw2_V hw2_not0 hw2_not1 0 (by omega)).2.trans harc_w2_1
    rw [hf0_eq] at harc_w2_0
    have hw2_C2 : f (t + 3) (r (t + 2) + k - 1) ∈ C (t + 2) := O.I_sub_C (t + 2) hw2_I
    have hsame := card_le_one.mp ((O.cycle (t + 2)).heads _ hw2_C2).le
      (f (t + 2) (r (t + 1) + k)) (mem_outN.mpr ⟨O.f_mem_C (t + 2) (by omega), harc_w2_0⟩)
      (f (t + 2) 0) (mem_outN.mpr ⟨O.f_mem_C (t + 2) (by omega), O.bridge_in (t + 2)⟩)
    have hidx_eq := O.f_inj (t + 2) (by omega) (by omega) hsame
    omega
  · intro hm1
    obtain ⟨j, hj, hfj⟩ := (O.chain (t + 2)).index hm1
    rw [O.B_card (t + 2)] at hj
    -- w_ex = f (t + 2) (r (t + 1)) ∈ I (t + 1) has arc from f t (m - 1) via twin t.
    have hw_I : f (t + 2) (r (t + 1)) ∈ I (t + 1) := by
      simpa only [Nat.add_zero] using O.I_subinterval (t + 1) 0 (by omega)
    have hw_not0 : f (t + 2) (r (t + 1)) ∉ B t :=
      disjoint_left.mp (O.I_disjoint_prev_B t) hw_I
    have hw_not1 : f (t + 2) (r (t + 1)) ∉ B (t + 1) :=
      disjoint_left.mp (O.disjoint_adj (t + 1)).symm (O.I_subset_next_B (t + 1) hw_I)
    have harc : E (f (t + 2) j) (f (t + 2) (r (t + 1))) = true := by
      rw [hfj]
      exact (O.twin t _ (O.f_mem_V (t + 2) (by omega)) hw_not0 hw_not1 (m - 1) (by omega)).1.trans
        (O.bridge_out (t + 1))
    have hjeq : r (t + 1) = j + 1 :=
      ((O.chain (t + 2)).edge j (by rw [O.B_card (t + 2)]; exact hj)
        (r (t + 1)) (by rw [O.B_card (t + 2)]; omega)).mp harc
    have hfm1_eq : f t (m - 1) = f (t + 2) (r (t + 1) - 1) :=
      hfj.symm.trans (congrArg (f (t + 2)) (by omega : j = r (t + 1) - 1))
    refine ⟨by omega, hfm1_eq, ?_⟩
    -- Now show u₂ = f (t + 3) (r (t + 2)) ∈ B t; otherwise twin gives chord in C (t + 2)!
    by_contra hu2_not0
    have hu2_I : f (t + 3) (r (t + 2)) ∈ I (t + 2) := by
      simpa only [Nat.add_zero] using O.I_subinterval (t + 2) 0 (by omega)
    have hu2_not1 : f (t + 3) (r (t + 2)) ∉ B (t + 1) :=
      disjoint_left.mp (O.I_disjoint_prev_B (t + 1)) hu2_I
    have hu2_not2 : f (t + 3) (r (t + 2)) ∉ B (t + 2) :=
      disjoint_left.mp (O.disjoint_adj (t + 2)).symm (O.I_subset_next_B (t + 2) hu2_I)
    have hu2_V : f (t + 3) (r (t + 2)) ∈ V := O.f_mem_V (t + 3) (by omega)
    have harc_u2_1 : E (f (t + 1) (m - 1)) (f (t + 3) (r (t + 2))) = true :=
      (O.twin (t + 1) _ hu2_V hu2_not1 hu2_not2 (m - 1) (by omega)).1.trans (O.bridge_out (t + 2))
    have harc_u2_0 : E (f t (m - 1)) (f (t + 3) (r (t + 2))) = true :=
      (O.twin t _ hu2_V hu2_not0 hu2_not1 (m - 1) (by omega)).1.trans harc_u2_1
    rw [hfm1_eq] at harc_u2_0
    have hu2_C2 : f (t + 3) (r (t + 2)) ∈ C (t + 2) := O.I_sub_C (t + 2) hu2_I
    have hsame := card_le_one.mp ((O.cycle (t + 2)).incoming _ hu2_C2).le
      (f (t + 2) (r (t + 1) - 1)) (mem_inN.mpr ⟨O.f_mem_C (t + 2) (by omega), harc_u2_0⟩)
      (f (t + 2) (m - 1)) (mem_inN.mpr ⟨O.f_mem_C (t + 2) (by omega), O.bridge_out (t + 2)⟩)
    have hidx_eq := O.f_inj (t + 2) (by omega) (by omega) hsame
    omega

/-- If `B t` and `B (t + 3)` are disjoint, then `B t` and `B (t + 2)` are automatically disjoint! -/
theorem disjoint_step_two_of_disjoint_step_three (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    (h3 : Disjoint (B t) (B (t + 3))) : Disjoint (B t) (B (t + 2)) := by
  have hk := O.hk
  have hrt2 := O.r_bound (t + 2)
  apply disjoint_left.mpr
  intro x hx0 hx2
  rcases O.step_two_overlap_hits_endpoint t hx0 hx2 with h0 | hm1
  · have hmem := ((O.step_two_endpoint_pinning t).1 h0).2.2
    exact disjoint_left.mp h3 hmem (O.f_mem (t + 3) (by omega))
  · have hmem := ((O.step_two_endpoint_pinning t).2 hm1).2.2
    exact disjoint_left.mp h3 hmem (O.f_mem (t + 3) (by omega))

/-- Every `P = 3` `IsoOrbit` has pairwise-disjoint blocks automatically. -/
theorem pairwise_disjoint_P3 (O : IsoOrbit q 3 m k E V C B I f r) :
    ∀ s < 3, ∀ t < 3, s ≠ t → Disjoint (B s) (B t) := by
  have h01 := O.disjoint_adj 0
  have h12 := O.disjoint_adj 1
  have h20 : Disjoint (B 2) (B 0) := by
    have h := O.disjoint_adj 2
    rwa [show (2 + 1 : ℕ) = 0 + 3 by rfl, O.B_per 0] at h
  intro s hs t ht hne
  interval_cases s <;> interval_cases t
  all_goals first | exact (hne rfl).elim | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h20 | exact h20.symm

/-- Every `P = 4` `IsoOrbit` has pairwise-disjoint blocks automatically (ZERO extra hypotheses!). -/
theorem pairwise_disjoint_P4 (O : IsoOrbit q 4 m k E V C B I f r) :
    ∀ s < 4, ∀ t < 4, s ≠ t → Disjoint (B s) (B t) := by
  have h01 := O.disjoint_adj 0
  have h12 := O.disjoint_adj 1
  have h23 := O.disjoint_adj 2
  have h30 : Disjoint (B 3) (B 0) := by
    have h := O.disjoint_adj 3
    rwa [show (3 + 1 : ℕ) = 0 + 4 by rfl, O.B_per 0] at h
  have h02 : Disjoint (B 0) (B 2) :=
    O.disjoint_step_two_of_disjoint_step_three 0 h30.symm
  have h14 : Disjoint (B 1) (B 4) := by
    rw [show (4 : ℕ) = 0 + 4 by rfl, O.B_per 0]
    exact h01.symm
  have h13 : Disjoint (B 1) (B 3) :=
    O.disjoint_step_two_of_disjoint_step_three 1 h14
  intro s hs t ht hne
  interval_cases s <;> interval_cases t
  all_goals first
    | exact (hne rfl).elim
    | exact h01 | exact h01.symm
    | exact h12 | exact h12.symm
    | exact h23 | exact h23.symm
    | exact h30 | exact h30.symm
    | exact h02 | exact h02.symm
    | exact h13 | exact h13.symm

/-- Unconditional even-`q` contradiction for EVERY `P = 3` `IsoOrbit`. -/
theorem even_q_false_P3 (O : IsoOrbit q 3 m k E V C B I f r) : ¬ Even q :=
  O.disjoint_even_q_false O.pairwise_disjoint_P3

/-- Unconditional even-`q` contradiction for EVERY `P = 4` `IsoOrbit`. -/
theorem even_q_false_P4 (O : IsoOrbit q 4 m k E V C B I f r) : ¬ Even q :=
  O.disjoint_even_q_false O.pairwise_disjoint_P4

end IsoOrbit

/-! ### 5. Direct Saturation Closure via `FlatOrbitSaturation.frontier` -/

private lemma iterate_mem_periodicPts {α : Type*} (go : α → α) {x : α}
    (hx : x ∈ Function.periodicPts go) (n : ℕ) : go^[n] x ∈ Function.periodicPts go := by
  obtain ⟨k, hk_pos, hkx⟩ := hx
  refine ⟨k, hk_pos, ?_⟩
  change go^[k] (go^[n] x) = go^[n] x
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  exact congrArg (go^[n]) hkx

/-- On ANY periodic orbit of `repairGo` in Capstone, `Disjoint (gone a) (gone (go^[2] a))`
immediately kills the alternating-defect branch of `FlatOrbitSaturation.frontier`, proving
`BRsub.Sat q E X.V` and `∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v`. -/
theorem capstone_saturated_of_disjoint_step_two {q n : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (a : Function.periodicPts go)
    (hdisj02 : Disjoint (RawRepairAlternative.gone a.val) (RawRepairAlternative.gone (go^[2] a.val))) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v := by
  intro E
  rcases FlatOrbitSaturation.frontier X hq go join sat with hsat | ⟨u, _, v, _, _, _, halt⟩
  · exact hsat
  · exfalso
    let a1 : Function.periodicPts go := ⟨go a.val, iterate_mem_periodicPts go a.property 1⟩
    let a2 : Function.periodicPts go := ⟨go^[2] a.val, iterate_mem_periodicPts go a.property 2⟩
    have h0 := halt a
    have h1 := halt a1
    have h2 := halt a2
    have hjoin1 : PairedFamilyLoop.previous a1.val = PairedFamilyLoop.current a.val := join a.val
    have hjoin2 : PairedFamilyLoop.previous a2.val = PairedFamilyLoop.current a1.val := join (go a.val)
    by_cases hu0 : u ∈ PairedFamilyLoop.previous a.val
    · have hu_gone0 : u ∈ RawRepairAlternative.gone a.val :=
        mem_sdiff.mpr ⟨hu0, fun h => h0.2.2.1.mp h hu0⟩
      have hu_not_p1 : u ∉ PairedFamilyLoop.previous a1.val := by
        rw [hjoin1]
        exact fun h => h0.2.2.1.mp h hu0
      have hu_p2 : u ∈ PairedFamilyLoop.previous a2.val := by
        rw [hjoin2]
        exact h1.2.2.1.mpr hu_not_p1
      have hu_gone2 : u ∈ RawRepairAlternative.gone a2.val :=
        mem_sdiff.mpr ⟨hu_p2, fun h => h2.2.2.1.mp h hu_p2⟩
      exact disjoint_left.mp hdisj02 hu_gone0 hu_gone2
    · have hv0 : v ∈ PairedFamilyLoop.previous a.val := by
        by_contra hnv
        exact hu0 (h0.2.1.mpr hnv)
      have hv_gone0 : v ∈ RawRepairAlternative.gone a.val :=
        mem_sdiff.mpr ⟨hv0, fun h => h0.2.2.2.mp h hv0⟩
      have hv_not_p1 : v ∉ PairedFamilyLoop.previous a1.val := by
        rw [hjoin1]
        exact fun h => h0.2.2.2.mp h hv0
      have hv_p2 : v ∈ PairedFamilyLoop.previous a2.val := by
        rw [hjoin2]
        exact h1.2.2.2.mpr hv_not_p1
      have hv_gone2 : v ∈ RawRepairAlternative.gone a2.val :=
        mem_sdiff.mpr ⟨hv_p2, fun h => h2.2.2.2.mp h hv_p2⟩
      exact disjoint_left.mp hdisj02 hv_gone0 hv_gone2

/-- Unconditional saturation closure on every `P = 4` all-`Iso` orbit in Capstone:
`BRsub.Sat q E X.V` and `E = X.D` on all of `X.V`. -/
theorem capstone_P4_saturated {q n m k : ℕ} (X : ShortestCycleWeights.Model q n)
    (hq : 1 ≤ q) {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (a : Function.periodicPts go)
    {C I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q 4 m k (FirstPacketBarrier.graph X.D F) X.V
      C (fun t => RawRepairAlternative.gone (go^[t] a.val)) I f r) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v := by
  have h02 : Disjoint (RawRepairAlternative.gone a.val) (RawRepairAlternative.gone (go^[2] a.val)) :=
    O.pairwise_disjoint_P4 0 (by decide) 2 (by decide) (by decide)
  exact capstone_saturated_of_disjoint_step_two X hq go join sat a h02

/-! ### 6. Universal Uniform-Module `SmallRow` Contraction (Killing All Rolling Circulants `M_{d, q}`) -/

/-- ANY proper uniform module `M ⊂ V` (`2 ≤ M.card`, `M ≠ V`) in a `QFree E V q` host with
`SmallerSmallRow q V.card` immediately yields `SmallRow q E V` via `RealDual` contraction. -/
theorem smallRow_of_proper_uniform_module {q : ℕ} {E : CH.Digraph} {V M : Finset ℕ}
    (hq : 1 ≤ q) (free : QFree E V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (hMV : M ⊆ V) (hM2 : 2 ≤ M.card) (hMne : M ≠ V)
    (hunif : ∀ w ∈ V \ M, ∀ u ∈ M, ∀ v ∈ M, E w u = E w v ∧ E u w = E v w) :
    WeightedSD.SmallRow q E V := by
  classical
  have hMpos : M.Nonempty := card_pos.mp (by omega)
  obtain ⟨v0, hv0M⟩ := hMpos
  -- Proper sub-host `M` has a RealDual `p`.
  have hMsmall : WeightedSD.SmallRow q E M := small.induced free M hMV hMne
  obtain ⟨p, hp⟩ := WeightedSD.realDual_of_smallRow hMsmall ⟨v0, hv0M⟩
  -- Contracted host `U = insert v0 (V \ M)` has `U.card < V.card`, hence a RealDual `x`.
  let U : Finset ℕ := insert v0 (V \ M)
  have hv0_not_sd : v0 ∉ V \ M := fun h => (mem_sdiff.mp h).2 hv0M
  have hUV : U ⊆ V := insert_subset (hMV hv0M) sdiff_subset
  have hUcard : U.card < V.card := by
    have h1 := card_insert_of_notMem hv0_not_sd
    have h2 := card_sdiff_add_card_eq_card hMV
    dsimp only [U]
    omega
  have hUsmall : WeightedSD.SmallRow q E U := small E U hUcard (free.mono_set hUV)
  obtain ⟨x, hx⟩ := WeightedSD.realDual_of_smallRow hUsmall ⟨v0, mem_insert_self v0 (V \ M)⟩
  -- Lift `x` to `V` by distributing `x v0` across `M` according to `p`.
  let y : ℕ → ℝ := fun i => if i ∈ M then x v0 * p i else x i
  have hVsplit : (V \ M) ∪ M = V := sdiff_union_of_subset hMV
  have hdisjVM : Disjoint (V \ M) M :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 h2
  have hv0U : v0 ∈ U := mem_insert_self v0 (V \ M)
  have hxv0_nn : 0 ≤ x v0 := hx.nonneg v0 hv0U
  have hloop : E v0 v0 = false :=
    Bool.eq_false_iff.mpr (BRq3.loopfree free hq (hMV hv0M))
  -- Verify `RealDual q E V 1 y`.
  refine WeightedSD.smallRow_of_realDual (p := y) ⟨?_, ?_, ?_⟩
  · -- nonneg
    intro v hv
    by_cases hvM : v ∈ M
    · simp only [y, hvM, ↓reduceIte]
      exact mul_nonneg hxv0_nn (hp.nonneg v hvM)
    · simp only [y, hvM, ↓reduceIte]
      exact hx.nonneg v (mem_insert_of_mem (mem_sdiff.mpr ⟨hv, hvM⟩))
  · -- normalized
    change ∑ v ∈ V, y v = 1
    rw [← hVsplit, sum_union hdisjVM]
    have hsum_sd : ∑ v ∈ V \ M, y v = ∑ v ∈ V \ M, x v :=
      sum_congr rfl fun v hv => by simp only [y, (mem_sdiff.mp hv).2, ↓reduceIte]
    have hsum_M : ∑ v ∈ M, y v = x v0 := by
      have h1 : ∑ v ∈ M, y v = ∑ v ∈ M, x v0 * p v :=
        sum_congr rfl fun v hv => by simp only [y, hv, ↓reduceIte]
      rw [h1, ← mul_sum]
      change x v0 * WeightedSD.realMass M p = x v0
      rw [hp.normalized, mul_one]
    have hmassU : x v0 + ∑ v ∈ V \ M, x v = 1 := by
      have := hx.normalized
      change ∑ v ∈ insert v0 (V \ M), x v = 1 at this
      rwa [sum_insert hv0_not_sd] at this
    rw [hsum_sd, hsum_M]
    linarith
  · -- columns ≤ 1
    intro v hv
    by_cases hvM : v ∈ M
    · -- Case 1: v ∈ M
      have hin_split : WeightedSD.realInW E V y v =
          WeightedSD.realInW E (V \ M) y v + WeightedSD.realInW E M y v := by
        dsimp only [WeightedSD.realInW]
        conv_lhs => rw [← hVsplit]
        exact sum_union hdisjVM
      have hin_sd : WeightedSD.realInW E (V \ M) y v = WeightedSD.realInW E U x v0 := by
        dsimp only [WeightedSD.realInW, U]
        rw [sum_insert hv0_not_sd, hloop]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        apply sum_congr rfl
        intro w hw
        have hnotM : w ∉ M := (mem_sdiff.mp hw).2
        have heq_arc : E w v = E w v0 := (hunif w hw v hvM v0 hv0M).1
        simp only [y, hnotM, ↓reduceIte, heq_arc]
      have hin_M : WeightedSD.realInW E M y v = x v0 * WeightedSD.realInW E M p v := by
        dsimp only [WeightedSD.realInW]
        rw [mul_sum]
        apply sum_congr rfl
        intro u hu
        simp only [y, hu, ↓reduceIte]
        by_cases harc : E u v = true
        · rw [ite_eq_left harc, ite_eq_left harc]
        · rw [ite_eq_right harc, ite_eq_right harc, mul_zero]
      have hcol_M : WeightedSD.realCol q E M p v ≤ 1 := hp.columns v hvM
      have hcol_U : WeightedSD.realCol q E U x v0 ≤ 1 := hx.columns v0 hv0U
      have hmul_le : x v0 * WeightedSD.realCol q E M p v ≤ x v0 := by
        calc x v0 * WeightedSD.realCol q E M p v
            ≤ x v0 * 1 := mul_le_mul_of_nonneg_left hcol_M hxv0_nn
          _ = x v0 := mul_one _
      change y v + (q : ℝ) * WeightedSD.realInW E V y v ≤ 1
      rw [hin_split, hin_sd, hin_M]
      have hy_v : y v = x v0 * p v := by simp only [y, hvM, ↓reduceIte]
      rw [hy_v]
      have hident : x v0 * p v + (q : ℝ) * (WeightedSD.realInW E U x v0 + x v0 * WeightedSD.realInW E M p v) =
          x v0 * WeightedSD.realCol q E M p v + (q : ℝ) * WeightedSD.realInW E U x v0 := by
        dsimp only [WeightedSD.realCol]; ring
      rw [hident]
      change x v0 + (q : ℝ) * WeightedSD.realInW E U x v0 ≤ 1 at hcol_U
      linarith
    · -- Case 2: v ∈ V \ M
      have hv_sd : v ∈ V \ M := mem_sdiff.mpr ⟨hv, hvM⟩
      have hvU : v ∈ U := mem_insert_of_mem hv_sd
      have hin_split : WeightedSD.realInW E V y v =
          WeightedSD.realInW E (V \ M) y v + WeightedSD.realInW E M y v := by
        dsimp only [WeightedSD.realInW]
        conv_lhs => rw [← hVsplit]
        exact sum_union hdisjVM
      have hin_sd : WeightedSD.realInW E (V \ M) y v = WeightedSD.realInW E (V \ M) x v := by
        dsimp only [WeightedSD.realInW]
        apply sum_congr rfl
        intro w hw
        simp only [y, (mem_sdiff.mp hw).2, ↓reduceIte]
      have hin_M : WeightedSD.realInW E M y v = if E v0 v = true then x v0 else 0 := by
        dsimp only [WeightedSD.realInW]
        by_cases harc : E v0 v = true
        · have h1 : (∑ u ∈ M, if E u v = true then y u else 0) = ∑ u ∈ M, x v0 * p u := by
            apply sum_congr rfl
            intro u hu
            have huarc : E u v = true := (hunif v hv_sd u hu v0 hv0M).2.trans harc
            simp only [y, hu, huarc, ↓reduceIte]
          rw [h1, ← mul_sum]
          change x v0 * WeightedSD.realMass M p = if E v0 v = true then x v0 else 0
          rw [hp.normalized, mul_one]
          simp only [harc, ↓reduceIte]
        · have h1 : (∑ u ∈ M, if E u v = true then y u else 0) = 0 := by
            apply sum_eq_zero
            intro u hu
            have huarc : E u v ≠ true := fun h => harc ((hunif v hv_sd u hu v0 hv0M).2.symm.trans h)
            rw [ite_eq_right huarc]
          rw [h1, ite_eq_right harc]
      have hin_U : WeightedSD.realInW E U x v =
          (if E v0 v = true then x v0 else 0) + WeightedSD.realInW E (V \ M) x v := by
        dsimp only [WeightedSD.realInW, U]
        rw [sum_insert hv0_not_sd]
      have hcol_U : WeightedSD.realCol q E U x v ≤ 1 := hx.columns v hvU
      change y v + (q : ℝ) * WeightedSD.realInW E V y v ≤ 1
      have hy_v : y v = x v := by simp only [y, hvM, ↓reduceIte]
      rw [hy_v, hin_split, hin_sd, hin_M, add_comm (WeightedSD.realInW E (V \ M) x v)]
      change x v + (q : ℝ) * WeightedSD.realInW E U x v ≤ 1 at hcol_U
      rw [hin_U] at hcol_U
      exact hcol_U

/-- Any nonempty host `M` with max in-degree `≤ d` and `1 + q * d ≤ M.card` satisfies `SmallRow q E M`.
(In particular, EVERY rolling circulant `C_{d*q + 1}(1, q + 1, …, (d - 1)*q + 1)`!) -/
theorem smallRow_of_inRegular_host {q d : ℕ} {E : CH.Digraph} {M : Finset ℕ}
    (hM : M.Nonempty) (hcard : 1 + q * d ≤ M.card)
    (hdeg : ∀ u ∈ M, (inN E M u).card ≤ d) :
    WeightedSD.SmallRow q E M := by
  classical
  have hMpos_nat : 0 < M.card := card_pos.mpr hM
  have hMpos : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast hMpos_nat
  let p : ℕ → ℝ := fun _ => (1 : ℝ) / (M.card : ℝ)
  refine WeightedSD.smallRow_of_realDual (p := p) ⟨?_, ?_, ?_⟩
  · intro _ _
    exact div_nonneg (by norm_num) hMpos.le
  · change ∑ _v ∈ M, ((1 : ℝ) / (M.card : ℝ)) = 1
    rw [sum_const, nsmul_eq_mul]
    field_simp [hMpos.ne']
  · intro u hu
    change (1 : ℝ) / (M.card : ℝ) + (q : ℝ) * WeightedSD.realInW E M p u ≤ 1
    have hin : WeightedSD.realInW E M p u = ((inN E M u).card : ℝ) * ((1 : ℝ) / (M.card : ℝ)) := by
      dsimp only [WeightedSD.realInW, p, inN]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hin]
    have hdegR : ((inN E M u).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg u hu
    have hcardR : (1 : ℝ) + (q : ℝ) * (d : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hcard
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hnum_le : (1 : ℝ) + (q : ℝ) * ((inN E M u).card : ℝ) ≤ (M.card : ℝ) := by
      have hmul : (q : ℝ) * ((inN E M u).card : ℝ) ≤ (q : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hdegR hq_nn
      linarith
    have hrew : (1 : ℝ) / (M.card : ℝ) + (q : ℝ) * (((inN E M u).card : ℝ) * ((1 : ℝ) / (M.card : ℝ))) =
        ((1 : ℝ) + (q : ℝ) * ((inN E M u).card : ℝ)) / (M.card : ℝ) := by
      field_simp [hMpos.ne']
    rw [hrew]
    exact (div_le_one hMpos).mpr hnum_le

/-- Combined uniform-module kill: ANY uniform `d`-in-regular module `M ⊆ V` with `2 ≤ M.card` and
`1 + q * d ≤ M.card` forces `SmallRow q E V` (whether `M = V` OR `M ⊂ V`!). -/
theorem smallRow_of_uniform_inRegular_module {q d : ℕ} {E : CH.Digraph} {V M : Finset ℕ}
    (hq : 1 ≤ q) (free : QFree E V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (hMV : M ⊆ V) (hM2 : 2 ≤ M.card) (hcard : 1 + q * d ≤ M.card)
    (hdeg : ∀ u ∈ M, (inN E M u).card ≤ d)
    (hunif : ∀ w ∈ V \ M, ∀ u ∈ M, ∀ v ∈ M, E w u = E w v ∧ E u w = E v w) :
    WeightedSD.SmallRow q E V := by
  by_cases hMeq : M = V
  · rw [← hMeq]
    exact smallRow_of_inRegular_host (card_pos.mp (by omega)) hcard hdeg
  · exact smallRow_of_proper_uniform_module hq free small hMV hM2 hMeq hunif

/-- One-step twin-shift relation on an `IsoOrbit`: `x = f t i` and `y = f (t + 1) i` for some `t, i < m`. -/
def IsoOrbit.TwinShift {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (_O : IsoOrbit q P m k E V C B I f r) (x y : ℕ) : Prop :=
  ∃ t i, i < m ∧ x = f t i ∧ y = f (t + 1) i

/-- If `M ⊆ V` contains every orbit block `B t` and `TwinShift` connects all pairs in `M`
(as in every `k = 1` rolling circulant `C_{d*q + 1}(1, q + 1, …, (d - 1)*q + 1)`), then `M`
is a uniform module in `V`. -/
theorem IsoOrbit.uniform_of_shift_connected {q P m k : ℕ} {E : CH.Digraph} {V M : Finset ℕ}
    {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q P m k E V C B I f r)
    (hBM : ∀ t, B t ⊆ M)
    (hconn : ∀ u ∈ M, ∀ v ∈ M, Relation.ReflTransGen O.TwinShift u v) :
    ∀ w ∈ V \ M, ∀ u ∈ M, ∀ v ∈ M, E w u = E w v ∧ E u w = E v w := by
  intro w hw u hu v hv
  have hwV : w ∈ V := (mem_sdiff.mp hw).1
  have hwNotM : w ∉ M := (mem_sdiff.mp hw).2
  have hstep : ∀ a b, O.TwinShift a b → E w a = E w b ∧ E a w = E b w := by
    rintro a b ⟨t, i, hi, rfl, rfl⟩
    have hnt : w ∉ B t := fun h => hwNotM (hBM t h)
    have hnt1 : w ∉ B (t + 1) := fun h => hwNotM (hBM (t + 1) h)
    have ht := O.twin t w hwV hnt hnt1 i hi
    exact ⟨ht.2, ht.1⟩
  have hpath := hconn u hu v hv
  clear hu hv
  induction hpath with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hbc ih =>
    have h2 := hstep _ _ hbc
    exact ⟨ih.1.trans h2.1, ih.2.trans h2.2⟩

/-- Combining `uniform_of_shift_connected` and `smallRow_of_uniform_inRegular_module`:
any shift-connected `IsoOrbit` union `M ⊆ V` (`2 ≤ M.card`) immediately forces `SmallRow q E V`
if either `M ≠ V` OR `M` is `d`-in-regular with `1 + q * d ≤ M.card`. -/
theorem IsoOrbit.smallRow_of_shift_connected_orbit {q P m k d : ℕ} {E : CH.Digraph} {V M : Finset ℕ}
    {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q P m k E V C B I f r)
    (small : WeightedSD.SmallerSmallRow q V.card)
    (hMV : M ⊆ V) (hM2 : 2 ≤ M.card) (hBM : ∀ t, B t ⊆ M)
    (hconn : ∀ u ∈ M, ∀ v ∈ M, Relation.ReflTransGen O.TwinShift u v)
    (hfull : M = V → 1 + q * d ≤ M.card ∧ ∀ u ∈ M, (inN E M u).card ≤ d) :
    WeightedSD.SmallRow q E V := by
  have hunif := O.uniform_of_shift_connected hBM hconn
  by_cases hMeq : M = V
  · obtain ⟨hcard, hdeg⟩ := hfull hMeq
    rw [← hMeq]
    exact smallRow_of_inRegular_host (card_pos.mp (by omega)) hcard hdeg
  · exact smallRow_of_proper_uniform_module (by have := O.hq; omega) O.free small hMV hM2 hMeq hunif

#print axioms chain_unique
#print axioms copy_aligns_chains
#print axioms chain_subinterval
#print axioms cycle_chain_bridges
#print axioms isoOrbit_of_capstone
#print axioms IsoOrbit.period_ge_three
#print axioms IsoOrbit.minimal_return_eq_even_q_false
#print axioms IsoOrbit.disjoint_even_q_false
#print axioms IsoOrbit.step_two_no_interior_overlap
#print axioms IsoOrbit.step_two_overlap_hits_endpoint
#print axioms IsoOrbit.step_two_endpoint_pinning
#print axioms IsoOrbit.disjoint_step_two_of_disjoint_step_three
#print axioms IsoOrbit.pairwise_disjoint_P3
#print axioms IsoOrbit.pairwise_disjoint_P4
#print axioms IsoOrbit.even_q_false_P3
#print axioms IsoOrbit.even_q_false_P4
#print axioms capstone_saturated_of_disjoint_step_two
#print axioms capstone_P4_saturated
#print axioms smallRow_of_proper_uniform_module
#print axioms smallRow_of_inRegular_host
#print axioms smallRow_of_uniform_inRegular_module
#print axioms IsoOrbit.uniform_of_shift_connected
#print axioms IsoOrbit.smallRow_of_shift_connected_orbit

end LeanCH.BR.Closure.CapstoneIsoOrbitBridge
