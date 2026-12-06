import checkpoints.shen_extension.FlatExchangeTriangle

/-!
# Offset Orbit Squeeze & Even-`q` Iso Obstruction (`OffsetOrbitSqueeze.lean`)

Complete, zero-`sorry`, zero-`native_decide`, `autoImplicit=false` Lean 4.35.0 proof draft
constraining the offset `Iso` regime (`2 * m > q + 1`, i.e., `B \ (A ∪ C) ≠ ∅` in
`FlatExchangeTriangle.offset_on_mark`) as well as unifying it with `2 * m = q + 1`.

## Main Results (All-`q`, Pure `QFree q` — ZERO `CrossOrder` Needed!)
1. `offset_subinterval`: Any nonempty chain `I ⊆ L` inside `Chain E L f` is a contiguous
   sub-interval `j ↦ f (r + j)` with `r + I.card ≤ L.card`.
2. `offset_cycle_bridges`: In any `(q + 1)`-cycle `A` partitioned into chains `A \ B` (`g`, size `m`)
   and `A ∩ B` (`h`, size `k`, `m + k = q + 1`), the exact cycle bridges are
   `E (g (m - 1)) (h 0) = true` and `E (h (k - 1)) (g 0) = true`.
3. `offset_period_ge_three`: Any periodic state `s` of `go` with `previous (go s) = current s`,
   `Disjoint (previous s ∩ current s) (current s ∩ current (go s))`, and
   `(current s ∩ current (go s)).Nonempty` satisfies `3 ≤ Function.minimalPeriod go s`.
4. `offset_orbit_twin_propagation`: On a cyclic family of `P ≥ 3` pairwise-disjoint twin blocks
   `B 0, …, B (P - 1)` of size `m`, every vertex `z ∈ B 0` has identical contacts with `f s i`
   for all `1 ≤ s < P` and all `i < m`.
5. `offset_orbit_squeeze`: On any `DisjointOffsetOrbit` (`P ≥ 3`, `m + k = q + 1`, `1 ≤ k ≤ m`):
   - Twin propagation around the orbit forces two `QFree q` cycles of lengths
     `L₁ = r (P - 1) + r 0 + 2 * k` and `L₂ = 2 * m - r (P - 1) - r 0`,
     squeezing `r (P - 1) + r 0 + k = m`.
   - The same squeeze between `B 0` and `B 2` yields `r (P - 1) + r 1 + k = m`, hence
     `r 1 = r 0`, so **`r t = r 0` is constant around the entire orbit** and
     **`2 * r 0 + (q + 1) = 2 * m`**.
6. `offset_orbit_even_q_false`: Whenever `Even q`, **no** `DisjointOffsetOrbit` exists
   (eliminating both `2 * m = q + 1` and `2 * m > q + 1` pairwise-disjoint `Iso` orbits for
   every even `q = 4, 6, 8, …`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.OffsetOrbitSqueeze

open Finset BRq2 BRq3 BR45 ShenCycleSuccessor FlatExchangeChain FlatExchangeTriangle

private lemma chain_walk {E : CH.Digraph} {L : Finset ℕ} {fn : ℕ → ℕ}
    (hc : Chain E L fn) {a b : ℕ} (hab : a ≤ b) (hb : b < L.card) :
    Walk E L (fn a) (fn b) (b - a) := by
  apply walk_between (m := b) _ hab le_rfl
  intro k hk
  exact ⟨hc.mem (by omega), (hc.edge k (by omega) (k + 1) (by omega)).mpr rfl⟩

/-! ### 1. Contiguous Sub-Interval & Exact Cycle Bridges -/

/-- Any nonempty chain `I ⊆ L` inside an ambient chain `Chain E L f` is a contiguous
sub-interval `j ↦ f (r + j)` with `r + I.card ≤ L.card`. -/
theorem offset_subinterval {E : CH.Digraph} {L I : Finset ℕ} {f g : ℕ → ℕ}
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

/-- In any `(q + 1)`-cycle `A` split into chains `A \ B` (`g`, size `m`) and `A ∩ B` (`h`, size `k`),
the unique arcs crossing between `A \ B` and `A ∩ B` are `g (m - 1) → h 0` and `h (k - 1) → g 0`. -/
theorem offset_cycle_bridges {q : ℕ} {E : CH.Digraph} {V A B : Finset ℕ} {g h : ℕ → ℕ}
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
      obtain ⟨j, hj, rfl⟩ := hG.index (mem_sdiff.mpr ⟨hvA, hvnotB⟩)
      have := (hG.edge (m - 1) (by omega) j hj).mp hgv
      omega
    obtain ⟨j, hj, rfl⟩ := hH.index (mem_inter.mpr ⟨hvA, hvB⟩)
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
      obtain ⟨j, hj, rfl⟩ := hH.index (mem_inter.mpr ⟨hvA, hvB⟩)
      have := (hH.edge (k - 1) (by omega) j hj).mp hhv
      omega
    obtain ⟨j, hj, rfl⟩ := hG.index (mem_sdiff.mpr ⟨hvA, hvnotB⟩)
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

/-! ### 2. Periodic Iso Orbits Have Minimal Period `≥ 3` -/

/-- Any periodic state `s` of `go` whose adjacent cycles satisfy `previous (go s) = current s`,
`Disjoint (previous s ∩ current s) (current s ∩ current (go s))`, and
`(current s ∩ current (go s)).Nonempty` has minimal period at least `3`. -/
theorem offset_period_ge_three {F : Finset (Finset ℕ)}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ a, PairedFamilyLoop.previous (go a) = PairedFamilyLoop.current a)
    {s : PairedFamilyLoop.State F} (hper : s ∈ Function.periodicPts go)
    (hdisj : Disjoint (PairedFamilyLoop.previous s ∩ PairedFamilyLoop.current s)
      (PairedFamilyLoop.current s ∩ PairedFamilyLoop.current (go s)))
    (hlive : (PairedFamilyLoop.current s ∩ PairedFamilyLoop.current (go s)).Nonempty) :
    3 ≤ Function.minimalPeriod go s := by
  have hpos : 0 < Function.minimalPeriod go s := Function.minimalPeriod_pos_of_mem_periodicPts hper
  by_contra hlt
  have h12 : Function.minimalPeriod go s = 1 ∨ Function.minimalPeriod go s = 2 := by omega
  rcases h12 with h1 | h2
  · have hfix : go s = s := by
      have := Function.isPeriodicPt_minimalPeriod go s
      rw [h1] at this
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using this
    have hdiff : PairedFamilyLoop.previous s ≠ PairedFamilyLoop.current s :=
      (mem_filter.mp s.property).2
    exact hdiff ((congrArg PairedFamilyLoop.previous hfix).symm.trans (join s))
  · have hret : go (go s) = s := by
      have := Function.isPeriodicPt_minimalPeriod go s
      rw [h2] at this
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using this
    have hcg : PairedFamilyLoop.current (go s) = PairedFamilyLoop.previous s := by
      calc PairedFamilyLoop.current (go s)
          = PairedFamilyLoop.previous (go (go s)) := (join (go s)).symm
        _ = PairedFamilyLoop.previous s := congrArg PairedFamilyLoop.previous hret
    rw [hcg] at hdisj hlive
    obtain ⟨v, hv⟩ := hlive
    have hv' : v ∈ PairedFamilyLoop.previous s ∩ PairedFamilyLoop.current s := by
      simpa [inter_comm] using hv
    exact disjoint_left.mp hdisj hv' hv

/-! ### 3. Disjoint Periodic Offset Orbit & Exact Squeeze `2 * r + (q + 1) = 2 * m` -/

/-- A cyclic sequence of `P ≥ 3` pairwise-disjoint twin blocks `B 0, …, B (P - 1)` of size `m`
with overlap size `k` (`m + k = q + 1`, `1 ≤ k ≤ m`), cycle bridges at offsets `r t`, and
consecutive twin isomorphism contacts on `V \ (B t ∪ B (t + 1))`. -/
structure DisjointOffsetOrbit (q P m k : ℕ) (E : CH.Digraph) (V : Finset ℕ)
    (B : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) (r : ℕ → ℕ) : Prop where
  hP : 3 ≤ P
  hk : 1 ≤ k
  hkm : k ≤ m
  hsum : m + k = q + 1
  B_per : ∀ t, B (t + P) = B t
  f_per : ∀ t i, f (t + P) i = f t i
  r_per : ∀ t, r (t + P) = r t
  sub : ∀ t, B t ⊆ V
  card : ∀ t, (B t).card = m
  chain : ∀ t, Chain E (B t) (f t)
  r_bound : ∀ t, r t + k ≤ m
  bridge_out : ∀ t, E (f t (m - 1)) (f (t + 1) (r t)) = true
  bridge_in : ∀ t, E (f (t + 1) (r t + k - 1)) (f t 0) = true
  disj : ∀ s < P, ∀ t < P, s ≠ t → Disjoint (B s) (B t)
  twin : ∀ t z, z ∈ V → z ∉ B t → z ∉ B (t + 1) → ∀ i < m,
    E (f t i) z = E (f (t + 1) i) z ∧ E z (f t i) = E z (f (t + 1) i)

namespace DisjointOffsetOrbit

variable {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

lemma f_mem (O : DisjointOffsetOrbit q P m k E V B f r) (t : ℕ) {i : ℕ} (hi : i < m) :
    f t i ∈ B t :=
  (O.chain t).mem ((O.card t).symm ▸ hi)

lemma f_mem_V (O : DisjointOffsetOrbit q P m k E V B f r) (t : ℕ) {i : ℕ} (hi : i < m) :
    f t i ∈ V :=
  O.sub t (O.f_mem t hi)

lemma block_walk (O : DisjointOffsetOrbit q P m k E V B f r) (t : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b < m) : Walk E V (f t a) (f t b) (b - a) :=
  (chain_walk (O.chain t) hab ((O.card t).symm ▸ hb)).mono (O.sub t)

/-- Cyclic shift of a `DisjointOffsetOrbit` by `1` step. -/
lemma shift (O : DisjointOffsetOrbit q P m k E V B f r) :
    DisjointOffsetOrbit q P m k E V (fun t => B (t + 1)) (fun t => f (t + 1)) (fun t => r (t + 1)) where
  hP := O.hP
  hk := O.hk
  hkm := O.hkm
  hsum := O.hsum
  B_per := fun t => by rw [show t + P + 1 = (t + 1) + P by omega, O.B_per]
  f_per := fun t i => by rw [show t + P + 1 = (t + 1) + P by omega, O.f_per]
  r_per := fun t => by rw [show t + P + 1 = (t + 1) + P by omega, O.r_per]
  sub := fun t => O.sub (t + 1)
  card := fun t => O.card (t + 1)
  chain := fun t => O.chain (t + 1)
  r_bound := fun t => O.r_bound (t + 1)
  bridge_out := fun t => O.bridge_out (t + 1)
  bridge_in := fun t => O.bridge_in (t + 1)
  disj := by
    intro s hs t ht hne
    by_cases hs1 : s + 1 < P
    · by_cases ht1 : t + 1 < P
      · exact O.disj (s + 1) hs1 (t + 1) ht1 (by omega)
      · have hteq : t + 1 = P := by omega
        rw [hteq, show P = 0 + P by omega, O.B_per]
        exact O.disj (s + 1) hs1 0 (by omega) (by omega)
    · have hseq : s + 1 = P := by omega
      have ht1 : t + 1 < P := by omega
      rw [hseq, show P = 0 + P by omega, O.B_per]
      exact O.disj 0 (by omega) (t + 1) ht1 (by omega)
  twin := fun t z hz h1 h2 i hi => O.twin (t + 1) z hz h1 h2 i hi

/-- Propagating contacts of any `z ∈ B 0` across all blocks `B 1, …, B (P - 1)`. -/
theorem twin_propagation (O : DisjointOffsetOrbit q P m k E V B f r)
    {z : ℕ} (hz : z ∈ B 0) :
    ∀ s, 1 ≤ s → s < P → ∀ i < m,
      E (f s i) z = E (f 1 i) z ∧ E z (f s i) = E z (f 1 i) := by
  intro s hs1 hsP
  induction s with
  | zero => omega
  | succ s ih =>
    intro i hi
    by_cases hs0 : s = 0
    · subst hs0; exact ⟨rfl, rfl⟩
    · have hprev := ih (by omega) (by omega) i hi
      have hns : z ∉ B s := disjoint_left.mp (O.disj 0 (by omega) s (by omega) (by omega)) hz
      have hns1 : z ∉ B (s + 1) :=
        disjoint_left.mp (O.disj 0 (by omega) (s + 1) hsP (by omega)) hz
      have hstep := O.twin s z (O.sub 0 hz) hns hns1 i hi
      exact ⟨hstep.1.symm.trans hprev.1, hstep.2.symm.trans hprev.2⟩

/-- Core two-cycle squeeze between two blocks `B a` and `B b` that mutually bridge at offsets
`ra` (from `B a` into `B b`) and `rb` (from `B b` into `B a`). -/
private lemma mutual_bridge_squeeze (O : DisjointOffsetOrbit q P m k E V B f r)
    (free : QFree E V q) {a b ra rb : ℕ}
    (hra : ra + k ≤ m) (hrb : rb + k ≤ m)
    (hab_out : E (f a (m - 1)) (f b ra) = true)
    (hab_in : E (f b (ra + k - 1)) (f a 0) = true)
    (hba_out : E (f b (m - 1)) (f a rb) = true)
    (hba_in : E (f a (rb + k - 1)) (f b 0) = true) :
    rb + ra + k = m := by
  have hm : 1 ≤ m := le_trans O.hk O.hkm
  have hsum := O.hsum
  have hk := O.hk
  -- Cycle L₁: f a 0 →* f a (rb + k - 1) → f b 0 →* f b (ra + k - 1) → f a 0
  have hge : m ≤ rb + ra + k := by
    have w1 : Walk E V (f a 0) (f a (rb + k - 1)) (rb + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk a (Nat.zero_le _) (by omega)
    have w2 : Walk E V (f b 0) (f b (ra + k - 1)) (ra + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk b (Nat.zero_le _) (by omega)
    have cyc : Walk E V (f a 0) (f a 0) ((rb + k - 1 + 1) + (ra + k - 1 + 1)) :=
      (w1.snoc (O.f_mem_V b (by omega)) hba_in).append
        (w2.snoc (O.f_mem_V a (by omega)) hab_in)
    have hgt : q < (rb + k - 1 + 1) + (ra + k - 1 + 1) := by
      by_contra! hle
      exact free (f a 0) _ (by omega) hle cyc
    omega
  -- Cycle L₂: f a rb →* f a (m - 1) → f b ra →* f b (m - 1) → f a rb
  have hle : rb + ra + k ≤ m := by
    have w1 : Walk E V (f a rb) (f a (m - 1)) (m - 1 - rb) :=
      O.block_walk a (by omega) (by omega)
    have w2 : Walk E V (f b ra) (f b (m - 1)) (m - 1 - ra) :=
      O.block_walk b (by omega) (by omega)
    have cyc : Walk E V (f a rb) (f a rb) ((m - 1 - rb + 1) + (m - 1 - ra + 1)) :=
      (w1.snoc (O.f_mem_V b (by omega)) hab_out).append
        (w2.snoc (O.f_mem_V a (by omega)) hba_out)
    have hgt : q < (m - 1 - rb + 1) + (m - 1 - ra + 1) := by
      by_contra! hle'
      exact free (f a rb) _ (by omega) hle' cyc
    omega
  omega

/-- Adjacent offsets satisfy `r (P - 1) + r 0 + k = m`, and the two-step bridge between
`B 0` and `B 2` forces `r (P - 1) + r 1 + k = m`, whence `r 1 = r 0`. -/
lemma step_offset_eq (O : DisjointOffsetOrbit q P m k E V B f r) (free : QFree E V q) :
    r (P - 1) + r 0 + k = m ∧ r 1 = r 0 := by
  have hP := O.hP
  have hk := O.hk
  have hm : 1 ≤ m := le_trans O.hk O.hkm
  have hr0 := O.r_bound 0
  have hr1 := O.r_bound 1
  have hrP := O.r_bound (P - 1)
  have hPm1_add : P - 1 + 1 = 0 + P := by omega
  -- Bridges from C_{P-1} between B (P - 1) and B 0:
  have hP0_out : E (f (P - 1) (m - 1)) (f 0 (r (P - 1))) = true := by
    have h := O.bridge_out (P - 1)
    rwa [hPm1_add, O.f_per] at h
  have hP0_in : E (f 0 (r (P - 1) + k - 1)) (f (P - 1) 0) = true := by
    have h := O.bridge_in (P - 1)
    rwa [hPm1_add, O.f_per] at h
  -- Propagated bridges from C_0 (between B 0 and B 1) to B (P - 1):
  have h0P_out : E (f 0 (m - 1)) (f (P - 1) (r 0)) = true := by
    have hprop := (O.twin_propagation (O.f_mem 0 (i := m - 1) (by omega))
      (P - 1) (by omega) (by omega) (r 0) (by omega)).2
    exact hprop.trans (O.bridge_out 0)
  have h0P_in : E (f (P - 1) (r 0 + k - 1)) (f 0 0) = true := by
    have hprop := (O.twin_propagation (O.f_mem 0 (i := 0) (by omega))
      (P - 1) (by omega) (by omega) (r 0 + k - 1) (by omega)).1
    exact hprop.trans (O.bridge_in 0)
  have hsq1 : r (P - 1) + r 0 + k = m :=
    O.mutual_bridge_squeeze free hr0 hrP h0P_out h0P_in hP0_out hP0_in
  -- Bridges between B 0 and B 2:
  -- (a) From C_1 via Twin (B 0, B 1) against B 2:
  have h2_not0 : ∀ i < m, f 2 i ∉ B 0 := fun i hi =>
    disjoint_right.mp (O.disj 0 (by omega) 2 (by omega) (by omega)) (O.f_mem 2 hi)
  have h2_not1 : ∀ i < m, f 2 i ∉ B 1 := fun i hi =>
    disjoint_right.mp (O.disj 1 (by omega) 2 (by omega) (by omega)) (O.f_mem 2 hi)
  have h02_out : E (f 0 (m - 1)) (f 2 (r 1)) = true := by
    have ht := (O.twin 0 (f 2 (r 1)) (O.f_mem_V 2 (by omega)) (h2_not0 _ (by omega))
      (h2_not1 _ (by omega)) (m - 1) (by omega)).1
    exact ht.trans (O.bridge_out 1)
  have h02_in : E (f 2 (r 1 + k - 1)) (f 0 0) = true := by
    have ht := (O.twin 0 (f 2 (r 1 + k - 1)) (O.f_mem_V 2 (by omega)) (h2_not0 _ (by omega))
      (h2_not1 _ (by omega)) 0 (by omega)).2
    exact ht.trans (O.bridge_in 1)
  -- (b) From C_{P-1} via twin_propagation between s = 2 and s = P - 1 against B 0:
  have h20_out : E (f 2 (m - 1)) (f 0 (r (P - 1))) = true := by
    have hp2 := (O.twin_propagation (O.f_mem 0 (i := r (P - 1)) (by omega))
      2 (by omega) (by omega) (m - 1) (by omega)).1
    have hpP := (O.twin_propagation (O.f_mem 0 (i := r (P - 1)) (by omega))
      (P - 1) (by omega) (by omega) (m - 1) (by omega)).1
    exact hp2.trans (hpP.symm.trans hP0_out)
  have h20_in : E (f 0 (r (P - 1) + k - 1)) (f 2 0) = true := by
    have hp2 := (O.twin_propagation (O.f_mem 0 (i := r (P - 1) + k - 1) (by omega))
      2 (by omega) (by omega) 0 (by omega)).2
    have hpP := (O.twin_propagation (O.f_mem 0 (i := r (P - 1) + k - 1) (by omega))
      (P - 1) (by omega) (by omega) 0 (by omega)).2
    exact hp2.trans (hpP.symm.trans hP0_in)
  have hsq2 : r (P - 1) + r 1 + k = m :=
    O.mutual_bridge_squeeze free hr1 hrP h02_out h02_in h20_out h20_in
  exact ⟨hsq1, by omega⟩

/-- **Main All-`q` Offset Orbit Squeeze Theorem:**
On any `DisjointOffsetOrbit` (`P ≥ 3`, `m + k = q + 1`, `1 ≤ k ≤ m`), the offset `r t` is
constant around the entire orbit and obeys the exact parity equation `2 * r 0 + (q + 1) = 2 * m`. -/
theorem offset_orbit_squeeze (O : DisjointOffsetOrbit q P m k E V B f r) (free : QFree E V q) :
    (∀ t, r t = r 0) ∧ 2 * r 0 + (q + 1) = 2 * m := by
  have hstep : ∀ t (B' : ℕ → Finset ℕ) (f' : ℕ → ℕ → ℕ) (r' : ℕ → ℕ),
      DisjointOffsetOrbit q P m k E V B' f' r' → r' (t + 1) = r' t := by
    intro t
    induction t with
    | zero => intro B' f' r' O'; exact (O'.step_offset_eq free).2
    | succ t ih => intro B' f' r' O'; exact ih _ _ _ O'.shift
  have hconst : ∀ t, r t = r 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => exact (hstep t B f r O).trans ih
  have hsq := (O.step_offset_eq free).1
  rw [hconst (P - 1)] at hsq
  have hsum := O.hsum
  exact ⟨hconst, by omega⟩

/-- **All Even-`q` Obstruction Corollary:**
For every even `q` (`q = 4, 6, 8, …`), no `DisjointOffsetOrbit` exists (eliminating both
`2 * m = q + 1` and `2 * m > q + 1` pairwise-disjoint `Iso` orbits in Factor 2a). -/
theorem offset_orbit_even_q_false (O : DisjointOffsetOrbit q P m k E V B f r)
    (free : QFree E V q) (heven : Even q) : False := by
  obtain ⟨_, hbal⟩ := O.offset_orbit_squeeze free
  obtain ⟨d, hd⟩ := heven
  omega

end DisjointOffsetOrbit

#print axioms offset_subinterval
#print axioms offset_cycle_bridges
#print axioms offset_period_ge_three
#print axioms DisjointOffsetOrbit.offset_orbit_squeeze
#print axioms DisjointOffsetOrbit.offset_orbit_even_q_false

end LeanCH.BR.Closure.OffsetOrbitSqueeze
