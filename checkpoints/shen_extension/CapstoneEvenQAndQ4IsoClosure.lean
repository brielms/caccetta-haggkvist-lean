import checkpoints.shen_extension.CapstoneAllIsoSatAndEvenQClosure

/-!
# Unconditional All-`Iso` Closure for `m < 2*k`, `k = 1`, and ALL of `q = 4`
# (`CapstoneEvenQAndQ4IsoClosure.lean`)

Complete, zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
module extending `CapstoneAllIsoSatAndEvenQClosure` (`Module #18`) to achieve:

## Headline Results (ZERO `disj`, ZERO `hstep2`, ZERO `M ≠ V`, ZERO `P`-cap, ZERO `|W|` assumption!)
1. **Universal Step-2 Interval Pinning (`IsoOrbit.step_two_I_eq_block`):**
   For ALL `q ≥ 2`, ALL `1 ≤ k ≤ m`, whenever `(B t ∩ B (t + 2)).Nonempty`, the entire interval
   `I (t + 2)` coincides with the consecutive subinterval of `B t`:
   `∀ j < k, f t (m - k - r (t + 1) + j) = f (t + 3) (r (t + 2) + j)`.
2. **100% Unconditional Large-`k` Even-`q` Kill (`IsoOrbit.step_two_disjoint_of_even_q_large_k`,
   `IsoOrbit.even_q_false_of_large_k`):**
   For EVERY even `q ≥ 2`, EVERY `P ≥ 3`, EVERY `m, k` with `m + k = q + 1` and `m < 2 * k`
   (`q + 1 < 3 * k`, covering `(3, 2)` at `q = 4`, `(4, 3)` at `q = 6`, `(5, 4)` at `q = 8`,
   `(6, 5)` and `(7, 4)` at `q = 10`, …), NO `IsoOrbit` exists (`False`), completely removing
   the `hstep2` assumption from Module #18!
3. **100% Unconditional `k = 1` Full-Host + Proper-Host Closure for ALL Even `q`
   (`IsoOrbit.k1_smallRow_of_global_unit_shift_plus`,
   `IsoOrbit.k1_smallRow_of_global_unit_shift_minus`,
   `IsoOrbit.k1_d2_even_q_smallRow`, `IsoOrbit.k1_d3_even_q_smallRow`,
   `IsoOrbit.k1_even_q_smallRow`):**
   - Any `k = 1` global unit-shift `IsoOrbit` (`∀ t, r t = 0 ∧ (∀ i < m - 1, f t i = f (t + d) (i + 1)) ∧ f (t + d + 1) 0 = f t (m - 1)`,
     or its exact dual `r t = m - 1`) has orbit union `M = (range P).biUnion B` of size `d * m + 1 = 1 + q * d`
     with `∀ u ∈ M, (inN E M u).card ≤ d`, immediately firing `smallRow_of_unit_shift_proper` (when `M ≠ V`)
     and `smallRow_of_inRegular_host` (when `M = V`) — for ALL `q ≥ 2` (even or odd)!
   - For EVERY even `q ≥ 2`, EVERY `P ≥ 3`, and EVERY `O : IsoOrbit q P m 1 E V C B I f r`
     (both `d = 2` and `d ≥ 3`!), `SmallerSmallRow q V.card → WeightedSD.SmallRow q E V` holds unconditionally!
4. **100% Unconditional `q = 4` All-`Iso` Capstone Closure (`IsoOrbit.q4_smallRow`,
   `capstone_q4_all_iso_smallRow`) + `q = 6` Corollary (`IsoOrbit.q6_smallRow_or_k_eq_two`):**
   - At `q = 4`, `m + k = 5` with `1 ≤ k ≤ m` leaves ONLY `(3, 2)` (killed by `even_q_false_of_large_k`)
     and `(4, 1)` (killed by `k1_even_q_smallRow`), proving **`WeightedSD.SmallRow 4 E V`**
     unconditionally across **100% of all `q = 4` all-`Iso` Capstone orbits**!
   - At `q = 6`, `(4, 3)` and `(6, 1)` are both killed unconditionally, leaving only `(m, k) = (5, 2)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation

/-! ### 0. Local Time-Shift & Multi-Step Twin Helpers -/

private theorem shiftBy' {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q P m k E V C B I f r) (t₀ : ℕ) :
    IsoOrbit q P m k E V (fun t => C (t + t₀)) (fun t => B (t + t₀))
      (fun t => I (t + t₀)) (fun t => f (t + t₀)) (fun t => r (t + t₀)) where
  hq := O.hq
  hP_pos := O.hP_pos
  hk := O.hk
  hkm := O.hkm
  hsum := O.hsum
  free := O.free
  C_per := fun t => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.C_per]
  B_per := fun t => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.B_per]
  I_per := fun t => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.I_per]
  f_per := fun t i => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.f_per]
  r_per := fun t => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.r_per]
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

private theorem twin_range' {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q P m k E V C B I f r)
    {z : ℕ} (hzV : z ∈ V) {a b : ℕ} (hab : a ≤ b)
    (hout : ∀ s, a ≤ s → s ≤ b → z ∉ B s) :
    ∀ i < m, E (f a i) z = E (f b i) z ∧ E z (f a i) = E z (f b i) := by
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

private theorem B_mod' {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q P m k E V C B I f r) (t : ℕ) : B (t % P) = B t := by
  have hmul : ∀ n, B (t % P + n * P) = B (t % P) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, O.B_per, ih]
  have hdiv : t = t % P + (t / P) * P := by
    have := Nat.div_add_mod t P
    rw [Nat.mul_comm] at this
    omega
  conv_rhs => rw [hdiv]
  exact (hmul (t / P)).symm

private theorem biUnion_shift_eq {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q P m k E V C B I f r) (t₀ : ℕ) :
    (range P).biUnion (fun t => B (t + t₀)) = (range P).biUnion B := by
  have hP := O.hP_pos
  ext x
  simp only [mem_biUnion, mem_range]
  constructor
  · rintro ⟨t, _, hxt⟩
    refine ⟨(t + t₀) % P, Nat.mod_lt _ hP, ?_⟩
    rwa [B_mod' O]
  · rintro ⟨t, ht, hxt⟩
    let s := (t + P - t₀ % P) % P
    have hs : s < P := Nat.mod_lt _ hP
    refine ⟨s, hs, ?_⟩
    have hmod : (s + t₀) % P = t % P := by
      have ht0_lt : t₀ % P < P := Nat.mod_lt _ hP
      have h1 : (s + t₀) % P = (s + t₀ % P) % P := by
        rw [Nat.add_mod s t₀ P, Nat.add_mod s (t₀ % P) P]
        simp only [Nat.mod_mod]
      rw [h1]
      dsimp only [s]
      rw [Nat.add_mod ((t + P - t₀ % P) % P) (t₀ % P) P, Nat.mod_mod,
        ← Nat.add_mod (t + P - t₀ % P) (t₀ % P) P,
        show t + P - t₀ % P + t₀ % P = t + P by omega, Nat.add_mod_right]
    rw [← B_mod' O (s + t₀), hmod, B_mod' O t]
    exact hxt

/-! ### 1. Universal Step-2 Interval Pinning & 100% Unconditional Large-`k` Even-`q` Kill -/

section LargeKEvenQ

variable {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

/-- Whenever `(B t ∩ B (t + 2)).Nonempty`, the ENTIRE interval `I (t + 2)` coincides vertex-by-vertex
with the consecutive subinterval `[m - k - r (t + 1), m - 1 - r (t + 1)]` of `B t`. -/
theorem step_two_I_eq_block (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    (hne : (B t ∩ B (t + 2)).Nonempty) :
    ∀ j < k, f t (m - k - r (t + 1) + j) = f (t + 3) (r (t + 2) + j) := by
  have hk := O.hk
  have hrt1 := O.r_bound (t + 1)
  have hrt2 := O.r_bound (t + 2)
  obtain ⟨_, _, hbase, _⟩ := O.step_two_r_eq_and_step_three_pin t hne
  let b := m - k - r (t + 1)
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Nat.add_zero] using hbase
  | succ j ih =>
    intro hj
    have hprev : f t (b + j) = f (t + 3) (r (t + 2) + j) := ih (by omega)
    have hz_I : f (t + 3) (r (t + 2) + (j + 1)) ∈ I (t + 2) := O.I_subinterval (t + 2) (j + 1) hj
    have hz_not1 : f (t + 3) (r (t + 2) + (j + 1)) ∉ B (t + 1) :=
      disjoint_left.mp (O.I_disjoint_prev_B (t + 1)) hz_I
    have hz_not2 : f (t + 3) (r (t + 2) + (j + 1)) ∉ B (t + 2) :=
      disjoint_left.mp (O.disjoint_adj (t + 2)).symm (O.I_subset_next_B (t + 2) hz_I)
    have harc3 : E (f (t + 3) (r (t + 2) + j)) (f (t + 3) (r (t + 2) + (j + 1))) = true :=
      ((O.chain (t + 3)).edge (r (t + 2) + j) (by rw [O.B_card (t + 3)]; omega)
        (r (t + 2) + (j + 1)) (by rw [O.B_card (t + 3)]; omega)).mpr (by omega)
    have hz_B0 : f (t + 3) (r (t + 2) + (j + 1)) ∈ B t := by
      by_contra hz_not0
      have hz_V : f (t + 3) (r (t + 2) + (j + 1)) ∈ V := O.f_mem_V (t + 3) (by omega)
      have harc0 : E (f t (b + j)) (f (t + 3) (r (t + 2) + (j + 1))) = true := by
        rw [hprev]; exact harc3
      have harc1 : E (f (t + 1) (b + j)) (f (t + 3) (r (t + 2) + (j + 1))) = true :=
        ((O.twin t _ hz_V hz_not0 hz_not1 (b + j) (by omega)).1).symm.trans harc0
      have harc2 : E (f (t + 2) (b + j)) (f (t + 3) (r (t + 2) + (j + 1))) = true :=
        ((O.twin (t + 1) _ hz_V hz_not1 hz_not2 (b + j) (by omega)).1).symm.trans harc1
      have hprev_I : f (t + 3) (r (t + 2) + j) ∈ I (t + 2) := O.I_subinterval (t + 2) j (by omega)
      have hsame := card_le_one.mp ((O.cycle (t + 2)).incoming _ (O.I_sub_C (t + 2) hz_I)).le
        (f (t + 2) (b + j)) (mem_inN.mpr ⟨O.f_mem_C (t + 2) (by omega), harc2⟩)
        (f (t + 3) (r (t + 2) + j)) (mem_inN.mpr ⟨O.I_sub_C (t + 2) hprev_I, harc3⟩)
      have hnot2 : f (t + 3) (r (t + 2) + j) ∉ B (t + 2) :=
        disjoint_left.mp (O.disjoint_adj (t + 2)).symm (O.I_subset_next_B (t + 2) hprev_I)
      exact hnot2 (by rw [← hsame]; exact O.f_mem (t + 2) (by omega))
    obtain ⟨idx, hidx, hidxEq⟩ := (O.chain t).index hz_B0
    rw [O.B_card t] at hidx
    have harc0' : E (f t (b + j)) (f t idx) = true := by
      rw [hprev, hidxEq]; exact harc3
    have hstep : idx = b + j + 1 :=
      ((O.chain t).edge (b + j) (by rw [O.B_card t]; omega) idx (by rw [O.B_card t]; exact hidx)).mp harc0'
    rw [show m - k - r (t + 1) + (j + 1) = b + j + 1 by omega, ← hidxEq, hstep]

/-- Helper for `m < 2 * k`: when `f 0 0 ∈ B 2`, `r 2 = r 0`. -/
private theorem large_k_case_plus_r2_eq (O : IsoOrbit q P m k E V C B I f r)
    (hlarge : m < 2 * k) (h0 : f 0 0 ∈ B 2) : r 2 = r 0 := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hr2b := O.r_bound 2
  obtain ⟨hr1k_lt, _, hr01, _, _⟩ := O.step_two_case_plus_pin 0 h0
  change r 1 + k < m at hr1k_lt
  change r 0 = r 1 at hr01
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  rw [hr1] at hr1k_lt
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 0, mem_inter.mpr ⟨O.f_mem 0 (by omega), h0⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  -- First: r 2 ≤ r₀.
  have hle : r 2 ≤ r₀ := by
    by_contra! hgt
    have hf10_not3 : f 1 0 ∉ B 3 := by
      intro hmem
      have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 0, mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hidx_eq : f 0 (m - 1 - r 2) = f 3 (r₀ + k - 1) := by
      have h := hI2 (r₀ + k - 1 - r 2) (by omega)
      change f 0 (m - k - r 1 + (r₀ + k - 1 - r 2)) = f 3 (r 2 + (r₀ + k - 1 - r 2)) at h
      simpa only [hr1, show m - k - r₀ + (r₀ + k - 1 - r 2) = m - 1 - r 2 by omega,
        show r 2 + (r₀ + k - 1 - r 2) = r₀ + k - 1 by omega] using h
    have hbr1 : E (f 2 (r₀ + k - 1)) (f 1 0) = true := by simpa only [hr1] using O.bridge_in 1
    have harc3 : E (f 3 (r₀ + k - 1)) (f 1 0) = true :=
      ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_not3 (r₀ + k - 1) (by omega)).1).symm.trans hbr1
    rw [← hidx_eq] at harc3
    have w1 : Walk E V (f 0 0) (f 0 (m - 1 - r 2)) (m - 1 - r 2) := by
      simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (m - 1 - r 2)) (by omega)
    have w2 : Walk E V (f 1 0) (f 1 (r₀ + k - 1)) (r₀ + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le (r₀ + k - 1)) (by omega)
    have cyc : Walk E V (f 0 0) (f 0 0) ((m - 1 - r 2 + 1) + (r₀ + k - 1 + 1)) :=
      (w1.snoc (O.f_mem_V 1 (by omega)) harc3).append (w2.snoc (O.f_mem_V 0 (by omega)) (O.bridge_in 0))
    exact O.free (f 0 0) _ (by omega) (by omega) cyc
  -- Second: r₀ ≤ r 2 (via (O.cycle 1).heads at f 2 (r 2 + k - 1) ∈ I 1).
  have hge : r₀ ≤ r 2 := by
    by_contra! hlt
    have hf10_not3 : f 1 0 ∉ B 3 := by
      intro hmem
      have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 0, mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hw2_I : f 3 (r 2 + k - 1) ∈ I 2 := by
      have h := O.I_subinterval 2 (k - 1) (by omega)
      simpa only [show r 2 + (k - 1) = r 2 + k - 1 by omega] using h
    have hw2_not1 : f 3 (r 2 + k - 1) ∉ B 1 := disjoint_left.mp (O.I_disjoint_prev_B 1) hw2_I
    have hw2_not2 : f 3 (r 2 + k - 1) ∉ B 2 :=
      disjoint_left.mp (O.disjoint_adj 2).symm (O.I_subset_next_B 2 hw2_I)
    have harc3 : E (f 3 (r 2 + k - 1)) (f 1 0) = true :=
      (O.twin 1 _ (O.f_mem_V 3 (by omega)) hw2_not1 hw2_not2 0 (by omega)).2.trans (O.bridge_in 2)
    have harc2 : E (f 2 (r 2 + k - 1)) (f 1 0) = true :=
      (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_not3 (r 2 + k - 1) (by omega)).1.trans harc3
    have hmem_I1 : f 2 (r 2 + k - 1) ∈ I 1 := by
      have h := O.I_subinterval 1 (r 2 + k - 1 - r₀) (by omega)
      simpa only [hr1, show r₀ + (r 2 + k - 1 - r₀) = r 2 + k - 1 by omega] using h
    have hnxt_I1 : f 2 (r 2 + k) ∈ I 1 := by
      have h := O.I_subinterval 1 (r 2 + k - r₀) (by omega)
      simpa only [hr1, show r₀ + (r 2 + k - r₀) = r 2 + k by omega] using h
    have harc_chain : E (f 2 (r 2 + k - 1)) (f 2 (r 2 + k)) = true :=
      ((O.chain 2).edge (r 2 + k - 1) (by rw [O.B_card 2]; omega)
        (r 2 + k) (by rw [O.B_card 2]; omega)).mpr (by omega)
    have hsame := card_le_one.mp ((O.cycle 1).heads _ (O.I_sub_C 1 hmem_I1)).le
      (f 1 0) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), harc2⟩)
      (f 2 (r 2 + k)) (mem_outN.mpr ⟨O.I_sub_C 1 hnxt_I1, harc_chain⟩)
    have hnot1 : f 2 (r 2 + k) ∉ B 1 :=
      disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hnxt_I1)
    exact hnot1 (by rw [← hsame]; exact O.f_mem 1 (by omega))
  omega

/-- Dual helper for `m < 2 * k`: when `f 0 (m - 1) ∈ B 2`, `r 2 = r 0`. -/
private theorem large_k_case_minus_r2_eq (O : IsoOrbit q P m k E V C B I f r)
    (hlarge : m < 2 * k) (hm1 : f 0 (m - 1) ∈ B 2) : r 2 = r 0 := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hr0b := O.r_bound 0
  have hr2b := O.r_bound 2
  obtain ⟨hr1_pos, _, hr01, _, _⟩ := O.step_two_case_minus_pin 0 hm1
  change 1 ≤ r 1 at hr1_pos
  change r 0 = r 1 at hr01
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  rw [hr1] at hr1_pos
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 (m - 1), mem_inter.mpr ⟨O.f_mem 0 (by omega), hm1⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  -- First: r₀ ≤ r 2.
  have hge : r₀ ≤ r 2 := by
    by_contra! hlt
    have hf1m_not3 : f 1 (m - 1) ∉ B 3 := by
      intro hmem
      have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 (m - 1), mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    have hf1m_not2 : f 1 (m - 1) ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hidx_eq : f 0 (m - k - r 2) = f 3 r₀ := by
      have h := hI2 (r₀ - r 2) (by omega)
      change f 0 (m - k - r 1 + (r₀ - r 2)) = f 3 (r 2 + (r₀ - r 2)) at h
      simpa only [hr1, show m - k - r₀ + (r₀ - r 2) = m - k - r 2 by omega,
        show r 2 + (r₀ - r 2) = r₀ by omega] using h
    have hbr1 : E (f 1 (m - 1)) (f 2 r₀) = true := by simpa only [hr1] using O.bridge_out 1
    have harc3 : E (f 1 (m - 1)) (f 3 r₀) = true :=
      ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1m_not2 hf1m_not3 r₀ (by omega)).2).symm.trans hbr1
    rw [← hidx_eq] at harc3
    have w1 : Walk E V (f 0 (m - k - r 2)) (f 0 (m - 1)) (m - 1 - (m - k - r 2)) :=
      O.block_walk 0 (by omega) (by omega)
    have w2 : Walk E V (f 1 r₀) (f 1 (m - 1)) (m - 1 - r₀) :=
      O.block_walk 1 (by omega) (by omega)
    have cyc : Walk E V (f 0 (m - k - r 2)) (f 0 (m - k - r 2))
        ((m - 1 - (m - k - r 2) + 1) + (m - 1 - r₀ + 1)) :=
      (w1.snoc (O.f_mem_V 1 (by omega)) (O.bridge_out 0)).append
        (w2.snoc (O.f_mem_V 0 (by omega)) harc3)
    exact O.free (f 0 (m - k - r 2)) _ (by omega) (by omega) cyc
  -- Second: r 2 ≤ r₀ (via (O.cycle 1).incoming at f 2 (r 2) ∈ I 1).
  have hle : r 2 ≤ r₀ := by
    by_contra! hgt
    have hf1m_not3 : f 1 (m - 1) ∉ B 3 := by
      intro hmem
      have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 (m - 1), mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    have hf1m_not2 : f 1 (m - 1) ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hu2_I : f 3 (r 2) ∈ I 2 := by simpa only [Nat.add_zero] using O.I_subinterval 2 0 (by omega)
    have hu2_not1 : f 3 (r 2) ∉ B 1 := disjoint_left.mp (O.I_disjoint_prev_B 1) hu2_I
    have hu2_not2 : f 3 (r 2) ∉ B 2 :=
      disjoint_left.mp (O.disjoint_adj 2).symm (O.I_subset_next_B 2 hu2_I)
    have harc3 : E (f 1 (m - 1)) (f 3 (r 2)) = true :=
      (O.twin 1 _ (O.f_mem_V 3 (by omega)) hu2_not1 hu2_not2 (m - 1) (by omega)).1.trans (O.bridge_out 2)
    have harc2 : E (f 1 (m - 1)) (f 2 (r 2)) = true :=
      (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1m_not2 hf1m_not3 (r 2) (by omega)).2.trans harc3
    have hmem_I1 : f 2 (r 2) ∈ I 1 := by
      have h := O.I_subinterval 1 (r 2 - r₀) (by omega)
      simpa only [hr1, show r₀ + (r 2 - r₀) = r 2 by omega] using h
    have hprev_I1 : f 2 (r 2 - 1) ∈ I 1 := by
      have h := O.I_subinterval 1 (r 2 - 1 - r₀) (by omega)
      simpa only [hr1, show r₀ + (r 2 - 1 - r₀) = r 2 - 1 by omega] using h
    have harc_chain : E (f 2 (r 2 - 1)) (f 2 (r 2)) = true :=
      ((O.chain 2).edge (r 2 - 1) (by rw [O.B_card 2]; omega)
        (r 2) (by rw [O.B_card 2]; omega)).mpr (by omega)
    have hsame := card_le_one.mp ((O.cycle 1).incoming _ (O.I_sub_C 1 hmem_I1)).le
      (f 1 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), harc2⟩)
      (f 2 (r 2 - 1)) (mem_inN.mpr ⟨O.I_sub_C 1 hprev_I1, harc_chain⟩)
    have hnot1 : f 2 (r 2 - 1) ∉ B 1 :=
      disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hprev_I1)
    exact hnot1 (by rw [← hsame]; exact O.f_mem 1 (by omega))
  omega

/-- Helper for `m < 2 * k`: kills `f 0 0 ∈ B 2` whenever `2 * r 0 + k < m`. -/
private theorem large_k_kill_plus_small_r (O : IsoOrbit q P m k E V C B I f r)
    (hlarge : m < 2 * k) (h0 : f 0 0 ∈ B 2) (hsmall : 2 * r 0 + k < m) : False := by
  have hm := O.hm_pos
  have hk := O.hk
  obtain ⟨hr1k_lt, hf0_eq, hr01, _, _⟩ := O.step_two_case_plus_pin 0 h0
  change r 1 + k < m at hr1k_lt
  change f 0 0 = f 2 (r 1 + k) at hf0_eq
  change r 0 = r 1 at hr01
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  have hr2 : r 2 = r₀ := O.large_k_case_plus_r2_eq hlarge h0
  rw [hr1] at hr1k_lt hf0_eq
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 0, mem_inter.mpr ⟨O.f_mem 0 (by omega), h0⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  -- Show z = f 1 (r₀ + k - 1) ∉ B 3.
  have hz_not3 : f 1 (r₀ + k - 1) ∉ B 3 := by
    intro hmem
    have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 (r₀ + k - 1), mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
    have hr0_end := O.no_both_step_two_middle_offset hne02 hne13
    have hr0_0 : r₀ = 0 := by rcases hr0_end with h | h <;> omega
    rcases O.step_two_mem_component 1 (by omega) hmem with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
    · change r₀ + k - 1 + r 2 + k < m at hbad
      rw [hr2] at hbad; omega
    · change m ≤ r₀ + k - 1 + r 2 at hbad
      rw [hr2] at hbad; omega
  have hz_not2 : f 1 (r₀ + k - 1) ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
  -- twin 2 transfers bridge_in 0 (z → f 0 0 = f 2 (r₀ + k)) to z → x = f 3 (r₀ + k).
  have harc_zx : E (f 1 (r₀ + k - 1)) (f 3 (r₀ + k)) = true :=
    ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 (r₀ + k) hr1k_lt).2).symm.trans
      (hf0_eq ▸ O.bridge_in 0)
  -- Show x = f 3 (r₀ + k) ∉ B 0 and ∉ B 1.
  have hx_not0 : f 3 (r₀ + k) ∉ B 0 := by
    intro hx0
    have hz_I0 : f 1 (r₀ + k - 1) ∈ I 0 := by
      have h := O.I_subinterval 0 (k - 1) (by omega)
      simpa only [show r 0 + (k - 1) = r₀ + k - 1 by omega] using h
    have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hz_I0)).le
      (f 3 (r₀ + k)) (mem_outN.mpr ⟨O.B_sub_C 0 hx0, harc_zx⟩)
      (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), O.bridge_in 0⟩)
    exact disjoint_left.mp (O.disjoint_adj 2) (O.f_mem 2 hr1k_lt)
      (by rw [← hf0_eq, ← hsame]; exact O.f_mem 3 hr1k_lt)
  have hx_not1 : f 3 (r₀ + k) ∉ B 1 := by
    intro hx1
    have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 3 (r₀ + k), mem_inter.mpr ⟨hx1, O.f_mem 3 hr1k_lt⟩⟩
    have hr0_end := O.no_both_step_two_middle_offset hne02 hne13
    have hr0_0 : r₀ = 0 := by rcases hr0_end with h | h <;> omega
    obtain ⟨idx, hidx, hidxEq⟩ := (O.chain 1).index hx1
    rw [O.B_card 1] at hidx
    have hmem3 : f 1 idx ∈ B 3 := by rw [hidxEq]; exact O.f_mem 3 hr1k_lt
    rcases O.step_two_mem_component 1 hidx hmem3 with ⟨_, hlt, heq⟩ | ⟨_, hbad, _⟩
    · change idx + r 2 + k < m at hlt
      change f 1 idx = f 3 (idx + r 2 + k) at heq
      rw [hr2, hr0_0] at hlt heq
      have hidx0 : idx = 0 := by
        have := O.f_inj 3 (by omega) hr1k_lt (heq.symm.trans hidxEq)
        omega
      rw [← hidxEq, hidx0] at harc_zx
      have := ((O.chain 1).edge (r₀ + k - 1) (by rw [O.B_card 1]; omega)
        0 (by rw [O.B_card 1]; omega)).mp harc_zx
      omega
    · change m ≤ idx + r 2 at hbad
      rw [hr2, hr0_0] at hbad; omega
  -- twin 0 gives E (f 0 (r₀ + k - 1)) (f 3 (r₀ + k)) = true; since b ≤ r₀ + k - 1 < a, f 0 (r₀ + k - 1) ∈ B 3!
  have harc_0x : E (f 0 (r₀ + k - 1)) (f 3 (r₀ + k)) = true :=
    (O.twin 0 _ (O.f_mem_V 3 hr1k_lt) hx_not0 hx_not1 (r₀ + k - 1) (by omega)).1.trans harc_zx
  have hf0_in3 : f 0 (r₀ + k - 1) = f 3 (r₀ + (r₀ + k - 1 - (m - k - r₀))) := by
    have h := hI2 (r₀ + k - 1 - (m - k - r₀)) (by omega)
    change f 0 (m - k - r 1 + (r₀ + k - 1 - (m - k - r₀))) = f 3 (r 2 + (r₀ + k - 1 - (m - k - r₀))) at h
    simpa only [hr1, hr2, show m - k - r₀ + (r₀ + k - 1 - (m - k - r₀)) = r₀ + k - 1 by omega] using h
  rw [hf0_in3] at harc_0x
  have hstep := ((O.chain 3).edge (r₀ + (r₀ + k - 1 - (m - k - r₀))) (by rw [O.B_card 3]; omega)
    (r₀ + k) (by rw [O.B_card 3]; exact hr1k_lt)).mp harc_0x
  omega

/-- Dual helper for `m < 2 * k`: kills `f 0 (m - 1) ∈ B 2` whenever `m < 2 * r 0 + k`. -/
private theorem large_k_kill_minus_large_r (O : IsoOrbit q P m k E V C B I f r)
    (hlarge : m < 2 * k) (hm1 : f 0 (m - 1) ∈ B 2) (hbig : m < 2 * r 0 + k) : False := by
  have hm := O.hm_pos
  have hk := O.hk
  have hr0b := O.r_bound 0
  obtain ⟨hr1_pos, hfm1_eq, hr01, _, _⟩ := O.step_two_case_minus_pin 0 hm1
  change 1 ≤ r 1 at hr1_pos
  change f 0 (m - 1) = f 2 (r 1 - 1) at hfm1_eq
  change r 0 = r 1 at hr01
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  have hr2 : r 2 = r₀ := O.large_k_case_minus_r2_eq hlarge hm1
  rw [hr1] at hr1_pos hfm1_eq
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 (m - 1), mem_inter.mpr ⟨O.f_mem 0 (by omega), hm1⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  -- Show z = f 1 r₀ ∉ B 3.
  have hz_not3 : f 1 r₀ ∉ B 3 := by
    intro hmem
    have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 r₀, mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
    have hr0_end := O.no_both_step_two_middle_offset hne02 hne13
    have hr0_m : r₀ + k = m := by rcases hr0_end with h | h <;> omega
    rcases O.step_two_mem_component 1 (by omega) hmem with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
    · change r₀ + r 2 + k < m at hbad
      rw [hr2] at hbad; omega
    · change m ≤ r₀ + r 2 at hbad
      rw [hr2] at hbad; omega
  have hz_not2 : f 1 r₀ ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
  -- twin 2 transfers bridge_out 0 (f 2 (r₀ - 1) = f 0 (m - 1) → z) to x = f 3 (r₀ - 1) → z.
  have harc_xz : E (f 3 (r₀ - 1)) (f 1 r₀) = true :=
    ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 (r₀ - 1) (by omega)).1).symm.trans
      (hfm1_eq ▸ O.bridge_out 0)
  -- Show x = f 3 (r₀ - 1) ∉ B 0 and ∉ B 1.
  have hx_not0 : f 3 (r₀ - 1) ∉ B 0 := by
    intro hx0
    have hz_I0 : f 1 r₀ ∈ I 0 := by simpa only [Nat.add_zero] using O.I_subinterval 0 0 (by omega)
    have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hz_I0)).le
      (f 3 (r₀ - 1)) (mem_inN.mpr ⟨O.B_sub_C 0 hx0, harc_xz⟩)
      (f 0 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), O.bridge_out 0⟩)
    exact disjoint_left.mp (O.disjoint_adj 2) (O.f_mem 2 (i := r₀ - 1) (by omega))
      (by rw [← hfm1_eq, ← hsame]; exact O.f_mem 3 (by omega))
  have hx_not1 : f 3 (r₀ - 1) ∉ B 1 := by
    intro hx1
    have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 3 (r₀ - 1), mem_inter.mpr ⟨hx1, O.f_mem 3 (by omega)⟩⟩
    have hr0_end := O.no_both_step_two_middle_offset hne02 hne13
    have hr0_m : r₀ + k = m := by rcases hr0_end with h | h <;> omega
    obtain ⟨idx, hidx, hidxEq⟩ := (O.chain 1).index hx1
    rw [O.B_card 1] at hidx
    have hmem3 : f 1 idx ∈ B 3 := by rw [hidxEq]; exact O.f_mem 3 (by omega)
    rcases O.step_two_mem_component 1 hidx hmem3 with ⟨_, hbad, _⟩ | ⟨_, hge, heq⟩
    · change idx + r 2 + k < m at hbad
      rw [hr2] at hbad; omega
    · change m ≤ idx + r 2 at hge
      change f 1 idx = f 3 (idx + r 2 - m) at heq
      rw [hr2] at hge heq
      have hidxm : idx = m - 1 := by
        have := O.f_inj 3 (by omega) (by omega) (heq.symm.trans hidxEq)
        omega
      rw [← hidxEq, hidxm] at harc_xz
      have := ((O.chain 1).edge (m - 1) (by rw [O.B_card 1]; omega)
        r₀ (by rw [O.B_card 1]; omega)).mp harc_xz
      omega
  -- twin 0 gives E (f 3 (r₀ - 1)) (f 0 r₀) = true; since b < r₀ ≤ a, f 0 r₀ ∈ B 3!
  have harc_x0 : E (f 3 (r₀ - 1)) (f 0 r₀) = true :=
    (O.twin 0 _ (O.f_mem_V 3 (by omega)) hx_not0 hx_not1 r₀ (by omega)).2.trans harc_xz
  have hf0_in3 : f 0 r₀ = f 3 (r₀ + (r₀ - (m - k - r₀))) := by
    have h := hI2 (r₀ - (m - k - r₀)) (by omega)
    change f 0 (m - k - r 1 + (r₀ - (m - k - r₀))) = f 3 (r 2 + (r₀ - (m - k - r₀))) at h
    simpa only [hr1, hr2, show m - k - r₀ + (r₀ - (m - k - r₀)) = r₀ by omega] using h
  rw [hf0_in3] at harc_x0
  have hstep := ((O.chain 3).edge (r₀ - 1) (by rw [O.B_card 3]; omega)
    (r₀ + (r₀ - (m - k - r₀))) (by rw [O.B_card 3]; omega)).mp harc_x0
  omega

/-- Helper for `m < 2 * k`: kills `f 0 0 ∈ B 2` whenever `m < 2 * r 0 + k`. -/
private theorem large_k_kill_plus_large_r (O : IsoOrbit q P m k E V C B I f r)
    (hlarge : m < 2 * k) (h0 : f 0 0 ∈ B 2) (hbig : m < 2 * r 0 + k) : False := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  obtain ⟨hr1k_lt, _, hr01, h0_u2, h0_w2⟩ := O.step_two_case_plus_pin 0 h0
  change r 1 + k < m at hr1k_lt
  change r 0 = r 1 at hr01
  change f 0 (m - k - r 1) = f 3 (r 2) at h0_u2
  change f 0 (m - 1 - r 1) = f 3 (r 2 + k - 1) at h0_w2
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  have hr2 : r 2 = r₀ := O.large_k_case_plus_r2_eq hlarge h0
  rw [hr1] at hr1k_lt
  rw [hr1, hr2] at h0_u2 h0_w2
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 0, mem_inter.mpr ⟨O.f_mem 0 (by omega), h0⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  let b := m - k - r₀
  let a := m - 1 - r₀
  change f 0 b = f 3 r₀ at h0_u2
  change f 0 a = f 3 (r₀ + k - 1) at h0_w2
  -- By dual helper, f 0 (m - 1) ∉ B 2, hence NO f 0 i with a < i < m lies in B 2!
  have hfm1_not2 : f 0 (m - 1) ∉ B 2 := fun hm1 => O.large_k_kill_minus_large_r hlarge hm1 hbig
  have htail_not2 : ∀ i, a < i → i < m → f 0 i ∉ B 2 := by
    intro i hi1 hi2 hmem
    rcases O.step_two_mem_component 0 hi2 hmem with ⟨_, hbad, _⟩ | ⟨hm1, _, _⟩
    · change i + r 1 + k < m at hbad; rw [hr1] at hbad; omega
    · exact hfm1_not2 hm1
  -- Show f 0 (m - 1) ∈ B 3 via twin 2 on hfm1_wex : f 0 (m - 1) → f 2 r₀.
  have hfm1_B3 : f 0 (m - 1) ∈ B 3 := by
    by_contra hnot3
    have hwex_I : f 2 r₀ ∈ I 1 := by
      have h := O.I_subinterval 1 0 (by omega)
      simpa only [hr1, Nat.add_zero] using h
    have hwex_not0 : f 2 r₀ ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hwex_I
    have hwex_not1 : f 2 r₀ ∉ B 1 :=
      disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hwex_I)
    have hbr1 : E (f 1 (m - 1)) (f 2 r₀) = true := by simpa only [hr1] using O.bridge_out 1
    have harc2 : E (f 0 (m - 1)) (f 2 r₀) = true :=
      (O.twin 0 _ (O.f_mem_V 2 (by omega)) hwex_not0 hwex_not1 (m - 1) (by omega)).1.trans hbr1
    have harc3 : E (f 0 (m - 1)) (f 3 r₀) = true :=
      ((O.twin 2 _ (O.f_mem_V 0 (by omega)) hfm1_not2 hnot3 r₀ (by omega)).2).symm.trans harc2
    rw [← h0_u2] at harc3
    have := ((O.chain 0).edge (m - 1) (by rw [O.B_card 0]; omega) b (by rw [O.B_card 0]; omega)).mp harc3
    omega
  -- Since r₀ + k - 1 + r₀ ≥ m, NOT all of f 0 (a + 1)..f 0 (m - 1) can lie in B 3!
  have hex_out : ∃ t, a < t ∧ t < m - 1 ∧ f 0 t ∉ B 3 ∧ f 0 (t + 1) ∈ B 3 := by
    -- First show ∃ t ∈ (a, m - 1) with f 0 t ∉ B 3.
    have hex_some : ∃ t, a < t ∧ t < m - 1 ∧ f 0 t ∉ B 3 := by
      by_contra hall
      have hstep_all : ∀ u ≤ r₀, r₀ + k - 1 + u < m ∧ f 0 (a + u) = f 3 (r₀ + k - 1 + u) := by
        intro u
        induction u with
        | zero => intro _; exact ⟨by omega, by simpa only [Nat.add_zero] using h0_w2⟩
        | succ u ih =>
          intro hu
          obtain ⟨hidx_lt, hfeq⟩ := ih (by omega)
          have hmem : f 0 (a + (u + 1)) ∈ B 3 := by
            by_cases hlast : a + (u + 1) = m - 1
            · rw [hlast]; exact hfm1_B3
            · by_contra hno
              exact hall ⟨a + (u + 1), by omega, by omega, hno⟩
          obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hmem
          rw [O.B_card 3] at hj
          have harc : E (f 3 (r₀ + k - 1 + u)) (f 3 j) = true := by
            rw [hfj, ← hfeq]
            exact ((O.chain 0).edge (a + u) (by rw [O.B_card 0]; omega)
              (a + (u + 1)) (by rw [O.B_card 0]; omega)).mpr (by omega)
          have hjeq := ((O.chain 3).edge (r₀ + k - 1 + u) (by rw [O.B_card 3]; exact hidx_lt)
            j (by rw [O.B_card 3]; exact hj)).mp harc
          exact ⟨by omega, hfj.symm.trans (congrArg (f 3) (by omega : j = r₀ + k - 1 + (u + 1)))⟩
      have := (hstep_all r₀ le_rfl).1
      omega
    obtain ⟨t₀, ht0_gt, ht0_lt, ht0_out⟩ := hex_some
    -- Walk up from t₀ to the last out-vertex before m - 1 (which is in B 3).
    have climb : ∀ rem t, rem = m - 1 - t → a < t → t < m - 1 → f 0 t ∉ B 3 →
        ∃ t', a < t' ∧ t' < m - 1 ∧ f 0 t' ∉ B 3 ∧ f 0 (t' + 1) ∈ B 3 := by
      intro rem
      induction rem with
      | zero => intro t hrem _ ht_lt _; omega
      | succ rem ih =>
        intro t hrem ht_gt ht_lt ht_out
        by_cases hnxt : f 0 (t + 1) ∈ B 3
        · exact ⟨t, ht_gt, ht_lt, ht_out, hnxt⟩
        · have hne : t + 1 ≠ m - 1 := fun h => hnxt (by rw [h]; exact hfm1_B3)
          exact ih (t + 1) (by omega) (by omega) (by omega) hnxt
    exact climb (m - 1 - t₀) t₀ rfl ht0_gt ht0_lt ht0_out
  obtain ⟨t, ht_gt, ht_lt, ht_not3, ht1_B3⟩ := hex_out
  obtain ⟨s, hs, hfs⟩ := (O.chain 3).index ht1_B3
  rw [O.B_card 3] at hs
  -- Case split on s: s < r₀, r₀ ≤ s < r₀ + k, or r₀ + k ≤ s!
  by_cases hs_lo : s < r₀
  · -- Cycle: f 0 b →* f 0 (t + 1) (= f 3 s) →* f 3 r₀ (= f 0 b), length ≤ 2*r₀ + k - 1 < q!
    have w1 : Walk E V (f 0 b) (f 0 (t + 1)) (t + 1 - b) := O.block_walk 0 (by omega) (by omega)
    have w2 : Walk E V (f 3 s) (f 3 r₀) (r₀ - s) := O.block_walk 3 hs_lo.le (by omega)
    have w2' : Walk E V (f 0 (t + 1)) (f 0 b) (r₀ - s) := by
      simpa only [hfs, ← h0_u2] using w2
    exact O.free (f 0 b) _ (by omega) (by omega) (w1.append w2')
  · by_cases hs_mid : s < r₀ + k
    · -- Impossible: f 3 s = f 0 (b + (s - r₀)) with b + (s - r₀) ≤ a < t + 1!
      have h := hI2 (s - r₀) (by omega)
      change f 0 (m - k - r 1 + (s - r₀)) = f 3 (r 2 + (s - r₀)) at h
      rw [hr1, hr2, show r₀ + (s - r₀) = s by omega] at h
      have := O.f_inj 0 (by omega) (by omega) (h.trans hfs)
      omega
    · -- r₀ + k ≤ s: twin 2 gives f 0 t → f 2 s, cycle length ≤ m - 1 < q!
      have ht_not2 : f 0 t ∉ B 2 := htail_not2 t ht_gt (by omega)
      have harc3 : E (f 0 t) (f 3 s) = true := by
        rw [hfs]
        exact ((O.chain 0).edge t (by rw [O.B_card 0]; omega) (t + 1) (by rw [O.B_card 0]; omega)).mpr rfl
      have harc2 : E (f 0 t) (f 2 s) = true :=
        (O.twin 2 _ (O.f_mem_V 0 (by omega)) ht_not2 ht_not3 s hs).2.trans harc3
      have w1 : Walk E V (f 0 b) (f 0 t) (t - b) := O.block_walk 0 (by omega) (by omega)
      have w2 : Walk E V (f 2 s) (f 2 (m - 1)) (m - 1 - s) := O.block_walk 2 (by omega) (by omega)
      have hbr2 : E (f 2 (m - 1)) (f 0 b) = true := by
        have h := O.bridge_out 2
        rw [hr2, ← h0_u2] at h
        exact h
      have cyc : Walk E V (f 0 b) (f 0 b) ((t - b + 1) + (m - 1 - s + 1)) :=
        (w1.snoc (O.f_mem_V 2 hs) harc2).append (w2.snoc (O.f_mem_V 0 (by omega)) hbr2)
      exact O.free (f 0 b) _ (by omega) (by omega) cyc

/-- Dual helper for `m < 2 * k`: kills `f 0 (m - 1) ∈ B 2` whenever `2 * r 0 + k < m`. -/
private theorem large_k_kill_minus_small_r (O : IsoOrbit q P m k E V C B I f r)
    (hlarge : m < 2 * k) (hm1 : f 0 (m - 1) ∈ B 2) (hsmall : 2 * r 0 + k < m) : False := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  obtain ⟨hr1_pos, _, hr01, h0_u2, h0_w2⟩ := O.step_two_case_minus_pin 0 hm1
  change 1 ≤ r 1 at hr1_pos
  change r 0 = r 1 at hr01
  change f 0 (m - k - r 1) = f 3 (r 2) at h0_u2
  change f 0 (m - 1 - r 1) = f 3 (r 2 + k - 1) at h0_w2
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  have hr2 : r 2 = r₀ := O.large_k_case_minus_r2_eq hlarge hm1
  rw [hr1] at hr1_pos
  rw [hr1, hr2] at h0_u2 h0_w2
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 (m - 1), mem_inter.mpr ⟨O.f_mem 0 (by omega), hm1⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  let b := m - k - r₀
  let a := m - 1 - r₀
  change f 0 b = f 3 r₀ at h0_u2
  change f 0 a = f 3 (r₀ + k - 1) at h0_w2
  -- By dual helper, f 0 0 ∉ B 2, hence NO f 0 i with i < b lies in B 2!
  have hf0_not2 : f 0 0 ∉ B 2 := fun h0 => O.large_k_kill_plus_small_r hlarge h0 hsmall
  have hhead_not2 : ∀ i < b, f 0 i ∉ B 2 := by
    intro i hi hmem
    rcases O.step_two_mem_component 0 (by omega) hmem with ⟨h0, _, _⟩ | ⟨_, hbad, _⟩
    · exact hf0_not2 h0
    · change m ≤ i + r 1 at hbad; rw [hr1] at hbad; omega
  -- Show f 0 0 ∈ B 3 via twin 2 on hwret_f0 : f 2 (r₀ + k - 1) → f 0 0.
  have hf0_B3 : f 0 0 ∈ B 3 := by
    by_contra hnot3
    have hwret_I : f 2 (r₀ + k - 1) ∈ I 1 := by
      have h := O.I_subinterval 1 (k - 1) (by omega)
      simpa only [hr1, show r₀ + (k - 1) = r₀ + k - 1 by omega] using h
    have hwret_not0 : f 2 (r₀ + k - 1) ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hwret_I
    have hwret_not1 : f 2 (r₀ + k - 1) ∉ B 1 :=
      disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hwret_I)
    have hbr1 : E (f 2 (r₀ + k - 1)) (f 1 0) = true := by simpa only [hr1] using O.bridge_in 1
    have harc2 : E (f 2 (r₀ + k - 1)) (f 0 0) = true :=
      (O.twin 0 _ (O.f_mem_V 2 (by omega)) hwret_not0 hwret_not1 0 (by omega)).2.trans hbr1
    have harc3 : E (f 3 (r₀ + k - 1)) (f 0 0) = true :=
      ((O.twin 2 _ (O.f_mem_V 0 (by omega)) hf0_not2 hnot3 (r₀ + k - 1) (by omega)).1).symm.trans harc2
    rw [← h0_w2] at harc3
    have := ((O.chain 0).edge a (by rw [O.B_card 0]; omega) 0 (by rw [O.B_card 0]; omega)).mp harc3
    omega
  -- Since b > r₀, NOT all of f 0 0..f 0 (b - 1) can lie in B 3!
  have hex_out : ∃ t, 0 < t ∧ t < b ∧ f 0 (t - 1) ∈ B 3 ∧ f 0 t ∉ B 3 := by
    have hex_some : ∃ t, 0 < t ∧ t < b ∧ f 0 t ∉ B 3 := by
      by_contra hall
      have hstep_all : ∀ u ≤ b, u ≤ r₀ ∧ f 0 (b - u) = f 3 (r₀ - u) := by
        intro u
        induction u with
        | zero => intro _; exact ⟨Nat.zero_le _, by simpa only [Nat.sub_zero] using h0_u2⟩
        | succ u ih =>
          intro hu
          obtain ⟨hu_le, hfeq⟩ := ih (by omega)
          have hmem : f 0 (b - (u + 1)) ∈ B 3 := by
            by_cases hzero : b - (u + 1) = 0
            · rw [hzero]; exact hf0_B3
            · by_contra hno
              exact hall ⟨b - (u + 1), by omega, by omega, hno⟩
          obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hmem
          rw [O.B_card 3] at hj
          have harc : E (f 3 j) (f 3 (r₀ - u)) = true := by
            rw [hfj, ← hfeq]
            exact ((O.chain 0).edge (b - (u + 1)) (by rw [O.B_card 0]; omega)
              (b - u) (by rw [O.B_card 0]; omega)).mpr (by omega)
          have hjeq := ((O.chain 3).edge j (by rw [O.B_card 3]; exact hj)
            (r₀ - u) (by rw [O.B_card 3]; omega)).mp harc
          exact ⟨by omega, hfj.symm.trans (congrArg (f 3) (by omega : j = r₀ - (u + 1)))⟩
      have := (hstep_all b le_rfl).1
      omega
    obtain ⟨t₀, ht0_pos, ht0_lt, ht0_out⟩ := hex_some
    have desc : ∀ t, 0 < t → t < b → f 0 t ∉ B 3 →
        ∃ t', 0 < t' ∧ t' < b ∧ f 0 (t' - 1) ∈ B 3 ∧ f 0 t' ∉ B 3 := by
      intro t
      induction t with
      | zero => intro h; omega
      | succ t ih =>
        intro _ ht_lt ht_out
        by_cases hprev : f 0 t ∈ B 3
        · exact ⟨t + 1, by omega, ht_lt, by simpa only [Nat.add_sub_cancel] using hprev, ht_out⟩
        · have ht_pos : 0 < t := by
            by_contra h0
            have : t = 0 := by omega
            exact hprev (by rw [this]; exact hf0_B3)
          exact ih ht_pos (by omega) hprev
    exact desc t₀ ht0_pos ht0_lt ht0_out
  obtain ⟨t, ht_pos, ht_lt, ht1_B3, ht_not3⟩ := hex_out
  obtain ⟨s, hs, hfs⟩ := (O.chain 3).index ht1_B3
  rw [O.B_card 3] at hs
  by_cases hs_hi : r₀ + k ≤ s
  · -- Cycle: f 0 a (= f 3 (r₀ + k - 1)) →* f 3 s (= f 0 (t - 1)) →* f 0 a, length ≤ 2*m - 2*r₀ - k - 1 < q!
    have w1 : Walk E V (f 3 (r₀ + k - 1)) (f 3 s) (s - (r₀ + k - 1)) := O.block_walk 3 (by omega) hs
    have w1' : Walk E V (f 0 a) (f 0 (t - 1)) (s - (r₀ + k - 1)) := by
      simpa only [← h0_w2, hfs] using w1
    have w2 : Walk E V (f 0 (t - 1)) (f 0 a) (a - (t - 1)) := O.block_walk 0 (by omega) (by omega)
    exact O.free (f 0 a) _ (by omega) (by omega) (w1'.append w2)
  · by_cases hs_mid : r₀ ≤ s
    · -- Impossible: f 3 s = f 0 (b + (s - r₀)) with b ≤ b + (s - r₀), while t - 1 < b!
      have h := hI2 (s - r₀) (by omega)
      change f 0 (m - k - r 1 + (s - r₀)) = f 3 (r 2 + (s - r₀)) at h
      rw [hr1, hr2, show r₀ + (s - r₀) = s by omega] at h
      have := O.f_inj 0 (by omega) (by omega) (h.trans hfs)
      omega
    · -- s < r₀: twin 2 gives f 2 s → f 0 t, cycle f 0 a → f 2 0 →* f 2 s → f 0 t →* f 0 a of len ≤ m - 1 < q!
      have ht_not2 : f 0 t ∉ B 2 := hhead_not2 t ht_lt
      have harc3 : E (f 3 s) (f 0 t) = true := by
        rw [hfs]
        exact ((O.chain 0).edge (t - 1) (by rw [O.B_card 0]; omega) t (by rw [O.B_card 0]; omega)).mpr (by omega)
      have harc2 : E (f 2 s) (f 0 t) = true :=
        (O.twin 2 _ (O.f_mem_V 0 (by omega)) ht_not2 ht_not3 s hs).1.trans harc3
      have hbr2 : E (f 0 a) (f 2 0) = true := by
        have h := O.bridge_in 2
        rw [hr2, ← h0_w2] at h
        exact h
      have w1 : Walk E V (f 2 0) (f 2 s) s := by
        simpa only [Nat.sub_zero] using O.block_walk 2 (Nat.zero_le s) hs
      have w2 : Walk E V (f 0 t) (f 0 a) (a - t) := O.block_walk 0 (by omega) (by omega)
      have cyc : Walk E V (f 2 0) (f 2 0) ((s + 1) + (a - t + 1)) :=
        (w1.snoc (O.f_mem_V 0 (by omega)) harc2).append (w2.snoc (O.f_mem_V 2 (by omega)) hbr2)
      exact O.free (f 2 0) _ (by omega) (by omega) cyc

/-- **STEP-2 DISJOINTNESS FOR EVEN `q` AND `m < 2 * k` (ALL `P ≥ 3`):**
Removes the `hstep2` hypothesis from Module #18 completely! -/
theorem step_two_disjoint_of_even_q_large_k (O : IsoOrbit q P m k E V C B I f r)
    (heven : Even q) (hlarge : m < 2 * k) : ∀ t, Disjoint (B t) (B (t + 2)) := by
  intro t
  let O' := shiftBy' O t
  apply disjoint_left.mpr
  intro x hx0 hx2
  have hx0' : x ∈ B (0 + t) := by simpa only [Nat.zero_add] using hx0
  have hx2' : x ∈ B (2 + t) := by simpa only [Nat.add_comm 2 t] using hx2
  have hsum := O'.hsum
  obtain ⟨h, hqh⟩ := heven
  have hne_mid : 2 * r (0 + t) + k ≠ m := by omega
  rcases O'.step_two_overlap_hits_endpoint 0 hx0' hx2' with h0 | hm1
  · by_cases hlt : 2 * r (0 + t) + k < m
    · exact O'.large_k_kill_plus_small_r hlarge h0 hlt
    · exact O'.large_k_kill_plus_large_r hlarge h0 (by omega)
  · by_cases hlt : 2 * r (0 + t) + k < m
    · exact O'.large_k_kill_minus_small_r hlarge hm1 hlt
    · exact O'.large_k_kill_minus_large_r hlarge hm1 (by omega)

/-- **HEADLINE THEOREM 1 (100% Unconditional Large-`k` Even-`q` Kill):**
For EVERY even `q ≥ 2`, EVERY `P ≥ 3`, EVERY `m, k` with `m + k = q + 1` and `m < 2 * k`,
NO `IsoOrbit` exists (ZERO `hstep2`, ZERO `disj`, ZERO `|W|` assumption!). -/
theorem even_q_false_of_large_k (O : IsoOrbit q P m k E V C B I f r)
    (heven : Even q) (hlarge : m < 2 * k) : False :=
  O.even_q_false_of_disjoint_step_two_large_k hlarge
    (O.step_two_disjoint_of_even_q_large_k heven hlarge) heven

end LargeKEvenQ

/-! ### 2. Universal `k = 1` Global Unit-Shift Closure (`M ≠ V` AND `M = V`, ALL `q ≥ 2`!) -/

section K1GlobalUnitShift

variable {q P m : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

/-- **PLUS GLOBAL UNIT-SHIFT CLOSURE (ALL `q ≥ 2`, EVEN OR ODD!):**
Any `k = 1` `IsoOrbit` with global minimal return `d ≥ 2` and propagating `+1` unit shift
(`∀ t, r t = 0 ∧ (∀ i < m - 1, f t i = f (t + d) (i + 1)) ∧ f (t + d + 1) 0 = f t (m - 1)`)
immediately yields `WeightedSD.SmallRow q E V` — whether `M ≠ V` (uniform module) or `M = V`
(`|M| = 1 + q * d` and `∀ u ∈ M, (inN E M u).card ≤ d`)! -/
theorem k1_smallRow_of_global_unit_shift_plus (O : IsoOrbit q P m 1 E V C B I f r)
    (small : WeightedSD.SmallerSmallRow q V.card)
    {d : ℕ} (hd2 : 2 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hglob : ∀ t, r t = 0 ∧ (∀ i < m - 1, f t i = f (t + d) (i + 1)) ∧
      f (t + d + 1) 0 = f t (m - 1)) :
    WeightedSD.SmallRow q E V := by
  classical
  have hq := O.hq
  have hsum := O.hsum
  have hP := O.hP_pos
  have hm2 : 2 ≤ m := by omega
  let M := (range P).biUnion B
  by_cases hproper : M ≠ V
  · exact O.smallRow_of_unit_shift_proper small hm2 d
      (Or.inl (by simpa only [Nat.zero_add] using (hglob 0).2.1)) hproper
  · -- Full host: M = V! Prove M.card = 1 + q * d and ∀ u ∈ M, (inN E M u).card ≤ d.
    have hMV : M = V := by by_contra hne; exact hproper hne
    have hB_sub_M : ∀ t, B t ⊆ M := fun t x hx =>
      mem_biUnion.mpr ⟨t % P, mem_range.mpr (Nat.mod_lt t hP), by rwa [B_mod' O]⟩
    -- Helper: for ANY base t₀, M = insert (f (t₀ + d) 0) ((range d).biUnion (fun s => B (s + t₀))).
    have hM_decomp : ∀ t₀,
        let U := (range d).biUnion (fun s => B (s + t₀))
        M = insert (f (t₀ + d) 0) U ∧ f (t₀ + d) 0 ∉ U ∧ U.card = d * m := by
      intro t₀ U
      have hglob' : ∀ t, r (t + t₀) = 0 ∧
          (∀ i < m - 1, f (t + t₀) i = f (t + d + t₀) (i + 1)) ∧
          f (t + d + 1 + t₀) 0 = f (t + t₀) (m - 1) := by
        intro t
        obtain ⟨h1, h2, h3⟩ := hglob (t + t₀)
        refine ⟨h1, fun i hi => ?_, ?_⟩
        · simpa only [show t + t₀ + d = t + d + t₀ by omega] using h2 i hi
        · simpa only [show t + t₀ + d + 1 = t + d + 1 + t₀ by omega] using h3
      have hsub_all : ∀ t, B (t + t₀) ⊆ insert (f (t₀ + d) 0) U := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          by_cases htd : t < d
          · intro x hx
            exact mem_insert_of_mem (mem_biUnion.mpr ⟨t, mem_range.mpr htd, hx⟩)
          · by_cases hteq : t = d
            · rw [hteq]
              intro x hx
              obtain ⟨i, hi, rfl⟩ := (O.chain (d + t₀)).index hx
              rw [O.B_card (d + t₀)] at hi
              by_cases hi0 : i = 0
              · rw [hi0, show d + t₀ = t₀ + d by omega]; exact mem_insert_self _ _
              · have heq := (hglob' 0).2.1 (i - 1) (by omega)
                rw [show 0 + d + t₀ = d + t₀ by omega, show i - 1 + 1 = i by omega] at heq
                rw [← heq]
                exact mem_insert_of_mem (mem_biUnion.mpr ⟨0, mem_range.mpr (by omega),
                  O.f_mem (0 + t₀) (by omega)⟩)
            · intro x hx
              obtain ⟨i, hi, rfl⟩ := (O.chain (t + t₀)).index hx
              rw [O.B_card (t + t₀)] at hi
              by_cases hi0 : i = 0
              · rw [hi0]
                have heq := (hglob' (t - d - 1)).2.2
                rw [show t - d - 1 + d + 1 + t₀ = t + t₀ by omega] at heq
                rw [heq]
                exact ih (t - d - 1) (by omega) (O.f_mem (t - d - 1 + t₀) (by omega))
              · have heq := (hglob' (t - d)).2.1 (i - 1) (by omega)
                rw [show t - d + d + t₀ = t + t₀ by omega, show i - 1 + 1 = i by omega] at heq
                rw [← heq]
                exact ih (t - d) (by omega) (O.f_mem (t - d + t₀) (by omega))
      have hMeq : M = insert (f (t₀ + d) 0) U := by
        apply Subset.antisymm
        · dsimp only [M]
          rw [← biUnion_shift_eq O t₀]
          intro x hx
          obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx
          exact hsub_all t hxt
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxU
          · exact hB_sub_M (t₀ + d) (O.f_mem (t₀ + d) (by omega))
          · obtain ⟨s, _, hxs⟩ := mem_biUnion.mp hxU
            exact hB_sub_M (s + t₀) hxs
      have hnotU : f (t₀ + d) 0 ∉ U := by
        intro hmem
        obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hmem
        rw [mem_range] at hs
        by_cases hs0 : s = 0
        · rw [hs0, Nat.zero_add] at hxs
          obtain ⟨i, hi, hfi⟩ := (O.chain t₀).index hxs
          rw [O.B_card t₀] at hi
          by_cases him : i = m - 1
          · rw [him] at hfi
            have h1 := (hglob t₀).2.2
            have hsame : f (t₀ + d + 1) 0 = f (t₀ + d) 0 := h1.trans hfi
            exact disjoint_left.mp (O.disjoint_adj (t₀ + d)) (O.f_mem (t₀ + d) (i := 0) (by omega))
              (by rw [← hsame]; exact O.f_mem (t₀ + d + 1) (by omega))
          · have h1 := (hglob t₀).2.1 i (by omega)
            have := O.f_inj (t₀ + d) (by omega) (by omega) (h1.symm.trans hfi)
            omega
        · have hd_disj := hmin (s + t₀) (d - s) (by omega) (by omega)
          rw [show s + t₀ + (d - s) = t₀ + d by omega] at hd_disj
          exact disjoint_left.mp hd_disj hxs (O.f_mem (t₀ + d) (by omega))
      have hUcard : U.card = d * m := by
        have hpw : (range d : Set ℕ).PairwiseDisjoint (fun s => B (s + t₀)) := by
          intro a ha b hb hab
          rw [mem_coe, mem_range] at ha hb
          by_cases hlt : a < b
          · simpa only [show a + t₀ + (b - a) = b + t₀ by omega] using
              hmin (a + t₀) (b - a) (by omega) (by omega)
          · have h := hmin (b + t₀) (a - b) (by omega) (by omega)
            rw [show b + t₀ + (a - b) = a + t₀ by omega] at h
            exact h.symm
        rw [card_biUnion hpw]
        calc ∑ s ∈ range d, (B (s + t₀)).card
            = ∑ _s ∈ range d, m := sum_congr rfl (fun s _ => O.B_card (s + t₀))
          _ = d * m := by rw [sum_const, card_range, smul_eq_mul]
      exact ⟨hMeq, hnotU, hUcard⟩
    -- Cardinality of M is 1 + q * d!
    obtain ⟨hM0, hnot0, hU0card⟩ := hM_decomp 0
    have hMcard : M.card = 1 + q * d := by
      rw [hM0, card_insert_of_notMem hnot0, hU0card]
      have hqm : q = m := by omega
      rw [hqm, Nat.mul_comm]
      omega
    -- Every u ∈ M equals f t 0 for some t ≥ 1!
    have hhit0 : ∀ u ∈ M, ∃ t, 1 ≤ t ∧ u = f t 0 := by
      have hdesc : ∀ rem t i, rem = m - 1 - i → i < m → ∃ s, f t i = f s 0 := by
        intro rem
        induction rem with
        | zero =>
          intro t i hrem hi
          have him : i = m - 1 := by omega
          rw [him]
          exact ⟨t + d + 1, (hglob t).2.2.symm⟩
        | succ rem ih =>
          intro t i hrem hi
          have heq := (hglob t).2.1 i (by omega)
          obtain ⟨s, hs⟩ := ih (t + d) (i + 1) (by omega) (by omega)
          exact ⟨s, heq.trans hs⟩
      intro u hu
      obtain ⟨t, _, hut⟩ := mem_biUnion.mp hu
      obtain ⟨i, hi, rfl⟩ := (O.chain t).index hut
      rw [O.B_card t] at hi
      obtain ⟨s, hs⟩ := hdesc (m - 1 - i) t i rfl hi
      refine ⟨s + P, by omega, ?_⟩
      rw [O.f_per s 0]
      exact hs
    -- Bound (inN E M u).card ≤ d for every u ∈ M!
    have hdeg : ∀ u ∈ M, (inN E M u).card ≤ d := by
      intro u hu
      obtain ⟨t, ht1, rfl⟩ := hhit0 u hu
      obtain ⟨hMt, _, _⟩ := hM_decomp t
      -- Every x ∈ inN E M (f t 0) lies in {f (t + s) 0 : 1 ≤ s ≤ d}!
      let S := (Ico 1 (d + 1)).image (fun s => f (t + s) 0)
      have hsub : inN E M (f t 0) ⊆ S := by
        intro x hx
        obtain ⟨hxM, harc⟩ := mem_inN.mp hx
        rw [hMt] at hxM
        rcases mem_insert.mp hxM with rfl | hxU
        · exact mem_image.mpr ⟨d, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
        · obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hxU
          rw [mem_range] at hs
          obtain ⟨j, hj, rfl⟩ := (O.chain (s + t)).index hxs
          rw [O.B_card (s + t)] at hj
          by_cases hs0 : s = 0
          · rw [hs0, Nat.zero_add] at harc
            have := ((O.chain t).edge j (by rw [O.B_card t]; exact hj) 0 (by rw [O.B_card t]; omega)).mp harc
            omega
          · by_cases hj0 : j = 0
            · rw [hj0, Nat.add_comm s t]
              exact mem_image.mpr ⟨s, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
            · -- 1 ≤ s < d, 1 ≤ j < m: twin_range transfers E (f (s + t) j) (f t 0) to f (t - 1) (j - 1) → f t 0, cycle len j + 1 ≤ q!
              exfalso
              have hout : ∀ u', s + t ≤ u' → u' ≤ t + d - 1 → f t 0 ∉ B u' := by
                intro u' hu1 hu2
                have hd_disj := hmin t (u' - t) (by omega) (by omega)
                rw [Nat.add_sub_cancel' (by omega : t ≤ u')] at hd_disj
                exact disjoint_left.mp hd_disj (O.f_mem t (by omega))
              have harc_dm1 : E (f (t + d - 1) j) (f t 0) = true :=
                ((twin_range' O (O.f_mem_V t (by omega)) (by omega : s + t ≤ t + d - 1) hout j hj).1).symm.trans harc
              have hshift := (hglob (t - 1)).2.1 (j - 1) (by omega)
              rw [show t - 1 + d = t + d - 1 by omega, show j - 1 + 1 = j by omega] at hshift
              rw [← hshift] at harc_dm1
              have hbr_prev : E (f t 0) (f (t - 1) 0) = true := by
                have h := O.bridge_in (t - 1)
                rw [(hglob (t - 1)).1, show t - 1 + 1 = t by omega] at h
                exact h
              have w1 : Walk E V (f (t - 1) 0) (f (t - 1) (j - 1)) (j - 1) := by
                simpa only [Nat.sub_zero] using O.block_walk (t - 1) (Nat.zero_le (j - 1)) (by omega)
              have cyc : Walk E V (f t 0) (f t 0) ((j - 1 + 1) + 1) :=
                Walk.step (O.f_mem_V (t - 1) (by omega)) hbr_prev
                  (w1.snoc (O.f_mem_V t (by omega)) harc_dm1)
              exact O.free (f t 0) _ (by omega) (by omega) cyc
      have hScard : S.card ≤ d := by
        calc S.card ≤ (Ico 1 (d + 1)).card := card_image_le
          _ = d := by rw [Nat.card_Ico]; omega
      exact (card_le_card hsub).trans hScard
    have hMne : M.Nonempty := ⟨f 0 0, hB_sub_M 0 (O.f_mem 0 (by omega))⟩
    rw [← hMV]
    exact smallRow_of_inRegular_host hMne (by omega) hdeg

/-- **MINUS GLOBAL UNIT-SHIFT CLOSURE (ALL `q ≥ 2`, EVEN OR ODD!):**
Exact dual of `k1_smallRow_of_global_unit_shift_plus`: for `r t = m - 1`, `f t (i + 1) = f (t + d) i`,
and `f (t + d + 1) (m - 1) = f t 0`, again `M.card = 1 + q * d` and `∀ u ∈ M, (inN E M u).card ≤ d`,
firing `smallRow_of_unit_shift_proper` (`M ≠ V`) and `smallRow_of_inRegular_host` (`M = V`)! -/
theorem k1_smallRow_of_global_unit_shift_minus (O : IsoOrbit q P m 1 E V C B I f r)
    (small : WeightedSD.SmallerSmallRow q V.card)
    {d : ℕ} (hd2 : 2 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hglob : ∀ t, r t = m - 1 ∧ (∀ i < m - 1, f t (i + 1) = f (t + d) i) ∧
      f (t + d + 1) (m - 1) = f t 0) :
    WeightedSD.SmallRow q E V := by
  classical
  have hq := O.hq
  have hsum := O.hsum
  have hP := O.hP_pos
  have hm2 : 2 ≤ m := by omega
  let M := (range P).biUnion B
  by_cases hproper : M ≠ V
  · exact O.smallRow_of_unit_shift_proper small hm2 d
      (Or.inr (by simpa only [Nat.zero_add] using (hglob 0).2.1)) hproper
  · have hMV : M = V := by by_contra hne; exact hproper hne
    have hB_sub_M : ∀ t, B t ⊆ M := fun t x hx =>
      mem_biUnion.mpr ⟨t % P, mem_range.mpr (Nat.mod_lt t hP), by rwa [B_mod' O]⟩
    have hM_decomp : ∀ t₀,
        let U := (range d).biUnion (fun s => B (s + t₀))
        M = insert (f (t₀ + d) (m - 1)) U ∧ f (t₀ + d) (m - 1) ∉ U ∧ U.card = d * m := by
      intro t₀ U
      have hglob' : ∀ t, r (t + t₀) = m - 1 ∧
          (∀ i < m - 1, f (t + t₀) (i + 1) = f (t + d + t₀) i) ∧
          f (t + d + 1 + t₀) (m - 1) = f (t + t₀) 0 := by
        intro t
        obtain ⟨h1, h2, h3⟩ := hglob (t + t₀)
        refine ⟨h1, fun i hi => ?_, ?_⟩
        · simpa only [show t + t₀ + d = t + d + t₀ by omega] using h2 i hi
        · simpa only [show t + t₀ + d + 1 = t + d + 1 + t₀ by omega] using h3
      have hsub_all : ∀ t, B (t + t₀) ⊆ insert (f (t₀ + d) (m - 1)) U := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          by_cases htd : t < d
          · intro x hx
            exact mem_insert_of_mem (mem_biUnion.mpr ⟨t, mem_range.mpr htd, hx⟩)
          · by_cases hteq : t = d
            · rw [hteq]
              intro x hx
              obtain ⟨i, hi, rfl⟩ := (O.chain (d + t₀)).index hx
              rw [O.B_card (d + t₀)] at hi
              by_cases him : i = m - 1
              · rw [him, show d + t₀ = t₀ + d by omega]; exact mem_insert_self _ _
              · have heq := (hglob' 0).2.1 i (by omega)
                rw [show 0 + d + t₀ = d + t₀ by omega] at heq
                rw [← heq]
                exact mem_insert_of_mem (mem_biUnion.mpr ⟨0, mem_range.mpr (by omega),
                  O.f_mem (0 + t₀) (by omega)⟩)
            · intro x hx
              obtain ⟨i, hi, rfl⟩ := (O.chain (t + t₀)).index hx
              rw [O.B_card (t + t₀)] at hi
              by_cases him : i = m - 1
              · rw [him]
                have heq := (hglob' (t - d - 1)).2.2
                rw [show t - d - 1 + d + 1 + t₀ = t + t₀ by omega] at heq
                rw [heq]
                exact ih (t - d - 1) (by omega) (O.f_mem (t - d - 1 + t₀) (by omega))
              · have heq := (hglob' (t - d)).2.1 i (by omega)
                rw [show t - d + d + t₀ = t + t₀ by omega] at heq
                rw [← heq]
                exact ih (t - d) (by omega) (O.f_mem (t - d + t₀) (by omega))
      have hMeq : M = insert (f (t₀ + d) (m - 1)) U := by
        apply Subset.antisymm
        · dsimp only [M]
          rw [← biUnion_shift_eq O t₀]
          intro x hx
          obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx
          exact hsub_all t hxt
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxU
          · exact hB_sub_M (t₀ + d) (O.f_mem (t₀ + d) (by omega))
          · obtain ⟨s, _, hxs⟩ := mem_biUnion.mp hxU
            exact hB_sub_M (s + t₀) hxs
      have hnotU : f (t₀ + d) (m - 1) ∉ U := by
        intro hmem
        obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hmem
        rw [mem_range] at hs
        by_cases hs0 : s = 0
        · rw [hs0, Nat.zero_add] at hxs
          obtain ⟨i, hi, hfi⟩ := (O.chain t₀).index hxs
          rw [O.B_card t₀] at hi
          by_cases hi0 : i = 0
          · rw [hi0] at hfi
            have h1 := (hglob t₀).2.2
            have hsame : f (t₀ + d + 1) (m - 1) = f (t₀ + d) (m - 1) := h1.trans hfi
            exact disjoint_left.mp (O.disjoint_adj (t₀ + d)) (O.f_mem (t₀ + d) (i := m - 1) (by omega))
              (by rw [← hsame]; exact O.f_mem (t₀ + d + 1) (by omega))
          · have h1 := (hglob t₀).2.1 (i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at h1
            have := O.f_inj (t₀ + d) (by omega) (by omega) (h1.symm.trans hfi)
            omega
        · have hd_disj := hmin (s + t₀) (d - s) (by omega) (by omega)
          rw [show s + t₀ + (d - s) = t₀ + d by omega] at hd_disj
          exact disjoint_left.mp hd_disj hxs (O.f_mem (t₀ + d) (by omega))
      have hUcard : U.card = d * m := by
        have hpw : (range d : Set ℕ).PairwiseDisjoint (fun s => B (s + t₀)) := by
          intro a ha b hb hab
          rw [mem_coe, mem_range] at ha hb
          by_cases hlt : a < b
          · simpa only [show a + t₀ + (b - a) = b + t₀ by omega] using
              hmin (a + t₀) (b - a) (by omega) (by omega)
          · have h := hmin (b + t₀) (a - b) (by omega) (by omega)
            rw [show b + t₀ + (a - b) = a + t₀ by omega] at h
            exact h.symm
        rw [card_biUnion hpw]
        calc ∑ s ∈ range d, (B (s + t₀)).card
            = ∑ _s ∈ range d, m := sum_congr rfl (fun s _ => O.B_card (s + t₀))
          _ = d * m := by rw [sum_const, card_range, smul_eq_mul]
      exact ⟨hMeq, hnotU, hUcard⟩
    obtain ⟨hM0, hnot0, hU0card⟩ := hM_decomp 0
    have hMcard : M.card = 1 + q * d := by
      rw [hM0, card_insert_of_notMem hnot0, hU0card]
      have hqm : q = m := by omega
      rw [hqm, Nat.mul_comm]
      omega
    -- Every u ∈ M equals f t 0 for some t! (Via f t i = f (t + d) (i - 1) stepping down to 0!)
    have hhit0 : ∀ u ∈ M, ∃ t, u = f t 0 := by
      have hdown : ∀ i, i < m → ∀ t, ∃ s, f t i = f s 0 := by
        intro i
        induction i with
        | zero => intro _ t; exact ⟨t, rfl⟩
        | succ i ih =>
          intro hi t
          have heq := (hglob t).2.1 i (by omega)
          obtain ⟨s, hs⟩ := ih (by omega) (t + d)
          exact ⟨s, heq.trans hs⟩
      intro u hu
      obtain ⟨t, _, hut⟩ := mem_biUnion.mp hu
      obtain ⟨i, hi, rfl⟩ := (O.chain t).index hut
      rw [O.B_card t] at hi
      exact hdown i hi t
    -- Bound (inN E M u).card ≤ d for every u ∈ M using twin_range all the way to t + d!
    have hdeg : ∀ u ∈ M, (inN E M u).card ≤ d := by
      intro u hu
      obtain ⟨t, rfl⟩ := hhit0 u hu
      obtain ⟨hMt, _, _⟩ := hM_decomp t
      let S := (Ico 1 (d + 1)).image (fun s => f (t + s) (m - 1))
      have hsub : inN E M (f t 0) ⊆ S := by
        intro x hx
        obtain ⟨hxM, harc⟩ := mem_inN.mp hx
        rw [hMt] at hxM
        rcases mem_insert.mp hxM with rfl | hxU
        · exact mem_image.mpr ⟨d, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
        · obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hxU
          rw [mem_range] at hs
          obtain ⟨j, hj, rfl⟩ := (O.chain (s + t)).index hxs
          rw [O.B_card (s + t)] at hj
          by_cases hs0 : s = 0
          · rw [hs0, Nat.zero_add] at harc
            have := ((O.chain t).edge j (by rw [O.B_card t]; exact hj) 0 (by rw [O.B_card t]; omega)).mp harc
            omega
          · by_cases hjm : j = m - 1
            · rw [hjm, Nat.add_comm s t]
              exact mem_image.mpr ⟨s, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
            · -- 1 ≤ s < d, j < m - 1: f t 0 ∉ B (t + 1)..B (t + d), so twin_range gives E (f t (j + 1)) (f t 0) = true!
              exfalso
              have hft0_notd : f t 0 ∉ B (t + d) := by
                have h := (hglob t).2.2
                rw [← h]
                exact disjoint_left.mp (O.disjoint_adj (t + d)).symm (O.f_mem (t + d + 1) (by omega))
              have hout : ∀ u', s + t ≤ u' → u' ≤ t + d → f t 0 ∉ B u' := by
                intro u' hu1 hu2
                by_cases hu'd : u' = t + d
                · rw [hu'd]; exact hft0_notd
                · have hd_disj := hmin t (u' - t) (by omega) (by omega)
                  rw [Nat.add_sub_cancel' (by omega : t ≤ u')] at hd_disj
                  exact disjoint_left.mp hd_disj (O.f_mem t (by omega))
              have harc_d : E (f (t + d) j) (f t 0) = true :=
                ((twin_range' O (O.f_mem_V t (by omega)) (by omega : s + t ≤ t + d) hout j hj).1).symm.trans harc
              have hshift := (hglob t).2.1 j (by omega)
              rw [← hshift] at harc_d
              have := ((O.chain t).edge (j + 1) (by rw [O.B_card t]; omega)
                0 (by rw [O.B_card t]; omega)).mp harc_d
              omega
      have hScard : S.card ≤ d := by
        calc S.card ≤ (Ico 1 (d + 1)).card := card_image_le
          _ = d := by rw [Nat.card_Ico]; omega
      exact (card_le_card hsub).trans hScard
    have hMne : M.Nonempty := ⟨f 0 0, hB_sub_M 0 (O.f_mem 0 (by omega))⟩
    rw [← hMV]
    exact smallRow_of_inRegular_host hMne (by omega) hdeg

end K1GlobalUnitShift

/-! ### 3. Complete `k = 1` Closure for ALL Even `q` (`d = 2` AND `d ≥ 3`!) -/

section K1EvenQ

variable {q P m : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

/-- At `k = 1`, `Even q`, any step-2 overlap `(B 0 ∩ B 2).Nonempty` forces `r 0 = 0 ∨ r 0 = m - 1`! -/
theorem k1_d2_even_q_r_endpoint (O : IsoOrbit q P m 1 E V C B I f r)
    (heven : Even q) (h02 : (B 0 ∩ B 2).Nonempty) :
    r 0 = 0 ∨ r 0 = m - 1 := by
  classical
  have hq := O.hq
  have hsum := O.hsum
  have hr0b := O.r_bound 0
  by_cases h13 : (B 1 ∩ B 3).Nonempty
  · have h := O.no_both_step_two_middle_offset h02 h13
    rcases h with h0 | hm1
    · exact Or.inl h0
    · exact Or.inr (by omega)
  · -- Disjoint (B 1) (B 3): prove r 0 = 0 ∨ r 0 = m - 1 by the 4-block 2r₀ + 2 / 2m - 2r₀ cycle!
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      exact h13 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩
    by_contra hmid
    have hr0_pos : 1 ≤ r 0 := by
      have : r 0 ≠ 0 := fun h => hmid (Or.inl h)
      omega
    have hr0_lt : r 0 + 1 < m := by
      have : r 0 ≠ m - 1 := fun h => hmid (Or.inr h)
      omega
    obtain ⟨_, hr01, h0_u2, _⟩ := O.step_two_r_eq_and_step_three_pin 0 h02
    change r 0 = r 1 at hr01
    change f 0 (m - 1 - r 1) = f 3 (r 2) at h0_u2
    let r₀ := r 0
    have hr1 : r 1 = r₀ := hr01.symm
    rw [hr1] at h0_u2
    let a := m - 1 - r₀
    change f 0 a = f 3 (r 2) at h0_u2
    have ha_pos : 1 ≤ a := by omega
    have ha1_lt : a + 1 < m := by omega
    -- Transfer harc_a_10 : f 0 a → f 1 0 and harc_1m_a : f 1 (m - 1) → f 0 a via twin 1 on I 2 = {f 3 (r 2)}.
    have hw2_I : f 3 (r 2) ∈ I 2 := by simpa only [Nat.add_zero] using O.I_subinterval 2 0 (by omega)
    have hw2_not1 : f 3 (r 2) ∉ B 1 := disjoint_left.mp (O.I_disjoint_prev_B 1) hw2_I
    have hw2_not2 : f 3 (r 2) ∉ B 2 :=
      disjoint_left.mp (O.disjoint_adj 2).symm (O.I_subset_next_B 2 hw2_I)
    have harc_a_10 : E (f 3 (r 2)) (f 1 0) = true := by
      have hbr := O.bridge_in 2
      rw [show r 2 + 1 - 1 = r 2 by omega] at hbr
      exact (O.twin 1 _ (O.f_mem_V 3 (by have := O.r_bound 2; omega)) hw2_not1 hw2_not2 0 (by omega)).2.trans hbr
    have harc_1m_a : E (f 1 (m - 1)) (f 3 (r 2)) = true :=
      (O.twin 1 _ (O.f_mem_V 3 (by have := O.r_bound 2; omega)) hw2_not1 hw2_not2 (m - 1) (by omega)).1.trans
        (O.bridge_out 2)
    -- Transfer to B 2 via twin 2 on f 1 0, f 1 (m - 1) ∉ B 2 ∪ B 3!
    have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hf10_not3 : f 1 0 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    have hf1m_not2 : f 1 (m - 1) ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hf1m_not3 : f 1 (m - 1) ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    have h2_10 : E (f 2 (r 2)) (f 1 0) = true :=
      (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_not3 (r 2) (by have := O.r_bound 2; omega)).1.trans harc_a_10
    have h1m_2 : E (f 1 (m - 1)) (f 2 (r 2)) = true :=
      (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1m_not2 hf1m_not3 (r 2) (by have := O.r_bound 2; omega)).2.trans harc_1m_a
    -- Show r 2 = r₀!
    have hr2 : r 2 = r₀ := by
      have hr2b := O.r_bound 2
      by_cases hmem0 : f 2 (r 2) ∈ B 0
      · obtain ⟨idx, hidx, hidxEq⟩ := (O.chain 0).index hmem0
        rw [O.B_card 0] at hidx
        have hmem2 : f 0 idx ∈ B 2 := by rw [hidxEq]; exact O.f_mem 2 (by omega)
        rcases O.step_two_mem_component 0 hidx hmem2 with ⟨_, hlt, heq⟩ | ⟨_, hge, heq⟩
        · change idx + r 1 + 1 < m at hlt
          change f 0 idx = f 2 (idx + r 1 + 1) at heq
          rw [hr1] at hlt heq
          have hidx_eq : idx + r₀ + 1 = r 2 := O.f_inj 2 hlt (by omega) (heq.symm.trans hidxEq)
          -- Cycle: f 0 0 →* f 0 idx (= f 2 (r 2)) → f 1 0 →* f 1 r₀ → f 0 0, length idx + 1 + r₀ + 1 = r 2 + 1 ≤ q!
          rw [← hidxEq] at h2_10
          have w1 : Walk E V (f 0 0) (f 0 idx) idx := by
            simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le idx) hidx
          have w2 : Walk E V (f 1 0) (f 1 r₀) r₀ := by
            simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le r₀) (by omega)
          have hbr0 : E (f 1 r₀) (f 0 0) = true := by
            have h := O.bridge_in 0; simpa only [show r 0 + 1 - 1 = r₀ by omega] using h
          have cyc : Walk E V (f 0 0) (f 0 0) ((idx + 1) + (r₀ + 1)) :=
            (w1.snoc (O.f_mem_V 1 (by omega)) h2_10).append (w2.snoc (O.f_mem_V 0 (by omega)) hbr0)
          exact (O.free (f 0 0) _ (by omega) (by omega) cyc).elim
        · change m ≤ idx + r 1 at hge
          change f 0 idx = f 2 (idx + r 1 - m) at heq
          rw [hr1] at hge heq
          have hidx_eq : idx + r₀ - m = r 2 := O.f_inj 2 (by omega) (by omega) (heq.symm.trans hidxEq)
          -- Cycle: f 0 idx →* f 0 (m - 1) → f 1 r₀ →* f 1 (m - 1) → f 0 idx, length m - r 2 ≤ q!
          rw [← hidxEq] at h1m_2
          have w1 : Walk E V (f 0 idx) (f 0 (m - 1)) (m - 1 - idx) := O.block_walk 0 (by omega) (by omega)
          have w2 : Walk E V (f 1 r₀) (f 1 (m - 1)) (m - 1 - r₀) := O.block_walk 1 (by omega) (by omega)
          have cyc : Walk E V (f 0 idx) (f 0 idx) ((m - 1 - idx + 1) + (m - 1 - r₀ + 1)) :=
            (w1.snoc (O.f_mem_V 1 (by omega)) (O.bridge_out 0)).append
              (w2.snoc (O.f_mem_V 0 hidx) h1m_2)
          exact (O.free (f 0 idx) _ (by omega) (by omega) cyc).elim
      · -- f 2 (r 2) ∉ B 0 (and ∉ B 1): twin 0 transfers h2_10 and h1m_2!
        have hnot1 : f 2 (r 2) ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.f_mem 2 (by omega))
        obtain ⟨x, hx⟩ := h02
        obtain ⟨hx0, hx2⟩ := mem_inter.mp hx
        rcases O.step_two_overlap_hits_endpoint 0 hx0 hx2 with h0 | hm1
        · obtain ⟨_, hf0_eq, _⟩ := (O.step_two_endpoint_pinning 0).1 h0
          change f 0 0 = f 2 (r 1 + 1) at hf0_eq; rw [hr1] at hf0_eq
          have h00 : E (f 2 (r 2)) (f 2 (r₀ + 1)) = true := by
            rw [← hf0_eq]
            exact (O.twin 0 _ (O.f_mem_V 2 (by omega)) hmem0 hnot1 0 (by omega)).2.trans h2_10
          have := ((O.chain 2).edge (r 2) (by rw [O.B_card 2]; omega)
            (r₀ + 1) (by rw [O.B_card 2]; omega)).mp h00
          omega
        · obtain ⟨_, hfm1_eq, _⟩ := (O.step_two_endpoint_pinning 0).2 hm1
          change f 0 (m - 1) = f 2 (r 1 - 1) at hfm1_eq; rw [hr1] at hfm1_eq
          have hm1' : E (f 2 (r₀ - 1)) (f 2 (r 2)) = true := by
            rw [← hfm1_eq]
            exact (O.twin 0 _ (O.f_mem_V 2 (by omega)) hmem0 hnot1 (m - 1) (by omega)).1.trans h1m_2
          have := ((O.chain 2).edge (r₀ - 1) (by rw [O.B_card 2]; omega)
            (r 2) (by rw [O.B_card 2]; omega)).mp hm1'
          omega
    rw [hr2] at h0_u2 harc_a_10 harc_1m_a
    -- Show z = f 0 (a + 1) ∈ B 2 ∨ B 3 and y = f 0 (a - 1) ∈ B 2 ∨ B 3 (exact same twin 2 + twin 0 + cycle 1 proof!).
    have hz_in : f 0 (a + 1) ∈ B 2 ∨ f 0 (a + 1) ∈ B 3 := by
      by_contra hnot
      have hnot2 : f 0 (a + 1) ∉ B 2 := fun h => hnot (Or.inl h)
      have hnot3 : f 0 (a + 1) ∉ B 3 := fun h => hnot (Or.inr h)
      have harc3 : E (f 3 r₀) (f 0 (a + 1)) = true := by
        rw [← h0_u2]
        exact ((O.chain 0).edge a (by rw [O.B_card 0]; omega) (a + 1) (by rw [O.B_card 0]; exact ha1_lt)).mpr rfl
      have harc2 : E (f 2 r₀) (f 0 (a + 1)) = true :=
        (O.twin 2 _ (O.f_mem_V 0 ha1_lt) hnot2 hnot3 r₀ (by omega)).1.trans harc3
      have hw_I : f 2 r₀ ∈ I 1 := by simpa only [hr1, Nat.add_zero] using O.I_subinterval 1 0 (by omega)
      have hw_not0 : f 2 r₀ ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hw_I
      have hw_not1 : f 2 r₀ ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hw_I)
      have harc1 : E (f 2 r₀) (f 1 (a + 1)) = true :=
        ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hw_not0 hw_not1 (a + 1) ha1_lt).2).symm.trans harc2
      have hbr1 : E (f 2 r₀) (f 1 0) = true := by
        have h := O.bridge_in 1; simpa only [hr1, show r₀ + 1 - 1 = r₀ by omega] using h
      have hsame := card_le_one.mp ((O.cycle 1).heads _ (O.I_sub_C 1 hw_I)).le
        (f 1 (a + 1)) (mem_outN.mpr ⟨O.f_mem_C 1 ha1_lt, harc1⟩)
        (f 1 0) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), hbr1⟩)
      have := O.f_inj 1 ha1_lt (by omega) hsame
      omega
    have hy_in : f 0 (a - 1) ∈ B 2 ∨ f 0 (a - 1) ∈ B 3 := by
      by_contra hnot
      have hnot2 : f 0 (a - 1) ∉ B 2 := fun h => hnot (Or.inl h)
      have hnot3 : f 0 (a - 1) ∉ B 3 := fun h => hnot (Or.inr h)
      have harc3 : E (f 0 (a - 1)) (f 3 r₀) = true := by
        rw [← h0_u2]
        exact ((O.chain 0).edge (a - 1) (by rw [O.B_card 0]; omega) a (by rw [O.B_card 0]; omega)).mpr (by omega)
      have harc2 : E (f 0 (a - 1)) (f 2 r₀) = true :=
        (O.twin 2 _ (O.f_mem_V 0 (by omega)) hnot2 hnot3 r₀ (by omega)).2.trans harc3
      have hw_I : f 2 r₀ ∈ I 1 := by simpa only [hr1, Nat.add_zero] using O.I_subinterval 1 0 (by omega)
      have hw_not0 : f 2 r₀ ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hw_I
      have hw_not1 : f 2 r₀ ∉ B 1 := disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hw_I)
      have harc1 : E (f 1 (a - 1)) (f 2 r₀) = true :=
        ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hw_not0 hw_not1 (a - 1) (by omega)).1).symm.trans harc2
      have hbr1 : E (f 1 (m - 1)) (f 2 r₀) = true := by simpa only [hr1] using O.bridge_out 1
      have hsame := card_le_one.mp ((O.cycle 1).incoming _ (O.I_sub_C 1 hw_I)).le
        (f 1 (a - 1)) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), harc1⟩)
        (f 1 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), hbr1⟩)
      have := O.f_inj 1 (by omega) (by omega) hsame
      omega
    -- Show f 0 0 ∈ B 2 ⇒ f 0 (a + 1) ∉ B 3 ⇒ f 0 (m - 1) ∈ B 2, and symmetrically f 0 (m - 1) ∈ B 2 ⇒ f 0 0 ∈ B 2!
    have h0_imp_m1 : f 0 0 ∈ B 2 → f 0 (m - 1) ∈ B 2 := by
      intro h0
      obtain ⟨_, hf0_eq, _⟩ := (O.step_two_endpoint_pinning 0).1 h0
      change f 0 0 = f 2 (r 1 + 1) at hf0_eq; rw [hr1] at hf0_eq
      have hz_not3 : f 0 (a + 1) ∉ B 3 := by
        intro hz3
        obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hz3
        rw [O.B_card 3] at hj
        have harc : E (f 3 r₀) (f 3 j) = true := by
          rw [hfj, ← h0_u2]
          exact ((O.chain 0).edge a (by rw [O.B_card 0]; omega) (a + 1) (by rw [O.B_card 0]; exact ha1_lt)).mpr rfl
        have hjeq : j = r₀ + 1 := ((O.chain 3).edge r₀ (by rw [O.B_card 3]; omega) j (by rw [O.B_card 3]; exact hj)).mp harc
        have hzeq : f 0 (a + 1) = f 3 (r₀ + 1) := hfj.symm.trans (congrArg (f 3) hjeq)
        have hf1r_not2 : f 1 r₀ ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
        have hf1r_not3 : f 1 r₀ ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
        have hbr0 : E (f 1 r₀) (f 2 (r₀ + 1)) = true := by
          have h := O.bridge_in 0; rw [show r 0 + 1 - 1 = r₀ by omega, hf0_eq] at h; exact h
        have harc3 : E (f 1 r₀) (f 0 (a + 1)) = true := by
          rw [hzeq]
          exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1r_not2 hf1r_not3 (r₀ + 1) hr0_lt).2).symm.trans hbr0
        have hf1r_I0 : f 1 r₀ ∈ I 0 := by simpa only [Nat.add_zero] using O.I_subinterval 0 0 (by omega)
        have hbr0' : E (f 1 r₀) (f 0 0) = true := by
          have h := O.bridge_in 0; simpa only [show r 0 + 1 - 1 = r₀ by omega] using h
        have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hf1r_I0)).le
          (f 0 (a + 1)) (mem_outN.mpr ⟨O.f_mem_C 0 ha1_lt, harc3⟩)
          (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
        have := O.f_inj 0 ha1_lt (by omega) hsame
        omega
      have hz2 : f 0 (a + 1) ∈ B 2 := hz_in.resolve_right hz_not3
      rcases O.step_two_mem_component 0 ha1_lt hz2 with ⟨_, hbad, _⟩ | ⟨hm1, _, _⟩
      · change a + 1 + r 1 + 1 < m at hbad; rw [hr1] at hbad; omega
      · exact hm1
    have hm1_imp_0 : f 0 (m - 1) ∈ B 2 → f 0 0 ∈ B 2 := by
      intro hm1
      obtain ⟨_, hfm1_eq, _⟩ := (O.step_two_endpoint_pinning 0).2 hm1
      change f 0 (m - 1) = f 2 (r 1 - 1) at hfm1_eq; rw [hr1] at hfm1_eq
      have hy_not3 : f 0 (a - 1) ∉ B 3 := by
        intro hy3
        obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hy3
        rw [O.B_card 3] at hj
        have harc : E (f 3 j) (f 3 r₀) = true := by
          rw [hfj, ← h0_u2]
          exact ((O.chain 0).edge (a - 1) (by rw [O.B_card 0]; omega) a (by rw [O.B_card 0]; omega)).mpr (by omega)
        have hjeq : r₀ = j + 1 := ((O.chain 3).edge j (by rw [O.B_card 3]; exact hj) r₀ (by rw [O.B_card 3]; omega)).mp harc
        have hyeq : f 0 (a - 1) = f 3 (r₀ - 1) := hfj.symm.trans (congrArg (f 3) (by omega : j = r₀ - 1))
        have hf1r_not2 : f 1 r₀ ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
        have hf1r_not3 : f 1 r₀ ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
        have hbr0 : E (f 2 (r₀ - 1)) (f 1 r₀) = true := hfm1_eq ▸ O.bridge_out 0
        have harc3 : E (f 0 (a - 1)) (f 1 r₀) = true := by
          rw [hyeq]
          exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1r_not2 hf1r_not3 (r₀ - 1) (by omega)).1).symm.trans hbr0
        have hf1r_I0 : f 1 r₀ ∈ I 0 := by simpa only [Nat.add_zero] using O.I_subinterval 0 0 (by omega)
        have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hf1r_I0)).le
          (f 0 (a - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), harc3⟩)
          (f 0 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), O.bridge_out 0⟩)
        have := O.f_inj 0 (by omega) (by omega) hsame
        omega
      have hy2 : f 0 (a - 1) ∈ B 2 := hy_in.resolve_right hy_not3
      rcases O.step_two_mem_component 0 (by omega) hy2 with ⟨h0, _, _⟩ | ⟨_, hbad, _⟩
      · exact h0
      · change m ≤ a - 1 + r 1 at hbad; rw [hr1] at hbad; omega
    obtain ⟨x, hx⟩ := h02
    obtain ⟨hx0, hx2⟩ := mem_inter.mp hx
    have hboth : f 0 0 ∈ B 2 ∧ f 0 (m - 1) ∈ B 2 := by
      rcases O.step_two_overlap_hits_endpoint 0 hx0 hx2 with h0 | hm1
      · exact ⟨h0, h0_imp_m1 h0⟩
      · exact ⟨hm1_imp_0 hm1, hm1⟩
    obtain ⟨_, hf0_eq, _⟩ := (O.step_two_endpoint_pinning 0).1 hboth.1
    obtain ⟨_, hfm1_eq, _⟩ := (O.step_two_endpoint_pinning 0).2 hboth.2
    change f 0 0 = f 2 (r 1 + 1) at hf0_eq
    change f 0 (m - 1) = f 2 (r 1 - 1) at hfm1_eq
    rw [hr1] at hf0_eq hfm1_eq
    -- Also show f 3 (r₀ - 1) ∉ B 0 and f 3 (r₀ + 1) ∉ B 0!
    -- Wait: if f 3 (r₀ - 1) ∈ B 0, by Chain (B 0) it's f 0 (a - 1), contradicting hy_not3 above!
    have hv_not0 : f 3 (r₀ - 1) ∉ B 0 := by
      intro hv0
      obtain ⟨j, hj, hfj⟩ := (O.chain 0).index hv0
      rw [O.B_card 0] at hj
      have harc : E (f 0 j) (f 0 a) = true := by
        rw [hfj, h0_u2]
        exact ((O.chain 3).edge (r₀ - 1) (by rw [O.B_card 3]; omega) r₀ (by rw [O.B_card 3]; omega)).mpr (by omega)
      have hjeq := ((O.chain 0).edge j (by rw [O.B_card 0]; exact hj) a (by rw [O.B_card 0]; omega)).mp harc
      have hyeq : f 0 (a - 1) = f 3 (r₀ - 1) := (congrArg (f 0) (by omega : a - 1 = j)).trans hfj
      have hf1r_not2 : f 1 r₀ ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hf1r_not3 : f 1 r₀ ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have harc3 : E (f 0 (a - 1)) (f 1 r₀) = true := by
        rw [hyeq]
        exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1r_not2 hf1r_not3 (r₀ - 1) (by omega)).1).symm.trans
          (hfm1_eq ▸ O.bridge_out 0)
      have hf1r_I0 : f 1 r₀ ∈ I 0 := by simpa only [Nat.add_zero] using O.I_subinterval 0 0 (by omega)
      have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hf1r_I0)).le
        (f 0 (a - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), harc3⟩)
        (f 0 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), O.bridge_out 0⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
    have hw_not0 : f 3 (r₀ + 1) ∉ B 0 := by
      intro hw0
      obtain ⟨j, hj, hfj⟩ := (O.chain 0).index hw0
      rw [O.B_card 0] at hj
      have harc : E (f 0 a) (f 0 j) = true := by
        rw [hfj, h0_u2]
        exact ((O.chain 3).edge r₀ (by rw [O.B_card 3]; omega) (r₀ + 1) (by rw [O.B_card 3]; exact hr0_lt)).mpr rfl
      have hjeq := ((O.chain 0).edge a (by rw [O.B_card 0]; omega) j (by rw [O.B_card 0]; exact hj)).mp harc
      have hzeq : f 0 (a + 1) = f 3 (r₀ + 1) := (congrArg (f 0) hjeq.symm).trans hfj
      have hf1r_not2 : f 1 r₀ ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hf1r_not3 : f 1 r₀ ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have hbr0 : E (f 1 r₀) (f 2 (r₀ + 1)) = true := by
        have h := O.bridge_in 0; rw [show r 0 + 1 - 1 = r₀ by omega, hf0_eq] at h; exact h
      have harc3 : E (f 1 r₀) (f 0 (a + 1)) = true := by
        rw [hzeq]
        exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1r_not2 hf1r_not3 (r₀ + 1) hr0_lt).2).symm.trans hbr0
      have hf1r_I0 : f 1 r₀ ∈ I 0 := by simpa only [Nat.add_zero] using O.I_subinterval 0 0 (by omega)
      have hbr0' : E (f 1 r₀) (f 0 0) = true := by
        have h := O.bridge_in 0; simpa only [show r 0 + 1 - 1 = r₀ by omega] using h
      have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hf1r_I0)).le
        (f 0 (a + 1)) (mem_outN.mpr ⟨O.f_mem_C 0 ha1_lt, harc3⟩)
        (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), hbr0'⟩)
      have := O.f_inj 0 ha1_lt (by omega) hsame
      omega
    -- NOW FINISH IN 8 LINES! Since Even q and m = q, 2 * r₀ + 1 ≠ m!
    obtain ⟨L, hqL⟩ := heven
    have hfa_not2 : f 1 a ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hfa_not3 : f 1 a ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    by_cases hlt : 2 * r₀ + 1 < m
    · -- Cycle: f 0 a →* f 0 (m - 1) → f 1 a →* f 1 (m - 1) → f 0 a, len 2 * r₀ + 2 ≤ q!
      have hv_not1 : f 3 (r₀ - 1) ∉ B 1 := disjoint_left.mp hdisj13.symm (O.f_mem 3 (by omega))
      have h3a : E (f 3 (r₀ - 1)) (f 0 a) = true := by
        rw [h0_u2]
        exact ((O.chain 3).edge (r₀ - 1) (by rw [O.B_card 3]; omega) r₀ (by rw [O.B_card 3]; omega)).mpr (by omega)
      have h31 : E (f 3 (r₀ - 1)) (f 1 a) = true :=
        ((O.twin 0 _ (O.f_mem_V 3 (by omega)) hv_not0 hv_not1 a (by omega)).2).symm.trans h3a
      have h21 : E (f 2 (r₀ - 1)) (f 1 a) = true :=
        (O.twin 2 _ (O.f_mem_V 1 (by omega)) hfa_not2 hfa_not3 (r₀ - 1) (by omega)).1.trans h31
      rw [← hfm1_eq] at h21
      rw [← h0_u2] at harc_1m_a
      have w1 : Walk E V (f 0 a) (f 0 (m - 1)) (m - 1 - a) := O.block_walk 0 (by omega) (by omega)
      have w2 : Walk E V (f 1 a) (f 1 (m - 1)) (m - 1 - a) := O.block_walk 1 (by omega) (by omega)
      have cyc : Walk E V (f 0 a) (f 0 a) ((m - 1 - a + 1) + (m - 1 - a + 1)) :=
        (w1.snoc (O.f_mem_V 1 (by omega)) h21).append (w2.snoc (O.f_mem_V 0 (by omega)) harc_1m_a)
      exact O.free (f 0 a) _ (by omega) (by omega) cyc
    · -- m < 2 * r₀ + 1 (since Even m ⇒ m ≠ 2 * r₀ + 1): Cycle f 0 0 →* f 0 a → f 1 0 →* f 1 a → f 0 0, len 2 * a + 2 = 2 * m - 2 * r₀ ≤ q!
      have hgt : m < 2 * r₀ + 1 := by omega
      have hw_not1 : f 3 (r₀ + 1) ∉ B 1 := disjoint_left.mp hdisj13.symm (O.f_mem 3 hr0_lt)
      have ha3 : E (f 0 a) (f 3 (r₀ + 1)) = true := by
        rw [h0_u2]
        exact ((O.chain 3).edge r₀ (by rw [O.B_card 3]; omega) (r₀ + 1) (by rw [O.B_card 3]; exact hr0_lt)).mpr rfl
      have h13' : E (f 1 a) (f 3 (r₀ + 1)) = true :=
        ((O.twin 0 _ (O.f_mem_V 3 hr0_lt) hw_not0 hw_not1 a (by omega)).1).symm.trans ha3
      have h12 : E (f 1 a) (f 2 (r₀ + 1)) = true :=
        (O.twin 2 _ (O.f_mem_V 1 (by omega)) hfa_not2 hfa_not3 (r₀ + 1) hr0_lt).2.trans h13'
      rw [← hf0_eq] at h12
      rw [← h0_u2] at harc_a_10
      have w1 : Walk E V (f 0 0) (f 0 a) a := by
        simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le a) (by omega)
      have w2 : Walk E V (f 1 0) (f 1 a) a := by
        simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le a) (by omega)
      have cyc : Walk E V (f 0 0) (f 0 0) ((a + 1) + (a + 1)) :=
        (w1.snoc (O.f_mem_V 1 (by omega)) harc_a_10).append (w2.snoc (O.f_mem_V 0 (by omega)) h12)
      exact O.free (f 0 0) _ (by omega) (by omega) cyc

/-- At `k = 1`, `d = 2` with `r 0 = 0` and `f 0 0 ∈ B 2`: propagates one full unit-shift step! -/
private theorem k1_d2_step_plus (O : IsoOrbit q P m 1 E V C B I f r)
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
  -- Prove r 2 = 0!
  have hr2 : r 2 = 0 := by
    by_cases hf10_3 : f 1 0 ∈ B 3
    · have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 0, mem_inter.mpr ⟨O.f_mem 1 (by omega), hf10_3⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    · have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hbr0 : E (f 3 (r 2)) (f 1 0) = true := by
        rw [← h0_u2]
        have h := O.bridge_out 0; rwa [hr0] at h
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
          have hidx_lt : idx < m - 1 := by omega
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
  -- Prove f 0 (m - 2) ∈ B 2 (hence ∀ i < m - 1, f 0 i = f 2 (i + 1)!)!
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
  -- Extract full unit shift ∀ i < m - 1, f 0 i = f 2 (i + 1) by descending from m - 2!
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
  -- Prove f 1 0 ∈ B 3 (using the 4-line w_3 := f 4 (r 3) argument!).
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
      · -- j ≤ m - 2: cycle f 0 (m - 1) → f 1 0 →* f 1 j → f 0 (m - 1) of length j + 2 ≤ m = q!
        have hbr0 : E (f 0 (m - 1)) (f 1 0) = true := by simpa only [hr0] using O.bridge_out 0
        have w1 : Walk E V (f 1 0) (f 1 j) j := by
          simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le j) hj
        have cyc : Walk E V (f 0 (m - 1)) (f 0 (m - 1)) ((j + 1) + 1) :=
          Walk.step (O.f_mem_V 1 (by omega)) hbr0 (w1.snoc (O.f_mem_V 0 (by omega)) hbr3)
        exact O.free (f 0 (m - 1)) _ (by omega) (by omega) cyc
    -- Now w3 ∉ B 0..B 3: twin_range 0 3 transfers f 3 (m - 1) → w3 to f 3 0 (= f 0 (m - 1)) → w3, 2-cycle!
    have hout : ∀ s, 0 ≤ s → s ≤ 3 → w3 ∉ B s := by
      intro s _ hs
      interval_cases s
      · exact hw3_not0
      · exact hw3_not1
      · exact hw3_not2
      · exact hw3_not3
    have harc_30_w3 : E (f 3 0) w3 = true := by
      rw [← h0_u2]
      exact (twin_range' O (O.f_mem_V 4 (by omega)) (by omega : 0 ≤ 3) hout (m - 1) (by omega)).1.trans
        (O.bridge_out 3)
    have hbr3' : E w3 (f 3 0) = true := by
      have h := O.bridge_in 3; simpa only [show r 3 + 1 - 1 = r 3 by omega] using h
    have cyc : Walk E V (f 3 0) (f 3 0) 2 :=
      Walk.step (O.f_mem_V 4 (by omega)) harc_30_w3
        (Walk.step (O.f_mem_V 3 (by omega)) hbr3' (Walk.refl _))
    exact O.free (f 3 0) 2 (by omega) (by omega) cyc
  exact ⟨hr1, hr2, hshift, h0_u2.symm, hf10_B3⟩

/-- Dual of `k1_d2_step_plus`: at `k = 1`, `d = 2` with `r 0 = m - 1` and `f 0 (m - 1) ∈ B 2`,
propagates one full `-1` unit-shift step! -/
private theorem k1_d2_step_minus (O : IsoOrbit q P m 1 E V C B I f r)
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
  -- Prove r 2 = m - 1!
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
          have hidx_pos : 0 < idx := by omega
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
  -- Prove f 0 1 ∈ B 2!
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
  -- Extract full unit shift ∀ i < m - 1, f 0 (i + 1) = f 2 i!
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
  -- Prove f 1 (m - 1) ∈ B 3 (exact dual of w_3 argument!).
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
      have hbr3 : E (f 0 0) w3 = true := by
        rw [h0_u2]; exact O.bridge_out 3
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
      · -- 1 ≤ j < m: cycle f 0 0 → f 1 j →* f 1 (m - 1) → f 0 0 of length (m - 1 - j) + 2 = m + 1 - j ≤ m = q!
        have hbr0 : E (f 1 (m - 1)) (f 0 0) = true := by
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
      exact (twin_range' O (O.f_mem_V 4 (by omega)) (by omega : 0 ≤ 3) hout 0 (by omega)).2.trans hbr3'
    have cyc : Walk E V (f 3 (m - 1)) (f 3 (m - 1)) 2 :=
      Walk.step (O.f_mem_V 4 (by omega)) (O.bridge_out 3)
        (Walk.step (O.f_mem_V 3 (by omega)) harc_w3_3m (Walk.refl _))
    exact O.free (f 3 (m - 1)) 2 (by omega) (by omega) cyc
  exact ⟨hr1, hr2, hshift, h0_u2.symm, hf1m_B3⟩

/-- Complete `k = 1`, `d = 2` closure for ALL even `q ≥ 2`! -/
theorem k1_d2_even_q_smallRow (O : IsoOrbit q P m 1 E V C B I f r)
    (heven : Even q) (small : WeightedSD.SmallerSmallRow q V.card)
    (h02 : (B 0 ∩ B 2).Nonempty) : WeightedSD.SmallRow q E V := by
  have hmin2 : ∀ s Δ, 1 ≤ Δ → Δ < 2 → Disjoint (B s) (B (s + Δ)) := by
    intro s Δ h1 h2
    have hΔ : Δ = 1 := by omega
    rw [hΔ]; exact O.disjoint_adj s
  obtain ⟨x, hx⟩ := h02
  obtain ⟨hx0, hx2⟩ := mem_inter.mp hx
  rcases O.k1_d2_even_q_r_endpoint heven ⟨x, hx⟩ with hr0 | hr0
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
        let O' := shiftBy' O t
        have hstep := O'.k1_d2_step_plus (by simpa only [Nat.zero_add, Nat.add_comm 2 t] using ih.2)
          (by simpa only [Nat.zero_add] using ih.1)
        refine ⟨by simpa only [Nat.add_comm 1 t] using hstep.1, ?_⟩
        simpa only [show 1 + t = t + 1 by omega, show 3 + t = t + 1 + 2 by omega] using hstep.2.2.2.2
    have hglob : ∀ t, r t = 0 ∧ (∀ i < m - 1, f t i = f (t + 2) (i + 1)) ∧
        f (t + 2 + 1) 0 = f t (m - 1) := by
      intro t
      let O' := shiftBy' O t
      have hstep := O'.k1_d2_step_plus
        (by simpa only [Nat.zero_add, Nat.add_comm 2 t] using (hind t).2)
        (by simpa only [Nat.zero_add] using (hind t).1)
      refine ⟨(hind t).1, fun i hi => ?_, ?_⟩
      · simpa only [Nat.zero_add, Nat.add_comm 2 t] using hstep.2.2.1 i hi
      · simpa only [Nat.zero_add, show 3 + t = t + 2 + 1 by omega] using hstep.2.2.2.1
    exact O.k1_smallRow_of_global_unit_shift_plus small le_rfl hmin2 hglob
  · have hm1 : f 0 (m - 1) ∈ B 2 := by
      rcases O.step_two_overlap_hits_endpoint 0 hx0 hx2 with h0 | hm1
      · have hlt := ((O.step_two_endpoint_pinning 0).1 h0).1
        have heq := (O.step_two_r_eq_and_step_three_pin 0 ⟨x, hx⟩).2.1
        change r 1 + 1 < m at hlt; change r 0 = r 1 at heq; omega
      · exact hm1
    have hind : ∀ t, r t = m - 1 ∧ f t (m - 1) ∈ B (t + 2) := by
      intro t
      induction t with
      | zero => exact ⟨hr0, hm1⟩
      | succ t ih =>
        let O' := shiftBy' O t
        have hstep := O'.k1_d2_step_minus (by simpa only [Nat.zero_add, Nat.add_comm 2 t] using ih.2)
          (by simpa only [Nat.zero_add] using ih.1)
        refine ⟨by simpa only [Nat.add_comm 1 t] using hstep.1, ?_⟩
        simpa only [show 1 + t = t + 1 by omega, show 3 + t = t + 1 + 2 by omega] using hstep.2.2.2.2
    have hglob : ∀ t, r t = m - 1 ∧ (∀ i < m - 1, f t (i + 1) = f (t + 2) i) ∧
        f (t + 2 + 1) (m - 1) = f t 0 := by
      intro t
      let O' := shiftBy' O t
      have hstep := O'.k1_d2_step_minus
        (by simpa only [Nat.zero_add, Nat.add_comm 2 t] using (hind t).2)
        (by simpa only [Nat.zero_add] using (hind t).1)
      refine ⟨(hind t).1, fun i hi => ?_, ?_⟩
      · simpa only [Nat.zero_add, Nat.add_comm 2 t] using hstep.2.2.1 i hi
      · simpa only [Nat.zero_add, show 3 + t = t + 2 + 1 by omega] using hstep.2.2.2.1
    exact O.k1_smallRow_of_global_unit_shift_minus small le_rfl hmin2 hglob

/-- Helper for `k = 1`, global minimal `d ≥ 3`: kills two-component proper overlaps (BOTH Case `+` and Case `-`). -/
private theorem k1_d3_no_both_components (O : IsoOrbit q P m 1 E V C B I f r)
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
  -- y = f 0 (i₂ + 1) ∉ B d (since every other slot of B d is either in B 0 \ {y} or is f d r' ∈ I (d - 1) ∉ B 0!).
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
        have hBd := O.minimal_d3_I_inter_eq_block hd3 hmin ⟨f d r', mem_inter.mpr ⟨hI, by rw [hfj]; exact O.f_mem 0 hy_idx_lt⟩⟩
        -- If B d = B 0, then f d = f 0, contradicting f 0 0 = f d (r' + 1)!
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
    (twin_range' O (O.f_mem_V 0 hy_idx_lt) (by omega : 1 ≤ d) hy_out (m - 1) (by omega)).1.trans harc_d_y
  have harc_y_1 : E (f 0 (i₂ + 1)) (f 1 0) = true :=
    (twin_range' O (O.f_mem_V 0 hy_idx_lt) (by omega : 1 ≤ d) hy_out 0 (by omega)).2.trans harc_y_d
  by_cases hlt : r 0 < r'
  · -- Cycle 1: f 0 0 →* f 0 (i₂ + 1) → f 1 0 →* f 1 (r 0) → f 0 0, length m + 1 - r' + r 0 ≤ m = q!
    have w1 : Walk E V (f 0 0) (f 0 (i₂ + 1)) (i₂ + 1) := by
      simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (i₂ + 1)) hy_idx_lt
    have w2 : Walk E V (f 1 0) (f 1 (r 0)) (r 0) := by
      simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le (r 0)) (by omega)
    have hbr0 : E (f 1 (r 0)) (f 0 0) = true := by
      have h := O.bridge_in 0; simpa only [show r 0 + 1 - 1 = r 0 by omega] using h
    have cyc : Walk E V (f 0 0) (f 0 0) ((i₂ + 1 + 1) + (r 0 + 1)) :=
      (w1.snoc (O.f_mem_V 1 (by omega)) harc_y_1).append (w2.snoc (O.f_mem_V 0 (by omega)) hbr0)
    exact O.free (f 0 0) _ (by omega) (by omega) cyc
  · by_cases hgt : r' < r 0
    · -- Cycle 2: f 0 (i₂ + 1) →* f 0 (m - 1) → f 1 (r 0) →* f 1 (m - 1) → f 0 (i₂ + 1), length m + 1 + r' - r 0 ≤ m = q!
      have w1 : Walk E V (f 0 (i₂ + 1)) (f 0 (m - 1)) (m - 1 - (i₂ + 1)) := O.block_walk 0 (by omega) (by omega)
      have w2 : Walk E V (f 1 (r 0)) (f 1 (m - 1)) (m - 1 - r 0) := O.block_walk 1 (by omega) (by omega)
      have cyc : Walk E V (f 0 (i₂ + 1)) (f 0 (i₂ + 1)) ((m - 1 - (i₂ + 1) + 1) + (m - 1 - r 0 + 1)) :=
        (w1.snoc (O.f_mem_V 1 (by omega)) (O.bridge_out 0)).append
          (w2.snoc (O.f_mem_V 0 hy_idx_lt) harc_1_y)
      exact O.free (f 0 (i₂ + 1)) _ (by omega) (by omega) cyc
    · -- r 0 = r': ping-pong twin gives E (f 1 (r' - 1)) (f 0 r') = true and E (f 0 r') (f 1 (r' + 1)) = true!
      have hr0_eq : r 0 = r' := by omega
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
        (twin_range' O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d) hf1r_out (r' - 1) (by omega)).1.trans hbr_out0
      have h2_in : E (f 1 r') (f 2 (r' + 1)) = true :=
        (twin_range' O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d) hf1r_out (r' + 1) (by omega)).2.trans hbr_in0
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
      · -- Cycle: f 1 (r' - 1) → f 0 r' →* f 0 (i₂ + 1) → f 1 0 →* f 1 (r' - 1), length m - r' ≤ q!
        have w1 : Walk E V (f 0 r') (f 0 (i₂ + 1)) (i₂ + 1 - r') := O.block_walk 0 (by omega) hy_idx_lt
        have w2 : Walk E V (f 1 0) (f 1 (r' - 1)) (r' - 1) := by
          simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le (r' - 1)) (by omega)
        have cyc : Walk E V (f 0 r') (f 0 r') ((i₂ + 1 - r' + 1) + (r' - 1 + 1)) :=
          (w1.snoc (O.f_mem_V 1 (by omega)) harc_y_1).append (w2.snoc (O.f_mem_V 0 (by omega)) harc_left)
        exact O.free (f 0 r') _ (by omega) (by omega) cyc
      · by_cases hgt2 : i₂ + 1 < r'
        · -- Cycle: f 0 (i₂ + 1) →* f 0 r' → f 1 (r' + 1) →* f 1 (m - 1) → f 0 (i₂ + 1), length r' + 1 ≤ q!
          have w1 : Walk E V (f 0 (i₂ + 1)) (f 0 r') (r' - (i₂ + 1)) := O.block_walk 0 (by omega) (by omega)
          have w2 : Walk E V (f 1 (r' + 1)) (f 1 (m - 1)) (m - 1 - (r' + 1)) := O.block_walk 1 (by omega) (by omega)
          have cyc : Walk E V (f 0 (i₂ + 1)) (f 0 (i₂ + 1)) ((r' - (i₂ + 1) + 1) + (m - 1 - (r' + 1) + 1)) :=
            (w1.snoc (O.f_mem_V 1 (by omega)) harc_right).append (w2.snoc (O.f_mem_V 0 hy_idx_lt) harc_1_y)
          exact O.free (f 0 (i₂ + 1)) _ (by omega) (by omega) cyc
        · -- r' = i₂ + 1: f 0 r' = f 0 (i₂ + 1) ∉ B 1..B d ⇒ E (f 0 r') (f d (r' + 1)) = E (f 0 r') (f 0 0) = true!
          have heq_idx : r' = i₂ + 1 := by omega
          have harc_right' : E (f 0 (i₂ + 1)) (f 1 (r' + 1)) = true := by
            rw [← heq_idx]; exact harc_right
          have hbad : E (f 0 (i₂ + 1)) (f d (r' + 1)) = true :=
            ((twin_range' O (O.f_mem_V 0 hy_idx_lt) (by omega : 1 ≤ d) hy_out (r' + 1) (by omega)).2).symm.trans harc_right'
          rw [← hf00_eq] at hbad
          have := ((O.chain 0).edge (i₂ + 1) (by rw [O.B_card 0]; exact hy_idx_lt)
            0 (by rw [O.B_card 0]; omega)).mp hbad
          omega

/-- Master Lemma for `k = 1`, global minimal `d ≥ 3`, Case `+` proper overlap:
`B 0 ∩ B d = {f d (r' + 1) .. f d (m - 1)}` and `∀ s < d, r s = r (d - 1)`. -/
private theorem k1_d3_plus_const_r (O : IsoOrbit q P m 1 E V C B I f r)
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
  -- First: no f d j with j ≤ r' lies in B 0!
  have hfd_not0 : ∀ j ≤ r', f d j ∉ B 0 := by
    intro j hj hmem
    by_cases hjeq : j = r'
    · rw [hjeq] at hmem
      have hI : f d r' ∈ I (d - 1) := by
        have h := O.I_subinterval (d - 1) 0 (by omega)
        simpa only [show d - 1 + 1 = d by omega, Nat.add_zero] using h
      exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨f d r', mem_inter.mpr ⟨hI, hmem⟩⟩)
    · -- j < r': prefix forces f d 0 ∈ B 0, which gives Case -!
      have hfd0 : f d 0 ∈ B 0 := O.minimal_d3_prefix_of_le_rk hd3 hmin (by omega) hmem 0 (Nat.zero_le _)
      -- Show Case - holds via minimal_d3_proper_overlap_endpoints or directly:
      -- actually f d 0 ∈ B 0 ⇒ by the proof of Case -, let's get f 0 (m - r' + u) = f d u!
      -- Even simpler: if f d 0 ∈ B 0, we can't have hminus AND hplus! Wait: minimal_d3_proper_overlap_endpoints
      -- gave Case + ∨ Case -, so let's directly show f d 0 ∈ B 0 ⇒ f 0 (m - r' + u) = f d u!
      -- Wait: if j < r', then f 0 (m - 1) ∈ B d! Check: f d 0 ∈ B 0, let f 0 i₁ = f d 0,
      -- if i₁ < m - r' then f 0 (i₁ + r') = f d r' ∈ B 0 (impossible); wait: even easier,
      -- just walk forward from f d 0 = f 0 i₁ in B 0: since f 0 0..f 0 (m - 2 - r') are f d (r'+1)..f d (m-1),
      -- i₁ ≥ m - 1 - r', and since f d r' ∉ B 0 and f 0 (m - 1) → f d r' (hex_0!), we get f 0 (m - 1) = f d (r' - 1)
      -- OR we simply note: minimal_d3_boundary_arcs on f d (r' - 1) ∈ B 0?! No, let's check directly:
      -- f d j ∈ B 0 with j < r' ⇒ f d 0 ∈ B 0 ⇒ f 0 i₁ = f d 0 with i₁ ≥ m - 1 - r'!
      obtain ⟨i₁, hi₁, hfi₁⟩ := (O.chain 0).index hfd0
      rw [O.B_card 0] at hi₁
      have hi1_ge : m - 1 - r' ≤ i₁ := by
        by_contra! hlt
        have heq := hplus.2 i₁ (by omega)
        have := O.f_inj d (by omega) (by omega) (heq.symm.trans hfi₁)
        omega
      -- Every f d u (u < r') is in B 0? Actually we only need f d (r' - 1) ∈ B 0 → wait:
      -- If f 0 (m - 1) = f d u (u < r'), then hex_0 : f 0 (m - 1) → f d r' forces u = r' - 1!
      -- Let's check: f d r' ∈ I (d - 1) is ∉ B 0..B (d - 1), so twin_range 0 (d - 1) gives hex_0 : f 0 (m - 1) → f d r'!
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
        exact (twin_range' O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1)) hw_out (m - 1) (by omega)).1.trans hbr
      -- Walk up from i₁: if ALL of [i₁ .. m - 1] lie in B d, then f 0 (m - 1) = f d (m - 1 - i₁), hex_0 gives m - 1 - i₁ = r' - 1, giving hminus!
      -- Otherwise SOME t ∈ [i₁, m - 2] has f 0 t = f d (t - i₁) and f 0 (t + 1) ∉ B d, killing via 6-piece cycle!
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
              (twin_range' O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d) hy_not u (by omega)).1.trans harc_d
            have hret_1 : E (f d r') (f 1 0) = true := by
              have hbr : E (f d r') (f (d - 1) 0) = true := by
                have h := O.bridge_in (d - 1)
                simpa only [show d - 1 + 1 = d by omega, show r (d - 1) + 1 - 1 = r' by omega] using h
              exact (twin_range' O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
                (fun s hs1 hs2 => hw_out s (by omega) hs2) 0 (by omega)).2.trans hbr
            -- Cycle: f 0 (i₁ + u + 1) →* f 0 (m - 1) → f d r' → f 1 0 →* f 1 u → f 0 (i₁ + u + 1), len m - i₁ + 1 ≤ r' + 2!
            -- Wait: exact length = (m - 1 - (i₁ + u + 1) + 1) + 1 + (u + 1) = m - i₁ + 1 ≤ m = q since i₁ ≥ 1!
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
      exact O.k1_d3_no_both_components hd3 hmin hplus hminus
  -- Hence every f 0 i with m - 1 - r' ≤ i < m lies outside B d!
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
  -- Now prove r s = r' for ALL s < d!
  -- Step 1: r s ≤ r' for ALL s < d (via bridge_out s → f 0 (m - 1) → f d (r s)).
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
        (twin_range' O (O.f_mem_V (s + 1) (by omega)) (Nat.zero_le s) hout1 (m - 1) (by omega)).1.trans hbr_s
      have hout2 : ∀ u, s + 1 ≤ u → u ≤ d → f 0 (m - 1) ∉ B u := by
        intro u hu1 hu2
        by_cases hud : u = d
        · rw [hud]; exact hf0_notd (m - 1) (by omega) (by omega)
        · exact disjoint_left.mp (hdisj_lt 0 u (by omega) (by omega)) (O.f_mem 0 (by omega))
      have harc_d : E (f 0 (m - 1)) (f d (r s)) = true :=
        ((twin_range' O (O.f_mem_V 0 (by omega)) (by omega : s + 1 ≤ d) hout2 (r s) (by omega)).2).symm.trans harc0
      have heq := hplus.2 (r s - (r' + 1)) (by omega)
      rw [show r' + 1 + (r s - (r' + 1)) = r s by omega] at heq
      rw [← heq] at harc_d
      have := ((O.chain 0).edge (m - 1) (by rw [O.B_card 0]; omega)
        (r s - (r' + 1)) (by rw [O.B_card 0]; omega)).mp harc_d
      omega
  -- Step 2: r s = r' for ALL 1 ≤ s < d (via bridge_in s → f d (r s) → f 0 0 = f d (r' + 1)).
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
        ((twin_range' O (O.f_mem_V s (by omega)) (by omega : s + 1 ≤ d) hout1 (r s) (by omega)).1).symm.trans hbr_s
      have hout2 : ∀ u, 0 ≤ u → u ≤ s → f d (r s) ∉ B u := by
        intro u _ hu
        by_cases hu0 : u = 0
        · rw [hu0]; exact hfd_not0 (r s) hrs_le
        · exact disjoint_left.mp (hdisj_lt u d (by omega) (by omega)).symm (O.f_mem d (by omega))
      have harc_0 : E (f d (r s)) (f 0 0) = true :=
        (twin_range' O (O.f_mem_V d (by omega)) (Nat.zero_le s) hout2 0 (by omega)).2.trans harc_d
      have h00 : f 0 0 = f d (r' + 1) := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
      rw [h00] at harc_0
      have := ((O.chain d).edge (r s) (by rw [O.B_card d]; omega)
        (r' + 1) (by rw [O.B_card d]; exact hplus.1)).mp harc_0
      omega
  -- Step 3: r 0 = r' (via the 5-step twin chain on bridge_in 0!).
  have hr0_eq : r 0 = r' := by
    have hr0_le := hr_le 0 (by omega)
    have hr0b := O.r_bound 0
    have hbr0 : E (f 1 (r 0)) (f 0 0) = true := by
      have h := O.bridge_in 0; simpa only [show r 0 + 1 - 1 = r 0 by omega] using h
    have hf00_out : ∀ u, 1 ≤ u → u ≤ d - 1 → f 0 0 ∉ B u := fun u hu1 hu2 =>
      disjoint_left.mp (hdisj_lt 0 u (by omega) (by omega)) (O.f_mem 0 (by omega))
    have h1 : E (f (d - 1) (r 0)) (f 0 0) = true :=
      ((twin_range' O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d - 1) hf00_out (r 0) (by omega)).1).symm.trans hbr0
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

/-- Dual Master Lemma for `k = 1`, global minimal `d ≥ 3`, Case `-` proper overlap:
`B 0 ∩ B d = {f d 0 .. f d (r' - 1)}` and `∀ s < d, r s = r (d - 1)`. -/
private theorem k1_d3_minus_const_r (O : IsoOrbit q P m 1 E V C B I f r)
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
        exact (twin_range' O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1)) hw_out 0 (by omega)).2.trans hbr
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
              (twin_range' O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d) hy_not (m - 1 - u) (by omega)).2.trans harc_d
            have hex_1 : E (f 1 (m - 1)) (f d r') = true := by
              have hbr : E (f (d - 1) (m - 1)) (f d r') = true := by
                simpa only [show d - 1 + 1 = d by omega] using O.bridge_out (d - 1)
              exact (twin_range' O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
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
      exact O.k1_d3_no_both_components hd3 hmin hplus hminus
  have hf0_notd : ∀ i < m - r', f 0 i ∉ B d := by
    intro i hi hmem
    obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
    rw [O.B_card d] at hj
    by_cases hjr : r' ≤ j
    · exact hfd_not0 j hjr hj (by rw [hfj]; exact O.f_mem 0 (by omega))
    · have heq := hminus.2 j (by omega)
      have := O.f_inj 0 (by omega) (by omega) (heq.trans hfj)
      omega
  -- Step 1: r' ≤ r s for ALL s < d (via bridge_in s → f d (r s) → f 0 0).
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
        (twin_range' O (O.f_mem_V (s + 1) (by omega)) (Nat.zero_le s) hout1 0 (by omega)).2.trans hbr_s
      have hout2 : ∀ u, s + 1 ≤ u → u ≤ d → f 0 0 ∉ B u := by
        intro u hu1 hu2
        by_cases hud : u = d
        · rw [hud]; exact hf0_notd 0 (by omega)
        · exact disjoint_left.mp (hdisj_lt 0 u (by omega) (by omega)) (O.f_mem 0 (by omega))
      have harc_d : E (f d (r s)) (f 0 0) = true :=
        ((twin_range' O (O.f_mem_V 0 (by omega)) (by omega : s + 1 ≤ d) hout2 (r s) (by omega)).1).symm.trans harc0
      have heq := hminus.2 (r s) hlt
      rw [← heq] at harc_d
      have := ((O.chain 0).edge (m - r' + r s) (by rw [O.B_card 0]; omega)
        0 (by rw [O.B_card 0]; omega)).mp harc_d
      omega
  -- Step 2: r s = r' for ALL 1 ≤ s < d (via bridge_out s → f 0 (m - 1) → f d (r s)).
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
        ((twin_range' O (O.f_mem_V s (by omega)) (by omega : s + 1 ≤ d) hout1 (r s) (by omega)).2).symm.trans hbr_s
      have hout2 : ∀ u, 0 ≤ u → u ≤ s → f d (r s) ∉ B u := by
        intro u _ hu
        by_cases hu0 : u = 0
        · rw [hu0]; exact hfd_not0 (r s) hrs_ge (by omega)
        · exact disjoint_left.mp (hdisj_lt u d (by omega) (by omega)).symm (O.f_mem d (by omega))
      have harc_0 : E (f 0 (m - 1)) (f d (r s)) = true :=
        (twin_range' O (O.f_mem_V d (by omega)) (Nat.zero_le s) hout2 (m - 1) (by omega)).1.trans harc_d
      have hfm1 : f 0 (m - 1) = f d (r' - 1) := by
        simpa only [show m - r' + (r' - 1) = m - 1 by omega] using hminus.2 (r' - 1) (by omega)
      rw [hfm1] at harc_0
      have := ((O.chain d).edge (r' - 1) (by rw [O.B_card d]; omega)
        (r s) (by rw [O.B_card d]; omega)).mp harc_0
      omega
  -- Step 3: r 0 = r' (dual 5-step twin chain on bridge_out 0!).
  have hr0_eq : r 0 = r' := by
    have hr0_ge := hr_ge 0 (by omega)
    have hr0b := O.r_bound 0
    have hbr0 : E (f 0 (m - 1)) (f 1 (r 0)) = true := O.bridge_out 0
    have hfm1_out : ∀ u, 1 ≤ u → u ≤ d - 1 → f 0 (m - 1) ∉ B u := fun u hu1 hu2 =>
      disjoint_left.mp (hdisj_lt 0 u (by omega) (by omega)) (O.f_mem 0 (by omega))
    have h1 : E (f 0 (m - 1)) (f (d - 1) (r 0)) = true :=
      ((twin_range' O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d - 1) hfm1_out (r 0) (by omega)).2).symm.trans hbr0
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

/-- At `k = 1`, `Even q`, global minimal `d ≥ 3`, Case `+` proper overlap forces `r (d - 1) = 0`
AND propagates one full unit-shift step (`r d = 0`, `f (d + 1) 0 = f 0 (m - 1)`, `∀ i < m - 1, f 1 i = f (d + 1) (i + 1)`)! -/
private theorem k1_d3_even_q_step_plus (O : IsoOrbit q P m 1 E V C B I f r)
    (heven : Even q) {d : ℕ} (hd3 : 3 ≤ d)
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
  obtain ⟨hfd_not0, hf0_notd, hr_const⟩ := O.k1_d3_plus_const_r hd3 hmin hneq hplus
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  -- Helper: B (d + 1) ≠ B 1 (since B (d + 1) = B 1 immediately contradicts heven!).
  have hBd1_ne : B (d + 1) ≠ B 1 := by
    intro heq
    let O1 := shiftBy' O 1
    have hdisj1 : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B (s + 1)) (B (t + 1)) := by
      intro s hs t ht hne
      by_cases hlt : s < t
      · simpa only [show s + 1 + (t - s) = t + 1 by omega] using hmin (s + 1) (t - s) (by omega) (by omega)
      · have h := hmin (t + 1) (s - t) (by omega) (by omega)
        rw [show t + 1 + (s - t) = s + 1 by omega] at h
        exact h.symm
    exact (O1.minimal_return_eq_even_q_false hd3 (by simpa only [Nat.zero_add] using heq) hdisj1).2 heven
  -- Helper: w_d = f (d + 1) (r d) ∈ I d MUST equal f 0 (m - 1 - r')!
  have hwd_eq : f (d + 1) (r d) = f 0 (m - 1 - r') := by
    let wd := f (d + 1) (r d)
    have hwd_Id : wd ∈ I d := by simpa only [Nat.add_zero] using O.I_subinterval d 0 (by omega)
    have hwd_not1 : wd ∉ B 1 := by
      intro hmem
      let O1 := shiftBy' O 1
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
        (twin_range' O (O.f_mem_V (d + 1) (by omega)) (Nat.zero_le d) hout 0 (by omega)).2.trans hbr_d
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
  -- Step 1: Prove r' = 0!
  have hr'_0 : r' = 0 := by
    by_contra hr'_ne
    have hr'_pos : 1 ≤ r' := by omega
    let i₂ := m - 2 - r'
    -- Either ALL of f 0 (i₂ + 1)..f 0 (m - 1) lie in B (d + 1), or some u < r' exits!
    by_cases hall : ∀ u ≤ r', r d + u < m ∧ f 0 (i₂ + 1 + u) = f (d + 1) (r d + u)
    · -- Case (a): f 0 (m - 1) = f (d + 1) (r d + r')!
      have hfm1_eq : f 0 (m - 1) = f (d + 1) (r d + r') := by
        have h := (hall r' le_rfl).2
        simpa only [show i₂ + 1 + r' = m - 1 by omega] using h
      have hrdr_lt : r d + r' < m := (hall r' le_rfl).1
      -- Look at z = f 1 r' = f 1 (r 0)!
      have hr0_eq : r 0 = r' := hr_const 0 (by omega)
      by_cases hz_in : f 1 r' ∈ B (d + 1)
      · -- Subcase (a2): (B 1 ∩ B (d + 1)).Nonempty!
        obtain ⟨j, hj, hfj⟩ := (O.chain (d + 1)).index hz_in
        rw [O.B_card (d + 1)] at hj
        have harc : E (f (d + 1) (r d + r')) (f (d + 1) j) = true := by
          rw [hfj, ← hfm1_eq]
          have h := O.bridge_out 0; rwa [hr0_eq] at h
        have hjeq := ((O.chain (d + 1)).edge (r d + r') (by rw [O.B_card (d + 1)]; exact hrdr_lt)
          j (by rw [O.B_card (d + 1)]; exact hj)).mp harc
        -- f (d + 1) (r d + r' + 1) ∈ B 1 with index > r d ⇒ shifted minimal_d3_suffix_of_ge_r gives Case + shifted by 1!
        let O1 := shiftBy' O 1
        have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
          intro s Δ h1 h2
          simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
        have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
          ⟨f 1 r', mem_inter.mpr ⟨by rw [Nat.zero_add]; exact O.f_mem 1 (by omega), hz_in⟩⟩
        have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
        have hcase1 := (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2
        -- Both Case + (gives f 1 0 = f (d + 1) (r d + 1) = f 0 (i₂ + 2)!) and Case - (forces r (d - 1 + 1) = r d = r'!) contradict!
        have hplus1 : r d + 1 < m ∧ ∀ u < m - (r d + 1), f 1 u = f (d + 1) (r d + 1 + u) := by
          rcases hcase1 with h1 | h2
          · simpa only [show d - 1 + 1 = d by omega, Nat.zero_add] using h1
          · exfalso
            -- If ONLY Case - held for O1, then k1_d3_minus_const_r says f (d + 1) j ∉ B 1 for all j ≥ r d, contradicting f (d + 1) j = f 1 r'!
            have h2' : 1 ≤ r (d - 1 + 1) ∧ ∀ u < r (d - 1 + 1), f (0 + 1) (m - r (d - 1 + 1) + u) = f (d + 1) u := h2
            have hnot1 := (O1.k1_d3_minus_const_r hd3 hmin1 hneq1 h2').1 j (by rw [show d - 1 + 1 = d by omega]; omega) hj
            exact hnot1 (by rw [Nat.zero_add, hfj]; exact O.f_mem 1 (by omega))
        have h10_eq : f 1 0 = f (d + 1) (r d + 1) := by simpa only [Nat.add_zero] using hplus1.2 0 (by omega)
        have h0_eq : f 0 (i₂ + 2) = f (d + 1) (r d + 1) := by
          simpa only [show i₂ + 1 + 1 = i₂ + 2 by omega] using (hall 1 hr'_pos).2
        exact disjoint_left.mp (O.disjoint_adj 0) (O.f_mem 0 (i := i₂ + 2) (by omega))
          (by rw [h0_eq, ← h10_eq]; exact O.f_mem 1 (by omega))
      · -- Subcase (a1): f 1 r' ∉ B (d + 1)! twin d gives f d (r d + r') → f 1 r'!
        have hz_notd : f 1 r' ∉ B d := disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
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
            ((twin_range' O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1) hout r' (by omega)).2).symm.trans harc_d
          have hbr_dm1 : E (f d r') (f (d - 1) 0) = true := by
            have h := O.bridge_in (d - 1)
            simpa only [show d - 1 + 1 = d by omega, show r (d - 1) + 1 - 1 = r' by omega] using h
          have hsame := card_le_one.mp ((O.cycle (d - 1)).heads _ (O.I_sub_C (d - 1) hI)).le
            (f (d - 1) r') (mem_outN.mpr ⟨O.f_mem_C (d - 1) (by omega), harc_dm1⟩)
            (f (d - 1) 0) (mem_outN.mpr ⟨O.f_mem_C (d - 1) (by omega), hbr_dm1⟩)
          have := O.f_inj (d - 1) (by omega) (by omega) hsame
          omega
        · -- r d ≥ 1 ⇒ f d (r d + r') = f 0 (r d - 1) ∈ B 0 ⊆ C 0, contradicting (O.cycle 0).incoming (f 1 r')!
          have heq := hplus.2 (r d - 1) (by omega)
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
    · -- Case (b): some first u < r' has f 0 (i₂ + 1 + u) = f (d + 1) (r d + u) and x = f 0 (i₂ + 2 + u) ∉ B (d + 1)!
      have hex_u : ∃ u < r', r d + u < m ∧ f 0 (i₂ + 1 + u) = f (d + 1) (r d + u) ∧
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
            ((twin_range' O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1)) hout (i₂ + 2 + u) (by omega)).2).symm.trans harc_d
          have hbr_dm1 : E (f d r') (f (d - 1) 0) = true := by
            have h := O.bridge_in (d - 1)
            simpa only [show d - 1 + 1 = d by omega, show r (d - 1) + 1 - 1 = r' by omega] using h
          have hsame := card_le_one.mp ((O.cycle (d - 1)).heads _ (O.I_sub_C (d - 1) hI)).le
            (f (d - 1) (i₂ + 2 + u)) (mem_outN.mpr ⟨O.f_mem_C (d - 1) (by omega), harc_dm1⟩)
            (f (d - 1) 0) (mem_outN.mpr ⟨O.f_mem_C (d - 1) (by omega), hbr_dm1⟩)
          have := O.f_inj (d - 1) (by omega) (by omega) hsame
          omega
        · -- r d + u < r': kill via y = f (d + 1) (r d + u + 1) and the m - r d ≤ q cycle!
          have hrdu_lt_r' : r d + u < r' := by omega
          -- First: Disjoint (B 1) (B (d + 1)) (otherwise shifted Master Lemma gives r (d - 1) = r d, contradicting r d ≤ r d + u < r'!).
          have hdisj1_d1 : Disjoint (B 1) (B (d + 1)) := by
            apply disjoint_left.mpr
            intro v hv1 hvd1
            let O1 := shiftBy' O 1
            have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
              intro s Δ h1 h2
              simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
            have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
              ⟨v, mem_inter.mpr ⟨by simpa only [Nat.zero_add] using hv1, hvd1⟩⟩
            have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
            rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
            · have hr_eq := (O1.k1_d3_plus_const_r hd3 hmin1 hneq1 h1).2.2 (d - 2) (by omega)
              rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_eq
              omega
            · have hr_eq := (O1.k1_d3_minus_const_r hd3 hmin1 hneq1 h2).2.2 (d - 2) (by omega)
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
          -- Miraculous 3-piece cycle: f 0 0 →* f 0 (i₂ + 1 + u) → f d (r d + u + 1) →* f d (r' + 1) (= f 0 0), len m - r d ≤ q!
          have w1 : Walk E V (f 0 0) (f 0 (i₂ + 1 + u)) (i₂ + 1 + u) := by
            simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (i₂ + 1 + u)) (by omega)
          have h00_eq : f 0 0 = f d (r' + 1) := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
          have w2 : Walk E V (f d (r d + u + 1)) (f 0 0) (r' + 1 - (r d + u + 1)) := by
            simpa only [← h00_eq] using O.block_walk d (a := r d + u + 1) (b := r' + 1) (by omega) hplus.1
          have cyc : Walk E V (f 0 0) (f 0 0) ((i₂ + 1 + u + 1) + (r' + 1 - (r d + u + 1))) :=
            (w1.snoc (O.f_mem_V d (by omega)) harc_0_fd).append w2
          exact O.free (f 0 0) _ (by omega) (by omega) cyc
  -- Now r' = 0! So ∀ s < d, r s = 0, and f (d + 1) (r d) = f 0 (m - 1)!
  have hr_all0 : ∀ s < d, r s = 0 := fun s hs => (hr_const s hs).trans hr'_0
  rw [hr'_0, Nat.sub_zero] at hwd_eq
  -- Step 2: Prove f 1 0 ∈ B (d + 1)!
  have hf10_B : f 1 0 ∈ B (d + 1) := by
    by_contra hf10_not
    have hf10_notd : f 1 0 ∉ B d := disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)) (O.f_mem 1 (by omega))
    have hbr0 : E (f (d + 1) (r d)) (f 1 0) = true := by
      rw [hwd_eq]; have h := O.bridge_out 0; rwa [hr_all0 0 (by omega)] at h
    have harc_d : E (f d (r d)) (f 1 0) = true :=
      (O.twin d _ (O.f_mem_V 1 (by omega)) hf10_notd hf10_not (r d) (by omega)).1.trans hbr0
    by_cases hrd0 : r d = 0
    · -- r d = 0 and f 1 0 ∉ B (d + 1): look at y = f (d + 1) 1!
      rw [hrd0] at hwd_eq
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
        let O1 := shiftBy' O 1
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
        ((twin_range' O (O.f_mem_V (d + 1) (by omega)) (Nat.zero_le (d - 1)) hy_out (m - 1) (by omega)).1).symm.trans harc_0y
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
    · -- r d ≥ 1 ⇒ f d (r d) = f 0 (r d - 1) ∈ B 0 ⊆ C 0, contradicting (O.cycle 0).incoming (f 1 0)!
      have heq := hplus.2 (r d - 1) (by omega)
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
  -- Step 3: f 1 0 = f (d + 1) (r d + 1), apply shifted Master Lemma to get r d = r (d - 1) = 0 and full shift!
  obtain ⟨j10, hj10, hfj10⟩ := (O.chain (d + 1)).index hf10_B
  rw [O.B_card (d + 1)] at hj10
  have harc_wd_10 : E (f (d + 1) (r d)) (f (d + 1) j10) = true := by
    rw [hwd_eq, hfj10]; have h := O.bridge_out 0; rwa [hr_all0 0 (by omega)] at h
  have hj10_eq : j10 = r d + 1 :=
    ((O.chain (d + 1)).edge (r d) (by rw [O.B_card (d + 1)]; omega) j10 (by rw [O.B_card (d + 1)]; exact hj10)).mp harc_wd_10
  let O1 := shiftBy' O 1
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
      have hnot1 := (O1.k1_d3_minus_const_r hd3 hmin1 hneq1 h2).1 j10
        (by rw [show d - 1 + 1 = d by omega]; omega) hj10
      exact hnot1 (by rw [Nat.zero_add, hfj10]; exact O.f_mem 1 (by omega))
  have hrd_eq : r d = 0 := by
    have hr_const1 := (O1.k1_d3_plus_const_r hd3 hmin1 hneq1 hplus1).2.2 (d - 2) (by omega)
    rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_const1
    exact hr_const1.symm.trans hr'_0
  rw [hrd_eq] at hwd_eq
  refine ⟨hr'_0, hr_all0, hrd_eq, hwd_eq, fun i hi => ?_, hBd1_ne⟩
  have h := hplus1.2 i (by rw [show d - 1 + 1 = d by omega, hrd_eq]; omega)
  simpa only [show d - 1 + 1 = d by omega, hrd_eq, Nat.zero_add, show 1 + i = i + 1 by omega] using h

/-- Exact dual of `k1_d3_even_q_step_plus`: Case `-` proper overlap at `k = 1`, `Even q`, global minimal `d ≥ 3`
forces `r (d - 1) = m - 1` AND propagates one full `-1` unit-shift step! -/
private theorem k1_d3_even_q_step_minus (O : IsoOrbit q P m 1 E V C B I f r)
    (heven : Even q) {d : ℕ} (hd3 : 3 ≤ d)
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
  obtain ⟨hfd_not0, hf0_notd, hr_const⟩ := O.k1_d3_minus_const_r hd3 hmin hneq hminus
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hBd1_ne : B (d + 1) ≠ B 1 := by
    intro heq
    let O1 := shiftBy' O 1
    have hdisj1 : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B (s + 1)) (B (t + 1)) := by
      intro s hs t ht hne
      by_cases hlt : s < t
      · simpa only [show s + 1 + (t - s) = t + 1 by omega] using hmin (s + 1) (t - s) (by omega) (by omega)
      · have h := hmin (t + 1) (s - t) (by omega) (by omega)
        rw [show t + 1 + (s - t) = s + 1 by omega] at h
        exact h.symm
    exact (O1.minimal_return_eq_even_q_false hd3 (by simpa only [Nat.zero_add] using heq) hdisj1).2 heven
  -- Helper: w_d = f (d + 1) (r d) ∈ I d MUST equal f 0 (m - 1 - r')!
  have hwd_eq : f (d + 1) (r d) = f 0 (m - 1 - r') := by
    let wd := f (d + 1) (r d)
    have hwd_Id : wd ∈ I d := by simpa only [Nat.add_zero] using O.I_subinterval d 0 (by omega)
    have hwd_not1 : wd ∉ B 1 := by
      intro hmem
      let O1 := shiftBy' O 1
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
        (twin_range' O (O.f_mem_V (d + 1) (by omega)) (Nat.zero_le d) hout (m - 1) (by omega)).1.trans (O.bridge_out d)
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
  -- Step 1: Prove r' = m - 1!
  have hr'_m : r' = m - 1 := by
    by_contra hr'_ne
    have hr'_lt : r' + 1 < m := by omega
    let i₁ := m - r'
    -- Either ALL of f 0 0..f 0 (i₁ - 1) lie in B (d + 1), or some u < m - 1 - r' exits going down!
    by_cases hall : ∀ u ≤ i₁ - 1, u ≤ r d ∧ f 0 (i₁ - 1 - u) = f (d + 1) (r d - u)
    · -- Case (a): f 0 0 = f (d + 1) (r d - (i₁ - 1))!
      have hf00_eq : f 0 0 = f (d + 1) (r d - (i₁ - 1)) := by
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
        let O1 := shiftBy' O 1
        have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
          intro s Δ h1 h2
          simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
        have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
          ⟨f 1 r', mem_inter.mpr ⟨by rw [Nat.zero_add]; exact O.f_mem 1 (by omega), hz_in⟩⟩
        have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
        have hminus1 : 1 ≤ r d ∧ ∀ u < r d, f 1 (m - r d + u) = f (d + 1) u := by
          rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
          · exfalso
            have hnot1 := (O1.k1_d3_plus_const_r hd3 hmin1 hneq1 h1).1 j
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
            ((twin_range' O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1) hout r' (by omega)).1).symm.trans harc_d
          have hbr_dm1 : E (f (d - 1) (m - 1)) (f d r') = true := by
            simpa only [show d - 1 + 1 = d by omega] using O.bridge_out (d - 1)
          have hsame := card_le_one.mp ((O.cycle (d - 1)).incoming _ (O.I_sub_C (d - 1) hI)).le
            (f (d - 1) r') (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), harc_dm1⟩)
            (f (d - 1) (m - 1)) (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), hbr_dm1⟩)
          have := O.f_inj (d - 1) (by omega) (by omega) hsame
          omega
        · -- r d < m - 1 ⇒ r d - (i₁ - 1) < r' ⇒ f d (r d - (i₁ - 1)) = f 0 (m - r' + (r d - (i₁ - 1))) = f 0 (r d + 1) ∈ B 0!
          have heq := hminus.2 (r d - (i₁ - 1)) (by omega)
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
    · -- Case (b): some first u < i₁ - 1 has f 0 (i₁ - 1 - u) = f (d + 1) (r d - u) and x = f 0 (i₁ - 2 - u) ∉ B (d + 1)!
      have hex_u : ∃ u < i₁ - 1, u ≤ r d ∧ f 0 (i₁ - 1 - u) = f (d + 1) (r d - u) ∧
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
            ((twin_range' O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1)) hout (i₁ - 2 - u) (by omega)).1).symm.trans harc_d
          have hbr_dm1 : E (f (d - 1) (m - 1)) (f d r') = true := by
            simpa only [show d - 1 + 1 = d by omega] using O.bridge_out (d - 1)
          have hsame := card_le_one.mp ((O.cycle (d - 1)).incoming _ (O.I_sub_C (d - 1) hI)).le
            (f (d - 1) (i₁ - 2 - u)) (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), harc_dm1⟩)
            (f (d - 1) (m - 1)) (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), hbr_dm1⟩)
          have := O.f_inj (d - 1) (by omega) (by omega) hsame
          omega
        · -- r' < r d - u: kill via y = f (d + 1) (r d - u - 1) and the r d + 1 ≤ q cycle!
          have hrdu_gt_r' : r' < r d - u := by omega
          have hdisj1_d1 : Disjoint (B 1) (B (d + 1)) := by
            apply disjoint_left.mpr
            intro v hv1 hvd1
            let O1 := shiftBy' O 1
            have hmin1 : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + 1)) (B (s + Δ + 1)) := by
              intro s Δ h1 h2
              simpa only [show s + Δ + 1 = s + 1 + Δ by omega] using hmin (s + 1) Δ h1 h2
            have hne1 : (B (0 + 1) ∩ B (d + 1)).Nonempty :=
              ⟨v, mem_inter.mpr ⟨by simpa only [Nat.zero_add] using hv1, hvd1⟩⟩
            have hneq1 : B (d + 1) ≠ B (0 + 1) := by simpa only [Nat.zero_add] using hBd1_ne
            rcases (O1.minimal_d3_proper_overlap_endpoints hd3 hmin1 hne1 hneq1).2 with h1 | h2
            · have hr_eq := (O1.k1_d3_plus_const_r hd3 hmin1 hneq1 h1).2.2 (d - 2) (by omega)
              rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_eq
              omega
            · have hr_eq := (O1.k1_d3_minus_const_r hd3 hmin1 hneq1 h2).2.2 (d - 2) (by omega)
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
          -- Miraculous 3-piece cycle: f 0 (i₁ - 1 - u) →* f 0 (m - 1) (= f d (r' - 1)) →* f d (r d - u - 1) → f 0 (i₁ - 1 - u), len r d + 1 ≤ q!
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
  -- Now r' = m - 1! So ∀ s < d, r s = m - 1, and f (d + 1) (r d) = f 0 0!
  have hr_allm : ∀ s < d, r s = m - 1 := fun s hs => (hr_const s hs).trans hr'_m
  rw [hr'_m, Nat.sub_self] at hwd_eq
  -- Step 2: Prove f 1 (m - 1) ∈ B (d + 1)!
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
        let O1 := shiftBy' O 1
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
        ((twin_range' O (O.f_mem_V (d + 1) (by omega)) (Nat.zero_le (d - 1)) hy_out 0 (by omega)).2).symm.trans harc_y0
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
  -- Step 3: f 1 (m - 1) = f (d + 1) (r d - 1), apply shifted Master Lemma to get r d = m - 1 and full shift!
  obtain ⟨j1m, hj1m, hfj1m⟩ := (O.chain (d + 1)).index hf1m_B
  rw [O.B_card (d + 1)] at hj1m
  have harc_1m_wd : E (f (d + 1) j1m) (f (d + 1) (r d)) = true := by
    rw [hwd_eq, hfj1m]
    have h := O.bridge_in 0; simpa only [hr_allm 0 (by omega), show m - 1 + 1 - 1 = m - 1 by omega] using h
  have hj1m_eq : r d = j1m + 1 :=
    ((O.chain (d + 1)).edge j1m (by rw [O.B_card (d + 1)]; exact hj1m)
      (r d) (by rw [O.B_card (d + 1)]; omega)).mp harc_1m_wd
  let O1 := shiftBy' O 1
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
      have hnot1 := (O1.k1_d3_plus_const_r hd3 hmin1 hneq1 h1).1 j1m
        (by rw [show d - 1 + 1 = d by omega]; omega)
      exact hnot1 (by rw [Nat.zero_add, hfj1m]; exact O.f_mem 1 (by omega))
    · exact h2
  have hrd_eq : r d = m - 1 := by
    have hr_const1 := (O1.k1_d3_minus_const_r hd3 hmin1 hneq1 hminus1).2.2 (d - 2) (by omega)
    rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega] at hr_const1
    exact hr_const1.symm.trans hr'_m
  rw [hrd_eq] at hwd_eq
  refine ⟨hr'_m, hr_allm, hrd_eq, hwd_eq, fun i hi => ?_, hBd1_ne⟩
  have h := hminus1.2 i (by rw [show d - 1 + 1 = d by omega, hrd_eq]; omega)
  simpa only [show d - 1 + 1 = d by omega, hrd_eq, Nat.zero_add, show m - (m - 1) + i = i + 1 by omega] using h

/-- Complete `k = 1`, global minimal `d ≥ 3` closure for ALL even `q ≥ 2`! -/
theorem k1_d3_even_q_smallRow (O : IsoOrbit q P m 1 E V C B I f r)
    (heven : Even q) (small : WeightedSD.SmallerSmallRow q V.card)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hne : (B 0 ∩ B d).Nonempty) : WeightedSD.SmallRow q E V := by
  have hq := O.hq
  have hsum := O.hsum
  have hm2 : 2 ≤ m := by omega
  by_cases hBd : B d = B 0
  · exfalso
    have hdisj_d : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B s) (B t) := by
      intro s hs t ht hne_st
      by_cases hlt : s < t
      · simpa only [Nat.add_sub_cancel' hlt.le] using hmin s (t - s) (by omega) (by omega)
      · have h := hmin t (s - t) (by omega) (by omega)
        rw [Nat.add_sub_cancel' (by omega : t ≤ s)] at h
        exact h.symm
    exact (O.minimal_return_eq_even_q_false hd3 hBd hdisj_d).2 heven
  · rcases (O.minimal_d3_proper_overlap_endpoints hd3 hmin hne hBd).2 with hplus0 | hminus0
    · -- Induct on t using k1_d3_even_q_step_plus!
      have hind : ∀ t, B (t + d) ≠ B t ∧ r (t + d - 1) = 0 ∧
          (∀ i < m - 1, f t i = f (t + d) (i + 1)) := by
        intro t
        induction t with
        | zero =>
          have hst := O.k1_d3_even_q_step_plus heven hd3 hmin hBd hplus0
          refine ⟨by simpa only [Nat.zero_add] using hBd, by simpa only [Nat.zero_add] using hst.1, fun i hi => ?_⟩
          have h := hplus0.2 i (by rw [hst.1]; omega)
          simpa only [hst.1, Nat.zero_add, show 1 + i = i + 1 by omega] using h
        | succ t ih =>
          obtain ⟨hneq_t, hrt_0, hsh_t⟩ := ih
          let Ot := shiftBy' O t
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
          have hst := Ot.k1_d3_even_q_step_plus heven hd3 hmint hneq_t' hplust
          refine ⟨by simpa only [show d + 1 + t = t + 1 + d by omega, show 1 + t = t + 1 by omega] using hst.2.2.2.2.2,
            by simpa only [show d + t = t + 1 + d - 1 by omega] using hst.2.2.1, fun i hi => ?_⟩
          simpa only [show 1 + t = t + 1 by omega, show d + 1 + t = t + 1 + d by omega] using hst.2.2.2.2.1 i hi
      have hglob : ∀ t, r t = 0 ∧ (∀ i < m - 1, f t i = f (t + d) (i + 1)) ∧
          f (t + d + 1) 0 = f t (m - 1) := by
        intro t
        obtain ⟨hneq_t, hrt_0, hsh_t⟩ := hind t
        let Ot := shiftBy' O t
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
        have hst := Ot.k1_d3_even_q_step_plus heven hd3 hmint hneq_t' hplust
        refine ⟨by simpa only [Nat.zero_add] using hst.2.1 0 (by omega), hsh_t, ?_⟩
        simpa only [Nat.zero_add, show d + 1 + t = t + d + 1 by omega] using hst.2.2.2.1
      exact O.k1_smallRow_of_global_unit_shift_plus small (by omega) hmin hglob
    · -- Dual: induct on t using k1_d3_even_q_step_minus!
      have hind : ∀ t, B (t + d) ≠ B t ∧ r (t + d - 1) = m - 1 ∧
          (∀ i < m - 1, f t (i + 1) = f (t + d) i) := by
        intro t
        induction t with
        | zero =>
          have hst := O.k1_d3_even_q_step_minus heven hd3 hmin hBd hminus0
          refine ⟨by simpa only [Nat.zero_add] using hBd, by simpa only [Nat.zero_add] using hst.1, fun i hi => ?_⟩
          have h := hminus0.2 i (by rw [hst.1]; exact hi)
          simpa only [hst.1, show m - (m - 1) + i = i + 1 by omega, Nat.zero_add] using h
        | succ t ih =>
          obtain ⟨hneq_t, hrt_m, hsh_t⟩ := ih
          let Ot := shiftBy' O t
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
          have hst := Ot.k1_d3_even_q_step_minus heven hd3 hmint hneq_t' hminust
          refine ⟨by simpa only [show d + 1 + t = t + 1 + d by omega, show 1 + t = t + 1 by omega] using hst.2.2.2.2.2,
            by simpa only [show d + t = t + 1 + d - 1 by omega] using hst.2.2.1, fun i hi => ?_⟩
          simpa only [show 1 + t = t + 1 by omega, show d + 1 + t = t + 1 + d by omega] using hst.2.2.2.2.1 i hi
      have hglob : ∀ t, r t = m - 1 ∧ (∀ i < m - 1, f t (i + 1) = f (t + d) i) ∧
          f (t + d + 1) (m - 1) = f t 0 := by
        intro t
        obtain ⟨hneq_t, hrt_m, hsh_t⟩ := hind t
        let Ot := shiftBy' O t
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
        have hst := Ot.k1_d3_even_q_step_minus heven hd3 hmint hneq_t' hminust
        refine ⟨by simpa only [Nat.zero_add] using hst.2.1 0 (by omega), hsh_t, ?_⟩
        simpa only [Nat.zero_add, show d + 1 + t = t + d + 1 by omega] using hst.2.2.2.1
      exact O.k1_smallRow_of_global_unit_shift_minus small (by omega) hmin hglob

/-- **HEADLINE THEOREM 2 (100% Unconditional `k = 1` Closure for ALL Even `q ≥ 2`):**
For EVERY even `q ≥ 2`, EVERY `P ≥ 3`, EVERY `O : IsoOrbit q P m 1 E V C B I f r`
(both `d = 2` and `d ≥ 3`, both `M ≠ V` and `M = V`!), `SmallerSmallRow q V.card → SmallRow q E V`! -/
theorem k1_even_q_smallRow (O : IsoOrbit q P m 1 E V C B I f r)
    (heven : Even q) (small : WeightedSD.SmallerSmallRow q V.card) :
    WeightedSD.SmallRow q E V := by
  classical
  have hP3 := O.period_ge_three
  have hm := O.hm_pos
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
  let O' := shiftBy' O t₀
  have hne' : (B (0 + t₀) ∩ B (d + t₀)).Nonempty := by
    simpa only [Nat.zero_add, Nat.add_comm d t₀] using ht₀
  by_cases hd_eq2 : d = 2
  · rw [hd_eq2] at hne'
    exact O'.k1_d2_even_q_smallRow heven small hne'
  · have hmin' : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t₀)) (B (s + Δ + t₀)) := by
      intro s Δ h1 h2
      simpa only [show s + Δ + t₀ = s + t₀ + Δ by omega] using hmin (s + t₀) Δ h1 h2
    exact O'.k1_d3_even_q_smallRow heven small (by omega : 3 ≤ d) hmin' hne'

end K1EvenQ

/-! ### 4. 100% Unconditional `q = 4` All-`Iso` Closure & `q = 6` Reduction -/

section Q4AndQ6Closure

variable {P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

/-- **HEADLINE THEOREM 3 (100% Unconditional `q = 4` `IsoOrbit` Closure):**
Every `q = 4` `IsoOrbit` (ALL `P ≥ 3`, ALL `1 ≤ k ≤ m`, ZERO extra assumptions!) satisfies
`WeightedSD.SmallRow 4 E V` whenever `SmallerSmallRow 4 V.card` holds! -/
theorem q4_smallRow (O : IsoOrbit 4 P m k E V C B I f r)
    (small : WeightedSD.SmallerSmallRow 4 V.card) :
    WeightedSD.SmallRow 4 E V := by
  have hk := O.hk
  have hkm := O.hkm
  have hsum := O.hsum
  have heven4 : Even (4 : ℕ) := ⟨2, rfl⟩
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · exact O.k1_even_q_smallRow heven4 small
  · exact (O.even_q_false_of_large_k heven4 (by omega : m < 2 * 2)).elim

/-- **BONUS `q = 6` COROLLARY:** Every `q = 6` `IsoOrbit` either satisfies `SmallRow 6 E V`
or has `(m, k) = (5, 2)` (both `(4, 3)` and `(6, 1)` are eliminated unconditionally!). -/
theorem q6_smallRow_or_k_eq_two (O : IsoOrbit 6 P m k E V C B I f r)
    (small : WeightedSD.SmallerSmallRow 6 V.card) :
    WeightedSD.SmallRow 6 E V ∨ (m = 5 ∧ k = 2) := by
  have hk := O.hk
  have hkm := O.hkm
  have hsum := O.hsum
  have heven6 : Even (6 : ℕ) := ⟨3, rfl⟩
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact Or.inl (O.k1_even_q_smallRow heven6 small)
  · exact Or.inr ⟨by omega, rfl⟩
  · exact (O.even_q_false_of_large_k heven6 (by omega : m < 2 * 3)).elim

end Q4AndQ6Closure

end LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

namespace LeanCH.BR.Closure.CapstoneEvenQAndQ4IsoClosure

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation CapstoneIsoOrbitBridge

/-- **HEADLINE THEOREM 4 (Direct Capstone Wiring — 100% Unconditional `q = 4` All-`Iso` Closure):**
Plugs directly into `isoOrbit_of_capstone`: on EVERY all-`Iso` periodic orbit of `repairGo` at
`q = 4` (with `SmallerSmallRow 4 V.card`), `WeightedSD.SmallRow 4 E V` holds unconditionally! -/
theorem capstone_q4_all_iso_smallRow {F : MarkedCyclePeeling.Family} {m : ℕ}
    {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V 4) (small : WeightedSD.SmallerSmallRow 4 V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V 4 (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : 4 < 2 * m)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) :
    WeightedSD.SmallRow 4 E V := by
  obtain ⟨f, r, O⟩ := isoOrbit_of_capstone (by omega : 2 ≤ 4) free go join a hCycle hConst hLarge hStep
  exact O.q4_smallRow small

/-- Direct Capstone wiring for ALL even `q ≥ 2` when `m < 2 * (q + 1 - m)` (i.e. `3 * m < 2 * q + 2`)
OR `m = q` (`k = 1`)! -/
theorem capstone_even_q_large_k_or_k1_smallRow {F : MarkedCyclePeeling.Family} {q m : ℕ}
    {E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (heven : Even q) (free : QFree E V q) (small : WeightedSD.SmallerSmallRow q V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hCase : 3 * m < 2 * q + 2 ∨ m = q)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) :
    WeightedSD.SmallRow q E V := by
  obtain ⟨f, r, O⟩ := isoOrbit_of_capstone hq free go join a hCycle hConst hLarge hStep
  have hk := O.hk
  rcases hCase with hsmall_m | hm_eq
  · exact (O.even_q_false_of_large_k heven (by omega)).elim
  · have hk1 : q + 1 - m = 1 := by omega
    rw [hk1] at O
    exact O.k1_even_q_smallRow heven small

#print axioms IsoOrbit.step_two_I_eq_block
#print axioms IsoOrbit.step_two_disjoint_of_even_q_large_k
#print axioms IsoOrbit.even_q_false_of_large_k
#print axioms IsoOrbit.k1_smallRow_of_global_unit_shift_plus
#print axioms IsoOrbit.k1_smallRow_of_global_unit_shift_minus
#print axioms IsoOrbit.k1_d2_even_q_r_endpoint
#print axioms IsoOrbit.k1_d2_even_q_smallRow
#print axioms IsoOrbit.k1_d3_even_q_smallRow
#print axioms IsoOrbit.k1_even_q_smallRow
#print axioms IsoOrbit.q4_smallRow
#print axioms IsoOrbit.q6_smallRow_or_k_eq_two
#print axioms capstone_q4_all_iso_smallRow
#print axioms capstone_even_q_large_k_or_k1_smallRow

end LeanCH.BR.Closure.CapstoneEvenQAndQ4IsoClosure
