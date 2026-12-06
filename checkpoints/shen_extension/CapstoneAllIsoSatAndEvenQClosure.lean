import checkpoints.shen_extension.CapstoneIsoOrbitBridge

/-!
# Unconditional All-`Iso` Saturation (`BRsub.Sat` / `E = X.D`), General Minimal-Return `d ≥ 3`
# Even-`q` Elimination, Unit-Shift Uniform Modules, and `q = 3` `Sat` Role Forcing
# (`CapstoneAllIsoSatAndEvenQClosure.lean`)

Complete, zero-`sorry`, zero-`native_decide`, zero-`nlinarith`, `autoImplicit = false` Lean 4.35.0
module extending `CapstoneIsoOrbitBridge` (`Module #17`) to prove:

## Main Results (All-`q`, All `1 ≤ k ≤ m`, `m + k = q + 1`, ZERO `disj` Assumption!)
1. **Complete Step-2 Pinning & Constant-Offset Lemma (`IsoOrbit.step_two_case_plus_pin`,
   `IsoOrbit.step_two_case_minus_pin`, `IsoOrbit.step_two_r_eq_and_step_three_pin`,
   `IsoOrbit.step_two_mem_component`):**
   Whenever `(B t ∩ B (t + 2)).Nonempty`, `QFree q` and `twin` unconditionally force:
   - `k < m` and `r t = r (t + 1)`,
   - `f t (m - k - r (t + 1)) = f (t + 3) (r (t + 2))` and
     `f t (m - 1 - r (t + 1)) = f (t + 3) (r (t + 2) + k - 1)`,
   - every `f t i ∈ B (t + 2)` shifts either by `+(r (t + 1) + k)` (from `f t 0 ∈ B (t + 2)`) or
     by `-(m - r (t + 1))` (from `f t (m - 1) ∈ B (t + 2)`).
2. **Unconditional Saturation on 100% of ALL-`Iso` Capstone Orbits (`IsoOrbit.no_both_step_two_middle_offset`,
   `IsoOrbit.no_alternating_blocks`, `capstone_all_iso_saturated`):**
   - If `(B 0 ∩ B 2).Nonempty` and `(B 1 ∩ B 3).Nonempty`, then `r 0 = 0 ∨ r 0 + k = m`.
   - Hence no `IsoOrbit` can carry an alternating defect (`Even P`, `∀ t, (B t ∩ B (t + 2)).Nonempty`,
     `∃ u, ∀ s, u ∈ B (2 * s)`), because `pos(2 * s, u)` would be strictly monotone mod `P`.
   - Connecting directly to `FlatOrbitSaturation.frontier`: on **EVERY** all-`Iso` periodic orbit
     in Capstone (`ALL q ≥ 2`, `ALL P ≥ 3`, `ALL 1 ≤ k ≤ m`, ZERO `disj` assumption!),
     **`BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v`** holds unconditionally!
3. **General Minimal-Return Distance `d ≥ 3` Theory & Large-`k` Even-`q` Kill
   (`IsoOrbit.minimal_d3_boundary_arcs`, `IsoOrbit.minimal_d3_I_inter_eq_block`,
   `IsoOrbit.minimal_d3_proper_overlap_endpoints`, `IsoOrbit.minimal_d3_eq_block_of_large_k`,
   `IsoOrbit.even_q_false_of_disjoint_step_two_large_k`):**
   - At global minimal return distance `d ≥ 3` (`∀ s, ∀ Δ, 1 ≤ Δ < d → Disjoint (B s) (B (s + Δ))`):
     - `(I (d - 1) ∩ B 0).Nonempty → B d = B 0` (hence `¬ Even q`!).
     - Any proper partial overlap `B d ≠ B 0` pins either `f 0 u = f d (r (d - 1) + k + u)` or
       `f 0 (m - r (d - 1) + u) = f d u`.
     - Whenever `m < 2 * k` (`q + 1 < 3 * k`, covering `(m, k) = (3, 2)` at `q = 4`, `(4, 3)` at
       `q = 6`, and the entire upper third of `k`!), `B d = B 0` is forced, yielding `¬ Even q`
       for ALL `P ≥ 3` whenever step-2 blocks are disjoint!
4. **Universal Unit-Shift Uniform-Module Elimination (`IsoOrbit.uniform_of_unit_shift`,
   `IsoOrbit.smallRow_of_unit_shift_proper`, `IsoOrbit.minimal_d3_k_eq_one_full_or_even_q_false`):**
   - If `∀ i < m - 1, f 0 i = f d (i + 1)` (or `f 0 (i + 1) = f d i`) at ANY `d`, then the orbit
     union `M := (range P).biUnion B` is automatically `SymTwinShift`-connected and hence a
     **uniform module** in `V`; if `M ≠ V`, `smallRow_of_proper_uniform_module` immediately yields
     `SmallRow q E V`!
5. **`q = 3` `P`-Petal `BRsub.Sat 3` Role Forcing (`q3_petal_sat_role_forcing`):**
   Immediate consequence of `BRsub.Sat 3 E V` on any `q = 3` `P`-petal (`m = 2, k = 2`, `3 ≤ P`):
   every `w ∈ W` outside the relevant petal neighborhoods is forced to have explicit 2-step `W`-connectors
   (`w → U₀`, `V₀ → w`, `U₁ → w`, `w → V₁`), ruling out disconnected asymmetric templates like `M2`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation

/-! ### 0. Orbit Time-Shift & Multi-Step Twin Propagation Helpers -/

private theorem shiftBy {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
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

private theorem twin_range {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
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

private theorem interval_shift_gen {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q P m k E V C B I f r) (t₁ t₂ : ℕ)
    {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) (hi₂ : i₂ < m)
    (hmem : ∀ i, i₁ ≤ i → i ≤ i₂ → f t₁ i ∈ B t₂) :
    ∃ j₁, j₁ + (i₂ - i₁) < m ∧ ∀ u ≤ i₂ - i₁, f t₁ (i₁ + u) = f t₂ (j₁ + u) := by
  obtain ⟨j₁, hj₁, hfj₁⟩ := (O.chain t₂).index (hmem i₁ le_rfl hle)
  rw [O.B_card t₂] at hj₁
  have step : ∀ u, u ≤ i₂ - i₁ → j₁ + u < m ∧ f t₁ (i₁ + u) = f t₂ (j₁ + u) := by
    intro u
    induction u with
    | zero =>
      intro _
      exact ⟨by omega, hfj₁.symm⟩
    | succ u ih =>
      intro hu
      obtain ⟨hju, hfu⟩ := ih (by omega)
      have harc : E (f t₁ (i₁ + u)) (f t₁ (i₁ + u + 1)) = true :=
        ((O.chain t₁).edge (i₁ + u) (by rw [O.B_card t₁]; omega)
          (i₁ + u + 1) (by rw [O.B_card t₁]; omega)).mpr rfl
      obtain ⟨idx, hidx, hidxEq⟩ := (O.chain t₂).index (hmem (i₁ + u + 1) (by omega) (by omega))
      rw [O.B_card t₂] at hidx
      rw [hfu, ← hidxEq] at harc
      have heq : idx = j₁ + u + 1 :=
        ((O.chain t₂).edge (j₁ + u) (by rw [O.B_card t₂]; exact hju) idx
          (by rw [O.B_card t₂]; exact hidx)).mp harc
      exact ⟨by omega, by rw [← Nat.add_assoc, ← Nat.add_assoc, ← hidxEq, heq]⟩
  exact ⟨j₁, (step (i₂ - i₁) le_rfl).1, fun u hu => (step u hu).2⟩

/-! ### 1. Complete Step-2 Structure & 100% Unconditional All-`Iso` Saturation -/

section StepTwoAndAlternation

variable {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

/-- Full structure forced by `f t 0 ∈ B (t + 2)`:
`r t = r (t + 1)` and `I (t + 2)` endpoints land at `m - k - r (t + 1)` and `m - 1 - r (t + 1)` in `B t`. -/
theorem step_two_case_plus_pin (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    (h0 : f t 0 ∈ B (t + 2)) :
    r (t + 1) + k < m ∧ f t 0 = f (t + 2) (r (t + 1) + k) ∧
    r t = r (t + 1) ∧
    f t (m - k - r (t + 1)) = f (t + 3) (r (t + 2)) ∧
    f t (m - 1 - r (t + 1)) = f (t + 3) (r (t + 2) + k - 1) := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hrt := O.r_bound t
  have hrt1 := O.r_bound (t + 1)
  have hrt2 := O.r_bound (t + 2)
  obtain ⟨hr1k_lt, hf0_eq, hw2_B0⟩ := (O.step_two_endpoint_pinning t).1 h0
  obtain ⟨a, ha, hfa⟩ := (O.chain t).index hw2_B0
  rw [O.B_card t] at ha
  have hw2_I : f (t + 3) (r (t + 2) + k - 1) ∈ I (t + 2) := by
    have h := O.I_subinterval (t + 2) (k - 1) (by omega)
    simpa only [show r (t + 2) + (k - 1) = r (t + 2) + k - 1 by omega] using h
  have hw2_not1 : f (t + 3) (r (t + 2) + k - 1) ∉ B (t + 1) :=
    disjoint_left.mp (O.I_disjoint_prev_B (t + 1)) hw2_I
  have hw2_not2 : f (t + 3) (r (t + 2) + k - 1) ∉ B (t + 2) :=
    disjoint_left.mp (O.disjoint_adj (t + 2)).symm (O.I_subset_next_B (t + 2) hw2_I)
  -- Cycle L₁: f (t + 2) 0 →* f (t + 2) (r (t + 1) + k) (= f t 0) →* f t a (= w₂) → f (t + 2) 0.
  have hr1a_ge : m - 1 ≤ r (t + 1) + a := by
    by_contra! hlt
    have w1 : Walk E V (f (t + 2) 0) (f (t + 2) (r (t + 1) + k)) (r (t + 1) + k) := by
      simpa only [Nat.sub_zero] using O.block_walk (t + 2) (Nat.zero_le _) hr1k_lt
    have w2 : Walk E V (f t 0) (f t a) a := by
      simpa only [Nat.sub_zero] using O.block_walk t (Nat.zero_le _) ha
    have harc : E (f t a) (f (t + 2) 0) = true := hfa.symm ▸ O.bridge_in (t + 2)
    have cyc : Walk E V (f (t + 2) 0) (f (t + 2) 0) ((r (t + 1) + k) + (a + 1)) :=
      (hf0_eq.symm ▸ w1).append (w2.snoc (O.f_mem_V (t + 2) (by omega)) harc)
    exact O.free (f (t + 2) 0) _ (by omega) (by omega) cyc
  -- Arc f t (m - 1) → f (t + 2) (r (t + 1)) via twin t.
  have hwex_I : f (t + 2) (r (t + 1)) ∈ I (t + 1) := by
    simpa only [Nat.add_zero] using O.I_subinterval (t + 1) 0 (by omega)
  have hwex_not0 : f (t + 2) (r (t + 1)) ∉ B t := disjoint_left.mp (O.I_disjoint_prev_B t) hwex_I
  have hwex_not1 : f (t + 2) (r (t + 1)) ∉ B (t + 1) :=
    disjoint_left.mp (O.disjoint_adj (t + 1)).symm (O.I_subset_next_B (t + 1) hwex_I)
  have hfm1_wex : E (f t (m - 1)) (f (t + 2) (r (t + 1))) = true :=
    (O.twin t _ (O.f_mem_V (t + 2) (by omega)) hwex_not0 hwex_not1 (m - 1) (by omega)).1.trans
      (O.bridge_out (t + 1))
  -- Cycle L₂: f t a (= w₂) →* f t (m - 1) → f (t + 2) (r (t + 1)) →* f (t + 2) (m - 1) → u₂ →* w₂.
  have hr1a_le : r (t + 1) + a ≤ m - 1 := by
    by_contra! hgt
    have w1 : Walk E V (f t a) (f t (m - 1)) (m - 1 - a) := O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f (t + 2) (r (t + 1))) (f (t + 2) (m - 1)) (m - 1 - r (t + 1)) :=
      O.block_walk (t + 2) (by omega) (by omega)
    have w3 : Walk E V (f (t + 3) (r (t + 2))) (f (t + 3) (r (t + 2) + k - 1)) (k - 1) := by
      simpa only [show r (t + 2) + k - 1 - r (t + 2) = k - 1 by omega] using
        O.block_walk (t + 3) (a := r (t + 2)) (b := r (t + 2) + k - 1) (by omega) (by omega)
    have w3' : Walk E V (f (t + 3) (r (t + 2))) (f t a) (k - 1) := hfa.symm ▸ w3
    have cyc : Walk E V (f t a) (f t a)
        (((m - 1 - a + 1) + (m - 1 - r (t + 1) + 1)) + (k - 1)) :=
      ((w1.snoc (O.f_mem_V (t + 2) (by omega)) hfm1_wex).append
        (w2.snoc (O.f_mem_V (t + 3) (by omega)) (O.bridge_out (t + 2)))).append w3'
    exact O.free (f t a) _ (by omega) (by omega) cyc
  have ha_eq : a = m - 1 - r (t + 1) := by omega
  -- Show u₂ = f (t + 3) (r (t + 2)) ∈ B t; otherwise twin gives cycle of length q - a ≤ q - 1.
  have hu2_I : f (t + 3) (r (t + 2)) ∈ I (t + 2) := by
    simpa only [Nat.add_zero] using O.I_subinterval (t + 2) 0 (by omega)
  have hu2_not1 : f (t + 3) (r (t + 2)) ∉ B (t + 1) :=
    disjoint_left.mp (O.I_disjoint_prev_B (t + 1)) hu2_I
  have hu2_not2 : f (t + 3) (r (t + 2)) ∉ B (t + 2) :=
    disjoint_left.mp (O.disjoint_adj (t + 2)).symm (O.I_subset_next_B (t + 2) hu2_I)
  have hu2_B0 : f (t + 3) (r (t + 2)) ∈ B t := by
    by_contra hu2_not0
    have hu2_V : f (t + 3) (r (t + 2)) ∈ V := O.f_mem_V (t + 3) (by omega)
    have h1 : E (f (t + 1) (m - 1)) (f (t + 3) (r (t + 2))) = true :=
      (O.twin (t + 1) _ hu2_V hu2_not1 hu2_not2 (m - 1) (by omega)).1.trans (O.bridge_out (t + 2))
    have h0' : E (f t (m - 1)) (f (t + 3) (r (t + 2))) = true :=
      (O.twin t _ hu2_V hu2_not0 hu2_not1 (m - 1) (by omega)).1.trans h1
    have w1 : Walk E V (f t a) (f t (m - 1)) (m - 1 - a) := O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f (t + 3) (r (t + 2))) (f t a) (k - 1) := by
      have h := O.block_walk (t + 3) (by omega : r (t + 2) ≤ r (t + 2) + k - 1) (by omega)
      simpa only [show r (t + 2) + k - 1 - r (t + 2) = k - 1 by omega, hfa] using h
    have cyc : Walk E V (f t a) (f t a) ((m - 1 - a + 1) + (k - 1)) :=
      (w1.snoc hu2_V h0').append w2
    exact O.free (f t a) _ (by omega) (by omega) cyc
  obtain ⟨b, hb, hfb⟩ := (O.chain t).index hu2_B0
  rw [O.B_card t] at hb
  -- Pin b = m - k - r (t + 1) via 3 short cycles.
  have hba : b ≤ a := by
    by_contra! hgt
    have w1 : Walk E V (f t a) (f t b) (b - a) := O.block_walk t (by omega) hb
    have w2 : Walk E V (f t b) (f t a) (k - 1) := by
      have h := O.block_walk (t + 3) (by omega : r (t + 2) ≤ r (t + 2) + k - 1) (by omega)
      simpa only [show r (t + 2) + k - 1 - r (t + 2) = k - 1 by omega, hfa, hfb] using h
    exact O.free (f t a) _ (by omega) (by omega) (w1.append w2)
  have hba_le : a - b ≤ k - 1 := by
    by_contra! hgt
    have w1 : Walk E V (f t 0) (f t b) b := by
      simpa only [Nat.sub_zero] using O.block_walk t (Nat.zero_le _) hb
    have w2 : Walk E V (f t b) (f t a) (k - 1) := by
      have h := O.block_walk (t + 3) (by omega : r (t + 2) ≤ r (t + 2) + k - 1) (by omega)
      simpa only [show r (t + 2) + k - 1 - r (t + 2) = k - 1 by omega, hfa, hfb] using h
    have w3 : Walk E V (f (t + 2) 0) (f (t + 2) (r (t + 1) + k)) (r (t + 1) + k) := by
      simpa only [Nat.sub_zero] using O.block_walk (t + 2) (Nat.zero_le _) hr1k_lt
    have w3' : Walk E V (f (t + 2) 0) (f t 0) (r (t + 1) + k) := hf0_eq.symm ▸ w3
    have harc : E (f t a) (f (t + 2) 0) = true := hfa.symm ▸ O.bridge_in (t + 2)
    have cyc : Walk E V (f t 0) (f t 0) (((b + (k - 1)) + 1) + (r (t + 1) + k)) :=
      ((w1.append w2).snoc (O.f_mem_V (t + 2) (by omega)) harc).append w3'
    exact O.free (f t 0) _ (by omega) (by omega) cyc
  have hba_ge : k - 1 ≤ a - b := by
    by_contra! hlt
    have w1 : Walk E V (f t b) (f t a) (a - b) := O.block_walk t hba ha
    have w2 : Walk E V (f (t + 2) 0) (f (t + 2) (m - 1)) (m - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk (t + 2) (Nat.zero_le _) (by omega)
    have harc1 : E (f t a) (f (t + 2) 0) = true := hfa.symm ▸ O.bridge_in (t + 2)
    have harc2 : E (f (t + 2) (m - 1)) (f t b) = true := hfb.symm ▸ O.bridge_out (t + 2)
    have cyc : Walk E V (f t b) (f t b) ((a - b + 1) + (m - 1 + 1)) :=
      (w1.snoc (O.f_mem_V (t + 2) (by omega)) harc1).append
        (w2.snoc (O.f_mem_V t hb) harc2)
    exact O.free (f t b) _ (by omega) (by omega) cyc
  have hb_eq : b = m - k - r (t + 1) := by omega
  -- Pin r t = r (t + 1) via twin (t + 1) on w₂ and u₂.
  have harc_a_10 : E (f t a) (f (t + 1) 0) = true := by
    have h := (O.twin (t + 1) _ (O.f_mem_V (t + 3) (by omega)) hw2_not1 hw2_not2 0 (by omega)).2.trans
      (O.bridge_in (t + 2))
    rwa [← hfa] at h
  have harc_1m_b : E (f (t + 1) (m - 1)) (f t b) = true := by
    have h := (O.twin (t + 1) _ (O.f_mem_V (t + 3) (by omega)) hu2_not1 hu2_not2 (m - 1) (by omega)).1.trans
      (O.bridge_out (t + 2))
    rwa [← hfb] at h
  have hr_ge : r (t + 1) ≤ r t := by
    by_contra! hlt
    have w1 : Walk E V (f t 0) (f t a) a := by
      simpa only [Nat.sub_zero] using O.block_walk t (Nat.zero_le _) ha
    have w2 : Walk E V (f (t + 1) 0) (f (t + 1) (r t + k - 1)) (r t + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk (t + 1) (Nat.zero_le _) (by omega)
    have cyc : Walk E V (f t 0) (f t 0) ((a + 1) + (r t + k - 1 + 1)) :=
      (w1.snoc (O.f_mem_V (t + 1) (by omega)) harc_a_10).append
        (w2.snoc (O.f_mem_V t (by omega)) (O.bridge_in t))
    exact O.free (f t 0) _ (by omega) (by omega) cyc
  have hr_le : r t ≤ r (t + 1) := by
    by_contra! hgt
    have w1 : Walk E V (f t b) (f t (m - 1)) (m - 1 - b) := O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f (t + 1) (r t)) (f (t + 1) (m - 1)) (m - 1 - r t) :=
      O.block_walk (t + 1) (by omega) (by omega)
    have cyc : Walk E V (f t b) (f t b) ((m - 1 - b + 1) + (m - 1 - r t + 1)) :=
      (w1.snoc (O.f_mem_V (t + 1) (by omega)) (O.bridge_out t)).append
        (w2.snoc (O.f_mem_V t hb) harc_1m_b)
    exact O.free (f t b) _ (by omega) (by omega) cyc
  refine ⟨hr1k_lt, hf0_eq, by omega, ?_, ?_⟩
  · simpa only [hb_eq] using hfb
  · simpa only [ha_eq] using hfa

/-- Dual structure forced by `f t (m - 1) ∈ B (t + 2)`:
the EXACT same `r t = r (t + 1)` and `I (t + 2)` endpoint pinning in `B t`! -/
theorem step_two_case_minus_pin (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    (hm1 : f t (m - 1) ∈ B (t + 2)) :
    1 ≤ r (t + 1) ∧ f t (m - 1) = f (t + 2) (r (t + 1) - 1) ∧
    r t = r (t + 1) ∧
    f t (m - k - r (t + 1)) = f (t + 3) (r (t + 2)) ∧
    f t (m - 1 - r (t + 1)) = f (t + 3) (r (t + 2) + k - 1) := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hrt := O.r_bound t
  have hrt1 := O.r_bound (t + 1)
  have hrt2 := O.r_bound (t + 2)
  obtain ⟨hr1_pos, hfm1_eq, hu2_B0⟩ := (O.step_two_endpoint_pinning t).2 hm1
  obtain ⟨b, hb, hfb⟩ := (O.chain t).index hu2_B0
  rw [O.B_card t] at hb
  have hu2_I : f (t + 3) (r (t + 2)) ∈ I (t + 2) := by
    simpa only [Nat.add_zero] using O.I_subinterval (t + 2) 0 (by omega)
  have hu2_not1 : f (t + 3) (r (t + 2)) ∉ B (t + 1) :=
    disjoint_left.mp (O.I_disjoint_prev_B (t + 1)) hu2_I
  have hu2_not2 : f (t + 3) (r (t + 2)) ∉ B (t + 2) :=
    disjoint_left.mp (O.disjoint_adj (t + 2)).symm (O.I_subset_next_B (t + 2) hu2_I)
  -- Cycle L₁': f t b (= u₂) →* f t (m - 1) (= f (t + 2) (r (t + 1) - 1)) →* f (t + 2) (m - 1) → u₂.
  have hbr1_le : b + r (t + 1) ≤ m - k := by
    by_contra! hgt
    have w1 : Walk E V (f t b) (f t (m - 1)) (m - 1 - b) := O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f (t + 2) (r (t + 1) - 1)) (f (t + 2) (m - 1)) (m - 1 - (r (t + 1) - 1)) :=
      O.block_walk (t + 2) (by omega) (by omega)
    have harc : E (f (t + 2) (m - 1)) (f t b) = true := hfb.symm ▸ O.bridge_out (t + 2)
    have cyc : Walk E V (f t b) (f t b) ((m - 1 - b) + (m - 1 - (r (t + 1) - 1) + 1)) :=
      (hfm1_eq ▸ w1).append (w2.snoc (O.f_mem_V t hb) harc)
    exact O.free (f t b) _ (by omega) (by omega) cyc
  -- Arc w_ret = f (t + 2) (r (t + 1) + k - 1) → f t 0 via twin t.
  have hwret_I : f (t + 2) (r (t + 1) + k - 1) ∈ I (t + 1) := by
    have h := O.I_subinterval (t + 1) (k - 1) (by omega)
    simpa only [show r (t + 1) + (k - 1) = r (t + 1) + k - 1 by omega] using h
  have hwret_not0 : f (t + 2) (r (t + 1) + k - 1) ∉ B t :=
    disjoint_left.mp (O.I_disjoint_prev_B t) hwret_I
  have hwret_not1 : f (t + 2) (r (t + 1) + k - 1) ∉ B (t + 1) :=
    disjoint_left.mp (O.disjoint_adj (t + 1)).symm (O.I_subset_next_B (t + 1) hwret_I)
  have hwret_f0 : E (f (t + 2) (r (t + 1) + k - 1)) (f t 0) = true :=
    (O.twin t _ (O.f_mem_V (t + 2) (by omega)) hwret_not0 hwret_not1 0 (by omega)).2.trans
      (O.bridge_in (t + 1))
  -- Cycle L₂': f t 0 →* f t b (= u₂) →* w₂ → f (t + 2) 0 →* f (t + 2) (r (t + 1) + k - 1) → f t 0.
  have hbr1_ge : m - k ≤ b + r (t + 1) := by
    by_contra! hlt
    have w1 : Walk E V (f t 0) (f t b) b := by
      simpa only [Nat.sub_zero] using O.block_walk t (Nat.zero_le _) hb
    have w2 : Walk E V (f (t + 3) (r (t + 2))) (f (t + 3) (r (t + 2) + k - 1)) (k - 1) := by
      simpa only [show r (t + 2) + k - 1 - r (t + 2) = k - 1 by omega] using
        O.block_walk (t + 3) (a := r (t + 2)) (b := r (t + 2) + k - 1) (by omega) (by omega)
    have w2' : Walk E V (f t b) (f (t + 3) (r (t + 2) + k - 1)) (k - 1) := hfb.symm ▸ w2
    have w3 : Walk E V (f (t + 2) 0) (f (t + 2) (r (t + 1) + k - 1)) (r (t + 1) + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk (t + 2) (Nat.zero_le _) (by omega)
    have cyc : Walk E V (f t 0) (f t 0) (((b + (k - 1)) + 1) + (r (t + 1) + k - 1 + 1)) :=
      ((w1.append w2').snoc (O.f_mem_V (t + 2) (by omega)) (O.bridge_in (t + 2))).append
        (w3.snoc (O.f_mem_V t (by omega)) hwret_f0)
    exact O.free (f t 0) _ (by omega) (by omega) cyc
  have hb_eq : b = m - k - r (t + 1) := by omega
  -- Show w₂ = f (t + 3) (r (t + 2) + k - 1) ∈ B t; otherwise twin gives cycle of length b + k = m - r (t + 1) < q.
  have hw2_I : f (t + 3) (r (t + 2) + k - 1) ∈ I (t + 2) := by
    have h := O.I_subinterval (t + 2) (k - 1) (by omega)
    simpa only [show r (t + 2) + (k - 1) = r (t + 2) + k - 1 by omega] using h
  have hw2_not1 : f (t + 3) (r (t + 2) + k - 1) ∉ B (t + 1) :=
    disjoint_left.mp (O.I_disjoint_prev_B (t + 1)) hw2_I
  have hw2_not2 : f (t + 3) (r (t + 2) + k - 1) ∉ B (t + 2) :=
    disjoint_left.mp (O.disjoint_adj (t + 2)).symm (O.I_subset_next_B (t + 2) hw2_I)
  have hw2_B0 : f (t + 3) (r (t + 2) + k - 1) ∈ B t := by
    by_contra hw2_not0
    have hw2_V : f (t + 3) (r (t + 2) + k - 1) ∈ V := O.f_mem_V (t + 3) (by omega)
    have h1 : E (f (t + 3) (r (t + 2) + k - 1)) (f (t + 1) 0) = true :=
      (O.twin (t + 1) _ hw2_V hw2_not1 hw2_not2 0 (by omega)).2.trans (O.bridge_in (t + 2))
    have h0' : E (f (t + 3) (r (t + 2) + k - 1)) (f t 0) = true :=
      (O.twin t _ hw2_V hw2_not0 hw2_not1 0 (by omega)).2.trans h1
    have w1 : Walk E V (f t 0) (f t b) b := by
      simpa only [Nat.sub_zero] using O.block_walk t (Nat.zero_le _) hb
    have w2 : Walk E V (f t b) (f (t + 3) (r (t + 2) + k - 1)) (k - 1) := by
      have h := O.block_walk (t + 3) (by omega : r (t + 2) ≤ r (t + 2) + k - 1) (by omega)
      simpa only [show r (t + 2) + k - 1 - r (t + 2) = k - 1 by omega, hfb] using h
    have cyc : Walk E V (f t 0) (f t 0) ((b + (k - 1)) + 1) :=
      (w1.append w2).snoc (O.f_mem_V t (by omega)) h0'
    exact O.free (f t 0) _ (by omega) (by omega) cyc
  obtain ⟨a, ha, hfa⟩ := (O.chain t).index hw2_B0
  rw [O.B_card t] at ha
  -- Pin a = b + k - 1 = m - 1 - r (t + 1) via 3 short cycles.
  have hba : b ≤ a := by
    by_contra! hgt
    have w1 : Walk E V (f t a) (f t b) (b - a) := O.block_walk t (by omega) hb
    have w2 : Walk E V (f t b) (f t a) (k - 1) := by
      have h := O.block_walk (t + 3) (by omega : r (t + 2) ≤ r (t + 2) + k - 1) (by omega)
      simpa only [show r (t + 2) + k - 1 - r (t + 2) = k - 1 by omega, hfa, hfb] using h
    exact O.free (f t a) _ (by omega) (by omega) (w1.append w2)
  have hba_ge : k - 1 ≤ a - b := by
    by_contra! hlt
    have w1 : Walk E V (f t b) (f t a) (a - b) := O.block_walk t hba ha
    have w2 : Walk E V (f (t + 2) 0) (f (t + 2) (m - 1)) (m - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk (t + 2) (Nat.zero_le _) (by omega)
    have harc1 : E (f t a) (f (t + 2) 0) = true := hfa.symm ▸ O.bridge_in (t + 2)
    have harc2 : E (f (t + 2) (m - 1)) (f t b) = true := hfb.symm ▸ O.bridge_out (t + 2)
    have cyc : Walk E V (f t b) (f t b) ((a - b + 1) + (m - 1 + 1)) :=
      (w1.snoc (O.f_mem_V (t + 2) (by omega)) harc1).append
        (w2.snoc (O.f_mem_V t hb) harc2)
    exact O.free (f t b) _ (by omega) (by omega) cyc
  have hba_le : a - b ≤ k - 1 := by
    by_contra! hgt
    -- Cycle: f t a (= w₂) →* f t (m - 1) (= f (t + 2) (r (t + 1) - 1)) →* f (t + 2) (m - 1) → u₂ →* w₂.
    have w1 : Walk E V (f t a) (f t (m - 1)) (m - 1 - a) := O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f (t + 2) (r (t + 1) - 1)) (f (t + 2) (m - 1)) (m - 1 - (r (t + 1) - 1)) :=
      O.block_walk (t + 2) (by omega) (by omega)
    have w3 : Walk E V (f (t + 3) (r (t + 2))) (f t a) (k - 1) := by
      have h := O.block_walk (t + 3) (by omega : r (t + 2) ≤ r (t + 2) + k - 1) (by omega)
      simpa only [show r (t + 2) + k - 1 - r (t + 2) = k - 1 by omega, hfa] using h
    have cyc : Walk E V (f t a) (f t a)
        (((m - 1 - a) + (m - 1 - (r (t + 1) - 1) + 1)) + (k - 1)) :=
      ((hfm1_eq ▸ w1).append
        (w2.snoc (O.f_mem_V (t + 3) (by omega)) (O.bridge_out (t + 2)))).append w3
    exact O.free (f t a) _ (by omega) (by omega) cyc
  have ha_eq : a = m - 1 - r (t + 1) := by omega
  -- Pin r t = r (t + 1) via twin (t + 1) on w₂ and u₂.
  have harc_a_10 : E (f t a) (f (t + 1) 0) = true := by
    have h := (O.twin (t + 1) _ (O.f_mem_V (t + 3) (by omega)) hw2_not1 hw2_not2 0 (by omega)).2.trans
      (O.bridge_in (t + 2))
    rwa [← hfa] at h
  have harc_1m_b : E (f (t + 1) (m - 1)) (f t b) = true := by
    have h := (O.twin (t + 1) _ (O.f_mem_V (t + 3) (by omega)) hu2_not1 hu2_not2 (m - 1) (by omega)).1.trans
      (O.bridge_out (t + 2))
    rwa [← hfb] at h
  have hr_ge : r (t + 1) ≤ r t := by
    by_contra! hlt
    have w1 : Walk E V (f t 0) (f t a) a := by
      simpa only [Nat.sub_zero] using O.block_walk t (Nat.zero_le _) ha
    have w2 : Walk E V (f (t + 1) 0) (f (t + 1) (r t + k - 1)) (r t + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk (t + 1) (Nat.zero_le _) (by omega)
    have cyc : Walk E V (f t 0) (f t 0) ((a + 1) + (r t + k - 1 + 1)) :=
      (w1.snoc (O.f_mem_V (t + 1) (by omega)) harc_a_10).append
        (w2.snoc (O.f_mem_V t (by omega)) (O.bridge_in t))
    exact O.free (f t 0) _ (by omega) (by omega) cyc
  have hr_le : r t ≤ r (t + 1) := by
    by_contra! hgt
    have w1 : Walk E V (f t b) (f t (m - 1)) (m - 1 - b) := O.block_walk t (by omega) (by omega)
    have w2 : Walk E V (f (t + 1) (r t)) (f (t + 1) (m - 1)) (m - 1 - r t) :=
      O.block_walk (t + 1) (by omega) (by omega)
    have cyc : Walk E V (f t b) (f t b) ((m - 1 - b + 1) + (m - 1 - r t + 1)) :=
      (w1.snoc (O.f_mem_V (t + 1) (by omega)) (O.bridge_out t)).append
        (w2.snoc (O.f_mem_V t hb) harc_1m_b)
    exact O.free (f t b) _ (by omega) (by omega) cyc
  refine ⟨hr1_pos, hfm1_eq, by omega, ?_, ?_⟩
  · simpa only [hb_eq] using hfb
  · simpa only [ha_eq] using hfa

/-- Any nonempty step-2 overlap `(B t ∩ B (t + 2)).Nonempty` forces `k < m`, `r t = r (t + 1)`,
and exact `I (t + 2)` pinning inside `B t`. -/
theorem step_two_r_eq_and_step_three_pin (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    (hne : (B t ∩ B (t + 2)).Nonempty) :
    k < m ∧ r t = r (t + 1) ∧
    f t (m - k - r (t + 1)) = f (t + 3) (r (t + 2)) ∧
    f t (m - 1 - r (t + 1)) = f (t + 3) (r (t + 2) + k - 1) := by
  have hrt1 := O.r_bound (t + 1)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hx0, hx2⟩ := mem_inter.mp hx
  rcases O.step_two_overlap_hits_endpoint t hx0 hx2 with h0 | hm1
  · obtain ⟨h1, _, h3, h4, h5⟩ := O.step_two_case_plus_pin t h0
    exact ⟨by omega, h3, h4, h5⟩
  · obtain ⟨h1, _, h3, h4, h5⟩ := O.step_two_case_minus_pin t hm1
    exact ⟨by omega, h3, h4, h5⟩

/-- Master component lemma for `B t ∩ B (t + 2)`: every `f t i ∈ B (t + 2)` lies either in the
`0`-component (shifted by `+(r (t + 1) + k)`) or in the `(m - 1)`-component (shifted by `-(m - r (t + 1))`). -/
theorem step_two_mem_component (O : IsoOrbit q P m k E V C B I f r) (t : ℕ)
    {i : ℕ} (hi : i < m) (hmem : f t i ∈ B (t + 2)) :
    (f t 0 ∈ B (t + 2) ∧ i + r (t + 1) + k < m ∧ f t i = f (t + 2) (i + r (t + 1) + k)) ∨
    (f t (m - 1) ∈ B (t + 2) ∧ m ≤ i + r (t + 1) ∧ f t i = f (t + 2) (i + r (t + 1) - m)) := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hrt1 := O.r_bound (t + 1)
  -- Left-extend from i to minimal i₁ with [i₁, i] ⊆ B (t + 2).
  have exL : ∀ n, n ≤ i → (∀ j, n ≤ j → j ≤ i → f t j ∈ B (t + 2)) →
      ∃ i₁ ≤ i, (i₁ = 0 ∨ f t (i₁ - 1) ∉ B (t + 2)) ∧
        ∀ j, i₁ ≤ j → j ≤ i → f t j ∈ B (t + 2) := by
    intro n
    induction n with
    | zero => intro _ hall; exact ⟨0, Nat.zero_le _, Or.inl rfl, hall⟩
    | succ n ih =>
      intro hn hall
      by_cases hprev : f t n ∈ B (t + 2)
      · exact ih (by omega) (fun j hj1 hj2 => by
          by_cases hjn : j = n
          · rw [hjn]; exact hprev
          · exact hall j (by omega) hj2)
      · exact ⟨n + 1, hn, Or.inr (by simpa only [Nat.add_sub_cancel] using hprev), hall⟩
  -- Right-extend from i to maximal i₂ with [i, i₂] ⊆ B (t + 2).
  have exR : ∀ rem d', rem = m - 1 - (i + d') → i + d' < m →
      (∀ j, i ≤ j → j ≤ i + d' → f t j ∈ B (t + 2)) →
      ∃ i₂, i ≤ i₂ ∧ i₂ < m ∧ (i₂ + 1 = m ∨ f t (i₂ + 1) ∉ B (t + 2)) ∧
        ∀ j, i ≤ j → j ≤ i₂ → f t j ∈ B (t + 2) := by
    intro rem
    induction rem with
    | zero => intro d' hrem hd' hall; exact ⟨i + d', by omega, hd', Or.inl (by omega), hall⟩
    | succ rem ih =>
      intro d' hrem hd' hall
      by_cases hnxt : f t (i + d' + 1) ∈ B (t + 2)
      · exact ih (d' + 1) (by omega) (by omega) (fun j hj1 hj2 => by
          by_cases hje : j = i + d' + 1
          · rw [hje]; exact hnxt
          · exact hall j hj1 (by omega))
      · exact ⟨i + d', by omega, hd', Or.inr hnxt, hall⟩
  obtain ⟨i₁, hi₁_le, hLcase, hLmem⟩ := exL i le_rfl (fun j h1 h2 => by
    have : j = i := by omega
    rw [this]; exact hmem)
  obtain ⟨i₂, hi₂_ge, hi₂_lt, hRcase, hRmem⟩ := exR (m - 1 - i) 0 (by omega) hi (fun j h1 h2 => by
    have : j = i := by omega
    rw [this]; exact hmem)
  have hboth : ∀ j, i₁ ≤ j → j ≤ i₂ → f t j ∈ B (t + 2) := by
    intro j h1 h2
    by_cases hle : j ≤ i
    · exact hLmem j h1 hle
    · exact hRmem j (by omega) h2
  obtain ⟨j₁, hj₁_end, hshift⟩ := O.step_two_interval_shift t (by omega) hi₂_lt hboth
  -- Either i₁ = 0 or i₂ + 1 = m (by step_two_no_interior_overlap).
  have hend : i₁ = 0 ∨ i₂ + 1 = m := by
    by_contra hnei
    have hi1_pos : 0 < i₁ := by omega
    have hi2_lt' : i₂ + 1 < m := by omega
    have hLout : f t (i₁ - 1) ∉ B (t + 2) := hLcase.resolve_left (by omega)
    have hRout : f t (i₂ + 1) ∉ B (t + 2) := hRcase.resolve_left (by omega)
    exact O.step_two_no_interior_overlap t hi1_pos (by omega) hi2_lt' hLout hRout hboth
  rcases hend with rfl | hRend
  · left
    have h0 : f t 0 ∈ B (t + 2) := hboth 0 le_rfl (by omega)
    obtain ⟨_, hf0_eq, _⟩ := (O.step_two_endpoint_pinning t).1 h0
    have h0_sh : f t 0 = f (t + 2) j₁ := by simpa only [Nat.add_zero] using hshift 0 (Nat.zero_le _)
    have hj1_eq : j₁ = r (t + 1) + k := O.f_inj (t + 2) (by omega) (by omega) (h0_sh.symm.trans hf0_eq)
    have hi_sh := hshift i (by omega)
    simp only [Nat.zero_add, hj1_eq] at hi_sh
    refine ⟨h0, by omega, ?_⟩
    rw [show i + r (t + 1) + k = r (t + 1) + k + i by omega]
    exact hi_sh
  · right
    have hm1_eq_i2 : i₂ = m - 1 := by omega
    have hm1 : f t (m - 1) ∈ B (t + 2) := hboth (m - 1) (by omega) (by omega)
    obtain ⟨hr1_pos, hfm1_eq, _⟩ := (O.step_two_endpoint_pinning t).2 hm1
    have hm1_sh : f t i₂ = f (t + 2) (j₁ + (i₂ - i₁)) := by
      simpa only [Nat.add_sub_cancel' (by omega : i₁ ≤ i₂)] using hshift (i₂ - i₁) le_rfl
    rw [hm1_eq_i2] at hm1_sh
    have hj_end_eq : j₁ + (m - 1 - i₁) = r (t + 1) - 1 :=
      O.f_inj (t + 2) (by omega) (by omega) (hm1_sh.symm.trans hfm1_eq)
    have hi_sh := hshift (i - i₁) (by omega)
    rw [Nat.add_sub_cancel' hi₁_le] at hi_sh
    refine ⟨hm1, by omega, ?_⟩
    rw [show i + r (t + 1) - m = j₁ + (i - i₁) by omega]
    exact hi_sh

/-- If BOTH `(B 0 ∩ B 2).Nonempty` and `(B 1 ∩ B 3).Nonempty`, then `r 0 = 0 ∨ r 0 + k = m`
(eliminating every interior offset `1 ≤ r 0`, `r 0 + k < m` completely!). -/
theorem no_both_step_two_middle_offset (O : IsoOrbit q P m k E V C B I f r)
    (h02 : (B 0 ∩ B 2).Nonempty) (h13 : (B 1 ∩ B 3).Nonempty) :
    r 0 = 0 ∨ r 0 + k = m := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hr0b := O.r_bound 0
  obtain ⟨_, hr01, h0_u2, h0_w2⟩ := O.step_two_r_eq_and_step_three_pin 0 h02
  obtain ⟨_, hr12, h1_u3, h1_w3⟩ := O.step_two_r_eq_and_step_three_pin 1 h13
  change r 0 = r 1 at hr01
  change r 1 = r 2 at hr12
  change f 0 (m - k - r 1) = f 3 (r 2) at h0_u2
  change f 0 (m - 1 - r 1) = f 3 (r 2 + k - 1) at h0_w2
  change f 1 (m - k - r 2) = f 4 (r 3) at h1_u3
  change f 1 (m - 1 - r 2) = f 4 (r 3 + k - 1) at h1_w3
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  have hr2 : r 2 = r₀ := hr12.symm.trans hr1
  rw [hr1, hr2] at h0_u2 h0_w2
  rw [hr2] at h1_u3 h1_w3
  by_contra hmid
  have hr0_pos : 1 ≤ r₀ := by
    have : r 0 ≠ 0 := fun h => hmid (Or.inl h)
    omega
  have hr0k_lt : r₀ + k < m := by
    have : r 0 + k ≠ m := fun h => hmid (Or.inr h)
    omega
  let b := m - k - r₀
  let a := m - 1 - r₀
  have hb_pos : 1 ≤ b := by omega
  have hba : b ≤ a := by omega
  have ha1_lt : a + 1 < m := by omega
  -- Inspect z = f 0 (a + 1) and y = f 0 (b - 1).
  have hz_in : f 0 (a + 1) ∈ B 2 ∨ f 0 (a + 1) ∈ B 3 := by
    by_contra hnot
    have hnot2 : f 0 (a + 1) ∉ B 2 := fun h => hnot (Or.inl h)
    have hnot3 : f 0 (a + 1) ∉ B 3 := fun h => hnot (Or.inr h)
    have harc3 : E (f 3 (r₀ + k - 1)) (f 0 (a + 1)) = true := by
      rw [← h0_w2]
      exact ((O.chain 0).edge a (by rw [O.B_card 0]; omega) (a + 1) (by rw [O.B_card 0]; omega)).mpr rfl
    have harc2 : E (f 2 (r₀ + k - 1)) (f 0 (a + 1)) = true :=
      (O.twin 2 _ (O.f_mem_V 0 ha1_lt) hnot2 hnot3 (r₀ + k - 1) (by omega)).1.trans harc3
    have hw_I : f 2 (r₀ + k - 1) ∈ I 1 := by
      have h := O.I_subinterval 1 (k - 1) (by omega)
      simpa only [hr1, show r₀ + (k - 1) = r₀ + k - 1 by omega] using h
    have hw_not0 : f 2 (r₀ + k - 1) ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hw_I
    have hw_not1 : f 2 (r₀ + k - 1) ∉ B 1 :=
      disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hw_I)
    have harc1 : E (f 2 (r₀ + k - 1)) (f 1 (a + 1)) = true :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hw_not0 hw_not1 (a + 1) ha1_lt).2).symm.trans harc2
    have hbr1 : E (f 2 (r₀ + k - 1)) (f 1 0) = true := by simpa only [hr1] using O.bridge_in 1
    have hsame := card_le_one.mp ((O.cycle 1).heads _ (O.I_sub_C 1 hw_I)).le
      (f 1 (a + 1)) (mem_outN.mpr ⟨O.f_mem_C 1 ha1_lt, harc1⟩)
      (f 1 0) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), hbr1⟩)
    have := O.f_inj 1 ha1_lt (by omega) hsame
    omega
  have hy_in : f 0 (b - 1) ∈ B 2 ∨ f 0 (b - 1) ∈ B 3 := by
    by_contra hnot
    have hnot2 : f 0 (b - 1) ∉ B 2 := fun h => hnot (Or.inl h)
    have hnot3 : f 0 (b - 1) ∉ B 3 := fun h => hnot (Or.inr h)
    have harc3 : E (f 0 (b - 1)) (f 3 r₀) = true := by
      rw [← h0_u2]
      exact ((O.chain 0).edge (b - 1) (by rw [O.B_card 0]; omega) b (by rw [O.B_card 0]; omega)).mpr (by omega)
    have harc2 : E (f 0 (b - 1)) (f 2 r₀) = true :=
      (O.twin 2 _ (O.f_mem_V 0 (by omega)) hnot2 hnot3 r₀ (by omega)).2.trans harc3
    have hw_I : f 2 r₀ ∈ I 1 := by
      simpa only [hr1, Nat.add_zero] using O.I_subinterval 1 0 (by omega)
    have hw_not0 : f 2 r₀ ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hw_I
    have hw_not1 : f 2 r₀ ∉ B 1 :=
      disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hw_I)
    have harc1 : E (f 1 (b - 1)) (f 2 r₀) = true :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hw_not0 hw_not1 (b - 1) (by omega)).1).symm.trans harc2
    have hbr1 : E (f 1 (m - 1)) (f 2 r₀) = true := by simpa only [hr1] using O.bridge_out 1
    have hsame := card_le_one.mp ((O.cycle 1).incoming _ (O.I_sub_C 1 hw_I)).le
      (f 1 (b - 1)) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), harc1⟩)
      (f 1 (m - 1)) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), hbr1⟩)
    have := O.f_inj 1 (by omega) (by omega) hsame
    omega
  -- Helper: z ∈ B 3 forces z = f 3 (r₀ + k) and hence f 1 0 ∉ B 3.
  have hz3_eq : f 0 (a + 1) ∈ B 3 → f 0 (a + 1) = f 3 (r₀ + k) ∧ f 1 0 ∉ B 3 := by
    intro hz3
    obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hz3
    rw [O.B_card 3] at hj
    have harc : E (f 3 (r₀ + k - 1)) (f 3 j) = true := by
      rw [hfj, ← h0_w2]
      exact ((O.chain 0).edge a (by rw [O.B_card 0]; omega) (a + 1) (by rw [O.B_card 0]; omega)).mpr rfl
    have hjeq : j = r₀ + k := by
      have := ((O.chain 3).edge (r₀ + k - 1) (by rw [O.B_card 3]; omega)
        j (by rw [O.B_card 3]; exact hj)).mp harc
      omega
    have hzeq : f 0 (a + 1) = f 3 (r₀ + k) := hfj.symm.trans (congrArg (f 3) hjeq)
    refine ⟨hzeq, fun hf10 => ?_⟩
    obtain ⟨_, hf10_eq, _⟩ := (O.step_two_endpoint_pinning 1).1 hf10
    change f 1 0 = f 3 (r 2 + k) at hf10_eq
    rw [hr2] at hf10_eq
    have hsame : f 0 (a + 1) = f 1 0 := hzeq.trans hf10_eq.symm
    exact disjoint_left.mp (O.disjoint_adj 0) (O.f_mem 0 ha1_lt) (hsame.symm ▸ O.f_mem 1 (by omega))
  -- Helper: y ∈ B 3 forces y = f 3 (r₀ - 1) and hence f 1 (m - 1) ∉ B 3.
  have hy3_eq : f 0 (b - 1) ∈ B 3 → f 0 (b - 1) = f 3 (r₀ - 1) ∧ f 1 (m - 1) ∉ B 3 := by
    intro hy3
    obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hy3
    rw [O.B_card 3] at hj
    have harc : E (f 3 j) (f 3 r₀) = true := by
      rw [hfj, ← h0_u2]
      exact ((O.chain 0).edge (b - 1) (by rw [O.B_card 0]; omega) b (by rw [O.B_card 0]; omega)).mpr (by omega)
    have hjeq : r₀ = j + 1 :=
      ((O.chain 3).edge j (by rw [O.B_card 3]; exact hj) r₀ (by rw [O.B_card 3]; omega)).mp harc
    have hyeq : f 0 (b - 1) = f 3 (r₀ - 1) := hfj.symm.trans (congrArg (f 3) (by omega : j = r₀ - 1))
    refine ⟨hyeq, fun hf1m => ?_⟩
    obtain ⟨_, hf1m_eq, _⟩ := (O.step_two_endpoint_pinning 1).2 hf1m
    change f 1 (m - 1) = f 3 (r 2 - 1) at hf1m_eq
    rw [hr2] at hf1m_eq
    have hsame : f 0 (b - 1) = f 1 (m - 1) := hyeq.trans hf1m_eq.symm
    exact disjoint_left.mp (O.disjoint_adj 0) (O.f_mem 0 (by omega)) (hsame.symm ▸ O.f_mem 1 (by omega))
  -- Helper: z ∈ B 2 forces f 0 (m - 1) = f 2 (r₀ - 1), f 0 (a + 1) = f 2 0, and E (f 1 a) (f 0 (a + 1)) = true.
  have hz2_arcs : f 0 (a + 1) ∈ B 2 →
      f 0 (m - 1) = f 2 (r₀ - 1) ∧ E (f 1 a) (f 0 (a + 1)) = true := by
    intro hz2
    rcases O.step_two_mem_component 0 ha1_lt hz2 with ⟨_, hbad, _⟩ | ⟨hm1_B2, _, hzeq⟩
    · change a + 1 + r 1 + k < m at hbad
      rw [hr1] at hbad; omega
    · change f 0 (a + 1) = f 2 (a + 1 + r 1 - m) at hzeq
      rw [hr1, show a + 1 + r₀ - m = 0 by omega] at hzeq
      obtain ⟨_, hfm1_eq, _⟩ := (O.step_two_endpoint_pinning 0).2 hm1_B2
      change f 0 (m - 1) = f 2 (r 1 - 1) at hfm1_eq
      rw [hr1] at hfm1_eq
      have hw3_I : f 4 (r 3 + k - 1) ∈ I 3 := by
        have h := O.I_subinterval 3 (k - 1) (by omega)
        simpa only [show r 3 + (k - 1) = r 3 + k - 1 by omega] using h
      have hw3_not2 : f 4 (r 3 + k - 1) ∉ B 2 := disjoint_left.mp (O.I_disjoint_prev_B 2) hw3_I
      have hw3_not3 : f 4 (r 3 + k - 1) ∉ B 3 :=
        disjoint_left.mp (O.disjoint_adj 3).symm (O.I_subset_next_B 3 hw3_I)
      have harc : E (f 4 (r 3 + k - 1)) (f 2 0) = true :=
        (O.twin 2 _ (O.f_mem_V 4 (by have := O.r_bound 3; omega)) hw3_not2 hw3_not3 0 (by omega)).2.trans
          (O.bridge_in 3)
      rw [← h1_w3, ← hzeq] at harc
      exact ⟨hfm1_eq, harc⟩
  -- Helper: y ∈ B 2 forces f 0 0 = f 2 (r₀ + k), f 0 (b - 1) = f 2 (m - 1), and E (f 0 (b - 1)) (f 1 b) = true.
  have hy2_arcs : f 0 (b - 1) ∈ B 2 →
      f 0 0 = f 2 (r₀ + k) ∧ E (f 0 (b - 1)) (f 1 b) = true := by
    intro hy2
    rcases O.step_two_mem_component 0 (by omega) hy2 with ⟨h0_B2, _, hyeq⟩ | ⟨_, hbad, _⟩
    · change f 0 (b - 1) = f 2 (b - 1 + r 1 + k) at hyeq
      rw [hr1, show b - 1 + r₀ + k = m - 1 by omega] at hyeq
      obtain ⟨_, hf0_eq, _⟩ := (O.step_two_endpoint_pinning 0).1 h0_B2
      change f 0 0 = f 2 (r 1 + k) at hf0_eq
      rw [hr1] at hf0_eq
      have hu3_I : f 4 (r 3) ∈ I 3 := by
        simpa only [Nat.add_zero] using O.I_subinterval 3 0 (by omega)
      have hu3_not2 : f 4 (r 3) ∉ B 2 := disjoint_left.mp (O.I_disjoint_prev_B 2) hu3_I
      have hu3_not3 : f 4 (r 3) ∉ B 3 :=
        disjoint_left.mp (O.disjoint_adj 3).symm (O.I_subset_next_B 3 hu3_I)
      have harc : E (f 2 (m - 1)) (f 4 (r 3)) = true :=
        (O.twin 2 _ (O.f_mem_V 4 (by have := O.r_bound 3; omega)) hu3_not2 hu3_not3 (m - 1) (by omega)).1.trans
          (O.bridge_out 3)
      rw [← h1_u3, ← hyeq] at harc
      exact ⟨hf0_eq, harc⟩
    · change m ≤ b - 1 + r 1 at hbad
      rw [hr1] at hbad; omega
  -- Cycle 1 kill (when E (f 1 a) (f 0 (a + 1)) = true and r₀ ≤ a): length m - r₀ ≤ q.
  have kill_cyc1 : E (f 1 a) (f 0 (a + 1)) = true → r₀ ≤ a → False := by
    intro harc hle
    have w1 : Walk E V (f 0 (a + 1)) (f 0 (m - 1)) (m - 1 - (a + 1)) :=
      O.block_walk 0 (by omega) (by omega)
    have w2 : Walk E V (f 1 r₀) (f 1 a) (a - r₀) := O.block_walk 1 hle (by omega)
    have hbr0 : E (f 0 (m - 1)) (f 1 r₀) = true := O.bridge_out 0
    have cyc : Walk E V (f 0 (a + 1)) (f 0 (a + 1)) ((m - 1 - (a + 1) + 1) + (a - r₀ + 1)) :=
      (w1.snoc (O.f_mem_V 1 (by omega)) hbr0).append (w2.snoc (O.f_mem_V 0 ha1_lt) harc)
    exact O.free (f 0 (a + 1)) _ (by omega) (by omega) cyc
  -- Cycle 2 kill (when E (f 0 (b - 1)) (f 1 b) = true and b ≤ r₀ + k - 1): length r₀ + k ≤ q.
  have kill_cyc2 : E (f 0 (b - 1)) (f 1 b) = true → b ≤ r₀ + k - 1 → False := by
    intro harc hle
    have w1 : Walk E V (f 0 0) (f 0 (b - 1)) (b - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le _) (by omega)
    have w2 : Walk E V (f 1 b) (f 1 (r₀ + k - 1)) (r₀ + k - 1 - b) :=
      O.block_walk 1 hle (by omega)
    have hbr0 : E (f 1 (r₀ + k - 1)) (f 0 0) = true := O.bridge_in 0
    have cyc : Walk E V (f 0 0) (f 0 0) ((b - 1 + 1) + (r₀ + k - 1 - b + 1)) :=
      (w1.snoc (O.f_mem_V 1 (by omega)) harc).append (w2.snoc (O.f_mem_V 0 (by omega)) hbr0)
    exact O.free (f 0 0) _ (by omega) (by omega) cyc
  -- Now finish all 4 combinations of (hz_in, hy_in)!
  rcases hz_in with hz2 | hz3 <;> rcases hy_in with hy2 | hy3
  · -- (z ∈ B 2, y ∈ B 2)
    obtain ⟨_, h1a⟩ := hz2_arcs hz2
    obtain ⟨_, hb1⟩ := hy2_arcs hy2
    by_cases hle : r₀ ≤ a
    · exact kill_cyc1 h1a hle
    · exact kill_cyc2 hb1 (by omega)
  · -- (z ∈ B 2, y ∈ B 3)
    obtain ⟨hfm1_eq, h1a⟩ := hz2_arcs hz2
    obtain ⟨hy3e, hnot_f1m⟩ := hy3_eq hy3
    by_cases hle : r₀ ≤ a
    · exact kill_cyc1 h1a hle
    · -- a < r₀: show f 1 r₀ ∉ B 3, then twin 2 gives E (f 0 (b - 1)) (f 1 r₀) = true, cycle len m - r₀ ≤ q.
      have hf1r0_not3 : f 1 r₀ ∉ B 3 := by
        intro hmem
        rcases O.step_two_mem_component 1 (by omega) hmem with ⟨_, hlt, _⟩ | ⟨hm1_3, _, _⟩
        · change r₀ + r 2 + k < m at hlt
          rw [hr2] at hlt; omega
        · exact hnot_f1m hm1_3
      have hf1r0_not2 : f 1 r₀ ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have harc2 : E (f 2 (r₀ - 1)) (f 1 r₀) = true := hfm1_eq ▸ O.bridge_out 0
      have harc3 : E (f 3 (r₀ - 1)) (f 1 r₀) = true :=
        ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1r0_not2 hf1r0_not3 (r₀ - 1) (by omega)).1).symm.trans harc2
      rw [← hy3e] at harc3
      have w1 : Walk E V (f 0 0) (f 0 (b - 1)) (b - 1) := by
        simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le _) (by omega)
      have w2 : Walk E V (f 1 r₀) (f 1 (r₀ + k - 1)) (k - 1) := by
        simpa only [show r₀ + k - 1 - r₀ = k - 1 by omega] using
          O.block_walk 1 (a := r₀) (b := r₀ + k - 1) (by omega) (by omega)
      have cyc : Walk E V (f 0 0) (f 0 0) ((b - 1 + 1) + (k - 1 + 1)) :=
        (w1.snoc (O.f_mem_V 1 (by omega)) harc3).append (w2.snoc (O.f_mem_V 0 (by omega)) (O.bridge_in 0))
      exact O.free (f 0 0) _ (by omega) (by omega) cyc
  · -- (z ∈ B 3, y ∈ B 2)
    obtain ⟨hz3e, hnot_f10⟩ := hz3_eq hz3
    obtain ⟨hf0_eq, hb1⟩ := hy2_arcs hy2
    by_cases hle : b ≤ r₀ + k - 1
    · exact kill_cyc2 hb1 hle
    · -- r₀ + k - 1 < b: show f 1 (r₀ + k - 1) ∉ B 3, then twin 2 gives E (f 1 (r₀ + k - 1)) (f 0 (a + 1)) = true, cycle len r₀ + k ≤ q.
      have hf1rk_not3 : f 1 (r₀ + k - 1) ∉ B 3 := by
        intro hmem
        rcases O.step_two_mem_component 1 (by omega) hmem with ⟨h0_3, _, _⟩ | ⟨_, hge, _⟩
        · exact hnot_f10 h0_3
        · change m ≤ r₀ + k - 1 + r 2 at hge
          rw [hr2] at hge; omega
      have hf1rk_not2 : f 1 (r₀ + k - 1) ∉ B 2 :=
        disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have harc2 : E (f 1 (r₀ + k - 1)) (f 2 (r₀ + k)) = true := hf0_eq ▸ O.bridge_in 0
      have harc3 : E (f 1 (r₀ + k - 1)) (f 3 (r₀ + k)) = true :=
        ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf1rk_not2 hf1rk_not3 (r₀ + k) hr0k_lt).2).symm.trans harc2
      rw [← hz3e] at harc3
      have w1 : Walk E V (f 0 (a + 1)) (f 0 (m - 1)) (m - 1 - (a + 1)) :=
        O.block_walk 0 (by omega) (by omega)
      have w2 : Walk E V (f 1 r₀) (f 1 (r₀ + k - 1)) (k - 1) := by
        simpa only [show r₀ + k - 1 - r₀ = k - 1 by omega] using
          O.block_walk 1 (a := r₀) (b := r₀ + k - 1) (by omega) (by omega)
      have cyc : Walk E V (f 0 (a + 1)) (f 0 (a + 1)) ((m - 1 - (a + 1) + 1) + (k - 1 + 1)) :=
        (w1.snoc (O.f_mem_V 1 (by omega)) (O.bridge_out 0)).append
          (w2.snoc (O.f_mem_V 0 ha1_lt) harc3)
      exact O.free (f 0 (a + 1)) _ (by omega) (by omega) cyc
  · -- (z ∈ B 3, y ∈ B 3): impossible since B 1 ∩ B 3 ≠ ∅ hits an endpoint!
    obtain ⟨_, hnot_f10⟩ := hz3_eq hz3
    obtain ⟨_, hnot_f1m⟩ := hy3_eq hy3
    obtain ⟨x, hx⟩ := h13
    obtain ⟨hx1, hx3⟩ := mem_inter.mp hx
    rcases O.step_two_overlap_hits_endpoint 1 hx1 hx3 with h10 | h1m
    · exact hnot_f10 h10
    · exact hnot_f1m h1m

/-- No `IsoOrbit` can have an even-period alternating vertex `u ∈ B (2 * s)` with every step-2
overlap nonempty (kills `FlatOrbitSaturation.alternating` for ALL `q ≥ 2` and ALL `P ≥ 3`!). -/
theorem no_alternating_blocks (O : IsoOrbit q P m k E V C B I f r)
    (hEven : Even P) (hstep2 : ∀ t, (B t ∩ B (t + 2)).Nonempty)
    {u : ℕ} (hu : ∀ s, u ∈ B (2 * s)) : False := by
  have hP3 := O.period_ge_three
  have hk := O.hk
  obtain ⟨L, hPL⟩ := hEven
  have hL_pos : 1 ≤ L := by omega
  -- Constant offset r t = r 0 for all t.
  have hr_const : ∀ t, r t = r 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have heq := (O.step_two_r_eq_and_step_three_pin t (hstep2 t)).2.1
      exact heq.symm.trans ih
  have hr0_end : r 0 = 0 ∨ r 0 + k = m :=
    O.no_both_step_two_middle_offset (hstep2 0) (hstep2 1)
  obtain ⟨i₀, hi₀, hfi₀⟩ := (O.chain 0).index (hu 0)
  rw [O.B_card 0] at hi₀
  rcases hr0_end with hr0 | hr0
  · -- r t = 0 for all t => f (2 * s) (i₀ + s * k) = u, impossible at s = L!
    have htrack : ∀ s, i₀ + s * k < m ∧ f (2 * s) (i₀ + s * k) = u := by
      intro s
      induction s with
      | zero => exact ⟨by omega, by simpa only [Nat.zero_mul, Nat.add_zero] using hfi₀⟩
      | succ s ih =>
        obtain ⟨hi_s, hf_s⟩ := ih
        have hmem : f (2 * s) (i₀ + s * k) ∈ B (2 * s + 2) := by
          rw [hf_s]
          simpa only [show 2 * (s + 1) = 2 * s + 2 by omega] using hu (s + 1)
        rcases O.step_two_mem_component (2 * s) hi_s hmem with ⟨_, hlt, heq⟩ | ⟨_, hbad, _⟩
        · rw [hr_const (2 * s + 1), hr0] at hlt heq
          have hidx : i₀ + (s + 1) * k = i₀ + s * k + 0 + k := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          refine ⟨by omega, ?_⟩
          rw [show 2 * (s + 1) = 2 * s + 2 by omega, hidx, ← heq]
          exact hf_s
        · rw [hr_const (2 * s + 1), hr0] at hbad; omega
    obtain ⟨hiL, hfL⟩ := htrack L
    have hP_eq : 2 * L = 0 + P := by omega
    rw [hP_eq, O.f_per 0] at hfL
    have heq_idx := O.f_inj 0 hiL hi₀ (hfL.trans hfi₀.symm)
    have hLk : 1 ≤ L * k := Nat.mul_pos hL_pos hk
    omega
  · -- r t + k = m for all t => f (2 * s) (i₀ - s * k) = u and s * k ≤ i₀, impossible at s = L!
    have htrack : ∀ s, s * k ≤ i₀ ∧ f (2 * s) (i₀ - s * k) = u := by
      intro s
      induction s with
      | zero => exact ⟨by simp, by simpa only [Nat.zero_mul, Nat.sub_zero] using hfi₀⟩
      | succ s ih =>
        obtain ⟨hsk_le, hf_s⟩ := ih
        have hmem : f (2 * s) (i₀ - s * k) ∈ B (2 * s + 2) := by
          rw [hf_s]
          simpa only [show 2 * (s + 1) = 2 * s + 2 by omega] using hu (s + 1)
        rcases O.step_two_mem_component (2 * s) (by omega) hmem with ⟨_, hbad, _⟩ | ⟨_, hge, heq⟩
        · rw [hr_const (2 * s + 1)] at hbad; omega
        · rw [hr_const (2 * s + 1)] at hge heq
          have hsk1 : (s + 1) * k ≤ i₀ := by rw [Nat.add_mul, Nat.one_mul]; omega
          refine ⟨hsk1, ?_⟩
          have hidx : i₀ - (s + 1) * k = i₀ - s * k + r 0 - m := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [show 2 * (s + 1) = 2 * s + 2 by omega, hidx, ← heq]
          exact hf_s
    obtain ⟨hLk_le, hfL⟩ := htrack L
    have hP_eq : 2 * L = 0 + P := by omega
    rw [hP_eq, O.f_per 0] at hfL
    have heq_idx := O.f_inj 0 (by omega) hi₀ (hfL.trans hfi₀.symm)
    have hLk : 1 ≤ L * k := Nat.mul_pos hL_pos hk
    omega

end StepTwoAndAlternation

/-! ### 2. General Minimal-Return Distance `d ≥ 3` Theory & Large-`k` Even-`q` Kill -/

section MinimalReturnAndUnitShift

variable {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

/-- At global minimal return distance `d ≥ 3` (`∀ s, ∀ Δ, 1 ≤ Δ < d → Disjoint (B s) (B (s + Δ))`),
any boundary of `B 0 ∩ B d` inside `B d` transfers an arc directly between `B d` and `B (d - 1)`. -/
theorem minimal_d3_boundary_arcs (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ))) :
    (∀ i < m, ∀ j, j + 1 < m → f 0 i = f d j → f d (j + 1) ∉ B 0 →
      E (f d j) (f (d - 1) (j + 1)) = true) ∧
    (∀ i < m, ∀ j, 0 < j → j < m → f 0 i = f d j → f d (j - 1) ∉ B 0 →
      E (f (d - 1) (j - 1)) (f d j) = true) := by
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  constructor
  · intro i hi j hj heq hw_not0
    have hw_V : f d (j + 1) ∈ V := O.f_mem_V d hj
    have hw_not1 : f d (j + 1) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)).symm (O.f_mem d hj)
    have harc0 : E (f 0 i) (f d (j + 1)) = true := by
      rw [heq]
      exact ((O.chain d).edge j (by rw [O.B_card d]; omega) (j + 1) (by rw [O.B_card d]; exact hj)).mpr rfl
    have harc1 : E (f 1 i) (f d (j + 1)) = true :=
      ((O.twin 0 _ hw_V hw_not0 hw_not1 i hi).1).symm.trans harc0
    have hf1_not : ∀ s, d - 1 ≤ s → s ≤ d → f 1 i ∉ B s := by
      intro s hs1 hs2
      exact disjoint_left.mp (hdisj_lt 1 s (by omega) (by omega)) (O.f_mem 1 hi)
    have harc1_dm1 : E (f 1 i) (f (d - 1) (j + 1)) = true :=
      (twin_range O (O.f_mem_V 1 hi) (by omega : d - 1 ≤ d) hf1_not (j + 1) hj).2.trans harc1
    have hdm1_not0 : f (d - 1) (j + 1) ∉ B 0 :=
      disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) hj)
    have hdm1_not1 : f (d - 1) (j + 1) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) hj)
    have harc0_dm1 : E (f 0 i) (f (d - 1) (j + 1)) = true :=
      (O.twin 0 _ (O.f_mem_V (d - 1) hj) hdm1_not0 hdm1_not1 i hi).1.trans harc1_dm1
    rwa [heq] at harc0_dm1
  · intro i hi j hj0 hj heq hw_not0
    have hw_V : f d (j - 1) ∈ V := O.f_mem_V d (by omega)
    have hw_not1 : f d (j - 1) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 d (by omega) (by omega)).symm (O.f_mem d (by omega))
    have harc0 : E (f d (j - 1)) (f 0 i) = true := by
      rw [heq]
      exact ((O.chain d).edge (j - 1) (by rw [O.B_card d]; omega) j (by rw [O.B_card d]; exact hj)).mpr (by omega)
    have harc1 : E (f d (j - 1)) (f 1 i) = true :=
      ((O.twin 0 _ hw_V hw_not0 hw_not1 i hi).2).symm.trans harc0
    have hf1_not : ∀ s, d - 1 ≤ s → s ≤ d → f 1 i ∉ B s := by
      intro s hs1 hs2
      exact disjoint_left.mp (hdisj_lt 1 s (by omega) (by omega)) (O.f_mem 1 hi)
    have harc_dm1_1 : E (f (d - 1) (j - 1)) (f 1 i) = true :=
      (twin_range O (O.f_mem_V 1 hi) (by omega : d - 1 ≤ d) hf1_not (j - 1) (by omega)).1.trans harc1
    have hdm1_not0 : f (d - 1) (j - 1) ∉ B 0 :=
      disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
    have hdm1_not1 : f (d - 1) (j - 1) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
    have harc_dm1_0 : E (f (d - 1) (j - 1)) (f 0 i) = true :=
      (O.twin 0 _ (O.f_mem_V (d - 1) (by omega)) hdm1_not0 hdm1_not1 i hi).2.trans harc_dm1_1
    rwa [heq] at harc_dm1_0

/-- At global minimal `d ≥ 3`: any `f d j ∈ B 0` with `r (d - 1) ≤ j` forces the ENTIRE suffix
`f d t ∈ B 0` (`j ≤ t < m`) (via the `m - r (d - 1) ≤ q` cycle!). -/
theorem minimal_d3_suffix_of_ge_r (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    {j : ℕ} (hrj : r (d - 1) ≤ j) (hj : j < m) (hmem : f d j ∈ B 0) :
    ∀ t, j ≤ t → t < m → f d t ∈ B 0 := by
  have hk := O.hk
  have hsum := O.hsum
  have hrb := O.r_bound (d - 1)
  have hd_succ : d - 1 + 1 = d := by omega
  intro t hjt ht
  -- Induct on u = t - j.
  have aux : ∀ u, j + u < m → f d (j + u) ∈ B 0 := by
    intro u
    induction u with
    | zero => intro _; simpa only [Nat.add_zero] using hmem
    | succ u ih =>
      intro hu
      have hprev := ih (by omega)
      by_contra hnot
      obtain ⟨i, hi, hfi⟩ := (O.chain 0).index hprev
      rw [O.B_card 0] at hi
      have harc : E (f d (j + u)) (f (d - 1) (j + u + 1)) = true :=
        (O.minimal_d3_boundary_arcs hd3 hmin).1 i hi (j + u) hu hfi hnot
      have w1 : Walk E V (f (d - 1) (j + u + 1)) (f (d - 1) (m - 1)) (m - 1 - (j + u + 1)) :=
        O.block_walk (d - 1) (by omega) (by omega)
      have w2 : Walk E V (f d (r (d - 1))) (f d (j + u)) (j + u - r (d - 1)) :=
        O.block_walk d (by omega) (by omega)
      have hbr : E (f (d - 1) (m - 1)) (f d (r (d - 1))) = true := by
        simpa only [hd_succ] using O.bridge_out (d - 1)
      have cyc : Walk E V (f (d - 1) (j + u + 1)) (f (d - 1) (j + u + 1))
          ((m - 1 - (j + u + 1) + 1) + (j + u - r (d - 1) + 1)) :=
        (w1.snoc (O.f_mem_V d (by omega)) hbr).append
          (w2.snoc (O.f_mem_V (d - 1) hu) harc)
      exact O.free (f (d - 1) (j + u + 1)) _ (by omega) (by omega) cyc
  simpa only [Nat.add_sub_cancel' hjt] using aux (t - j) (by omega)

/-- At global minimal `d ≥ 3`: any `f d j ∈ B 0` with `j ≤ r (d - 1) + k - 1` forces the ENTIRE
prefix `f d t ∈ B 0` (`t ≤ j`) (via the `r (d - 1) + k ≤ q` cycle!). -/
theorem minimal_d3_prefix_of_le_rk (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    {j : ℕ} (hjr : j ≤ r (d - 1) + k - 1) (hmem : f d j ∈ B 0) :
    ∀ t ≤ j, f d t ∈ B 0 := by
  have hk := O.hk
  have hsum := O.hsum
  have hrb := O.r_bound (d - 1)
  have hd_succ : d - 1 + 1 = d := by omega
  intro t htj
  -- Induct on u = j - t.
  have aux : ∀ u, u ≤ j → f d (j - u) ∈ B 0 := by
    intro u
    induction u with
    | zero => intro _; simpa only [Nat.sub_zero] using hmem
    | succ u ih =>
      intro hu
      have hprev := ih (by omega)
      by_contra hnot
      obtain ⟨i, hi, hfi⟩ := (O.chain 0).index hprev
      rw [O.B_card 0] at hi
      have hsub : j - u - 1 = j - (u + 1) := by omega
      have hnot' : f d (j - u - 1) ∉ B 0 := by rw [hsub]; exact hnot
      have harc : E (f (d - 1) (j - u - 1)) (f d (j - u)) = true :=
        (O.minimal_d3_boundary_arcs hd3 hmin).2 i hi (j - u) (by omega) (by omega) hfi hnot'
      have w1 : Walk E V (f (d - 1) 0) (f (d - 1) (j - u - 1)) (j - u - 1) := by
        simpa only [Nat.sub_zero] using O.block_walk (d - 1) (Nat.zero_le _) (by omega)
      have w2 : Walk E V (f d (j - u)) (f d (r (d - 1) + k - 1)) (r (d - 1) + k - 1 - (j - u)) :=
        O.block_walk d (by omega) (by omega)
      have hbr : E (f d (r (d - 1) + k - 1)) (f (d - 1) 0) = true := by
        simpa only [hd_succ] using O.bridge_in (d - 1)
      have cyc : Walk E V (f (d - 1) 0) (f (d - 1) 0)
          ((j - u - 1 + 1) + (r (d - 1) + k - 1 - (j - u) + 1)) :=
        (w1.snoc (O.f_mem_V d (by omega)) harc).append
          (w2.snoc (O.f_mem_V (d - 1) (by omega)) hbr)
      exact O.free (f (d - 1) 0) _ (by omega) (by omega) cyc
  simpa only [Nat.sub_sub_self htj] using aux (j - t) (Nat.sub_le j t)

/-- At global minimal `d ≥ 3`: `(I (d - 1) ∩ B 0).Nonempty` forces `B d = B 0` (and hence `¬ Even q`!). -/
theorem minimal_d3_I_inter_eq_block (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hI : (I (d - 1) ∩ B 0).Nonempty) : B d = B 0 := by
  have hk := O.hk
  have hrb := O.r_bound (d - 1)
  have hd_succ : d - 1 + 1 = d := by omega
  obtain ⟨x, hx⟩ := hI
  obtain ⟨hxI, hx0⟩ := mem_inter.mp hx
  obtain ⟨t, ht, rfl⟩ := O.I_mem_subinterval (d - 1) x hxI
  rw [hd_succ] at hx0
  have hsub : B d ⊆ B 0 := by
    intro y hy
    obtain ⟨idx, hidx, rfl⟩ := (O.chain d).index hy
    rw [O.B_card d] at hidx
    by_cases hle : r (d - 1) + t ≤ idx
    · exact O.minimal_d3_suffix_of_ge_r hd3 hmin (by omega) (by omega) hx0 idx hle hidx
    · exact O.minimal_d3_prefix_of_le_rk hd3 hmin (by omega) hx0 idx (by omega)
  exact eq_of_subset_of_card_le hsub (by rw [O.B_card d, O.B_card 0])

/-- At global minimal `d ≥ 3`, any PROPER partial overlap `(B 0 ∩ B d).Nonempty`, `B d ≠ B 0`
satisfies `Disjoint (I (d - 1)) (B 0)` and pins the full aligned endpoint subinterval. -/
theorem minimal_d3_proper_overlap_endpoints (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hne : (B 0 ∩ B d).Nonempty) (hneq : B d ≠ B 0) :
    Disjoint (I (d - 1)) (B 0) ∧
    ((r (d - 1) + k < m ∧ ∀ u < m - (r (d - 1) + k), f 0 u = f d (r (d - 1) + k + u)) ∨
     (1 ≤ r (d - 1) ∧ ∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u)) := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hrb := O.r_bound (d - 1)
  have hd_succ : d - 1 + 1 = d := by omega
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hdisj_I : Disjoint (I (d - 1)) (B 0) := by
    apply disjoint_left.mpr
    intro x hxI hx0
    exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨x, mem_inter.mpr ⟨hxI, hx0⟩⟩)
  -- Helper: any w ∈ I (d - 1) lies outside B 0, ..., B (d - 1), so twin transfers bridges to B 0 and B 1.
  have hw_ret_I : f d (r (d - 1) + k - 1) ∈ I (d - 1) := by
    have h := O.I_subinterval (d - 1) (k - 1) (by omega)
    simpa only [hd_succ, show r (d - 1) + (k - 1) = r (d - 1) + k - 1 by omega] using h
  have hw_ex_I : f d (r (d - 1)) ∈ I (d - 1) := by
    simpa only [hd_succ, Nat.add_zero] using O.I_subinterval (d - 1) 0 (by omega)
  have hw_out : ∀ w ∈ I (d - 1), ∀ s ≤ d - 1, w ∉ B s := by
    intro w hw s hs
    by_cases hs0 : s = 0
    · rw [hs0]; exact disjoint_left.mp hdisj_I hw
    · have hwBd : w ∈ B d := hd_succ ▸ O.I_subset_next_B (d - 1) hw
      exact disjoint_right.mp (hdisj_lt s d (by omega) (by omega)) hwBd
  have hret_0 : E (f d (r (d - 1) + k - 1)) (f 0 0) = true := by
    have hbr : E (f d (r (d - 1) + k - 1)) (f (d - 1) 0) = true := by
      simpa only [hd_succ] using O.bridge_in (d - 1)
    exact (twin_range O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1))
      (fun s _ hs => hw_out _ hw_ret_I s hs) 0 (by omega)).2.trans hbr
  have hex_0 : E (f 0 (m - 1)) (f d (r (d - 1))) = true := by
    have hbr : E (f (d - 1) (m - 1)) (f d (r (d - 1))) = true := by
      simpa only [hd_succ] using O.bridge_out (d - 1)
    exact (twin_range O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1))
      (fun s _ hs => hw_out _ hw_ex_I s hs) (m - 1) (by omega)).1.trans hbr
  have hex_1 : E (f 1 (m - 1)) (f d (r (d - 1))) = true := by
    have hbr : E (f (d - 1) (m - 1)) (f d (r (d - 1))) = true := by
      simpa only [hd_succ] using O.bridge_out (d - 1)
    exact (twin_range O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
      (fun s _ hs => hw_out _ hw_ex_I s hs) (m - 1) (by omega)).1.trans hbr
  have hret_1 : E (f d (r (d - 1) + k - 1)) (f 1 0) = true := by
    have hbr : E (f d (r (d - 1) + k - 1)) (f (d - 1) 0) = true := by
      simpa only [hd_succ] using O.bridge_in (d - 1)
    exact (twin_range O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
      (fun s _ hs => hw_out _ hw_ret_I s hs) 0 (by omega)).2.trans hbr
  refine ⟨hdisj_I, ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hx0, hxd⟩ := mem_inter.mp hx
  obtain ⟨jx, hjx, hfjx⟩ := (O.chain d).index hxd
  rw [O.B_card d] at hjx
  have hx0' : f d jx ∈ B 0 := hfjx.symm ▸ hx0
  have hjx_notI : jx < r (d - 1) ∨ r (d - 1) + k ≤ jx := by
    by_contra hmid
    have ht : jx - r (d - 1) < k := by omega
    have hmemI : f d jx ∈ I (d - 1) := by
      have h := O.I_subinterval (d - 1) (jx - r (d - 1)) ht
      simpa only [hd_succ, Nat.add_sub_cancel' (by omega : r (d - 1) ≤ jx)] using h
    exact disjoint_left.mp hdisj_I hmemI hx0'
  rcases hjx_notI with hj_lo | hj_hi
  · -- Case -: jx < r (d - 1) => f d 0 ∈ B 0 => f 0 (m - 1) = f d (r (d - 1) - 1)
    right
    have hfd0_B0 : f d 0 ∈ B 0 := O.minimal_d3_prefix_of_le_rk hd3 hmin (by omega) hx0' 0 (Nat.zero_le _)
    obtain ⟨i₁, hi₁, hfi₁⟩ := (O.chain 0).index hfd0_B0
    rw [O.B_card 0] at hi₁
    -- Right-extend from i₁ to maximal i₂ with [i₁, i₂] ⊆ B d.
    have exR : ∀ rem d', rem = m - 1 - (i₁ + d') → i₁ + d' < m →
        (∀ j, i₁ ≤ j → j ≤ i₁ + d' → f 0 j ∈ B d) →
        ∃ i₂, i₁ ≤ i₂ ∧ i₂ < m ∧ (i₂ + 1 = m ∨ f 0 (i₂ + 1) ∉ B d) ∧
          ∀ j, i₁ ≤ j → j ≤ i₂ → f 0 j ∈ B d := by
      intro rem
      induction rem with
      | zero => intro d' hrem hd' hall; exact ⟨i₁ + d', by omega, hd', Or.inl (by omega), hall⟩
      | succ rem ih =>
        intro d' hrem hd' hall
        by_cases hnxt : f 0 (i₁ + d' + 1) ∈ B d
        · exact ih (d' + 1) (by omega) (by omega) (fun j hj1 hj2 => by
            by_cases hje : j = i₁ + d' + 1
            · rw [hje]; exact hnxt
            · exact hall j hj1 (by omega))
        · exact ⟨i₁ + d', by omega, hd', Or.inr hnxt, hall⟩
    obtain ⟨i₂, hi₂_ge, hi₂_lt, hRcase, hRmem⟩ := exR (m - 1 - i₁) 0 (by omega) hi₁ (fun j h1 h2 => by
      have : j = i₁ := by omega
      rw [this, hfi₁]; exact O.f_mem d (by omega))
    obtain ⟨j₁, hj₁_end, hshift⟩ := interval_shift_gen O 0 d hi₂_ge hi₂_lt hRmem
    have hj1_0 : j₁ = 0 := by
      have h0 := hshift 0 (Nat.zero_le _)
      simp only [Nat.add_zero] at h0
      exact O.f_inj d (by omega) (by omega) (h0.symm.trans hfi₁)
    -- Show i₂ + 1 = m (i.e. i₂ = m - 1): otherwise right-boundary 6-piece cycle gives i₂ ≤ i₂ - i₁ ⇒ i₁ = 0 ⇒ f 0 0 = f d 0, impossible!
    have hi2_end : i₂ + 1 = m := by
      by_cases hRend : i₂ + 1 = m
      · exact hRend
      · have hRout : f 0 (i₂ + 1) ∉ B d := hRcase.resolve_left hRend
        have hhi2_lt : i₂ + 1 < m := by omega
        have hy_not : ∀ s, 1 ≤ s → s ≤ d → f 0 (i₂ + 1) ∉ B s := by
          intro s hs1 hsd
          by_cases hsd' : s = d
          · rw [hsd']; exact hRout
          · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 hhi2_lt)
        have harc_d : E (f d (i₂ - i₁)) (f 0 (i₂ + 1)) = true := by
          have hs := hshift (i₂ - i₁) le_rfl
          rw [Nat.add_sub_cancel' hi₂_ge, hj1_0, Nat.zero_add] at hs
          rw [← hs]
          exact ((O.chain 0).edge i₂ (by rw [O.B_card 0]; omega) (i₂ + 1) (by rw [O.B_card 0]; exact hhi2_lt)).mpr rfl
        have harc_1 : E (f 1 (i₂ - i₁)) (f 0 (i₂ + 1)) = true :=
          (twin_range O (O.f_mem_V 0 hhi2_lt) (by omega : 1 ≤ d) hy_not (i₂ - i₁) (by omega)).1.trans harc_d
        have hle_idx : i₂ ≤ i₂ - i₁ := by
          by_contra! hlt
          have w1 : Walk E V (f 0 (i₂ + 1)) (f 0 (m - 1)) (m - 1 - (i₂ + 1)) :=
            O.block_walk 0 (by omega) (by omega)
          have w2 : Walk E V (f d (r (d - 1))) (f d (r (d - 1) + k - 1)) (k - 1) := by
            simpa only [show r (d - 1) + k - 1 - r (d - 1) = k - 1 by omega] using
              O.block_walk d (a := r (d - 1)) (b := r (d - 1) + k - 1) (by omega) (by omega)
          have w3 : Walk E V (f 1 0) (f 1 (i₂ - i₁)) (i₂ - i₁) := by
            simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le _) (by omega)
          have cyc : Walk E V (f 0 (i₂ + 1)) (f 0 (i₂ + 1))
              (((m - 1 - (i₂ + 1) + 1) + (k - 1 + 1)) + (i₂ - i₁ + 1)) :=
            ((w1.snoc (O.f_mem_V d (by omega)) hex_0).append
              (w2.snoc (O.f_mem_V 1 (by omega)) hret_1)).append
              (w3.snoc (O.f_mem_V 0 hhi2_lt) harc_1)
          exact O.free (f 0 (i₂ + 1)) _ (by omega) (by omega) cyc
        have hi1_0 : i₁ = 0 := by omega
        have hf00 : f 0 0 = f d 0 := hi1_0 ▸ hfi₁
        have hbad : E (f d (r (d - 1) + k - 1)) (f d 0) = true := hf00 ▸ hret_0
        have := ((O.chain d).edge (r (d - 1) + k - 1) (by rw [O.B_card d]; omega)
          0 (by rw [O.B_card d]; omega)).mp hbad
        omega
    -- Now i₂ = m - 1, so f 0 (m - 1) = f d (m - 1 - i₁), and hex_0 pins m - 1 - i₁ = r (d - 1) - 1!
    have hfm1_sh : f 0 (m - 1) = f d (m - 1 - i₁) := by
      have hs := hshift (i₂ - i₁) le_rfl
      rw [Nat.add_sub_cancel' hi₂_ge, hj1_0, Nat.zero_add, show i₂ = m - 1 by omega] at hs
      exact hs
    have harc_ex : E (f d (m - 1 - i₁)) (f d (r (d - 1))) = true := hfm1_sh ▸ hex_0
    have hstep_eq : r (d - 1) = (m - 1 - i₁) + 1 :=
      ((O.chain d).edge (m - 1 - i₁) (by rw [O.B_card d]; omega)
        (r (d - 1)) (by rw [O.B_card d]; omega)).mp harc_ex
    refine ⟨by omega, fun u hu => ?_⟩
    have hs := hshift u (by omega)
    rw [hj1_0, Nat.zero_add, show i₁ = m - r (d - 1) by omega] at hs
    exact hs
  · -- Case +: r (d - 1) + k ≤ jx => f d (m - 1) ∈ B 0 => f 0 0 = f d (r (d - 1) + k)
    left
    have hfdm_B0 : f d (m - 1) ∈ B 0 :=
      O.minimal_d3_suffix_of_ge_r hd3 hmin (by omega) hjx hx0' (m - 1) (by omega) (by omega)
    obtain ⟨i₂, hi₂, hfi₂⟩ := (O.chain 0).index hfdm_B0
    rw [O.B_card 0] at hi₂
    -- Left-extend from i₂ to minimal i₁ with [i₁, i₂] ⊆ B d.
    have exL : ∀ n, n ≤ i₂ → (∀ j, n ≤ j → j ≤ i₂ → f 0 j ∈ B d) →
        ∃ i₁ ≤ i₂, (i₁ = 0 ∨ f 0 (i₁ - 1) ∉ B d) ∧
          ∀ j, i₁ ≤ j → j ≤ i₂ → f 0 j ∈ B d := by
      intro n
      induction n with
      | zero => intro _ hall; exact ⟨0, Nat.zero_le _, Or.inl rfl, hall⟩
      | succ n ih =>
        intro hn hall
        by_cases hprev : f 0 n ∈ B d
        · exact ih (by omega) (fun j hj1 hj2 => by
            by_cases hjn : j = n
            · rw [hjn]; exact hprev
            · exact hall j (by omega) hj2)
        · exact ⟨n + 1, hn, Or.inr (by simpa only [Nat.add_sub_cancel] using hprev), hall⟩
    obtain ⟨i₁, hi₁_le, hLcase, hLmem⟩ := exL i₂ le_rfl (fun j h1 h2 => by
      have : j = i₂ := by omega
      rw [this, hfi₂]; exact O.f_mem d (by omega))
    obtain ⟨j₁, hj₁_end, hshift⟩ := interval_shift_gen O 0 d hi₁_le hi₂ hLmem
    have hj_end : j₁ + (i₂ - i₁) = m - 1 := by
      have hs := hshift (i₂ - i₁) le_rfl
      rw [Nat.add_sub_cancel' hi₁_le] at hs
      exact O.f_inj d hj₁_end (by omega) (hs.symm.trans hfi₂)
    -- Show i₁ = 0: otherwise left-boundary 6-piece cycle gives j₁ ≤ i₁ ⇒ i₂ = m - 1 ⇒ f 0 (m - 1) = f d (m - 1), impossible!
    have hi1_0 : i₁ = 0 := by
      rcases hLcase with hL0 | hLout
      · exact hL0
      · by_contra hi1_ne
        have hi1_pos : 0 < i₁ := by omega
        have hy_not : ∀ s, 1 ≤ s → s ≤ d → f 0 (i₁ - 1) ∉ B s := by
          intro s hs1 hsd
          by_cases hsd' : s = d
          · rw [hsd']; exact hLout
          · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 (by omega))
        have harc_d : E (f 0 (i₁ - 1)) (f d j₁) = true := by
          have hs := hshift 0 (Nat.zero_le _)
          simp only [Nat.add_zero] at hs
          rw [← hs]
          exact ((O.chain 0).edge (i₁ - 1) (by rw [O.B_card 0]; omega) i₁ (by rw [O.B_card 0]; omega)).mpr (by omega)
        have harc_1 : E (f 0 (i₁ - 1)) (f 1 j₁) = true :=
          (twin_range O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d) hy_not j₁ (by omega)).2.trans harc_d
        have hj1_le : j₁ ≤ i₁ := by
          by_contra! hgt
          have w1 : Walk E V (f 0 0) (f 0 (i₁ - 1)) (i₁ - 1) := by
            simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le _) (by omega)
          have w2 : Walk E V (f 1 j₁) (f 1 (m - 1)) (m - 1 - j₁) :=
            O.block_walk 1 (by omega) (by omega)
          have w3 : Walk E V (f d (r (d - 1))) (f d (r (d - 1) + k - 1)) (k - 1) := by
            simpa only [show r (d - 1) + k - 1 - r (d - 1) = k - 1 by omega] using
              O.block_walk d (a := r (d - 1)) (b := r (d - 1) + k - 1) (by omega) (by omega)
          have cyc : Walk E V (f 0 0) (f 0 0)
              (((i₁ - 1 + 1) + (m - 1 - j₁ + 1)) + (k - 1 + 1)) :=
            ((w1.snoc (O.f_mem_V 1 (by omega)) harc_1).append
              (w2.snoc (O.f_mem_V d (by omega)) hex_1)).append
              (w3.snoc (O.f_mem_V 0 (by omega)) hret_0)
          exact O.free (f 0 0) _ (by omega) (by omega) cyc
        have hi2_m1 : i₂ = m - 1 := by omega
        have hfm1_eq : f 0 (m - 1) = f d (m - 1) := hi2_m1 ▸ hfi₂
        have hbad : E (f d (m - 1)) (f d (r (d - 1))) = true := hfm1_eq ▸ hex_0
        have := ((O.chain d).edge (m - 1) (by rw [O.B_card d]; omega)
          (r (d - 1)) (by rw [O.B_card d]; omega)).mp hbad
        omega
    -- Now i₁ = 0, so f 0 0 = f d j₁, and hret_0 pins j₁ = r (d - 1) + k!
    have hf00_sh : f 0 0 = f d j₁ := by
      have hs := hshift 0 (Nat.zero_le _)
      simpa only [hi1_0, Nat.add_zero] using hs
    have harc_ret : E (f d (r (d - 1) + k - 1)) (f d j₁) = true := hf00_sh ▸ hret_0
    have hj1_eq : j₁ = r (d - 1) + k := by
      have := ((O.chain d).edge (r (d - 1) + k - 1) (by rw [O.B_card d]; omega)
        j₁ (by rw [O.B_card d]; omega)).mp harc_ret
      omega
    refine ⟨by omega, fun u hu => ?_⟩
    have hs := hshift u (by omega)
    rw [hi1_0, Nat.zero_add, hj1_eq] at hs
    exact hs

/-- **HEADLINE THEOREM 2 (Large-`k` Minimal Return `d ≥ 3` Collapse):**
Whenever `m < 2 * k` (`q + 1 < 3 * k`, covering `(m, k) = (3, 2)` at `q = 4`, `(4, 3)` at `q = 6`,
and the entire upper third of `k`!), any global minimal return `d ≥ 3` MUST be an equal-block
return `B d = B 0` (forcing `¬ Even q`!). -/
theorem minimal_d3_eq_block_of_large_k (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d) (hlarge : m < 2 * k)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hne : (B 0 ∩ B d).Nonempty) : B d = B 0 := by
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hr0b := O.r_bound 0
  have hrdb := O.r_bound (d - 1)
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  by_contra hneq
  obtain ⟨_, hcase⟩ := O.minimal_d3_proper_overlap_endpoints hd3 hmin hne hneq
  rcases hcase with ⟨hrd_lt, hplus⟩ | ⟨hrd_pos, hminus⟩
  · -- Case +: f 0 u = f d (r (d - 1) + k + u) for u < m - (r (d - 1) + k).
    let i₂ := m - 1 - (r (d - 1) + k)
    have h00 : f 0 0 = f d (r (d - 1) + k) := by
      simpa only [Nat.add_zero] using hplus 0 (by omega)
    have hi2_eq : f 0 i₂ = f d (m - 1) := by
      have h := hplus i₂ (by omega)
      simpa only [show r (d - 1) + k + i₂ = m - 1 by omega] using h
    -- y' = f 0 (i₂ + 1) ∉ B d (automatic from Chain E (B d)!).
    have hy_notd : f 0 (i₂ + 1) ∉ B d := by
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
      rw [O.B_card d] at hj
      have harc : E (f d (m - 1)) (f d j) = true := by
        rw [hfj, ← hi2_eq]
        exact ((O.chain 0).edge i₂ (by rw [O.B_card 0]; omega) (i₂ + 1) (by rw [O.B_card 0]; omega)).mpr rfl
      have := ((O.chain d).edge (m - 1) (by rw [O.B_card d]; omega) j (by rw [O.B_card d]; exact hj)).mp harc
      omega
    have hy_notdm1 : f 0 (i₂ + 1) ∉ B (d - 1) :=
      disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)) (O.f_mem 0 (by omega))
    have harc_dm1_y : E (f (d - 1) (m - 1)) (f 0 (i₂ + 1)) = true := by
      have hd_arc : E (f d (m - 1)) (f 0 (i₂ + 1)) = true := by
        rw [← hi2_eq]
        exact ((O.chain 0).edge i₂ (by rw [O.B_card 0]; omega) (i₂ + 1) (by rw [O.B_card 0]; omega)).mpr rfl
      exact (twin_range O (O.f_mem_V 0 (by omega)) (by omega : d - 1 ≤ d)
        (fun s hs1 hs2 => by
          by_cases hsd : s = d
          · rw [hsd]; exact hy_notd
          · rw [show s = d - 1 by omega]; exact hy_notdm1) (m - 1) (by omega)).1.trans hd_arc
    -- x = f 1 (r 0 + k - 1) → f 0 0 = f d (r (d - 1) + k) transfers to f 0 (r 0 + k - 1) → f (d - 1) (r (d - 1) + k).
    have hx_not : ∀ s, d - 1 ≤ s → s ≤ d → f 1 (r 0 + k - 1) ∉ B s := fun s hs1 hs2 =>
      disjoint_left.mp (hdisj_lt 1 s (by omega) (by omega)) (O.f_mem 1 (by omega))
    have harc_1_dm1 : E (f 1 (r 0 + k - 1)) (f (d - 1) (r (d - 1) + k)) = true :=
      (twin_range O (O.f_mem_V 1 (by omega)) (by omega : d - 1 ≤ d) hx_not
        (r (d - 1) + k) hrd_lt).2.trans (h00 ▸ O.bridge_in 0)
    have hdm1_not0 : f (d - 1) (r (d - 1) + k) ∉ B 0 :=
      disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) hrd_lt)
    have hdm1_not1 : f (d - 1) (r (d - 1) + k) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) hrd_lt)
    have harc_0_dm1 : E (f 0 (r 0 + k - 1)) (f (d - 1) (r (d - 1) + k)) = true :=
      (O.twin 0 _ (O.f_mem_V (d - 1) hrd_lt) hdm1_not0 hdm1_not1 (r 0 + k - 1) (by omega)).1.trans harc_1_dm1
    -- Since m < 2 * k, i₂ + 1 = m - r (d - 1) - k ≤ r 0 + k - 1! 4-piece closed walk of length r 0 + k ≤ q!
    have w1 : Walk E V (f (d - 1) (r (d - 1) + k)) (f (d - 1) (m - 1)) (m - 1 - (r (d - 1) + k)) :=
      O.block_walk (d - 1) (by omega) (by omega)
    have w2 : Walk E V (f 0 (i₂ + 1)) (f 0 (r 0 + k - 1)) (r 0 + k - 1 - (i₂ + 1)) :=
      O.block_walk 0 (by omega) (by omega)
    have cyc : Walk E V (f (d - 1) (r (d - 1) + k)) (f (d - 1) (r (d - 1) + k))
        ((m - 1 - (r (d - 1) + k) + 1) + (r 0 + k - 1 - (i₂ + 1) + 1)) :=
      (w1.snoc (O.f_mem_V 0 (by omega)) harc_dm1_y).append
        (w2.snoc (O.f_mem_V (d - 1) hrd_lt) harc_0_dm1)
    exact O.free (f (d - 1) (r (d - 1) + k)) _ (by omega) (by omega) cyc
  · -- Case -: f 0 (m - r (d - 1) + u) = f d u for u < r (d - 1).
    let i₁ := m - r (d - 1)
    have hi1_eq : f 0 i₁ = f d 0 := by simpa only [Nat.add_zero] using hminus 0 (by omega)
    have hfm1_eq : f 0 (m - 1) = f d (r (d - 1) - 1) := by
      have h := hminus (r (d - 1) - 1) (by omega)
      simpa only [show m - r (d - 1) + (r (d - 1) - 1) = m - 1 by omega] using h
    -- y = f 0 (i₁ - 1) ∉ B d (automatic from Chain E (B d)!).
    have hy_notd : f 0 (i₁ - 1) ∉ B d := by
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
      rw [O.B_card d] at hj
      have harc : E (f d j) (f d 0) = true := by
        rw [hfj, ← hi1_eq]
        exact ((O.chain 0).edge (i₁ - 1) (by rw [O.B_card 0]; omega) i₁ (by rw [O.B_card 0]; omega)).mpr (by omega)
      have := ((O.chain d).edge j (by rw [O.B_card d]; exact hj) 0 (by rw [O.B_card d]; omega)).mp harc
      omega
    have hy_notdm1 : f 0 (i₁ - 1) ∉ B (d - 1) :=
      disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)) (O.f_mem 0 (by omega))
    have harc_y_dm1 : E (f 0 (i₁ - 1)) (f (d - 1) 0) = true := by
      have hd_arc : E (f 0 (i₁ - 1)) (f d 0) = true := by
        rw [← hi1_eq]
        exact ((O.chain 0).edge (i₁ - 1) (by rw [O.B_card 0]; omega) i₁ (by rw [O.B_card 0]; omega)).mpr (by omega)
      exact (twin_range O (O.f_mem_V 0 (by omega)) (by omega : d - 1 ≤ d)
        (fun s hs1 hs2 => by
          by_cases hsd : s = d
          · rw [hsd]; exact hy_notd
          · rw [show s = d - 1 by omega]; exact hy_notdm1) 0 (by omega)).2.trans hd_arc
    -- x' = f 1 (r 0) transfers f 0 (m - 1) = f d (r (d - 1) - 1) → f 1 (r 0) to f (d - 1) (r (d - 1) - 1) → f 0 (r 0).
    have hx_not : ∀ s, d - 1 ≤ s → s ≤ d → f 1 (r 0) ∉ B s := fun s hs1 hs2 =>
      disjoint_left.mp (hdisj_lt 1 s (by omega) (by omega)) (O.f_mem 1 (by omega))
    have harc_dm1_1 : E (f (d - 1) (r (d - 1) - 1)) (f 1 (r 0)) = true :=
      (twin_range O (O.f_mem_V 1 (by omega)) (by omega : d - 1 ≤ d) hx_not
        (r (d - 1) - 1) (by omega)).1.trans (hfm1_eq ▸ O.bridge_out 0)
    have hdm1_not0 : f (d - 1) (r (d - 1) - 1) ∉ B 0 :=
      disjoint_left.mp (hdisj_lt 0 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
    have hdm1_not1 : f (d - 1) (r (d - 1) - 1) ∉ B 1 :=
      disjoint_left.mp (hdisj_lt 1 (d - 1) (by omega) (by omega)).symm (O.f_mem (d - 1) (by omega))
    have harc_dm1_0 : E (f (d - 1) (r (d - 1) - 1)) (f 0 (r 0)) = true :=
      (O.twin 0 _ (O.f_mem_V (d - 1) (by omega)) hdm1_not0 hdm1_not1 (r 0) (by omega)).2.trans harc_dm1_1
    -- Since m < 2 * k, r 0 ≤ m - 1 - r (d - 1) = i₁ - 1! 4-piece closed walk of length m - r 0 ≤ q!
    have w1 : Walk E V (f (d - 1) 0) (f (d - 1) (r (d - 1) - 1)) (r (d - 1) - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk (d - 1) (Nat.zero_le _) (by omega)
    have w2 : Walk E V (f 0 (r 0)) (f 0 (i₁ - 1)) (i₁ - 1 - r 0) :=
      O.block_walk 0 (by omega) (by omega)
    have cyc : Walk E V (f (d - 1) 0) (f (d - 1) 0)
        ((r (d - 1) - 1 + 1) + (i₁ - 1 - r 0 + 1)) :=
      (w1.snoc (O.f_mem_V 0 (by omega)) harc_dm1_0).append
        (w2.snoc (O.f_mem_V (d - 1) (by omega)) harc_y_dm1)
    exact O.free (f (d - 1) 0) _ (by omega) (by omega) cyc

/-- **HEADLINE THEOREM 3 (Even-`q` Kill for Large `k` with Step-2 Disjointness, ALL `P ≥ 3`):**
Whenever `m < 2 * k` and step-2 blocks are disjoint (`∀ t, Disjoint (B t) (B (t + 2))`),
no `IsoOrbit` can exist at ANY even `q` (regardless of `P` and without global pairwise disjointness!). -/
theorem even_q_false_of_disjoint_step_two_large_k (O : IsoOrbit q P m k E V C B I f r)
    (hlarge : m < 2 * k) (hstep2 : ∀ t, Disjoint (B t) (B (t + 2))) : ¬ Even q := by
  classical
  have hP3 := O.period_ge_three
  have hm := O.hm_pos
  -- Existence of a positive return distance (d = P works since B P = B 0).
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
  have hd3 : 3 ≤ d := by
    by_contra hlt
    have h12 : d = 1 ∨ d = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1] at ht₀
      obtain ⟨x, hx⟩ := ht₀
      exact disjoint_left.mp (O.disjoint_adj t₀) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · rw [h2] at ht₀
      obtain ⟨x, hx⟩ := ht₀
      exact disjoint_left.mp (hstep2 t₀) (mem_inter.mp hx).1 (mem_inter.mp hx).2
  -- Shift the orbit by t₀ so (B' 0 ∩ B' d).Nonempty and global minimality holds!
  let O' := shiftBy O t₀
  have hmin' : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t₀)) (B (s + Δ + t₀)) := by
    intro s Δ hΔ1 hΔd
    simpa only [show s + Δ + t₀ = (s + t₀) + Δ by omega] using hmin (s + t₀) Δ hΔ1 hΔd
  have hne' : (B (0 + t₀) ∩ B (d + t₀)).Nonempty := by
    simpa only [Nat.zero_add, Nat.add_comm d t₀] using ht₀
  have hBd_eq : B (d + t₀) = B (0 + t₀) := O'.minimal_d3_eq_block_of_large_k hd3 hlarge hmin' hne'
  have hdisj_d : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B (s + t₀)) (B (t + t₀)) := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · simpa only [show s + (t - s) + t₀ = t + t₀ by omega] using hmin' s (t - s) (by omega) (by omega)
    · have h := hmin' t (s - t) (by omega) (by omega)
      rw [show t + (s - t) + t₀ = s + t₀ by omega] at h
      exact h.symm
  exact (O'.minimal_return_eq_even_q_false hd3 hBd_eq hdisj_d).2

/-! ### 3. Universal Symmetrized Unit-Shift Uniform-Module Theorem (`k = 1` Rolling Elimination) -/

/-- Symmetrized one-step twin-shift relation on an `IsoOrbit`. -/
def SymTwinShift (O : IsoOrbit q P m k E V C B I f r) (x y : ℕ) : Prop :=
  O.TwinShift x y ∨ O.TwinShift y x

/-- Any `SymTwinShift`-connected set `M ⊆ V` containing every block `B t` is a uniform module in `V`. -/
theorem uniform_of_sym_shift_connected (O : IsoOrbit q P m k E V C B I f r)
    {M : Finset ℕ} (hBM : ∀ t, B t ⊆ M)
    (hconn : ∀ u ∈ M, ∀ v ∈ M, Relation.ReflTransGen O.SymTwinShift u v) :
    ∀ w ∈ V \ M, ∀ u ∈ M, ∀ v ∈ M, E w u = E w v ∧ E u w = E v w := by
  intro w hw u hu v hv
  have hwV : w ∈ V := (mem_sdiff.mp hw).1
  have hwNotM : w ∉ M := (mem_sdiff.mp hw).2
  have hstep : ∀ a b, O.SymTwinShift a b → E w a = E w b ∧ E a w = E b w := by
    rintro a b (⟨t, i, hi, rfl, rfl⟩ | ⟨t, i, hi, rfl, rfl⟩)
    · have ht := O.twin t w hwV (fun h => hwNotM (hBM t h)) (fun h => hwNotM (hBM (t + 1) h)) i hi
      exact ⟨ht.2, ht.1⟩
    · have ht := O.twin t w hwV (fun h => hwNotM (hBM t h)) (fun h => hwNotM (hBM (t + 1) h)) i hi
      exact ⟨ht.2.symm, ht.1.symm⟩
  have hpath := hconn u hu v hv
  clear hu hv
  induction hpath with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hbc ih =>
    have h2 := hstep _ _ hbc
    exact ⟨ih.1.trans h2.1, ih.2.trans h2.2⟩

private lemma symTwinShift_symm (O : IsoOrbit q P m k E V C B I f r) {x y : ℕ}
    (h : Relation.ReflTransGen O.SymTwinShift x y) : Relation.ReflTransGen O.SymTwinShift y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    have hcb : O.SymTwinShift _ _ := hbc.elim Or.inr Or.inl
    exact Relation.ReflTransGen.head hcb ih

private lemma symTwinShift_block_step (O : IsoOrbit q P m k E V C B I f r) {i : ℕ} (hi : i < m) :
    ∀ t, Relation.ReflTransGen O.SymTwinShift (f 0 i) (f t i) := by
  intro t
  induction t with
  | zero => exact .refl
  | succ t ih => exact ih.tail (Or.inl ⟨t, i, hi, rfl, rfl⟩)

/-- **HEADLINE THEOREM 4 (Universal Unit-Shift Uniform-Module Theorem):**
Whenever a single return pair `(B 0, B d)` shifts indices by `±1`
(`∀ i < m - 1, f 0 i = f d (i + 1)` OR `∀ i < m - 1, f 0 (i + 1) = f d i`),
the entire orbit union `M := (range P).biUnion B` is automatically a **uniform module** in `V`! -/
theorem uniform_of_unit_shift (O : IsoOrbit q P m k E V C B I f r) (d : ℕ)
    (hshift : (∀ i < m - 1, f 0 i = f d (i + 1)) ∨ (∀ i < m - 1, f 0 (i + 1) = f d i)) :
    let M := (range P).biUnion B
    ∀ w ∈ V \ M, ∀ u ∈ M, ∀ v ∈ M, E w u = E w v ∧ E u w = E v w := by
  intro M
  have hP_pos := O.hP_pos
  have hB_mod : ∀ t, B (t % P) = B t := by
    intro t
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
  have hBM : ∀ t, B t ⊆ M := by
    intro t x hx
    refine mem_biUnion.mpr ⟨t % P, mem_range.mpr (Nat.mod_lt t hP_pos), ?_⟩
    rwa [hB_mod t]
  -- Step 1: f 0 0 is SymTwinShift-connected to f 0 i for every i < m.
  have hstep_idx : ∀ i < m - 1, Relation.ReflTransGen O.SymTwinShift (f 0 i) (f 0 (i + 1)) := by
    intro i hi
    rcases hshift with hplus | hminus
    · rw [hplus i hi]
      exact O.symTwinShift_symm (O.symTwinShift_block_step (by omega) d)
    · have h1 := O.symTwinShift_block_step (by omega : i < m) d
      rw [← hminus i hi] at h1
      exact h1
  have hzero_to_i : ∀ i < m, Relation.ReflTransGen O.SymTwinShift (f 0 0) (f 0 i) := by
    intro i
    induction i with
    | zero => intro _; exact .refl
    | succ i ih => intro hi; exact (ih (by omega)).trans (hstep_idx i (by omega))
  -- Step 2: Every u ∈ M is SymTwinShift-connected to f 0 0.
  have hzero_to_M : ∀ u ∈ M, Relation.ReflTransGen O.SymTwinShift (f 0 0) u := by
    intro u hu
    obtain ⟨t, _, hut⟩ := mem_biUnion.mp hu
    obtain ⟨i, hi, rfl⟩ := (O.chain t).index hut
    rw [O.B_card t] at hi
    exact (hzero_to_i i hi).trans (O.symTwinShift_block_step hi t)
  exact O.uniform_of_sym_shift_connected hBM (fun u hu v hv =>
    (O.symTwinShift_symm (hzero_to_M u hu)).trans (hzero_to_M v hv))

/-- Immediate `SmallRow` corollary: any unit-shift `IsoOrbit` whose orbit union `M = (range P).biUnion B`
is proper (`M ≠ V`) and has `2 ≤ M.card` (automatic whenever `2 ≤ m`!) immediately forces `SmallRow q E V`! -/
theorem smallRow_of_unit_shift_proper (O : IsoOrbit q P m k E V C B I f r)
    (small : WeightedSD.SmallerSmallRow q V.card) (hm2 : 2 ≤ m) (d : ℕ)
    (hshift : (∀ i < m - 1, f 0 i = f d (i + 1)) ∨ (∀ i < m - 1, f 0 (i + 1) = f d i))
    (hproper : (range P).biUnion B ≠ V) :
    WeightedSD.SmallRow q E V := by
  have hP_pos := O.hP_pos
  have hMV : (range P).biUnion B ⊆ V := by
    intro x hx
    obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx
    exact O.B_sub_V t hxt
  have hM2 : 2 ≤ ((range P).biUnion B).card := by
    have hsub : B 0 ⊆ (range P).biUnion B := fun x hx =>
      mem_biUnion.mpr ⟨0, mem_range.mpr hP_pos, hx⟩
    have := card_le_card hsub
    rw [O.B_card 0] at this
    omega
  exact smallRow_of_proper_uniform_module (by have := O.hq; omega) O.free small hMV hM2 hproper
    (O.uniform_of_unit_shift d hshift)

/-- At `k = 1` (`m = q ≥ 2`) with `¬ SmallRow q E V` and global minimal return `d ≥ 3` having
`r (d - 1) = 0 ∨ r (d - 1) = m - 1`: either `B d = B 0` (forcing `¬ Even q`!) OR the orbit union
covers ALL of `V` (`(range P).biUnion B = V`). -/
theorem minimal_d3_k_eq_one_full_or_even_q_false (O : IsoOrbit q P m 1 E V C B I f r)
    (small : WeightedSD.SmallerSmallRow q V.card) (hnotSmall : ¬ WeightedSD.SmallRow q E V)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hne : (B 0 ∩ B d).Nonempty) (hr_end : r (d - 1) = 0 ∨ r (d - 1) = m - 1) :
    ¬ Even q ∨ (range P).biUnion B = V := by
  have hq := O.hq
  have hsum := O.hsum
  have hm2 : 2 ≤ m := by omega
  by_cases hBd : B d = B 0
  · left
    have hdisj_d : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B s) (B t) := by
      intro s hs t ht hne_st
      by_cases hlt : s < t
      · simpa only [Nat.add_sub_cancel' hlt.le] using hmin s (t - s) (by omega) (by omega)
      · have h := hmin t (s - t) (by omega) (by omega)
        rw [Nat.add_sub_cancel' (by omega : t ≤ s)] at h
        exact h.symm
    exact (O.minimal_return_eq_even_q_false hd3 hBd hdisj_d).2
  · right
    by_contra hproper
    obtain ⟨_, hcase⟩ := O.minimal_d3_proper_overlap_endpoints hd3 hmin hne hBd
    have hshift : (∀ i < m - 1, f 0 i = f d (i + 1)) ∨ (∀ i < m - 1, f 0 (i + 1) = f d i) := by
      rcases hcase with ⟨hrd_lt, hplus⟩ | ⟨hrd_pos, hminus⟩
      · have hr0 : r (d - 1) = 0 := by rcases hr_end with h | h <;> omega
        left
        intro i hi
        have h := hplus i (by omega)
        simpa only [hr0, Nat.zero_add, show 1 + i = i + 1 by omega] using h
      · have hrm : r (d - 1) = m - 1 := by rcases hr_end with h | h <;> omega
        right
        intro i hi
        have h := hminus i (by omega)
        simpa only [hrm, show m - (m - 1) + i = i + 1 by omega] using h
    exact hnotSmall (O.smallRow_of_unit_shift_proper small hm2 d hshift hproper)

end MinimalReturnAndUnitShift

end LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

namespace LeanCH.BR.Closure.CapstoneAllIsoSatAndEvenQClosure

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation CapstoneIsoOrbitBridge

private lemma iter_mem_periodicPts {α : Type*} (go : α → α) {x : α}
    (hx : x ∈ Function.periodicPts go) (n : ℕ) : go^[n] x ∈ Function.periodicPts go := by
  obtain ⟨k, hk_pos, hkx⟩ := hx
  refine ⟨k, hk_pos, ?_⟩
  change go^[k] (go^[n] x) = go^[n] x
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  exact congrArg (go^[n]) hkx

/-- **HEADLINE THEOREM 1 (100% Unconditional All-`Iso` Saturation in Capstone):**
On EVERY all-`Iso` periodic orbit of `repairGo` (`ALL q ≥ 2`, `ALL P ≥ 3`, `ALL 1 ≤ k ≤ m`,
ZERO pairwise-disjointness assumption!), `BRsub.Sat q E X.V` and `∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v`. -/
theorem capstone_all_iso_saturated {q n m k : ℕ} (X : ShortestCycleWeights.Model q n)
    {F : MarkedCyclePeeling.Family}
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (sat : ∀ a : Function.periodicPts go,
      BRsub.Sat q (FirstPacketBarrier.graph X.D F) (X.V \ RawRepairAlternative.gone a.val))
    (a : Function.periodicPts go)
    {C I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (O : IsoOrbit q (Function.minimalPeriod go a.val) m k (FirstPacketBarrier.graph X.D F) X.V
      C (fun t => RawRepairAlternative.gone (go^[t] a.val)) I f r) :
    let E := FirstPacketBarrier.graph X.D F
    BRsub.Sat q E X.V ∧ ∀ u ∈ X.V, ∀ v ∈ X.V, E u v = X.D u v := by
  intro E
  rcases FlatOrbitSaturation.frontier X (by have := O.hq; omega : 1 ≤ q) go join sat with
    hsat | ⟨u, _, v, _, _, _, halt⟩
  · exact hsat
  · exfalso
    have hEven : Even (Function.minimalPeriod go a.val) := (halt a).1
    have hprev_succ : ∀ t, PairedFamilyLoop.previous (go^[t + 1] a.val) =
        PairedFamilyLoop.current (go^[t] a.val) := by
      intro t
      rw [Function.iterate_succ_apply', join]
    -- Track alternating membership in previous (go^[t] a.val) for any label flipping at every step.
    have hflip : ∀ (w : ℕ),
        (∀ b : Function.periodicPts go,
          w ∈ PairedFamilyLoop.current b.val ↔ w ∉ PairedFamilyLoop.previous b.val) →
        w ∈ PairedFamilyLoop.previous a.val →
        (∀ s, w ∈ RawRepairAlternative.gone (go^[2 * s] a.val)) := by
      intro w hwf hw0
      have hev : ∀ s, w ∈ PairedFamilyLoop.previous (go^[2 * s] a.val) := by
        intro s
        induction s with
        | zero => exact hw0
        | succ s ih =>
          let b0 : Function.periodicPts go := ⟨go^[2 * s] a.val, iter_mem_periodicPts go a.property (2 * s)⟩
          let b1 : Function.periodicPts go := ⟨go^[2 * s + 1] a.val, iter_mem_periodicPts go a.property (2 * s + 1)⟩
          have hnot1 : w ∉ PairedFamilyLoop.previous b1.val := by
            change w ∉ PairedFamilyLoop.previous (go^[2 * s + 1] a.val)
            rw [hprev_succ (2 * s)]
            exact fun h => (hwf b0).mp h ih
          have hin2 : w ∈ PairedFamilyLoop.previous (go^[2 * s + 2] a.val) := by
            rw [show 2 * s + 2 = (2 * s + 1) + 1 by omega, hprev_succ (2 * s + 1)]
            exact (hwf b1).mpr hnot1
          simpa only [show 2 * (s + 1) = 2 * s + 2 by omega] using hin2
      intro s
      let bs : Function.periodicPts go := ⟨go^[2 * s] a.val, iter_mem_periodicPts go a.property (2 * s)⟩
      exact mem_sdiff.mpr ⟨hev s, fun h => (hwf bs).mp h (hev s)⟩
    -- Same for odd steps: starting at t = 1 (i.e. go a.val).
    have hflip_odd : ∀ (w : ℕ),
        (∀ b : Function.periodicPts go,
          w ∈ PairedFamilyLoop.current b.val ↔ w ∉ PairedFamilyLoop.previous b.val) →
        w ∈ PairedFamilyLoop.previous (go a.val) →
        (∀ s, w ∈ RawRepairAlternative.gone (go^[2 * s + 1] a.val)) := by
      intro w hwf hw1
      have hodd : ∀ s, w ∈ PairedFamilyLoop.previous (go^[2 * s + 1] a.val) := by
        intro s
        induction s with
        | zero => simpa only [Nat.mul_zero, Nat.zero_add, Function.iterate_one] using hw1
        | succ s ih =>
          let b1 : Function.periodicPts go := ⟨go^[2 * s + 1] a.val, iter_mem_periodicPts go a.property (2 * s + 1)⟩
          let b2 : Function.periodicPts go := ⟨go^[2 * s + 2] a.val, iter_mem_periodicPts go a.property (2 * s + 2)⟩
          have hnot2 : w ∉ PairedFamilyLoop.previous b2.val := by
            change w ∉ PairedFamilyLoop.previous (go^[2 * s + 2] a.val)
            rw [show 2 * s + 2 = (2 * s + 1) + 1 by omega, hprev_succ (2 * s + 1)]
            exact fun h => (hwf b1).mp h ih
          have hin3 : w ∈ PairedFamilyLoop.previous (go^[2 * s + 3] a.val) := by
            rw [show 2 * s + 3 = (2 * s + 2) + 1 by omega, hprev_succ (2 * s + 2)]
            exact (hwf b2).mpr hnot2
          simpa only [show 2 * (s + 1) + 1 = 2 * s + 3 by omega] using hin3
      intro s
      let bs : Function.periodicPts go := ⟨go^[2 * s + 1] a.val, iter_mem_periodicPts go a.property (2 * s + 1)⟩
      exact mem_sdiff.mpr ⟨hodd s, fun h => (hwf bs).mp h (hodd s)⟩
    have huf : ∀ b : Function.periodicPts go,
        u ∈ PairedFamilyLoop.current b.val ↔ u ∉ PairedFamilyLoop.previous b.val :=
      fun b => (halt b).2.2.1
    have hvf : ∀ b : Function.periodicPts go,
        v ∈ PairedFamilyLoop.current b.val ↔ v ∉ PairedFamilyLoop.previous b.val :=
      fun b => (halt b).2.2.2
    -- Whichever of u, v lies in previous a.val covers all even blocks; the other covers all odd blocks!
    by_cases hu0 : u ∈ PairedFamilyLoop.previous a.val
    · have hv_not0 : v ∉ PairedFamilyLoop.previous a.val := (halt a).2.1.mp hu0
      have hv1 : v ∈ PairedFamilyLoop.previous (go a.val) := by
        rw [join]
        exact (hvf a).mpr hv_not0
      have hueven := hflip u huf hu0
      have hvodd := hflip_odd v hvf hv1
      have hstep2 : ∀ t, (RawRepairAlternative.gone (go^[t] a.val) ∩
          RawRepairAlternative.gone (go^[t + 2] a.val)).Nonempty := by
        intro t
        rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · refine ⟨u, mem_inter.mpr ⟨by simpa only [show s + s = 2 * s by omega] using hueven s, ?_⟩⟩
          simpa only [show s + s + 2 = 2 * (s + 1) by omega] using hueven (s + 1)
        · refine ⟨v, mem_inter.mpr ⟨hvodd s, ?_⟩⟩
          simpa only [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] using hvodd (s + 1)
      exact O.no_alternating_blocks hEven hstep2 hueven
    · have hv0 : v ∈ PairedFamilyLoop.previous a.val := by
        by_contra hnv
        exact hu0 ((halt a).2.1.mpr hnv)
      have hu1 : u ∈ PairedFamilyLoop.previous (go a.val) := by
        rw [join]
        exact (huf a).mpr hu0
      have hveven := hflip v hvf hv0
      have huodd := hflip_odd u huf hu1
      have hstep2 : ∀ t, (RawRepairAlternative.gone (go^[t] a.val) ∩
          RawRepairAlternative.gone (go^[t + 2] a.val)).Nonempty := by
        intro t
        rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · refine ⟨v, mem_inter.mpr ⟨by simpa only [show s + s = 2 * s by omega] using hveven s, ?_⟩⟩
          simpa only [show s + s + 2 = 2 * (s + 1) by omega] using hveven (s + 1)
        · refine ⟨u, mem_inter.mpr ⟨huodd s, ?_⟩⟩
          simpa only [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] using huodd (s + 1)
      exact O.no_alternating_blocks hEven hstep2 hveven

/-! ### 4. `q = 3` `P`-Petal `BRsub.Sat 3` Forced-Arc Consequences (Prong 6B Bridge) -/

/-- On any `q = 3` pairwise-disjoint `P`-petal (`m = 2, k = 2`, `1 ≤ P`, blocks `B t = {f t 0, f t 1}`,
and twin-invariant exterior `W = V \ ⋃ B t`) satisfying `BRsub.Sat 3 E V` (now proved unconditionally
by `capstone_all_iso_saturated`!), every exterior vertex `w ∈ W` outside the corresponding petal
neighborhoods MUST possess explicit 2-step `W`-connectors (`w → U₀`, `V₀ → w`, `U₁ → w`, `w → V₁`). -/
theorem q3_petal_sat_role_forcing {P : ℕ} {E : CH.Digraph} {V W : Finset ℕ}
    {f : ℕ → ℕ → ℕ}
    (hP : 1 ≤ P) (sat : BRsub.Sat 3 E V)
    (hWV : W ⊆ V)
    (hfV : ∀ t < P, f t 0 ∈ V ∧ f t 1 ∈ V)
    (hpart : ∀ v ∈ V, v ∈ W ∨ ∃ t < P, v = f t 0 ∨ v = f t 1)
    (hdisjW : ∀ w ∈ W, ∀ t < P, w ≠ f t 0 ∧ w ≠ f t 1)
    (hno_00 : ∀ s < P, ∀ t < P, E (f s 0) (f t 0) = false)
    (hno_11 : ∀ s < P, ∀ t < P, E (f s 1) (f t 1) = false)
    (htwin : ∀ w ∈ W, ∀ t < P,
      E w (f t 0) = E w (f 0 0) ∧ E (f t 0) w = E (f 0 0) w ∧
      E w (f t 1) = E w (f 0 1) ∧ E (f t 1) w = E (f 0 1) w)
    {w : ℕ} (hw : w ∈ W) :
    (E w (f 0 0) = false → E (f 0 0) w = false → E w (f 0 1) = false →
      ∃ c ∈ W, E w c = true ∧ E c (f 0 0) = true) ∧
    (E w (f 0 0) = false → E (f 0 0) w = false → E (f 0 1) w = false →
      ∃ d ∈ W, E (f 0 0) d = true ∧ E d w = true) ∧
    (E w (f 0 1) = false → E (f 0 1) w = false → E (f 0 0) w = false →
      ∃ d' ∈ W, E (f 0 1) d' = true ∧ E d' w = true) ∧
    (E w (f 0 1) = false → E (f 0 1) w = false → E w (f 0 0) = false →
      ∃ c' ∈ W, E w c' = true ∧ E c' (f 0 1) = true) := by
  have hf00V : f 0 0 ∈ V := (hfV 0 (by omega)).1
  have hf01V : f 0 1 ∈ V := (hfV 0 (by omega)).2
  have hwV : w ∈ V := hWV hw
  have hne0 : w ≠ f 0 0 := (hdisjW w hw 0 (by omega)).1
  have hne1 : w ≠ f 0 1 := (hdisjW w hw 0 (by omega)).2
  -- Helper extracting a 2-step path from BRsub.Sat 3 when both directions are absent and a ≠ b.
  have sat_len2 : ∀ {a b : ℕ}, a ∈ V → b ∈ V → a ≠ b →
      E a b = false → E b a = false → ∃ c ∈ V, E b c = true ∧ E c a = true := by
    intro a b ha hb hne hab hba
    have hball := sat b hb a ha (by simp [hab])
    obtain ⟨_, j, hj, walk⟩ := BRq2.mem_ball.mp hball
    cases walk with
    | refl => exact (hne rfl).elim
    | step hc hbc rest =>
      cases rest with
      | refl => simp [hba] at hbc
      | step _ hca rest2 =>
        cases rest2 with
        | refl => exact ⟨_, hc, hbc, hca⟩
        | step _ _ _ => omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) w → c → f 0 0 with c ∈ W
    intro hwf0 hf0w hwf1
    obtain ⟨c, hcV, hwc, hcf0⟩ := sat_len2 hf00V hwV hne0.symm hf0w hwf0
    rcases hpart c hcV with hcW | ⟨t, ht, rfl | rfl⟩
    · exact ⟨c, hcW, hwc, hcf0⟩
    · rw [hno_00 t ht 0 (by omega)] at hcf0; exact Bool.noConfusion hcf0
    · rw [(htwin w hw t ht).2.2.1, hwf1] at hwc; exact Bool.noConfusion hwc
  · -- (2) f 0 0 → d → w with d ∈ W
    intro hwf0 hf0w hf1w
    obtain ⟨d, hdV, hf0d, hdw⟩ := sat_len2 hwV hf00V hne0 hwf0 hf0w
    rcases hpart d hdV with hdW | ⟨t, ht, rfl | rfl⟩
    · exact ⟨d, hdW, hf0d, hdw⟩
    · rw [hno_00 0 (by omega) t ht] at hf0d; exact Bool.noConfusion hf0d
    · rw [(htwin w hw t ht).2.2.2, hf1w] at hdw; exact Bool.noConfusion hdw
  · -- (3) f 0 1 → d' → w with d' ∈ W
    intro hwf1 hf1w hf0w
    obtain ⟨d, hdV, hf1d, hdw⟩ := sat_len2 hwV hf01V hne1 hwf1 hf1w
    rcases hpart d hdV with hdW | ⟨t, ht, rfl | rfl⟩
    · exact ⟨d, hdW, hf1d, hdw⟩
    · rw [(htwin w hw t ht).2.1, hf0w] at hdw; exact Bool.noConfusion hdw
    · rw [hno_11 0 (by omega) t ht] at hf1d; exact Bool.noConfusion hf1d
  · -- (4) w → c' → f 0 1 with c' ∈ W
    intro hwf1 hf1w hwf0
    obtain ⟨c, hcV, hwc, hcf1⟩ := sat_len2 hf01V hwV hne1.symm hf1w hwf1
    rcases hpart c hcV with hcW | ⟨t, ht, rfl | rfl⟩
    · exact ⟨c, hcW, hwc, hcf1⟩
    · rw [(htwin w hw t ht).1, hwf0] at hwc; exact Bool.noConfusion hwc
    · rw [hno_11 t ht 0 (by omega)] at hcf1; exact Bool.noConfusion hcf1

#print axioms IsoOrbit.step_two_case_plus_pin
#print axioms IsoOrbit.step_two_case_minus_pin
#print axioms IsoOrbit.step_two_r_eq_and_step_three_pin
#print axioms IsoOrbit.step_two_mem_component
#print axioms IsoOrbit.no_both_step_two_middle_offset
#print axioms IsoOrbit.no_alternating_blocks
#print axioms capstone_all_iso_saturated
#print axioms IsoOrbit.minimal_d3_boundary_arcs
#print axioms IsoOrbit.minimal_d3_suffix_of_ge_r
#print axioms IsoOrbit.minimal_d3_prefix_of_le_rk
#print axioms IsoOrbit.minimal_d3_I_inter_eq_block
#print axioms IsoOrbit.minimal_d3_proper_overlap_endpoints
#print axioms IsoOrbit.minimal_d3_eq_block_of_large_k
#print axioms IsoOrbit.even_q_false_of_disjoint_step_two_large_k
#print axioms IsoOrbit.uniform_of_sym_shift_connected
#print axioms IsoOrbit.uniform_of_unit_shift
#print axioms IsoOrbit.smallRow_of_unit_shift_proper
#print axioms IsoOrbit.minimal_d3_k_eq_one_full_or_even_q_false
#print axioms q3_petal_sat_role_forcing

end LeanCH.BR.Closure.CapstoneAllIsoSatAndEvenQClosure
