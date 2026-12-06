import checkpoints.shen_extension.Factor2aUnifiedNativeMerge

/-!
# Shifted-Weight Primal/Dual Squeezes on All `q = 3` Petal Flowers (`P ≥ 3`)

Extends `Factor2aUnifiedNativeMerge` on `BalancedOffsetOrbit 3 P 2 2 0 E V B f` (`q = 3`, ANY
`P ≥ 3` petals, arbitrary exterior `W = Ext V P B`, ZERO `U₁`-flatness, ZERO `Sat`) by shifting
mass between levels `0` and `1` inside `S_bridge = {f 0 0, f 1 1} ⊔ W`, `U₁ = V \ B (P - 1)`,
and `{f 0 1} ⊔ W`:

1. **Shifted `S_bridge` (`petal_q3_shifted_Sbridge_param`, `petal_q3_shifted_Sbridge`,
   `petal_q3_shifted_Sbridge_dual`):**
   - For EVERY `P ≥ 3` and EVERY `0 ≤ t < row_V(f 0 0, w) - mass V w`, shifting
     `δ = 3 a₁ - (P - 1) a₀ - t` from `f 1 1` to `f 0 0` inside `S_bridge = {f 0 0, f 1 1} ⊔ W`
     strictly lifts `f 1 1` and `V₀ \ V₁`, preserves `V₀ ∩ V₁` and `W \ (V₀ ∪ V₁)`, and keeps
     `row_{S_bridge}(f 0 0) > mass V w`, forcing **`V₁ \ V₀ ≠ ∅` UNCONDITIONALLY** (with ZERO
     `U₁` or `Sat`!) and `∃ v ∈ V₁ \ V₀, row_V(v, w) - mass V w ≤ 3 * (3 a₁ - (P - 1) a₀ - t)`!
   - By exact `.reverse`, **`U₀ \ U₁ ≠ ∅` UNCONDITIONALLY** with the dual column cap!
   - On any flat `w` (`row_V(u, w) = mass V w + ε`), this sharpens the surplus cap to
     **`4 * ε ≤ 3 * (3 * a₁ - ((P : ℚ) - 1) * a₀)`**.
2. **Shifted `U₁` (`petal_q3_shifted_U1_param`, `petal_q3_shifted_U1`,
   `petal_q3_flat_three_quarters_cap`):**
   - Shifting `Δ = (3 a₀ - a₁ - (P - 1) t) / (3 P - 7)` from level `1` to level `0` inside
     `U₁ = V \ B (P - 1)` forces `∃ v ∈ V₁ \ V₀, (3 P - 7) * (row_V(v, w) - mass V w) ≤
     3 * (3 a₀ - a₁ - (P - 1) t)`.
   - On any flat `w`, this gives **`(6 * (P : ℚ) - 10) * ε ≤ 3 * (3 * a₀ - a₁)`**.
   - At `P = 3`, combining shifted `S_bridge` (`4 ε ≤ 9 a₁ - 6 a₀`) and shifted `U₁`
     (`8 ε ≤ 9 a₀ - 3 a₁`) proves **`4 * ε ≤ 3 * min(a₀, a₁)`** (`4×` tighter than
     `strict_atom_floor`'s `ε < 3 a_i`!).
3. **Single-Vertex Collapse `{f 0 1} ⊔ W` (`petal_q3_no_V0_only_ratio`,
   `petal_q3_P_ge_7_forces_V0_only_and_U1_only`):**
   - If `V₀ \ V₁ = ∅`, collapsing all `P` petals onto `{f 0 1}` proves
     `((P : ℚ) - 1) * a₁ < (2 * (P : ℚ) - 3) * a₀` (at `P = 3`: `2 a₁ < 3 a₀`!).
   - For **`7 ≤ P`** (i.e. `P ∈ {7, 8, 9}`, since `P ≥ 10` is already impossible), this
     contradicts `(P - 1) a₀ < 3 a₁`, forcing **ALL FOUR** non-uniform exterior roles
     (`V₁ \ V₀`, `U₀ \ U₁`, `V₀ \ V₁`, `U₁ \ U₀`) to be nonempty unconditionally!
-/

set_option autoImplicit false

namespace LeanCH.BR.Closure.PetalShiftedSqueeze

open Finset BRq2 BRq3 BR45 WeightedSD ForwardMerge FlatPeelReach FlatExchangeChain
open Factor2aUnifiedNativeMerge Factor2aUnifiedNativeMerge.BalancedOffsetOrbit

variable {P : ℕ} {E : CH.Digraph} {V : Finset ℕ} {B : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ}

private lemma sum_block_m2 (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f) (t : ℕ) (φ : ℕ → ℚ) :
    ∑ u ∈ B t, φ u = φ (f t 0) + φ (f t 1) := by
  have hc := O.chain t
  have hcard := O.card t
  have hsum : ∑ u ∈ B t, φ u = ∑ i ∈ range 2, φ (f t i) := by
    conv_lhs => rw [← hc.span, hcard]
    exact sum_image (fun i hi j hj heq => hc.injective (hcard.symm ▸ hi) (hcard.symm ▸ hj) heq)
  rw [hsum, sum_range_succ, sum_range_one]

private lemma sum_V_split_m2 (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f) (φ : ℕ → ℚ) :
    ∑ u ∈ V, φ u = (∑ t ∈ range P, (φ (f t 0) + φ (f t 1))) + ∑ u ∈ Ext V P B, φ u := by
  have hcov : Core P B ∪ Ext V P B = V := union_sdiff_of_subset O.core_sub_V
  have hdisj : Disjoint (Core P B) (Ext V P B) := disjoint_sdiff_self_right
  conv_lhs => rw [← hcov]
  rw [sum_union hdisj]
  congr 1
  unfold Core
  rw [sum_biUnion (fun s hs t ht hne => O.disj s (mem_range.mp hs) t (mem_range.mp ht) hne)]
  exact sum_congr rfl fun t _ => sum_block_m2 O t φ

private lemma sym_mass_V_m2 (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f) {w : ℕ → ℚ}
    (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i)) :
    mass V w = (P : ℚ) * (w (f 0 0) + w (f 0 1)) + mass (Ext V P B) w := by
  simp only [mass, sum_V_split_m2 O]
  congr 1
  calc ∑ t ∈ range P, (w (f t 0) + w (f t 1))
      = ∑ _t ∈ range P, (w (f 0 0) + w (f 0 1)) :=
        sum_congr rfl fun t ht => by
          rw [hsym t (mem_range.mp ht) 0 (by decide), hsym t (mem_range.mp ht) 1 (by decide)]
    _ = (P : ℚ) * (w (f 0 0) + w (f 0 1)) := by simp only [sum_const, card_range, nsmul_eq_mul]

private lemma chain_no_self_m2 (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f) (t : ℕ) :
    E (f t 0) (f t 0) = false ∧ E (f t 1) (f t 1) = false ∧
      E (f t 1) (f t 0) = false ∧ E (f t 0) (f t 1) = true := by
  have hc := O.chain t
  have hcard := O.card t
  have h0 : 0 < (B t).card := by omega
  have h1 : 1 < (B t).card := by omega
  refine ⟨Bool.eq_false_iff.mpr fun h => by have := (hc.edge 0 h0 0 h0).mp h; omega,
    Bool.eq_false_iff.mpr fun h => by have := (hc.edge 1 h1 1 h1).mp h; omega,
    Bool.eq_false_iff.mpr fun h => by have := (hc.edge 1 h1 0 h0).mp h; omega,
    (hc.edge 0 h0 1 h1).mpr rfl⟩

private lemma cross_arcs_m2 (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f) (free : QFree E V 3)
    {s t : ℕ} (hs : s < P) (ht : t < P) (hne : s ≠ t) :
    E (f s 0) (f t 0) = false ∧ E (f s 0) (f t 1) = false ∧
      E (f s 1) (f t 0) = true ∧ E (f s 1) (f t 1) = false := by
  have h00 := O.no_cross_arc_prefix free hs ht hne (i := 0) (by decide) (by decide : 0 < 2)
  have h01 := O.no_cross_arc_prefix free hs ht hne (i := 0) (by decide) (by decide : 1 < 2)
  have h10 : E (f s 1) (f t 0) = true := (O.cross_bridges_all hs ht hne).1
  have h11 : E (f s 1) (f t 1) = false := Bool.eq_false_iff.mpr fun harc => by
    have hts : E (f t 1) (f s 0) = true := (O.cross_bridges_all ht hs hne.symm).1
    have hs01 : E (f s 0) (f s 1) = true := (chain_no_self_m2 O s).2.2.2
    exact free (f s 1) 3 (by decide) le_rfl
      (.step (O.f_mem_V t (by decide)) harc
        (.step (O.f_mem_V s (by decide)) hts
          (.step (O.f_mem_V s (by decide)) hs01 (.refl _))))
  exact ⟨h00, h01, h10, h11⟩

private lemma row_V_f0_m2 (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f) (free : QFree E V 3)
    {w : ℕ → ℚ} (t : ℕ) (ht : t < P) :
    WeightedSD.row 3 E V w (f t 0) =
      w (f t 0) + 3 * w (f t 1) + 3 * outW E (Ext V P B) w (f 0 0) := by
  have hP := O.hP
  rw [WeightedSD.row, outW, sum_V_split_m2 O]
  have hcore : ∑ s ∈ range P, ((if E (f t 0) (f s 0) = true then w (f s 0) else 0) +
        (if E (f t 0) (f s 1) = true then w (f s 1) else 0)) = w (f t 1) := by
    rw [← add_sum_erase _ _ (mem_range.mpr ht)]
    have hself := chain_no_self_m2 O t
    have hoth : ∑ s ∈ (range P).erase t, ((if E (f t 0) (f s 0) = true then w (f s 0) else 0) +
          (if E (f t 0) (f s 1) = true then w (f s 1) else 0)) = 0 :=
      sum_eq_zero fun s hs => by
        have hc := cross_arcs_m2 O free ht (mem_range.mp (mem_erase.mp hs).2) (mem_erase.mp hs).1.symm
        simp [hc.1, hc.2.1]
    rw [hoth, add_zero, hself.1, ite_eq_left hself.2.2.2]
    simp
  have hW : ∑ u ∈ Ext V P B, (if E (f t 0) u = true then w u else 0) =
      outW E (Ext V P B) w (f 0 0) := by
    unfold outW
    exact sum_congr rfl fun u hu => by rw [(O.ext_contacts_eq hu (by decide : 0 < 2) t).1]
  rw [hcore, hW]
  norm_num; ring

private lemma row_V_f1_m2 (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f) (free : QFree E V 3)
    {w : ℕ → ℚ} (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i)) (t : ℕ) (ht : t < P) :
    WeightedSD.row 3 E V w (f t 1) =
      w (f 0 1) + 3 * ((P : ℚ) - 1) * w (f 0 0) + 3 * outW E (Ext V P B) w (f 0 1) := by
  have hP := O.hP
  rw [WeightedSD.row, outW, sum_V_split_m2 O, hsym t ht 1 (by decide)]
  have hcore : ∑ s ∈ range P, ((if E (f t 1) (f s 0) = true then w (f s 0) else 0) +
        (if E (f t 1) (f s 1) = true then w (f s 1) else 0)) = ((P : ℚ) - 1) * w (f 0 0) := by
    rw [← add_sum_erase _ _ (mem_range.mpr ht)]
    have hself := chain_no_self_m2 O t
    have hself0 : (if E (f t 1) (f t 0) = true then w (f t 0) else 0) +
        (if E (f t 1) (f t 1) = true then w (f t 1) else 0) = 0 := by
      simp [hself.2.1, hself.2.2.1]
    have hoth : ∑ s ∈ (range P).erase t, ((if E (f t 1) (f s 0) = true then w (f s 0) else 0) +
          (if E (f t 1) (f s 1) = true then w (f s 1) else 0)) =
        ∑ _s ∈ (range P).erase t, w (f 0 0) :=
      sum_congr rfl fun s hs => by
        have hsP := mem_range.mp (mem_erase.mp hs).2
        have hc := cross_arcs_m2 O free ht hsP (mem_erase.mp hs).1.symm
        rw [ite_eq_left hc.2.2.1, hc.2.2.2, hsym s hsP 0 (by decide)]
        simp
    rw [hself0, zero_add, hoth, sum_const, card_erase_of_mem (mem_range.mpr ht), card_range,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
  have hW : ∑ u ∈ Ext V P B, (if E (f t 1) u = true then w u else 0) =
      outW E (Ext V P B) w (f 0 1) := by
    unfold outW
    exact sum_congr rfl fun u hu => by rw [(O.ext_contacts_eq hu (by decide : 1 < 2) t).1]
  rw [hcore, hW]
  norm_num; ring

private lemma row_V_ext_m2 (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    {w : ℕ → ℚ} (hsym : ∀ t < P, ∀ i < 2, w (f t i) = w (f 0 i))
    {u : ℕ} (hu : u ∈ Ext V P B) :
    WeightedSD.row 3 E V w u =
      w u + 3 * (P : ℚ) * (if E u (f 0 0) = true then w (f 0 0) else 0) +
        3 * (P : ℚ) * (if E u (f 0 1) = true then w (f 0 1) else 0) +
        3 * outW E (Ext V P B) w u := by
  rw [WeightedSD.row, outW, sum_V_split_m2 O]
  have hcore : ∑ t ∈ range P, ((if E u (f t 0) = true then w (f t 0) else 0) +
        (if E u (f t 1) = true then w (f t 1) else 0)) =
      (P : ℚ) * ((if E u (f 0 0) = true then w (f 0 0) else 0) +
        (if E u (f 0 1) = true then w (f 0 1) else 0)) := by
    calc ∑ t ∈ range P, ((if E u (f t 0) = true then w (f t 0) else 0) +
            (if E u (f t 1) = true then w (f t 1) else 0))
        = ∑ _t ∈ range P, ((if E u (f 0 0) = true then w (f 0 0) else 0) +
            (if E u (f 0 1) = true then w (f 0 1) else 0)) :=
          sum_congr rfl fun t ht => by
            have ht' := mem_range.mp ht
            rw [(O.ext_contacts_eq hu (by decide : 0 < 2) t).2,
              (O.ext_contacts_eq hu (by decide : 1 < 2) t).2,
              hsym t ht' 0 (by decide), hsym t ht' 1 (by decide)]
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
  rw [hcore]
  change w u + ((3 : ℕ) : ℚ) * ((P : ℚ) * ((if E u (f 0 0) = true then w (f 0 0) else 0) +
      (if E u (f 0 1) = true then w (f 0 1) else 0)) + outW E (Ext V P B) w u) = _
  split_ifs <;> norm_num <;> ring

/-! ### 1. Shifted `S_bridge = {f 0 0, f 1 1} ⊔ W` (All `P ≥ 3` at `q = 3`) -/

/-- **Parametric Shifted `S_bridge` Collapse (All `P ≥ 3` at `q = 3`):**
for ANY `0 ≤ t < row_V(f 0 0, w) - mass V w`, shifting `δ = 3 a₁ - (P - 1) a₀ - t` from
`f 1 1` to `f 0 0` on `S_bridge = {f 0 0, f 1 1} ⊔ W` forces an exterior vertex
`v ∈ V₁ \ V₀` with `row_V(v, w) - mass V w ≤ 3 * (3 a₁ - (P - 1) a₀ - t)`. -/
theorem petal_q3_shifted_Sbridge_param (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} {t : ℚ}
    (hsym : ∀ s < P, ∀ i < 2, w (f s i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u)
    (ht0 : 0 ≤ t) (ht_lt : t < WeightedSD.row 3 E V w (f 0 0) - mass V w) :
    ∃ v ∈ Ext V P B, E v (f 0 1) = true ∧ E v (f 0 0) = false ∧
      WeightedSD.row 3 E V w v - mass V w ≤
        3 * (3 * w (f 0 1) - ((P : ℚ) - 1) * w (f 0 0) - t) := by
  classical
  have hP3 : 3 ≤ P := O.hP
  let W := Ext V P B
  let a₀ := w (f 0 0)
  let a₁ := w (f 0 1)
  have ha₀ : 0 < a₀ := hpos _ (O.f_mem_V 0 (by decide))
  have ha₁ : 0 < a₁ := hpos _ (O.f_mem_V 0 (by decide))
  have hstep := O.petal_step_surplus_cap free small hsym hpos hstrict (r := 0) (by decide)
  have hstep_cap : WeightedSD.row 3 E V w (f 0 0) - mass V w ≤ 3 * a₁ - ((P : ℚ) - 1) * a₀ := by
    simpa [a₀, a₁] using hstep.1
  let δ : ℚ := 3 * a₁ - ((P : ℚ) - 1) * a₀ - t
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [ht_lt, hstep_cap]
  have hne01 : f 0 0 ≠ f 1 1 := fun heq =>
    disjoint_left.mp (O.disj 0 (by omega) 1 (by omega) (by decide))
      (O.f_mem 0 (by decide)) (heq ▸ O.f_mem 1 (by decide))
  have hf0_notW : f 0 0 ∉ W := fun h =>
    disjoint_left.mp (disjoint_sdiff_self_right : Disjoint (Core P B) W) (O.f_mem_core (by omega) (by decide)) h
  have hf1_notW : f 1 1 ∉ W := fun h =>
    disjoint_left.mp (disjoint_sdiff_self_right : Disjoint (Core P B) W) (O.f_mem_core (by omega) (by decide)) h
  let S : Finset ℕ := insert (f 0 0) (insert (f 1 1) W)
  have hS_sub : S ⊆ V := insert_subset (O.f_mem_V 0 (by decide)) (insert_subset (O.f_mem_V 1 (by decide)) sdiff_subset)
  have hS_lt : S.card < V.card := by
    have hf2_notS : f 2 0 ∉ S := by
      intro hmem
      rcases mem_insert.mp hmem with h0 | hrest
      · exact disjoint_left.mp (O.disj 2 (by omega) 0 (by omega) (by decide))
          (O.f_mem 2 (by decide)) (h0 ▸ O.f_mem 0 (by decide))
      · rcases mem_insert.mp hrest with h1 | hW
        · exact disjoint_left.mp (O.disj 2 (by omega) 1 (by omega) (by decide))
            (O.f_mem 2 (by decide)) (h1 ▸ O.f_mem 1 (by decide))
        · exact disjoint_left.mp (disjoint_sdiff_self_right : Disjoint (Core P B) W)
            (O.f_mem_core (by omega) (by decide)) hW
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, fun heq =>
      hf2_notS (heq ▸ O.f_mem_V 2 (by decide))⟩)
  have hS_live : S.Nonempty := ⟨f 0 0, mem_insert_self _ _⟩
  let w' : ℕ → ℚ := fun u =>
    if u = f 0 0 then (P : ℚ) * a₀ + δ
    else if u = f 1 1 then (P : ℚ) * a₁ - δ
    else w u
  have hP3q : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP3
  have hw'0 : w' (f 0 0) = a₀ + 3 * a₁ - t := by
    simp only [w', ↓reduceIte, δ]; ring
  have hw'1 : w' (f 1 1) = ((P : ℚ) - 3) * a₁ + ((P : ℚ) - 1) * a₀ + t := by
    simp only [w', ite_eq_right hne01.symm, ↓reduceIte, δ]; ring
  have hw'_W : ∀ u ∈ W, w' u = w u := fun u hu => by
    have h0 : u ≠ f 0 0 := fun heq => hf0_notW (heq ▸ hu)
    have h1 : u ≠ f 1 1 := fun heq => hf1_notW (heq ▸ hu)
    simp only [w', ite_eq_right h0, ite_eq_right h1]
  have hw'_nn : ∀ u ∈ S, 0 ≤ w' u := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hrest
    · have : 0 < (P : ℚ) * a₀ := mul_pos (by linarith only [hP3q]) ha₀
      simp only [w', ↓reduceIte]; linarith only [this, hδ_pos]
    · rcases mem_insert.mp hrest with rfl | huW
      · rw [hw'1]
        have h1 : 0 ≤ ((P : ℚ) - 3) * a₁ := mul_nonneg (by linarith only [hP3q]) ha₁.le
        have h2 : 0 < ((P : ℚ) - 1) * a₀ := mul_pos (by linarith only [hP3q]) ha₀
        linarith only [h1, h2, ht0]
      · rw [hw'_W u huW]; exact (hpos u (sdiff_subset huW)).le
  have hsum_S : ∀ φ : ℕ → ℚ, ∑ u ∈ S, φ u = φ (f 0 0) + φ (f 1 1) + ∑ u ∈ W, φ u := by
    intro φ
    have hnot : f 0 0 ∉ insert (f 1 1) W := fun h => (mem_insert.mp h).elim hne01 hf0_notW
    rw [sum_insert hnot, sum_insert hf1_notW]; ring
  have hmass_eq : mass S w' = mass V w := by
    rw [mass, hsum_S, sym_mass_V_m2 O hsym, mass]
    have hWsum : ∑ u ∈ W, w' u = ∑ u ∈ W, w u := sum_congr rfl fun u hu => hw'_W u hu
    rw [hWsum, hw'0, hw'1]; dsimp only [W, a₀, a₁]; ring
  obtain ⟨v, hvS, hvlow⟩ := small E S hS_lt (free.mono_set hS_sub) w' hw'_nn hS_live
  rw [hmass_eq] at hvlow
  -- Show v ≠ f 0 0:
  have hnot_f0 : v ≠ f 0 0 := by
    intro hv0; subst hv0
    have hrow0 : WeightedSD.row 3 E S w' (f 0 0) = WeightedSD.row 3 E V w (f 0 0) - t := by
      rw [WeightedSD.row, outW, hsum_S, row_V_f0_m2 O free 0 (by omega)]
      have h00 := (chain_no_self_m2 O 0).1
      have h01 := (cross_arcs_m2 O free (by omega : 0 < P) (by omega : 1 < P) (by decide)).2.1
      have hW : ∑ u ∈ W, (if E (f 0 0) u = true then w' u else 0) = outW E W w (f 0 0) :=
        sum_congr rfl fun u hu => by rw [hw'_W u hu]
      rw [h00, h01, hW, hw'0]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      dsimp only [W, a₀, a₁]; norm_num; ring
    linarith only [hvlow, hrow0, ht_lt]
  -- Show v ≠ f 1 1:
  have hnot_f1 : v ≠ f 1 1 := by
    intro hv1; subst hv1
    have hrow1 : WeightedSD.row 3 E S w' (f 1 1) =
        WeightedSD.row 3 E V w (f 1 1) + ((P : ℚ) - 1) * a₁ + 3 * a₀ + 2 * δ := by
      rw [WeightedSD.row, outW, hsum_S, row_V_f1_m2 O free hsym 1 (by omega)]
      have h10 := (cross_arcs_m2 O free (by omega : 1 < P) (by omega : 0 < P) (by decide)).2.2.1
      have h11 := (chain_no_self_m2 O 1).2.1
      have hW : ∑ u ∈ W, (if E (f 1 1) u = true then w' u else 0) = outW E W w (f 0 1) :=
        sum_congr rfl fun u hu => by
          rw [hw'_W u hu, (O.ext_contacts_eq hu (by decide : 1 < 2) 1).1]
      rw [ite_eq_left h10, h11, hW, hw'0, hw'1]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      dsimp only [W, a₀, a₁, δ]; norm_num; ring
    have hstr1 := hstrict (f 1 1) (O.f_mem_V 1 (by decide))
    have hPa1 : 0 < ((P : ℚ) - 1) * a₁ := mul_pos (by linarith only [hP3q]) ha₁
    linarith only [hvlow, hrow1, hstr1, hPa1, ha₀, hδ_pos]
  have hvW : v ∈ W := ((mem_insert.mp hvS).resolve_left hnot_f0 |> mem_insert.mp).resolve_left hnot_f1
  have hrow_v : WeightedSD.row 3 E S w' v =
      w v + 3 * (if E v (f 0 0) = true then (P : ℚ) * a₀ + δ else 0) +
        3 * (if E v (f 0 1) = true then (P : ℚ) * a₁ - δ else 0) +
        3 * outW E W w v := by
    rw [WeightedSD.row, outW, hsum_S, hw'_W v hvW]
    have hW : ∑ u ∈ W, (if E v u = true then w' u else 0) = outW E W w v :=
      sum_congr rfl fun u hu => by rw [hw'_W u hu]
    have h1 : E v (f 1 1) = E v (f 0 1) := (O.ext_contacts_eq hvW (by decide : 1 < 2) 1).2
    have h0' : w' (f 0 0) = (P : ℚ) * a₀ + δ := by simp only [w', ↓reduceIte]
    have h1' : w' (f 1 1) = (P : ℚ) * a₁ - δ := by simp only [w', ite_eq_right hne01.symm, ↓reduceIte]
    rw [hW, h1, h0', h1']
    split_ifs <;> norm_num <;> ring
  have hrow_vV := row_V_ext_m2 O hsym hvW
  have hstr_v := hstrict v (sdiff_subset hvW)
  -- Case split on (E v (f 0 0), E v (f 0 1)): ONLY (false, true) can drop below row_V(v, w)!
  cases h0 : E v (f 0 0) <;> cases h1 : E v (f 0 1)
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hrow_v hrow_vV
    linarith only [hvlow, hrow_v, hrow_vV, hstr_v]
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hrow_v hrow_vV
    refine ⟨v, hvW, h1, h0, ?_⟩
    dsimp only [W, a₀, a₁, δ] at hrow_v hrow_vV ⊢
    linarith only [hvlow, hrow_v, hrow_vV]
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hrow_v hrow_vV
    dsimp only [W, a₀, a₁] at hrow_v hrow_vV
    linarith only [hvlow, hrow_v, hrow_vV, hstr_v, hδ_pos]
  · simp only [h0, h1, ↓reduceIte] at hrow_v hrow_vV
    dsimp only [W, a₀, a₁] at hrow_v hrow_vV
    linarith only [hvlow, hrow_v, hrow_vV, hstr_v]

/-- **Unconditional Shifted `S_bridge` Bound & `V₁ \ V₀ ≠ ∅` (All `P ≥ 3` at `q = 3`):**
ZERO `U₁`-flatness and ZERO `Sat`! -/
theorem petal_q3_shifted_Sbridge (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ}
    (hsym : ∀ s < P, ∀ i < 2, w (f s i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u) :
    ∃ v ∈ Ext V P B, E v (f 0 1) = true ∧ E v (f 0 0) = false ∧
      WeightedSD.row 3 E V w v - mass V w ≤
        3 * (3 * w (f 0 1) - ((P : ℚ) - 1) * w (f 0 0)) := by
  have h := petal_q3_shifted_Sbridge_param O free small hsym hpos hstrict le_rfl
    (sub_pos.mpr (hstrict (f 0 0) (O.f_mem_V 0 (by decide))))
  simpa only [sub_zero] using h

/-- **Dual Unconditional Shifted `S_bridge` Bound & `U₀ \ U₁ ≠ ∅` (All `P ≥ 3` at `q = 3`):**
obtained directly by applying `petal_q3_shifted_Sbridge` to `O.reverse`! -/
theorem petal_q3_shifted_Sbridge_dual (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {p : ℕ → ℚ}
    (hsym : ∀ s < P, ∀ i < 2, p (f s i) = p (f 0 i))
    (hpos : ∀ u ∈ V, 0 < p u)
    (hstrict : ∀ u ∈ V, mass V p < WeightedSD.row 3 (fun u v => E v u) V p u) :
    ∃ u ∈ Ext V P B, E (f 0 0) u = true ∧ E (f 0 1) u = false ∧
      WeightedSD.row 3 (fun u v => E v u) V p u - mass V p ≤
        3 * (3 * p (f 0 0) - ((P : ℚ) - 1) * p (f 0 1)) := by
  have h := petal_q3_shifted_Sbridge O.reverse free.reverse small
    (fun s hs i hi => hsym s hs (2 - 1 - i) (by omega)) hpos hstrict
  simpa using h

/-- **Shifted `S_bridge` Flat Surplus Cap (All `P ≥ 3` at `q = 3`):**
for ANY flat strict row weighting `row_V(u, w) = mass V w + ε`,
`4 * ε ≤ 3 * (3 * w (f 0 1) - ((P : ℚ) - 1) * w (f 0 0))`. -/
theorem petal_q3_flat_Sbridge_cap (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} {ε : ℚ}
    (hsym : ∀ s < P, ∀ i < 2, w (f s i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hε : 0 < ε)
    (hflat : ∀ u ∈ V, WeightedSD.row 3 E V w u = mass V w + ε) :
    4 * ε ≤ 3 * (3 * w (f 0 1) - ((P : ℚ) - 1) * w (f 0 0)) := by
  have hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u := fun u hu => by
    rw [hflat u hu]; linarith only [hε]
  by_contra hgt
  push Not at hgt
  let B0 : ℚ := 3 * w (f 0 1) - ((P : ℚ) - 1) * w (f 0 0)
  let η : ℚ := min (ε / 2) ((4 * ε - 3 * B0) / 4)
  have hη_pos : 0 < η := lt_min (by linarith only [hε]) (by dsimp only [B0]; linarith only [hgt])
  have hη_le1 : η ≤ ε / 2 := min_le_left _ _
  have hη_le2 : η ≤ (4 * ε - 3 * B0) / 4 := min_le_right _ _
  let t : ℚ := ε - η
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hε, hη_le1]
  have ht_lt : t < WeightedSD.row 3 E V w (f 0 0) - mass V w := by
    rw [hflat (f 0 0) (O.f_mem_V 0 (by decide))]; dsimp only [t]; linarith only [hη_pos]
  obtain ⟨v, hvW, _, _, hcap⟩ := petal_q3_shifted_Sbridge_param O free small hsym hpos hstrict ht0 ht_lt
  rw [hflat v (sdiff_subset hvW)] at hcap
  dsimp only [t, B0] at hcap hη_le2
  linarith only [hcap, hη_le2, hη_pos]

/-! ### 2. Shifted `U₁ = V \ B (P - 1)` Collapse (All `P ≥ 3` at `q = 3`) -/

/-- **Parametric Shifted `U₁` Collapse (All `P ≥ 3` at `q = 3`):**
for ANY `0 ≤ t < row_V(f 0 1, w) - mass V w`, shifting
`Δ = (3 a₀ - a₁ - (P - 1) t) / (3 P - 7)` from level `1` to level `0` inside
`U₁ = V \ B (P - 1)` forces an exterior vertex `v ∈ V₁ \ V₀` with
`(3 * (P : ℚ) - 7) * (row_V(v, w) - mass V w) ≤ 3 * (3 a₀ - a₁ - (P - 1) t)`. -/
theorem petal_q3_shifted_U1_param (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} {t : ℚ}
    (hsym : ∀ s < P, ∀ i < 2, w (f s i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u)
    (ht0 : 0 ≤ t) (ht_lt : t < WeightedSD.row 3 E V w (f 0 1) - mass V w) :
    ∃ v ∈ Ext V P B, E v (f 0 1) = true ∧ E v (f 0 0) = false ∧
      (3 * (P : ℚ) - 7) * (WeightedSD.row 3 E V w v - mass V w) ≤
        3 * (3 * w (f 0 0) - w (f 0 1) - ((P : ℚ) - 1) * t) := by
  classical
  have hP3 : 3 ≤ P := O.hP
  have hP3q : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP3
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by linarith only [hP3q]
  have hden_ge2 : (2 : ℚ) ≤ 3 * (P : ℚ) - 7 := by linarith only [hP3q]
  have hden_pos : (0 : ℚ) < 3 * (P : ℚ) - 7 := by linarith only [hden_ge2]
  let W := Ext V P B
  let a₀ := w (f 0 0)
  let a₁ := w (f 0 1)
  have ha₀ : 0 < a₀ := hpos _ (O.f_mem_V 0 (by decide))
  have ha₁ : 0 < a₁ := hpos _ (O.f_mem_V 0 (by decide))
  have hlast := O.petal_last_surplus_cap free small hsym hpos hstrict
  have hstep := O.petal_step_surplus_cap free small hsym hpos hstrict (r := 0) (by decide)
  have hlast_cap : ((P : ℚ) - 1) * (WeightedSD.row 3 E V w (f 0 1) - mass V w) ≤ 3 * a₀ - a₁ := by
    simpa [a₀, a₁] using hlast.1
  have hstep_lt : ((P : ℚ) - 1) * a₀ < 3 * a₁ := by simpa [a₀, a₁] using hstep.2
  let Δ : ℚ := (3 * a₀ - a₁ - ((P : ℚ) - 1) * t) / (3 * (P : ℚ) - 7)
  have hΔ_num_pos : 0 < 3 * a₀ - a₁ - ((P : ℚ) - 1) * t := by
    have hmul : ((P : ℚ) - 1) * t < ((P : ℚ) - 1) * (WeightedSD.row 3 E V w (f 0 1) - mass V w) :=
      mul_lt_mul_of_pos_left ht_lt hPm1_pos
    linarith only [hmul, hlast_cap]
  have hΔ_pos : 0 < Δ := div_pos hΔ_num_pos hden_pos
  have h2Δ_le : 2 * Δ ≤ 3 * a₀ - a₁ := by
    have h1 : 2 * Δ ≤ (3 * (P : ℚ) - 7) * Δ := mul_le_mul_of_nonneg_right hden_ge2 hΔ_pos.le
    have h2 : (3 * (P : ℚ) - 7) * Δ = 3 * a₀ - a₁ - ((P : ℚ) - 1) * t := by
      dsimp only [Δ]; exact mul_div_cancel₀ _ hden_pos.ne'
    have h3 : 0 ≤ ((P : ℚ) - 1) * t := mul_nonneg hPm1_pos.le ht0
    linarith only [h1, h2, h3]
  have hPa1_gt_Δ : Δ < (P : ℚ) * a₁ := by
    have h2a0 : 2 * a₀ < 3 * a₁ := by
      have : 2 * a₀ ≤ ((P : ℚ) - 1) * a₀ := mul_le_mul_of_nonneg_right (by linarith only [hP3q]) ha₀.le
      linarith only [this, hstep_lt]
    have h3a1 : 3 * a₁ ≤ (P : ℚ) * a₁ := mul_le_mul_of_nonneg_right hP3q ha₁.le
    linarith only [h2Δ_le, h2a0, h3a1, ha₁]
  let C' : Finset ℕ := (range (P - 1)).biUnion B
  let U : Finset ℕ := C' ∪ W
  have hC'_sub_C : C' ⊆ Core P B := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨s, mem_range.mpr (by have := mem_range.mp hs; omega), hxs⟩
  have hU_sub : U ⊆ V := union_subset (hC'_sub_C.trans O.core_sub_V) sdiff_subset
  have hdisj_C'W : Disjoint C' W :=
    (disjoint_sdiff_self_right : Disjoint (Core P B) W).mono_left hC'_sub_C
  have hU_lt : U.card < V.card := by
    have hdisj_last : Disjoint U (B (P - 1)) := by
      refine disjoint_union_left.mpr ⟨?_, (disjoint_sdiff_self_right : Disjoint (Core P B) W).symm.mono_right
        (fun x hx => mem_biUnion.mpr ⟨P - 1, mem_range.mpr (by omega), hx⟩)⟩
      refine disjoint_left.mpr fun x hx hlast' => ?_
      obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hx
      have hs' := mem_range.mp hs
      exact disjoint_left.mp (O.disj s (by omega) (P - 1) (by omega) (by omega)) hxs hlast'
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, fun heq =>
      disjoint_left.mp hdisj_last (by rw [heq]; exact O.f_mem_V (P - 1) (by decide : 0 < 2))
        (O.f_mem (P - 1) (by decide : 0 < 2))⟩)
  have hU_live : U.Nonempty := ⟨f 0 0, mem_union_left _ (mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), O.f_mem 0 (by decide)⟩)⟩
  let L0' : Finset ℕ := (range (P - 1)).image (fun s => f s 0)
  let L1' : Finset ℕ := (range (P - 1)).image (fun s => f s 1)
  have hL0'_sub : L0' ⊆ C' := by
    intro x hx; obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨s, hs, O.f_mem s (by decide)⟩
  have hL1'_sub : L1' ⊆ C' := by
    intro x hx; obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨s, hs, O.f_mem s (by decide)⟩
  have hdisj_01 : Disjoint L0' L1' := by
    refine disjoint_left.mpr fun x hx0 hx1 => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx0
    obtain ⟨s', hs', heq⟩ := mem_image.mp hx1
    have hsP : s < P := by have := mem_range.mp hs; omega
    have hs'P : s' < P := by have := mem_range.mp hs'; omega
    by_cases hss : s = s'
    · subst hss
      have := (O.chain s).injective
        (mem_coe.mpr (mem_range.mpr ((O.card s).symm ▸ (by decide : 1 < 2))))
        (mem_coe.mpr (mem_range.mpr ((O.card s).symm ▸ (by decide : 0 < 2)))) heq
      omega
    · exact disjoint_left.mp (O.disj s hsP s' hs'P hss)
        (O.f_mem s (by decide : 0 < 2)) (by rw [← heq]; exact O.f_mem s' (by decide : 1 < 2))
  let x₀ : ℚ := ((P : ℚ) * a₀ + Δ) / ((P : ℚ) - 1)
  let x₁ : ℚ := ((P : ℚ) * a₁ - Δ) / ((P : ℚ) - 1)
  have hx₀_pos : 0 < x₀ := div_pos (by have := mul_pos (by linarith only [hP3q] : (0 : ℚ) < P) ha₀; linarith only [this, hΔ_pos]) hPm1_pos
  have hx₁_pos : 0 < x₁ := div_pos (by linarith only [hPa1_gt_Δ]) hPm1_pos
  let w' : ℕ → ℚ := fun u => if u ∈ L0' then x₀ else if u ∈ L1' then x₁ else w u
  have hw'_f0 : ∀ s < P - 1, w' (f s 0) = x₀ := fun s hs => by
    have hmem : f s 0 ∈ L0' := mem_image.mpr ⟨s, mem_range.mpr hs, rfl⟩
    simp only [w', ite_eq_left hmem]
  have hw'_f1 : ∀ s < P - 1, w' (f s 1) = x₁ := fun s hs => by
    have hmem : f s 1 ∈ L1' := mem_image.mpr ⟨s, mem_range.mpr hs, rfl⟩
    have hnot0 : f s 1 ∉ L0' := disjoint_right.mp hdisj_01 hmem
    simp only [w', ite_eq_right hnot0, ite_eq_left hmem]
  have hw'_W : ∀ u ∈ W, w' u = w u := fun u hu => by
    have hnotC : u ∉ C' := disjoint_right.mp hdisj_C'W hu
    simp only [w', ite_eq_right (fun h => hnotC (hL0'_sub h)), ite_eq_right (fun h => hnotC (hL1'_sub h))]
  have hw'_nn : ∀ u ∈ U, 0 ≤ w' u := fun u hu => by
    dsimp only [w']; split_ifs
    · exact hx₀_pos.le
    · exact hx₁_pos.le
    · exact (hpos u (hU_sub hu)).le
  have hsum_U : ∀ φ : ℕ → ℚ, ∑ u ∈ U, φ u =
      (∑ s ∈ range (P - 1), (φ (f s 0) + φ (f s 1))) + ∑ u ∈ W, φ u := by
    intro φ
    rw [sum_union hdisj_C'W]
    congr 1
    unfold C'
    rw [sum_biUnion (fun s hs s' hs' hne =>
      O.disj s (by have := mem_range.mp hs; omega) s' (by have := mem_range.mp hs'; omega) hne)]
    exact sum_congr rfl fun s _ => sum_block_m2 O s φ
  have hmass_eq : mass U w' = mass V w := by
    rw [mass, hsum_U, sym_mass_V_m2 O hsym, mass]
    have hCsum : ∑ s ∈ range (P - 1), (w' (f s 0) + w' (f s 1)) = (P : ℚ) * (a₀ + a₁) := by
      calc ∑ s ∈ range (P - 1), (w' (f s 0) + w' (f s 1))
          = ∑ _s ∈ range (P - 1), (x₀ + x₁) :=
            sum_congr rfl fun s hs => by rw [hw'_f0 s (mem_range.mp hs), hw'_f1 s (mem_range.mp hs)]
        _ = ((P : ℚ) - 1) * (x₀ + x₁) := by
            simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
        _ = (P : ℚ) * (a₀ + a₁) := by
            dsimp only [x₀, x₁]; field_simp [hPm1_pos.ne']; ring
    have hWsum : ∑ u ∈ W, w' u = ∑ u ∈ W, w u := sum_congr rfl fun u hu => hw'_W u hu
    rw [hCsum, hWsum]
  obtain ⟨v, hvU, hvlow⟩ := small E U hU_lt (free.mono_set hU_sub) w' hw'_nn hU_live
  rw [hmass_eq] at hvlow
  -- Show v ∉ C' (neither f s 0 nor f s 1 can drop to ≤ mass V w!):
  have hnot_C' : v ∉ C' := by
    intro hvC'
    obtain ⟨s, hs, hvs⟩ := mem_biUnion.mp hvC'
    have hs' : s < P - 1 := mem_range.mp hs
    have hsP : s < P := by omega
    obtain ⟨i, hi, rfl⟩ := (O.chain s).index hvs
    rw [O.card s] at hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · -- f s 0: row_U(f s 0, w') = row_V(f s 0, w) + (a₀ + 3 a₁ - 2 Δ) / (P - 1) > mass V w!
      have hrow0 : WeightedSD.row 3 E U w' (f s 0) =
          WeightedSD.row 3 E V w (f s 0) + (a₀ + 3 * a₁ - 2 * Δ) / ((P : ℚ) - 1) := by
        rw [WeightedSD.row, outW, hsum_U, row_V_f0_m2 O free s hsP, hw'_f0 s hs',
          hsym s hsP 0 (by decide), hsym s hsP 1 (by decide)]
        have hcore : ∑ s' ∈ range (P - 1), ((if E (f s 0) (f s' 0) = true then w' (f s' 0) else 0) +
              (if E (f s 0) (f s' 1) = true then w' (f s' 1) else 0)) = x₁ := by
          rw [← add_sum_erase _ _ hs]
          have hself := chain_no_self_m2 O s
          have hoth : ∑ s' ∈ (range (P - 1)).erase s,
                ((if E (f s 0) (f s' 0) = true then w' (f s' 0) else 0) +
                  (if E (f s 0) (f s' 1) = true then w' (f s' 1) else 0)) = 0 :=
            sum_eq_zero fun s' hs'' => by
              have hs'P : s' < P := by have := mem_range.mp (mem_erase.mp hs'').2; omega
              have hc := cross_arcs_m2 O free hsP hs'P (mem_erase.mp hs'').1.symm
              simp [hc.1, hc.2.1]
          rw [hoth, add_zero, hself.1, ite_eq_left hself.2.2.2, hw'_f1 s hs']
          simp
        have hW : ∑ u ∈ W, (if E (f s 0) u = true then w' u else 0) = outW E W w (f 0 0) :=
          sum_congr rfl fun u hu => by rw [hw'_W u hu, (O.ext_contacts_eq hu (by decide : 0 < 2) s).1]
        rw [hcore, hW]
        dsimp only [W, x₀, x₁, a₀, a₁]
        norm_num
        field_simp [hPm1_pos.ne']
        ring
      have hpos_num : 0 < a₀ + 3 * a₁ - 2 * Δ := by
        have h2a0 : 2 * a₀ < 3 * a₁ := by
          have : 2 * a₀ ≤ ((P : ℚ) - 1) * a₀ := mul_le_mul_of_nonneg_right (by linarith only [hP3q]) ha₀.le
          linarith only [this, hstep_lt]
        linarith only [h2Δ_le, h2a0, ha₁]
      have hpos_div : 0 < (a₀ + 3 * a₁ - 2 * Δ) / ((P : ℚ) - 1) := div_pos hpos_num hPm1_pos
      linarith only [hvlow, hrow0, hpos_div, hstrict (f s 0) (O.f_mem_V s (by decide))]
    · -- f s 1: row_U(f s 1, w') = row_V(f s 1, w) - t > mass V w!
      have hrow1 : WeightedSD.row 3 E U w' (f s 1) = WeightedSD.row 3 E V w (f 0 1) - t := by
        rw [WeightedSD.row, outW, hsum_U, row_V_f1_m2 O free hsym 0 (by omega), hw'_f1 s hs']
        have hcore : ∑ s' ∈ range (P - 1), ((if E (f s 1) (f s' 0) = true then w' (f s' 0) else 0) +
              (if E (f s 1) (f s' 1) = true then w' (f s' 1) else 0)) = ((P : ℚ) - 2) * x₀ := by
          rw [← add_sum_erase _ _ hs]
          have hself := chain_no_self_m2 O s
          have hself0 : (if E (f s 1) (f s 0) = true then w' (f s 0) else 0) +
              (if E (f s 1) (f s 1) = true then w' (f s 1) else 0) = 0 := by
            simp [hself.2.1, hself.2.2.1]
          have hoth : ∑ s' ∈ (range (P - 1)).erase s,
                ((if E (f s 1) (f s' 0) = true then w' (f s' 0) else 0) +
                  (if E (f s 1) (f s' 1) = true then w' (f s' 1) else 0)) =
              ∑ _s' ∈ (range (P - 1)).erase s, x₀ :=
            sum_congr rfl fun s' hs'' => by
              have hs'1 : s' < P - 1 := mem_range.mp (mem_erase.mp hs'').2
              have hc := cross_arcs_m2 O free hsP (by omega : s' < P) (mem_erase.mp hs'').1.symm
              rw [ite_eq_left hc.2.2.1, hc.2.2.2, hw'_f0 s' hs'1]
              simp
          rw [hself0, zero_add, hoth, sum_const, card_erase_of_mem hs, card_range, nsmul_eq_mul,
            show P - 1 - 1 = P - 2 by omega, Nat.cast_sub (by omega : 2 ≤ P), Nat.cast_ofNat]
        have hW : ∑ u ∈ W, (if E (f s 1) u = true then w' u else 0) = outW E W w (f 0 1) :=
          sum_congr rfl fun u hu => by rw [hw'_W u hu, (O.ext_contacts_eq hu (by decide : 1 < 2) s).1]
        rw [hcore, hW]
        have hΔmul : (3 * (P : ℚ) - 7) * Δ = 3 * a₀ - a₁ - ((P : ℚ) - 1) * t := by
          dsimp only [Δ]; exact mul_div_cancel₀ _ hden_pos.ne'
        have hx0_mul : ((P : ℚ) - 1) * x₀ = (P : ℚ) * a₀ + Δ := by
          dsimp only [x₀]; exact mul_div_cancel₀ _ hPm1_pos.ne'
        have hx1_mul : ((P : ℚ) - 1) * x₁ = (P : ℚ) * a₁ - Δ := by
          dsimp only [x₁]; exact mul_div_cancel₀ _ hPm1_pos.ne'
        apply mul_left_cancel₀ hPm1_pos.ne'
        dsimp only [W, a₀, a₁] at hx0_mul hx1_mul hΔmul ⊢
        push_cast
        linear_combination hx1_mul + 3 * ((P : ℚ) - 2) * hx0_mul + hΔmul
      linarith only [hvlow, hrow1, ht_lt]
  have hvW : v ∈ W := (mem_union.mp hvU).resolve_left hnot_C'
  have hrow_v : WeightedSD.row 3 E U w' v =
      w v + 3 * (if E v (f 0 0) = true then (P : ℚ) * a₀ + Δ else 0) +
        3 * (if E v (f 0 1) = true then (P : ℚ) * a₁ - Δ else 0) +
        3 * outW E W w v := by
    rw [WeightedSD.row, outW, hsum_U, hw'_W v hvW]
    have hcore : ∑ s ∈ range (P - 1), ((if E v (f s 0) = true then w' (f s 0) else 0) +
          (if E v (f s 1) = true then w' (f s 1) else 0)) =
        (if E v (f 0 0) = true then (P : ℚ) * a₀ + Δ else 0) +
          (if E v (f 0 1) = true then (P : ℚ) * a₁ - Δ else 0) := by
      have h1 : ∑ s ∈ range (P - 1), ((if E v (f s 0) = true then w' (f s 0) else 0) +
            (if E v (f s 1) = true then w' (f s 1) else 0)) =
          ((P : ℚ) - 1) * ((if E v (f 0 0) = true then x₀ else 0) +
            (if E v (f 0 1) = true then x₁ else 0)) := by
        calc _ = ∑ _s ∈ range (P - 1), ((if E v (f 0 0) = true then x₀ else 0) +
                  (if E v (f 0 1) = true then x₁ else 0)) :=
                sum_congr rfl fun s hs => by
                  have hs' := mem_range.mp hs
                  rw [(O.ext_contacts_eq hvW (by decide : 0 < 2) s).2,
                    (O.ext_contacts_eq hvW (by decide : 1 < 2) s).2,
                    hw'_f0 s hs', hw'_f1 s hs']
          _ = _ := by
                simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
      rw [h1]
      have hx0 : ((P : ℚ) - 1) * x₀ = (P : ℚ) * a₀ + Δ := mul_div_cancel₀ _ hPm1_pos.ne'
      have hx1 : ((P : ℚ) - 1) * x₁ = (P : ℚ) * a₁ - Δ := mul_div_cancel₀ _ hPm1_pos.ne'
      split_ifs <;> linarith only [hx0, hx1]
    have hW : ∑ u ∈ W, (if E v u = true then w' u else 0) = outW E W w v :=
      sum_congr rfl fun u hu => by rw [hw'_W u hu]
    rw [hcore, hW]
    split_ifs <;> norm_num <;> ring
  have hrow_vV := row_V_ext_m2 O hsym hvW
  have hstr_v := hstrict v (sdiff_subset hvW)
  cases h0 : E v (f 0 0) <;> cases h1 : E v (f 0 1)
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hrow_v hrow_vV
    linarith only [hvlow, hrow_v, hrow_vV, hstr_v]
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hrow_v hrow_vV
    refine ⟨v, hvW, h1, h0, ?_⟩
    have hle : WeightedSD.row 3 E V w v - mass V w ≤ 3 * Δ := by
      dsimp only [W, a₀, a₁] at hrow_v hrow_vV
      linarith only [hvlow, hrow_v, hrow_vV]
    have hmul := mul_le_mul_of_nonneg_left hle hden_pos.le
    have hcancel : (3 * (P : ℚ) - 7) * (3 * Δ) =
        3 * (3 * a₀ - a₁ - ((P : ℚ) - 1) * t) := by
      dsimp only [Δ]; field_simp [hden_pos.ne']
    rw [hcancel] at hmul
    exact hmul
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hrow_v hrow_vV
    dsimp only [W, a₀, a₁] at hrow_v hrow_vV
    linarith only [hvlow, hrow_v, hrow_vV, hstr_v, hΔ_pos]
  · simp only [h0, h1, ↓reduceIte] at hrow_v hrow_vV
    dsimp only [W, a₀, a₁] at hrow_v hrow_vV
    linarith only [hvlow, hrow_v, hrow_vV, hstr_v]

/-- **Shifted `U₁` Flat Surplus Cap (All `P ≥ 3` at `q = 3`):**
`(6 * (P : ℚ) - 10) * ε ≤ 3 * (3 * w (f 0 0) - w (f 0 1))`. -/
theorem petal_q3_flat_U1_cap (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} {ε : ℚ}
    (hsym : ∀ s < P, ∀ i < 2, w (f s i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hε : 0 < ε)
    (hflat : ∀ u ∈ V, WeightedSD.row 3 E V w u = mass V w + ε) :
    (6 * (P : ℚ) - 10) * ε ≤ 3 * (3 * w (f 0 0) - w (f 0 1)) := by
  have hP3 : 3 ≤ P := O.hP
  have hP3q : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP3
  have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by linarith only [hP3q]
  have hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u := fun u hu => by
    rw [hflat u hu]; linarith only [hε]
  by_contra hgt
  push Not at hgt
  let A0 : ℚ := 3 * w (f 0 0) - w (f 0 1)
  let gap : ℚ := (6 * (P : ℚ) - 10) * ε - 3 * A0
  have hgap_pos : 0 < gap := by dsimp only [gap, A0]; linarith only [hgt]
  let η : ℚ := min (ε / 2) (gap / (6 * ((P : ℚ) - 1)))
  have hη_pos : 0 < η := lt_min (by linarith only [hε])
    (div_pos hgap_pos (by linarith only [hPm1_pos]))
  have hη_le1 : η ≤ ε / 2 := min_le_left _ _
  have hη_le2 : 6 * ((P : ℚ) - 1) * η ≤ gap := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (ε / 2) (gap / (6 * ((P : ℚ) - 1))))
      (show (0 : ℚ) ≤ 6 * ((P : ℚ) - 1) by linarith only [hPm1_pos])
    rwa [mul_div_cancel₀ _ (by linarith only [hPm1_pos] : 6 * ((P : ℚ) - 1) ≠ 0)] at h
  let t : ℚ := ε - η
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hε, hη_le1]
  have ht_lt : t < WeightedSD.row 3 E V w (f 0 1) - mass V w := by
    rw [hflat (f 0 1) (O.f_mem_V 0 (by decide))]; dsimp only [t]; linarith only [hη_pos]
  obtain ⟨v, hvW, _, _, hcap⟩ := petal_q3_shifted_U1_param O free small hsym hpos hstrict ht0 ht_lt
  rw [hflat v (sdiff_subset hvW)] at hcap
  have h3pm1_pos : 0 < 3 * ((P : ℚ) - 1) * η := mul_pos (by linarith only [hPm1_pos]) hη_pos
  have hexp : 3 * (A0 - ((P : ℚ) - 1) * (ε - η)) - (3 * (P : ℚ) - 7) * ε =
      3 * ((P : ℚ) - 1) * η - gap := by
    dsimp only [gap, A0]; ring
  dsimp only [t] at hcap
  change (3 * (P : ℚ) - 7) * (mass V w + ε - mass V w) ≤ 3 * (A0 - ((P : ℚ) - 1) * (ε - η)) at hcap
  linarith only [hcap, hexp, hη_le2, h3pm1_pos]

/-- **Sharp `q = 3` 3-Petal `3/4` Surplus Cap (`4 * ε ≤ 3 * min(a₀, a₁)`):**
combining shifted `S_bridge` (`4 ε ≤ 9 a₁ - 6 a₀`) and shifted `U₁` (`8 ε ≤ 9 a₀ - 3 a₁`)
cuts `strict_atom_floor` (`ε < 3 a_i`) by a factor of `4`! -/
theorem petal_q3_flat_three_quarters_cap (O : BalancedOffsetOrbit 3 3 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ} {ε : ℚ}
    (hsym : ∀ s < 3, ∀ i < 2, w (f s i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hε : 0 < ε)
    (hflat : ∀ u ∈ V, WeightedSD.row 3 E V w u = mass V w + ε) :
    4 * ε ≤ 3 * w (f 0 0) ∧ 4 * ε ≤ 3 * w (f 0 1) := by
  have hS := petal_q3_flat_Sbridge_cap O free small hsym hpos hε hflat
  have hU := petal_q3_flat_U1_cap O free small hsym hpos hε hflat
  norm_num at hS hU
  constructor <;> linarith only [hS, hU]

/-! ### 3. Single-Vertex Collapse `{f 0 1} ⊔ W` & Forced 4-Role Nonemptiness for `P ≥ 7` -/

/-- **Single-Vertex Collapse `{f 0 1} ⊔ W` (All `P ≥ 3` at `q = 3`):**
if `V₀ \ V₁ = ∅` (`∀ v ∈ W, E v (f 0 0) = true → E v (f 0 1) = true`), then collapsing all
`P` petals onto `{f 0 1}` proves
`row_V(f 0 1, w) - mass V w ≤ (2 * P - 3) * a₀ - (P - 1) * a₁`,
and hence `((P : ℚ) - 1) * a₁ < (2 * (P : ℚ) - 3) * a₀` (at `P = 3`: `2 a₁ < 3 a₀`!). -/
theorem petal_q3_no_V0_only_ratio (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    {w : ℕ → ℚ}
    (hsym : ∀ s < P, ∀ i < 2, w (f s i) = w (f 0 i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u)
    (hnoV0 : ∀ v ∈ Ext V P B, E v (f 0 0) = true → E v (f 0 1) = true) :
    WeightedSD.row 3 E V w (f 0 1) - mass V w ≤
        (2 * (P : ℚ) - 3) * w (f 0 0) - ((P : ℚ) - 1) * w (f 0 1) ∧
      ((P : ℚ) - 1) * w (f 0 1) < (2 * (P : ℚ) - 3) * w (f 0 0) := by
  classical
  have hP3 : 3 ≤ P := O.hP
  have hP3q : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP3
  let W := Ext V P B
  let a₀ := w (f 0 0)
  let a₁ := w (f 0 1)
  have ha₀ : 0 < a₀ := hpos _ (O.f_mem_V 0 (by decide))
  have ha₁ : 0 < a₁ := hpos _ (O.f_mem_V 0 (by decide))
  have hf1_notW : f 0 1 ∉ W := fun h =>
    disjoint_left.mp (disjoint_sdiff_self_right : Disjoint (Core P B) W)
      (O.f_mem_core (by omega) (by decide)) h
  let S : Finset ℕ := insert (f 0 1) W
  have hS_sub : S ⊆ V := insert_subset (O.f_mem_V 0 (by decide)) sdiff_subset
  have hS_lt : S.card < V.card := by
    have hf1_notS : f 1 0 ∉ S := by
      intro hmem
      rcases mem_insert.mp hmem with h0 | hW
      · exact disjoint_left.mp (O.disj 1 (by omega) 0 (by omega) (by decide))
          (O.f_mem 1 (by decide)) (h0 ▸ O.f_mem 0 (by decide))
      · exact disjoint_left.mp (disjoint_sdiff_self_right : Disjoint (Core P B) W)
          (O.f_mem_core (by omega) (by decide)) hW
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, fun heq =>
      hf1_notS (heq ▸ O.f_mem_V 1 (by decide))⟩)
  have hS_live : S.Nonempty := ⟨f 0 1, mem_insert_self _ _⟩
  let w' : ℕ → ℚ := fun u => if u = f 0 1 then (P : ℚ) * (a₀ + a₁) else w u
  have hw'_W : ∀ u ∈ W, w' u = w u := fun u hu => by
    have hne : u ≠ f 0 1 := fun heq => hf1_notW (heq ▸ hu)
    simp only [w', ite_eq_right hne]
  have hw'_nn : ∀ u ∈ S, 0 ≤ w' u := fun u hu => by
    rcases mem_insert.mp hu with rfl | huW
    · simp only [w', ↓reduceIte]; exact mul_nonneg (by linarith only [hP3q]) (by linarith only [ha₀, ha₁])
    · rw [hw'_W u huW]; exact (hpos u (sdiff_subset huW)).le
  have hmass_eq : mass S w' = mass V w := by
    rw [mass, sum_insert hf1_notW, sym_mass_V_m2 O hsym, mass]
    have hWsum : ∑ u ∈ W, w' u = ∑ u ∈ W, w u := sum_congr rfl fun u hu => hw'_W u hu
    simp only [w', ↓reduceIte, hWsum]; dsimp only [W, a₀, a₁]
  obtain ⟨v, hvS, hvlow⟩ := small E S hS_lt (free.mono_set hS_sub) w' hw'_nn hS_live
  rw [hmass_eq] at hvlow
  have hnot_W : v ∉ W := by
    intro hvW
    have hrow_v : WeightedSD.row 3 E S w' v =
        w v + 3 * (if E v (f 0 1) = true then (P : ℚ) * (a₀ + a₁) else 0) + 3 * outW E W w v := by
      rw [WeightedSD.row, outW, sum_insert hf1_notW, hw'_W v hvW]
      have hW : ∑ u ∈ W, (if E v u = true then w' u else 0) = outW E W w v :=
        sum_congr rfl fun u hu => by rw [hw'_W u hu]
      simp only [w', ↓reduceIte, hW]; push_cast; ring
    have hrow_vV := row_V_ext_m2 O hsym hvW
    have hstr_v := hstrict v (sdiff_subset hvW)
    have hPa0 : 0 < (P : ℚ) * a₀ := mul_pos (by linarith only [hP3q]) ha₀
    cases h0 : E v (f 0 0) <;> cases h1 : E v (f 0 1)
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hrow_v hrow_vV
      linarith only [hvlow, hrow_v, hrow_vV, hstr_v]
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hrow_v hrow_vV
      dsimp only [W, a₀, a₁] at hrow_v hrow_vV hPa0
      linarith only [hvlow, hrow_v, hrow_vV, hstr_v, hPa0]
    · exact Bool.noConfusion (h1.symm.trans (hnoV0 v hvW h0))
    · simp only [h0, h1, ↓reduceIte] at hrow_v hrow_vV
      dsimp only [W, a₀, a₁] at hrow_v hrow_vV
      linarith only [hvlow, hrow_v, hrow_vV, hstr_v]
  have hvf : v = f 0 1 := (mem_insert.mp hvS).resolve_right hnot_W
  subst hvf
  have hrow1 : WeightedSD.row 3 E S w' (f 0 1) =
      WeightedSD.row 3 E V w (f 0 1) + ((P : ℚ) - 1) * a₁ - (2 * (P : ℚ) - 3) * a₀ := by
    rw [WeightedSD.row, outW, sum_insert hf1_notW, row_V_f1_m2 O free hsym 0 (by omega)]
    have h11 := (chain_no_self_m2 O 0).2.1
    have hW : ∑ u ∈ W, (if E (f 0 1) u = true then w' u else 0) = outW E W w (f 0 1) :=
      sum_congr rfl fun u hu => by rw [hw'_W u hu]
    simp only [w', ↓reduceIte, h11, Bool.false_eq_true, zero_add, hW]
    dsimp only [W, a₀, a₁]; norm_num; ring
  have hcap : WeightedSD.row 3 E V w (f 0 1) - mass V w ≤
      (2 * (P : ℚ) - 3) * a₀ - ((P : ℚ) - 1) * a₁ := by
    linarith only [hvlow, hrow1]
  have hstr1 := hstrict (f 0 1) (O.f_mem_V 0 (by decide))
  exact ⟨hcap, by linarith only [hcap, hstr1]⟩

/-- **Forced 4-Role Nonemptiness for `7 ≤ P` at `q = 3`:**
for EVERY `P ≥ 7` at `q = 3` (i.e. the remaining `P ∈ {7, 8, 9}`), `V₀ \ V₁ ≠ ∅` AND
`U₁ \ U₀ ≠ ∅` are forced unconditionally (in addition to `V₁ \ V₀ ≠ ∅` and `U₀ \ U₁ ≠ ∅`)! -/
theorem petal_q3_P_ge_7_forces_V0_only_and_U1_only (O : BalancedOffsetOrbit 3 P 2 2 0 E V B f)
    (hP7 : 7 ≤ P) (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (bad : ¬SmallRow 3 E V) (badRev : ¬SmallRow 3 (fun u v => E v u) V) :
    (∃ v ∈ Ext V P B, E v (f 0 0) = true ∧ E v (f 0 1) = false) ∧
      (∃ u ∈ Ext V P B, E (f 0 1) u = true ∧ E (f 0 0) u = false) := by
  have hhalf : ∀ {E' : CH.Digraph} {f' : ℕ → ℕ → ℕ}, BalancedOffsetOrbit 3 P 2 2 0 E' V B f' →
      QFree E' V 3 → ¬SmallRow 3 E' V →
      ∃ v ∈ Ext V P B, E' v (f' 0 0) = true ∧ E' v (f' 0 1) = false := by
    intro E' f' O' free' bad'
    obtain ⟨x, xnn, _, xstrict⟩ := strict_witness_of_not_smallRow bad'
    have xpos := strict_positive_of_proper_smallRow (fun S ss ne => small.induced free' S ss ne)
      x xnn xstrict
    let w := O'.symWeight x
    have wpos : ∀ u ∈ V, 0 < w u := O'.symWeight_pos xpos
    have wstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E' V w u := O'.symWeight_row_strict xstrict
    have wsym : ∀ s < P, ∀ i < 2, w (f' s i) = w (f' 0 i) := fun s hs i hi => by
      dsimp only [w]; rw [O'.symWeight_f x hs hi, O'.symWeight_f x (by omega) hi]
    by_contra hno
    push Not at hno
    have hnoV0 : ∀ v ∈ Ext V P B, E' v (f' 0 0) = true → E' v (f' 0 1) = true := fun v hv h0 => by
      cases h1 : E' v (f' 0 1)
      · exact (hno v hv h0 h1).elim
      · rfl
    have hstep := (O'.petal_step_surplus_cap free' small wsym wpos wstrict (r := 0) (by decide)).2
    have hnov := (petal_q3_no_V0_only_ratio O' free' small wsym wpos wstrict hnoV0).2
    have hPm1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
      have : (7 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP7
      linarith only [this]
    have h1 : ((P : ℚ) - 1) * (((P : ℚ) - 1) * w (f' 0 0)) < ((P : ℚ) - 1) * (3 * w (f' 0 1)) :=
      mul_lt_mul_of_pos_left hstep hPm1_pos
    have h2 : 3 * (((P : ℚ) - 1) * w (f' 0 1)) < 3 * ((2 * (P : ℚ) - 3) * w (f' 0 0)) :=
      mul_lt_mul_of_pos_left hnov (by norm_num)
    have h3 : (((P : ℚ) - 1) * ((P : ℚ) - 1)) * w (f' 0 0) < (3 * (2 * (P : ℚ) - 3)) * w (f' 0 0) := by
      linarith only [h1, h2]
    have hquad : 3 * (2 * (P : ℚ) - 3) ≤ ((P : ℚ) - 1) * ((P : ℚ) - 1) := by
      have hP7q : (7 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP7
      have hsq : 0 ≤ ((P : ℚ) - 7) * ((P : ℚ) - 1) := mul_nonneg (by linarith only [hP7q]) hPm1_pos.le
      linarith only [hsq]
    have hw0 : 0 < w (f' 0 0) := wpos (f' 0 0) (O'.f_mem_V 0 (by decide))
    have h4 := mul_le_mul_of_nonneg_right hquad hw0.le
    linarith only [h3, h4]
  refine ⟨hhalf O free bad, ?_⟩
  obtain ⟨u, huW, h1, h0⟩ := hhalf O.reverse free.reverse badRev
  exact ⟨u, huW, h1, h0⟩

#print axioms petal_q3_shifted_Sbridge_param
#print axioms petal_q3_shifted_Sbridge
#print axioms petal_q3_shifted_Sbridge_dual
#print axioms petal_q3_flat_Sbridge_cap
#print axioms petal_q3_shifted_U1_param
#print axioms petal_q3_flat_U1_cap
#print axioms petal_q3_flat_three_quarters_cap
#print axioms petal_q3_no_V0_only_ratio
#print axioms petal_q3_P_ge_7_forces_V0_only_and_U1_only

end LeanCH.BR.Closure.PetalShiftedSqueeze
