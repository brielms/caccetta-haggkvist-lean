import checkpoints.direct_capstone.DirectCH.Q3RegimeBCore

/-! # Farkas--Seymour Rigidity (`|S| ≥ 6` for `D_v ≥ -1`) & Global `M₁ ≥ 0` Closure Reduction

This module establishes the Farkas--Seymour structural core for `D_v ≥ -1` (`δ⁻ ≥ r - 1` at `n = 3r`)
and wires our undefeated global `M₁ ≥ 0` target directly to full all-`r` literal `CH(3)`:

1. **Universal Farkas--Seymour Distribution (`exists_farkas_seymour_dist`):**
   Every finite nonempty `3`-free digraph `D` admits a probability distribution `p ∈ Δ(V)` with
   `∀ v : V, p(inN D v) ≤ p(gapN D v)`.
2. **Exact Equality & In-Closed `V_A = ∅` Theorem (`shiftCore_inDeg_ge_neg_one_farkas_core`):**
   On every strongly connected `ShiftCore D w` with `∀ v, w(gapN D v) ≤ w(outN D v)` (`D_v ≥ -1`):
   - `∀ v, p(gapN D v) = p(inN D v)` and `p v + p(outN D v) + 2 * p(inN D v) = 1`;
   - `S := {u | 0 < p u} ⊆ Z₀ := {u | w(outN D u) = w(gapN D u)} ⊂ univ`;
   - `V_A := {v | inN D v ∩ S = ∅} = ∅` (so `∀ v, 0 < p(inN D v)` and `δ⁻(D[S]) ≥ 1`);
   - Exact `3`-free monotonicity `∀ x y, D x y → p(inN D x) ≤ p y + 2 * p(inN D y)`;
   - Extremal support identity `∑_{u ∈ S} p u * (p u + 3 * p(outN D u ∩ S)) = 1`.
3. **Unconditional Kills of `|S| ≤ 3`, `|S| = 4` (`S ≅ C₄`), and `|S| = 5` (`shiftCore_inDeg_ge_neg_one_support_ge_six`):**
   Every strongly connected `ShiftCore D w` with `D_v ≥ -1` everywhere must satisfy
   `6 ≤ (univ.filter fun u => 0 < p u).card ≤ (univ.filter fun u => w(outN D u) = w(gapN D u)).card`,
   ruling out `|L₀| = 1`, `|Z₀| ≤ 5`, and all `C₄`-supported Farkas--Seymour couplings with ZERO symmetry assumptions!
4. **Global `M₁ ≥ 0` Closure Reduction (`literal_CH3_of_M1_nonneg`):**
   Proving `∑_{i→j} w_i w_j (arcPeak D h i j - 1) > -W` (in particular `M₁(D, w) := ∑_{i→j} w_i w_j p_{ij} - (2 w(A) - w(E)) ≥ 0`)
   on every prime, strongly connected, non-Eulerian `ShiftCore` immediately proves **full all-`r` literal `CH(3)`**!
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3FarkasSeymourCore

open Finset
open scoped Classical
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.HarmonicBootstrap
open LeanCH.DirectCapstone.Q3ClosureCore
open LeanCH.DirectCapstone.Q3DualMaximalCore
open LeanCH.DirectCapstone.Q3ArcHeadClosure
open LeanCH.DirectCapstone.Q3KirchhoffClosure
open LeanCH.DirectCapstone.Q3BoxGapCore
open LeanCH.DirectCapstone.Q3PeakKirchhoff
open LeanCH.DirectCapstone.Q3ThreeFreeCore
open LeanCH.DirectCapstone.Q3WithinRowCore
open LeanCH.DirectCapstone.Q3RegimeBCore

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: Universal Farkas--Seymour Distribution on Every `3`-Free Digraph -/

/-- **Sharp Universal Farkas--Seymour Distribution (`exists_farkas_seymour_dist_sharp`):**
Every finite nonempty `2`-free (oriented) digraph `D` admits a probability distribution `p : V → ℝ`
(`0 ≤ p`, `∑ p = 1`) such that `p(inN D v) ≤ ∑ u with v ∈ secondOutN D u, p u` (`p(N⁻(v)) ≤ p(N⁻⁻(v))`)
for EVERY `v : V`! -/
theorem exists_farkas_seymour_dist_sharp [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hf2 : IsQFree D 2) :
    ∃ p : V → ℝ,
      (∀ v : V, 0 ≤ p v) ∧
      (∑ v : V, p v = 1) ∧
      (∀ v : V, (∑ u ∈ inN D v, p u) ≤ ∑ u ∈ univ.filter (fun u => v ∈ secondOutN D u), p u) := by
  let Q : V → V → ℝ := fun u v =>
    (if v ∈ secondOutN D u then (1 : ℝ) else 0) - (if D u v then 1 else 0)
  have hno_bad : ¬ ∃ y ∈ LeanCH.BR.FiniteDual.simplex (V := V),
      ∀ u : V, LeanCH.BR.FiniteDual.row Q y u < 0 := by
    rintro ⟨y, ⟨hy_nn, hy_sum⟩, hy_neg⟩
    let S : Finset V := univ.filter fun v => 0 < y v
    have hSne : S.Nonempty := by
      by_contra hemp
      have h0 : ∀ v : V, y v = 0 := fun v => by
        have hle : y v ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hemp ⟨v, mem_filter.mpr ⟨mem_univ v, hpos⟩⟩
        exact le_antisymm hle (hy_nn v)
      have : ∑ v : V, y v = 0 := sum_eq_zero fun v _ => h0 v
      linarith
    let R : S → S → Prop := fun a b => D a.val b.val
    let _ : DecidableRel R := fun a b => inferInstanceAs (Decidable (D a.val b.val))
    let _ : Nonempty S := hSne.to_subtype
    have h2 : IsQFree R 2 := isQFree_subtype hf2 (· ∈ S)
    let yS : S → ℝ := fun a => y a.val
    obtain ⟨u, hu⟩ := exists_weighted_seymour_vertex h2 (w := yS) (fun a => (mem_filter.mp a.property).2)
    have hzero_out : ∀ v : V, v ∉ S → y v = 0 := fun v hv => by
      have hle : y v ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hv (mem_filter.mpr ⟨mem_univ v, hpos⟩)
      exact le_antisymm hle (hy_nn v)
    have htrans (P : V → Prop) [DecidablePred P] :
        (∑ b : S, if P b.val then y b.val else 0) = ∑ v : V, if P v then y v else 0 := by
      rw [S.sum_coe_sort (fun v => if P v then y v else 0)]
      refine sum_subset (subset_univ S) fun v _ hv => ?_
      split_ifs <;> [exact hzero_out v hv; rfl]
    have hO_eq : (∑ b ∈ outN R u, yS b) = ∑ v : V, if D u.val v then y v else 0 := by
      rw [outN, sum_filter]
      change (∑ b : S, if D u.val b.val then y b.val else 0) = _
      exact htrans (D u.val)
    have h2_le : (∑ b ∈ secondOutN R u, yS b) ≤ ∑ v : V, if v ∈ secondOutN D u.val then y v else 0 := by
      rw [← htrans (fun v => v ∈ secondOutN D u.val), secondOutN, sum_filter]
      refine sum_le_sum fun b _ => ?_
      split_ifs with hR hD
      · exact le_rfl
      · exfalso; apply hD
        refine mem_secondOutN.mpr ⟨fun heq => hR.1 (Subtype.ext heq), hR.2.1, ?_⟩
        obtain ⟨c, huc, hcb⟩ := hR.2.2
        exact ⟨c.val, huc, hcb⟩
      · exact hy_nn b.val
      · exact le_rfl
    have hrow_ge : 0 ≤ LeanCH.BR.FiniteDual.row Q y u.val := by
      unfold LeanCH.BR.FiniteDual.row Q
      have hpt : ∀ v : V, ((if v ∈ secondOutN D u.val then (1 : ℝ) else 0) - (if D u.val v then 1 else 0)) * y v =
          (if v ∈ secondOutN D u.val then y v else 0) - (if D u.val v then y v else 0) := fun v => by
        split_ifs <;> ring
      simp_rw [hpt, sum_sub_distrib]
      linarith
    linarith [hy_neg u.val]
  obtain ⟨p, ⟨hp_nn, hp_sum⟩, hcol_nn⟩ := LeanCH.BR.FiniteDual.fair_of_no_bad Q hno_bad
  refine ⟨p, hp_nn, hp_sum, fun v => ?_⟩
  have hcv := hcol_nn v
  unfold LeanCH.BR.FiniteDual.col Q at hcv
  have hpt : ∀ u : V, p u * ((if v ∈ secondOutN D u then (1 : ℝ) else 0) - (if D u v then 1 else 0)) =
      (if v ∈ secondOutN D u then p u else 0) - (if u ∈ inN D v then p u else 0) := fun u => by
    have hin : D u v ↔ u ∈ inN D v := mem_inN.symm
    by_cases h1 : v ∈ secondOutN D u <;> by_cases h2 : D u v
    · simp [h1, h2, hin.mp h2]
    · simp [h1, h2, show u ∉ inN D v from fun h => h2 (hin.mpr h)]
    · simp [h1, h2, hin.mp h2]
    · simp [h1, h2, show u ∉ inN D v from fun h => h2 (hin.mpr h)]
  simp_rw [hpt, sum_sub_distrib, ← sum_filter] at hcv
  have hfI : univ.filter (fun u => u ∈ inN D v) = inN D v := by ext u; simp
  rw [hfI] at hcv
  linarith

/-- **Universal Farkas--Seymour Distribution (`exists_farkas_seymour_dist`):**
Every finite nonempty `3`-free digraph `D` admits a probability distribution `p : V → ℝ`
(`0 ≤ p`, `∑ p = 1`) such that `∑_{u ∈ inN D v} p u ≤ ∑_{u ∈ gapN D v} p u` for EVERY `v : V`! -/
theorem exists_farkas_seymour_dist [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    (hf3 : IsQFree D 3) :
    ∃ p : V → ℝ,
      (∀ v : V, 0 ≤ p v) ∧
      (∑ v : V, p v = 1) ∧
      (∀ v : V, (∑ u ∈ inN D v, p u) ≤ ∑ u ∈ gapN D v, p u) := by
  have hf2 : IsQFree D 2 := fun k hk hle => hf3 k hk (by omega)
  obtain ⟨p, hp_nn, hp_sum, hp_2⟩ := exists_farkas_seymour_dist_sharp hf2
  refine ⟨p, hp_nn, hp_sum, fun v => (hp_2 v).trans ?_⟩
  refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hp_nn u
  obtain ⟨hne, hmiss, c, huc, hcv⟩ := mem_secondOutN.mp (mem_filter.mp hu).2
  exact mem_gapN.mpr ⟨hne.symm, isQFree_no_tri hf3 huc hcv, hmiss⟩

/-! ## Section 2: Exact Equality, In-Closed `V_A = ∅`, Monotonicity, & `|S| ≥ 4` for `D_v ≥ -1` -/

/-- **Exact Farkas--Seymour Structure for Every `D_v ≥ -1` Strongly Connected `ShiftCore`:**
If `∀ v, w(gapN D v) ≤ w(outN D v)` (equivalently `D_v ≥ -1` everywhere), then ANY Farkas--Seymour
distribution `p` satisfies:
1. Exact equality `p(gapN D v) = p(inN D v)` and `p v + p(outN D v) + 2 * p(inN D v) = 1` everywhere;
2. `S := {u | 0 < p u} ⊆ Z₀ := {u | w(outN D u) = w(gapN D u)} ⊂ univ`;
3. `V_A = ∅`: EVERY vertex `v : V` has an in-neighbor in `S` (hence `0 < p(inN D v)` and `δ⁻(D[S]) ≥ 1`);
4. Exact `3`-free monotonicity `∀ x y, D x y → p(inN D x) ≤ p y + 2 * p(inN D y)`;
5. Extremal support identity `∑_{u ∈ S} p u * (p u + 3 * ∑_{v ∈ outN D u ∩ S} p v) = 1`. -/
theorem shiftCore_inDeg_ge_neg_one_farkas_core [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (hsc : IsStronglyConnected D)
    (hDge : ∀ v : V, (∑ k ∈ gapN D v, w k) ≤ ∑ j ∈ outN D v, w j)
    {p : V → ℝ} (hp_nn : ∀ v, 0 ≤ p v) (hp_sum : ∑ v : V, p v = 1)
    (hp_fs : ∀ v : V, (∑ u ∈ inN D v, p u) ≤ ∑ u ∈ gapN D v, p u) :
    (∀ v : V, (∑ u ∈ gapN D v, p u) = ∑ u ∈ inN D v, p u) ∧
    (∀ v : V, p v + (∑ u ∈ outN D v, p u) + 2 * (∑ u ∈ inN D v, p u) = 1) ∧
    (∀ u : V, 0 < p u → (∑ j ∈ outN D u, w j) = ∑ k ∈ gapN D u, w k) ∧
    (univ.filter fun u : V => 0 < p u) ⊂ univ ∧
    (∀ v : V, (inN D v ∩ univ.filter (fun u : V => 0 < p u)).Nonempty) ∧
    (∀ x y : V, D x y → (∑ u ∈ inN D x, p u) ≤ p y + 2 * ∑ u ∈ inN D y, p u) ∧
    (∑ u ∈ univ.filter (fun u : V => 0 < p u),
      p u * (p u + 3 * ∑ v ∈ outN D u ∩ univ.filter (fun u : V => 0 < p u), p v)) = 1 := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ a b c, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri C.hf
  let S : Finset V := univ.filter fun u : V => 0 < p u
  -- Step 1: Double-sum exact equality ∑_v w_v (p(Z_v) - p(I_v)) = ∑_u p_u (w(Z_u) - w(O_u))!
  have hswap :
      (∑ v : V, w v * ((∑ u ∈ gapN D v, p u) - ∑ u ∈ inN D v, p u)) =
      ∑ u : V, p u * ((∑ v ∈ gapN D u, w v) - ∑ v ∈ outN D u, w v) := by
    have hZ : (∑ v : V, w v * ∑ u ∈ gapN D v, p u) = ∑ u : V, p u * ∑ v ∈ gapN D u, w v := by
      have ha : ∀ v : V, w v * ∑ u ∈ gapN D v, p u = ∑ u : V, if u ∈ gapN D v then w v * p u else 0 := fun v => by
        rw [mul_sum, ← sum_filter]; congr 1; ext u; simp
      have hb : ∀ u : V, p u * ∑ v ∈ gapN D u, w v = ∑ v : V, if v ∈ gapN D u then w v * p u else 0 := fun u => by
        rw [mul_sum, ← sum_filter]; have heq : univ.filter (· ∈ gapN D u) = gapN D u := by ext v; simp
        rw [heq]; refine sum_congr rfl fun v _ => by ring
      simp_rw [ha, hb]; rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      have hsym : (u ∈ gapN D v) ↔ (v ∈ gapN D u) := by
        simp only [mem_gapN]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      simp only [hsym]
    have hIO : (∑ v : V, w v * ∑ u ∈ inN D v, p u) = ∑ u : V, p u * ∑ v ∈ outN D u, w v := by
      have ha : ∀ v : V, w v * ∑ u ∈ inN D v, p u = ∑ u : V, if D u v then w v * p u else 0 := fun v => by
        rw [mul_sum, inN, sum_filter]
      have hb : ∀ u : V, p u * ∑ v ∈ outN D u, w v = ∑ v : V, if D u v then w v * p u else 0 := fun u => by
        rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun v _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
    simp_rw [mul_sub, sum_sub_distrib, hZ, hIO]
  have hLHS_nn : 0 ≤ ∑ v : V, w v * ((∑ u ∈ gapN D v, p u) - ∑ u ∈ inN D v, p u) :=
    sum_nonneg fun v _ => mul_nonneg (C.hw_pos v).le (sub_nonneg.mpr (hp_fs v))
  have hRHS_np : (∑ u : V, p u * ((∑ v ∈ gapN D u, w v) - ∑ v ∈ outN D u, w v)) ≤ 0 :=
    sum_nonpos fun u _ => mul_nonpos_of_nonneg_of_nonpos (hp_nn u) (sub_nonpos.mpr (hDge u))
  have hLHS_eq0 : (∑ v : V, w v * ((∑ u ∈ gapN D v, p u) - ∑ u ∈ inN D v, p u)) = 0 := by linarith
  have hRHS_eq0 : (∑ u : V, p u * ((∑ v ∈ gapN D u, w v) - ∑ v ∈ outN D u, w v)) = 0 := by linarith
  have hpeq : ∀ v : V, (∑ u ∈ gapN D v, p u) = ∑ u ∈ inN D v, p u := fun v => by
    have h0 := (sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (C.hw_pos x).le (sub_nonneg.mpr (hp_fs x))).mp hLHS_eq0 v (mem_univ v)
    rcases mul_eq_zero.mp h0 with hw0 | hsub0
    · exact absurd hw0 (C.hw_pos v).ne'
    · linarith
  have h4p : ∀ v : V, p v + (∑ u ∈ outN D v, p u) + 2 * (∑ u ∈ inN D v, p u) = 1 := fun v => by
    have h4 := four_way_sum hf2 p v
    rw [hp_sum, hpeq v] at h4; linarith
  have hsupp_Z0 : ∀ u : V, 0 < p u → (∑ j ∈ outN D u, w j) = ∑ k ∈ gapN D u, w k := fun u hpu => by
    have hneg_sum : (∑ x : V, p x * ((∑ v ∈ outN D x, w v) - ∑ v ∈ gapN D x, w v)) = 0 := by
      have h1 : ∀ x : V, p x * ((∑ v ∈ outN D x, w v) - ∑ v ∈ gapN D x, w v) =
          -(p x * ((∑ v ∈ gapN D x, w v) - ∑ v ∈ outN D x, w v)) := fun _ => by ring
      simp_rw [h1, sum_neg_distrib, hRHS_eq0, neg_zero]
    have h0 := (sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (hp_nn x) (sub_nonneg.mpr (hDge x))).mp hneg_sum u (mem_univ u)
    rcases mul_eq_zero.mp h0 with hp0 | hsub0
    · exact absurd hp0 hpu.ne'
    · linarith
  have hS_ssub : S ⊂ univ := by
    refine ⟨subset_univ S, fun huniv => ?_⟩
    have hWpos : 0 < ∑ v : V, w v := sum_pos (fun v _ => C.hw_pos v) univ_nonempty
    have hqgap := shiftCore_quadratic_gap C
    have hall : ∀ u : V, (∑ j ∈ outN D u, w j) = ∑ k ∈ gapN D u, w k := fun u =>
      hsupp_Z0 u (mem_filter.mp (huniv (mem_univ u))).2
    have h0 : (∑ i : V, w i * ∑ j ∈ outN D i, w j) - (∑ i : V, w i * ∑ k ∈ gapN D i, w k) = 0 := by
      rw [← sum_sub_distrib]; refine sum_eq_zero fun i _ => by rw [hall i]; ring
    linarith
  -- Step 2: In-closed V_A = ∅ theorem!
  have hSne : S.Nonempty := by
    by_contra hemp
    have h0 : ∀ u : V, p u = 0 := fun u => by
      have hle : p u ≤ 0 := by by_contra hpos; push Not at hpos; exact hemp ⟨u, mem_filter.mpr ⟨mem_univ u, hpos⟩⟩
      exact le_antisymm hle (hp_nn u)
    have : ∑ u : V, p u = 0 := sum_eq_zero fun u _ => h0 u
    linarith
  have hVA_empty : ∀ v : V, (inN D v ∩ S).Nonempty := by
    -- Helper: if inN D y ∩ S = ∅, then every u ∈ S with u ≠ y satisfies D y u!
    have hVA_out : ∀ y : V, inN D y ∩ S = ∅ → ∀ u ∈ S, u ≠ y → D y u := fun y hVAy u huS huy => by
      have hpI0 : ∑ x ∈ inN D y, p x = 0 := by
        refine sum_eq_zero fun x hxI => ?_
        have hxnotS : x ∉ S := fun hxS => by
          have : x ∈ inN D y ∩ S := mem_inter.mpr ⟨hxI, hxS⟩
          rw [hVAy] at this; exact notMem_empty x this
        have hle : p x ≤ 0 := by
          by_contra hpos; push Not at hpos; exact hxnotS (mem_filter.mpr ⟨mem_univ x, hpos⟩)
        exact le_antisymm hle (hp_nn x)
      have hpZ0 : ∑ x ∈ gapN D y, p x = 0 := by rw [hpeq y, hpI0]
      have hunotI : ¬ D u y := fun hduy => by
        have : u ∈ inN D y ∩ S := mem_inter.mpr ⟨mem_inN.mpr hduy, huS⟩
        rw [hVAy] at this; exact notMem_empty u this
      have hunotZ : u ∉ gapN D y := fun huZ => by
        have h0 := (sum_eq_zero_iff_of_nonneg fun x _ => hp_nn x).mp hpZ0 u huZ
        exact (mem_filter.mp huS).2.ne' h0
      by_contra hnot
      exact hunotZ (mem_gapN.mpr ⟨huy, hnot, hunotI⟩)
    -- In-closedness: if D x y and inN D y ∩ S = ∅, then inN D x ∩ S = ∅!
    have hin_closed : ∀ x y : V, D x y → inN D y ∩ S = ∅ → inN D x ∩ S = ∅ := fun x y hxy hVAy => by
      by_contra hne
      obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
      have huI : D u x := mem_inN.mp (mem_inter.mp hu).1
      have huS : u ∈ S := (mem_inter.mp hu).2
      have huy : u ≠ y := fun h => hasym x y hxy (h ▸ huI)
      have hdyu : D y u := hVA_out y hVAy u huS huy
      exact hnotri u x y huI hxy hdyu
    -- Pick a witness w0 ∉ V_A (an out-neighbor of some u0 ∈ S)!
    obtain ⟨u0, hu0S⟩ := hSne
    have hOu0_ne : (outN D u0).Nonempty := by
      by_contra hemp
      have heq := C.heq u0
      rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty, mul_zero, add_zero] at heq
      have hle : w u0 ≤ ∑ x : V, w x := single_le_sum (fun x _ => (C.hw_pos x).le) (mem_univ u0)
      linarith
    obtain ⟨w0, hw0⟩ := hOu0_ne
    have hw0_notVA : inN D w0 ∩ S ≠ ∅ :=
      nonempty_iff_ne_empty.mp ⟨u0, mem_inter.mpr ⟨mem_inN.mpr (mem_outN.mp hw0), hu0S⟩⟩
    -- Induction along any directed path from w0 to v!
    intro v
    by_contra hemp
    have hVA_v : inN D v ∩ S = ∅ := not_nonempty_iff_eq_empty.mp hemp
    have hreach : ∀ (k : ℕ) (a b : V), hasWalk D k a b → inN D b ∩ S = ∅ → inN D a ∩ S = ∅ := by
      intro k
      induction k with
      | zero => intro a b h; rw [hasWalk] at h; subst h; exact id
      | succ l ih => intro a b ⟨z, haz, hzb⟩ hb; exact hin_closed a z haz (ih z b hzb hb)
    obtain ⟨k, hk⟩ := hsc w0 v
    exact hw0_notVA (hreach k w0 v hk hVA_v)
  -- Step 3: Exact 3-free monotonicity p(I_x) ≤ p y + 2 * p(I_y) for every arc D x y!
  have hmono : ∀ x y : V, D x y → (∑ u ∈ inN D x, p u) ≤ p y + 2 * ∑ u ∈ inN D y, p u := fun x y hxy => by
    have hdisj : Disjoint (inN D x) (outN D y) :=
      disjoint_left.mpr fun u huI huO => hnotri u x y (mem_inN.mp huI) hxy (mem_outN.mp huO)
    have hsum_le : (∑ u ∈ inN D x, p u) + (∑ u ∈ outN D y, p u) ≤ 1 := by
      rw [← sum_union hdisj, ← hp_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hp_nn u
    linarith [h4p y]
  -- Step 4: Extremal support identity ∑_{u ∈ S} p u * (p u + 3 * p(O_u ∩ S)) = 1!
  have hzero_out : ∀ u : V, u ∉ S → p u = 0 := fun u hu => by
    have hle : p u ≤ 0 := by by_contra hpos; push Not at hpos; exact hu (mem_filter.mpr ⟨mem_univ u, hpos⟩)
    exact le_antisymm hle (hp_nn u)
  have hS_sum : ∀ A : Finset V, (∑ u ∈ A ∩ S, p u) = ∑ u ∈ A, p u := fun A =>
    sum_subset inter_subset_left fun u _ hu => hzero_out u fun huS => hu (mem_inter.mpr ⟨by assumption, huS⟩)
  have hIO_sym : (∑ u ∈ S, p u * ∑ v ∈ inN D u, p v) = ∑ u ∈ S, p u * ∑ v ∈ outN D u ∩ S, p v := by
    have h1 : (∑ u ∈ S, p u * ∑ v ∈ inN D u, p v) = ∑ u ∈ S, ∑ v ∈ S, if D v u then p u * p v else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← hS_sum (inN D u), mul_sum, ← sum_filter]; congr 1; ext v; simp [inN, mem_inter, mem_filter, and_comm]
    have h2 : (∑ u ∈ S, p u * ∑ v ∈ outN D u ∩ S, p v) = ∑ u ∈ S, ∑ v ∈ S, if D u v then p u * p v else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, ← sum_filter]; congr 1; ext v; simp [outN, mem_inter, mem_filter, and_comm]
    rw [h1, h2, sum_comm]; refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> ring
  have hS_sum1 : ∑ u ∈ S, p u = 1 := by
    rw [← hp_sum]; exact sum_subset (subset_univ S) fun u _ hu => hzero_out u hu
  have hext : (∑ u ∈ S, p u * (p u + 3 * ∑ v ∈ outN D u ∩ S, p v)) = 1 := by
    have hmul : ∑ u ∈ S, p u * (p u + (∑ v ∈ outN D u, p v) + 2 * (∑ v ∈ inN D u, p v)) = 1 := by
      have h1 : ∀ u ∈ S, p u * (p u + (∑ v ∈ outN D u, p v) + 2 * (∑ v ∈ inN D u, p v)) = p u := fun u _ => by
        rw [h4p u, mul_one]
      rw [sum_congr rfl h1, hS_sum1]
    have hpt1 : ∀ u ∈ S, p u * (p u + (∑ v ∈ outN D u, p v) + 2 * (∑ v ∈ inN D u, p v)) =
        p u * p u + p u * (∑ v ∈ outN D u ∩ S, p v) + 2 * (p u * ∑ v ∈ inN D u, p v) := fun u _ => by
      rw [hS_sum (outN D u)]; ring
    have hpt2 : ∀ u ∈ S, p u * (p u + 3 * ∑ v ∈ outN D u ∩ S, p v) =
        p u * p u + 3 * (p u * ∑ v ∈ outN D u ∩ S, p v) := fun _ _ => by ring
    rw [sum_congr rfl hpt1, sum_add_distrib, sum_add_distrib, ← mul_sum, hIO_sym] at hmul
    rw [sum_congr rfl hpt2, sum_add_distrib, ← mul_sum]
    linarith
  exact ⟨hpeq, h4p, hsupp_Z0, hS_ssub, hVA_empty, hmono, hext⟩

/-- **Minimum Support Size `|S| ≥ 4` (Kills ALL `|Z₀| ≤ 3` & `|L₀| = 1`):**
Any `3`-free digraph with `∀ u ∈ S, (inN D u ∩ S).Nonempty` and `S.Nonempty` has `4 ≤ S.card`! -/
lemma threeFree_inDeg_pos_card_ge_four {D : V → V → Prop} [DecidableRel D]
    (hf3 : IsQFree D 3) {S : Finset V} (hSne : S.Nonempty)
    (hin : ∀ u ∈ S, (inN D u ∩ S).Nonempty) : 4 ≤ S.card := by
  have hf2 : IsQFree D 2 := fun t ht hle => hf3 t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ a b c, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri hf3
  obtain ⟨a0, ha0⟩ := hSne
  obtain ⟨a3, ha3⟩ := hin a0 ha0
  have ha3S : a3 ∈ S := (mem_inter.mp ha3).2
  have h30 : D a3 a0 := mem_inN.mp (mem_inter.mp ha3).1
  obtain ⟨a2, ha2⟩ := hin a3 ha3S
  have ha2S : a2 ∈ S := (mem_inter.mp ha2).2
  have h23 : D a2 a3 := mem_inN.mp (mem_inter.mp ha2).1
  obtain ⟨a1, ha1⟩ := hin a2 ha2S
  have ha1S : a1 ∈ S := (mem_inter.mp ha1).2
  have h12 : D a1 a2 := mem_inN.mp (mem_inter.mp ha1).1
  have h3_ne_0 : a3 ≠ a0 := fun h => hirr a0 (h ▸ h30)
  have h2_ne_3 : a2 ≠ a3 := fun h => hirr a3 (h ▸ h23)
  have h2_ne_0 : a2 ≠ a0 := fun h => hasym a3 a0 h30 (h ▸ h23)
  have h1_ne_2 : a1 ≠ a2 := fun h => hirr a2 (h ▸ h12)
  have h1_ne_3 : a1 ≠ a3 := fun h => hasym a2 a3 h23 (h ▸ h12)
  have h1_ne_0 : a1 ≠ a0 := fun h => hnotri a0 a2 a3 (h ▸ h12) h23 h30
  have hsub : ({a0, a1, a2, a3} : Finset V) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a0, a1, a2, a3} : Finset V).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h2_ne_3]
    · simp [h1_ne_2, h1_ne_3]
    · simp [h1_ne_0.symm, h2_ne_0.symm, h3_ne_0.symm]
  exact hcard4 ▸ card_le_card hsub

/-! ## Section 3: Unconditional Kills of `|S| = 4` (`S ≅ C₄`) and `|S| = 5` ⇒ `|S| ≥ 6`! -/

/-- Canonical `Fin 4` indexing of a `4`-cycle `{a0, a1, a2, a3}` (avoids inline `match` blowup). -/
private def c4Vert (a0 a1 a2 a3 : V) : Fin 4 → V
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3

private def c4VB (D : V → V → Prop) [DecidableRel D] (S : Finset V) (a0 a1 a2 a3 : V) (t : Fin 4) : Finset V :=
  (univ \ S).filter fun v =>
    D (c4Vert a0 a1 a2 a3 t) v ∧ D v (c4Vert a0 a1 a2 a3 (t + 1)) ∧
    D v (c4Vert a0 a1 a2 a3 (t + 2)) ∧ c4Vert a0 a1 a2 a3 (t + 3) ∈ gapN D v

private def c4VCc (D : V → V → Prop) [DecidableRel D] (S : Finset V) (a0 a1 a2 a3 : V) (t : Fin 4) : Finset V :=
  (univ \ S).filter fun v =>
    D (c4Vert a0 a1 a2 a3 t) v ∧ D (c4Vert a0 a1 a2 a3 (t + 1)) v ∧
    c4Vert a0 a1 a2 a3 (t + 2) ∈ gapN D v ∧ c4Vert a0 a1 a2 a3 (t + 3) ∈ gapN D v

private def c4VCo0 (D : V → V → Prop) [DecidableRel D] (S : Finset V) (a0 a1 a2 a3 : V) : Finset V :=
  (univ \ S).filter fun v =>
    D a0 v ∧ D a2 v ∧ a1 ∈ gapN D v ∧ a3 ∈ gapN D v

private def c4VCo1 (D : V → V → Prop) [DecidableRel D] (S : Finset V) (a0 a1 a2 a3 : V) : Finset V :=
  (univ \ S).filter fun v =>
    D a1 v ∧ D a3 v ∧ a0 ∈ gapN D v ∧ a2 ∈ gapN D v

private def c4VC (D : V → V → Prop) [DecidableRel D] (S : Finset V) (a0 a1 a2 a3 : V) : Finset V :=
  (univ \ S).filter fun v => ∀ t : Fin 4, ¬ D v (c4Vert a0 a1 a2 a3 t)

/-- Private algebraic & `C.hsub` closure for the `|S| = 4` (`C₄`) Farkas--Seymour kill. -/
private lemma shiftCore_C4_close [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w)
    {S : Finset V} {a0 a1 a2 a3 : V} (ha0 : a0 ∈ S)
    (hS_eq : S = {a0, a1, a2, a3})
    (h1_ne_0 : a1 ≠ a0) (h2_ne_0 : a2 ≠ a0) (h3_ne_0 : a3 ≠ a0)
    (h1_ne_2 : a1 ≠ a2) (h1_ne_3 : a1 ≠ a3) (h2_ne_3 : a2 ≠ a3)
    (h01 : D a0 a1) (h12 : D a1 a2) (h23 : D a2 a3) (h30 : D a3 a0)
    (hno02 : ¬ D a0 a2) (hno20 : ¬ D a2 a0) (hno13 : ¬ D a1 a3) (hno31 : ¬ D a3 a1)
    (hZ0 : ∀ t : Fin 4, (∑ j ∈ outN D (c4Vert a0 a1 a2 a3 t), w j) = ∑ k ∈ gapN D (c4Vert a0 a1 a2 a3 t), w k)
    (hclass : ∀ v ∈ univ \ S,
      (∃! t : Fin 4, v ∈ c4VB D S a0 a1 a2 a3 t) ∨ (v ∈ c4VC D S a0 a1 a2 a3))
    (hVC_part : ∀ v ∈ c4VC D S a0 a1 a2 a3,
      (∃! t : Fin 4, v ∈ c4VCc D S a0 a1 a2 a3 t) ∨ (v ∈ c4VCo0 D S a0 a1 a2 a3) ∨ (v ∈ c4VCo1 D S a0 a1 a2 a3))
    (hVCc_out : ∀ (t : Fin 4) {c : V}, c ∈ c4VCc D S a0 a1 a2 a3 t →
      outN D c \ c4VC D S a0 a1 a2 a3 ⊆ c4VB D S a0 a1 a2 a3 (t + 1))
    (hVCo0_out : ∀ {c : V}, c ∈ c4VCo0 D S a0 a1 a2 a3 → outN D c ⊆ c4VC D S a0 a1 a2 a3)
    (hVCo1_out : ∀ {c : V}, c ∈ c4VCo1 D S a0 a1 a2 a3 → outN D c ⊆ c4VC D S a0 a1 a2 a3) : False := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  let a := c4Vert a0 a1 a2 a3
  let VB := c4VB D S a0 a1 a2 a3
  let VCc := c4VCc D S a0 a1 a2 a3
  let VCo0 := c4VCo0 D S a0 a1 a2 a3
  let VCo1 := c4VCo1 D S a0 a1 a2 a3
  let VC := c4VC D S a0 a1 a2 a3
  let W : ℝ := ∑ v : V, w v
  let W0 : ℝ := w a0 + w a1 + w a2 + w a3
  let wB : Fin 4 → ℝ := fun t => ∑ v ∈ VB t, w v
  let wCc : Fin 4 → ℝ := fun t => ∑ v ∈ VCc t, w v
  let O0 : ℝ := ∑ v ∈ VCo0, w v
  let O1 : ℝ := ∑ v ∈ VCo1, w v
  let WB : ℝ := wB 0 + wB 1 + wB 2 + wB 3
  let WC : ℝ := ∑ v ∈ VC, w v
  have hWC_eq : WC = wCc 0 + wCc 1 + wCc 2 + wCc 3 + O0 + O1 := by
    have h1 : ∀ v ∈ VC, w v =
        (if v ∈ VCc 0 then w v else 0) + (if v ∈ VCc 1 then w v else 0) +
        (if v ∈ VCc 2 then w v else 0) + (if v ∈ VCc 3 then w v else 0) +
        (if v ∈ VCo0 then w v else 0) + (if v ∈ VCo1 then w v else 0) := fun v hv => by
      rcases hVC_part v hv with ⟨t, ht, htu⟩ | hv0 | hv1
      · have hnot0 : v ∉ VCo0 := fun h0 => by
          have hm := (mem_filter.mp ht).2; have hm0 := (mem_filter.mp h0).2
          fin_cases t <;> simp only [c4Vert, mem_gapN] at hm hm0
          · exact hm0.2.2.1.2.2 hm.2.1
          · exact hm0.2.2.1.2.2 hm.1
          · exact hm0.2.2.2.2.2 hm.2.1
          · exact hm0.2.2.2.2.2 hm.1
        have hnot1 : v ∉ VCo1 := fun h1 => by
          have hm := (mem_filter.mp ht).2; have hm1 := (mem_filter.mp h1).2
          fin_cases t <;> simp only [c4Vert, mem_gapN] at hm hm1
          · exact hm1.2.2.1.2.2 hm.1
          · exact hm1.2.2.2.2.2 hm.2.1
          · exact hm1.2.2.2.2.2 hm.1
          · exact hm1.2.2.1.2.2 hm.2.1
        have hiff : ∀ s : Fin 4, v ∈ VCc s ↔ s = t := fun s => ⟨fun hs => htu s hs, fun hs => hs ▸ ht⟩
        fin_cases t <;> simp [hiff, hnot0, hnot1]
      · have hnotc : ∀ t : Fin 4, v ∉ VCc t := fun t ht => by
          have hm := (mem_filter.mp ht).2; have hm0 := (mem_filter.mp hv0).2
          fin_cases t <;> simp only [c4Vert, mem_gapN] at hm hm0
          · exact hm0.2.2.1.2.2 hm.2.1
          · exact hm0.2.2.1.2.2 hm.1
          · exact hm0.2.2.2.2.2 hm.2.1
          · exact hm0.2.2.2.2.2 hm.1
        have hnot1 : v ∉ VCo1 := fun h1 => by
          have hm0 := (mem_filter.mp hv0).2; have hm1 := (mem_filter.mp h1).2
          exact (mem_gapN.mp hm0.2.2.1).2.2 hm1.1
        have h0' : v ∈ VCo0 := hv0
        simp [h0', hnot1, hnotc 0, hnotc 1, hnotc 2, hnotc 3]
      · have hnotc : ∀ t : Fin 4, v ∉ VCc t := fun t ht => by
          have hm := (mem_filter.mp ht).2; have hm1 := (mem_filter.mp hv1).2
          fin_cases t <;> simp only [c4Vert, mem_gapN] at hm hm1
          · exact hm1.2.2.1.2.2 hm.1
          · exact hm1.2.2.2.2.2 hm.2.1
          · exact hm1.2.2.2.2.2 hm.1
          · exact hm1.2.2.1.2.2 hm.2.1
        have hnot0 : v ∉ VCo0 := fun h0 => by
          have hm0 := (mem_filter.mp h0).2; have hm1 := (mem_filter.mp hv1).2
          exact (mem_gapN.mp hm0.2.2.1).2.2 hm1.1
        have h1' : v ∈ VCo1 := hv1
        simp [h1', hnot0, hnotc 0, hnotc 1, hnotc 2, hnotc 3]
    have hsub_eq : ∀ T : Finset V, T ⊆ VC → (∑ v ∈ VC, if v ∈ T then w v else 0) = ∑ v ∈ T, w v := fun T hT => by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hT]
    have hVCc_sub : ∀ t : Fin 4, VCc t ⊆ VC := fun t v hv => by
      have hm := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨(mem_filter.mp hv).1, fun r hr => ?_⟩
      fin_cases t <;> fin_cases r <;> simp only [c4Vert, mem_gapN] at hm hr
      all_goals first | exact hasym _ _ hm.1 hr | exact hasym _ _ hm.2.1 hr
                      | exact hm.2.2.1.2.1 hr | exact hm.2.2.2.2.1 hr
    have hVCo0_sub : VCo0 ⊆ VC := fun v hv => by
      have hm := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨(mem_filter.mp hv).1, fun r hr => ?_⟩
      fin_cases r <;> simp only [c4Vert] at hr
      · exact hasym a0 v hm.1 hr
      · exact (mem_gapN.mp hm.2.2.1).2.1 hr
      · exact hasym a2 v hm.2.1 hr
      · exact (mem_gapN.mp hm.2.2.2).2.1 hr
    have hVCo1_sub : VCo1 ⊆ VC := fun v hv => by
      have hm := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨(mem_filter.mp hv).1, fun r hr => ?_⟩
      fin_cases r <;> simp only [c4Vert] at hr
      · exact (mem_gapN.mp hm.2.2.1).2.1 hr
      · exact hasym a1 v hm.1 hr
      · exact (mem_gapN.mp hm.2.2.2).2.1 hr
      · exact hasym a3 v hm.2.1 hr
    change ∑ v ∈ VC, w v = _
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
        hsub_eq _ (hVCc_sub 0), hsub_eq _ (hVCc_sub 1), hsub_eq _ (hVCc_sub 2), hsub_eq _ (hVCc_sub 3),
        hsub_eq _ hVCo0_sub, hsub_eq _ hVCo1_sub]
  have hW_eq : W = W0 + WB + WC := by
    have hS_w : ∑ v ∈ S, w v = W0 := by
      rw [hS_eq, sum_insert, sum_insert, sum_insert, sum_singleton]
      · ring
      · simp [h2_ne_3]
      · simp [h1_ne_2, h1_ne_3]
      · simp [h1_ne_0.symm, h2_ne_0.symm, h3_ne_0.symm]
    have hcomp_w : ∑ v ∈ univ \ S, w v = WB + WC := by
      have h1 : ∀ v ∈ univ \ S, w v =
          (if v ∈ VB 0 then w v else 0) + (if v ∈ VB 1 then w v else 0) +
          (if v ∈ VB 2 then w v else 0) + (if v ∈ VB 3 then w v else 0) +
          (if v ∈ VC then w v else 0) := fun v hv => by
        rcases hclass v hv with ⟨t, ht, htu⟩ | hvC
        · have hnotC : v ∉ VC := fun hC => (mem_filter.mp hC).2 (t + 1) (mem_filter.mp ht).2.2.1
          have hiff : ∀ s : Fin 4, v ∈ VB s ↔ s = t := fun s => ⟨fun hs => htu s hs, fun hs => hs ▸ ht⟩
          fin_cases t <;> simp [hiff, hnotC]
        · have hnotB : ∀ t : Fin 4, v ∉ VB t := fun t ht => (mem_filter.mp hvC).2 (t + 1) (mem_filter.mp ht).2.2.1
          have hC' : v ∈ VC := hvC
          simp [hC', hnotB 0, hnotB 1, hnotB 2, hnotB 3]
      have hsub_eq : ∀ T : Finset V, T ⊆ univ \ S → (∑ v ∈ univ \ S, if v ∈ T then w v else 0) = ∑ v ∈ T, w v :=
        fun T hT => by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hT]
      have hVB_sub : ∀ t : Fin 4, VB t ⊆ univ \ S := fun _ => filter_subset _ _
      have hVC_sub : VC ⊆ univ \ S := filter_subset _ _
      rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
          hsub_eq _ (hVB_sub 0), hsub_eq _ (hVB_sub 1),
          hsub_eq _ (hVB_sub 2), hsub_eq _ (hVB_sub 3), hsub_eq _ hVC_sub]
    have hsp : (∑ v : V, w v) = (∑ v ∈ S, w v) + ∑ v ∈ univ \ S, w v := by
      rw [add_comm, sum_sdiff (subset_univ S)]
    change ∑ v : V, w v = _; linarith
  have hI_at : ∀ t : Fin 4, ∑ u ∈ inN D (a t), w u = w (a (t + 3)) + wB (t + 3) + wB (t + 2) := by
    intro t
    have hsplit : (∑ u ∈ inN D (a t), w u) =
        (∑ u ∈ inN D (a t) ∩ S, w u) + ∑ u ∈ inN D (a t) ∩ (univ \ S), w u := by
      have hu : inN D (a t) = (inN D (a t) ∩ S) ∪ (inN D (a t) ∩ (univ \ S)) := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have hd : Disjoint (inN D (a t) ∩ S) (inN D (a t) ∩ (univ \ S)) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      conv_lhs => rw [hu, sum_union hd]
    have hS_part : inN D (a t) ∩ S = {a (t + 3)} := by
      ext x; rw [hS_eq]; simp only [mem_inter, mem_inN, mem_insert, mem_singleton]
      fin_cases t <;> simp only [a, c4Vert]
      · constructor
        · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
          · exact absurd hx (hirr _)
          · exact absurd hx (hasym _ _ h01)
          · exact absurd hx hno20
          · rfl
        · rintro rfl; exact ⟨h30, Or.inr (Or.inr (Or.inr rfl))⟩
      · constructor
        · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
          · rfl
          · exact absurd hx (hirr _)
          · exact absurd hx (hasym _ _ h12)
          · exact absurd hx hno31
        · rintro rfl; exact ⟨h01, Or.inl rfl⟩
      · constructor
        · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
          · exact absurd hx hno02
          · rfl
          · exact absurd hx (hirr _)
          · exact absurd hx (hasym _ _ h23)
        · rintro rfl; exact ⟨h12, Or.inr (Or.inl rfl)⟩
      · constructor
        · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
          · exact absurd hx (hasym _ _ h30)
          · exact absurd hx hno13
          · rfl
          · exact absurd hx (hirr _)
        · rintro rfl; exact ⟨h23, Or.inr (Or.inr (Or.inl rfl))⟩
    have hC_part : inN D (a t) ∩ (univ \ S) = VB (t + 3) ∪ VB (t + 2) := by
      ext v; simp only [mem_inter, mem_inN, mem_union]
      constructor
      · rintro ⟨hvt, hvnotS⟩
        rcases hclass v hvnotS with ⟨s, hsB, _⟩ | hvC
        · have hsm := (mem_filter.mp hsB).2
          fin_cases t <;> fin_cases s <;> simp only [a, c4Vert] at hsm hvt ⊢
          all_goals first | exact Or.inl hsB | exact Or.inr hsB
                          | exact absurd hvt (hasym _ _ hsm.1)
                          | exact absurd hvt (mem_gapN.mp hsm.2.2.2).2.1
        · exact absurd hvt ((mem_filter.mp hvC).2 t)
      · rintro (h1 | h2)
        · have hm := (mem_filter.mp h1).2
          refine ⟨?_, (mem_filter.mp h1).1⟩
          convert hm.2.1 using 2; fin_cases t <;> decide
        · have hm := (mem_filter.mp h2).2
          refine ⟨?_, (mem_filter.mp h2).1⟩
          convert hm.2.2.1 using 2; fin_cases t <;> decide
    have hdisjB : Disjoint (VB (t + 3)) (VB (t + 2)) :=
      disjoint_left.mpr fun v h1 h2 => by
        rcases hclass v (mem_filter.mp h1).1 with ⟨s, _, hu⟩ | hvC
        · have e1 := hu (t + 3) h1; have e2 := hu (t + 2) h2
          have : t + 3 = t + 2 := e1.trans e2.symm
          fin_cases t <;> simp at this
        · exact (mem_filter.mp hvC).2 (t + 3 + 1) (mem_filter.mp h1).2.2.1
    rw [hsplit, hS_part, sum_singleton, hC_part, sum_union hdisjB]; ring
  have hO_at : ∀ t : Fin 4, ∑ u ∈ outN D (a t), w u =
      w (a (t + 1)) + wB t + wCc t + wCc (t + 3) + (if t = 0 ∨ t = 2 then O0 else O1) := by
    intro t
    have hsplit : (∑ u ∈ outN D (a t), w u) =
        (∑ u ∈ outN D (a t) ∩ S, w u) + ∑ u ∈ outN D (a t) ∩ (univ \ S), w u := by
      have hu : outN D (a t) = (outN D (a t) ∩ S) ∪ (outN D (a t) ∩ (univ \ S)) := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have hd : Disjoint (outN D (a t) ∩ S) (outN D (a t) ∩ (univ \ S)) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      conv_lhs => rw [hu, sum_union hd]
    have hS_part : outN D (a t) ∩ S = {a (t + 1)} := by
      ext x; rw [hS_eq]; simp only [mem_inter, mem_outN, mem_insert, mem_singleton]
      fin_cases t <;> simp only [a, c4Vert]
      · constructor
        · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
          · exact absurd hx (hirr _)
          · rfl
          · exact absurd hx hno02
          · exact absurd hx (hasym _ _ h30)
        · rintro rfl; exact ⟨h01, Or.inr (Or.inl rfl)⟩
      · constructor
        · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
          · exact absurd hx (hasym _ _ h01)
          · exact absurd hx (hirr _)
          · rfl
          · exact absurd hx hno13
        · rintro rfl; exact ⟨h12, Or.inr (Or.inr (Or.inl rfl))⟩
      · constructor
        · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
          · exact absurd hx hno20
          · exact absurd hx (hasym _ _ h12)
          · exact absurd hx (hirr _)
          · rfl
        · rintro rfl; exact ⟨h23, Or.inr (Or.inr (Or.inr rfl))⟩
      · constructor
        · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
          · rfl
          · exact absurd hx hno31
          · exact absurd hx (hasym _ _ h23)
          · exact absurd hx (hirr _)
        · rintro rfl; exact ⟨h30, Or.inl rfl⟩
    let Opp : Finset V := if t = 0 ∨ t = 2 then VCo0 else VCo1
    have hC_part : outN D (a t) ∩ (univ \ S) = VB t ∪ VCc t ∪ VCc (t + 3) ∪ Opp := by
      ext v; simp only [mem_inter, mem_outN, mem_union, Opp]
      constructor
      · rintro ⟨htv, hvnotS⟩
        rcases hclass v hvnotS with ⟨s, hsB, _⟩ | hvC
        · have hsm := (mem_filter.mp hsB).2
          have hst : s = t := by
            fin_cases t <;> fin_cases s <;> simp only [a, c4Vert] at hsm htv ⊢
            all_goals first | exact absurd htv (hasym _ _ hsm.2.1)
                            | exact absurd htv (hasym _ _ hsm.2.2.1)
                            | exact absurd htv (mem_gapN.mp hsm.2.2.2).2.2
          exact Or.inl (Or.inl (Or.inl (hst ▸ hsB)))
        · rcases hVC_part v hvC with ⟨s, hsC, _⟩ | hv0 | hv1
          · have hsm := (mem_filter.mp hsC).2
            fin_cases t <;> fin_cases s <;> simp only [a, c4Vert, mem_gapN] at hsm htv ⊢
            all_goals first | exact Or.inl (Or.inl (Or.inr hsC)) | exact Or.inl (Or.inr hsC)
                            | exact absurd htv hsm.2.2.1.2.2 | exact absurd htv hsm.2.2.2.2.2
          · have hm0 := (mem_filter.mp hv0).2
            fin_cases t <;> simp only [a, c4Vert] at htv ⊢
            · exact Or.inr hv0
            · exact absurd htv (mem_gapN.mp hm0.2.2.1).2.2
            · exact Or.inr hv0
            · exact absurd htv (mem_gapN.mp hm0.2.2.2).2.2
          · have hm1 := (mem_filter.mp hv1).2
            fin_cases t <;> simp only [a, c4Vert] at htv ⊢
            · exact absurd htv (mem_gapN.mp hm1.2.2.1).2.2
            · exact Or.inr hv1
            · exact absurd htv (mem_gapN.mp hm1.2.2.2).2.2
            · exact Or.inr hv1
      · rintro (((hB | hC1) | hC2) | hO)
        · exact ⟨(mem_filter.mp hB).2.1, (mem_filter.mp hB).1⟩
        · exact ⟨(mem_filter.mp hC1).2.1, (mem_filter.mp hC1).1⟩
        · have hm := (mem_filter.mp hC2).2
          refine ⟨?_, (mem_filter.mp hC2).1⟩
          convert hm.2.1 using 2; fin_cases t <;> decide
        · fin_cases t <;> simp at hO
          · exact ⟨(mem_filter.mp hO).2.1, (mem_filter.mp hO).1⟩
          · exact ⟨(mem_filter.mp hO).2.1, (mem_filter.mp hO).1⟩
          · exact ⟨(mem_filter.mp hO).2.2.1, (mem_filter.mp hO).1⟩
          · exact ⟨(mem_filter.mp hO).2.2.1, (mem_filter.mp hO).1⟩
    have hd1 : Disjoint (VB t) (VCc t) := disjoint_left.mpr fun v h1 h2 => by
      have hm1 := (mem_filter.mp h1).2; have hm2 := (mem_filter.mp h2).2
      exact hasym _ _ hm2.2.1 hm1.2.1
    have hd2 : Disjoint (VB t ∪ VCc t) (VCc (t + 3)) := disjoint_left.mpr fun v h1 h2 => by
      have hm2 := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with hB | hC1
      · have hm1 := (mem_filter.mp hB).2
        fin_cases t <;> simp only [c4Vert] at hm1 hm2
        all_goals exact (mem_gapN.mp hm2.2.2.1).2.1 hm1.2.1
      · have hm1 := (mem_filter.mp hC1).2
        fin_cases t <;> simp only [c4Vert] at hm1 hm2
        all_goals exact (mem_gapN.mp hm2.2.2.1).2.2 hm1.2.1
    have hd3 : Disjoint (VB t ∪ VCc t ∪ VCc (t + 3)) Opp := disjoint_left.mpr fun v h1 hO => by
      rcases mem_union.mp h1 with h12 | hC2
      · rcases mem_union.mp h12 with hB | hC1
        · have hm1 := (mem_filter.mp hB).2
          fin_cases t <;> simp [Opp] at hO <;> simp only [c4Vert] at hm1
          all_goals first | exact (mem_gapN.mp (mem_filter.mp hO).2.2.2.1).2.1 hm1.2.1
                          | exact (mem_gapN.mp (mem_filter.mp hO).2.2.2.2).2.1 hm1.2.1
        · have hm1 := (mem_filter.mp hC1).2
          fin_cases t <;> simp [Opp] at hO <;> simp only [c4Vert] at hm1
          all_goals first | exact (mem_gapN.mp (mem_filter.mp hO).2.2.2.1).2.2 hm1.2.1
                          | exact (mem_gapN.mp (mem_filter.mp hO).2.2.2.2).2.2 hm1.2.1
      · have hm2 := (mem_filter.mp hC2).2
        fin_cases t <;> simp [Opp] at hO <;> simp only [c4Vert] at hm2
        all_goals first | exact (mem_gapN.mp (mem_filter.mp hO).2.2.2.1).2.2 hm2.1
                        | exact (mem_gapN.mp (mem_filter.mp hO).2.2.2.2).2.2 hm2.1
    have hOpp_sum : ∑ u ∈ Opp, w u = if t = 0 ∨ t = 2 then O0 else O1 := by
      dsimp only [Opp]; split_ifs <;> rfl
    rw [hsplit, hS_part, sum_singleton, hC_part, sum_union hd3, sum_union hd2, sum_union hd1, hOpp_sum]
    ring
  have hO_val : ∀ t : Fin 4, ∑ u ∈ outN D (a t), w u = (W + 1 - w (a t)) / 3 := fun t => by
    have := C.heq (a t); change w (a t) + 3 * ∑ u ∈ outN D (a t), w u = W + 1 at this; linarith
  have hI_val : ∀ t : Fin 4, ∑ u ∈ inN D (a t), w u = (W - 2 - w (a t)) / 3 := fun t => by
    have h4 := four_way_sum hf2 w (a t)
    have hZ := hZ0 t
    have hO := hO_val t
    change w (a t) + (∑ u ∈ outN D (a t), w u) + (∑ u ∈ inN D (a t), w u) + (∑ k ∈ gapN D (a t), w k) = W at h4
    linarith
  have hI0 : (W - 2 - w a0) / 3 = w a3 + wB 3 + wB 2 := by have h := hI_at 0; rw [hI_val 0] at h; exact h
  have hI1 : (W - 2 - w a1) / 3 = w a0 + wB 0 + wB 3 := by have h := hI_at 1; rw [hI_val 1] at h; exact h
  have hI2 : (W - 2 - w a2) / 3 = w a1 + wB 1 + wB 0 := by have h := hI_at 2; rw [hI_val 2] at h; exact h
  have hI3 : (W - 2 - w a3) / 3 = w a2 + wB 2 + wB 1 := by have h := hI_at 3; rw [hI_val 3] at h; exact h
  have hO0 : (W + 1 - w a0) / 3 = w a1 + wB 0 + wCc 0 + wCc 3 + O0 := by
    have h := hO_at 0; rw [hO_val 0] at h; simp only [true_or, ↓reduceIte] at h; exact h
  have hO1 : (W + 1 - w a1) / 3 = w a2 + wB 1 + wCc 1 + wCc 0 + O1 := by
    have h := hO_at 1; rw [hO_val 1] at h
    simp only [show ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) by decide, ↓reduceIte] at h; exact h
  have hO2 : (W + 1 - w a2) / 3 = w a3 + wB 2 + wCc 2 + wCc 1 + O0 := by
    have h := hO_at 2; rw [hO_val 2] at h; simp only [or_true, ↓reduceIte] at h; exact h
  have hO3 : (W + 1 - w a3) / 3 = w a0 + wB 3 + wCc 3 + wCc 2 + O1 := by
    have h := hO_at 3; rw [hO_val 3] at h
    simp only [show ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) by decide, ↓reduceIte] at h; exact h
  have hW0_def : W0 = w a0 + w a1 + w a2 + w a3 := rfl
  have hWB_def : WB = wB 0 + wB 1 + wB 2 + wB 3 := rfl
  have h2WC : 2 * WC = WB + 4 := by linarith
  have hW0_bal : w a0 + w a2 = w a1 + w a3 := by linarith
  have hWB_nn : 0 ≤ WB := by
    have : ∀ t : Fin 4, 0 ≤ wB t := fun t => sum_nonneg fun v _ => (C.hw_pos v).le
    linarith [this 0, this 1, this 2, this 3]
  have hWC_pos : 0 < WC := by linarith
  have hVC_ne : VC.Nonempty := by
    by_contra hemp
    have h0 : WC = 0 := by dsimp only [WC]; rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty]
    linarith
  have hVC_ssub : VC ⊂ univ := ⟨subset_univ VC, fun h => (mem_sdiff.mp (mem_filter.mp (h (mem_univ a0))).1).2 ha0⟩
  obtain ⟨c, hcVC, hc_le⟩ := C.hsub VC hVC_ne hVC_ssub w (fun v _ => C.hw_pos v)
  have hc_out_split : (∑ u ∈ outN D c, w u) = (∑ u ∈ outN D c ∩ VC, w u) + ∑ u ∈ outN D c \ VC, w u := by
    have heq : outN D c \ (outN D c ∩ VC) = outN D c \ VC := by ext u; simp [mem_sdiff]
    rw [add_comm, ← heq, sum_sdiff inter_subset_left]
  have hc_ext : W0 + WB + 1 ≤ 3 * ∑ u ∈ outN D c \ VC, w u := by
    have := C.heq c; change w c + 3 * ∑ u ∈ outN D c, w u = W + 1 at this
    change w c + 3 * ∑ u ∈ outN D c ∩ VC, w u ≤ WC at hc_le; linarith
  have hW0_ge2 : 2 ≤ W0 := by
    linarith [shiftCore_weight_ge_half C a0, shiftCore_weight_ge_half C a1,
              shiftCore_weight_ge_half C a2, shiftCore_weight_ge_half C a3]
  have hkill_opp : ∀ (OppSet : Finset V) (OppVal : ℝ),
      OppVal = ∑ v ∈ OppSet, w v →
      OppSet ⊆ VC →
      (∀ {x : V}, x ∈ OppSet → outN D x ⊆ VC) →
      WB + W0 + 4 < 6 * OppVal → False := fun OppSet OppVal hval hsubVC houtVC hgt => by
    have hOpp_pos : 0 < OppVal := by linarith
    have hOpp_ne : OppSet.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hval; linarith
    have hOpp_ssub : OppSet ⊂ univ :=
      ⟨subset_univ _, fun h => (mem_sdiff.mp (mem_filter.mp (hsubVC (h (mem_univ a0)))).1).2 ha0⟩
    obtain ⟨c', hc', hc'_le⟩ := C.hsub OppSet hOpp_ne hOpp_ssub w (fun v _ => C.hw_pos v)
    have hsplit' : (∑ u ∈ outN D c', w u) = (∑ u ∈ outN D c' ∩ OppSet, w u) + ∑ u ∈ outN D c' \ OppSet, w u := by
      have heq : outN D c' \ (outN D c' ∩ OppSet) = outN D c' \ OppSet := by ext u; simp [mem_sdiff]
      rw [add_comm, ← heq, sum_sdiff inter_subset_left]
    have hdiff_sub : outN D c' \ OppSet ⊆ VC \ OppSet := fun u hu =>
      mem_sdiff.mpr ⟨houtVC hc' (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
    have hdiff_le : (∑ u ∈ outN D c' \ OppSet, w u) ≤ WC - OppVal := by
      have h1 := sum_le_sum_of_subset_of_nonneg hdiff_sub fun u _ _ => (C.hw_pos u).le
      have h2 : ∑ u ∈ VC \ OppSet, w u = WC - OppVal := by
        have := sum_sdiff hsubVC (f := w); change _ + _ = WC at this; linarith
      linarith
    have heqc' := C.heq c'; change w c' + 3 * ∑ u ∈ outN D c', w u = W + 1 at heqc'
    linarith
  rcases hVC_part c hcVC with ⟨t, hct, _⟩ | hc0 | hc1
  · have h3wB : W0 + WB + 1 ≤ 3 * wB (t + 1) := by
      have hle := sum_le_sum_of_subset_of_nonneg (hVCc_out t hct) fun u _ _ => (C.hw_pos u).le
      linarith
    have hwa0 := C.hw_pos a0; have hwa1 := C.hw_pos a1; have hwa2 := C.hw_pos a2; have hwa3 := C.hw_pos a3
    have hO0_nn : 0 ≤ O0 := sum_nonneg fun v _ => (C.hw_pos v).le
    have hO1_nn : 0 ≤ O1 := sum_nonneg fun v _ => (C.hw_pos v).le
    have hVCo0_sub : VCo0 ⊆ VC := fun v hv => by
      have hm := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨(mem_filter.mp hv).1, fun r hr => ?_⟩
      fin_cases r <;> simp only [c4Vert] at hr
      · exact hasym a0 v hm.1 hr
      · exact (mem_gapN.mp hm.2.2.1).2.1 hr
      · exact hasym a2 v hm.2.1 hr
      · exact (mem_gapN.mp hm.2.2.2).2.1 hr
    have hVCo1_sub : VCo1 ⊆ VC := fun v hv => by
      have hm := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨(mem_filter.mp hv).1, fun r hr => ?_⟩
      fin_cases r <;> simp only [c4Vert] at hr
      · exact (mem_gapN.mp hm.2.2.1).2.1 hr
      · exact hasym a1 v hm.1 hr
      · exact (mem_gapN.mp hm.2.2.2).2.1 hr
      · exact hasym a3 v hm.2.1 hr
    fin_cases t
    · have h3wB1 : W0 + WB + 1 ≤ 3 * wB 1 := h3wB
      have hgt : WB + W0 + 4 < 6 * O0 := by linarith
      exact hkill_opp VCo0 O0 rfl hVCo0_sub hVCo0_out hgt
    · have h3wB2 : W0 + WB + 1 ≤ 3 * wB 2 := h3wB
      have hgt : WB + W0 + 4 < 6 * O1 := by linarith
      exact hkill_opp VCo1 O1 rfl hVCo1_sub hVCo1_out hgt
    · have h3wB3 : W0 + WB + 1 ≤ 3 * wB 3 := h3wB
      have hgt : WB + W0 + 4 < 6 * O0 := by linarith
      exact hkill_opp VCo0 O0 rfl hVCo0_sub hVCo0_out hgt
    · have h3wB0 : W0 + WB + 1 ≤ 3 * wB 0 := h3wB
      have hgt : WB + W0 + 4 < 6 * O1 := by linarith
      exact hkill_opp VCo1 O1 rfl hVCo1_sub hVCo1_out hgt
  · have hemp : outN D c \ VC = ∅ := sdiff_eq_empty_iff_subset.mpr (hVCo0_out hc0)
    rw [hemp, sum_empty, mul_zero] at hc_ext; linarith
  · have hemp : outN D c \ VC = ∅ := sdiff_eq_empty_iff_subset.mpr (hVCo1_out hc1)
    rw [hemp, sum_empty, mul_zero] at hc_ext; linarith

/-- **Unconditional Kill of `|S| = 4` (`S ≅ C₄`, ZERO Symmetry Assumptions!):**
NO strongly connected `ShiftCore D w` with `D_v ≥ -1` everywhere can have a Farkas--Seymour
distribution supported on `4` vertices! -/
theorem shiftCore_inDeg_ge_neg_one_card_ne_four [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (hsc : IsStronglyConnected D)
    (hDge : ∀ v : V, (∑ k ∈ gapN D v, w k) ≤ ∑ j ∈ outN D v, w j)
    {p : V → ℝ} (hp_nn : ∀ v, 0 ≤ p v) (hp_sum : ∑ v : V, p v = 1)
    (hp_fs : ∀ v : V, (∑ u ∈ inN D v, p u) ≤ ∑ u ∈ gapN D v, p u) :
    (univ.filter fun u : V => 0 < p u).card ≠ 4 := by
  intro hcard4
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ a b c, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri C.hf
  have ⟨hpeq, h4p, hsupp_Z0, _, hVA_empty, _, _⟩ :=
    shiftCore_inDeg_ge_neg_one_farkas_core C hsc hDge hp_nn hp_sum hp_fs
  let S : Finset V := univ.filter fun u : V => 0 < p u
  have hScard : S.card = 4 := hcard4
  have hSne : S.Nonempty := card_pos.mp (by omega)
  -- Extract the exact 4-cycle a : Fin 4 → V with S = {a 0, a 1, a 2, a 3} and D (a t) (a (t+1))!
  obtain ⟨a0, ha0⟩ := hSne
  obtain ⟨a3, ha3⟩ := hVA_empty a0
  have ha3S : a3 ∈ S := (mem_inter.mp ha3).2; have h30 : D a3 a0 := mem_inN.mp (mem_inter.mp ha3).1
  obtain ⟨a2, ha2⟩ := hVA_empty a3
  have ha2S : a2 ∈ S := (mem_inter.mp ha2).2; have h23 : D a2 a3 := mem_inN.mp (mem_inter.mp ha2).1
  obtain ⟨a1, ha1⟩ := hVA_empty a2
  have ha1S : a1 ∈ S := (mem_inter.mp ha1).2; have h12 : D a1 a2 := mem_inN.mp (mem_inter.mp ha1).1
  have h3_ne_0 : a3 ≠ a0 := fun h => hirr a0 (h ▸ h30)
  have h2_ne_3 : a2 ≠ a3 := fun h => hirr a3 (h ▸ h23)
  have h2_ne_0 : a2 ≠ a0 := fun h => hasym a3 a0 h30 (h ▸ h23)
  have h1_ne_2 : a1 ≠ a2 := fun h => hirr a2 (h ▸ h12)
  have h1_ne_3 : a1 ≠ a3 := fun h => hasym a2 a3 h23 (h ▸ h12)
  have h1_ne_0 : a1 ≠ a0 := fun h => hnotri a0 a2 a3 (h ▸ h12) h23 h30
  have hS_eq : S = {a0, a1, a2, a3} := by
    have hsub : ({a0, a1, a2, a3} : Finset V) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({a0, a1, a2, a3} : Finset V).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h2_ne_3]
      · simp [h1_ne_2, h1_ne_3]
      · simp [h1_ne_0.symm, h2_ne_0.symm, h3_ne_0.symm]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  -- a0 → a1 forced by inN a1 ∩ S nonempty!
  have h01 : D a0 a1 := by
    obtain ⟨x, hx⟩ := hVA_empty a1
    have hxS : x ∈ S := (mem_inter.mp hx).2
    have hx1 : D x a1 := mem_inN.mp (mem_inter.mp hx).1
    rw [hS_eq] at hxS; simp only [mem_insert, mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl
    · exact hx1
    · exact absurd hx1 (hirr _)
    · exact absurd hx1 (hasym _ _ h12)
    · exact absurd hx1 (hnotri _ _ _ h12 h23)
  -- Zero chords on C4!
  have hno02 : ¬ D a0 a2 := fun h => hnotri a0 a2 a3 h h23 h30
  have hno20 : ¬ D a2 a0 := fun h => hnotri a0 a1 a2 h01 h12 h
  have hno13 : ¬ D a1 a3 := fun h => hnotri a1 a3 a0 h h30 h01
  have hno31 : ¬ D a3 a1 := fun h => hnotri a1 a2 a3 h12 h23 h
  -- Define indexed cycle a : Fin 4 → V via c4Vert!
  let a : Fin 4 → V := c4Vert a0 a1 a2 a3
  have ha_inj : Function.Injective a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [a, c4Vert] at hij ⊢
    all_goals first | exact absurd hij h1_ne_0.symm | exact absurd hij h2_ne_0.symm
                    | exact absurd hij h3_ne_0.symm | exact absurd hij h1_ne_0
                    | exact absurd hij h1_ne_2 | exact absurd hij h1_ne_3
                    | exact absurd hij h2_ne_0 | exact absurd hij h1_ne_2.symm
                    | exact absurd hij h2_ne_3 | exact absurd hij h3_ne_0
                    | exact absurd hij h1_ne_3.symm | exact absurd hij h2_ne_3.symm
  have ha_memS : ∀ t : Fin 4, a t ∈ S := fun t => by fin_cases t <;> assumption
  have ha_arc : ∀ t : Fin 4, D (a t) (a (t + 1)) := fun t => by fin_cases t <;> assumption
  have ha_gap : ∀ t : Fin 4, a (t + 2) ∈ gapN D (a t) := fun t => by
    fin_cases t <;> refine mem_gapN.mpr ⟨?_, ?_, ?_⟩
    · exact h2_ne_0
    · exact hno02
    · exact hno20
    · exact h1_ne_3.symm
    · exact hno13
    · exact hno31
    · exact h2_ne_0.symm
    · exact hno20
    · exact hno02
    · exact h1_ne_3
    · exact hno31
    · exact hno13
  have hp_zero_out : ∀ v : V, v ∉ S → p v = 0 := fun v hv => by
    have hle : p v ≤ 0 := by by_contra hpos; push Not at hpos; exact hv (mem_filter.mpr ⟨mem_univ v, hpos⟩)
    exact le_antisymm hle (hp_nn v)
  have hsum_on_S : ∀ A : Finset V, (∑ u ∈ A, p u) = ∑ t : Fin 4, if a t ∈ A then p (a t) else 0 := fun A => by
    have h1 : (∑ u ∈ A, p u) = ∑ u ∈ S, if u ∈ A then p u else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_comm]
      exact (sum_subset inter_subset_left fun u _ hu =>
        hp_zero_out u fun huS => hu (mem_inter.mpr ⟨by assumption, huS⟩)).symm
    rw [h1, hS_eq]
    have h2 : ({a0, a1, a2, a3} : Finset V) = univ.image a := by
      ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [a, c4Vert]
    rw [h2, sum_image (fun i _ j _ hij => ha_inj hij)]
  -- Step 1: p (a t) = 1 / 4 for all t : Fin 4!
  have hp_quarter : ∀ t : Fin 4, p (a t) = 1 / 4 := by
    have hsum1 : p a0 + p a1 + p a2 + p a3 = 1 := by
      have h := hsum_on_S univ; rw [hp_sum] at h
      simp only [mem_univ, ↓reduceIte, Fin.sum_univ_four, a, c4Vert] at h; linarith
    have heq_t : ∀ t : Fin 4, p (a (t + 2)) = p (a (t + 3)) := fun t => by
      have h := hpeq (a t); rw [hsum_on_S (gapN D (a t)), hsum_on_S (inN D (a t))] at h
      fin_cases t
      · simp [a, c4Vert, Fin.sum_univ_four, mem_gapN, mem_inN, hirr, h01, h30, hasym _ _ h01, hasym _ _ h30, hno02, hno20, h2_ne_0] at h
        simpa [a, c4Vert] using h
      · simp [a, c4Vert, Fin.sum_univ_four, mem_gapN, mem_inN, hirr, h01, h12, hasym _ _ h12, hasym _ _ h01, hno13, hno31, h1_ne_3.symm] at h
        simpa [a, c4Vert] using h
      · simp [a, c4Vert, Fin.sum_univ_four, mem_gapN, mem_inN, hirr, h12, h23, hasym _ _ h23, hasym _ _ h12, hno02, hno20, h2_ne_0.symm] at h
        simpa [a, c4Vert] using h
      · simp [a, c4Vert, Fin.sum_univ_four, mem_gapN, mem_inN, hirr, h23, h30, hasym _ _ h30, hasym _ _ h23, hno13, hno31, h1_ne_3] at h
        simpa [a, c4Vert] using h
    have h0' : p a2 = p a3 := heq_t 0
    have h1' : p a3 = p a0 := heq_t 1
    have h2' : p a0 = p a1 := heq_t 2
    intro t; fin_cases t <;> dsimp only [a, c4Vert] <;> linarith
  -- Step 2: Classify every v ∉ S into Type B (V_B t) and Type C (V_C t, V_Copp0, V_Copp1)!
  let VB : Fin 4 → Finset V := c4VB D S a0 a1 a2 a3
  let VCc : Fin 4 → Finset V := c4VCc D S a0 a1 a2 a3
  let VCo0 : Finset V := c4VCo0 D S a0 a1 a2 a3
  let VCo1 : Finset V := c4VCo1 D S a0 a1 a2 a3
  let VC : Finset V := c4VC D S a0 a1 a2 a3
  -- Key classification lemma for EVERY v ∈ univ \ S!
  have hclass : ∀ v ∈ univ \ S,
      (∃! t : Fin 4, v ∈ VB t) ∨ (v ∈ VC) := by
    intro v hv
    have hvnotS : v ∉ S := (mem_sdiff.mp hv).2
    have hI_eq_Z : (∑ t : Fin 4, if D (a t) v then (1 : ℝ) else 0) =
        ∑ t : Fin 4, if a t ∈ gapN D v then (1 : ℝ) else 0 := by
      have h := hpeq v
      rw [hsum_on_S (gapN D v), hsum_on_S (inN D v)] at h
      have hpt1 : ∀ t : Fin 4, (if a t ∈ gapN D v then p (a t) else 0) = (1 / 4 : ℝ) * (if a t ∈ gapN D v then 1 else 0) :=
        fun t => by rw [hp_quarter t]; split_ifs <;> ring
      have hpt2 : ∀ t : Fin 4, (if a t ∈ inN D v then p (a t) else 0) = (1 / 4 : ℝ) * (if D (a t) v then 1 else 0) :=
        fun t => by rw [hp_quarter t]; simp only [mem_inN]; split_ifs <;> ring
      simp_rw [hpt1, hpt2, ← mul_sum] at h; linarith
    have h4_cnt : (∑ t : Fin 4, if D v (a t) then (1 : ℝ) else 0) +
        2 * (∑ t : Fin 4, if D (a t) v then (1 : ℝ) else 0) = 4 := by
      have h := h4p v; rw [hp_zero_out v hvnotS, zero_add, hsum_on_S (outN D v), hsum_on_S (inN D v)] at h
      have hpt1 : ∀ t : Fin 4, (if a t ∈ outN D v then p (a t) else 0) = (1 / 4 : ℝ) * (if D v (a t) then 1 else 0) :=
        fun t => by rw [hp_quarter t]; simp only [mem_outN]; split_ifs <;> ring
      have hpt2 : ∀ t : Fin 4, (if a t ∈ inN D v then p (a t) else 0) = (1 / 4 : ℝ) * (if D (a t) v then 1 else 0) :=
        fun t => by rw [hp_quarter t]; simp only [mem_inN]; split_ifs <;> ring
      simp_rw [hpt1, hpt2, ← mul_sum] at h; linarith
    have hI_pos : 0 < ∑ t : Fin 4, if D (a t) v then (1 : ℝ) else 0 := by
      obtain ⟨u, hu⟩ := hVA_empty v
      have huS : u ∈ S := (mem_inter.mp hu).2
      have huv : D u v := mem_inN.mp (mem_inter.mp hu).1
      rw [hS_eq] at huS; simp only [mem_insert, mem_singleton] at huS
      have hmem : ∃ t : Fin 4, D (a t) v := by
        rcases huS with rfl | rfl | rfl | rfl
        · exact ⟨0, huv⟩
        · exact ⟨1, huv⟩
        · exact ⟨2, huv⟩
        · exact ⟨3, huv⟩
      obtain ⟨t0, ht0⟩ := hmem
      exact lt_of_lt_of_le (by simp [ht0]) (single_le_sum (fun t _ => by split_ifs <;> norm_num) (mem_univ t0))
    -- Note each term in ∑_t is 0 or 1, so sum I ∈ {1, 2}!
    by_cases hO0 : ∀ t : Fin 4, ¬ D v (a t)
    · exact Or.inr (mem_filter.mpr ⟨hv, hO0⟩)
    · left
      push Not at hO0
      -- Since ∃ t, D v (a t), sum O ≥ 1, so 2 * sum I ≤ 3 -> sum I = 1 and sum O = 2!
      have hI_eq1 : ∃! t : Fin 4, D (a t) v := by
        -- Prove sum I = 1 (can't be ≥ 2 because sum O ≥ 1 gives 2 * sum I + sum O ≥ 5 > 4)!
        obtain ⟨tO, htO⟩ := hO0
        have hO_ge1 : (1 : ℝ) ≤ ∑ t : Fin 4, if D v (a t) then (1 : ℝ) else 0 :=
          le_trans (by simp [htO]) (single_le_sum (fun t _ => by split_ifs <;> norm_num) (mem_univ tO))
        have hI_lt2 : (∑ t : Fin 4, if D (a t) v then (1 : ℝ) else 0) < 2 := by linarith
        have hexI : ∃ t : Fin 4, D (a t) v := by
          by_contra hall; push Not at hall
          have : (∑ t : Fin 4, if D (a t) v then (1 : ℝ) else 0) = 0 := sum_eq_zero fun t _ => by simp [hall t]
          linarith
        obtain ⟨t1, ht1⟩ := hexI
        refine ⟨t1, ht1, fun t2 ht2 => ?_⟩
        by_contra hne
        have h2 : (2 : ℝ) ≤ ∑ t : Fin 4, if D (a t) v then (1 : ℝ) else 0 := by
          have hsub : ({t1, t2} : Finset (Fin 4)) ⊆ univ := subset_univ _
          have hle : (∑ t ∈ ({t1, t2} : Finset (Fin 4)), if D (a t) v then (1 : ℝ) else 0) ≤
              ∑ t : Fin 4, if D (a t) v then (1 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => by split_ifs <;> norm_num
          rw [sum_pair (Ne.symm hne)] at hle; simp only [ht1, ht2, ↓reduceIte] at hle; linarith
        linarith
      obtain ⟨t, htI, ht_uniq⟩ := hI_eq1
      have hnot_other : ∀ s : Fin 4, s ≠ t → ¬ D (a s) v := fun s hne hs => hne (ht_uniq s hs)
      have h3gap : a (t + 3) ∈ gapN D v := by
        refine mem_gapN.mpr ⟨fun h => hvnotS (h ▸ ha_memS (t + 3)), ?_, ?_⟩
        · intro hdv; exact hnotri (a (t + 3)) (a t) v (by convert ha_arc (t + 3) using 2; fin_cases t <;> decide) htI hdv
        · exact hnot_other (t + 3) (by fin_cases t <;> decide)
      have hZ_sum1 : (∑ s : Fin 4, if a s ∈ gapN D v then (1 : ℝ) else 0) = 1 := by
        rw [← hI_eq_Z]
        have : ∑ s : Fin 4, (if D (a s) v then (1 : ℝ) else 0) = if D (a t) v then 1 else 0 :=
          sum_eq_single t (fun s _ hne => by simp [hnot_other s hne]) (fun h => absurd (mem_univ t) h)
        rw [this]; simp [htI]
      have hnot_gap : ∀ s : Fin 4, s ≠ t + 3 → a s ∉ gapN D v := fun s hne hs => by
        have h2 : (2 : ℝ) ≤ ∑ r : Fin 4, if a r ∈ gapN D v then (1 : ℝ) else 0 := by
          have hle : (∑ r ∈ ({t + 3, s} : Finset (Fin 4)), if a r ∈ gapN D v then (1 : ℝ) else 0) ≤
              ∑ r : Fin 4, if a r ∈ gapN D v then (1 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ ({t + 3, s} : Finset (Fin 4)))
              fun r _ _ => by split_ifs <;> norm_num
          rw [sum_pair (Ne.symm hne)] at hle; simp only [h3gap, hs, ↓reduceIte] at hle; linarith
        linarith
      have hout1 : D v (a (t + 1)) := by
        by_contra hno
        exact hnot_gap (t + 1) (by fin_cases t <;> decide)
          (mem_gapN.mpr ⟨fun h => hvnotS (h ▸ ha_memS (t + 1)), hno, hnot_other (t + 1) (by fin_cases t <;> decide)⟩)
      have hout2 : D v (a (t + 2)) := by
        by_contra hno
        exact hnot_gap (t + 2) (by fin_cases t <;> decide)
          (mem_gapN.mpr ⟨fun h => hvnotS (h ▸ ha_memS (t + 2)), hno, hnot_other (t + 2) (by fin_cases t <;> decide)⟩)
      refine ⟨t, mem_filter.mpr ⟨hv, htI, hout1, hout2, h3gap⟩, fun s hs => ?_⟩
      exact ht_uniq s (mem_filter.mp hs).2.1
  -- Partition VC into the 6 disjoint subtypes VCc 0..3, VCo0, VCo1!
  have hVC_part : ∀ v ∈ VC,
      (∃! t : Fin 4, v ∈ VCc t) ∨ (v ∈ VCo0) ∨ (v ∈ VCo1) := by
    intro v hv
    have hvnotS : v ∉ S := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hnoO : ∀ t : Fin 4, ¬ D v (a t) := (mem_filter.mp hv).2
    have hI2 : (∑ t : Fin 4, if D (a t) v then (1 : ℝ) else 0) = 2 := by
      have h := h4p v; rw [hp_zero_out v hvnotS, zero_add, hsum_on_S (outN D v), hsum_on_S (inN D v)] at h
      have hO0 : ∑ t : Fin 4, (if a t ∈ outN D v then p (a t) else 0) = 0 :=
        sum_eq_zero fun t _ => by simp [mem_outN, hnoO t]
      have hpt2 : ∀ t : Fin 4, (if a t ∈ inN D v then p (a t) else 0) = (1 / 4 : ℝ) * (if D (a t) v then 1 else 0) :=
        fun t => by rw [hp_quarter t]; simp only [mem_inN]; split_ifs <;> ring
      rw [hO0, zero_add] at h; simp_rw [hpt2, ← mul_sum] at h; linarith
    have hgap_of_notI : ∀ t : Fin 4, ¬ D (a t) v → a t ∈ gapN D v := fun t hno =>
      mem_gapN.mpr ⟨fun h => hvnotS (h ▸ ha_memS t), hnoO t, hno⟩
    simp only [Fin.sum_univ_four, a, c4Vert] at hI2
    have hv' : v ∈ univ \ S := (mem_filter.mp hv).1
    by_cases d0 : D a0 v <;> by_cases d1 : D a1 v <;> by_cases d2 : D a2 v <;> by_cases d3 : D a3 v
    all_goals simp [d0, d1, d2, d3] at hI2; try linarith
    · left; refine ⟨0, mem_filter.mpr ⟨hv', d0, d1, hgap_of_notI 2 d2, hgap_of_notI 3 d3⟩, fun t ht => ?_⟩
      have hm := (mem_filter.mp ht).2; fin_cases t <;> simp only [c4Vert] at hm <;> first | rfl | exact absurd hm.1 d2 | exact absurd hm.2.1 d2 | exact absurd hm.1 d3
    · right; left; exact mem_filter.mpr ⟨hv', d0, d2, hgap_of_notI 1 d1, hgap_of_notI 3 d3⟩
    · left; refine ⟨3, mem_filter.mpr ⟨hv', d3, d0, hgap_of_notI 1 d1, hgap_of_notI 2 d2⟩, fun t ht => ?_⟩
      have hm := (mem_filter.mp ht).2; fin_cases t <;> simp only [c4Vert] at hm <;> first | rfl | exact absurd hm.1 d1 | exact absurd hm.2.1 d1 | exact absurd hm.1 d2
    · left; refine ⟨1, mem_filter.mpr ⟨hv', d1, d2, hgap_of_notI 3 d3, hgap_of_notI 0 d0⟩, fun t ht => ?_⟩
      have hm := (mem_filter.mp ht).2; fin_cases t <;> simp only [c4Vert] at hm <;> first | rfl | exact absurd hm.1 d0 | exact absurd hm.2.1 d0 | exact absurd hm.2.1 d3
    · right; right; exact mem_filter.mpr ⟨hv', d1, d3, hgap_of_notI 0 d0, hgap_of_notI 2 d2⟩
    · left; refine ⟨2, mem_filter.mpr ⟨hv', d2, d3, hgap_of_notI 0 d0, hgap_of_notI 1 d1⟩, fun t ht => ?_⟩
      have hm := (mem_filter.mp ht).2; fin_cases t <;> simp only [c4Vert] at hm <;> first | rfl | exact absurd hm.1 d0 | exact absurd hm.2.1 d0 | exact absurd hm.1 d1
  -- Step 3: Exact external out-arc constraints on VCc t and VCo0 / VCo1 by 3-freeness!
  have hVCc_out : ∀ (t : Fin 4) {c : V}, c ∈ VCc t → outN D c \ VC ⊆ VB (t + 1) := by
    intro t c hc x hx
    obtain ⟨hxO, hxnotC⟩ := mem_sdiff.mp hx
    have hcx : D c x := mem_outN.mp hxO
    have hc_mem := (mem_filter.mp hc).2
    have hxnotS : x ∉ S := fun hxS => by
      rw [hS_eq] at hxS; simp only [mem_insert, mem_singleton] at hxS
      have hnoO : ∀ r : Fin 4, ¬ D c (a r) := fun r hcr => by
        fin_cases t <;> fin_cases r
        all_goals simp only [a, c4Vert, mem_gapN] at hc_mem hcr
        all_goals first | exact hasym _ _ hc_mem.1 hcr | exact hasym _ _ hc_mem.2.1 hcr
                        | exact hc_mem.2.2.1.2.1 hcr | exact hc_mem.2.2.2.2.1 hcr
      rcases hxS with rfl | rfl | rfl | rfl
      · exact hnoO 0 hcx
      · exact hnoO 1 hcx
      · exact hnoO 2 hcx
      · exact hnoO 3 hcx
    rcases hclass x (mem_sdiff.mpr ⟨mem_univ x, hxnotS⟩) with ⟨s, hsB, _⟩ | hxC
    · have hs_eq : s = t + 1 := by
        have hsm := (mem_filter.mp hsB).2
        fin_cases t <;> fin_cases s
        all_goals simp only [c4Vert] at hc_mem hsm ⊢
        all_goals first | rfl | exact absurd hsm.2.2.1 (hnotri _ _ _ hc_mem.1 hcx)
                        | exact absurd hsm.2.1 (hnotri _ _ _ hc_mem.1 hcx)
                        | exact absurd hsm.2.1 (hnotri _ _ _ hc_mem.2.1 hcx)
      exact hs_eq ▸ hsB
    · exact absurd hxC hxnotC
  have hVCo0_out : ∀ {c : V}, c ∈ VCo0 → outN D c ⊆ VC := by
    intro c hc x hxO
    have hcx : D c x := mem_outN.mp hxO
    have hcm := (mem_filter.mp hc).2
    have hxnotS : x ∉ S := fun hxS => by
      rw [hS_eq] at hxS; simp only [mem_insert, mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl
      · exact hasym _ _ hcm.1 hcx
      · exact (mem_gapN.mp hcm.2.2.1).2.1 hcx
      · exact hasym _ _ hcm.2.1 hcx
      · exact (mem_gapN.mp hcm.2.2.2).2.1 hcx
    rcases hclass x (mem_sdiff.mpr ⟨mem_univ x, hxnotS⟩) with ⟨s, hsB, _⟩ | hxC
    · have hsm := (mem_filter.mp hsB).2
      fin_cases s <;> simp only [c4Vert] at hsm
      · exact absurd hsm.2.2.1 (hnotri a2 c x hcm.2.1 hcx)
      · exact absurd hsm.2.1 (hnotri a2 c x hcm.2.1 hcx)
      · exact absurd hsm.2.2.1 (hnotri a0 c x hcm.1 hcx)
      · exact absurd hsm.2.1 (hnotri a0 c x hcm.1 hcx)
    · exact hxC
  have hVCo1_out : ∀ {c : V}, c ∈ VCo1 → outN D c ⊆ VC := by
    intro c hc x hxO
    have hcx : D c x := mem_outN.mp hxO
    have hcm := (mem_filter.mp hc).2
    have hxnotS : x ∉ S := fun hxS => by
      rw [hS_eq] at hxS; simp only [mem_insert, mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl
      · exact (mem_gapN.mp hcm.2.2.1).2.1 hcx
      · exact hasym _ _ hcm.1 hcx
      · exact (mem_gapN.mp hcm.2.2.2).2.1 hcx
      · exact hasym _ _ hcm.2.1 hcx
    rcases hclass x (mem_sdiff.mpr ⟨mem_univ x, hxnotS⟩) with ⟨s, hsB, _⟩ | hxC
    · have hsm := (mem_filter.mp hsB).2
      fin_cases s <;> simp only [c4Vert] at hsm
      · exact absurd hsm.2.1 (hnotri a1 c x hcm.1 hcx)
      · exact absurd hsm.2.2.1 (hnotri a3 c x hcm.2.1 hcx)
      · exact absurd hsm.2.1 (hnotri a3 c x hcm.2.1 hcx)
      · exact absurd hsm.2.2.1 (hnotri a1 c x hcm.1 hcx)
    · exact hxC
  exact shiftCore_C4_close C ha0 hS_eq h1_ne_0 h2_ne_0 h3_ne_0 h1_ne_2 h1_ne_3 h2_ne_3
    h01 h12 h23 h30 hno02 hno20 hno13 hno31
    (fun t => hsupp_Z0 (a t) (mem_filter.mp (ha_memS t)).2)
    hclass hVC_part hVCc_out hVCo0_out hVCo1_out

/-- Private helper: any `4`-cycle `C₄` plus a `5`th vertex `x` with `a0 → x` cannot carry a
strictly positive `p(gapN) = p(inN)` distribution on `5` vertices! -/
private lemma threeFree_card_five_kill_C4 {D : V → V → Prop} [DecidableRel D]
    (hf3 : IsQFree D 3) {S : Finset V} {p : V → ℝ}
    (hp_pos : ∀ u ∈ S, 0 < p u)
    (hpeq : ∀ u ∈ S, (∑ v ∈ gapN D u ∩ S, p v) = ∑ v ∈ inN D u ∩ S, p v)
    (a0 a1 a2 a3 x : V)
    (hSeq : S = {a0, a1, a2, a3, x})
    (h01n : a0 ≠ a1) (h02n : a0 ≠ a2) (h03n : a0 ≠ a3) (h0xn : a0 ≠ x)
    (h12n : a1 ≠ a2) (h13n : a1 ≠ a3) (h1xn : a1 ≠ x)
    (h23n : a2 ≠ a3) (h2xn : a2 ≠ x) (h3xn : a3 ≠ x)
    (h01 : D a0 a1) (h12 : D a1 a2) (h23 : D a2 a3) (h30 : D a3 a0) (h0x : D a0 x) : False := by
  have hf2 : IsQFree D 2 := fun t ht hle => hf3 t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ a b c, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri hf3
  have hno02 : ¬ D a0 a2 := fun h => hnotri a0 a2 a3 h h23 h30
  have hno20 : ¬ D a2 a0 := fun h => hnotri a0 a1 a2 h01 h12 h
  have hno13 : ¬ D a1 a3 := fun h => hnotri a1 a3 a0 h h30 h01
  have hno31 : ¬ D a3 a1 := fun h => hnotri a1 a2 a3 h12 h23 h
  have hnox3 : ¬ D x a3 := fun h => hnotri a3 a0 x h30 h0x h
  have hmem : ∀ u, u ∈ ({a0, a1, a2, a3, x} : Finset V) → u ∈ S := fun u hu => hSeq.symm ▸ hu
  have hp0 : 0 < p a0 := hp_pos a0 (hmem a0 (by simp))
  have hp1 : 0 < p a1 := hp_pos a1 (hmem a1 (by simp))
  have hp2 : 0 < p a2 := hp_pos a2 (hmem a2 (by simp))
  have hp3 : 0 < p a3 := hp_pos a3 (hmem a3 (by simp))
  have hpx : 0 < p x := hp_pos x (hmem x (by simp))
  have hsum5 : ∀ A : Finset V, (∑ v ∈ A ∩ S, p v) =
      (if a0 ∈ A then p a0 else 0) + (if a1 ∈ A then p a1 else 0) +
      (if a2 ∈ A then p a2 else 0) + (if a3 ∈ A then p a3 else 0) +
      (if x ∈ A then p x else 0) := fun A => by
    rw [inter_comm, ← filter_mem_eq_inter, sum_filter, hSeq]
    rw [sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton]
    · ring
    · simp [h3xn]
    · simp [h23n, h2xn]
    · simp [h12n, h13n, h1xn]
    · simp [h01n, h02n, h03n, h0xn]
  have e0 := hpeq a0 (hmem a0 (by simp)); rw [hsum5, hsum5] at e0
  have e1 := hpeq a1 (hmem a1 (by simp)); rw [hsum5, hsum5] at e1
  have e2 := hpeq a2 (hmem a2 (by simp)); rw [hsum5, hsum5] at e2
  have e3 := hpeq a3 (hmem a3 (by simp)); rw [hsum5, hsum5] at e3
  have ex := hpeq x (hmem x (by simp)); rw [hsum5, hsum5] at ex
  simp [mem_gapN, mem_inN, hirr, h01, h30, h0x, hasym _ _ h01, hasym _ _ h30, hasym _ _ h0x,
        hno02, hno20, h02n.symm] at e0
  by_cases d1x : D a1 x <;> by_cases dx1 : D x a1 <;>
  by_cases d2x : D a2 x <;> by_cases dx2 : D x a2 <;>
  by_cases d3x : D a3 x
  all_goals first
    | exact hasym _ _ d1x dx1
    | exact hasym _ _ d2x dx2
    | exact hnotri x a1 a2 dx1 h12 d2x
    | exact hnotri x a2 a3 dx2 h23 d3x
    | (simp [mem_gapN, mem_inN, hirr, h01, h12, h23, h30, h0x, hnox3,
             hasym _ _ h01, hasym _ _ h12, hasym _ _ h23, hasym _ _ h30, hasym _ _ h0x,
             hno02, hno20, hno13, hno31, h01n, h02n, h03n, h0xn, h12n, h13n, h1xn, h23n, h2xn, h3xn,
             h12n.symm, h13n.symm, h1xn.symm, h23n.symm, h2xn.symm, h3xn.symm,
             d1x, dx1, d2x, dx2, d3x] at e1 e2 e3 ex; linarith)

/-- **Exhaustive Pure-Algebra Kill of `|S| = 5` (`threeFree_card_five_no_eq_dist`):**
NO `5`-vertex `3`-free digraph with `δ⁻ ≥ 1` admits a strictly positive vector `p` with
`∀ u ∈ S, p(gapN D u ∩ S) = p(inN D u ∩ S)`! -/
lemma threeFree_card_five_no_eq_dist {D : V → V → Prop} [DecidableRel D]
    (hf3 : IsQFree D 3) {S : Finset V} (hcard5 : S.card = 5)
    (hin : ∀ u ∈ S, (inN D u ∩ S).Nonempty)
    {p : V → ℝ} (hp_pos : ∀ u ∈ S, 0 < p u)
    (hpeq : ∀ u ∈ S, (∑ v ∈ gapN D u ∩ S, p v) = ∑ v ∈ inN D u ∩ S, p v) : False := by
  have hf2 : IsQFree D 2 := fun t ht hle => hf3 t ht (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ a b c, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri hf3
  have hkill_C4 := threeFree_card_five_kill_C4 hf3 hp_pos hpeq
  -- Now walk backward from any a0 ∈ S to find either a 4-cycle or a 5-cycle in S!
  have hSne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a0, ha0⟩ := hSne
  obtain ⟨a3, ha3⟩ := hin a0 ha0
  have ha3S : a3 ∈ S := (mem_inter.mp ha3).2; have h30 : D a3 a0 := mem_inN.mp (mem_inter.mp ha3).1
  obtain ⟨a2, ha2⟩ := hin a3 ha3S
  have ha2S : a2 ∈ S := (mem_inter.mp ha2).2; have h23 : D a2 a3 := mem_inN.mp (mem_inter.mp ha2).1
  obtain ⟨a1, ha1⟩ := hin a2 ha2S
  have ha1S : a1 ∈ S := (mem_inter.mp ha1).2; have h12 : D a1 a2 := mem_inN.mp (mem_inter.mp ha1).1
  have h3_ne_0 : a3 ≠ a0 := fun h => hirr a0 (h ▸ h30)
  have h2_ne_3 : a2 ≠ a3 := fun h => hirr a3 (h ▸ h23)
  have h2_ne_0 : a2 ≠ a0 := fun h => hasym a3 a0 h30 (h ▸ h23)
  have h1_ne_2 : a1 ≠ a2 := fun h => hirr a2 (h ▸ h12)
  have h1_ne_3 : a1 ≠ a3 := fun h => hasym a2 a3 h23 (h ▸ h12)
  have h1_ne_0 : a1 ≠ a0 := fun h => hnotri a0 a2 a3 (h ▸ h12) h23 h30
  -- Find the 5th vertex x ∈ S \ {a0, a1, a2, a3}!
  have hrem_ne : (S \ {a0, a1, a2, a3}).Nonempty := by
    have hsub : ({a0, a1, a2, a3} : Finset V) ⊆ S := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({a0, a1, a2, a3} : Finset V).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h2_ne_3]
      · simp [h1_ne_2, h1_ne_3]
      · simp [h1_ne_0.symm, h2_ne_0.symm, h3_ne_0.symm]
    exact card_pos.mp (by rw [card_sdiff_of_subset hsub]; omega)
  obtain ⟨x, hxrem⟩ := hrem_ne
  have hxS : x ∈ S := (mem_sdiff.mp hxrem).1
  have hx_not4 : x ∉ ({a0, a1, a2, a3} : Finset V) := (mem_sdiff.mp hxrem).2
  simp only [mem_insert, mem_singleton, not_or] at hx_not4
  obtain ⟨hx0', hx1', hx2', hx3'⟩ := hx_not4
  have hx0 : x ≠ a0 := hx0'; have hx1 : x ≠ a1 := hx1'
  have hx2 : x ≠ a2 := hx2'; have hx3 : x ≠ a3 := hx3'
  have hSeq : S = {a0, a1, a2, a3, x} := by
    have hsub : ({a0, a1, a2, a3, x} : Finset V) ⊆ S := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hc5 : ({a0, a1, a2, a3, x} : Finset V).card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hx3.symm]
      · simp [h2_ne_3, hx2.symm]
      · simp [h1_ne_2, h1_ne_3, hx1.symm]
      · simp [h1_ne_0.symm, h2_ne_0.symm, h3_ne_0.symm, hx0.symm]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  -- Helper: if ANY 4-cycle exists in S, rotate to make its first vertex point to the 5th!
  have hkill_any_C4 : ∀ b0 b1 b2 b3 y : V,
      S = {b0, b1, b2, b3, y} →
      b0 ≠ b1 → b0 ≠ b2 → b0 ≠ b3 → b0 ≠ y →
      b1 ≠ b2 → b1 ≠ b3 → b1 ≠ y →
      b2 ≠ b3 → b2 ≠ y → b3 ≠ y →
      D b0 b1 → D b1 b2 → D b2 b3 → D b3 b0 → False := by
    intro b0 b1 b2 b3 y hS' n01 n02 n03 n0y n12 n13 n1y n23 n2y n3y e01 e12 e23 e30
    obtain ⟨u, hu⟩ := hin y (hS'.symm ▸ by simp)
    have huS : u ∈ S := (mem_inter.mp hu).2; have huy : D u y := mem_inN.mp (mem_inter.mp hu).1
    rw [hS'] at huS; simp only [mem_insert, mem_singleton] at huS
    rcases huS with heq | heq | heq | heq | heq
    · rw [heq] at huy
      exact hkill_C4 b0 b1 b2 b3 y hS' n01 n02 n03 n0y n12 n13 n1y n23 n2y n3y e01 e12 e23 e30 huy
    · rw [heq] at huy
      exact hkill_C4 b1 b2 b3 b0 y
        (by rw [hS']; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        n12 n13 n01.symm n1y n23 n02.symm n2y n03.symm n3y n0y e12 e23 e30 e01 huy
    · rw [heq] at huy
      exact hkill_C4 b2 b3 b0 b1 y
        (by rw [hS']; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        n23 n02.symm n12.symm n2y n03.symm n13.symm n3y n01 n0y n1y e23 e30 e01 e12 huy
    · rw [heq] at huy
      exact hkill_C4 b3 b0 b1 b2 y
        (by rw [hS']; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        n03.symm n13.symm n23.symm n3y n01 n02 n0y n12 n1y n2y e30 e01 e12 e23 huy
    · rw [heq] at huy; exact hirr y huy
  -- Look at in-neighbor of a1 in S: either a0 (4-cycle!) or x (5-cycle a0 → x → a1 → a2 → a3 → a0)!
  obtain ⟨u1, hu1⟩ := hin a1 ha1S
  have hu1S : u1 ∈ S := (mem_inter.mp hu1).2; have hu1_1 : D u1 a1 := mem_inN.mp (mem_inter.mp hu1).1
  rw [hSeq] at hu1S; simp only [mem_insert, mem_singleton] at hu1S
  rcases hu1S with heq | heq | heq | heq | heq
  · rw [heq] at hu1_1
    exact hkill_any_C4 a0 a1 a2 a3 x hSeq h1_ne_0.symm h2_ne_0.symm h3_ne_0.symm hx0.symm
      h1_ne_2 h1_ne_3 hx1.symm h2_ne_3 hx2.symm hx3.symm hu1_1 h12 h23 h30
  · rw [heq] at hu1_1; exact hirr a1 hu1_1
  · rw [heq] at hu1_1; exact hasym a1 a2 h12 hu1_1
  · rw [heq] at hu1_1; exact hnotri a1 a2 a3 h12 h23 hu1_1
  · rw [heq] at hu1_1
    -- x → a1 → a2 → a3 → a0! Look at in-neighbor of x in S:
    obtain ⟨ux, hux⟩ := hin x hxS
    have huxS : ux ∈ S := (mem_inter.mp hux).2; have hux_x : D ux x := mem_inN.mp (mem_inter.mp hux).1
    rw [hSeq] at huxS; simp only [mem_insert, mem_singleton] at huxS
    rcases huxS with heqx | heqx | heqx | heqx | heqx
    · rw [heqx] at hux_x
      -- Pure 5-cycle a0 → x → a1 → a2 → a3 → a0! Any chord of length +2 creates a 4-cycle!
      by_cases c01 : D a0 a1
      · exact hkill_any_C4 a0 a1 a2 a3 x hSeq h1_ne_0.symm h2_ne_0.symm h3_ne_0.symm hx0.symm
          h1_ne_2 h1_ne_3 hx1.symm h2_ne_3 hx2.symm hx3.symm c01 h12 h23 h30
      by_cases cx2 : D x a2
      · exact hkill_any_C4 x a2 a3 a0 a1
          (by rw [hSeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
          hx2 hx3 hx0 hx1 h2_ne_3 h2_ne_0 h1_ne_2.symm h3_ne_0 h1_ne_3.symm h1_ne_0.symm cx2 h23 h30 hux_x
      by_cases c13 : D a1 a3
      · exact hkill_any_C4 a1 a3 a0 x a2
          (by rw [hSeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
          h1_ne_3 h1_ne_0 hx1.symm h1_ne_2 h3_ne_0 hx3.symm h2_ne_3.symm hx0.symm h2_ne_0.symm hx2 c13 h30 hux_x hu1_1
      by_cases c20 : D a2 a0
      · exact hkill_any_C4 a2 a0 x a1 a3
          (by rw [hSeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
          h2_ne_0 hx2.symm h1_ne_2.symm h2_ne_3 hx0.symm h1_ne_0.symm h3_ne_0.symm hx1 hx3 h1_ne_3 c20 hux_x hu1_1 h12
      by_cases c3x : D a3 x
      · exact hkill_any_C4 a3 x a1 a2 a0
          (by rw [hSeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
          hx3.symm h1_ne_3.symm h2_ne_3.symm h3_ne_0 hx1 hx2 hx0 h1_ne_2 h1_ne_0 h2_ne_0 c3x hu1_1 h12 h23
      -- Now D[S] is chordless C5: sum p(Z_u ∩ S) = sum p(I_u ∩ S) gives 2 * sum_S p = 1 * sum_S p!
      have hno10 : ¬ D a1 a0 := fun h => hnotri a0 x a1 hux_x hu1_1 h
      have hno2x : ¬ D a2 x := fun h => hnotri x a1 a2 hu1_1 h12 h
      have hno31 : ¬ D a3 a1 := fun h => hnotri a1 a2 a3 h12 h23 h
      have hno02 : ¬ D a0 a2 := fun h => hnotri a2 a3 a0 h23 h30 h
      have hnox3 : ¬ D x a3 := fun h => hnotri a3 a0 x h30 hux_x h
      have hsum5 : ∀ A : Finset V, (∑ v ∈ A ∩ S, p v) =
          (if a0 ∈ A then p a0 else 0) + (if a1 ∈ A then p a1 else 0) +
          (if a2 ∈ A then p a2 else 0) + (if a3 ∈ A then p a3 else 0) +
          (if x ∈ A then p x else 0) := fun A => by
        rw [inter_comm, ← filter_mem_eq_inter, sum_filter, hSeq]
        rw [sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton]
        · ring
        · simp [hx3.symm]
        · simp [h2_ne_3, hx2.symm]
        · simp [h1_ne_2, h1_ne_3, hx1.symm]
        · simp [h1_ne_0.symm, h2_ne_0.symm, h3_ne_0.symm, hx0.symm]
      have e0 := hpeq a0 ha0; rw [hsum5, hsum5] at e0
      have e1 := hpeq a1 ha1S; rw [hsum5, hsum5] at e1
      have e2 := hpeq a2 ha2S; rw [hsum5, hsum5] at e2
      have e3 := hpeq a3 ha3S; rw [hsum5, hsum5] at e3
      have ex := hpeq x hxS; rw [hsum5, hsum5] at ex
      simp [mem_gapN, mem_inN, hirr, hux_x, hu1_1, h12, h23, h30,
            hasym _ _ hux_x, hasym _ _ hu1_1, hasym _ _ h12, hasym _ _ h23, hasym _ _ h30,
            c01, cx2, c13, c20, c3x, hno10, hno2x, hno31, hno02, hnox3,
            h1_ne_0, h1_ne_0.symm, h2_ne_0, h2_ne_0.symm, h3_ne_0, h3_ne_0.symm,
            h1_ne_2, h1_ne_2.symm, h1_ne_3, h1_ne_3.symm, h2_ne_3, h2_ne_3.symm,
            hx0, hx0.symm, hx1, hx1.symm, hx2, hx2.symm, hx3, hx3.symm] at e0 e1 e2 e3 ex
      linarith [hp_pos a0 ha0, hp_pos a1 ha1S, hp_pos a2 ha2S, hp_pos a3 ha3S, hp_pos x hxS]
    · rw [heqx] at hux_x; exact hasym x a1 hu1_1 hux_x
    · rw [heqx] at hux_x; exact hnotri x a1 a2 hu1_1 h12 hux_x
    · rw [heqx] at hux_x
      -- a3 → x → a1 → a2 → a3 is a 4-cycle!
      exact hkill_any_C4 a3 x a1 a2 a0
        (by rw [hSeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        hx3.symm h1_ne_3.symm h2_ne_3.symm h3_ne_0 hx1 hx2 hx0 h1_ne_2 h1_ne_0 h2_ne_0 hux_x hu1_1 h12 h23
    · rw [heqx] at hux_x; exact hirr x hux_x

/-- **Master `D_v ≥ -1` Support Bound (`|S| ≥ 6` & `|Z₀| ≥ 6`):**
Every strongly connected `ShiftCore D w` with `∀ v, w(gapN D v) ≤ w(outN D v)` (`D_v ≥ -1`)
admits a Farkas--Seymour distribution `p` whose support `S := {u | 0 < p u}` has cardinality
`6 ≤ S.card`, and therefore at least `6` tight vertices satisfy `w(outN D u) = w(gapN D u)`! -/
theorem shiftCore_inDeg_ge_neg_one_support_ge_six [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (hsc : IsStronglyConnected D)
    (hDge : ∀ v : V, (∑ k ∈ gapN D v, w k) ≤ ∑ j ∈ outN D v, w j) :
    6 ≤ (univ.filter fun u : V => (∑ j ∈ outN D u, w j) = ∑ k ∈ gapN D u, w k).card := by
  obtain ⟨p, hp_nn, hp_sum, hp_fs⟩ := exists_farkas_seymour_dist C.hf
  have ⟨hpeq, _, hsupp_Z0, _, hVA_empty, _, _⟩ :=
    shiftCore_inDeg_ge_neg_one_farkas_core C hsc hDge hp_nn hp_sum hp_fs
  let S : Finset V := univ.filter fun u : V => 0 < p u
  have hSne : S.Nonempty := by
    by_contra hemp
    have h0 : ∀ u : V, p u = 0 := fun u => by
      have hle : p u ≤ 0 := by by_contra hpos; push Not at hpos; exact hemp ⟨u, mem_filter.mpr ⟨mem_univ u, hpos⟩⟩
      exact le_antisymm hle (hp_nn u)
    have : ∑ u : V, p u = 0 := sum_eq_zero fun u _ => h0 u
    linarith
  have hge4 : 4 ≤ S.card := threeFree_inDeg_pos_card_ge_four C.hf hSne (fun u _ => hVA_empty u)
  have hne4 : S.card ≠ 4 := shiftCore_inDeg_ge_neg_one_card_ne_four C hsc hDge hp_nn hp_sum hp_fs
  have hne5 : S.card ≠ 5 := fun h5 => by
    have hzero_out : ∀ u : V, u ∉ S → p u = 0 := fun u hu => by
      have hle : p u ≤ 0 := by by_contra hpos; push Not at hpos; exact hu (mem_filter.mpr ⟨mem_univ u, hpos⟩)
      exact le_antisymm hle (hp_nn u)
    have hS_sum : ∀ A : Finset V, (∑ u ∈ A ∩ S, p u) = ∑ u ∈ A, p u := fun A =>
      sum_subset inter_subset_left fun u _ hu => hzero_out u fun huS => hu (mem_inter.mpr ⟨by assumption, huS⟩)
    exact threeFree_card_five_no_eq_dist C.hf h5 (fun u _ => hVA_empty u)
      (fun u hu => (mem_filter.mp hu).2) (fun u _ => by rw [hS_sum, hS_sum]; exact hpeq u)
  have hS_sub_Z0 : S ⊆ univ.filter fun u : V => (∑ j ∈ outN D u, w j) = ∑ k ∈ gapN D u, w k :=
    fun u hu => mem_filter.mpr ⟨mem_univ u, hsupp_Z0 u (mem_filter.mp hu).2⟩
  have hge6 : 6 ≤ S.card := by omega
  exact hge6.trans (card_le_card hS_sub_Z0)

/-! ## Section 4: Global `M₁ ≥ 0` Closure Reduction Directly to Full All-`r` Literal `CH(3)` -/

/-- **Undefeated Global `M₁ ≥ 0` Reduction of Full All-`r` Literal `CH(3)`:**
Defining `M₁(D, w) := ∑_{i→j} w_i w_j arcPeak D h i j - (2 w(A) - w(E)) = ∑_{i→j} w_i w_j (p_{ij} - 1) - W`
(on a `ShiftCore` where `w(A) - w(E) = W`), proving EVEN `∑_{i→j} w_i w_j (arcPeak D h i j - 1) > -W`
(in particular `M₁(D, w) ≥ 0`) on every prime, strongly connected, non-Eulerian `ShiftCore`
immediately proves **full all-`r` literal `CH(3)`**! -/
theorem literal_CH3_of_peak_excess_gt_neg_W
    (hPeak :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        KirchhoffPotential D w g →
        -(∑ v : Fin m, w v) < ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (arcPeak D h i j - 1)) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w h g C hsc hprime hdef hH hfloor _ _ hK _ _ => ?_
  have hgt := hPeak m hm D w h g C hsc hprime hdef hH hfloor hK
  have hcap_sum : (∑ j : Fin m, w j * ∑ i ∈ inN D j, w i * arcPeak D h i j) ≤
      ∑ j : Fin m, w j * ∑ k ∈ gapN D j, w k :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (peak_cap C.hf C.hw_pos hH j) (C.hw_pos j).le
  have hswap : (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) =
      ∑ j : Fin m, w j * ∑ i ∈ inN D j, w i * arcPeak D h i j := by
    have ha : ∀ i : Fin m, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j =
        ∑ j : Fin m, if D i j then w i * w j * arcPeak D h i j else 0 := fun i => by
      rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    have hb : ∀ j : Fin m, w j * ∑ i ∈ inN D j, w i * arcPeak D h i j =
        ∑ i : Fin m, if D i j then w i * w j * arcPeak D h i j else 0 := fun j => by
      rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [ha, hb]; rw [sum_comm]
  have hsplit : (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (arcPeak D h i j - 1)) =
      (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) -
      ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j := by
    have h1 : ∀ i : Fin m, w i * ∑ j ∈ outN D i, w j * (arcPeak D h i j - 1) =
        (w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) - (w i * ∑ j ∈ outN D i, w j) := fun i => by
      have hpt : ∀ j : Fin m, w j * (arcPeak D h i j - 1) = w j * arcPeak D h i j - w j := fun _ => by ring
      simp_rw [hpt, sum_sub_distrib, mul_sub]
    simp_rw [h1, sum_sub_distrib]
  have hqgap := shiftCore_quadratic_gap C
  linarith

/-- **Corollary (`literal_CH3_of_M1_nonneg`):**
Proving `0 ≤ M₁(D, w) := ∑_{i→j} w_i w_j arcPeak D h i j - (2 w(A) - w(E))` on every prime,
strongly connected, non-Eulerian `ShiftCore` immediately proves **full all-`r` literal `CH(3)`**! -/
theorem literal_CH3_of_M1_nonneg
    (hM1 :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ)
        (h : Fin m → Fin m → ℝ) (g : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∃ v0 : Fin m, (∑ i ∈ inN D v0, w i) - (∑ k ∈ outN D v0, w k) ≤ -1) →
        (∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i)) →
        (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
        KirchhoffPotential D w g →
        2 * (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j) - (∑ i : Fin m, w i * ∑ k ∈ gapN D i, w k) ≤
          ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_excess_gt_neg_W fun m hm D _ w h g C hsc hprime hdef hH hfloor hK => ?_
  have hle := hM1 m hm D w h g C hsc hprime hdef hH hfloor hK
  have hqgap := shiftCore_quadratic_gap C
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hWpos : 0 < ∑ v : Fin m, w v := sum_pos (fun v _ => C.hw_pos v) univ_nonempty
  have hsplit : (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * (arcPeak D h i j - 1)) =
      (∑ i : Fin m, w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) -
      ∑ i : Fin m, w i * ∑ j ∈ outN D i, w j := by
    have h1 : ∀ i : Fin m, w i * ∑ j ∈ outN D i, w j * (arcPeak D h i j - 1) =
        (w i * ∑ j ∈ outN D i, w j * arcPeak D h i j) - (w i * ∑ j ∈ outN D i, w j) := fun i => by
      have hpt : ∀ j : Fin m, w j * (arcPeak D h i j - 1) = w j * arcPeak D h i j - w j := fun _ => by ring
      simp_rw [hpt, sum_sub_distrib, mul_sub]
    simp_rw [h1, sum_sub_distrib]
  linarith

end

/-! ## Section 5: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3FarkasSeymourCore.exists_farkas_seymour_dist_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_farkas_seymour_dist_sharp

/--
info: 'LeanCH.DirectCapstone.Q3FarkasSeymourCore.exists_farkas_seymour_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_farkas_seymour_dist

/--
info: 'LeanCH.DirectCapstone.Q3FarkasSeymourCore.shiftCore_inDeg_ge_neg_one_farkas_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_inDeg_ge_neg_one_farkas_core

/--
info: 'LeanCH.DirectCapstone.Q3FarkasSeymourCore.shiftCore_inDeg_ge_neg_one_card_ne_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_inDeg_ge_neg_one_card_ne_four

/--
info: 'LeanCH.DirectCapstone.Q3FarkasSeymourCore.threeFree_card_five_no_eq_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threeFree_card_five_no_eq_dist

/--
info: 'LeanCH.DirectCapstone.Q3FarkasSeymourCore.shiftCore_inDeg_ge_neg_one_support_ge_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_inDeg_ge_neg_one_support_ge_six

/--
info: 'LeanCH.DirectCapstone.Q3FarkasSeymourCore.literal_CH3_of_peak_excess_gt_neg_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_peak_excess_gt_neg_W

/--
info: 'LeanCH.DirectCapstone.Q3FarkasSeymourCore.literal_CH3_of_M1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_M1_nonneg

end LeanCH.DirectCapstone.Q3FarkasSeymourCore
