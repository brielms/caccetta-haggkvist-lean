import checkpoints.direct_capstone.DirectCH.Q3DualCouplingCore
import Mathlib.Data.ZMod.Basic

/-! # Rank #1 `ShiftFirst3` / `ShiftMinimal3` (`3 P ≥ Aᵀ`) Fusion Core for Full Literal `CH(3)`

Fuses the arc-minimal shifted failure engine (`ShiftMinimal3`, WITHOUT `ShortReturnComplete` so
`3 P ≥ Aᵀ` legally holds!) directly against full all-`r` literal `CH(3)` (`CaccettaHaggkvistFixedQ 3`),
establishing all self-contained `P = (I + 3A - J)⁻¹ ≥ 0` identities and brand-new `3`-free
`ShiftMinimal3` couplings:

1. **Direct All-`r` Literal `CH(3)` Reduction (`exists_shiftMinimal3_of_shiftFail3`,
   `literal_CH3_of_no_shiftMinimal3`):**
   Every counterexample to `CaccettaHaggkvistFixedQ 3` yields a minimum-order, arc-minimal
   `ShiftMinimal3 D w` (with `w_i + 3 w(O_i) = W + 1`, `P = (I + 3A - J)⁻¹ ≥ 0`, exact dual
   `ShiftMinimal3 D^rev w'`, `W' = W`, and every arc essential).
2. **Off-Diagonal Positivity & Exact Rectangle Law (`shiftFirst3_offdiag_pos`,
   `shiftFirst3_rectangle`):**
   Mod-`3` adjugate reduction proves `0 < P i j` for all `i ≠ j`; exact rectangle identity
   `9 ∑_{u ∈ O_i, v ∈ I_j} P_{uv} = W - w_i - w'_j + P_{ij} + 3·1_{D i j} + 1 - δ_{ij}`.
3. **Pure-`P ≥ 0` Weight Floors, Cut Expansion, & Exact `P`-Operator Identities:**
   - `shiftFirst3_diagonal_weight_floor`: `1/2 + P i i ≤ w i`, `1/2 + P j j ≤ w' j`, `n/2 + tr(P) ≤ W`.
   - `shiftFirst3_backward_arc_mass`: `3 ∑_{i → j} P_{ji} + tr(P) = n + W`.
   - `shiftFirst3_weight_farkas_lock`: Exact lock `w'_j = 2 p_j + 3 ∑_k P_{kj} ε_k + ∑_k P_{kj}(p_k + 3 p(O_k))`.
   - `shiftFirst3_opposite_sign_operator`: Simultaneous column (`Pᵀ f = p + Pᵀ s`), mirror row
     (`2 P f = -p - P s`), and exact negative quadratic form `fᵀ P f = -(1/2)(p·s + sᵀ P s)`.
   - `shiftFirst3_deficit_transport`: `w_j - w'_j = 3 ∑_i P_{ij} (w(I_i) - w(O_i))`.
   - `shiftFirst3_cut_flow_ge_half`: Universal `1/2`-cut expansion of `P` in both directions.
   - `shiftFirst3_strict_dual_L1_of_nonneg_col`: Upgraded `2 + (4/3) w·ε + (2/3) w'·ε ≤ ∑ |w - w'|`.
4. **Brand-New `ShiftMinimal3` (`3 P ≥ Aᵀ`) + `3`-Free Coupled Bounds:**
   - `shiftMinimal3_arc_bound` & `shiftMinimal3_reverse`: Entrywise `1 ≤ 3 * P j i` for all `i → j`.
   - `shiftMinimal3_degree_weight_floor`: `3×`-sharpened `d⁺(i) + P i i ≤ w'_i + 1`,
     `d⁻(i) + P i i ≤ w_i + 1`, and `|A| + tr(P) ≤ W + n`.
   - `shiftMinimal3_common_out_cap`: `|O_i ∩ O_j| + P i j ≤ w'_j` and `|I_i ∩ I_j| + P i j ≤ w_i` (`i ≠ j`).
   - `shiftMinimal3_transitive_triangle_cap`: Pointwise `3 t_mid(i) ≤ W - w_i - w'_i + P i i` and
     global `3 T(D) ≤ (n - 2) W + tr(P)`.
   - `shiftMinimal3_farkas_arc_lift`: `6 p_j + ∑_{k ∈ O_j} (p_k + 3 p(O_k) + 3 ε_k) ≤ 3 w'_j`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LeanCH.DirectCapstone.Q3ShiftMinimalFusion

open Finset
open scoped Classical Matrix
open LeanCH.DirectCapstone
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
open LeanCH.DirectCapstone.Q3FarkasSeymourCore
open LeanCH.DirectCapstone.Q3DualCouplingCore

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: `ShiftFirst3`, `ShiftMinimal3`, & Direct All-`r` Literal `CH(3)` Extraction -/

/-- Minimum-order shifted failure at `q = 3` (WITHOUT `ShortReturnComplete`, so it legally
combines with arc-minimality `ShiftMinimal3`!). -/
structure ShiftFirst3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop where
  hf : IsQFree D 3
  hw_pos : ∀ v : V, 0 < w v
  heq : ∀ v : V, w v + 3 * (∑ u ∈ outN D v, w u) = (∑ x : V, w x) + 1
  hmin_order : ∀ S : Finset V, S.Nonempty → S ⊂ univ →
    ∀ (E : V → V → Prop) [DecidableRel E], IsQFree (fun a b : S => E a.1 b.1) 3 →
      ∀ y : V → ℝ, (∀ v ∈ S, 0 < y v) →
        ∃ v ∈ S, y v + 3 * (∑ u ∈ S.filter (E v), y u) ≤ ∑ x ∈ S, y x

/-- Arc-minimal `ShiftFirst3`: deleting any single arc destroys strict shifted feasibility! -/
structure ShiftMinimal3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop extends ShiftFirst3 D w where
  hminimal : ∀ (E : V → V → Prop) [DecidableRel E],
    (∀ i j, E i j → D i j) →
    (∃ z : V → ℝ, (∀ i, 0 < z i) ∧ ∀ i, (∑ j, z j) < z i + 3 * ∑ j ∈ outN E i, z j) →
    ∀ i j, D i j → E i j

lemma ShiftFirst3.hsub {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}
    (F : ShiftFirst3 D w) (S : Finset V) (hSne : S.Nonempty) (hSlt : S ⊂ univ)
    (y : V → ℝ) (hy : ∀ v ∈ S, 0 < y v) :
    ∃ v ∈ S, y v + 3 * (∑ u ∈ outN D v ∩ S, y u) ≤ ∑ x ∈ S, y x := by
  obtain ⟨v, hvS, hle⟩ := F.hmin_order S hSne hSlt D (isQFree_subtype F.hf (· ∈ S)) y hy
  refine ⟨v, hvS, ?_⟩
  have heq : outN D v ∩ S = S.filter (D v) := by ext u; simp [mem_outN, and_comm]
  rwa [heq]

/-- Helper: constructing `ShiftFirst3` from a minimum-order `ShiftFail3` witness (no completion). -/
private lemma mk_shiftFirst3_of_min {m : ℕ} (hm_pos : 0 < m)
    (hm_min : ∀ k < m, ¬ ShiftFail3 k)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (hf : IsQFree D 3)
    {w0 : Fin m → ℝ} (hw0_pos : ∀ i, 0 < w0 i)
    (hw0_bad : ∀ i, (∑ j, w0 j) < w0 i + 3 * ∑ j ∈ outN D i, w0 j) :
    ∃ w : Fin m → ℝ, ShiftFirst3 D w := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hmin_ord : ∀ S : Finset (Fin m), S.Nonempty → S ⊂ univ →
      ∀ (E : Fin m → Fin m → Prop) [DecidableRel E],
        IsQFree (fun a b : S => E a.1 b.1) 3 →
        ∀ y : Fin m → ℝ, (∀ v ∈ S, 0 < y v) →
          ∃ v ∈ S, y v + 3 * (∑ u ∈ S.filter (E v), y u) ≤ ∑ x ∈ S, y x := by
    intro S hSne hSlt E _ hES y hypos
    by_contra! hbad
    have hcard_lt : S.card < m := by simpa using card_lt_card hSlt
    let k := Fintype.card S
    have hk_lt : k < m := by simpa [k] using hcard_lt
    have hk_pos : 0 < k := by simpa [k] using hSne.card_pos
    let e : S ≃ Fin k := Fintype.equivFin S
    let DE : Fin k → Fin k → Prop := fun a b => E (e.symm a).1 (e.symm b).1
    have hfreeE : IsQFree DE 3 := isQFree_transport e hES
    apply hm_min k hk_lt
    refine ⟨hk_pos, DE, inferInstance, hfreeE, fun a => y (e.symm a).1,
      fun a => hypos (e.symm a).1 (e.symm a).2, fun a => ?_⟩
    have htot : (∑ b : Fin k, y (e.symm b).1) = ∑ x ∈ S, y x := by
      rw [Equiv.sum_comp e.symm (fun x : S => y x.1), sum_coe_sort S y]
    have hout : (∑ b ∈ outN DE a, y (e.symm b).1) = ∑ u ∈ S.filter (E (e.symm a).1), y u := by
      rw [outN, sum_filter, Equiv.sum_comp e.symm (fun x : S => if E (e.symm a).1 x.1 then y x.1 else 0),
        sum_coe_sort S (fun x => if E (e.symm a).1 x then y x else 0), ← sum_filter]
    rw [htot, hout]
    exact hbad (e.symm a).1 (e.symm a).2
  have hboundary : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) → (∃ i, 0 < v i) → (∃ j, v j = 0) →
      ∃ i : Fin m, (shiftMat3 D *ᵥ v) i ≤ 0 := by
    intro v hv_nn ⟨i0, hi0⟩ ⟨j0, hj0⟩
    let S := univ.filter fun i : Fin m => 0 < v i
    have hSne : S.Nonempty := ⟨i0, mem_filter.mpr ⟨mem_univ _, hi0⟩⟩
    have hSlt : S ⊂ univ := ⟨subset_univ _, fun h => by
      have := (mem_filter.mp (h (mem_univ j0))).2; linarith⟩
    obtain ⟨i, hiS, hle⟩ := hmin_ord S hSne hSlt D (isQFree_subtype hf (· ∈ S)) v
      fun u hu => (mem_filter.mp hu).2
    refine ⟨i, ?_⟩
    rw [shiftMat3_mulVec]
    have hsum_eq : ∑ j : Fin m, v j = ∑ j ∈ S, v j := by
      symm; refine sum_subset (subset_univ _) fun j _ hjnot => ?_
      exact le_antisymm (le_of_not_gt fun h => hjnot (mem_filter.mpr ⟨mem_univ _, h⟩)) (hv_nn j)
    have hout_eq : ∑ j ∈ outN D i, v j = ∑ j ∈ S.filter (D i), v j := by
      have hsub : S.filter (D i) ⊆ outN D i := fun j hj => mem_outN.mpr (mem_filter.mp hj).2
      symm; refine sum_subset hsub fun j hj hjnot => ?_
      exact le_antisymm (le_of_not_gt fun h => hjnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩,
        mem_outN.mp hj⟩)) (hv_nn j)
    rw [hsum_eq, hout_eq]; linarith
  have hsigned : ∀ z : Fin m → ℝ, (∀ i, 0 ≤ (shiftMat3 D *ᵥ z) i) → ∀ i, 0 ≤ z i := by
    intro z hz i
    by_contra! hbad
    obtain ⟨j, _, hbest⟩ := exists_max_image univ (fun k : Fin m => -(z k) / w0 k) univ_nonempty
    let t := -(z j) / w0 j
    have ht : 0 < t := (div_pos (neg_pos.mpr hbad) (hw0_pos i)).trans_le (hbest i (mem_univ _))
    let v := z + t • w0
    have hv_nn : ∀ k, 0 ≤ v k := fun k => by
      change 0 ≤ z k + t * w0 k
      have hk := (div_le_iff₀ (hw0_pos k)).mp (hbest k (mem_univ k))
      linarith
    have hvj : v j = 0 := by
      change z j + t * w0 j = 0
      dsimp only [t]; rw [div_mul_cancel₀ _ (hw0_pos j).ne']; ring
    have hv_pos_H : ∀ k, 0 < (shiftMat3 D *ᵥ v) k := fun k => by
      rw [show v = z + t • w0 from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, shiftMat3_mulVec D w0 k]
      exact add_pos_of_nonneg_of_pos (hz k) (mul_pos ht (sub_pos.mpr (hw0_bad k)))
    have hv_ne : ∃ k, 0 < v k := by
      by_contra! h0
      have hv0 : v = 0 := funext fun k => le_antisymm (h0 k) (hv_nn k)
      have hposj := hv_pos_H j
      rw [hv0, Matrix.mulVec_zero, Pi.zero_apply] at hposj
      exact lt_irrefl _ hposj
    obtain ⟨k, hk⟩ := hboundary v hv_nn hv_ne ⟨j, hvj⟩
    linarith [hv_pos_H k]
  have hunit : IsUnit (shiftMat3 D) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    have h1 := hsigned (x - y) fun i => by simp [Matrix.mulVec_sub, hxy]
    have h2 := hsigned (y - x) fun i => by simp [Matrix.mulVec_sub, hxy]
    exact funext fun i => le_antisymm (sub_nonneg.mp (h2 i)) (sub_nonneg.mp (h1 i))
  obtain ⟨w, hw_eq⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (fun _ => (1 : ℝ))
  have hw_nn : ∀ i, 0 ≤ w i := hsigned w fun i => by rw [congrFun hw_eq i]; norm_num
  have hw_ne : ∃ i, 0 < w i := by
    by_contra! h0
    have hw0 : w = 0 := funext fun i => le_antisymm (h0 i) (hw_nn i)
    have h1 := congrFun hw_eq ⟨0, hm_pos⟩
    rw [hw0, Matrix.mulVec_zero, Pi.zero_apply] at h1
    norm_num at h1
  have hw_pos : ∀ i, 0 < w i := fun i => by
    apply (hw_nn i).lt_of_ne'
    intro hwi0
    obtain ⟨k, hk⟩ := hboundary w hw_nn hw_ne ⟨i, hwi0⟩
    rw [congrFun hw_eq k] at hk
    norm_num at hk
  refine ⟨w, ⟨hf, hw_pos, fun i => ?_, hmin_ord⟩⟩
  have h1 := congrFun hw_eq i
  rw [shiftMat3_mulVec] at h1
  linarith

/-- **Minimum-Order Arc-Minimal Extraction:** Every `ShiftFail3 m0` yields a minimum-order
arc-minimal `ShiftMinimal3 D w` on `Fin m`! -/
theorem exists_shiftMinimal3_of_shiftFail3 {m0 : ℕ} (hfail : ShiftFail3 m0) :
    ∃ m : ℕ, 0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D) (w : Fin m → ℝ),
      ShiftMinimal3 D w := by
  let m := Nat.find (⟨m0, hfail⟩ : ∃ k, ShiftFail3 k)
  have hm_fail : ShiftFail3 m := Nat.find_spec (⟨m0, hfail⟩ : ∃ k, ShiftFail3 k)
  have hm_min : ∀ k < m, ¬ ShiftFail3 k := fun k hk => Nat.find_min (⟨m0, hfail⟩ : ∃ k, ShiftFail3 k) hk
  obtain ⟨hm_pos, D0, _, hf0, w0, hw0_pos, hw0_bad⟩ := hm_fail
  let arcCount : (Fin m → Fin m → Prop) → ℕ :=
    fun G => (univ.filter fun p : Fin m × Fin m => G p.1 p.2).card
  let P_arc : ℕ → Prop := fun c =>
    ∃ (G : Fin m → Fin m → Prop) (_ : DecidableRel G),
      IsQFree G 3 ∧
      (∃ z : Fin m → ℝ, (∀ i, 0 < z i) ∧ ∀ i, (∑ j, z j) < z i + 3 * ∑ j ∈ outN G i, z j) ∧
      arcCount G = c
  have hex_arc : ∃ c, P_arc c := ⟨arcCount D0, D0, inferInstance, hf0, ⟨w0, hw0_pos, hw0_bad⟩, rfl⟩
  let cmin := Nat.find hex_arc
  obtain ⟨D, _, hfD, ⟨zD, hzD_pos, hzD_bad⟩, hcD⟩ := Nat.find_spec hex_arc
  obtain ⟨w, hF⟩ := mk_shiftFirst3_of_min hm_pos hm_min hfD hzD_pos hzD_bad
  refine ⟨m, hm_pos, D, inferInstance, w, ⟨hF, ?_⟩⟩
  intro E _ hsubE hfeasE i j hij
  by_contra hmiss
  have hfreeE : IsQFree E 3 := isQFree_mono hsubE hfD
  have hlt : arcCount E < arcCount D := by
    unfold arcCount
    apply card_lt_card
    refine ⟨fun p hp => ?_, fun hinc => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hsubE _ _ hp
    · have hmemE := hinc (x := (i, j)) (by simp only [mem_filter, mem_univ, true_and]; exact hij)
      simp only [mem_filter, mem_univ, true_and] at hmemE
      exact hmiss hmemE
  exact Nat.find_min hex_arc (hcD ▸ hlt) ⟨E, inferInstance, hfreeE, hfeasE, rfl⟩

/-- **Direct Master Reduction of Full All-`r` Literal `CH(3)` to `ShiftMinimal3`:**
Refuting `ShiftMinimal3 D w` on every `Fin m` (`m > 0`) proves full literal `CaccettaHaggkvistFixedQ 3`! -/
theorem literal_CH3_of_no_shiftMinimal3
    (hno : ∀ (m : ℕ), 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ),
      ¬ ShiftMinimal3 D w) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  intro n r G hn hr hnr hloop hmin
  by_cases hle2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle2
  have hq3 : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra hnocyc
  have hfree : IsQFree (chAdj G n) 3 := fun k hk hle =>
    ch_noCycle_to_isQFree hloop hnocyc k hk (hle.trans hq3)
  have hfail : ShiftFail3 n := by
    refine ⟨hn, chAdj G n, inferInstance, hfree, fun _ => 1, fun _ => zero_lt_one, fun i => ?_⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hdeg : r ≤ (outN (chAdj G n) i).card := ch_minOutdeg_to_finset_card hmin i
    have : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hnr
    have : (r : ℝ) ≤ ((outN (chAdj G n) i).card : ℝ) := by exact_mod_cast hdeg
    linarith
  obtain ⟨m, hm, D, _, w, hM⟩ := exists_shiftMinimal3_of_shiftFail3 hfail
  exact hno m hm D w hM

/-! ## Section 2: `ShiftFirst3` Inverse Positivity, Exact Reversal, `offdiag_pos`, & `rectangle` -/

theorem shiftFirst3_signed_nonneg [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (z : V → ℝ)
    (hz : ∀ i : V, 0 ≤ (shiftMat3 D *ᵥ z) i) : ∀ i : V, 0 ≤ z i := by
  intro i
  by_contra hlt; push Not at hlt
  obtain ⟨j, _, hmax⟩ := exists_max_image univ (fun k : V => -(z k) / w k) univ_nonempty
  let t : ℝ := -(z j) / w j
  have ht_pos : 0 < t := (div_pos (neg_pos.mpr hlt) (F.hw_pos i)).trans_le (hmax i (mem_univ i))
  let v : V → ℝ := fun k => z k + t * w k
  have hv_nn : ∀ k : V, 0 ≤ v k := fun k => by
    have hk := (div_le_iff₀ (F.hw_pos k)).mp (hmax k (mem_univ k))
    dsimp only [v]; linarith
  have hv_j0 : v j = 0 := by
    dsimp only [v, t]; rw [div_mul_cancel₀ _ (F.hw_pos j).ne']; ring
  have hv_strict : ∀ k : V, 0 < (shiftMat3 D *ᵥ v) k := fun k => by
    have hlin : (shiftMat3 D *ᵥ v) k = (shiftMat3 D *ᵥ z) k + t * (shiftMat3 D *ᵥ w) k := by
      have hv_eq : v = z + t • w := rfl
      rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hw_one : (shiftMat3 D *ᵥ w) k = 1 := by
      rw [shiftMat3_mulVec]; linarith [F.heq k]
    rw [hlin, hw_one]; linarith [hz k]
  let S : Finset V := univ.filter fun k : V => 0 < v k
  have hSne : S.Nonempty := by
    by_contra hemp
    have hv0 : ∀ k : V, v k = 0 := fun k => by
      have hle : v k ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hemp ⟨k, mem_filter.mpr ⟨mem_univ k, hpos⟩⟩
      exact le_antisymm hle (hv_nn k)
    have h1 := hv_strict j
    rw [shiftMat3_mulVec] at h1
    simp [hv0] at h1
  have hSssub : S ⊂ univ := by
    refine ⟨subset_univ S, fun huniv => ?_⟩
    have := (mem_filter.mp (huniv (mem_univ j))).2
    linarith
  obtain ⟨k, hkS, hk_le⟩ := F.hsub S hSne hSssub v (fun u hu => (mem_filter.mp hu).2)
  have hv_out0 : ∀ u : V, u ∉ S → v u = 0 := fun u hu => by
    have hle : v u ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hu (mem_filter.mpr ⟨mem_univ u, hpos⟩)
    exact le_antisymm hle (hv_nn u)
  have hsumS : ∑ u ∈ S, v u = ∑ u : V, v u :=
    sum_subset (subset_univ S) fun u _ hu => hv_out0 u hu
  have houtS : (∑ u ∈ outN D k ∩ S, v u) = ∑ u ∈ outN D k, v u :=
    sum_subset inter_subset_left fun u hu1 hu2 =>
      hv_out0 u fun huS => hu2 (mem_inter.mpr ⟨hu1, huS⟩)
  have hpos_k := hv_strict k
  rw [shiftMat3_mulVec] at hpos_k
  linarith

theorem shiftFirst3_shiftMat3_isUnit [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) : IsUnit (shiftMat3 D) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy => funext fun i => ?_
  have h1 := shiftFirst3_signed_nonneg F (x - y) (fun k => by simp [Matrix.mulVec_sub, hxy]) i
  have h2 := shiftFirst3_signed_nonneg F (y - x) (fun k => by simp [Matrix.mulVec_sub, hxy]) i
  change 0 ≤ x i - y i at h1; change 0 ≤ y i - x i at h2
  linarith

theorem shiftFirst3_mul_shiftInv3 [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) : shiftMat3 D * shiftInv3 D = 1 :=
  Matrix.mul_nonsing_inv _ ((shiftMat3 D).isUnit_iff_isUnit_det.mp (shiftFirst3_shiftMat3_isUnit F))

theorem shiftFirst3_shiftInv3_mul [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) : shiftInv3 D * shiftMat3 D = 1 :=
  Matrix.nonsing_inv_mul _ ((shiftMat3 D).isUnit_iff_isUnit_det.mp (shiftFirst3_shiftMat3_isUnit F))

theorem shiftFirst3_shiftInv3_col [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (i j : V) :
    shiftInv3 D i j + 3 * (∑ k ∈ outN D i, shiftInv3 D k j) - ∑ k : V, shiftInv3 D k j =
      if i = j then 1 else 0 := by
  rw [← shiftMat3_mulVec D (fun k => shiftInv3 D k j) i]
  change (shiftMat3 D * shiftInv3 D) i j = _
  rw [shiftFirst3_mul_shiftInv3 F, Matrix.one_apply]

theorem shiftFirst3_shiftInv3_row [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (i j : V) :
    shiftInv3 D i j + 3 * (∑ k ∈ inN D j, shiftInv3 D i k) - ∑ k : V, shiftInv3 D i k =
      if i = j then 1 else 0 := by
  have hmul : (shiftMat3 D)ᵀ * (shiftInv3 D)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, shiftFirst3_shiftInv3_mul F, Matrix.transpose_one]
  rw [← shiftMat3_transpose_mulVec D (fun k => shiftInv3 D i k) j]
  change ((shiftMat3 D)ᵀ * (shiftInv3 D)ᵀ) j i = _
  rw [hmul, Matrix.one_apply]
  simp only [eq_comm]

theorem shiftFirst3_shiftInv3_nonneg [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (i j : V) : 0 ≤ shiftInv3 D i j := by
  refine shiftFirst3_signed_nonneg F (fun k => shiftInv3 D k j) (fun k => ?_) i
  rw [shiftMat3_mulVec, shiftFirst3_shiftInv3_col F k j]
  split_ifs <;> norm_num

theorem shiftFirst3_row_sum [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (i : V) : (∑ j : V, shiftInv3 D i j) = w i := by
  have h1 : shiftMat3 D *ᵥ w = fun _ => 1 := funext fun k => by
    rw [shiftMat3_mulVec]; linarith [F.heq k]
  have h2 : shiftInv3 D *ᵥ (fun _ => 1) = w := by
    calc shiftInv3 D *ᵥ (fun _ => 1)
        = shiftInv3 D *ᵥ (shiftMat3 D *ᵥ w) := by rw [h1]
      _ = (shiftInv3 D * shiftMat3 D) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = w := by rw [shiftFirst3_shiftInv3_mul F, Matrix.one_mulVec]
  have h3 := congrFun h2 i
  simpa [Matrix.mulVec, dotProduct] using h3

/-- Reverse weight vector `w' j := ∑ i, P i j`. -/
def revWeight (D : V → V → Prop) [DecidableRel D] (j : V) : ℝ :=
  ∑ i : V, shiftInv3 D i j

lemma shiftFirst3_revWeight_sum_eq [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) :
    (∑ j : V, revWeight D j) = ∑ i : V, w i := by
  unfold revWeight
  rw [sum_comm]
  exact sum_congr rfl fun i _ => shiftFirst3_row_sum F i

lemma shiftFirst3_revWeight_pos [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (j : V) : 0 < revWeight D j := by
  have hnn : ∀ i : V, 0 ≤ shiftInv3 D i j := fun i => shiftFirst3_shiftInv3_nonneg F i j
  by_contra hle; push Not at hle
  have h0 : ∀ i : V, shiftInv3 D i j = 0 := fun i =>
    (sum_eq_zero_iff_of_nonneg fun k _ => hnn k).mp
      (le_antisymm hle (sum_nonneg fun k _ => hnn k)) i (mem_univ i)
  have hcol := shiftFirst3_shiftInv3_col F j j
  simp [h0] at hcol

lemma shiftFirst3_revWeight_eq [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (j : V) :
    revWeight D j + 3 * (∑ i ∈ inN D j, revWeight D i) = (∑ v : V, w v) + 1 := by
  have hsum := sum_congr (s₁ := univ) rfl fun i _ => shiftFirst3_shiftInv3_row F i j
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte] at hsum
  have hswap : (∑ i : V, ∑ k ∈ inN D j, shiftInv3 D i k) = ∑ k ∈ inN D j, revWeight D k := by
    have hs : (∑ i : V, ∑ k ∈ inN D j, shiftInv3 D i k) = ∑ k ∈ inN D j, ∑ i : V, shiftInv3 D i k := sum_comm
    exact hs.trans (sum_congr rfl fun _ _ => rfl)
  have htot : (∑ i : V, ∑ k : V, shiftInv3 D i k) = ∑ v : V, w v :=
    sum_congr rfl fun i _ => shiftFirst3_row_sum F i
  rw [hswap, htot] at hsum
  change revWeight D j + 3 * (∑ k ∈ inN D j, revWeight D k) - (∑ v : V, w v) = 1 at hsum
  linarith

omit [Fintype V] in
lemma shiftMat3_revAdj (D : V → V → Prop) [DecidableRel D] :
    shiftMat3 (fun a b => D b a) = (shiftMat3 D)ᵀ := by
  ext i j
  simp [shiftMat3, eq_comm]

lemma shiftInv3_revAdj (D : V → V → Prop) [DecidableRel D] :
    shiftInv3 (fun a b => D b a) = (shiftInv3 D)ᵀ := by
  rw [shiftInv3, shiftInv3, shiftMat3_revAdj, Matrix.transpose_nonsing_inv]

/-- **Exact Graph-Reversal Duality of `ShiftFirst3`:** `(D^rev, w')` is ALSO a `ShiftFirst3`! -/
theorem shiftFirst3_reverse [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) :
    ShiftFirst3 (fun a b => D b a) (revWeight D) := by
  refine ⟨isQFree_rev F.hf, shiftFirst3_revWeight_pos F, fun j => ?_, F.hmin_order⟩
  have h1 := shiftFirst3_revWeight_eq F j
  rw [shiftFirst3_revWeight_sum_eq F]
  have hout : outN (fun a b => D b a) j = inN D j := by ext u; simp [outN, inN]
  rw [hout]
  exact h1

/-- Rank-one adjugate numerator for mod-`3` off-diagonal positivity of `(I + 3A - J)⁻¹`. -/
private def invNum {R : Type*} [CommRing R] (K : Matrix V V R) (i j : V) : R :=
  (K.det - ∑ k, ∑ l, K.adjugate k l) * K.adjugate i j +
    (∑ l, K.adjugate i l) * ∑ k, K.adjugate k j

private lemma map_invNum {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (K : Matrix V V R) (i j : V) :
    f (invNum K i j) = invNum (f.mapMatrix K) i j := by
  unfold invNum
  rw [← RingHom.map_adjugate]
  simp only [map_add, map_sub, map_mul, map_sum, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_apply]

private lemma invNum_zero (K : Matrix V V ℝ) (v : V → ℝ) (i j : V)
    (hv : ∀ k, (K *ᵥ v) k = (∑ l, v l) + (if k = j then 1 else 0))
    (zero : v i = 0) : invNum K i j = 0 := by
  have exp (k : V) : K.det * v k =
      (∑ l, K.adjugate k l) * (∑ l, v l) + K.adjugate k j := by
    have e : (K.adjugate *ᵥ (K *ᵥ v)) k = K.det * v k := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [← e]
    change ∑ l, K.adjugate k l * (K *ᵥ v) l = _
    simp only [hv, mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
  have tot := sum_congr (s₁ := univ) rfl (fun k _ => exp k)
  rw [← mul_sum, sum_add_distrib, ← sum_mul] at tot
  have row := exp i
  rw [zero, mul_zero] at row
  unfold invNum
  rw [show K.adjugate i j = -((∑ l, K.adjugate i l) * ∑ l, v l) by linarith only [row],
    show (∑ k, K.adjugate k j) =
      (K.det - ∑ k, ∑ l, K.adjugate k l) * ∑ l, v l by linarith only [tot]]
  ring

/-- **Mod-3 Off-Diagonal Positivity (`shiftFirst3_offdiag_pos`):**
On EVERY `ShiftFirst3 D w`, `P i j = 0` forces `i = j` (and `|V| ≡ 2 [MOD 3]`); hence EVERY
off-diagonal entry of `P = (I + 3A - J)⁻¹` is strictly positive (`∀ i ≠ j, 0 < P i j`)! -/
theorem shiftFirst3_offdiag_pos [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) {i j : V} (hne : i ≠ j) :
    0 < shiftInv3 D i j := by
  refine (shiftFirst3_shiftInv3_nonneg F i j).lt_of_ne' fun hzero => ?_
  let K : Matrix V V ℤ := Matrix.of fun k l =>
    (if k = l then (1 : ℤ) else 0) + 3 * (if D k l then 1 else 0)
  have hlift : (Int.castRingHom ℝ).mapMatrix K =
      Matrix.of fun k l => (if k = l then (1 : ℝ) else 0) + 3 * (if D k l then 1 else 0) := by
    ext k l; simp [K, RingHom.mapMatrix_apply]
  have hred : (Int.castRingHom (ZMod 3)).mapMatrix K = 1 := by
    ext k l
    simp only [K, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_mul,
      Matrix.one_apply, apply_ite (Int.castRingHom (ZMod 3)), map_one, map_zero]
    have h3 : (Int.castRingHom (ZMod 3)) (3 : ℤ) = 0 := by decide
    rw [h3, zero_mul, add_zero]
  have hnz : (Int.castRingHom ℝ) (invNum K i j) = 0 := by
    rw [map_invNum, hlift]
    refine invNum_zero _ (fun k => shiftInv3 D k j) i j (fun k => ?_) hzero
    change (∑ l : V, ((if k = l then (1 : ℝ) else 0) + 3 * (if D k l then 1 else 0)) *
      shiftInv3 D l j) = _
    have hpt : ∀ l : V, ((if k = l then (1 : ℝ) else 0) + 3 * (if D k l then 1 else 0)) *
        shiftInv3 D l j = (if k = l then shiftInv3 D l j else 0) +
        3 * (if D k l then shiftInv3 D l j else 0) := fun l => by split_ifs <;> ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← sum_filter]
    have hcol := shiftFirst3_shiftInv3_col F k j
    rw [outN] at hcol
    linarith
  have hint : invNum K i j = 0 := by
    change ((invNum K i j : ℤ) : ℝ) = 0 at hnz
    exact_mod_cast hnz
  have hsmall := congrArg (Int.castRingHom (ZMod 3)) hint
  rw [map_invNum, hred, map_zero] at hsmall
  simp only [invNum, Matrix.adjugate_one, Matrix.det_one, Matrix.one_apply, sum_ite_eq,
    sum_ite_eq', mem_univ, ↓reduceIte, hne, mul_zero, zero_add, mul_one] at hsmall
  exact one_ne_zero hsmall

/-- **Exact Rectangle Mass Identity (`shiftFirst3_rectangle`):**
For EVERY pair `(i, j)`,
`9 * ∑_{u ∈ O_i, v ∈ I_j} P u v = W - w i - w' j + P i j + 3 * 1_{D i j} + 1 - δ_{ij}`! -/
theorem shiftFirst3_rectangle [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (i j : V) :
    9 * (∑ u ∈ outN D i, ∑ v ∈ inN D j, shiftInv3 D u v) =
      (∑ x : V, w x) - w i - revWeight D j + shiftInv3 D i j +
      (if D i j then (3 : ℝ) else 0) + 1 - (if i = j then 1 else 0) := by
  have hsum := sum_congr (s₁ := outN D i) rfl fun u _ => shiftFirst3_shiftInv3_row F u j
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq',
    show (if j ∈ outN D i then (1 : ℝ) else 0) = (if D i j then 1 else 0) by simp [mem_outN]] at hsum
  have hrow_u : (∑ u ∈ outN D i, ∑ k : V, shiftInv3 D u k) = ∑ u ∈ outN D i, w u :=
    sum_congr rfl fun u _ => shiftFirst3_row_sum F u
  rw [hrow_u] at hsum
  have hcol := shiftFirst3_shiftInv3_col F i j
  have heqi := F.heq i
  change shiftInv3 D i j + 3 * (∑ k ∈ outN D i, shiftInv3 D k j) - revWeight D j =
    if i = j then 1 else 0 at hcol
  have hite : (if D i j then (3 : ℝ) else 0) = 3 * (if D i j then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  rw [hite]
  linear_combination 3 * hsum + heqi - hcol

/-! ## Section 3: Pure-`P ≥ 0` Weight Floors, Cut Expansion, & Exact `P`-Operator Identities -/

/-- **Sharpened Diagonal Weight Floor (`shiftFirst3_diagonal_weight_floor`):**
On EVERY `ShiftFirst3 D w`, `1/2 + P i i ≤ w i`, `1/2 + P j j ≤ w' j`, and
`n/2 + tr(P) ≤ W`! -/
theorem shiftFirst3_diagonal_weight_floor [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) :
    (∀ i : V, (1 : ℝ) / 2 + shiftInv3 D i i ≤ w i) ∧
    (∀ j : V, (1 : ℝ) / 2 + shiftInv3 D j j ≤ revWeight D j) ∧
    ((Fintype.card V : ℝ) / 2 + ∑ i : V, shiftInv3 D i i ≤ ∑ v : V, w v) := by
  have hirr : ∀ v : V, ¬ D v v := isQFree_irrefl (by omega) F.hf
  have hw_le : ∀ i : V, (1 : ℝ) / 2 + shiftInv3 D i i ≤ w i := fun i => by
    have hrow := shiftFirst3_shiftInv3_row F i i
    rw [shiftFirst3_row_sum F i] at hrow
    simp only [↓reduceIte] at hrow
    have hnot : i ∉ inN D i := by simp [mem_inN, hirr i]
    have hsub : insert i (inN D i) ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => shiftFirst3_shiftInv3_nonneg F i k
    rw [sum_insert hnot, shiftFirst3_row_sum F i] at hle
    linarith
  have hwp_le : ∀ j : V, (1 : ℝ) / 2 + shiftInv3 D j j ≤ revWeight D j := fun j => by
    have hcol := shiftFirst3_shiftInv3_col F j j
    simp only [↓reduceIte] at hcol
    have hnot : j ∉ outN D j := by simp [mem_outN, hirr j]
    have hsub : insert j (outN D j) ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => shiftFirst3_shiftInv3_nonneg F k j
    rw [sum_insert hnot] at hle
    change shiftInv3 D j j + ∑ k ∈ outN D j, shiftInv3 D k j ≤ revWeight D j at hle
    change shiftInv3 D j j + 3 * (∑ k ∈ outN D j, shiftInv3 D k j) - revWeight D j = 1 at hcol
    linarith
  refine ⟨hw_le, hwp_le, ?_⟩
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hw_le i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith

/-- **Exact Backward-Arc Mass Identity (`shiftFirst3_backward_arc_mass`):**
`3 * (∑ i, ∑ j ∈ outN D i, P j i) + ∑ i, P i i = |V| + W`! -/
theorem shiftFirst3_backward_arc_mass [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) :
    3 * (∑ i : V, ∑ j ∈ outN D i, shiftInv3 D j i) + (∑ i : V, shiftInv3 D i i) =
      (Fintype.card V : ℝ) + ∑ v : V, w v := by
  have hsum := sum_congr (s₁ := univ) rfl fun i _ => shiftFirst3_shiftInv3_col F i i
  simp only [↓reduceIte, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hsum
  change (∑ i : V, shiftInv3 D i i) + 3 * (∑ i : V, ∑ j ∈ outN D i, shiftInv3 D j i) -
    (∑ i : V, revWeight D i) = (Fintype.card V : ℝ) at hsum
  rw [shiftFirst3_revWeight_sum_eq F] at hsum
  linarith

/-- **Exact Weight-Farkas Matrix Lock (`shiftFirst3_weight_farkas_lock`):**
For ANY `p : V → ℝ` with `∑ p = 1`, setting `ε k := p(gapN D k) - p(inN D k)`:
`w' j = 2 * p j + 3 * ∑ k, P k j * ε k + ∑ k, P k j * (p k + 3 * p(outN D k))`! -/
theorem shiftFirst3_weight_farkas_lock [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) {p : V → ℝ} (hp_sum : ∑ v : V, p v = 1) (j : V) :
    revWeight D j =
      2 * p j +
      3 * (∑ k : V, shiftInv3 D k j * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u)) +
      ∑ k : V, shiftInv3 D k j * (p k + 3 * ∑ u ∈ outN D k, p u) := by
  have hf2 : IsQFree D 2 := fun t ht hle => F.hf t ht (by omega)
  -- For each `k`: `1 - 2 * ((shiftMat3 D)ᵀ *ᵥ p) k = p k + 3 p(O_k) + 3 (p(Z_k) - p(I_k))`!
  have hrow_id : ∀ k : V,
      1 - 2 * ((shiftMat3 D)ᵀ *ᵥ p) k =
        3 * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u) +
        (p k + 3 * ∑ u ∈ outN D k, p u) := fun k => by
    rw [shiftMat3_transpose_mulVec, hp_sum]
    have h4 := four_way_sum hf2 p k
    rw [hp_sum] at h4
    linarith
  have hP_Mp : (∑ k : V, shiftInv3 D k j * ((shiftMat3 D)ᵀ *ᵥ p) k) = p j := by
    have h1 : ((shiftInv3 D)ᵀ *ᵥ ((shiftMat3 D)ᵀ *ᵥ p)) j = p j := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, shiftFirst3_mul_shiftInv3 F,
        Matrix.transpose_one, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using h1
  have hsum := sum_congr (s₁ := univ) rfl fun k _ =>
    congrArg (fun t => shiftInv3 D k j * t) (hrow_id k)
  have hpt1 : ∀ k : V, shiftInv3 D k j * (1 - 2 * ((shiftMat3 D)ᵀ *ᵥ p) k) =
      shiftInv3 D k j - 2 * (shiftInv3 D k j * ((shiftMat3 D)ᵀ *ᵥ p) k) := fun _ => by ring
  have hpt2 : ∀ k : V, shiftInv3 D k j *
      (3 * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u) + (p k + 3 * ∑ u ∈ outN D k, p u)) =
      3 * (shiftInv3 D k j * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u)) +
      shiftInv3 D k j * (p k + 3 * ∑ u ∈ outN D k, p u) := fun _ => by ring
  simp_rw [hpt1, hpt2, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [hP_Mp] at hsum
  change revWeight D j - 2 * p j = _ at hsum
  linarith

/-- **Simultaneous Opposite-Sign `P`-Operator Identities & Exact Quadratic Energy
(`shiftFirst3_opposite_sign_operator`):**
For ANY `p : V → ℝ` with `∑ p = 1`, `f k := p(inN D k) - p(outN D k)`,
`s k := p(gapN D k) - p(inN D k)`:
1. Column identity: `∑_k P k j * f k = p j + ∑_k P k j * s k`;
2. Mirror row identity: `2 * ∑_k P i k * f k = -p i - ∑_k P i k * s k`;
3. Exact quadratic energy: `∑_i ∑_j f i * P i j * f j = -(1/2) * (∑_i p i * s i) - (1/2) * (∑_i ∑_j s i * P i j * s j)`. -/
theorem shiftFirst3_opposite_sign_operator [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) {p : V → ℝ} (hp_sum : ∑ v : V, p v = 1) :
    let f : V → ℝ := fun k => (∑ u ∈ inN D k, p u) - ∑ u ∈ outN D k, p u
    let s : V → ℝ := fun k => (∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u
    (∀ j : V, (∑ k : V, shiftInv3 D k j * f k) = p j + ∑ k : V, shiftInv3 D k j * s k) ∧
    (∀ i : V, 2 * (∑ k : V, shiftInv3 D i k * f k) = -p i - ∑ k : V, shiftInv3 D i k * s k) ∧
    (∑ i : V, ∑ j : V, f i * shiftInv3 D i j * f j) =
      -((1 : ℝ) / 2) * (∑ i : V, p i * s i) -
      ((1 : ℝ) / 2) * (∑ i : V, ∑ j : V, s i * shiftInv3 D i j * s j) := by
  have hf2 : IsQFree D 2 := fun t ht hle => F.hf t ht (by omega)
  intro f s
  -- 1. `((shiftMat3 D)ᵀ *ᵥ p) k = f k - s k`:
  have hcol_M : ∀ k : V, ((shiftMat3 D)ᵀ *ᵥ p) k = f k - s k := fun k => by
    rw [shiftMat3_transpose_mulVec, hp_sum]
    have h4 := four_way_sum hf2 p k
    rw [hp_sum] at h4
    dsimp only [f, s]; linarith
  -- 2. `(shiftMat3 D *ᵥ p) k = -2 * f k - s k`:
  have hrow_M : ∀ k : V, (shiftMat3 D *ᵥ p) k = -2 * f k - s k := fun k => by
    rw [shiftMat3_mulVec, hp_sum]
    have h4 := four_way_sum hf2 p k
    rw [hp_sum] at h4
    dsimp only [f, s]; linarith
  have hcol_id : ∀ j : V, (∑ k : V, shiftInv3 D k j * f k) = p j + ∑ k : V, shiftInv3 D k j * s k := fun j => by
    have h1 : ((shiftInv3 D)ᵀ *ᵥ ((shiftMat3 D)ᵀ *ᵥ p)) j = p j := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, shiftFirst3_mul_shiftInv3 F,
        Matrix.transpose_one, Matrix.one_mulVec]
    have h1' : (∑ k : V, shiftInv3 D k j * ((shiftMat3 D)ᵀ *ᵥ p) k) = p j := by
      simpa [Matrix.mulVec, dotProduct] using h1
    simp_rw [hcol_M, mul_sub, sum_sub_distrib] at h1'
    linarith
  have hrow_id : ∀ i : V, 2 * (∑ k : V, shiftInv3 D i k * f k) = -p i - ∑ k : V, shiftInv3 D i k * s k := fun i => by
    have h1 : (shiftInv3 D *ᵥ (shiftMat3 D *ᵥ p)) i = p i := by
      rw [Matrix.mulVec_mulVec, shiftFirst3_shiftInv3_mul F, Matrix.one_mulVec]
    have h1' : (∑ k : V, shiftInv3 D i k * (shiftMat3 D *ᵥ p) k) = p i := by
      simpa [Matrix.mulVec, dotProduct] using h1
    simp_rw [hrow_M] at h1'
    have hpt : ∀ k : V, shiftInv3 D i k * (-2 * f k - s k) =
        -(2 * (shiftInv3 D i k * f k)) - shiftInv3 D i k * s k := fun _ => by ring
    simp_rw [hpt, sum_sub_distrib, sum_neg_distrib, ← mul_sum] at h1'
    linarith
  -- 3. Quadratic energy: pair `f i` with `hrow_id i`, then use `p · f = 0` and `hcol_id`!
  have hpf_zero : (∑ i : V, p i * f i) = 0 := by
    have hswap : (∑ i : V, p i * ∑ u ∈ inN D i, p u) = ∑ i : V, p i * ∑ u ∈ outN D i, p u := by
      have ha : ∀ i : V, p i * ∑ u ∈ inN D i, p u = ∑ u : V, if D u i then p i * p u else 0 := fun i => by
        rw [inN, sum_filter, mul_sum]; exact sum_congr rfl fun u _ => by split_ifs <;> ring
      have hb : ∀ i : V, p i * ∑ u ∈ outN D i, p u = ∑ u : V, if D i u then p i * p u else 0 := fun i => by
        rw [outN, sum_filter, mul_sum]; exact sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by split_ifs <;> ring
    have hpt : ∀ i : V, p i * f i = p i * (∑ u ∈ inN D i, p u) - p i * (∑ u ∈ outN D i, p u) := fun _ => by
      dsimp only [f]; ring
    simp_rw [hpt, sum_sub_distrib, hswap, sub_self]
  have hq : 2 * (∑ i : V, ∑ j : V, f i * shiftInv3 D i j * f j) =
      -(∑ i : V, p i * s i) - (∑ i : V, ∑ j : V, s i * shiftInv3 D i j * s j) := by
    have hlhs : 2 * (∑ i : V, ∑ j : V, f i * shiftInv3 D i j * f j) =
        ∑ i : V, f i * (2 * ∑ j : V, shiftInv3 D i j * f j) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [hlhs]
    have hsub := sum_congr (s₁ := univ) rfl fun i _ => congrArg (fun t => f i * t) (hrow_id i)
    rw [hsub]
    have hpt1 : ∀ i : V, f i * (-p i - ∑ j : V, shiftInv3 D i j * s j) =
        -(p i * f i) - ∑ j : V, shiftInv3 D i j * f i * s j := fun i => by
      rw [mul_sub, mul_sum]; congr 1
      · ring
      · exact sum_congr rfl fun j _ => by ring
    simp_rw [hpt1, sum_sub_distrib, sum_neg_distrib, hpf_zero, neg_zero, zero_sub]
    have hswap2 : (∑ i : V, ∑ j : V, shiftInv3 D i j * f i * s j) =
        ∑ j : V, s j * (∑ i : V, shiftInv3 D i j * f i) := by
      rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [hswap2]
    have hcol_sub := sum_congr (s₁ := univ) rfl fun j _ => congrArg (fun t => s j * t) (hcol_id j)
    rw [hcol_sub]
    have hpt2 : ∀ j : V, s j * (p j + ∑ i : V, shiftInv3 D i j * s i) =
        p j * s j + ∑ i : V, s i * shiftInv3 D i j * s j := fun j => by
      rw [mul_add, mul_sum]; congr 1
      · ring
      · exact sum_congr rfl fun i _ => by ring
    simp_rw [hpt2, sum_add_distrib]
    have hswap3 : (∑ j : V, ∑ i : V, s i * shiftInv3 D i j * s j) =
        ∑ i : V, ∑ j : V, s i * shiftInv3 D i j * s j := sum_comm
    rw [hswap3]; ring
  exact ⟨hcol_id, hrow_id, by linarith⟩

/-- **Exact `D`-to-`(w - w')` Transport Identity (`shiftFirst3_deficit_transport`):**
`w j - w' j = 3 * ∑_i P i j * (w(I_i) - w(O_i))` for EVERY `j : V`! -/
theorem shiftFirst3_deficit_transport [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (j : V) :
    w j - revWeight D j =
      3 * ∑ i : V, shiftInv3 D i j * ((∑ u ∈ inN D i, w u) - ∑ u ∈ outN D i, w u) := by
  have hMw : ∀ i : V, ((shiftMat3 D)ᵀ *ᵥ w) i = 1 + 3 * ((∑ u ∈ inN D i, w u) - ∑ u ∈ outN D i, w u) := fun i => by
    rw [shiftMat3_transpose_mulVec]
    linarith [F.heq i]
  have h1 : ((shiftInv3 D)ᵀ *ᵥ ((shiftMat3 D)ᵀ *ᵥ w)) j = w j := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, shiftFirst3_mul_shiftInv3 F,
      Matrix.transpose_one, Matrix.one_mulVec]
  have h2 : (∑ i : V, shiftInv3 D i j * ((shiftMat3 D)ᵀ *ᵥ w) i) = w j := by
    simpa [Matrix.mulVec, dotProduct] using h1
  simp_rw [hMw] at h2
  have hpt : ∀ i : V, shiftInv3 D i j * (1 + 3 * ((∑ u ∈ inN D i, w u) - ∑ u ∈ outN D i, w u)) =
      shiftInv3 D i j + 3 * (shiftInv3 D i j * ((∑ u ∈ inN D i, w u) - ∑ u ∈ outN D i, w u)) := fun _ => by ring
  simp_rw [hpt, sum_add_distrib, ← mul_sum] at h2
  change revWeight D j + 3 * _ = w j at h2
  linarith

/-- **Universal `1/2`-Cut Expansion of `P = (I + 3A - J)⁻¹` (`shiftFirst3_cut_flow_ge_half`):**
For EVERY nonempty proper subset `T ⊂ univ`, BOTH cut flows of `P` satisfy
`1 / 2 ≤ ∑_{t ∈ T, j ∉ T} P t j` and `1 / 2 ≤ ∑_{i ∉ T, t ∈ T} P i t`! -/
theorem shiftFirst3_cut_flow_ge_half [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) {T : Finset V} (hTne : T.Nonempty) (hTssub : T ⊂ univ) :
    ((1 : ℝ) / 2 ≤ ∑ t ∈ T, ∑ j ∈ univ \ T, shiftInv3 D t j) ∧
    ((1 : ℝ) / 2 ≤ ∑ i ∈ univ \ T, ∑ t ∈ T, shiftInv3 D i t) := by
  have hfwd : ∀ (D0 : V → V → Prop) [DecidableRel D0] (w0 : V → ℝ) (F0 : ShiftFirst3 D0 w0),
      (1 : ℝ) / 2 ≤ ∑ t ∈ T, ∑ j ∈ univ \ T, shiftInv3 D0 t j := by
    intro D0 _ w0 F0
    let U : Finset V := univ \ T
    have hUne : U.Nonempty := by
      obtain ⟨u, _, huT⟩ := exists_of_ssubset hTssub
      exact ⟨u, mem_sdiff.mpr ⟨mem_univ u, huT⟩⟩
    have hUssub : U ⊂ univ := by
      obtain ⟨t0, ht0⟩ := hTne
      exact ⟨subset_univ U, fun huniv => (mem_sdiff.mp (huniv (mem_univ t0))).2 ht0⟩
    let _ : Nonempty U := hUne.to_subtype
    let Q : U → U → ℝ := fun a b =>
      1 - (if a = b then (1 : ℝ) else 0) - 3 * (if D0 a.val b.val then (1 : ℝ) else 0)
    have hno_bad : ¬ ∃ y ∈ LeanCH.BR.FiniteDual.simplex (V := U),
        ∀ a : U, LeanCH.BR.FiniteDual.row Q y a < 0 := by
      rintro ⟨y, ⟨hy_nn, hy_sum⟩, hy_neg⟩
      let S : Finset V := U.filter fun v => ∃ h : v ∈ U, 0 < y ⟨v, h⟩
      have hSne : S.Nonempty := by
        by_contra hemp
        have h0 : ∀ a : U, y a = 0 := fun a => by
          have hle : y a ≤ 0 := by
            by_contra hpos; push Not at hpos
            exact hemp ⟨a.val, mem_filter.mpr ⟨a.property, a.property, hpos⟩⟩
          exact le_antisymm hle (hy_nn a)
        have : ∑ a : U, y a = 0 := sum_eq_zero fun a _ => h0 a
        linarith
      have hS_sub_U : S ⊆ U := filter_subset _ _
      let yV : V → ℝ := fun v => if h : v ∈ U then y ⟨v, h⟩ else 0
      have hyV_pos : ∀ v ∈ S, 0 < yV v := fun v hv => by
        obtain ⟨hvU, hpos⟩ := (mem_filter.mp hv).2
        simp only [yV, hvU, ↓reduceDIte]; exact hpos
      obtain ⟨u0, hu0S, hu0_le⟩ := F0.hsub S hSne (lt_of_le_of_lt hS_sub_U hUssub) yV hyV_pos
      have hu0U : u0 ∈ U := hS_sub_U hu0S
      have hy_zero_out : ∀ b : U, b.val ∉ S → y b = 0 := fun b hb => by
        have hle : y b ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hb (mem_filter.mpr ⟨b.property, b.property, hpos⟩)
        exact le_antisymm hle (hy_nn b)
      have hsumS : ∑ v ∈ S, yV v = 1 := by
        have h1 : (∑ v ∈ S, yV v) = ∑ v ∈ U, yV v :=
          sum_subset hS_sub_U fun v hvU hvS => by
            simp only [yV, hvU, ↓reduceDIte]; exact hy_zero_out ⟨v, hvU⟩ hvS
        rw [h1, ← U.sum_coe_sort yV]
        simpa [yV] using hy_sum
      have houtS : (∑ v ∈ outN D0 u0 ∩ S, yV v) =
          ∑ b : U, if D0 u0 b.val then y b else 0 := by
        have h1 : (∑ v ∈ outN D0 u0 ∩ S, yV v) = ∑ v ∈ S, if D0 u0 v then yV v else 0 := by
          rw [← sum_filter]; congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
        have h2 : (∑ v ∈ S, if D0 u0 v then yV v else 0) = ∑ v ∈ U, if D0 u0 v then yV v else 0 :=
          sum_subset hS_sub_U fun v hvU hvS => by
            simp only [yV, hvU, ↓reduceDIte, hy_zero_out ⟨v, hvU⟩ hvS, ite_self]
        rw [h1, h2, ← U.sum_coe_sort (fun v => if D0 u0 v then yV v else 0)]
        refine sum_congr rfl fun b _ => by simp only [yV, b.property, ↓reduceDIte]
      have hneg := hy_neg ⟨u0, hu0U⟩
      dsimp only [LeanCH.BR.FiniteDual.row, Q] at hneg
      have hpt : ∀ b : U,
          (1 - (if (⟨u0, hu0U⟩ : U) = b then (1 : ℝ) else 0) - 3 * (if D0 u0 b.val then (1 : ℝ) else 0)) * y b =
          y b - (if (⟨u0, hu0U⟩ : U) = b then y b else 0) - 3 * (if D0 u0 b.val then y b else 0) := fun b => by
        split_ifs <;> ring
      simp_rw [hpt, sum_sub_distrib, ← mul_sum] at hneg
      simp only [sum_ite_eq, mem_univ, ↓reduceIte, hy_sum] at hneg
      have hyu : yV u0 = y ⟨u0, hu0U⟩ := by simp only [yV, hu0U, ↓reduceDIte]
      rw [hsumS, houtS, hyu] at hu0_le
      linarith
    obtain ⟨qU, ⟨hqU_nn, hqU_sum⟩, hqU_col⟩ := LeanCH.BR.FiniteDual.fair_of_no_bad Q hno_bad
    let q : V → ℝ := fun v => if h : v ∈ U then qU ⟨v, h⟩ else 0
    have hq_nn : ∀ v : V, 0 ≤ q v := fun v => by
      by_cases hv : v ∈ U
      · simp only [q, hv, ↓reduceDIte]; exact hqU_nn ⟨v, hv⟩
      · simp only [q, hv, ↓reduceDIte]; exact le_rfl
    have hq_sum_U : ∑ v ∈ U, q v = 1 := by
      rw [← U.sum_coe_sort q]
      simpa [q] using hqU_sum
    have hq_sum : ∑ v : V, q v = 1 := by
      rw [← sum_subset (subset_univ U) fun v _ hv => by simp [q, hv], hq_sum_U]
    have hMq_le_U : ∀ u ∈ U, ((shiftMat3 D0)ᵀ *ᵥ q) u ≤ 0 := fun u huU => by
      rw [shiftMat3_transpose_mulVec, hq_sum]
      have hcol := hqU_col ⟨u, huU⟩
      dsimp only [LeanCH.BR.FiniteDual.col, Q] at hcol
      have hpt : ∀ a : U, qU a *
          (1 - (if a = (⟨u, huU⟩ : U) then (1 : ℝ) else 0) - 3 * (if D0 a.val u then (1 : ℝ) else 0)) =
          qU a - (if a = (⟨u, huU⟩ : U) then qU a else 0) - 3 * (if D0 a.val u then qU a else 0) := fun a => by
        split_ifs <;> ring
      simp_rw [hpt, sum_sub_distrib, ← mul_sum] at hcol
      simp only [sum_ite_eq', mem_univ, ↓reduceIte, hqU_sum] at hcol
      have hin : (∑ v ∈ inN D0 u, q v) = ∑ a : U, if D0 a.val u then qU a else 0 := by
        have h1 : (∑ v ∈ inN D0 u, q v) = ∑ v ∈ U, if D0 v u then q v else 0 := by
          rw [inN, sum_filter, ← sum_subset (subset_univ U) fun v _ hv => by simp [q, hv]]
        rw [h1, ← U.sum_coe_sort (fun v => if D0 v u then q v else 0)]
        exact sum_congr rfl fun a _ => by simp only [q, a.property, ↓reduceDIte]
      rw [hin]; simp only [q, huU, ↓reduceDIte]; linarith
    have hMq_le_T : ∀ t ∈ T, ((shiftMat3 D0)ᵀ *ᵥ q) t ≤ 2 := fun t htT => by
      rw [shiftMat3_transpose_mulVec, hq_sum]
      have htU : t ∉ U := fun h => (mem_sdiff.mp h).2 htT
      have hqt0 : q t = 0 := by simp only [q, htU, ↓reduceDIte]
      have hin_le : ∑ v ∈ inN D0 t, q v ≤ 1 := by
        rw [← hq_sum]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hq_nn v
      linarith
    have hq_le_2P : ∀ j : V, q j ≤ 2 * ∑ t ∈ T, shiftInv3 D0 t j := fun j => by
      have h1 : ((shiftInv3 D0)ᵀ *ᵥ ((shiftMat3 D0)ᵀ *ᵥ q)) j = q j := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, shiftFirst3_mul_shiftInv3 F0,
          Matrix.transpose_one, Matrix.one_mulVec]
      have hsplit : (∑ i : V, shiftInv3 D0 i j * ((shiftMat3 D0)ᵀ *ᵥ q) i) =
          (∑ t ∈ T, shiftInv3 D0 t j * ((shiftMat3 D0)ᵀ *ᵥ q) t) +
          ∑ u ∈ U, shiftInv3 D0 u j * ((shiftMat3 D0)ᵀ *ᵥ q) u := by
        have hun : T ∪ U = univ := by
          ext v; simp [U]
        rw [← hun, sum_union (disjoint_sdiff)]
      have hU_nonpos : ∑ u ∈ U, shiftInv3 D0 u j * ((shiftMat3 D0)ᵀ *ᵥ q) u ≤ 0 :=
        sum_nonpos fun u hu => mul_nonpos_of_nonneg_of_nonpos
          (shiftFirst3_shiftInv3_nonneg F0 u j) (hMq_le_U u hu)
      have hT_le : ∑ t ∈ T, shiftInv3 D0 t j * ((shiftMat3 D0)ᵀ *ᵥ q) t ≤
          2 * ∑ t ∈ T, shiftInv3 D0 t j := by
        rw [mul_sum]
        exact sum_le_sum fun t ht => by
          have := mul_le_mul_of_nonneg_left (hMq_le_T t ht) (shiftFirst3_shiftInv3_nonneg F0 t j)
          linarith
      have hq_eq : q j = ∑ i : V, shiftInv3 D0 i j * ((shiftMat3 D0)ᵀ *ᵥ q) i := by
        simpa [Matrix.mulVec, dotProduct] using h1.symm
      linarith
    have hsum_j := sum_le_sum fun j (_ : j ∈ U) => hq_le_2P j
    rw [hq_sum_U, ← mul_sum, sum_comm] at hsum_j
    linarith
  refine ⟨hfwd D w F, ?_⟩
  have hrev := hfwd (fun a b => D b a) (revWeight D) (shiftFirst3_reverse F)
  have hswap : (∑ t ∈ T, ∑ j ∈ univ \ T, shiftInv3 (fun a b => D b a) t j) =
      ∑ i ∈ univ \ T, ∑ t ∈ T, shiftInv3 D i t := by
    have h1 : (∑ t ∈ T, ∑ j ∈ univ \ T, shiftInv3 (fun a b => D b a) t j) =
        ∑ t ∈ T, ∑ j ∈ univ \ T, shiftInv3 D j t :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [shiftInv3_revAdj]; rfl
    exact h1.trans sum_comm
  linarith

/-- **Strict Dual `L¹` Asymmetry Upgrade on `ShiftFirst3` (`shiftFirst3_strict_dual_L1_of_nonneg_col`):**
For ANY `p ∈ Δ(V)` with `0 ≤ ε k := p(gapN D k) - p(inN D k)` everywhere,
`2 + (4 / 3) * ∑ k, w k * ε k + (2 / 3) * ∑ k, w' k * ε k ≤ ∑ v, |w v - w' v|`
(giving STRICT `2 < ∑ v, |w v - w' v|` whenever `0 < ε` everywhere, e.g., from `ShiftContact`!). -/
theorem shiftFirst3_strict_dual_L1_of_nonneg_col [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) {p : V → ℝ}
    (hp_nn : ∀ v : V, 0 ≤ p v) (hp_sum : ∑ v : V, p v = 1)
    (hp_col : ∀ k : V, 0 ≤ (∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u) :
    2 + (4 : ℝ) / 3 * (∑ k : V, w k * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u)) +
        (2 : ℝ) / 3 * (∑ k : V, revWeight D k * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u)) ≤
      ∑ v : V, |w v - revWeight D v| := by
  let f : V → ℝ := fun k => (∑ u ∈ inN D k, p u) - ∑ u ∈ outN D k, p u
  let s : V → ℝ := fun k => (∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u
  obtain ⟨hcol, hrow, _⟩ := shiftFirst3_opposite_sign_operator F hp_sum
  -- Sum `hcol` over `j`: `∑ k, w k * f k = 1 + ∑ k, w k * s k`!
  have hwf : (∑ k : V, w k * f k) = 1 + ∑ k : V, w k * s k := by
    have h1 := sum_congr (s₁ := univ) rfl fun j _ => hcol j
    rw [sum_add_distrib, hp_sum, sum_comm, sum_comm (s := univ) (t := univ)
      (f := fun j k => shiftInv3 D k j * s k)] at h1
    have hl : (∑ k : V, ∑ j : V, shiftInv3 D k j * f k) = ∑ k : V, w k * f k :=
      sum_congr rfl fun k _ => by rw [← sum_mul, shiftFirst3_row_sum F k]
    have hr : (∑ k : V, ∑ j : V, shiftInv3 D k j * s k) = ∑ k : V, w k * s k :=
      sum_congr rfl fun k _ => by rw [← sum_mul, shiftFirst3_row_sum F k]
    rw [hl, hr] at h1; exact h1
  -- Sum `hrow` over `i`: `2 * ∑ k, w' k * f k = -1 - ∑ k, w' k * s k`!
  have hwpf : 2 * (∑ k : V, revWeight D k * f k) = -1 - ∑ k : V, revWeight D k * s k := by
    have h1 := sum_congr (s₁ := univ) rfl fun i _ => hrow i
    rw [← mul_sum, sum_sub_distrib, sum_neg_distrib, hp_sum, sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun i k => shiftInv3 D i k * s k)] at h1
    have hl : (∑ k : V, ∑ i : V, shiftInv3 D i k * f k) = ∑ k : V, revWeight D k * f k :=
      sum_congr rfl fun k _ => by rw [← sum_mul]; rfl
    have hr : (∑ k : V, ∑ i : V, shiftInv3 D i k * s k) = ∑ k : V, revWeight D k * s k :=
      sum_congr rfl fun k _ => by rw [← sum_mul]; rfl
    rw [hl, hr] at h1; exact h1
  -- Since `|f k| ≤ 3/4`? Even sharper: `f k = p(I_k) - p(O_k)` satisfies `-1 ≤ f k ≤ 1` and
  -- `∑_k (w k - w' k) * f k = (3/2) + ∑ w k s k + (1/2) ∑ w' k s k`!
  -- Better: `0 ≤ p(I_k) ≤ 1/2` (since `p(I_k) ≤ p(Z_k)` and `p(I_k) + p(Z_k) ≤ 1`) and `p(O_k) ≤ 1`,
  -- wait: `∑ (w_k - w'_k) * (f_k + 1/4)`: `-3/4 ≤ f_k + 1/4 ≤ 3/4`!
  -- Check: `p(I_k) ≤ 1/2` (from `2 p(I_k) ≤ p(I_k) + p(Z_k) ≤ 1`), so `f_k ≤ 1/2`!
  -- And `f_k ≥ -1`, so `|f_k + 1/4| ≤ 3/4`!!
  have hband : ∀ k : V, |f k + (1 : ℝ) / 4| ≤ (3 : ℝ) / 4 := fun k => by
    have hf2 : IsQFree D 2 := fun t ht hle => F.hf t ht (by omega)
    have h4 := four_way_sum hf2 p k
    rw [hp_sum] at h4
    have hpk := hp_nn k
    have hO := sum_nonneg fun u (_ : u ∈ outN D k) => hp_nn u
    have hI := sum_nonneg fun u (_ : u ∈ inN D k) => hp_nn u
    have hZ := sum_nonneg fun u (_ : u ∈ gapN D k) => hp_nn u
    have hsk := hp_col k
    rw [abs_le]
    dsimp only [f]
    constructor <;> linarith
  have hzero_shift : ∑ k : V, (w k - revWeight D k) * ((1 : ℝ) / 4) = 0 := by
    rw [← sum_mul, sum_sub_distrib, shiftFirst3_revWeight_sum_eq F, sub_self, zero_mul]
  have hdiff : ∑ k : V, (w k - revWeight D k) * (f k + (1 : ℝ) / 4) =
      (3 : ℝ) / 2 + (∑ k : V, w k * s k) + ((1 : ℝ) / 2) * (∑ k : V, revWeight D k * s k) := by
    have hpt : ∀ k : V, (w k - revWeight D k) * (f k + (1 : ℝ) / 4) =
        w k * f k - revWeight D k * f k + (w k - revWeight D k) * ((1 : ℝ) / 4) := fun _ => by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, hzero_shift, add_zero]
    linarith
  have hbound : ∑ k : V, (w k - revWeight D k) * (f k + (1 : ℝ) / 4) ≤
      ((3 : ℝ) / 4) * ∑ k : V, |w k - revWeight D k| := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    calc (w k - revWeight D k) * (f k + (1 : ℝ) / 4)
        ≤ |(w k - revWeight D k) * (f k + (1 : ℝ) / 4)| := le_abs_self _
      _ = |w k - revWeight D k| * |f k + (1 : ℝ) / 4| := abs_mul _ _
      _ ≤ |w k - revWeight D k| * ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (hband k) (abs_nonneg _)
      _ = ((3 : ℝ) / 4) * |w k - revWeight D k| := by ring
  linarith

/-! ## Section 4: Brand-New `ShiftMinimal3` (`3 P ≥ Aᵀ`) + `3`-Free Coupled Theorems -/

/-- **Entrywise `ShiftMinimal3` Arc Lower Bound (`shiftMinimal3_arc_bound`):**
On EVERY `ShiftMinimal3 D w`, every arc `i → j` satisfies **`1 ≤ 3 * P j i`** (`3 P ≥ Aᵀ`)! -/
theorem shiftMinimal3_arc_bound [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (M : ShiftMinimal3 D w) {i j : V} (hij : D i j) :
    1 ≤ 3 * shiftInv3 D j i := by
  by_contra hlt; push Not at hlt
  let E : V → V → Prop := fun u v => D u v ∧ (u ≠ i ∨ v ≠ j)
  let p : V → ℝ := fun a => shiftInv3 D a i
  let t : ℝ := 3 * w j / (1 - 3 * p j)
  have hden : 0 < 1 - 3 * p j := sub_pos.mpr hlt
  have ht_pos : 0 < t := div_pos (mul_pos (by norm_num) (M.hw_pos j)) hden
  let z : V → ℝ := fun a => w a + t * p a
  have hcost : 3 * z j = t := by
    have heq : t * (1 - 3 * p j) = 3 * w j := div_mul_cancel₀ _ hden.ne'
    dsimp only [z]; linarith
  have hfeas : ∃ z0 : V → ℝ, (∀ a, 0 < z0 a) ∧ ∀ a, (∑ b, z0 b) < z0 a + 3 * ∑ b ∈ outN E a, z0 b := by
    refine ⟨z, fun a => add_pos_of_pos_of_nonneg (M.hw_pos a)
      (mul_nonneg ht_pos.le (shiftFirst3_shiftInv3_nonneg M.toShiftFirst3 a i)), fun a => ?_⟩
    have hslack : (∑ b, z b) + (if a = i then t else 0) < z a + 3 * ∑ b ∈ outN D a, z b := by
      have hcol := shiftFirst3_shiftInv3_col M.toShiftFirst3 a i
      have hwt := congrArg (fun r : ℝ => t * r) hcol
      simp only [mul_ite, mul_one, mul_zero] at hwt
      have heqa := M.heq a
      dsimp only [z, p]
      simp only [sum_add_distrib, ← mul_sum]
      linarith
    by_cases hai : a = i
    · subst a
      have houtE : outN E i = (outN D i).erase j := by
        ext b; simp [outN, E, and_comm]
      rw [houtE]
      simp only [↓reduceIte] at hslack
      have hcut := sum_erase_add (outN D i) z (mem_outN.mpr hij)
      linarith
    · have houtE : outN E a = outN D a := by ext b; simp [outN, E, hai]
      rw [houtE]
      simp only [hai, ↓reduceIte, add_zero] at hslack
      exact hslack
  have hmem := M.hminimal E (fun _ _ h => h.1) hfeas i j hij
  exact hmem.2.elim (fun h => h rfl) (fun h => h rfl)

/-- **Exact Graph-Reversal Duality of `ShiftMinimal3`:** `(D^rev, w')` is ALSO a `ShiftMinimal3`! -/
theorem shiftMinimal3_reverse [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (M : ShiftMinimal3 D w) :
    ShiftMinimal3 (fun a b => D b a) (revWeight D) := by
  refine ⟨shiftFirst3_reverse M.toShiftFirst3, ?_⟩
  intro E _ hsubE ⟨z, hz_pos, hz_bad⟩ i j hji
  -- Build a `ShiftFirst3` on `E` (hence `E^rev` has strictly positive weights!), contradicting `M.hminimal`!
  let Erev : V → V → Prop := fun a b => E b a
  have hfreeE : IsQFree E 3 := isQFree_mono hsubE (isQFree_rev M.hf)
  have hboundary : ∀ v : V → ℝ, (∀ a, 0 ≤ v a) → (∃ a, 0 < v a) → (∃ b, v b = 0) →
      ∃ a : V, (shiftMat3 E *ᵥ v) a ≤ 0 := by
    intro v hv_nn ⟨a0, ha0⟩ ⟨b0, hb0⟩
    let S := univ.filter fun a : V => 0 < v a
    have hSne : S.Nonempty := ⟨a0, mem_filter.mpr ⟨mem_univ _, ha0⟩⟩
    have hSlt : S ⊂ univ := ⟨subset_univ _, fun h => by
      have := (mem_filter.mp (h (mem_univ b0))).2; linarith⟩
    obtain ⟨a, haS, hle⟩ := M.hmin_order S hSne hSlt E (isQFree_subtype hfreeE (· ∈ S)) v
      fun u hu => (mem_filter.mp hu).2
    refine ⟨a, ?_⟩
    rw [shiftMat3_mulVec]
    have hsum_eq : ∑ b : V, v b = ∑ b ∈ S, v b := by
      symm; refine sum_subset (subset_univ _) fun b _ hbnot => ?_
      exact le_antisymm (le_of_not_gt fun h => hbnot (mem_filter.mpr ⟨mem_univ _, h⟩)) (hv_nn b)
    have hout_eq : ∑ b ∈ outN E a, v b = ∑ b ∈ S.filter (E a), v b := by
      have hsub : S.filter (E a) ⊆ outN E a := fun b hb => mem_outN.mpr (mem_filter.mp hb).2
      symm; refine sum_subset hsub fun b hb hbnot => ?_
      exact le_antisymm (le_of_not_gt fun h => hbnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩,
        mem_outN.mp hb⟩)) (hv_nn b)
    rw [hsum_eq, hout_eq]; linarith
  have hsigned : ∀ x : V → ℝ, (∀ a, 0 ≤ (shiftMat3 E *ᵥ x) a) → ∀ a, 0 ≤ x a := by
    intro x hx a
    by_contra! hbad
    obtain ⟨b, _, hbest⟩ := exists_max_image univ (fun k : V => -(x k) / z k) univ_nonempty
    let t := -(x b) / z b
    have ht : 0 < t := (div_pos (neg_pos.mpr hbad) (hz_pos a)).trans_le (hbest a (mem_univ _))
    let v := x + t • z
    have hv_nn : ∀ k, 0 ≤ v k := fun k => by
      change 0 ≤ x k + t * z k
      have hk := (div_le_iff₀ (hz_pos k)).mp (hbest k (mem_univ k)); linarith
    have hvb : v b = 0 := by
      change x b + t * z b = 0; dsimp only [t]; rw [div_mul_cancel₀ _ (hz_pos b).ne']; ring
    have hv_pos_H : ∀ k, 0 < (shiftMat3 E *ᵥ v) k := fun k => by
      rw [show v = x + t • z from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, shiftMat3_mulVec E z k]
      exact add_pos_of_nonneg_of_pos (hx k) (mul_pos ht (sub_pos.mpr (hz_bad k)))
    have hv_ne : ∃ k, 0 < v k := by
      by_contra! h0
      have hv0 : v = 0 := funext fun k => le_antisymm (h0 k) (hv_nn k)
      have hposb := hv_pos_H b; rw [hv0, Matrix.mulVec_zero, Pi.zero_apply] at hposb
      exact lt_irrefl _ hposb
    obtain ⟨k, hk⟩ := hboundary v hv_nn hv_ne ⟨b, hvb⟩
    linarith [hv_pos_H k]
  have hunit : IsUnit (shiftMat3 E) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    have h1 := hsigned (x - y) fun a => by simp [Matrix.mulVec_sub, hxy]
    have h2 := hsigned (y - x) fun a => by simp [Matrix.mulVec_sub, hxy]
    exact funext fun a => le_antisymm (sub_nonneg.mp (h2 a)) (sub_nonneg.mp (h1 a))
  obtain ⟨wE, hwE_eq⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (fun _ => (1 : ℝ))
  have hwE_nn : ∀ a, 0 ≤ wE a := hsigned wE fun a => by rw [congrFun hwE_eq a]; norm_num
  have hwE_ne : ∃ a, 0 < wE a := by
    by_contra! h0
    have hw0 : wE = 0 := funext fun a => le_antisymm (h0 a) (hwE_nn a)
    have h1 := congrFun hwE_eq (Classical.arbitrary V)
    rw [hw0, Matrix.mulVec_zero, Pi.zero_apply] at h1; norm_num at h1
  have hwE_pos : ∀ a, 0 < wE a := fun a => (hwE_nn a).lt_of_ne' fun ha0 => by
    obtain ⟨k, hk⟩ := hboundary wE hwE_nn hwE_ne ⟨a, ha0⟩
    rw [congrFun hwE_eq k] at hk; norm_num at hk
  have hFE : ShiftFirst3 E wE := ⟨hfreeE, hwE_pos, fun a => by
    have h1 := congrFun hwE_eq a; rw [shiftMat3_mulVec] at h1; linarith, M.hmin_order⟩
  have hFErev := shiftFirst3_reverse hFE
  have hfeas_rev : ∃ z0 : V → ℝ, (∀ a, 0 < z0 a) ∧ ∀ a, (∑ b, z0 b) < z0 a + 3 * ∑ b ∈ outN Erev a, z0 b :=
    ⟨revWeight E, hFErev.hw_pos, fun a => by linarith [hFErev.heq a]⟩
  exact M.hminimal Erev (fun u v h => hsubE v u h) hfeas_rev j i hji

/-- **`3×`-Sharpened Degree-Weight Floor on `ShiftMinimal3` (`shiftMinimal3_degree_weight_floor`):**
On EVERY `ShiftMinimal3 D w`, every vertex `i` satisfies:
1. `((outN D i).card : ℝ) + P i i ≤ w' i + 1` (improving `d⁺(i) ≤ 3 w'_i` by `3×`!),
2. `((inN D i).card : ℝ) + P i i ≤ w i + 1`,
3. `(∑ i, ((outN D i).card : ℝ)) + (∑ i, P i i) ≤ W + |V|`! -/
theorem shiftMinimal3_degree_weight_floor [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (M : ShiftMinimal3 D w) :
    (∀ i : V, ((outN D i).card : ℝ) + shiftInv3 D i i ≤ revWeight D i + 1) ∧
    (∀ i : V, ((inN D i).card : ℝ) + shiftInv3 D i i ≤ w i + 1) ∧
    ((∑ i : V, ((outN D i).card : ℝ)) + (∑ i : V, shiftInv3 D i i) ≤
      (∑ v : V, w v) + (Fintype.card V : ℝ)) := by
  have hout : ∀ i : V, ((outN D i).card : ℝ) + shiftInv3 D i i ≤ revWeight D i + 1 := fun i => by
    have hcol := shiftFirst3_shiftInv3_col M.toShiftFirst3 i i
    simp only [↓reduceIte] at hcol
    have hle : ((outN D i).card : ℝ) ≤ 3 * ∑ k ∈ outN D i, shiftInv3 D k i := by
      rw [mul_sum]
      calc ((outN D i).card : ℝ) = ∑ _k ∈ outN D i, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ outN D i, 3 * shiftInv3 D k i :=
          sum_le_sum fun k hk => shiftMinimal3_arc_bound M (mem_outN.mp hk)
    change shiftInv3 D i i + 3 * (∑ k ∈ outN D i, shiftInv3 D k i) - revWeight D i = 1 at hcol
    linarith
  have hin : ∀ i : V, ((inN D i).card : ℝ) + shiftInv3 D i i ≤ w i + 1 := fun i => by
    have hrow := shiftFirst3_shiftInv3_row M.toShiftFirst3 i i
    rw [shiftFirst3_row_sum M.toShiftFirst3 i] at hrow
    simp only [↓reduceIte] at hrow
    have hle : ((inN D i).card : ℝ) ≤ 3 * ∑ k ∈ inN D i, shiftInv3 D i k := by
      rw [mul_sum]
      calc ((inN D i).card : ℝ) = ∑ _k ∈ inN D i, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ inN D i, 3 * shiftInv3 D i k :=
          sum_le_sum fun k hk => shiftMinimal3_arc_bound M (mem_inN.mp hk)
    linarith
  refine ⟨hout, hin, ?_⟩
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hout i
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    shiftFirst3_revWeight_sum_eq M.toShiftFirst3] at hsum
  exact hsum

/-- **Pairwise Common-Neighborhood Cap on `ShiftMinimal3` (`shiftMinimal3_common_out_cap`):**
For EVERY distinct pair `i ≠ j` on `ShiftMinimal3 D w`:
`((outN D i ∩ outN D j).card : ℝ) + P i j ≤ w' j` and
`((inN D i ∩ inN D j).card : ℝ) + P i j ≤ w i`! -/
theorem shiftMinimal3_common_out_cap [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (M : ShiftMinimal3 D w) {i j : V} (hne : i ≠ j) :
    (((outN D i ∩ outN D j).card : ℝ) + shiftInv3 D i j ≤ revWeight D j) ∧
    (((inN D i ∩ inN D j).card : ℝ) + shiftInv3 D i j ≤ w i) := by
  constructor
  · have hcol := shiftFirst3_shiftInv3_col M.toShiftFirst3 i j
    simp only [hne, ↓reduceIte] at hcol
    have hle1 : ((outN D i ∩ outN D j).card : ℝ) ≤
        3 * ∑ k ∈ outN D i ∩ outN D j, shiftInv3 D k j := by
      rw [mul_sum]
      calc ((outN D i ∩ outN D j).card : ℝ) = ∑ _k ∈ outN D i ∩ outN D j, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ outN D i ∩ outN D j, 3 * shiftInv3 D k j :=
          sum_le_sum fun k hk => shiftMinimal3_arc_bound M (mem_outN.mp (mem_inter.mp hk).2)
    have hle2 : ∑ k ∈ outN D i ∩ outN D j, shiftInv3 D k j ≤ ∑ k ∈ outN D i, shiftInv3 D k j :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun k _ _ =>
        shiftFirst3_shiftInv3_nonneg M.toShiftFirst3 k j
    change shiftInv3 D i j + 3 * (∑ k ∈ outN D i, shiftInv3 D k j) - revWeight D j = 0 at hcol
    linarith
  · have hrow := shiftFirst3_shiftInv3_row M.toShiftFirst3 i j
    rw [shiftFirst3_row_sum M.toShiftFirst3 i] at hrow
    simp only [hne, ↓reduceIte] at hrow
    have hle1 : ((inN D i ∩ inN D j).card : ℝ) ≤
        3 * ∑ k ∈ inN D i ∩ inN D j, shiftInv3 D i k := by
      rw [mul_sum]
      calc ((inN D i ∩ inN D j).card : ℝ) = ∑ _k ∈ inN D i ∩ inN D j, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ inN D i ∩ inN D j, 3 * shiftInv3 D i k :=
          sum_le_sum fun k hk => shiftMinimal3_arc_bound M (mem_inN.mp (mem_inter.mp hk).1)
    have hle2 : ∑ k ∈ inN D i ∩ inN D j, shiftInv3 D i k ≤ ∑ k ∈ inN D j, shiftInv3 D i k :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun k _ _ =>
        shiftFirst3_shiftInv3_nonneg M.toShiftFirst3 i k
    linarith

/-- **Pointwise & Global Transitive-Triangle Cap on `ShiftMinimal3` (`shiftMinimal3_transitive_triangle_cap`):**
Plugging `3 P_{uv} ≥ 1` (`v → u`) into `shiftFirst3_rectangle i i` bounds transitive triangles
centered at `i` (`v → i → u` with `v → u`) by `3 t_mid(i) ≤ W - w i - w' i + P i i`, and
globally `3 T(D) ≤ (n - 2) W + tr(P)`! -/
theorem shiftMinimal3_transitive_triangle_cap [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (M : ShiftMinimal3 D w) :
    (∀ i : V, 3 * (((inN D i).sum fun v => ((outN D i).filter fun u => D v u).card) : ℝ) ≤
      (∑ x : V, w x) - w i - revWeight D i + shiftInv3 D i i) ∧
    (3 * (∑ i : V, (((inN D i).sum fun v => ((outN D i).filter fun u => D v u).card) : ℝ)) ≤
      ((Fintype.card V : ℝ) - 2) * (∑ x : V, w x) + ∑ i : V, shiftInv3 D i i) := by
  have hirr : ∀ i : V, ¬ D i i := isQFree_irrefl (by omega) M.hf
  have hpt : ∀ i : V,
      3 * (((inN D i).sum fun v => ((outN D i).filter fun u => D v u).card) : ℝ) ≤
      (∑ x : V, w x) - w i - revWeight D i + shiftInv3 D i i := fun i => by
    have hrect := shiftFirst3_rectangle M.toShiftFirst3 i i
    simp only [hirr i, ↓reduceIte, add_zero, add_sub_cancel_right] at hrect
    have hcard_eq : (((inN D i).sum fun v => ((outN D i).filter fun u => D v u).card) : ℝ) =
        ∑ u ∈ outN D i, ∑ v ∈ inN D i, if D v u then (1 : ℝ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hle : 3 * (∑ u ∈ outN D i, ∑ v ∈ inN D i, if D v u then (1 : ℝ) else 0) ≤
        9 * (∑ u ∈ outN D i, ∑ v ∈ inN D i, shiftInv3 D u v) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun v _ => ?_
      by_cases hvu : D v u
      · simp only [hvu, ↓reduceIte, mul_one]
        linarith [shiftMinimal3_arc_bound M hvu]
      · simp only [hvu, ↓reduceIte, mul_zero]
        exact mul_nonneg (by norm_num) (shiftFirst3_shiftInv3_nonneg M.toShiftFirst3 u v)
    rw [hcard_eq]
    linarith
  refine ⟨hpt, ?_⟩
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, shiftFirst3_revWeight_sum_eq M.toShiftFirst3] at hsum
  linarith

/-- **`ShiftMinimal3` + Weight-Farkas Arc Lift (`shiftMinimal3_farkas_arc_lift`):**
Plugging `3 P k j ≥ 1` (`k ∈ outN D j`) directly into `shiftFirst3_weight_farkas_lock` gives
`6 * p j + ∑_{k ∈ O_j} (p k + 3 * p(O_k) + 3 * ε_k) ≤ 3 * w' j` at every vertex `j`! -/
theorem shiftMinimal3_farkas_arc_lift [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (M : ShiftMinimal3 D w) {p : V → ℝ}
    (hp_nn : ∀ v : V, 0 ≤ p v) (hp_sum : ∑ v : V, p v = 1)
    (hp_col : ∀ k : V, 0 ≤ (∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u) (j : V) :
    6 * p j +
      ∑ k ∈ outN D j,
        (p k + 3 * (∑ u ∈ outN D k, p u) +
          3 * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u)) ≤
      3 * revWeight D j := by
  have hlock := shiftFirst3_weight_farkas_lock M.toShiftFirst3 hp_sum j
  let g : V → ℝ := fun k =>
    p k + 3 * (∑ u ∈ outN D k, p u) + 3 * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u)
  have hg_nn : ∀ k : V, 0 ≤ g k := fun k => by
    dsimp only [g]
    have h1 := hp_nn k
    have h2 : 0 ≤ ∑ u ∈ outN D k, p u := sum_nonneg fun u _ => hp_nn u
    have h3 := hp_col k
    linarith
  have hcomb : 3 * revWeight D j = 6 * p j + ∑ k : V, (3 * shiftInv3 D k j) * g k := by
    have hpt : ∀ k : V, (3 * shiftInv3 D k j) * g k =
        3 * (3 * (shiftInv3 D k j * ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u))) +
        3 * (shiftInv3 D k j * (p k + 3 * ∑ u ∈ outN D k, p u)) := fun k => by
      dsimp only [g]; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
    linarith
  have hsub_le : ∑ k ∈ outN D j, g k ≤ ∑ k : V, (3 * shiftInv3 D k j) * g k := by
    calc ∑ k ∈ outN D j, g k
        ≤ ∑ k ∈ outN D j, (3 * shiftInv3 D k j) * g k :=
          sum_le_sum fun k hk => le_mul_of_one_le_left (hg_nn k) (shiftMinimal3_arc_bound M (mem_outN.mp hk))
      _ ≤ ∑ k : V, (3 * shiftInv3 D k j) * g k :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
            mul_nonneg (mul_nonneg (by norm_num) (shiftFirst3_shiftInv3_nonneg M.toShiftFirst3 k j)) (hg_nn k)
  linarith

/-! ## Section 5: Entrywise `3`-Free `P`-Matrix Laws (`Theorem 1A.1` & `1A.2`) -/

/-- **Entrywise `3`-Free Gap Lower Bound (`shiftFirst3_gap_P_lower`):**
On EVERY `ShiftFirst3 D w`, `2 * w' j - δ_{ij} + P i j ≤ 9 * ∑_{u ∈ gapN D i} P u j`
(matrix form `9 E P ≥ 2 1 (w')ᵀ - I + P`, violated by `C₃`!). -/
theorem shiftFirst3_gap_P_lower [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (i j : V) :
    2 * revWeight D j - (if i = j then (1 : ℝ) else 0) + shiftInv3 D i j ≤
      9 * ∑ u ∈ gapN D i, shiftInv3 D u j := by
  have hf2 : IsQFree D 2 := fun t ht hle => F.hf t ht (by omega)
  have hirr : ∀ v : V, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ a b, D a b → ¬ D b a := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ a b c, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri F.hf
  let z : V → ℝ := fun k => shiftInv3 D k j
  have hz_nn : ∀ k : V, 0 ≤ z k := fun k => shiftFirst3_shiftInv3_nonneg F k j
  have hcol_i := shiftFirst3_shiftInv3_col F i j
  change z i + 3 * (∑ u ∈ outN D i, z u) - revWeight D j = if i = j then 1 else 0 at hcol_i
  -- `S := (outN D i).filter (0 < z)`:
  let S : Finset V := (outN D i).filter fun u => 0 < z u
  by_cases hSne : S.Nonempty
  · have hSsubO : S ⊆ outN D i := filter_subset _ _
    have hSlt : S ⊂ univ := ⟨subset_univ S, fun huniv =>
      hirr i (mem_outN.mp (hSsubO (huniv (mem_univ i))))⟩
    obtain ⟨u, huS, hu_le⟩ := F.hsub S hSne hSlt z fun v hv => (mem_filter.mp hv).2
    have huO : u ∈ outN D i := hSsubO huS
    have hiu : D i u := mem_outN.mp huO
    have hzS_eq : ∑ v ∈ S, z v = ∑ v ∈ outN D i, z v :=
      sum_subset hSsubO fun v hvO hvS =>
        le_antisymm (le_of_not_gt fun hpos => hvS (mem_filter.mpr ⟨hvO, hpos⟩)) (hz_nn v)
    have hzOuS_eq : ∑ v ∈ outN D u ∩ S, z v = ∑ v ∈ outN D u ∩ outN D i, z v :=
      sum_subset (inter_subset_inter_left hSsubO) fun v hv hvS =>
        le_antisymm (le_of_not_gt fun hpos => hvS (mem_inter.mpr ⟨(mem_inter.mp hv).1,
          mem_filter.mpr ⟨(mem_inter.mp hv).2, hpos⟩⟩)) (hz_nn v)
    -- By 3-freeness, `outN D u \ outN D i ⊆ gapN D i`!
    have hsub_gap : outN D u \ outN D i ⊆ gapN D i := fun v hv => by
      obtain ⟨hvuO, hvnotO⟩ := mem_sdiff.mp hv
      have huv : D u v := mem_outN.mp hvuO
      have hniv : ¬ D i v := fun h => hvnotO (mem_outN.mpr h)
      refine mem_gapN.mpr ⟨?_, hniv, ?_⟩
      · rintro rfl; exact hasym v u hiu huv
      · intro hvi; exact hnotri i u v hiu huv hvi
    have hsplit_u : (∑ v ∈ outN D u, z v) =
        (∑ v ∈ outN D u ∩ outN D i, z v) + ∑ v ∈ outN D u \ outN D i, z v := by
      rw [add_comm, ← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    have hgap_le : ∑ v ∈ outN D u \ outN D i, z v ≤ ∑ v ∈ gapN D i, z v :=
      sum_le_sum_of_subset_of_nonneg hsub_gap fun v _ _ => hz_nn v
    have hcol_u := shiftFirst3_shiftInv3_col F u j
    change z u + 3 * (∑ v ∈ outN D u, z v) - revWeight D j = if u = j then 1 else 0 at hcol_u
    have hdu_nn : (0 : ℝ) ≤ if u = j then 1 else 0 := by split_ifs <;> norm_num
    rw [hzS_eq, hzOuS_eq] at hu_le
    linarith
  · -- If `S = ∅`, then `∑_{u ∈ O_i} z u = 0`, so `z i = w' j + δ_{ij}`, impossible unless `z = 0` off `i`!
    have hzO0 : ∑ u ∈ outN D i, z u = 0 := sum_eq_zero fun u huO =>
      le_antisymm (le_of_not_gt fun hpos => hSne ⟨u, mem_filter.mpr ⟨huO, hpos⟩⟩) (hz_nn u)
    have hzi_ge : revWeight D j ≤ z i := by
      have hdi_nn : (0 : ℝ) ≤ if i = j then 1 else 0 := by split_ifs <;> norm_num
      linarith
    have hzi_le : z i ≤ revWeight D j :=
      single_le_sum (f := z) (fun k _ => hz_nn k) (mem_univ i)
    -- So `z i = w' j` and `z k = 0` for all `k ≠ i`; if `i ≠ j` then `z j = 0`, contradicting `w' j ≥ 1/2 + z j`?
    -- Actually `hcol_i` gives `i ≠ j` (else `z i = w' j + 1 > w' j`!), and `∃ k ∉ {i, j}` or `V = {i, j}` (impossible for 3-free ShiftFirst3)!
    -- Wait: `revWeight D j = z i` means `∀ k ≠ i, z k = 0`!
    have hz_other0 : ∀ k : V, k ≠ i → z k = 0 := fun k hki => by
      have hsum_er : z i + ∑ v ∈ univ.erase i, z v = revWeight D j := add_sum_erase univ z (mem_univ i)
      have hrest0 : ∑ v ∈ univ.erase i, z v = 0 := by linarith
      exact (sum_eq_zero_iff_of_nonneg fun v _ => hz_nn v).mp hrest0 k (mem_erase.mpr ⟨hki, mem_univ k⟩)
    -- If `i = j`: `hcol_i` says `z i - w' j = 1`, contradicting `z i ≤ w' j`!
    have hij_ne : i ≠ j := by
      rintro rfl; simp only [↓reduceIte] at hcol_i; linarith
    -- Since `i ≠ j`, `z j = 0`, and `F.heq j` gives some `k ∈ outN D j` with `k ≠ j`!
    -- Look at `hcol_j`: `z j + 3 * ∑_{u ∈ O_j} z u - w' j = 1`!
    -- Since `z u = 0` for `u ≠ i`, we must have `i ∈ O_j` (so `D j i`), AND `3 * z i - w' j = 1`,
    -- giving `2 * w' j = 1`, i.e. `w' j = 1/2`!
    -- Also `F.heq i`: `w i + 3 w(O_i) = W + 1`, so `O_i` is nonempty: pick `u ∈ O_i`.
    -- Since `D j i`, `u ≠ j` (by 2-freeness) and `u ≠ i` (by irrefl)!
    -- By `shiftFirst3_offdiag_pos F`, `u ≠ j → 0 < z u`, contradicting `hz_other0 u`!!
    have hOine : (outN D i).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have heqi := F.heq i
      rw [hemp, sum_empty, mul_zero, add_zero] at heqi
      have hle : w i ≤ ∑ x : V, w x := single_le_sum (fun x _ => (F.hw_pos x).le) (mem_univ i)
      linarith
    obtain ⟨u, huO⟩ := hOine
    have hiu : D i u := mem_outN.mp huO
    have hui : u ≠ i := fun h => hirr i (h ▸ hiu)
    -- Check `u = j`: if `u = j`, then `D i j`; since `z j = 0`, `hcol_j` gives `3 * ∑_{v ∈ O_j} z v = w' j + 1 > 0`,
    -- so `i ∈ O_j` (as `z v = 0` for `v ≠ i`), giving `D j i`, contradicting `hasym i j`!
    have huj : u ≠ j := by
      intro heq; subst u
      have hcol_j := shiftFirst3_shiftInv3_col F j j
      simp only [↓reduceIte] at hcol_j
      have hzj0 : z j = 0 := hz_other0 j hij_ne.symm
      have hOj_sum : ∑ v ∈ outN D j, z v = 0 := sum_eq_zero fun v hv => by
        have hvi : v ≠ i := by intro hv_eq; subst v; exact hasym i j hiu (mem_outN.mp hv)
        exact hz_other0 v hvi
      change z j + 3 * (∑ v ∈ outN D j, z v) - revWeight D j = 1 at hcol_j
      linarith [shiftFirst3_revWeight_pos F j]
    exact ((shiftFirst3_offdiag_pos F huj).ne' (hz_other0 u hui)).elim

/-- **Entrywise `3`-Free In-Neighborhood Upper Bound (`shiftFirst3_in_P_upper`):**
`9 * ∑_{u ∈ inN D i} P u j ≤ 4 * w' j - 2 * δ_{ij} - 7 * P i j`! -/
theorem shiftFirst3_in_P_upper [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (i j : V) :
    9 * (∑ u ∈ inN D i, shiftInv3 D u j) ≤
      4 * revWeight D j - 2 * (if i = j then (1 : ℝ) else 0) - 7 * shiftInv3 D i j := by
  have hf2 : IsQFree D 2 := fun t ht hle => F.hf t ht (by omega)
  have h4 := four_way_sum hf2 (fun k => shiftInv3 D k j) i
  change shiftInv3 D i j + (∑ u ∈ outN D i, shiftInv3 D u j) +
    (∑ u ∈ inN D i, shiftInv3 D u j) + (∑ u ∈ gapN D i, shiftInv3 D u j) = revWeight D j at h4
  have hcol := shiftFirst3_shiftInv3_col F i j
  change shiftInv3 D i j + 3 * (∑ u ∈ outN D i, shiftInv3 D u j) - revWeight D j =
    if i = j then 1 else 0 at hcol
  have hgap := shiftFirst3_gap_P_lower F i j
  linarith

/-- **Entrywise `3`-Free Ejection Bound (`shiftFirst3_ejection_in_P_lower`):**
`P i j ≤ 2 * ∑_{u ∈ inN D i} P u j` (`2 Aᵀ P ≥ P` and dually `2 P Aᵀ ≥ P` entrywise)! -/
theorem shiftFirst3_ejection_in_P_lower [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) (i j : V) :
    shiftInv3 D i j ≤ 2 * ∑ u ∈ inN D i, shiftInv3 D u j := by
  have hf2 : IsQFree D 2 := fun t ht hle => F.hf t ht (by omega)
  have hirr : ∀ v : V, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hasym : ∀ a b, D a b → ¬ D b a := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ a b c, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri F.hf
  let z : V → ℝ := fun k => shiftInv3 D k j
  have hz_nn : ∀ k : V, 0 ≤ z k := fun k => shiftFirst3_shiftInv3_nonneg F k j
  rcases (hz_nn i).eq_or_lt with hzi0 | hzi_pos
  · change z i ≤ 2 * ∑ u ∈ inN D i, z u
    rw [← hzi0]; exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => hz_nn u)
  let U : Finset V := outN D i ∪ gapN D i
  have hdisj_OG : Disjoint (outN D i) (gapN D i) := disjoint_left.mpr fun u huO huG =>
    (mem_gapN.mp huG).2.1 (mem_outN.mp huO)
  have hi_notU : i ∉ U := by
    simp only [U, mem_union, mem_outN, mem_gapN, hirr i, ne_eq, not_true_eq_false, false_and, or_self,
      not_false_eq_true]
  let S : Finset V := U.filter fun u => 0 < z u
  have hSsubU : S ⊆ U := filter_subset _ _
  have hSne : S.Nonempty := by
    by_contra hemp
    have hzG0 : ∑ u ∈ gapN D i, z u = 0 := sum_eq_zero fun u huG =>
      le_antisymm (le_of_not_gt fun hpos => hemp ⟨u, mem_filter.mpr ⟨mem_union_right _ huG, hpos⟩⟩) (hz_nn u)
    have hgap := shiftFirst3_gap_P_lower F i j
    have hdiag := (shiftFirst3_diagonal_weight_floor F).2.1 j
    have hdi_le : (if i = j then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hPjj_nn := shiftFirst3_shiftInv3_nonneg F j j
    change 2 * revWeight D j - (if i = j then (1 : ℝ) else 0) + z i ≤ 9 * ∑ u ∈ gapN D i, z u at hgap
    linarith
  have hSlt : S ⊂ univ := ⟨subset_univ S, fun huniv => hi_notU (hSsubU (huniv (mem_univ i)))⟩
  obtain ⟨v0, hv0S, hv0_le⟩ := F.hsub S hSne hSlt z fun v hv => (mem_filter.mp hv).2
  have hv0U : v0 ∈ U := hSsubU hv0S
  have hzS_eq : ∑ v ∈ S, z v = ∑ v ∈ U, z v :=
    sum_subset hSsubU fun v hvU hvS =>
      le_antisymm (le_of_not_gt fun hpos => hvS (mem_filter.mpr ⟨hvU, hpos⟩)) (hz_nn v)
  have hzOvS_eq : ∑ v ∈ outN D v0 ∩ S, z v = ∑ v ∈ outN D v0 ∩ U, z v :=
    sum_subset (inter_subset_inter_left hSsubU) fun v hv hvS =>
      le_antisymm (le_of_not_gt fun hpos => hvS (mem_inter.mpr ⟨(mem_inter.mp hv).1,
        mem_filter.mpr ⟨(mem_inter.mp hv).2, hpos⟩⟩)) (hz_nn v)
  have h4 := four_way_sum hf2 z i
  change z i + (∑ u ∈ outN D i, z u) + (∑ u ∈ inN D i, z u) + (∑ u ∈ gapN D i, z u) = revWeight D j at h4
  have hzU_eq : ∑ u ∈ U, z u = (∑ u ∈ outN D i, z u) + ∑ u ∈ gapN D i, z u := sum_union hdisj_OG
  have hcol_v0 := shiftFirst3_shiftInv3_col F v0 j
  change z v0 + 3 * (∑ v ∈ outN D v0, z v) - revWeight D j = if v0 = j then 1 else 0 at hcol_v0
  have hdv0_nn : (0 : ℝ) ≤ if v0 = j then 1 else 0 := by split_ifs <;> norm_num
  have hsplit_v0 : (∑ v ∈ outN D v0, z v) =
      (∑ v ∈ outN D v0 ∩ U, z v) + ∑ v ∈ outN D v0 \ U, z v := by
    rw [add_comm, ← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  rw [hzS_eq, hzOvS_eq] at hv0_le
  rcases mem_union.mp hv0U with hv0O | hv0G
  · -- `v0 ∈ outN D i`: by 3-freeness, `outN D v0 ⊆ U`, contradicting `0 < z i`!
    have hsubU : outN D v0 ⊆ U := fun x hx => by
      have hvx : D v0 x := mem_outN.mp hx
      have hiv0 : D i v0 := mem_outN.mp hv0O
      by_cases hix : D i x
      · exact mem_union_left _ (mem_outN.mpr hix)
      · refine mem_union_right _ (mem_gapN.mpr ⟨?_, hix, ?_⟩)
        · rintro rfl; exact hasym x v0 hiv0 hvx
        · intro hxi; exact hnotri i v0 x hiv0 hvx hxi
    have hsdiff_emp : outN D v0 \ U = ∅ := sdiff_eq_empty_iff_subset.mpr hsubU
    rw [hsdiff_emp, sum_empty, add_zero] at hsplit_v0
    have hI_nn : 0 ≤ ∑ u ∈ inN D i, z u := sum_nonneg fun u _ => hz_nn u
    linarith
  · -- `v0 ∈ gapN D i`: `i ∉ outN D v0`, so `outN D v0 \ U ⊆ inN D i`!
    have hsubI : outN D v0 \ U ⊆ inN D i := fun x hx => by
      obtain ⟨hvxO, hxnotU⟩ := mem_sdiff.mp hx
      have hvx : D v0 x := mem_outN.mp hvxO
      have hxnotO : ¬ D i x := fun h => hxnotU (mem_union_left _ (mem_outN.mpr h))
      have hxnotG : x ∉ gapN D i := fun h => hxnotU (mem_union_right _ h)
      have hxi_ne : x ≠ i := by rintro rfl; exact (mem_gapN.mp hv0G).2.2 hvx
      by_contra hnotI
      exact hxnotG (mem_gapN.mpr ⟨hxi_ne, hxnotO, fun h => hnotI (mem_inN.mpr h)⟩)
    have hleI : ∑ v ∈ outN D v0 \ U, z v ≤ ∑ u ∈ inN D i, z u :=
      sum_le_sum_of_subset_of_nonneg hsubI fun u _ _ => hz_nn u
    linarith

/-- **Sharp Entrywise `23/8` Cap & Weight Ceiling (`shiftFirst3_entrywise_cap_23`):**
On EVERY `ShiftFirst3 D w`:
1. `23 * P i j + 4 * δ_{ij} ≤ 8 * min (w i) (w' j)` for ALL `i, j`;
2. `1/2 + (23/8) * P i i ≤ min (w i) (w' i)` and `n/2 + (23/8) * tr(P) ≤ W`;
3. `23 * w i + 19 ≤ 8 * W` and `23 * w' i + 19 ≤ 8 * W`! -/
theorem shiftFirst3_entrywise_cap_23 [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (F : ShiftFirst3 D w) :
    (∀ i j : V, 23 * shiftInv3 D i j + 4 * (if i = j then (1 : ℝ) else 0) ≤
      8 * min (w i) (revWeight D j)) ∧
    ((Fintype.card V : ℝ) / 2 + (23 : ℝ) / 8 * (∑ i : V, shiftInv3 D i i) ≤ ∑ v : V, w v) ∧
    (∀ i : V, 23 * w i + 19 ≤ 8 * ∑ v : V, w v) ∧
    (∀ j : V, 23 * revWeight D j + 19 ≤ 8 * ∑ v : V, w v) := by
  have hcol_cap : ∀ i j : V,
      23 * shiftInv3 D i j + 4 * (if i = j then (1 : ℝ) else 0) ≤ 8 * revWeight D j := fun i j => by
    have hup := shiftFirst3_in_P_upper F i j
    have hlo := shiftFirst3_ejection_in_P_lower F i j
    linarith
  have hrow_cap : ∀ i j : V,
      23 * shiftInv3 D i j + 4 * (if i = j then (1 : ℝ) else 0) ≤ 8 * w i := fun i j => by
    have hrev := shiftFirst3_reverse F
    have hup := shiftFirst3_in_P_upper hrev j i
    have hlo := shiftFirst3_ejection_in_P_lower hrev j i
    have hrevP : shiftInv3 (fun a b => D b a) j i = shiftInv3 D i j := by rw [shiftInv3_revAdj]; rfl
    have hrevW : revWeight (fun a b => D b a) i = w i := by
      unfold revWeight
      have h1 : (∑ k : V, shiftInv3 (fun a b => D b a) k i) = ∑ k : V, shiftInv3 D i k :=
        sum_congr rfl fun k _ => by rw [shiftInv3_revAdj]; rfl
      rw [h1, shiftFirst3_row_sum F i]
    have hdeq : (if j = i then (1 : ℝ) else 0) = (if i = j then 1 else 0) := by simp [eq_comm]
    rw [hrevP, hrevW, hdeq] at hup
    rw [hrevP] at hlo
    linarith
  have hcap : ∀ i j : V,
      23 * shiftInv3 D i j + 4 * (if i = j then (1 : ℝ) else 0) ≤ 8 * min (w i) (revWeight D j) := fun i j => by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
    exact le_min (hrow_cap i j) (hcol_cap i j)
  have htr : (Fintype.card V : ℝ) / 2 + (23 : ℝ) / 8 * (∑ i : V, shiftInv3 D i i) ≤ ∑ v : V, w v := by
    have hpt : ∀ i : V, (1 : ℝ) / 2 + (23 : ℝ) / 8 * shiftInv3 D i i ≤ w i := fun i => by
      have h1 := hrow_cap i i; simp only [↓reduceIte, mul_one] at h1; linarith
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
    linarith
  -- Direct weight cap `23 * w i + 19 ≤ 8 * W` (same 10-line argument applied to `w` directly!):
  have hw_cap : ∀ (D0 : V → V → Prop) [DecidableRel D0] (w0 : V → ℝ) (F0 : ShiftFirst3 D0 w0) (i : V),
      23 * w0 i + 19 ≤ 8 * ∑ v : V, w0 v := by
    intro D0 _ w0 F0 i
    have hf2 : IsQFree D0 2 := fun t ht hle => F0.hf t ht (by omega)
    have hirr : ∀ v : V, ¬ D0 v v := isQFree_irrefl (by omega) hf2
    have hasym : ∀ a b, D0 a b → ¬ D0 b a := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
    have hnotri : ∀ a b c, D0 a b → D0 b c → ¬ D0 c a := fun _ _ _ => isQFree_no_tri F0.hf
    have hOine : (outN D0 i).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have heqi := F0.heq i; rw [hemp, sum_empty, mul_zero, add_zero] at heqi
      linarith [single_le_sum (f := w0) (fun x _ => (F0.hw_pos x).le) (mem_univ i)]
    have hOlt : outN D0 i ⊂ univ := ⟨subset_univ _, fun h => hirr i (mem_outN.mp (h (mem_univ i)))⟩
    obtain ⟨u, huO, hu_le⟩ := F0.hsub (outN D0 i) hOine hOlt w0 fun v _ => F0.hw_pos v
    have hiu : D0 i u := mem_outN.mp huO
    have hsub_gap : outN D0 u \ outN D0 i ⊆ gapN D0 i := fun v hv => by
      obtain ⟨hvuO, hvnotO⟩ := mem_sdiff.mp hv
      have huv : D0 u v := mem_outN.mp hvuO
      refine mem_gapN.mpr ⟨?_, fun h => hvnotO (mem_outN.mpr h), fun hvi => hnotri i u v hiu huv hvi⟩
      rintro rfl; exact hasym v u hiu huv
    have hsplit_u : (∑ v ∈ outN D0 u, w0 v) =
        (∑ v ∈ outN D0 u ∩ outN D0 i, w0 v) + ∑ v ∈ outN D0 u \ outN D0 i, w0 v := by
      rw [add_comm, ← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    have hgap_le : ∑ v ∈ outN D0 u \ outN D0 i, w0 v ≤ ∑ v ∈ gapN D0 i, w0 v :=
      sum_le_sum_of_subset_of_nonneg hsub_gap fun v _ _ => (F0.hw_pos v).le
    -- `9 w0(Z_i) ≥ 2 W + 2 + w0 i`:
    have hgap_w : 2 * (∑ v : V, w0 v) + 2 + w0 i ≤ 9 * ∑ v ∈ gapN D0 i, w0 v := by
      linarith [F0.heq i, F0.heq u]
    -- Ejection on `U := outN D0 i ∪ gapN D0 i`:
    let U : Finset V := outN D0 i ∪ gapN D0 i
    have hdisj_OG : Disjoint (outN D0 i) (gapN D0 i) := disjoint_left.mpr fun x hxO hxG =>
      (mem_gapN.mp hxG).2.1 (mem_outN.mp hxO)
    have hUne : U.Nonempty := hOine.mono subset_union_left
    have hUlt : U ⊂ univ := ⟨subset_univ _, fun h => by
      rcases mem_union.mp (h (mem_univ i)) with h1 | h2
      · exact hirr i (mem_outN.mp h1)
      · exact (mem_gapN.mp h2).1 rfl⟩
    obtain ⟨v0, hv0U, hv0_le⟩ := F0.hsub U hUne hUlt w0 fun v _ => F0.hw_pos v
    have h4 := four_way_sum hf2 w0 i
    have hzU_eq : ∑ x ∈ U, w0 x = (∑ x ∈ outN D0 i, w0 x) + ∑ x ∈ gapN D0 i, w0 x := sum_union hdisj_OG
    have hsplit_v0 : (∑ x ∈ outN D0 v0, w0 x) =
        (∑ x ∈ outN D0 v0 ∩ U, w0 x) + ∑ x ∈ outN D0 v0 \ U, w0 x := by
      rw [add_comm, ← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    have hI_lo : w0 i + 1 ≤ 2 * ∑ x ∈ inN D0 i, w0 x := by
      rcases mem_union.mp hv0U with hv0O | hv0G
      · have hsubU : outN D0 v0 ⊆ U := fun x hx => by
          have hvx : D0 v0 x := mem_outN.mp hx
          have hiv0 : D0 i v0 := mem_outN.mp hv0O
          by_cases hix : D0 i x
          · exact mem_union_left _ (mem_outN.mpr hix)
          · refine mem_union_right _ (mem_gapN.mpr ⟨?_, hix, fun hxi => hnotri i v0 x hiv0 hvx hxi⟩)
            rintro rfl; exact hasym x v0 hiv0 hvx
        rw [sdiff_eq_empty_iff_subset.mpr hsubU, sum_empty, add_zero] at hsplit_v0
        have hI_nn : 0 ≤ ∑ x ∈ inN D0 i, w0 x := sum_nonneg fun x _ => (F0.hw_pos x).le
        linarith [F0.heq v0, F0.hw_pos i]
      · have hsubI : outN D0 v0 \ U ⊆ inN D0 i := fun x hx => by
          obtain ⟨hvxO, hxnotU⟩ := mem_sdiff.mp hx
          have hvx : D0 v0 x := mem_outN.mp hvxO
          have hxi_ne : x ≠ i := by rintro rfl; exact (mem_gapN.mp hv0G).2.2 hvx
          by_contra hnotI
          exact hxnotU (mem_union_right _ (mem_gapN.mpr ⟨hxi_ne,
            fun h => hxnotU (mem_union_left _ (mem_outN.mpr h)),
            fun h => hnotI (mem_inN.mpr h)⟩))
        have hleI : ∑ x ∈ outN D0 v0 \ U, w0 x ≤ ∑ x ∈ inN D0 i, w0 x :=
          sum_le_sum_of_subset_of_nonneg hsubI fun x _ _ => (F0.hw_pos x).le
        linarith [F0.heq v0]
    linarith [F0.heq i]
  refine ⟨hcap, htr, hw_cap D w F, fun j => ?_⟩
  have hrev := hw_cap (fun a b => D b a) (revWeight D) (shiftFirst3_reverse F) j
  rwa [shiftFirst3_revWeight_sum_eq F] at hrev

/-- **Upgraded Universal `23/24` Weight Floor & `23 d ≤ 8 W + 4` Degree Cap on `ShiftMinimal3`
(`shiftMinimal3_weight_floor_23_24`):**
Combining `1/3 ≤ P j i` with `23 P j i ≤ 8 min (w j) (w' i)` lifts the universal weight floor
from `1/2` to **`23 / 24`** (nearly `2×`!) and gives `23 * d⁺(v) + 23 * P v v ≤ 8 * W + 4`! -/
theorem shiftMinimal3_weight_floor_23_24 [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (M : ShiftMinimal3 D w) :
    (∀ v : V, (23 : ℝ) / 24 ≤ min (w v) (revWeight D v)) ∧
    ((23 : ℝ) / 24 * (Fintype.card V : ℝ) ≤ ∑ v : V, w v) ∧
    (∀ v : V, 23 * ((outN D v).card : ℝ) + 23 * shiftInv3 D v v ≤ 8 * (∑ x : V, w x) + 4) ∧
    (∀ v : V, 23 * ((inN D v).card : ℝ) + 23 * shiftInv3 D v v ≤ 8 * (∑ x : V, w x) + 4) := by
  have hirr : ∀ v : V, ¬ D v v := isQFree_irrefl (by omega) M.hf
  obtain ⟨hcap, _, hw_cap, hwp_cap⟩ := shiftFirst3_entrywise_cap_23 M.toShiftFirst3
  obtain ⟨hd_out, hd_in, _⟩ := shiftMinimal3_degree_weight_floor M
  have hfloor : ∀ v : V, (23 : ℝ) / 24 ≤ min (w v) (revWeight D v) := fun v => by
    -- Out-neighbor `u ∈ outN D v`: `1 ≤ 3 P u v` and `23 P u v ≤ 8 w' v`!
    have hO_ne : (outN D v).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have heqv := M.heq v; rw [hemp, sum_empty, mul_zero, add_zero] at heqv
      linarith [single_le_sum (f := w) (fun x _ => (M.hw_pos x).le) (mem_univ v)]
    obtain ⟨u, huO⟩ := hO_ne
    have hvu : D v u := mem_outN.mp huO
    have huv_ne : u ≠ v := fun h => hirr v (h ▸ hvu)
    have h1 := shiftMinimal3_arc_bound M hvu
    have h2 := hcap u v
    simp only [huv_ne, ↓reduceIte, mul_zero, add_zero] at h2
    have hwp_ge : (23 : ℝ) / 24 ≤ revWeight D v := by
      have hmin_le : min (w u) (revWeight D v) ≤ revWeight D v := min_le_right _ _
      linarith
    -- In-neighbor `a ∈ inN D v`: `1 ≤ 3 P v a` and `23 P v a ≤ 8 w v`!
    have hI_ne : (inN D v).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have heqv := shiftFirst3_revWeight_eq M.toShiftFirst3 v
      rw [hemp, sum_empty, mul_zero, add_zero] at heqv
      have hle : revWeight D v ≤ ∑ x : V, w x := by
        rw [← shiftFirst3_revWeight_sum_eq M.toShiftFirst3]
        exact single_le_sum (fun x _ => (shiftFirst3_revWeight_pos M.toShiftFirst3 x).le) (mem_univ v)
      linarith
    obtain ⟨a, haI⟩ := hI_ne
    have hav : D a v := mem_inN.mp haI
    have hva_ne : v ≠ a := fun h => hirr v (h ▸ hav)
    have h3 := shiftMinimal3_arc_bound M hav
    have h4 := hcap v a
    simp only [hva_ne, ↓reduceIte, mul_zero, add_zero] at h4
    have hw_ge : (23 : ℝ) / 24 ≤ w v := by
      have hmin_le : min (w v) (revWeight D a) ≤ w v := min_le_left _ _
      linarith
    exact le_min hw_ge hwp_ge
  refine ⟨hfloor, ?_, fun v => by linarith [hd_out v, hwp_cap v],
    fun v => by linarith [hd_in v, hw_cap v]⟩
  have hsum := sum_le_sum fun v (_ : v ∈ univ) => (hfloor v).trans (min_le_left _ _)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at hsum
  exact hsum

/-- **Pointwise 2-Path / Transitive-Triangle / Bank Cap on `ShiftMinimal3`
(`shiftMinimal3_twoPath_bank_cap`):**
For EVERY pair `(i, j)` on `ShiftMinimal3 D w`:
`3 * |outN D i ∩ inN D j| + 7 * P j i + 2 * δ_{ij} ≤ 4 * min (w j) (w' i)`! -/
theorem shiftMinimal3_twoPath_bank_cap [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (M : ShiftMinimal3 D w) (i j : V) :
    3 * ((outN D i ∩ inN D j).card : ℝ) + 7 * shiftInv3 D j i +
      2 * (if i = j then (1 : ℝ) else 0) ≤ 4 * min (w j) (revWeight D i) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  have hdeq : (if j = i then (1 : ℝ) else 0) = (if i = j then 1 else 0) := by simp [eq_comm]
  apply le_min
  · -- Upper bound `4 * w j`: apply `shiftFirst3_in_P_upper` to `M.reverse` at `(i, j)`!
    have hrev := shiftFirst3_reverse M.toShiftFirst3
    have hup := shiftFirst3_in_P_upper hrev i j
    have hrevP : shiftInv3 (fun a b => D b a) i j = shiftInv3 D j i := by rw [shiftInv3_revAdj]; rfl
    have hrevW : revWeight (fun a b => D b a) j = w j := by
      unfold revWeight
      have h1 : (∑ k : V, shiftInv3 (fun a b => D b a) k j) = ∑ k : V, shiftInv3 D j k :=
        sum_congr rfl fun k _ => by rw [shiftInv3_revAdj]; rfl
      rw [h1, shiftFirst3_row_sum M.toShiftFirst3 j]
    have hin_eq : inN (fun a b => D b a) i = outN D i := by ext u; simp [inN, outN]
    rw [hrevP, hrevW, hin_eq] at hup
    have hsum_eq : (∑ u ∈ outN D i, shiftInv3 (fun a b => D b a) u j) =
        ∑ u ∈ outN D i, shiftInv3 D j u :=
      sum_congr rfl fun u _ => by rw [shiftInv3_revAdj]; rfl
    rw [hsum_eq] at hup
    have hle1 : 3 * ((outN D i ∩ inN D j).card : ℝ) ≤
        9 * ∑ u ∈ outN D i ∩ inN D j, shiftInv3 D j u := by
      rw [mul_sum]
      calc 3 * ((outN D i ∩ inN D j).card : ℝ) = ∑ _u ∈ outN D i ∩ inN D j, (3 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ outN D i ∩ inN D j, 9 * shiftInv3 D j u :=
            sum_le_sum fun u hu => by
              linarith [shiftMinimal3_arc_bound M (mem_inN.mp (mem_inter.mp hu).2)]
    have hle2 : ∑ u ∈ outN D i ∩ inN D j, shiftInv3 D j u ≤ ∑ u ∈ outN D i, shiftInv3 D j u :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun u _ _ =>
        shiftFirst3_shiftInv3_nonneg M.toShiftFirst3 j u
    linarith
  · -- Upper bound `4 * w' i`: apply `shiftFirst3_in_P_upper` directly at `(j, i)`!
    have hup := shiftFirst3_in_P_upper M.toShiftFirst3 j i
    rw [hdeq] at hup
    have hle1 : 3 * ((outN D i ∩ inN D j).card : ℝ) ≤
        9 * ∑ u ∈ outN D i ∩ inN D j, shiftInv3 D u i := by
      rw [mul_sum]
      calc 3 * ((outN D i ∩ inN D j).card : ℝ) = ∑ _u ∈ outN D i ∩ inN D j, (3 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ outN D i ∩ inN D j, 9 * shiftInv3 D u i :=
            sum_le_sum fun u hu => by
              linarith [shiftMinimal3_arc_bound M (mem_outN.mp (mem_inter.mp hu).1)]
    have hle2 : ∑ u ∈ outN D i ∩ inN D j, shiftInv3 D u i ≤ ∑ u ∈ inN D j, shiftInv3 D u i :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun u _ _ =>
        shiftFirst3_shiftInv3_nonneg M.toShiftFirst3 u i
    linarith

end

/-! ## Section 6: Exact Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.exists_shiftMinimal3_of_shiftFail3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_shiftMinimal3_of_shiftFail3

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.literal_CH3_of_no_shiftMinimal3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_no_shiftMinimal3

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_offdiag_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_offdiag_pos

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_rectangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_rectangle

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_diagonal_weight_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_diagonal_weight_floor

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_backward_arc_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_backward_arc_mass

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_weight_farkas_lock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_weight_farkas_lock

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_opposite_sign_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_opposite_sign_operator

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_deficit_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_deficit_transport

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_cut_flow_ge_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_cut_flow_ge_half

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_strict_dual_L1_of_nonneg_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_strict_dual_L1_of_nonneg_col

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftMinimal3_arc_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftMinimal3_arc_bound

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftMinimal3_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftMinimal3_reverse

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftMinimal3_degree_weight_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftMinimal3_degree_weight_floor

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftMinimal3_common_out_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftMinimal3_common_out_cap

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftMinimal3_transitive_triangle_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftMinimal3_transitive_triangle_cap

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftMinimal3_farkas_arc_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftMinimal3_farkas_arc_lift

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_gap_P_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_gap_P_lower

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_in_P_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_in_P_upper

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_ejection_in_P_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_ejection_in_P_lower

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftFirst3_entrywise_cap_23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftFirst3_entrywise_cap_23

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftMinimal3_weight_floor_23_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftMinimal3_weight_floor_23_24

/--
info: 'LeanCH.DirectCapstone.Q3ShiftMinimalFusion.shiftMinimal3_twoPath_bank_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftMinimal3_twoPath_bank_cap

end LeanCH.DirectCapstone.Q3ShiftMinimalFusion
