/-
  LeanCH/DATG/InRegularPKERAndIsotonePE.lean
  Stage `§5.19` (Cycle 2) Pure-`CH`-Closure Modular Leaf Module #2:
  - **Part 1 — `Thm S2-3` (8-Line Unconditional Unweighted `PKER(c)` on ALL `d`-In-Regular `QFree(d)`):**
    `pker_dInRegular_qfree_d`, `pker_2InRegular_qfree2`, `pker_3InRegular_qfree3_ch4`,
    `pker_3InRegular_qfree3_ch3`, and `pker_4InRegular_qfree4_ch3`.
  - **Part 2 — `Thm G3-3` & `Thm G3-2` (All-`d` 2-Ball & `d = 3, k = 3` Pointwise Ball Growth):**
    `deltaOutGeD_qfreeD_twoBall_ge_two_d`, `deltaInGeD_qfreeD_twoInBall_ge_two_d`,
    `dRegular_qfreeD_weighted_pb2_oai2_gBar4`, `dInRegular_qfreeD_weighted_oai2`,
    `deltaOutGeD_qfreeD_order_ge_three_d_add_one`,
    `deltaOutGe3_qfree3_threeBall_ge_nine`, `deltaInGe3_qfree3_threeInBall_ge_nine`,
    `threeRegular_qfree3_weighted_pb3_ch3_ch4_gBar6`, `threeInRegular_qfree3_weighted_oai3`,
    and `deltaOutGe3_ch3_and_ch4`.
  - **Part 3 — Slot 2 Isotone & Weighted `P_4` `PE` Closures (`Thms S2-1 & S2-4`):**
    `ParabolicEnvelopeHoldsGen`, `ShiftedPinballPE`, `shiftedPinballPE_implies_pe`,
    `weakOrder_isotone_pe`, `weakOrder_poset_pe`, `tt_tournament_blowup_pe`,
    `star_skew_minimax_pe`, `theta_two_endpoint_pe`, `pathP4`, and `weighted_P4_full_pe`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.ParabolicAndPKER

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.19B. `d`-In-Regular `PKER(c)`, All-`d` 2-Ball & `d = 3, k = 3` Growth,
            Isotone / Weak-Order / Star / `θ = 2` & Weighted `P_4` `PE`
    ========================================================================== -/

/-! ### Part 0 — Tiny `OrientedDigraph.rev` Helpers -/

private lemma rev_hasWalk_iff {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (u v : Fin n), D.rev.hasWalk t u v ↔ D.hasWalk t v u := by
  intro t; induction t with
  | zero => intro u v; exact ⟨fun h => h.symm, fun h => h.symm⟩
  | succ t ih =>
      intro u v; constructor
      · rintro ⟨w, huw, hwv⟩
        exact D.hasWalk_trans ((ih w v).mp hwv) ⟨u, huw, rfl⟩
      · intro hw
        have hlast : ∀ (s : ℕ) (a b : Fin n), D.hasWalk (s + 1) a b →
            ∃ z : Fin n, D.hasWalk s a z ∧ D.adj z b = true := by
          intro s; induction s with
          | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst z; exact ⟨a, rfl, haz⟩
          | succ s ihs =>
              intro a b ⟨z, haz, hzb⟩
              obtain ⟨w, hzw, hwb⟩ := ihs z b hzb
              exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
        obtain ⟨z, hvz, hzu⟩ := hlast t v u hw
        exact ⟨z, hzu, (ih z v).mpr hvz⟩

private lemma rev_kOutBall_eq {n k : ℕ} (D : OrientedDigraph n) (u : Fin n) :
    D.rev.kOutBall k u = D.kInBall k u := by
  ext w
  simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter,
    Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => rev_hasWalk_iff D t u w

private lemma rev_symCoreMat_eq {n : ℕ} (D : OrientedDigraph n) :
    D.rev.symCoreMat = D.symCoreMat := by
  ext i j
  have hcb : ∀ a b, D.rev.cumBall 2 a b = D.cumBall 2 b a := fun a b => by
    apply Bool.eq_iff_iff.mpr
    rw [D.rev.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
    exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (rev_hasWalk_iff D t a b).mp hw⟩,
           fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (rev_hasWalk_iff D t a b).mpr hw⟩⟩
  simp only [OrientedDigraph.symCoreMat, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul, hcb]
  simp only [OrientedDigraph.rev]
  by_cases h1 : D.adj i j = true <;> by_cases h2 : D.adj j i = true <;>
    by_cases h3 : D.cumBall 2 i j = true <;> by_cases h4 : D.cumBall 2 j i = true <;>
    simp [h1, h2, h3, h4]

private lemma rev_adj_skew_mulVec_eq {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (i : Fin n) :
    ((D.rev.adjMat - D.rev.adjMat.transpose).mulVec w) i =
      -((D.adjMat - D.adjMat.transpose).mulVec w) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
    OrientedDigraph.adjMat, Matrix.of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((if D.adj j i = true then (1 : ℝ) else 0) - (if D.adj i j = true then 1 else 0)) * w j =
    -(((if D.adj i j = true then (1 : ℝ) else 0) - (if D.adj j i = true then 1 else 0)) * w j)
  ring

/-! ### Part 1 — `Thm S2-3`: 8-Line Unconditional Unweighted `PKER(c)` on `d`-In-Regular `QFree(d)` -/

/-- **Theorem `S2-3` (8-Line Unconditional Unweighted `PKER(c)` on ALL `d`-In-Regular `QFree(d)` Digraphs):**
    For every `d ≥ 2` and every `c ≥ (d - 1) / 2`, every `d`-in-regular `QFree(d)` digraph with
    `M(c) 1 = 0` is Eulerian (`d⁺(v) = d⁻(v) = d` everywhere)! -/
theorem pker_dInRegular_qfree_d {n d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : ((d : ℝ) - 1) / 2 ≤ c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe d)
    (hreg : ∀ v : Fin n, (D.inNbrs v).card = d)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  -- Step 1: Acyclic `D[I(v)]` has a source `u0 ∈ I(v)`, giving `|B_2^-(v)| ≥ 2 * d` everywhere.
  have hbI_ge : ∀ v : Fin n, 2 * d ≤ (D.kInBall 2 v).card := fun v => by
    have hsrc : ∃ u ∈ D.inNbrs v, ∀ w ∈ D.inNbrs v, D.adj w u = false := by
      by_contra hall; push Not at hall
      have hdeg : ∀ u ∈ D.inNbrs v, ∃ w ∈ D.inNbrs v, D.rev.adj u w = true := fun u hu => by
        obtain ⟨w, hw, hwu⟩ := hall u hu
        exact ⟨w, hw, Bool.eq_true_of_not_eq_false hwu⟩
      have hne : (D.inNbrs v).Nonempty := Finset.card_pos.mp (by rw [hreg v]; omega)
      obtain ⟨t, ht1, htd, x, hcyc⟩ := exists_cycle_of_min_outdeg_pos D.rev (D.inNbrs v) hne hdeg
      exact D.rev_not_hasDirectedCycleLe hfree ⟨t, ht1, htd.trans (by rw [hreg v]), x, hcyc⟩
    obtain ⟨u, huI, hsrc_u⟩ := hsrc
    have hdisj : Disjoint (D.inNbrs v) (D.inNbrs u) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have h := hsrc_u w hw1; rw [(Finset.mem_filter.mp hw2).2] at h; cases h
    have hsub : D.inNbrs v ∪ D.inNbrs u ⊆ D.kInBall 2 v := fun w hw => by
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 w v).mpr
          ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp h1).2, rfl⟩⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 w v).mpr
          ⟨2, by omega, le_rfl, ⟨u, (Finset.mem_filter.mp h2).2, v, (Finset.mem_filter.mp huI).2, rfl⟩⟩⟩
    have hc_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hreg v, hreg u] at hc_le; omega
  -- Step 2 & 3: Summing `M(c) 1 = 0` forces `|B_2^-(v)| = 2 * d` for every `v`.
  have hrow : ∀ v : Fin n, ((D.kOutBall 2 v).card : ℝ) + ((D.kInBall 2 v).card : ℝ) =
      2 * (c + 1) * ((D.outNbrs v).card : ℝ) - 2 * (c - 1) * (d : ℝ) := fun v => by
    have h := congrFun hM v
    rw [eLambdaMat_mulVec_ones, hreg v, Pi.zero_apply] at h; linarith
  have hsum_out : ∑ v : Fin n, (D.outNbrs v).card = d * n := by
    have h1 : ∑ v : Fin n, (D.outNbrs v).card = ∑ v : Fin n, (D.inNbrs v).card := by
      simp only [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.card_filter]; exact Finset.sum_comm
    rw [h1]; simp [hreg, mul_comm]
  have hsum_h : ∑ v : Fin n, (D.kOutBall 2 v).card = ∑ v : Fin n, (D.kInBall 2 v).card := by
    simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.card_filter]; exact Finset.sum_comm
  have hbI_sum : ∑ v : Fin n, (D.kInBall 2 v).card = 2 * d * n := by
    have htot := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hrow v
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    have hsd : ∑ v : Fin n, ((D.outNbrs v).card : ℝ) = (d : ℝ) * (n : ℝ) := by exact_mod_cast hsum_out
    have hsh : ∑ v : Fin n, ((D.kOutBall 2 v).card : ℝ) = ∑ v : Fin n, ((D.kInBall 2 v).card : ℝ) := by
      exact_mod_cast hsum_h
    rw [hsh, hsd] at htot
    have hR : ∑ v : Fin n, ((D.kInBall 2 v).card : ℝ) = 2 * (d : ℝ) * (n : ℝ) := by linarith
    exact_mod_cast hR
  have hbI_eq : ∀ v : Fin n, (D.kInBall 2 v).card = 2 * d := fun v => by
    have heq : ∑ _u : Fin n, 2 * d = ∑ u : Fin n, (D.kInBall 2 u).card := by
      rw [hbI_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    exact ((Finset.sum_eq_sum_iff_of_le (fun u _ => hbI_ge u)).mp heq v (Finset.mem_univ v)).symm
  -- Step 4: `s_2^+(v) = |B_2^+(v)| - d⁺(v) = (2 c + 1) d⁺(v) - 2 c d ≥ 0`.
  have hs2 : ∀ v : Fin n, ((D.kOutBall 2 v).card : ℝ) - ((D.outNbrs v).card : ℝ) =
      (2 * c + 1) * ((D.outNbrs v).card : ℝ) - 2 * c * (d : ℝ) := fun v => by
    have h := hrow v; rw [hbI_eq v] at h; push_cast at h; linarith
  have hO_le_bO : ∀ v : Fin n, (D.outNbrs v).card ≤ (D.kOutBall 2 v).card := fun v =>
    Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 v w).mpr ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
  -- Step 5–8: If non-Eulerian, some `v` has `d⁺(v) ≤ d - 1`, contradicting `s_2^+(v) ≥ 0`!
  by_contra hnot_eul
  have hex_lt : ∃ v : Fin n, (D.outNbrs v).card ≤ d - 1 := by
    by_contra hall; push Not at hall
    have hge : ∀ u : Fin n, d ≤ (D.outNbrs u).card := fun u => by have := hall u; omega
    have heq : ∑ _u : Fin n, d = ∑ u : Fin n, (D.outNbrs u).card := by
      rw [hsum_out, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hall_eq := (Finset.sum_eq_sum_iff_of_le (fun u _ => hge u)).mp heq
    exact hnot_eul fun u => by rw [← hall_eq u (Finset.mem_univ u), hreg u]
  obtain ⟨v, hv_lt⟩ := hex_lt
  have hnn : 0 ≤ (2 * c + 1) * ((D.outNbrs v).card : ℝ) - 2 * c * (d : ℝ) := by
    rw [← hs2 v]; have : ((D.outNbrs v).card : ℝ) ≤ ((D.kOutBall 2 v).card : ℝ) := by exact_mod_cast hO_le_bO v
    linarith
  have hvR : ((D.outNbrs v).card : ℝ) ≤ (d : ℝ) - 1 := by
    have : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [this]; exact_mod_cast hv_lt
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_pos : 0 < c := by linarith
  have hup : (2 * c + 1) * ((D.outNbrs v).card : ℝ) - 2 * c * (d : ℝ) ≤ (d : ℝ) - 1 - 2 * c := by nlinarith
  have hceq : c = ((d : ℝ) - 1) / 2 := by linarith
  have hveq : (D.outNbrs v).card = d - 1 := by
    have : ((D.outNbrs v).card : ℝ) = (d : ℝ) - 1 := by nlinarith
    have : ((D.outNbrs v).card : ℝ) = ((d - 1 : ℕ) : ℝ) := by rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    exact_mod_cast this
  have hs0 : (D.kOutBall 2 v).card = (D.outNbrs v).card := by
    have : ((D.kOutBall 2 v).card : ℝ) - ((D.outNbrs v).card : ℝ) = 0 := by rw [hs2 v]; nlinarith
    exact_mod_cast (sub_eq_zero.mp this)
  have hBeq : D.kOutBall 2 v = D.outNbrs v :=
    (Finset.eq_of_subset_of_card_le
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 v w).mpr ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩)
      hs0.le).symm
  -- Since `|O(v)| = d - 1` and `D` is `QFree(d)`, `D[O(v)]` has a sink `u*` with `d⁺(u*) = 0`!
  have hsink : ∃ u ∈ D.outNbrs v, ∀ w ∈ D.outNbrs v, D.adj u w = false := by
    by_contra hall; push Not at hall
    have hdeg : ∀ u ∈ D.outNbrs v, ∃ w ∈ D.outNbrs v, D.adj u w = true := fun u hu => by
      obtain ⟨w, hw, huw⟩ := hall u hu; exact ⟨w, hw, Bool.eq_true_of_not_eq_false huw⟩
    have hne : (D.outNbrs v).Nonempty := Finset.card_pos.mp (by rw [hveq]; omega)
    obtain ⟨t, ht1, htd, x, hcyc⟩ := exists_cycle_of_min_outdeg_pos D (D.outNbrs v) hne hdeg
    exact hfree ⟨t, ht1, htd.trans (by rw [hveq]; omega), x, hcyc⟩
  obtain ⟨u, huO, hsink_u⟩ := hsink
  have hdu0 : (D.outNbrs u).card = 0 := by
    rw [Finset.card_eq_zero]; ext w
    simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    intro huw
    have hwB : w ∈ D.kOutBall 2 v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 v w).mpr ⟨2, by omega, le_rfl, ⟨u, (Finset.mem_filter.mp huO).2, w, huw, rfl⟩⟩⟩
    rw [hBeq] at hwB
    have hf := hsink_u w hwB; rw [huw] at hf; cases hf
  have hbad := hs2 u; rw [hdu0] at hbad
  simp only [Nat.cast_zero, mul_zero, sub_zero, zero_sub] at hbad
  have hbOu_nn : (0 : ℝ) ≤ ((D.kOutBall 2 u).card : ℝ) := Nat.cast_nonneg _
  have h2cd_pos : 0 < 2 * c * (d : ℝ) := by positivity
  linarith

/-- Corollary of `S2-3`: all **2-in-regular `QFree(2)`** digraphs satisfy `PKER(c)` for all `c ≥ 1/2`. -/
theorem pker_2InRegular_qfree2 {n : ℕ} {c : ℝ} (hc : 1 / 2 ≤ c)
    (D : OrientedDigraph n) (hreg : ∀ v : Fin n, (D.inNbrs v).card = 2)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) : D.IsEulerian :=
  pker_dInRegular_qfree_d (by omega) (by norm_num; exact hc) D D.not_hasDirectedCycleLe_two hreg hM

/-- Corollary of `S2-3`: all **3-in-regular `QFree(3)`** digraphs satisfy `PKER(1)` (`CH(4)`) and `PKER(3/2)` (`CH(3)`). -/
theorem pker_3InRegular_qfree3_ch4_ch3 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (hreg : ∀ v : Fin n, (D.inNbrs v).card = 3) :
    ((D.eLambdaMat 1).mulVec (fun _ => 1) = 0 → D.IsEulerian) ∧
    ((D.eLambdaMat (3 / 2)).mulVec (fun _ => 1) = 0 → D.IsEulerian) :=
  ⟨pker_dInRegular_qfree_d (by omega) (by norm_num) D hfree hreg,
   pker_dInRegular_qfree_d (by omega) (by norm_num) D hfree hreg⟩

/-- Corollary of `S2-3`: all **4-in-regular `QFree(4)`** digraphs satisfy `PKER(3/2)` (`CH(3)`). -/
theorem pker_4InRegular_qfree4_ch3 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hreg : ∀ v : Fin n, (D.inNbrs v).card = 4)
    (hM : (D.eLambdaMat (3 / 2)).mulVec (fun _ => 1) = 0) : D.IsEulerian :=
  pker_dInRegular_qfree_d (by omega) (by norm_num) D hfree hreg hM

/-! ### Part 2 — `Thm G3-3` & `Thm G3-2`: All-`d` 2-Ball & `d = 3, k = 3` Pointwise Ball Growth -/

/-- **Theorem `G3-3` (5-Line All-`d` `QFree(d)` 2-Ball Growth):**
    For every `d ≥ 2` and every finite `QFree(d)` digraph with `δ⁺(D) ≥ d`,
    every vertex `u` satisfies `2 * d ≤ |B_2^+(u) \ {u}|`! -/
theorem deltaOutGeD_qfreeD_twoBall_ge_two_d {n d : ℕ} (hd : 2 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe d)
    (hmin : ∀ v : Fin n, d ≤ (D.outNbrs v).card) (u : Fin n) :
    2 * d ≤ (D.kOutBall 2 u).card := by
  let S1 := D.outNbrs u
  have hS1_sub : S1 ⊆ D.kOutBall 2 u := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u w).mpr
      ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
  by_cases h2d : 2 * d ≤ S1.card
  · exact h2d.trans (Finset.card_le_card hS1_sub)
  · have hS1_ge : d ≤ S1.card := hmin u
    set t : ℕ := S1.card - d
    have ht_eq : S1.card = d + t := by omega
    have hex_low : ∃ a ∈ S1, (D.outNbrs a ∩ S1).card ≤ t := by
      by_contra hall; push Not at hall
      have hpos : ∀ a ∈ S1, ∃ b ∈ S1, D.adj a b = true := fun a ha => by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := hall a ha; omega : 0 < (D.outNbrs a ∩ S1).card)
        exact ⟨b, (Finset.mem_inter.mp hb).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2⟩
      -- Extract a shortest cycle `C` in `D[S1]` (length `L ≥ d + 1`), chordless ⇒ `d⁺_C(v) = 1`!
      have hcyc_ex : ∃ L : ℕ, 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin n,
          (∀ i : Fin (L + 1), f i ∈ S1) ∧ f ⟨0, by omega⟩ = f ⟨L, by omega⟩ ∧
          ∀ i : Fin L, D.adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = true := by
        let eS : Fin S1.card ≃ ↥S1 := (Fintype.equivFinOfCardEq (by simp)).symm
        let DS : OrientedDigraph S1.card := inducedDigraph D (fun i => (eS i).val)
        have hDS_pos : ∀ i ∈ (Finset.univ : Finset (Fin S1.card)), ∃ j ∈ Finset.univ, DS.adj i j = true :=
          fun i _ => by
            obtain ⟨b, hbS, hbij⟩ := hpos (eS i).val (eS i).property
            exact ⟨eS.symm ⟨b, hbS⟩, Finset.mem_univ _, by change D.adj (eS i).val (eS (eS.symm ⟨b, hbS⟩)).val = true; simpa using hbij⟩
        obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
        obtain ⟨L', hL'1, _, i0, hwi0⟩ := exists_cycle_of_min_outdeg_pos DS Finset.univ
          ⟨eS.symm ⟨a0, ha0⟩, Finset.mem_univ _⟩ hDS_pos
        have hwalk_fn : ∀ (s : ℕ) (x y : Fin S1.card), DS.hasWalk s x y →
            ∃ g : Fin (s + 1) → Fin S1.card, g ⟨0, by omega⟩ = x ∧ g ⟨s, by omega⟩ = y ∧
              ∀ j : Fin s, DS.adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩) = true := fun s => by
          induction s with
          | zero => intro x y h; change x = y at h; subst h; exact ⟨fun _ => x, rfl, rfl, fun j => Fin.elim0 j⟩
          | succ s ihs =>
              intro x y ⟨w, hxw, hwy⟩
              obtain ⟨g', hg0, hgs, hga⟩ := ihs w y hwy
              refine ⟨fun j => if hj : j.val = 0 then x else g' ⟨j.val - 1, by omega⟩,
                by simp, by simp [hgs], fun j => ?_⟩
              by_cases hj : j.val = 0
              · simp only [hj, ↓reduceDIte, zero_add, show ¬(1 = 0) by omega]
                change DS.adj x (g' ⟨0, by omega⟩) = true; rw [hg0]; exact hxw
              · simp only [hj, ↓reduceDIte, show j.val + 1 ≠ 0 by omega]
                simpa [show j.val - 1 + 1 = j.val by omega] using hga ⟨j.val - 1, by omega⟩
        obtain ⟨g, hg0, hgs, hga⟩ := hwalk_fn L' i0 i0 hwi0
        exact ⟨L', hL'1, fun j => (eS (g j)).val, fun j => (eS (g j)).property,
          by dsimp only; rw [hg0, hgs], fun j => hga j⟩
      let L := Nat.find hcyc_ex
      obtain ⟨hL1, f, hfS, hfeq, hfa⟩ := Nat.find_spec hcyc_ex
      have hpath_wk : ∀ (f' : Fin (L + 1) → Fin n),
          (∀ i : Fin L, D.adj (f' ⟨i.val, by omega⟩) (f' ⟨i.val + 1, by omega⟩) = true) →
          ∀ (p q : ℕ) (hpq : p ≤ q) (hqL : q ≤ L), D.hasWalk (q - p) (f' ⟨p, by omega⟩) (f' ⟨q, by omega⟩) := by
        intro f' hfa' p q hpq hqL
        have hg : ∀ s x (hx : x + s ≤ L), D.hasWalk s (f' ⟨x, by omega⟩) (f' ⟨x + s, by omega⟩) := fun s => by
          induction s with
          | zero => intro _ _; exact rfl
          | succ s ihs =>
              intro x hx
              refine ⟨f' ⟨x + 1, by omega⟩, hfa' ⟨x, by omega⟩, ?_⟩
              exact (congrArg f' (Fin.ext (by dsimp; omega) : (⟨x + 1 + s, by omega⟩ : Fin (L + 1)) = ⟨x + (s + 1), by omega⟩)) ▸
                ihs (x + 1) (by omega)
        exact (congrArg f' (Fin.ext (by dsimp; omega) : (⟨p + (q - p), by omega⟩ : Fin (L + 1)) = ⟨q, by omega⟩)) ▸
          hg (q - p) p (by omega)
      have hL_gt : d < L := by
        by_contra hle; push Not at hle
        have hw := hpath_wk f hfa 0 L (Nat.zero_le L) le_rfl
        rw [Nat.sub_zero, ← hfeq] at hw
        exact hfree ⟨L, hL1, hle, f ⟨0, by omega⟩, hw⟩
      let C : Finset (Fin n) := (Finset.univ : Finset (Fin L)).image (fun i => f ⟨i.val, by omega⟩)
      have hf_inj : Function.Injective (fun i : Fin L => f ⟨i.val, by omega⟩) := fun i j hij => by
        by_contra hne
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hw := hpath_wk f hfa i.val j.val hlt.le j.isLt.le
          have : ∃ (k : ℕ), 1 ≤ k ∧ k < L ∧ ∃ g : Fin (k + 1) → Fin n,
              (∀ m : Fin (k + 1), g m ∈ S1) ∧ g ⟨0, by omega⟩ = g ⟨k, by omega⟩ ∧
              ∀ m : Fin k, D.adj (g ⟨m.val, by omega⟩) (g ⟨m.val + 1, by omega⟩) = true :=
            ⟨j.val - i.val, by omega, by omega, fun m => f ⟨i.val + m.val, by omega⟩,
              fun m => hfS _, by
                dsimp only
                have h0 : (⟨i.val + 0, by omega⟩ : Fin (L + 1)) = ⟨i.val, by omega⟩ := Fin.ext (Nat.add_zero _)
                have h1 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (L + 1)) = ⟨j.val, by omega⟩ := Fin.ext (Nat.add_sub_cancel' hlt.le)
                rw [h0, h1]; exact hij,
              fun m => by
                have := hfa ⟨i.val + m.val, by omega⟩
                simpa [show i.val + (m.val + 1) = i.val + m.val + 1 by omega] using this⟩
          obtain ⟨k, hk1, hkL, g, hgS, hgeq, hga⟩ := this
          exact Nat.find_min hcyc_ex hkL ⟨hk1, g, hgS, hgeq, hga⟩
        · have : ∃ (k : ℕ), 1 ≤ k ∧ k < L ∧ ∃ g : Fin (k + 1) → Fin n,
              (∀ m : Fin (k + 1), g m ∈ S1) ∧ g ⟨0, by omega⟩ = g ⟨k, by omega⟩ ∧
              ∀ m : Fin k, D.adj (g ⟨m.val, by omega⟩) (g ⟨m.val + 1, by omega⟩) = true :=
            ⟨i.val - j.val, by omega, by omega, fun m => f ⟨j.val + m.val, by omega⟩,
              fun m => hfS _, by
                dsimp only
                have h0 : (⟨j.val + 0, by omega⟩ : Fin (L + 1)) = ⟨j.val, by omega⟩ := Fin.ext (Nat.add_zero _)
                have h1 : (⟨j.val + (i.val - j.val), by omega⟩ : Fin (L + 1)) = ⟨i.val, by omega⟩ := Fin.ext (Nat.add_sub_cancel' hgt.le)
                rw [h0, h1]; exact hij.symm,
              fun m => by
                have := hfa ⟨j.val + m.val, by omega⟩
                simpa [show j.val + (m.val + 1) = j.val + m.val + 1 by omega] using this⟩
          obtain ⟨k, hk1, hkL, g, hgS, hgeq, hga⟩ := this
          exact Nat.find_min hcyc_ex hkL ⟨hk1, g, hgS, hgeq, hga⟩
      have hC_card : C.card = L := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      have hC_sub : C ⊆ S1 := fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfS _
      -- Vertex `v0 = f 0 ∈ C` has `O(v0) ∩ C = {f 1}` (no chords!), so `|S1 \ C| ≥ t`!
      let v0 := f ⟨0, by omega⟩
      let v1 := f ⟨1, by omega⟩
      have hv0_C : v0 ∈ C := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hv0_S : v0 ∈ S1 := hfS _
      have hno_chord : ∀ j : Fin L, D.adj v0 (f ⟨j.val, by omega⟩) = true → j.val = 1 := fun j hj => by
        by_contra hne1
        by_cases hj0 : j.val = 0
        · have : f ⟨j.val, by omega⟩ = v0 := congrArg f (Fin.ext hj0)
          rw [this, D.irrefl] at hj; cases hj
        · have hw := hpath_wk f hfa j.val L j.isLt.le le_rfl
          rw [← hfeq] at hw
          have hlen_lt : L - j.val + 1 < L := by omega
          have hsub_ex : ∃ (k : ℕ), 1 ≤ k ∧ k < L ∧ ∃ g : Fin (k + 1) → Fin n,
              (∀ m : Fin (k + 1), g m ∈ S1) ∧ g ⟨0, by omega⟩ = g ⟨k, by omega⟩ ∧
              ∀ m : Fin k, D.adj (g ⟨m.val, by omega⟩) (g ⟨m.val + 1, by omega⟩) = true :=
            ⟨L - j.val + 1, by omega, hlen_lt,
              fun m => if hm : m.val = 0 then v0 else f ⟨j.val + (m.val - 1), by omega⟩,
              fun m => by dsimp only; split_ifs <;> exact hfS _,
              by
                dsimp only; simp only [↓reduceDIte, show L - j.val + 1 ≠ 0 by omega]
                have hidx : (⟨j.val + (L - j.val + 1 - 1), by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                dsimp only [v0]; rw [hidx, hfeq],
              fun m => by
                dsimp only
                by_cases hm0 : m.val = 0
                · simp only [hm0, ↓reduceDIte, zero_add, show (1 : ℕ) ≠ 0 by omega]
                  simpa using hj
                · simp only [hm0, ↓reduceDIte, show m.val + 1 ≠ 0 by omega]
                  have := hfa ⟨j.val + (m.val - 1), by omega⟩
                  have hidx2 : (⟨j.val + (m.val + 1 - 1), by omega⟩ : Fin (L + 1)) =
                      ⟨j.val + (m.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx2]; exact this⟩
          obtain ⟨k, hk1, hkL, g, hgS, hgeq, hga⟩ := hsub_ex
          exact Nat.find_min hcyc_ex hkL ⟨hk1, g, hgS, hgeq, hga⟩
      have hOC_le1 : (D.outNbrs v0 ∩ C).card ≤ 1 := by
        have hsub : D.outNbrs v0 ∩ C ⊆ {v1} := fun w hw => by
          obtain ⟨hwO, hwC⟩ := Finset.mem_inter.mp hw
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwC
          have hj1 := hno_chord j (Finset.mem_filter.mp hwO).2
          exact Finset.mem_singleton.mpr (congrArg f (Fin.ext hj1))
        exact (Finset.card_le_card hsub).trans_eq (by simp)
      have hOS_sub : D.outNbrs v0 ∩ S1 ⊆ (D.outNbrs v0 ∩ C) ∪ (S1 \ C) := fun w hw => by
        obtain ⟨hwO, hwS⟩ := Finset.mem_inter.mp hw
        by_cases hwC : w ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwO, hwC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwS, hwC⟩)
      have hc_le := (Finset.card_le_card hOS_sub).trans (Finset.card_union_le _ _)
      have hsd := Finset.card_sdiff_add_card_eq_card hC_sub
      have hgt_v0 := hall v0 hv0_S
      omega
    obtain ⟨a, haS, ha_le⟩ := hex_low
    have hau : D.adj a u = false := D.antisymm u a (Finset.mem_filter.mp haS).2
    have hdisj : Disjoint S1 (D.outNbrs a \ S1) := Finset.disjoint_sdiff
    have hsub : S1 ∪ (D.outNbrs a \ S1) ⊆ D.kOutBall 2 u := fun w hw => by
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact hS1_sub h1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u w).mpr
          ⟨2, by omega, le_rfl, ⟨a, (Finset.mem_filter.mp haS).2, w,
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2, rfl⟩⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have hsd := Finset.card_sdiff_add_card_inter (D.outNbrs a) S1
    have := hmin a
    omega

/-- Dual of `G3-3`: `δ⁻(D) ≥ d` on `QFree(d)` (`d ≥ 2`) implies `2 * d ≤ |B_2^-(u)|`. -/
theorem deltaInGeD_qfreeD_twoInBall_ge_two_d {n d : ℕ} (hd : 2 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe d)
    (hmin : ∀ v : Fin n, d ≤ (D.inNbrs v).card) (u : Fin n) :
    2 * d ≤ (D.kInBall 2 u).card := by
  have h := deltaOutGeD_qfreeD_twoBall_ge_two_d hd D.rev (D.rev_not_hasDirectedCycleLe hfree)
    (fun v => by rw [D.rev_outNbrs]; exact hmin v) u
  rwa [rev_kOutBall_eq] at h

/-- Corollary of `G3-3`: every nonempty `d`-regular `QFree(d)` digraph (`d ≥ 2`) satisfies
    weighted `PB(2)`, `OAI(2)`, and half-girth `Gbar_4` via the uniform dual `p0 = (1/n) • 1`! -/
theorem dRegular_qfreeD_weighted_pb2_oai2_gBar4 {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe d) (hreg : D.DoublyRegular d) :
    let p0 : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    (∀ j : Fin n, ((pbkMat 2 D).transpose.mulVec p0) j ≤ 0) ∧
    (∀ j : Fin n, (((2 : ℝ) • D.adjMat - kBallMat 2 D).transpose.mulVec p0) j ≤ 0) ∧
    (∀ j : Fin n, ((gBarMat D 4).transpose.mulVec p0) j ≤ 0) := by
  intro p0
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpb : ∀ j : Fin n, ((pbkMat 2 D).transpose.mulVec p0) j ≤ 0 := fun j => by
    have hb := deltaOutGeD_qfreeD_twoBall_ge_two_d hd D hfree (fun v => (hreg.1 v).ge) j
    have hval : ((pbkMat 2 D).transpose.mulVec p0) j =
        (1 / (n : ℝ)) * (2 * ((D.inNbrs j).card : ℝ) - ((D.kOutBall 2 j).card : ℝ)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pbkMat, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, p0]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ i : Fin n, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
        rw [OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> simp
      have h2 : ∑ i : Fin n, kBallMat 2 D j i = ((D.kOutBall 2 j).card : ℝ) := by
        rw [OrientedDigraph.kOutBall, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> simp
      rw [h1, h2]; ring
    rw [hval]; change (1 / (n : ℝ)) * (2 * ((D.inDeg j : ℕ) : ℝ) - ((D.kOutBall 2 j).card : ℝ)) ≤ 0
    rw [hreg.2 j]
    have hR : 2 * (d : ℝ) ≤ ((D.kOutBall 2 j).card : ℝ) := by exact_mod_cast hb
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hoai : ∀ j : Fin n, (((2 : ℝ) • D.adjMat - kBallMat 2 D).transpose.mulVec p0) j ≤ 0 := fun j => by
    have hb := deltaInGeD_qfreeD_twoInBall_ge_two_d hd D hfree (fun v => (hreg.2 v).ge) j
    have hval : (((2 : ℝ) • D.adjMat - kBallMat 2 D).transpose.mulVec p0) j =
        (1 / (n : ℝ)) * (2 * ((D.inNbrs j).card : ℝ) - ((D.kInBall 2 j).card : ℝ)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, p0]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ i : Fin n, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
        rw [OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> simp
      have h2 : ∑ i : Fin n, kBallMat 2 D i j = ((D.kInBall 2 j).card : ℝ) := by
        rw [OrientedDigraph.kInBall, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> simp
      rw [h1, h2]; ring
    rw [hval]; change (1 / (n : ℝ)) * (2 * ((D.inDeg j : ℕ) : ℝ) - ((D.kInBall 2 j).card : ℝ)) ≤ 0
    rw [hreg.2 j]
    have hR : 2 * (d : ℝ) ≤ ((D.kInBall 2 j).card : ℝ) := by exact_mod_cast hb
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  refine ⟨hpb, hoai, fun j => ?_⟩
  have hsum : gBarMat D 4 = ((2 : ℝ) • D.adjMat - kBallMat 2 D) + pbkMat 2 D := by
    simpa using gBarMat_2m_eq_oai_add_pb D 2
  rw [hsum, Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply]
  linarith [hoai j, hpb j]

/-- Corollary of `G3-3`: every nonempty `d`-in-regular `QFree(d)` digraph (`d ≥ 2`) satisfies
    weighted `OAI(2)` via `p0 = (1/n) • 1` (arbitrary out-degrees!). -/
theorem dInRegular_qfreeD_weighted_oai2 {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe d)
    (hind : ∀ v : Fin n, (D.inNbrs v).card = d) :
    let p0 : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    ∀ j : Fin n, (((2 : ℝ) • D.adjMat - kBallMat 2 D).transpose.mulVec p0) j ≤ 0 := by
  intro p0 j
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb := deltaInGeD_qfreeD_twoInBall_ge_two_d hd D hfree (fun v => (hind v).ge) j
  have hval : (((2 : ℝ) • D.adjMat - kBallMat 2 D).transpose.mulVec p0) j =
      (1 / (n : ℝ)) * (2 * ((D.inNbrs j).card : ℝ) - ((D.kInBall 2 j).card : ℝ)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, p0]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : Fin n, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
      rw [OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> simp
    have h2 : ∑ i : Fin n, kBallMat 2 D i j = ((D.kInBall 2 j).card : ℝ) := by
      rw [OrientedDigraph.kInBall, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> simp
    rw [h1, h2]; ring
  rw [hval, hind j]
  have hR : 2 * (d : ℝ) ≤ ((D.kInBall 2 j).card : ℝ) := by exact_mod_cast hb
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- Corollary of `G3-3`: every nonempty `QFree(d)` digraph (`d ≥ 3`) with `δ⁺ ≥ d` has `3 * d + 1 ≤ n`. -/
theorem deltaOutGeD_qfreeD_order_ge_three_d_add_one {n d : ℕ} (hn : 0 < n) (hd : 3 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe d)
    (hmin : ∀ v : Fin n, d ≤ (D.outNbrs v).card) :
    3 * d + 1 ≤ n := by
  have hex_in : ∃ w : Fin n, d ≤ (D.inNbrs w).card := by
    by_contra hall; push Not at hall
    have h1 : ∑ w : Fin n, (D.inNbrs w).card < d * n := by
      calc _ ≤ ∑ _w : Fin n, (d - 1) := Finset.sum_le_sum fun w _ => by have := hall w; omega
        _ = (d - 1) * n := by simp [mul_comm]
        _ < d * n := Nat.mul_lt_mul_of_pos_right (by omega) hn
    have h2 : d * n ≤ ∑ w : Fin n, (D.inNbrs w).card := by
      have heq : ∑ w : Fin n, (D.inNbrs w).card = ∑ v : Fin n, (D.outNbrs v).card := by
        simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
      rw [heq]; calc d * n = ∑ _v : Fin n, d := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v _ => hmin v
    omega
  obtain ⟨w, hw⟩ := hex_in
  have hb := deltaOutGeD_qfreeD_twoBall_ge_two_d (by omega) D hfree hmin w
  have hdisj : Disjoint (D.inNbrs w) (D.kOutBall 2 w) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 2 w x).mp (Finset.mem_filter.mp hx2).2
    exact hfree ⟨t + 1, by omega, by omega, w, D.hasWalk_trans hwk ⟨w, (Finset.mem_filter.mp hx1).2, rfl⟩⟩
  have hw_not : w ∉ D.inNbrs w ∪ D.kOutBall 2 w := fun hm => by
    rcases Finset.mem_union.mp hm with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; cases this
    · exact D.self_not_mem_kOutBall (D.not_hasDirectedCycleLe_of_le (by omega) hfree) w h2
  have hc := Finset.card_le_univ (insert w (D.inNbrs w ∪ D.kOutBall 2 w))
  rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
  omega

/-- **Theorem `G3-2` (Pointwise `d = 3, k = 3` Ball-Growth Theorem):**
    For every finite `QFree(3)` digraph with `δ⁺(D) ≥ 3` (ZERO bound on `Δ⁺` or `d⁻`!),
    every vertex `u` satisfies `9 ≤ |B_3^+(u) \ {u}|`! -/
theorem deltaOutGe3_qfree3_threeBall_ge_nine {n : ℕ}
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (hmin : ∀ v : Fin n, 3 ≤ (D.outNbrs v).card) (u : Fin n) :
    9 ≤ (D.kOutBall 3 u).card := by
  let S1 := D.outNbrs u
  let X2 := D.kOutBall 2 u
  let S2 := X2 \ S1
  let X3 := D.kOutBall 3 u
  let S3 := X3 \ X2
  have hS1_sub : S1 ⊆ X2 := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (D.cumBall_eq_true_iff 2 u w).mpr ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
  have hX2_sub : X2 ⊆ X3 := fun w hw => by
    obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 2 u w).mp (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 3 u w).mpr ⟨t, h1, by omega, hwk⟩⟩
  have hS1_card_ge : 3 ≤ S1.card := hmin u
  have hX2_card_ge : 6 ≤ X2.card := deltaOutGeD_qfreeD_twoBall_ge_two_d (by omega) D hfree hmin u
  have hX2_step : ∀ x ∈ X2, ∀ y : Fin n, D.adj x y = true → y ∈ X3 := fun x hx y hxy => by
    obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 2 u x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 3 u y).mpr ⟨t + 1, by omega, by omega, D.hasWalk_trans hwk ⟨y, hxy, rfl⟩⟩⟩
  have hS1_step : ∀ a ∈ S1, ∀ y : Fin n, D.adj a y = true → y ∈ X2 := fun a ha y hay =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, le_rfl, ⟨a, (Finset.mem_filter.mp ha).2, y, hay, rfl⟩⟩⟩
  have hno_X2u : ∀ x ∈ X2, D.adj x u = false := fun x hx =>
    Bool.eq_false_iff.mpr fun hxu => by
      obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 2 u x).mp (Finset.mem_filter.mp hx).2
      exact hfree ⟨t + 1, by omega, by omega, u, D.hasWalk_trans hwk ⟨u, hxu, rfl⟩⟩
  have hX3_part : X2.card + S3.card = X3.card := by
    have h := Finset.card_sdiff_add_card_eq_card hX2_sub; dsimp only [S3]; omega
  have hX2_part : S1.card + S2.card = X2.card := by
    have h := Finset.card_sdiff_add_card_eq_card hS1_sub; dsimp only [S2]; omega
  -- If `S3 = ∅`, `D[X2]` has `δ⁺ ≥ 3` ⇒ `|X2| ≥ 10`!
  have hcaseA : S3.card = 0 → 9 ≤ X3.card := fun hS30 => by
    have hSe : S3 = ∅ := Finset.card_eq_zero.mp hS30
    have hcl : ∀ x ∈ X2, ∀ y : Fin n, D.adj x y = true → y ∈ X2 := fun x hx y hxy => by
      by_contra hnot
      have : y ∈ S3 := Finset.mem_sdiff.mpr ⟨hX2_step x hx y hxy, hnot⟩
      simp [hSe] at this
    let eX : Fin X2.card ≃ ↥X2 := (Fintype.equivFinOfCardEq (by simp)).symm
    let DX : OrientedDigraph X2.card := inducedDigraph D (fun a => (eX a).val)
    have hDX_min : ∀ a : Fin X2.card, 3 ≤ (DX.outNbrs a).card := fun a =>
      (hmin (eX a).val).trans <| Finset.card_le_card_of_injOn
        (fun y => if hy : y ∈ X2 then eX.symm ⟨y, hy⟩ else a)
        (fun y hy => by
          have hyX := hcl (eX a).val (eX a).property y (Finset.mem_filter.mp hy).2
          simp only [dite_eq_left hyX]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change D.adj (eX a).val (eX (eX.symm ⟨y, hyX⟩)).val = true
            simpa using (Finset.mem_filter.mp hy).2⟩)
        (fun y1 hy1 y2 hy2 heq => by
          have h1 := hcl (eX a).val (eX a).property y1 (Finset.mem_filter.mp hy1).2
          have h2 := hcl (eX a).val (eX a).property y2 (Finset.mem_filter.mp hy2).2
          simp only [dite_eq_left h1, dite_eq_left h2] at heq
          exact congrArg Subtype.val (eX.symm.injective heq))
    have h10 := deltaOutGeD_qfreeD_order_ge_three_d_add_one (by omega) le_rfl DX
      (inducedDigraph_not_hasDirectedCycleLe D (fun a => (eX a).val) hfree) hDX_min
    omega
  -- If `|S1| = 5`, then `|X2| ≥ 7`.
  have hS1_eq5 : S1.card = 5 → 7 ≤ X2.card := fun h5 => by
    by_contra hlt; push Not at hlt
    have hS2_le1 : S2.card ≤ 1 := by omega
    have hmin_S1 : ∀ a ∈ S1, 2 ≤ (D.outNbrs a ∩ S1).card := fun a ha => by
      have hsub : D.outNbrs a ⊆ (D.outNbrs a ∩ S1) ∪ S2 := fun y hy => by
        have hyX := hS1_step a ha y (Finset.mem_filter.mp hy).2
        by_cases hyS : y ∈ S1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyX, hyS⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := hmin a; omega
    let eS : Fin S1.card ≃ ↥S1 := (Fintype.equivFinOfCardEq (by simp)).symm
    let DS : OrientedDigraph S1.card := inducedDigraph D (fun a => (eS a).val)
    have hDS_min : ∀ a : Fin S1.card, 2 ≤ (DS.outNbrs a).card := fun a =>
      (hmin_S1 (eS a).val (eS a).property).trans <| Finset.card_le_card_of_injOn
        (fun y => if hy : y ∈ S1 then eS.symm ⟨y, hy⟩ else a)
        (fun y hy => by
          obtain ⟨hyO, hyS⟩ := Finset.mem_inter.mp hy
          simp only [dite_eq_left hyS]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change D.adj (eS a).val (eS (eS.symm ⟨y, hyS⟩)).val = true
            simpa using (Finset.mem_filter.mp hyO).2⟩)
        (fun y1 hy1 y2 hy2 heq => by
          have h1 := (Finset.mem_inter.mp hy1).2; have h2 := (Finset.mem_inter.mp hy2).2
          simp only [dite_eq_left h1, dite_eq_left h2] at heq
          exact congrArg Subtype.val (eS.symm.injective heq))
    have h7 := deltaOutGe2_ch_allK (by omega) (by omega : 1 ≤ 3) DS
      (inducedDigraph_not_hasDirectedCycleLe D (fun a => (eS a).val) hfree) hDS_min
    omega
  have hX3_eq : X3.card = (D.kOutBall 3 u).card := rfl
  by_contra hlt; push Not at hlt
  by_cases hS30 : S3.card = 0
  · have := hcaseA hS30; omega
  by_cases hX2_eq7 : X2.card = 7
  · -- Case B: `|X2| = 7, |S3| = 1`.
    have hS3_1 : S3.card = 1 := by omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hS3_1
    let eX : Fin X2.card ≃ ↥X2 := (Fintype.equivFinOfCardEq (by simp)).symm
    let H' : OrientedDigraph X2.card := inducedDigraph D (fun a => (eX a).val)
    have hH'_free : ¬H'.hasDirectedCycleLe 3 :=
      inducedDigraph_not_hasDirectedCycleLe D (fun a => (eX a).val) hfree
    have hH'_out_S1 : ∀ a : Fin X2.card, (eX a).val ∈ S1 → 3 ≤ (H'.outNbrs a).card := fun a haS =>
      (hmin (eX a).val).trans <| Finset.card_le_card_of_injOn
        (fun y => if hy : y ∈ X2 then eX.symm ⟨y, hy⟩ else a)
        (fun y hy => by
          have hyX := hS1_step (eX a).val haS y (Finset.mem_filter.mp hy).2
          simp only [dite_eq_left hyX]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change D.adj (eX a).val (eX (eX.symm ⟨y, hyX⟩)).val = true
            simpa using (Finset.mem_filter.mp hy).2⟩)
        (fun y1 hy1 y2 hy2 heq => by
          have h1 := hS1_step (eX a).val haS y1 (Finset.mem_filter.mp hy1).2
          have h2 := hS1_step (eX a).val haS y2 (Finset.mem_filter.mp hy2).2
          simp only [dite_eq_left h1, dite_eq_left h2] at heq
          exact congrArg Subtype.val (eX.symm.injective heq))
    have hH'_min2 : ∀ a : Fin X2.card, 2 ≤ (H'.outNbrs a).card := fun a => by
      have hdrop : (D.outNbrs (eX a).val \ {z}).card ≤ (H'.outNbrs a).card :=
        Finset.card_le_card_of_injOn
          (fun y => if hy : y ∈ X2 then eX.symm ⟨y, hy⟩ else a)
          (fun y hy => by
            obtain ⟨hyO, hyne⟩ := Finset.mem_sdiff.mp hy
            have hyX : y ∈ X2 := by
              by_contra hnot
              have hyS3 : y ∈ S3 := Finset.mem_sdiff.mpr ⟨hX2_step (eX a).val (eX a).property y (Finset.mem_filter.mp hyO).2, hnot⟩
              rw [hz_eq] at hyS3; exact hyne hyS3
            simp only [dite_eq_left hyX]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change D.adj (eX a).val (eX (eX.symm ⟨y, hyX⟩)).val = true
              simpa using (Finset.mem_filter.mp hyO).2⟩)
          (fun y1 hy1 y2 hy2 heq => by
            have h1 : y1 ∈ X2 := by
              by_contra hnot
              have hyS3 : y1 ∈ S3 := Finset.mem_sdiff.mpr ⟨hX2_step (eX a).val (eX a).property y1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).2, hnot⟩
              rw [hz_eq] at hyS3; exact (Finset.mem_sdiff.mp hy1).2 hyS3
            have h2 : y2 ∈ X2 := by
              by_contra hnot
              have hyS3 : y2 ∈ S3 := Finset.mem_sdiff.mpr ⟨hX2_step (eX a).val (eX a).property y2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).2, hnot⟩
              rw [hz_eq] at hyS3; exact (Finset.mem_sdiff.mp hy2).2 hyS3
            simp only [dite_eq_left h1, dite_eq_left h2] at heq
            exact congrArg Subtype.val (eX.symm.injective heq))
      have hsd := Finset.card_sdiff_add_card_inter (D.outNbrs (eX a).val) {z}
      have hi : (D.outNbrs (eX a).val ∩ {z}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans_eq (by simp)
      have := hmin (eX a).val; omega
    have hsum_out_ge : 17 ≤ ∑ a : Fin X2.card, (H'.outNbrs a).card := by
      have hpt : ∀ a : Fin X2.card, (if (eX a).val ∈ S1 then 3 else 2) ≤ (H'.outNbrs a).card := fun a => by
        split_ifs with h
        · exact hH'_out_S1 a h
        · exact hH'_min2 a
      have hsum_lb : ∑ a : Fin X2.card, (if (eX a).val ∈ S1 then 3 else 2) = 2 * X2.card + S1.card := by
        calc _ = ∑ a : Fin X2.card, (2 + if (eX a).val ∈ S1 then 1 else 0) :=
                Finset.sum_congr rfl fun a _ => by split_ifs <;> omega
          _ = 2 * X2.card + ∑ p : ↥X2, if p.val ∈ S1 then 1 else 0 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_comm, Equiv.sum_comp eX (fun p : ↥X2 => if p.val ∈ S1 then 1 else 0)]
          _ = 2 * X2.card + S1.card := by
                rw [Finset.sum_coe_sort X2 (fun x => if x ∈ S1 then 1 else 0), ← Finset.card_filter,
                  Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS1_sub]
      have hle := Finset.sum_le_sum (s := Finset.univ) fun a _ => hpt a
      omega
    have hex_in3 : ∃ w : Fin X2.card, 3 ≤ (H'.inNbrs w).card := by
      by_contra hall; push Not at hall
      have hsum_in : ∑ w : Fin X2.card, (H'.inNbrs w).card ≤ 14 := by
        calc _ ≤ ∑ _w : Fin X2.card, 2 := Finset.sum_le_sum fun w _ => by have := hall w; omega
          _ = 2 * X2.card := by simp [mul_comm]
          _ = 14 := by omega
      have hswap : ∑ w : Fin X2.card, (H'.inNbrs w).card = ∑ a : Fin X2.card, (H'.outNbrs a).card := by
        simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
      omega
    obtain ⟨w, hw⟩ := hex_in3
    have hb2 := deltaOutGe2_pointwise_kBall_ge_two_k 2 (by omega) H'
      (H'.not_hasDirectedCycleLe_of_le (by omega) hH'_free) hH'_min2 w
    have hdisj : Disjoint (H'.inNbrs w) (H'.kOutBall 2 w) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨t, h1, h2, hwk⟩ := (H'.cumBall_eq_true_iff 2 w x).mp (Finset.mem_filter.mp hx2).2
      exact hH'_free ⟨t + 1, by omega, by omega, w, H'.hasWalk_trans hwk ⟨w, (Finset.mem_filter.mp hx1).2, rfl⟩⟩
    have hw_not : w ∉ H'.inNbrs w ∪ H'.kOutBall 2 w := fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; rw [H'.irrefl] at this; cases this
      · exact H'.self_not_mem_kOutBall (H'.not_hasDirectedCycleLe_of_le (by omega) hH'_free) w h2
    have hc := Finset.card_le_univ (insert w (H'.inNbrs w ∪ H'.kOutBall 2 w))
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
    omega
  -- Case C: `|X2| = 6, |S3| ∈ {1, 2}`.
  have hX2_eq6 : X2.card = 6 := by omega
  have hS3_le2 : S3.card ≤ 2 := by omega
  have hS1_le4 : S1.card ≤ 4 := by
    by_contra hgt; push Not at hgt
    by_cases h5 : S1.card = 5
    · have := hS1_eq5 h5; omega
    · have hS1_eq6 : S1.card = 6 := by
        have := Finset.card_le_card hS1_sub; omega
      have hS1_eq_X2 : S1 = X2 := Finset.eq_of_subset_of_card_le hS1_sub (by omega)
      have hS3_e : S3 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
        obtain ⟨hyX3, hyNotX2⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 3 u y).mp (Finset.mem_filter.mp hyX3).2
        have hlast : ∀ s a b, D.hasWalk (s + 1) a b → ∃ z, D.hasWalk s a z ∧ D.adj z b = true := by
          intro s; induction s with
          | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst z; exact ⟨a, rfl, haz⟩
          | succ s ihs => intro a b ⟨z, haz, hzb⟩; obtain ⟨w, hzw, hwb⟩ := ihs z b hzb; exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
        interval_cases t
        · rcases hwk with ⟨z, huz, hzy⟩; change z = y at hzy; subst z
          exact hyNotX2 (hS1_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩))
        · exact hyNotX2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, le_rfl, hwk⟩⟩)
        · obtain ⟨z, huz, hzy⟩ := hlast 2 u y hwk
          have hzX2 : z ∈ X2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u z).mpr ⟨2, by omega, le_rfl, huz⟩⟩
          rw [← hS1_eq_X2] at hzX2
          exact hyNotX2 (hS1_step z hzX2 y hzy)
      exact hS30 (by simp [hS3_e])
  have hS1_34 : S1.card = 3 ∨ S1.card = 4 := by omega
  rcases hS1_34 with hS1_3 | hS1_4
  · -- Subcase C2: `|S1| = 3, |S2| = 3`.
    have hS2_3 : S2.card = 3 := by omega
    have hS2_pos : ∀ b ∈ S2, 1 ≤ (D.outNbrs b ∩ X2).card := fun b hb => by
      by_contra h0; push Not at h0
      have hsub : D.outNbrs b ⊆ S3 := fun y hy =>
        Finset.mem_sdiff.mpr ⟨hX2_step b (Finset.mem_sdiff.mp hb).1 y (Finset.mem_filter.mp hy).2,
          fun hyX => by
            have : y ∈ D.outNbrs b ∩ X2 := Finset.mem_inter.mpr ⟨hy, hyX⟩
            have := Finset.card_pos.mpr ⟨y, this⟩; omega⟩
      have := Finset.card_le_card hsub; have := hmin b; omega
    -- `D[S2]` is acyclic (`|S2| = 3`, `QFree(3)`), so it has a sink `b* ∈ S2`!
    have hsink_S2 : ∃ bs ∈ S2, ∀ w ∈ S2, D.adj bs w = false := by
      by_contra hall; push Not at hall
      have hdeg : ∀ b ∈ S2, ∃ w ∈ S2, D.adj b w = true := fun b hb => by
        obtain ⟨w, hw, hbw⟩ := hall b hb; exact ⟨w, hw, Bool.eq_true_of_not_eq_false hbw⟩
      obtain ⟨t, ht1, ht3, x, hcyc⟩ := exists_cycle_of_min_outdeg_pos D S2
        (Finset.card_pos.mp (by omega)) hdeg
      exact hfree ⟨t, ht1, by omega, x, hcyc⟩
    obtain ⟨bs, hbs_S2, hbs_sink⟩ := hsink_S2
    have hbs_X2 : bs ∈ X2 := (Finset.mem_sdiff.mp hbs_S2).1
    have hbs_notS1 : bs ∉ S1 := (Finset.mem_sdiff.mp hbs_S2).2
    -- `bs` must send an arc to some `a1 ∈ S1`!
    obtain ⟨a1, ha1_S1, hbs_a1⟩ : ∃ a1 ∈ S1, D.adj bs a1 = true := by
      obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (hS2_pos bs hbs_S2)
      obtain ⟨ha1O, ha1X⟩ := Finset.mem_inter.mp ha1
      have hba := (Finset.mem_filter.mp ha1O).2
      have hnotS2 : a1 ∉ S2 := fun hm => by rw [hbs_sink a1 hm] at hba; cases hba
      exact ⟨a1, by by_contra hns; exact hnotS2 (Finset.mem_sdiff.mpr ⟨ha1X, hns⟩), hba⟩
    -- `bs ∈ S2` has an in-neighbor `a3 ∈ S1` (`a3 ≠ a1` since `a1 ↛ bs`).
    obtain ⟨a3, ha3_S1, ha3_bs⟩ : ∃ a3 ∈ S1, D.adj a3 bs = true := by
      obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 2 u bs).mp (Finset.mem_filter.mp hbs_X2).2
      interval_cases t
      · rcases hwk with ⟨z, huz, hzb⟩; change z = bs at hzb; subst z
        have : bs ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
        exact absurd this hbs_notS1
      · rcases hwk with ⟨a3, hua3, y, ha3y, hyb⟩; change y = bs at hyb; subst y
        exact ⟨a3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua3⟩, ha3y⟩
    have ha31 : a3 ≠ a1 := fun heq => by
      subst heq; rw [D.antisymm bs a3 hbs_a1] at ha3_bs; cases ha3_bs
    -- Name `S1 = {a1, a2, a3}` and `S2 = {bs, b1, b2}`!
    have hS1_er : ((S1.erase a1).erase a3).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha31, ha3_S1⟩),
        Finset.card_erase_of_mem ha1_S1, hS1_3]
    obtain ⟨a2, ha2_eq⟩ := Finset.card_eq_one.mp hS1_er
    have ha2_mem := ha2_eq ▸ Finset.mem_singleton_self a2
    have ha23 : a2 ≠ a3 := (Finset.mem_erase.mp ha2_mem).1
    have ha21 : a2 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2_mem).2).1
    have ha2_S1 : a2 ∈ S1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2_mem).2).2
    have hS1_eq : S1 = {a1, a2, a3} := (Finset.eq_of_subset_of_card_le
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      (by rw [hS1_3, Finset.card_insert_of_notMem (by simp [ha21.symm, ha31.symm]),
        Finset.card_pair ha23])).symm
    have hS2_er : (S2.erase bs).card = 2 := by rw [Finset.card_erase_of_mem hbs_S2, hS2_3]
    obtain ⟨b1, b2, hb12, hb_eq⟩ := Finset.card_eq_two.mp hS2_er
    have hb1_mem : b1 ∈ S2.erase bs := hb_eq ▸ by simp
    have hb2_mem : b2 ∈ S2.erase bs := hb_eq ▸ by simp
    have hb1_ne : b1 ≠ bs := (Finset.mem_erase.mp hb1_mem).1
    have hb2_ne : b2 ≠ bs := (Finset.mem_erase.mp hb2_mem).1
    have hb1_S2 : b1 ∈ S2 := (Finset.mem_erase.mp hb1_mem).2
    have hb2_S2 : b2 ∈ S2 := (Finset.mem_erase.mp hb2_mem).2
    have hS2_eq : S2 = {bs, b1, b2} := (Finset.eq_of_subset_of_card_le
      (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      (by rw [hS2_3, Finset.card_insert_of_notMem (by simp [hb1_ne.symm, hb2_ne.symm]),
        Finset.card_pair hb12])).symm
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_sdiff
    have hX2_eq : X2 = {a1, a2, a3, bs, b1, b2} := by
      have hu : S1 ∪ S2 = X2 := Finset.union_sdiff_of_subset hS1_sub
      ext x
      rw [← hu, Finset.mem_union, hS1_eq, hS2_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    -- Helper: force `O(a) = T` when `O(a) ⊆ T` and `|T| ≤ 3`.
    have hforce3 : ∀ (a : Fin n) (x y z : Fin n),
        (∀ w ∈ X2, D.adj a w = true → w = x ∨ w = y ∨ w = z) →
        a ∈ S1 → D.adj a x = true ∧ D.adj a y = true ∧ D.adj a z = true := fun a x y z hsub haS => by
      have hOsub : D.outNbrs a ⊆ {x, y, z} := fun w hw => by
        have hm := hsub w (hS1_step a haS w (Finset.mem_filter.mp hw).2) (Finset.mem_filter.mp hw).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hm
      have hcard3 : ({x, y, z} : Finset (Fin n)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      have heq : D.outNbrs a = {x, y, z} :=
        Finset.eq_of_subset_of_card_le hOsub (hcard3.trans (hmin a))
      exact ⟨(Finset.mem_filter.mp (heq ▸ by simp : x ∈ D.outNbrs a)).2,
             (Finset.mem_filter.mp (heq ▸ by simp : y ∈ D.outNbrs a)).2,
             (Finset.mem_filter.mp (heq ▸ by simp : z ∈ D.outNbrs a)).2⟩
    -- 1. `O(a1) = {a2, b1, b2}` (since `a1 ↛ bs`, `a1 ↛ a3` by `a1 → a3 → bs → a1`).
    have ⟨ha1_a2, ha1_b1, ha1_b2⟩ := hforce3 a1 a2 b1 b2 (fun w hw haw => by
      rw [hX2_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw1 | hw2 | hw3 | hw4 | hw5 | hw6
      · rw [hw1, D.irrefl] at haw; cases haw
      · exact Or.inl hw2
      · rw [hw3] at haw; exact absurd ⟨3, by omega, le_rfl, a1, ⟨a3, haw, bs, ha3_bs, a1, hbs_a1, rfl⟩⟩ hfree
      · rw [hw4, D.antisymm bs a1 hbs_a1] at haw; cases haw
      · exact Or.inr (Or.inl hw5)
      · exact Or.inr (Or.inr hw6)) ha1_S1
    -- 2. `O(a2) = {a3, b1, b2}` (since `a2 ↛ a1` by digon, `a2 ↛ bs` by `a1 → a2 → bs → a1`).
    have ⟨ha2_a3, ha2_b1, ha2_b2⟩ := hforce3 a2 a3 b1 b2 (fun w hw haw => by
      rw [hX2_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw1 | hw2 | hw3 | hw4 | hw5 | hw6
      · rw [hw1, D.antisymm a1 a2 ha1_a2] at haw; cases haw
      · rw [hw2, D.irrefl] at haw; cases haw
      · exact Or.inl hw3
      · rw [hw4] at haw; exact absurd ⟨3, by omega, le_rfl, a1, ⟨a2, ha1_a2, bs, haw, a1, hbs_a1, rfl⟩⟩ hfree
      · exact Or.inr (Or.inl hw5)
      · exact Or.inr (Or.inr hw6)) ha2_S1
    -- 3. `O(a3) = {bs, b1, b2}` (since `a3 ↛ a2` by digon, `a3 ↛ a1` by `a1 → a2 → a3 → a1`).
    have ⟨_, ha3_b1, ha3_b2⟩ := hforce3 a3 bs b1 b2 (fun w hw haw => by
      rw [hX2_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw1 | hw2 | hw3 | hw4 | hw5 | hw6
      · rw [hw1] at haw; exact absurd ⟨3, by omega, le_rfl, a1, ⟨a2, ha1_a2, a3, ha2_a3, a1, haw, rfl⟩⟩ hfree
      · rw [hw2, D.antisymm a2 a3 ha2_a3] at haw; cases haw
      · rw [hw3, D.irrefl] at haw; cases haw
      · exact Or.inl hw4
      · exact Or.inr (Or.inl hw5)
      · exact Or.inr (Or.inr hw6)) ha3_S1
    -- 4. One of `b1, b2` has `d^+_{X2} = 0`, contradiction!
    have hb_no : ∀ (bi : Fin n), D.adj a1 bi = true → D.adj a2 bi = true → D.adj a3 bi = true →
        ∀ w ∈ X2, w ≠ b1 → w ≠ b2 → D.adj bi w = false := fun bi h1 h2 h3 w hw hw1 hw2 => by
      rw [hX2_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h | h | h
      · rw [h]; exact D.antisymm a1 bi h1
      · rw [h]; exact D.antisymm a2 bi h2
      · rw [h]; exact D.antisymm a3 bi h3
      · rw [h]; exact Bool.eq_false_iff.mpr fun h' =>
          hfree ⟨3, by omega, le_rfl, a1, ⟨bi, h1, bs, h', a1, hbs_a1, rfl⟩⟩
      · exact absurd h hw1
      · exact absurd h hw2
    by_cases h12 : D.adj b1 b2 = true
    · have h0 : D.outNbrs b2 ∩ X2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨hwO, hwX⟩ := Finset.mem_inter.mp hw
        have hbw := (Finset.mem_filter.mp hwO).2
        by_cases h1 : w = b1
        · rw [h1, D.antisymm b1 b2 h12] at hbw; cases hbw
        · by_cases h2 : w = b2
          · rw [h2, D.irrefl] at hbw; cases hbw
          · rw [hb_no b2 ha1_b2 ha2_b2 ha3_b2 w hwX h1 h2] at hbw; cases hbw
      have := hS2_pos b2 hb2_S2; simp [h0] at this
    · have h0 : D.outNbrs b1 ∩ X2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨hwO, hwX⟩ := Finset.mem_inter.mp hw
        have hbw := (Finset.mem_filter.mp hwO).2
        by_cases h1 : w = b1
        · rw [h1, D.irrefl] at hbw; cases hbw
        · by_cases h2 : w = b2
          · rw [h2] at hbw; exact h12 hbw
          · rw [hb_no b1 ha1_b1 ha2_b1 ha3_b1 w hwX h1 h2] at hbw; cases hbw
      have := hS2_pos b1 hb1_S2; simp [h0] at this
  · -- Subcase C1: `|S1| = 4, |S2| = 2`.
    have hS2_2 : S2.card = 2 := by omega
    have hS1_ge1 : ∀ a ∈ S1, 1 ≤ (D.outNbrs a ∩ S1).card := fun a ha => by
      have hsub : D.outNbrs a ⊆ (D.outNbrs a ∩ S1) ∪ S2 := fun y hy => by
        have hyX := hS1_step a ha y (Finset.mem_filter.mp hy).2
        by_cases hyS : y ∈ S1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyX, hyS⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := hmin a; omega
    -- In a 4-vertex `QFree(3)` digraph with `δ⁺ ≥ 1`, every vertex has `d^+_{S1} = 1` (chordless `C_4`)!
    have hS1_eq1 : ∀ a ∈ S1, (D.outNbrs a ∩ S1).card = 1 := fun a ha => by
      have hge1 := hS1_ge1 a ha
      by_contra hne1
      have hge2 : 2 ≤ (D.outNbrs a ∩ S1).card := by omega
      -- Since `δ⁺(D[S1]) ≥ 1` and `|S1| = 4`, `D[S1]` contains a 4-cycle; a 2nd out-arc creates a digon or `C_3`!
      have hdeg_in : ∀ x ∈ S1, ∃ y ∈ S1, D.adj x y = true := fun x hx => by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (hS1_ge1 x hx)
        exact ⟨y, (Finset.mem_inter.mp hy).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2⟩
      obtain ⟨b, hbS, hab⟩ := hdeg_in a ha
      obtain ⟨c, hcS, hbc⟩ := hdeg_in b hbS
      have hba_ne : b ≠ a := fun h => by rw [h, D.irrefl] at hab; cases hab
      have hcb_ne : c ≠ b := fun h => by rw [h, D.irrefl] at hbc; cases hbc
      have hca_ne : c ≠ a := fun h => by rw [h, D.antisymm a b hab] at hbc; cases hbc
      have hS1_rem : (((S1.erase a).erase b).erase c).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcb_ne, Finset.mem_erase.mpr ⟨hca_ne, hcS⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba_ne, hbS⟩),
          Finset.card_erase_of_mem ha, hS1_4]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hS1_rem
      have hd_mem := hd_eq ▸ Finset.mem_singleton_self d
      have hdc_ne : d ≠ c := (Finset.mem_erase.mp hd_mem).1
      have hdb_ne : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).1
      have hda_ne : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).2).1
      have hd_S1 : d ∈ S1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).2).2
      have hS1_eq : S1 = {a, b, c, d} := (Finset.eq_of_subset_of_card_le
        (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (by rw [hS1_4, Finset.card_insert_of_notMem (by simp [hba_ne.symm, hca_ne.symm, hda_ne.symm]),
          Finset.card_insert_of_notMem (by simp [hcb_ne.symm, hdb_ne.symm]), Finset.card_pair hdc_ne.symm])).symm
      -- `a` has `d^+_{S1}(a) ≥ 2`, so `a → c` or `a → d`.
      have hno_ac : D.adj a c = false := Bool.eq_false_iff.mpr fun hac => by
        obtain ⟨x, hxS, hcx⟩ := hdeg_in c hcS
        rw [hS1_eq] at hxS; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with hx | hx | hx | hx
        · rw [hx] at hcx; exact hfree ⟨2, by omega, by omega, a, ⟨c, hac, a, hcx, rfl⟩⟩
        · rw [hx] at hcx; exact hfree ⟨2, by omega, by omega, b, ⟨c, hbc, b, hcx, rfl⟩⟩
        · rw [hx, D.irrefl] at hcx; cases hcx
        · -- `c → d` and `a → c`; check `d`'s out-neighbor in `S1`!
          rw [hx] at hcx
          obtain ⟨y, hyS, hdy⟩ := hdeg_in d hd_S1
          rw [hS1_eq] at hyS; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
          rcases hyS with hy | hy | hy | hy
          · rw [hy] at hdy; exact hfree ⟨3, by omega, le_rfl, a, ⟨c, hac, d, hcx, a, hdy, rfl⟩⟩
          · rw [hy] at hdy; exact hfree ⟨3, by omega, le_rfl, b, ⟨c, hbc, d, hcx, b, hdy, rfl⟩⟩
          · rw [hy] at hdy; exact hfree ⟨2, by omega, by omega, c, ⟨d, hcx, c, hdy, rfl⟩⟩
          · rw [hy, D.irrefl] at hdy; cases hdy
      have had : D.adj a d = true := by
        by_contra hnot
        have hsub : D.outNbrs a ∩ S1 ⊆ {b} := fun w hw => by
          obtain ⟨hwO, hwS⟩ := Finset.mem_inter.mp hw
          have haw := (Finset.mem_filter.mp hwO).2
          rw [hS1_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with hw' | hw' | hw' | hw'
          · rw [hw', D.irrefl] at haw; cases haw
          · rw [hw']; exact Finset.mem_singleton_self b
          · rw [hw', hno_ac] at haw; cases haw
          · rw [hw'] at haw; exact absurd haw hnot
        have := Finset.card_le_card hsub; simp at this; omega
      -- Now `c`'s out-neighbor in `{a, b, c, d}` MUST be `d` (else digon or `C_3`!).
      have hcd : D.adj c d = true := by
        obtain ⟨x, hxS, hcx⟩ := hdeg_in c hcS
        rw [hS1_eq] at hxS; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with hx | hx | hx | hx
        · rw [hx] at hcx; exact absurd ⟨3, by omega, le_rfl, a, ⟨b, hab, c, hbc, a, hcx, rfl⟩⟩ hfree
        · rw [hx] at hcx; exact absurd ⟨2, by omega, by omega, b, ⟨c, hbc, b, hcx, rfl⟩⟩ hfree
        · rw [hx, D.irrefl] at hcx; cases hcx
        · rw [hx] at hcx; exact hcx
      -- And `d`'s out-neighbor in `{a, b, c, d}` contradicts `QFree(3)`!
      obtain ⟨y, hyS, hdy⟩ := hdeg_in d hd_S1
      rw [hS1_eq] at hyS; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with hy | hy | hy | hy
      · rw [hy] at hdy; exact hfree ⟨2, by omega, by omega, a, ⟨d, had, a, hdy, rfl⟩⟩
      · rw [hy] at hdy; exact hfree ⟨3, by omega, le_rfl, b, ⟨c, hbc, d, hcd, b, hdy, rfl⟩⟩
      · rw [hy] at hdy; exact hfree ⟨2, by omega, by omega, c, ⟨d, hcd, c, hdy, rfl⟩⟩
      · rw [hy, D.irrefl] at hdy; cases hdy
    -- Every `a ∈ S1` sends arcs to ALL of `S2` ⇒ `e(S2, S1) = 0` ⇒ one of `S2 = {b1, b2}` has `d^+_{X2} = 0`!
    have hS1_to_S2 : ∀ a ∈ S1, ∀ b ∈ S2, D.adj a b = true := fun a ha b hb => by
      have hsub : D.outNbrs a ∩ S2 ⊆ S2 := Finset.inter_subset_right
      have hpart : D.outNbrs a ⊆ (D.outNbrs a ∩ S1) ∪ (D.outNbrs a ∩ S2) := fun w hw => by
        have hwX := hS1_step a ha w (Finset.mem_filter.mp hw).2
        by_cases hwS : w ∈ S1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwX, hwS⟩⟩)
      have hc := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
      have h1 := hS1_eq1 a ha; have h2 := hmin a
      have heq : D.outNbrs a ∩ S2 = S2 := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmb : b ∈ D.outNbrs a ∩ S2 := by rw [heq]; exact hb
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hmb).1).2
    obtain ⟨b1, b2, _, hS2_eq⟩ := Finset.card_eq_two.mp hS2_2
    have hb1_S2 : b1 ∈ S2 := hS2_eq ▸ by simp
    have hb2_S2 : b2 ∈ S2 := hS2_eq ▸ by simp
    have hno_S2_S1 : ∀ b ∈ S2, ∀ a ∈ S1, D.adj b a = false := fun b hb a ha =>
      D.antisymm a b (hS1_to_S2 a ha b hb)
    have hkill : ∀ b ∈ S2, (∀ w ∈ S2, D.adj b w = false) → False := fun b hb hns => by
      have hsub : D.outNbrs b ⊆ S3 := fun w hw => by
        have hbw := (Finset.mem_filter.mp hw).2
        refine Finset.mem_sdiff.mpr ⟨hX2_step b (Finset.mem_sdiff.mp hb).1 w hbw, fun hwX => ?_⟩
        by_cases hwS : w ∈ S1
        · rw [hno_S2_S1 b hb w hwS] at hbw; cases hbw
        · rw [hns w (Finset.mem_sdiff.mpr ⟨hwX, hwS⟩)] at hbw; cases hbw
      have := Finset.card_le_card hsub; have := hmin b; omega
    by_cases h12 : D.adj b1 b2 = true
    · exact hkill b2 hb2_S2 fun w hw => by
        rw [hS2_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw' | hw'
        · rw [hw']; exact D.antisymm b1 b2 h12
        · rw [hw']; exact D.irrefl b2
    · exact hkill b1 hb1_S2 fun w hw => by
        rw [hS2_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw' | hw'
        · rw [hw']; exact D.irrefl b1
        · rw [hw']; exact Bool.eq_false_iff.mpr h12

/-- Dual of `G3-2`: `δ⁻(D) ≥ 3` on `QFree(3)` implies `9 ≤ |B_3^-(u) \ {u}|`. -/
theorem deltaInGe3_qfree3_threeInBall_ge_nine {n : ℕ}
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (hmin : ∀ v : Fin n, 3 ≤ (D.inNbrs v).card) (u : Fin n) :
    9 ≤ (D.kInBall 3 u).card := by
  have h := deltaOutGe3_qfree3_threeBall_ge_nine D.rev (D.rev_not_hasDirectedCycleLe hfree)
    (fun v => by rw [D.rev_outNbrs]; exact hmin v) u
  rwa [rev_kOutBall_eq] at h

/-- **Corollary of `G3-2` (ALL 3-Regular `QFree(3)` Digraphs — Arbitrary Weights `x ∈ Δ_n`!):**
    Closes weighted `PB(3)`, `OAI(3)`, `CH(3)`, `CH(4)`, and Half-Girth `Gbar_6` unconditionally
    via the uniform dual `p0 = (1/n) • 1`! -/
theorem threeRegular_qfree3_weighted_pb3_ch3_ch4_gBar6 {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3) (hreg : D.DoublyRegular 3) :
    let p0 : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    (∀ j : Fin n, ((pbkMat 3 D).transpose.mulVec p0) j ≤ 0) ∧
    (∀ j : Fin n, (((3 : ℝ) • D.adjMat - kBallMat 3 D).transpose.mulVec p0) j ≤ 0) ∧
    (∀ j : Fin n, ((gBarMat D 6).transpose.mulVec p0) j ≤ 0) ∧
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      (∃ i : Fin n, (pbkMat 3 D).mulVec x i ≤ 0) ∧
      (∃ i : Fin n, (gBarMat D 6).mulVec x i ≤ 0) ∧
      (∃ i : Fin n, x i + 3 * ∑ j ∈ D.outNbrs i, x j ≤ 1) ∧
      (¬D.hasDirectedCycleLe 4 → ∃ i : Fin n, x i + 4 * ∑ j ∈ D.outNbrs i, x j ≤ 1)) := by
  intro p0
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpb : ∀ j : Fin n, ((pbkMat 3 D).transpose.mulVec p0) j ≤ 0 := fun j => by
    have hb := deltaOutGe3_qfree3_threeBall_ge_nine D hfree (fun v => (hreg.1 v).ge) j
    have hval : ((pbkMat 3 D).transpose.mulVec p0) j =
        (1 / (n : ℝ)) * (3 * ((D.inNbrs j).card : ℝ) - ((D.kOutBall 3 j).card : ℝ)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pbkMat, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, p0]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ i : Fin n, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
        rw [OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> simp
      have h2 : ∑ i : Fin n, kBallMat 3 D j i = ((D.kOutBall 3 j).card : ℝ) := by
        rw [OrientedDigraph.kOutBall, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> simp
      rw [h1, h2]; ring
    rw [hval]; change (1 / (n : ℝ)) * (3 * ((D.inDeg j : ℕ) : ℝ) - ((D.kOutBall 3 j).card : ℝ)) ≤ 0
    rw [hreg.2 j]
    have hR : (9 : ℝ) ≤ ((D.kOutBall 3 j).card : ℝ) := by exact_mod_cast hb
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by push_cast; linarith)
  have hoai : ∀ j : Fin n, (((3 : ℝ) • D.adjMat - kBallMat 3 D).transpose.mulVec p0) j ≤ 0 := fun j => by
    have hb := deltaInGe3_qfree3_threeInBall_ge_nine D hfree (fun v => (hreg.2 v).ge) j
    have hval : (((3 : ℝ) • D.adjMat - kBallMat 3 D).transpose.mulVec p0) j =
        (1 / (n : ℝ)) * (3 * ((D.inNbrs j).card : ℝ) - ((D.kInBall 3 j).card : ℝ)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, p0]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ i : Fin n, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
        rw [OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> simp
      have h2 : ∑ i : Fin n, kBallMat 3 D i j = ((D.kInBall 3 j).card : ℝ) := by
        rw [OrientedDigraph.kInBall, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> simp
      rw [h1, h2]; ring
    rw [hval]; change (1 / (n : ℝ)) * (3 * ((D.inDeg j : ℕ) : ℝ) - ((D.kInBall 3 j).card : ℝ)) ≤ 0
    rw [hreg.2 j]
    have hR : (9 : ℝ) ≤ ((D.kInBall 3 j).card : ℝ) := by exact_mod_cast hb
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by push_cast; linarith)
  have hgb : ∀ j : Fin n, ((gBarMat D 6).transpose.mulVec p0) j ≤ 0 := fun j => by
    have hsum : gBarMat D 6 = ((3 : ℝ) • D.adjMat - kBallMat 3 D) + pbkMat 3 D := by
      simpa using gBarMat_2m_eq_oai_add_pb D 3
    rw [hsum, Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply]
    linarith [hoai j, hpb j]
  refine ⟨hpb, hoai, hgb, fun x hx_nn hx_sum => ?_⟩
  have hmin_ex : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      (∀ j, (M.transpose.mulVec p0) j ≤ 0) → ∃ i : Fin n, (M.mulVec x) i ≤ 0 := fun M hMd => by
    by_contra hall; push Not at hall
    have hpos : 0 < dotProduct p0 (M.mulVec x) :=
      Finset.sum_pos (fun i _ => mul_pos (div_pos zero_lt_one hnR) (hall i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hle : dotProduct p0 (M.mulVec x) ≤ 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hx_nn j) (hMd j)
    linarith
  have hpb_x := hmin_ex (pbkMat 3 D) hpb
  have hgb_x := hmin_ex (gBarMat D 6) hgb
  have hch := pbK_implies_CH_k_and_succ D x hx_nn hx_sum hpb_x
  exact ⟨hpb_x, hgb_x, hch.1 hfree, fun h4 => by
    have := hch.2 h4
    norm_num at this
    exact this⟩

/-- Corollary of `G3-2`: every nonempty 3-in-regular `QFree(3)` digraph satisfies weighted `OAI(3)`. -/
theorem threeInRegular_qfree3_weighted_oai3 {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (hin3 : ∀ v : Fin n, (D.inNbrs v).card = 3) :
    let p0 : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    ∀ j : Fin n, (((3 : ℝ) • D.adjMat - kBallMat 3 D).transpose.mulVec p0) j ≤ 0 := by
  intro p0 j
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb := deltaInGe3_qfree3_threeInBall_ge_nine D hfree (fun v => (hin3 v).ge) j
  have hval : (((3 : ℝ) • D.adjMat - kBallMat 3 D).transpose.mulVec p0) j =
      (1 / (n : ℝ)) * (3 * ((D.inNbrs j).card : ℝ) - ((D.kInBall 3 j).card : ℝ)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, p0]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : Fin n, D.adjMat i j = ((D.inNbrs j).card : ℝ) := by
      rw [OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> simp
    have h2 : ∑ i : Fin n, kBallMat 3 D i j = ((D.kInBall 3 j).card : ℝ) := by
      rw [OrientedDigraph.kInBall, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> simp
    rw [h1, h2]; ring
  rw [hval, hin3 j]
  have hR : (9 : ℝ) ≤ ((D.kInBall 3 j).card : ℝ) := by exact_mod_cast hb
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by push_cast; linarith)

/-- **3-Line `CH(3)` and `CH(4)` for `δ⁺ ≥ 3` (`Thm G3-2(4)`):**
    Every nonempty `QFree(3)` digraph with `δ⁺ ≥ 3` has `10 ≤ n`;
    every nonempty `QFree(4)` digraph with `δ⁺ ≥ 3` has `13 ≤ n`! -/
theorem deltaOutGe3_ch3_and_ch4 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hmin : ∀ v : Fin n, 3 ≤ (D.outNbrs v).card) :
    (¬D.hasDirectedCycleLe 3 → 10 ≤ n) ∧ (¬D.hasDirectedCycleLe 4 → 13 ≤ n) := by
  refine ⟨fun h3 => deltaOutGeD_qfreeD_order_ge_three_d_add_one hn le_rfl D h3 hmin, fun h4 => ?_⟩
  have h3 := D.not_hasDirectedCycleLe_of_le (show 3 ≤ 4 by omega) h4
  have hex_in : ∃ w : Fin n, 3 ≤ (D.inNbrs w).card := by
    by_contra hall; push Not at hall
    have h1 : ∑ w : Fin n, (D.inNbrs w).card < 3 * n := by
      calc _ ≤ ∑ _w : Fin n, 2 := Finset.sum_le_sum fun w _ => by have := hall w; omega
        _ = 2 * n := by simp [mul_comm]
        _ < 3 * n := by omega
    have h2 : 3 * n ≤ ∑ w : Fin n, (D.inNbrs w).card := by
      have heq : ∑ w : Fin n, (D.inNbrs w).card = ∑ v : Fin n, (D.outNbrs v).card := by
        simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
      rw [heq]; calc 3 * n = ∑ _v : Fin n, 3 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v _ => hmin v
    omega
  obtain ⟨w, hw⟩ := hex_in
  have hb := deltaOutGe3_qfree3_threeBall_ge_nine D h3 hmin w
  have hdisj : Disjoint (D.inNbrs w) (D.kOutBall 3 w) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 3 w x).mp (Finset.mem_filter.mp hx2).2
    exact h4 ⟨t + 1, by omega, by omega, w, D.hasWalk_trans hwk ⟨w, (Finset.mem_filter.mp hx1).2, rfl⟩⟩
  have hw_not : w ∉ D.inNbrs w ∪ D.kOutBall 3 w := fun hm => by
    rcases Finset.mem_union.mp hm with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; cases this
    · exact D.self_not_mem_kOutBall h3 w h2
  have hc := Finset.card_le_univ (insert w (D.inNbrs w ∪ D.kOutBall 3 w))
  rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
  omega

/-! ### Part 3 — Slot 2 Isotone, Weak-Order, Star, `θ = 2`, & Weighted `P_4` `PE` Closures (`Thms S2-1 & S2-4`) -/

/-- Generalized Parabolic Envelope `PE` for any symmetric core `E` and skew matrix `U`. -/
def ParabolicEnvelopeHoldsGen {n : ℕ} (E U : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ θ : ℝ, -2 ≤ θ → θ ≤ 2 →
    (1 + θ ^ 2 / 4) * (∑ i : Fin n, w i * (E.mulVec w) i) ≤
      ∑ i : Fin n, |w i * (U.mulVec w) i + θ * (w i * (E.mulVec w) i)|

/-- Shifted Pinball `PE` for any pair `(E, U)` and `w ≥ 0`. -/
def ShiftedPinballPE {n : ℕ} (E U : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 2 →
    let s : ℝ := (2 + θ) / (2 - θ)
    ∃ m : Fin n → ℝ,
      (∀ i, 0 ≤ m i ∧ m i ≤ (1 + s) * w i) ∧
      (∑ i, m i = ∑ i, w i) ∧
      (1 - θ / 2) * (∑ i, w i * (E.mulVec w) i) ≤
        -(∑ i, m i * ((U + θ • E).mulVec w) i)

/-- **Bridge Lemma:** Shifted Pinball `PE` on `(E, U)` and `(E, -U)` immediately implies full `PE`! -/
theorem shiftedPinballPE_implies_pe {n : ℕ} (E U : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hU_skew : ∀ i j, U i j = -U j i)
    (hpos : ShiftedPinballPE E U w) (hneg : ShiftedPinballPE E (-U) w) :
    ParabolicEnvelopeHoldsGen E U w := by
  let h : ℝ := ∑ i : Fin n, w i * (E.mulVec w) i
  have hUw0 : ∑ i : Fin n, w i * (U.mulVec w) i = 0 := by
    have hsum : ∑ i : Fin n, ∑ j : Fin n, w i * U i j * w j = 0 := by
      have hsw : ∑ i : Fin n, ∑ j : Fin n, w i * U i j * w j =
          -(∑ i : Fin n, ∑ j : Fin n, w i * U i j * w j) := by
        calc ∑ i : Fin n, ∑ j : Fin n, w i * U i j * w j
            = ∑ j : Fin n, ∑ i : Fin n, w i * U i j * w j := Finset.sum_comm
          _ = ∑ j : Fin n, ∑ i : Fin n, -(w j * U j i * w i) :=
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hU_skew j i]; ring
          _ = -(∑ j : Fin n, ∑ i : Fin n, w j * U j i * w i) := by simp_rw [Finset.sum_neg_distrib]
      linarith
    have heq : ∑ i : Fin n, w i * (U.mulVec w) i = ∑ i : Fin n, ∑ j : Fin n, w i * U i j * w j :=
      Finset.sum_congr rfl fun i _ => by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hhalf : ∀ (V : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, V i j = -V j i) → ShiftedPinballPE E V w →
      ∀ θ : ℝ, 0 ≤ θ → θ < 2 →
        (1 + θ ^ 2 / 4) * h ≤ ∑ i : Fin n, |w i * (V.mulVec w) i + θ * (w i * (E.mulVec w) i)| := by
    intro V hV_sk hSP θ hθ0 hθ2
    let s : ℝ := (2 + θ) / (2 - θ)
    have h1s : 1 + s = 2 / (1 - θ / 2) := by
      dsimp only [s]; have hne : 2 - θ ≠ 0 := by linarith
      have hne2 : 1 - θ / 2 ≠ 0 := by linarith
      field_simp [hne, hne2]; ring
    obtain ⟨m, hm_bd, _, hm_ineq⟩ := hSP θ hθ0 hθ2
    let r : Fin n → ℝ := (V + θ • E).mulVec w
    have hVw0 : ∑ i : Fin n, w i * (V.mulVec w) i = 0 := by
      have hsw : ∑ i : Fin n, ∑ j : Fin n, w i * V i j * w j =
          -(∑ i : Fin n, ∑ j : Fin n, w i * V i j * w j) := by
        calc ∑ i : Fin n, ∑ j : Fin n, w i * V i j * w j
            = ∑ j : Fin n, ∑ i : Fin n, w i * V i j * w j := Finset.sum_comm
          _ = ∑ j : Fin n, ∑ i : Fin n, -(w j * V j i * w i) :=
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hV_sk j i]; ring
          _ = -(∑ j : Fin n, ∑ i : Fin n, w j * V j i * w i) := by simp_rw [Finset.sum_neg_distrib]
      have heq : ∑ i : Fin n, w i * (V.mulVec w) i = ∑ i : Fin n, ∑ j : Fin n, w i * V i j * w j :=
        Finset.sum_congr rfl fun i _ => by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hri : ∀ i, w i * r i = w i * (V.mulVec w) i + θ * (w i * (E.mulVec w) i) := fun i => by
      simp only [r, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    set Sm : ℝ := ∑ i : Fin n, w i * max (-r i) 0
    have hub : -(∑ i : Fin n, m i * r i) ≤ (1 + s) * Sm := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : -r i ≤ max (-r i) 0 := le_max_left _ _
      have h2 : 0 ≤ max (-r i) 0 := le_max_right _ _
      nlinarith [(hm_bd i).1, (hm_bd i).2]
    have hSm_lb : (1 - θ / 2) ^ 2 / 2 * h ≤ Sm := by
      have hp : 0 < 1 - θ / 2 := by linarith
      have hmul : (1 - θ / 2) * h ≤ (2 / (1 - θ / 2)) * Sm := by
        rw [← h1s]; linarith
      have hmul2 := mul_le_mul_of_nonneg_left hmul hp.le
      have hne : 1 - θ / 2 ≠ 0 := hp.ne'
      have : (1 - θ / 2) * ((2 / (1 - θ / 2)) * Sm) = 2 * Sm := by field_simp [hne]
      nlinarith
    have hsum_abs : ∑ i : Fin n, |w i * r i| = 2 * Sm + θ * h := by
      have hdiff : ∑ i : Fin n, w i * r i = θ * h := by
        simp_rw [hri, Finset.sum_add_distrib, ← Finset.mul_sum, hVw0, zero_add]; rfl
      have hpt : ∀ i, |w i * r i| = 2 * (w i * max (-r i) 0) + w i * r i := fun i => by
        rw [abs_mul, abs_of_nonneg (hw_nn i)]
        rcases le_total 0 (r i) with hi | hi
        · rw [abs_of_nonneg hi, max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos hi, max_eq_left (by linarith)]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hdiff]; rfl
    simp_rw [← hri, hsum_abs]
    nlinarith
  have hopen : ∀ θ : ℝ, -2 < θ → θ < 2 →
      (1 + θ ^ 2 / 4) * h ≤ ∑ i : Fin n, |w i * (U.mulVec w) i + θ * (w i * (E.mulVec w) i)| := fun θ hlo hhi => by
    by_cases h0 : 0 ≤ θ
    · exact hhalf U hU_skew hpos θ h0 hhi
    · have h1 := hhalf (-U) (fun i j => by simp [hU_skew i j]) hneg (-θ) (by linarith) (by linarith)
      refine h1.trans_eq' (by ring) |>.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [Matrix.neg_mulVec, Pi.neg_apply, ← abs_neg]; congr 1; ring
  have hcontL : Continuous fun θ : ℝ => (1 + θ ^ 2 / 4) * h := by fun_prop
  have hcontR : Continuous fun θ : ℝ => ∑ i : Fin n, |w i * (U.mulVec w) i + θ * (w i * (E.mulVec w) i)| := by fun_prop
  intro θ hlo hhi
  by_cases h2 : θ = 2
  · subst h2
    have hseq : Filter.Tendsto (fun m : ℕ => (2 : ℝ) - 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
      (hcontR.continuousAt.tendsto.comp hseq)
      (Filter.Eventually.of_forall fun m => by
        have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hp : 0 < 1 / ((m : ℝ) + 1) := by positivity
        exact hopen _ (by linarith) (by linarith))
  · by_cases hm2 : θ = -2
    · subst hm2
      have hseq : Filter.Tendsto (fun m : ℕ => (-2 : ℝ) + 1 / ((m : ℝ) + 1)) Filter.atTop (nhds (-2)) := by
        simpa using (tendsto_const_nhds (x := (-2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
        (hcontR.continuousAt.tendsto.comp hseq)
        (Filter.Eventually.of_forall fun m => by
          have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
          have hp : 0 < 1 / ((m : ℝ) + 1) := by positivity
          exact hopen _ (by linarith) (by linarith))
    · exact hopen θ (lt_of_le_of_ne hlo (Ne.symm hm2)) (lt_of_le_of_ne hhi h2)

/-- **Helper (`Thm S2-1(3)` core):** Exact 6-line Shifted Pinball `PE` for ANY weak order
    `blk : Fin n → Fin k` and ANY skew-symmetric `U` with `U x y = 1` for `blk x < blk y`
    (completely arbitrary, unbounded skew inside each block!). -/
private lemma weakOrder_shiftedPinball {n k : ℕ} (blk : Fin n → Fin k)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU_skew : ∀ i j, U i j = -U j i)
    (hU_blk : ∀ i j, blk i < blk j → U i j = 1)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if blk i = blk j then 0 else 1 / 2
    ShiftedPinballPE E U w := by
  intro E θ hθ0 hθ2 s
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; rw [le_div_iff₀ (by linarith)]; linarith
  have h1s_pos : 0 < 1 + s := by linarith
  have hcoef : 1 - θ / 2 > 0 := by linarith
  let Wb : Fin k → ℝ := fun r => ∑ i ∈ Finset.univ.filter (fun i => blk i = r), w i
  have hWb_nn : ∀ r, 0 ≤ Wb r := fun r => Finset.sum_nonneg fun i _ => hw_nn i
  let Wtot : ℝ := ∑ r : Fin k, Wb r
  have hWtot_nn : 0 ≤ Wtot := Finset.sum_nonneg fun r _ => hWb_nn r
  -- Closed-form chain push-down via clamped suffix sums!
  let suf : ℕ → ℝ := fun r => ∑ j ∈ Finset.univ.filter (fun j : Fin k => r ≤ j.val), Wb j
  let F : ℕ → ℝ := fun r => max 0 (min Wtot ((1 + s) * suf r))
  have hsuf_step : ∀ r : Fin k, suf r.val = Wb r + suf (r.val + 1) := fun r => by
    have hsplit : Finset.univ.filter (fun j : Fin k => r.val ≤ j.val) =
        insert r (Finset.univ.filter (fun j : Fin k => r.val + 1 ≤ j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hnot : r ∉ Finset.univ.filter (fun j : Fin k => r.val + 1 ≤ j.val) := by simp
    dsimp only [suf]; rw [hsplit, Finset.sum_insert hnot]
  have hsuf_0 : suf 0 = Wtot := by
    dsimp only [suf, Wtot]; congr 1; ext j; simp
  have hsuf_k : suf k = 0 := by
    dsimp only [suf]
    have : Finset.univ.filter (fun j : Fin k => k ≤ j.val) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := j.isLt; omega
    rw [this, Finset.sum_empty]
  let M : Fin k → ℝ := fun r => F r.val - F (r.val + 1)
  have hM_bounds : ∀ r : Fin k, 0 ≤ M r ∧ M r ≤ (1 + s) * Wb r := fun r => by
    have hge : suf (r.val + 1) ≤ suf r.val := by rw [hsuf_step r]; linarith [hWb_nn r]
    have h1 : (1 + s) * suf (r.val + 1) ≤ (1 + s) * suf r.val := mul_le_mul_of_nonneg_left hge h1s_pos.le
    have hdiff : (1 + s) * suf r.val - (1 + s) * suf (r.val + 1) = (1 + s) * Wb r := by
      rw [hsuf_step r]; ring
    dsimp only [M, F]
    have hmin_le : min Wtot ((1 + s) * suf (r.val + 1)) ≤ min Wtot ((1 + s) * suf r.val) :=
      min_le_min le_rfl h1
    have hmin_diff : min Wtot ((1 + s) * suf r.val) - min Wtot ((1 + s) * suf (r.val + 1)) ≤ (1 + s) * Wb r := by
      by_cases ha : Wtot ≤ (1 + s) * suf (r.val + 1)
      · rw [min_eq_left ha, min_eq_left (ha.trans h1)]; linarith [mul_nonneg h1s_pos.le (hWb_nn r)]
      · rw [min_eq_right (le_of_not_ge ha)]
        linarith [min_le_right Wtot ((1 + s) * suf r.val)]
    have hlo : max 0 (min Wtot ((1 + s) * suf (r.val + 1))) ≤ max 0 (min Wtot ((1 + s) * suf r.val)) :=
      max_le_max le_rfl hmin_le
    have hhi : max 0 (min Wtot ((1 + s) * suf r.val)) - max 0 (min Wtot ((1 + s) * suf (r.val + 1))) ≤
        (1 + s) * Wb r := by
      by_cases hb : min Wtot ((1 + s) * suf r.val) ≤ 0
      · rw [max_eq_left hb, max_eq_left (hmin_le.trans hb)]; linarith [mul_nonneg h1s_pos.le (hWb_nn r)]
      · rw [max_eq_right (le_of_not_ge hb)]
        linarith [le_max_right 0 (min Wtot ((1 + s) * suf (r.val + 1)))]
    exact ⟨by linarith, hhi⟩
  have hM_sum : ∑ r : Fin k, M r = Wtot := by
    have htel : ∀ d : ℕ, d ≤ k → ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < d), M r = F 0 - F d := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ihd =>
          intro hd
          have hsp : Finset.univ.filter (fun r : Fin k => r.val < d + 1) =
              insert ⟨d, hd⟩ (Finset.univ.filter (fun r : Fin k => r.val < d)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨d, hd⟩ : Fin k) ∉ Finset.univ.filter (fun r : Fin k => r.val < d) := by simp
          rw [hsp, Finset.sum_insert hnot, ihd (by omega)]; dsimp only [M]; ring
    have hfull : Finset.univ.filter (fun r : Fin k => r.val < k) = Finset.univ := by
      ext r; simp
    have hF0 : F 0 = Wtot := by
      dsimp only [F]; rw [hsuf_0, min_eq_left (by nlinarith), max_eq_right hWtot_nn]
    have hFk : F k = 0 := by
      dsimp only [F]; rw [hsuf_k, mul_zero, min_eq_right hWtot_nn, max_eq_left le_rfl]
    rw [← hfull, htel k le_rfl, hF0, hFk, sub_zero]
  -- Key Lemma `S2-L1` on the chain: `Q_chain = ∑_{a < b} (M b * Wb a - s * M a * Wb b - Wb a * Wb b) ≥ 0`!
  have hQ_chain : 0 ≤ ∑ a : Fin k, ∑ b : Fin k,
      if a < b then M b * Wb a - s * M a * Wb b - Wb a * Wb b else 0 := by
    let Z : Fin k → ℝ := fun r => Wb r - M r
    have hZ_sum : ∑ r : Fin k, Z r = 0 := by
      simp only [Z, Finset.sum_sub_distrib, hM_sum, Wtot, sub_self]
    have hpair : ∀ a b : Fin k, a < b →
        M b * Wb a - s * M a * Wb b - Wb a * Wb b = -(Z a * Z b) := fun a b hab => by
      have hmid_or : M a = 0 ∨ M b = (1 + s) * Wb b := by
        have hstep : a.val + 1 ≤ b.val := hab
        have hsu : suf b.val ≤ suf (a.val + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hstep (Finset.mem_filter.mp hj).2⟩)
            fun j _ _ => hWb_nn j
        by_cases hW : Wtot ≤ (1 + s) * suf (a.val + 1)
        · left
          have h1 : Wtot ≤ (1 + s) * suf a.val := hW.trans (by rw [hsuf_step a]; nlinarith [hWb_nn a])
          dsimp only [M, F]; rw [min_eq_left h1, min_eq_left hW, sub_self]
        · right
          have h1 : (1 + s) * suf b.val ≤ Wtot := by nlinarith
          have h2 : (1 + s) * suf (b.val + 1) ≤ Wtot := by
            have := hsuf_step b; nlinarith [hWb_nn b]
          have hnn1 : 0 ≤ (1 + s) * suf b.val := mul_nonneg h1s_pos.le (Finset.sum_nonneg fun j _ => hWb_nn j)
          have hnn2 : 0 ≤ (1 + s) * suf (b.val + 1) := mul_nonneg h1s_pos.le (Finset.sum_nonneg fun j _ => hWb_nn j)
          dsimp only [M, F]
          rw [min_eq_right h1, min_eq_right h2, max_eq_right hnn1, max_eq_right hnn2, hsuf_step b]
          ring
      rcases hmid_or with hMa | hMb
      · dsimp only [Z]; rw [hMa]; ring
      · dsimp only [Z]; rw [hMb]; ring
    have heq_Z : ∑ a : Fin k, ∑ b : Fin k, (if a < b then M b * Wb a - s * M a * Wb b - Wb a * Wb b else 0) =
        -(∑ a : Fin k, ∑ b : Fin k, if a < b then Z a * Z b else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by split_ifs with h <;> [exact hpair a b h; ring]
    have hsq : 2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then Z a * Z b else 0) +
        ∑ r : Fin k, Z r ^ 2 = (∑ r : Fin k, Z r) ^ 2 := by
      have htot : (∑ r : Fin k, Z r) ^ 2 = ∑ a : Fin k, ∑ b : Fin k, Z a * Z b := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [htot]
      have hsp : ∑ a : Fin k, ∑ b : Fin k, Z a * Z b =
          (∑ a : Fin k, ∑ b : Fin k, if a < b then Z a * Z b else 0) +
          (∑ a : Fin k, ∑ b : Fin k, if b < a then Z a * Z b else 0) +
          ∑ a : Fin k, ∑ b : Fin k, if a = b then Z a * Z b else 0 := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rcases lt_trichotomy a b with h1 | h2 | h3
          · simp [h1, not_lt.mpr h1.le, h1.ne]
          · simp [h2]
          · simp [h3, not_lt.mpr h3.le, h3.ne']
      have hsw : ∑ a : Fin k, ∑ b : Fin k, (if b < a then Z a * Z b else 0) =
          ∑ a : Fin k, ∑ b : Fin k, if a < b then Z a * Z b else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      have hdg : ∑ a : Fin k, ∑ b : Fin k, (if a = b then Z a * Z b else 0) = ∑ r : Fin k, Z r ^ 2 :=
        Finset.sum_congr rfl fun a _ => by simp [sq]
      linarith
    rw [heq_Z, hZ_sum] at *
    have hnn : 0 ≤ ∑ r : Fin k, Z r ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
    linarith
  -- Lift `M` proportionally inside each block `A_r`!
  let m : Fin n → ℝ := fun i => if Wb (blk i) = 0 then 0 else (M (blk i) / Wb (blk i)) * w i
  have hm_bd : ∀ i, 0 ≤ m i ∧ m i ≤ (1 + s) * w i := fun i => by
    dsimp only [m]
    by_cases h0 : Wb (blk i) = 0
    · simp only [h0, ↓reduceIte]; exact ⟨le_rfl, mul_nonneg h1s_pos.le (hw_nn i)⟩
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < Wb (blk i) := lt_of_le_of_ne (hWb_nn _) (Ne.symm h0)
      have hb := hM_bounds (blk i)
      refine ⟨mul_nonneg (div_nonneg hb.1 hpos.le) (hw_nn i), ?_⟩
      have h1 : M (blk i) / Wb (blk i) ≤ 1 + s := (div_le_iff₀ hpos).mpr hb.2
      exact mul_le_mul_of_nonneg_right h1 (hw_nn i)
  have hsum_blk : ∀ r : Fin k, ∑ i ∈ Finset.univ.filter (fun i => blk i = r), m i = M r := fun r => by
    by_cases h0 : Wb r = 0
    · have hM0 : M r = 0 := by have := hM_bounds r; rw [h0, mul_zero] at this; linarith
      rw [hM0]; exact Finset.sum_eq_zero fun i hi => by simp [m, (Finset.mem_filter.mp hi).2, h0]
    · have hpt : ∀ i ∈ Finset.univ.filter (fun i => blk i = r), m i = (M r / Wb r) * w i := fun i hi => by
        simp [m, (Finset.mem_filter.mp hi).2, h0]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      change (M r / Wb r) * Wb r = M r
      exact div_mul_cancel₀ _ h0
  have hpart_m : ∀ f : Fin k → ℝ, ∑ i : Fin n, m i * f (blk i) = ∑ r : Fin k, M r * f r := fun f => by
    have h1 : ∑ i : Fin n, m i * f (blk i) =
        ∑ r : Fin k, ∑ i ∈ Finset.univ.filter (fun i => blk i = r), m i * f r := by
      calc _ = ∑ r : Fin k, ∑ i : Fin n, if blk i = r then m i * f r else 0 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by simp
        _ = _ := Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
    rw [h1]; exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul, hsum_blk r]
  have hpart_w : ∀ f : Fin k → ℝ, ∑ i : Fin n, w i * f (blk i) = ∑ r : Fin k, Wb r * f r := fun f => by
    have h1 : ∑ i : Fin n, w i * f (blk i) =
        ∑ r : Fin k, ∑ i ∈ Finset.univ.filter (fun i => blk i = r), w i * f r := by
      calc _ = ∑ r : Fin k, ∑ i : Fin n, if blk i = r then w i * f r else 0 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by simp
        _ = _ := Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
    rw [h1]; exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul]
  have hm_sum : ∑ i : Fin n, m i = ∑ i : Fin n, w i := by
    have h1 := hpart_m (fun _ => 1); have h2 := hpart_w (fun _ => 1)
    simp only [mul_one] at h1 h2; rw [h1, h2, hM_sum]
  -- Evaluate `-(mᵀ (U + θ E) w) - (1 - θ / 2) wᵀ E w = (1 - θ / 2) * Q_chain ≥ 0`!
  have hdiag_zero : ∀ r : Fin k,
      ∑ i ∈ Finset.univ.filter (fun i => blk i = r),
        ∑ j ∈ Finset.univ.filter (fun j => blk j = r), m i * U i j * w j = 0 := fun r => by
    by_cases h0 : Wb r = 0
    · exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
        simp [m, (Finset.mem_filter.mp hi).2, h0]
    · have hpt : ∑ i ∈ Finset.univ.filter (fun i => blk i = r),
          ∑ j ∈ Finset.univ.filter (fun j => blk j = r), m i * U i j * w j =
          (M r / Wb r) * ∑ i ∈ Finset.univ.filter (fun i => blk i = r),
            ∑ j ∈ Finset.univ.filter (fun j => blk j = r), w i * U i j * w j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        simp [m, (Finset.mem_filter.mp hi).2, h0]; ring
      rw [hpt]
      have hsk : ∑ i ∈ Finset.univ.filter (fun i => blk i = r),
          ∑ j ∈ Finset.univ.filter (fun j => blk j = r), w i * U i j * w j = 0 := by
        have hsw : ∑ i ∈ Finset.univ.filter (fun i => blk i = r),
            ∑ j ∈ Finset.univ.filter (fun j => blk j = r), w i * U i j * w j =
            -(∑ i ∈ Finset.univ.filter (fun i => blk i = r),
              ∑ j ∈ Finset.univ.filter (fun j => blk j = r), w i * U i j * w j) := by
          calc ∑ i ∈ Finset.univ.filter (fun i => blk i = r),
                  ∑ j ∈ Finset.univ.filter (fun j => blk j = r), w i * U i j * w j
              = ∑ j ∈ Finset.univ.filter (fun j => blk j = r),
                  ∑ i ∈ Finset.univ.filter (fun i => blk i = r), w i * U i j * w j := Finset.sum_comm
            _ = ∑ j ∈ Finset.univ.filter (fun j => blk j = r),
                  ∑ i ∈ Finset.univ.filter (fun i => blk i = r), -(w j * U j i * w i) :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hU_skew j i]; ring
            _ = -(∑ j ∈ Finset.univ.filter (fun j => blk j = r),
                  ∑ i ∈ Finset.univ.filter (fun i => blk i = r), w j * U j i * w i) := by
                  simp_rw [Finset.sum_neg_distrib]
        linarith
      rw [hsk, mul_zero]
  have hmU_eq : ∑ i : Fin n, m i * ((U + θ • E).mulVec w) i =
      ∑ a : Fin k, ∑ b : Fin k,
        if a < b then (1 + θ / 2) * M a * Wb b - (1 - θ / 2) * M b * Wb a else 0 := by
    have hsplit : ∑ i : Fin n, m i * ((U + θ • E).mulVec w) i =
        ∑ a : Fin k, ∑ b : Fin k,
          ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
            ∑ j ∈ Finset.univ.filter (fun j => blk j = b), m i * (U i j + θ * E i j) * w j := by
      calc _ = ∑ i : Fin n, ∑ j : Fin n, m i * (U i j + θ * E i j) * w j :=
              Finset.sum_congr rfl fun i _ => by
                rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
                  Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ a : Fin k, ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
              ∑ j : Fin n, m i * (U i j + θ * E i j) * w j := by
              calc ∑ i : Fin n, ∑ j : Fin n, m i * (U i j + θ * E i j) * w j
                  = ∑ i : Fin n, ∑ a : Fin k, if blk i = a then ∑ j : Fin n, m i * (U i j + θ * E i j) * w j else 0 :=
                      Finset.sum_congr rfl fun i _ => by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
                _ = ∑ a : Fin k, ∑ i : Fin n, if blk i = a then ∑ j : Fin n, m i * (U i j + θ * E i j) * w j else 0 :=
                      Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm
        _ = _ := Finset.sum_congr rfl fun a _ => by
              calc ∑ i ∈ Finset.univ.filter (fun i => blk i = a), ∑ j : Fin n, m i * (U i j + θ * E i j) * w j
                  = ∑ i ∈ Finset.univ.filter (fun i => blk i = a), ∑ b : Fin k,
                      ∑ j : Fin n, if blk j = b then m i * (U i j + θ * E i j) * w j else 0 :=
                      Finset.sum_congr rfl fun i _ => by
                        calc ∑ j : Fin n, m i * (U i j + θ * E i j) * w j
                            = ∑ j : Fin n, ∑ b : Fin k, if blk j = b then m i * (U i j + θ * E i j) * w j else 0 :=
                                Finset.sum_congr rfl fun j _ => by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
                          _ = _ := Finset.sum_comm
                _ = ∑ b : Fin k, ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
                      ∑ j : Fin n, if blk j = b then m i * (U i j + θ * E i j) * w j else 0 := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun b _ =>
                      Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
    rw [hsplit]
    have hblk_val : ∀ a b : Fin k,
        ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
          ∑ j ∈ Finset.univ.filter (fun j => blk j = b), m i * (U i j + θ * E i j) * w j =
        if a < b then (1 + θ / 2) * M a * Wb b
        else if b < a then -(1 - θ / 2) * M a * Wb b
        else 0 := fun a b => by
      rcases lt_trichotomy a b with hlt | heq | hgt
      · simp only [hlt, ↓reduceIte]
        have hpt : ∀ i ∈ Finset.univ.filter (fun i => blk i = a),
            ∀ j ∈ Finset.univ.filter (fun j => blk j = b),
            m i * (U i j + θ * E i j) * w j = (1 + θ / 2) * (m i * w j) := fun i hi j hj => by
          have ha := (Finset.mem_filter.mp hi).2; have hb := (Finset.mem_filter.mp hj).2
          have h1 : blk i < blk j := by rw [ha, hb]; exact hlt
          rw [hU_blk i j h1]; dsimp only [E, Matrix.of_apply]; rw [ite_eq_right h1.ne]; ring
        calc _ = ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
                ∑ j ∈ Finset.univ.filter (fun j => blk j = b), (1 + θ / 2) * (m i * w j) :=
                Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj
          _ = (1 + θ / 2) * (∑ i ∈ Finset.univ.filter (fun i => blk i = a), m i) *
                (∑ j ∈ Finset.univ.filter (fun j => blk j = b), w j) := by
                calc ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
                        ∑ j ∈ Finset.univ.filter (fun j => blk j = b), (1 + θ / 2) * (m i * w j)
                    = ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
                        (1 + θ / 2) * (m i * ∑ j ∈ Finset.univ.filter (fun j => blk j = b), w j) :=
                        Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
                  _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
          _ = (1 + θ / 2) * M a * Wb b := by rw [hsum_blk a]
      · subst heq; simp only [lt_irrefl, ↓reduceIte]
        calc _ = ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
                ∑ j ∈ Finset.univ.filter (fun j => blk j = a), m i * U i j * w j :=
                Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
                  dsimp only [E, Matrix.of_apply]
                  rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]; simp
          _ = 0 := hdiag_zero a
      · simp only [not_lt.mpr hgt.le, hgt, ↓reduceIte]
        have hpt : ∀ i ∈ Finset.univ.filter (fun i => blk i = a),
            ∀ j ∈ Finset.univ.filter (fun j => blk j = b),
            m i * (U i j + θ * E i j) * w j = -(1 - θ / 2) * (m i * w j) := fun i hi j hj => by
          have ha := (Finset.mem_filter.mp hi).2; have hb := (Finset.mem_filter.mp hj).2
          have h1 : blk j < blk i := by rw [ha, hb]; exact hgt
          rw [hU_skew i j, hU_blk j i h1]; dsimp only [E, Matrix.of_apply]; rw [ite_eq_right h1.ne']; ring
        calc _ = ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
                ∑ j ∈ Finset.univ.filter (fun j => blk j = b), -(1 - θ / 2) * (m i * w j) :=
                Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj
          _ = -(1 - θ / 2) * (∑ i ∈ Finset.univ.filter (fun i => blk i = a), m i) *
                (∑ j ∈ Finset.univ.filter (fun j => blk j = b), w j) := by
                calc ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
                        ∑ j ∈ Finset.univ.filter (fun j => blk j = b), -(1 - θ / 2) * (m i * w j)
                    = ∑ i ∈ Finset.univ.filter (fun i => blk i = a),
                        -(1 - θ / 2) * (m i * ∑ j ∈ Finset.univ.filter (fun j => blk j = b), w j) :=
                        Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
                  _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
          _ = -(1 - θ / 2) * M a * Wb b := by rw [hsum_blk a]
    simp_rw [hblk_val]
    have hsp : ∀ a b : Fin k,
        (if a < b then (1 + θ / 2) * M a * Wb b else if b < a then -(1 - θ / 2) * M a * Wb b else 0) =
        (if a < b then (1 + θ / 2) * M a * Wb b else 0) +
        (if b < a then -(1 - θ / 2) * M a * Wb b else 0) := fun a b => by
      rcases lt_trichotomy a b with h1 | h2 | h3
      · simp [h1, not_lt.mpr h1.le]
      · simp [h2]
      · simp [h3, not_lt.mpr h3.le]
    simp_rw [hsp, Finset.sum_add_distrib]
    have hsw : ∑ a : Fin k, ∑ b : Fin k, (if b < a then -(1 - θ / 2) * M a * Wb b else 0) =
        ∑ a : Fin k, ∑ b : Fin k, (if a < b then -(1 - θ / 2) * M b * Wb a else 0) := Finset.sum_comm
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  have hwE_eq : ∑ i : Fin n, w i * (E.mulVec w) i =
      ∑ a : Fin k, ∑ b : Fin k, if a < b then Wb a * Wb b else 0 := by
    have h1 : ∑ i : Fin n, w i * (E.mulVec w) i =
        ∑ a : Fin k, ∑ b : Fin k, (if a = b then 0 else (1 / 2 : ℝ) * (Wb a * Wb b)) := by
      have htot : ∑ i : Fin n, w i * (E.mulVec w) i =
          ∑ i : Fin n, w i * ∑ b : Fin k, (if blk i = b then 0 else (1 / 2 : ℝ) * Wb b) :=
        Finset.sum_congr rfl fun i _ => by
          congr 1; simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply]
          have := hpart_w (fun b => if blk i = b then 0 else (1 / 2 : ℝ))
          rw [show (∑ j, (if blk i = blk j then (0 : ℝ) else 1 / 2) * w j) =
              ∑ j, w j * (if blk i = blk j then (0 : ℝ) else 1 / 2) from
                Finset.sum_congr rfl fun j _ => by ring, this]
          exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [htot, hpart_w (fun a => ∑ b : Fin k, if a = b then 0 else (1 / 2 : ℝ) * Wb b)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [h1]
    have hsp : ∀ a b : Fin k,
        (if a = b then 0 else (1 / 2 : ℝ) * (Wb a * Wb b)) =
        (if a < b then (1 / 2 : ℝ) * (Wb a * Wb b) else 0) +
        (if b < a then (1 / 2 : ℝ) * (Wb a * Wb b) else 0) := fun a b => by
      rcases lt_trichotomy a b with h1 | h2 | h3
      · simp [h1, h1.ne, not_lt.mpr h1.le]
      · simp [h2]
      · simp [h3, h3.ne', not_lt.mpr h3.le]
    simp_rw [hsp, Finset.sum_add_distrib]
    have hsw : ∑ a : Fin k, ∑ b : Fin k, (if b < a then (1 / 2 : ℝ) * (Wb a * Wb b) else 0) =
        ∑ a : Fin k, ∑ b : Fin k, (if a < b then (1 / 2 : ℝ) * (Wb a * Wb b) else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  refine ⟨m, hm_bd, hm_sum, ?_⟩
  rw [hmU_eq, hwE_eq]
  have h1s_eq : (1 - θ / 2) * s = 1 + θ / 2 := by
    dsimp only [s]
    have hne : 2 - θ ≠ 0 := by linarith
    field_simp [hne]
  have hdiff_eq : -(∑ a : Fin k, ∑ b : Fin k,
        if a < b then (1 + θ / 2) * M a * Wb b - (1 - θ / 2) * M b * Wb a else 0) -
      (1 - θ / 2) * (∑ a : Fin k, ∑ b : Fin k, if a < b then Wb a * Wb b else 0) =
      (1 - θ / 2) * (∑ a : Fin k, ∑ b : Fin k,
        if a < b then M b * Wb a - s * M a * Wb b - Wb a * Wb b else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> [linear_combination (M a * Wb b) * h1s_eq; ring]
  have := mul_nonneg hcoef.le hQ_chain
  linarith

/-- **Theorem `S2-1(3)` (6-Line Weak-Order Isotone `PE` Closure):**
    Full Shifted Pinball `PE` AND full `PE` hold unconditionally on ALL weak orders
    `A_1 ≻ ... ≻ A_k` with ANY (arbitrarily unbounded!) skew-symmetric `U` having
    `U_{ij} = +1` for `blk i < blk j` — covering ALL weighted `TT_k[T_1, ..., T_k]` tournaments! -/
theorem weakOrder_isotone_pe {n k : ℕ} (blk : Fin n → Fin k)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU_skew : ∀ i j, U i j = -U j i)
    (hU_blk : ∀ i j, blk i < blk j → U i j = 1)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if blk i = blk j then 0 else 1 / 2
    ShiftedPinballPE E U w ∧ ParabolicEnvelopeHoldsGen E U w := by
  intro E
  have hpos := weakOrder_shiftedPinball blk U hU_skew hU_blk w hw_nn
  -- Reverse block order for `-U`!
  let blkR : Fin n → Fin k := fun i => (blk i).rev
  have hE_eq : (Matrix.of fun i j => if blkR i = blkR j then (0 : ℝ) else 1 / 2) = E := by
    ext i j; simp [E, blkR, Fin.rev_inj]
  have hneg : ShiftedPinballPE E (-U) w := by
    rw [← hE_eq]
    refine weakOrder_shiftedPinball blkR (-U) (fun i j => by simp [hU_skew i j])
      (fun i j hlt => by
        have hlt' : blk j < blk i := Fin.rev_lt_rev.mp hlt
        simp [hU_blk j i hlt', hU_skew i j]) w hw_nn
  exact ⟨hpos, shiftedPinballPE_implies_pe E U w hw_nn hU_skew hpos hneg⟩

/-- Corollary: full `PE` on all weighted `TT_k[T_1, ..., T_k]` tournaments (ordinal sums of arbitrary tournaments)! -/
theorem tt_tournament_blowup_pe {n k : ℕ} (D : OrientedDigraph n) (blk : Fin n → Fin k)
    (hord : ∀ i j, blk i < blk j → D.adj i j = true)
    (_htourn : ∀ i j, blk i = blk j → i ≠ j → D.adj i j = true ∨ D.adj j i = true)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if blk i = blk j then 0 else 1 / 2
    ParabolicEnvelopeHoldsGen E (D.adjMat - D.adjMat.transpose) w :=
  (weakOrder_isotone_pe blk (D.adjMat - D.adjMat.transpose)
    (fun i j => by simp only [Matrix.sub_apply, Matrix.transpose_apply]; ring)
    (fun i j hlt => by
      have hij := hord i j hlt
      simp [OrientedDigraph.adjMat, hij, D.antisymm i j hij])
    w hw_nn).2

/-- **Theorem `S2-1(2)` (4-Line Star Skew-Minimax Theorem):**
    Full Shifted Pinball `PE` AND full `PE` hold unconditionally on ALL Star Posets
    `{r} ⊔ B` (`r ≻ v` for all `v ∈ B`) with ANY (arbitrarily unbounded!) skew matrix `U`
    on `B`! (Zero ODE, zero minimax needed — greedy threshold fill!) -/
theorem star_skew_minimax_pe {n : ℕ} (r : Fin n) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU_skew : ∀ i j, U i j = -U j i)
    (hU_top : ∀ v : Fin n, v ≠ r → U r v = 1)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = j then 0 else if i = r ∨ j = r then 1 / 2 else 0
    ShiftedPinballPE E U w ∧ ParabolicEnvelopeHoldsGen E U w := by
  intro E
  have hSP : ∀ (V : Matrix (Fin n) (Fin n) ℝ) (sgn : ℝ),
      (∀ i j, V i j = -V j i) → (sgn = 1 ∨ sgn = -1) →
      (∀ v : Fin n, v ≠ r → V r v = sgn) → ShiftedPinballPE E V w := by
    intro V sgn hV_sk hsgn hV_top
    rcases hsgn with rfl | rfl
    · -- Forward star (`r ≻ B`): greedy fill by `(V w_B)_v`!
      intro θ hθ0 hθ2 s
      have hs_ge1 : 1 ≤ s := by dsimp only [s]; rw [le_div_iff₀ (by linarith)]; linarith
      have hcoef : 0 < 1 - θ / 2 := by linarith
      have h1s_eq : (1 - θ / 2) * s = 1 + θ / 2 := by
        dsimp only [s]
        have hne : 2 - θ ≠ 0 := by linarith
        field_simp [hne]
      let B : Finset (Fin n) := Finset.univ.erase r
      let WB : ℝ := ∑ v ∈ B, w v
      have hWB_nn : 0 ≤ WB := Finset.sum_nonneg fun v _ => hw_nn v
      have hval_eval : ∀ m : Fin n → ℝ,
          -(∑ i : Fin n, m i * ((V + θ • E).mulVec w) i) - (1 - θ / 2) * (∑ i : Fin n, w i * (E.mulVec w) i) =
          (1 - θ / 2) * ((∑ v ∈ B, m v) * w r - s * m r * WB - w r * WB) -
            ∑ v ∈ B, m v * (∑ u ∈ B, V v u * w u) := fun m => by
        have hEV : ∀ i : Fin n, ((V + θ • E).mulVec w) i =
            if i = r then (1 + θ / 2) * WB
            else -(1 - θ / 2) * w r + ∑ u ∈ B, V i u * w u := fun i => by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
          by_cases hir : i = r
          · rw [hir]; simp only [↓reduceIte]
            rw [← Finset.add_sum_erase Finset.univ (fun x => V r x * w x) (Finset.mem_univ r),
                ← Finset.add_sum_erase Finset.univ (fun x => E r x * w x) (Finset.mem_univ r)]
            have hVrr : V r r = 0 := by linarith [hV_sk r r]
            have hErr : E r r = 0 := by simp [E]
            have h1 : ∑ x ∈ B, V r x * w x = WB :=
              Finset.sum_congr rfl fun x hx => by rw [hV_top x (Finset.mem_erase.mp hx).1, one_mul]
            have h2 : ∑ x ∈ B, E r x * w x = (1 / 2 : ℝ) * WB := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx => by
                have hxne : x ≠ r := (Finset.mem_erase.mp hx).1
                simp [E, hxne.symm]
            rw [hVrr, hErr, zero_mul, zero_add, zero_add, h1, h2]; ring
          · simp only [hir, ↓reduceIte]
            rw [← Finset.add_sum_erase Finset.univ (fun x => V i x * w x) (Finset.mem_univ r),
                ← Finset.add_sum_erase Finset.univ (fun x => E i x * w x) (Finset.mem_univ r)]
            have hVir : V i r = -1 := by rw [hV_sk i r, hV_top i hir]
            have hEir : E i r = 1 / 2 := by simp [E, hir]
            have h1 : ∑ x ∈ B, E i x * w x = 0 := Finset.sum_eq_zero fun x hx => by
              have hxne : x ≠ r := (Finset.mem_erase.mp hx).1
              simp [E, hir, hxne]
            rw [hVir, hEir, h1, add_zero]; ring
        have hwE : ∑ i : Fin n, w i * (E.mulVec w) i = w r * WB := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
          have hr : (E.mulVec w) r = (1 / 2 : ℝ) * WB := by
            simp only [Matrix.mulVec, dotProduct]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
            have hErr : E r r = 0 := by simp [E]
            rw [hErr, zero_mul, zero_add, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x hx => by
              have hxne : x ≠ r := (Finset.mem_erase.mp hx).1
              simp [E, hxne.symm]
          have hb : ∑ i ∈ B, w i * (E.mulVec w) i = (1 / 2 : ℝ) * w r * WB := by
            calc _ = ∑ i ∈ B, w i * ((1 / 2 : ℝ) * w r) :=
                    Finset.sum_congr rfl fun i hi => by
                      congr 1; simp only [Matrix.mulVec, dotProduct]
                      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
                      have hi_ne : i ≠ r := (Finset.mem_erase.mp hi).1
                      have h0 : ∑ x ∈ B, E i x * w x = 0 := Finset.sum_eq_zero fun x hx => by
                        simp [E, hi_ne, (Finset.mem_erase.mp hx).1]
                      rw [h0, add_zero]; simp [E, hi_ne]
              _ = _ := by rw [← Finset.sum_mul]; ring
          rw [hr, hb]; ring
        rw [hwE, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        simp_rw [hEV]
        simp only [↓reduceIte]
        have hrest : ∑ i ∈ B, m i * (if i = r then (1 + θ / 2) * WB else -(1 - θ / 2) * w r + ∑ u ∈ B, V i u * w u) =
            -(1 - θ / 2) * w r * (∑ i ∈ B, m i) + ∑ i ∈ B, m i * ∑ u ∈ B, V i u * w u := by
          calc _ = ∑ i ∈ B, (-(1 - θ / 2) * w r * m i + m i * ∑ u ∈ B, V i u * w u) :=
                  Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]; ring
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hrest, ← h1s_eq]; ring
      by_cases hcase : s * WB ≤ w r
      · -- Case 1: `m_B = (1 + s) w_B`, `m_r = w_r - s W_B`.
        let m : Fin n → ℝ := fun i => if i = r then w r - s * WB else (1 + s) * w i
        refine ⟨m, fun i => by
            dsimp only [m]; split_ifs with h
            · rw [h]
              exact ⟨by linarith, by
                have h1 : 0 ≤ s * WB := mul_nonneg (by linarith) hWB_nn
                have h2 : 0 ≤ s * w r := mul_nonneg (by linarith) (hw_nn r)
                linarith⟩
            · exact ⟨mul_nonneg (by linarith) (hw_nn i), le_rfl⟩, ?_, ?_⟩
        · rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ r),
              ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ r)]
          have hmb : ∑ i ∈ B, m i = (1 + s) * WB := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by simp [m, (Finset.mem_erase.mp hi).1]
          have hmr : m r = w r - s * WB := by simp [m]
          change m r + ∑ i ∈ B, m i = w r + WB
          rw [hmr, hmb]; ring
        · have hmb : ∑ i ∈ B, m i = (1 + s) * WB := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by simp [m, (Finset.mem_erase.mp hi).1]
          have hsk : ∑ v ∈ B, m v * ∑ u ∈ B, V v u * w u = 0 := by
            have h1 : ∑ v ∈ B, m v * ∑ u ∈ B, V v u * w u =
                (1 + s) * ∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
              simp only [m, (Finset.mem_erase.mp hv).1, ↓reduceIte, Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by ring
            have h0 : ∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u = 0 := by
              have hsw : ∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u = -(∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u) := by
                calc ∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u
                    = ∑ u ∈ B, ∑ v ∈ B, w v * V v u * w u := Finset.sum_comm
                  _ = ∑ u ∈ B, ∑ v ∈ B, -(w u * V u v * w v) :=
                        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hV_sk u v]; ring
                  _ = -(∑ u ∈ B, ∑ v ∈ B, w u * V u v * w v) := by simp_rw [Finset.sum_neg_distrib]
              linarith
            rw [h1, h0, mul_zero]
          have hv := hval_eval m
          rw [hmb, hsk, show m r = w r - s * WB by simp [m]] at hv
          have hQ : (1 + s) * WB * w r - s * (w r - s * WB) * WB - w r * WB = s ^ 2 * WB ^ 2 := by ring
          nlinarith [sq_nonneg (s * WB)]
      · -- Case 2: `w_r < s W_B`, set `m_r = 0`, greedy threshold fill `x_v ∈ [0, s w_v]`!
        push Not at hcase
        have hWB_pos : 0 < WB := by nlinarith [hw_nn r]
        let g : Fin n → ℝ := fun v => ∑ u ∈ B, V v u * w u
        have hgw0 : ∑ v ∈ B, w v * g v = 0 := by
          have hsw : ∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u = -(∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u) := by
            calc ∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u
                = ∑ u ∈ B, ∑ v ∈ B, w v * V v u * w u := Finset.sum_comm
              _ = ∑ u ∈ B, ∑ v ∈ B, -(w u * V u v * w v) :=
                    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hV_sk u v]; ring
              _ = -(∑ u ∈ B, ∑ v ∈ B, w u * V u v * w v) := by simp_rw [Finset.sum_neg_distrib]
          have heq : ∑ v ∈ B, w v * g v = ∑ v ∈ B, ∑ u ∈ B, w v * V v u * w u :=
            Finset.sum_congr rfl fun v _ => by simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
          linarith
        by_cases hwr0 : w r = 0
        · refine ⟨w, fun i => ⟨hw_nn i, by nlinarith [hw_nn i]⟩, rfl, ?_⟩
          have hv := hval_eval w
          have hsum_w : ∑ v ∈ B, w v = WB := rfl
          rw [hsum_w, hwr0, show ∑ v ∈ B, w v * g v = 0 from hgw0] at hv
          simp only [mul_zero, zero_mul, sub_zero] at hv
          linarith
        have hwr_pos : 0 < w r := lt_of_le_of_ne (hw_nn r) (Ne.symm hwr0)
        let cands : Finset (Fin n) := B.filter fun v => w r ≤ ∑ u ∈ B.filter (fun u => g u ≤ g v), s * w u
        have hcands_ne : cands.Nonempty := by
          obtain ⟨vm, hvm, hmax⟩ := B.exists_max_image g (by
            by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [WB, he] at hWB_pos)
          refine ⟨vm, Finset.mem_filter.mpr ⟨hvm, ?_⟩⟩
          have hall : B.filter (fun u => g u ≤ g vm) = B := Finset.filter_true_of_mem fun u hu => hmax u hu
          rw [hall, ← Finset.mul_sum]; exact hcase.le
        obtain ⟨vt, hvt_mem, hvt_min⟩ := cands.exists_min_image g hcands_ne
        let t : ℝ := g vt
        let Lset := B.filter fun v => g v < t
        let Eset := B.filter fun v => g v = t
        have hL_lt : ∑ u ∈ Lset, s * w u < w r := by
          by_contra hge; push Not at hge
          obtain ⟨vL, hvL_mem, hvL_max⟩ : ∃ vL ∈ Lset, ∀ u ∈ Lset, g u ≤ g vL := by
            by_cases he : Lset.Nonempty
            · exact Lset.exists_max_image g he
            · rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at hge; linarith
          have hsub : Lset ⊆ B.filter (fun u => g u ≤ g vL) := fun u hu =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hvL_max u hu⟩
          have hvL_c : vL ∈ cands := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvL_mem).1,
            hge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => mul_nonneg (by linarith) (hw_nn u))⟩
          have hle := hvt_min vL hvL_c
          have hlt := (Finset.mem_filter.mp hvL_mem).2
          linarith
        have hLE_ge : w r ≤ (∑ u ∈ Lset, s * w u) + (∑ u ∈ Eset, s * w u) := by
          have hd : Disjoint Lset Eset := Finset.disjoint_left.mpr fun u h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          have hu : Lset ∪ Eset = B.filter (fun u => g u ≤ t) := by
            ext u; simp only [Lset, Eset, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim (fun ⟨hB, hl⟩ => ⟨hB, hl.le⟩) (fun ⟨hB, he⟩ => ⟨hB, he.le⟩),
              fun ⟨hB, hle⟩ => (lt_or_eq_of_le hle).elim (fun hl => Or.inl ⟨hB, hl⟩) (fun he => Or.inr ⟨hB, he⟩)⟩
          rw [← Finset.sum_union hd, hu]
          exact (Finset.mem_filter.mp hvt_mem).2
        have hE_pos : 0 < ∑ u ∈ Eset, s * w u := by linarith
        let lam : ℝ := (w r - ∑ u ∈ Lset, s * w u) / (∑ u ∈ Eset, s * w u)
        have hlam01 : 0 ≤ lam ∧ lam ≤ 1 :=
          ⟨div_nonneg (by linarith) hE_pos.le, (div_le_one hE_pos).mpr (by linarith)⟩
        let x : Fin n → ℝ := fun v => if g v < t then s * w v else if g v = t then lam * (s * w v) else 0
        have hx_sum : ∑ v ∈ B, x v = w r := by
          let Gset := B.filter fun v => t < g v
          have hd1 : Disjoint Lset Eset := Finset.disjoint_left.mpr fun u h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          have hd2 : Disjoint (Lset ∪ Eset) Gset := Finset.disjoint_left.mpr fun u h1 h2 => by
            rcases Finset.mem_union.mp h1 with h | h <;> linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp h2).2]
          have hu : (Lset ∪ Eset) ∪ Gset = B := by
            ext u; simp only [Lset, Eset, Gset, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
            · intro hB; rcases lt_trichotomy (g u) t with h1 | h2 | h3
              · exact Or.inl (Or.inl ⟨hB, h1⟩)
              · exact Or.inl (Or.inr ⟨hB, h2⟩)
              · exact Or.inr ⟨hB, h3⟩
          rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
          have h1 : ∑ v ∈ Lset, x v = ∑ v ∈ Lset, s * w v :=
            Finset.sum_congr rfl fun v hv => by simp [x, (Finset.mem_filter.mp hv).2]
          have h2 : ∑ v ∈ Eset, x v = lam * ∑ v ∈ Eset, s * w v := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v hv => by
              have he := (Finset.mem_filter.mp hv).2; simp [x, he]
          have h3 : ∑ v ∈ Gset, x v = 0 := Finset.sum_eq_zero fun v hv => by
            have hg := (Finset.mem_filter.mp hv).2; simp [x, not_lt.mpr hg.le, hg.ne']
          rw [h1, h2, h3, add_zero]; dsimp only [lam]; rw [div_mul_cancel₀ _ hE_pos.ne']; ring
        have hxg_le : ∑ v ∈ B, x v * g v ≤ 0 := by
          have hpt : ∀ v ∈ B, (x v - (w r / WB) * w v) * (g v - t) ≤ 0 := fun v _ => by
            have hrat_bd : 0 ≤ w r / WB ∧ w r / WB ≤ s :=
              ⟨div_nonneg (hw_nn r) hWB_pos.le, (div_le_iff₀ hWB_pos).mpr hcase.le⟩
            dsimp only [x]
            rcases lt_trichotomy (g v) t with h1 | h2 | h3
            · rw [ite_eq_left h1]
              exact mul_nonpos_of_nonneg_of_nonpos
                (by have := mul_le_mul_of_nonneg_right hrat_bd.2 (hw_nn v); linarith) (by linarith)
            · rw [h2, sub_self, mul_zero]
            · rw [ite_eq_right (not_lt.mpr h3.le), ite_eq_right h3.ne']
              exact mul_nonpos_of_nonpos_of_nonneg
                (by have := mul_nonneg hrat_bd.1 (hw_nn v); linarith) (by linarith)
          have hsum := Finset.sum_nonpos hpt
          have hexp : ∑ v ∈ B, (x v - (w r / WB) * w v) * (g v - t) =
              (∑ v ∈ B, x v * g v) - (w r / WB) * (∑ v ∈ B, w v * g v) - t * ((∑ v ∈ B, x v) - w r) := by
            have h1 : ∀ v, (x v - (w r / WB) * w v) * (g v - t) =
                x v * g v - (w r / WB) * (w v * g v) - t * x v + t * (w r / WB) * w v := fun v => by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            change _ - _ - _ + t * (w r / WB) * WB = _
            rw [mul_assoc t, div_mul_cancel₀ _ hWB_pos.ne']; ring
          rw [hexp, hgw0, hx_sum] at hsum; linarith
        let m : Fin n → ℝ := fun i => if i = r then 0 else w i + x i
        refine ⟨m, fun i => by
            dsimp only [m]; split_ifs with h
            · rw [h]; exact ⟨le_rfl, mul_nonneg (by linarith) (hw_nn r)⟩
            · dsimp only [x]; split_ifs
              · exact ⟨by nlinarith [hw_nn i], by linarith⟩
              · have hsw_nn : 0 ≤ s * w i := mul_nonneg (by linarith) (hw_nn i)
                exact ⟨by linarith [hw_nn i, mul_nonneg hlam01.1 hsw_nn],
                  by linarith [mul_le_mul_of_nonneg_right hlam01.2 hsw_nn]⟩
              · exact ⟨by linarith [hw_nn i], by nlinarith [hw_nn i]⟩, ?_, ?_⟩
        · rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ r),
              ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ r)]
          have hmb : ∑ i ∈ B, m i = WB + w r := by
            rw [← hx_sum, show WB = ∑ i ∈ B, w i from rfl, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i hi => by simp [m, (Finset.mem_erase.mp hi).1]
          have hmr : m r = 0 := by simp [m]
          change m r + ∑ i ∈ B, m i = w r + WB
          rw [hmr, hmb]; ring
        · have hmb : ∑ i ∈ B, m i = WB + w r := by
            rw [← hx_sum, show WB = ∑ i ∈ B, w i from rfl, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i hi => by simp [m, (Finset.mem_erase.mp hi).1]
          have hmg : ∑ v ∈ B, m v * g v = ∑ v ∈ B, x v * g v := by
            calc _ = ∑ v ∈ B, (w v * g v + x v * g v) :=
                    Finset.sum_congr rfl fun v hv => by simp [m, (Finset.mem_erase.mp hv).1]; ring
              _ = _ := by rw [Finset.sum_add_distrib, hgw0, zero_add]
          have hv := hval_eval m
          rw [hmb, show m r = 0 by simp [m]] at hv
          change _ - _ = _ - ∑ v ∈ B, m v * g v at hv
          rw [hmg] at hv
          nlinarith [sq_nonneg (w r)]
    · -- Reverse star (`B ≻ r`): weak order `blk = 0` on `B`, `blk = 1` on `{r}`!
      let blk : Fin n → Fin 2 := fun i => if i = r then 1 else 0
      have hE_eq : (Matrix.of fun i j => if blk i = blk j then (0 : ℝ) else 1 / 2) = E := by
        ext i j; simp only [E, blk, Matrix.of_apply]
        by_cases hi : i = r <;> by_cases hj : j = r <;> simp [hi, hj, Ne.symm]
      rw [← hE_eq]
      exact weakOrder_shiftedPinball blk V hV_sk
        (fun i j hlt => by
          have hi : i ≠ r := fun h => by subst h; simp only [blk, ↓reduceIte] at hlt; omega
          have hj : j = r := by by_contra h; simp only [blk, hi, h, ↓reduceIte] at hlt; omega
          rw [hj, hV_sk i r, hV_top i hi]; ring) w hw_nn
  have hpos := hSP U 1 hU_skew (Or.inl rfl) hU_top
  have hneg := hSP (-U) (-1) (fun i j => by simp [hU_skew i j]) (Or.inr rfl)
    (fun v hv => by simp [hU_top v hv])
  exact ⟨hpos, shiftedPinballPE_implies_pe E U w hw_nn hU_skew hpos hneg⟩

/-- **Theorem `S2-1(4)` (2-Line `θ = 2` Endpoint Closure on ALL Unbounded Isotone Posets):**
    At `c = 1/2` (`θ = 2`), for ANY finite poset `P` (`P.IsTransitive`), ANY skew-symmetric
    matrix `U` agreeing with `P` on comparable pairs and isotone (`P.adj z b → ∀ v, U v z ≤ U v b`),
    there exists `α ∈ Δ_n` (supported on `min(P)`) satisfying `αᵀ (E + (1/2) U) ≤ 0`! -/
theorem theta_two_endpoint_pe {n : ℕ} (hn : 0 < n) (P : OrientedDigraph n)
    (htr : P.IsTransitive)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU_skew : ∀ i j, U i j = -U j i)
    (hU_poset : ∀ i j, P.adj i j = true → U i j = 1)
    (hU_iso : ∀ z b : Fin n, P.adj z b = true → ∀ v : Fin n, U v z ≤ U v b)
    (hacyc : P.IsAcyclic) :
    ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
      ∀ z : Fin n, ((P.symCoreMat + (1 / 2 : ℝ) • U).transpose.mulVec α) z ≤ 0 := by
  let B : Finset (Fin n) := Finset.univ.filter fun v => ∀ u : Fin n, P.adj v u = false
  have hB_ne : B.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)), ∃ u ∈ Finset.univ, P.adj v u = true := fun v _ => by
      by_contra hno; push Not at hno
      have : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => Bool.eq_false_iff.mpr (hno u (Finset.mem_univ _))⟩
      simp [he] at this
    obtain ⟨t, ht1, _, v, hcyc⟩ := exists_cycle_of_min_outdeg_pos P Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hdeg
    exact hacyc t ht1 v hcyc
  -- Use `exists_dual_or_strict_primal` on `U` restricted to `B`!
  let eB : Fin B.card ≃ ↥B := (Fintype.equivFinOfCardEq (by simp)).symm
  let UB : Matrix (Fin B.card) (Fin B.card) ℝ := Matrix.of fun i j => U (eB i).val (eB j).val
  have hdual_B : ∃ αB : Fin B.card → ℝ, (∀ i, 0 ≤ αB i) ∧ (∑ i, αB i = 1) ∧
      ∀ j : Fin B.card, (UB.transpose.mulVec αB) j ≤ 0 := by
    rcases exists_dual_or_strict_primal hB_ne.card_pos UB with hd | ⟨x, hx_nn, hx_sum, hx_pos⟩
    · exact hd
    · exfalso
      have h0 : ∑ i : Fin B.card, x i * (UB.mulVec x) i = 0 := by
        have hsw : ∑ i : Fin B.card, ∑ j : Fin B.card, x i * UB i j * x j =
            -(∑ i : Fin B.card, ∑ j : Fin B.card, x i * UB i j * x j) := by
          calc ∑ i, ∑ j, x i * UB i j * x j
              = ∑ j, ∑ i, x i * UB i j * x j := Finset.sum_comm
            _ = ∑ j, ∑ i, -(x j * UB j i * x i) :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by simp only [UB, Matrix.of_apply]; rw [hU_skew]; ring
            _ = -(∑ j, ∑ i, x j * UB j i * x i) := by simp_rw [Finset.sum_neg_distrib]
        have heq : ∑ i, x i * (UB.mulVec x) i = ∑ i, ∑ j, x i * UB i j * x j :=
          Finset.sum_congr rfl fun i _ => by simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        linarith
      obtain ⟨i0, hi0⟩ : ∃ i0, 0 < x i0 := by
        by_contra h; push Not at h
        linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h i) (hx_nn i)]
      have hpos_s : 0 < ∑ i, x i * (UB.mulVec x) i :=
        Finset.sum_pos' (fun i _ => mul_nonneg (hx_nn i) (hx_pos i).le) ⟨i0, Finset.mem_univ _, mul_pos hi0 (hx_pos i0)⟩
      linarith
  obtain ⟨αB, hαB_nn, hαB_sum, hαB_le⟩ := hdual_B
  let α : Fin n → ℝ := fun v => if hv : v ∈ B then αB (eB.symm ⟨v, hv⟩) else 0
  have hα_nn : ∀ v, 0 ≤ α v := fun v => by dsimp only [α]; split_ifs with hv <;> [exact hαB_nn _; exact le_rfl]
  have hα_sum : ∑ v : Fin n, α v = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun v _ hv => by simp [α, hv]),
      ← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
    simpa [α] using hαB_sum
  refine ⟨α, hα_nn, hα_sum, fun z => ?_⟩
  -- For `v ∈ B`, `(E + (1/2) U)_{v, z} = 0` if `P.adj z v`, and `(1/2) U_{v, z}` otherwise!
  let S : Finset (Fin n) := B.filter fun v => P.adj z v = true
  have hsum_eq : ((P.symCoreMat + (1 / 2 : ℝ) • U).transpose.mulVec α) z =
      (1 / 2 : ℝ) * ∑ v ∈ B \ S, α v * U v z := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun v _ hv => by simp [α, hv])]
    rw [← Finset.sum_subset (Finset.sdiff_subset : B \ S ⊆ B) (fun v hvB hvnot => by
      have hzv : P.adj z v = true := by
        by_contra hf; exact hvnot (Finset.mem_sdiff.mpr ⟨hvB, fun hS => hf (Finset.mem_filter.mp hS).2⟩)
      have hno_out : ∀ u, P.adj v u = false := (Finset.mem_filter.mp hvB).2
      have hE_val : P.symCoreMat v z = (1 / 2 : ℝ) := by
        simp only [OrientedDigraph.symCoreMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.transpose_apply, smul_eq_mul, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat, Matrix.of_apply]
        have hcb0 : P.cumBall 2 v z = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t, h1, _, hw⟩ := (P.cumBall_eq_true_iff 2 _ _).mp h
          cases t with | zero => omega | succ _ => obtain ⟨w, hw1, _⟩ := hw; rw [hno_out w] at hw1; cases hw1
        have hcb_ge : P.cumBall 2 z v = true := (P.cumBall_two_eq_true_iff z v).mpr (Or.inl hzv)
        simp only [hcb0, hno_out z, hcb_ge, hzv, Bool.false_eq_true, ↓reduceIte]; norm_num
      have hU_val : U v z = -1 := by rw [hU_skew, hU_poset z v hzv]
      rw [hE_val, hU_val]; ring)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hvB, hvnotS⟩ := Finset.mem_sdiff.mp hv
    have hno_out : ∀ u, P.adj v u = false := (Finset.mem_filter.mp hvB).2
    have hzf : P.adj z v = false := Bool.eq_false_iff.mpr fun hzv =>
      hvnotS (Finset.mem_filter.mpr ⟨hvB, hzv⟩)
    have hE_val : P.symCoreMat v z = 0 := by
      simp only [OrientedDigraph.symCoreMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.transpose_apply, smul_eq_mul, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat, Matrix.of_apply]
      have hcb0 : P.cumBall 2 v z = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨t, h1, _, hw⟩ := (P.cumBall_eq_true_iff 2 _ _).mp h
        cases t with | zero => omega | succ _ => obtain ⟨w, hw1, _⟩ := hw; rw [hno_out w] at hw1; cases hw1
      have hcb_ge : P.cumBall 2 z v = false := Bool.eq_false_iff.mpr fun h => by
        rcases (P.cumBall_two_eq_true_iff z v).mp h with h1 | ⟨w, hzw, y, hwy, hyb⟩
        · rw [hzf] at h1; cases h1
        · change y = v at hyb; subst y
          have h1 := htr z w v hzw hwy; rw [hzf] at h1; cases h1
      simp only [hcb0, hno_out z, hcb_ge, hzf, Bool.false_eq_true, ↓reduceIte]; norm_num
    rw [hE_val]; ring
  rw [hsum_eq]
  have hαB_eq : ∀ b ∈ B, ∑ v ∈ B, α v * U v b ≤ 0 := fun b hbB => by
    have h := hαB_le (eB.symm ⟨b, hbB⟩)
    rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eB]
    simpa [α, Matrix.mulVec, dotProduct, Matrix.transpose_apply, UB, mul_comm] using h
  have hle_zero : ∑ v ∈ B \ S, α v * U v z ≤ 0 := by
    by_cases hSe : S = ∅
    · -- `z` has no out-neighbor in `B`; since `P` is transitive and acyclic, `z ∈ B`!
      have hzB : z ∈ B := by
        let R : Finset (Fin n) := Finset.univ.filter fun y => Relation.ReflTransGen (fun a b => P.adj a b = true) z y
        have hRB_ne : (R ∩ B).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          have hdeg : ∀ v ∈ R, ∃ u ∈ R, P.adj v u = true := fun v hv => by
            have hnotB : v ∉ B := fun hb => by
              have : v ∈ R ∩ B := Finset.mem_inter.mpr ⟨hv, hb⟩; simp [he] at this
            have hex : ∃ u, P.adj v u = true := by
              by_contra hno; push Not at hno
              exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => Bool.eq_false_iff.mpr (hno u)⟩)
            obtain ⟨u, hvu⟩ := hex
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hv).2 hvu⟩, hvu⟩
          obtain ⟨t, ht1, _, x, hcyc⟩ := exists_cycle_of_min_outdeg_pos P R
            ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩ hdeg
          exact hacyc t ht1 x hcyc
        obtain ⟨b, hbRB⟩ := hRB_ne
        have hbB : b ∈ B := (Finset.mem_inter.mp hbRB).2
        have hrt := (Finset.mem_filter.mp (Finset.mem_inter.mp hbRB).1).2
        have htr_rt : ∀ x y, Relation.ReflTransGen (fun a b => P.adj a b = true) x y → x = y ∨ P.adj x y = true :=
          fun x y h => by
            induction h with
            | refl => exact Or.inl rfl
            | @tail a c _ hac ih =>
                rcases ih with rfl | hxa
                · exact Or.inr hac
                · exact Or.inr (htr x a c hxa hac)
        rcases htr_rt z b hrt with rfl | hzb
        · exact hbB
        · exfalso; have : b ∈ S := Finset.mem_filter.mpr ⟨hbB, hzb⟩; simp [hSe] at this
      rw [hSe, Finset.sdiff_empty]; exact hαB_eq z hzB
    · obtain ⟨b0, hb0S⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
      have hαS_nn : 0 ≤ ∑ b ∈ S, α b := Finset.sum_nonneg fun b _ => hα_nn b
      by_cases hαS0 : ∑ b ∈ S, α b = 0
      · have hzero : ∀ b ∈ S, α b = 0 := fun b hb =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hα_nn x)).mp hαS0 b hb
        have heq_B : ∑ v ∈ B \ S, α v * U v z = ∑ v ∈ B, α v * U v z :=
          Finset.sum_subset Finset.sdiff_subset fun v hvB hvnot => by
            have hvS : v ∈ S := by by_contra hns; exact hvnot (Finset.mem_sdiff.mpr ⟨hvB, hns⟩)
            rw [hzero v hvS, zero_mul]
        rw [heq_B]
        exact (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (hU_iso z b0 (Finset.mem_filter.mp hb0S).2 v) (hα_nn v)).trans
          (hαB_eq b0 (Finset.mem_filter.mp hb0S).1)
      · -- Average over `b ∈ S` weighted by `α b`!
        have hαS_pos : 0 < ∑ b ∈ S, α b := lt_of_le_of_ne hαS_nn (Ne.symm hαS0)
        have hskew_S : ∑ b ∈ S, ∑ v ∈ S, α b * (α v * U v b) = 0 := by
          have hsw : ∑ b ∈ S, ∑ v ∈ S, α b * (α v * U v b) = -(∑ b ∈ S, ∑ v ∈ S, α b * (α v * U v b)) := by
            calc ∑ b ∈ S, ∑ v ∈ S, α b * (α v * U v b)
                = ∑ v ∈ S, ∑ b ∈ S, α b * (α v * U v b) := Finset.sum_comm
              _ = ∑ v ∈ S, ∑ b ∈ S, -(α v * (α b * U b v)) :=
                    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => by rw [hU_skew v b]; ring
              _ = -(∑ v ∈ S, ∑ b ∈ S, α v * (α b * U b v)) := by simp_rw [Finset.sum_neg_distrib]
          linarith
        have hprod_le : (∑ b ∈ S, α b) * (∑ v ∈ B \ S, α v * U v z) ≤ 0 := by
          calc (∑ b ∈ S, α b) * (∑ v ∈ B \ S, α v * U v z)
              = ∑ b ∈ S, α b * (∑ v ∈ B \ S, α v * U v z) := Finset.sum_mul ..
            _ ≤ ∑ b ∈ S, α b * (∑ v ∈ B \ S, α v * U v b) :=
                  Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                      (hU_iso z b (Finset.mem_filter.mp hb).2 v) (hα_nn v)) (hα_nn b)
            _ = (∑ b ∈ S, α b * (∑ v ∈ B, α v * U v b)) - ∑ b ∈ S, ∑ v ∈ S, α b * (α v * U v b) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [← Finset.mul_sum, ← mul_sub]
                  congr 1
                  have hsub : S ⊆ B := Finset.filter_subset _ _
                  have hsp : ∑ v ∈ B \ S, α v * U v b + ∑ v ∈ S, α v * U v b = ∑ v ∈ B, α v * U v b :=
                    Finset.sum_sdiff hsub
                  linarith
            _ = ∑ b ∈ S, α b * (∑ v ∈ B, α v * U v b) := by rw [hskew_S, sub_zero]
            _ ≤ 0 := Finset.sum_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos
                  (hα_nn b) (hαB_eq b (Finset.mem_filter.mp hb).1)
        exact nonpos_of_mul_nonpos_right hprod_le hαS_pos
  linarith

/-- The 4-vertex directed path `P_4` (`0 → 1 → 2 → 3`). -/
def pathP4 : OrientedDigraph 4 where
  adj i j := decide (i.val + 1 = j.val)
  irrefl i := by simp
  antisymm i j h := by
    simp only [decide_eq_true_eq] at h
    simp only [decide_eq_false_iff_not]; omega

/-- **Theorem `S2-4` (10-Line Unconditional Full `PE` on ALL Weighted Directed Paths `P_4`):**
    Certified explicitly by monotone cuts `S_k = {0, ..., k - 1}` (`k ∈ {1, 2, 3}`)! -/
theorem weighted_P4_full_pe (w : Fin 4 → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds pathP4 w := by
  have hdir : ∀ (u : Fin 4 → ℝ), (∀ i, 0 ≤ u i) → ∀ c : ℝ, 1 / 2 < c →
      let s : ℝ := (2 * c + 1) / (2 * c - 1)
      ∑ i : Fin 4, u i * max ((pathP4.eLambdaMat c).mulVec u i) 0 ≤
        s ^ 2 * ∑ i : Fin 4, u i * max (-((pathP4.eLambdaMat c).mulVec u i)) 0 := by
    intro u hu_nn c hc s
    have hden : 0 < 2 * c - 1 := by linarith
    have hs_gt : 1 < s := by dsimp only [s]; rw [lt_div_iff₀ hden]; linarith
    have hs_pos : 0 < s := by linarith
    have hs1_pos : 0 < s - 1 := by linarith
    have hcoef_2c1 : 2 * c + 1 = s * (2 * c - 1) := by dsimp only [s]; field_simp [hden.ne']
    have hcoef_s1 : s - 1 = 2 / (2 * c - 1) := by dsimp only [s]; field_simp [hden.ne']; ring
    have hcb : ∀ i j : Fin 4, pathP4.cumBall 2 i j = decide (i.val + 1 = j.val ∨ i.val + 2 = j.val) := by
      intro i j; decide +revert
    -- Exact explicit formula for `(u ⊙ α)ᵀ (M(c) u)` for ANY `α : Fin 4 → ℝ`!
    have heval : ∀ (α : Fin 4 → ℝ),
        dotProduct (fun i => u i * α i) ((pathP4.eLambdaMat c).mulVec u) =
          ((2 * c - 1) / 2) * (
            u 0 * u 1 * (α 0 * s - α 1) +
            u 1 * u 2 * (α 1 * s - α 2) +
            u 2 * u 3 * (α 2 * s - α 3) -
            (α 0 + α 2) / 2 * (s - 1) * (u 0 * u 2) -
            (α 1 + α 3) / 2 * (s - 1) * (u 1 * u 3)) := by
      intro α
      have hM : ∀ i j : Fin 4, pathP4.eLambdaMat c i j =
          ((2 * c + 1) * pathP4.adjMat i j - (2 * c - 1) * pathP4.adjMat j i -
            (pathP4.twoBallMat i j - pathP4.adjMat i j) -
            (pathP4.twoBallMat j i - pathP4.adjMat j i)) / 2 := fun i j => by
        rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]; ring
      have hcb_val : ∀ i j : Fin 4, pathP4.twoBallMat i j =
          if i.val + 1 = j.val ∨ i.val + 2 = j.val then (1 : ℝ) else 0 := fun i j => by
        simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
        rw [hcb i j]; simp only [decide_eq_true_eq]
      have hA_val : ∀ i j : Fin 4, pathP4.adjMat i j = if i.val + 1 = j.val then (1 : ℝ) else 0 := fun i j => by
        simp only [OrientedDigraph.adjMat, Matrix.of_apply, pathP4, decide_eq_true_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hM, hcb_val, hA_val]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
      norm_num
      have hdne : 2 * c - 1 ≠ 0 := hden.ne'
      dsimp only [s]; field_simp [hdne]; ring
    set w0 := u 0; set w1 := u 1; set w2 := u 2; set w3 := u 3
    have h0 := hu_nn 0; have h1 := hu_nn 1; have h2 := hu_nn 2; have h3 := hu_nn 3
    let F1 : ℝ := -s * w0 * w1 + s ^ 2 * w1 * w2 + s ^ 2 * w2 * w3 - (1 + s ^ 2) / 2 * w0 * w2 - s ^ 2 * w1 * w3
    let F2 : ℝ := w0 * w1 - s * w1 * w2 + s ^ 2 * w2 * w3 - (1 + s ^ 2) / 2 * (w0 * w2 + w1 * w3)
    let F3 : ℝ := w0 * w1 + w1 * w2 - s * w2 * w3 - w0 * w2 - (1 + s ^ 2) / 2 * w1 * w3
    -- Clean 4-branch proof directly returning `F1 ≤ 0 ∨ F2 ≤ 0 ∨ F3 ≤ 0`!
    have hcert' : F1 ≤ 0 ∨ F2 ≤ 0 ∨ F3 ≤ 0 := by
      by_cases hA : s * w2 ≤ w0
      · by_cases hA1 : s ^ 2 * w2 * w3 ≤ (1 + s ^ 2) / 2 * w0 * w2 + s ^ 2 * w1 * w3
        · left; dsimp only [F1]
          have hterm1 : s * w1 * (s * w2 - w0) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs_pos.le h1) (by linarith)
          linarith
        · right; right; push Not at hA1
          have hw2_pos : 0 < w2 := by
            by_contra hz; have hw20 : w2 = 0 := le_antisymm (not_lt.mp hz) h2
            simp only [hw20, mul_zero, zero_mul] at hA1
            have : 0 ≤ s ^ 2 * w1 * w3 := by positivity
            linarith
          have hw3_pos : 0 < w3 := by
            by_contra hz; have hw30 : w3 = 0 := le_antisymm (not_lt.mp hz) h3
            simp only [hw30, mul_zero, add_zero] at hA1
            have : 0 ≤ (1 + s ^ 2) / 2 * w0 * w2 := by positivity
            linarith
          have hw1_lt : w1 < w2 := by
            have hnn : 0 ≤ (1 + s ^ 2) / 2 * w0 * w2 := by positivity
            have hmul : s ^ 2 * w3 * w1 < s ^ 2 * w3 * w2 := by linarith only [hA1, hnn]
            exact lt_of_mul_lt_mul_left hmul (by positivity)
          have hw0_lt : (1 + s ^ 2) / 2 * w0 < s ^ 2 * w3 := by
            have hnn : 0 ≤ s ^ 2 * w1 * w3 := by positivity
            have hmul : w2 * ((1 + s ^ 2) / 2 * w0) < w2 * (s ^ 2 * w3) := by linarith only [hA1, hnn]
            exact lt_of_mul_lt_mul_left hmul hw2_pos.le
          have hw2_le : w2 ≤ s * w3 := by
            have h1' : (1 + s ^ 2) / 2 * (s * w2) ≤ (1 + s ^ 2) / 2 * w0 :=
              mul_le_mul_of_nonneg_left hA (by positivity)
            have h2' : s * ((1 + s ^ 2) / 2 * w2) < s * (s * w3) := by linarith only [h1', hw0_lt]
            have h3' : (1 + s ^ 2) / 2 * w2 < s * w3 := lt_of_mul_lt_mul_left h2' hs_pos.le
            have h4' : w2 ≤ (1 + s ^ 2) / 2 * w2 := by
              have hhalf : (1 : ℝ) ≤ (1 + s ^ 2) / 2 := by nlinarith only [hs_gt]
              nlinarith only [hhalf, h2]
            linarith only [h3', h4']
          dsimp only [F3]
          have ht1 : w0 * (w1 - w2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith only [hw1_lt])
          have ht2 : w2 * (w1 - s * w3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2 (by linarith only [hw1_lt, hw2_le])
          have ht3 : 0 ≤ (1 + s ^ 2) / 2 * w1 * w3 := by positivity
          linarith only [ht1, ht2, ht3]
      · push Not at hA
        by_cases hB1 : s ^ 2 * w2 * w3 ≤ (1 + s ^ 2) / 2 * (w0 * w2 + w1 * w3)
        · right; left; dsimp only [F2]
          have ht1 : w1 * (w0 - s * w2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (by linarith only [hA])
          linarith only [ht1, hB1]
        · push Not at hB1
          have hcoef_bd : 2 * s ^ 2 / (1 + s ^ 2) ≤ (1 + s ^ 2) / 2 := by
            have hp : 0 < 1 + s ^ 2 := by positivity
            rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2)]
            nlinarith only [sq_nonneg (s ^ 2 - 1)]
          have hw0_le : w0 ≤ (1 + s ^ 2) / 2 * w3 := by
            have h1' : (1 + s ^ 2) / 2 * w0 ≤ s ^ 2 * w3 := by
              by_cases hw20 : w2 = 0
              · simp only [hw20, mul_zero, zero_mul, zero_add] at hB1
                have : 0 ≤ (1 + s ^ 2) / 2 * (w1 * w3) := by positivity
                linarith
              · have hw2p : 0 < w2 := lt_of_le_of_ne h2 (Ne.symm hw20)
                have hnn : 0 ≤ (1 + s ^ 2) / 2 * w1 * w3 := by positivity
                have hmul : w2 * ((1 + s ^ 2) / 2 * w0) < w2 * (s ^ 2 * w3) := by linarith only [hB1, hnn]
                exact (lt_of_mul_lt_mul_left hmul hw2p.le).le
            have h2' : w0 ≤ (2 * s ^ 2 / (1 + s ^ 2)) * w3 := by
              have hp : 0 < 1 + s ^ 2 := by positivity
              rw [div_mul_eq_mul_div, le_div_iff₀ hp]; linarith only [h1']
            exact h2'.trans (mul_le_mul_of_nonneg_right hcoef_bd h3)
          by_cases hB1a : w1 ≤ w0 + s * w3
          · right; right; dsimp only [F3]
            have ht1 : w1 * (w0 - (1 + s ^ 2) / 2 * w3) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos h1 (by linarith only [hw0_le])
            have ht2 : w2 * (w1 - w0 - s * w3) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos h2 (by linarith only [hB1a])
            linarith only [ht1, ht2]
          · right; left; push Not at hB1a
            dsimp only [F2]
            have hcoeff_neg : w0 - s * w2 - (1 + s ^ 2) / 2 * w3 ≤ 0 := by
              have hp : 0 ≤ (1 + s ^ 2) / 2 * w3 := by positivity
              linarith only [hA, hp]
            have hsub_le : w1 * (w0 - s * w2 - (1 + s ^ 2) / 2 * w3) ≤
                (w0 + s * w3) * (w0 - s * w2 - (1 + s ^ 2) / 2 * w3) :=
              mul_le_mul_of_nonpos_right hB1a.le hcoeff_neg
            have ht1 : w0 * (w0 - s * w2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith only [hA])
            have ht2 : 0 ≤ (1 + s ^ 2) / 2 * w0 * w2 := by positivity
            have ht3 : 0 ≤ (s - 1) ^ 2 / 2 * w0 * w3 := by positivity
            have ht4 : 0 ≤ s * (1 + s ^ 2) / 2 * w3 ^ 2 := by positivity
            have hid : (w0 + s * w3) * (w0 - s * w2 - (1 + s ^ 2) / 2 * w3) + s ^ 2 * w2 * w3 -
                (1 + s ^ 2) / 2 * (w0 * w2) =
                w0 * (w0 - s * w2) - (1 + s ^ 2) / 2 * w0 * w2 - (s - 1) ^ 2 / 2 * w0 * w3 -
                  s * (1 + s ^ 2) / 2 * w3 ^ 2 := by ring
            linarith only [hsub_le, hid, ht1, ht2, ht3, ht4]
    refine ((cut_minimization_identity (pathP4.eLambdaMat c) hs_gt.le u hu_nn).2.2).mpr ?_
    have hfac : ((2 * c - 1) / 2) * (s - 1) = 1 := by
      have hdne : 2 * c - 1 ≠ 0 := hden.ne'
      rw [hcoef_s1]; field_simp [hdne]
    rcases hcert' with h1' | h2' | h3'
    · refine ⟨{0}, ?_⟩
      have he := heval (fun i => if i ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2)
      rw [he]
      have hsimp : u 0 * u 1 * ((if (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2)) +
          u 1 * u 2 * ((if (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (2 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2)) +
          u 2 * u 3 * ((if (2 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (3 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2)) -
          ((if (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2) +
            (if (2 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2)) / 2 * (s - 1) * (u 0 * u 2) -
          ((if (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2) +
            (if (3 : Fin 4) ∈ ({0} : Finset (Fin 4)) then 1 else s ^ 2)) / 2 * (s - 1) * (u 1 * u 3) =
          (s - 1) * F1 := by dsimp only [F1, w0, w1, w2, w3]; simp; ring
      rw [hsimp, ← mul_assoc, hfac, one_mul]; exact h1'
    · refine ⟨{0, 1}, ?_⟩
      have he := heval (fun i => if i ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2)
      rw [he]
      have hsimp : u 0 * u 1 * ((if (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2)) +
          u 1 * u 2 * ((if (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2)) +
          u 2 * u 3 * ((if (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (3 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2)) -
          ((if (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2) +
            (if (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2)) / 2 * (s - 1) * (u 0 * u 2) -
          ((if (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2) +
            (if (3 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) then 1 else s ^ 2)) / 2 * (s - 1) * (u 1 * u 3) =
          (s - 1) * F2 := by dsimp only [F2, w0, w1, w2, w3]; simp; ring
      rw [hsimp, ← mul_assoc, hfac, one_mul]; exact h2'
    · refine ⟨{0, 1, 2}, ?_⟩
      have he := heval (fun i => if i ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2)
      rw [he]
      have hsimp : u 0 * u 1 * ((if (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2)) +
          u 1 * u 2 * ((if (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2)) +
          u 2 * u 3 * ((if (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2) * s -
            (if (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2)) -
          ((if (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2) +
            (if (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2)) / 2 * (s - 1) * (u 0 * u 2) -
          ((if (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2) +
            (if (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) then 1 else s ^ 2)) / 2 * (s - 1) * (u 1 * u 3) =
          (s - 1) * F3 := by dsimp only [F3, w0, w1, w2, w3]; simp; ring
      rw [hsimp, ← mul_assoc, hfac, one_mul]; exact h3'
  -- Reverse direction: `pathP4.rev ≅ pathP4` via `Fin.rev`!
  have hrev_adj : ∀ i j : Fin 4, pathP4.rev.adj i j = pathP4.adj i.rev j.rev := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hrev_cb : ∀ i j : Fin 4, pathP4.rev.cumBall 2 i j = pathP4.cumBall 2 i.rev j.rev := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hrev_eq : ∀ c : ℝ, ∀ i : Fin 4,
      (pathP4.rev.eLambdaMat c).mulVec w i = (pathP4.eLambdaMat c).mulVec (fun j => w j.rev) i.rev := by
    intro c i
    simp only [Matrix.mulVec, dotProduct]
    refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have hent : pathP4.rev.eLambdaMat c i j.rev = pathP4.eLambdaMat c i.rev j := by
      rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat,
        pencilMat2D_apply, pencilMat2D_apply]
      simp only [OrientedDigraph.adjMat, OrientedDigraph.twoBallMat, Matrix.of_apply,
        hrev_adj, hrev_cb, Fin.rev_rev]
    rw [Fin.revPerm_apply, hent]
  have hPE_iff : ∀ (V : Fin 4 → ℝ), (∀ i, 0 ≤ V i) → (ParabolicEnvelopeHolds pathP4 V ↔
      ∀ c : ℝ, 1 / 2 < c →
        let s : ℝ := (2 * c + 1) / (2 * c - 1)
        (∑ i : Fin 4, V i * max ((pathP4.eLambdaMat c).mulVec V i) 0 ≤
          s ^ 2 * ∑ i : Fin 4, V i * max (-((pathP4.eLambdaMat c).mulVec V i)) 0) ∧
        (∑ i : Fin 4, V i * max ((pathP4.rev.eLambdaMat c).mulVec V i) 0 ≤
          s ^ 2 * ∑ i : Fin 4, V i * max (-((pathP4.rev.eLambdaMat c).mulVec V i)) 0)) := by
    intro V hV_nn
    have hrev_abs : ∀ θ : ℝ,
        ∑ i : Fin 4, |V i * ((pathP4.rev.adjMat - pathP4.rev.adjMat.transpose).mulVec V) i +
          θ * (V i * (pathP4.rev.symCoreMat.mulVec V) i)| =
        ∑ i : Fin 4, |V i * ((pathP4.adjMat - pathP4.adjMat.transpose).mulVec V) i +
          (-θ) * (V i * (pathP4.symCoreMat.mulVec V) i)| := fun θ =>
      Finset.sum_congr rfl fun i _ => by
        rw [rev_adj_skew_mulVec_eq, rev_symCoreMat_eq, ← abs_neg]; congr 1; ring
    constructor
    · intro hPE c hc
      have hc_pos : 0 < c := by linarith
      have hθ_pos : 0 < 1 / c := by positivity
      have hθ_lt : 1 / c < 2 := by rw [div_lt_iff₀ hc_pos]; linarith
      refine ⟨(parabolicEnvelope_pointwise_iff_clipping pathP4 V hV_nn hc).mp (hPE (1 / c) (by linarith) hθ_lt.le),
        (parabolicEnvelope_pointwise_iff_clipping pathP4.rev V hV_nn hc).mp ?_⟩
      rw [hrev_abs (1 / c)]; simp_rw [rev_symCoreMat_eq]
      simpa [neg_sq] using hPE (-(1 / c)) (by linarith) (by linarith)
    · intro hcl
      have hopen : ∀ θ : ℝ, -2 < θ → θ < 2 → θ ≠ 0 →
          (1 + θ ^ 2 / 4) * (∑ i, V i * (pathP4.symCoreMat.mulVec V) i) ≤
          ∑ i, |V i * ((pathP4.adjMat - pathP4.adjMat.transpose).mulVec V) i +
            θ * (V i * (pathP4.symCoreMat.mulVec V) i)| := fun θ hlo hhi hne => by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hc : 1 / 2 < -(1 / θ) := by
            rw [show -(1 / θ) = 1 / (-θ) by ring, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
          have h1 := (parabolicEnvelope_pointwise_iff_clipping pathP4.rev V hV_nn hc).mpr (hcl _ hc).2
          rw [hrev_abs] at h1; simp_rw [rev_symCoreMat_eq] at h1
          have hθ_eq : 1 / (-(1 / θ)) = -θ := by field_simp [hne]
          rw [hθ_eq, neg_neg, neg_sq] at h1; exact h1
        · have hc : 1 / 2 < 1 / θ := by rw [div_lt_div_iff₀ (by norm_num) hpos]; linarith
          have h1 := (parabolicEnvelope_pointwise_iff_clipping pathP4 V hV_nn hc).mpr (hcl _ hc).1
          have hθ_eq : 1 / (1 / θ) = θ := by field_simp [hne]
          rw [hθ_eq] at h1; exact h1
      have hcontL : Continuous fun θ : ℝ => (1 + θ ^ 2 / 4) * (∑ i, V i * (pathP4.symCoreMat.mulVec V) i) := by fun_prop
      have hcontR : Continuous fun θ : ℝ => ∑ i, |V i * ((pathP4.adjMat - pathP4.adjMat.transpose).mulVec V) i +
          θ * (V i * (pathP4.symCoreMat.mulVec V) i)| := by fun_prop
      intro θ hlo hhi
      by_cases h0 : θ = 0
      · subst h0
        have hseq : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
          (hcontR.continuousAt.tendsto.comp hseq)
          (Filter.Eventually.of_forall fun m => by
            have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
            exact hopen _ (by linarith) (by linarith) hp.ne')
      · by_cases h2 : θ = 2
        · subst h2
          have hseq : Filter.Tendsto (fun m : ℕ => (2 : ℝ) - 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 2) := by
            simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
          exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
            (hcontR.continuousAt.tendsto.comp hseq)
            (Filter.Eventually.of_forall fun m => by
              have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
              have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
              exact hopen _ (by linarith) (by linarith) (by linarith))
        · by_cases hm2 : θ = -2
          · subst hm2
            have hseq : Filter.Tendsto (fun m : ℕ => (-2 : ℝ) + 1 / ((m : ℝ) + 1)) Filter.atTop (nhds (-2)) := by
              simpa using (tendsto_const_nhds (x := (-2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
            exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
              (hcontR.continuousAt.tendsto.comp hseq)
              (Filter.Eventually.of_forall fun m => by
                have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
                exact hopen _ (by linarith) (by linarith) (by linarith))
          · exact hopen θ (lt_of_le_of_ne hlo (Ne.symm hm2)) (lt_of_le_of_ne hhi h2) h0
  exact (hPE_iff w hw_nn).mpr fun c hc => ⟨hdir w hw_nn c hc, by
    have h := hdir (fun j => w j.rev) (fun j => hw_nn j.rev) c hc
    have hL : ∑ i : Fin 4, w i * max ((pathP4.rev.eLambdaMat c).mulVec w i) 0 =
        ∑ i : Fin 4, w i.rev * max ((pathP4.eLambdaMat c).mulVec (fun j => w j.rev) i) 0 := by
      rw [← Equiv.sum_comp Fin.revPerm]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.revPerm_apply, hrev_eq c i.rev, Fin.rev_rev]
    have hR : ∑ i : Fin 4, w i * max (-((pathP4.rev.eLambdaMat c).mulVec w i)) 0 =
        ∑ i : Fin 4, w i.rev * max (-((pathP4.eLambdaMat c).mulVec (fun j => w j.rev) i)) 0 := by
      rw [← Equiv.sum_comp Fin.revPerm]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.revPerm_apply, hrev_eq c i.rev, Fin.rev_rev]
    rw [hL, hR]; exact h⟩

end DATG.Capstone
