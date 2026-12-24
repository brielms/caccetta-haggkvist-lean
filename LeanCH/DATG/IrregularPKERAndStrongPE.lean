/-
  LeanCH/DATG/IrregularPKERAndStrongPE.lean
  Stage `§5.20` (Cycle 3) Modular Leaf Module #2:
  - **Part 1 — Irregular & Beyond-Girth `PKER(Q, c)` (`Slot 3 Thms 3C-1, 3C-2, 3C-3`):**
    `deltaInLe2_qfree2_pker`, `deltaInLeQ_qfreeQ_deltaOut_ge_deltaIn`,
    `dInRegular_qfreeQ_pker_half`, `four_inRegular_qfree4_pker_ch4`,
    `nearInRegular_qfreeQ_pker`, `inDeg_3_4_qfree4_pker_ch4`,
    `irregular_boundedInDeg_spread_pker`, `irregular_boundedInDeg_boundary_pker`,
    `inDeg_1_3_qfree3_pker_ch3`, `inDeg_2_4_qfree4_pker_ch3`,
    `beyondGirth_inRegular_succ_pker`, `five_inRegular_qfree4_pker_ch4`,
    `beyondGirth_inRegular_le2Q_pker`, `beyondGirth_nearInRegular_pker`,
    and `inDeg_4_5_qfree4_pker_ch3`.
  - **Part 2 — Strong-Quadratic Sion Push-Down `S2-C1b++` on `Gen(⊕, ⊔, N[·])`
    (`Slot 3 Thms 3A-1(5) & 3A-2`):**
    `posetQuadQ`, `IsotoneSkewConeR`, `IsUpSet`, `posetSymE`, `posetSkewU`,
    `StrongQuadSionPE`, `strongQuadratic_universal_identity`,
    `strongQuadSionPE_implies_shiftedPinballPE`, `strongQuadSionPE_implies_full_PE`,
    `strongQuadSionPE_singleton`, `posetSeries`, `posetSeries_isTransitive`,
    `strongQuadSionPE_series`, `posetParallel`, `posetParallel_isTransitive`,
    `strongQuadSionPE_parallel`, `modSubst`, `modSubst_isTransitive`,
    `strongQuadSionPE_modular_subst`, `posetN`, `posetN_isTransitive`,
    `strongQuadSionPE_N_poset`, and `strongQuadSionPE_N_poset_rev`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.InRegularPKERAndIsotonePE

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.20B. Irregular & Beyond-Girth `PKER(Q, c)` and Strong-Quadratic
            Sion Push-Down `S2-C1b++` on `Gen(⊕, ⊔, N[·])`
    ========================================================================== -/

/-! ### Part 1 — Irregular & Beyond-Girth `PKER(Q, c)` (`Thms 3C-1, 3C-2, 3C-3`) -/

private lemma s21_eulerian_of_inDeg_le_outDeg {n : ℕ} (D : OrientedDigraph n)
    (hle : ∀ v : Fin n, (D.inNbrs v).card ≤ (D.outNbrs v).card) : D.IsEulerian := by
  have hsum : ∑ v : Fin n, (D.inNbrs v).card = ∑ v : Fin n, (D.outNbrs v).card := by
    simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]
    exact Finset.sum_comm
  exact fun v => ((Finset.sum_eq_sum_iff_of_le (fun u _ => hle u)).mp hsum v (Finset.mem_univ v)).symm

private lemma s21_pker_PK {n : ℕ} (D : OrientedDigraph n) {c : ℝ}
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) (v : Fin n) :
    ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) + ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) =
      (2 * c + 1) * ((D.outNbrs v).card : ℝ) - (2 * c - 1) * ((D.inNbrs v).card : ℝ) := by
  have hsubO : D.outNbrs v ⊆ D.kOutBall 2 v := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 v w).mpr ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
  have hsubI : D.inNbrs v ⊆ D.kInBall 2 v := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 u v).mpr ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp hu).2, rfl⟩⟩⟩
  have hO := Finset.card_sdiff_add_card_eq_card hsubO
  have hI := Finset.card_sdiff_add_card_eq_card hsubI
  have hOR : ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) + ((D.outNbrs v).card : ℝ) = ((D.kOutBall 2 v).card : ℝ) := by
    exact_mod_cast hO
  have hIR : ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) + ((D.inNbrs v).card : ℝ) = ((D.kInBall 2 v).card : ℝ) := by
    exact_mod_cast hI
  have hm := congrFun hM v
  rw [eLambdaMat_mulVec_ones, Pi.zero_apply] at hm
  linarith

private lemma s21_acyclic_s2p_ge {n Q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe Q) (v : Fin n)
    (hpos : 1 ≤ (D.outNbrs v).card) (hle : (D.outNbrs v).card ≤ Q) :
    ∃ w ∈ D.outNbrs v, (D.outNbrs w).card ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by
  have hsink : ∃ w ∈ D.outNbrs v, ∀ z ∈ D.outNbrs v, D.adj w z = false := by
    by_contra hno; push Not at hno
    obtain ⟨t, ht1, htle, x, hx⟩ := exists_cycle_of_min_outdeg_pos D (D.outNbrs v)
      (Finset.card_pos.mp (by omega))
      (fun w hw => let ⟨z, hz, ha⟩ := hno w hw; ⟨z, hz, Bool.eq_true_of_not_eq_false ha⟩)
    exact hfree ⟨t, ht1, htle.trans hle, x, hx⟩
  obtain ⟨w, hwO, hwsink⟩ := hsink
  refine ⟨w, hwO, Finset.card_le_card fun z hz => Finset.mem_sdiff.mpr ⟨?_, fun hzO => ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 v z).mpr
      ⟨2, by omega, le_rfl, ⟨w, (Finset.mem_filter.mp hwO).2, ⟨z, (Finset.mem_filter.mp hz).2, rfl⟩⟩⟩⟩
  · have := hwsink z hzO; rw [(Finset.mem_filter.mp hz).2] at this; cases this

private lemma s21_rev_kOutBall_eq {n k : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    D.rev.kOutBall k v = D.kInBall k v := by
  have hrev : ∀ (t : ℕ) (a b : Fin n), D.rev.hasWalk t a b ↔ D.hasWalk t b a := by
    intro t; induction t with
    | zero => intro a b; exact ⟨fun h => h.symm, fun h => h.symm⟩
    | succ t ih =>
        intro a b; constructor
        · rintro ⟨w, haw, hwb⟩; exact D.hasWalk_trans ((ih w b).mp hwb) ⟨a, haw, rfl⟩
        · intro hw
          have hlast : ∀ (s : ℕ) (x y : Fin n), D.hasWalk (s + 1) x y →
              ∃ z : Fin n, D.hasWalk s x z ∧ D.adj z y = true := by
            intro s; induction s with
            | zero => intro x y ⟨z, hxz, hzy⟩; change z = y at hzy; subst z; exact ⟨x, rfl, hxz⟩
            | succ s ihs => intro x y ⟨z, hxz, hzy⟩; obtain ⟨u, hzu, huy⟩ := ihs z y hzy; exact ⟨u, ⟨z, hxz, hzu⟩, huy⟩
          obtain ⟨z, hbz, hza⟩ := hlast t b a hw
          exact ⟨z, hza, (ih z b).mpr hbz⟩
  ext w; simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter,
    Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hrev t v w

private lemma s21_acyclic_s2m_ge {n Q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe Q) (v : Fin n)
    (hpos : 1 ≤ (D.inNbrs v).card) (hle : (D.inNbrs v).card ≤ Q) :
    ∃ u ∈ D.inNbrs v, (D.inNbrs u).card ≤ (D.kInBall 2 v \ D.inNbrs v).card := by
  have h := s21_acyclic_s2p_ge D.rev (D.rev_not_hasDirectedCycleLe hfree) v
    (by simpa [OrientedDigraph.rev_outNbrs] using hpos)
    (by simpa [OrientedDigraph.rev_outNbrs] using hle)
  simpa [OrientedDigraph.rev_outNbrs, s21_rev_kOutBall_eq] using h

private lemma s21_beyondGirth_s2p_ge {n Q : ℕ} (hQ : 1 ≤ Q) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe Q) (v : Fin n)
    (hpos : 1 ≤ (D.outNbrs v).card) (hle : (D.outNbrs v).card ≤ 2 * Q) :
    ∃ w ∈ D.outNbrs v, (D.outNbrs w).card - 1 ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by
  have hex : ∃ w ∈ D.outNbrs v, (D.outNbrs w ∩ D.outNbrs v).card ≤ 1 := by
    by_contra hall; push Not at hall
    let O := D.outNbrs v
    let eO : Fin O.card ≃ ↥O := (Fintype.equivFinOfCardEq (by simp)).symm
    let emb : Fin O.card → Fin n := fun a => (eO a).val
    let DO : OrientedDigraph O.card := inducedDigraph D emb
    have hDO_min : ∀ a : Fin O.card, 2 ≤ (DO.outNbrs a).card := fun a => by
      have hge := hall (emb a) (eO a).property
      refine (Nat.succ_le_of_lt hge).trans (Finset.card_le_card_of_injOn
        (fun y => if hy : y ∈ O then eO.symm ⟨y, hy⟩ else a)
        (fun y hy => by
          obtain ⟨hyO, hym⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hy)
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          dsimp only; split_ifs with h
          · change D.adj (emb a) (emb (eO.symm ⟨y, h⟩)) = true
            simpa [emb] using (Finset.mem_filter.mp hyO).2
          · exact absurd hym h)
        (fun y1 hy1 y2 hy2 heq => by
          have h1 := (Finset.mem_inter.mp (Finset.mem_coe.mp hy1)).2
          have h2 := (Finset.mem_inter.mp (Finset.mem_coe.mp hy2)).2
          dsimp only at heq
          by_cases ha : y1 ∈ O
          · by_cases hb : y2 ∈ O
            · rw [dite_eq_left ha, dite_eq_left hb] at heq
              exact congrArg Subtype.val (eO.symm.injective heq)
            · exact absurd h2 hb
          · exact absurd h1 ha))
    have ha0 : Fin O.card := ⟨0, by change 1 ≤ O.card at hpos; omega⟩
    have hDO_free : ¬DO.hasDirectedCycleLe Q := inducedDigraph_not_hasDirectedCycleLe D emb hfree
    have hball := deltaOutGe2_pointwise_kBall_ge_two_k Q hQ DO hDO_free hDO_min ha0
    have ha0_not : ha0 ∉ DO.kOutBall Q ha0 := DO.self_not_mem_kOutBall hDO_free ha0
    have hc := Finset.card_le_univ (insert ha0 (DO.kOutBall Q ha0))
    rw [Finset.card_insert_of_notMem ha0_not, Fintype.card_fin] at hc
    change O.card ≤ 2 * Q at hle
    omega
  obtain ⟨w, hwO, hcap⟩ := hex
  have hsub : D.outNbrs w \ D.outNbrs v ⊆ D.kOutBall 2 v \ D.outNbrs v := fun z hz => by
    obtain ⟨hzw, hzn⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 v z).mpr
      ⟨2, by omega, le_rfl, ⟨w, (Finset.mem_filter.mp hwO).2, ⟨z, (Finset.mem_filter.mp hzw).2, rfl⟩⟩⟩⟩, hzn⟩
  have hpart := Finset.card_sdiff_add_card_inter (D.outNbrs w) (D.outNbrs v)
  have hc := Finset.card_le_card hsub
  exact ⟨w, hwO, by omega⟩

private lemma s21_beyondGirth_s2m_ge {n Q : ℕ} (hQ : 1 ≤ Q) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe Q) (v : Fin n)
    (hpos : 1 ≤ (D.inNbrs v).card) (hle : (D.inNbrs v).card ≤ 2 * Q) :
    ∃ u ∈ D.inNbrs v, (D.inNbrs u).card - 1 ≤ (D.kInBall 2 v \ D.inNbrs v).card := by
  have h := s21_beyondGirth_s2p_ge hQ D.rev (D.rev_not_hasDirectedCycleLe hfree) v
    (by simpa [OrientedDigraph.rev_outNbrs] using hpos)
    (by simpa [OrientedDigraph.rev_outNbrs] using hle)
  simpa [OrientedDigraph.rev_outNbrs, s21_rev_kOutBall_eq] using h

/-- **`Theorem 3C-1` (All `Δ⁻(D) ≤ 2` `QFree(2)` Digraphs, Arbitrary Unbounded Out-Degrees, `∀ c > 1/2`):** -/
theorem deltaInLe2_qfree2_pker {n : ℕ} {c : ℝ} (hc : 1 / 2 < c)
    (D : OrientedDigraph n) (hmax : ∀ v : Fin n, (D.inNbrs v).card ≤ 2)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  have h2free : ¬D.hasDirectedCycleLe 2 := D.not_hasDirectedCycleLe_two
  have h0_imp : ∀ v : Fin n, (D.outNbrs v).card = 0 → (D.inNbrs v).card = 0 := fun v hv0 => by
    have hpk := s21_pker_PK D hM v
    rw [hv0, Nat.cast_zero, mul_zero, zero_sub] at hpk
    have hnn : (0 : ℝ) ≤ ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) + ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) := by positivity
    have hle : ((D.inNbrs v).card : ℝ) ≤ 0 := by nlinarith
    have : (D.inNbrs v).card = 0 := by
      have : ((D.inNbrs v).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      exact_mod_cast this
    exact this
  have hout_pos_of_in_pos : ∀ v : Fin n, 1 ≤ (D.inNbrs v).card → 1 ≤ (D.outNbrs v).card := fun v hv => by
    by_contra h0; have := h0_imp v (by omega); omega
  have hkey : ∀ v : Fin n, (D.outNbrs v).card = 1 → (D.inNbrs v).card = 2 →
      c = 1 ∧ (D.kInBall 2 v \ D.inNbrs v).card = 0 ∧
      ∃ w, D.outNbrs v = {w} ∧ (D.outNbrs w).card = 1 := fun v hv1 hv2 => by
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hv1
    have hvw : D.adj v w = true :=
      (Finset.mem_filter.mp (by rw [hw_eq]; exact Finset.mem_singleton_self w : w ∈ D.outNbrs v)).2
    have hw_in_pos : 1 ≤ (D.inNbrs w).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
    have hw_out_pos : 1 ≤ (D.outNbrs w).card := hout_pos_of_in_pos w hw_in_pos
    have hOw_sub : D.outNbrs w ⊆ D.kOutBall 2 v \ D.outNbrs v := fun z hz => by
      have hwz := (Finset.mem_filter.mp hz).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 v z).mpr ⟨2, by omega, le_rfl, ⟨w, hvw, ⟨z, hwz, rfl⟩⟩⟩⟩, ?_⟩
      rw [hw_eq, Finset.mem_singleton]; rintro rfl; rw [D.irrefl] at hwz; cases hwz
    have hs2p_ge : (D.outNbrs w).card ≤ (D.kOutBall 2 v \ D.outNbrs v).card := Finset.card_le_card hOw_sub
    have hpk := s21_pker_PK D hM v
    rw [hv1, hv2] at hpk; push_cast at hpk
    have hsum_eq : (D.kOutBall 2 v \ D.outNbrs v).card + (D.kInBall 2 v \ D.inNbrs v).card = 1 := by
      have hR : ((D.kOutBall 2 v \ D.outNbrs v).card + (D.kInBall 2 v \ D.inNbrs v).card : ℝ) < 2 := by
        linarith
      have hN : (D.kOutBall 2 v \ D.outNbrs v).card + (D.kInBall 2 v \ D.inNbrs v).card < 2 := by
        exact_mod_cast hR
      omega
    have hceq : c = 1 := by
      have h1 : (((D.kOutBall 2 v \ D.outNbrs v).card + (D.kInBall 2 v \ D.inNbrs v).card : ℕ) : ℝ) = 1 := by
        exact_mod_cast hsum_eq
      push_cast at h1; linarith
    exact ⟨hceq, by omega, w, hw_eq, by omega⟩
  refine s21_eulerian_of_inDeg_le_outDeg D fun v => ?_
  by_contra hlt; push Not at hlt
  have hmaxv := hmax v
  by_cases hv0 : (D.outNbrs v).card = 0
  · have := h0_imp v hv0; omega
  have hv1 : (D.outNbrs v).card = 1 := by omega
  have hv2 : (D.inNbrs v).card = 2 := by omega
  obtain ⟨hc1, _, w, hw_eq, hdw1⟩ := hkey v hv1 hv2
  have hvw : D.adj v w = true :=
      (Finset.mem_filter.mp (by rw [hw_eq]; exact Finset.mem_singleton_self w : w ∈ D.outNbrs v)).2
  have hw_in_pos : 1 ≤ (D.inNbrs w).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  have hmaxw := hmax w
  by_cases hw1 : (D.inNbrs w).card = 1
  · have hvm : v ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
    have hIw_eq : D.inNbrs w = {v} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hvm)
      (by rw [Finset.card_singleton, hw1])).symm
    have hIv_sub : D.inNbrs v ⊆ D.kInBall 2 w \ D.inNbrs w := fun u hu => by
      have huv := (Finset.mem_filter.mp hu).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 u w).mpr ⟨2, by omega, le_rfl, ⟨v, huv, ⟨w, hvw, rfl⟩⟩⟩⟩, ?_⟩
      rw [hIw_eq, Finset.mem_singleton]; rintro rfl; rw [D.irrefl] at huv; cases huv
    have hs2m_ge : 2 ≤ (D.kInBall 2 w \ D.inNbrs w).card :=
      calc 2 = (D.inNbrs v).card := hv2.symm
        _ ≤ (D.kInBall 2 w \ D.inNbrs w).card := Finset.card_le_card hIv_sub
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdw1
    have hwz : D.adj w z = true :=
      (Finset.mem_filter.mp (by rw [hz_eq]; exact Finset.mem_singleton_self z : z ∈ D.outNbrs w)).2
    have hdz_pos : 1 ≤ (D.outNbrs z).card := hout_pos_of_in_pos z
      (Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩⟩)
    have hOz_sub : D.outNbrs z ⊆ D.kOutBall 2 w \ D.outNbrs w := fun t ht => by
      have hzt := (Finset.mem_filter.mp ht).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 w t).mpr ⟨2, by omega, le_rfl, ⟨z, hwz, ⟨t, hzt, rfl⟩⟩⟩⟩, ?_⟩
      rw [hz_eq, Finset.mem_singleton]; rintro rfl; rw [D.irrefl] at hzt; cases hzt
    have hs2p_ge : 1 ≤ (D.kOutBall 2 w \ D.outNbrs w).card := hdz_pos.trans (Finset.card_le_card hOz_sub)
    have hpk := s21_pker_PK D hM w
    rw [hdw1, hw1, hc1] at hpk; push_cast at hpk
    have : (3 : ℝ) ≤ ((D.kOutBall 2 w \ D.outNbrs w).card : ℝ) + ((D.kInBall 2 w \ D.inNbrs w).card : ℝ) := by
      have h1 : (1 : ℝ) ≤ (D.kOutBall 2 w \ D.outNbrs w).card := by exact_mod_cast hs2p_ge
      have h2 : (2 : ℝ) ≤ (D.kInBall 2 w \ D.inNbrs w).card := by exact_mod_cast hs2m_ge
      linarith
    linarith
  · have hw2 : (D.inNbrs w).card = 2 := by omega
    obtain ⟨_, hsm0, _⟩ := hkey w hdw1 hw2
    have hBeq : D.kInBall 2 w = D.inNbrs w := by
      have hsub : D.inNbrs w ⊆ D.kInBall 2 w := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 u w).mpr ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hu).2, rfl⟩⟩⟩
      have hpart := Finset.card_sdiff_add_card_eq_card hsub
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hsub : insert v (D.inNbrs v) ⊆ D.inNbrs w := Finset.insert_subset
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩) fun u hu => by
        rw [← hBeq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 u w).mpr ⟨2, by omega, le_rfl, ⟨v, (Finset.mem_filter.mp hu).2, ⟨w, hvw, rfl⟩⟩⟩⟩
    have hv_not : v ∉ D.inNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not, hv2, hw2] at hc; omega

/-- **`Theorem 3C-2(1)` (Universal Out-Degree Floor `δ⁺ ≥ δ⁻` on `Δ⁻ ≤ Q` `QFree(Q)`, `∀ c ≥ 1/2`):** -/
theorem deltaInLeQ_qfreeQ_deltaOut_ge_deltaIn {n Q dmin : ℕ} (hQ : 2 ≤ Q) {c : ℝ} (hc : 1 / 2 ≤ c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe Q)
    (hdmin : ∀ v : Fin n, dmin ≤ (D.inNbrs v).card)
    (hmax : ∀ v : Fin n, (D.inNbrs v).card ≤ Q)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    ∀ v : Fin n, dmin ≤ (D.outNbrs v).card := by
  have _ := hQ
  by_cases hd0 : dmin = 0
  · subst hd0; intro v; exact Nat.zero_le _
  by_contra hall; push Not at hall
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := let ⟨v, _⟩ := hall; ⟨v, Finset.mem_univ v⟩
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image Finset.univ (fun u => (D.outNbrs u).card) hne
  let k := (D.outNbrs v).card
  have hk_lt : k < dmin := by obtain ⟨u, hu⟩ := hall; exact (hvmin u (Finset.mem_univ u)).trans_lt hu
  have hs2m : dmin ≤ (D.kInBall 2 v \ D.inNbrs v).card := by
    obtain ⟨u, _, hu⟩ := s21_acyclic_s2m_ge D hfree v (by have := hdmin v; omega) (hmax v)
    exact (hdmin u).trans hu
  have hs2p : k ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by
    by_cases hk0 : k = 0
    · omega
    · obtain ⟨w, _, hw⟩ := s21_acyclic_s2p_ge D hfree v (by omega)
        (by have := hdmin v; have := hmax v; omega)
      exact (hvmin w (Finset.mem_univ w)).trans hw
  have hpk := s21_pker_PK D hM v
  have h1 : (k : ℝ) + (dmin : ℝ) ≤ ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) + ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) := by
    have ha : (k : ℝ) ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by exact_mod_cast hs2p
    have hb : (dmin : ℝ) ≤ (D.kInBall 2 v \ D.inNbrs v).card := by exact_mod_cast hs2m
    linarith
  have hd_ge : (dmin : ℝ) ≤ ((D.inNbrs v).card : ℝ) := by exact_mod_cast hdmin v
  have hk_ltR : (k : ℝ) < (dmin : ℝ) := by exact_mod_cast hk_lt
  nlinarith

/-- **`Theorem 3C-2(2)` (ALL `d`-In-Regular `QFree(Q)` Digraphs, `d ≤ Q`, `∀ c ≥ 1/2`!):** -/
theorem dInRegular_qfreeQ_pker_half {n Q d : ℕ} (hQ : 2 ≤ Q) (hd : d ≤ Q) {c : ℝ} (hc : 1 / 2 ≤ c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe Q)
    (hreg : ∀ v : Fin n, (D.inNbrs v).card = d)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian :=
  s21_eulerian_of_inDeg_le_outDeg D fun v => by
    rw [hreg v]
    exact deltaInLeQ_qfreeQ_deltaOut_ge_deltaIn hQ hc D hfree
      (fun u => by rw [hreg u]) (fun u => by rw [hreg u]; exact hd) hM v

/-- **Corollary (`4`-In-Regular `QFree(4)` `PKER(4, c)` at ALL `c ≥ 1/2`, incl. `c = 1` & `c = 1/2`!):** -/
theorem four_inRegular_qfree4_pker_ch4 {n : ℕ} {c : ℝ} (hc : 1 / 2 ≤ c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (hreg : ∀ v : Fin n, (D.inNbrs v).card = 4)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian :=
  dInRegular_qfreeQ_pker_half (by omega) le_rfl hc D hfree hreg hM

/-- **`Theorem 3C-2(4a)` (General Irregular Spread Bound: `c > Δ⁻ - δ⁻ - 1/2`):** -/
theorem irregular_boundedInDeg_spread_pker {n Q dmin dmax : ℕ} (hQ : 2 ≤ Q)
    (hdmin1 : 1 ≤ dmin) (hdmaxQ : dmax ≤ Q) {c : ℝ} (hc : 1 / 2 ≤ c)
    (hcspread : (dmax : ℝ) - (dmin : ℝ) - 1 / 2 < c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe Q)
    (hlo : ∀ v : Fin n, dmin ≤ (D.inNbrs v).card)
    (hhi : ∀ v : Fin n, (D.inNbrs v).card ≤ dmax)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  have hout_ge : ∀ v : Fin n, dmin ≤ (D.outNbrs v).card :=
    deltaInLeQ_qfreeQ_deltaOut_ge_deltaIn hQ hc D hfree hlo (fun v => (hhi v).trans hdmaxQ) hM
  refine s21_eulerian_of_inDeg_le_outDeg D fun v => ?_
  by_contra hlt; push Not at hlt
  have hs2p : dmin ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by
    obtain ⟨w, _, hw⟩ := s21_acyclic_s2p_ge D hfree v (by have := hout_ge v; omega)
      (by have := hhi v; omega)
    exact (hout_ge w).trans hw
  have hs2m : dmin ≤ (D.kInBall 2 v \ D.inNbrs v).card := by
    obtain ⟨u, _, hu⟩ := s21_acyclic_s2m_ge D hfree v (by have := hlo v; omega)
      ((hhi v).trans hdmaxQ)
    exact (hlo u).trans hu
  have hpk := s21_pker_PK D hM v
  have h1 : 2 * (dmin : ℝ) ≤ ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) + ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) := by
    have ha : (dmin : ℝ) ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by exact_mod_cast hs2p
    have hb : (dmin : ℝ) ≤ (D.kInBall 2 v \ D.inNbrs v).card := by exact_mod_cast hs2m
    linarith
  have hvo : ((D.outNbrs v).card : ℝ) ≤ ((D.inNbrs v).card : ℝ) - 1 := by
    have : (D.outNbrs v).card + 1 ≤ (D.inNbrs v).card := hlt
    have : ((D.outNbrs v).card : ℝ) + 1 ≤ ((D.inNbrs v).card : ℝ) := by exact_mod_cast this
    linarith
  have hvi : ((D.inNbrs v).card : ℝ) ≤ (dmax : ℝ) := by exact_mod_cast hhi v
  nlinarith

/-- **`Theorem 3C-2(3)` (ALL Near-In-Regular `d⁻(v) ∈ {d - 1, d}` `QFree(Q)`, `2 ≤ d ≤ Q`, `∀ c > 1/2`):** -/
theorem nearInRegular_qfreeQ_pker {n Q d : ℕ} (hQ : 2 ≤ Q) (hd2 : 2 ≤ d) (hdQ : d ≤ Q)
    {c : ℝ} (hc : 1 / 2 < c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe Q)
    (hlo : ∀ v : Fin n, d - 1 ≤ (D.inNbrs v).card)
    (hhi : ∀ v : Fin n, (D.inNbrs v).card ≤ d)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian :=
  irregular_boundedInDeg_spread_pker hQ (by omega) hdQ hc.le
    (by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; linarith) D hfree hlo hhi hM

/-- **Corollary (`d⁻ ∈ {3, 4}` `QFree(4)` `PKER(4, 1)`):** -/
theorem inDeg_3_4_qfree4_pker_ch4 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hlo : ∀ v : Fin n, 3 ≤ (D.inNbrs v).card)
    (hhi : ∀ v : Fin n, (D.inNbrs v).card ≤ 4)
    (hM : (D.eLambdaMat 1).mulVec (fun _ => 1) = 0) :
    D.IsEulerian :=
  nearInRegular_qfreeQ_pker (by omega) (by omega) le_rfl (by norm_num) D hfree hlo hhi hM

/-- **`Theorem 3C-2(4b)` (Boundary Case `c = Δ⁻ - δ⁻ - 1/2 > 1/2` with `2 * δ⁻ ≤ Δ⁻`):** -/
theorem irregular_boundedInDeg_boundary_pker {n Q dmin dmax : ℕ} (hQ : 2 ≤ Q)
    (hdmin1 : 1 ≤ dmin) (hdmaxQ : dmax ≤ Q) (h2 : 2 * dmin ≤ dmax)
    {c : ℝ} (hc : 1 / 2 < c) (hceq : c = (dmax : ℝ) - (dmin : ℝ) - 1 / 2)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe Q)
    (hlo : ∀ v : Fin n, dmin ≤ (D.inNbrs v).card)
    (hhi : ∀ v : Fin n, (D.inNbrs v).card ≤ dmax)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  have hout_ge : ∀ v : Fin n, dmin ≤ (D.outNbrs v).card :=
    deltaInLeQ_qfreeQ_deltaOut_ge_deltaIn hQ hc.le D hfree hlo (fun v => (hhi v).trans hdmaxQ) hM
  refine s21_eulerian_of_inDeg_le_outDeg D fun v => ?_
  by_contra hlt; push Not at hlt
  obtain ⟨w0, hw0O, hw0_le⟩ := s21_acyclic_s2p_ge D hfree v (by have := hout_ge v; omega)
    (by have := hhi v; omega)
  have hs2m_v : dmin ≤ (D.kInBall 2 v \ D.inNbrs v).card := by
    obtain ⟨u, _, hu⟩ := s21_acyclic_s2m_ge D hfree v (by have := hlo v; omega)
      ((hhi v).trans hdmaxQ)
    exact (hlo u).trans hu
  have hpk_v := s21_pker_PK D hM v
  have hvo : ((D.outNbrs v).card : ℝ) ≤ ((D.inNbrs v).card : ℝ) - 1 := by
    have : ((D.outNbrs v).card : ℝ) + 1 ≤ ((D.inNbrs v).card : ℝ) := by exact_mod_cast hlt
    linarith
  have hvi : ((D.inNbrs v).card : ℝ) ≤ (dmax : ℝ) := by exact_mod_cast hhi v
  have hw0_ge : (dmin : ℝ) ≤ ((D.outNbrs w0).card : ℝ) := by exact_mod_cast hout_ge w0
  have hw0_leR : ((D.outNbrs w0).card : ℝ) ≤ ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) := by exact_mod_cast hw0_le
  have hs2m_vR : (dmin : ℝ) ≤ ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) := by exact_mod_cast hs2m_v
  -- Force exact equality throughout the chain!
  have hvi_eq : (D.inNbrs v).card = dmax := by exact_mod_cast (by nlinarith : ((D.inNbrs v).card : ℝ) = (dmax : ℝ))
  have hw0_out_eq : (D.outNbrs w0).card = dmin := by exact_mod_cast (by nlinarith : ((D.outNbrs w0).card : ℝ) = (dmin : ℝ))
  have hdmin_lt_Q : dmin < Q := by
    have : (dmax : ℝ) - (dmin : ℝ) > 1 := by linarith
    have : dmin + 1 < dmax := by exact_mod_cast (by linarith : (dmin : ℝ) + 1 < (dmax : ℝ))
    omega
  obtain ⟨z, _, hz_le⟩ := s21_acyclic_s2p_ge D hfree w0 (by omega) (by omega)
  have hs2p_w0 : dmin ≤ (D.kOutBall 2 w0 \ D.outNbrs w0).card := (hout_ge z).trans hz_le
  obtain ⟨u, _, hu_le⟩ := s21_acyclic_s2m_ge D hfree w0 (by have := hlo w0; omega)
    ((hhi w0).trans hdmaxQ)
  have hs2m_w0 : dmin ≤ (D.kInBall 2 w0 \ D.inNbrs w0).card := (hlo u).trans hu_le
  have hpk_w0 := s21_pker_PK D hM w0
  rw [hw0_out_eq] at hpk_w0
  have hs2p_w0R : (dmin : ℝ) ≤ ((D.kOutBall 2 w0 \ D.outNbrs w0).card : ℝ) := by exact_mod_cast hs2p_w0
  have hs2m_w0R : (dmin : ℝ) ≤ ((D.kInBall 2 w0 \ D.inNbrs w0).card : ℝ) := by exact_mod_cast hs2m_w0
  have hw0_in_ge : (dmin : ℝ) ≤ ((D.inNbrs w0).card : ℝ) := by exact_mod_cast hlo w0
  have hw0_in_eq : (D.inNbrs w0).card = dmin := by
    exact_mod_cast (by nlinarith : ((D.inNbrs w0).card : ℝ) = (dmin : ℝ))
  have hs2m_w0_eq : (D.kInBall 2 w0 \ D.inNbrs w0).card = dmin := by
    exact_mod_cast (by nlinarith : ((D.kInBall 2 w0 \ D.inNbrs w0).card : ℝ) = (dmin : ℝ))
  have hvw0 : D.adj v w0 = true := (Finset.mem_filter.mp hw0O).2
  have hsub : D.inNbrs v ⊆ (D.inNbrs w0).erase v ∪ (D.kInBall 2 w0 \ D.inNbrs w0) := fun a ha => by
    have hav := (Finset.mem_filter.mp ha).2
    have ha_ne_v : a ≠ v := fun heq => by subst heq; rw [D.irrefl] at hav; cases hav
    have hmem2 : a ∈ D.kInBall 2 w0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 a w0).mpr ⟨2, by omega, le_rfl, ⟨v, hav, ⟨w0, hvw0, rfl⟩⟩⟩⟩
    by_cases haI : a ∈ D.inNbrs w0
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha_ne_v, haI⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem2, haI⟩)
  have hc_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hvm : v ∈ D.inNbrs w0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw0⟩
  rw [Finset.card_erase_of_mem hvm, hvi_eq, hw0_in_eq, hs2m_w0_eq] at hc_le
  omega

/-- **Corollary (`δ⁻ ≥ 1, Δ⁻ ≤ 3` `QFree(3)` at `CH(3)` `c = 3/2`):** -/
theorem inDeg_1_3_qfree3_pker_ch3 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (hlo : ∀ v : Fin n, 1 ≤ (D.inNbrs v).card)
    (hhi : ∀ v : Fin n, (D.inNbrs v).card ≤ 3)
    (hM : (D.eLambdaMat (3 / 2)).mulVec (fun _ => 1) = 0) :
    D.IsEulerian :=
  irregular_boundedInDeg_boundary_pker (by omega) le_rfl le_rfl (by omega)
    (by norm_num) (by norm_num) D hfree hlo hhi hM

/-- **Corollary (`2 ≤ d⁻ ≤ 4` `QFree(4)` at `CH(3)` `c = 3/2`):** -/
theorem inDeg_2_4_qfree4_pker_ch3 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hlo : ∀ v : Fin n, 2 ≤ (D.inNbrs v).card)
    (hhi : ∀ v : Fin n, (D.inNbrs v).card ≤ 4)
    (hM : (D.eLambdaMat (3 / 2)).mulVec (fun _ => 1) = 0) :
    D.IsEulerian :=
  irregular_boundedInDeg_boundary_pker (by omega) (by omega) le_rfl (by omega)
    (by norm_num) (by norm_num) D hfree hlo hhi hM

/-- **`Theorem 3C-3(1)` (ALL `(Q + 1)`-In-Regular `QFree(Q)` Digraphs at ALL `c > 1/2`!):** -/
theorem beyondGirth_inRegular_succ_pker {n Q : ℕ} (hQ : 2 ≤ Q) {c : ℝ} (hc : 1 / 2 < c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe Q)
    (hreg : ∀ v : Fin n, (D.inNbrs v).card = Q + 1)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  refine s21_eulerian_of_inDeg_le_outDeg D fun u0 => ?_
  rw [hreg u0]; by_contra hlt; push Not at hlt
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image Finset.univ (fun u => (D.outNbrs u).card) ⟨u0, Finset.mem_univ u0⟩
  let k := (D.outNbrs v).card
  have hk_le : k ≤ Q := by have := hvmin u0 (Finset.mem_univ u0); omega
  have hs2m : Q ≤ (D.kInBall 2 v \ D.inNbrs v).card := by
    obtain ⟨u, _, hu⟩ := s21_beyondGirth_s2m_ge (by omega : 1 ≤ Q) D hfree v
      (by rw [hreg v]; omega) (by rw [hreg v]; omega)
    rw [hreg u] at hu; omega
  have hs2p : k ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by
    by_cases hk0 : k = 0; · omega
    obtain ⟨w, _, hw⟩ := s21_acyclic_s2p_ge D hfree v (by omega) hk_le
    exact (hvmin w (Finset.mem_univ w)).trans hw
  have hpk := s21_pker_PK D hM v
  rw [hreg v] at hpk; push_cast at hpk
  have h1 : (k : ℝ) + (Q : ℝ) ≤ ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) + ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) := by
    have ha : (k : ℝ) ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by exact_mod_cast hs2p
    have hb : (Q : ℝ) ≤ (D.kInBall 2 v \ D.inNbrs v).card := by exact_mod_cast hs2m
    linarith
  have hkR : (k : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hk_le
  nlinarith

/-- **Corollary (`5`-In-Regular `QFree(4)` `PKER(4, 1)` — even ALL `c > 1/2`!):** -/
theorem five_inRegular_qfree4_pker_ch4 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hreg : ∀ v : Fin n, (D.inNbrs v).card = 5)
    (hM : (D.eLambdaMat 1).mulVec (fun _ => 1) = 0) :
    D.IsEulerian :=
  beyondGirth_inRegular_succ_pker (by omega) (by norm_num) D hfree hreg hM

/-- **`Theorem 3C-3(2)` (ALL `d`-In-Regular `QFree(Q)`, `d ≤ 2 * Q`, at ALL `c > 1`!):** -/
theorem beyondGirth_inRegular_le2Q_pker {n Q d : ℕ} (hQ : 2 ≤ Q) (hd : d ≤ 2 * Q)
    {c : ℝ} (hc : 1 < c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe Q)
    (hreg : ∀ v : Fin n, (D.inNbrs v).card = d)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  by_cases hdQ : d ≤ Q
  · exact dInRegular_qfreeQ_pker_half hQ hdQ (by linarith) D hfree hreg hM
  refine s21_eulerian_of_inDeg_le_outDeg D fun u0 => ?_
  rw [hreg u0]; by_contra hlt; push Not at hlt
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image Finset.univ (fun u => (D.outNbrs u).card) ⟨u0, Finset.mem_univ u0⟩
  let k := (D.outNbrs v).card
  have hk_lt : k < d := by have := hvmin u0 (Finset.mem_univ u0); omega
  have hs2m : d - 1 ≤ (D.kInBall 2 v \ D.inNbrs v).card := by
    obtain ⟨u, _, hu⟩ := s21_beyondGirth_s2m_ge (by omega : 1 ≤ Q) D hfree v
      (by rw [hreg v]; omega) (by rw [hreg v]; exact hd)
    rw [hreg u] at hu; exact hu
  have hs2p : k - 1 ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by
    by_cases hk0 : k = 0; · omega
    obtain ⟨w, _, hw⟩ := s21_beyondGirth_s2p_ge (by omega : 1 ≤ Q) D hfree v (by omega) (by omega)
    have hmw := hvmin w (Finset.mem_univ w); omega
  have hpk := s21_pker_PK D hM v
  rw [hreg v] at hpk
  have ha : (k : ℝ) - 1 ≤ ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) := by
    have : (k : ℝ) - 1 ≤ ((k - 1 : ℕ) : ℝ) := by
      by_cases hk0 : k = 0; · simp [hk0]
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    exact this.trans (by exact_mod_cast hs2p)
  have hb : (d : ℝ) - 1 ≤ ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) := by
    have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [← this]; exact_mod_cast hs2m
  have hkd : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hk_lt
  nlinarith

/-- **`Theorem 3C-3(3)` (Near-In-Regular `d⁻(v) ∈ {Q, Q + 1}` `QFree(Q)` at ALL `c > 1`!):** -/
theorem beyondGirth_nearInRegular_pker {n Q : ℕ} (hQ : 2 ≤ Q) {c : ℝ} (hc : 1 < c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe Q)
    (hlo : ∀ v : Fin n, Q ≤ (D.inNbrs v).card)
    (hhi : ∀ v : Fin n, (D.inNbrs v).card ≤ Q + 1)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  have hout_ge : ∀ u0 : Fin n, Q ≤ (D.outNbrs u0).card := fun u0 => by
    by_contra hlt; push Not at hlt
    obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image Finset.univ (fun u => (D.outNbrs u).card) ⟨u0, Finset.mem_univ u0⟩
    let k := (D.outNbrs v).card
    have hk_lt : k < Q := (hvmin u0 (Finset.mem_univ u0)).trans_lt hlt
    have hs2m : Q - 1 ≤ (D.kInBall 2 v \ D.inNbrs v).card := by
      obtain ⟨u, _, hu⟩ := s21_beyondGirth_s2m_ge (by omega : 1 ≤ Q) D hfree v
        (by have := hlo v; omega) (by have := hhi v; omega)
      have := hlo u; omega
    have hs2p : k ≤ (D.kOutBall 2 v \ D.outNbrs v).card := by
      by_cases hk0 : k = 0; · omega
      obtain ⟨w, _, hw⟩ := s21_acyclic_s2p_ge D hfree v (by omega) (by omega)
      exact (hvmin w (Finset.mem_univ w)).trans hw
    have hpk := s21_pker_PK D hM v
    have ha : (k : ℝ) ≤ ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) := by exact_mod_cast hs2p
    have hb : (Q : ℝ) - 1 ≤ ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) := by
      have : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
      rw [← this]; exact_mod_cast hs2m
    have hvi : (Q : ℝ) ≤ ((D.inNbrs v).card : ℝ) := by exact_mod_cast hlo v
    have hkd : (k : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hk_lt
    nlinarith
  refine s21_eulerian_of_inDeg_le_outDeg D fun v => ?_
  by_contra hlt; push Not at hlt
  have hvo : (D.outNbrs v).card = Q := by have := hout_ge v; have := hhi v; omega
  have hvi : (D.inNbrs v).card = Q + 1 := by have := hhi v; omega
  obtain ⟨w, _, hw⟩ := s21_acyclic_s2p_ge D hfree v (by omega) (by omega)
  have hs2p : Q ≤ (D.kOutBall 2 v \ D.outNbrs v).card := (hout_ge w).trans hw
  obtain ⟨u, _, hu⟩ := s21_beyondGirth_s2m_ge (by omega : 1 ≤ Q) D hfree v (by omega) (by omega)
  have hs2m : Q - 1 ≤ (D.kInBall 2 v \ D.inNbrs v).card := by have := hlo u; omega
  have hpk := s21_pker_PK D hM v
  rw [hvo, hvi] at hpk; push_cast at hpk
  have ha : (Q : ℝ) ≤ ((D.kOutBall 2 v \ D.outNbrs v).card : ℝ) := by exact_mod_cast hs2p
  have hb : (Q : ℝ) - 1 ≤ ((D.kInBall 2 v \ D.inNbrs v).card : ℝ) := by
    have : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
    rw [← this]; exact_mod_cast hs2m
  linarith

/-- **Corollary (`d⁻ ∈ {4, 5}` `QFree(4)` at `CH(3)` `c = 3/2`):** -/
theorem inDeg_4_5_qfree4_pker_ch3 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hlo : ∀ v : Fin n, 4 ≤ (D.inNbrs v).card)
    (hhi : ∀ v : Fin n, (D.inNbrs v).card ≤ 5)
    (hM : (D.eLambdaMat (3 / 2)).mulVec (fun _ => 1) = 0) :
    D.IsEulerian :=
  beyondGirth_nearInRegular_pker (by omega) (by norm_num) D hfree hlo hhi hM

/-! ### Part 2 — Strong-Quadratic Sion Push-Down `S2-C1b++` on `Gen(⊕, ⊔, N[·])` (`Thms 3A-1(5) & 3A-2`) -/

/-- Pure-poset quadratic `Q_P(m) = ∑_{x ≻ y} (m_y w_x - s m_x w_y - w_x w_y)`. -/
def posetQuadQ {n : ℕ} (P : OrientedDigraph n) (w : Fin n → ℝ) (s : ℝ) (m : Fin n → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n, if P.adj x y = true then m y * w x - s * m x * w y - w x * w y else 0

/-- Homogeneous isotone skew cone `R(P)` from `Thm S2-1(5)`. -/
def IsotoneSkewConeR {n : ℕ} (P : OrientedDigraph n) (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, C i j = -C j i) ∧
  (∀ u v : Fin n, P.adj u v = true → C u v = 0) ∧
  (∀ u v z : Fin n, P.adj u v = true → z ≠ u → z ≠ v →
    P.adj u z = false → P.adj z u = false → P.adj v z = false → P.adj z v = false →
    C v z ≤ C u z)

/-- Up-set predicate on `P`: `x ∈ U ∧ y ≻ x ⇒ y ∈ U`. -/
def IsUpSet {n : ℕ} (P : OrientedDigraph n) (U : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y : Fin n, P.adj y x = true → y ∈ U

/-- Pure-poset symmetric core `E_P`. -/
noncomputable def posetSymE {n : ℕ} (P : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if P.adj i j = true ∨ P.adj j i = true then (1 / 2 : ℝ) else 0

/-- Pure-poset skew matrix `U_P`. -/
def posetSkewU {n : ℕ} (P : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if P.adj i j = true then (1 : ℝ) else 0) - (if P.adj j i = true then 1 else 0)

/-- **Strong-Quadratic Universal Push-Down `S2-C1b++(P)` (`Slot 3 §1.3`).** -/
def StrongQuadSionPE {n : ℕ} (P : OrientedDigraph n) : Prop :=
  ∀ (w : Fin n → ℝ), (∀ i, 0 < w i) →
  ∀ (s : ℝ), 1 ≤ s →
  ∀ (M : ℝ), 0 ≤ M → M ≤ (1 + s) * (∑ i, w i) →
    let W := ∑ i, w i
    let lam := M / W
    ∃ m : Fin n → ℝ,
      (∀ i, 0 ≤ m i ∧ m i ≤ (1 + s) * w i) ∧
      (∑ i, m i = M) ∧
      (∀ U : Finset (Fin n), IsUpSet P U → ∑ i ∈ U, m i ≤ lam * ∑ i ∈ U, w i) ∧
      (∀ C : Matrix (Fin n) (Fin n) ℝ, IsotoneSkewConeR P C →
        0 ≤ -(∑ i : Fin n, ∑ j : Fin n, m i * C i j * w j)) ∧
      ((1 / 2 : ℝ) * (∑ i : Fin n, (m i - w i) ^ 2) - (1 / 2 : ℝ) * (M - W) ^ 2 ≤
        posetQuadQ P w s m)

/-- **`Theorem 3A-1(5)` (Exact Universal Strong-Quadratic Identity):** -/
theorem strongQuadratic_universal_identity {n : ℕ} (P : OrientedDigraph n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (s : ℝ) (m : Fin n → ℝ) :
    let z : Fin n → ℝ := fun i => w i - m i
    let ρ : Fin n → ℝ := fun i => m i / w i
    posetQuadQ P w s m - (1 / 2 : ℝ) * (∑ i : Fin n, (z i) ^ 2) +
        (1 / 2 : ℝ) * ((∑ i : Fin n, m i) - (∑ i : Fin n, w i)) ^ 2 =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ P.adj i j = false ∧ P.adj j i = false then z i * z j else 0) -
      ∑ x : Fin n, ∑ y : Fin n,
        if P.adj x y = true then w x * w y * ρ x * (1 + s - ρ y) else 0 := by
  intro z ρ
  have hsq : ((∑ i : Fin n, m i) - (∑ i : Fin n, w i)) ^ 2 - (∑ i : Fin n, (z i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then z i * z j else 0 := by
    have hzsum : ∑ i : Fin n, z i = (∑ i : Fin n, w i) - (∑ i : Fin n, m i) := by
      simp [z, Finset.sum_sub_distrib]
    have h1 : ((∑ i : Fin n, m i) - (∑ i : Fin n, w i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, z i * z j := by
      rw [show ((∑ i : Fin n, m i) - (∑ i : Fin n, w i)) ^ 2 = (∑ i : Fin n, z i) ^ 2 by rw [hzsum]; ring,
        sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have h2 : ∑ i : Fin n, (z i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, if i = j then z i * z j else 0 :=
      Finset.sum_congr rfl fun i _ => by simp [sq]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
  have hcomp : (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then z i * z j else 0) =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ P.adj i j = false ∧ P.adj j i = false then z i * z j else 0) +
      ∑ x : Fin n, ∑ y : Fin n, if P.adj x y = true then z x * z y else 0 := by
    have hsym : ∑ x : Fin n, ∑ y : Fin n, (if P.adj y x = true then z x * z y else 0) =
        ∑ x : Fin n, ∑ y : Fin n, (if P.adj x y = true then z x * z y else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        by_cases h : P.adj x y = true <;> simp [h, mul_comm]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then z i * z j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ P.adj i j = false ∧ P.adj j i = false then z i * z j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if P.adj i j = true then z i * z j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if P.adj j i = true then z i * z j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [P.irrefl]
        · by_cases h1 : P.adj i j = true
          · simp [hij, h1, P.antisymm i j h1]
          · by_cases h2 : P.adj j i = true
            · simp [hij, h1, h2]
            · simp [hij, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]
    rw [hsplit, hsym]; ring
  have hQadd : posetQuadQ P w s m +
      ∑ x : Fin n, ∑ y : Fin n, (if P.adj x y = true then z x * z y else 0) =
      -(∑ x : Fin n, ∑ y : Fin n, if P.adj x y = true then w x * w y * ρ x * (1 + s - ρ y) else 0) := by
    unfold posetQuadQ
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · dsimp only [z, ρ]; field_simp [(hw x).ne', (hw y).ne']; ring
      · ring
  linarith

/-- **`S2-C1b++(P)` at `M = W` ⇒ Shifted Pinball `PE` for EVERY unbounded `C ∈ R(P)`!** -/
theorem strongQuadSionPE_implies_shiftedPinballPE {n : ℕ} (P : OrientedDigraph n)
    (hSQ : StrongQuadSionPE P) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : IsotoneSkewConeR P C) :
    ShiftedPinballPE (posetSymE P) (posetSkewU P + C) w := by
  intro θ hθ0 hθ2
  let s : ℝ := (2 + θ) / (2 - θ)
  have h2θ : 0 < 2 - θ := by linarith
  have hs1 : 1 ≤ s := by dsimp only [s]; rw [le_div_iff₀ h2θ]; linarith
  have hW_nn : 0 ≤ ∑ i : Fin n, w i := Finset.sum_nonneg fun i _ => (hw i).le
  obtain ⟨m, hm_bd, hm_sum, _, hm_C, hm_Q⟩ := hSQ w hw s hs1 (∑ i, w i) hW_nn (by nlinarith)
  refine ⟨m, hm_bd, hm_sum, ?_⟩
  have hQ_nn : 0 ≤ posetQuadQ P w s m := by
    have : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, (m i - w i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith
  have hC_nn : 0 ≤ -(∑ i : Fin n, ∑ j : Fin n, m i * C i j * w j) := hm_C C hC
  have hs1_pos : 0 < s + 1 := by linarith
  have h1m : 1 - θ / 2 = 2 / (s + 1) := by dsimp only [s]; field_simp [h2θ.ne']; ring
  have hθ_eq : θ = 2 * (s - 1) / (s + 1) := by dsimp only [s]; field_simp [h2θ.ne']; ring
  have hQ_eq : (2 / (s + 1)) * posetQuadQ P w s m =
      -(∑ i : Fin n, m i * ((posetSkewU P + θ • posetSymE P).mulVec w) i) -
      (1 - θ / 2) * (∑ i : Fin n, w i * ((posetSymE P).mulVec w) i) := by
    have hE_sum : ∑ i : Fin n, w i * ((posetSymE P).mulVec w) i =
        ∑ x : Fin n, ∑ y : Fin n, if P.adj x y = true then w x * w y else 0 := by
      have h1 : ∑ i : Fin n, w i * ((posetSymE P).mulVec w) i =
          ∑ x : Fin n, ∑ y : Fin n, (if P.adj x y = true then (1 / 2 : ℝ) * (w x * w y) else 0) +
          ∑ x : Fin n, ∑ y : Fin n, (if P.adj y x = true then (1 / 2 : ℝ) * (w x * w y) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, posetSymE, Matrix.of_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h1 : P.adj x y = true
          · simp [h1, P.antisymm x y h1]; ring
          · by_cases h2 : P.adj y x = true
            · simp [h1, h2]; ring
            · simp [h1, h2]
      have hsw : ∑ x : Fin n, ∑ y : Fin n, (if P.adj y x = true then (1 / 2 : ℝ) * (w x * w y) else 0) =
          ∑ x : Fin n, ∑ y : Fin n, (if P.adj x y = true then (1 / 2 : ℝ) * (w x * w y) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases h : P.adj x y = true <;> simp [h, mul_comm]
      rw [h1, hsw, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hM_sum : -(∑ i : Fin n, m i * ((posetSkewU P + θ • posetSymE P).mulVec w) i) =
        ∑ x : Fin n, ∑ y : Fin n, if P.adj x y = true then
          (1 - θ / 2) * (m y * w x) - (1 + θ / 2) * (m x * w y) else 0 := by
      have h1 : ∑ i : Fin n, m i * ((posetSkewU P + θ • posetSymE P).mulVec w) i =
          ∑ x : Fin n, ∑ y : Fin n, (if P.adj x y = true then (1 + θ / 2) * (m x * w y) else 0) +
          ∑ x : Fin n, ∑ y : Fin n, (if P.adj y x = true then (-1 + θ / 2) * (m x * w y) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, posetSkewU, posetSymE, Matrix.of_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h1 : P.adj x y = true
          · simp [h1, P.antisymm x y h1]; ring
          · by_cases h2 : P.adj y x = true
            · simp [h1, h2]; ring
            · simp [h1, h2]
      have hsw : ∑ x : Fin n, ∑ y : Fin n, (if P.adj y x = true then (-1 + θ / 2) * (m x * w y) else 0) =
          ∑ x : Fin n, ∑ y : Fin n, (if P.adj x y = true then (-1 + θ / 2) * (m y * w x) else 0) :=
        Finset.sum_comm
      rw [h1, hsw, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hM_sum, hE_sum, h1m, hθ_eq]; unfold posetQuadQ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> (field_simp [hs1_pos.ne']; ring)
  have hC_eq : ∑ i : Fin n, m i * (C.mulVec w) i = ∑ i : Fin n, ∑ j : Fin n, m i * C i j * w j :=
    Finset.sum_congr rfl fun i _ => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hsplit_U : ∑ i : Fin n, m i * (((posetSkewU P + C) + θ • posetSymE P).mulVec w) i =
      (∑ i : Fin n, m i * ((posetSkewU P + θ • posetSymE P).mulVec w) i) +
      (∑ i : Fin n, m i * (C.mulVec w) i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (posetSkewU P + C) + θ • posetSymE P = (posetSkewU P + θ • posetSymE P) + C by abel,
      Matrix.add_mulVec, Pi.add_apply, mul_add]
  have h2Q_nn : 0 ≤ (2 / (s + 1)) * posetQuadQ P w s m := mul_nonneg (by positivity) hQ_nn
  linarith

/-- **`S2-C1b++(P) ∧ S2-C1b++(P.rev)` ⇒ Full `PE` (`∀ θ ∈ [-2, 2]`) for ALL unbounded `C ∈ R(P)`!** -/
theorem strongQuadSionPE_implies_full_PE {n : ℕ} (P : OrientedDigraph n)
    (hSQ : StrongQuadSionPE P) (hSQr : StrongQuadSionPE P.rev)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : IsotoneSkewConeR P C) :
    ParabolicEnvelopeHoldsGen (posetSymE P) (posetSkewU P + C) w := by
  have hU_skew : ∀ i j : Fin n, (posetSkewU P + C) i j = -(posetSkewU P + C) j i := fun i j => by
    simp only [Matrix.add_apply, posetSkewU, Matrix.of_apply, hC.1 i j]; ring
  have hC_rev : IsotoneSkewConeR P.rev (-C) :=
    ⟨fun i j => by simp [hC.1 i j],
     fun u v huv => by simp only [Matrix.neg_apply]; rw [show C u v = -C v u from hC.1 u v, hC.2.1 v u huv]; ring,
     fun u v z huv hzu hzv h1 h2 h3 h4 => by
       simp only [Matrix.neg_apply]
       have := hC.2.2 v u z huv hzv hzu h4 h3 h2 h1
       linarith⟩
  have hE_rev : posetSymE P.rev = posetSymE P := by
    ext i j; simp [posetSymE, OrientedDigraph.rev, or_comm]
  have hU_rev : posetSkewU P.rev + (-C) = -(posetSkewU P + C) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, posetSkewU, Matrix.of_apply, OrientedDigraph.rev]
    by_cases h1 : P.adj i j = true <;> by_cases h2 : P.adj j i = true <;> simp [h1, h2] <;> ring
  have hneg : ShiftedPinballPE (posetSymE P) (-(posetSkewU P + C)) w := by
    rw [← hE_rev, ← hU_rev]
    exact strongQuadSionPE_implies_shiftedPinballPE P.rev hSQr w hw (-C) hC_rev
  exact shiftedPinballPE_implies_pe (posetSymE P) (posetSkewU P + C) w (fun i => (hw i).le) hU_skew
    (strongQuadSionPE_implies_shiftedPinballPE P hSQ w hw C hC) hneg

/-- **`Theorem 3A-2(1)` — Base Case: Singletons Satisfy `S2-C1b++`.** -/
theorem strongQuadSionPE_singleton (P : OrientedDigraph 1) : StrongQuadSionPE P := by
  intro w hw s hs M hM0 hMle
  let W := ∑ i : Fin 1, w i
  have hW_eq : W = w 0 := by simp [W]
  have hW_pos : 0 < W := hW_eq ▸ hw 0
  refine ⟨fun _ => M, fun i => by fin_cases i; exact ⟨hM0, by change M ≤ (1 + s) * W at hMle; rwa [hW_eq] at hMle⟩,
    by simp, fun U _ => by
      by_cases h0 : (0 : Fin 1) ∈ U
      · have hU : U = {0} := by ext i; fin_cases i; simp [h0]
        rw [hU]; simp [div_mul_cancel₀ _ (hw 0).ne']
      · have hU : U = ∅ := by ext i; fin_cases i; simp [h0]
        rw [hU]; simp,
    fun C hC => by
      have h00 : C 0 0 = 0 := by have := hC.1 0 0; linarith
      simp [h00],
    by
      have hQ0 : posetQuadQ P w s (fun _ => M) = 0 := by simp [posetQuadQ, P.irrefl]
      rw [hQ0]; simp⟩

/-- Series (ordinal-sum) composition `P1 ⊕ P2` on `Fin (n1 + n2)`. -/
def posetSeries {n1 n2 : ℕ} (P1 : OrientedDigraph n1) (P2 : OrientedDigraph n2) :
    OrientedDigraph (n1 + n2) where
  adj a b :=
    match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | Sum.inl i, Sum.inl j => P1.adj i j
    | Sum.inr i, Sum.inr j => P2.adj i j
    | Sum.inl _, Sum.inr _ => true
    | Sum.inr _, Sum.inl _ => false
  irrefl a := by cases h : finSumFinEquiv.symm a with | inl i => exact P1.irrefl i | inr i => exact P2.irrefl i
  antisymm a b hab := by
    cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
      simp [ha, hb] at hab ⊢
    · exact P1.antisymm _ _ hab
    · exact P2.antisymm _ _ hab

lemma posetSeries_isTransitive {n1 n2 : ℕ} {P1 : OrientedDigraph n1} {P2 : OrientedDigraph n2}
    (h1 : P1.IsTransitive) (h2 : P2.IsTransitive) : (posetSeries P1 P2).IsTransitive := by
  intro a b c hab hbc
  cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
    cases hc : finSumFinEquiv.symm c <;> simp [posetSeries, ha, hb, hc] at hab hbc ⊢
  · exact h1 _ _ _ hab hbc
  · exact h2 _ _ _ hab hbc

/-- Parallel (disjoint-union) composition `P1 ⊔ P2` on `Fin (n1 + n2)`. -/
def posetParallel {n1 n2 : ℕ} (P1 : OrientedDigraph n1) (P2 : OrientedDigraph n2) :
    OrientedDigraph (n1 + n2) where
  adj a b :=
    match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | Sum.inl i, Sum.inl j => P1.adj i j
    | Sum.inr i, Sum.inr j => P2.adj i j
    | _, _ => false
  irrefl a := by cases h : finSumFinEquiv.symm a with | inl i => exact P1.irrefl i | inr i => exact P2.irrefl i
  antisymm a b hab := by
    cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
      simp [ha, hb] at hab ⊢
    · exact P1.antisymm _ _ hab
    · exact P2.antisymm _ _ hab

lemma posetParallel_isTransitive {n1 n2 : ℕ} {P1 : OrientedDigraph n1} {P2 : OrientedDigraph n2}
    (h1 : P1.IsTransitive) (h2 : P2.IsTransitive) : (posetParallel P1 P2).IsTransitive := by
  intro a b c hab hbc
  cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
    cases hc : finSumFinEquiv.symm c <;> simp [posetParallel, ha, hb, hc] at hab hbc ⊢
  · exact h1 _ _ _ hab hbc
  · exact h2 _ _ _ hab hbc

/-- Helper: up-set dominance `m ⪯_P lam * w` implies `mᵀ f ≤ lam * wᵀ f` for every isotone `f ≥ 0`
    (or even arbitrary isotone `f : Fin n → ℝ` when `∑ m = lam * ∑ w`!). -/
private lemma s21_upset_isotone_le {n : ℕ} (P : OrientedDigraph n)
    (w m : Fin n → ℝ) (lam : ℝ) (hm_sum : ∑ i : Fin n, m i = lam * ∑ i : Fin n, w i)
    (hup : ∀ U : Finset (Fin n), IsUpSet P U → ∑ i ∈ U, m i ≤ lam * ∑ i ∈ U, w i)
    (f : Fin n → ℝ) (hf_iso : ∀ u v : Fin n, P.adj u v = true → f v ≤ f u) :
    ∑ i : Fin n, m i * f i ≤ lam * ∑ i : Fin n, w i * f i := by
  by_cases hn : n = 0
  · subst hn; simp
  let vals : Finset ℝ := Finset.univ.image f
  -- Simple layer-cake induction on `vals.card`!
  suffices hgen : ∀ (k : ℕ) (g : Fin n → ℝ), (∀ u v, P.adj u v = true → g v ≤ g u) →
      (Finset.univ.image g).card ≤ k →
      ∑ i : Fin n, m i * g i ≤ lam * ∑ i : Fin n, w i * g i from hgen vals.card f hf_iso le_rfl
  intro k; induction k with
  | zero =>
      intro g _ hc
      have : (Finset.univ.image g).Nonempty := ⟨g ⟨0, by omega⟩, Finset.mem_image_of_mem g (Finset.mem_univ _)⟩
      have := this.card_pos; omega
  | succ k ih =>
      intro g hg_iso hc
      let S := Finset.univ.image g
      have hS_ne : S.Nonempty := ⟨g ⟨0, by omega⟩, Finset.mem_image_of_mem g (Finset.mem_univ _)⟩
      let c0 : ℝ := S.min' hS_ne
      let U : Finset (Fin n) := Finset.univ.filter fun i => c0 < g i
      have hU_up : IsUpSet P U := fun x hx y hyx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans_le (hg_iso y x hyx)⟩
      by_cases hUe : U = ∅
      · have hconst : ∀ i : Fin n, g i = c0 := fun i =>
          le_antisymm (by
            by_contra hgt; push Not at hgt
            have : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
            rw [hUe] at this; exact Finset.notMem_empty i this)
            (Finset.min'_le S (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i)))
        simp_rw [hconst, ← Finset.sum_mul, hm_sum]; ring_nf; rfl
      · let S' := S.erase c0
        have hS'_ne : S'.Nonempty := by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
          exact ⟨g i, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.ne',
            Finset.mem_image_of_mem g (Finset.mem_univ i)⟩⟩
        let c1 : ℝ := S'.min' hS'_ne
        have hc0_lt : c0 < c1 := by
          have hm : c1 ∈ S' := Finset.min'_mem S' hS'_ne
          exact lt_of_le_of_ne (Finset.min'_le S c1 (Finset.mem_erase.mp hm).2) (Ne.symm (Finset.mem_erase.mp hm).1)
        let g' : Fin n → ℝ := fun i => if i ∈ U then g i - c1 else g i - c0
        have hg_decomp : ∀ i : Fin n, g i = c0 + (if i ∈ U then c1 - c0 else 0) + g' i := fun i => by
          dsimp only [g']; split_ifs <;> ring
        have hg'_iso : ∀ u v : Fin n, P.adj u v = true → g' v ≤ g' u := fun u v huv => by
          dsimp only [g']
          have hle := hg_iso u v huv
          by_cases hv : v ∈ U
          · have hu : u ∈ U := hU_up v hv u huv; simp [hv, hu]; linarith
          · by_cases hu : u ∈ U
            · have hgv : g v = c0 := le_antisymm (by
                by_contra h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩))
                (Finset.min'_le S (g v) (Finset.mem_image_of_mem g (Finset.mem_univ v)))
              have hgu_ge : c1 ≤ g u := Finset.min'_le S' (g u)
                (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.ne', Finset.mem_image_of_mem g (Finset.mem_univ u)⟩)
              simp [hv, hu, hgv]; linarith
            · simp [hv, hu]; linarith
        have hg'_card : (Finset.univ.image g').card ≤ k := by
          have hsub : Finset.univ.image g' ⊆ S'.image (· - c1) := fun y hy => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
            dsimp only [g']; split_ifs with hi
            · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
                ⟨(Finset.mem_filter.mp hi).2.ne', Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
            · have hgi : g i = c0 := le_antisymm (by
                by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩))
                (Finset.min'_le S (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i)))
              rw [hgi, sub_self]
              exact Finset.mem_image.mpr ⟨c1, Finset.min'_mem S' hS'_ne, by ring⟩
          have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hc2 : S'.card = S.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem S hS_ne)
          have hS_pos : 1 ≤ S.card := hS_ne.card_pos
          change S.card ≤ k + 1 at hc
          omega
        have hih := ih g' hg'_iso hg'_card
        have hstep := mul_le_mul_of_nonneg_left (hup U hU_up) (show 0 ≤ c1 - c0 by linarith)
        have hsum_m : ∑ i : Fin n, m i * g i =
            c0 * (∑ i : Fin n, m i) + (c1 - c0) * (∑ i ∈ U, m i) + ∑ i : Fin n, m i * g' i := by
          calc ∑ i, m i * g i = ∑ i, (m i * c0 + (if i ∈ U then m i * (c1 - c0) else 0) + m i * g' i) :=
                Finset.sum_congr rfl fun i _ => by rw [hg_decomp i]; split_ifs <;> ring
            _ = _ := by
                simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter,
                  show Finset.univ.filter (fun i => i ∈ U) = U by ext i; simp]; ring
        have hsum_w : ∑ i : Fin n, w i * g i =
            c0 * (∑ i : Fin n, w i) + (c1 - c0) * (∑ i ∈ U, w i) + ∑ i : Fin n, w i * g' i := by
          calc ∑ i, w i * g i = ∑ i, (w i * c0 + (if i ∈ U then w i * (c1 - c0) else 0) + w i * g' i) :=
                Finset.sum_congr rfl fun i _ => by rw [hg_decomp i]; split_ifs <;> ring
            _ = _ := by
                simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter,
                  show Finset.univ.filter (fun i => i ∈ U) = U by ext i; simp]; ring
        rw [hsum_m, hsum_w, hm_sum]; linarith

/-- **`Theorem 3A-2(1a)` — Closure Under Series Composition `P1 ⊕ P2`.** -/
theorem strongQuadSionPE_series {n1 n2 : ℕ} (P1 : OrientedDigraph n1) (P2 : OrientedDigraph n2)
    (h1 : StrongQuadSionPE P1) (h2 : StrongQuadSionPE P2) :
    StrongQuadSionPE (posetSeries P1 P2) := by
  intro w hw s hs M hM0 hMle
  let w1 : Fin n1 → ℝ := fun i => w (finSumFinEquiv (Sum.inl i))
  let w2 : Fin n2 → ℝ := fun j => w (finSumFinEquiv (Sum.inr j))
  have hw1 : ∀ i, 0 < w1 i := fun i => hw _
  have hw2 : ∀ j, 0 < w2 j := fun j => hw _
  let W1 := ∑ i : Fin n1, w1 i
  let W2 := ∑ j : Fin n2, w2 j
  have hW_eq : ∑ a : Fin (n1 + n2), w a = W1 + W2 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hW1_nn : 0 ≤ W1 := Finset.sum_nonneg fun i _ => (hw1 i).le
  have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun j _ => (hw2 j).le
  let M1 : ℝ := if M ≤ (1 + s) * W2 then 0 else M - (1 + s) * W2
  let M2 : ℝ := if M ≤ (1 + s) * W2 then M else (1 + s) * W2
  have hM_add : M1 + M2 = M := by dsimp only [M1, M2]; split_ifs <;> ring
  have hM1_bd : 0 ≤ M1 ∧ M1 ≤ (1 + s) * W1 := by
    rw [hW_eq] at hMle; dsimp only [M1]; split_ifs <;> constructor <;> nlinarith
  have hM2_bd : 0 ≤ M2 ∧ M2 ≤ (1 + s) * W2 := by
    dsimp only [M2]; split_ifs <;> constructor <;> nlinarith
  obtain ⟨m1, hm1_bd, hm1_sum, hm1_up, hm1_C, hm1_Q⟩ := h1 w1 hw1 s hs M1 hM1_bd.1 hM1_bd.2
  obtain ⟨m2, hm2_bd, hm2_sum, hm2_up, hm2_C, hm2_Q⟩ := h2 w2 hw2 s hs M2 hM2_bd.1 hM2_bd.2
  let m : Fin (n1 + n2) → ℝ := fun a =>
    match finSumFinEquiv.symm a with | Sum.inl i => m1 i | Sum.inr j => m2 j
  have hm_sum : ∑ a : Fin (n1 + n2), m a = M := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [m, Equiv.symm_apply_apply]; rw [hm1_sum, hm2_sum, hM_add]
  refine ⟨m, fun a => by
      have ha : w a = match finSumFinEquiv.symm a with | Sum.inl i => w1 i | Sum.inr j => w2 j := by
        have hinv := finSumFinEquiv.apply_symm_apply a
        cases h : finSumFinEquiv.symm a with
        | inl i => dsimp only [w1]; rw [h] at hinv; exact congrArg w hinv.symm
        | inr j => dsimp only [w2]; rw [h] at hinv; exact congrArg w hinv.symm
      rw [ha]; dsimp only [m]
      cases finSumFinEquiv.symm a with
      | inl i => exact hm1_bd i
      | inr j => exact hm2_bd j,
    hm_sum, ?_, ?_, ?_⟩
  · -- Up-set dominance
    intro U hU
    let U1 : Finset (Fin n1) := Finset.univ.filter fun i => finSumFinEquiv (Sum.inl i) ∈ U
    let U2 : Finset (Fin n2) := Finset.univ.filter fun j => finSumFinEquiv (Sum.inr j) ∈ U
    have hsplit_m : ∑ a ∈ U, m a = (∑ i ∈ U1, m1 i) + ∑ j ∈ U2, m2 j := by
      have h1 : ∑ a ∈ U, m a = ∑ a, if a ∈ U then m a else 0 := by
        rw [← Finset.sum_filter]; simp
      rw [h1, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [m, U1, U2, Equiv.symm_apply_apply]
      rw [Finset.sum_filter, Finset.sum_filter]
    have hsplit_w : ∑ a ∈ U, w a = (∑ i ∈ U1, w1 i) + ∑ j ∈ U2, w2 j := by
      have h1 : ∑ a ∈ U, w a = ∑ a, if a ∈ U then w a else 0 := by
        rw [← Finset.sum_filter]; simp
      rw [h1, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [w1, w2, U1, U2]
      rw [Finset.sum_filter, Finset.sum_filter]
    have hU1_up : IsUpSet P1 U1 := fun x hx y hyx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hx).2 _ (by simp [posetSeries, hyx])⟩
    have hU2_up : IsUpSet P2 U2 := fun x hx y hyx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hx).2 _ (by simp [posetSeries, hyx])⟩
    rw [hsplit_m, hsplit_w, hW_eq]
    by_cases hU2e : U2 = ∅
    · rw [hU2e]; simp only [Finset.sum_empty, add_zero]
      have hlam1_le : M1 / W1 ≤ M / (W1 + W2) := by
        by_cases hW1z : W1 = 0
        · have : ∑ i ∈ U1, w1 i = 0 := Finset.sum_eq_zero fun i _ =>
            le_antisymm ((Finset.single_le_sum (fun k _ => (hw1 k).le) (Finset.mem_univ i)).trans_eq hW1z) (hw1 i).le
          have : ∑ i ∈ U1, m1 i ≤ 0 := by simpa [this] using hm1_up U1 hU1_up
          rw [hW1z]; simp; exact div_nonneg hM0 (by linarith)
        · have hW1p : 0 < W1 := lt_of_le_of_ne hW1_nn (Ne.symm hW1z)
          have hWp : 0 < W1 + W2 := by linarith
          rw [div_le_div_iff₀ hW1p hWp]
          dsimp only [M1]; split_ifs with hbr
          · nlinarith
          · nlinarith
      calc ∑ i ∈ U1, m1 i ≤ (M1 / W1) * ∑ i ∈ U1, w1 i := hm1_up U1 hU1_up
        _ ≤ (M / (W1 + W2)) * ∑ i ∈ U1, w1 i :=
              mul_le_mul_of_nonneg_right hlam1_le (Finset.sum_nonneg fun i _ => (hw1 i).le)
    · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hU2e
      have hU1_univ : U1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hj0).2 _ (by simp [posetSeries])⟩
      rw [hU1_univ, hm1_sum]
      have hU2_le : ∑ j ∈ U2, w2 j ≤ W2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (hw2 j).le
      have h1 := hm2_up U2 hU2_up
      by_cases hW2z : W2 = 0
      · have hU2w0 : ∑ j ∈ U2, w2 j = 0 := le_antisymm (hU2_le.trans_eq hW2z) (Finset.sum_nonneg fun j _ => (hw2 j).le)
        have hM2z : M2 = 0 := le_antisymm (by simpa [hW2z] using hM2_bd.2) hM2_bd.1
        have hm2z : ∑ j ∈ U2, m2 j ≤ 0 := by simpa [hU2w0] using h1
        rw [hW2z, hU2w0, add_zero]
        have hM1M : M1 = M := by linarith
        by_cases hW1z : W1 = 0
        · have hM0' : M = 0 := le_antisymm (by rw [hW_eq, hW1z, hW2z] at hMle; linarith) hM0
          simp [hW1z, hM1M, hM0', hm2z]
        · rw [div_mul_cancel₀ _ hW1z]; linarith
      · have hW2p : 0 < W2 := lt_of_le_of_ne hW2_nn (Ne.symm hW2z)
        have hWp : 0 < W1 + W2 := by linarith
        have hlam_le_2 : M / (W1 + W2) ≤ M2 / W2 := by
          rw [div_le_div_iff₀ hWp hW2p]
          dsimp only [M2]; split_ifs with hbr
          · nlinarith
          · nlinarith
        have haux : M1 + (M2 / W2) * ∑ j ∈ U2, w2 j ≤ (M / (W1 + W2)) * (W1 + ∑ j ∈ U2, w2 j) := by
          have hdiff : (M / (W1 + W2)) * (W1 + ∑ j ∈ U2, w2 j) - (M1 + (M2 / W2) * ∑ j ∈ U2, w2 j) =
              (M2 / W2 - M / (W1 + W2)) * (W2 - ∑ j ∈ U2, w2 j) := by
            have hWne := hWp.ne'; have h2ne := hW2p.ne'
            field_simp [hWne, h2ne]; rw [← hM_add]; ring
          nlinarith
        linarith
  · -- Universal `R(P1 ⊕ P2)` cone: all cross-pairs vanish!
    intro C hC
    let C1 : Matrix (Fin n1) (Fin n1) ℝ := Matrix.of fun i j => C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
    let C2 : Matrix (Fin n2) (Fin n2) ℝ := Matrix.of fun i j => C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
    have hC1 : IsotoneSkewConeR P1 C1 :=
      ⟨fun i j => hC.1 _ _, fun u v huv => hC.2.1 _ _ (by simp [posetSeries, huv]),
       fun u v z huv h1 h2 h3 h4 h5 h6 => hC.2.2 _ _ _ (by simp [posetSeries, huv])
         (fun h => h1 (Sum.inl.inj (finSumFinEquiv.injective h)))
         (fun h => h2 (Sum.inl.inj (finSumFinEquiv.injective h)))
         (by simp [posetSeries, h3]) (by simp [posetSeries, h4])
         (by simp [posetSeries, h5]) (by simp [posetSeries, h6])⟩
    have hC2 : IsotoneSkewConeR P2 C2 :=
      ⟨fun i j => hC.1 _ _, fun u v huv => hC.2.1 _ _ (by simp [posetSeries, huv]),
       fun u v z huv h1 h2 h3 h4 h5 h6 => hC.2.2 _ _ _ (by simp [posetSeries, huv])
         (fun h => h1 (Sum.inr.inj (finSumFinEquiv.injective h)))
         (fun h => h2 (Sum.inr.inj (finSumFinEquiv.injective h)))
         (by simp [posetSeries, h3]) (by simp [posetSeries, h4])
         (by simp [posetSeries, h5]) (by simp [posetSeries, h6])⟩
    have hsum_eq : ∑ a : Fin (n1 + n2), ∑ b : Fin (n1 + n2), m a * C a b * w b =
        (∑ i : Fin n1, ∑ j : Fin n1, m1 i * C1 i j * w1 j) +
        (∑ i : Fin n2, ∑ j : Fin n2, m2 i * C2 i j * w2 j) := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        have h0 : ∑ j : Fin n2, m (finSumFinEquiv (Sum.inl i)) *
            C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) *
            w (finSumFinEquiv (Sum.inr j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hC.2.1 _ _ (by simp [posetSeries])]; ring
        rw [h0, add_zero]; simp [m, C1, w1]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        have h0 : ∑ j : Fin n1, m (finSumFinEquiv (Sum.inr i)) *
            C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) *
            w (finSumFinEquiv (Sum.inl j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [hC.1 _ _, hC.2.1 _ _ (by simp [posetSeries])]; ring
        rw [h0, zero_add]; simp [m, C2, w2]
    rw [hsum_eq]; linarith [hm1_C C1 hC1, hm2_C C2 hC2]
  · -- Strong quadratic: cross-edges contribute `-(W1 - M1) * (W2 - M2)` identically!
    have hQ_eq : posetQuadQ (posetSeries P1 P2) w s m =
        posetQuadQ P1 w1 s m1 + posetQuadQ P2 w2 s m2 - (W1 - M1) * (W2 - M2) := by
      unfold posetQuadQ
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      have hL : ∑ i : Fin n1, ∑ b : Fin (n1 + n2),
          (if (posetSeries P1 P2).adj (finSumFinEquiv (Sum.inl i)) b = true then
            m b * w (finSumFinEquiv (Sum.inl i)) - s * m (finSumFinEquiv (Sum.inl i)) * w b -
              w (finSumFinEquiv (Sum.inl i)) * w b else 0) =
          (∑ i : Fin n1, ∑ j : Fin n1, if P1.adj i j = true then m1 j * w1 i - s * m1 i * w1 j - w1 i * w1 j else 0) +
          (M2 * W1 - s * M1 * W2 - W1 * W2) := by
        have hcross : ∑ i : Fin n1, ∑ j : Fin n2, (m2 j * w1 i - s * m1 i * w2 j - w1 i * w2 j) =
            M2 * W1 - s * M1 * W2 - W1 * W2 := by
          simp_rw [Finset.sum_sub_distrib]
          have ha : ∑ i : Fin n1, ∑ j : Fin n2, m2 j * w1 i = M2 * W1 := by
            have h := (Finset.sum_mul_sum Finset.univ Finset.univ w1 m2).symm
            rw [show ∑ i : Fin n1, ∑ j : Fin n2, m2 j * w1 i = ∑ i, ∑ j, w1 i * m2 j from
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _, h, hm2_sum]
            ring
          have hb : ∑ i : Fin n1, ∑ j : Fin n2, s * m1 i * w2 j = s * M1 * W2 := by
            rw [(Finset.sum_mul_sum Finset.univ Finset.univ (fun i => s * m1 i) w2).symm,
              ← Finset.mul_sum, hm1_sum]
          have hc : ∑ i : Fin n1, ∑ j : Fin n2, w1 i * w2 j = W1 * W2 :=
            (Finset.sum_mul_sum Finset.univ Finset.univ w1 w2).symm
          rw [ha, hb, hc]
        rw [← hcross, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        simp [posetSeries, m, w1, w2]
      have hR : ∑ i : Fin n2, ∑ b : Fin (n1 + n2),
          (if (posetSeries P1 P2).adj (finSumFinEquiv (Sum.inr i)) b = true then
            m b * w (finSumFinEquiv (Sum.inr i)) - s * m (finSumFinEquiv (Sum.inr i)) * w b -
              w (finSumFinEquiv (Sum.inr i)) * w b else 0) =
          ∑ i : Fin n2, ∑ j : Fin n2, if P2.adj i j = true then m2 j * w2 i - s * m2 i * w2 j - w2 i * w2 j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        simp [posetSeries, m, w2]
      rw [hL, hR]
      have hbranch : M2 * W1 - s * M1 * W2 - W1 * W2 = -(W1 - M1) * (W2 - M2) := by
        by_cases hbr : M ≤ (1 + s) * W2
        · have hM10 : M1 = 0 := by simp [M1, hbr]
          rw [hM10]; ring
        · have hM2e : M2 = (1 + s) * W2 := by simp [M2, hbr]
          rw [hM2e]; ring
      linarith
    have hsq_eq : ∑ a : Fin (n1 + n2), (m a - w a) ^ 2 =
        (∑ i : Fin n1, (m1 i - w1 i) ^ 2) + ∑ j : Fin n2, (m2 j - w2 j) ^ 2 := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp [m, w1, w2]
    rw [hQ_eq, hsq_eq, hW_eq, ← hM_add]; linarith

/-- **`Theorem 3A-2(1b)` — Closure Under Parallel Composition `P1 ⊔ P2`.** -/
theorem strongQuadSionPE_parallel {n1 n2 : ℕ} (P1 : OrientedDigraph n1) (P2 : OrientedDigraph n2)
    (h1 : StrongQuadSionPE P1) (h2 : StrongQuadSionPE P2) :
    StrongQuadSionPE (posetParallel P1 P2) := by
  intro w hw s hs M hM0 hMle
  let w1 : Fin n1 → ℝ := fun i => w (finSumFinEquiv (Sum.inl i))
  let w2 : Fin n2 → ℝ := fun j => w (finSumFinEquiv (Sum.inr j))
  have hw1 : ∀ i, 0 < w1 i := fun i => hw _
  have hw2 : ∀ j, 0 < w2 j := fun j => hw _
  let W1 := ∑ i : Fin n1, w1 i
  let W2 := ∑ j : Fin n2, w2 j
  have hW_eq : ∑ a : Fin (n1 + n2), w a = W1 + W2 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hW1_nn : 0 ≤ W1 := Finset.sum_nonneg fun i _ => (hw1 i).le
  have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun j _ => (hw2 j).le
  let lam := M / (W1 + W2)
  have hlam0 : 0 ≤ lam := div_nonneg hM0 (by linarith)
  have hlam_le : lam ≤ 1 + s := by
    by_cases hWz : W1 + W2 = 0
    · dsimp only [lam]; rw [hWz, div_zero]; linarith
    · dsimp only [lam]; rw [div_le_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm hWz))]; rw [hW_eq] at hMle; linarith
  let M1 := lam * W1; let M2 := lam * W2
  have hM_add : M1 + M2 = M := by
    by_cases hWz : W1 + W2 = 0
    · have : M = 0 := le_antisymm (by rw [hW_eq, hWz, mul_zero] at hMle; linarith) hM0; simp [M1, M2, lam, hWz, this]
    · dsimp only [M1, M2, lam]; field_simp [hWz]
  obtain ⟨m1, hm1_bd, hm1_sum, hm1_up, hm1_C, hm1_Q⟩ := h1 w1 hw1 s hs M1
    (mul_nonneg hlam0 hW1_nn) (by nlinarith)
  obtain ⟨m2, hm2_bd, hm2_sum, hm2_up, hm2_C, hm2_Q⟩ := h2 w2 hw2 s hs M2
    (mul_nonneg hlam0 hW2_nn) (by nlinarith)
  let m : Fin (n1 + n2) → ℝ := fun a =>
    match finSumFinEquiv.symm a with | Sum.inl i => m1 i | Sum.inr j => m2 j
  have hM1_lam : ∀ U1 : Finset (Fin n1), IsUpSet P1 U1 → ∑ i ∈ U1, m1 i ≤ lam * ∑ i ∈ U1, w1 i := by
    intro U1 hU1; by_cases hW1z : W1 = 0
    · have : ∑ i ∈ U1, w1 i = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm ((Finset.single_le_sum (fun k _ => (hw1 k).le) (Finset.mem_univ i)).trans_eq hW1z) (hw1 i).le
      simpa [this] using hm1_up U1 hU1
    · have h := hm1_up U1 hU1
      change ∑ i ∈ U1, m1 i ≤ (M1 / W1) * ∑ i ∈ U1, w1 i at h
      rwa [show M1 / W1 = lam from mul_div_cancel_right₀ lam hW1z] at h
  have hM2_lam : ∀ U2 : Finset (Fin n2), IsUpSet P2 U2 → ∑ j ∈ U2, m2 j ≤ lam * ∑ j ∈ U2, w2 j := by
    intro U2 hU2; by_cases hW2z : W2 = 0
    · have : ∑ j ∈ U2, w2 j = 0 := Finset.sum_eq_zero fun j _ =>
        le_antisymm ((Finset.single_le_sum (fun k _ => (hw2 k).le) (Finset.mem_univ j)).trans_eq hW2z) (hw2 j).le
      simpa [this] using hm2_up U2 hU2
    · have h := hm2_up U2 hU2
      change ∑ j ∈ U2, m2 j ≤ (M2 / W2) * ∑ j ∈ U2, w2 j at h
      rwa [show M2 / W2 = lam from mul_div_cancel_right₀ lam hW2z] at h
  refine ⟨m, fun a => by
      have ha : w a = match finSumFinEquiv.symm a with | Sum.inl i => w1 i | Sum.inr j => w2 j := by
        have hinv := finSumFinEquiv.apply_symm_apply a
        cases h : finSumFinEquiv.symm a with
        | inl i => dsimp only [w1]; rw [h] at hinv; exact congrArg w hinv.symm
        | inr j => dsimp only [w2]; rw [h] at hinv; exact congrArg w hinv.symm
      rw [ha]; dsimp only [m]
      cases finSumFinEquiv.symm a with
      | inl i => exact hm1_bd i
      | inr j => exact hm2_bd j,
    by rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp [m, hm1_sum, hm2_sum, hM_add],
    ?_, ?_, ?_⟩
  · intro U hU
    let U1 : Finset (Fin n1) := Finset.univ.filter fun i => finSumFinEquiv (Sum.inl i) ∈ U
    let U2 : Finset (Fin n2) := Finset.univ.filter fun j => finSumFinEquiv (Sum.inr j) ∈ U
    have hsplit_m : ∑ a ∈ U, m a = (∑ i ∈ U1, m1 i) + ∑ j ∈ U2, m2 j := by
      have h1 : ∑ a ∈ U, m a = ∑ a, if a ∈ U then m a else 0 := by rw [← Finset.sum_filter]; simp
      rw [h1, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [m, U1, U2, Equiv.symm_apply_apply]; rw [Finset.sum_filter, Finset.sum_filter]
    have hsplit_w : ∑ a ∈ U, w a = (∑ i ∈ U1, w1 i) + ∑ j ∈ U2, w2 j := by
      have h1 : ∑ a ∈ U, w a = ∑ a, if a ∈ U then w a else 0 := by rw [← Finset.sum_filter]; simp
      rw [h1, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [w1, w2, U1, U2]; rw [Finset.sum_filter, Finset.sum_filter]
    have hU1_up : IsUpSet P1 U1 := fun x hx y hyx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hx).2 _ (by simp [posetParallel, hyx])⟩
    have hU2_up : IsUpSet P2 U2 := fun x hx y hyx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hx).2 _ (by simp [posetParallel, hyx])⟩
    rw [hsplit_m, hsplit_w, hW_eq]; change _ ≤ lam * _; linarith [hM1_lam U1 hU1_up, hM2_lam U2 hU2_up]
  · intro C hC
    let C1 : Matrix (Fin n1) (Fin n1) ℝ := Matrix.of fun i j => C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
    let C2 : Matrix (Fin n2) (Fin n2) ℝ := Matrix.of fun i j => C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
    have hC1 : IsotoneSkewConeR P1 C1 :=
      ⟨fun i j => hC.1 _ _, fun u v huv => hC.2.1 _ _ (by simp [posetParallel, huv]),
       fun u v z huv h1 h2 h3 h4 h5 h6 => hC.2.2 _ _ _ (by simp [posetParallel, huv])
         (fun h => h1 (Sum.inl.inj (finSumFinEquiv.injective h)))
         (fun h => h2 (Sum.inl.inj (finSumFinEquiv.injective h)))
         (by simp [posetParallel, h3]) (by simp [posetParallel, h4])
         (by simp [posetParallel, h5]) (by simp [posetParallel, h6])⟩
    have hC2 : IsotoneSkewConeR P2 C2 :=
      ⟨fun i j => hC.1 _ _, fun u v huv => hC.2.1 _ _ (by simp [posetParallel, huv]),
       fun u v z huv h1 h2 h3 h4 h5 h6 => hC.2.2 _ _ _ (by simp [posetParallel, huv])
         (fun h => h1 (Sum.inr.inj (finSumFinEquiv.injective h)))
         (fun h => h2 (Sum.inr.inj (finSumFinEquiv.injective h)))
         (by simp [posetParallel, h3]) (by simp [posetParallel, h4])
         (by simp [posetParallel, h5]) (by simp [posetParallel, h6])⟩
    have hcross1 : ∑ i : Fin n1, ∑ j : Fin n2,
        m1 i * C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j ≤
        lam * ∑ i : Fin n1, ∑ j : Fin n2,
          w1 i * C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j := by
      let f : Fin n1 → ℝ := fun i => ∑ j : Fin n2, C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j
      have hf_iso : ∀ u v : Fin n1, P1.adj u v = true → f v ≤ f u := fun u v huv =>
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (hC.2.2 _ _ _ (by simp [posetParallel, huv])
            (fun h => by cases finSumFinEquiv.injective h)
            (fun h => by cases finSumFinEquiv.injective h)
            (by simp [posetParallel]) (by simp [posetParallel])
            (by simp [posetParallel]) (by simp [posetParallel])) (hw2 j).le
      have h1_le := s21_upset_isotone_le P1 w1 m1 lam hm1_sum hM1_lam f hf_iso
      have heq : ∑ i : Fin n1, m1 i * f i = ∑ i : Fin n1, ∑ j : Fin n2,
          m1 i * C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j :=
        Finset.sum_congr rfl fun i _ => by simp only [f, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have heqw : ∑ i : Fin n1, w1 i * f i = ∑ i : Fin n1, ∑ j : Fin n2,
          w1 i * C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j :=
        Finset.sum_congr rfl fun i _ => by simp only [f, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rwa [heq, heqw] at h1_le
    have hcross2 : ∑ i : Fin n2, ∑ j : Fin n1,
        m2 i * C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j ≤
        lam * ∑ i : Fin n2, ∑ j : Fin n1,
          w2 i * C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j := by
      let g : Fin n2 → ℝ := fun i => ∑ j : Fin n1, C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j
      have hg_iso : ∀ u v : Fin n2, P2.adj u v = true → g v ≤ g u := fun u v huv =>
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (hC.2.2 _ _ _ (by simp [posetParallel, huv])
            (fun h => by cases finSumFinEquiv.injective h)
            (fun h => by cases finSumFinEquiv.injective h)
            (by simp [posetParallel]) (by simp [posetParallel])
            (by simp [posetParallel]) (by simp [posetParallel])) (hw1 j).le
      have h2_le := s21_upset_isotone_le P2 w2 m2 lam hm2_sum hM2_lam g hg_iso
      have heq : ∑ i : Fin n2, m2 i * g i = ∑ i : Fin n2, ∑ j : Fin n1,
          m2 i * C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j :=
        Finset.sum_congr rfl fun i _ => by simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have heqw : ∑ i : Fin n2, w2 i * g i = ∑ i : Fin n2, ∑ j : Fin n1,
          w2 i * C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j :=
        Finset.sum_congr rfl fun i _ => by simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rwa [heq, heqw] at h2_le
    have hcancel : (∑ i : Fin n1, ∑ j : Fin n2,
        w1 i * C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j) +
      (∑ i : Fin n2, ∑ j : Fin n1,
        w2 i * C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j) = 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [hC.1 (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))]; ring
    have hcross_le : (∑ i : Fin n1, ∑ j : Fin n2,
        m1 i * C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j) +
      (∑ i : Fin n2, ∑ j : Fin n1,
        m2 i * C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j) ≤ 0 := by
      have hlam0c : lam * ((∑ i : Fin n1, ∑ j : Fin n2,
          w1 i * C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j) +
        (∑ i : Fin n2, ∑ j : Fin n1,
          w2 i * C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j)) = 0 := by
        rw [hcancel, mul_zero]
      linarith [hcross1, hcross2, hlam0c]
    have hsum_eq : ∑ a : Fin (n1 + n2), ∑ b : Fin (n1 + n2), m a * C a b * w b =
        (∑ i : Fin n1, ∑ j : Fin n1, m1 i * C1 i j * w1 j) +
        (∑ i : Fin n2, ∑ j : Fin n2, m2 i * C2 i j * w2 j) +
        (∑ i : Fin n1, ∑ j : Fin n2, m1 i * C (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) * w2 j) +
        (∑ i : Fin n2, ∑ j : Fin n1, m2 i * C (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) * w1 j) := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp_rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
      simp only [m, Equiv.symm_apply_apply, C1, C2, w1, w2, Matrix.of_apply]; ring
    rw [hsum_eq]
    linarith [hm1_C C1 hC1, hm2_C C2 hC2, hcross_le]
  · have hQ_eq : posetQuadQ (posetParallel P1 P2) w s m =
        posetQuadQ P1 w1 s m1 + posetQuadQ P2 w2 s m2 := by
      unfold posetQuadQ
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp [posetParallel, m, w1]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp [posetParallel, m, w2]
    have hsq_eq : ∑ a : Fin (n1 + n2), (m a - w a) ^ 2 =
        (∑ i : Fin n1, (m1 i - w1 i) ^ 2) + ∑ j : Fin n2, (m2 j - w2 j) ^ 2 := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp [m, w1, w2]
    have hprod_nn : 0 ≤ (M1 - W1) * (M2 - W2) := by
      have : (M1 - W1) * (M2 - W2) = (lam - 1) ^ 2 * (W1 * W2) := by dsimp only [M1, M2]; ring
      rw [this]; positivity
    rw [hQ_eq, hsq_eq, hW_eq, ← hM_add]; linarith

/-- General modular (lexicographic) substitution `P[Q_1, …, Q_k]` on `Fin (Fintype.card (Σ r, Fin (sz r)))`. -/
private def modAdj {k : ℕ} (P : OrientedDigraph k) (sz : Fin k → ℕ)
    (Q : ∀ r : Fin k, OrientedDigraph (sz r))
    (p q : Σ r : Fin k, Fin (sz r)) : Bool :=
  if h : p.1 = q.1 then (Q p.1).adj p.2 (h ▸ q.2) else P.adj p.1 q.1

noncomputable def modSubst {k : ℕ} (P : OrientedDigraph k) (sz : Fin k → ℕ)
    (Q : ∀ r : Fin k, OrientedDigraph (sz r)) :
    OrientedDigraph (Fintype.card (Σ r : Fin k, Fin (sz r))) :=
  let e := Fintype.equivFin (Σ r : Fin k, Fin (sz r))
  { adj := fun a b => modAdj P sz Q (e.symm a) (e.symm b)
    irrefl := fun a => by dsimp only [modAdj]; rw [dite_eq_left rfl]; exact (Q _).irrefl _
    antisymm := fun a b hab => by
      generalize e.symm a = p at hab ⊢
      generalize e.symm b = q at hab ⊢
      rcases p with ⟨r1, i1⟩; rcases q with ⟨r2, i2⟩
      dsimp only [modAdj] at hab ⊢
      by_cases h : r1 = r2
      · subst h; rw [dite_eq_left rfl] at hab; rw [dite_eq_left rfl]; exact (Q r1).antisymm i1 i2 hab
      · rw [dite_eq_right h] at hab; rw [dite_eq_right (Ne.symm h)]; exact P.antisymm r1 r2 hab }

private lemma modSubst_adj_apply {k : ℕ} (P : OrientedDigraph k) (sz : Fin k → ℕ)
    (Q : ∀ r : Fin k, OrientedDigraph (sz r))
    (r q : Fin k) (i : Fin (sz r)) (j : Fin (sz q)) :
    (modSubst P sz Q).adj (Fintype.equivFin (Σ r : Fin k, Fin (sz r)) ⟨r, i⟩)
      (Fintype.equivFin (Σ r : Fin k, Fin (sz r)) ⟨q, j⟩) =
    if h : r = q then (Q r).adj i (h ▸ j) else P.adj r q := by
  change modAdj P sz Q ((Fintype.equivFin _).symm (Fintype.equivFin _ ⟨r, i⟩))
    ((Fintype.equivFin _).symm (Fintype.equivFin _ ⟨q, j⟩)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

lemma modSubst_isTransitive {k : ℕ} {P : OrientedDigraph k} {sz : Fin k → ℕ}
    {Q : ∀ r : Fin k, OrientedDigraph (sz r)}
    (hP : P.IsTransitive) (hQ : ∀ r, (Q r).IsTransitive) :
    (modSubst P sz Q).IsTransitive := by
  intro a b c hab hbc
  let e := Fintype.equivFin (Σ r : Fin k, Fin (sz r))
  rcases ha : e.symm a with ⟨r1, i1⟩; rcases hb : e.symm b with ⟨r2, i2⟩; rcases hc : e.symm c with ⟨r3, i3⟩
  have ea : a = e ⟨r1, i1⟩ := by rw [← ha, Equiv.apply_symm_apply]
  have eb : b = e ⟨r2, i2⟩ := by rw [← hb, Equiv.apply_symm_apply]
  have ec : c = e ⟨r3, i3⟩ := by rw [← hc, Equiv.apply_symm_apply]
  rw [ea, eb, modSubst_adj_apply] at hab
  rw [eb, ec, modSubst_adj_apply] at hbc
  rw [ea, ec, modSubst_adj_apply]
  by_cases h12 : r1 = r2
  · subst h12; simp only at hab
    by_cases h23 : r1 = r3
    · subst h23; simp only at hbc ⊢; exact hQ r1 i1 i2 i3 hab hbc
    · simp only [dite_eq_right h23] at hbc ⊢; exact hbc
  · simp only [dite_eq_right h12] at hab
    by_cases h23 : r2 = r3
    · subst h23; simp only [dite_eq_right h12]; exact hab
    · simp only [dite_eq_right h23] at hbc
      by_cases h13 : r1 = r3
      · subst h13; exfalso; rw [P.antisymm r1 r2 hab] at hbc; cases hbc
      · simp only [dite_eq_right h13]; exact hP r1 r2 r3 hab hbc

/-- **`Theorem 3A-2(1c)` — Closure Under General Modular Substitution `P[Q_1, …, Q_k]`!** -/
theorem strongQuadSionPE_modular_subst {k : ℕ} (P : OrientedDigraph k) (sz : Fin k → ℕ)
    (hpos : ∀ r : Fin k, 0 < sz r) (Q : ∀ r : Fin k, OrientedDigraph (sz r))
    (hP : StrongQuadSionPE P) (hQ : ∀ r, StrongQuadSionPE (Q r)) :
    StrongQuadSionPE (modSubst P sz Q) := by
  let e := Fintype.equivFin (Σ r : Fin k, Fin (sz r))
  intro w hw s hs M hM0 hMle
  let wr : ∀ r : Fin k, Fin (sz r) → ℝ := fun r i => w (e ⟨r, i⟩)
  let Wmod : Fin k → ℝ := fun r => ∑ i : Fin (sz r), wr r i
  have hWmod_pos : ∀ r, 0 < Wmod r := fun r =>
    Finset.sum_pos (fun i _ => hw _) ⟨⟨0, hpos r⟩, Finset.mem_univ _⟩
  have hW_tot : ∑ a, w a = ∑ r : Fin k, Wmod r := by
    rw [← e.sum_comp, Fintype.sum_sigma]
  have hMle' : M ≤ (1 + s) * ∑ r : Fin k, Wmod r := hW_tot ▸ hMle
  obtain ⟨Mmod, hMm_bd, hMm_sum, hMm_up, hMm_C, hMm_Q⟩ := hP Wmod hWmod_pos s hs M hM0 hMle'
  have hex_r : ∀ r : Fin k, ∃ mr : Fin (sz r) → ℝ,
      (∀ i, 0 ≤ mr i ∧ mr i ≤ (1 + s) * wr r i) ∧
      (∑ i, mr i = Mmod r) ∧
      (∀ U : Finset (Fin (sz r)), IsUpSet (Q r) U → ∑ i ∈ U, mr i ≤ (Mmod r / Wmod r) * ∑ i ∈ U, wr r i) ∧
      (∀ C : Matrix (Fin (sz r)) (Fin (sz r)) ℝ, IsotoneSkewConeR (Q r) C →
        0 ≤ -(∑ i, ∑ j, mr i * C i j * wr r j)) ∧
      ((1 / 2 : ℝ) * (∑ i, (mr i - wr r i) ^ 2) - (1 / 2 : ℝ) * (Mmod r - Wmod r) ^ 2 ≤
        posetQuadQ (Q r) (wr r) s mr) :=
    fun r => hQ r (wr r) (fun i => hw _) s hs (Mmod r) (hMm_bd r).1 (hMm_bd r).2
  choose mr hmr_bd hmr_sum hmr_up hmr_C hmr_Q using hex_r
  let m : Fin (Fintype.card (Σ r, Fin (sz r))) → ℝ := fun a => mr (e.symm a).1 (e.symm a).2
  have hm_app : ∀ (r : Fin k) (i : Fin (sz r)), m (e ⟨r, i⟩) = mr r i := fun r i => by
    dsimp only [m]; rw [e.symm_apply_apply]
  have hm_sum : ∑ a, m a = M := by
    rw [← e.sum_comp, Fintype.sum_sigma]; simp_rw [hm_app, hmr_sum]; exact hMm_sum
  refine ⟨m, fun a => by
      have ha : w a = wr (e.symm a).1 (e.symm a).2 := by
        dsimp only [wr]; simp only [Sigma.eta, Equiv.apply_symm_apply]
      rw [ha]; exact hmr_bd (e.symm a).1 (e.symm a).2,
    hm_sum, ?_, ?_, ?_⟩
  · -- Up-set dominance
    intro U hU
    let Ur : ∀ r : Fin k, Finset (Fin (sz r)) := fun r => Finset.univ.filter fun i => e ⟨r, i⟩ ∈ U
    have hUr_up : ∀ r, IsUpSet (Q r) (Ur r) := fun r x hx y hyx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hx).2 _ (by
        rw [modSubst_adj_apply, dite_eq_left rfl]; exact hyx)⟩
    let α : Fin k → ℝ := fun r => (∑ i ∈ Ur r, wr r i) / Wmod r
    have hα_iso : ∀ q r : Fin k, P.adj q r = true → α r ≤ α q := fun q r hqr => by
      by_cases hre : Ur r = ∅
      · simp only [α, hre, Finset.sum_empty, zero_div]
        exact div_nonneg (Finset.sum_nonneg fun i _ => (hw _).le) (hWmod_pos q).le
      · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hre
        have hUq_univ : Ur q = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hi0).2 _ (by
            have hne : q ≠ r := fun h => by subst h; rw [P.irrefl] at hqr; cases hqr
            rw [modSubst_adj_apply, dite_eq_right hne]; exact hqr)⟩
        have h1 : α q = 1 := by simp only [α, hUq_univ]; exact div_self (hWmod_pos q).ne'
        rw [h1]; dsimp only [α]; rw [div_le_one (hWmod_pos r)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (hw _).le
    have hsum_mU : ∑ a ∈ U, m a = ∑ r : Fin k, ∑ i ∈ Ur r, mr r i := by
      have h1 : ∑ a ∈ U, m a = ∑ a, if a ∈ U then m a else 0 := by rw [← Finset.sum_filter]; simp
      rw [h1, ← e.sum_comp, Fintype.sum_sigma]
      simp_rw [hm_app]; simp only [Ur]; exact Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
    have hsum_wU : ∑ a ∈ U, w a = ∑ r : Fin k, ∑ i ∈ Ur r, wr r i := by
      have h1 : ∑ a ∈ U, w a = ∑ a, if a ∈ U then w a else 0 := by rw [← Finset.sum_filter]; simp
      rw [h1, ← e.sum_comp, Fintype.sum_sigma]; simp [wr, Ur, Finset.sum_filter]
    have hle1 : ∑ r : Fin k, ∑ i ∈ Ur r, mr r i ≤ ∑ r : Fin k, Mmod r * α r :=
      Finset.sum_le_sum fun r _ =>
        calc ∑ i ∈ Ur r, mr r i ≤ (Mmod r / Wmod r) * ∑ i ∈ Ur r, wr r i := hmr_up r (Ur r) (hUr_up r)
          _ = Mmod r * α r := by dsimp only [α]; ring
    have hle2 := s21_upset_isotone_le P Wmod Mmod (M / ∑ r, Wmod r)
      (by
        rw [hMm_sum]
        by_cases hWz : ∑ r, Wmod r = 0
        · rw [hWz, mul_zero]; rw [hWz, mul_zero] at hMle'; linarith
        · exact (div_mul_cancel₀ M hWz).symm)
      hMm_up α hα_iso
    have hWα : ∑ r : Fin k, Wmod r * α r = ∑ r : Fin k, ∑ i ∈ Ur r, wr r i :=
      Finset.sum_congr rfl fun r _ => mul_div_cancel₀ _ (hWmod_pos r).ne'
    rw [hsum_mU, hsum_wU, hW_tot]
    rw [hWα] at hle2
    exact hle1.trans hle2
  · -- Universal `R(P[Q_1, …, Q_k])` cone via module-averaged `Cbar ∈ R(P)`!
    intro C hC
    let Cr : ∀ r : Fin k, Matrix (Fin (sz r)) (Fin (sz r)) ℝ :=
      fun r => Matrix.of fun i j => C (e ⟨r, i⟩) (e ⟨r, j⟩)
    let Cbar : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r q =>
      (∑ i : Fin (sz r), ∑ j : Fin (sz q), wr r i * C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j) / (Wmod r * Wmod q)
    have hCr_cone : ∀ r, IsotoneSkewConeR (Q r) (Cr r) := fun r =>
      ⟨fun i j => hC.1 _ _,
       fun u v huv => hC.2.1 _ _ (by rw [modSubst_adj_apply, dite_eq_left rfl]; exact huv),
       fun u v z huv h1 h2 h3 h4 h5 h6 => hC.2.2 _ _ _
         (by rw [modSubst_adj_apply, dite_eq_left rfl]; exact huv)
         (fun h => h1 (by have := e.injective h; exact eq_of_heq (Sigma.mk.inj_iff.mp this).2))
         (fun h => h2 (by have := e.injective h; exact eq_of_heq (Sigma.mk.inj_iff.mp this).2))
         (by rw [modSubst_adj_apply, dite_eq_left rfl]; exact h3)
         (by rw [modSubst_adj_apply, dite_eq_left rfl]; exact h4)
         (by rw [modSubst_adj_apply, dite_eq_left rfl]; exact h5)
         (by rw [modSubst_adj_apply, dite_eq_left rfl]; exact h6)⟩
    have hCbar_cone : IsotoneSkewConeR P Cbar :=
      ⟨fun r q => by
        dsimp only [Cbar, Matrix.of_apply]
        rw [show Wmod q * Wmod r = Wmod r * Wmod q by ring, ← neg_div]
        congr 1; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [hC.1 (e ⟨r, i⟩) (e ⟨q, j⟩)]; ring,
       fun r q hrq => by
        have hne : r ≠ q := fun h => by subst h; rw [P.irrefl] at hrq; cases hrq
        dsimp only [Cbar, Matrix.of_apply]
        rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [hC.2.1 _ _ (by rw [modSubst_adj_apply, dite_eq_right hne]; exact hrq)]; ring, zero_div],
       fun r q z hrq hzr hzq h1 h2 h3 h4 => by
        dsimp only [Cbar, Matrix.of_apply]
        have hWzp : 0 < Wmod z := hWmod_pos z
        have hne : r ≠ q := fun h => by subst h; rw [P.irrefl] at hrq; cases hrq
        rw [div_le_div_iff₀ (mul_pos (hWmod_pos q) hWzp) (mul_pos (hWmod_pos r) hWzp)]
        have hpt : ∀ (i : Fin (sz r)) (j : Fin (sz q)) (t : Fin (sz z)),
            C (e ⟨q, j⟩) (e ⟨z, t⟩) ≤ C (e ⟨r, i⟩) (e ⟨z, t⟩) := fun i j t =>
          hC.2.2 _ _ _ (by rw [modSubst_adj_apply, dite_eq_right hne]; exact hrq)
            (fun h => hzr (congrArg Sigma.fst (e.injective h)))
            (fun h => hzq (congrArg Sigma.fst (e.injective h)))
            (by rw [modSubst_adj_apply, dite_eq_right hzr.symm]; exact h1)
            (by rw [modSubst_adj_apply, dite_eq_right hzr]; exact h2)
            (by rw [modSubst_adj_apply, dite_eq_right hzq.symm]; exact h3)
            (by rw [modSubst_adj_apply, dite_eq_right hzq]; exact h4)
        have havg : (∑ j : Fin (sz q), ∑ t : Fin (sz z), wr q j * C (e ⟨q, j⟩) (e ⟨z, t⟩) * wr z t) * Wmod r ≤
            (∑ i : Fin (sz r), ∑ t : Fin (sz z), wr r i * C (e ⟨r, i⟩) (e ⟨z, t⟩) * wr z t) * Wmod q := by
          have hL : (∑ j, ∑ t, wr q j * C (e ⟨q, j⟩) (e ⟨z, t⟩) * wr z t) * Wmod r =
              ∑ i, ∑ j, ∑ t, wr r i * wr q j * wr z t * C (e ⟨q, j⟩) (e ⟨z, t⟩) := by
            calc (∑ j, ∑ t, wr q j * C (e ⟨q, j⟩) (e ⟨z, t⟩) * wr z t) * ∑ i, wr r i
                = ∑ j, (∑ t, wr q j * C (e ⟨q, j⟩) (e ⟨z, t⟩) * wr z t) * ∑ i, wr r i := Finset.sum_mul _ _ _
              _ = ∑ j, ∑ i, (∑ t, wr q j * C (e ⟨q, j⟩) (e ⟨z, t⟩) * wr z t) * wr r i :=
                    Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
              _ = ∑ i, ∑ j, (∑ t, wr q j * C (e ⟨q, j⟩) (e ⟨z, t⟩) * wr z t) * wr r i := Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ t, wr r i * wr q j * wr z t * C (e ⟨q, j⟩) (e ⟨z, t⟩) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
          have hR : (∑ i, ∑ t, wr r i * C (e ⟨r, i⟩) (e ⟨z, t⟩) * wr z t) * Wmod q =
              ∑ i, ∑ j, ∑ t, wr r i * wr q j * wr z t * C (e ⟨r, i⟩) (e ⟨z, t⟩) := by
            calc (∑ i, ∑ t, wr r i * C (e ⟨r, i⟩) (e ⟨z, t⟩) * wr z t) * ∑ j, wr q j
                = ∑ i, (∑ t, wr r i * C (e ⟨r, i⟩) (e ⟨z, t⟩) * wr z t) * ∑ j, wr q j := Finset.sum_mul _ _ _
              _ = ∑ i, ∑ j, (∑ t, wr r i * C (e ⟨r, i⟩) (e ⟨z, t⟩) * wr z t) * wr q j :=
                    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
              _ = ∑ i, ∑ j, ∑ t, wr r i * wr q j * wr z t * C (e ⟨r, i⟩) (e ⟨z, t⟩) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
          rw [hL, hR]
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (hpt i j t) (mul_nonneg (mul_nonneg (hw _).le (hw _).le) (hw _).le)
        have hposz : 0 < Wmod z := hWmod_pos z
        nlinarith⟩
    have hsum_decomp : ∑ a, ∑ b, m a * C a b * w b =
        (∑ r : Fin k, ∑ i, ∑ j, mr r i * Cr r i j * wr r j) +
        (∑ r : Fin k, ∑ q ∈ Finset.univ.erase r, ∑ i, ∑ j, mr r i * C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j) := by
      rw [← e.sum_comp, Fintype.sum_sigma]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsp : ∑ i : Fin (sz r), ∑ b, m (e ⟨r, i⟩) * C (e ⟨r, i⟩) b * w b =
          ∑ q : Fin k, ∑ i : Fin (sz r), ∑ j : Fin (sz q), mr r i * C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j := by
        calc _ = ∑ i, ∑ q, ∑ j, mr r i * C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j :=
                Finset.sum_congr rfl fun i _ => by
                  rw [← e.sum_comp, Fintype.sum_sigma]; simp_rw [hm_app]; rfl
          _ = _ := Finset.sum_comm
      rw [hsp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp [Cr]
    have hoff_le : ∑ r : Fin k, ∑ q ∈ Finset.univ.erase r, ∑ i, ∑ j, mr r i * C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j ≤
        ∑ r : Fin k, ∑ q : Fin k, Mmod r * Cbar r q * Wmod q := by
      have hdiag0 : ∀ r : Fin k, Mmod r * Cbar r r * Wmod r = 0 := fun r => by
        have h := hCbar_cone.1 r r
        have h0 : Cbar r r = 0 := by linarith
        rw [h0]; ring
      rw [show ∑ r : Fin k, ∑ q : Fin k, Mmod r * Cbar r q * Wmod q =
          ∑ r : Fin k, ∑ q ∈ Finset.univ.erase r, Mmod r * Cbar r q * Wmod q from
        Finset.sum_congr rfl fun r _ => by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hdiag0 r, zero_add]]
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q hq => ?_
      have hne : r ≠ q := (Finset.mem_erase.mp hq).1.symm
      by_cases hcomp : P.adj r q = true ∨ P.adj q r = true
      · have h0L : ∑ i, ∑ j, mr r i * C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
            rcases hcomp with h | h
            · rw [hC.2.1 _ _ (by rw [modSubst_adj_apply, dite_eq_right hne]; exact h)]; ring
            · rw [hC.1 _ _, hC.2.1 _ _ (by rw [modSubst_adj_apply, dite_eq_right hne.symm]; exact h)]; ring
        have h0R : Cbar r q = 0 := by
          rcases hcomp with h | h; · exact hCbar_cone.2.1 r q h
          · have := hCbar_cone.2.1 q r h; linarith [hCbar_cone.1 r q]
        rw [h0L, h0R]; simp
      · push Not at hcomp
        let f : Fin (sz r) → ℝ := fun i => ∑ j : Fin (sz q), C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j
        have hf_iso : ∀ u v : Fin (sz r), (Q r).adj u v = true → f v ≤ f u := fun u v huv =>
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (hC.2.2 _ _ _ (by rw [modSubst_adj_apply, dite_eq_left rfl]; exact huv)
              (fun h => hne.symm (congrArg Sigma.fst (e.injective h)))
              (fun h => hne.symm (congrArg Sigma.fst (e.injective h)))
              (by rw [modSubst_adj_apply, dite_eq_right hne]; exact Bool.eq_false_iff.mpr hcomp.1)
              (by rw [modSubst_adj_apply, dite_eq_right hne.symm]; exact Bool.eq_false_iff.mpr hcomp.2)
              (by rw [modSubst_adj_apply, dite_eq_right hne]; exact Bool.eq_false_iff.mpr hcomp.1)
              (by rw [modSubst_adj_apply, dite_eq_right hne.symm]; exact Bool.eq_false_iff.mpr hcomp.2)) (hw _).le
        have hle := s21_upset_isotone_le (Q r) (wr r) (mr r) (Mmod r / Wmod r)
          (by rw [hmr_sum r, div_mul_cancel₀ _ (hWmod_pos r).ne']) (hmr_up r) f hf_iso
        have hL : ∑ i, mr r i * f i = ∑ i, ∑ j, mr r i * C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j :=
          Finset.sum_congr rfl fun i _ => by simp only [f, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        have hR : (Mmod r / Wmod r) * ∑ i, wr r i * f i = Mmod r * Cbar r q * Wmod q := by
          have : ∑ i, wr r i * f i = ∑ i, ∑ j, wr r i * C (e ⟨r, i⟩) (e ⟨q, j⟩) * wr q j :=
            Finset.sum_congr rfl fun i _ => by simp only [f, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [this]; dsimp only [Cbar, Matrix.of_apply]
          field_simp [(hWmod_pos r).ne', (hWmod_pos q).ne']
        linarith
    have hdiag_nn : 0 ≤ -(∑ r : Fin k, ∑ i, ∑ j, mr r i * Cr r i j * wr r j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_nonneg fun r _ => hmr_C r (Cr r) (hCr_cone r)
    linarith [hMm_C Cbar hCbar_cone]
  · -- Exact strong-quadratic telescoping!
    have hQ_eq : posetQuadQ (modSubst P sz Q) w s m =
        posetQuadQ P Wmod s Mmod + ∑ r : Fin k, posetQuadQ (Q r) (wr r) s (mr r) := by
      unfold posetQuadQ
      rw [← e.sum_comp, Fintype.sum_sigma]
      have hsp : ∀ r : Fin k,
          ∑ i : Fin (sz r), ∑ b, (if (modSubst P sz Q).adj (e ⟨r, i⟩) b = true then
            m b * w (e ⟨r, i⟩) - s * m (e ⟨r, i⟩) * w b - w (e ⟨r, i⟩) * w b else 0) =
          (∑ i, ∑ j, if (Q r).adj i j = true then mr r j * wr r i - s * mr r i * wr r j - wr r i * wr r j else 0) +
          ∑ q ∈ Finset.univ.erase r, if P.adj r q = true then Mmod q * Wmod r - s * Mmod r * Wmod q - Wmod r * Wmod q else 0 := by
        intro r
        have h1 : ∑ i : Fin (sz r), ∑ b, (if (modSubst P sz Q).adj (e ⟨r, i⟩) b = true then
            m b * w (e ⟨r, i⟩) - s * m (e ⟨r, i⟩) * w b - w (e ⟨r, i⟩) * w b else 0) =
            ∑ q : Fin k, ∑ i : Fin (sz r), ∑ j : Fin (sz q),
              (if (if h : r = q then (Q r).adj i (h ▸ j) else P.adj r q) = true then
                mr q j * wr r i - s * mr r i * wr q j - wr r i * wr q j else 0) := by
          calc _ = ∑ i, ∑ q, ∑ j, _ := Finset.sum_congr rfl fun i _ => by
                  rw [← e.sum_comp, Fintype.sum_sigma]
                  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by
                    rw [modSubst_adj_apply P sz Q r q i j, hm_app q j, hm_app r i]
            _ = _ := Finset.sum_comm
        rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hne : r ≠ q := (Finset.mem_erase.mp hq).1.symm
          simp only [dite_eq_right hne]; split_ifs
          · have h1 : ∑ i : Fin (sz r), ∑ j : Fin (sz q), (mr q j * wr r i - s * mr r i * wr q j - wr r i * wr q j) =
                Mmod q * Wmod r - s * Mmod r * Wmod q - Wmod r * Wmod q := by
              simp_rw [Finset.sum_sub_distrib]
              have ha : ∑ i : Fin (sz r), ∑ j : Fin (sz q), mr q j * wr r i = Mmod q * Wmod r := by
                have h := (Finset.sum_mul_sum Finset.univ Finset.univ (wr r) (mr q)).symm
                rw [show ∑ i, ∑ j, mr q j * wr r i = ∑ i, ∑ j, wr r i * mr q j from
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _, h, hmr_sum q]
                ring
              have hb : ∑ i : Fin (sz r), ∑ j : Fin (sz q), s * mr r i * wr q j = s * Mmod r * Wmod q := by
                rw [(Finset.sum_mul_sum Finset.univ Finset.univ (fun i => s * mr r i) (wr q)).symm,
                  ← Finset.mul_sum, hmr_sum r]
              have hc : ∑ i : Fin (sz r), ∑ j : Fin (sz q), wr r i * wr q j = Wmod r * Wmod q :=
                (Finset.sum_mul_sum Finset.univ Finset.univ (wr r) (wr q)).symm
              rw [ha, hb, hc]
            exact h1
          · simp
      rw [Finset.sum_congr rfl fun r _ => hsp r, Finset.sum_add_distrib, add_comm]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), P.irrefl]; simp
    have hsq_eq : ∑ a, (m a - w a) ^ 2 = ∑ r : Fin k, ∑ i : Fin (sz r), (mr r i - wr r i) ^ 2 := by
      rw [← e.sum_comp, Fintype.sum_sigma]; simp_rw [hm_app]; rfl
    have hsumQ := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hmr_Q r
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsumQ
    rw [hQ_eq, hsq_eq, hW_tot]; linarith

/-- The 4-vertex prime `N`-poset (`0 ≻ 2, 1 ≻ 2, 1 ≻ 3`). -/
def posetN : OrientedDigraph 4 where
  adj a b := decide ((a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3))
  irrefl a := by fin_cases a <;> decide
  antisymm a b := by fin_cases a <;> fin_cases b <;> decide

lemma posetN_isTransitive : posetN.IsTransitive := by
  intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma s21_posetN_build (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (s : ℝ) (M : ℝ)
    (ρ0 ρ1 ρ2 ρ3 : ℝ)
    (hρ0 : 0 ≤ ρ0 ∧ ρ0 ≤ 1 + s) (hρ1 : 0 ≤ ρ1 ∧ ρ1 ≤ 1 + s)
    (hρ2 : 0 ≤ ρ2 ∧ ρ2 ≤ 1 + s) (hρ3 : 0 ≤ ρ3 ∧ ρ3 ≤ 1 + s)
    (hmass : w 0 * ρ0 + w 1 * ρ1 + w 2 * ρ2 + w 3 * ρ3 = M)
    (hord : ρ1 ≤ ρ0 ∧ ρ0 ≤ M / (∑ i : Fin 4, w i) ∧ M / (∑ i : Fin 4, w i) ≤ ρ3 ∧ ρ3 ≤ ρ2)
    (hU13 : w 1 * ρ1 + w 3 * ρ3 ≤ (M / (∑ i : Fin 4, w i)) * (w 1 + w 3))
    (hcone : w 0 * w 3 * (ρ3 - ρ0) = w 0 * w 1 * (ρ0 - ρ1) + w 2 * w 3 * (ρ2 - ρ3))
    (hcomp : ρ0 * (1 + s - ρ2) = 0 ∧ ρ1 * (1 + s - ρ2) = 0 ∧ ρ1 * (1 + s - ρ3) = 0)
    (hinc : 0 ≤ (1 - ρ0) * (1 - ρ1) * (w 0 * w 1) + (1 - ρ0) * (1 - ρ3) * (w 0 * w 3) +
      (1 - ρ2) * (1 - ρ3) * (w 2 * w 3)) :
    ∃ m : Fin 4 → ℝ,
      (∀ i, 0 ≤ m i ∧ m i ≤ (1 + s) * w i) ∧ (∑ i, m i = M) ∧
      (∀ U : Finset (Fin 4), IsUpSet posetN U → ∑ i ∈ U, m i ≤ (M / ∑ i : Fin 4, w i) * ∑ i ∈ U, w i) ∧
      (∀ C : Matrix (Fin 4) (Fin 4) ℝ, IsotoneSkewConeR posetN C →
        0 ≤ -(∑ i : Fin 4, ∑ j : Fin 4, m i * C i j * w j)) ∧
      ((1 / 2 : ℝ) * (∑ i : Fin 4, (m i - w i) ^ 2) - (1 / 2 : ℝ) * (M - ∑ i : Fin 4, w i) ^ 2 ≤
        posetQuadQ posetN w s m) := by
  let w0 := w 0; let w1 := w 1; let w2 := w 2; let w3 := w 3
  have hw0 : 0 < w0 := hw 0; have hw1 : 0 < w1 := hw 1
  have hw2 : 0 < w2 := hw 2; have hw3 : 0 < w3 := hw 3
  let W := ∑ i : Fin 4, w i
  have hW_eq : W = w0 + w1 + w2 + w3 := by simp [W, Fin.sum_univ_four, w0, w1, w2, w3]
  let lam := M / W
  have hWp : 0 < W := by linarith
  let m : Fin 4 → ℝ := ![w0 * ρ0, w1 * ρ1, w2 * ρ2, w3 * ρ3]
  have hm_sum : ∑ i : Fin 4, m i = M := by simp [Fin.sum_univ_four, m]; linarith
  refine ⟨m, fun i => by
      fin_cases i
      · exact ⟨mul_nonneg hw0.le hρ0.1, by change w0 * ρ0 ≤ (1 + s) * w0; rw [mul_comm (1 + s)]; exact mul_le_mul_of_nonneg_left hρ0.2 hw0.le⟩
      · exact ⟨mul_nonneg hw1.le hρ1.1, by change w1 * ρ1 ≤ (1 + s) * w1; rw [mul_comm (1 + s)]; exact mul_le_mul_of_nonneg_left hρ1.2 hw1.le⟩
      · exact ⟨mul_nonneg hw2.le hρ2.1, by change w2 * ρ2 ≤ (1 + s) * w2; rw [mul_comm (1 + s)]; exact mul_le_mul_of_nonneg_left hρ2.2 hw2.le⟩
      · exact ⟨mul_nonneg hw3.le hρ3.1, by change w3 * ρ3 ≤ (1 + s) * w3; rw [mul_comm (1 + s)]; exact mul_le_mul_of_nonneg_left hρ3.2 hw3.le⟩,
    hm_sum, ?_, ?_, ?_⟩
  · intro U hU
    have hU2 : (2 : Fin 4) ∈ U → (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U := fun h2 =>
      ⟨hU 2 h2 0 (by decide), hU 2 h2 1 (by decide)⟩
    have hU3 : (3 : Fin 4) ∈ U → (1 : Fin 4) ∈ U := fun h3 => hU 3 h3 1 (by decide)
    have hsum_m : ∑ i ∈ U, m i = (if (0 : Fin 4) ∈ U then w0 * ρ0 else 0) +
        (if (1 : Fin 4) ∈ U then w1 * ρ1 else 0) + (if (2 : Fin 4) ∈ U then w2 * ρ2 else 0) +
        (if (3 : Fin 4) ∈ U then w3 * ρ3 else 0) := by
      have h1 : ∑ i ∈ U, m i = ∑ i : Fin 4, if i ∈ U then m i else 0 := by rw [← Finset.sum_filter]; simp
      rw [h1, Fin.sum_univ_four]; rfl
    have hsum_w : ∑ i ∈ U, w i = (if (0 : Fin 4) ∈ U then w0 else 0) +
        (if (1 : Fin 4) ∈ U then w1 else 0) + (if (2 : Fin 4) ∈ U then w2 else 0) +
        (if (3 : Fin 4) ∈ U then w3 else 0) := by
      have h1 : ∑ i ∈ U, w i = ∑ i : Fin 4, if i ∈ U then w i else 0 := by rw [← Finset.sum_filter]; simp
      rw [h1, Fin.sum_univ_four]
    rw [hsum_m, hsum_w]
    have hlam_W : lam * (w0 + w1 + w2 + w3) = M := by
      rw [← hW_eq]; exact div_mul_cancel₀ M hWp.ne'
    have h0le : w0 * ρ0 ≤ lam * w0 := by
      have := mul_le_mul_of_nonneg_left hord.2.1 hw0.le; linarith
    have h1le : w1 * ρ1 ≤ lam * w1 := by
      have := mul_le_mul_of_nonneg_left (hord.1.trans hord.2.1) hw1.le; linarith
    have h2ge : lam * w2 ≤ w2 * ρ2 := by
      have := mul_le_mul_of_nonneg_left (hord.2.2.1.trans hord.2.2.2) hw2.le; linarith
    have h3ge : lam * w3 ≤ w3 * ρ3 := by
      have := mul_le_mul_of_nonneg_left hord.2.2.1 hw3.le; linarith
    by_cases h2 : (2 : Fin 4) ∈ U
    · obtain ⟨h0, h1⟩ := hU2 h2
      by_cases h3 : (3 : Fin 4) ∈ U
      · simp [h0, h1, h2, h3]; linarith
      · simp [h0, h1, h2, h3]; linarith
    · by_cases h3 : (3 : Fin 4) ∈ U
      · have h1 := hU3 h3
        by_cases h0 : (0 : Fin 4) ∈ U
        · simp [h0, h1, h2, h3]; linarith
        · simp [h0, h1, h2, h3]; linarith
      · by_cases h0 : (0 : Fin 4) ∈ U <;> by_cases h1 : (1 : Fin 4) ∈ U <;>
          simp [h0, h1, h2, h3] <;> linarith
  · intro C hC
    have h00 : C 0 0 = 0 := by linarith [hC.1 0 0]
    have h11 : C 1 1 = 0 := by linarith [hC.1 1 1]
    have h22 : C 2 2 = 0 := by linarith [hC.1 2 2]
    have h33 : C 3 3 = 0 := by linarith [hC.1 3 3]
    have h02 : C 0 2 = 0 := hC.2.1 0 2 (by decide)
    have h12 : C 1 2 = 0 := hC.2.1 1 2 (by decide)
    have h13 : C 1 3 = 0 := hC.2.1 1 3 (by decide)
    have h20 : C 2 0 = 0 := by linarith [hC.1 0 2]
    have h21 : C 2 1 = 0 := by linarith [hC.1 1 2]
    have h31 : C 3 1 = 0 := by linarith [hC.1 1 3]
    have h10 : C 1 0 = -C 0 1 := hC.1 1 0
    have h30 : C 3 0 = -C 0 3 := hC.1 3 0
    have h32 : C 3 2 = -C 2 3 := hC.1 3 2
    have hineq1 : C 0 1 ≤ C 0 3 := by
      have := hC.2.2 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      linarith
    have hineq2 : C 2 3 ≤ C 0 3 :=
      hC.2.2 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hexp : -(∑ i : Fin 4, ∑ j : Fin 4, m i * C i j * w j) =
        w0 * w1 * (ρ0 - ρ1) * (C 0 3 - C 0 1) + w2 * w3 * (ρ2 - ρ3) * (C 0 3 - C 2 3) := by
      simp only [Fin.sum_univ_four, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, h00, h11, h22, h33, h02, h12, h13, h20, h21, h31, h10, h30, h32]
      have hstep : w0 * w3 * (ρ3 - ρ0) * C 0 3 =
          (w0 * w1 * (ρ0 - ρ1) + w2 * w3 * (ρ2 - ρ3)) * C 0 3 := by rw [hcone]
      dsimp only [w0, w1, w2, w3] at hstep ⊢
      linarith
    rw [hexp]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_pos hw0 hw1).le (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg (mul_pos hw2 hw3).le (by linarith)) (by linarith))
  · have hid := strongQuadratic_universal_identity posetN w hw s m
    dsimp only at hid
    have hcmp0 : ∑ x : Fin 4, ∑ y : Fin 4,
        (if posetN.adj x y = true then w x * w y * (m x / w x) * (1 + s - m y / w y) else 0) = 0 := by
      simp only [Fin.sum_univ_four, posetN, decide_eq_true_eq, m, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      norm_num
      change w0 * w2 * (w0 * ρ0 / w0) * (1 + s - w2 * ρ2 / w2) +
        (w1 * w2 * (w1 * ρ1 / w1) * (1 + s - w2 * ρ2 / w2) +
         w1 * w3 * (w1 * ρ1 / w1) * (1 + s - w3 * ρ3 / w3)) = 0
      rw [mul_div_cancel_left₀ _ hw0.ne', mul_div_cancel_left₀ _ hw1.ne',
        mul_div_cancel_left₀ _ hw2.ne', mul_div_cancel_left₀ _ hw3.ne']
      linarith [mul_eq_zero_of_right (w0 * w2) hcomp.1,
        mul_eq_zero_of_right (w1 * w2) hcomp.2.1,
        mul_eq_zero_of_right (w1 * w3) hcomp.2.2]
    have hinc_eq : (1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4,
        if i ≠ j ∧ posetN.adj i j = false ∧ posetN.adj j i = false then (w i - m i) * (w j - m j) else 0) =
        (1 - ρ0) * (1 - ρ1) * (w0 * w1) + (1 - ρ0) * (1 - ρ3) * (w0 * w3) +
        (1 - ρ2) * (1 - ρ3) * (w2 * w3) := by
      simp only [Fin.sum_univ_four, posetN, decide_eq_false_iff_not, m, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      norm_num; ring
    have hsq_eq : ∑ i : Fin 4, (m i - w i) ^ 2 = ∑ i : Fin 4, (w i - m i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hm_sum] at hid; rw [hsq_eq]; linarith

private lemma s21_posetN_pieceC (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (s : ℝ) (hs : 1 ≤ s) (M : ℝ)
    (hA : (1 + s) * (w 2 + w 2 * w 3 / (w 0 + w 2)) < M)
    (hB : M < (1 + s) * (w 0 * w 3 / (w 1 + w 3) + w 2 + w 3)) :
    ∃ m : Fin 4 → ℝ,
      (∀ i, 0 ≤ m i ∧ m i ≤ (1 + s) * w i) ∧ (∑ i, m i = M) ∧
      (∀ U : Finset (Fin 4), IsUpSet posetN U → ∑ i ∈ U, m i ≤ (M / ∑ i : Fin 4, w i) * ∑ i ∈ U, w i) ∧
      (∀ C : Matrix (Fin 4) (Fin 4) ℝ, IsotoneSkewConeR posetN C →
        0 ≤ -(∑ i : Fin 4, ∑ j : Fin 4, m i * C i j * w j)) ∧
      ((1 / 2 : ℝ) * (∑ i : Fin 4, (m i - w i) ^ 2) - (1 / 2 : ℝ) * (M - ∑ i : Fin 4, w i) ^ 2 ≤
        posetQuadQ posetN w s m) := by
  let w0 := w 0; let w1 := w 1; let w2 := w 2; let w3 := w 3
  have hw0 : 0 < w0 := hw 0; have hw1 : 0 < w1 := hw 1
  have hw2 : 0 < w2 := hw 2; have hw3 : 0 < w3 := hw 3
  let W := ∑ i : Fin 4, w i
  have hW_eq : W = w0 + w1 + w2 + w3 := by simp [W, Fin.sum_univ_four, w0, w1, w2, w3]
  have hWp : 0 < W := by linarith
  let lam := M / W
  let MA : ℝ := (1 + s) * (w2 + w2 * w3 / (w0 + w2))
  let MB : ℝ := (1 + s) * (w0 * w3 / (w1 + w3) + w2 + w3)
  let p : ℝ := w3 / (w1 + w3)
  let q : ℝ := w0 / (w0 + w2)
  have hp0 : 0 < p := div_pos hw3 (by linarith)
  have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one (by linarith)]; linarith
  have hq0 : 0 < q := div_pos hw0 (by linarith)
  have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one (by linarith)]; linarith
  have hMB_sub : MB - MA = (1 + s) * (w0 * p + w3 * q) := by
    dsimp only [MA, MB, p, q]
    field_simp [(by linarith : w0 + w2 ≠ 0), (by linarith : w1 + w3 ≠ 0)]; ring
  let t : ℝ := (M - MA) / (MB - MA)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one (by linarith)]; linarith
  let ρ0 : ℝ := (1 + s) * p * t
  let ρ3 : ℝ := (1 + s) * (1 - q + q * t)
  have hmass : w0 * ρ0 + w1 * 0 + w2 * (1 + s) + w3 * ρ3 = M := by
    have htM : t * (MB - MA) = M - MA := div_mul_cancel₀ _ (by linarith)
    rw [hMB_sub] at htM
    dsimp only [ρ0, ρ3, MA, p, q] at htM ⊢
    field_simp [(by linarith : w0 + w2 ≠ 0), (by linarith : w1 + w3 ≠ 0)] at htM ⊢
    linarith
  have hcone : w0 * w3 * (ρ3 - ρ0) = w0 * w1 * (ρ0 - 0) + w2 * w3 * (1 + s - ρ3) := by
    dsimp only [ρ0, ρ3, p, q]
    field_simp [(by linarith : w0 + w2 ≠ 0), (by linarith : w1 + w3 ≠ 0)]; ring
  have hpt_le1 : p * t ≤ 1 :=
    calc p * t ≤ p * 1 := mul_le_mul_of_nonneg_left ht1 hp0.le
      _ = p := mul_one _
      _ ≤ 1 := hp1.le
  have hqt_le1 : q * t ≤ q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 hq0.le
  have h1s_nn : 0 ≤ 1 + s := by linarith [hs]
  have hρ0_le_lam : ρ0 ≤ lam := by
    dsimp only [lam]; rw [le_div_iff₀ hWp, hW_eq, ← hmass]
    have hp_eq : w1 * p = w3 * (1 - p) := by dsimp only [p]; field_simp [(by linarith [hw1, hw3] : w1 + w3 ≠ 0)]; ring
    have hd : w0 * ρ0 + w2 * (1 + s) + w3 * ρ3 - (w0 + w1 + w2 + w3) * ρ0 =
        (1 + s) * (w2 * (1 - p * t) + w3 * (1 - q) * (1 - t)) := by
      dsimp only [ρ0, ρ3]; linear_combination -(1 + s) * t * hp_eq
    have hnn : 0 ≤ (1 + s) * (w2 * (1 - p * t) + w3 * (1 - q) * (1 - t)) :=
      mul_nonneg h1s_nn (add_nonneg
        (mul_nonneg hw2.le (sub_nonneg.mpr hpt_le1))
        (mul_nonneg (mul_nonneg hw3.le (by linarith [hq1])) (by linarith [ht1])))
    linarith [hd, hnn]
  have hlam_le_ρ3 : lam ≤ ρ3 := by
    dsimp only [lam]; rw [div_le_iff₀ hWp, hW_eq, ← hmass]
    have hq_eq : w0 * (1 - q) = w2 * q := by dsimp only [q]; field_simp [(by linarith [hw0, hw2] : w0 + w2 ≠ 0)]; ring
    have hd : (w0 + w1 + w2 + w3) * ρ3 - (w0 * ρ0 + w2 * (1 + s) + w3 * ρ3) =
        (1 + s) * (w1 * (1 - q + q * t) + w0 * (1 - p) * t) := by
      dsimp only [ρ0, ρ3]; linear_combination (1 + s) * (1 - t) * hq_eq
    have hnn : 0 ≤ (1 + s) * (w1 * (1 - q + q * t) + w0 * (1 - p) * t) :=
      mul_nonneg h1s_nn (add_nonneg
        (mul_nonneg hw1.le (add_nonneg (by linarith [hq1]) (mul_nonneg hq0.le ht0)))
        (mul_nonneg (mul_nonneg hw0.le (by linarith [hp1])) ht0))
    linarith [hd, hnn]
  have hρ0_nn : 0 ≤ ρ0 := mul_nonneg (mul_nonneg h1s_nn hp0.le) ht0
  have hρ0_le : ρ0 ≤ 1 + s := by
    dsimp only [ρ0]; calc (1 + s) * p * t = (1 + s) * (p * t) := by ring
      _ ≤ (1 + s) * 1 := mul_le_mul_of_nonneg_left hpt_le1 h1s_nn
      _ = 1 + s := mul_one _
  have hρ3_nn : 0 ≤ ρ3 := mul_nonneg h1s_nn (add_nonneg (by linarith [hq1]) (mul_nonneg hq0.le ht0))
  have hρ3_le : ρ3 ≤ 1 + s := by
    dsimp only [ρ3]; calc (1 + s) * (1 - q + q * t) ≤ (1 + s) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hqt_le1]) h1s_nn
      _ = 1 + s := mul_one _
  have hU13_C : w1 * 0 + w3 * ρ3 ≤ lam * (w1 + w3) := by
    have hdiff : (w1 + w3) * M - W * (w1 * 0 + w3 * ρ3) = (1 + s) * (w1 * w2) := by
      have htM : t * (MB - MA) = M - MA := div_mul_cancel₀ _ (by linarith [hA, hB])
      rw [hMB_sub] at htM
      have hMeq : M = MA + t * ((1 + s) * (w0 * p + w3 * q)) := by linarith [htM]
      rw [hMeq, hW_eq]
      dsimp only [ρ3, MA, p, q]
      field_simp [(by linarith [hw0, hw2] : w0 + w2 ≠ 0), (by linarith [hw1, hw3] : w1 + w3 ≠ 0)]
      ring
    dsimp only [lam]; rw [div_mul_eq_mul_div, le_div_iff₀ hWp]
    have hnn : 0 ≤ (1 + s) * (w1 * w2) := mul_nonneg h1s_nn (mul_nonneg hw1.le hw2.le)
    linarith [hdiff, hnn]
  have hinc_C : 0 ≤ (1 - ρ0) * (1 - 0) * (w0 * w1) +
      (1 - ρ0) * (1 - ρ3) * (w0 * w3) + (1 - (1 + s)) * (1 - ρ3) * (w2 * w3) := by
    let u := (1 + s) * t
    let v := (1 + s) * (1 - t)
    let A := 1 - p * u
    let B := q * v - s
    have hu0 : 0 ≤ u := mul_nonneg h1s_nn ht0
    have hv0 : 0 ≤ v := mul_nonneg h1s_nn (by linarith [ht1])
    have hSoS : (p * q / (w0 * w3)) * ((1 - ρ0) * (1 - 0) * (w0 * w1) +
        (1 - ρ0) * (1 - ρ3) * (w0 * w3) + (1 - (1 + s)) * (1 - ρ3) * (w2 * w3)) =
        q * (1 - p) * A ^ 2 + p * (1 - q) * B ^ 2 +
        p * q * (A - (1 - q) * v) ^ 2 + p * q * (1 - p) * (1 - q) * u * v := by
      dsimp only [ρ0, ρ3, u, v, A, B, p, q]
      field_simp [hw0.ne', hw3.ne', (by linarith [hw0, hw2] : w0 + w2 ≠ 0), (by linarith [hw1, hw3] : w1 + w3 ≠ 0)]
      ring
    have hpos_coef : 0 < p * q / (w0 * w3) := div_pos (mul_pos hp0 hq0) (mul_pos hw0 hw3)
    have hR_nn : 0 ≤ q * (1 - p) * A ^ 2 + p * (1 - q) * B ^ 2 +
        p * q * (A - (1 - q) * v) ^ 2 + p * q * (1 - p) * (1 - q) * u * v := by
      have h1 : 0 ≤ q * (1 - p) * A ^ 2 := mul_nonneg (mul_nonneg hq0.le (by linarith [hp1])) (sq_nonneg _)
      have h2 : 0 ≤ p * (1 - q) * B ^ 2 := mul_nonneg (mul_nonneg hp0.le (by linarith [hq1])) (sq_nonneg _)
      have h3 : 0 ≤ p * q * (A - (1 - q) * v) ^ 2 := mul_nonneg (mul_pos hp0 hq0).le (sq_nonneg _)
      have h4 : 0 ≤ p * q * (1 - p) * (1 - q) * u * v :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_pos hp0 hq0).le (by linarith [hp1])) (by linarith [hq1])) hu0) hv0
      linarith [h1, h2, h3, h4]
    exact nonneg_of_mul_nonneg_right (hSoS ▸ hR_nn) hpos_coef
  exact s21_posetN_build w hw s M ρ0 0 (1 + s) ρ3
    ⟨hρ0_nn, hρ0_le⟩ ⟨le_rfl, h1s_nn⟩ ⟨h1s_nn, le_rfl⟩ ⟨hρ3_nn, hρ3_le⟩
    hmass ⟨hρ0_nn, hρ0_le_lam, hlam_le_ρ3, hρ3_le⟩ hU13_C hcone
    ⟨by simp, by simp, by simp⟩ hinc_C

/-- **`Theorem 3A-2(1d)` — Strong-Quadratic `S2-C1b++` on the 4-Vertex Prime `N`-Poset!**
    Explicit 3-piece push-down curve + exact 4-term Sum-of-Squares! -/
theorem strongQuadSionPE_N_poset : StrongQuadSionPE posetN := by
  intro w hw s hs M hM0 hMle
  let w0 := w 0; let w1 := w 1; let w2 := w 2; let w3 := w 3
  have hw0 : 0 < w0 := hw 0; have hw1 : 0 < w1 := hw 1
  have hw2 : 0 < w2 := hw 2; have hw3 : 0 < w3 := hw 3
  let W := ∑ i : Fin 4, w i
  have hW_eq : W = w0 + w1 + w2 + w3 := by simp [W, Fin.sum_univ_four, w0, w1, w2, w3]
  let lam := M / W
  have hWp : 0 < W := by linarith
  have hbuild := s21_posetN_build w hw s M
  -- 3-piece curve splitting at `MA ≤ MB`!
  let MA : ℝ := (1 + s) * (w2 + w2 * w3 / (w0 + w2))
  let MB : ℝ := (1 + s) * (w0 * w3 / (w1 + w3) + w2 + w3)
  have hMAB : MA ≤ MB := by
    dsimp only [MA, MB]
    have h1 : w2 * w3 / (w0 + w2) ≤ w3 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 0 ≤ w0 * w3 / (w1 + w3) := by positivity
    nlinarith
  by_cases hA : M ≤ MA
  · -- Piece A: `ρ0 = ρ1 = 0`, `ρ3 = M / (w0 + w2 + w3)`, `ρ2 = (1 + w0/w2) ρ3`
    let ρ3 : ℝ := M / (w0 + w2 + w3)
    let ρ2 : ℝ := (1 + w0 / w2) * ρ3
    have hρ3_nn : 0 ≤ ρ3 := div_nonneg hM0 (by linarith)
    have hρ2_le : ρ2 ≤ 1 + s := by
      dsimp only [ρ2, ρ3]
      have h1 : M ≤ (1 + s) * (w2 * (w0 + w2 + w3) / (w0 + w2)) := by
        calc M ≤ MA := hA
          _ = (1 + s) * (w2 * (w0 + w2 + w3) / (w0 + w2)) := by
              dsimp only [MA]; field_simp [(by linarith : w0 + w2 ≠ 0)]
      have h2 : (1 + w0 / w2) * (w2 * (w0 + w2 + w3) / (w0 + w2)) / (w0 + w2 + w3) = 1 := by
        field_simp [hw2.ne', (by linarith : w0 + w2 ≠ 0), (by linarith : w0 + w2 + w3 ≠ 0)]; ring
      have hp : 0 ≤ (1 + w0 / w2) / (w0 + w2 + w3) := by positivity
      calc (1 + w0 / w2) * (M / (w0 + w2 + w3))
          = ((1 + w0 / w2) / (w0 + w2 + w3)) * M := by ring
        _ ≤ ((1 + w0 / w2) / (w0 + w2 + w3)) * ((1 + s) * (w2 * (w0 + w2 + w3) / (w0 + w2))) :=
            mul_le_mul_of_nonneg_left h1 hp
        _ = (1 + s) * ((1 + w0 / w2) * (w2 * (w0 + w2 + w3) / (w0 + w2)) / (w0 + w2 + w3)) := by ring
        _ = 1 + s := by rw [h2, mul_one]
    refine hbuild 0 0 ρ2 ρ3 ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩
      ⟨mul_nonneg (by positivity) hρ3_nn, hρ2_le⟩ ⟨hρ3_nn, by nlinarith [div_nonneg hw0.le hw2.le]⟩
      (by dsimp only [ρ2, ρ3]; field_simp [hw2.ne', (by linarith : w0 + w2 + w3 ≠ 0)]; ring)
      ⟨le_rfl, div_nonneg hM0 hWp.le,
        div_le_div_of_nonneg_left hM0 (by linarith) (by linarith),
        by dsimp only [ρ2]; nlinarith [div_nonneg hw0.le hw2.le]⟩
      (by
        dsimp only [ρ3, lam]
        rw [mul_zero, zero_add, mul_div_assoc', div_mul_eq_mul_div,
          div_le_div_iff₀ (by linarith) hWp, hW_eq]
        have hd : M * (w1 + w3) * (w0 + w2 + w3) - w3 * M * (w0 + w1 + w2 + w3) =
            M * (w1 * (w0 + w2)) := by ring
        have hnn : 0 ≤ M * (w1 * (w0 + w2)) := mul_nonneg hM0 (mul_nonneg hw1.le (by linarith))
        linarith)
      (by dsimp only [ρ2]; field_simp [hw2.ne']; ring)
      ⟨by ring, by ring, by ring⟩
      (by
        have heq : (1 - 0) * (1 - 0) * (w0 * w1) + (1 - 0) * (1 - ρ3) * (w0 * w3) +
            (1 - ρ2) * (1 - ρ3) * (w2 * w3) = w0 * w1 + (w0 + w2) * w3 * (1 - ρ3) ^ 2 := by
          dsimp only [ρ2]; field_simp [hw2.ne']; ring
        rw [heq]; positivity)
  · by_cases hB : MB ≤ M
    · -- Piece B: `ρ2 = ρ3 = 1 + s`, `τ0 = ((1+s)W - M) / (w0+w1+w3)`, `τ1 = (1 + w3/w1) τ0`
      let τ0 : ℝ := ((1 + s) * W - M) / (w0 + w1 + w3)
      let τ1 : ℝ := (1 + w3 / w1) * τ0
      have hτ0_nn : 0 ≤ τ0 := div_nonneg (by linarith) (by linarith)
      have hτ1_le : τ1 ≤ 1 + s := by
        dsimp only [τ1, τ0]
        have h1 : (1 + s) * W - M ≤ (1 + s) * (w1 * (w0 + w1 + w3) / (w1 + w3)) := by
          have hsub : (1 + s) * W - MB = (1 + s) * (w1 * (w0 + w1 + w3) / (w1 + w3)) := by
            dsimp only [MB]; rw [hW_eq]; field_simp [(by linarith : w1 + w3 ≠ 0)]; ring
          linarith
        have h2 : (1 + w3 / w1) * (w1 * (w0 + w1 + w3) / (w1 + w3)) / (w0 + w1 + w3) = 1 := by
          field_simp [hw1.ne', (by linarith : w1 + w3 ≠ 0), (by linarith : w0 + w1 + w3 ≠ 0)]
        have hp : 0 ≤ (1 + w3 / w1) / (w0 + w1 + w3) := by positivity
        calc (1 + w3 / w1) * (((1 + s) * W - M) / (w0 + w1 + w3))
            = ((1 + w3 / w1) / (w0 + w1 + w3)) * ((1 + s) * W - M) := by ring
          _ ≤ ((1 + w3 / w1) / (w0 + w1 + w3)) * ((1 + s) * (w1 * (w0 + w1 + w3) / (w1 + w3))) :=
              mul_le_mul_of_nonneg_left h1 hp
          _ = (1 + s) * ((1 + w3 / w1) * (w1 * (w0 + w1 + w3) / (w1 + w3)) / (w0 + w1 + w3)) := by ring
          _ = 1 + s := by rw [h2, mul_one]
      refine hbuild (1 + s - τ0) (1 + s - τ1) (1 + s) (1 + s)
        ⟨by nlinarith [div_nonneg hw3.le hw1.le], by linarith⟩
        ⟨by linarith, by nlinarith [div_nonneg hw3.le hw1.le]⟩
        ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩
        (by dsimp only [τ1, τ0]; rw [hW_eq]; field_simp [hw1.ne', (by linarith : w0 + w1 + w3 ≠ 0)]; ring)
        ⟨by dsimp only [τ1]; nlinarith [div_nonneg hw3.le hw1.le],
          by
            have hdiv_le : ((1 + s) * W - M) / W ≤ ((1 + s) * W - M) / (w0 + w1 + w3) :=
              div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
            have hlhs : ((1 + s) * W - M) / W = 1 + s - lam := by
              dsimp only [lam]; field_simp [hWp.ne']
            dsimp only [τ0]; linarith,
          by rw [div_le_iff₀ hWp]; linarith, le_rfl⟩
        (by
          have h1s : 1 + s - τ0 ≤ lam := by
            have hdiv_le : ((1 + s) * W - M) / W ≤ ((1 + s) * W - M) / (w0 + w1 + w3) :=
              div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
            have hlhs : ((1 + s) * W - M) / W = 1 + s - lam := by
              dsimp only [lam]; field_simp [hWp.ne']
            dsimp only [τ0]; linarith
          have heq : w1 * (1 + s - τ1) + w3 * (1 + s) = (w1 + w3) * (1 + s - τ0) := by
            dsimp only [τ1]; field_simp [hw1.ne']; ring
          rw [heq]; nlinarith)
        (by dsimp only [τ1]; field_simp [hw1.ne']; ring)
        ⟨by ring, by ring, by ring⟩
        (by
          have heq : (1 - (1 + s - τ0)) * (1 - (1 + s - τ1)) * (w0 * w1) +
              (1 - (1 + s - τ0)) * (1 - (1 + s)) * (w0 * w3) +
              (1 - (1 + s)) * (1 - (1 + s)) * (w2 * w3) =
              w0 * (w1 + w3) * (τ0 - s) ^ 2 + s ^ 2 * (w2 * w3) := by
            dsimp only [τ1]; field_simp [hw1.ne']; ring
          rw [heq]; positivity)
    · -- Piece C: `MA < M < MB` — linear interpolation + exact 4-term SoS!
      push Not at hA hB
      exact s21_posetN_pieceC w hw s hs M hA hB

/-- Self-duality corollary: `posetN.rev` also satisfies `StrongQuadSionPE` (via `0 ↔ 3, 1 ↔ 2`)! -/
theorem strongQuadSionPE_N_poset_rev : StrongQuadSionPE posetN.rev := by
  let σ : Fin 4 ≃ Fin 4 :=
    { toFun := ![3, 2, 1, 0]
      invFun := ![3, 2, 1, 0]
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  have hadj : ∀ a b : Fin 4, posetN.rev.adj (σ a) (σ b) = posetN.adj a b := fun a b => by
    fin_cases a <;> fin_cases b <;> decide
  intro w hw s hs M hM0 hMle
  let w' : Fin 4 → ℝ := fun i => w (σ i)
  have hW_eq : ∑ i : Fin 4, w' i = ∑ i : Fin 4, w i := σ.sum_comp w
  obtain ⟨m', hm'_bd, hm'_sum, hm'_up, hm'_C, hm'_Q⟩ :=
    strongQuadSionPE_N_poset w' (fun i => hw _) s hs M hM0 (by rwa [hW_eq])
  let m : Fin 4 → ℝ := fun i => m' (σ.symm i)
  refine ⟨m, fun i => by simpa [m, w'] using hm'_bd (σ.symm i),
    by rw [← σ.sum_comp m]; simpa [m] using hm'_sum,
    fun U hU => by
      let U' : Finset (Fin 4) := Finset.univ.filter fun i => σ i ∈ U
      have hU' : IsUpSet posetN U' := fun x hx y hyx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hx).2 _ (by rw [hadj]; exact hyx)⟩
      have hsm : ∑ i ∈ U, m i = ∑ i ∈ U', m' i := by
        have h1 : ∑ i ∈ U, m i = ∑ i : Fin 4, if i ∈ U then m i else 0 := by
          rw [← Finset.sum_filter]; simp
        rw [h1, ← σ.sum_comp]; simp [m, U', Finset.sum_filter]
      have hsw : ∑ i ∈ U, w i = ∑ i ∈ U', w' i := by
        have h1 : ∑ i ∈ U, w i = ∑ i : Fin 4, if i ∈ U then w i else 0 := by
          rw [← Finset.sum_filter]; simp
        rw [h1, ← σ.sum_comp]; simp [w', U', Finset.sum_filter]
      rw [hsm, hsw, ← hW_eq]; exact hm'_up U' hU',
    fun C hC => by
      let C' : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => C (σ i) (σ j)
      have hC' : IsotoneSkewConeR posetN C' :=
        ⟨fun i j => hC.1 _ _,
         fun u v huv => hC.2.1 _ _ (by rw [hadj]; exact huv),
         fun u v z huv h1 h2 h3 h4 h5 h6 => hC.2.2 _ _ _ (by rw [hadj]; exact huv)
           (fun h => h1 (σ.injective h)) (fun h => h2 (σ.injective h))
           (by rw [hadj]; exact h3) (by rw [hadj]; exact h4)
           (by rw [hadj]; exact h5) (by rw [hadj]; exact h6)⟩
      have hseq : ∑ i, ∑ j, m i * C i j * w j = ∑ i, ∑ j, m' i * C' i j * w' j := by
        rw [← σ.sum_comp]; exact Finset.sum_congr rfl fun i _ => by rw [← σ.sum_comp]; simp [m, C', w']
      rw [hseq]; exact hm'_C C' hC',
    by
      have hQeq : posetQuadQ posetN.rev w s m = posetQuadQ posetN w' s m' := by
        unfold posetQuadQ; rw [← σ.sum_comp]
        exact Finset.sum_congr rfl fun x _ => by rw [← σ.sum_comp]; simp [hadj, m, w']
      have hsqeq : ∑ i, (m i - w i) ^ 2 = ∑ i, (m' i - w' i) ^ 2 := by
        rw [← σ.sum_comp]; simp [m, w']
      rw [hQeq, hsqeq, ← hW_eq]; exact hm'_Q⟩

end DATG.Capstone
