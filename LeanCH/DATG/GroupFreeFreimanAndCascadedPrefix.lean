/-
  LeanCH/DATG/GroupFreeFreimanAndCascadedPrefix.lean
  Stage `§5.37` Modular Leaf Module #1 (Module 68) — Group-Free Zero-Excess
  Directed Freiman–Plünnecke Theory, Constructive Sink-Chain Fiber-SOS (`Certificate GF`),
  VC-Dim-2 `101`-Free Weighted All-`q` CH & Positive-Tight Classification, Unconditional
  `q = 2` Bilateral Stopping Modularity (`A2`), Deterministic `L`-Step Geometric Cascaded
  Prefix Cuts, Terminal-Sample Reuse, & Sharp Internal-Arc Excess of Strong `QFree(q)` Traps:

  - **Part 1 — Group-Free Zero-Excess Directed Freiman–Plünnecke & Fiber-SOS (`Carbon #7` Thms 3.1–3.2):**
    `AcyclicFirstLayers`, `acyclicFirstLayers_of_maxOutDeg_le_q`,
    `groupFree_zeroExcess_directed_freiman_plunnecke`,
    `sinkChainMultiplicity`, `sinkChainResidual`, `sinkChainCollisions`,
    `groupFree_sinkChain_quadIdentity_and_fiberSOS`.
  - **Part 2 — VC-Dim-2 `101`-Free Weighted All-`q` CH & Positive-Tight Classification (`Carbon #7` Thm 1.1):**
    `Is101Free`, `is101Free_binaryInduce`, `is101Free_weightedBinaryCH`,
    `is101Free_positiveTight_classification`.
  - **Part 3 — Unconditional `q = 2` Bilateral Stopping Modularity (`A2`) & One-Sided Partition (`Carbon #7` Thms 2.1–2.2(1)):**
    `IsStoppingSet`, `IsBilateralStoppingSet`, `IsDigraphModule`,
    `q2_positiveTight_isTournament_and_bilateralStopping_isModule`,
    `bilateralStopping_gCycle_oneSided_partition`.
  - **Part 4 — Deterministic `L`-Step Geometric Cascaded Prefix Cuts & Terminal-Sample Reuse (`Carbon #1` Thm 1.1 & Lem 1.2):**
    `cascadeWeight`, `cascadeTailSum`,
    `geometric_cascaded_prefix_cut_identities_and_row_bill`,
    `terminal_sample_reuse_algebraic_bound_and_degeneracy`.
  - **Part 5 — Sharp Internal-Arc Excess on Strong `QFree(q)` Traps & `T^*_{g,r}` (`Carbon #1` Prop 2.3):**
    `totalArcCount`, `strong_qfree_trap_excess_sharp_r0_r1_r2_and_general`,
    `sharpTrapDigraph`, `sharpTrapDigraph_strong_qfree_and_exact_excess`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.AllQOAIAndL02
import LeanCH.DATG.PositiveIntertwinersAndMovableDiag

open scoped BigOperators Classical Matrix
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Group-Free Zero-Excess Directed Freiman–Plünnecke & Fiber-SOS
    ========================================================================== -/

/-- Every first layer `D[O_x]` is acyclic: every nonempty subset `S ⊆ O_x` has a sink in `S`. -/
def AcyclicFirstLayers {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ x : Fin n, ∀ S : Finset (Fin n), S ⊆ D.outNbrs x → S.Nonempty →
    ∃ s ∈ S, Disjoint (D.outNbrs s) S

private lemma exists_sink_of_card_le_q {n q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) {S : Finset (Fin n)} (hS : S.Nonempty) (hcard : S.card ≤ q) :
    ∃ s ∈ S, Disjoint (D.outNbrs s) S := by
  by_contra hno
  push Not at hno
  have hstep : ∀ s : Fin n, s ∈ S → ∃ t ∈ S, D.adj s t = true := by
    intro s hs
    obtain ⟨t, ht1, ht2⟩ := Finset.not_disjoint_iff.mp (hno s hs)
    exact ⟨t, ht2, (Finset.mem_filter.mp ht1).2⟩
  choose g hg using fun s : {u // u ∈ S} => hstep s.1 s.2
  obtain ⟨v0, hv0⟩ := hS
  let stepS : {u // u ∈ S} → {u // u ∈ S} := fun s => ⟨g s, (hg s).1⟩
  let seq : ℕ → {u // u ∈ S} := fun k => stepS^[k] ⟨v0, hv0⟩
  have hwalk : ∀ a b : ℕ, a ≤ b → D.hasWalk (b - a) (seq a).1 (seq b).1 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d generalizing a with
    | zero => rfl
    | succ d ih =>
      have h1 : D.adj (seq a).1 (seq (a + 1)).1 = true := by
        have hstep_eq : seq (a + 1) = stepS (seq a) := Function.iterate_succ_apply' stepS a ⟨v0, hv0⟩
        rw [hstep_eq]
        exact (hg (seq a)).2
      have h2 : D.hasWalk d (seq (a + 1)).1 (seq (a + (d + 1))).1 := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (a + 1)
      exact ⟨(seq (a + 1)).1, h1, h2⟩
  have hnotinj : ¬Function.Injective (fun k : Fin (S.card + 1) => seq k.val) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · refine hfree ⟨j.val - i.val, by omega, by omega, (seq j.val).1, ?_⟩
    have hw := hwalk i.val j.val (le_of_lt hlt)
    rwa [hij] at hw
  · refine hfree ⟨i.val - j.val, by omega, by omega, (seq i.val).1, ?_⟩
    have hw := hwalk j.val i.val (le_of_lt hlt)
    rwa [← hij] at hw

/-- Any `QFree(q)` digraph with `Δ⁺(D) ≤ q` automatically has acyclic first layers. -/
lemma acyclicFirstLayers_of_maxOutDeg_le_q {n q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hmax : ∀ x : Fin n, D.outDeg x ≤ q) :
    AcyclicFirstLayers D := fun x _S hsub hne =>
  exists_sink_of_card_le_q D hfree hne ((Finset.card_le_card hsub).trans (hmax x))

private lemma hasWalk_snoc {n : ℕ} {D : OrientedDigraph n} {k : ℕ} {u v w : Fin n}
    (h1 : D.hasWalk k u v) (h2 : D.adj v w = true) : D.hasWalk (k + 1) u w := by
  induction k generalizing u with
  | zero => exact ⟨w, by rwa [show u = v from h1], rfl⟩
  | succ k ih =>
    obtain ⟨z, huz, hzv⟩ := h1
    exact ⟨z, huz, ih hzv⟩

private lemma hasWalk_last_edge {n : ℕ} {D : OrientedDigraph n} {k : ℕ} {u w : Fin n}
    (h : D.hasWalk (k + 1) u w) : ∃ v : Fin n, D.hasWalk k u v ∧ D.adj v w = true := by
  induction k generalizing u with
  | zero =>
    obtain ⟨z, huz, hzw⟩ := h
    exact ⟨u, rfl, by rwa [show z = w from hzw] at huz⟩
  | succ k ih =>
    obtain ⟨z, huz, hzw⟩ := h
    obtain ⟨v, hzv, hvw⟩ := ih hzw
    exact ⟨v, ⟨z, huz, hzv⟩, hvw⟩

private lemma mem_kOutBall_iff {n : ℕ} {D : OrientedDigraph n} {k : ℕ} {x y : Fin n} :
    y ∈ D.kOutBall k x ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ D.hasWalk m x y := by
  simp only [OrientedDigraph.kOutBall, Finset.mem_filter, Finset.mem_univ, true_and,
    D.cumBall_eq_true_iff]

private lemma kOutBall_one_eq_outNbrs {n : ℕ} (D : OrientedDigraph n) (x : Fin n) :
    D.kOutBall 1 x = D.outNbrs x := by
  ext y
  rw [mem_kOutBall_iff]
  simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hm1, hm2, hw⟩
    have hm : m = 1 := by omega
    subst hm
    obtain ⟨z, hxz, hzy⟩ := hw
    rwa [show z = y from hzy] at hxz
  · intro h
    exact ⟨1, le_rfl, le_rfl, ⟨y, h, rfl⟩⟩

private lemma kOutBall_succ_eq {n : ℕ} (D : OrientedDigraph n) {j : ℕ} (hj : 1 ≤ j) (x : Fin n) :
    D.kOutBall (j + 1) x = D.outNbrs x ∪ (D.kOutBall j x).biUnion D.outNbrs := by
  ext y
  rw [mem_kOutBall_iff, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hm1, hmj, hw⟩
    by_cases hm : m = 1
    · subst hm
      left
      obtain ⟨z, hxz, hzy⟩ := hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [show z = y from hzy] at hxz⟩
    · right
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨u, hxu, huy⟩ := hasWalk_last_edge hw
      exact ⟨u, mem_kOutBall_iff.mpr ⟨m', by omega, by omega, hxu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩
  · rintro (hy | ⟨u, hu, huy⟩)
    · exact ⟨1, le_rfl, by omega, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩
    · obtain ⟨m, hm1, hmj, hxu⟩ := mem_kOutBall_iff.mp hu
      exact ⟨m + 1, by omega, by omega, hasWalk_snoc hxu (Finset.mem_filter.mp huy).2⟩

private lemma outClosed_contains_reachable {n : ℕ} {D : OrientedDigraph n} {S : Finset (Fin n)}
    (hclosed : ∀ u ∈ S, D.outNbrs u ⊆ S) {k : ℕ} {u v : Fin n}
    (hu : u ∈ S) (hw : D.hasWalk k u v) : v ∈ S := by
  induction k generalizing u with
  | zero => exact (show u = v from hw) ▸ hu
  | succ k ih =>
    obtain ⟨z, huz, hzv⟩ := hw
    exact ih (hclosed u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩)) hzv

/-- **Group-Free Zero-Excess Directed Freiman–Plünnecke Theorem (`Carbon #7` Thm 3.1):**
    In any strongly connected `QFree(q)` digraph (`q ≥ 2`) of arbitrary order `n` with `δ⁺ ≥ d ≥ 1`,
    acyclic first layers, and `|H_2(x)| ≤ 2 d` everywhere, choosing any sink `f(x)` of `D[O_x]`:
    1. `D` is `d`-out-regular, `|H_2(x)| = 2 d`, `H_2(x) = O_x ∪ O_{f(x)}` disjointly, and all sinks
       of `D[O_x]` have identical out-neighborhood `O_{f(x)}`.
    2. `H_j(x) = ⋃_{r < j} O_{f^r(x)}` for every `x` and `j ≥ 1`.
    3. The `q` shells `O_x, O_{f(x)}, ..., O_{f^{q-1}(x)}` are pairwise disjoint, so
       `|H_j(x)| = j * d` for all `1 ≤ j ≤ q`, and `q * d + 1 ≤ n` unconditionally! -/
theorem groupFree_zeroExcess_directed_freiman_plunnecke {n q d : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (_hd : 1 ≤ d) (D : OrientedDigraph n) (hstrong : DATGStrong D)
    (hfree : ¬D.hasDirectedCycleLe q) (hdeg : ∀ x : Fin n, d ≤ D.outDeg x)
    (hacyc : AcyclicFirstLayers D) (h2ball : ∀ x : Fin n, (D.kOutBall 2 x).card ≤ 2 * d)
    (f : Fin n → Fin n)
    (hf : ∀ x : Fin n, f x ∈ D.outNbrs x ∧ Disjoint (D.outNbrs (f x)) (D.outNbrs x)) :
    (D.Outregular d ∧
     (∀ x : Fin n, (D.kOutBall 2 x).card = 2 * d) ∧
     (∀ x : Fin n, D.kOutBall 2 x = D.outNbrs x ∪ D.outNbrs (f x)) ∧
     (∀ x s' : Fin n, s' ∈ D.outNbrs x → Disjoint (D.outNbrs s') (D.outNbrs x) →
       D.outNbrs s' = D.outNbrs (f x))) ∧
    (∀ x : Fin n, ∀ j : ℕ, 1 ≤ j →
      D.kOutBall j x = (Finset.range j).biUnion (fun r => D.outNbrs (f^[r] x))) ∧
    ((∀ x : Fin n, ∀ r1 < q, ∀ r2 < q, r1 ≠ r2 →
      Disjoint (D.outNbrs (f^[r1] x)) (D.outNbrs (f^[r2] x))) ∧
     (∀ x : Fin n, ∀ j : ℕ, 1 ≤ j → j ≤ q → (D.kOutBall j x).card = j * d) ∧
     q * d + 1 ≤ n) := by
  -- Part (1): `d`-out-regularity, exact `H_2(x) = O_x ⊔ O_{f(x)}`, sink twin uniqueness
  have hsub2 : ∀ x : Fin n, D.outNbrs x ∪ D.outNbrs (f x) ⊆ D.kOutBall 2 x := by
    intro x y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact mem_kOutBall_iff.mpr ⟨1, le_rfl, by omega, ⟨y, (Finset.mem_filter.mp hy1).2, rfl⟩⟩
    · exact mem_kOutBall_iff.mpr ⟨2, by omega, le_rfl,
        ⟨f x, (Finset.mem_filter.mp (hf x).1).2, ⟨y, (Finset.mem_filter.mp hy2).2, rfl⟩⟩⟩
  have hreg : D.Outregular d := by
    intro x
    have hdisj : Disjoint (D.outNbrs x) (D.outNbrs (f x)) := (hf x).2.symm
    have hle1 : D.outDeg x + D.outDeg (f x) ≤ (D.kOutBall 2 x).card := by
      rw [OrientedDigraph.outDeg, OrientedDigraph.outDeg, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (hsub2 x)
    have hle2 := h2ball x
    have hd1 := hdeg x
    have hd2 := hdeg (f x)
    omega
  have h2eq : ∀ x : Fin n, D.kOutBall 2 x = D.outNbrs x ∪ D.outNbrs (f x) := by
    intro x
    have hdisj : Disjoint (D.outNbrs x) (D.outNbrs (f x)) := (hf x).2.symm
    have hcard : (D.outNbrs x ∪ D.outNbrs (f x)).card = 2 * d := by
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 := hreg x; have h2 := hreg (f x)
      unfold OrientedDigraph.outDeg at h1 h2; omega
    exact (Finset.eq_of_subset_of_card_le (hsub2 x) (by rw [hcard]; exact h2ball x)).symm
  have h2card : ∀ x : Fin n, (D.kOutBall 2 x).card = 2 * d := fun x => by
    rw [h2eq x, Finset.card_union_of_disjoint (hf x).2.symm]
    have h1 := hreg x; have h2 := hreg (f x)
    unfold OrientedDigraph.outDeg at h1 h2; omega
  have hOsub : ∀ x u : Fin n, u ∈ D.outNbrs x → D.outNbrs u ⊆ D.outNbrs x ∪ D.outNbrs (f x) := by
    intro x u hu y hy
    rw [← h2eq x]
    exact mem_kOutBall_iff.mpr ⟨2, by omega, le_rfl,
      ⟨u, (Finset.mem_filter.mp hu).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
  have hsink_eq : ∀ x s' : Fin n, s' ∈ D.outNbrs x → Disjoint (D.outNbrs s') (D.outNbrs x) →
      D.outNbrs s' = D.outNbrs (f x) := by
    intro x s' hs' hdisj
    have hsub : D.outNbrs s' ⊆ D.outNbrs (f x) := by
      intro y hy
      rcases Finset.mem_union.mp (hOsub x s' hs' hy) with hyx | hyf
      · exact False.elim (Finset.disjoint_left.mp hdisj hy hyx)
      · exact hyf
    have h1 := hreg s'; have h2 := hreg (f x)
    unfold OrientedDigraph.outDeg at h1 h2
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  -- Part (2): `H_j(x) = ⋃_{r < j} O_{f^r(x)}`
  have hball_eq : ∀ x : Fin n, ∀ j : ℕ, 1 ≤ j →
      D.kOutBall j x = (Finset.range j).biUnion (fun r => D.outNbrs (f^[r] x)) := by
    intro x j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    induction k with
    | zero =>
      simp [kOutBall_one_eq_outNbrs]
    | succ k ih =>
      rw [kOutBall_succ_eq D (by omega : 1 ≤ k + 1) x, ih (by omega)]
      ext y
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro (hy | ⟨u, ⟨r, hr, hur⟩, huy⟩)
        · exact ⟨0, by omega, by simpa using hy⟩
        · rcases Finset.mem_union.mp (hOsub (f^[r] x) u hur huy) with hy1 | hy2
          · exact ⟨r, by omega, hy1⟩
          · exact ⟨r + 1, by omega, by rwa [Function.iterate_succ_apply']⟩
      · rintro ⟨r, hr, hyr⟩
        by_cases hr0 : r = 0
        · subst hr0; left; simpa using hyr
        · right
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          refine ⟨f^[r' + 1] x, ⟨r', by omega, ?_⟩, hyr⟩
          rw [Function.iterate_succ_apply']
          exact (hf (f^[r'] x)).1
  -- Part (3): Pairwise disjointness of `O_{f^r(x)}` for `0 ≤ r < q`
  have hno_coll : ∀ t : ℕ, 1 ≤ t → t ≤ q - 1 →
      ∀ x : Fin n, Disjoint (D.outNbrs x) (D.outNbrs (f^[t] x)) := by
    by_contra hex
    push Not at hex
    have hP : ∃ t : ℕ, 1 ≤ t ∧ t ≤ q - 1 ∧
        ∃ x : Fin n, (D.outNbrs x ∩ D.outNbrs (f^[t] x)).Nonempty := by
      obtain ⟨t, ht1, ht2, x, hnd⟩ := hex
      exact ⟨t, ht1, ht2, x, Finset.nonempty_iff_ne_empty.mpr
        (by intro he; exact hnd (Finset.disjoint_iff_inter_eq_empty.mpr he))⟩
    classical
    set t := Nat.find hP
    have ht_spec : 1 ≤ t ∧ t ≤ q - 1 ∧ ∃ x : Fin n, (D.outNbrs x ∩ D.outNbrs (f^[t] x)).Nonempty :=
      Nat.find_spec hP
    obtain ⟨ht1, htq, x, hWne⟩ := ht_spec
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have hteq : t = 1 := by omega
      rw [hteq, Function.iterate_one] at hWne
      obtain ⟨z, hz⟩ := hWne
      exact Finset.disjoint_left.mp (hf x).2.symm (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
    let W := D.outNbrs x ∩ D.outNbrs (f^[t] x)
    obtain ⟨y, hyW, hyDisj⟩ := hacyc x W Finset.inter_subset_left hWne
    have hyx : y ∈ D.outNbrs x := (Finset.mem_inter.mp hyW).1
    have hyt : y ∈ D.outNbrs (f^[t] x) := (Finset.mem_inter.mp hyW).2
    have hmin_prev : Disjoint (D.outNbrs (f x)) (D.outNbrs (f^[t] x)) := by
      have hmin := Nat.find_min hP (show t - 1 < t by omega)
      by_contra hnd
      apply hmin
      refine ⟨by omega, by omega, f x, ?_⟩
      have heq : f^[t - 1] (f x) = f^[t] x := by
        rw [← Function.iterate_succ_apply, show (t - 1).succ = t by omega]
      rw [heq]
      exact Finset.nonempty_iff_ne_empty.mpr
        (by intro he; exact hnd (Finset.disjoint_iff_inter_eq_empty.mpr he))
    have hOy_sub : D.outNbrs y ⊆ D.outNbrs (f^[t + 1] x) := by
      intro z hz
      have hz1 : z ∈ D.outNbrs x ∪ D.outNbrs (f x) := hOsub x y hyx hz
      have hz2 : z ∈ D.outNbrs (f^[t] x) ∪ D.outNbrs (f^[t + 1] x) := by
        have hstep := hOsub (f^[t] x) y hyt hz
        have hfeq : f (f^[t] x) = f^[t + 1] x := (Function.iterate_succ_apply' f t x).symm
        rwa [hfeq] at hstep
      rcases Finset.mem_union.mp hz2 with hzt | hzt1
      · rcases Finset.mem_union.mp hz1 with hzx | hzfx
        · exact False.elim (Finset.disjoint_left.mp hyDisj hz (Finset.mem_inter.mpr ⟨hzx, hzt⟩))
        · exact False.elim (Finset.disjoint_left.mp hmin_prev hzfx hzt)
      · exact hzt1
    have hOy_eq : D.outNbrs y = D.outNbrs (f^[t + 1] x) := by
      have h1 := hreg y; have h2 := hreg (f^[t + 1] x)
      unfold OrientedDigraph.outDeg at h1 h2
      exact Finset.eq_of_subset_of_card_le hOy_sub (by omega)
    have hclosed : ∀ u ∈ D.kOutBall (t + 1) x, D.outNbrs u ⊆ D.kOutBall (t + 1) x := by
      intro u hu z hz
      rw [hball_eq x (t + 1) (by omega)] at hu ⊢
      obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp hu
      have hrt : r < t + 1 := Finset.mem_range.mp hr
      rcases Finset.mem_union.mp (hOsub (f^[r] x) u hur hz) with hzr | hzr1
      · exact Finset.mem_biUnion.mpr ⟨r, hr, hzr⟩
      · by_cases hrl : r < t
        · exact Finset.mem_biUnion.mpr ⟨r + 1, Finset.mem_range.mpr (by omega),
            by rwa [Function.iterate_succ_apply']⟩
        · have hr_eq : r = t := by omega
          subst hr_eq
          have hzt1 : z ∈ D.outNbrs (f^[t + 1] x) := by rwa [Function.iterate_succ_apply']
          rw [← hOy_eq] at hzt1
          rcases Finset.mem_union.mp (hOsub x y hyx hzt1) with hzx | hzfx
          · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), by simpa using hzx⟩
          · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr (by omega), by simpa using hzfx⟩
    have hfx_in : f x ∈ D.kOutBall (t + 1) x := by
      rw [hball_eq x (t + 1) (by omega)]
      exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), by simpa using (hf x).1⟩
    obtain ⟨k, hwk⟩ := hstrong (f x) x
    have hx_in : x ∈ D.kOutBall (t + 1) x := outClosed_contains_reachable hclosed hfx_in hwk
    obtain ⟨m, hm1, hmt, hwm⟩ := mem_kOutBall_iff.mp hx_in
    exact hfree ⟨m, hm1, by omega, x, hwm⟩
  have hdisj_all : ∀ x : Fin n, ∀ r1 < q, ∀ r2 < q, r1 ≠ r2 →
      Disjoint (D.outNbrs (f^[r1] x)) (D.outNbrs (f^[r2] x)) := by
    intro x r1 hr1 r2 hr2 hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := hno_coll (r2 - r1) (by omega) (by omega) (f^[r1] x)
      rwa [← Function.iterate_add_apply, show r2 - r1 + r1 = r2 by omega] at h
    · have h := hno_coll (r1 - r2) (by omega) (by omega) (f^[r2] x)
      rw [← Function.iterate_add_apply, show r1 - r2 + r2 = r1 by omega] at h
      exact h.symm
  have hcard_all : ∀ x : Fin n, ∀ j : ℕ, 1 ≤ j → j ≤ q → (D.kOutBall j x).card = j * d := by
    intro x j hj1 hjq
    rw [hball_eq x j hj1, Finset.card_biUnion]
    · have hsum : ∑ r ∈ Finset.range j, (D.outNbrs (f^[r] x)).card = ∑ _r ∈ Finset.range j, d :=
        Finset.sum_congr rfl fun r _ => hreg (f^[r] x)
      rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro r1 hr1 r2 hr2 hne
      exact hdisj_all x r1 (lt_of_lt_of_le (Finset.mem_range.mp hr1) hjq)
        r2 (lt_of_lt_of_le (Finset.mem_range.mp hr2) hjq) hne
  have horder : q * d + 1 ≤ n := by
    let x0 : Fin n := ⟨0, hn⟩
    have hx0_not : x0 ∉ D.kOutBall q x0 := by
      intro hm
      obtain ⟨m, hm1, hmq, hwm⟩ := mem_kOutBall_iff.mp hm
      exact hfree ⟨m, hm1, hmq, x0, hwm⟩
    have hsub : insert x0 (D.kOutBall q x0) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx0_not, hcard_all x0 q (by omega) le_rfl,
      Finset.card_univ, Fintype.card_fin] at hle
    omega
  exact ⟨⟨hreg, h2card, h2eq, hsink_eq⟩, hball_eq, ⟨hdisj_all, hcard_all, horder⟩⟩

/-- Sink-chain multiplicity `m_f(x, y) = ∑_{t=0}^{q-2} 1[f^t(x) → y]`. -/
def sinkChainMultiplicity (q : ℕ) {n : ℕ} (D : OrientedDigraph n) (f : Fin n → Fin n)
    (x y : Fin n) : ℝ :=
  ∑ t ∈ Finset.range (q - 1), if D.adj (f^[t] x) y = true then (1 : ℝ) else 0

/-- Sink-chain residual `R_{xy}^{(f)} = 1[y ∉ {x} ∪ I_x] · (1 - m_f(x, y))`. -/
def sinkChainResidual (q : ℕ) {n : ℕ} (D : OrientedDigraph n) (f : Fin n → Fin n)
    (x y : Fin n) : ℝ :=
  if y = x ∨ D.adj y x = true then 0 else 1 - sinkChainMultiplicity q D f x y

/-- Fiber collision count `c_f(x, y) = |{t ∈ [1, q - 2] : f^t(x) = f^t(y)}|`. -/
def sinkChainCollisions (q : ℕ) {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) : ℝ :=
  ∑ t ∈ Finset.Ico 1 (q - 1), if f^[t] x = f^[t] y then (1 : ℝ) else 0

private lemma iterate_hasWalk {n : ℕ} {D : OrientedDigraph n} {f : Fin n → Fin n}
    (hf : ∀ x : Fin n, D.adj x (f x) = true) :
    ∀ t : ℕ, ∀ x : Fin n, D.hasWalk t x (f^[t] x)
  | 0, _ => rfl
  | t + 1, x => hasWalk_snoc (iterate_hasWalk hf t x) (by
      rw [Function.iterate_succ_apply']; exact hf (f^[t] x))

/-- **Group-Free Sink-Chain Matrix Identity `(GF-2)` & Fiber-SOS Certificate (`Carbon #7` Thm 3.2):**
    For every `q ≥ 2`, every sinkless `QFree(q)` digraph `D`, and every successor selector `f`:
    1. Exact `(GF-2)` quadratic identity:
       `q (∑ w)² - ∑_x w_x ((M w)_x + ∑_{t=0}^{q-2} (M w)_{f^t(x)}) =
        ∑_{t=1}^{q-2} (∑_x w_x² - ∑_x w_x w_{f^t(x)}) + q ∑_{x,y} w_x w_y R_{xy}^{(f)}`.
    2. Exact `(GF-SOS)` fiber sum-of-squares identity for every `t`:
       `(∑_x w_x² - ∑_x w_x w_{f^t(x)}) + (1/2) ∑_{x≠y, f^t(x)=f^t(y)} w_x w_y
        = (1/2) ∑_v (w_v - ∑_{y : f^t(y) = v} w_y)²`.
    3. Sharp Fiber-SOS sufficiency (`Certificate GF`): whenever
       `c_f(x, y) ≤ q (R_{xy}^{(f)} + R_{yx}^{(f)})` for all `x ≠ y` (in particular under
       `2 c_f ≤ q (R + Rᵀ)`), `WeightedBinaryCH q D` holds unconditionally! -/
theorem groupFree_sinkChain_quadIdentity_and_fiberSOS {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (f : Fin n → Fin n) (hf : ∀ x : Fin n, D.adj x (f x) = true) :
    (∀ w : Fin n → ℝ,
      (q : ℝ) * (∑ x : Fin n, w x) ^ 2 -
        ∑ x : Fin n, w x * (binaryRowScore q D w x +
          ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x)) =
      (∑ t ∈ Finset.Ico 1 (q - 1), (∑ x : Fin n, (w x) ^ 2 - ∑ x : Fin n, w x * w (f^[t] x))) +
      (q : ℝ) * ∑ x : Fin n, ∑ y : Fin n, w x * w y * sinkChainResidual q D f x y) ∧
    (∀ (t : ℕ) (w : Fin n → ℝ),
      (∑ x : Fin n, (w x) ^ 2 - ∑ x : Fin n, w x * w (f^[t] x)) +
        (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n,
          (if x ≠ y ∧ f^[t] x = f^[t] y then w x * w y else 0) =
      (1 / 2 : ℝ) * ∑ v : Fin n,
        (w v - ∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) ^ 2) ∧
    ((∀ x y : Fin n, x ≠ y →
        sinkChainCollisions q f x y ≤
          (q : ℝ) * (sinkChainResidual q D f x y + sinkChainResidual q D f y x)) →
      WeightedBinaryCH q D) := by
  have hm_zero : ∀ x y : Fin n, (y = x ∨ D.adj y x = true) → sinkChainMultiplicity q D f x y = 0 := by
    intro x y hy
    unfold sinkChainMultiplicity
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_lt : t < q - 1 := Finset.mem_range.mp ht
    split_ifs with hadj
    · exfalso
      have hw1 : D.hasWalk (t + 1) x y := hasWalk_snoc (iterate_hasWalk hf t x) hadj
      rcases hy with rfl | hyx
      · exact hfree ⟨t + 1, by omega, by omega, y, hw1⟩
      · exact hfree ⟨t + 2, by omega, by omega, x, hasWalk_snoc hw1 hyx⟩
    · rfl
  have hR_eq : ∀ x y : Fin n,
      sinkChainResidual q D f x y =
        (if y = x then 0 else 1) - (if D.adj y x = true then 1 else 0) -
        sinkChainMultiplicity q D f x y := by
    intro x y
    unfold sinkChainResidual
    by_cases hxy : y = x
    · subst hxy
      rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, D.irrefl y, ite_eq_right (by decide),
        hm_zero y y (Or.inl rfl)]; ring
    · by_cases hyx : D.adj y x = true
      · rw [ite_eq_left (Or.inr hyx), ite_eq_right hxy, ite_eq_left hyx, hm_zero x y (Or.inr hyx)]; ring
      · rw [ite_eq_right (by tauto), ite_eq_right hxy, ite_eq_right hyx]; ring
  have hquad : ∀ w : Fin n → ℝ,
      (q : ℝ) * (∑ x : Fin n, w x) ^ 2 -
        ∑ x : Fin n, w x * (binaryRowScore q D w x +
          ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x)) =
      (∑ t ∈ Finset.Ico 1 (q - 1), (∑ x : Fin n, (w x) ^ 2 - ∑ x : Fin n, w x * w (f^[t] x))) +
      (q : ℝ) * ∑ x : Fin n, ∑ y : Fin n, w x * w y * sinkChainResidual q D f x y := by
    intro w
    have hsplit_range : ∀ g : ℕ → ℝ,
        ∑ t ∈ Finset.range (q - 1), g t = g 0 + ∑ t ∈ Finset.Ico 1 (q - 1), g t := by
      intro g
      have hq1 : 1 ≤ q - 1 := by omega
      have hIco : Finset.range (q - 1) = insert 0 (Finset.Ico 1 (q - 1)) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_insert (by simp)]
    have hskew : ∑ x : Fin n, ∑ y : Fin n,
        w x * w y * ((if D.adj x y = true then (1 : ℝ) else 0) -
                     (if D.adj y x = true then (1 : ℝ) else 0)) = 0 := by
      have h1 : ∑ x : Fin n, ∑ y : Fin n, w x * w y * (if D.adj y x = true then (1 : ℝ) else 0) =
          ∑ x : Fin n, ∑ y : Fin n, w x * w y * (if D.adj x y = true then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, sub_self]
    have hsq : (∑ x : Fin n, w x) ^ 2 =
        (∑ x : Fin n, (w x) ^ 2) + ∑ x : Fin n, ∑ y : Fin n, w x * w y * (if y = x then 0 else 1) := by
      rw [sq, Finset.sum_mul]
      have : ∀ x : Fin n, w x * ∑ y : Fin n, w y =
          (w x) ^ 2 + ∑ y : Fin n, w x * w y * (if y = x then 0 else 1) := fun x => by
        rw [Finset.mul_sum]
        have hsep : (w x) ^ 2 = ∑ y : Fin n, w x * w y * (if y = x then 1 else 0) := by
          simp [sq]
        rw [hsep, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib]
    have hdiag_cnt : ∑ _t ∈ Finset.Ico 1 (q - 1), ∑ x : Fin n, (w x) ^ 2 =
        ((q : ℝ) - 2) * ∑ x : Fin n, (w x) ^ 2 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcast : ((q - 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 2 := by
        have h1 : q - 1 - 1 + 2 = q := by omega
        have h2 : ((q - 1 - 1 + 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith
      rw [hcast]
    have hR_sum : ∑ x : Fin n, ∑ y : Fin n, w x * w y * sinkChainResidual q D f x y =
        (∑ x : Fin n, ∑ y : Fin n, w x * w y * (if y = x then 0 else 1)) -
        (∑ x : Fin n, ∑ y : Fin n, w x * w y * (if D.adj y x = true then 1 else 0)) -
        (∑ x : Fin n, ∑ t ∈ Finset.range (q - 1), w x * ∑ y ∈ D.outNbrs (f^[t] x), w y) := by
      simp_rw [hR_eq, mul_sub, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold sinkChainMultiplicity
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [OrientedDigraph.outNbrs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    have hLHS_exp : ∑ x : Fin n, w x * (binaryRowScore q D w x +
          ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x)) =
        2 * (∑ x : Fin n, (w x) ^ 2) +
        (∑ t ∈ Finset.Ico 1 (q - 1), ∑ x : Fin n, w x * w (f^[t] x)) +
        (q : ℝ) * (∑ x : Fin n, ∑ y : Fin n, w x * w y * (if D.adj x y = true then 1 else 0)) +
        (q : ℝ) * (∑ x : Fin n, ∑ t ∈ Finset.range (q - 1), w x * ∑ y ∈ D.outNbrs (f^[t] x), w y) := by
      have hterm : ∀ x : Fin n,
          w x * (binaryRowScore q D w x + ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x)) =
          2 * (w x) ^ 2 +
          (∑ t ∈ Finset.Ico 1 (q - 1), w x * w (f^[t] x)) +
          (q : ℝ) * (∑ y : Fin n, w x * w y * (if D.adj x y = true then 1 else 0)) +
          (q : ℝ) * (∑ t ∈ Finset.range (q - 1), w x * ∑ y ∈ D.outNbrs (f^[t] x), w y) := by
        intro x
        unfold binaryRowScore
        rw [Finset.sum_add_distrib, hsplit_range (fun t => w (f^[t] x))]
        simp only [Function.iterate_zero, id_eq]
        have hox : ∑ y ∈ D.outNbrs x, w y = ∑ y : Fin n, w y * (if D.adj x y = true then 1 else 0) := by
          simp only [OrientedDigraph.outNbrs, Finset.sum_filter]
          exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        rw [hox]
        have hm1 : w x * ((q : ℝ) * ∑ y : Fin n, w y * (if D.adj x y = true then 1 else 0)) =
            (q : ℝ) * ∑ y : Fin n, w x * w y * (if D.adj x y = true then 1 else 0) := by
          rw [← mul_assoc, mul_comm (w x) (q : ℝ), mul_assoc, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun y _ => by ring
        have hm2 : w x * ∑ t ∈ Finset.range (q - 1), (q : ℝ) * ∑ y ∈ D.outNbrs (f^[t] x), w y =
            (q : ℝ) * ∑ t ∈ Finset.range (q - 1), w x * ∑ y ∈ D.outNbrs (f^[t] x), w y := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        have hm3 : w x * ∑ t ∈ Finset.Ico 1 (q - 1), w (f^[t] x) =
            ∑ t ∈ Finset.Ico 1 (q - 1), w x * w (f^[t] x) := Finset.mul_sum _ _ _
        rw [mul_add, mul_add, mul_add, mul_add, hm1, hm2, hm3]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ x : Fin n, 2 * (w x) ^ 2 = 2 * ∑ x : Fin n, (w x) ^ 2 := by rw [← Finset.mul_sum]
      have h2 : ∑ x : Fin n, ∑ t ∈ Finset.Ico 1 (q - 1), w x * w (f^[t] x) =
          ∑ t ∈ Finset.Ico 1 (q - 1), ∑ x : Fin n, w x * w (f^[t] x) := Finset.sum_comm
      have h3 : ∑ x : Fin n, (q : ℝ) * ∑ y : Fin n, w x * w y * (if D.adj x y = true then 1 else 0) =
          (q : ℝ) * ∑ x : Fin n, ∑ y : Fin n, w x * w y * (if D.adj x y = true then 1 else 0) := by
        rw [← Finset.mul_sum]
      have h4 : ∑ x : Fin n, (q : ℝ) * ∑ t ∈ Finset.range (q - 1), w x * ∑ y ∈ D.outNbrs (f^[t] x), w y =
          (q : ℝ) * ∑ x : Fin n, ∑ t ∈ Finset.range (q - 1), w x * ∑ y ∈ D.outNbrs (f^[t] x), w y := by
        rw [← Finset.mul_sum]
      rw [h1, h2, h3, h4]
    rw [hsq, hLHS_exp, Finset.sum_sub_distrib, hdiag_cnt, hR_sum]
    have hskew' : ∑ x : Fin n, ∑ y : Fin n, w x * w y * (if D.adj x y = true then (1 : ℝ) else 0) =
        ∑ x : Fin n, ∑ y : Fin n, w x * w y * (if D.adj y x = true then (1 : ℝ) else 0) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib] at hskew
      linarith
    rw [hskew']
    ring
  have hsos : ∀ (t : ℕ) (w : Fin n → ℝ),
      (∑ x : Fin n, (w x) ^ 2 - ∑ x : Fin n, w x * w (f^[t] x)) +
        (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n,
          (if x ≠ y ∧ f^[t] x = f^[t] y then w x * w y else 0) =
      (1 / 2 : ℝ) * ∑ v : Fin n,
        (w v - ∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) ^ 2 := by
    intro t w
    have hfib_sq : ∑ v : Fin n, (∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) ^ 2 =
        (∑ x : Fin n, (w x) ^ 2) +
        ∑ x : Fin n, ∑ y : Fin n, if x ≠ y ∧ f^[t] x = f^[t] y then w x * w y else 0 := by
      have h1 : ∀ v : Fin n, (∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) ^ 2 =
          ∑ x : Fin n, ∑ y : Fin n, if f^[t] x = v ∧ f^[t] y = v then w x * w y else 0 := fun v => by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : f^[t] x = v
        · simp only [hx, ↓reduceIte, true_and]
        · simp only [hx, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans ∑ x : Fin n, ∑ y : Fin n, ∑ v : Fin n,
          if f^[t] x = v ∧ f^[t] y = v then w x * w y else 0
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · have hinner : ∀ x y : Fin n,
            (∑ v : Fin n, if f^[t] x = v ∧ f^[t] y = v then w x * w y else 0) =
            if f^[t] x = f^[t] y then w x * w y else 0 := fun x y => by
          by_cases hxy : f^[t] x = f^[t] y
          · rw [ite_eq_left hxy]
            have : ∀ v : Fin n, (if f^[t] x = v ∧ f^[t] y = v then w x * w y else 0) =
                if v = f^[t] x then w x * w y else 0 := fun v => by
              by_cases hv : v = f^[t] x
              · subst hv; simp [hxy.symm]
              · simp [hv, Ne.symm hv]
            simp_rw [this]; simp
          · rw [ite_eq_right hxy]
            refine Finset.sum_eq_zero fun v _ => ?_
            rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hxy (h1.trans h2.symm)
        simp_rw [hinner]
        have hdiag : ∀ x : Fin n,
            (∑ y : Fin n, if f^[t] x = f^[t] y then w x * w y else 0) =
            (w x) ^ 2 + ∑ y : Fin n, if x ≠ y ∧ f^[t] x = f^[t] y then w x * w y else 0 := fun x => by
          have : (w x) ^ 2 = ∑ y : Fin n, if x = y then w x * w y else 0 := by simp [sq]
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        simp_rw [hdiag, Finset.sum_add_distrib]
    have hfib_lin : ∑ v : Fin n, w v * ∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y =
        ∑ y : Fin n, w y * w (f^[t] y) := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ∀ v : Fin n, (if f^[t] y = v then w v * w y else 0) =
          if v = f^[t] y then w y * w v else 0 := fun v => by
        by_cases hv : v = f^[t] y
        · subst hv; simp [mul_comm]
        · simp [hv, Ne.symm hv]
      simp_rw [this]; simp
    have hexp : ∀ v : Fin n,
        (w v - ∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) ^ 2 =
        (w v) ^ 2 - 2 * (w v * ∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) +
        (∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) ^ 2 := fun v => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hfib_lin, hfib_sq]
    ring
  refine ⟨hquad, hsos, ?_⟩
  intro hcrit w hw
  have hK_nn : 0 ≤ (q : ℝ) * (∑ x : Fin n, w x) ^ 2 -
      ∑ x : Fin n, w x * (binaryRowScore q D w x +
        ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x)) := by
    rw [hquad w]
    have hR_diag : ∀ x : Fin n, sinkChainResidual q D f x x = 0 := fun x => by
      simp [sinkChainResidual]
    have hR_symm : (q : ℝ) * ∑ x : Fin n, ∑ y : Fin n, w x * w y * sinkChainResidual q D f x y =
        (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n,
          if x ≠ y then w x * w y * ((q : ℝ) * (sinkChainResidual q D f x y + sinkChainResidual q D f y x))
          else 0 := by
      have hsw : ∑ x : Fin n, ∑ y : Fin n, w x * w y * sinkChainResidual q D f y x =
          ∑ x : Fin n, ∑ y : Fin n, w x * w y * sinkChainResidual q D f x y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hzero : ∀ x y : Fin n,
          (if x ≠ y then w x * w y * ((q : ℝ) * (sinkChainResidual q D f x y + sinkChainResidual q D f y x))
           else 0) =
          (q : ℝ) * (w x * w y * sinkChainResidual q D f x y) +
          (q : ℝ) * (w x * w y * sinkChainResidual q D f y x) := fun x y => by
        by_cases hxy : x = y
        · subst hxy; simp [hR_diag]
        · rw [ite_eq_left hxy]; ring
      simp_rw [hzero, Finset.sum_add_distrib, ← Finset.mul_sum, hsw]; ring
    have hcoll_sum : ∑ t ∈ Finset.Ico 1 (q - 1),
        (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n,
          (if x ≠ y ∧ f^[t] x = f^[t] y then w x * w y else 0) =
        (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n,
          if x ≠ y then w x * w y * sinkChainCollisions q f x y else 0 := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x ≠ y
      · rw [ite_eq_left hxy, sinkChainCollisions, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hft : f^[t] x = f^[t] y <;> simp [hxy, hft]
      · rw [ite_eq_right hxy]
        exact Finset.sum_eq_zero fun t _ => by simp [hxy]
    have hdecomp : (∑ t ∈ Finset.Ico 1 (q - 1),
          (∑ x : Fin n, (w x) ^ 2 - ∑ x : Fin n, w x * w (f^[t] x))) +
        (q : ℝ) * ∑ x : Fin n, ∑ y : Fin n, w x * w y * sinkChainResidual q D f x y =
        (∑ t ∈ Finset.Ico 1 (q - 1), (1 / 2 : ℝ) * ∑ v : Fin n,
          (w v - ∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) ^ 2) +
        (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n,
          if x ≠ y then w x * w y *
            ((q : ℝ) * (sinkChainResidual q D f x y + sinkChainResidual q D f y x) -
              sinkChainCollisions q f x y) else 0 := by
      have hsos_sum : ∑ t ∈ Finset.Ico 1 (q - 1), (1 / 2 : ℝ) * ∑ v : Fin n,
            (w v - ∑ y ∈ Finset.univ.filter (fun y => f^[t] y = v), w y) ^ 2 =
          (∑ t ∈ Finset.Ico 1 (q - 1),
            (∑ x : Fin n, (w x) ^ 2 - ∑ x : Fin n, w x * w (f^[t] x))) +
          (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n,
            if x ≠ y then w x * w y * sinkChainCollisions q f x y else 0 := by
        simp_rw [← hsos, Finset.sum_add_distrib, hcoll_sum]
      rw [hsos_sum, hR_symm]
      have hsub : ∀ x y : Fin n,
          (if x ≠ y then w x * w y * ((q : ℝ) * (sinkChainResidual q D f x y + sinkChainResidual q D f y x)) else 0) =
          (if x ≠ y then w x * w y * sinkChainCollisions q f x y else 0) +
          (if x ≠ y then w x * w y * ((q : ℝ) * (sinkChainResidual q D f x y + sinkChainResidual q D f y x) -
            sinkChainCollisions q f x y) else 0) := fun x y => by split_ifs <;> ring
      simp_rw [hsub, Finset.sum_add_distrib]; ring
    rw [hdecomp]
    refine add_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun v _ => sq_nonneg _)) ?_
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
    split_ifs with hxy
    · exact mul_nonneg (mul_nonneg (hw x) (hw y)) (sub_nonneg.mpr (hcrit x y hxy))
    · exact le_rfl
  by_contra hbad
  push Not at hbad
  have hsum_pos : 0 < ∑ x : Fin n, w x := by
    by_contra hle; push Not at hle
    have hw0 : ∀ x, w x = 0 := fun x =>
      le_antisymm (by have := Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ x); linarith) (hw x)
    have h0 := hbad ⟨0, hn⟩
    simp [hw0] at h0
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hstrict : (q : ℝ) * (∑ x : Fin n, w x) ^ 2 <
      ∑ x : Fin n, w x * (binaryRowScore q D w x +
        ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x)) := by
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin n, 0 < w x0 := by
      by_contra h0; push Not at h0
      have := Finset.sum_nonpos (s := Finset.univ) fun x _ => h0 x
      linarith
    have hterm_le : ∀ x : Fin n,
        w x * ((q : ℝ) * ∑ y : Fin n, w y) ≤
        w x * (binaryRowScore q D w x + ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x)) := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (hw x)
      have h1 : ∑ y : Fin n, w y ≤ binaryRowScore q D w x := (hbad x).le
      have h2 : ((q - 1 : ℕ) : ℝ) * ∑ y : Fin n, w y ≤
          ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x) := by
        calc ((q - 1 : ℕ) : ℝ) * ∑ y : Fin n, w y
            = ∑ _t ∈ Finset.range (q - 1), ∑ y : Fin n, w y := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun t _ => (hbad (f^[t] x)).le
      have hcast : 1 + ((q - 1 : ℕ) : ℝ) = (q : ℝ) := by
        exact_mod_cast (show 1 + (q - 1) = q by omega)
      nlinarith
    have hterm_lt :
        w x0 * ((q : ℝ) * ∑ y : Fin n, w y) <
        w x0 * (binaryRowScore q D w x0 + ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x0)) := by
      refine mul_lt_mul_of_pos_left ?_ hx0
      have h1 : ∑ y : Fin n, w y < binaryRowScore q D w x0 := hbad x0
      have h2 : ((q - 1 : ℕ) : ℝ) * ∑ y : Fin n, w y ≤
          ∑ t ∈ Finset.range (q - 1), binaryRowScore q D w (f^[t] x0) := by
        calc ((q - 1 : ℕ) : ℝ) * ∑ y : Fin n, w y
            = ∑ _t ∈ Finset.range (q - 1), ∑ y : Fin n, w y := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun t _ => (hbad (f^[t] x0)).le
      have hcast : 1 + ((q - 1 : ℕ) : ℝ) = (q : ℝ) := by
        exact_mod_cast (show 1 + (q - 1) = q by omega)
      nlinarith
    have hsum_lt := Finset.sum_lt_sum (fun x _ => hterm_le x) ⟨x0, Finset.mem_univ x0, hterm_lt⟩
    calc (q : ℝ) * (∑ x : Fin n, w x) ^ 2
        = ∑ x : Fin n, w x * ((q : ℝ) * ∑ y : Fin n, w y) := by
          rw [← Finset.sum_mul]; ring
      _ < _ := hsum_lt
  linarith

/-! ==========================================================================
    Part 2 — VC-Dim-2 `101`-Free Weighted All-`q` CH & Positive-Tight Classification
    ========================================================================== -/

/-- A loopless digraph is `101`-free (linear-interval) if under some linear order `ord : Fin n ≃ Fin n`,
    every open out-neighborhood `O_x` is a contiguous interval (no pattern `101`). -/
def Is101Free {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∃ ord : Fin n ≃ Fin n, ∀ x a b c : Fin n,
    (ord a).val < (ord b).val → (ord b).val < (ord c).val →
    D.adj x a = true → D.adj x c = true → D.adj x b = true

/-- `101`-freeness is hereditary under taking induced subdigraphs. -/
lemma is101Free_binaryInduce {n m : ℕ} {D : OrientedDigraph n} (h : Is101Free D)
    (f : Fin m → Fin n) (hf : Function.Injective f) : Is101Free (binaryInduce D f) := by
  obtain ⟨ord, hord⟩ := h
  let key : Fin m → ℕ := fun i => (ord (f i)).val
  have hkey_inj : Function.Injective key := fun i j hij =>
    hf (ord.injective (Fin.ext hij))
  let rank : Fin m → Fin m := fun i =>
    ⟨(Finset.univ.filter fun j : Fin m => key j < key i).card, by
      calc (Finset.univ.filter fun j : Fin m => key j < key i).card
          < (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
            intro heq
            have : i ∈ Finset.univ.filter fun j : Fin m => key j < key i := by
              rw [heq]; exact Finset.mem_univ i
            exact lt_irrefl _ (Finset.mem_filter.mp this).2
        _ = m := by simp⟩
  have hrank_mono : ∀ i j : Fin m, key i < key j → (rank i).val < (rank j).val := by
    intro i j hij
    dsimp [rank]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hij⟩
    · intro heq
      have hi : i ∈ Finset.univ.filter fun k : Fin m => key k < key j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rw [← heq] at hi
      exact lt_irrefl _ (Finset.mem_filter.mp hi).2
  have hrank_inj : Function.Injective rank := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hkey_inj h)) with hlt | hlt
    · exact absurd (congrArg Fin.val hij) (ne_of_lt (hrank_mono i j hlt))
    · exact absurd (congrArg Fin.val hij) (ne_of_gt (hrank_mono j i hlt))
  refine ⟨Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj), ?_⟩
  intro x a b c hab hbc hxa hxc
  have hka : key a < key b := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have := hkey_inj heq; subst this; exact lt_irrefl _ hab
    · exact not_lt_of_gt (hrank_mono b a hlt) hab
  have hkb : key b < key c := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have := hkey_inj heq; subst this; exact lt_irrefl _ hbc
    · exact not_lt_of_gt (hrank_mono c b hlt) hbc
  exact hord (f x) (f a) (f b) (f c) hka hkb hxa hxc

private lemma is101Free_antichain_outDeg_eq_one {n : ℕ} (D : OrientedDigraph n)
    (h101 : Is101Free D) (hne : ∀ x : Fin n, (D.outNbrs x).Nonempty)
    (hanti : ¬HasOutDomination D) : D.Outregular 1 := by
  obtain ⟨ord, hord⟩ := h101
  have hS_ne : ∀ x : Fin n, ((D.outNbrs x).image (fun y => (ord y).val)).Nonempty :=
    fun x => (hne x).image _
  let lo : Fin n → ℕ := fun x => ((D.outNbrs x).image (fun y => (ord y).val)).min' (hS_ne x)
  let hi : Fin n → ℕ := fun x => ((D.outNbrs x).image (fun y => (ord y).val)).max' (hS_ne x)
  have hlo_mem : ∀ x : Fin n, ∃ a ∈ D.outNbrs x, (ord a).val = lo x := fun x => by
    have hm := Finset.min'_mem _ (hS_ne x)
    obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp hm
    exact ⟨a, ha, hea⟩
  have hhi_mem : ∀ x : Fin n, ∃ c ∈ D.outNbrs x, (ord c).val = hi x := fun x => by
    have hm := Finset.max'_mem _ (hS_ne x)
    obtain ⟨c, hc, hec⟩ := Finset.mem_image.mp hm
    exact ⟨c, hc, hec⟩
  have hmem_iff : ∀ x y : Fin n, y ∈ D.outNbrs x ↔ lo x ≤ (ord y).val ∧ (ord y).val ≤ hi x := by
    intro x y
    constructor
    · intro hy
      have hym : (ord y).val ∈ (D.outNbrs x).image (fun z => (ord z).val) :=
        Finset.mem_image.mpr ⟨y, hy, rfl⟩
      exact ⟨Finset.min'_le _ _ hym, Finset.le_max' _ _ hym⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, hea⟩ := hlo_mem x
      obtain ⟨c, hc, hec⟩ := hhi_mem x
      by_cases hya : (ord y).val = lo x
      · have : y = a := ord.injective (Fin.ext (hya.trans hea.symm))
        rwa [this]
      · by_cases hyc : (ord y).val = hi x
        · have : y = c := ord.injective (Fin.ext (hyc.trans hec.symm))
          rwa [this]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hord x a y c (by omega) (by omega)
              (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2⟩
  have hlo_lt : ∀ x : Fin n, lo x < n := fun x => by
    obtain ⟨a, _, hea⟩ := hlo_mem x; rw [← hea]; exact (ord a).isLt
  have hhi_lt : ∀ x : Fin n, hi x < n := fun x => by
    obtain ⟨c, _, hec⟩ := hhi_mem x; rw [← hec]; exact (ord c).isLt
  have hlo_le_hi : ∀ x : Fin n, lo x ≤ hi x := fun x => by
    obtain ⟨a, ha, hea⟩ := hlo_mem x
    have := (hmem_iff x a).mp ha
    omega
  let loFin : Fin n → Fin n := fun x => ⟨lo x, hlo_lt x⟩
  have hlo_inj : Function.Injective loFin := by
    intro x y hxy
    by_contra hne_xy
    have hloe : lo x = lo y := congrArg Fin.val hxy
    rcases le_total (hi x) (hi y) with hle | hle
    · apply hanti
      refine ⟨x, y, hne_xy, fun z hz => (hmem_iff y z).mpr ?_⟩
      have := (hmem_iff x z).mp hz; omega
    · apply hanti
      refine ⟨y, x, Ne.symm hne_xy, fun z hz => (hmem_iff x z).mpr ?_⟩
      have := (hmem_iff y z).mp hz; omega
  let e := Equiv.ofBijective loFin (Finite.injective_iff_bijective.mp hlo_inj)
  have hlo_e : ∀ k : Fin n, lo (e.symm k) = k.val := fun k => by
    have := e.apply_symm_apply k
    exact congrArg Fin.val this
  let β : Fin n → ℕ := fun k => hi (e.symm k)
  have hβ_strict : ∀ k l : Fin n, k.val < l.val → β k < β l := by
    intro k l hkl
    by_contra hle; push Not at hle
    apply hanti
    refine ⟨e.symm l, e.symm k, fun h => absurd (e.symm.injective h) (Fin.ne_of_gt hkl),
      fun z hz => (hmem_iff (e.symm k) z).mpr ?_⟩
    have := (hmem_iff (e.symm l) z).mp hz
    rw [hlo_e l] at this; rw [hlo_e k]
    dsimp [β] at hle; omega
  have hβ_gap : ∀ d : ℕ, ∀ k l : Fin n, l.val = k.val + d → β k + d ≤ β l := by
    intro d
    induction d with
    | zero =>
      intro k l h
      have : l = k := Fin.ext (by omega)
      subst this; omega
    | succ d ih =>
      intro k l h
      have hm_lt : k.val + d < n := by omega
      let m : Fin n := ⟨k.val + d, hm_lt⟩
      have h1 := ih k m rfl
      have h2 := hβ_strict m l (by dsimp [m]; omega)
      omega
  have hβ_eq : ∀ k : Fin n, β k = k.val := by
    intro k
    have hge : k.val ≤ β k := by
      have := hlo_le_hi (e.symm k); rwa [hlo_e k] at this
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    let top : Fin n := ⟨n - 1, by omega⟩
    have htop := hβ_gap (n - 1 - k.val) k top (by dsimp [top]; omega)
    have htop_lt : β top < n := hhi_lt (e.symm top)
    omega
  intro x
  have hlo_hi : lo x = hi x := by
    have h1 := hβ_eq (e x)
    dsimp [β] at h1
    rw [e.symm_apply_apply] at h1
    have h2 : (e x).val = lo x := rfl
    omega
  obtain ⟨a, ha, hea⟩ := hlo_mem x
  have hout_eq : D.outNbrs x = {a} := by
    ext y
    rw [hmem_iff x y, Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2⟩
      exact ord.injective (Fin.ext (by omega))
    · rintro rfl; omega
  rw [OrientedDigraph.outDeg, hout_eq, Finset.card_singleton]

private lemma orientedDigraph_eq_of_adj {n : ℕ} {A B : OrientedDigraph n}
    (h : A.adj = B.adj) : A = B := by
  cases A; cases B; cases h; rfl

private lemma safeArcInsertion_qfree {n q : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe q) {x y : Fin n} (hxy : x ≠ y)
    (hsub : D.outNbrs x ⊆ D.outNbrs y) (hnxy : D.adj x y = false) :
    let D' : OrientedDigraph n :=
      { adj := fun i j => if i = y ∧ j = x then true else D.adj i j
        irrefl := fun i => by
          split_ifs with h
          · exact absurd (h.2.symm.trans h.1) hxy
          · exact D.irrefl i
        antisymm := fun i j h1 => by
          split_ifs at h1 with h
          · rcases h with ⟨rfl, rfl⟩
            rw [ite_eq_right (by intro ⟨h1', _⟩; exact hxy h1'), hnxy]
          · split_ifs with h2
            · rcases h2 with ⟨rfl, rfl⟩; rw [hnxy] at h1; cases h1
            · exact D.antisymm i j h1 }
    ¬D'.hasDirectedCycleLe q := by
  intro D'
  rintro ⟨k, hk1, hkq, v, hv⟩
  have hshort : ∀ (m : ℕ) (a b : Fin n), D'.hasWalk m a b →
      (a = b ∧ m = 0) ∨
      (∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ m ∧ D.hasWalk m' a b) ∨
      (b = x ∧ ∃ m' : ℕ, m' < m ∧ D.hasWalk m' a y) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b hwalk
      cases m with
      | zero => exact Or.inl ⟨hwalk, rfl⟩
      | succ m0 =>
        obtain ⟨z, haz, hzb⟩ := hwalk
        by_cases hnew : a = y ∧ z = x
        · rcases hnew with ⟨hay, hzx⟩
          rw [hzx] at hzb
          rw [hay]
          cases m0 with
          | zero => exact Or.inr (Or.inr ⟨(show x = b from hzb).symm, 0, Nat.zero_lt_one, rfl⟩)
          | succ m' =>
            obtain ⟨u, hxu, hub⟩ := hzb
            have hxu_D : D.adj x u = true := by
              dsimp [D'] at hxu
              split_ifs at hxu with hc
              · exact absurd hc.1 hxy
              · exact hxu
            have hyu_D : D.adj y u = true :=
              (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu_D⟩))).2
            rcases ih m' (by omega) u b hub with ⟨rfl, _⟩ | ⟨l, hl1, hlm, hwl⟩ | ⟨rfl, l, hlm, hwl⟩
            · exact Or.inr (Or.inl ⟨1, le_rfl, by omega, ⟨u, hyu_D, rfl⟩⟩)
            · exact Or.inr (Or.inl ⟨l + 1, by omega, by omega, ⟨u, hyu_D, hwl⟩⟩)
            · exact Or.inr (Or.inr ⟨rfl, l + 1, by omega, ⟨u, hyu_D, hwl⟩⟩)
        · have haz_D : D.adj a z = true := by dsimp [D'] at haz; rwa [ite_eq_right hnew] at haz
          rcases ih m0 (by omega) z b hzb with ⟨rfl, _⟩ | ⟨l, hl1, hlm, hwl⟩ | ⟨rfl, l, hlm, hwl⟩
          · exact Or.inr (Or.inl ⟨1, le_rfl, by omega, ⟨z, haz_D, rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨l + 1, by omega, by omega, ⟨z, haz_D, hwl⟩⟩)
          · exact Or.inr (Or.inr ⟨rfl, l + 1, by omega, ⟨z, haz_D, hwl⟩⟩)
  rcases hshort k v v hv with ⟨_, hk0⟩ | ⟨l, hl1, hlk, hwl⟩ | ⟨rfl, l, hlk, hwl⟩
  · omega
  · exact hfree ⟨l, hl1, by omega, v, hwl⟩
  · cases l with
    | zero => exact hxy hwl
    | succ l' =>
      obtain ⟨u, hxu, huy⟩ := hwl
      have hyu : D.adj y u = true :=
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩))).2
      exact hfree ⟨l' + 1, by omega, by omega, y, ⟨u, hyu, huy⟩⟩

private structure IndFail (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop where
  pos : 0 < n
  free : ¬D.hasDirectedCycleLe q
  bad : ¬WeightedBinaryCH q D
  smaller : ∀ {k : ℕ} (f : Fin k → Fin n), Function.Injective f → 0 < k → k < n →
    WeightedBinaryCH q (binaryInduce D f)

private lemma indFail_exists {n q : ℕ} (hn : 0 < n) {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe q) (hbad : ¬WeightedBinaryCH q D) :
    ∃ (m : ℕ) (f : Fin m → Fin n), Function.Injective f ∧ IndFail q (binaryInduce D f) := by
  have hP : ∃ k : ℕ, 0 < k ∧ ∃ f : Fin k → Fin n, Function.Injective f ∧
      ¬WeightedBinaryCH q (binaryInduce D f) :=
    ⟨n, hn, id, Function.injective_id, by rwa [show binaryInduce D id = D from orientedDigraph_eq_of_adj rfl]⟩
  classical
  set m := Nat.find hP
  obtain ⟨hm_pos, f, hf_inj, hf_bad⟩ := Nat.find_spec hP
  refine ⟨m, f, hf_inj, hm_pos, binaryInduce_qfree hfree f, hf_bad, ?_⟩
  intro k g hg_inj hk_pos hk_lt
  by_contra hbad_g
  exact Nat.find_min hP hk_lt ⟨hk_pos, f ∘ g, hf_inj.comp hg_inj, by
    rwa [show binaryInduce D (f ∘ g) = binaryInduce (binaryInduce D f) g from orientedDigraph_eq_of_adj rfl]⟩

private lemma indFail_order {n q : ℕ} {D : OrientedDigraph n} (hF : IndFail q D) : q < n := by
  by_contra hle; push Not at hle
  obtain ⟨s, _, hs_disj⟩ := exists_sink_of_card_le_q D hF.free
    ⟨⟨0, hF.pos⟩, Finset.mem_univ _⟩ (by simpa using hle)
  have hs_empty : D.outNbrs s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
    Finset.disjoint_left.mp hs_disj hy (Finset.mem_univ y)
  apply hF.bad
  intro w hw
  refine ⟨s, ?_⟩
  rw [hs_empty, Finset.sum_empty, mul_zero, add_zero]
  exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ s)

private lemma indFail_strong {n q : ℕ} {D : OrientedDigraph n} (hF : IndFail q D) :
    DATGStrong D := by
  intro u v
  by_contra hno
  let R : Finset (Fin n) := Finset.univ.filter fun x => ∃ k : ℕ, D.hasWalk k u x
  have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
  have hvR : v ∉ R := fun hm => hno (Finset.mem_filter.mp hm).2
  have hR_pos : 0 < R.card := Finset.card_pos.mpr ⟨u, huR⟩
  have hR_lt : R.card < n := by
    calc R.card < (Finset.univ : Finset (Fin n)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
            hvR (by rw [heq]; exact Finset.mem_univ v)⟩)
      _ = n := by simp
  let eR : Fin R.card ≃ {x // x ∈ R} := (Fintype.equivFinOfCardEq (by simp)).symm
  have hW := hF.smaller (fun i => (eR i).1) (fun a b h => eR.injective (Subtype.ext h)) hR_pos hR_lt
  apply hF.bad
  intro w hw
  obtain ⟨a, ha⟩ := hW (fun i => w (eR i).1) (fun i => hw (eR i).1)
  refine ⟨(eR a).1, ?_⟩
  have hout_eq : ∑ j ∈ D.outNbrs (eR a).1, w j =
      ∑ b ∈ (binaryInduce D (fun i => (eR i).1)).outNbrs a, w (eR b).1 := by
    refine (Finset.sum_bij (fun b _ => (eR b).1) ?_
      (fun b1 _ b2 _ h => eR.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)).symm
    · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro j hj
      have hjR : j ∈ R := by
        obtain ⟨k, hwk⟩ := (Finset.mem_filter.mp (eR a).2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, hasWalk_snoc hwk (Finset.mem_filter.mp hj).2⟩
      refine ⟨eR.symm ⟨j, hjR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      dsimp [binaryInduce]; simp [(Finset.mem_filter.mp hj).2]
  have hsum_le : ∑ b : Fin R.card, w (eR b).1 ≤ ∑ j : Fin n, w j := by
    have h1 : ∑ b : Fin R.card, w (eR b).1 = ∑ j ∈ R, w j :=
      Finset.sum_bij (fun b _ => (eR b).1) (fun b _ => (eR b).2)
        (fun b1 _ b2 _ h => eR.injective (Subtype.ext h))
        (fun j hj => ⟨eR.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    rw [h1]; exact Finset.sum_le_univ_sum_of_nonneg hw
  rw [hout_eq]; exact ha.trans hsum_le

private lemma indFail_equalizer {n q : ℕ} {D : OrientedDigraph n} (hF : IndFail q D) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (∀ i, w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j = 1) := by
  let N : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat - Matrix.of (fun _ _ => (1 : ℝ))
  have hN_eval : ∀ v : Fin n → ℝ, ∀ i : Fin n,
      N.mulVec v i = v i + (q : ℝ) * ∑ j ∈ D.outNbrs i, v j - ∑ j : Fin n, v j := by
    intro v i
    dsimp [N]
    rw [Matrix.sub_mulVec, Pi.sub_apply, allQ_op_mulVec_apply]
    congr 1; simp [Matrix.mulVec, dotProduct]
  have hfull_supp : ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 < N.mulVec u i) → ∀ i, 0 < u i := by
    intro u hu_nn hu_pos
    by_contra hnot; push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    let supp : Finset (Fin n) := Finset.univ.filter fun i => 0 < u i
    have hsupp_ne : supp.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hu0 : u = 0 := funext fun i => by
        by_contra hnz
        have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hu_nn i) (Ne.symm hnz)⟩
        rw [hempty] at this; exact Finset.notMem_empty i this
      have := hu_pos ⟨0, hF.pos⟩; rw [hu0, Matrix.mulVec_zero] at this; exact lt_irrefl _ this
    have hsupp_lt : supp.card < n := by
      calc supp.card < (Finset.univ : Finset (Fin n)).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩)
            have : i0 ∈ supp := by rw [heq]; exact Finset.mem_univ i0
            linarith [(Finset.mem_filter.mp this).2]
        _ = n := by simp
    let eS : Fin supp.card ≃ {x // x ∈ supp} := (Fintype.equivFinOfCardEq (by simp)).symm
    obtain ⟨a, ha⟩ := hF.smaller (fun i => (eS i).1) (fun a b h => eS.injective (Subtype.ext h))
      (Finset.card_pos.mpr hsupp_ne) hsupp_lt (fun i => u (eS i).1) (fun i => hu_nn (eS i).1)
    have hsum_eq : ∑ b : Fin supp.card, u (eS b).1 = ∑ j : Fin n, u j := by
      have h1 : ∑ b : Fin supp.card, u (eS b).1 = ∑ j ∈ supp, u j :=
        Finset.sum_bij (fun b _ => (eS b).1) (fun b _ => (eS b).2)
          (fun b1 _ b2 _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have : ¬0 < u j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith [hu_nn j]
    have hout_eq : ∑ b ∈ (binaryInduce D (fun i => (eS i).1)).outNbrs a, u (eS b).1 =
        ∑ j ∈ D.outNbrs (eS a).1, u j := by
      have h1 : ∑ b ∈ (binaryInduce D (fun i => (eS i).1)).outNbrs a, u (eS b).1 =
          ∑ j ∈ D.outNbrs (eS a).1 ∩ supp, u j := by
        refine Finset.sum_bij (fun b _ => (eS b).1) ?_
          (fun b1 _ b2 _ h => eS.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
        · intro b hb
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, (eS b).2⟩
        · intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj
          refine ⟨eS.symm ⟨j, hj2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          dsimp [binaryInduce]; simp [(Finset.mem_filter.mp hj1).2]
      rw [h1]
      refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
      have : j ∉ supp := fun h => hnot (Finset.mem_inter.mpr ⟨hj, h⟩)
      have : ¬0 < u j := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith [hu_nn j]
    have hgt := hu_pos (eS a).1
    rw [hN_eval] at hgt
    rw [hout_eq, hsum_eq] at ha; linarith
  obtain ⟨w0, hw0_nn, hw0_bad⟩ : ∃ w0 : Fin n → ℝ, (∀ i, 0 ≤ w0 i) ∧ ∀ i, 0 < N.mulVec w0 i := by
    have hnb := hF.bad; unfold WeightedBinaryCH at hnb; push Not at hnb
    obtain ⟨w0, hw0, hlt⟩ := hnb
    exact ⟨w0, hw0, fun i => by rw [hN_eval]; linarith [hlt i]⟩
  have hw0_pos : ∀ i, 0 < w0 i := hfull_supp w0 hw0_nn hw0_bad
  have hN_cone : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ N.mulVec z i) → ∀ i, 0 ≤ z i := by
    intro z hz
    by_contra hneg; push Not at hneg
    let negSet : Finset (Fin n) := Finset.univ.filter fun i => z i < 0
    have hneg_ne : negSet.Nonempty := by
      obtain ⟨i0, hi0⟩ := hneg; exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    let t := negSet.inf' hneg_ne (fun i => -(w0 i) / z i)
    obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ := Finset.exists_mem_eq_inf' hneg_ne (fun i => -(w0 i) / z i)
    have hzi_neg : z i_min < 0 := (Finset.mem_filter.mp hi_min_mem).2
    have ht_pos : 0 < t := by
      dsimp [t]; rw [hi_min_eq]; exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw0_pos i_min)) hzi_neg
    let u := w0 + t • z
    have hu_nn : ∀ i, 0 ≤ u i := fun i => by
      dsimp [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hzi : z i < 0
      · have hle : t ≤ -(w0 i) / z i :=
          Finset.inf'_le (f := fun j => -(w0 j) / z j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩)
        have hmul := mul_le_mul_of_nonpos_right hle hzi.le
        rw [div_mul_cancel₀ _ hzi.ne] at hmul; linarith
      · push Not at hzi; linarith [hw0_pos i, mul_nonneg ht_pos.le hzi]
    have hu_pos : ∀ i, 0 < N.mulVec u i := fun i => by
      dsimp [u]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hw0_bad i, mul_nonneg ht_pos.le (hz i)]
    have hu_zero : u i_min = 0 := by
      dsimp [u, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hi_min_eq, div_mul_cancel₀ _ hzi_neg.ne]; ring
    linarith [hfull_supp u hu_nn hu_pos i_min]
  have hN_det : N.det ≠ 0 := by
    intro h0
    obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hN_cone z (fun i => by rw [hz_ker]; exact le_rfl)
    have h2 := hN_cone (-z) (fun i => by rw [Matrix.mulVec_neg, hz_ker]; simp)
    exact hz_ne (funext fun i => by
      have h1i : 0 ≤ z i := h1 i
      have h2i : 0 ≤ -(z i) := h2 i
      show z i = 0; linarith)
  let x : Fin n → ℝ := N⁻¹.mulVec (fun _ => 1)
  have hNx : N.mulVec x = fun _ => 1 := by
    dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hN_det), Matrix.one_mulVec]
  have hx_nn : ∀ i, 0 ≤ x i := hN_cone x (fun i => by rw [hNx]; exact zero_le_one)
  have hx_pos : ∀ i, 0 < x i := hfull_supp x hx_nn (fun i => by rw [hNx]; exact zero_lt_one)
  have hS_pos : 0 < 1 + ∑ j : Fin n, x j := by
    have := Finset.sum_nonneg (s := Finset.univ) fun j _ => (hx_pos j).le; linarith
  refine ⟨fun i => x i / (1 + ∑ j, x j), fun i => div_pos (hx_pos i) hS_pos, fun i => ?_⟩
  have hi := congrFun hNx i
  rw [hN_eval] at hi
  rw [← Finset.sum_div, ← mul_div_assoc, ← add_div]
  have hnum : x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1 + ∑ j, x j := by linarith
  rw [hnum, div_self hS_pos.ne']

private lemma indFail_no_outDom {n q : ℕ} (hq : 2 ≤ q) {D : OrientedDigraph n} (hF : IndFail q D) :
    ¬HasOutDomination D := by
  rintro ⟨u, v, huv, hdom⟩
  have hnuv : D.adj u v = false := by
    cases h : D.adj u v
    · rfl
    · have := (Finset.mem_filter.mp (hdom (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
      rw [D.irrefl v] at this; cases this
  let D' : OrientedDigraph n :=
    { adj := fun i j => if i = v ∧ j = u then true else D.adj i j
      irrefl := fun i => by
        split_ifs with h
        · exact absurd (h.2.symm.trans h.1) huv
        · exact D.irrefl i
      antisymm := fun i j h1 => by
        split_ifs at h1 with h
        · rcases h with ⟨rfl, rfl⟩
          rw [ite_eq_right (by intro ⟨h1', _⟩; exact huv h1'), hnuv]
        · split_ifs with h2
          · rcases h2 with ⟨rfl, rfl⟩; rw [hnuv] at h1; cases h1
          · exact D.antisymm i j h1 }
  have hD'free : ¬D'.hasDirectedCycleLe q := safeArcInsertion_qfree hF.free huv hdom hnuv
  have hD'bad : ¬WeightedBinaryCH q D' := by
    intro hW; apply hF.bad; intro w hw
    obtain ⟨i, hi⟩ := hW w hw
    refine ⟨i, le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [D']
        split_ifs
        · rfl
        · exact (Finset.mem_filter.mp hj).2) (fun j _ _ => hw j))
      (Nat.cast_nonneg q))) hi⟩
  obtain ⟨k, f, hf_inj, hK⟩ := indFail_exists hF.pos hD'free hD'bad
  have hboth : (∃ a, f a = u) ∧ (∃ b, f b = v) := by
    by_contra hnot
    have hk_lt : k < n := by
      have hle : k ≤ n := by simpa using Fintype.card_le_of_injective f hf_inj
      rcases hle.eq_or_lt with rfl | hlt
      · exact (hnot ⟨Finite.surjective_of_injective hf_inj u, Finite.surjective_of_injective hf_inj v⟩).elim
      · exact hlt
    have heq : binaryInduce D' f = binaryInduce D f := orientedDigraph_eq_of_adj (by
      funext i j; dsimp [binaryInduce, D']
      split_ifs with h
      · exact (hnot ⟨⟨j, h.2⟩, ⟨i, h.1⟩⟩).elim
      · rfl)
    apply hK.bad; rw [heq]; exact hF.smaller f hf_inj hK.pos hk_lt
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hboth
  obtain ⟨w, hw_pos, hw_eq⟩ := indFail_equalizer hK
  have hsub : insert a ((binaryInduce D' f).outNbrs a) ⊆ (binaryInduce D' f).outNbrs b := by
    refine Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp [binaryInduce, D']; rw [hb, ha, ite_eq_left ⟨rfl, rfl⟩]⟩) ?_
    intro j hj
    have hfj := (Finset.mem_filter.mp hj).2
    dsimp [binaryInduce, D'] at hfj
    rw [ha, ite_eq_right (fun ⟨h1, _⟩ => huv h1)] at hfj
    have hvfj := (Finset.mem_filter.mp (hdom (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩))).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [binaryInduce, D']; rw [hb]
    split_ifs
    · rfl
    · exact hvfj
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hw_pos j).le)
  rw [Finset.sum_insert (by simp [OrientedDigraph.outNbrs, OrientedDigraph.irrefl])] at hle
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith [hw_eq a, hw_eq b, hw_pos a, hw_pos b]

private lemma positiveTight_addSafeArc_fails {n q : ℕ} (hq : 2 ≤ q) {D : OrientedDigraph n}
    {w p : Fin n → ℝ} (hw : PositiveBinaryEqualizer q D w)
    (hp : PositiveBinaryEqualizer q (binaryReverse D) p) (hsum : ∑ i : Fin n, w i = 1)
    {x y : Fin n} (hxy : x ≠ y) (hnxy : D.adj x y = false) (hnyx : D.adj y x = false) :
    let D' : OrientedDigraph n :=
      { adj := fun i j => if i = y ∧ j = x then true else D.adj i j
        irrefl := fun i => by
          split_ifs with h
          · exact absurd (h.2.symm.trans h.1) hxy
          · exact D.irrefl i
        antisymm := fun i j h1 => by
          split_ifs at h1 with h
          · rcases h with ⟨rfl, rfl⟩
            rw [ite_eq_right (by intro ⟨h1', _⟩; exact hxy h1'), hnxy]
          · split_ifs with h2
            · rcases h2 with ⟨rfl, rfl⟩; rw [hnxy] at h1; cases h1
            · exact D.antisymm i j h1 }
    ¬WeightedBinaryCH q D' := by
  intro D' hW
  obtain ⟨p', hp'_nn, hp'_sum, hp'_col⟩ := weightedBinaryCH_iff_hasCHDualCert.mp hW
  have hp'_D : ∀ j : Fin n, p' j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p' i ≤ 1 := by
    intro j
    have hsub : D.inNbrs j ⊆ D'.inNbrs j := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [D']
      split_ifs
      · rfl
      · exact (Finset.mem_filter.mp hi).2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp'_nn i)
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith [hp'_col j, mul_le_mul_of_nonneg_left hle hq_nn]
  have hsum_zero : ∑ j : Fin n, (1 - (p' j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p' i)) * w j = 0 := by
    have hpair := binary_score_pairing D q p' w
    have h1 : ∑ i : Fin n, p' i * (w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) = 1 := by
      have hrow : ∀ i : Fin n, w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j = 1 := hw.2
      simp_rw [hrow, mul_one]; exact hp'_sum
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hsum, ← hpair, h1, sub_self]
  have hbind : ∀ j : Fin n, p' j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p' i = 1 := by
    intro j
    have hterm_nn : ∀ k : Fin n, 0 ≤ (1 - (p' k + (q : ℝ) * ∑ i ∈ D.inNbrs k, p' i)) * w k :=
      fun k => mul_nonneg (sub_nonneg.mpr (hp'_D k)) (hw.1 k).le
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nn k)).mp hsum_zero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact absurd h2 (ne_of_gt (hw.1 j))
  -- Uniqueness via `det (I + q A) ≠ 0`
  let M : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat
  have hdet : Mᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_one_add_m_adjMat_ne_zero hq D
  have hdiff : Mᵀ.mulVec (p' - p) = 0 := by
    funext j
    have heval : ∀ v : Fin n → ℝ, (Mᵀ.mulVec v) j = v j + (q : ℝ) * ∑ i ∈ D.inNbrs j, v i := by
      intro v
      dsimp [M, Matrix.mulVec, dotProduct]
      simp only [Matrix.one_apply, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * v i = v j := by simp
      have h2 : ∑ i : Fin n, (q : ℝ) * D.adjMat i j * v i = (q : ℝ) * ∑ i ∈ D.inNbrs j, v i := by
        rw [Finset.mul_sum]
        simp only [OrientedDigraph.inNbrs, Finset.sum_filter, OrientedDigraph.adjMat, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [h1, h2]
    have hpj : p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i = 1 := hp.2 j
    rw [Matrix.mulVec_sub, Pi.sub_apply, heval p', heval p, hbind j, hpj, sub_self]; rfl
  have hp_eq : p' = p := by
    have hmul := congrArg (Mᵀ⁻¹.mulVec) hdiff
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact sub_eq_zero.mp hmul
  have hy_in : y ∈ D'.inNbrs x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [D']
  have hy_notin : y ∉ D.inNbrs x := by
    simp [OrientedDigraph.inNbrs, hnyx]
  have hin_eq : D'.inNbrs x = insert y (D.inNbrs x) := by
    ext i
    simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, D']
    by_cases hi : i = y
    · subst hi; simp
    · simp [hi]
  have hcolx := hp'_col x
  rw [hp_eq, hin_eq, Finset.sum_insert hy_notin] at hcolx
  have hpx : p x + (q : ℝ) * ∑ i ∈ D.inNbrs x, p i = 1 := hp.2 x
  have hqpy : 0 < (q : ℝ) * p y := mul_pos (by exact_mod_cast (by omega : 0 < q)) (hp.1 y)
  linarith

/-- **Sharp VC-Dimension-2 Closure of `101`-Free / Linear-Interval `QFree(q)` Digraphs (`Carbon #7` Thm 1.1(1)):**
    Every nonempty `101`-free `QFree(q)` digraph (`q ≥ 2`) satisfies `WeightedBinaryCH q D`. -/
theorem is101Free_weightedBinaryCH {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (h101 : Is101Free D) :
    WeightedBinaryCH q D := by
  by_contra hbad
  obtain ⟨m, f, hf_inj, hF⟩ := indFail_exists hn hfree hbad
  let H := binaryInduce D f
  have hH101 : Is101Free H := is101Free_binaryInduce h101 f hf_inj
  have hHstr : DATGStrong H := indFail_strong hF
  have hHanti : ¬HasOutDomination H := indFail_no_outDom hq hF
  have hm_gt : q < m := indFail_order hF
  have hHne : ∀ x : Fin m, (H.outNbrs x).Nonempty := by
    intro x
    let y : Fin m := ⟨(x.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hxy : x ≠ y := by
      intro h; have hval := congrArg Fin.val h; dsimp [y] at hval
      by_cases hx : x.val + 1 < m
      · rw [Nat.mod_eq_of_lt hx] at hval; omega
      · have heq : x.val + 1 = m := by omega
        rw [heq, Nat.mod_self] at hval; omega
    obtain ⟨k, hwk⟩ := hHstr x y
    cases k with
    | zero => exact absurd hwk hxy
    | succ k =>
      obtain ⟨z, hxz, _⟩ := hwk
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩⟩
  have hreg1 : H.Outregular 1 := is101Free_antichain_outDeg_eq_one H hH101 hHne hHanti
  -- `1`-out-regular + strong ⇒ `1`-in-regular
  have hsucc_ex : ∀ x : Fin m, ∃ y : Fin m, H.outNbrs x = {y} := fun x =>
    Finset.card_eq_one.mp (hreg1 x)
  choose succ hsucc using hsucc_ex
  have hsucc_surj : Function.Surjective succ := by
    intro y
    let x0 : Fin m := ⟨(y.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hyx : x0 ≠ y := by
      intro h; have hval := congrArg Fin.val h; dsimp [x0] at hval
      by_cases hy : y.val + 1 < m
      · rw [Nat.mod_eq_of_lt hy] at hval; omega
      · have heq : y.val + 1 = m := by omega
        rw [heq, Nat.mod_self] at hval; omega
    obtain ⟨k, hwk⟩ := hHstr x0 y
    cases k with
    | zero => exact absurd hwk hyx
    | succ k =>
      obtain ⟨u, _, huy⟩ := hasWalk_last_edge hwk
      have hu_mem : y ∈ H.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩
      rw [hsucc u, Finset.mem_singleton] at hu_mem
      exact ⟨u, hu_mem.symm⟩
  have hsucc_bij : Function.Bijective succ := (Finite.surjective_iff_bijective).mp hsucc_surj
  have hin1 : ∀ y : Fin m, (H.inNbrs y).card = 1 := by
    intro y
    obtain ⟨x, rfl⟩ := hsucc_surj y
    have heq : H.inNbrs (succ x) = {x} := by
      ext u
      simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hiff : H.adj u (succ x) = true ↔ succ x ∈ H.outNbrs u := by
        simp [OrientedDigraph.outNbrs]
      rw [hiff, hsucc u, Finset.mem_singleton]
      exact ⟨fun h => hsucc_bij.1 h.symm, fun h => by rw [h]⟩
    rw [heq, Finset.card_singleton]
  -- Uniform dual certifies `WeightedBinaryCH q H`
  have hcert : HasCHDualCert q H := by
    refine ⟨fun _ => (1 : ℝ) / m, fun _ => by positivity, ?_, fun j => ?_⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hmR]
    · rw [Finset.sum_const, hin1 j, one_smul]
      have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hqm : (1 : ℝ) + (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 + q ≤ m)
      rw [show (1 : ℝ) / m + (q : ℝ) * (1 / m) = (1 + (q : ℝ)) / m by ring]
      exact (div_le_one hmR).mpr hqm
  exact hF.bad (weightedBinaryCH_iff_hasCHDualCert.mpr hcert)

/-- **Positive-Equality Classification for `101`-Free `QFree(q)` Digraphs (`Carbon #7` Thm 1.1(2)):**
    A nonempty `101`-free `QFree(q)` digraph (`q ≥ 2`) with a positive tight pair `(w, p)` is
    either `K_1` (`n = 1`) or `C_{q+1}` (`n = q + 1`, doubly `1`-regular, strongly connected,
    with uniform laws `w = p = (1 / (q + 1)) • 1`). -/
theorem is101Free_positiveTight_classification {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (h101 : Is101Free D)
    (w p : Fin n → ℝ) (hw : PositiveBinaryEqualizer q D w)
    (hp : PositiveBinaryEqualizer q (binaryReverse D) p) (hsum : ∑ i : Fin n, w i = 1) :
    n = 1 ∨
    (n = q + 1 ∧ D.DoublyRegular 1 ∧ DATGStrong D ∧
      ∀ i : Fin n, w i = 1 / (n : ℝ) ∧ p i = 1 / (n : ℝ)) := by
  by_cases hn1 : n = 1
  · exact Or.inl hn1
  right
  have hn2 : 2 ≤ n := by omega
  have hsum_p : ∑ i : Fin n, p i = 1 := (binaryEqualizer_mass hw hp).symm.trans hsum
  have hne_out : ∀ x : Fin n, (D.outNbrs x).Nonempty := by
    intro x
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hwx : w x = 1 := by have := hw.2 x; unfold binaryRowScore at this; rw [hempty] at this; simpa using this
    obtain ⟨y, hy⟩ : ∃ y : Fin n, y ≠ x := by
      let y : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩
      refine ⟨y, ?_⟩
      intro h; have hval := congrArg Fin.val h; dsimp [y] at hval
      by_cases hx : x.val + 1 < n
      · rw [Nat.mod_eq_of_lt hx] at hval; omega
      · have heq : x.val + 1 = n := by omega
        rw [heq, Nat.mod_self] at hval; omega
    have hle : w x + w y ≤ ∑ i : Fin n, w i := by
      have : ({x, y} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg this (fun i _ _ => (hw.1 i).le)
      rwa [Finset.sum_pair (Ne.symm hy)] at this
    linarith [hw.1 y]
  have hne_in : ∀ x : Fin n, (D.inNbrs x).Nonempty := by
    intro x
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hpx : p x = 1 := by
      have hp2 := hp.2 x; unfold binaryRowScore at hp2
      have hrev : (binaryReverse D).outNbrs x = D.inNbrs x := rfl
      rw [hrev, hempty] at hp2; simpa using hp2
    obtain ⟨y, hy⟩ : ∃ y : Fin n, y ≠ x := by
      let y : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩
      refine ⟨y, ?_⟩
      intro h; have hval := congrArg Fin.val h; dsimp [y] at hval
      by_cases hx : x.val + 1 < n
      · rw [Nat.mod_eq_of_lt hx] at hval; omega
      · have heq : x.val + 1 = n := by omega
        rw [heq, Nat.mod_self] at hval; omega
    have hle : p x + p y ≤ ∑ i : Fin n, p i := by
      have : ({x, y} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg this (fun i _ _ => (hp.1 i).le)
      rwa [Finset.sum_pair (Ne.symm hy)] at this
    linarith [hp.1 y]
  have hanti : ¬HasOutDomination D := by
    rintro ⟨x, y, hxy, hsub⟩
    have hnxy : D.adj x y = false := by
      cases h : D.adj x y
      · rfl
      · have hyin : y ∈ D.outNbrs y := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := (Finset.mem_filter.mp hyin).2; rw [D.irrefl y] at this; cases this
    have hnyx : D.adj y x = false := by
      cases h : D.adj y x
      · rfl
      · have hxin : x ∈ D.outNbrs y \ D.outNbrs x := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
           by simp [OrientedDigraph.outNbrs, D.irrefl x]⟩
        have hdiff : (∑ z ∈ D.outNbrs y, w z) - (∑ z ∈ D.outNbrs x, w z) =
            ∑ z ∈ D.outNbrs y \ D.outNbrs x, w z := by
          rw [← Finset.sum_sdiff hsub]; ring
        have hge : w x ≤ ∑ z ∈ D.outNbrs y \ D.outNbrs x, w z :=
          Finset.single_le_sum (fun z _ => (hw.1 z).le) hxin
        have hwx := hw.2 x; have hwy := hw.2 y
        unfold binaryRowScore at hwx hwy
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith [hw.1 x, hw.1 y]
    let D' : OrientedDigraph n :=
      { adj := fun i j => if i = y ∧ j = x then true else D.adj i j
        irrefl := fun i => by
          split_ifs with h
          · exact absurd (h.2.symm.trans h.1) hxy
          · exact D.irrefl i
        antisymm := fun i j h1 => by
          split_ifs at h1 with h
          · rcases h with ⟨rfl, rfl⟩
            rw [ite_eq_right (by intro ⟨h1', _⟩; exact hxy h1'), hnxy]
          · split_ifs with h2
            · rcases h2 with ⟨rfl, rfl⟩; rw [hnxy] at h1; cases h1
            · exact D.antisymm i j h1 }
    have hD'free : ¬D'.hasDirectedCycleLe q := safeArcInsertion_qfree hfree hxy hsub hnxy
    have hbad' : ¬WeightedBinaryCH q D' := positiveTight_addSafeArc_fails hq hw hp hsum hxy hnxy hnyx
    obtain ⟨m, f, hf_inj, hF⟩ := indFail_exists hn hD'free hbad'
    have hnotboth : ¬(∃ i j : Fin m, f i = x ∧ f j = y) := by
      rintro ⟨i, j, hi, hj⟩
      apply indFail_no_outDom hq hF
      refine ⟨i, j, fun h => hxy (hi.symm.trans (congrArg f h |>.trans hj)), ?_⟩
      intro u hu
      have hfu := (Finset.mem_filter.mp hu).2
      dsimp [binaryInduce, D'] at hfu ⊢
      rw [hi] at hfu
      have hne_yx : ¬(x = y ∧ f u = x) := fun ⟨h1, _⟩ => hxy h1
      rw [ite_eq_right hne_yx] at hfu
      have hfu' : D.adj y (f u) = true :=
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩))).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [binaryInduce, D']; rw [hj]
      split_ifs
      · rfl
      · exact hfu'
    have heq_ind : binaryInduce D' f = binaryInduce D f := orientedDigraph_eq_of_adj (by
      funext i j
      dsimp [binaryInduce, D']
      split_ifs with h
      · exact False.elim (hnotboth ⟨j, i, h.2, h.1⟩)
      · rfl)
    have hW := is101Free_weightedBinaryCH hF.pos hq (binaryInduce D f)
      (binaryInduce_qfree hfree f) (is101Free_binaryInduce h101 f hf_inj)
    rw [← heq_ind] at hW
    exact hF.bad hW
  have hreg_out : D.Outregular 1 := is101Free_antichain_outDeg_eq_one D h101 hne_out hanti
  have hsucc_ex : ∀ x : Fin n, ∃ y : Fin n, D.outNbrs x = {y} := fun x =>
    Finset.card_eq_one.mp (hreg_out x)
  choose succ hsucc using hsucc_ex
  have hsucc_surj : Function.Surjective succ := by
    intro y
    obtain ⟨x, hx⟩ := hne_in y
    have hy : y ∈ D.outNbrs x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    rw [hsucc x, Finset.mem_singleton] at hy
    exact ⟨x, hy.symm⟩
  have hsucc_bij : Function.Bijective succ := Finite.surjective_iff_bijective.mp hsucc_surj
  have hreg_in : ∀ y : Fin n, D.inDeg y = 1 := by
    intro y
    obtain ⟨x, rfl⟩ := hsucc_surj y
    have heq : D.inNbrs (succ x) = {x} := by
      ext u
      simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have : D.adj u (succ x) = true ↔ succ x ∈ D.outNbrs u := by simp [OrientedDigraph.outNbrs]
      rw [this, hsucc u, Finset.mem_singleton]
      exact ⟨fun h => hsucc_bij.1 h.symm, fun h => by rw [h]⟩
    rw [OrientedDigraph.inDeg, heq, Finset.card_singleton]
  have hsum_eq : ∑ i : Fin n, (w i + (q : ℝ) * w (succ i)) = (n : ℝ) := by
    have h1 : ∀ i : Fin n, w i + (q : ℝ) * w (succ i) = 1 := fun i => by
      have := hw.2 i; unfold binaryRowScore at this; rw [hsucc i, Finset.sum_singleton] at this; exact this
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_succ : ∑ i : Fin n, w (succ i) = ∑ i : Fin n, w i :=
    Equiv.sum_comp (Equiv.ofBijective succ hsucc_bij) w
  have hn_eq : n = q + 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_succ, hsum] at hsum_eq
    have : ((n : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hstrong : DATGStrong D := by
    intro u v
    have hwalk_it : ∀ k : ℕ, D.hasWalk k u (succ^[k] u) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        refine hasWalk_snoc ih ?_
        have : succ (succ^[k] u) ∈ D.outNbrs (succ^[k] u) := by rw [hsucc]; exact Finset.mem_singleton_self _
        rw [Function.iterate_succ_apply']
        exact (Finset.mem_filter.mp this).2
    let orb : Finset (Fin n) := (Finset.range n).image (fun k => succ^[k] u)
    have hsucc_adj : ∀ z : Fin n, D.adj z (succ z) = true := fun z => by
      have hm : succ z ∈ D.outNbrs z := by rw [hsucc z]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hm).2
    have hinj : Set.InjOn (fun k => succ^[k] u) (Finset.range n : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      by_contra hne_ab
      rcases lt_or_gt_of_ne hne_ab with hlt | hlt
      · have hcycle : succ^[b - a] (succ^[a] u) = succ^[a] u := by
          rw [← Function.iterate_add_apply, show b - a + a = b by omega, hab]
        have hwk : D.hasWalk (b - a) (succ^[a] u) (succ^[a] u) := by
          have := iterate_hasWalk hsucc_adj (b - a) (succ^[a] u)
          rwa [hcycle] at this
        exact hfree ⟨b - a, by omega, by omega, succ^[a] u, hwk⟩
      · have hcycle : succ^[a - b] (succ^[b] u) = succ^[b] u := by
          rw [← Function.iterate_add_apply, show a - b + b = a by omega, hab]
        have hwk : D.hasWalk (a - b) (succ^[b] u) (succ^[b] u) := by
          have := iterate_hasWalk hsucc_adj (a - b) (succ^[b] u)
          rwa [hcycle] at this
        exact hfree ⟨a - b, by omega, by omega, succ^[b] u, hwk⟩
    have horb_card : orb.card = n := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have horb_univ : orb = Finset.univ :=
      Finset.eq_univ_of_card orb (by rw [horb_card, Fintype.card_fin])
    have hv_mem : v ∈ orb := by rw [horb_univ]; exact Finset.mem_univ v
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv_mem
    exact ⟨k, hwalk_it k⟩
  -- Uniqueness of uniform laws via `det (I + q A) ≠ 0`
  let M : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat
  have hdet : M.det ≠ 0 := det_one_add_m_adjMat_ne_zero hq D
  have hdetT : Mᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  have hunif_w : w = fun _ => 1 / (n : ℝ) := by
    have hdiff : M.mulVec (w - fun _ => 1 / (n : ℝ)) = 0 := by
      funext i
      have heval : ∀ v : Fin n → ℝ, (M.mulVec v) i = v i + (q : ℝ) * ∑ j ∈ D.outNbrs i, v j := by
        intro v; exact allQ_op_mulVec_apply (q : ℝ) D v i
      have hwi : w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j = 1 := hw.2 i
      rw [Matrix.mulVec_sub, Pi.sub_apply, heval w, heval (fun _ => 1 / (n : ℝ)), hwi,
        hsucc i, Finset.sum_singleton]
      have hnR : (n : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hn_eq
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      change 1 - (1 / (n : ℝ) + (q : ℝ) * (1 / (n : ℝ))) = 0
      field_simp [hn0]; linarith
    have hmul := congrArg (M⁻¹.mulVec) hdiff
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact sub_eq_zero.mp hmul
  have hunif_p : p = fun _ => 1 / (n : ℝ) := by
    have hdiff : Mᵀ.mulVec (p - fun _ => 1 / (n : ℝ)) = 0 := by
      funext j
      have heval : ∀ v : Fin n → ℝ, (Mᵀ.mulVec v) j = v j + (q : ℝ) * ∑ i ∈ D.inNbrs j, v i := by
        intro v
        dsimp [M, Matrix.mulVec, dotProduct]
        simp only [Matrix.one_apply, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * v i = v j := by simp
        have h2 : ∑ i : Fin n, (q : ℝ) * D.adjMat i j * v i = (q : ℝ) * ∑ i ∈ D.inNbrs j, v i := by
          rw [Finset.mul_sum]
          simp only [OrientedDigraph.inNbrs, Finset.sum_filter, OrientedDigraph.adjMat, Matrix.of_apply]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [h1, h2]
      have hpj : p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i = 1 := hp.2 j
      have hcard_in : (D.inNbrs j).card = 1 := hreg_in j
      rw [Matrix.mulVec_sub, Pi.sub_apply, heval p, heval (fun _ => 1 / (n : ℝ)), hpj,
        Finset.sum_const, hcard_in, one_smul]
      have hnR : (n : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hn_eq
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      change 1 - (1 / (n : ℝ) + (q : ℝ) * (1 / (n : ℝ))) = 0
      field_simp [hn0]; linarith
    have hmul := congrArg (Mᵀ⁻¹.mulVec) hdiff
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact sub_eq_zero.mp hmul
  exact ⟨hn_eq, ⟨hreg_out, hreg_in⟩, hstrong, fun i => ⟨congrFun hunif_w i, congrFun hunif_p i⟩⟩

/-! ==========================================================================
    Part 3 — Unconditional `q = 2` Bilateral Stopping Modularity (`A2`) & One-Sidedness
    ========================================================================== -/

/-- A subset `S` is stopping for `D` if `|S ∩ ({i} ∪ O_i)| ≠ 1` for every vertex `i`. -/
def IsStoppingSet {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (S ∩ insert i (D.outNbrs i)).card ≠ 1

/-- A subset `S` is bilaterally stopping if it is stopping for both `D` and `D^op`. -/
def IsBilateralStoppingSet {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Prop :=
  IsStoppingSet D S ∧ IsStoppingSet (binaryReverse D) S

/-- A vertex subset `S` is a module of `D` if every outside vertex has uniform incidences to `S`. -/
def IsDigraphModule {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S, D.adj x z = D.adj y z ∧ D.adj z x = D.adj z y

/-- **Unconditional Proof of `DATG #104` Conjecture `A2` at `q = 2` (`Carbon #7` Thm 2.1):**
    In every positive-tight `QFree(2)` digraph `D`:
    1. `D` is automatically a tournament (`A + Aᵀ = J - I`).
    2. Every bilaterally stopping `3`-set `S` is a module of `D`. -/
theorem q2_positiveTight_isTournament_and_bilateralStopping_isModule {n : ℕ}
    (D : OrientedDigraph n) (w : Fin n → ℝ)
    (hw : PositiveBinaryEqualizer 2 D w) (hsum : ∑ i : Fin n, w i = 1) :
    (∀ x y : Fin n, x ≠ y → D.adj x y = true ∨ D.adj y x = true) ∧
    (∀ S : Finset (Fin n), S.card = 3 → IsBilateralStoppingSet D S → IsDigraphModule D S) := by
  have hgap_zero : ∑ x : Fin n, ∑ y : Fin n,
      w x * w y * (1 - (if x = y then 1 else 0) - D.adjMat x y - D.adjMat y x) = 0 := by
    have hsw : ∑ x : Fin n, ∑ y : Fin n, w x * w y * D.adjMat y x =
        ∑ x : Fin n, ∑ y : Fin n, w x * w y * D.adjMat x y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hMw : ∑ x : Fin n, w x * (w x + 2 * ∑ y ∈ D.outNbrs x, w y) = 1 := by
      have h1 : ∀ x, w x + 2 * ∑ y ∈ D.outNbrs x, w y = 1 := fun x => by
        simpa [binaryRowScore] using hw.2 x
      simp_rw [h1, mul_one]; exact hsum
    have hexp : ∑ x : Fin n, w x * (w x + 2 * ∑ y ∈ D.outNbrs x, w y) =
        (∑ x : Fin n, ∑ y : Fin n, w x * w y * (if x = y then 1 else 0)) +
        2 * ∑ x : Fin n, ∑ y : Fin n, w x * w y * D.adjMat x y := by
      have hrow : ∀ x : Fin n, w x * (w x + 2 * ∑ y ∈ D.outNbrs x, w y) =
          (∑ y : Fin n, w x * w y * (if x = y then 1 else 0)) +
          2 * ∑ y : Fin n, w x * w y * D.adjMat x y := fun x => by
        rw [mul_add]; congr 1
        · simp
        · rw [binary_out_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hrow, Finset.sum_add_distrib]
      congr 1; rw [← Finset.mul_sum]
    have hJ : ∑ x : Fin n, ∑ y : Fin n, w x * w y = 1 := by
      rw [← Finset.sum_mul_sum, hsum, mul_one]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hJ, hsw]
    linarith [hMw, hexp]
  have htourn : ∀ x y : Fin n, x ≠ y → D.adj x y = true ∨ D.adj y x = true := by
    intro x y hxy
    have hnn : ∀ a b : Fin n,
        0 ≤ w a * w b * (1 - (if a = b then 1 else 0) - D.adjMat a b - D.adjMat b a) := by
      intro a b
      refine mul_nonneg (mul_nonneg (hw.1 a).le (hw.1 b).le) ?_
      by_cases hab : a = b
      · subst hab; simp [D.adjMat_diag]
      · rw [ite_eq_right hab]; linarith [D.adjMat_pair_le_one a b]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => hnn a b)).mp hgap_zero x (Finset.mem_univ x)
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn x b)).mp h0 y (Finset.mem_univ y)
    rcases mul_eq_zero.mp h0' with hprod | hval
    · exact absurd hprod (ne_of_gt (mul_pos (hw.1 x) (hw.1 y)))
    · rw [ite_eq_right hxy] at hval
      dsimp [OrientedDigraph.adjMat] at hval
      by_cases h1 : D.adj x y = true
      · exact Or.inl h1
      · by_cases h2 : D.adj y x = true
        · exact Or.inr h2
        · rw [ite_eq_right h1, ite_eq_right h2] at hval; norm_num at hval
  refine ⟨htourn, ?_⟩
  intro S hScard ⟨hstopOut, hstopIn⟩ x hx y hy z hz
  have hpart : (S ∩ D.outNbrs z).card + (S ∩ D.inNbrs z).card = 3 := by
    have hdisj : Disjoint (S ∩ D.outNbrs z) (S ∩ D.inNbrs z) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu2).2).2
      rw [D.antisymm z u h1] at h2; cases h2
    have hunion : (S ∩ D.outNbrs z) ∪ (S ∩ D.inNbrs z) = S := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        have huz : z ≠ u := fun h => hz (h ▸ hu)
        rcases htourn z u huz with h1 | h2
        · exact Or.inl ⟨hu, h1⟩
        · exact Or.inr ⟨hu, h2⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hout_ne1 : (S ∩ D.outNbrs z).card ≠ 1 := by
    have h1 := hstopOut z
    have heq : S ∩ insert z (D.outNbrs z) = S ∩ D.outNbrs z := by
      ext u; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hu, h1 | h2⟩
        · subst h1; exact absurd hu hz
        · exact ⟨hu, h2⟩
      · rintro ⟨hu, h⟩; exact ⟨hu, Or.inr h⟩
    rwa [heq] at h1
  have hin_ne1 : (S ∩ D.inNbrs z).card ≠ 1 := by
    have h1 := hstopIn z
    have heq : S ∩ insert z ((binaryReverse D).outNbrs z) = S ∩ D.inNbrs z := by
      ext u; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hu, h1 | h2⟩
        · subst h1; exact absurd hu hz
        · exact ⟨hu, h2⟩
      · rintro ⟨hu, h⟩; exact ⟨hu, Or.inr h⟩
    rwa [heq] at h1
  have hcase : ((S ∩ D.outNbrs z).card = 3 ∧ (S ∩ D.inNbrs z).card = 0) ∨
      ((S ∩ D.outNbrs z).card = 0 ∧ (S ∩ D.inNbrs z).card = 3) := by omega
  rcases hcase with ⟨ho3, hi0⟩ | ⟨ho0, hi3⟩
  · have hSsub : S ⊆ D.outNbrs z := by
      have : S ∩ D.outNbrs z = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← this]; exact Finset.inter_subset_right
    have hzx : D.adj z x = true := (Finset.mem_filter.mp (hSsub hx)).2
    have hzy : D.adj z y = true := (Finset.mem_filter.mp (hSsub hy)).2
    exact ⟨by rw [D.antisymm z x hzx, D.antisymm z y hzy], by rw [hzx, hzy]⟩
  · have hSsub : S ⊆ D.inNbrs z := by
      have : S ∩ D.inNbrs z = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← this]; exact Finset.inter_subset_right
    have hxz : D.adj x z = true := (Finset.mem_filter.mp (hSsub hx)).2
    have hyz : D.adj y z = true := (Finset.mem_filter.mp (hSsub hy)).2
    exact ⟨by rw [hxz, hyz], by rw [D.antisymm x z hxz, D.antisymm y z hyz]⟩

/-- **One-Sided Exterior Partition of Bilateral Stopping `g`-Sets (`Carbon #7` Thm 2.2(1)):**
    For every `q ≥ 2` and every `QFree(q)` digraph `D`, if `S` is a bilaterally stopping
    `(q + 1)`-set, then no outside vertex `u ∉ S` can have both incoming and outgoing arcs to `S`. -/
theorem bilateralStopping_gCycle_oneSided_partition {n q : ℕ} (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (S : Finset (Fin n)) (hScard : S.card = q + 1) (hstop : IsBilateralStoppingSet D S) :
    ∀ u : Fin n, u ∉ S → Disjoint (D.outNbrs u) S ∨ Disjoint (D.inNbrs u) S := by
  -- Every vertex `s ∈ S` has an out-neighbor inside `S`
  have houtS : ∀ s ∈ S, (S ∩ D.outNbrs s).Nonempty := by
    intro s hs
    have h1 := hstop.1 s
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have heq : S ∩ insert s (D.outNbrs s) = {s} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, rfl | hvs⟩
        · rfl
        · exfalso
          have : v ∈ S ∩ D.outNbrs s := Finset.mem_inter.mpr ⟨hv, hvs⟩
          rw [hempty] at this; exact Finset.notMem_empty v this
      · rintro rfl; exact ⟨hs, Or.inl rfl⟩
    rw [heq, Finset.card_singleton] at h1
    exact h1 rfl
  -- Extract a `(q + 1)`-cycle enumerating `S`
  choose next hnext using fun s : {v // v ∈ S} => houtS s.1 s.2
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hS_ne
  let stepS : {v // v ∈ S} → {v // v ∈ S} := fun s => ⟨next s, (Finset.mem_inter.mp (hnext s)).1⟩
  let cyc : ℕ → {v // v ∈ S} := fun k => stepS^[k] ⟨v0, hv0⟩
  have hcyc_walk : ∀ a b : ℕ, a ≤ b → D.hasWalk (b - a) (cyc a).1 (cyc b).1 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d generalizing a with
    | zero => rfl
    | succ d ih =>
      have h1 : D.adj (cyc a).1 (cyc (a + 1)).1 = true := by
        have hstep_eq : cyc (a + 1) = stepS (cyc a) := Function.iterate_succ_apply' stepS a ⟨v0, hv0⟩
        rw [hstep_eq]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hnext (cyc a))).2).2
      have h2 := ih (a + 1)
      rw [show a + 1 + d = a + (d + 1) by omega] at h2
      exact ⟨(cyc (a + 1)).1, h1, h2⟩
  have hcyc_inj : Set.InjOn (fun k => (cyc k).1) (Finset.range (q + 1) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hw := hcyc_walk a b (le_of_lt hlt)
      rw [hab] at hw
      exact hfree ⟨b - a, by omega, by omega, (cyc b).1, hw⟩
    · have hw := hcyc_walk b a (le_of_lt hlt)
      rw [← hab] at hw
      exact hfree ⟨a - b, by omega, by omega, (cyc a).1, hw⟩
  have hcyc_eq_S : (Finset.range (q + 1)).image (fun k => (cyc k).1) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact (cyc k).2
    · rw [Finset.card_image_of_injOn hcyc_inj, Finset.card_range, hScard]
  have hcyc_per : (cyc (q + 1)).1 = (cyc 0).1 := by
    have hm : (cyc (q + 1)).1 ∈ (Finset.range (q + 1)).image (fun k => (cyc k).1) := by
      rw [hcyc_eq_S]; exact (cyc (q + 1)).2
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hm
    have hk' := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · subst hk0; exact heq.symm
    · exfalso
      have hw := hcyc_walk k (q + 1) (by omega)
      rw [← heq] at hw
      exact hfree ⟨q + 1 - k, by omega, by omega, (cyc k).1, hw⟩
  have hcyc_mod : ∀ a b : ℕ, a < q + 1 → b < q + 1 →
      D.hasWalk ((b + (q + 1) - a) % (q + 1)) (cyc a).1 (cyc b).1 := by
    intro a b ha hb
    by_cases hle : a ≤ b
    · have hm : (b + (q + 1) - a) % (q + 1) = b - a := by
        rw [show b + (q + 1) - a = (b - a) + (q + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hm]; exact hcyc_walk a b hle
    · have hm : (b + (q + 1) - a) % (q + 1) = (q + 1 - a) + b := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hm]
      have hw1 : D.hasWalk (q + 1 - a) (cyc a).1 (cyc 0).1 := by
        rw [← hcyc_per]; exact hcyc_walk a (q + 1) (by omega)
      have hw2 : D.hasWalk b (cyc 0).1 (cyc b).1 := by
        simpa using hcyc_walk 0 b (Nat.zero_le b)
      exact D.hasWalk_trans hw1 hw2
  intro u hu
  by_contra hboth
  rw [not_or] at hboth
  obtain ⟨hnd_out, hnd_in⟩ := hboth
  have hout_ge2 : 2 ≤ (S ∩ D.outNbrs u).card := by
    have hne1 : (S ∩ D.outNbrs u).card ≠ 1 := by
      have h1 := hstop.1 u
      have heq : S ∩ insert u (D.outNbrs u) = S ∩ D.outNbrs u := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hv, h⟩ => h.elim (fun he => absurd (he ▸ hv) hu) (fun h2 => ⟨hv, h2⟩),
               fun ⟨hv, h2⟩ => ⟨hv, Or.inr h2⟩⟩
      rwa [heq] at h1
    have hpos : 0 < (S ∩ D.outNbrs u).card := Finset.card_pos.mpr
      (by obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnd_out; exact ⟨v, Finset.mem_inter.mpr ⟨hv2, hv1⟩⟩)
    omega
  have hin_ge2 : 2 ≤ (S ∩ D.inNbrs u).card := by
    have hne1 : (S ∩ D.inNbrs u).card ≠ 1 := by
      have h1 := hstop.2 u
      have heq : S ∩ insert u ((binaryReverse D).outNbrs u) = S ∩ D.inNbrs u := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hv, h⟩ => h.elim (fun he => absurd (he ▸ hv) hu) (fun h2 => ⟨hv, h2⟩),
               fun ⟨hv, h2⟩ => ⟨hv, Or.inr h2⟩⟩
      rwa [heq] at h1
    have hpos : 0 < (S ∩ D.inNbrs u).card := Finset.card_pos.mpr
      (by obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnd_in; exact ⟨v, Finset.mem_inter.mpr ⟨hv2, hv1⟩⟩)
    omega
  obtain ⟨a1, ha1, a2, ha2, ha_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ D.inNbrs u).card)
  obtain ⟨b1, hb1, b2, hb2, hb_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ D.outNbrs u).card)
  have hidx : ∀ v ∈ S, ∃ i < q + 1, (cyc i).1 = v := fun v hv => by
    rw [← hcyc_eq_S] at hv
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hv
    exact ⟨i, Finset.mem_range.mp hi, heq⟩
  obtain ⟨ia1, hia1, rfl⟩ := hidx a1 (Finset.mem_inter.mp ha1).1
  obtain ⟨ia2, hia2, rfl⟩ := hidx a2 (Finset.mem_inter.mp ha2).1
  obtain ⟨ib1, hib1, rfl⟩ := hidx b1 (Finset.mem_inter.mp hb1).1
  obtain ⟨ib2, hib2, rfl⟩ := hidx b2 (Finset.mem_inter.mp hb2).1
  have hdelta : ∀ ia < q + 1, ∀ ib < q + 1,
      D.adj (cyc ia).1 u = true → D.adj u (cyc ib).1 = true →
      ib = (ia + 1) % (q + 1) ∨ ib = (ia + 2) % (q + 1) := by
    intro ia hia ib hib hau hub
    have hne_ab : ia ≠ ib := by
      intro h; subst h
      exact hfree ⟨2, by omega, by omega, (cyc ia).1, ⟨u, hau, ⟨(cyc ia).1, hub, rfl⟩⟩⟩
    have hw := hcyc_mod ib ia hib hia
    have hclosed : D.hasWalk (2 + (ia + (q + 1) - ib) % (q + 1)) (cyc ia).1 (cyc ia).1 :=
      D.hasWalk_trans ⟨u, hau, ⟨(cyc ib).1, hub, rfl⟩⟩ hw
    have hge : q + 1 ≤ 2 + (ia + (q + 1) - ib) % (q + 1) := by
      by_contra hlt
      exact hfree ⟨2 + (ia + (q + 1) - ib) % (q + 1), by omega, by omega, (cyc ia).1, hclosed⟩
    have hrem : (ia + (q + 1) - ib) % (q + 1) = q - 1 ∨ (ia + (q + 1) - ib) % (q + 1) = q := by
      have hlt' := Nat.mod_lt (ia + (q + 1) - ib) (by omega : 0 < q + 1)
      omega
    rcases hrem with hr | hr
    · right
      have hmod_eq : (ia + 2) % (q + 1) = ib := by
        by_cases hlt : ib ≤ ia
        · have h1 : (ia + (q + 1) - ib) % (q + 1) = ia - ib := by
            rw [show ia + (q + 1) - ib = (ia - ib) + (q + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [show ia + 2 = ib + (q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hib]
        · have h1 : (ia + (q + 1) - ib) % (q + 1) = ia + (q + 1) - ib := Nat.mod_eq_of_lt (by omega)
          have : ib = ia + 2 := by omega
          rw [← this, Nat.mod_eq_of_lt hib]
      exact hmod_eq.symm
    · left
      have hmod_eq : (ia + 1) % (q + 1) = ib := by
        by_cases hlt : ib ≤ ia
        · have h1 : (ia + (q + 1) - ib) % (q + 1) = ia - ib := by
            rw [show ia + (q + 1) - ib = (ia - ib) + (q + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [show ia + 1 = ib + (q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hib]
        · have h1 : (ia + (q + 1) - ib) % (q + 1) = ia + (q + 1) - ib := Nat.mod_eq_of_lt (by omega)
          have : ib = ia + 1 := by omega
          rw [← this, Nat.mod_eq_of_lt hib]
      exact hmod_eq.symm
  have hadj_a1 : D.adj (cyc ia1).1 u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).2).2
  have hadj_a2 : D.adj (cyc ia2).1 u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp ha2).2).2
  have hadj_b1 : D.adj u (cyc ib1).1 = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).2).2
  have hadj_b2 : D.adj u (cyc ib2).1 = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hb2).2).2
  have h11 := hdelta ia1 hia1 ib1 hib1 hadj_a1 hadj_b1
  have h12 := hdelta ia1 hia1 ib2 hib2 hadj_a1 hadj_b2
  have h21 := hdelta ia2 hia2 ib1 hib1 hadj_a2 hadj_b1
  have h22 := hdelta ia2 hia2 ib2 hib2 hadj_a2 hadj_b2
  have hia_ne : ia1 ≠ ia2 := fun h => ha_ne (by rw [h])
  have hib_ne : ib1 ≠ ib2 := fun h => hb_ne (by rw [h])
  -- Both `ib1, ib2` lie in `{(ia1+1)%(q+1), (ia1+2)%(q+1)}` AND `{(ia2+1)%(q+1), (ia2+2)%(q+1)}`
  have hsame : ∀ x y : ℕ, x < q + 1 → y < q + 1 →
      (x + 1) % (q + 1) = (y + 1) % (q + 1) → x = y := by
    intro x y hx hy heq
    by_cases hx1 : x + 1 < q + 1 <;> by_cases hy1 : y + 1 < q + 1
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at heq; omega
    · rw [Nat.mod_eq_of_lt hx1, show y + 1 = q + 1 by omega, Nat.mod_self] at heq; omega
    · rw [show x + 1 = q + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hy1] at heq; omega
    · omega
  have hsame2 : ∀ x y : ℕ, x < q + 1 → y < q + 1 →
      (x + 1) % (q + 1) = (y + 2) % (q + 1) →
      (x + 2) % (q + 1) = (y + 1) % (q + 1) → False := by
    intro x y hx hy he1 he2
    have h1 : ((x + 1) + 1) % (q + 1) = ((y + 2) + 1) % (q + 1) := by
      rw [Nat.add_mod, he1, ← Nat.add_mod]
    have h2 : (y + 3) % (q + 1) = (y + 1) % (q + 1) := by
      rw [show y + 3 = y + 2 + 1 by omega, ← h1, show x + 1 + 1 = x + 2 by omega, he2]
    have h3 : ((y + 3) % (q + 1)) = ((y + 1) % (q + 1)) := h2
    have : 2 % (q + 1) = 0 := by
      have hdvd : (q + 1) ∣ (y + 3) - (y + 1) := by
        exact (Nat.modEq_iff_dvd' (by omega)).mp h3.symm
      exact Nat.mod_eq_zero_of_dvd (by simpa using hdvd)
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  rcases h11 with h11 | h11 <;> rcases h12 with h12 | h12 <;>
    rcases h21 with h21 | h21 <;> rcases h22 with h22 | h22
  · exact hib_ne (h11.trans h12.symm)
  · exact hib_ne (h11.trans h12.symm)
  · exact hib_ne (h11.trans h12.symm)
  · exact hib_ne (h11.trans h12.symm)
  · exact hib_ne (h21.trans h22.symm)
  · exact hia_ne (hsame ia1 ia2 hia1 hia2 (h11.symm.trans h21))
  · exact hsame2 ia1 ia2 hia1 hia2 (h11.symm.trans h21) (h12.symm.trans h22)
  · exact hib_ne (h21.trans h22.symm)
  · exact hib_ne (h21.trans h22.symm)
  · exact hsame2 ia1 ia2 hia1 hia2 (h12.symm.trans h22) (h11.symm.trans h21)
  · exact hia_ne (hsame ia1 ia2 hia1 hia2 (h12.symm.trans h22))
  · exact hib_ne (h21.trans h22.symm)
  · exact hib_ne (h11.trans h12.symm)
  · exact hib_ne (h11.trans h12.symm)
  · exact hib_ne (h11.trans h12.symm)
  · exact hib_ne (h11.trans h12.symm)

/-! ==========================================================================
    Part 4 — Deterministic `L`-Step Geometric Cascaded Prefix Cuts & Terminal-Sample Reuse
    ========================================================================== -/

/-- Geometric cascade weight `w_i = R0^i (R0 + 1)^{L - 1 - i}` (`0 ≤ i < L`), `w_L = R0^L`. -/
def cascadeWeight (R0 L i : ℕ) : ℕ :=
  if i < L then R0 ^ i * (R0 + 1) ^ (L - 1 - i) else R0 ^ L

/-- Geometric cascade tail sum `Q_k = R0^k (R0 + 1)^{L - k}`. -/
def cascadeTailSum (R0 L k : ℕ) : ℕ :=
  R0 ^ k * (R0 + 1) ^ (L - k)

/-- **Deterministic `L`-Step Geometric Cascaded Prefix-Cut Theorem (`Carbon #1` Thm 1.1):**
    1. Exact tail-sum telescoping: `∑_{i=k}^L w_i = Q_k = R0^k (R0 + 1)^{L - k}` and `∑_{i=0}^L w_i = (R0 + 1)^L`.
    2. Backward weight identity: `w_i * R0 = Q_{i+1}` for all `i < L`.
    3. Exact closed-form erased-vertex identity `(1.2)`:
       `∑_{i=0}^L w_i (r0 + i) + R0^{L + 1} = (R0 + 1)^L (r0 + R0)`.
    4. Exact weighted per-row private-bill bound: for every `s0 ≤ r0`, `f ≤ r0`, `R0 = r0 - f`,
       and every indicator sequence `t : ℕ → ℕ` (`∀ i, t i ≤ 1`),
       `∑_{i=0}^{L-1} w_i S_i (1 - t_i) + w_L S_L ≤ (R0 + 1)^L * R0`.
    5. Aggregated `m`-row Theorem 1.1 order inequality `(1.1)`. -/
theorem geometric_cascaded_prefix_cut_identities_and_row_bill (R0 L r0 : ℕ) :
    (∀ k ≤ L, ∑ i ∈ Finset.Ico k (L + 1), cascadeWeight R0 L i = cascadeTailSum R0 L k) ∧
    (∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i = (R0 + 1) ^ L) ∧
    (∀ i < L, cascadeWeight R0 L i * R0 = cascadeTailSum R0 L (i + 1)) ∧
    (∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * (r0 + i) + R0 ^ (L + 1) =
      (R0 + 1) ^ L * (r0 + R0)) ∧
    (∀ (s0 f : ℕ), f ≤ r0 → R0 = r0 - f → s0 ≤ r0 →
      ∀ t : ℕ → ℕ, (∀ i, t i ≤ 1) →
      let S : ℕ → ℕ := fun i => (s0 - f) + ∑ s ∈ Finset.range i, t s
      ∑ i ∈ Finset.range L, cascadeWeight R0 L i * S i * (1 - t i) +
        cascadeWeight R0 L L * S L ≤ (R0 + 1) ^ L * R0) ∧
    (∀ (m : ℕ) (N K : ℕ → ℕ) (bill : Fin m → ℕ → ℕ),
      (∀ i ≤ L, N i ≤ K i + ∑ z : Fin m, bill z i) →
      (∀ z : Fin m, ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * bill z i ≤ (R0 + 1) ^ L * R0) →
      ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * N i ≤
        (∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * K i) + (R0 + 1) ^ L * m * R0) := by
  have htail : ∀ k ≤ L, ∑ i ∈ Finset.Ico k (L + 1), cascadeWeight R0 L i = cascadeTailSum R0 L k := by
    intro k hk
    obtain ⟨d, hd⟩ : ∃ d, k + d = L := ⟨L - k, by omega⟩
    induction d generalizing k with
    | zero =>
      have hkL : k = L := by omega
      subst hkL
      simp [cascadeWeight, cascadeTailSum]
    | succ d ih =>
      have hkl : k < L := by omega
      have hsplit : Finset.Ico k (L + 1) = insert k (Finset.Ico (k + 1) (L + 1)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih (k + 1) (by omega) (by omega)]
      simp only [cascadeWeight, ite_eq_left hkl, cascadeTailSum]
      have hexp : L - k = (L - 1 - k) + 1 := by omega
      have hexp2 : L - (k + 1) = L - 1 - k := by omega
      rw [hexp2, hexp, pow_succ, pow_succ]
      ring
  have hW : ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i = (R0 + 1) ^ L := by
    have h0 := htail 0 (Nat.zero_le L)
    rw [show Finset.Ico 0 (L + 1) = Finset.range (L + 1) by ext i; simp] at h0
    simpa [cascadeTailSum] using h0
  have hback : ∀ i < L, cascadeWeight R0 L i * R0 = cascadeTailSum R0 L (i + 1) := by
    intro i hi
    simp only [cascadeWeight, ite_eq_left hi, cascadeTailSum]
    rw [show L - (i + 1) = L - 1 - i by omega, pow_succ]; ring
  have herased : ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * (r0 + i) + R0 ^ (L + 1) =
      (R0 + 1) ^ L * (r0 + R0) := by
    have hparts : ∀ k ≤ L,
        ∑ i ∈ Finset.Ico k (L + 1), cascadeWeight R0 L i * i + R0 ^ (L + 1) =
        cascadeTailSum R0 L k * (k + R0) := by
      intro k hk
      obtain ⟨d, hd⟩ : ∃ d, k + d = L := ⟨L - k, by omega⟩
      induction d generalizing k with
      | zero =>
        have hkL : k = L := by omega
        subst hkL
        have hsing : Finset.Ico k (k + 1) = {k} := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hsing, Finset.sum_singleton]
        simp only [cascadeWeight, lt_irrefl, ↓reduceIte, cascadeTailSum, Nat.sub_self, pow_zero,
          mul_one, pow_succ]
        ring
      | succ d ih =>
        have hkl : k < L := by omega
        have hsplit : Finset.Ico k (L + 1) = insert k (Finset.Ico (k + 1) (L + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.add_assoc, ih (k + 1) (by omega) (by omega)]
        have hb := hback k hkl
        have hsum_step : cascadeWeight R0 L k + cascadeTailSum R0 L (k + 1) = cascadeTailSum R0 L k := by
          have := htail k hk
          rw [hsplit, Finset.sum_insert (by simp), htail (k + 1) (by omega)] at this
          exact this
        calc cascadeWeight R0 L k * k + cascadeTailSum R0 L (k + 1) * (k + 1 + R0)
            = (cascadeWeight R0 L k + cascadeTailSum R0 L (k + 1)) * k +
              cascadeTailSum R0 L (k + 1) * (1 + R0) := by ring
          _ = cascadeTailSum R0 L k * k + cascadeTailSum R0 L (k + 1) +
              cascadeTailSum R0 L (k + 1) * R0 := by rw [hsum_step]; ring
          _ = cascadeTailSum R0 L k * k + cascadeWeight R0 L k * R0 +
              cascadeTailSum R0 L (k + 1) * R0 := by rw [hb]
          _ = cascadeTailSum R0 L k * k + (cascadeWeight R0 L k + cascadeTailSum R0 L (k + 1)) * R0 := by ring
          _ = cascadeTailSum R0 L k * (k + R0) := by rw [hsum_step]; ring
    have h0 := hparts 0 (Nat.zero_le L)
    rw [show Finset.Ico 0 (L + 1) = Finset.range (L + 1) by ext i; simp, cascadeTailSum] at h0
    simp only [pow_zero, one_mul, Nat.sub_zero, zero_add] at h0
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hW]
    calc (R0 + 1) ^ L * r0 + ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * i + R0 ^ (L + 1)
        = (R0 + 1) ^ L * r0 + (∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * i + R0 ^ (L + 1)) := by ring
      _ = (R0 + 1) ^ L * r0 + (R0 + 1) ^ L * R0 := by rw [h0]
  have hbill : ∀ (s0 f : ℕ), f ≤ r0 → R0 = r0 - f → s0 ≤ r0 →
      ∀ t : ℕ → ℕ, (∀ i, t i ≤ 1) →
      let S : ℕ → ℕ := fun i => (s0 - f) + ∑ s ∈ Finset.range i, t s
      ∑ i ∈ Finset.range L, cascadeWeight R0 L i * S i * (1 - t i) +
        cascadeWeight R0 L L * S L ≤ (R0 + 1) ^ L * R0 := by
    intro s0 f hfr hR0 hs0 t ht
    dsimp only
    let St : ℕ → ℕ := fun i => R0 + ∑ s ∈ Finset.range i, t s
    have hS_le : ∀ i, (s0 - f) + ∑ s ∈ Finset.range i, t s ≤ St i := fun i => by dsimp [St]; omega
    have hind : ∀ k ≤ L,
        ∑ i ∈ Finset.Ico k L, cascadeWeight R0 L i * St i * (1 - t i) +
          cascadeWeight R0 L L * St L ≤ cascadeTailSum R0 L k * St k := by
      intro k hk
      obtain ⟨d, hd⟩ : ∃ d, k + d = L := ⟨L - k, by omega⟩
      induction d generalizing k with
      | zero =>
        have hkL : k = L := by omega
        subst hkL
        simp [cascadeWeight, cascadeTailSum]
      | succ d ih =>
        have hkl : k < L := by omega
        have hsplit : Finset.Ico k L = insert k (Finset.Ico (k + 1) L) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.add_assoc]
        have hstep := ih (k + 1) (by omega) (by omega)
        have hSt_succ : St (k + 1) = St k + t k := by
          dsimp [St]; rw [Finset.sum_range_succ]; omega
        have hsum_step : cascadeWeight R0 L k + cascadeTailSum R0 L (k + 1) = cascadeTailSum R0 L k := by
          have h1 := htail k hk
          have hsplit' : Finset.Ico k (L + 1) = insert k (Finset.Ico (k + 1) (L + 1)) := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit', Finset.sum_insert (by simp), htail (k + 1) (by omega)] at h1
          exact h1
        have htk := ht k
        have hSt_ge : R0 ≤ St k := by dsimp [St]; omega
        have hbk := hback k hkl
        have hkey : cascadeWeight R0 L k * St k * (1 - t k) +
            cascadeTailSum R0 L (k + 1) * St (k + 1) ≤ cascadeTailSum R0 L k * St k := by
          rw [hSt_succ]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htk with h0 | h1
          · rw [h0]; simp only [Nat.sub_zero, mul_one, add_zero, ← add_mul, hsum_step]; exact le_rfl
          · rw [h1]; simp only [Nat.sub_self, mul_zero, zero_add]
            have h1' : cascadeWeight R0 L k * R0 ≤ cascadeWeight R0 L k * St k :=
              Nat.mul_le_mul_left _ hSt_ge
            rw [hbk] at h1'
            calc cascadeTailSum R0 L (k + 1) * (St k + 1)
                = cascadeTailSum R0 L (k + 1) * St k + cascadeTailSum R0 L (k + 1) := by ring
              _ ≤ cascadeTailSum R0 L (k + 1) * St k + cascadeWeight R0 L k * St k :=
                  Nat.add_le_add_left h1' _
              _ = (cascadeWeight R0 L k + cascadeTailSum R0 L (k + 1)) * St k := by ring
              _ = cascadeTailSum R0 L k * St k := by rw [hsum_step]
        exact (Nat.add_le_add_left hstep _).trans hkey
    have h0 := hind 0 (Nat.zero_le L)
    rw [show Finset.Ico 0 L = Finset.range L by ext i; simp, cascadeTailSum] at h0
    simp only [pow_zero, one_mul, Nat.sub_zero, St, Finset.range_zero, Finset.sum_empty, add_zero] at h0
    refine le_trans ?_ h0
    exact Nat.add_le_add
      (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hS_le i)))
      (Nat.mul_le_mul_left _ (hS_le L))
  refine ⟨htail, hW, hback, herased, hbill, ?_⟩
  intro m N K bill hN hzb
  calc ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * N i
      ≤ ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * (K i + ∑ z : Fin m, bill z i) :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hN i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = (∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * K i) +
        ∑ z : Fin m, ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * bill z i := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_comm
    _ ≤ (∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * K i) +
        ∑ _z : Fin m, (R0 + 1) ^ L * R0 := Nat.add_le_add_left (Finset.sum_le_sum fun z _ => hzb z) _
    _ = (∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * K i) + (R0 + 1) ^ L * m * R0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **Terminal-Sample Reuse Algebraic Identity, Forest Bound, & Degeneracy Ordering (`Carbon #1` Lem 1.2):**
    1. Exact terminal-sample reuse identity `(1.3)`:
       `∑_{r=0}^L u^{r E} + u^{L E} = G + u^{L E} (2 - G) ≤ max 2 G`, where `G = (1 - u^E)⁻¹`.
    2. Front-forest `A'` bound `(1.6)`: `(m - r) D + r + r M D ≤ m (1 + M D)` for `r ≤ m`, `M ≥ 2`, `D ≥ 1`.
    3. Higher-degree degeneracy ordering (`Lem 1.2(1)`): under inductive CH at degree `rdeg + 1`,
       any vertex set `Y` with `|Y| ≤ (rdeg + 1) * q` in a `QFree(q)` digraph admits an ordering
       where every vertex has at most `rdeg` exits in `Y` strictly after it. -/
theorem terminal_sample_reuse_algebraic_bound_and_degeneracy :
    (∀ (u : ℝ), 0 ≤ u → u < 1 → ∀ (E L : ℕ), 1 ≤ E →
      let G : ℝ := (1 - u ^ E)⁻¹
      (∑ r ∈ Finset.range (L + 1), u ^ (r * E) + u ^ (L * E) = G + u ^ (L * E) * (2 - G)) ∧
      (∑ r ∈ Finset.range (L + 1), u ^ (r * E) + u ^ (L * E) ≤ max 2 G)) ∧
    (∀ (D M : ℝ), 1 ≤ D → 2 ≤ M → ∀ (m r : ℕ), r ≤ m →
      ((m - r : ℕ) : ℝ) * D + (r : ℝ) + (r : ℝ) * M * D ≤ (m : ℝ) * (1 + M * D)) ∧
    (∀ {n q rdeg : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      (∀ (k : ℕ) (H : OrientedDigraph k), 0 < k → ¬H.hasDirectedCycleLe q →
        (∀ v : Fin k, rdeg + 1 ≤ H.outDeg v) → (rdeg + 1) * q + 1 ≤ k) →
      ∀ (Y : Finset (Fin n)), Y.card ≤ (rdeg + 1) * q →
        ∃ ord : Fin Y.card ≃ { y // y ∈ Y },
          ∀ i : Fin Y.card,
            (Finset.univ.filter fun j : Fin Y.card =>
              i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true).card ≤ rdeg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu0 hu1 E L hE
    dsimp only
    have huE_lt : u ^ E < 1 := pow_lt_one₀ hu0 hu1 (by omega)
    have huE_nn : 0 ≤ u ^ E := pow_nonneg hu0 E
    have hdenom : 1 - u ^ E ≠ 0 := ne_of_gt (sub_pos.mpr huE_lt)
    have hgeom : ∑ r ∈ Finset.range (L + 1), u ^ (r * E) = (1 - u ^ ((L + 1) * E)) / (1 - u ^ E) := by
      have hpow : ∀ r : ℕ, u ^ (r * E) = (u ^ E) ^ r := fun r => by rw [mul_comm, pow_mul]
      simp_rw [hpow, geom_sum_eq (ne_of_lt huE_lt)]
      have hne : u ^ E - 1 ≠ 0 := ne_of_lt (sub_neg.mpr huE_lt)
      field_simp [hdenom, hne]; ring
    have hpow_succ : u ^ ((L + 1) * E) = u ^ (L * E) * u ^ E := by
      rw [Nat.add_mul, one_mul, pow_add]
    have hid : ∑ r ∈ Finset.range (L + 1), u ^ (r * E) + u ^ (L * E) =
        (1 - u ^ E)⁻¹ + u ^ (L * E) * (2 - (1 - u ^ E)⁻¹) := by
      rw [hgeom, hpow_succ]
      field_simp [hdenom]; ring
    refine ⟨hid, ?_⟩
    rw [hid]
    have hle1 : u ^ (L * E) ≤ 1 := pow_le_one₀ hu0 (le_of_lt hu1)
    have hnn : 0 ≤ u ^ (L * E) := pow_nonneg hu0 _
    rcases le_total 2 (1 - u ^ E)⁻¹ with h2G | hG2
    · rw [max_eq_right h2G]
      nlinarith
    · rw [max_eq_left hG2]
      nlinarith
  · intro D M hD hM m r hrm
    have hcast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
    rw [hcast]
    have hmr : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
    have hpos : 0 ≤ ((m : ℝ) - (r : ℝ)) * (M * D + 1 - D) :=
      mul_nonneg (sub_nonneg.mpr hmr) (by nlinarith)
    linarith
  · intro n q rdeg D hfree hIH Y hYcard
    -- Strong induction on `k = Y.card`
    suffices hgen : ∀ k : ℕ, ∀ Z : Finset (Fin n), Z.card = k → Z.card ≤ (rdeg + 1) * q →
        ∃ ord : Fin k ≃ { y // y ∈ Z },
          ∀ i : Fin k,
            (Finset.univ.filter fun j : Fin k =>
              i.val < j.val ∧ D.adj (ord i).1 (ord j).1 = true).card ≤ rdeg by
      exact hgen Y.card Y rfl hYcard
    intro k
    induction k with
    | zero =>
      intro Z hZ _
      have hZe : Z = ∅ := Finset.card_eq_zero.mp hZ
      refine ⟨{
        toFun := fun i => Fin.elim0 i
        invFun := fun y => False.elim (by rw [hZe] at y; exact Finset.notMem_empty y.1 y.2)
        left_inv := fun i => Fin.elim0 i
        right_inv := fun y => False.elim (by rw [hZe] at y; exact Finset.notMem_empty y.1 y.2)
      }, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro Z hZ hZle
      -- Every nonempty `Z` of size `≤ (rdeg + 1) * q` has a vertex with `≤ rdeg` exits in `Z`
      have hlow : ∃ v ∈ Z, (D.outNbrs v ∩ Z).card ≤ rdeg := by
        by_contra hall; push Not at hall
        let eZ : Fin (k + 1) ≃ { y // y ∈ Z } := (Fintype.equivFinOfCardEq (by simp [hZ])).symm
        let H := binaryInduce D (fun i => (eZ i).1)
        have hHfree : ¬H.hasDirectedCycleLe q := binaryInduce_qfree hfree _
        have hHdeg : ∀ i : Fin (k + 1), rdeg + 1 ≤ H.outDeg i := by
          intro i
          have hcard_eq : (H.outNbrs i).card = (D.outNbrs (eZ i).1 ∩ Z).card := by
            refine Finset.card_bij (fun j _ => (eZ j).1) ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (eZ j).2⟩
            · intro j1 _ j2 _ h; exact eZ.injective (Subtype.ext h)
            · intro u hu
              obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
              refine ⟨eZ.symm ⟨u, hu2⟩, ?_, by simp⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp [H, binaryInduce]; simp [(Finset.mem_filter.mp hu1).2]
          rw [OrientedDigraph.outDeg, hcard_eq]
          exact hall (eZ i).1 (eZ i).2
        have hbad := hIH (k + 1) H (Nat.succ_pos k) hHfree hHdeg
        omega
      obtain ⟨v0, hv0Z, hv0_deg⟩ := hlow
      let Z' := Z.erase v0
      have hZ'card : Z'.card = k := by rw [Finset.card_erase_of_mem hv0Z, hZ]; omega
      obtain ⟨ord', hord'⟩ := ih Z' hZ'card (by omega)
      -- Place `v0` at index `0` and shift `ord'` to `1..k`
      let toF : Fin (k + 1) → { y // y ∈ Z } := fun i =>
        if h0 : i.val = 0 then ⟨v0, hv0Z⟩
        else ⟨(ord' ⟨i.val - 1, by omega⟩).1, Finset.mem_of_mem_erase (ord' ⟨i.val - 1, by omega⟩).2⟩
      let invF : { y // y ∈ Z } → Fin (k + 1) := fun y =>
        if hy : y.1 = v0 then ⟨0, Nat.succ_pos k⟩
        else ⟨(ord'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).val + 1,
          Nat.succ_lt_succ (ord'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).isLt⟩
      have hleft : Function.LeftInverse invF toF := by
        intro i
        dsimp [toF, invF]
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0, dite_eq_left rfl]; exact Fin.ext h0.symm
        · rw [dite_eq_right h0]
          have hne_v0 : (ord' ⟨i.val - 1, by omega⟩).1 ≠ v0 :=
            (Finset.mem_erase.mp (ord' ⟨i.val - 1, by omega⟩).2).1
          rw [dite_eq_right hne_v0]
          have heq_sub : (⟨(ord' ⟨i.val - 1, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hne_v0, Finset.mem_of_mem_erase (ord' ⟨i.val - 1, by omega⟩).2⟩⟩ :
              { y // y ∈ Z' }) = ord' ⟨i.val - 1, by omega⟩ := Subtype.ext rfl
          rw [heq_sub, Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp; omega)
      have hright : Function.RightInverse invF toF := by
        intro y
        dsimp [toF, invF]
        by_cases hy : y.1 = v0
        · rw [dite_eq_left hy, dite_eq_left (by simp : (0 : Fin (k + 1)).val = 0)]
          exact Subtype.ext hy.symm
        · rw [dite_eq_right hy, dite_eq_right (by dsimp; omega)]
          apply Subtype.ext; dsimp
          rw [Equiv.apply_symm_apply]
      refine ⟨⟨toF, invF, hleft, hright⟩, ?_⟩
      intro i
      change (Finset.univ.filter fun j : Fin (k + 1) =>
        i.val < j.val ∧ D.adj (toF i).1 (toF j).1 = true).card ≤ rdeg
      by_cases hi0 : i.val = 0
      · have hsub : (Finset.univ.filter fun j : Fin (k + 1) =>
            i.val < j.val ∧ D.adj (toF i).1 (toF j).1 = true).image (fun j => (toF j).1) ⊆
            D.outNbrs v0 ∩ Z := by
          intro u hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
          have hjf := Finset.mem_filter.mp hj
          have hti : (toF i).1 = v0 := by dsimp [toF]; rw [dite_eq_left hi0]
          rw [hti] at hjf
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjf.2.2⟩, (toF j).2⟩
        have hinj : Function.Injective (fun j => (toF j).1) := fun a b hab =>
          hleft.injective (Subtype.ext hab)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj] at hle
        exact hle.trans hv0_deg
      · let i' : Fin k := ⟨i.val - 1, by omega⟩
        have hcard_eq : (Finset.univ.filter fun j : Fin (k + 1) =>
              i.val < j.val ∧ D.adj (toF i).1 (toF j).1 = true).card =
            (Finset.univ.filter fun j' : Fin k =>
              i'.val < j'.val ∧ D.adj (ord' i').1 (ord' j').1 = true).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2.1; omega⟩) ?_ ?_ ?_
          · intro j hj
            have hjf := Finset.mem_filter.mp hj
            have hj0 : j.val ≠ 0 := by omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · dsimp [i']; omega
            · have h1 : (toF i).1 = (ord' i').1 := by dsimp [toF, i']; rw [dite_eq_right hi0]
              have h2 : (toF j).1 = (ord' ⟨j.val - 1, by omega⟩).1 := by dsimp [toF]; rw [dite_eq_right hj0]
              rw [← h1, ← h2]; exact hjf.2.2
          · intro j1 hj1 j2 hj2 heq
            have h1 := (Finset.mem_filter.mp hj1).2.1
            have h2 := (Finset.mem_filter.mp hj2).2.1
            have hv := congrArg Fin.val heq; dsimp at hv
            exact Fin.ext (by omega)
          · intro j' hj'
            have hj'f := Finset.mem_filter.mp hj'
            refine ⟨⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩, ?_, Fin.ext (by simp)⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i'] at hj'f ⊢; omega, ?_⟩
            have h1 : (toF i).1 = (ord' i').1 := by dsimp [toF, i']; rw [dite_eq_right hi0]
            have h2 : (toF ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩).1 = (ord' j').1 := by
              simp [toF]
            rw [h1, h2]; exact hj'f.2.2
        rw [hcard_eq]
        exact hord' i'

/-! ==========================================================================
    Part 5 — Sharp Internal-Arc Excess on Strong `QFree(q)` Traps & `T^*_{g,r}`
    ========================================================================== -/

/-- Total number of directed arcs `e(D) = ∑_v d^+(v)`. -/
def totalArcCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ v : Fin n, D.outDeg v

/-- Universal cyclic window-sum lemma (`6-line` proof):
    In `ℤ/aℤ` (`a ≥ 1`, `1 ≤ k < a`), if nonempty `A, B ⊆ Fin a` satisfy
    `1 ≤ (w + a - v) % a ≤ k` for all `v ∈ A, w ∈ B`, then `|A| + |B| ≤ k + 1`. -/
private lemma cyclic_window_card_sum_le {a k : ℕ} (ha : 1 ≤ a) (hk1 : 1 ≤ k) (hka : k < a)
    (A B : Finset (Fin a)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hwin : ∀ v ∈ A, ∀ w ∈ B, 1 ≤ (w.val + a - v.val) % a ∧ (w.val + a - v.val) % a ≤ k) :
    A.card + B.card ≤ k + 1 := by
  let succA : Fin a → Fin a := fun x => ⟨(x.val + 1) % a, Nat.mod_lt _ (by omega)⟩
  let step : ℕ → Finset (Fin a) := fun d =>
    Nat.rec B (fun _ S => S ∪ S.image succA) d
  have hstep_mem : ∀ d : ℕ, ∀ x : Fin a,
      x ∈ step d ↔ ∃ w ∈ B, ∃ t ≤ d, x.val = (w.val + t) % a := by
    intro d
    induction d with
    | zero =>
      intro x; simp only [step, Nat.le_zero, exists_eq_left]
      constructor
      · intro hx; exact ⟨x, hx, by rw [add_zero, Nat.mod_eq_of_lt x.isLt]⟩
      · rintro ⟨w, hw, hxw⟩
        have : x = w := Fin.ext (by rw [hxw, add_zero, Nat.mod_eq_of_lt w.isLt])
        rwa [this]
    | succ d ih =>
      intro x
      change x ∈ step d ∪ (step d).image succA ↔ _
      rw [Finset.mem_union, Finset.mem_image, ih]
      constructor
      · rintro (⟨w, hw, t, ht, hxt⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨w, hw, t, Nat.le_succ_of_le ht, hxt⟩
        · obtain ⟨w, hw, t, ht, hyt⟩ := (ih y).mp hy
          refine ⟨w, hw, t + 1, Nat.succ_le_succ ht, ?_⟩
          dsimp [succA]
          rw [hyt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      · rintro ⟨w, hw, t, ht, hxt⟩
        by_cases htd : t ≤ d
        · exact Or.inl ⟨w, hw, t, htd, hxt⟩
        · have ht_eq : t = d + 1 := by omega
          subst ht_eq
          right
          let y : Fin a := ⟨(w.val + d) % a, Nat.mod_lt _ (by omega)⟩
          refine ⟨y, (ih y).mpr ⟨w, hw, d, le_rfl, rfl⟩, Fin.ext ?_⟩
          dsimp [succA, y]
          rw [hxt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hgrow : ∀ d : ℕ, step d ≠ Finset.univ → B.card + d ≤ (step d).card := by
    intro d
    induction d with
    | zero => intro _; simp [step]
    | succ d ih =>
      intro hne
      have hne_d : step d ≠ Finset.univ := fun heq => hne (Finset.eq_univ_iff_forall.mpr fun z =>
        Finset.subset_union_left (show z ∈ step d by rw [heq]; exact Finset.mem_univ z))
      have hne_ne : (step d).Nonempty := by
        obtain ⟨w, hw⟩ := hB
        exact ⟨w, (hstep_mem d w).mpr ⟨w, hw, 0, Nat.zero_le d, by rw [add_zero, Nat.mod_eq_of_lt w.isLt]⟩⟩
      have hex_esc : ∃ x ∈ step d, succA x ∉ step d := Classical.byContradiction fun hall => by
        push Not at hall
        apply hne_d
        ext z
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨x0, hx0⟩ := hne_ne
        have hiter : ∀ t : ℕ, ⟨(x0.val + t) % a, Nat.mod_lt _ (by omega)⟩ ∈ step d := by
          intro t
          induction t with
          | zero =>
            simpa [Nat.mod_eq_of_lt x0.isLt] using hx0
          | succ t iht =>
            have := hall _ iht
            have heq : succA ⟨(x0.val + t) % a, Nat.mod_lt _ (by omega)⟩ =
                ⟨(x0.val + (t + 1)) % a, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp [succA]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            rwa [heq] at this
        have hz := hiter ((z.val + a - x0.val) % a)
        have heq : (⟨(x0.val + (z.val + a - x0.val) % a) % a, Nat.mod_lt _ (by omega)⟩ : Fin a) = z := by
          apply Fin.ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [show x0.val + (z.val + a - x0.val) = z.val + a by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
        rwa [heq] at hz
      obtain ⟨x, hx, hsuccx⟩ := hex_esc
      have hsub : insert (succA x) (step d) ⊆ step (d + 1) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        · exact Finset.mem_union_left _ hz'
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hsuccx] at hle
      have := ih hne_d
      omega
  let d := a - 1 - k
  have hdisj : Disjoint A (step d) := by
    rw [Finset.disjoint_left]
    intro v hvA hvS
    obtain ⟨w, hwB, t, htd, hvt⟩ := (hstep_mem d v).mp hvS
    have ⟨h1, h2⟩ := hwin v hvA w hwB
    by_cases ht0 : t = 0
    · subst ht0
      have hv_eq : v.val = w.val := by rw [hvt, add_zero, Nat.mod_eq_of_lt w.isLt]
      rw [hv_eq, show w.val + a - w.val = a by omega, Nat.mod_self] at h1
      omega
    · have hrem : (w.val + a - v.val) % a = a - t := by
        have hlt_t : t < a := by omega
        by_cases hwt : w.val + t < a
        · rw [Nat.mod_eq_of_lt hwt] at hvt
          rw [hvt, show w.val + a - (w.val + t) = a - t by omega, Nat.mod_eq_of_lt (by omega)]
        · have hvt' : v.val = w.val + t - a := by
            rw [show w.val + t = (w.val + t - a) + a by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hvt
            exact hvt
          rw [hvt', show w.val + a - (w.val + t - a) = (a - t) + a by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hrem] at h2
      omega
  have hne_univ : step d ≠ Finset.univ := by
    intro heq
    obtain ⟨v, hv⟩ := hA
    exact Finset.disjoint_left.mp hdisj hv (by rw [heq]; exact Finset.mem_univ v)
  have hcard_disj : A.card + (step d).card ≤ a := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have hgd := hgrow d hne_univ
  omega

/-- Extract a shortest (hence chordless) directed cycle of length `a ≥ q + 1` in a strong `QFree(q)` digraph. -/
private lemma exists_shortest_chordless_cycle {n q : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (D : OrientedDigraph n) (hstrong : DATGStrong D) (hfree : ¬D.hasDirectedCycleLe q) :
    ∃ (a : ℕ) (C : Fin a → Fin n),
      q + 1 ≤ a ∧ a ≤ n ∧ Function.Injective C ∧
      (∀ i j : Fin a, D.adj (C i) (C j) = true ↔ j.val = (i.val + 1) % a) := by
  have hex_cyc : ∃ k : ℕ, 1 ≤ k ∧ ∃ v : Fin n, D.hasWalk k v v := by
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    obtain ⟨k1, hw1⟩ := hstrong v0 v1
    obtain ⟨k2, hw2⟩ := hstrong v1 v0
    have hk1 : 1 ≤ k1 := by
      cases k1 with
      | zero => have hv := congrArg Fin.val hw1; dsimp [v0, v1] at hv; omega
      | succ _ => omega
    exact ⟨k1 + k2, by omega, v0, D.hasWalk_trans hw1 hw2⟩
  let a := Nat.find hex_cyc
  obtain ⟨ha1, v0, hv0⟩ := Nat.find_spec hex_cyc
  have ha_ge : q + 1 ≤ a := by
    by_contra hlt; exact hfree ⟨a, ha1, by omega, v0, hv0⟩
  have hmin : ∀ k : ℕ, 1 ≤ k → k < a → ∀ v : Fin n, ¬D.hasWalk k v v := fun k hk1 hka v hw =>
    Nat.find_min hex_cyc hka ⟨hk1, v, hw⟩
  -- Unroll the walk `hv0` into vertices `C : Fin a → Fin n`
  have hunroll : ∀ (k : ℕ) (u w : Fin n), D.hasWalk k u w →
      ∃ p : ℕ → Fin n, p 0 = u ∧ p k = w ∧ ∀ i < k, D.adj (p i) (p (i + 1)) = true := by
    intro k
    induction k with
    | zero => intro u w h; exact ⟨fun _ => u, rfl, h, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro u w ⟨z, huz, hzw⟩
      obtain ⟨p, hp0, hpk, hpstep⟩ := ih z w hzw
      refine ⟨fun i => if i = 0 then u else p (i - 1), rfl, by simp [hpk], ?_⟩
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [hp0, huz]
      · simp only [hi0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        have := hpstep (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this
  obtain ⟨p, hp0, hpa, hpstep⟩ := hunroll a v0 v0 hv0
  have hpwalk : ∀ i j : ℕ, i ≤ j → j ≤ a → D.hasWalk (j - i) (p i) (p j) := by
    intro i j hij hja
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    rw [Nat.add_sub_cancel_left]
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      have h1 := hpstep i (by omega)
      have h2 := ih (i + 1) (by omega)
      rw [show i + 1 + d = i + (d + 1) by omega] at h2
      exact ⟨p (i + 1), h1, h2⟩
  let C : Fin a → Fin n := fun i => p i.val
  have hC_inj : Function.Injective C := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hw := hpwalk i.val j.val (le_of_lt hlt) (le_of_lt j.isLt)
      rw [show p i.val = p j.val from hij] at hw
      exact hmin (j.val - i.val) (by omega) (by omega) (p j.val) hw
    · have hw := hpwalk j.val i.val (le_of_lt hlt) (le_of_lt i.isLt)
      rw [show p j.val = p i.val from hij.symm] at hw
      exact hmin (i.val - j.val) (by omega) (by omega) (p i.val) hw
  have ha_le : a ≤ n := by
    have := Fintype.card_le_of_injective C hC_inj
    simpa using this
  have hC_walk : ∀ i j : Fin a, D.hasWalk ((j.val + a - i.val) % a) (C i) (C j) := by
    intro i j
    by_cases hle : i.val ≤ j.val
    · have hm : (j.val + a - i.val) % a = j.val - i.val := by
        rw [show j.val + a - i.val = (j.val - i.val) + a by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hm]; exact hpwalk i.val j.val hle (le_of_lt j.isLt)
    · have hm : (j.val + a - i.val) % a = (a - i.val) + j.val := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hm]
      have hw1 : D.hasWalk (a - i.val) (p i.val) (p 0) := by
        rw [hp0, ← hpa]; exact hpwalk i.val a (le_of_lt i.isLt) le_rfl
      have hw2 : D.hasWalk j.val (p 0) (p j.val) := by
        simpa using hpwalk 0 j.val (Nat.zero_le _) (le_of_lt j.isLt)
      exact D.hasWalk_trans hw1 hw2
  refine ⟨a, C, ha_ge, ha_le, hC_inj, ?_⟩
  intro i j
  constructor
  · intro hadj
    by_contra hne
    have hneq_ij : i ≠ j := by
      intro h; subst h; rw [D.irrefl] at hadj; cases hadj
    have hrem_lt : (i.val + a - j.val) % a < a - 1 := by
      have hlt := Nat.mod_lt (i.val + a - j.val) (by omega : 0 < a)
      by_contra hge
      have heq : (i.val + a - j.val) % a = a - 1 := by omega
      apply hne
      by_cases hji : j.val ≤ i.val
      · have h1 : (i.val + a - j.val) % a = i.val - j.val := by
          rw [show i.val + a - j.val = (i.val - j.val) + a by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1] at heq
        have hi_eq : i.val = a - 1 := by omega
        have hj_eq : j.val = 0 := by omega
        rw [hi_eq, hj_eq, show a - 1 + 1 = a by omega, Nat.mod_self]
      · have h1 : (i.val + a - j.val) % a = i.val + a - j.val := Nat.mod_eq_of_lt (by omega)
        rw [h1] at heq
        have hj_eq : j.val = i.val + 1 := by omega
        rw [hj_eq, Nat.mod_eq_of_lt (by omega)]
    exact hmin (1 + (i.val + a - j.val) % a) (by omega) (by omega) (C i)
      (D.hasWalk_trans ⟨C j, hadj, rfl⟩ (hC_walk j i))
  · intro heq
    by_cases hilt : i.val + 1 < a
    · rw [Nat.mod_eq_of_lt hilt] at heq
      have h := hpstep i.val i.isLt
      dsimp [C]; rwa [← heq] at h
    · have hi_eq : i.val = a - 1 := by omega
      rw [hi_eq, show a - 1 + 1 = a by omega, Nat.mod_self] at heq
      have h := hpstep (a - 1) (by omega)
      rw [show a - 1 + 1 = a by omega, hpa, ← hp0] at h
      dsimp [C]; rwa [hi_eq, heq]

/-- **Sharp Internal-Arc Excess on Strong `QFree(q)` Traps (`Carbon #1` Prop 2.3(1)-(2)):**
    For every `q ≥ 2` and every strong `QFree(q)` digraph `T` on `n ≥ 2` vertices:
    1. `q + 1 ≤ n` and `n ≤ e(T)`.
    2. `r = 0` (`n = q + 1`): `e(T) = q + 1` (`M_T = 0`, exact chordless cycle).
    3. `r = 1` (`n = q + 2`): `e(T) ≤ q + 4` (`M_T ≤ 2`, exact sharp).
    4. `r = 2` (`n = q + 3`): `e(T) ≤ q + 8` (`M_T ≤ 5`, exact sharp).
    5. General `n = q + 1 + r` with `r ≤ q - 2`: `2 * (e(T) - n) ≤ 5 * r ^ 2 + r`. -/
theorem strong_qfree_trap_excess_sharp_r0_r1_r2_and_general {n q : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (T : OrientedDigraph n) (hstrong : DATGStrong T) (hfree : ¬T.hasDirectedCycleLe q) :
    (q + 1 ≤ n ∧ n ≤ totalArcCount T) ∧
    (n = q + 1 → totalArcCount T = q + 1) ∧
    (n = q + 2 → totalArcCount T ≤ q + 4) ∧
    (n = q + 3 → totalArcCount T ≤ q + 8) ∧
    (∀ r : ℕ, n = q + 1 + r → r ≤ q - 2 → 2 * (totalArcCount T - n) ≤ 5 * r ^ 2 + r) := by
  obtain ⟨a, C, ha_ge, ha_le, hC_inj, hC_adj⟩ := exists_shortest_chordless_cycle hq hn T hstrong hfree
  let S_C : Finset (Fin n) := Finset.univ.image C
  let U : Finset (Fin n) := Finset.univ \ S_C
  have hSC_card : S_C.card = a := by rw [Finset.card_image_of_injective _ hC_inj, Finset.card_univ, Fintype.card_fin]
  have hU_card : U.card = n - a := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSC_card]
  have hC_walk : ∀ i j : Fin a, T.hasWalk ((j.val + a - i.val) % a) (C i) (C j) := by
    intro i j
    have hstep : ∀ d : ℕ, ∀ x : Fin a, T.hasWalk d (C x) (C ⟨(x.val + d) % a, Nat.mod_lt _ (by omega)⟩) := by
      intro d
      induction d with
      | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]; rfl
      | succ d ih =>
        intro x
        let y : Fin a := ⟨(x.val + d) % a, Nat.mod_lt _ (by omega)⟩
        let z : Fin a := ⟨(x.val + (d + 1)) % a, Nat.mod_lt _ (by omega)⟩
        have hadj : T.adj (C y) (C z) = true := (hC_adj y z).mpr (by
          dsimp [y, z]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        exact hasWalk_snoc (ih x) hadj
    have h := hstep ((j.val + a - i.val) % a) i
    have heq : (⟨(i.val + (j.val + a - i.val) % a) % a, Nat.mod_lt _ (by omega)⟩ : Fin a) = j := by
      apply Fin.ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + (j.val + a - i.val) = j.val + a by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rwa [heq] at h
  -- Arc count decomposition `e(T) = e(C,C) + e(C,U) + e(U,C) + e(U,U)`
  have hout_ge1 : ∀ v : Fin n, 1 ≤ T.outDeg v := by
    intro v
    let w : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hvw : v ≠ w := by
      intro h; have hval := congrArg Fin.val h; dsimp [w] at hval
      by_cases hv : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt hv] at hval; omega
      · have heq : v.val + 1 = n := by omega
        rw [heq, Nat.mod_self] at hval; omega
    obtain ⟨k, hwk⟩ := hstrong v w
    cases k with
    | zero => exact absurd hwk hvw
    | succ k =>
      obtain ⟨z, hvz, _⟩ := hwk
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩⟩
  have he_ge_n : n ≤ totalArcCount T := by
    calc n = ∑ _v : Fin n, 1 := by simp
      _ ≤ ∑ v : Fin n, T.outDeg v := Finset.sum_le_sum fun v _ => hout_ge1 v
  -- Exact arc decomposition relative to `S_C` and `U`
  let inC (u : Fin n) : Finset (Fin a) := Finset.univ.filter fun i : Fin a => T.adj (C i) u = true
  let outC (u : Fin n) : Finset (Fin a) := Finset.univ.filter fun j : Fin a => T.adj u (C j) = true
  have he_decomp : totalArcCount T =
      a + (∑ u ∈ U, ((inC u).card + (outC u).card)) +
      ∑ u ∈ U, (T.outNbrs u ∩ U).card := by
    have hC_int : ∑ v ∈ S_C, (T.outNbrs v ∩ S_C).card = a := by
      rw [Finset.sum_image (fun x _ y _ h => hC_inj h)]
      have h1 : ∀ i : Fin a, (T.outNbrs (C i) ∩ S_C).card = 1 := fun i => by
        let nxt : Fin a := ⟨(i.val + 1) % a, Nat.mod_lt _ (by omega)⟩
        have heq : T.outNbrs (C i) ∩ S_C = {C nxt} := by
          ext z
          simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hz1, hz2⟩
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz2
            exact congrArg C (Fin.ext ((hC_adj i j).mp hz1))
          · rintro rfl
            exact ⟨(hC_adj i nxt).mpr rfl, Finset.mem_image.mpr ⟨nxt, Finset.mem_univ _, rfl⟩⟩
        rw [heq, Finset.card_singleton]
      simp [h1]
    have hCU : ∑ v ∈ S_C, (T.outNbrs v ∩ U).card = ∑ u ∈ U, (inC u).card := by
      have h1 : ∀ v ∈ S_C, (T.outNbrs v ∩ U).card = ∑ u ∈ U, if T.adj v u = true then 1 else 0 := by
        intro v _
        have hflt : T.outNbrs v ∩ U = U.filter (fun u => T.adj v u = true) := by
          ext u; simp [OrientedDigraph.outNbrs, and_comm]
        rw [hflt, Finset.card_eq_sum_ones, Finset.sum_filter]
      have h2 : ∀ u ∈ U, (inC u).card = ∑ v ∈ S_C, if T.adj v u = true then 1 else 0 := by
        intro u _
        rw [Finset.sum_image (fun x _ y _ h => hC_inj h)]
        dsimp [inC]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl (fun u hu => (h2 u hu).symm)]
    have hUC : ∀ u ∈ U, (T.outNbrs u ∩ S_C).card = (outC u).card := by
      intro u _
      refine Finset.card_bij (fun v hv => (Finset.mem_image.mp (Finset.mem_inter.mp hv).2).choose) ?_ ?_ ?_
      · intro v hv
        have hspec := (Finset.mem_image.mp (Finset.mem_inter.mp hv).2).choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hspec.2]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
      · intro v1 hv1 v2 hv2 heq
        have h1 := (Finset.mem_image.mp (Finset.mem_inter.mp hv1).2).choose_spec.2
        have h2 := (Finset.mem_image.mp (Finset.mem_inter.mp hv2).2).choose_spec.2
        rw [← h1, ← h2, heq]
      · intro j hj
        have hmem : C j ∈ T.outNbrs u ∩ S_C :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
        refine ⟨C j, hmem, ?_⟩
        exact hC_inj (Finset.mem_image.mp (Finset.mem_inter.mp hmem).2).choose_spec.2
    have hpart_v : ∀ v : Fin n, T.outDeg v = (T.outNbrs v ∩ S_C).card + (T.outNbrs v ∩ U).card := by
      intro v
      have hdisj : Disjoint (T.outNbrs v ∩ S_C) (T.outNbrs v ∩ U) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
      have hunion : (T.outNbrs v ∩ S_C) ∪ (T.outNbrs v ∩ U) = T.outNbrs v := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; rfl
    have huniv_part : S_C ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdisj_CU : Disjoint S_C U := Finset.disjoint_sdiff
    unfold totalArcCount
    rw [← huniv_part, Finset.sum_union hdisj_CU]
    simp_rw [hpart_v, Finset.sum_add_distrib, hC_int, hCU, Finset.sum_congr rfl hUC]
    ring
  -- Key two-step window bound for any `u ∈ U` with both `inC u` and `outC u` nonempty
  have hu_win : ∀ u ∈ U, (inC u).Nonempty → (outC u).Nonempty →
      a - q + 1 < a → (inC u).card + (outC u).card ≤ a - q + 2 := by
    intro u _ hin hout hka
    refine cyclic_window_card_sum_le (by omega) (by omega) hka (inC u) (outC u) hin hout ?_
    intro i hi j hj
    have hai : T.adj (C i) u = true := (Finset.mem_filter.mp hi).2
    have haj : T.adj u (C j) = true := (Finset.mem_filter.mp hj).2
    have hne : i ≠ j := by
      intro h; subst h
      exact hfree ⟨2, by omega, by omega, C i, ⟨u, hai, ⟨C i, haj, rfl⟩⟩⟩
    have hclosed : T.hasWalk (2 + (i.val + a - j.val) % a) (C i) (C i) :=
      T.hasWalk_trans ⟨u, hai, ⟨C j, haj, rfl⟩⟩ (hC_walk j i)
    have hge : q + 1 ≤ 2 + (i.val + a - j.val) % a := by
      by_contra hlt; exact hfree ⟨2 + (i.val + a - j.val) % a, by omega, by omega, C i, hclosed⟩
    have hcomp : (j.val + a - i.val) % a + (i.val + a - j.val) % a = a := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · rw [show j.val + a - i.val = (j.val - i.val) + a by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show i.val + a - j.val = (i.val - j.val) + a by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hpos : 1 ≤ (j.val + a - i.val) % a := by
      have hlt' := Nat.mod_lt (i.val + a - j.val) (by omega : 0 < a); omega
    omega
  refine ⟨⟨by omega, he_ge_n⟩, ?_, ?_, ?_, ?_⟩
  · -- `n = q + 1 ⇒ e(T) = q + 1`
    intro hn_eq
    have ha_eq : a = q + 1 := by omega
    have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he_decomp, hUe]; simp [ha_eq]
  · -- `n = q + 2 ⇒ e(T) ≤ q + 4`
    intro hn_eq
    by_cases ha_eq : a = q + 2
    · have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [he_decomp, hUe]; simp [ha_eq]
    · have ha1 : a = q + 1 := by omega
      have hU1 : U.card = 1 := by omega
      obtain ⟨u, hUeq⟩ := Finset.card_eq_one.mp hU1
      have hUU : (T.outNbrs u ∩ U).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
        have h2 := (Finset.mem_inter.mp hz).2
        rw [hUeq, Finset.mem_singleton] at h2; subst h2
        rw [T.irrefl] at h1; cases h1
      have hin_ne : (inC u).Nonempty := by
        obtain ⟨k, hwk⟩ := hstrong (C ⟨0, by omega⟩) u
        have hk1 : 1 ≤ k := by
          cases k with
          | zero =>
            have h0 : C ⟨0, by omega⟩ = u := hwk
            have : u ∈ S_C := h0 ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
            have huU : u ∈ U := by rw [hUeq]; exact Finset.mem_singleton_self u
            exact absurd this (Finset.mem_sdiff.mp huU).2
          | succ _ => omega
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨v, _, hvu⟩ := hasWalk_last_edge hwk
        have hv_ne : v ≠ u := fun h => by subst h; rw [T.irrefl] at hvu; cases hvu
        have hvSC : v ∈ S_C := by
          by_contra hnot
          have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hUeq, Finset.mem_singleton] at hvU; exact hv_ne hvU
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvSC
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩⟩
      have hout_ne : (outC u).Nonempty := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (hout_ge1 u)
        have hvu : v ≠ u := fun h => by
          subst h; have := (Finset.mem_filter.mp hv).2; rw [T.irrefl] at this; cases this
        have hvSC : v ∈ S_C := by
          by_contra hnot
          have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hUeq, Finset.mem_singleton] at hvU; exact hvu hvU
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvSC
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩⟩
      have hbd := hu_win u (by rw [hUeq]; exact Finset.mem_singleton_self u) hin_ne hout_ne (by omega)
      have hs1 : ∑ v ∈ U, ((inC v).card + (outC v).card) = (inC u).card + (outC u).card := by
        rw [hUeq, Finset.sum_singleton]
      have hs2 : ∑ v ∈ U, (T.outNbrs v ∩ U).card = (T.outNbrs u ∩ U).card := by
        rw [Finset.sum_congr hUeq (fun _ _ => rfl), Finset.sum_singleton]
      rw [he_decomp, hs1, hs2, hUU]; omega
  · -- `n = q + 3 ⇒ e(T) ≤ q + 8`
    intro hn_eq
    by_cases hq2 : q = 2
    · -- `q = 2, n = 5`: oriented graph has at most `5 * 4 / 2 = 10 = q + 8` arcs!
      have hn5 : n = 5 := by omega
      have hpair : 2 * totalArcCount T ≤ n * (n - 1) := by
        have h1 : ∑ u : Fin n, ∑ v : Fin n,
            ((if T.adj u v = true then 1 else 0) + (if T.adj v u = true then 1 else 0)) ≤
            ∑ u : Fin n, ∑ v : Fin n, if u = v then 0 else 1 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          by_cases huv : u = v
          · subst huv; simp [T.irrefl]
          · rw [ite_eq_right huv]
            by_cases h : T.adj u v = true
            · simp [h, T.antisymm u v h]
            · simp [h]; split_ifs <;> omega
        have horig : ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then (1 : ℕ) else 0) = totalArcCount T := by
          unfold totalArcCount
          refine Finset.sum_congr rfl fun u _ => ?_
          unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have hsw : ∑ u : Fin n, ∑ v : Fin n, (if T.adj v u = true then (1 : ℕ) else 0) = totalArcCount T := by
          rw [Finset.sum_comm, horig]
        have hrhs : (∑ u : Fin n, ∑ v : Fin n, if u = v then (0 : ℕ) else 1) = n * (n - 1) := by
          have : ∀ u : Fin n, (∑ v : Fin n, if u = v then (0 : ℕ) else 1) = n - 1 := fun u => by
            have hsum1 : ∑ v : Fin n, (if u = v then (0 : ℕ) else 1) + 1 = ∑ _v : Fin n, 1 := by
              have h0 : (1 : ℕ) = ∑ v : Fin n, if u = v then 1 else 0 := by simp
              rw [h0, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> omega
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum1
            omega
          simp [this]
        simp_rw [Finset.sum_add_distrib] at h1
        rw [horig, hsw, hrhs] at h1
        omega
      have h20 : n * (n - 1) = 20 := by rw [hn5]
      omega
    · have hq3 : 3 ≤ q := by omega
      by_cases ha3 : a = q + 3
      · have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [he_decomp, hUe]; simp [ha3]
      · by_cases ha2 : a = q + 2
        · have hU1 : U.card = 1 := by omega
          obtain ⟨u, hUeq⟩ := Finset.card_eq_one.mp hU1
          have hUU : (T.outNbrs u ∩ U).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro z hz
            have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
            have h2 := (Finset.mem_inter.mp hz).2
            rw [hUeq, Finset.mem_singleton] at h2; subst h2; rw [T.irrefl] at h1; cases h1
          have hin_ne : (inC u).Nonempty := by
            obtain ⟨k, hwk⟩ := hstrong (C ⟨0, by omega⟩) u
            cases k with
            | zero =>
              have h0 : C ⟨0, by omega⟩ = u := hwk
              have : u ∈ S_C := h0 ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
              have huU : u ∈ U := by rw [hUeq]; exact Finset.mem_singleton_self u
              exact absurd this (Finset.mem_sdiff.mp huU).2
            | succ k' =>
              obtain ⟨v, _, hvu⟩ := hasWalk_last_edge hwk
              have hv_ne : v ≠ u := fun h => by subst h; rw [T.irrefl] at hvu; cases hvu
              have hvSC : v ∈ S_C := by
                by_contra hnot
                have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hUeq, Finset.mem_singleton] at hvU; exact hv_ne hvU
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvSC
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩⟩
          have hout_ne : (outC u).Nonempty := by
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (hout_ge1 u)
            have hvu : v ≠ u := fun h => by subst h; have := (Finset.mem_filter.mp hv).2; rw [T.irrefl] at this; cases this
            have hvSC : v ∈ S_C := by
              by_contra hnot
              have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              rw [hUeq, Finset.mem_singleton] at hvU; exact hvu hvU
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvSC
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩⟩
          have hbd := hu_win u (by rw [hUeq]; exact Finset.mem_singleton_self u) hin_ne hout_ne (by omega)
          have hs1 : ∑ v ∈ U, ((inC v).card + (outC v).card) = (inC u).card + (outC u).card := by
            rw [hUeq, Finset.sum_singleton]
          have hs2 : ∑ v ∈ U, (T.outNbrs v ∩ U).card = (T.outNbrs u ∩ U).card := by
            rw [Finset.sum_congr hUeq (fun _ _ => rfl), Finset.sum_singleton]
          rw [he_decomp, hs1, hs2, hUU]; omega
        · -- `a = q + 1`, `U = {u1, u2}` (`u1 ≠ u2`)
          have ha1 : a = q + 1 := by omega
          have hU2 : U.card = 2 := by omega
          obtain ⟨u1, u2, hne12, hUeq⟩ := Finset.card_eq_two.mp hU2
          have hu1U : u1 ∈ U := by rw [hUeq]; simp
          have hu2U : u2 ∈ U := by rw [hUeq]; simp
          have hpair_step : ∀ x y : Fin n, x ∈ U → y ∈ U → T.adj x y = true →
              (inC x).Nonempty → (outC y).Nonempty →
              (inC x).card + (outC y).card ≤ 4 := by
            intro x y _ _ hxy hix hoy
            refine cyclic_window_card_sum_le (by omega) (by omega) (by omega : 3 < a) (inC x) (outC y) hix hoy ?_
            intro i hi j hj
            have hai : T.adj (C i) x = true := (Finset.mem_filter.mp hi).2
            have haj : T.adj y (C j) = true := (Finset.mem_filter.mp hj).2
            have hne_ij : i ≠ j := by
              intro h; subst h
              exact hfree ⟨3, by omega, by omega, C i, ⟨x, hai, ⟨y, hxy, ⟨C i, haj, rfl⟩⟩⟩⟩
            have hclosed : T.hasWalk (3 + (i.val + a - j.val) % a) (C i) (C i) :=
              T.hasWalk_trans ⟨x, hai, ⟨y, hxy, ⟨C j, haj, rfl⟩⟩⟩ (hC_walk j i)
            have hge : q + 1 ≤ 3 + (i.val + a - j.val) % a := by
              by_contra hlt; exact hfree ⟨3 + (i.val + a - j.val) % a, by omega, by omega, C i, hclosed⟩
            have hcomp : (j.val + a - i.val) % a + (i.val + a - j.val) % a = a := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hlt
              · rw [show j.val + a - i.val = (j.val - i.val) + a by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show i.val + a - j.val = (i.val - j.val) + a by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hpos : 1 ≤ (j.val + a - i.val) % a := by
              have hlt' := Nat.mod_lt (i.val + a - j.val) (by omega : 0 < a); omega
            omega
          -- Helper: in `U = {x, y}`, if `y` has no arc to `x`, then `x` receives from `S_C` and `y` exits to `S_C`
          have hreach_in : ∀ x y : Fin n, U = {x, y} → x ≠ y → T.adj y x = false → (inC x).Nonempty := by
            intro x y hUxy _ hnyx
            obtain ⟨k, hwk⟩ := hstrong (C ⟨0, by omega⟩) x
            cases k with
            | zero =>
              have h0 : C ⟨0, by omega⟩ = x := hwk
              have : x ∈ S_C := h0 ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
              have hxU : x ∈ U := by rw [hUxy]; simp
              exact absurd this (Finset.mem_sdiff.mp hxU).2
            | succ k' =>
              obtain ⟨v, _, hvx⟩ := hasWalk_last_edge hwk
              have hvx_ne : v ≠ x := fun h => by subst h; rw [T.irrefl] at hvx; cases hvx
              have hvy_ne : v ≠ y := fun h => by subst h; rw [hnyx] at hvx; cases hvx
              have hvSC : v ∈ S_C := by
                by_contra hnot
                have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hUxy, Finset.mem_insert, Finset.mem_singleton] at hvU
                exact hvU.elim hvx_ne hvy_ne
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvSC
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩⟩
          have hreach_out : ∀ x y : Fin n, U = {x, y} → x ≠ y → T.adj y x = false → (outC y).Nonempty := by
            intro x y hUxy _ hnyx
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (hout_ge1 y)
            have hyv := (Finset.mem_filter.mp hv).2
            have hvy_ne : v ≠ y := fun h => by subst h; rw [T.irrefl] at hyv; cases hyv
            have hvx_ne : v ≠ x := fun h => by subst h; rw [hnyx] at hyv; cases hyv
            have hvSC : v ∈ S_C := by
              by_contra hnot
              have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              rw [hUxy, Finset.mem_insert, Finset.mem_singleton] at hvU
              exact hvU.elim hvx_ne hvy_ne
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvSC
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩⟩
          -- Symmetric case analysis on arcs between `u1` and `u2`
          have hcase_arc : ∀ x y : Fin n, U = {x, y} → x ≠ y → T.adj x y = true →
              ((inC x).card + (outC x).card) + ((inC y).card + (outC y).card) +
                ((T.outNbrs x ∩ U).card + (T.outNbrs y ∩ U).card) ≤ 7 := by
            intro x y hUxy hxy_ne hxy
            have hnyx : T.adj y x = false := T.antisymm x y hxy
            have hix : (inC x).Nonempty := hreach_in x y hUxy hxy_ne hnyx
            have hoy : (outC y).Nonempty := hreach_out x y hUxy hxy_ne hnyx
            have h4 := hpair_step x y (by rw [hUxy]; simp) (by rw [hUxy]; simp) hxy hix hoy
            have hxx_uu : (T.outNbrs x ∩ U).card = 1 := by
              have : T.outNbrs x ∩ U = {y} := by
                ext z; simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter,
                  Finset.mem_univ, true_and, hUxy, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hz1, h1 | h2⟩
                  · subst h1; rw [T.irrefl] at hz1; cases hz1
                  · exact h2
                · rintro rfl; exact ⟨hxy, Or.inr rfl⟩
              rw [this, Finset.card_singleton]
            have hyy_uu : (T.outNbrs y ∩ U).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro z hz
              have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
              have h2 := (Finset.mem_inter.mp hz).2
              rw [hUxy, Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with rfl | rfl
              · rw [hnyx] at h1; cases h1
              · rw [T.irrefl] at h1; cases h1
            have hix_pos : 1 ≤ (inC x).card := Finset.card_pos.mpr hix
            have hoy_pos : 1 ≤ (outC y).card := Finset.card_pos.mpr hoy
            by_cases hox : (outC x).Nonempty
            · have hx3 := hu_win x (by rw [hUxy]; simp) hix hox (by omega)
              by_cases hiy : (inC y).Nonempty
              · have hy3 := hu_win y (by rw [hUxy]; simp) hiy hoy (by omega)
                omega
              · have hiy0 : (inC y).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hiy)
                omega
            · have hox0 : (outC x).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hox)
              by_cases hiy : (inC y).Nonempty
              · have hy3 := hu_win y (by rw [hUxy]; simp) hiy hoy (by omega)
                omega
              · have hiy0 : (inC y).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hiy)
                omega
          have hs1 : ∑ v ∈ U, ((inC v).card + (outC v).card) =
              ((inC u1).card + (outC u1).card) + ((inC u2).card + (outC u2).card) := by
            rw [hUeq, Finset.sum_pair hne12]
          have hs2 : ∑ v ∈ U, (T.outNbrs v ∩ U).card =
              (T.outNbrs u1 ∩ U).card + (T.outNbrs u2 ∩ U).card := by
            rw [Finset.sum_congr hUeq (fun _ _ => rfl), Finset.sum_pair hne12]
          rw [he_decomp, hs1, hs2]
          by_cases h12 : T.adj u1 u2 = true
          · have := hcase_arc u1 u2 hUeq hne12 h12; omega
          · by_cases h21 : T.adj u2 u1 = true
            · have hUswap : U = {u2, u1} := by rw [hUeq, Finset.pair_comm]
              have := hcase_arc u2 u1 hUswap (Ne.symm hne12) h21; omega
            · have h12f : T.adj u1 u2 = false := Bool.eq_false_iff.mpr h12
              have h21f : T.adj u2 u1 = false := Bool.eq_false_iff.mpr h21
              have hUswap : U = {u2, u1} := by rw [hUeq, Finset.pair_comm]
              have hi1 := hreach_in u1 u2 hUeq hne12 h21f
              have ho2 := hreach_out u1 u2 hUeq hne12 h21f
              have hi2 := hreach_in u2 u1 hUswap (Ne.symm hne12) h12f
              have ho1 := hreach_out u2 u1 hUswap (Ne.symm hne12) h12f
              have hb1 := hu_win u1 hu1U hi1 ho1 (by omega)
              have hb2 := hu_win u2 hu2U hi2 ho2 (by omega)
              have hu1u : (T.outNbrs u1 ∩ U).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
                have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
                have h2 := (Finset.mem_inter.mp hz).2; rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at h2
                rcases h2 with rfl | rfl
                · rw [T.irrefl] at h1; cases h1
                · rw [h12f] at h1; cases h1
              have hu2u : (T.outNbrs u2 ∩ U).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
                have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
                have h2 := (Finset.mem_inter.mp hz).2; rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at h2
                rcases h2 with rfl | rfl
                · rw [h21f] at h1; cases h1
                · rw [T.irrefl] at h1; cases h1
              omega
  · -- General bound `r ≤ q - 2 ⇒ 2 * (e(T) - n) ≤ 5 * r ^ 2 + r`
    intro r hnr hrq
    let s := U.card
    have hs_le : s ≤ r := by omega
    -- `T[U]` is oriented so `2 * e(U, U) ≤ s * (s - 1)`
    have hUU_bd : 2 * ∑ u ∈ U, (T.outNbrs u ∩ U).card ≤ s * (s - 1) := by
      have h1 : ∑ u ∈ U, ∑ v ∈ U,
          ((if T.adj u v = true then 1 else 0) + (if T.adj v u = true then 1 else 0)) ≤
          ∑ u ∈ U, ∑ v ∈ U, if u = v then 0 else 1 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        by_cases huv : u = v
        · subst huv; simp [T.irrefl]
        · rw [ite_eq_right huv]
          by_cases h : T.adj u v = true
          · simp [h, T.antisymm u v h]
          · simp [h]; split_ifs <;> omega
      have horig : ∑ u ∈ U, ∑ v ∈ U, (if T.adj u v = true then (1 : ℕ) else 0) =
          ∑ u ∈ U, (T.outNbrs u ∩ U).card := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hflt : T.outNbrs u ∩ U = U.filter (fun v => T.adj u v = true) := by
          ext v; simp [OrientedDigraph.outNbrs, and_comm]
        rw [hflt, Finset.card_eq_sum_ones, Finset.sum_filter]
      have hsw : ∑ u ∈ U, ∑ v ∈ U, (if T.adj v u = true then (1 : ℕ) else 0) =
          ∑ u ∈ U, (T.outNbrs u ∩ U).card := by rw [Finset.sum_comm, horig]
      have hrhs : (∑ u ∈ U, ∑ v ∈ U, if u = v then (0 : ℕ) else 1) = s * (s - 1) := by
        have : ∀ u ∈ U, (∑ v ∈ U, if u = v then (0 : ℕ) else 1) = s - 1 := fun u hu => by
          have hsum1 : ∑ v ∈ U, (if u = v then (0 : ℕ) else 1) + 1 = ∑ _v ∈ U, 1 := by
            have h0 : (1 : ℕ) = ∑ v ∈ U, if u = v then 1 else 0 := by simp [hu]
            rw [h0, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> omega
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1 ⊢
          dsimp [s]; omega
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      simp_rw [Finset.sum_add_distrib] at h1
      rw [horig, hsw, hrhs] at h1
      omega
    -- Every `u ∈ U` has `|inC u| ≤ r + 1` and `|outC u| ≤ r + 1`
    have hin_bd : ∀ u ∈ U, (inC u).card ≤ r + 1 := by
      intro u hu
      -- Shortest walk from `u` to `S_C` has length `L⁺ ∈ [1, s]`
      have hex_p : ∃ k : ℕ, 1 ≤ k ∧ ∃ j : Fin a, T.hasWalk k u (C j) := by
        obtain ⟨k, hwk⟩ := hstrong u (C ⟨0, by omega⟩)
        cases k with
        | zero =>
          have : u ∈ S_C := hwk ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
          exact absurd this (Finset.mem_sdiff.mp hu).2
        | succ k' => exact ⟨k' + 1, by omega, ⟨0, by omega⟩, hwk⟩
      let Lp := Nat.find hex_p
      obtain ⟨hLp1, j0, hwalk_u⟩ := Nat.find_spec hex_p
      have hLp_le : Lp ≤ s := by
        -- Any shortest walk from `u` to `S_C` visits distinct vertices in `U` before hitting `S_C`
        by_contra hgt
        -- Unroll the walk `hwalk_u`
        have hunroll : ∀ (k : ℕ) (x y : Fin n), T.hasWalk k x y →
            ∃ p : ℕ → Fin n, p 0 = x ∧ p k = y ∧ ∀ i < k, T.adj (p i) (p (i + 1)) = true := by
          intro k; induction k with
          | zero => intro x y h; exact ⟨fun _ => x, rfl, h, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
          | succ k ih =>
            intro x y ⟨z, hxz, hzy⟩
            obtain ⟨p, hp0, hpk, hpstep⟩ := ih z y hzy
            refine ⟨fun i => if i = 0 then x else p (i - 1), rfl, by simp [hpk], ?_⟩
            intro i hi
            by_cases hi0 : i = 0
            · subst hi0; simp [hp0, hxz]
            · simp only [hi0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
              have := hpstep (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
        obtain ⟨p, hp0, hpL, hpstep⟩ := hunroll Lp u (C j0) hwalk_u
        have hpwalk : ∀ i j : ℕ, i ≤ j → j ≤ Lp → T.hasWalk (j - i) (p i) (p j) := by
          intro i j hij hja
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij; rw [Nat.add_sub_cancel_left]
          induction d generalizing i with
          | zero => rfl
          | succ d ih =>
            have h2 := ih (i + 1) (by omega); rw [show i + 1 + d = i + (d + 1) by omega] at h2
            exact ⟨p (i + 1), hpstep i (by omega), h2⟩
        -- All `p 0, ..., p (Lp - 1)` lie in `U` (by minimality of `Lp`)
        have hp_in_U : ∀ i : Fin Lp, p i.val ∈ U := by
          intro i
          by_contra hnot
          have hiSC : p i.val ∈ S_C := by
            by_contra hnoSC; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnoSC⟩)
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hiSC
          by_cases hi0 : i.val = 0
          · rw [hi0, hp0] at hiSC; exact (Finset.mem_sdiff.mp hu).2 hiSC
          · exact Nat.find_min hex_p i.isLt ⟨by omega, j', by
              have hw := hpwalk 0 i.val (Nat.zero_le _) (le_of_lt i.isLt)
              simpa [hp0, hj'] using hw⟩
        -- Since `Lp > s = U.card`, pigeonhole gives `i1 < i2 < Lp` with `p i1 = p i2`
        have hnotinj : ¬Function.Injective (fun i : Fin Lp => (⟨p i.val, hp_in_U i⟩ : {v // v ∈ U})) := by
          intro hinj
          have := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin, Fintype.card_coe] at this; dsimp [s] at hgt; omega
        simp only [Function.Injective, not_forall] at hnotinj
        obtain ⟨i1, i2, heq, hne⟩ := hnotinj
        have hp_eq : p i1.val = p i2.val := congrArg Subtype.val heq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hw1 := hpwalk 0 i1.val (Nat.zero_le _) (le_of_lt i1.isLt)
          have hw2 := hpwalk i2.val Lp (le_of_lt i2.isLt) le_rfl
          rw [hp0, hp_eq] at hw1; rw [hpL] at hw2
          have hshort := T.hasWalk_trans hw1 hw2
          exact Nat.find_min hex_p (show i1.val + (Lp - i2.val) < Lp by omega)
            ⟨by omega, j0, by simpa using hshort⟩
        · have hw1 := hpwalk 0 i2.val (Nat.zero_le _) (le_of_lt i2.isLt)
          have hw2 := hpwalk i1.val Lp (le_of_lt i1.isLt) le_rfl
          rw [hp0, ← hp_eq] at hw1; rw [hpL] at hw2
          have hshort := T.hasWalk_trans hw1 hw2
          exact Nat.find_min hex_p (show i2.val + (Lp - i1.val) < Lp by omega)
            ⟨by omega, j0, by simpa using hshort⟩
      -- Now every `i ∈ inC u` satisfies `1 ≤ (j0 - i) % a ≤ r + 1`
      have hsub : inC u ⊆ (Finset.Icc 1 (r + 1)).image
          (fun d => (⟨(j0.val + a - d) % a, Nat.mod_lt _ (by omega)⟩ : Fin a)) := by
        intro i hi
        have hai : T.adj (C i) u = true := (Finset.mem_filter.mp hi).2
        have hne : i ≠ j0 := by
          intro h; subst h
          exact hfree ⟨1 + Lp, by omega, by omega, C i, T.hasWalk_trans ⟨u, hai, rfl⟩ hwalk_u⟩
        have hclosed : T.hasWalk (1 + Lp + (i.val + a - j0.val) % a) (C i) (C i) :=
          T.hasWalk_trans (T.hasWalk_trans ⟨u, hai, rfl⟩ hwalk_u) (hC_walk j0 i)
        have hge : q + 1 ≤ 1 + Lp + (i.val + a - j0.val) % a := by
          by_contra hlt; exact hfree ⟨1 + Lp + (i.val + a - j0.val) % a, by omega, by omega, C i, hclosed⟩
        have hcomp : (j0.val + a - i.val) % a + (i.val + a - j0.val) % a = a := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · rw [show j0.val + a - i.val = (j0.val - i.val) + a by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show i.val + a - j0.val = (i.val - j0.val) + a by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        let d := (j0.val + a - i.val) % a
        have hd_pos : 1 ≤ d := by
          have hlt' := Nat.mod_lt (i.val + a - j0.val) (by omega : 0 < a); omega
        have hd_le : d ≤ r + 1 := by omega
        refine Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Fin.ext ?_⟩
        dsimp
        have hd_lt : d < a := by omega
        by_cases hle : i.val ≤ j0.val
        · have hd_eq : d = j0.val - i.val := by
            dsimp [d]; rw [show j0.val + a - i.val = (j0.val - i.val) + a by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd_eq, show j0.val + a - (j0.val - i.val) = i.val + a by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hd_eq : d = j0.val + a - i.val := by
            dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd_eq, show j0.val + a - (j0.val + a - i.val) = i.val by omega,
            Nat.mod_eq_of_lt i.isLt]
      calc (inC u).card ≤ ((Finset.Icc 1 (r + 1)).image _).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (r + 1)).card := Finset.card_image_le
        _ = r + 1 := by simp
    have hout_bd : ∀ u ∈ U, (outC u).card ≤ r + 1 := by
      intro u hu
      have hex_p : ∃ k : ℕ, 1 ≤ k ∧ ∃ i : Fin a, T.hasWalk k (C i) u := by
        obtain ⟨k, hwk⟩ := hstrong (C ⟨0, by omega⟩) u
        cases k with
        | zero =>
          have : u ∈ S_C := hwk ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
          exact absurd this (Finset.mem_sdiff.mp hu).2
        | succ k' => exact ⟨k' + 1, by omega, ⟨0, by omega⟩, hwk⟩
      let Lm := Nat.find hex_p
      obtain ⟨hLm1, i0, hwalk_u⟩ := Nat.find_spec hex_p
      have hLm_le : Lm ≤ s := by
        by_contra hgt
        have hunroll : ∀ (k : ℕ) (x y : Fin n), T.hasWalk k x y →
            ∃ p : ℕ → Fin n, p 0 = x ∧ p k = y ∧ ∀ i < k, T.adj (p i) (p (i + 1)) = true := by
          intro k; induction k with
          | zero => intro x y h; exact ⟨fun _ => x, rfl, h, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
          | succ k ih =>
            intro x y ⟨z, hxz, hzy⟩
            obtain ⟨p, hp0, hpk, hpstep⟩ := ih z y hzy
            refine ⟨fun i => if i = 0 then x else p (i - 1), rfl, by simp [hpk], ?_⟩
            intro i hi
            by_cases hi0 : i = 0
            · subst hi0; simp [hp0, hxz]
            · simp only [hi0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
              have := hpstep (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
        obtain ⟨p, hp0, hpL, hpstep⟩ := hunroll Lm (C i0) u hwalk_u
        have hpwalk : ∀ i j : ℕ, i ≤ j → j ≤ Lm → T.hasWalk (j - i) (p i) (p j) := by
          intro i j hij hja
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij; rw [Nat.add_sub_cancel_left]
          induction d generalizing i with
          | zero => rfl
          | succ d ih =>
            have h2 := ih (i + 1) (by omega); rw [show i + 1 + d = i + (d + 1) by omega] at h2
            exact ⟨p (i + 1), hpstep i (by omega), h2⟩
        -- All `p 1, ..., p Lm` lie in `U` (by minimality of `Lm`)
        have hp_in_U : ∀ i : Fin Lm, p (i.val + 1) ∈ U := by
          intro i
          by_contra hnot
          have hiSC : p (i.val + 1) ∈ S_C := by
            by_contra hnoSC; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnoSC⟩)
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hiSC
          by_cases hiL : i.val + 1 = Lm
          · rw [hiL, hpL] at hiSC; exact (Finset.mem_sdiff.mp hu).2 hiSC
          · exact Nat.find_min hex_p (show Lm - (i.val + 1) < Lm by omega) ⟨by omega, i', by
              have hw := hpwalk (i.val + 1) Lm (by omega) le_rfl
              rwa [← hi', hpL] at hw⟩
        have hnotinj : ¬Function.Injective (fun i : Fin Lm => (⟨p (i.val + 1), hp_in_U i⟩ : {v // v ∈ U})) := by
          intro hinj
          have := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin, Fintype.card_coe] at this; dsimp [s] at hgt; omega
        simp only [Function.Injective, not_forall] at hnotinj
        obtain ⟨i1, i2, heq, hne⟩ := hnotinj
        have hp_eq : p (i1.val + 1) = p (i2.val + 1) := congrArg Subtype.val heq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hw1 := hpwalk 0 (i1.val + 1) (Nat.zero_le _) (by omega)
          have hw2 := hpwalk (i2.val + 1) Lm (by omega) le_rfl
          rw [hp0, hp_eq] at hw1; rw [hpL] at hw2
          exact Nat.find_min hex_p (show (i1.val + 1) + (Lm - (i2.val + 1)) < Lm by omega)
            ⟨by omega, i0, by simpa using T.hasWalk_trans hw1 hw2⟩
        · have hw1 := hpwalk 0 (i2.val + 1) (Nat.zero_le _) (by omega)
          have hw2 := hpwalk (i1.val + 1) Lm (by omega) le_rfl
          rw [hp0, ← hp_eq] at hw1; rw [hpL] at hw2
          exact Nat.find_min hex_p (show (i2.val + 1) + (Lm - (i1.val + 1)) < Lm by omega)
            ⟨by omega, i0, by simpa using T.hasWalk_trans hw1 hw2⟩
      have hsub : outC u ⊆ (Finset.Icc 1 (r + 1)).image
          (fun d => (⟨(i0.val + d) % a, Nat.mod_lt _ (by omega)⟩ : Fin a)) := by
        intro j hj
        have haj : T.adj u (C j) = true := (Finset.mem_filter.mp hj).2
        have hne : i0 ≠ j := by
          intro h; subst h
          exact hfree ⟨Lm + 1, by omega, by omega, C i0, hasWalk_snoc hwalk_u haj⟩
        have hclosed : T.hasWalk (Lm + 1 + (i0.val + a - j.val) % a) (C i0) (C i0) :=
          T.hasWalk_trans (hasWalk_snoc hwalk_u haj) (hC_walk j i0)
        have hge : q + 1 ≤ Lm + 1 + (i0.val + a - j.val) % a := by
          by_contra hlt; exact hfree ⟨Lm + 1 + (i0.val + a - j.val) % a, by omega, by omega, C i0, hclosed⟩
        have hcomp : (j.val + a - i0.val) % a + (i0.val + a - j.val) % a = a := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · rw [show j.val + a - i0.val = (j.val - i0.val) + a by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show i0.val + a - j.val = (i0.val - j.val) + a by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        let d := (j.val + a - i0.val) % a
        have hd_pos : 1 ≤ d := by
          have hlt' := Nat.mod_lt (i0.val + a - j.val) (by omega : 0 < a); omega
        have hd_le : d ≤ r + 1 := by omega
        refine Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Fin.ext ?_⟩
        dsimp [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i0.val + (j.val + a - i0.val) = j.val + a by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      calc (outC u).card ≤ ((Finset.Icc 1 (r + 1)).image _).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (r + 1)).card := Finset.card_image_le
        _ = r + 1 := by simp
    have hsum_CU : ∑ u ∈ U, ((inC u).card + (outC u).card) ≤ s * (2 * (r + 1)) := by
      calc ∑ u ∈ U, ((inC u).card + (outC u).card)
          ≤ ∑ _u ∈ U, (2 * (r + 1)) := Finset.sum_le_sum fun u hu => by
            have := hin_bd u hu; have := hout_bd u hu; omega
        _ = s * (2 * (r + 1)) := by rw [Finset.sum_const, smul_eq_mul]
    have h1 : 2 * totalArcCount T ≤ 2 * a + 2 * (s * (2 * (r + 1))) + s * (s - 1) := by
      rw [he_decomp]; omega
    have h2 : s * (s - 1) ≤ r * r := by
      calc s * (s - 1) ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
        _ ≤ r * r := Nat.mul_le_mul hs_le hs_le
    have h3 : 2 * s * (2 * r + 1) ≤ 2 * r * (2 * r + 1) := Nat.mul_le_mul_right _ (by omega)
    have ha_s : a + s = n := by dsimp [s]; omega
    have hstep : 2 * (totalArcCount T - n) ≤ 2 * s * (2 * r + 1) + s * (s - 1) := by
      have : 2 * totalArcCount T ≤ 2 * n + 2 * s * (2 * r + 1) + s * (s - 1) := by
        have h4 : 2 * a + 2 * (s * (2 * (r + 1))) = 2 * (a + s) + 2 * s * (2 * r + 1) := by ring
        rw [ha_s] at h4; omega
      omega
    have hfin : 2 * r * (2 * r + 1) + r * r = 5 * r ^ 2 + 2 * r := by ring
    -- Even tighter: `s * (s - 1) + r ≤ r * r` when `r ≥ 1`!
    by_cases hr0 : r = 0
    · subst hr0; have : s = 0 := by omega
      rw [this] at hstep; simpa using hstep
    · have h2' : s * (s - 1) ≤ r * (r - 1) := Nat.mul_le_mul hs_le (Nat.sub_le_sub_right hs_le 1)
      have hfin' : 2 * r * (2 * r + 1) + r * (r - 1) = 5 * r ^ 2 + r := by
        zify [show 1 ≤ r by omega]; ring
      omega

/-- **Matching Quadratic-Excess Trap Family `T^*_{g, r}` (`Carbon #1` Prop 2.3(3)):**
    On `q + 1 + r` vertices (`0..q` form `C_{q+1}`; `q+1..q+r` form a transitive tournament
    `u_1 → ... → u_r`, with all arcs `{0, 1} → u_i` and `u_i → 2`). -/
def sharpTrapDigraph (q r : ℕ) (hq : 2 ≤ q) : OrientedDigraph (q + 1 + r) where
  adj i j :=
    if i.val < q + 1 ∧ j.val < q + 1 then decide (j.val = (i.val + 1) % (q + 1))
    else if i.val < q + 1 ∧ q + 1 ≤ j.val then decide (i.val = 0 ∨ i.val = 1)
    else if q + 1 ≤ i.val ∧ j.val < q + 1 then decide (j.val = 2 % (q + 1))
    else decide (i.val < j.val)
  irrefl i := by
    split_ifs with h1 h2 h3
    · simp only [decide_eq_false_iff_not]
      by_cases hi : i.val + 1 < q + 1
      · rw [Nat.mod_eq_of_lt hi]; omega
      · rw [show i.val + 1 = q + 1 by omega, Nat.mod_self]; omega
    · omega
    · omega
    · simp
  antisymm i j hij := by
    split_ifs at hij with h1 h2 h3
    · simp only [decide_eq_true_eq] at hij
      have h1' : j.val < q + 1 ∧ i.val < q + 1 := ⟨h1.2, h1.1⟩
      rw [ite_eq_left h1', decide_eq_false_iff_not]
      intro hrev
      have hmod : (i.val + 2) % (q + 1) = i.val := by
        rw [show i.val + 2 = (i.val + 1) + 1 by omega, Nat.add_mod, ← hij]
        conv_lhs => rw [← Nat.mod_eq_of_lt h1.2, ← Nat.add_mod]
        exact hrev.symm
      have hdvd : (q + 1) ∣ 2 := by
        have hme : i.val + 2 ≡ i.val [MOD q + 1] := by
          change (i.val + 2) % (q + 1) = i.val % (q + 1)
          rw [hmod, Nat.mod_eq_of_lt h1.1]
        have := (Nat.modEq_iff_dvd' (by omega : i.val ≤ i.val + 2)).mp hme.symm
        simpa using this
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    · simp only [decide_eq_true_eq] at hij
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), decide_eq_false_iff_not]
      rw [Nat.mod_eq_of_lt (by omega : 2 < q + 1)]; omega
    · simp only [decide_eq_true_eq] at hij
      rw [ite_eq_right (by omega), ite_eq_left (by omega), decide_eq_false_iff_not]
      rw [Nat.mod_eq_of_lt (by omega : 2 < q + 1)] at hij; omega
    · simp only [decide_eq_true_eq] at hij
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), decide_eq_false_iff_not]; omega

/-- **Sharpness of `T^*_{g, r}` (`Carbon #1` Prop 2.3(3)):**
    For every `q ≥ 2` and `r ≥ 0`, `sharpTrapDigraph q r hq` is strongly connected, `QFree(q)`,
    and attains exact internal-arc excess `2 * (e(T^*_{g, r}) - (q + 1 + r)) = r * (r + 3)`
    (matching `M_T = 0, 2, 5` at `r = 0, 1, 2`). -/
theorem sharpTrapDigraph_strong_qfree_and_exact_excess (q r : ℕ) (hq : 2 ≤ q) :
    let T := sharpTrapDigraph q r hq
    DATGStrong T ∧ ¬T.hasDirectedCycleLe q ∧
    2 * (totalArcCount T - (q + 1 + r)) = r * (r + 3) := by
  intro T
  have h2lt : 2 < q + 1 := by omega
  have h2mod : 2 % (q + 1) = 2 := Nat.mod_eq_of_lt h2lt
  have hC_step : ∀ i : ℕ, (hi : i < q + 1) →
      T.adj ⟨i, by omega⟩ ⟨(i + 1) % (q + 1), by have := Nat.mod_lt (i + 1) (by omega : 0 < q + 1); omega⟩ = true := by
    intro i hi
    dsimp [T, sharpTrapDigraph]
    have hlt := Nat.mod_lt (i + 1) (by omega : 0 < q + 1)
    rw [ite_eq_left ⟨hi, hlt⟩]; simp
  have hC_walk : ∀ (a b : ℕ) (ha : a < q + 1) (hb : b < q + 1),
      T.hasWalk ((b + (q + 1) - a) % (q + 1)) ⟨a, by omega⟩ ⟨b, by omega⟩ := by
    have hstep : ∀ d a : ℕ, (ha : a < q + 1) →
        T.hasWalk d ⟨a, by omega⟩ ⟨(a + d) % (q + 1), by have := Nat.mod_lt (a + d) (by omega : 0 < q + 1); omega⟩ := by
      intro d
      induction d with
      | zero => intro a ha; simp [Nat.mod_eq_of_lt ha]; rfl
      | succ d ih =>
        intro a ha
        have hlt := Nat.mod_lt (a + d) (by omega : 0 < q + 1)
        have hadj := hC_step ((a + d) % (q + 1)) hlt
        have heq : ((a + d) % (q + 1) + 1) % (q + 1) = (a + (d + 1)) % (q + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hsnoc := hasWalk_snoc (ih a ha) hadj
        simpa [heq] using hsnoc
    intro a b ha hb
    have h := hstep ((b + (q + 1) - a) % (q + 1)) a ha
    have heq : (a + (b + (q + 1) - a) % (q + 1)) % (q + 1) = b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a + (b + (q + 1) - a) = b + (q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    simpa [heq] using h
  -- 1. Strong connectivity
  have hstrong : DATGStrong T := by
    intro u v
    have hu_to_2 : ∃ k, T.hasWalk k u ⟨2, by omega⟩ := by
      by_cases hu : u.val < q + 1
      · exact ⟨_, by simpa using hC_walk u.val 2 hu h2lt⟩
      · refine ⟨1, ⟨⟨2, by omega⟩, ?_, rfl⟩⟩
        dsimp [T, sharpTrapDigraph]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, h2lt⟩, h2mod]; simp
    have h0_to_v : ∃ k, T.hasWalk k ⟨0, by omega⟩ v := by
      by_cases hv : v.val < q + 1
      · exact ⟨_, by simpa using hC_walk 0 v.val (by omega) hv⟩
      · refine ⟨1, ⟨v, ?_, rfl⟩⟩
        unfold T sharpTrapDigraph
        dsimp only
        split_ifs with h1 h2
        · exact absurd h1.2 hv
        · simp
        · exfalso; exact h2 ⟨Nat.succ_pos q, by omega⟩
        · exfalso; exact h2 ⟨Nat.succ_pos q, by omega⟩
    obtain ⟨k1, hw1⟩ := hu_to_2
    obtain ⟨k2, hw2⟩ := h0_to_v
    exact ⟨k1 + ((0 + (q + 1) - 2) % (q + 1)) + k2,
      T.hasWalk_trans (T.hasWalk_trans hw1 (hC_walk 2 0 h2lt (by omega))) hw2⟩
  -- 2. `QFree(q)` via cyclic phase `φ : Fin (q + 1 + r) → ℕ`:
  --    `φ(i) = i` on `C_{q+1}` and `φ(u) = 1` on `K_r^trans`; every arc advances `φ` by `0` (only inside `K_r^trans`
  --    with strictly increasing vertex index, or `1 → u`) or `+1 mod (q+1)` (`0 → u`, `u → 2`, `i → i+1`)!
  --    Wait: even simpler — every arc `x → y` has `φ(y) = φ(x)` (with `x.val < y.val`) OR `φ(y) = (φ(x) + 1) % (q + 1)`!
  --    CHECK:
  --    - `i → i+1` (`i < q+1`): `φ` advances `+1 mod (q+1)`.
  --    - `0 → u`: `φ(0) = 0`, `φ(u) = 1 = (0 + 1) % (q+1)`!
  --    - `1 → u`: `φ(1) = 1`, `φ(u) = 1`, and `1 < q + 1 ≤ u.val`!
  --    - `u → v` (`u, v ≥ q+1`, `u < v`): `φ(u) = φ(v) = 1`, and `u.val < v.val`!
  --    - `u → 2`: `φ(u) = 1`, `φ(2) = 2 = (1 + 1) % (q+1)`!
  --    OH! Every arc EITHER increases `x.val` while keeping `φ = 1`, OR increases `φ` by `+1 mod (q + 1)`!
  --    So ANY positive closed walk of length `k`:
  --    - Cannot have `0` advances of `φ` (else `x.val` strictly increases `k ≥ 1` times, never returning!).
  --    - Its number of `+1 mod (q + 1)` advances is a POSITIVE multiple of `q + 1` (since `φ` returns to start mod `q + 1`),
  --      hence `≥ q + 1`, so `k ≥ q + 1`!!
  have hfree : ¬T.hasDirectedCycleLe q := by
    let φ : Fin (q + 1 + r) → ℕ := fun x => if x.val < q + 1 then x.val else 1
    have hstep_φ : ∀ x y : Fin (q + 1 + r), T.adj x y = true →
        (φ y = φ x ∧ x.val < y.val) ∨ φ y = (φ x + 1) % (q + 1) := by
      intro x y hxy
      dsimp [T, sharpTrapDigraph] at hxy
      split_ifs at hxy with h1 h2 h3
      · simp only [decide_eq_true_eq] at hxy
        right; dsimp [φ]; rw [ite_eq_left h1.1, ite_eq_left h1.2]; exact hxy
      · simp only [decide_eq_true_eq] at hxy
        rcases hxy with h0 | h1'
        · right; dsimp [φ]; rw [ite_eq_left h2.1, ite_eq_right (by omega), h0]; simp [Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
        · left; dsimp [φ]; rw [ite_eq_left h2.1, ite_eq_right (by omega), h1']; exact ⟨rfl, by omega⟩
      · simp only [decide_eq_true_eq] at hxy
        right; dsimp [φ]
        rw [ite_eq_left h3.2, ite_eq_right (by omega : ¬x.val < q + 1), hxy, h2mod]
      · simp only [decide_eq_true_eq] at hxy
        left; dsimp [φ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, hxy⟩
    -- Track total number of phase advances `m` along any walk of length `k`
    have hwalk_φ : ∀ (k : ℕ) (x y : Fin (q + 1 + r)), T.hasWalk k x y →
        ∃ m : ℕ, m ≤ k ∧ φ y = (φ x + m) % (q + 1) ∧ (m = 0 → k = 0 ∨ x.val < y.val) := by
      intro k
      induction k with
      | zero =>
        intro x y h; subst h
        have hlt : φ x < q + 1 := by dsimp [φ]; split_ifs <;> omega
        exact ⟨0, le_rfl, by rw [add_zero, Nat.mod_eq_of_lt hlt], fun _ => Or.inl rfl⟩
      | succ k ih =>
        intro x y ⟨z, hxz, hzy⟩
        obtain ⟨m, hmk, hφz, h0z⟩ := ih z y hzy
        rcases hstep_φ x z hxz with ⟨hφ_eq, hlt_xz⟩ | hφ_adv
        · refine ⟨m, by omega, by rw [hφz, hφ_eq], ?_⟩
          intro hm0
          rcases h0z hm0 with hk0 | hlt_zy
          · right; subst hk0; exact (show z = y from hzy) ▸ hlt_xz
          · right; exact lt_trans hlt_xz hlt_zy
        · refine ⟨m + 1, by omega, ?_, fun h => absurd h (Nat.succ_ne_zero m)⟩
          rw [hφz, hφ_adv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; ring
    rintro ⟨k, hk1, hkq, v, hv⟩
    obtain ⟨m, hmk, hφv, h0v⟩ := hwalk_φ k v v hv
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rcases h0v hm0 with hk0 | hlt
      · omega
      · exact lt_irrefl _ hlt
    have hlt_φ : φ v < q + 1 := by dsimp [φ]; split_ifs <;> omega
    have hdvd : (q + 1) ∣ m := by
      have hme : φ v + m ≡ φ v [MOD q + 1] := by
        change (φ v + m) % (q + 1) = φ v % (q + 1)
        rw [← hφv, Nat.mod_eq_of_lt hlt_φ]
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hme.symm
      simpa using this
    have hge := Nat.le_of_dvd (by omega) hdvd
    omega
  -- 3. Exact arc count: `e(T) = (q + 1) + 3 * r + r * (r - 1) / 2`
  have hdeg_eval : ∀ x : Fin (q + 1 + r),
      T.outDeg x =
        if x.val = 0 ∨ x.val = 1 then 1 + r
        else if x.val < q + 1 then 1
        else 1 + (q + 1 + r - 1 - x.val) := by
    intro x
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
    by_cases hx01 : x.val = 0 ∨ x.val = 1
    · rw [ite_eq_left hx01]
      let nxt : Fin (q + 1 + r) := ⟨x.val + 1, by omega⟩
      let tailSet : Finset (Fin (q + 1 + r)) := Finset.univ.filter fun y => q + 1 ≤ y.val
      have heq : (Finset.univ.filter fun y : Fin (q + 1 + r) => T.adj x y = true) = insert nxt tailSet := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, tailSet, T, sharpTrapDigraph]
        by_cases hy : y.val < q + 1
        · rw [ite_eq_left ⟨by omega, hy⟩, decide_eq_true_eq, Nat.mod_eq_of_lt (by omega : x.val + 1 < q + 1)]
          constructor
          · intro h; left; exact Fin.ext h
          · rintro (rfl | hge)
            · rfl
            · omega
        · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, decide_eq_true_eq]
          constructor
          · intro _; right; omega
          · intro _; exact hx01
      have hnxt_not : nxt ∉ tailSet := by simp [tailSet, nxt]; omega
      have htail_card : tailSet.card = r := by
        trans (Finset.univ : Finset (Fin r)).card
        swap
        · simp
        refine Finset.card_bij
          (fun (y : Fin (q + 1 + r)) (hy : y ∈ tailSet) =>
            (⟨y.val - (q + 1), by have := (Finset.mem_filter.mp hy).2; omega⟩ : Fin r))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro y1 hy1 y2 hy2 h
          have h1 := (Finset.mem_filter.mp hy1).2; have h2 := (Finset.mem_filter.mp hy2).2
          have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
        · intro k _
          exact ⟨⟨q + 1 + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
      rw [heq, Finset.card_insert_of_notMem hnxt_not, htail_card]; omega
    · rw [ite_eq_right hx01]
      by_cases hx : x.val < q + 1
      · rw [ite_eq_left hx]
        let nxt : Fin (q + 1 + r) := ⟨(x.val + 1) % (q + 1), by have := Nat.mod_lt (x.val + 1) (by omega : 0 < q + 1); omega⟩
        have heq : (Finset.univ.filter fun y : Fin (q + 1 + r) => T.adj x y = true) = {nxt} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, T, sharpTrapDigraph]
          by_cases hy : y.val < q + 1
          · rw [ite_eq_left ⟨hx, hy⟩, decide_eq_true_eq]
            exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
          · rw [ite_eq_right (by omega), ite_eq_left ⟨hx, by omega⟩, decide_eq_true_eq]
            constructor
            · intro h; exact absurd h hx01
            · intro h; have := congrArg Fin.val h; dsimp [nxt] at this
              have := Nat.mod_lt (x.val + 1) (by omega : 0 < q + 1); omega
        rw [heq, Finset.card_singleton]
      · rw [ite_eq_right hx]
        let v2 : Fin (q + 1 + r) := ⟨2, by omega⟩
        let gtSet : Finset (Fin (q + 1 + r)) := Finset.univ.filter fun y => x.val < y.val
        have heq : (Finset.univ.filter fun y : Fin (q + 1 + r) => T.adj x y = true) = insert v2 gtSet := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, gtSet, T, sharpTrapDigraph]
          by_cases hy : y.val < q + 1
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, hy⟩, decide_eq_true_eq, h2mod]
            constructor
            · intro h; left; exact Fin.ext h
            · rintro (rfl | hlt)
              · rfl
              · omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), decide_eq_true_eq]
            constructor
            · intro h; right; exact h
            · rintro (rfl | hlt)
              · dsimp [v2] at hy; omega
              · exact hlt
        have hv2_not : v2 ∉ gtSet := by
          simp only [gtSet, v2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hgt_card : gtSet.card = q + 1 + r - 1 - x.val := by
          trans (Finset.univ : Finset (Fin (q + 1 + r - 1 - x.val))).card
          swap
          · simp
          refine Finset.card_bij
            (fun (y : Fin (q + 1 + r)) (hy : y ∈ gtSet) =>
              (⟨y.val - x.val - 1, by have := (Finset.mem_filter.mp hy).2; omega⟩ : Fin (q + 1 + r - 1 - x.val)))
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro y1 hy1 y2 hy2 h
            have h1 := (Finset.mem_filter.mp hy1).2; have h2 := (Finset.mem_filter.mp hy2).2
            have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
          · intro k _
            exact ⟨⟨x.val + 1 + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp; omega)⟩
        rw [heq, Finset.card_insert_of_notMem hv2_not, hgt_card]; omega
  have hsum_arcs : 2 * totalArcCount T = 2 * (q + 1 + r) + r * (r + 3) := by
    unfold totalArcCount
    simp_rw [hdeg_eval]
    -- Split sum over `Fin (q + 1 + r)` via `Fin.sum_univ_add`
    rw [Fin.sum_univ_add (a := q + 1) (b := r)]
    have hleft : (∑ x : Fin (q + 1),
        if (Fin.castAdd r x).val = 0 ∨ (Fin.castAdd r x).val = 1 then 1 + r
        else if (Fin.castAdd r x).val < q + 1 then 1
        else 1 + (q + 1 + r - 1 - (Fin.castAdd r x).val)) = q + 1 + 2 * r := by
      have hterm : ∀ x : Fin (q + 1),
          (if (Fin.castAdd r x).val = 0 ∨ (Fin.castAdd r x).val = 1 then 1 + r
           else if (Fin.castAdd r x).val < q + 1 then 1
           else 1 + (q + 1 + r - 1 - (Fin.castAdd r x).val)) =
          1 + (if x.val = 0 ∨ x.val = 1 then r else 0) := fun x => by
        simp only [Fin.val_castAdd]
        split_ifs with h01 hlt <;> omega
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ _x : Fin (q + 1), (1 : ℕ)) = q + 1 := by simp
      have h2 : (∑ x : Fin (q + 1), if x.val = 0 ∨ x.val = 1 then r else 0) = 2 * r := by
        have hflt : (Finset.univ.filter fun x : Fin (q + 1) => x.val = 0 ∨ x.val = 1) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        rw [← Finset.sum_filter, hflt, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
        omega
      rw [h1, h2]
    have hright : 2 * (∑ x : Fin r,
        if (Fin.natAdd (q + 1) x).val = 0 ∨ (Fin.natAdd (q + 1) x).val = 1 then 1 + r
        else if (Fin.natAdd (q + 1) x).val < q + 1 then 1
        else 1 + (q + 1 + r - 1 - (Fin.natAdd (q + 1) x).val)) = 2 * r + r * (r - 1) := by
      have hterm : ∀ x : Fin r,
          (if (Fin.natAdd (q + 1) x).val = 0 ∨ (Fin.natAdd (q + 1) x).val = 1 then 1 + r
           else if (Fin.natAdd (q + 1) x).val < q + 1 then 1
           else 1 + (q + 1 + r - 1 - (Fin.natAdd (q + 1) x).val)) =
          1 + (r - 1 - x.val) := fun x => by
        simp only [Fin.val_natAdd]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ _x : Fin r, (1 : ℕ)) = r := by simp
      have h2 : 2 * (∑ x : Fin r, (r - 1 - x.val)) = r * (r - 1) := by
        have hsym : ∑ x : Fin r, (r - 1 - x.val) = ∑ x : Fin r, x.val := by
          refine Finset.sum_equiv (Equiv.ofBijective (fun x : Fin r => (⟨r - 1 - x.val, by omega⟩ : Fin r))
            ⟨fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
             fun y => ⟨⟨r - 1 - y.val, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩) (fun _ => by simp) (fun _ _ => rfl)
        rw [hsym]
        have hsum_id : ∀ k : ℕ, 2 * ∑ x : Fin k, x.val = k * (k - 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, mul_add, ih]
            cases k with
            | zero => simp
            | succ k' => simp only [Nat.add_sub_cancel]; ring
        exact hsum_id r
      rw [h1, mul_add, h2]
    have hmul := Nat.mul_add 2
      (∑ x : Fin (q + 1),
        if (Fin.castAdd r x).val = 0 ∨ (Fin.castAdd r x).val = 1 then 1 + r
        else if (Fin.castAdd r x).val < q + 1 then 1
        else 1 + (q + 1 + r - 1 - (Fin.castAdd r x).val))
      (∑ x : Fin r,
        if (Fin.natAdd (q + 1) x).val = 0 ∨ (Fin.natAdd (q + 1) x).val = 1 then 1 + r
        else if (Fin.natAdd (q + 1) x).val < q + 1 then 1
        else 1 + (q + 1 + r - 1 - (Fin.natAdd (q + 1) x).val))
    rw [hmul, hleft, hright]
    cases r with
    | zero => simp
    | succ r' => simp only [Nat.add_sub_cancel]; ring
  exact ⟨hstrong, hfree, by omega⟩

end DATG.Capstone
