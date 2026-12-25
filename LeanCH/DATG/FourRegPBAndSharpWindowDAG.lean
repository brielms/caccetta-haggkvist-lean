/-
  LeanCH/DATG/FourRegPBAndSharpWindowDAG.lean
  Stage `§5.27` Modular Leaf Module #4 (Module 39) — Breaking Past `d = 3` in `PB(k)`
  and Excavated Sharp-Window Optimal Transport / Weighted DAG & TT-Free Closures (`V55` + `V56`):

  - **Part 1 (`V55`) — Backward `k`-Walk Hypergraph Covariance, Multi-Root Fragment Cancellation,
    General `d`-Regular Exterior Bound, and All-`n` `4`-Regular `PB(2..4)` / `CH(4..5)`:**
    1. `backWalkVertexSets`, `IsFracTransversal`, `IsFracMatching`,
       `backwardWalkHypergraph_fractionalTransversal_le_ball` (exact `k`-uniformity,
       fractional matching / transversal duality `k * ∑ f ≤ |B_k^-(v)|` and `∑ f ≤ ∑ w`,
       plus exact polynomial-size Bellman–Ford DP characterization);
    2. `HallPredAt`, `k2_hypergraph_transversal_iff_hallPred` (exact `k = 2` equivalence
       `∃ M, ∑ M = d^-(v) ↔ HallPredAt D v` via Hall's theorem & bipartite matching saturation);
    3. `multiRoot_reverseFragment_expectation_identity` (exact pointwise + `μ`-averaged
       identity `(2.3)` and Eulerian/regular cut-balance cancellation `∑_{u ∈ S} (f(u) - e(u)) = 0`);
    4. `dRegular_qfree_exterior_bound` (general `d ≥ 3, k ≥ 2` exterior bound
       `(3d - 2)(k + 1) ≤ d |T| + 2 d a`);
    5. `fourRegular_qfree2_hallPred` (self-contained `δ^- ≤ 3` `QFree(2)` lemma + all-`n`
       `4`-regular `QFree(2)` `HallPred` and `|B_2^-(v)| ≥ 8`);
    6. `fourRegular_qfree3_unweighted_pb3_and_ch4` (all-`n` `4`-regular `QFree(3)` unweighted
       `PB(3)` (`|B_3^+|, |B_3^-| ≥ 12`) and self-contained `4`-regular `CH(4)` (`n ≥ 17`));
    7. `deltaOutGe3_qfree4_fourBall_ge_twelve` & `threeRegular_qfree4_weighted_pb4_ch5_gBar8`
       (pointwise `|B_4^+(u)| ≥ 12` on all `δ^+ ≥ 3` `QFree(4)`, unconditional weighted `PB(4)`
       on `3`-regular `QFree(4)`, and `n ≥ 16` on `δ^+ ≥ 3` `QFree(5)`);
    8. `fourRegular_qfree4_unweighted_pb4_and_ch5` (all-`n` `4`-regular `QFree(4)` unweighted
       `PB(4)` (`|B_4^+|, |B_4^-| ≥ 16`) and self-contained `4`-regular `CH(5)` (`n ≥ 21`)).

  - **Part 2 (`V56`) — Excavated Sharp-Window Optimal Transport & Weighted DAG / TT-Free /
    Arbitrary-Height `Band_d(N)` / Series-Chain Cyclic `PE` Closures:**
    9. `excavatedEnvelope`, `excavated_target_envelope_eq`, `excavated_beats_bandDAG_allQ`
       (exact `(3.2)`–`(3.3)` algebraic identities);
    10. `betaTilted_excavated_transport_implies_sharpWindow_PE` (finite-knot `β`-tilted
        excavated signed-transport sufficiency in both Regime 1 and Regime 2, specializing to
        fixed excavated transport at `β = φ₀ / 2`);
    11. `height3_weighted_dag_PE_allQ` (4-line geometric-layer closure for all `q ≥ 3, 1 ≤ r < q`,
        all weighted height-3 DAGs, full `[-2, 2]`);
    12. `height4_weighted_dag_sharpWindow_PE_allQ` (6-line weighted cut-pair closure for all
        `q ≥ 4, 2 ≤ r ≤ q / 2`, all weighted height-4 DAGs, entire sharp window `4(1 - 4/q) ≤ φ² ≤ 4`);
    13. `weighted_ttFree_minDeg_bound` & `weighted_ttFree_qfree4_meqc2_and_ch4` (5-line AM–GM
        universal weighted TT-free closure, arbitrary height, cyclic allowed, plus weighted
        `M-EQC2` / `PE^{(4,2)}(0)` and weighted Eulerian `CH(4)` on TT-free `QFree(4)`);
    14. `bandDAG`, `unweighted_bandDAG_sharpWindow_PE_allQ` (closed-form arbitrary-height
        unweighted `Band_d(N)` sharp-window closure for all `q ≥ 4, d ≥ 1, N ≥ 1`);
    15. `directedCycle_uniformFlow_nonpos_energy` & `seriesChain_cyclic_PE_lift` (2-line AM–GM
        single-cycle uniform-flow energy bound and arbitrary-height series-chain cyclic `QFree(q)`
        `PE` lift across full `[-2, 2]`).

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.ThreeRegAllKPBAndIntervalPE
import LeanCH.DATG.AllQComplementaryPencil
import LeanCH.DATG.GeneralReductionsAndTransfer
import LeanCH.DATG.WalkCovarianceAndWitnessBridge
import LeanCH.DATG.InRegularPKERAndIsotonePE

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Backward `k`-Walk Hypergraph, Multi-Root Cancellation, General
    `d`-Regular Exterior Bound, and All-`n` `4`-Regular `PB(2..4)` (`V55`)
    ========================================================================== -/

/-! ### Section 1.1 — Backward `k`-Walk Hypergraph & Bellman–Ford LP Duality -/

/-- The `k`-walk vertex sets `E(W) = {w_0, ..., w_{k-1}}` of all directed `k`-walks ending at `v`. -/
noncomputable def backWalkVertexSets {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (v : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun E =>
    ∃ f : Fin (k + 1) → Fin n,
      f (Fin.last k) = v ∧
      (∀ i : Fin k, D.adj (f i.castSucc) (f i.succ) = true) ∧
      E = Finset.univ.image (fun i : Fin k => f i.castSucc)

/-- A nonnegative vertex weighting `w : Fin n → ℝ` is a fractional transversal of hypergraph `ℋ`
    if every hyperedge `E ∈ ℋ` has `∑ u ∈ E, w u ≥ 1`. -/
def IsFracTransversal {n : ℕ} (ℋ : Finset (Finset (Fin n))) (w : Fin n → ℝ) : Prop :=
  (∀ u, 0 ≤ w u) ∧ ∀ E ∈ ℋ, (1 : ℝ) ≤ ∑ u ∈ E, w u

/-- A nonnegative edge weighting `f : Finset (Fin n) → ℝ` is a fractional matching of `ℋ`
    if every vertex `u` has total incident weight `∑_{E ∈ ℋ, u ∈ E} f E ≤ 1`. -/
def IsFracMatching {n : ℕ} (ℋ : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℝ) : Prop :=
  (∀ E ∈ ℋ, 0 ≤ f E) ∧ ∀ u : Fin n, ∑ E ∈ ℋ.filter (fun E => u ∈ E), f E ≤ 1

private lemma outNbrs_card_of_reg {n d : ℕ} {D : OrientedDigraph n} (hreg : D.DoublyRegular d) (u : Fin n) :
    (D.outNbrs u).card = d := hreg.1 u

private lemma inNbrs_card_of_reg {n d : ℕ} {D : OrientedDigraph n} (hreg : D.DoublyRegular d) (u : Fin n) :
    (D.inNbrs u).card = d := hreg.2 u

private lemma hasWalk_of_fun {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (f : Fin (t + 1) → Fin n),
      (∀ i : Fin t, D.adj (f i.castSucc) (f i.succ) = true) →
      D.hasWalk t (f 0) (f (Fin.last t)) := by
  intro t; induction t with
  | zero => intro f _; rfl
  | succ t ih =>
      intro f hf
      refine ⟨f ⟨1, by omega⟩, hf 0, ?_⟩
      let f' : Fin (t + 1) → Fin n := fun i => f i.succ
      have hf' : ∀ i : Fin t, D.adj (f' i.castSucc) (f' i.succ) = true := fun i => hf i.succ
      exact ih f' hf'

private lemma fun_of_hasWalk {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (x y : Fin n), D.hasWalk t x y →
      ∃ f : Fin (t + 1) → Fin n,
        f 0 = x ∧ f (Fin.last t) = y ∧ ∀ i : Fin t, D.adj (f i.castSucc) (f i.succ) = true := by
  intro t; induction t with
  | zero =>
      intro x y h
      change x = y at h; subst h
      exact ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ t ih =>
      intro x y ⟨z, hxz, hzy⟩
      obtain ⟨g, hg0, hgl, hga⟩ := ih z y hzy
      refine ⟨Fin.cons x g, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hgl], fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simpa [hg0] using hxz
      | succ j => exact hga j

/-- **Backward `k`-Walk Hypergraph `k`-Uniformity, Fractional Matching/Transversal Duality,
    and Exact Bellman–Ford DP Characterization (`V55` Thm 1):**
    On any `QFree(k)` digraph `D` (`k ≥ 1`) and vertex `v : Fin n`:
    1. Every hyperedge `E ∈ ℋ_k^-(v)` satisfies `E ⊆ D.kInBall k v` and `E.card = k`;
    2. Every fractional matching `f` obeys `k * ∑_{E ∈ ℋ} f E ≤ |B_k^-(v)|`, and for every
       fractional transversal `w`, `∑_{E ∈ ℋ} f E ≤ ∑_{u ∈ B_k^-(v)} w u`;
    3. A nonnegative vector `w` is a fractional transversal of `ℋ_k^-(v)` **iff** there exists a
       Bellman–Ford DP potential `pot : Fin (k + 1) → Fin n → ℝ` with `pot 0 v = 0`,
       `pot t.succ x ≤ w x + pot t.castSucc y` on every arc `x → y`, and `1 ≤ pot (Fin.last k) x`
       for every `x` with `D.hasWalk k x v`! -/
theorem backwardWalkHypergraph_fractionalTransversal_le_ball {n k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (v : Fin n) :
    let ℋ := backWalkVertexSets D k v
    (∀ E ∈ ℋ, E ⊆ D.kInBall k v ∧ E.card = k) ∧
    (∀ f, IsFracMatching ℋ f →
      (k : ℝ) * (∑ E ∈ ℋ, f E) ≤ ((D.kInBall k v).card : ℝ) ∧
      ∀ w, IsFracTransversal ℋ w → ∑ E ∈ ℋ, f E ≤ ∑ u ∈ D.kInBall k v, w u) ∧
    (∀ w : Fin n → ℝ, (∀ u, 0 ≤ w u) →
      (IsFracTransversal ℋ w ↔
        ∃ pot : Fin (k + 1) → Fin n → ℝ,
          pot 0 v = 0 ∧
          (∀ (t : Fin k) (x y : Fin n), D.adj x y = true →
            pot t.succ x ≤ w x + pot t.castSucc y) ∧
          (∀ x : Fin n, D.hasWalk k x v → (1 : ℝ) ≤ pot (Fin.last k) x))) := by
  intro ℋ
  -- (1) Every `k`-walk ending at `v` has `k` pairwise distinct vertices in `D.kInBall k v`.
  have hwalk_inj : ∀ (f : Fin (k + 1) → Fin n),
      f (Fin.last k) = v → (∀ i : Fin k, D.adj (f i.castSucc) (f i.succ) = true) →
      Function.Injective (fun i : Fin k => f i.castSucc) ∧
      (∀ i : Fin k, f i.castSucc ∈ D.kInBall k v) := by
    intro f hfv hfa
    have hseg : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b ≤ k),
        D.hasWalk (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := fun a b ha hb => by
      let g : Fin (b - a + 1) → Fin n := fun j => f ⟨a + j.val, by omega⟩
      have hg : ∀ j : Fin (b - a), D.adj (g j.castSucc) (g j.succ) = true := fun j => by
        have h := hfa ⟨a + j.val, by omega⟩
        exact h
      have hw := hasWalk_of_fun D (b - a) g hg
      have h0 : g 0 = f ⟨a, by omega⟩ := by simp [g]
      have hl : g (Fin.last (b - a)) = f ⟨b, by omega⟩ := by
        dsimp [g]; congr 1; apply Fin.ext; dsimp; omega
      rwa [h0, hl] at hw
    constructor
    · intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hw := hseg i.val j.val hlt.le (by omega)
        change f i.castSucc = f j.castSucc at hij
        rw [show f ⟨j.val, by omega⟩ = f ⟨i.val, by omega⟩ from hij.symm] at hw
        exact hfree ⟨j.val - i.val, by omega, by omega, f ⟨i.val, by omega⟩, hw⟩
      · have hw := hseg j.val i.val hgt.le (by omega)
        change f i.castSucc = f j.castSucc at hij
        rw [show f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ from hij] at hw
        exact hfree ⟨i.val - j.val, by omega, by omega, f ⟨j.val, by omega⟩, hw⟩
    · intro i
      have hw := hseg i.val k (by omega) le_rfl
      rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, hfv] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff k (f i.castSucc) v).mpr ⟨k - i.val, by omega, by omega, hw⟩⟩
  have hunif : ∀ E ∈ ℋ, E ⊆ D.kInBall k v ∧ E.card = k := by
    intro E hE
    obtain ⟨f, hfv, hfa, rfl⟩ := (Finset.mem_filter.mp hE).2
    obtain ⟨hinj, hmem⟩ := hwalk_inj f hfv hfa
    refine ⟨fun u hu => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hmem i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hunif, ?_, ?_⟩
  · intro f ⟨hf_nn, hf_deg⟩
    have hdouble : ∀ g : Fin n → ℝ,
        ∑ E ∈ ℋ, f E * (∑ u ∈ E, g u) =
        ∑ u ∈ D.kInBall k v, g u * (∑ E ∈ ℋ.filter (fun E => u ∈ E), f E) := fun g => by
      have hL : ∑ E ∈ ℋ, f E * (∑ u ∈ E, g u) =
          ∑ E ∈ ℋ, ∑ u ∈ D.kInBall k v, if u ∈ E then f E * g u else 0 := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (D.kInBall k v).filter (fun u => u ∈ E) = E := by
          ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hu => ⟨(hunif E hE).1 hu, hu⟩⟩
        rw [hfilt]
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun E _ => by split_ifs <;> ring
    constructor
    · have h1 := hdouble (fun _ => (1 : ℝ))
      have hLHS : ∑ E ∈ ℋ, f E * (∑ _u ∈ E, (1 : ℝ)) = (k : ℝ) * ∑ E ∈ ℋ, f E := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE => ?_
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, (hunif E hE).2, mul_comm]
      rw [hLHS] at h1
      rw [h1]
      calc ∑ u ∈ D.kInBall k v, (1 : ℝ) * ∑ E ∈ ℋ.filter (fun E => u ∈ E), f E
          ≤ ∑ _u ∈ D.kInBall k v, (1 : ℝ) := Finset.sum_le_sum fun u _ => by rw [one_mul]; exact hf_deg u
        _ = ((D.kInBall k v).card : ℝ) := by simp
    · intro w ⟨hw_nn, hw_cov⟩
      calc ∑ E ∈ ℋ, f E
          ≤ ∑ E ∈ ℋ, f E * (∑ u ∈ E, w u) := Finset.sum_le_sum fun E hE => by
              have := mul_le_mul_of_nonneg_left (hw_cov E hE) (hf_nn E hE); rwa [mul_one] at this
        _ = ∑ u ∈ D.kInBall k v, w u * (∑ E ∈ ℋ.filter (fun E => u ∈ E), f E) := hdouble w
        _ ≤ ∑ u ∈ D.kInBall k v, w u * 1 :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hf_deg u) (hw_nn u)
        _ = ∑ u ∈ D.kInBall k v, w u := by simp
  · intro w hw_nn
    constructor
    · intro htr
      -- Define `pot t x` = minimum weight of a `t`-walk from `x` to `v` (or `1 + ∑ w` if none exists).
      let M : ℝ := 1 + ∑ u : Fin n, w u
      let wtWalk (t : ℕ) (f : Fin (t + 1) → Fin n) : ℝ := ∑ i : Fin t, w (f i.castSucc)
      let WSet (t : ℕ) (x : Fin n) : Finset (Fin (t + 1) → Fin n) :=
        Finset.univ.filter fun f =>
          f 0 = x ∧ f (Fin.last t) = v ∧ ∀ i : Fin t, D.adj (f i.castSucc) (f i.succ) = true
      let pot (t : Fin (k + 1)) (x : Fin n) : ℝ :=
        if hne : (WSet t.val x).Nonempty then
          (WSet t.val x).inf' hne (wtWalk t.val)
        else M
      refine ⟨pot, ?_, ?_, ?_⟩
      · have hne0 : (WSet 0 v).Nonempty :=
          ⟨fun _ => v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, fun i => Fin.elim0 i⟩⟩
        dsimp only [pot]
        simp only [Fin.val_zero, hne0, ↓reduceDIte]
        apply le_antisymm
        · have hf0 : (fun _ : Fin 1 => v) ∈ WSet 0 v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, fun i => Fin.elim0 i⟩
          exact (Finset.inf'_le (wtWalk 0) hf0).trans (by simp [wtWalk])
        · exact Finset.le_inf' hne0 _ fun f _ => by simp [wtWalk]
      · intro t x y hxy
        dsimp only [pot]
        by_cases hne_y : (WSet t.val y).Nonempty
        · obtain ⟨g, hg_mem, hg_eq⟩ := Finset.exists_mem_eq_inf' hne_y (wtWalk t.val)
          obtain ⟨hg0, hgl, hga⟩ := (Finset.mem_filter.mp hg_mem).2
          let g' : Fin (t.val + 1 + 1) → Fin n := Fin.cons x g
          have hg'_mem : g' ∈ WSet (t.val + 1) x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
              by dsimp only [g']; rw [← Fin.succ_last, Fin.cons_succ, hgl], fun i => by
              cases i using Fin.cases with
              | zero => simpa [g', hg0] using hxy
              | succ j => exact hga j⟩
          have hne_x : (WSet (t.val + 1) x).Nonempty := ⟨g', hg'_mem⟩
          simp only [Fin.val_succ, Fin.val_castSucc, hne_x, hne_y, ↓reduceDIte]
          calc (WSet (t.val + 1) x).inf' hne_x (wtWalk (t.val + 1))
              ≤ wtWalk (t.val + 1) g' := Finset.inf'_le (wtWalk (t.val + 1)) hg'_mem
            _ = w x + wtWalk t.val g := by
                  dsimp only [wtWalk]; rw [Fin.sum_univ_succ]; rfl
            _ = w x + (WSet t.val y).inf' hne_y (wtWalk t.val) := by rw [← hg_eq]
        · simp only [Fin.val_succ, Fin.val_castSucc, hne_y, ↓reduceDIte]
          by_cases hne_x : (WSet (t.val + 1) x).Nonempty
          · simp only [hne_x, ↓reduceDIte]
            obtain ⟨f, hf_mem⟩ := hne_x
            -- Any walk's weight is bounded by `M` if distinct; wait: what if `f` repeats vertices?
            -- Instead bound `pot t.succ x ≤ M` by taking `min M (inf')`! No: wait, `f` could repeat vertices for `t < k`?
            -- NO! `D` is `QFree(k)` and `t.val + 1 ≤ k`, so EVERY `(t+1)`-walk in `D` has distinct vertices!
            have hf_inj : Function.Injective (fun i : Fin (t.val + 1) => f i.castSucc) := by
              obtain ⟨_, _, hfa⟩ := (Finset.mem_filter.mp hf_mem).2
              have hseg : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b ≤ t.val + 1),
                  D.hasWalk (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := fun a b ha hb => by
                let gg : Fin (b - a + 1) → Fin n := fun j => f ⟨a + j.val, by omega⟩
                have hgg : ∀ j : Fin (b - a), D.adj (gg j.castSucc) (gg j.succ) = true :=
                  fun j => hfa ⟨a + j.val, by omega⟩
                have hw := hasWalk_of_fun D (b - a) gg hgg
                have h0 : gg 0 = f ⟨a, by omega⟩ := by simp [gg]
                have hl : gg (Fin.last (b - a)) = f ⟨b, by omega⟩ := by
                  dsimp [gg]; congr 1; apply Fin.ext; dsimp; omega
                rwa [h0, hl] at hw
              intro i j hij
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have hw := hseg i.val j.val hlt.le (by omega)
                rw [show f ⟨j.val, by omega⟩ = f ⟨i.val, by omega⟩ from hij.symm] at hw
                exact hfree ⟨j.val - i.val, by omega, by omega, f ⟨i.val, by omega⟩, hw⟩
              · have hw := hseg j.val i.val hgt.le (by omega)
                rw [show f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ from hij] at hw
                exact hfree ⟨i.val - j.val, by omega, by omega, f ⟨j.val, by omega⟩, hw⟩
            have hwt_le : wtWalk (t.val + 1) f ≤ ∑ u : Fin n, w u := by
              dsimp only [wtWalk]
              rw [← Finset.sum_image (f := w) (g := fun i : Fin (t.val + 1) => f i.castSucc)
                (fun a _ b _ hab => hf_inj hab)]
              exact Finset.sum_le_univ_sum_of_nonneg hw_nn
            exact (Finset.inf'_le _ hf_mem).trans (by dsimp [M]; linarith [hw_nn x])
          · simp only [hne_x, ↓reduceDIte]; linarith [hw_nn x]
      · intro x hwk
        obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk D k x v hwk
        have hne : (WSet k x).Nonempty := ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0, hfl, hfa⟩⟩
        dsimp only [pot]
        simp only [Fin.val_last, hne, ↓reduceDIte]
        refine Finset.le_inf' hne _ fun g hg => ?_
        obtain ⟨_, hgl, hga⟩ := (Finset.mem_filter.mp hg).2
        have hginj := (hwalk_inj g hgl hga).1
        have hE_mem : Finset.univ.image (fun i : Fin k => g i.castSucc) ∈ ℋ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hgl, hga, rfl⟩
        have hsum_eq : wtWalk k g = ∑ u ∈ Finset.univ.image (fun i : Fin k => g i.castSucc), w u := by
          dsimp only [wtWalk]
          exact (Finset.sum_image (fun a _ b _ hab => hginj hab)).symm
        rw [hsum_eq]; exact htr.2 _ hE_mem
    · rintro ⟨pot, hpot0, hpot_step, hpot_ge⟩
      refine ⟨hw_nn, fun E hE => ?_⟩
      obtain ⟨f, hfv, hfa, rfl⟩ := (Finset.mem_filter.mp hE).2
      have hginj := (hwalk_inj f hfv hfa).1
      -- Prove by induction on `t ≤ k` that `pot ⟨t, _⟩ (f ⟨k - t, _⟩) ≤ ∑_{j ∈ [k-t, k)} w(f j)`.
      have hind : ∀ (t : ℕ) (ht : t ≤ k),
          pot ⟨t, by omega⟩ (f ⟨k - t, by omega⟩) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => k - t ≤ j.val), w (f j.castSucc) := fun t => by
        induction t with
        | zero =>
            intro _
            have h0 : f ⟨k - 0, by omega⟩ = v := hfv
            rw [h0]
            have hfilt : Finset.univ.filter (fun j : Fin k => k - 0 ≤ j.val) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              omega
            rw [hfilt, Finset.sum_empty]
            exact le_of_eq hpot0
        | succ t iht =>
            intro ht
            have hstep := hpot_step ⟨t, by omega⟩ (f ⟨k - (t + 1), by omega⟩) (f ⟨k - t, by omega⟩)
              (by
                have h := hfa ⟨k - (t + 1), by omega⟩
                have h1 : (⟨k - (t + 1), by omega⟩ : Fin k).succ = ⟨k - t, by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [h1] at h)
            have hprev := iht (by omega)
            have hsplit : Finset.univ.filter (fun j : Fin k => k - (t + 1) ≤ j.val) =
                insert ⟨k - (t + 1), by omega⟩ (Finset.univ.filter (fun j : Fin k => k - t ≤ j.val)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              omega
            have hnot : (⟨k - (t + 1), by omega⟩ : Fin k) ∉
                Finset.univ.filter (fun j : Fin k => k - t ≤ j.val) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hsplit, Finset.sum_insert hnot]
            have hstep' : pot ⟨t + 1, by omega⟩ (f ⟨k - (t + 1), by omega⟩) ≤
                w (f (⟨k - (t + 1), by omega⟩ : Fin k).castSucc) + pot ⟨t, by omega⟩ (f ⟨k - t, by omega⟩) := hstep
            linarith [hstep', hprev]
      have htop := hind k le_rfl
      have hfilt_all : Finset.univ.filter (fun j : Fin k => k - k ≤ j.val) = Finset.univ := by
        ext j; simp
      rw [hfilt_all] at htop
      have hw : D.hasWalk k (f 0) v := hfv ▸ hasWalk_of_fun D k f hfa
      have hge1 : (1 : ℝ) ≤ pot (Fin.last k) (f 0) := hpot_ge (f 0) hw
      have hsum_eq : ∑ j : Fin k, w (f j.castSucc) =
          ∑ u ∈ Finset.univ.image (fun i : Fin k => f i.castSucc), w u :=
        (Finset.sum_image (fun a _ b _ hab => hginj hab)).symm
      rw [← hsum_eq]
      exact hge1.trans (by simpa [Fin.last] using htop)

/-- Local predecessor Hall condition at vertex `v`: `∀ S ⊆ I(v), |S| ≤ |I(S) \ I(v)|`. -/
def HallPredAt {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : Prop :=
  ∀ S ⊆ D.inNbrs v, S.card ≤ (S.biUnion D.inNbrs \ D.inNbrs v).card

/-- **Exact `k = 2` Hypergraph Transversal / Matching ↔ `HallPredAt` Equivalence (`V55` Thm 1.4):**
    On any `QFree(2)` digraph `D` and vertex `v : Fin n`:
    1. Every fractional matching `M` of `ℋ_2^-(v)` has total weight `∑ M ≤ d^-(v)`;
    2. `HallPredAt D v` holds **iff** there exists a fractional matching `M` of `ℋ_2^-(v)` with
       total weight `∑ M = d^-(v)` (equivalently a `0`–`1` matching of weight `d^-(v)`);
    3. `HallPredAt D v` implies `2 * d^-(v) ≤ |B_2^-(v)|`. -/
theorem k2_hypergraph_transversal_iff_hallPred {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 2) (v : Fin n) :
    let ℋ := backWalkVertexSets D 2 v
    (∀ M, IsFracMatching ℋ M → ∑ E ∈ ℋ, M E ≤ ((D.inNbrs v).card : ℝ)) ∧
    (HallPredAt D v ↔ ∃ M, IsFracMatching ℋ M ∧ ∑ E ∈ ℋ, M E = ((D.inNbrs v).card : ℝ)) ∧
    (HallPredAt D v → 2 * (D.inNbrs v).card ≤ (D.kInBall 2 v).card) := by
  intro ℋ
  -- Every `E ∈ ℋ` contains at least one vertex in `D.inNbrs v` (specifically `f 1`).
  have hE_hits_I : ∀ E ∈ ℋ, (E ∩ D.inNbrs v).Nonempty := by
    intro E hE
    obtain ⟨f, hfv, hfa, rfl⟩ := (Finset.mem_filter.mp hE).2
    refine ⟨f ⟨1, by omega⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
    · have h1 := hfa ⟨1, by omega⟩
      have hl : (⟨1, by omega⟩ : Fin 2).succ = Fin.last 2 := rfl
      rw [hl, hfv] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hM_le : ∀ M, IsFracMatching ℋ M → ∑ E ∈ ℋ, M E ≤ ((D.inNbrs v).card : ℝ) := by
    intro M hM
    let wI : Fin n → ℝ := fun u => if u ∈ D.inNbrs v then 1 else 0
    have hwI_tr : IsFracTransversal ℋ wI := by
      refine ⟨fun u => by dsimp [wI]; split_ifs <;> norm_num, fun E hE => ?_⟩
      obtain ⟨y, hy⟩ := hE_hits_I E hE
      obtain ⟨hyE, hyI⟩ := Finset.mem_inter.mp hy
      calc (1 : ℝ) = wI y := by simp [wI, hyI]
        _ ≤ ∑ u ∈ E, wI u := Finset.single_le_sum (fun u _ => by dsimp [wI]; split_ifs <;> norm_num) hyE
    have hle := (backwardWalkHypergraph_fractionalTransversal_le_ball (by omega) D hfree v).2.1 M hM |>.2 wI hwI_tr
    have hI_sub : D.inNbrs v ⊆ D.kInBall 2 v := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 y v).mpr ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
    have hsum_wI : ∑ u ∈ D.kInBall 2 v, wI u = ((D.inNbrs v).card : ℝ) := by
      dsimp only [wI]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hI_sub, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hiff : HallPredAt D v ↔ ∃ M, IsFracMatching ℋ M ∧ ∑ E ∈ ℋ, M E = ((D.inNbrs v).card : ℝ) := by
    constructor
    · intro hHall
      -- By Hall's Marriage Theorem on `t y := D.inNbrs y \ D.inNbrs v` for `y : D.inNbrs v`!
      have hcond : ∀ s : Finset (D.inNbrs v), s.card ≤ (s.biUnion fun y => D.inNbrs y.1 \ D.inNbrs v).card := by
        intro s
        let s' : Finset (Fin n) := s.image Subtype.val
        have hs'_sub : s' ⊆ D.inNbrs v := fun x hx => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
        have hs'_card : s'.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hbiU : (s.biUnion fun y => D.inNbrs y.1 \ D.inNbrs v) = s'.biUnion D.inNbrs \ D.inNbrs v := by
          ext x; simp only [s', Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro ⟨y, hy, hx1, hx2⟩; exact ⟨⟨y.1, ⟨y, hy, rfl⟩, hx1⟩, hx2⟩
          · rintro ⟨⟨z, ⟨y, hy, rfl⟩, hx1⟩, hx2⟩; exact ⟨y, hy, hx1, hx2⟩
        rw [← hs'_card, hbiU]; exact hHall s' hs'_sub
      obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun y : D.inNbrs v => D.inNbrs y.1 \ D.inNbrs v)).mp hcond
      let pairOf (y : D.inNbrs v) : Finset (Fin n) := {φ y, y.1}
      have hpair_mem : ∀ y : D.inNbrs v, pairOf y ∈ ℋ := fun y => by
        have hφy := Finset.mem_sdiff.mp (hφ_mem y)
        have hxy : D.adj (φ y) y.1 = true := (Finset.mem_filter.mp hφy.1).2
        have hyv : D.adj y.1 v = true := (Finset.mem_filter.mp y.2).2
        let f : Fin 3 → Fin n := ![φ y, y.1, v]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, rfl, fun i => ?_, ?_⟩
        · fin_cases i
          · exact hxy
          · exact hyv
        · ext u; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
      have hpair_disj : ∀ y₁ y₂ : D.inNbrs v, y₁ ≠ y₂ → Disjoint (pairOf y₁) (pairOf y₂) := by
        intro y₁ y₂ hne
        have h1not : φ y₁ ∉ D.inNbrs v := (Finset.mem_sdiff.mp (hφ_mem y₁)).2
        have h2not : φ y₂ ∉ D.inNbrs v := (Finset.mem_sdiff.mp (hφ_mem y₂)).2
        refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
        simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact hne (hφ_inj h)
        · exact h1not (h ▸ y₂.2)
        · exact h2not (h.symm ▸ y₁.2)
        · exact hne (Subtype.ext h)
      have hpair_inj : Function.Injective pairOf := by
        intro y₁ y₂ heq
        by_contra hne
        have hd := hpair_disj y₁ y₂ hne
        have : y₁.1 ∈ pairOf y₁ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.disjoint_left.mp hd this (heq ▸ this)
      let Mset : Finset (Finset (Fin n)) := (Finset.univ : Finset (D.inNbrs v)).image pairOf
      have hMset_sub : Mset ⊆ ℋ := fun E hE => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hE; exact hpair_mem y
      let M : Finset (Fin n) → ℝ := fun E => if E ∈ Mset then 1 else 0
      refine ⟨M, ⟨fun E _ => by dsimp [M]; split_ifs <;> norm_num, fun u => ?_⟩, ?_⟩
      · have hcard_le : (ℋ.filter (fun E => u ∈ E) ∩ Mset).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun E₁ h1 E₂ h2 => ?_
          obtain ⟨hE1u, hE1M⟩ := Finset.mem_inter.mp h1
          obtain ⟨hE2u, hE2M⟩ := Finset.mem_inter.mp h2
          obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hE1M
          obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hE2M
          by_contra hne
          have hyn : y₁ ≠ y₂ := fun h => hne (by rw [h])
          exact Finset.disjoint_left.mp (hpair_disj y₁ y₂ hyn)
            (Finset.mem_filter.mp hE1u).2 (Finset.mem_filter.mp hE2u).2
        dsimp only [M]
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hcard_le
      · dsimp only [M]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hMset_sub, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_coe]
    · rintro ⟨M, ⟨hM_nn, hM_deg⟩, hM_tot⟩ S hS
      -- Every `E ∈ ℋ` with `M E > 0` must have `|(E ∩ I(v))| = 1` (not 2!), and every `y ∈ I(v)` has `deg_M y = 1`.
      have hdouble_I : ∑ E ∈ ℋ, M E * ((E ∩ D.inNbrs v).card : ℝ) =
          ∑ y ∈ D.inNbrs v, ∑ E ∈ ℋ.filter (fun E => y ∈ E), M E := by
        have hL : ∑ E ∈ ℋ, M E * ((E ∩ D.inNbrs v).card : ℝ) =
            ∑ E ∈ ℋ, ∑ y ∈ D.inNbrs v, if y ∈ E then M E else 0 := by
          refine Finset.sum_congr rfl fun E _ => ?_
          have hfeq : (D.inNbrs v).filter (fun y => y ∈ E) = E ∩ D.inNbrs v := by
            ext y; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [← Finset.sum_filter, hfeq, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hL, Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_filter _ _).symm
      have hsum_le_I : ∑ y ∈ D.inNbrs v, ∑ E ∈ ℋ.filter (fun E => y ∈ E), M E ≤ ((D.inNbrs v).card : ℝ) := by
        calc ∑ y ∈ D.inNbrs v, ∑ E ∈ ℋ.filter (fun E => y ∈ E), M E
            ≤ ∑ _y ∈ D.inNbrs v, (1 : ℝ) := Finset.sum_le_sum fun y _ => hM_deg y
          _ = ((D.inNbrs v).card : ℝ) := by simp
      have hsum_ge_I : ((D.inNbrs v).card : ℝ) ≤ ∑ E ∈ ℋ, M E * ((E ∩ D.inNbrs v).card : ℝ) := by
        rw [← hM_tot]
        refine Finset.sum_le_sum fun E hE => ?_
        have h1 : (1 : ℝ) ≤ ((E ∩ D.inNbrs v).card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr (hE_hits_I E hE))
        have := mul_le_mul_of_nonneg_left h1 (hM_nn E hE); rwa [mul_one] at this
      have hdeg_eq1 : ∀ y ∈ D.inNbrs v, ∑ E ∈ ℋ.filter (fun E => y ∈ E), M E = 1 := by
        intro y hy
        have hsum_eq : ∑ y' ∈ D.inNbrs v, ((1 : ℝ) - ∑ E ∈ ℋ.filter (fun E => y' ∈ E), M E) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          linarith
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => by linarith [hM_deg y']).mp hsum_eq y hy
        linarith
      have hcard_inter_eq1 : ∀ E ∈ ℋ, M E ≠ 0 → (E ∩ D.inNbrs v).card = 1 := by
        intro E hE hMne
        have hsum0 : ∑ E' ∈ ℋ, M E' * (((E' ∩ D.inNbrs v).card : ℝ) - 1) = 0 := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith
        have hnn : ∀ E' ∈ ℋ, 0 ≤ M E' * (((E' ∩ D.inNbrs v).card : ℝ) - 1) := fun E' hE' =>
          mul_nonneg (hM_nn E' hE') (by
            have : (1 : ℝ) ≤ ((E' ∩ D.inNbrs v).card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr (hE_hits_I E' hE'))
            linarith)
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 E hE
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hMne
        · have : ((E ∩ D.inNbrs v).card : ℝ) = 1 := by linarith
          exact_mod_cast this
      -- Every `E ∈ ℋ` with `M E ≠ 0` and `y ∈ E ∩ S` has its OTHER vertex in `S.biUnion D.inNbrs \ D.inNbrs v`!
      have hE_other : ∀ y ∈ S, ∀ E ∈ ℋ.filter (fun E => y ∈ E), M E ≠ 0 →
          ∃ x ∈ S.biUnion D.inNbrs \ D.inNbrs v, x ∈ E := by
        intro y hyS E hEy hMne
        have hE := (Finset.mem_filter.mp hEy).1
        have hyE := (Finset.mem_filter.mp hEy).2
        obtain ⟨f, hfv, hfa, rfl⟩ := (Finset.mem_filter.mp hE).2
        have hcard1 := hcard_inter_eq1 _ hE hMne
        have hf1I : f 1 ∈ D.inNbrs v := by
          have h := hfa 1
          have hl : (1 : Fin 2).succ = Fin.last 2 := rfl
          rw [hl, hfv] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have hf1E : f 1 ∈ Finset.univ.image (fun i : Fin 2 => f i.castSucc) :=
          Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
        have hf0E : f 0 ∈ Finset.univ.image (fun i : Fin 2 => f i.castSucc) :=
          Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        have hy_eq : y = f 1 := by
          have hsub : ({y, f 1} : Finset (Fin n)) ⊆
              (Finset.univ.image (fun i : Fin 2 => f i.castSucc)) ∩ D.inNbrs v := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hyE, hS hyS⟩
            · exact Finset.mem_inter.mpr ⟨hf1E, hf1I⟩
          have hc := Finset.card_le_card hsub
          by_contra hne
          rw [Finset.card_pair hne] at hc; omega
        have hf0_notI : f 0 ∉ D.inNbrs v := by
          intro hf0I
          have hne01 : f 0 ≠ f 1 := fun heq => by
            have h01 := hfa 0; change D.adj (f 0) (f 1) = true at h01
            rw [heq, D.irrefl] at h01; cases h01
          have hsub : ({f 0, f 1} : Finset (Fin n)) ⊆
              (Finset.univ.image (fun i : Fin 2 => f i.castSucc)) ∩ D.inNbrs v := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hf0E, hf0I⟩
            · exact Finset.mem_inter.mpr ⟨hf1E, hf1I⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne01] at hc; omega
        refine ⟨f 0, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hyS, ?_⟩, hf0_notI⟩, hf0E⟩
        have h01 := hfa 0; change D.adj (f 0) (f 1) = true at h01
        rw [← hy_eq] at h01
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩
      -- Sum `deg_M(y) = 1` over `y ∈ S` and bound by `∑_{x ∈ U_S} deg_M(x) ≤ |U_S|`!
      let U_S := S.biUnion D.inNbrs \ D.inNbrs v
      have hS_le_R : (S.card : ℝ) ≤ (U_S.card : ℝ) := by
        calc (S.card : ℝ)
            = ∑ y ∈ S, (1 : ℝ) := by simp
          _ = ∑ y ∈ S, ∑ E ∈ ℋ.filter (fun E => y ∈ E), M E :=
                Finset.sum_congr rfl fun y hy => (hdeg_eq1 y (hS hy)).symm
          _ = ∑ E ∈ ℋ, M E * ((E ∩ S).card : ℝ) := by
                have hL : ∑ E ∈ ℋ, M E * ((E ∩ S).card : ℝ) =
                    ∑ E ∈ ℋ, ∑ y ∈ S, if y ∈ E then M E else 0 := by
                  refine Finset.sum_congr rfl fun E _ => ?_
                  have hfeq : S.filter (fun y => y ∈ E) = E ∩ S := by
                    ext y; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
                  rw [← Finset.sum_filter, hfeq, Finset.sum_const, nsmul_eq_mul, mul_comm]
                rw [hL, Finset.sum_comm]
                exact Finset.sum_congr rfl fun y _ => Finset.sum_filter _ _
          _ ≤ ∑ E ∈ ℋ, M E * ((E ∩ U_S).card : ℝ) := Finset.sum_le_sum fun E hE => by
                by_cases hM0 : M E = 0
                · simp [hM0]
                · by_cases hES : (E ∩ S).Nonempty
                  · obtain ⟨y, hy⟩ := hES
                    obtain ⟨hyE, hyS⟩ := Finset.mem_inter.mp hy
                    have hES1 : (E ∩ S).card ≤ 1 := by
                      have hsub : E ∩ S ⊆ E ∩ D.inNbrs v := Finset.inter_subset_inter_left hS
                      exact (Finset.card_le_card hsub).trans (hcard_inter_eq1 E hE hM0).le
                    obtain ⟨x, hxU, hxE⟩ := hE_other y hyS E (Finset.mem_filter.mpr ⟨hE, hyE⟩) hM0
                    have hEU1 : 1 ≤ (E ∩ U_S).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxE, hxU⟩⟩
                    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hES1.trans hEU1)) (hM_nn E hE)
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hES, Finset.card_empty, Nat.cast_zero, mul_zero]
                    exact mul_nonneg (hM_nn E hE) (Nat.cast_nonneg _)
          _ = ∑ x ∈ U_S, ∑ E ∈ ℋ.filter (fun E => x ∈ E), M E := by
                have hL : ∑ E ∈ ℋ, M E * ((E ∩ U_S).card : ℝ) =
                    ∑ E ∈ ℋ, ∑ x ∈ U_S, if x ∈ E then M E else 0 := by
                  refine Finset.sum_congr rfl fun E _ => ?_
                  have hfeq : U_S.filter (fun x => x ∈ E) = E ∩ U_S := by
                    ext x; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
                  rw [← Finset.sum_filter, hfeq, Finset.sum_const, nsmul_eq_mul, mul_comm]
                rw [hL, Finset.sum_comm]
                exact Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
          _ ≤ ∑ _x ∈ U_S, (1 : ℝ) := Finset.sum_le_sum fun x _ => hM_deg x
          _ = (U_S.card : ℝ) := by simp
      exact_mod_cast hS_le_R
  refine ⟨hM_le, hiff, fun hHall => ?_⟩
  obtain ⟨M, hM, hMtot⟩ := hiff.mp hHall
  have hle := (backwardWalkHypergraph_fractionalTransversal_le_ball (by omega) D hfree v).2.1 M hM |>.1
  rw [hMtot] at hle
  have hR : ((2 * (D.inNbrs v).card : ℕ) : ℝ) ≤ ((D.kInBall 2 v).card : ℝ) := by
    simpa [Nat.cast_mul] using hle
  exact_mod_cast hR

/-! ### Section 1.2 — Multi-Root Reverse-Fragment Identity & Cut-Balance Cancellation (`V55` Thm 4) -/

/-- **Multi-Root Reverse-Fragment Expectation Identity & Eulerian Cut-Balance Cancellation (`V55` Thm 4):**
    For any `k ≥ 1`, any `QFree(k)` digraph `D`, any reverse fragment `S : Finset (Fin n)` with
    reverse boundary `C⁻ = I_D(S) \ S` and exterior `T⁻ = V \ (S ∪ C⁻)`, and any weighting `μ : Fin n → ℝ`:
    1. Exact pointwise & `μ`-weighted identity `(2.3)` decomposing `|B_k^-(u)| - k d^+(u)` into
       internal reverse `PB(k)` margin, re-entry `R_k^-`, boundary excess `c_k^- - f(u)`,
       cut imbalance `k (f(u) - e(u))`, and exterior deficit `(k - 1) f(u) - τ_k^-(u)`;
    2. Whenever `D` is Eulerian (`∀ u, d^+(u) = d^-(u)`), `∑_{u ∈ S} (f(u) - e(u)) = 0` identically,
       so uniform multi-root averaging cancels the entire `k(f - e)` cut-imbalance term! -/
theorem multiRoot_reverseFragment_expectation_identity {n k : ℕ} (_hk : 1 ≤ k)
    (D : OrientedDigraph n) (S : Finset (Fin n)) (μ : Fin n → ℝ) :
    let Cneg := S.biUnion D.inNbrs \ S
    let Tneg := Finset.univ \ (S ∪ Cneg)
    let f : Fin n → ℕ := fun u => (D.inNbrs u ∩ Cneg).card
    let e : Fin n → ℕ := fun u => (D.outNbrs u \ S).card
    let B_int : Fin n → Finset (Fin n) := fun u => internalKOutBall D.rev S k u
    let R_k : Fin n → ℕ := fun u => ((D.kInBall k u ∩ S) \ B_int u).card
    let c_k : Fin n → ℕ := fun u => (D.kInBall k u ∩ Cneg).card
    let tau_k : Fin n → ℕ := fun u => (D.kInBall k u ∩ Tneg).card
    (∀ u ∈ S,
      ((D.kInBall k u).card : ℝ) - (k : ℝ) * ((D.outNbrs u).card : ℝ) =
      (((B_int u).card : ℝ) - (k : ℝ) * ((D.outNbrs u ∩ S).card : ℝ)) +
      (R_k u : ℝ) + ((c_k u : ℝ) - (f u : ℝ)) +
      (k : ℝ) * ((f u : ℝ) - (e u : ℝ)) -
      (((k : ℝ) - 1) * (f u : ℝ) - (tau_k u : ℝ))) ∧
    (∑ u ∈ S, μ u * (((D.kInBall k u).card : ℝ) - (k : ℝ) * ((D.outNbrs u).card : ℝ)) =
      ∑ u ∈ S, μ u * ((((B_int u).card : ℝ) - (k : ℝ) * ((D.outNbrs u ∩ S).card : ℝ)) +
        (R_k u : ℝ) + ((c_k u : ℝ) - (f u : ℝ))) +
      (k : ℝ) * (∑ u ∈ S, μ u * ((f u : ℝ) - (e u : ℝ))) -
      ∑ u ∈ S, μ u * (((k : ℝ) - 1) * (f u : ℝ) - (tau_k u : ℝ))) ∧
    ((∀ u : Fin n, (D.outNbrs u).card = (D.inNbrs u).card) →
      ∑ u ∈ S, ((f u : ℝ) - (e u : ℝ)) = 0) := by
  intro Cneg Tneg f e B_int R_k c_k tau_k
  -- Helper: `B_int u ⊆ D.kInBall k u ∩ S`.
  have hBint_sub : ∀ u ∈ S, B_int u ⊆ D.kInBall k u ∩ S := by
    intro u _ v hv
    obtain ⟨t, ht1, htk, hw⟩ := (Finset.mem_filter.mp hv).2
    have hw_rev : D.rev.hasWalk t u v := (HasWalkRel_adj_iff D.rev t u v).mp (hw.mono fun _ _ h => h.2.2)
    have hrev_walk : ∀ (r : ℕ) (a b : Fin n), D.rev.hasWalk r a b → D.hasWalk r b a := fun r => by
      induction r with
      | zero => intro a b h; exact h.symm
      | succ r ih => intro a b ⟨z, haz, hzb⟩; exact D.hasWalk_trans (ih z b hzb) ⟨a, haz, rfl⟩
    have hvS : v ∈ S := by
      have hlast : ∀ (r : ℕ) (a b : Fin n), 1 ≤ r →
          HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ D.rev.adj x y = true) r a b → b ∈ S := fun r => by
        induction r with
        | zero => intro _ _ hr; omega
        | succ r ih =>
            intro a b _ ⟨z, ⟨_, hzS, _⟩, hzb⟩
            cases r with
            | zero => change z = b at hzb; rwa [← hzb]
            | succ _ => exact ih z b (by omega) hzb
      exact hlast t u v ht1 hw
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff k v u).mpr ⟨t, ht1, htk, hrev_walk t u v hw_rev⟩⟩, hvS⟩
  have hpt : ∀ u ∈ S,
      ((D.kInBall k u).card : ℝ) - (k : ℝ) * ((D.outNbrs u).card : ℝ) =
      (((B_int u).card : ℝ) - (k : ℝ) * ((D.outNbrs u ∩ S).card : ℝ)) +
      (R_k u : ℝ) + ((c_k u : ℝ) - (f u : ℝ)) +
      (k : ℝ) * ((f u : ℝ) - (e u : ℝ)) -
      (((k : ℝ) - 1) * (f u : ℝ) - (tau_k u : ℝ)) := by
    intro u hu
    -- Partition `D.kInBall k u` across the pairwise disjoint sets `S`, `Cneg`, `Tneg`!
    have hpart_ball : (D.kInBall k u).card =
        (D.kInBall k u ∩ S).card + c_k u + tau_k u := by
      have hSC : Disjoint S Cneg := Finset.disjoint_sdiff
      have hSCT : Disjoint (S ∪ Cneg) Tneg := Finset.disjoint_sdiff
      have hunion : S ∪ Cneg ∪ Tneg = Finset.univ := by
        ext x; simp only [Tneg, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have h1 : D.kInBall k u = (D.kInBall k u ∩ S) ∪ (D.kInBall k u ∩ Cneg) ∪ (D.kInBall k u ∩ Tneg) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          have : x ∈ S ∪ Cneg ∪ Tneg := hunion.symm ▸ Finset.mem_univ x
          simp only [Finset.mem_union] at this
          rcases this with (h | h) | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd1 : Disjoint (D.kInBall k u ∩ S) (D.kInBall k u ∩ Cneg) :=
        hSC.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd2 : Disjoint ((D.kInBall k u ∩ S) ∪ (D.kInBall k u ∩ Cneg)) (D.kInBall k u ∩ Tneg) :=
        Finset.disjoint_union_left.mpr
          ⟨(Finset.disjoint_union_left.mp hSCT).1.mono Finset.inter_subset_right Finset.inter_subset_right,
           (Finset.disjoint_union_left.mp hSCT).2.mono Finset.inter_subset_right Finset.inter_subset_right⟩
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hpart_int : (D.kInBall k u ∩ S).card = (B_int u).card + R_k u := by
      dsimp only [R_k]; have := Finset.card_sdiff_add_card_eq_card (hBint_sub u hu); omega
    have hpart_out : (D.outNbrs u).card = (D.outNbrs u ∩ S).card + e u := by
      dsimp only [e]; have := Finset.card_sdiff_add_card_inter (D.outNbrs u) S; omega
    have hB : ((D.kInBall k u).card : ℝ) = ((B_int u).card : ℝ) + (R_k u : ℝ) + (c_k u : ℝ) + (tau_k u : ℝ) := by
      have : (D.kInBall k u).card = (B_int u).card + R_k u + c_k u + tau_k u := by omega
      exact_mod_cast this
    have hO : ((D.outNbrs u).card : ℝ) = ((D.outNbrs u ∩ S).card : ℝ) + (e u : ℝ) := by exact_mod_cast hpart_out
    rw [hB, hO]; ring
  refine ⟨hpt, ?_, ?_⟩
  · have h1 : ∑ u ∈ S, μ u * (((D.kInBall k u).card : ℝ) - (k : ℝ) * ((D.outNbrs u).card : ℝ)) =
        ∑ u ∈ S, (μ u * ((((B_int u).card : ℝ) - (k : ℝ) * ((D.outNbrs u ∩ S).card : ℝ)) +
          (R_k u : ℝ) + ((c_k u : ℝ) - (f u : ℝ))) +
        (k : ℝ) * (μ u * ((f u : ℝ) - (e u : ℝ))) -
        μ u * (((k : ℝ) - 1) * (f u : ℝ) - (tau_k u : ℝ))) :=
      Finset.sum_congr rfl fun u hu => by rw [hpt u hu]; ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  · intro heul
    -- For every `u ∈ S`, `D.inNbrs u ∩ Cneg = D.inNbrs u \ S`!
    have hf_eq : ∀ u ∈ S, f u = (D.inNbrs u \ S).card := fun u hu => by
      dsimp only [f, Cneg]; congr 1; ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion]
      exact ⟨fun ⟨hxI, _, hxS⟩ => ⟨hxI, hxS⟩, fun ⟨hxI, hxS⟩ => ⟨hxI, ⟨u, hu, hxI⟩, hxS⟩⟩
    have hsum_in_S : ∑ u ∈ S, (D.inNbrs u ∩ S).card = ∑ u ∈ S, (D.outNbrs u ∩ S).card := by
      have hL : ∑ u ∈ S, (D.inNbrs u ∩ S).card =
          ∑ u ∈ S, ∑ w ∈ S, if D.adj w u = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.card_filter]; congr 1; ext w
        simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hR : ∑ u ∈ S, (D.outNbrs u ∩ S).card =
          ∑ u ∈ S, ∑ w ∈ S, if D.adj u w = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.card_filter]; congr 1; ext w
        simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hL, hR, Finset.sum_comm]
    have hsum_f : ∑ u ∈ S, f u = ∑ u ∈ S, e u := by
      have h1 : ∑ u ∈ S, (f u + (D.inNbrs u ∩ S).card) = ∑ u ∈ S, (D.inNbrs u).card :=
        Finset.sum_congr rfl fun u hu => by rw [hf_eq u hu]; exact Finset.card_sdiff_add_card_inter (D.inNbrs u) S
      have h2 : ∑ u ∈ S, (e u + (D.outNbrs u ∩ S).card) = ∑ u ∈ S, (D.outNbrs u).card :=
        Finset.sum_congr rfl fun u _ => Finset.card_sdiff_add_card_inter (D.outNbrs u) S
      rw [Finset.sum_add_distrib] at h1 h2
      have h3 : ∑ u ∈ S, (D.inNbrs u).card = ∑ u ∈ S, (D.outNbrs u).card :=
        Finset.sum_congr rfl fun u _ => (heul u).symm
      omega
    rw [Finset.sum_sub_distrib]
    have hR : ∑ u ∈ S, (f u : ℝ) = ∑ u ∈ S, (e u : ℝ) := by exact_mod_cast hsum_f
    linarith

/-! ### Section 1.3 — Reusable Helpers: Acyclic Sink, Shortest Cycle in `D[T]`, SCC Extraction -/

/-- Every nonempty finite `QFree(m)` digraph `D` on `m ≥ |S|` vertices induced on `S` is acyclic,
    hence has a sink in `S` (zero out-neighbors in `S`) and a source in `S` (zero in-neighbors in `S`). -/
private lemma qfree_small_set_exists_sink {n m : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe m) (S : Finset (Fin n)) (hSne : S.Nonempty) (hScard : S.card ≤ m) :
    ∃ u ∈ S, (D.outNbrs u ∩ S) = ∅ := by
  by_contra hall; push Not at hall
  have hstep : ∀ u ∈ S, ∃ v ∈ S, D.adj u v = true := fun u hu => by
    obtain ⟨v, hv⟩ := hall u hu
    exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2⟩
  choose nxt hnxtS hnxtA using fun u : S => hstep u.1 u.2
  obtain ⟨u0, hu0⟩ := hSne
  let f : ℕ → S := fun t => (fun x => ⟨nxt x, hnxtS x⟩)^[t] ⟨u0, hu0⟩
  have hwalk : ∀ (a b : ℕ), a ≤ b → D.hasWalk (b - a) (f a).1 (f b).1 := fun a b hab => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => rfl
    | succ d ih =>
        have h1 : D.adj (f (a + d)).1 (f (a + d + 1)).1 = true := by
          dsimp only [f]; rw [Function.iterate_succ_apply']; exact hnxtA _
        exact D.hasWalk_trans ih ⟨_, h1, rfl⟩
  have hnotinj : ¬Function.Injective (fun t : Fin (S.card + 1) => f t.val) := fun hinj => by
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
  unfold Function.Injective at hnotinj; push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm hne.symm (by have := Fin.val_ne_of_ne hne; omega)
  have hw := hwalk a.val b.val hlt.le
  rw [hab] at hw
  exact hfree ⟨b.val - a.val, by omega, by omega, (f b.val).1, hw⟩

/-- Shortest directed cycle inside a vertex subset `T` with `∀ v ∈ T, ∃ u ∈ T, D.adj v u = true`. -/
private lemma shortest_cycle_in_subset {n : ℕ} (D : OrientedDigraph n)
    (T : Finset (Fin n)) (hTne : T.Nonempty)
    (hstep : ∀ v ∈ T, ∃ u ∈ T, D.adj v u = true) :
    ∃ (g : ℕ) (hg1 : 1 ≤ g) (_ : g ≤ T.card) (f : Fin g → Fin n),
      Function.Injective f ∧ (∀ i, f i ∈ T) ∧
      (∀ i : Fin g, D.adj (f i) (f ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩) = true) ∧
      (∀ (t : ℕ), 1 ≤ t → t < g →
        ¬∃ p : Fin (t + 1) → Fin n,
          (∀ i, p i ∈ T) ∧ p 0 = p (Fin.last t) ∧
          ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) := by
  -- First show a closed walk in `T` of length `1 ≤ t ≤ |T|` exists by pigeonhole.
  have hex : ∃ t : ℕ, 1 ≤ t ∧ t ≤ T.card ∧
      ∃ p : Fin (t + 1) → Fin n,
        (∀ i, p i ∈ T) ∧ p 0 = p (Fin.last t) ∧
        ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true := by
    choose nxt hnxtT hnxtA using fun x : T => hstep x.1 x.2
    obtain ⟨x0, hx0⟩ := hTne
    let seq : ℕ → T := fun r => (fun x => ⟨nxt x, hnxtT x⟩)^[r] ⟨x0, hx0⟩
    have hnotinj : ¬Function.Injective (fun r : Fin (T.card + 1) => seq r.val) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
    unfold Function.Injective at hnotinj; push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hne.symm (by have := Fin.val_ne_of_ne hne; omega)
    refine ⟨b.val - a.val, by omega, by omega, fun i => (seq (a.val + i.val)).1,
      fun i => (seq _).2, ?_, fun i => ?_⟩
    · simp only [Fin.val_zero, Fin.val_last, add_zero, Nat.add_sub_of_le hlt.le]; exact congrArg Subtype.val hab
    · dsimp only [seq]; simp only [Fin.val_castSucc, Fin.val_succ]
      rw [show a.val + (i.val + 1) = (a.val + i.val) + 1 by omega, Function.iterate_succ_apply']
      exact hnxtA _
  let g := Nat.find hex
  obtain ⟨hg1, hg_le, p, hpT, hp0, hpA⟩ := Nat.find_spec hex
  have hmin : ∀ t : ℕ, 1 ≤ t → t < g →
      ¬∃ q : Fin (t + 1) → Fin n, (∀ i, q i ∈ T) ∧ q 0 = q (Fin.last t) ∧
        ∀ i : Fin t, D.adj (q i.castSucc) (q i.succ) = true := fun t ht1 htg hq =>
    Nat.find_min hex htg ⟨ht1, by omega, hq⟩
  let f : Fin g → Fin n := fun i => p i.castSucc
  have hf_inj : Function.Injective f := by
    have hlt_absurd : ∀ a b : Fin g, f a = f b → a.val < b.val → False := fun a b hab hlt => by
      have hlt_g : b.val - a.val < g := by omega
      refine hmin (b.val - a.val) (by omega) hlt_g
        ⟨fun i => p ⟨a.val + i.val, by omega⟩, fun i => hpT _, ?_, fun i => ?_⟩
      · simp only [Fin.val_zero, Fin.val_last]
        have h1 : (⟨a.val + 0, by omega⟩ : Fin (g + 1)) = a.castSucc := Fin.ext (by simp)
        have h2 : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (g + 1)) = b.castSucc := Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hab
      · have h := hpA ⟨a.val + i.val, by omega⟩
        have h1 : (⟨a.val + i.val, by omega⟩ : Fin g).castSucc = ⟨a.val + i.val, by omega⟩ := rfl
        have h2 : (⟨a.val + i.val, by omega⟩ : Fin g).succ = ⟨a.val + (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [h1, h2] at h
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_absurd a b hab hlt
    · exact hlt_absurd b a hab.symm hgt
  refine ⟨g, hg1, hg_le, f, hf_inj, fun i => hpT _, fun i => ?_, hmin⟩
  have hi := i.isLt
  by_cases hlast : i.val + 1 < g
  · have hmod : (i.val + 1) % g = i.val + 1 := Nat.mod_eq_of_lt hlast
    have hstep_i := hpA i
    have h2 : (⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g).castSucc = i.succ :=
      Fin.ext (by dsimp; exact hmod)
    dsimp only [f]; rwa [h2]
  · have hlast' : i.val + 1 = g := by omega
    have hmod : (i.val + 1) % g = 0 := by rw [hlast', Nat.mod_self]
    have hstep_i := hpA i
    have h2 : i.succ = Fin.last g := Fin.ext (by dsimp; omega)
    rw [h2, ← hp0] at hstep_i
    have h3 : (⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g).castSucc = 0 := Fin.ext (by dsimp; exact hmod)
    dsimp only [f]; rwa [h3]

/-- Every nonempty `d`-regular digraph contains a nonempty subset `C` closed under `outNbrs`
    whose induced digraph `G` is strongly connected and `d`-regular, and every vertex of `C`
    has identical `outNbrs` and `inNbrs` inside `C` as in `D`! -/
private lemma dRegular_exists_sc_component {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hreg : D.DoublyRegular d) :
    ∃ (C : Finset (Fin n)) (_ : C.Nonempty),
      (∀ u ∈ C, ∀ v : Fin n, D.adj u v = true → v ∈ C) ∧
      (∀ u ∈ C, ∀ v : Fin n, D.adj v u = true → v ∈ C) ∧
      (let eC : Fin C.card ≃ C := C.equivFin.symm
       let G : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).val)
       G.DoublyRegular d ∧
       (∀ a b : Fin C.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b)) := by
  -- Choose a minimal nonempty out-closed subset `C ⊆ Finset.univ`!
  let Closed := Finset.univ.powerset.filter fun C : Finset (Fin n) =>
    C.Nonempty ∧ ∀ u ∈ C, ∀ v : Fin n, D.adj u v = true → v ∈ C
  have hClosed_ne : Closed.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image Closed Finset.card hClosed_ne
  obtain ⟨hCne, hCout⟩ := (Finset.mem_filter.mp hC_mem).2
  -- By `d`-regularity, out-closed implies in-closed!
  have hCin : ∀ u ∈ C, ∀ v : Fin n, D.adj v u = true → v ∈ C := by
    have hsum_out : ∑ u ∈ C, (D.outNbrs u ∩ C).card = ∑ u ∈ C, d :=
      Finset.sum_congr rfl fun u hu => by
        have hsub : D.outNbrs u ⊆ C := fun v hv => hCout u hu v (Finset.mem_filter.mp hv).2
        rw [Finset.inter_eq_left.mpr hsub, outNbrs_card_of_reg hreg u]
    have hsum_eq : ∑ u ∈ C, (D.inNbrs u ∩ C).card = ∑ u ∈ C, (D.outNbrs u ∩ C).card := by
      have hL : ∑ u ∈ C, (D.inNbrs u ∩ C).card = ∑ u ∈ C, ∑ w ∈ C, if D.adj w u = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.card_filter]; congr 1; ext w
        simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hR : ∑ u ∈ C, (D.outNbrs u ∩ C).card = ∑ u ∈ C, ∑ w ∈ C, if D.adj u w = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.card_filter]; congr 1; ext w
        simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hL, hR, Finset.sum_comm]
    have hle : ∀ u ∈ C, (D.inNbrs u ∩ C).card ≤ d := fun u _ =>
      (Finset.card_le_card Finset.inter_subset_left).trans (hreg.2 u).le
    have heq_deg : ∀ u ∈ C, (D.inNbrs u ∩ C).card = d := fun u hu =>
      (Finset.sum_eq_sum_iff_of_le hle).mp (hsum_eq.trans hsum_out) u hu
    intro u hu v hvu
    have hvI : v ∈ D.inNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩
    have hsub_eq : D.inNbrs u ∩ C = D.inNbrs u :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq_deg u hu, inNbrs_card_of_reg hreg u])
    exact (Finset.mem_inter.mp (hsub_eq.symm ▸ hvI)).2
  let eC : Fin C.card ≃ C := C.equivFin.symm
  let G : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).val)
  have hG_reg : G.DoublyRegular d := by
    constructor
    · intro a
      rw [← hreg.1 (eC a).1]
      refine Finset.card_bij (fun b _ => (eC b).1)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h)) fun v hv => ?_
      have hvC := hCout (eC a).1 (eC a).2 v (Finset.mem_filter.mp hv).2
      exact ⟨eC.symm ⟨v, hvC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change D.adj (eC a).1 (eC (eC.symm ⟨v, hvC⟩)).1 = true
        simpa using (Finset.mem_filter.mp hv).2⟩, by simp⟩
    · intro a
      rw [← hreg.2 (eC a).1]
      refine Finset.card_bij (fun b _ => (eC b).1)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h)) fun v hv => ?_
      have hvC := hCin (eC a).1 (eC a).2 v (Finset.mem_filter.mp hv).2
      exact ⟨eC.symm ⟨v, hvC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change D.adj (eC (eC.symm ⟨v, hvC⟩)).1 (eC a).1 = true
        simpa using (Finset.mem_filter.mp hv).2⟩, by simp⟩
  -- Strong connectivity of `G`: for any `a : Fin C.card`, the reachable set `R(a) ⊆ C` is nonempty out-closed,
  -- hence by minimality of `C`, `R(a) = C`!
  have hG_sc : ∀ a b : Fin C.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b := by
    intro a b hab
    let R : Finset (Fin n) := Finset.univ.filter fun v => ∃ b' : Fin C.card, (eC b').1 = v ∧
      ∃ t : ℕ, G.hasWalk t a b'
    have hR_sub : R ⊆ C := fun v hv => by obtain ⟨b', rfl, _⟩ := (Finset.mem_filter.mp hv).2; exact (eC b').2
    have hR_ne : R.Nonempty := ⟨(eC a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, 0, rfl⟩⟩
    have hR_out : ∀ u ∈ R, ∀ v : Fin n, D.adj u v = true → v ∈ R := by
      intro u hu v huv
      obtain ⟨b', rfl, t, hwb'⟩ := (Finset.mem_filter.mp hu).2
      have hvC := hCout (eC b').1 (eC b').2 v huv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, eC.symm ⟨v, hvC⟩, by simp, t + 1,
        G.hasWalk_trans hwb' ⟨eC.symm ⟨v, hvC⟩, by
          change D.adj (eC b').1 (eC (eC.symm ⟨v, hvC⟩)).1 = true; simpa using huv, rfl⟩⟩
    have hR_mem : R ∈ Closed := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hR_ne, hR_out⟩
    have hRC : R = C := Finset.eq_of_subset_of_card_le hR_sub (hC_min R hR_mem)
    have hbR : (eC b).1 ∈ R := hRC.symm ▸ (eC b).2
    obtain ⟨b', hb'eq, t, hwt⟩ := (Finset.mem_filter.mp hbR).2
    have hbb' : b' = b := eC.injective (Subtype.ext hb'eq)
    subst hbb'
    have ht1 : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := by omega
      subst ht0; exact hab hwt
    exact ⟨t, ht1, hwt⟩
  exact ⟨C, hCne, hCout, hCin, hG_reg, hG_sc⟩

/-! ### Section 1.4 — General `d`-Regular Exterior Bound (`V55` Thm 6.0) -/

/-- **General `d`-Regular `QFree(k)` Exterior Bound (`V55` Thm 6.0):**
    For ALL `d ≥ 3`, `k ≥ 2`, any doubly `d`-regular `QFree(k)` digraph `D`, and any nonempty
    subset `S` with `a = |∂⁺S| ∈ {1, ..., d - 1}` and nonempty exterior `T = V \ (S ∪ ∂⁺S)`:
    `(3 d - 2) (k + 1) ≤ d |T| + 2 d a`! -/
theorem dRegular_qfree_exterior_bound {n d k a : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (hreg : D.DoublyRegular d)
    (S : Finset (Fin n)) (_ha1 : 1 ≤ a) (had : a ≤ d - 1)
    (hb : (outBdry D S).card = a) (hTne : (extSet D S).Nonempty) :
    (3 * d - 2) * (k + 1) ≤ d * (extSet D S).card + 2 * d * a := by
  let B := outBdry D S
  let T := extSet D S
  have hB_card : B.card = a := hb
  -- Every incoming arc to `T` from outside `T` comes from `B`.
  have hin_from_B : ∀ v ∈ T, ∀ u : Fin n, u ∉ T → D.adj u v = true → u ∈ B := fun v hv u hu huv => by
    have hu_in : u ∈ outClos D S := by
      by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    rcases Finset.mem_union.mp hu_in with huS | huO
    · exfalso
      have hv_cl : v ∈ outClos D S :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩)
      exact (Finset.mem_sdiff.mp hv).2 hv_cl
    · by_cases huS : u ∈ S
      · exfalso
        have hv_cl : v ∈ outClos D S :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩)
        exact (Finset.mem_sdiff.mp hv).2 hv_cl
      · exact Finset.mem_sdiff.mpr ⟨huO, huS⟩
  have hT_in_pos : ∀ v ∈ T, ∃ u ∈ T, D.adj u v = true := fun v hv => by
    have hsub : D.inNbrs v \ B ⊆ D.inNbrs v ∩ T := fun u hu => by
      obtain ⟨huI, hunB⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_inter.mpr ⟨huI, ?_⟩
      by_contra hunT; exact hunB (hin_from_B v hv u hunT (Finset.mem_filter.mp huI).2)
    have h1 := Finset.card_sdiff_add_card_inter (D.inNbrs v) B
    have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := D.inNbrs v) (s₂ := B))
    have h4 := Finset.card_le_card hsub
    have hdeg : (D.inNbrs v).card = d := hreg.2 v
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (D.inNbrs v ∩ T).card)
    exact ⟨u, (Finset.mem_inter.mp hu).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩
  -- Shortest cycle in `D.rev[T]`, reversed back to `D[T]`.
  obtain ⟨g, hg1, _, fr, hfr_inj, hfr_T, hfr_cyc, hfr_min⟩ :=
    shortest_cycle_in_subset D.rev T hTne hT_in_pos
  have hg_ge : k + 1 ≤ g := by
    by_contra hlt
    have hwalk_rev : ∀ (r : ℕ) (i0 : Fin g),
        D.rev.hasWalk r (fr i0) (fr ⟨(i0.val + r) % g, Nat.mod_lt _ (by omega)⟩) := fun r => by
      induction r with
      | zero => intro i0; simp [Nat.mod_eq_of_lt i0.isLt]; rfl
      | succ r ih =>
          intro i0
          have h1 := ih i0
          have h2 := hfr_cyc ⟨(i0.val + r) % g, Nat.mod_lt _ (by omega)⟩
          have hidx : (⟨((i0.val + r) % g + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) =
              ⟨(i0.val + (r + 1)) % g, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp; rw [Nat.mod_add_mod, add_assoc])
          rw [hidx] at h2
          exact D.rev.hasWalk_trans h1 ⟨_, h2, rfl⟩
    have hw := hwalk_rev g ⟨0, by omega⟩
    have h0 : (⟨(0 + g) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [h0] at hw
    have hrev : ∀ t x y, D.rev.hasWalk t x y → D.hasWalk t y x := fun t => by
      induction t with
      | zero => intro x y h; exact h.symm
      | succ t ih => intro x y ⟨z, hxz, hzy⟩; exact D.hasWalk_trans (ih z y hzy) ⟨x, hxz, rfl⟩
    exact hfree ⟨g, hg1, by omega, fr ⟨0, by omega⟩, hrev g _ _ hw⟩
  let f : Fin g → Fin n := fun i => fr ⟨g - 1 - i.val, by omega⟩
  have hf_inj : Function.Injective f := fun i j heq => by
    have := congrArg Fin.val (hfr_inj heq); exact Fin.ext (by dsimp at this; omega)
  have hf_T : ∀ i, f i ∈ T := fun i => hfr_T _
  have hf_cyc : ∀ i : Fin g, D.adj (f i) (f ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩) = true := fun i => by
    have hi := i.isLt
    let j : Fin g := ⟨g - 1 - (i.val + 1) % g, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < g); omega⟩
    have hc := hfr_cyc j
    have hidx : (⟨(j.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨g - 1 - i.val, by omega⟩ := by
      apply Fin.ext; dsimp only [j]
      by_cases hlast : i.val + 1 = g
      · rw [hlast, Nat.mod_self, show g - 1 - 0 + 1 = g by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < g),
          show g - 1 - (i.val + 1) + 1 = g - 1 - i.val by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hidx] at hc; exact hc
  have hno_short : ∀ t : ℕ, 1 ≤ t → t < g → ¬∃ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ T) ∧ p 0 = p (Fin.last t) ∧ ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true := by
    intro t ht1 htg ⟨p, hpT, hp0, hpA⟩
    refine hfr_min t ht1 htg ⟨fun r => p ⟨t - r.val, by omega⟩, fun r => hpT _, ?_, fun i => ?_⟩
    · simpa [Fin.last] using hp0.symm
    · have h := hpA ⟨t - 1 - i.val, by omega⟩
      have h1 : (⟨t - 1 - i.val, by omega⟩ : Fin t).succ = ⟨t - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨t - 1 - i.val, by omega⟩ : Fin t).castSucc = ⟨t - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2] at h; exact h
  -- Helper: walk along `f` of length `r` inside `T`.
  have hwalk_f : ∀ (r : ℕ) (i0 : Fin g),
      ∃ p : Fin (r + 1) → Fin n, (∀ s, p s ∈ T) ∧ p 0 = f i0 ∧
        p (Fin.last r) = f ⟨(i0.val + r) % g, Nat.mod_lt _ (by omega)⟩ ∧
        ∀ s : Fin r, D.adj (p s.castSucc) (p s.succ) = true := fun r i0 => by
    refine ⟨fun s => f ⟨(i0.val + s.val) % g, Nat.mod_lt _ (by omega)⟩,
      fun _ => hf_T _, by simp [Nat.mod_eq_of_lt i0.isLt], rfl, fun s => ?_⟩
    have hc := hf_cyc ⟨(i0.val + s.val) % g, Nat.mod_lt _ (by omega)⟩
    have hidx : (⟨((i0.val + s.val) % g + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) =
        ⟨(i0.val + (s.val + 1)) % g, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by dsimp; rw [Nat.mod_add_mod, add_assoc])
    rwa [hidx] at hc
  let C : Finset (Fin n) := Finset.univ.image f
  have hC_card : C.card = g := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hC_sub_T : C ⊆ T := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_T i
  -- `C` is chordless: `f i → f j ↔ j = (i + 1) % g`!
  have hchord : ∀ i j : Fin g, D.adj (f i) (f j) = true → j.val = (i.val + 1) % g := fun i j hij => by
    have hi := i.isLt; have hj := j.isLt
    set r := (j.val + g - i.val) % g
    have hr_lt : r < g := Nat.mod_lt _ (by omega)
    have hr_pos : 0 < r := by
      by_contra h0
      have hjeq : i.val = j.val := by
        have h1 : (j.val + g - i.val) % g = 0 := by omega
        by_cases hle : i.val ≤ j.val
        · have : (j.val + g - i.val) = (j.val - i.val) + g := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      have heq : i = j := Fin.ext hjeq
      subst heq; rw [D.irrefl] at hij; cases hij
    have hr_eq1 : r = 1 := by
      by_contra hne1
      obtain ⟨p, hpT, hp0, hpe, hpA⟩ := hwalk_f (g - r) j
      have hpe' : p (Fin.last (g - r)) = f i := hpe.trans (congrArg f (Fin.ext (by
        dsimp only
        have hj_eq : (j.val + (g - r)) % g = i.val := by
          have hmod : (i.val + r) % g = j.val := by
            by_cases hle : i.val ≤ j.val
            · have h1 : r = j.val - i.val := by
                dsimp only [r]; rw [show j.val + g - i.val = (j.val - i.val) + g by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hj]
            · have h1 : r = j.val + g - i.val := by
                dsimp only [r]; exact Nat.mod_eq_of_lt (by omega)
              rw [h1, show i.val + (j.val + g - i.val) = j.val + g by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          rw [← hmod, Nat.mod_add_mod, show i.val + r + (g - r) = i.val + g by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        exact hj_eq)))
      let q : Fin (g - r + 1 + 1) → Fin n := Fin.cons (f i) p
      exact hno_short (g - r + 1) (by omega) (by omega)
        ⟨q, fun s => Fin.cases (hf_T i) hpT s, by simp [q, hpe'],
          fun s => Fin.cases (by simpa [q, hp0] using hij) (fun m => by simpa [q] using hpA m) s⟩
    by_cases hle : i.val ≤ j.val
    · have h1 : r = j.val - i.val := by
        dsimp only [r]; rw [show j.val + g - i.val = (j.val - i.val) + g by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have : j.val = i.val + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have h1 : r = j.val + g - i.val := by dsimp only [r]; exact Nat.mod_eq_of_lt (by omega)
      have hji : i.val + 1 = g ∧ j.val = 0 := by omega
      rw [hji.1, hji.2, Nat.mod_self]
  -- Every `c ∈ C` has `|(D.outNbrs c ∩ C)| = 1` and `|(D.inNbrs c ∩ C)| = 1`.
  have hC_deg : ∀ i : Fin g,
      (D.outNbrs (f i) ∩ C).card = 1 ∧ (D.inNbrs (f i) ∩ C).card = 1 := fun i => by
    constructor
    · have heq : D.outNbrs (f i) ∩ C = {f ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩} := by
        ext v; simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, C, Finset.mem_image]
        constructor
        · rintro ⟨hadj, ⟨j, rfl⟩⟩; congr 1; exact Fin.ext (hchord i j hadj)
        · rintro rfl; exact ⟨hf_cyc i, ⟨_, rfl⟩⟩
      rw [heq, Finset.card_singleton]
    · let prev : Fin g := ⟨(i.val + g - 1) % g, Nat.mod_lt _ (by omega)⟩
      have hprev_succ : (prev.val + 1) % g = i.val := by
        dsimp only [prev]; rw [Nat.mod_add_mod, show i.val + g - 1 + 1 = i.val + g by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have heq : D.inNbrs (f i) ∩ C = {f prev} := by
        ext v; simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, C, Finset.mem_image]
        constructor
        · rintro ⟨hadj, ⟨j, rfl⟩⟩
          have h1 := hchord j i hadj
          congr 1; apply Fin.ext; dsimp only [prev]
          have : (j.val + 1 + (g - 1)) % g = j.val := by
            rw [show j.val + 1 + (g - 1) = j.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [← this, ← Nat.mod_add_mod (j.val + 1) g (g - 1), ← h1, show i.val + g - 1 = i.val + (g - 1) by omega]
        · rintro rfl
          have h := hf_cyc prev
          rw [show (⟨(prev.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = i from Fin.ext hprev_succ] at h
          exact ⟨h, ⟨prev, rfl⟩⟩
      rw [heq, Finset.card_singleton]
  -- Every `x ∈ T \ C` has `|(D.inNbrs x ∩ C)| + |(D.outNbrs x ∩ C)| ≤ d`!
  have hx_bd : ∀ x ∈ T \ C, (D.inNbrs x ∩ C).card + (D.outNbrs x ∩ C).card ≤ d := by
    intro x hx
    have hxT : x ∈ T := (Finset.mem_sdiff.mp hx).1
    by_cases hA : (D.inNbrs x ∩ C).card = 0
    · rw [hA, zero_add]; exact (Finset.card_le_card Finset.inter_subset_left).trans (hreg.1 x).le
    · by_cases hB : (D.outNbrs x ∩ C).card = 0
      · rw [hB, add_zero]; exact (Finset.card_le_card Finset.inter_subset_left).trans (hreg.2 x).le
      · -- Both nonempty: prove `|A_x| + |B_x| ≤ 3 ≤ d`!
        let Ax : Finset (Fin g) := Finset.univ.filter fun i => D.adj (f i) x = true
        let Bx : Finset (Fin g) := Finset.univ.filter fun j => D.adj x (f j) = true
        have hAx_card : Ax.card = (D.inNbrs x ∩ C).card :=
          Finset.card_bij (fun i _ => f i)
            (fun i hi => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
              Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
            (fun _ _ _ _ h => hf_inj h)
            (fun v hv => by
              obtain ⟨hvx, hvC⟩ := Finset.mem_inter.mp hv
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvx).2⟩, rfl⟩)
        have hBx_card : Bx.card = (D.outNbrs x ∩ C).card :=
          Finset.card_bij (fun j _ => f j)
            (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
              Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
            (fun _ _ _ _ h => hf_inj h)
            (fun v hv => by
              obtain ⟨hxv, hvC⟩ := Finset.mem_inter.mp hv
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvC
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxv).2⟩, rfl⟩)
        -- For every `i ∈ Ax` and `j ∈ Bx`, `(j + g - i) % g ∈ {1, 2}`!
        have hstep12 : ∀ i ∈ Ax, ∀ j ∈ Bx, (j.val + g - i.val) % g = 1 ∨ (j.val + g - i.val) % g = 2 := by
          intro i hi j hj
          have hix : D.adj (f i) x = true := (Finset.mem_filter.mp hi).2
          have hxj : D.adj x (f j) = true := (Finset.mem_filter.mp hj).2
          have hij_ne : i ≠ j := fun heq => by
            subst heq
            have h1 := D.antisymm (f i) x hix; rw [h1] at hxj; cases hxj
          set r := (j.val + g - i.val) % g
          have hr_lt : r < g := Nat.mod_lt _ (by omega)
          have hr_pos : 0 < r := by
            by_contra h0
            have h1 : (j.val + g - i.val) % g = 0 := by omega
            have hjeq : i.val = j.val := by
              by_cases hle : i.val ≤ j.val
              · rw [show j.val + g - i.val = (j.val - i.val) + g by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
            exact hij_ne (Fin.ext hjeq)
          by_contra hnot
          have hr3 : 3 ≤ r := by omega
          obtain ⟨p, hpT, hp0, hpe, hpA⟩ := hwalk_f (g - r) j
          have hpe' : p (Fin.last (g - r)) = f i := hpe.trans (congrArg f (Fin.ext (by
            dsimp only
            have hmod : (i.val + r) % g = j.val := by
              by_cases hle : i.val ≤ j.val
              · have h1 : r = j.val - i.val := by
                  dsimp only [r]; rw [show j.val + g - i.val = (j.val - i.val) + g by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt j.isLt]
              · have h1 : r = j.val + g - i.val := by dsimp only [r]; exact Nat.mod_eq_of_lt (by omega)
                rw [h1, show i.val + (j.val + g - i.val) = j.val + g by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            rw [← hmod, Nat.mod_add_mod, show i.val + r + (g - r) = i.val + g by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])))
          let q : Fin (g - r + 2 + 1) → Fin n := Fin.cons (f i) (Fin.cons x p)
          have hq2 : q (Fin.succ (Fin.succ 0)) = f j := by
            dsimp only [q]; rw [Fin.cons_succ, Fin.cons_succ, hp0]
          exact hno_short (g - r + 2) (by omega) (by omega)
            ⟨q, fun s => Fin.cases (hf_T i) (fun s' => Fin.cases hxT hpT s') s,
             by simp [q, hpe'],
             fun s => Fin.cases hix (fun s' => Fin.cases (by
               change D.adj (q (Fin.succ 0)) (q (Fin.succ (Fin.succ 0))) = true
               rw [hq2]; exact hxj) (fun m => by simpa [q] using hpA m) s') s⟩
        obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < Ax.card)
        obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < Bx.card)
        have hBx_sub : ∀ i ∈ Ax, Bx ⊆ ({⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩,
            ⟨(i.val + 2) % g, Nat.mod_lt _ (by omega)⟩} : Finset (Fin g)) := fun i hi j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hstep12 i hi j hj with h1 | h2
          · left; apply Fin.ext; dsimp
            by_cases hle : i.val ≤ j.val
            · rw [show j.val + g - i.val = (j.val - i.val) + g by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at h1
              rw [show i.val + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
            · rw [Nat.mod_eq_of_lt (by omega)] at h1
              have : i.val + 1 = g ∧ j.val = 0 := by omega
              rw [this.1, this.2, Nat.mod_self]
          · right; apply Fin.ext; dsimp
            by_cases hle : i.val ≤ j.val
            · rw [show j.val + g - i.val = (j.val - i.val) + g by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at h2
              rw [show i.val + 2 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
            · rw [Nat.mod_eq_of_lt (by omega)] at h2
              have : i.val + 2 = j.val + g := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hAx_sub : Ax ⊆ ({⟨(j0.val + g - 1) % g, Nat.mod_lt _ (by omega)⟩,
            ⟨(j0.val + g - 2) % g, Nat.mod_lt _ (by omega)⟩} : Finset (Fin g)) := fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hstep12 i hi j0 hj0 with h1 | h2
          · left; apply Fin.ext; dsimp
            by_cases hle : i.val ≤ j0.val
            · rw [show j0.val + g - i.val = (j0.val - i.val) + g by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at h1
              rw [show j0.val + g - 1 = i.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · rw [Nat.mod_eq_of_lt (by omega)] at h1
              rw [show j0.val + g - 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
          · right; apply Fin.ext; dsimp
            by_cases hle : i.val ≤ j0.val
            · rw [show j0.val + g - i.val = (j0.val - i.val) + g by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at h2
              rw [show j0.val + g - 2 = i.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · rw [Nat.mod_eq_of_lt (by omega)] at h2
              rw [show j0.val + g - 2 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hA_le2 : Ax.card ≤ 2 := (Finset.card_le_card hAx_sub).trans (Finset.card_le_two)
        have hB_le2 : Bx.card ≤ 2 := (Finset.card_le_card (hBx_sub i0 hi0)).trans (Finset.card_le_two)
        have hsum_le3 : Ax.card + Bx.card ≤ 3 := by
          by_cases hA2 : Ax.card = 2
          · -- If `Ax.card = 2`, then `Ax` contains two distinct elements `i1 ≠ i2`, so `Bx ⊆ S(i1) ∩ S(i2)` has card `≤ 1`!
            obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < Ax.card)
            have hB_sub_inter : Bx ⊆
                ({⟨(i1.val + 1) % g, Nat.mod_lt _ (by omega)⟩, ⟨(i1.val + 2) % g, Nat.mod_lt _ (by omega)⟩} ∩
                 {⟨(i2.val + 1) % g, Nat.mod_lt _ (by omega)⟩, ⟨(i2.val + 2) % g, Nat.mod_lt _ (by omega)⟩} : Finset (Fin g)) :=
              Finset.subset_inter (hBx_sub i1 hi1) (hBx_sub i2 hi2)
            -- Show the intersection has cardinality ≤ 1 (since `g ≥ 3` and `i1 ≠ i2`!).
            have hinter_le1 : ({⟨(i1.val + 1) % g, Nat.mod_lt _ (by omega)⟩, ⟨(i1.val + 2) % g, Nat.mod_lt _ (by omega)⟩} ∩
                {⟨(i2.val + 1) % g, Nat.mod_lt _ (by omega)⟩, ⟨(i2.val + 2) % g, Nat.mod_lt _ (by omega)⟩} : Finset (Fin g)).card ≤ 1 := by
              by_contra hgt1
              -- Then the two 2-element sets must be equal!
              have hne_i1 : (⟨(i1.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) ≠
                  ⟨(i1.val + 2) % g, Nat.mod_lt _ (by omega)⟩ := fun heq => by
                have hv := congrArg Fin.val heq; dsimp at hv
                have h1 : (i1.val + 1) % g = ((i1.val + 1) % g + 1) % g := by
                  rw [Nat.mod_add_mod]; exact hv
                set m := (i1.val + 1) % g
                have hm : m < g := Nat.mod_lt _ (by omega)
                by_cases hmg : m + 1 < g
                · rw [Nat.mod_eq_of_lt hmg] at h1; omega
                · have : m + 1 = g := by omega
                  rw [this, Nat.mod_self] at h1; omega
              have hsub1 : ({⟨(i1.val + 1) % g, Nat.mod_lt _ (by omega)⟩, ⟨(i1.val + 2) % g, Nat.mod_lt _ (by omega)⟩} : Finset (Fin g)) ⊆
                  ({⟨(i2.val + 1) % g, Nat.mod_lt _ (by omega)⟩, ⟨(i2.val + 2) % g, Nat.mod_lt _ (by omega)⟩} : Finset (Fin g)) := by
                have hcard_inter : 2 ≤ ({⟨(i1.val + 1) % g, Nat.mod_lt _ (by omega)⟩, ⟨(i1.val + 2) % g, Nat.mod_lt _ (by omega)⟩} ∩
                    {⟨(i2.val + 1) % g, Nat.mod_lt _ (by omega)⟩, ⟨(i2.val + 2) % g, Nat.mod_lt _ (by omega)⟩} : Finset (Fin g)).card := by omega
                have heq_inter := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                  (by rw [Finset.card_pair hne_i1]; exact hcard_inter)
                exact heq_inter ▸ Finset.inter_subset_right
              have hmem1 := hsub1 (Finset.mem_insert_self _ _)
              have hmem2 := hsub1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem1 hmem2
              have hmod_inj : ∀ a b : Fin g, (a.val + 1) % g = (b.val + 1) % g → a = b := fun a b h => by
                apply Fin.ext
                by_cases ha : a.val + 1 < g <;> by_cases hb : b.val + 1 < g
                · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega
                · have : b.val + 1 = g := by omega
                  rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at h; omega
                · have : a.val + 1 = g := by omega
                  rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at h; omega
                · omega
              rcases hmem1 with h11 | h12
              · exact hi12 (hmod_inj i1 i2 h11)
              · rcases hmem2 with h21 | h22
                · -- `(i1+1) ≡ i2+2` and `(i1+2) ≡ i2+1` mod `g` ⇒ `2 ≡ 0` mod `g`, impossible since `g ≥ 3`!
                  have hc1 : (i1.val + 1 + 1) % g = (i2.val + 2 + 1) % g := by
                    rw [← Nat.mod_add_mod, h12, Nat.mod_add_mod]
                  rw [show i1.val + 1 + 1 = i1.val + 2 by omega, h21] at hc1
                  set m := (i2.val + 1) % g
                  have hm : m < g := Nat.mod_lt _ (by omega)
                  have hc2 : m = (m + 2) % g := by
                    dsimp only [m]; rw [Nat.mod_add_mod, show i2.val + 1 + 2 = i2.val + 2 + 1 by omega]; exact hc1
                  by_cases hm2 : m + 2 < g
                  · rw [Nat.mod_eq_of_lt hm2] at hc2; omega
                  · rw [show m + 2 = (m + 2 - g) + g by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)] at hc2; omega
                · have hc1 : (i1.val + 1) % g = (i2.val + 1) % g := by
                    have hsub : ((i1.val + 2) + (g - 1)) % g = ((i2.val + 2) + (g - 1)) % g := by
                      rw [← Nat.mod_add_mod, h22, Nat.mod_add_mod]
                    rw [show i1.val + 2 + (g - 1) = (i1.val + 1) + g by omega,
                      show i2.val + 2 + (g - 1) = (i2.val + 1) + g by omega,
                      Nat.add_mod_right, Nat.add_mod_right] at hsub
                    exact hsub
                  exact hi12 (hmod_inj i1 i2 hc1)
            have hB1 : Bx.card ≤ 1 := (Finset.card_le_card hB_sub_inter).trans hinter_le1
            omega
          · omega
        omega
  -- Now double-count arcs between `C` and `T \ C`!
  let m1 := ∑ c ∈ C, (D.inNbrs c \ T).card
  let m2 := ∑ c ∈ C, (D.outNbrs c \ T).card
  have hm1_le : m1 ≤ d * a := by
    have h1 : m1 ≤ ∑ v ∈ T, (D.inNbrs v \ T).card := Finset.sum_le_sum_of_subset hC_sub_T
    have h2 : ∑ v ∈ T, (D.inNbrs v \ T).card ≤ ∑ b ∈ B, (D.outNbrs b).card := by
      have hL : ∑ v ∈ T, (D.inNbrs v \ T).card = ∑ v ∈ T, ∑ b ∈ B, if D.adj b v = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [← Finset.card_filter]; congr 1; ext b
        simp only [Finset.mem_sdiff, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hbv, hbT⟩ => ⟨hin_from_B v hv b hbT hbv, hbv⟩,
          fun ⟨hbB, hbv⟩ => ⟨hbv, fun hbT => (Finset.mem_sdiff.mp hbT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hbB).1)⟩⟩
      rw [hL, Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.card_filter]
      exact Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    have h3 : ∑ b ∈ B, (D.outNbrs b).card = d * a := by
      rw [Finset.sum_congr rfl (fun b _ => outNbrs_card_of_reg hreg b), Finset.sum_const, smul_eq_mul, hB_card, mul_comm]
    omega
  have hm2_le : m2 ≤ d * a := by
    have h1 : m2 ≤ ∑ v ∈ T, (D.outNbrs v \ T).card := Finset.sum_le_sum_of_subset hC_sub_T
    have hbal : ∑ v ∈ T, (D.outNbrs v \ T).card = ∑ v ∈ T, (D.inNbrs v \ T).card := by
      have hsum_in : ∑ v ∈ T, (D.inNbrs v ∩ T).card = ∑ v ∈ T, (D.outNbrs v ∩ T).card := by
        have hL : ∑ v ∈ T, (D.inNbrs v ∩ T).card = ∑ v ∈ T, ∑ w ∈ T, if D.adj w v = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.card_filter]; congr 1; ext w
          simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hR : ∑ v ∈ T, (D.outNbrs v ∩ T).card = ∑ v ∈ T, ∑ w ∈ T, if D.adj v w = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.card_filter]; congr 1; ext w
          simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hL, hR, Finset.sum_comm]
      have hI := Finset.sum_congr (s₁ := T) (s₂ := T) rfl fun v _ => Finset.card_sdiff_add_card_inter (D.inNbrs v) T
      have hO := Finset.sum_congr (s₁ := T) (s₂ := T) rfl fun v _ => Finset.card_sdiff_add_card_inter (D.outNbrs v) T
      rw [Finset.sum_add_distrib] at hI hO
      have hdeg : ∑ v ∈ T, (D.inNbrs v).card = ∑ v ∈ T, (D.outNbrs v).card :=
        Finset.sum_congr rfl fun v _ => by rw [outNbrs_card_of_reg hreg v, inNbrs_card_of_reg hreg v]
      omega
    have h2 : ∑ v ∈ T, (D.inNbrs v \ T).card ≤ d * a := by
      have hL : ∑ v ∈ T, (D.inNbrs v \ T).card = ∑ v ∈ T, ∑ b ∈ B, if D.adj b v = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [← Finset.card_filter]; congr 1; ext b
        simp only [Finset.mem_sdiff, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hbv, hbT⟩ => ⟨hin_from_B v hv b hbT hbv, hbv⟩,
          fun ⟨hbB, hbv⟩ => ⟨hbv, fun hbT => (Finset.mem_sdiff.mp hbT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hbB).1)⟩⟩
      rw [hL, Finset.sum_comm]
      calc ∑ b ∈ B, ∑ v ∈ T, (if D.adj b v = true then 1 else 0)
          ≤ ∑ b ∈ B, (D.outNbrs b).card := Finset.sum_le_sum fun b _ => by
              rw [← Finset.card_filter]
              exact Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        _ = d * a := by rw [Finset.sum_congr rfl (fun b _ => outNbrs_card_of_reg hreg b), Finset.sum_const, smul_eq_mul, hB_card, mul_comm]
    omega
  -- Sum over `c ∈ C` of arcs between `C` and `T \ C`:
  have hcross_eq :
      (∑ c ∈ C, ((D.inNbrs c ∩ (T \ C)).card + (D.outNbrs c ∩ (T \ C)).card)) =
      ∑ x ∈ T \ C, ((D.inNbrs x ∩ C).card + (D.outNbrs x ∩ C).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm (∑ x ∈ T \ C, (D.inNbrs x ∩ C).card)]
    congr 1
    · have hL : ∑ c ∈ C, (D.inNbrs c ∩ (T \ C)).card = ∑ c ∈ C, ∑ x ∈ T \ C, if D.adj x c = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.card_filter]; congr 1; ext x
        simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hR : ∑ x ∈ T \ C, (D.outNbrs x ∩ C).card = ∑ x ∈ T \ C, ∑ c ∈ C, if D.adj x c = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.card_filter]; congr 1; ext c
        simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hL, hR, Finset.sum_comm]
    · have hL : ∑ c ∈ C, (D.outNbrs c ∩ (T \ C)).card = ∑ c ∈ C, ∑ x ∈ T \ C, if D.adj c x = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.card_filter]; congr 1; ext x
        simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hR : ∑ x ∈ T \ C, (D.inNbrs x ∩ C).card = ∑ x ∈ T \ C, ∑ c ∈ C, if D.adj c x = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.card_filter]; congr 1; ext c
        simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hL, hR, Finset.sum_comm]
  have hcross_ge : 2 * (d - 1) * g ≤
      (∑ c ∈ C, ((D.inNbrs c ∩ (T \ C)).card + (D.outNbrs c ∩ (T \ C)).card)) + m1 + m2 := by
    have hpt : ∀ c ∈ C,
        (D.inNbrs c ∩ (T \ C)).card + (D.inNbrs c \ T).card + 1 = d ∧
        (D.outNbrs c ∩ (T \ C)).card + (D.outNbrs c \ T).card + 1 = d := fun c hc => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      have hpart : ∀ X : Finset (Fin n), (X ∩ (T \ C)).card + (X \ T).card + (X ∩ C).card = X.card := fun X => by
        have h1 := Finset.card_sdiff_add_card_inter X T
        have h2 : X ∩ T = (X ∩ (T \ C)) ∪ (X ∩ C) := by
          ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨hyX, hyT⟩ => by by_cases hyC : y ∈ C; exact Or.inr ⟨hyX, hyC⟩; exact Or.inl ⟨hyX, hyT, hyC⟩,
            by rintro (⟨hyX, hyT, _⟩ | ⟨hyX, hyC⟩); exact ⟨hyX, hyT⟩; exact ⟨hyX, hC_sub_T hyC⟩⟩
        have hd : Disjoint (X ∩ (T \ C)) (X ∩ C) :=
          Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
        rw [h2, Finset.card_union_of_disjoint hd] at h1; omega
      have hI := hpart (D.inNbrs (f i)); rw [(hC_deg i).2, inNbrs_card_of_reg hreg (f i)] at hI
      have hO := hpart (D.outNbrs (f i)); rw [(hC_deg i).1, outNbrs_card_of_reg hreg (f i)] at hO
      exact ⟨hI, hO⟩
    have hsum : ∑ c ∈ C, ((D.inNbrs c ∩ (T \ C)).card + (D.outNbrs c ∩ (T \ C)).card +
        (D.inNbrs c \ T).card + (D.outNbrs c \ T).card) = ∑ _c ∈ C, (2 * (d - 1)) :=
      Finset.sum_congr rfl fun c hc => by have := hpt c hc; omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hC_card] at hsum
    change (∑ c ∈ C, (D.inNbrs c ∩ (T \ C)).card) + (∑ c ∈ C, (D.outNbrs c ∩ (T \ C)).card) + m1 + m2 =
      g * (2 * (d - 1)) at hsum
    rw [Finset.sum_add_distrib]; nlinarith
  have hcross_le : ∑ x ∈ T \ C, ((D.inNbrs x ∩ C).card + (D.outNbrs x ∩ C).card) ≤ d * (T \ C).card := by
    calc _ ≤ ∑ _x ∈ T \ C, d := Finset.sum_le_sum hx_bd
      _ = d * (T \ C).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hT_split : (T \ C).card + g = T.card := by
    have := Finset.card_sdiff_add_card_eq_card hC_sub_T; rw [hC_card] at this; exact this
  have h3d : (3 * d - 2) * g ≤ d * T.card + 2 * d * a := by
    have hstep : 2 * (d - 1) * g ≤ d * (T \ C).card + 2 * d * a := by
      dsimp only [m1, m2] at hcross_ge hm1_le hm2_le
      linarith [hcross_ge, hcross_eq, hcross_le, hm1_le, hm2_le]
    have hmul : 2 * (d - 1) * g + d * g = (3 * d - 2) * g := by
      have : 2 * (d - 1) + d = 3 * d - 2 := by omega
      rw [← Nat.add_mul, this]
    have hTmul : d * (T \ C).card + d * g = d * T.card := by rw [← Nat.mul_add, hT_split]
    omega
  exact (Nat.mul_le_mul_left (3 * d - 2) hg_ge).trans h3d

/-! ### Section 1.5 — All-`n` `4`-Regular `QFree(2)` `HallPred` & `|B_2^-| ≥ 8` (`V55` Thm 5D) -/

/-- Self-contained `δ^- ≤ 3` `QFree(2)` Reverse `SNC` Lemma (`V55` Lemma 5.1):
    every finite nonempty `QFree(2)` digraph `H` with `δ^-(H) ≤ 3` has `∃ u, 2 * d^-(u) ≤ |B_2^-(u)|`. -/
private lemma deltaInLe3_qfree2_exists_twoBall {n : ℕ} (hn : 0 < n) (H : OrientedDigraph n)
    (hfree : ¬H.hasDirectedCycleLe 2) (hmin_le : ∃ u : Fin n, (H.inNbrs u).card ≤ 3) :
    ∃ u : Fin n, 2 * (H.inNbrs u).card ≤ (H.kInBall 2 u).card := by
  obtain ⟨u, _, hu_min⟩ := Finset.exists_min_image Finset.univ (fun x => (H.inNbrs x).card)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hu_le3 : (H.inNbrs u).card ≤ 3 := by
    obtain ⟨w, hw⟩ := hmin_le; exact (hu_min w (Finset.mem_univ w)).trans hw
  have hB2_eq : ∀ w : Fin n,
      (H.kInBall 2 w).card = (H.inNbrs w).card + ((H.inNbrs w).biUnion H.inNbrs \ H.inNbrs w).card := by
    intro w
    have hsub : H.inNbrs w ⊆ H.kInBall 2 w := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (H.cumBall_eq_true_iff 2 x w).mpr ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩
    have heq : H.kInBall 2 w = H.inNbrs w ∪ ((H.inNbrs w).biUnion H.inNbrs \ H.inNbrs w) := by
      ext x; simp only [OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
        OrientedDigraph.inNbrs]
      constructor
      · rintro ⟨t, ht1, ht2, hw⟩
        have h12 : t = 1 ∨ t = 2 := by omega
        rcases h12 with rfl | rfl
        · rcases hw with ⟨z, hxz, hzw⟩; change z = w at hzw; subst z; exact Or.inl hxz
        · rcases hw with ⟨y, hxy, ⟨z, hyz, hzw⟩⟩; change z = w at hzw; subst z
          by_cases hxw : H.adj x w = true
          · exact Or.inl hxw
          · exact Or.inr ⟨⟨y, hyz, hxy⟩, hxw⟩
      · rintro (hxw | ⟨⟨y, hyw, hxy⟩, _⟩)
        · exact ⟨1, le_rfl, by omega, ⟨w, hxw, rfl⟩⟩
        · exact ⟨2, by omega, le_rfl, ⟨y, hxy, ⟨w, hyw, rfl⟩⟩⟩
    rw [heq, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  set r := (H.inNbrs u).card
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 | hr3
  · exact ⟨u, by omega⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hr1
    have ha_mem : a ∈ H.inNbrs u := by rw [ha]; exact Finset.mem_singleton_self a
    have hau : H.adj a u = true := (Finset.mem_filter.mp ha_mem).2
    have ha_in : 1 ≤ (H.inNbrs a).card := by have := hu_min a (Finset.mem_univ a); omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp ha_in
    have hba : H.adj b a = true := (Finset.mem_filter.mp hb).2
    have hbu : b ≠ u := fun heq => by
      subst b; exact hfree ⟨2, by omega, le_rfl, u, ⟨a, hba, ⟨u, hau, rfl⟩⟩⟩
    have hba_ne : b ≠ a := fun heq => by subst heq; rw [H.irrefl] at hba; cases hba
    have hb_notI : b ∉ H.inNbrs u := by rw [ha, Finset.mem_singleton]; exact hba_ne
    have hb_mem : b ∈ (H.inNbrs u).biUnion H.inNbrs \ H.inNbrs u :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, ha.symm ▸ Finset.mem_singleton_self a, hb⟩, hb_notI⟩
    have hcard : 1 ≤ ((H.inNbrs u).biUnion H.inNbrs \ H.inNbrs u).card := Finset.card_pos.mpr ⟨b, hb_mem⟩
    refine ⟨u, ?_⟩; rw [hB2_eq u]; omega
  · -- `r = 2`: `I(u)` has a source `a` (by `QFree(2)`), so `I(a) ⊆ I(I(u)) \ I(u)` has card ≥ 2!
    obtain ⟨a, haI, ha_src⟩ := qfree_small_set_exists_sink H.rev (H.rev_not_hasDirectedCycleLe hfree)
      (H.inNbrs u) (Finset.card_pos.mp (by omega)) (by omega)
    have hsub : H.inNbrs a ⊆ (H.inNbrs u).biUnion H.inNbrs \ H.inNbrs u := fun x hx => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haI, hx⟩, fun hxI => ?_⟩
      have hx_in : x ∈ H.rev.outNbrs a ∩ H.inNbrs u :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, hxI⟩
      rw [ha_src] at hx_in; exact Finset.notMem_empty x hx_in
    have hle := (hu_min a (Finset.mem_univ a)).trans (Finset.card_le_card hsub)
    refine ⟨u, ?_⟩; rw [hB2_eq u]; omega
  · -- `r = 3`: if `u` fails, `H[I(u)]` is a 3-cycle `a → b → c → a`, `|T| = 2`, and `a` succeeds!
    by_cases hu_ok : 6 ≤ (H.kInBall 2 u).card
    · exact ⟨u, by omega⟩
    · let Iu := H.inNbrs u
      have hIu_card : Iu.card = 3 := hr3
      let Tu := Iu.biUnion H.inNbrs \ Iu
      have hTu_le2 : Tu.card ≤ 2 := by dsimp only [Tu, Iu]; rw [hB2_eq u] at hu_ok; omega
      have hIu_in_ge1 : ∀ x ∈ Iu, 1 ≤ (H.inNbrs x ∩ Iu).card := fun x hx => by
        have hsub : H.inNbrs x \ Tu ⊆ H.inNbrs x ∩ Iu := fun y hy => by
          obtain ⟨hyx, hyT⟩ := Finset.mem_sdiff.mp hy
          refine Finset.mem_inter.mpr ⟨hyx, ?_⟩
          by_contra hyI; exact hyT (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hyx⟩, hyI⟩)
        have h1 := Finset.card_sdiff_add_card_inter (H.inNbrs x) Tu
        have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.inNbrs x) (s₂ := Tu))
        have h3 := Finset.card_le_card hsub
        have hdeg : 3 ≤ (H.inNbrs x).card := by have := hu_min x (Finset.mem_univ x); omega
        omega
      -- Since `|Iu| = 3` and `H` is `QFree(2)`, `∑_{x ∈ Iu} |inNbrs x ∩ Iu| ≤ 3`, so every `x ∈ Iu` has
      -- `|inNbrs x ∩ Iu| = 1`, `|H.inNbrs x| = 3`, `Tu.card = 2`, and `Tu ⊆ H.inNbrs x`!
      have hsum_Iu_le3 : ∑ x ∈ Iu, (H.inNbrs x ∩ Iu).card ≤ 3 := by
        have h2sum : 2 * ∑ x ∈ Iu, (H.inNbrs x ∩ Iu).card =
            ∑ x ∈ Iu, ∑ y ∈ Iu, ((if H.adj y x = true then 1 else 0) + (if H.adj x y = true then 1 else 0)) := by
          have hL : ∑ x ∈ Iu, (H.inNbrs x ∩ Iu).card = ∑ x ∈ Iu, ∑ y ∈ Iu, if H.adj y x = true then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.card_filter]; congr 1; ext y
            simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          simp_rw [Finset.sum_add_distrib]
          rw [hL, Finset.sum_comm (f := fun x y => if H.adj x y = true then 1 else 0)]; ring
        have hle_pairs : ∑ x ∈ Iu, ∑ y ∈ Iu,
            ((if H.adj y x = true then 1 else 0) + (if H.adj x y = true then 1 else 0)) ≤
            ∑ x ∈ Iu, ∑ y ∈ Iu, if x = y then 0 else 1 := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          by_cases hxy : x = y
          · subst hxy; simp [H.irrefl]
          · simp only [hxy, ↓reduceIte]
            by_cases h1 : H.adj y x = true
            · have h2 := H.antisymm y x h1; simp [h1, h2]
            · by_cases h2 : H.adj x y = true <;> simp [h1, h2]
        have hcard_pairs : ∑ x ∈ Iu, ∑ y ∈ Iu, (if x = y then 0 else 1) = Iu.card * (Iu.card - 1) := by
          have hpt : ∀ x ∈ Iu, ∑ y ∈ Iu, (if x = y then 0 else 1) = Iu.card - 1 := fun x hx => by
            have := Finset.add_sum_erase Iu (fun y => if x = y then 0 else 1) hx
            simp only [↓reduceIte, zero_add] at this
            rw [← this, Finset.sum_congr rfl (fun y hy => ite_eq_right (fun h => absurd h.symm (Finset.mem_erase.mp hy).1)),
              Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hx]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
        rw [hcard_pairs, hIu_card] at hle_pairs; omega
      have hIu_in_eq1 : ∀ x ∈ Iu, (H.inNbrs x ∩ Iu).card = 1 := fun x hx => by
        have hge : ∑ y ∈ Iu, 1 ≤ ∑ y ∈ Iu, (H.inNbrs y ∩ Iu).card := Finset.sum_le_sum hIu_in_ge1
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hIu_card] at hge
        have hsum3 : ∑ y ∈ Iu, (H.inNbrs y ∩ Iu).card = 3 := by omega
        exact (Finset.sum_eq_sum_iff_of_le (fun y hy => hIu_in_ge1 y hy)).mp
          (by simpa [Finset.sum_const, hIu_card] using hsum3.symm) x hx |>.symm
      obtain ⟨a, haIu⟩ := Finset.card_pos.mp (by omega : 0 < Iu.card)
      obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by rw [hIu_in_eq1 a haIu]; omega : 0 < (H.inNbrs a ∩ Iu).card)
      have hcIu : c ∈ Iu := (Finset.mem_inter.mp hc_mem).2
      have hca : H.adj c a = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hc_mem).1).2
      -- Every `x ∈ Iu` has `H.inNbrs x \ Iu = Tu`, `Tu.card = 2`, and `(H.inNbrs x).card = 3`!
      have hx_struct : ∀ x ∈ Iu, (H.inNbrs x).card = 3 ∧ Tu ⊆ H.inNbrs x ∧ H.inNbrs x \ Iu = Tu := fun x hx => by
        have hsub : H.inNbrs x \ Iu ⊆ Tu := fun t ht =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩
        have h1 := Finset.card_sdiff_add_card_inter (H.inNbrs x) Iu
        have h2 := Finset.card_le_card hsub
        have h3 := hu_min x (Finset.mem_univ x)
        have h4 := hIu_in_eq1 x hx
        have heq : H.inNbrs x \ Iu = Tu := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact ⟨by omega, heq ▸ Finset.sdiff_subset, heq⟩
      have ha_deg : (H.inNbrs a).card = 3 := (hx_struct a haIu).1
      -- Now `H.inNbrs a = {c} ∪ Tu`, and `c` has ZERO out-neighbors in `H.inNbrs a` (`c` is a sink of `H[H.inNbrs a]`)!
      have hc_in_Ia : c ∈ H.inNbrs a := (Finset.mem_inter.mp hc_mem).1
      have hc_not_to_Ia : ∀ y ∈ H.inNbrs a, H.adj c y = false := fun y hy => by
        by_cases hyc : y = c
        · rw [hyc]; exact H.irrefl c
        · have hyTu : y ∈ Tu := by
            by_cases hyI : y ∈ Iu
            · exfalso
              have h1 := Finset.card_eq_one.mp (hIu_in_eq1 a haIu)
              obtain ⟨z, hz⟩ := h1
              have hcy : c = y := by
                have hc1 : c = z := Finset.mem_singleton.mp (hz ▸ hc_mem)
                have hy1 : y = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_inter.mpr ⟨hy, hyI⟩)
                exact hc1.trans hy1.symm
              exact hyc hcy.symm
            · exact (hx_struct a haIu).2.2 ▸ Finset.mem_sdiff.mpr ⟨hy, hyI⟩
          have hyc_adj : H.adj y c = true := (Finset.mem_filter.mp ((hx_struct c hcIu).2.1 hyTu)).2
          exact H.antisymm y c hyc_adj
      -- Hence `H[H.inNbrs a]` has at most 2 vertices with in-degree ≥ 1 inside `H.inNbrs a`?
      -- Even simpler: `H.inNbrs a` has NO directed cycle of length 3 (actually `c` has out-degree 0 in `H.inNbrs a`,
      -- so `∑_{x ∈ H.inNbrs a} |inNbrs x ∩ H.inNbrs a| ≤ 2`, meaning some `x ∈ H.inNbrs a` has `inNbrs x ∩ H.inNbrs a = ∅`!)
      have hex_src : ∃ x ∈ H.inNbrs a, (H.inNbrs x ∩ H.inNbrs a) = ∅ := by
        -- `H.inNbrs a \ {c}` has size 2 (`QFree(2)`), so it has a source `x` inside `H.inNbrs a \ {c}`,
        -- and since `c` sends NO arcs into `H.inNbrs a`, `x` is a source of ALL of `H.inNbrs a`!
        have hrem_card : (H.inNbrs a \ {c}).card = 2 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hc_in_Ia)
          rw [Finset.card_singleton, ha_deg] at this; omega
        obtain ⟨x, hxR, hx_src⟩ := qfree_small_set_exists_sink H.rev (H.rev_not_hasDirectedCycleLe hfree)
          (H.inNbrs a \ {c}) (Finset.card_pos.mp (by omega)) (by omega)
        refine ⟨x, (Finset.mem_sdiff.mp hxR).1, Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_⟩
        obtain ⟨hyx, hya⟩ := Finset.mem_inter.mp hy
        have hxy : H.adj y x = true := (Finset.mem_filter.mp hyx).2
        by_cases hyc : y = c
        · subst hyc; rw [hc_not_to_Ia x (Finset.mem_sdiff.mp hxR).1] at hxy; cases hxy
        · have hyR : y ∈ H.inNbrs a \ {c} := Finset.mem_sdiff.mpr ⟨hya, Finset.notMem_singleton.mpr hyc⟩
          have : y ∈ H.rev.outNbrs x ∩ (H.inNbrs a \ {c}) :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hyR⟩
          rw [hx_src] at this; exact Finset.notMem_empty y this
      obtain ⟨x, hxa, hx_disj⟩ := hex_src
      have hsub_a : H.inNbrs x ⊆ (H.inNbrs a).biUnion H.inNbrs \ H.inNbrs a := fun y hy =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxa, hy⟩, fun hya => by
          have : y ∈ H.inNbrs x ∩ H.inNbrs a := Finset.mem_inter.mpr ⟨hy, hya⟩
          rw [hx_disj] at this; exact Finset.notMem_empty y this⟩
      have hx_deg : 3 ≤ (H.inNbrs x).card := by have := hu_min x (Finset.mem_univ x); omega
      have hcard_a : 3 ≤ ((H.inNbrs a).biUnion H.inNbrs \ H.inNbrs a).card := hx_deg.trans (Finset.card_le_card hsub_a)
      refine ⟨a, ?_⟩; rw [hB2_eq a, ha_deg]; omega

/-- **All-`n` `4`-Regular `QFree(2)` `HallPred` & `|B_2^-| ≥ 8` Theorem (`V55` Thm 5D):**
    Every finite nonempty doubly `4`-regular `QFree(2)` digraph `D` has a vertex `v` satisfying
    `HallPredAt D v` and `8 ≤ (D.kInBall 2 v).card`! -/
theorem fourRegular_qfree2_hallPred {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 2) (hreg : D.DoublyRegular 4) :
    ∃ v : Fin n, HallPredAt D v ∧ 8 ≤ (D.kInBall 2 v).card := by
  -- Step 0: Reduce to a strongly connected component `C` (where `outNbrs`/`inNbrs` match `D`!).
  suffices hsc : ∀ (m : ℕ) (G : OrientedDigraph m), 0 < m → ¬G.hasDirectedCycleLe 2 →
      G.DoublyRegular 4 → (∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b) →
      ∃ v : Fin m, HallPredAt G v ∧ 8 ≤ (G.kInBall 2 v).card by
    obtain ⟨C, hCne, hCout, hCin, hGreg, hGsc⟩ := dRegular_exists_sc_component hn D hreg
    let eC : Fin C.card ≃ C := C.equivFin.symm
    let G : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).val)
    obtain ⟨v0, hHall0, hB20⟩ := hsc C.card G hCne.card_pos
      (inducedDigraph_not_hasDirectedCycleLe D (fun i => (eC i).val) hfree) hGreg hGsc
    refine ⟨(eC v0).1, ?_, ?_⟩
    · intro S hS
      let S' : Finset (Fin C.card) := Finset.univ.filter fun a => (eC a).1 ∈ S
      have hS'_sub : S' ⊆ G.inNbrs v0 := fun a ha => by
        have haI := hS (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp haI).2⟩
      have hS_card : S.card = S'.card := by
        refine Finset.card_bij (fun x hx => eC.symm ⟨x, hCin (eC v0).1 (eC v0).2 x (Finset.mem_filter.mp (hS hx)).2⟩)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩)
          (fun x₁ hx₁ x₂ hx₂ heq => by have := congrArg (fun a => (eC a).1) heq; simpa using this)
          (fun a ha => ⟨(eC a).1, (Finset.mem_filter.mp ha).2, by simp⟩)
      have hT_le : (S'.biUnion G.inNbrs \ G.inNbrs v0).card ≤ (S.biUnion D.inNbrs \ D.inNbrs (eC v0).1).card := by
        refine Finset.card_le_card_of_injOn (fun a => (eC a).1) (fun a ha => ?_)
          (fun _ _ _ _ h => eC.injective (Subtype.ext h))
        obtain ⟨haU, haNot⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨b, hbS', hab⟩ := Finset.mem_biUnion.mp haU
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eC b).1, (Finset.mem_filter.mp hbS').2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩⟩, fun hbad => haNot ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hbad).2⟩
      exact (hS_card.le.trans (hHall0 S' hS'_sub)).trans hT_le
    · refine hB20.trans (Finset.card_le_card_of_injOn (fun a => (eC a).1) (fun a ha => ?_)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h)))
      obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 2 a v0).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 (eC a).1 (eC v0).1).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D (fun i => (eC i).1) t a v0 hw⟩⟩
  -- Strongly connected 4-regular case!
  intro m G hm hfreeG hregG hscG
  by_contra hall; push Not at hall
  have hbad : ∀ v : Fin m, ¬HallPredAt G v := fun v hH => by
    have h2 := (k2_hypergraph_transversal_iff_hallPred G hfreeG v).2.2 hH
    have h4 := inNbrs_card_of_reg hregG v
    have hlt := hall v hH; omega
  -- Lemma 5.0: every Hall-violating `S ⊆ I(v)` has `∀ x ∈ S, 1 ≤ |I(x) ∩ S|`, hence `3 ≤ |S|`.
  have hviol_struct : ∀ v : Fin m, ∃ S ⊆ G.inNbrs v,
      (S.biUnion G.inNbrs \ G.inNbrs v).card < S.card ∧
      (∀ x ∈ S, 1 ≤ (G.inNbrs x ∩ S).card) ∧ 3 ≤ S.card := by
    intro v
    have hnot := hbad v; unfold HallPredAt at hnot; push Not at hnot
    obtain ⟨S, hSsub, hSlt⟩ := hnot
    let T := S.biUnion G.inNbrs \ G.inNbrs v
    have hin_ge1 : ∀ x ∈ S, 1 ≤ (G.inNbrs x ∩ S).card := fun x hx => by
      have hsub : G.inNbrs x ⊆ (G.inNbrs x ∩ S) ∪ (G.inNbrs v \ S) ∪ T := fun y hy => by
        by_cases hyI : y ∈ G.inNbrs v
        · by_cases hyS : y ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyS⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyI, hyS⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hy⟩, hyI⟩)
      have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hr := Finset.card_sdiff_add_card_eq_card hSsub
      have hdeg := inNbrs_card_of_reg hregG x; have hdegv := inNbrs_card_of_reg hregG v
      change T.card < S.card at hSlt
      omega
    have hS3 : 3 ≤ S.card := by
      by_contra hlt
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxS, hx_src⟩ := qfree_small_set_exists_sink G.rev (G.rev_not_hasDirectedCycleLe hfreeG)
        S hne (by omega)
      have h0 : (G.inNbrs x ∩ S).card = 0 := by
        have heq : G.inNbrs x ∩ S = G.rev.outNbrs x ∩ S := rfl
        rw [heq, hx_src, Finset.card_empty]
      have := hin_ge1 x hxS; omega
    exact ⟨S, hSsub, hSlt, hin_ge1, hS3⟩
  -- Step 1: Eliminate `|S| = 3` at every vertex `v`!
  have hno_size3 : ∀ v : Fin m, ∀ S ⊆ G.inNbrs v, (S.biUnion G.inNbrs \ G.inNbrs v).card < S.card → S.card ≠ 3 := by
    intro v S hSsub hSlt hS3
    let T := S.biUnion G.inNbrs \ G.inNbrs v
    have hT_le2 : T.card ≤ 2 := by dsimp only [T]; omega
    have hrem1 : (G.inNbrs v \ S).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hSsub; rw [inNbrs_card_of_reg hregG v, hS3] at this; omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem1
    have hw_in_Iv : w ∈ G.inNbrs v := (Finset.mem_sdiff.mp (hw_eq.symm ▸ Finset.mem_singleton_self w)).1
    have hw_not_S : w ∉ S := (Finset.mem_sdiff.mp (hw_eq.symm ▸ Finset.mem_singleton_self w)).2
    have hin_ge1 : ∀ x ∈ S, 1 ≤ (G.inNbrs x ∩ S).card := fun x hx => by
      have hsub : G.inNbrs x ⊆ (G.inNbrs x ∩ S) ∪ ({w} ∪ T) := fun y hy => by
        by_cases hyI : y ∈ G.inNbrs v
        · by_cases hyS : y ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hyI, hyS⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hy⟩, hyI⟩))
      have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      rw [Finset.card_singleton, inNbrs_card_of_reg hregG x] at hc; omega
    -- Exactly as in Lemma 5.1, `∑_{x ∈ S} |I(x) ∩ S| ≤ 3` forces `|I(x) ∩ S| = 1`, `|T| = 2`, and `{w} ∪ T ⊆ I(x)` ∀ `x ∈ S`!
    have hsum_S_le3 : ∑ x ∈ S, (G.inNbrs x ∩ S).card ≤ 3 := by
      have h2sum : 2 * ∑ x ∈ S, (G.inNbrs x ∩ S).card =
          ∑ x ∈ S, ∑ y ∈ S, ((if G.adj y x = true then 1 else 0) + (if G.adj x y = true then 1 else 0)) := by
        have hL : ∑ x ∈ S, (G.inNbrs x ∩ S).card = ∑ x ∈ S, ∑ y ∈ S, if G.adj y x = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.card_filter]; congr 1; ext y
          simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        simp_rw [Finset.sum_add_distrib]
        rw [hL, Finset.sum_comm (f := fun x y => if G.adj x y = true then 1 else 0)]; ring
      have hle_p : ∑ x ∈ S, ∑ y ∈ S, ((if G.adj y x = true then 1 else 0) + (if G.adj x y = true then 1 else 0)) ≤
          ∑ x ∈ S, ∑ y ∈ S, if x = y then 0 else 1 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
          by_cases hxy : x = y
          · subst hxy; simp [G.irrefl]
          · simp only [hxy, ↓reduceIte]
            by_cases h1 : G.adj y x = true
            · simp [h1, G.antisymm y x h1]
            · by_cases h2 : G.adj x y = true <;> simp [h1, h2]
      have hcp : ∑ x ∈ S, ∑ y ∈ S, (if x = y then 0 else 1) = S.card * (S.card - 1) := by
        have hpt : ∀ x ∈ S, ∑ y ∈ S, (if x = y then 0 else 1) = S.card - 1 := fun x hx => by
          have := Finset.add_sum_erase S (fun y => if x = y then 0 else 1) hx
          simp only [↓reduceIte, zero_add] at this
          rw [← this, Finset.sum_congr rfl (fun y hy => ite_eq_right (fun h => absurd h.symm (Finset.mem_erase.mp hy).1)),
            Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hx]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
      rw [hcp, hS3] at hle_p; omega
    have hS_in_eq1 : ∀ x ∈ S, (G.inNbrs x ∩ S).card = 1 := fun x hx => by
      have hge : ∑ y ∈ S, 1 ≤ ∑ y ∈ S, (G.inNbrs y ∩ S).card := Finset.sum_le_sum hin_ge1
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hS3] at hge
      have hsum3 : ∑ y ∈ S, (G.inNbrs y ∩ S).card = 3 := by omega
      exact (Finset.sum_eq_sum_iff_of_le hin_ge1).mp (by simpa [Finset.sum_const, hS3] using hsum3.symm) x hx |>.symm
    have hx_all : ∀ x ∈ S, insert w T ⊆ G.inNbrs x ∧ T.card = 2 := fun x hx => by
      have hsub : G.inNbrs x \ S ⊆ insert w T := fun y hy => by
        obtain ⟨hyx, hyS⟩ := Finset.mem_sdiff.mp hy
        by_cases hyI : y ∈ G.inNbrs v
        · have hyw : y = w := Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hyI, hyS⟩)
          rw [hyw]; exact Finset.mem_insert_self w T
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hyx⟩, hyI⟩)
      have hw_notT : w ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hw_in_Iv
      have h1 := Finset.card_sdiff_add_card_inter (G.inNbrs x) S
      rw [inNbrs_card_of_reg hregG x, hS_in_eq1 x hx] at h1
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hw_notT] at h2
      have heq : G.inNbrs x \ S = insert w T := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hw_notT]; omega)
      exact ⟨heq ▸ Finset.sdiff_subset, by omega⟩
    -- So `G.outNbrs w = insert v S` (all 4 out-arcs of `w` go to `S ∪ {v}`, hence zero to `T`!).
    have hw_out_eq : G.outNbrs w = insert v S := by
      have hv_notS : v ∉ S := fun hvS => by
        have hvI := (Finset.mem_filter.mp (hSsub hvS)).2; rw [G.irrefl] at hvI; cases hvI
      have hsub : insert v S ⊆ G.outNbrs w := fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw_in_Iv).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp ((hx_all y hyS).1 (Finset.mem_insert_self w T))).2⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hv_notS, hS3, outNbrs_card_of_reg hregG w])).symm
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by rw [hS_in_eq1 a haS]; omega : 0 < (G.inNbrs a ∩ S).card)
    have hcS : c ∈ S := (Finset.mem_inter.mp hc_mem).2
    have hca : G.adj c a = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hc_mem).1).2
    have hIa_eq : G.inNbrs a = insert c (insert w T) := by
      have hsub : insert c (insert w T) ⊆ G.inNbrs a :=
        Finset.insert_subset (Finset.mem_inter.mp hc_mem).1 (hx_all a haS).1
      have hc_not : c ∉ insert w T := by
        intro hc'; rcases Finset.mem_insert.mp hc' with rfl | hcT
        · exact hw_not_S hcS
        · exact (Finset.mem_sdiff.mp hcT).2 (hSsub hcS)
      have hw_notT : w ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hw_in_Iv
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem hc_not, Finset.card_insert_of_notMem hw_notT, (hx_all a haS).2, inNbrs_card_of_reg hregG a])).symm
    -- Show `G[G.inNbrs a]` is completely acyclic (hence NO `S_a ⊆ G.inNbrs a` has `δ^-(S_a) ≥ 1`, contradiction!).
    obtain ⟨Sa, hSa_sub, _, hSa_in1, hSa_ge3⟩ := hviol_struct a
    have hSa_ne : Sa.Nonempty := Finset.card_pos.mp (by omega)
    -- Every `x ∈ Sa ∩ T` has zero in-neighbors in `{c, w}`? Wait: `w` sends zero arcs to `T`, `c` sends zero arcs to `{w} ∪ T`!
    -- So any `t ∈ T` has `I(t) ∩ I(a) ⊆ T`! And `|T| = 2` (`QFree(2)`), so `Sa ∩ T` is acyclic!
    -- Wait: if `Sa ∩ T` is nonempty, it has a source `t*` in `Sa ∩ T`, which has NO in-neighbors in `I(a)` at all!
    by_cases hST : (Sa ∩ T).Nonempty
    · obtain ⟨t, htST, ht_src⟩ := qfree_small_set_exists_sink G.rev (G.rev_not_hasDirectedCycleLe hfreeG)
        (Sa ∩ T) hST ((Finset.card_le_card Finset.inter_subset_right).trans (hx_all a haS).2.le)
      obtain ⟨htSa, htT⟩ := Finset.mem_inter.mp htST
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (hSa_in1 t htSa)
      obtain ⟨hyt, hySa⟩ := Finset.mem_inter.mp hy
      have hy_adj : G.adj y t = true := (Finset.mem_filter.mp hyt).2
      have hyIa : y ∈ insert c (insert w T) := hIa_eq ▸ hSa_sub hySa
      rcases Finset.mem_insert.mp hyIa with hyc | hywT
      · -- `c → t`, contradicting `t → c` (since `T ⊆ I(c)`)!
        rw [hyc] at hy_adj
        have htc : G.adj t c = true := (Finset.mem_filter.mp ((hx_all c hcS).1 (Finset.mem_insert_of_mem htT))).2
        have := G.antisymm t c htc; rw [this] at hy_adj; cases hy_adj
      · rcases Finset.mem_insert.mp hywT with hyw | hyT
        · -- `w → t`, contradicting `G.outNbrs w = insert v S`!
          rw [hyw] at hy_adj
          have ht_out : t ∈ insert v S := hw_out_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_adj⟩
          rcases Finset.mem_insert.mp ht_out with htv | htS
          · -- `t = v`, contradicting `v ∉ I(a)` (`a → v` by `a ∈ S ⊆ I(v)`!)
            have hav : G.adj a v = true := (Finset.mem_filter.mp (hSsub haS)).2
            rw [htv] at htSa
            have hva : G.adj v a = true := (Finset.mem_filter.mp (hSa_sub htSa)).2
            have := G.antisymm a v hav; rw [this] at hva; cases hva
          · exact (Finset.mem_sdiff.mp htT).2 (hSsub htS)
        · have hyST : y ∈ G.rev.outNbrs t ∩ (Sa ∩ T) :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_adj⟩, Finset.mem_inter.mpr ⟨hySa, hyT⟩⟩
          rw [ht_src] at hyST; exact Finset.notMem_empty y hyST
    · -- `Sa ∩ T = ∅`, so `Sa ⊆ {c, w}`, contradicting `3 ≤ Sa.card`!
      have hsub2 : Sa ⊆ {c, w} := fun y hy => by
        have hyIa : y ∈ insert c (insert w T) := hIa_eq ▸ hSa_sub hy
        rcases Finset.mem_insert.mp hyIa with hyc | hywT
        · rw [hyc]; exact Finset.mem_insert_self c {w}
        · rcases Finset.mem_insert.mp hywT with hyw | hyT
          · rw [hyw]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
          · exact absurd ⟨y, Finset.mem_inter.mpr ⟨hy, hyT⟩⟩ hST
      have hc := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
  -- Step 2: Every `v` has `S_v = I(v)`, hence `|B_2^-(v)| ≤ 7` and `9 ≤ m`!
  have hB2_le7 : ∀ v : Fin m, (G.kInBall 2 v).card ≤ 7 := fun v => by
    obtain ⟨S, hSsub, hSlt, _, hS3⟩ := hviol_struct v
    have hS4 : S.card = 4 := by
      have hle := (Finset.card_le_card hSsub).trans (hregG.2 v).le
      have hne3 := hno_size3 v S hSsub hSlt; omega
    have hSeq : S = G.inNbrs v := Finset.eq_of_subset_of_card_le hSsub (by rw [hS4, inNbrs_card_of_reg hregG v])
    subst hSeq
    have hsub : G.inNbrs v ⊆ G.kInBall 2 v := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (G.cumBall_eq_true_iff 2 x v).mpr ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩
    have heq : G.kInBall 2 v = G.inNbrs v ∪ ((G.inNbrs v).biUnion G.inNbrs \ G.inNbrs v) := by
      ext x; simp only [OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
        OrientedDigraph.inNbrs]
      constructor
      · rintro ⟨t, ht1, ht2, hw⟩
        have h12 : t = 1 ∨ t = 2 := by omega
        rcases h12 with rfl | rfl
        · rcases hw with ⟨z, hxz, hzw⟩; change z = v at hzw; subst z; exact Or.inl hxz
        · rcases hw with ⟨y, hxy, ⟨z, hyz, hzw⟩⟩; change z = v at hzw; subst z
          by_cases hxv : G.adj x v = true
          · exact Or.inl hxv
          · exact Or.inr ⟨⟨y, hyz, hxy⟩, hxv⟩
      · rintro (hxv | ⟨⟨y, hyv, hxy⟩, _⟩)
        · exact ⟨1, le_rfl, by omega, ⟨v, hxv, rfl⟩⟩
        · exact ⟨2, by omega, le_rfl, ⟨y, hxy, ⟨v, hyv, rfl⟩⟩⟩
    rw [heq, Finset.card_union_of_disjoint Finset.disjoint_sdiff]; omega
  have hm9 : 9 ≤ m := by
    let v0 : Fin m := ⟨0, hm⟩
    have hd1 : Disjoint (G.inNbrs v0) (G.outNbrs v0) := Finset.disjoint_left.mpr fun x h1 h2 => by
      have ha1 := (Finset.mem_filter.mp h1).2; have ha2 := (Finset.mem_filter.mp h2).2
      rw [G.antisymm x v0 ha1] at ha2; cases ha2
    have hv_not : v0 ∉ G.inNbrs v0 ∪ G.outNbrs v0 := by
      simp only [Finset.mem_union, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.mem_filter,
        Finset.mem_univ, true_and, G.irrefl]; simp
    have hc := Finset.card_le_univ (insert v0 (G.inNbrs v0 ∪ G.outNbrs v0))
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hd1, outNbrs_card_of_reg hregG v0,
      inNbrs_card_of_reg hregG v0, Fintype.card_fin] at hc; omega
  -- Work in `G.rev` (4-regular, strongly connected, `QFree(2)`, `|B_2^+(v)| ≤ 7` ∀ `v`) so `outBdry`/`minFragment_ball_transfer` apply directly!
  let Gr := G.rev
  have hGr_reg : Gr.DoublyRegular 4 := ⟨hregG.2, hregG.1⟩
  have hGr_free : ¬Gr.hasDirectedCycleLe 2 := G.rev_not_hasDirectedCycleLe hfreeG
  have hGr_B2 : ∀ v : Fin m, (Gr.kOutBall 2 v).card ≤ 7 := fun v => by
    have heq : Gr.kOutBall 2 v = G.kInBall 2 v := by
      ext x; simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff]
      have hrev_w : ∀ t a b, Gr.hasWalk t a b ↔ G.hasWalk t b a := fun t => by
        induction t with
        | zero => intro a b; exact ⟨fun h => h.symm, fun h => h.symm⟩
        | succ t ih =>
            intro a b; constructor
            · rintro ⟨z, haz, hzb⟩; exact G.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
            · intro hw
              obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk G (t + 1) b a hw
              let fr : Fin (t + 2) → Fin m := fun i => f ⟨t + 1 - i.val, by omega⟩
              have hfr : ∀ i : Fin (t + 1), Gr.adj (fr i.castSucc) (fr i.succ) = true := fun i => by
                have h := hfa ⟨t - i.val, by omega⟩
                have h1 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).succ = ⟨t + 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).castSucc = ⟨t + 1 - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2] at h; exact h
              have hwr := hasWalk_of_fun Gr (t + 1) fr hfr
              have h0 : fr 0 = a := by simpa [fr, Fin.last] using hfl
              have hl : fr (Fin.last (t + 1)) = b := by simpa [fr] using hf0
              rwa [h0, hl] at hwr
      exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hrev_w t v x
    rw [heq]; exact hB2_le7 v
  -- Step 3: Minimum fragment `A` in `Gr` has `1 ≤ κ ≤ 3`!
  let Frags := Finset.univ.powerset.filter fun A : Finset (Fin m) => A.Nonempty ∧ (extSet Gr A).Nonempty
  have hFrags_ne : Frags.Nonempty := by
    let v0 : Fin m := ⟨0, hm⟩
    let F0 : Finset (Fin m) := insert v0 (Gr.outNbrs v0)
    have hF0_clos : outClos Gr F0 ⊆ insert v0 (Gr.kOutBall 2 v0) := fun x hx => by
      rcases Finset.mem_union.mp hx with hxF | hxO
      · rcases Finset.mem_insert.mp hxF with rfl | hx1
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Gr.cumBall_eq_true_iff 2 v0 x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx1).2, rfl⟩⟩⟩)
      · obtain ⟨y, hyF, hyx⟩ := Finset.mem_biUnion.mp hxO
        rcases Finset.mem_insert.mp hyF with rfl | hy1
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Gr.cumBall_eq_true_iff 2 v0 x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hyx).2, rfl⟩⟩⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Gr.cumBall_eq_true_iff 2 v0 x).mpr ⟨2, by omega, le_rfl,
              ⟨y, (Finset.mem_filter.mp hy1).2, ⟨x, (Finset.mem_filter.mp hyx).2, rfl⟩⟩⟩⟩)
    have hclos_le8 : (outClos Gr F0).card ≤ 8 :=
      (Finset.card_le_card hF0_clos).trans ((Finset.card_insert_le _ _).trans (by have := hGr_B2 v0; omega))
    have hext_ne : (extSet Gr F0).Nonempty := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (outClos Gr F0))
      rw [Finset.card_univ, Fintype.card_fin] at this
      change (extSet Gr F0).card + (outClos Gr F0).card = m at this
      exact Finset.card_pos.mp (by omega)
    exact ⟨F0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ⟨v0, Finset.mem_insert_self _ _⟩, hext_ne⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image Frags (fun A => (outBdry Gr A).card) hFrags_ne
  obtain ⟨hAne, hText_ne⟩ := (Finset.mem_filter.mp hA_mem).2
  set κ := (outBdry Gr A).card
  have hκ_le3 : κ ≤ 3 := by
    let v0 : Fin m := ⟨0, hm⟩
    let F0 : Finset (Fin m) := insert v0 (Gr.outNbrs v0)
    have hF0_mem : F0 ∈ Frags := by
      have hF0_clos : outClos Gr F0 ⊆ insert v0 (Gr.kOutBall 2 v0) := fun x hx => by
        rcases Finset.mem_union.mp hx with hxF | hxO
        · rcases Finset.mem_insert.mp hxF with rfl | hx1
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Gr.cumBall_eq_true_iff 2 v0 x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx1).2, rfl⟩⟩⟩)
        · obtain ⟨y, hyF, hyx⟩ := Finset.mem_biUnion.mp hxO
          rcases Finset.mem_insert.mp hyF with rfl | hy1
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Gr.cumBall_eq_true_iff 2 v0 x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hyx).2, rfl⟩⟩⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Gr.cumBall_eq_true_iff 2 v0 x).mpr ⟨2, by omega, le_rfl,
                ⟨y, (Finset.mem_filter.mp hy1).2, ⟨x, (Finset.mem_filter.mp hyx).2, rfl⟩⟩⟩⟩)
      have hclos_le8 : (outClos Gr F0).card ≤ 8 :=
        (Finset.card_le_card hF0_clos).trans ((Finset.card_insert_le _ _).trans (by have := hGr_B2 v0; omega))
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (outClos Gr F0))
      rw [Finset.card_univ, Fintype.card_fin] at this
      change (extSet Gr F0).card + (outClos Gr F0).card = m at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        ⟨v0, Finset.mem_insert_self _ _⟩, Finset.card_pos.mp (by omega)⟩
    have hF0_b : (outBdry Gr F0).card ≤ 3 := by
      have hsub : outBdry Gr F0 ⊆ Gr.kOutBall 2 v0 \ Gr.outNbrs v0 := fun x hx => by
        obtain ⟨hxO, hxNot⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨y, hyF, hyx⟩ := Finset.mem_biUnion.mp hxO
        refine Finset.mem_sdiff.mpr ⟨?_, fun hx1 => hxNot (Finset.mem_insert_of_mem hx1)⟩
        rcases Finset.mem_insert.mp hyF with rfl | hy1
        · exact absurd (Finset.mem_insert_of_mem hyx) hxNot
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Gr.cumBall_eq_true_iff 2 v0 x).mpr ⟨2, by omega, le_rfl,
              ⟨y, (Finset.mem_filter.mp hy1).2, ⟨x, (Finset.mem_filter.mp hyx).2, rfl⟩⟩⟩⟩
      have h1 : Gr.outNbrs v0 ⊆ Gr.kOutBall 2 v0 := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Gr.cumBall_eq_true_iff 2 v0 x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩
      have h2 := Finset.card_sdiff_add_card_eq_card h1
      have h3 := hGr_B2 v0; have h4 := outNbrs_card_of_reg hGr_reg v0; have h5 := Finset.card_le_card hsub
      omega
    exact (hA_min F0 hF0_mem).trans hF0_b
  have hκ_ge1 : 1 ≤ κ := by
    by_contra h0; have hB0 : outBdry Gr A = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨a, haA⟩ := hAne; obtain ⟨t, htT⟩ := hText_ne
    have hat : a ≠ t := fun h => by subst h; exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_left _ haA)
    obtain ⟨L, hL1, hw⟩ := hscG t a hat.symm
    obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk G L t a hw
    -- Walk backwards from `a ∈ A` to `t ∉ A` in `Gr`: first exit from `A` lands in `outBdry Gr A`!
    have hexit : ∃ j : Fin L, f j.succ ∈ A ∧ f j.castSucc ∉ A := by
      by_contra hnone; push Not at hnone
      have hind : ∀ r : ℕ, (hr : r ≤ L) → f ⟨L - r, by omega⟩ ∈ A := fun r => by
        induction r with
        | zero => intro _; simpa [Fin.last] using hfl.symm ▸ haA
        | succ r ih =>
            intro hr
            have hprev := ih (by omega)
            have h := hnone ⟨L - (r + 1), by omega⟩
            have h1 : (⟨L - (r + 1), by omega⟩ : Fin L).succ = ⟨L - r, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1] at h; exact h hprev
      have htA : t ∈ A := by simpa [hf0] using hind L le_rfl
      exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_left _ htA)
    obtain ⟨j, hjA, hjnA⟩ := hexit
    have hmem : f j.castSucc ∈ outBdry Gr A :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f j.succ, hjA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa j⟩⟩, hjnA⟩
    rw [hB0] at hmem; exact Finset.notMem_empty _ hmem
  -- `|extSet Gr A| ≥ κ` (every `x ∈ extSet Gr A` has `inDeg` in `extSet Gr A` ≥ `4 - κ`!).
  have hT_ge_κ : κ ≤ (extSet Gr A).card := by
    have hT_in : ∀ x ∈ extSet Gr A, 4 - κ ≤ (Gr.inNbrs x ∩ extSet Gr A).card := fun x hx => by
      have hsub : Gr.inNbrs x \ outBdry Gr A ⊆ Gr.inNbrs x ∩ extSet Gr A := fun y hy => by
        obtain ⟨hyI, hyB⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_inter.mpr ⟨hyI, ?_⟩
        by_contra hyT
        have hyC : y ∈ outClos Gr A := by by_contra hnc; exact hyT (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnc⟩)
        rcases Finset.mem_union.mp hyC with hyA | hyO
        · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨y, hyA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyI).2⟩⟩))
        · by_cases hyA : y ∈ A
          · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨y, hyA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyI).2⟩⟩))
          · exact hyB (Finset.mem_sdiff.mpr ⟨hyO, hyA⟩)
      have h1 := Finset.card_sdiff_add_card_inter (Gr.inNbrs x) (outBdry Gr A)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Gr.inNbrs x) (s₂ := outBdry Gr A))
      have h3 := Finset.card_le_card hsub
      have hdeg := inNbrs_card_of_reg hGr_reg x
      omega
    by_cases hκ3 : κ = 3
    · -- `δ^-(Gr[T]) ≥ 1` and `QFree(2)` forces `|T| ≥ 3 = κ`!
      by_contra hlt
      obtain ⟨x, hxT, hx_src⟩ := qfree_small_set_exists_sink Gr.rev (Gr.rev_not_hasDirectedCycleLe hGr_free)
        (extSet Gr A) hText_ne (by omega)
      have h0 : (Gr.inNbrs x ∩ extSet Gr A).card = 0 := by
        have heq : Gr.inNbrs x ∩ extSet Gr A = Gr.rev.outNbrs x ∩ extSet Gr A := rfl
        rw [heq, hx_src, Finset.card_empty]
      have := hT_in x hxT; omega
    · obtain ⟨x, hxT⟩ := hText_ne
      have h1 := hT_in x hxT
      have h2 : (Gr.inNbrs x ∩ extSet Gr A).card + 1 ≤ (extSet Gr A).card := by
        have hnot : x ∉ Gr.inNbrs x ∩ extSet Gr A := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2; rw [Gr.irrefl] at this; cases this
        have hsub : insert x (Gr.inNbrs x ∩ extSet Gr A) ⊆ extSet Gr A :=
          Finset.insert_subset hxT Finset.inter_subset_right
        have := Finset.card_le_card hsub; rwa [Finset.card_insert_of_notMem hnot] at this
      omega
  -- `A` is a `IsLocalMinFragment Gr A`, and `Gr[A]` has `δ^+(Gr[A]) ≤ 3` (some `u0 ∈ A` sends an arc to `outBdry Gr A`)!
  have hA_loc : IsLocalMinFragment Gr A := ⟨hAne, hText_ne, fun Y hYext =>
    hA_min (A ∪ Y) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hAne.mono Finset.subset_union_left, hYext⟩)⟩
  let eA : Fin A.card ≃ A := A.equivFin.symm
  let H : OrientedDigraph A.card := inducedDigraph Gr (fun i => (eA i).val)
  have hH_out_eq : ∀ i : Fin A.card, (H.outNbrs i).card = (Gr.outNbrs (eA i).1 ∩ A).card := fun i =>
    Finset.card_bij (fun j _ => (eA j).1)
      (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (eA j).2⟩)
      (fun _ _ _ _ h => eA.injective (Subtype.ext h))
      (fun w hw => ⟨eA.symm ⟨w, (Finset.mem_inter.mp hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change Gr.adj (eA i).1 (eA (eA.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)).1 = true
        simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩, by simp⟩)
  have hH_min_le3 : ∃ i : Fin A.card, (H.outNbrs i).card ≤ 3 := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (outBdry Gr A).card)
    obtain ⟨u, huA, hub⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hb).1
    have hb_notA : b ∉ A := (Finset.mem_sdiff.mp hb).2
    refine ⟨eA.symm ⟨u, huA⟩, ?_⟩
    rw [hH_out_eq]; simp only [Equiv.apply_symm_apply]
    have h1 := Finset.card_sdiff_add_card_inter (Gr.outNbrs u) A
    have hpos : 1 ≤ (Gr.outNbrs u \ A).card := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hub, hb_notA⟩⟩
    have hdeg := outNbrs_card_of_reg hGr_reg u; omega
  -- Apply Lemma 5.1 (`deltaInLe3_qfree2_exists_twoBall`) to `H.rev`!
  obtain ⟨u_idx, hu_ball⟩ := deltaInLe3_qfree2_exists_twoBall hAne.card_pos H.rev
    (H.rev_not_hasDirectedCycleLe (inducedDigraph_not_hasDirectedCycleLe Gr (fun i => (eA i).1) hGr_free))
    (by simpa [OrientedDigraph.rev_inNbrs] using hH_min_le3)
  have hu_B2_eq : (H.rev.kInBall 2 u_idx).card = (internalKOutBall Gr A 2 (eA u_idx).1).card := by
    have h1 : (H.rev.kInBall 2 u_idx).card = (H.kOutBall 2 u_idx).card := by
      congr 1; ext j
      simp only [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff]
      have hrev_w : ∀ t a b, H.rev.hasWalk t a b ↔ H.hasWalk t b a := fun t => by
        induction t with
        | zero => intro a b; exact ⟨fun h => h.symm, fun h => h.symm⟩
        | succ t ih =>
            intro a b; constructor
            · rintro ⟨z, haz, hzb⟩; exact H.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
            · intro hw
              obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk H (t + 1) b a hw
              let fr : Fin (t + 2) → Fin A.card := fun i => f ⟨t + 1 - i.val, by omega⟩
              have hfr : ∀ i : Fin (t + 1), H.rev.adj (fr i.castSucc) (fr i.succ) = true := fun i => by
                have h := hfa ⟨t - i.val, by omega⟩
                have h1 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).succ = ⟨t + 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).castSucc = ⟨t + 1 - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2] at h; exact h
              have hwr := hasWalk_of_fun H.rev (t + 1) fr hfr
              have h0 : fr 0 = a := by simpa [fr, Fin.last] using hfl
              have hl : fr (Fin.last (t + 1)) = b := by simpa [fr] using hf0
              rwa [h0, hl] at hwr
      exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hrev_w t j u_idx
    rw [h1]
    have hc := card_internalKOutBall_eq_induced Gr A 2 (eA u_idx).1 (eA u_idx).2
    simpa [eA, H] using hc
  have hu_tr := minFragment_ball_transfer (k := 2) (by omega) Gr A hA_loc (eA u_idx).1 (eA u_idx).2
  dsimp only at hu_tr
  have he_le_κ : (Gr.outNbrs (eA u_idx).1 \ A).card ≤ κ := Finset.card_le_card fun b hb =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eA u_idx).1, (eA u_idx).2, (Finset.mem_sdiff.mp hb).1⟩,
      (Finset.mem_sdiff.mp hb).2⟩
  have hpart_u := Finset.card_sdiff_add_card_inter (Gr.outNbrs (eA u_idx).1) A
  have hdeg_u := outNbrs_card_of_reg hGr_reg (eA u_idx).1
  have hHout_u : (H.rev.inNbrs u_idx).card = (Gr.outNbrs (eA u_idx).1 ∩ A).card := by
    rw [OrientedDigraph.rev_inNbrs]; exact hH_out_eq u_idx
  have hB2_u := hGr_B2 (eA u_idx).1
  omega

/-! ### Section 1.6 — All-`n` `4`-Regular `QFree(3)` Unweighted `PB(3)` & `CH(4)` (`V55` Thm 6) -/

/-- Helper: in any strongly connected `QFree(k)` digraph, every `u` with an in-neighbor in `H`
    has all `k` internal layers `S_1, ..., S_k` nonempty, hence `|B_k^+(u)| ≥ d^+(u) + (k - 1)`! -/
private lemma sc_qfree_internal_ball_ge_deg_add {n k : ℕ} (hk : 1 ≤ k) (H : OrientedDigraph n)
    (hfree : ¬H.hasDirectedCycleLe k)
    (hsc : ∀ a b : Fin n, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ H.hasWalk t a b) (hn2 : 2 ≤ n) (u : Fin n) :
    (H.outNbrs u).card + (k - 1) ≤ (H.kOutBall k u).card := by
  -- Pick `w ∈ H.inNbrs u` (exists since `H` is strongly connected and `n ≥ 2`).
  have hne : ∃ v : Fin n, v ≠ u := by
    by_cases h0 : u.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨L, hL1, hw⟩ := hsc v0 u hv0
  obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk H L v0 u hw
  let w := f ⟨L - 1, by omega⟩
  have hwu : H.adj w u = true := by
    have h := hfa ⟨L - 1, by omega⟩
    have h2 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by dsimp; omega)
    rw [h2, hfl] at h; exact h
  have hwu_ne : w ≠ u := fun h => by rw [h, H.irrefl] at hwu; cases hwu
  -- Shortest walk from `u` to `w` has length `≥ k` (by `QFree(k)`!), so every layer `2..k` is nonempty!
  obtain ⟨M, hM1, hw_uw⟩ := hsc u w hwu_ne.symm
  have hex_uw : ∃ t : ℕ, 1 ≤ t ∧ H.hasWalk t u w := ⟨M, hM1, hw_uw⟩
  let d0 := Nat.find hex_uw
  obtain ⟨hd0_1, hwalk_d0⟩ := Nat.find_spec hex_uw
  have hd0_ge : k ≤ d0 := by
    by_contra hlt
    exact hfree ⟨d0 + 1, by omega, by omega, u, H.hasWalk_trans hwalk_d0 ⟨u, hwu, rfl⟩⟩
  obtain ⟨p, hp0, hpl, hpa⟩ := fun_of_hasWalk H d0 u w hwalk_d0
  -- Vertices `p 2, ..., p k` are pairwise distinct and all lie in `H.kOutBall k u \ H.outNbrs u`!
  have hdist : ∀ (r : ℕ) (hr : r ≤ d0), ∀ (t : ℕ), 1 ≤ t → t < r → ¬H.hasWalk t u (p ⟨r, by omega⟩) := by
    intro r hr t ht1 htr hwt
    have htail : H.hasWalk (d0 - r) (p ⟨r, by omega⟩) w := by
      let g : Fin (d0 - r + 1) → Fin n := fun i => p ⟨r + i.val, by omega⟩
      have hg : ∀ i : Fin (d0 - r), H.adj (g i.castSucc) (g i.succ) = true := fun i => hpa ⟨r + i.val, by omega⟩
      have hwg := hasWalk_of_fun H (d0 - r) g hg
      have h0 : g 0 = p ⟨r, by omega⟩ := by simp [g]
      have hl : g (Fin.last (d0 - r)) = w := by
        rw [← hpl]; dsimp [g]; congr 1; apply Fin.ext; dsimp [Fin.last]; omega
      rwa [h0, hl] at hwg
    exact Nat.find_min hex_uw (by omega : t + (d0 - r) < d0) ⟨by omega, H.hasWalk_trans hwt htail⟩
  have hreach_r : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ d0), H.hasWalk r u (p ⟨r, by omega⟩) := by
    intro r hr1 hr
    let g : Fin (r + 1) → Fin n := fun i => p ⟨i.val, by omega⟩
    have hg : ∀ i : Fin r, H.adj (g i.castSucc) (g i.succ) = true := fun i => hpa ⟨i.val, by omega⟩
    have hwg := hasWalk_of_fun H r g hg
    have h0 : g 0 = u := hp0
    rwa [h0] at hwg
  let extra : Finset (Fin n) := (Finset.Icc 2 k).image fun r =>
    if hr : r ≤ d0 then p ⟨r, by omega⟩ else u
  have hextra_card : extra.card = k - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]; omega
    intro a ha b hb heq
    have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
    simp only [show a ≤ d0 by omega, show b ≤ d0 by omega, ↓reduceDIte] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdist b (by omega) a (by omega) hlt (heq ▸ hreach_r a (by omega) (by omega))
    · exact hdist a (by omega) b (by omega) hgt (heq.symm ▸ hreach_r b (by omega) (by omega))
  have hsub_ball : H.outNbrs u ∪ extra ⊆ H.kOutBall k u := by
    refine Finset.union_subset (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (H.cumBall_eq_true_iff k u v).mpr ⟨1, le_rfl, hk, ⟨v, (Finset.mem_filter.mp hv).2, rfl⟩⟩⟩) ?_
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    have hr' := Finset.mem_Icc.mp hr
    simp only [show r ≤ d0 by omega, ↓reduceDIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (H.cumBall_eq_true_iff k u _).mpr ⟨r, by omega, hr'.2, hreach_r r (by omega) (by omega)⟩⟩
  have hdisj : Disjoint (H.outNbrs u) extra := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv2
    have hr' := Finset.mem_Icc.mp hr
    simp only [show r ≤ d0 by omega, ↓reduceDIte] at hv1
    exact hdist r (by omega) 1 le_rfl (by omega) ⟨_, (Finset.mem_filter.mp hv1).2, rfl⟩
  have hc := Finset.card_le_card hsub_ball
  rw [Finset.card_union_of_disjoint hdisj, hextra_card] at hc
  exact hc

/-- Submodularity of out-boundary `b(S) = (outBdry D S).card`:
    `(outBdry D (S ∪ F)).card + (outBdry D (S ∩ F)).card ≤ (outBdry D S).card + (outBdry D F).card`. -/
private lemma outBdry_submodular {n : ℕ} (D : OrientedDigraph n) (S F : Finset (Fin n)) :
    (outBdry D (S ∪ F)).card + (outBdry D (S ∩ F)).card ≤ (outBdry D S).card + (outBdry D F).card := by
  -- Use `outClos_union`: `outClos (S ∪ F) = outClos S ∪ outClos F`, `outClos (S ∩ F) ⊆ outClos S ∩ outClos F`!
  have hunion : outClos D (S ∪ F) = outClos D S ∪ outClos D F := outClos_union D S F
  have hinter : outClos D (S ∩ F) ⊆ outClos D S ∩ outClos D F := fun x hx => by
    rcases Finset.mem_union.mp hx with hxSF | hxO
    · obtain ⟨hxS, hxF⟩ := Finset.mem_inter.mp hxSF
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxS, Finset.mem_union_left _ hxF⟩
    · obtain ⟨y, hySF, hyx⟩ := Finset.mem_biUnion.mp hxO
      obtain ⟨hyS, hyF⟩ := Finset.mem_inter.mp hySF
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyS, hyx⟩),
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyF, hyx⟩)⟩
  have h1 := Finset.card_union_add_card_inter (outClos D S) (outClos D F)
  have h2 := Finset.card_union_add_card_inter S F
  have h3 := Finset.card_le_card hinter
  have hbS := outBdry_add_card_eq_outClos D S
  have hbF := outBdry_add_card_eq_outClos D F
  have hbU := outBdry_add_card_eq_outClos D (S ∪ F)
  have hbI := outBdry_add_card_eq_outClos D (S ∩ F)
  rw [← hunion] at h1
  omega

/-- **All-`n` `4`-Regular `QFree(3)` Unweighted `PB(3)` & Self-Contained `4`-Regular `CH(4)` (`V55` Thm 6):**
    1. Every finite nonempty doubly `4`-regular `QFree(3)` digraph `D` satisfies
       `(∃ u, 12 ≤ (D.kOutBall 3 u).card) ∧ (∃ v, 12 ≤ (D.kInBall 3 v).card)`;
    2. Every finite nonempty doubly `4`-regular `QFree(4)` digraph has order `17 ≤ n`! -/
theorem fourRegular_qfree3_unweighted_pb3_and_ch4 :
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 → D.DoublyRegular 4 →
      (∃ u : Fin n, 12 ≤ (D.kOutBall 3 u).card) ∧ (∃ v : Fin n, 12 ≤ (D.kInBall 3 v).card)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 → D.DoublyRegular 4 → 17 ≤ n) := by
  have hfwd : ∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 → D.DoublyRegular 4 →
      ∃ u : Fin n, 12 ≤ (D.kOutBall 3 u).card := by
    intro n hn D hfree hreg
    -- Reduce to a strongly connected 4-regular component.
    suffices hsc : ∀ (m : ℕ) (G : OrientedDigraph m), 0 < m → ¬G.hasDirectedCycleLe 3 →
        G.DoublyRegular 4 → (∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b) →
        ∃ u : Fin m, 12 ≤ (G.kOutBall 3 u).card by
      obtain ⟨C, hCne, _, _, hGreg, hGsc⟩ := dRegular_exists_sc_component hn D hreg
      let eC : Fin C.card ≃ C := C.equivFin.symm
      let G : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).val)
      obtain ⟨u0, hu0⟩ := hsc C.card G hCne.card_pos
        (inducedDigraph_not_hasDirectedCycleLe D (fun i => (eC i).val) hfree) hGreg hGsc
      refine ⟨(eC u0).1, hu0.trans (Finset.card_le_card_of_injOn (fun a => (eC a).1) (fun a ha => ?_)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h)))⟩
      obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 3 u0 a).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 3 (eC u0).1 (eC a).1).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D (fun i => (eC i).1) t u0 a hw⟩⟩
    intro m G hm hfreeG hregG hscG
    -- Step 1: `13 ≤ m` from Theorem 5D (`fourRegular_qfree2_hallPred`)!
    have hfree2 : ¬G.hasDirectedCycleLe 2 := fun ⟨t, h1, h2, v, hw⟩ => hfreeG ⟨t, h1, by omega, v, hw⟩
    obtain ⟨v0, _, hv0_B2⟩ := fourRegular_qfree2_hallPred hm G hfree2 hregG
    have hm13 : 13 ≤ m := by
      have hd : Disjoint (G.outNbrs v0) (G.kInBall 2 v0) := Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨t, ht1, ht2, hw⟩ := (G.cumBall_eq_true_iff 2 x v0).mp (Finset.mem_filter.mp h2).2
        exact hfreeG ⟨t + 1, by omega, by omega, v0, ⟨x, (Finset.mem_filter.mp h1).2, hw⟩⟩
      have hv_not : v0 ∉ G.outNbrs v0 ∪ G.kInBall 2 v0 := by
        simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.kInBall, Finset.mem_filter,
          Finset.mem_univ, true_and, G.irrefl, OrientedDigraph.cumBall_eq_true_iff]
        rintro (h | ⟨t, ht1, ht2, hw⟩)
        · cases h
        · exact hfreeG ⟨t, ht1, by omega, v0, hw⟩
      have hc := Finset.card_le_univ (insert v0 (G.outNbrs v0 ∪ G.kInBall 2 v0))
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hd, outNbrs_card_of_reg hregG v0, Fintype.card_fin] at hc
      omega
    by_contra hall; push Not at hall
    -- Helper: for any `u`, let `L r = B_r(u) \ B_{r-1}(u)`; since `|B_3| ≤ 11 < 12 ≤ m - 1`, `L 1, L 2, L 3` are nonempty,
    -- and there exists a last layer `j ∈ {2, 3}` with `1 ≤ |L j| ≤ 3`!
    have hlayer_pos : ∀ (u : Fin m),
        let B1 := G.kOutBall 1 u
        let B2 := G.kOutBall 2 u
        let B3 := G.kOutBall 3 u
        B1 = G.outNbrs u ∧ B1 ⊆ B2 ∧ B2 ⊆ B3 ∧ u ∉ B3 ∧
        (B2 \ B1).Nonempty ∧ (B3 \ B2).Nonempty ∧
        (Finset.univ \ insert u B3).Nonempty := by
      intro u B1 B2 B3
      have hB1 : B1 = G.outNbrs u := by
        ext x; simp only [B1, OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
        constructor
        · rintro ⟨t, h1, h2, hw⟩; have ht : t = 1 := by omega
          subst ht; rcases hw with ⟨z, huz, hzx⟩; change z = x at hzx; rwa [← hzx]
        · intro h; exact ⟨1, le_rfl, le_rfl, ⟨x, h, rfl⟩⟩
      have h12 : B1 ⊆ B2 := fun x hx => by
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 1 u x).mp (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 2 u x).mpr ⟨t, h1, by omega, hw⟩⟩
      have h23 : B2 ⊆ B3 := fun x hx => by
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 2 u x).mp (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 3 u x).mpr ⟨t, h1, by omega, hw⟩⟩
      have hu3 : u ∉ B3 := fun h => by
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 3 u u).mp (Finset.mem_filter.mp h).2
        exact hfreeG ⟨t, h1, h2, u, hw⟩
      have hext : (Finset.univ \ insert u B3).Nonempty := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert u B3))
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hu3] at this
        have hlt := hall u; dsimp only [B3] at *; exact Finset.card_pos.mp (by omega)
      -- Strong connectivity from `u` to `z ∈ univ \ insert u B3` hits layers 2 and 3!
      obtain ⟨z, hz⟩ := hext
      have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self _ _)
      have hzB3 : z ∉ B3 := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem h)
      have hex_uz : ∃ t, 1 ≤ t ∧ G.hasWalk t u z := hscG u z hzu.symm
      let d0 := Nat.find hex_uz
      obtain ⟨hd0_1, hwd0⟩ := Nat.find_spec hex_uz
      have hd0_4 : 4 ≤ d0 := by
        by_contra hlt; exact hzB3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff 3 u z).mpr ⟨d0, hd0_1, by omega, hwd0⟩⟩)
      obtain ⟨p, hp0, hpl, hpa⟩ := fun_of_hasWalk G d0 u z hwd0
      have hreach_r : ∀ (r : ℕ) (hr : r ≤ d0), 1 ≤ r → G.hasWalk r u (p ⟨r, by omega⟩) := fun r hr hr1 => by
        let g : Fin (r + 1) → Fin m := fun i => p ⟨i.val, by omega⟩
        have hwg := hasWalk_of_fun G r g (fun i => hpa ⟨i.val, by omega⟩)
        simpa [g, hp0] using hwg
      have hno_short_r : ∀ (r t : ℕ) (hr : r ≤ d0), 1 ≤ t → t < r → ¬G.hasWalk t u (p ⟨r, by omega⟩) :=
        fun r t hr ht1 htr hwt => by
          let g : Fin (d0 - r + 1) → Fin m := fun i => p ⟨r + i.val, by omega⟩
          have hwg := hasWalk_of_fun G (d0 - r) g (fun i => hpa ⟨r + i.val, by omega⟩)
          have h0 : g 0 = p ⟨r, by omega⟩ := by simp [g]
          have hl : g (Fin.last (d0 - r)) = z := by
            rw [← hpl]; dsimp [g]; congr 1; apply Fin.ext; dsimp [Fin.last]; omega
          rw [h0, hl] at hwg
          exact Nat.find_min hex_uz (by omega : t + (d0 - r) < d0) ⟨by omega, G.hasWalk_trans hwt hwg⟩
      have hL2 : (B2 \ B1).Nonempty := ⟨p ⟨2, by omega⟩, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 2 u _).mpr ⟨2, by omega, le_rfl, hreach_r 2 (by omega) (by omega)⟩⟩,
         fun h => by
          obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 1 u _).mp (Finset.mem_filter.mp h).2
          exact hno_short_r 2 t (by omega) h1 (by omega) hw⟩⟩
      have hL3 : (B3 \ B2).Nonempty := ⟨p ⟨3, by omega⟩, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 3 u _).mpr ⟨3, by omega, le_rfl, hreach_r 3 (by omega) (by omega)⟩⟩,
         fun h => by
          obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 2 u _).mp (Finset.mem_filter.mp h).2
          exact hno_short_r 3 t (by omega) h1 (by omega) hw⟩⟩
      exact ⟨hB1, h12, h23, hu3, hL2, hL3, ⟨z, hz⟩⟩
    have hsmall_frag : ∀ u : Fin m, ∃ j : ℕ, (j = 2 ∨ j = 3) ∧
        let F := insert u (G.kOutBall (j - 1) u)
        outBdry G F = G.kOutBall j u \ G.kOutBall (j - 1) u ∧
        outClos G F = insert u (G.kOutBall j u) ∧
        1 ≤ (outBdry G F).card ∧ (outBdry G F).card ≤ 3 ∧
        (extSet G F).Nonempty ∧ (G.kOutBall j u).card ≤ 4 * j - 1 := by
      intro u
      obtain ⟨hB1, h12, h23, hu3, hL2, hL3, hext3⟩ := hlayer_pos u
      have hB3_lt := hall u
      have hc2 := Finset.card_sdiff_add_card_eq_card h12
      have hc3 := Finset.card_sdiff_add_card_eq_card h23
      have hB1_card : (G.kOutBall 1 u).card = 4 := by rw [hB1, outNbrs_card_of_reg hregG u]
      -- Helper for `outBdry` and `outClos` of `insert u (G.kOutBall r u)` for `r ∈ {1, 2}`:
      have hbc : ∀ (r : ℕ), 1 ≤ r → r ≤ 2 →
          outBdry G (insert u (G.kOutBall r u)) = G.kOutBall (r + 1) u \ G.kOutBall r u ∧
          outClos G (insert u (G.kOutBall r u)) = insert u (G.kOutBall (r + 1) u) := fun r hr1 hr2 => by
        have hclos : outClos G (insert u (G.kOutBall r u)) = insert u (G.kOutBall (r + 1) u) := by
          ext x; simp only [outClos, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
            OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            OrientedDigraph.cumBall_eq_true_iff]
          constructor
          · rintro ((rfl | ⟨t, h1, h2, hw⟩) | ⟨y, rfl | ⟨t, h1, h2, hw⟩, hyx⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨t, h1, by omega, hw⟩
            · exact Or.inr ⟨1, le_rfl, by omega, ⟨x, hyx, rfl⟩⟩
            · exact Or.inr ⟨t + 1, by omega, by omega, G.hasWalk_trans hw ⟨x, hyx, rfl⟩⟩
          · rintro (rfl | ⟨t, h1, h2, hw⟩)
            · exact Or.inl (Or.inl rfl)
            · by_cases htr : t ≤ r
              · exact Or.inl (Or.inr ⟨t, h1, htr, hw⟩)
              · have hteq : t = r + 1 := by omega
                subst hteq
                obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk G (r + 1) u x hw
                let y := f ⟨r, by omega⟩
                have hyx : G.adj y x = true := by
                  have h := hfa ⟨r, by omega⟩
                  have h2' : (⟨r, by omega⟩ : Fin (r + 1)).succ = Fin.last (r + 1) := Fin.ext rfl
                  rw [h2', hfl] at h; exact h
                have huy : G.hasWalk r u y := by
                  let g : Fin (r + 1) → Fin m := fun i => f ⟨i.val, by omega⟩
                  have hwg := hasWalk_of_fun G r g (fun i => hfa ⟨i.val, by omega⟩)
                  simpa [g, hf0] using hwg
                exact Or.inr ⟨y, Or.inr ⟨r, hr1, le_rfl, huy⟩, hyx⟩
        have hbdry : outBdry G (insert u (G.kOutBall r u)) = G.kOutBall (r + 1) u \ G.kOutBall r u := by
          have heq : outBdry G (insert u (G.kOutBall r u)) =
              outClos G (insert u (G.kOutBall r u)) \ insert u (G.kOutBall r u) := by
            ext x; simp only [outBdry, outClos, Finset.mem_sdiff, Finset.mem_union]; tauto
          rw [heq, hclos]
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hx, fun hx' => hnot (Or.inr hx')⟩
          · rintro ⟨hx, hnot⟩
            refine ⟨Or.inr hx, fun h => ?_⟩
            rcases h with hxu | hx'
            · rw [hxu] at hx
              exact hu3 (by
                obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff (r + 1) u u).mp (Finset.mem_filter.mp hx).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 3 u u).mpr ⟨t, h1, by omega, hw⟩⟩)
            · exact hnot hx'
        exact ⟨hbdry, hclos⟩
      by_cases h3 : (G.kOutBall 3 u \ G.kOutBall 2 u).card ≤ 3
      · obtain ⟨hb, hc⟩ := hbc 2 (by omega) le_rfl
        exact ⟨3, Or.inr rfl, hb, hc, by rw [hb]; exact Finset.card_pos.mpr hL3, by rw [hb]; exact h3,
          by rw [extSet, hc]; exact hext3, by omega⟩
      · -- Then `|L3| ≥ 4`, so `|L2| ≤ 3` and `|B2| ≤ 7`!
        obtain ⟨hb, hc⟩ := hbc 1 le_rfl (by omega)
        have hL2_le3 : (G.kOutBall 2 u \ G.kOutBall 1 u).card ≤ 3 := by omega
        have hext2 : (extSet G (insert u (G.kOutBall 1 u))).Nonempty := by
          rw [extSet, hc]
          exact hext3.mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.insert_subset_insert u h23))
        exact ⟨2, Or.inl rfl, hb, hc, by rw [hb]; exact Finset.card_pos.mpr hL2, by rw [hb]; exact hL2_le3, hext2, by omega⟩
    -- Choose a minimum atom `S` (minimizing `|outBdry G S|`, then `|S|`)!
    let Frags := Finset.univ.powerset.filter fun X : Finset (Fin m) => X.Nonempty ∧ (extSet G X).Nonempty
    have hFrags_ne : Frags.Nonempty := by
      let u0 : Fin m := ⟨0, hm⟩
      obtain ⟨j, _, _, _, _, _, hext, _⟩ := hsmall_frag u0
      exact ⟨insert u0 (G.kOutBall (j - 1) u0), Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ⟨u0, Finset.mem_insert_self _ _⟩, hext⟩⟩
    obtain ⟨S0, hS0_mem, hS0_min⟩ := Finset.exists_min_image Frags (fun X => (outBdry G X).card) hFrags_ne
    set κ := (outBdry G S0).card
    let MinFrags := Frags.filter fun X => (outBdry G X).card = κ
    have hMF_ne : MinFrags.Nonempty := ⟨S0, Finset.mem_filter.mpr ⟨hS0_mem, rfl⟩⟩
    obtain ⟨S, hS_mf, hS_min_card⟩ := Finset.exists_min_image MinFrags Finset.card hMF_ne
    have hS_frag := (Finset.mem_filter.mp hS_mf).1
    have hS_bdry : (outBdry G S).card = κ := (Finset.mem_filter.mp hS_mf).2
    obtain ⟨hSne, hText_ne⟩ := (Finset.mem_filter.mp hS_frag).2
    have hS_loc : IsLocalMinFragment G S := ⟨hSne, hText_ne, fun Y hYext => by
      rw [hS_bdry]
      exact hS0_min (S ∪ Y) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hSne.mono Finset.subset_union_left, hYext⟩)⟩
    have hκ_le3 : κ ≤ 3 := by
      let u0 : Fin m := ⟨0, hm⟩
      obtain ⟨j, _, _, _, _, hb3, hext, _⟩ := hsmall_frag u0
      exact (hS0_min _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        ⟨u0, Finset.mem_insert_self _ _⟩, hext⟩)).trans hb3
    have hκ_ge1 : 1 ≤ κ := by
      by_contra h0; have hB0 : outBdry G S = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨a, haS⟩ := hSne; obtain ⟨t, htT⟩ := hText_ne
      have hat : a ≠ t := fun h => by subst h; exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_left _ haS)
      obtain ⟨L, _, hw⟩ := hscG a t hat
      obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk G L a t hw
      have hexit : ∃ j : Fin L, f j.castSucc ∈ S ∧ f j.succ ∉ S := by
        by_contra hnone; push Not at hnone
        have hind : ∀ (r : ℕ) (hr : r ≤ L), f ⟨r, by omega⟩ ∈ S := fun r => by
          induction r with
          | zero => intro _; simpa [hf0] using haS
          | succ r ih => intro hr; exact hnone ⟨r, by omega⟩ (ih (by omega))
        have htS : t ∈ S := by
          have := hind L le_rfl
          rwa [show (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L from rfl, hfl] at this
        exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_left _ htS)
      obtain ⟨j, hjS, hjnS⟩ := hexit
      have hmem : f j.succ ∈ outBdry G S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f j.castSucc, hjS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa j⟩⟩, hjnS⟩
      rw [hB0] at hmem; exact Finset.notMem_empty _ hmem
    -- Set up `H = G[S]`.
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let H : OrientedDigraph S.card := inducedDigraph G (fun i => (eS i).val)
    have hH_free : ¬H.hasDirectedCycleLe 3 := inducedDigraph_not_hasDirectedCycleLe G (fun i => (eS i).1) hfreeG
    have hH_out : ∀ i : Fin S.card, (H.outNbrs i).card = (G.outNbrs (eS i).1 ∩ S).card := fun i =>
      Finset.card_bij (fun j _ => (eS j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (eS j).2⟩)
        (fun _ _ _ _ h => eS.injective (Subtype.ext h))
        (fun w hw => ⟨eS.symm ⟨w, (Finset.mem_inter.mp hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change G.adj (eS i).1 (eS (eS.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)).1 = true
          simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩, by simp⟩)
    have he_le_κ : ∀ u ∈ S, (G.outNbrs u \ S).card ≤ κ := fun u hu => by
      rw [← hS_bdry]; exact Finset.card_le_card fun b hb =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩
    have hex_e_pos : ∃ u ∈ S, 1 ≤ (G.outNbrs u \ S).card := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hS_bdry]; omega)
      obtain ⟨u, huS, hub⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hb).1
      exact ⟨u, huS, Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hub, (Finset.mem_sdiff.mp hb).2⟩⟩⟩
    have hT_ext := dRegular_qfree_exterior_bound (d := 4) (k := 3) (a := κ) (by omega) (by omega)
      G hfreeG hregG S hκ_ge1 (by omega) hS_bdry hText_ne
    -- Case split `κ = 1`, `κ = 2`, `κ = 3`!
    have hκ_cases : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
    rcases hκ_cases with hκ1 | hκ2 | hκ3
    · -- `κ = 1`: `|T| ≥ 8 ≥ 2`, `δ^+(H) ≥ 3`, pick `u ∈ S` with `e(u) = 1` → `|B_3^+(u)| ≥ 9 + 3 = 12`!
      obtain ⟨u, huS, he1⟩ := hex_e_pos
      have hH_min3 : ∀ i : Fin S.card, 3 ≤ (H.outNbrs i).card := fun i => by
        rw [hH_out i]
        have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS i).1) S
        have h2 := he_le_κ (eS i).1 (eS i).2; have h3 := outNbrs_card_of_reg hregG (eS i).1; omega
      have hB3_int : 9 ≤ (internalKOutBall G S 3 u).card := by
        have h := deltaOutGe3_qfree3_threeBall_ge_nine H hH_free hH_min3 (eS.symm ⟨u, huS⟩)
        rw [card_internalKOutBall_eq_induced G S 3 u huS] at h; exact h
      have htr := minFragment_ball_transfer (k := 3) (by omega) G S hS_loc u huS
      dsimp only at htr; have := hall u; omega
    · -- `κ = 2`: `|T| ≥ 6 ≥ 4`, `δ^+(H) ≥ 2`!
      by_cases hex2 : ∃ u ∈ S, (G.outNbrs u \ S).card = 2
      · obtain ⟨u, huS, he2⟩ := hex2
        have hH_min2 : ∀ i : Fin S.card, 2 ≤ (H.outNbrs i).card := fun i => by
          rw [hH_out i]
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS i).1) S
          have h2 := he_le_κ (eS i).1 (eS i).2; have h3 := outNbrs_card_of_reg hregG (eS i).1; omega
        have hB3_int : 6 ≤ (internalKOutBall G S 3 u).card := by
          have h := deltaOutGe2_pointwise_kBall_ge_two_k 3 (by omega) H hH_free hH_min2 (eS.symm ⟨u, huS⟩)
          rw [card_internalKOutBall_eq_induced G S 3 u huS] at h; exact h
        have htr := minFragment_ball_transfer (k := 3) (by omega) G S hS_loc u huS
        dsimp only at htr; have := hall u; omega
      · push Not at hex2
        obtain ⟨u, huS, he1⟩ := hex_e_pos
        have hH_min3 : ∀ i : Fin S.card, 3 ≤ (H.outNbrs i).card := fun i => by
          rw [hH_out i]
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS i).1) S
          have h2 := he_le_κ (eS i).1 (eS i).2; have h2' := hex2 (eS i).1 (eS i).2
          have h3 := outNbrs_card_of_reg hregG (eS i).1; omega
        have hB3_int : 9 ≤ (internalKOutBall G S 3 u).card := by
          have h := deltaOutGe3_qfree3_threeBall_ge_nine H hH_free hH_min3 (eS.symm ⟨u, huS⟩)
          rw [card_internalKOutBall_eq_induced G S 3 u huS] at h; exact h
        have htr := minFragment_ball_transfer (k := 3) (by omega) G S hS_loc u huS
        dsimp only at htr; have := hall u; omega
    · -- `κ = 3`: `|T| ≥ 4`, `H = G[S]` strongly connected, `|S| ≥ 4`!
      have hT_ge4 : 4 ≤ (extSet G S).card := by omega
      -- Substep 1: `H = G[S]` is strongly connected (any nonempty out-closed `X ⊆ S` has `outBdry G X ⊆ outBdry G S`,
      -- hence `|X| = |S|` by atom minimality)!
      have hH_sc : ∀ a b : Fin S.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ H.hasWalk t a b := by
        intro a b hab
        let Ra : Finset (Fin m) := Finset.univ.filter fun v =>
          ∃ b' : Fin S.card, (eS b').1 = v ∧ ∃ t : ℕ, H.hasWalk t a b'
        have hRa_sub : Ra ⊆ S := fun v hv => by obtain ⟨b', rfl, _⟩ := (Finset.mem_filter.mp hv).2; exact (eS b').2
        have hRa_ne : Ra.Nonempty := ⟨(eS a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, 0, rfl⟩⟩
        have hRa_bdry : outBdry G Ra ⊆ outBdry G S := fun y hy => by
          obtain ⟨hyO, hynR⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨x, hxR, hxy⟩ := Finset.mem_biUnion.mp hyO
          obtain ⟨b', rfl, t, hwb'⟩ := (Finset.mem_filter.mp hxR).2
          have hy_notS : y ∉ S := fun hyS => hynR (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            eS.symm ⟨y, hyS⟩, by simp, t + 1, H.hasWalk_trans hwb' ⟨eS.symm ⟨y, hyS⟩, by
              change G.adj (eS b').1 (eS (eS.symm ⟨y, hyS⟩)).1 = true
              simpa using (Finset.mem_filter.mp hxy).2, rfl⟩⟩)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eS b').1, (eS b').2, hxy⟩, hy_notS⟩
        have hRa_ext : (extSet G Ra).Nonempty := by
          refine hText_ne.mono fun t ht => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcl => ?_⟩
          have hsub : outClos G Ra ⊆ outClos G S := by
            rw [show outClos G Ra = Ra ∪ outBdry G Ra by ext z; simp [outClos, outBdry],
              show outClos G S = S ∪ outBdry G S by ext z; simp [outClos, outBdry]]
            exact Finset.union_subset_union hRa_sub hRa_bdry
          exact (Finset.mem_sdiff.mp ht).2 (hsub hcl)
        have hRa_frag : Ra ∈ Frags := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hRa_ne, hRa_ext⟩
        have hRa_b_eq : (outBdry G Ra).card = κ := le_antisymm ((Finset.card_le_card hRa_bdry).trans hS_bdry.le) (hS0_min Ra hRa_frag)
        have hRa_eq : Ra = S := Finset.eq_of_subset_of_card_le hRa_sub (hS_min_card Ra (Finset.mem_filter.mpr ⟨hRa_frag, hRa_b_eq⟩))
        have hbRa : (eS b).1 ∈ Ra := hRa_eq.symm ▸ (eS b).2
        obtain ⟨b', hb'eq, t, hwt⟩ := (Finset.mem_filter.mp hbRa).2
        have hbb' : b' = b := eS.injective (Subtype.ext hb'eq)
        subst hbb'
        have ht1 : 1 ≤ t := by by_contra h0; have ht0 : t = 0 := (by omega); subst ht0; exact hab hwt
        exact ⟨t, ht1, hwt⟩
      have hS_ge4 : 4 ≤ S.card := by
        by_contra hlt
        -- If `|S| = 1`, `|outBdry G S| = 4 > 3`; if `2 ≤ |S| ≤ 3`, `H` is `QFree(3)` on `≤ 3` vertices,
        -- so `H` has a sink, contradicting strong connectivity of `H`!
        by_cases hS1 : S.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
          have hb4 : (outBdry G {x}).card = 4 := by
            have heq : outBdry G {x} = G.outNbrs x := by
              ext y; simp only [outBdry, Finset.singleton_biUnion, Finset.mem_sdiff, Finset.mem_singleton,
                OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.1, fun h => ⟨h, fun hyx => by subst hyx; rw [G.irrefl] at h; cases h⟩⟩
            rw [heq, outNbrs_card_of_reg hregG x]
          omega
        · have hS2 : 2 ≤ S.card := by have := hSne.card_pos; omega
          obtain ⟨a, _, ha_sink⟩ := qfree_small_set_exists_sink H hH_free Finset.univ
            ⟨⟨0, hSne.card_pos⟩, Finset.mem_univ _⟩ (by rw [Finset.card_univ, Fintype.card_fin]; omega)
          have hne_b : ∃ b : Fin S.card, b ≠ a := by
            by_cases h0 : a.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          obtain ⟨b, hba⟩ := hne_b
          obtain ⟨t, ht1, hw⟩ := hH_sc a b hba.symm
          obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          obtain ⟨z, haz, _⟩ := hw
          have hz_in : z ∈ H.outNbrs a ∩ Finset.univ :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz⟩, Finset.mem_univ _⟩
          rw [ha_sink] at hz_in; exact Finset.notMem_empty z hz_in
      -- Substep 2: Universal Atom Inequality: ∀ `u ∈ S`, `|B_3^{H,+}(u)| + |B_3^+(u) ∩ ∂S| ≤ 11 - |T| ≤ 7`!
      have hatom_ineq : ∀ u ∈ S,
          (internalKOutBall G S 3 u).card + (G.kOutBall 3 u ∩ outBdry G S).card + (extSet G S).card ≤ 11 := by
        intro u huS
        obtain ⟨j, hj23, hFb, hFc, _, hFb_le3, _, hBj_le⟩ := hsmall_frag u
        let F := insert u (G.kOutBall (j - 1) u)
        -- Pick an in-neighbor `w ∈ S` of `u` (from strong connectivity of `H`).
        have hex_in_S : ∃ w ∈ S, G.adj w u = true := by
          let ui : Fin S.card := eS.symm ⟨u, huS⟩
          have hne_v : ∃ v : Fin S.card, v ≠ ui := by
            by_cases h0 : ui.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          obtain ⟨v, hv⟩ := hne_v
          obtain ⟨L, hL1, hw⟩ := hH_sc v ui hv
          obtain ⟨p, _, hpl, hpa⟩ := fun_of_hasWalk H L v ui hw
          have hstep := hpa ⟨L - 1, by omega⟩
          have hl : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by dsimp; omega)
          rw [hl, hpl] at hstep
          refine ⟨(eS (p ⟨L - 1, by omega⟩)).1, (eS _).2, ?_⟩
          change G.adj (eS (p ⟨L - 1, by omega⟩)).1 (eS ui).1 = true at hstep
          simpa [ui] using hstep
        obtain ⟨w, hwS, hwu⟩ := hex_in_S
        have hw_notF : w ∉ F := fun hwF => by
          rcases Finset.mem_insert.mp hwF with rfl | hwB
          · rw [G.irrefl] at hwu; cases hwu
          · obtain ⟨t, ht1, ht2, hwt⟩ := (G.cumBall_eq_true_iff (j - 1) u w).mp (Finset.mem_filter.mp hwB).2
            exact hfreeG ⟨t + 1, by omega, by omega, u, G.hasWalk_trans hwt ⟨u, hwu, rfl⟩⟩
        have hSF_ne : (S ∩ F).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_insert_self _ _⟩⟩
        have hSF_lt : (S ∩ F).card < S.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => hw_notF (Finset.mem_inter.mp (heq ▸ hwS)).2⟩)
        have hSF_ext : (extSet G (S ∩ F)).Nonempty := hText_ne.mono fun t ht =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcl =>
            (Finset.mem_sdiff.mp ht).2 (by
              rcases Finset.mem_union.mp hcl with h1 | h2
              · exact Finset.mem_union_left _ (Finset.inter_subset_left h1)
              · obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp h2
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.inter_subset_left hx, hxt⟩))⟩
        have hSF_bdry : 4 ≤ (outBdry G (S ∩ F)).card := by
          have hge := hS0_min (S ∩ F) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hSF_ne, hSF_ext⟩)
          by_contra hlt
          have heq3 : (outBdry G (S ∩ F)).card = κ := by omega
          have hmin := hS_min_card (S ∩ F) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hSF_ne, hSF_ext⟩, heq3⟩)
          omega
        have hsubmod := outBdry_submodular G S F
        rw [hS_bdry] at hsubmod
        change (outBdry G F).card ≤ 3 at hFb_le3
        have hSUF_bdry : (outBdry G (S ∪ F)).card ≤ 2 := by omega
        -- Therefore `extSet G (S ∪ F) = ∅` (else contradicts minimality of `κ = 3`)!
        have hSUF_ext_empty : extSet G (S ∪ F) = ∅ := by
          by_contra hne
          have hmem : S ∪ F ∈ Frags := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            hSne.mono Finset.subset_union_left, Finset.nonempty_iff_ne_empty.mpr hne⟩
          have := hS0_min (S ∪ F) hmem; omega
        -- Hence `extSet G S ⊆ G.kOutBall j u \ outClos G S`!
        have hT_sub : extSet G S ⊆ G.kOutBall j u \ outClos G S := fun t ht => by
          have hnot_SUF : t ∈ outClos G (S ∪ F) := by
            by_contra hnc; have : t ∈ extSet G (S ∪ F) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnc⟩
            rw [hSUF_ext_empty] at this; exact Finset.notMem_empty t this
          rw [outClos_union, hFc] at hnot_SUF
          have hntS := (Finset.mem_sdiff.mp ht).2
          rcases Finset.mem_union.mp hnot_SUF with htS | htF
          · exact absurd htS hntS
          · rcases Finset.mem_insert.mp htF with rfl | htB
            · exact absurd (Finset.mem_union_left _ huS) hntS
            · exact Finset.mem_sdiff.mpr ⟨htB, hntS⟩
        -- Eliminate `j = 2` since `|T| ≥ 4` while `|B_2(u) \ S_1(u)| ≤ 3`!
        rcases hj23 with rfl | rfl
        · exfalso
          have hS1_sub : G.outNbrs u ⊆ G.kOutBall 2 u ∩ outClos G S := fun x hx =>
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 2 u x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩,
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huS, hx⟩)⟩
          have h1 := Finset.card_sdiff_add_card_inter (G.kOutBall 2 u) (outClos G S)
          have h2 := Finset.card_le_card hT_sub
          have h3 := Finset.card_le_card hS1_sub
          rw [outNbrs_card_of_reg hregG u] at h3; omega
        · -- `j = 3`: `internalKOutBall G S 3 u`, `G.kOutBall 3 u ∩ outBdry G S`, and `extSet G S` are 3 disjoint subsets of `G.kOutBall 3 u`!
          have hsub_int : internalKOutBall G S 3 u ⊆ G.kOutBall 3 u ∩ S := fun v hv => by
            obtain ⟨t, ht1, ht3, hw⟩ := (Finset.mem_filter.mp hv).2
            have hvS : v ∈ S := by
              have hlast : ∀ (r : ℕ) (a b : Fin m), 1 ≤ r →
                  HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ G.adj x y = true) r a b → b ∈ S := fun r => by
                induction r with
                | zero => intro _ _ hr; omega
                | succ r ih => intro a b _ ⟨z, ⟨_, hzS, _⟩, hzb⟩; cases r with | zero => rwa [← hzb] | succ _ => exact ih z b (by omega) hzb
              exact hlast t u v ht1 hw
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 3 u v).mpr ⟨t, ht1, ht3, (HasWalkRel_adj_iff G t u v).mp (hw.mono fun _ _ h => h.2.2)⟩⟩, hvS⟩
          have hsub_all : internalKOutBall G S 3 u ∪ (G.kOutBall 3 u ∩ outBdry G S) ∪ extSet G S ⊆ G.kOutBall 3 u :=
            Finset.union_subset (Finset.union_subset (hsub_int.trans Finset.inter_subset_left) Finset.inter_subset_left)
              (hT_sub.trans Finset.sdiff_subset)
          have hd1 : Disjoint (internalKOutBall G S 3 u) (G.kOutBall 3 u ∩ outBdry G S) :=
            Finset.disjoint_sdiff.mono (hsub_int.trans Finset.inter_subset_right) Finset.inter_subset_right
          have hd2 : Disjoint (internalKOutBall G S 3 u ∪ (G.kOutBall 3 u ∩ outBdry G S)) (extSet G S) := by
            refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp (hsub_int hx1)).2)
            · exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).1)
          have hc := Finset.card_le_card hsub_all
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
          omega
      -- Convenience: `internalKOutBall G S 3 u` has card `≥ d_H^+(u) + 2` (by `sc_qfree_internal_ball_ge_deg_add`)!
      have hInt_ge_deg2 : ∀ u ∈ S, (G.outNbrs u ∩ S).card + 2 ≤ (internalKOutBall G S 3 u).card := fun u hu => by
        have h := sc_qfree_internal_ball_ge_deg_add (k := 3) (by omega) H hH_free hH_sc (by omega) (eS.symm ⟨u, hu⟩)
        rw [card_internalKOutBall_eq_induced G S 3 u hu, hH_out] at h; simpa using h
      -- Substep 3: `A1 := {u ∈ S | d_H^+(u) = 1}` is nonempty!
      let A1 : Finset (Fin m) := S.filter fun u => (G.outNbrs u ∩ S).card = 1
      have hA1_ne : A1.Nonempty := by
        by_contra hA1_e; rw [Finset.not_nonempty_iff_eq_empty] at hA1_e
        have hH_min2 : ∀ i : Fin S.card, 2 ≤ (H.outNbrs i).card := fun i => by
          rw [hH_out i]
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS i).1) S
          have h2 := he_le_κ (eS i).1 (eS i).2; have h3 := outNbrs_card_of_reg hregG (eS i).1
          have hne1 : (G.outNbrs (eS i).1 ∩ S).card ≠ 1 := fun heq =>
            Finset.notMem_empty (eS i).1 (hA1_e ▸ Finset.mem_filter.mpr ⟨(eS i).2, heq⟩)
          omega
        by_cases hex2 : ∃ u ∈ S, (G.outNbrs u ∩ S).card = 2
        · obtain ⟨u, huS, hd2⟩ := hex2
          have hB3 : 6 ≤ (internalKOutBall G S 3 u).card := by
            have h := deltaOutGe2_pointwise_kBall_ge_two_k 3 (by omega) H hH_free hH_min2 (eS.symm ⟨u, huS⟩)
            rw [card_internalKOutBall_eq_induced G S 3 u huS] at h; exact h
          have hbdry_ge2 : 2 ≤ (G.kOutBall 3 u ∩ outBdry G S).card := by
            have hsub : G.outNbrs u \ S ⊆ G.kOutBall 3 u ∩ outBdry G S := fun b hb =>
              Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (G.cumBall_eq_true_iff 3 u b).mpr ⟨1, le_rfl, by omega, ⟨b, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2, rfl⟩⟩⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huS, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩⟩
            have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs u) S
            have h2 := outNbrs_card_of_reg hregG u; have h3 := Finset.card_le_card hsub; omega
          have := hatom_ineq u huS; omega
        · push Not at hex2
          have hH_min3 : ∀ i : Fin S.card, 3 ≤ (H.outNbrs i).card := fun i => by
            have h1 := hH_min2 i; rw [hH_out i] at h1 ⊢; have h2 := hex2 (eS i).1 (eS i).2; omega
          obtain ⟨u, huS⟩ := hSne
          have hB3 : 9 ≤ (internalKOutBall G S 3 u).card := by
            have h := deltaOutGe3_qfree3_threeBall_ge_nine H hH_free hH_min3 (eS.symm ⟨u, huS⟩)
            rw [card_internalKOutBall_eq_induced G S 3 u huS] at h; exact h
          have := hatom_ineq u huS; omega
      -- Substep 4: `W := {u ∈ S | 3 ≤ d_H^+(u)}` is empty!
      let W : Finset (Fin m) := S.filter fun u => 3 ≤ (G.outNbrs u ∩ S).card
      have hW_empty : W = ∅ := by
        by_contra hW_ne
        have hW_pos : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW_ne
        -- Any `u0 ∈ A1` has `G.outNbrs u0 \ S = outBdry G S`, so any `x ∈ S` with a ≤2-walk in `H` to `A1` has
        -- `outBdry G S ⊆ G.kOutBall 3 x`, hence `|B_3^{H,+}(x)| ≤ 4` and `d_H^+(x) ≤ 2` (`x ∉ W`)!
        have hA1_dom : ∀ u0 ∈ A1, outBdry G S ⊆ G.outNbrs u0 := fun u0 hu0 => by
          have hu0S := (Finset.mem_filter.mp hu0).1
          have hd1 := (Finset.mem_filter.mp hu0).2
          have hsub : G.outNbrs u0 \ S ⊆ outBdry G S := fun b hb =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u0, hu0S, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs u0) S
          have h2 := outNbrs_card_of_reg hregG u0
          have heq : G.outNbrs u0 \ S = outBdry G S := Finset.eq_of_subset_of_card_le hsub (by omega)
          exact heq ▸ Finset.sdiff_subset
        have hno_W_to_A1 : ∀ x ∈ S, ∀ u0 ∈ A1,
            (∃ t : ℕ, t ≤ 2 ∧ HasWalkRel (fun a b => a ∈ S ∧ b ∈ S ∧ G.adj a b = true) t x u0) → x ∉ W := by
          intro x hxS u0 hu0 ⟨t, ht2, hwx⟩ hxW
          have hbdry_sub : outBdry G S ⊆ G.kOutBall 3 x ∩ outBdry G S := fun b hb => by
            refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 3 x b).mpr ⟨t + 1, by omega, by omega,
                G.hasWalk_trans ((HasWalkRel_adj_iff G t x u0).mp (hwx.mono fun _ _ h => h.2.2))
                  ⟨b, (Finset.mem_filter.mp (hA1_dom u0 hu0 hb)).2, rfl⟩⟩⟩, hb⟩
          have h1 := Finset.card_le_card hbdry_sub
          have h2 := hatom_ineq x hxS
          have h3 := hInt_ge_deg2 x hxS
          have h4 := (Finset.mem_filter.mp hxW).2
          omega
        -- Since `H` is strongly connected, `W.Nonempty`, `A1.Nonempty`, and `W` is disjoint from `A1`,
        -- there exists an arc `v → r` in `H` with `v ∈ W` and `r ∈ S \ W`!
        obtain ⟨w0, hw0⟩ := hW_pos; obtain ⟨a0, ha0⟩ := hA1_ne
        have hw0S := (Finset.mem_filter.mp hw0).1; have ha0S := (Finset.mem_filter.mp ha0).1
        have hwa_ne : w0 ≠ a0 := fun heq => by subst heq; have := (Finset.mem_filter.mp hw0).2; have := (Finset.mem_filter.mp ha0).2; omega
        obtain ⟨L, hL1, hw_wa⟩ := hH_sc (eS.symm ⟨w0, hw0S⟩) (eS.symm ⟨a0, ha0S⟩)
          (fun h => hwa_ne (congrArg (fun z => (eS z).1) h |> fun h' => by simpa using h'))
        obtain ⟨p, hp0, hpl, hpa⟩ := fun_of_hasWalk H L _ _ hw_wa
        have hexit_W : ∃ j : Fin L, (eS (p j.castSucc)).1 ∈ W ∧ (eS (p j.succ)).1 ∉ W := by
          by_contra hnone; push Not at hnone
          have hind : ∀ (r : ℕ) (hr : r ≤ L), (eS (p ⟨r, by omega⟩)).1 ∈ W := fun r => by
            induction r with
            | zero => intro _; simpa [hp0] using hw0
            | succ r ih => intro hr; exact hnone ⟨r, by omega⟩ (ih (by omega))
          have ha0W : a0 ∈ W := by
            have := hind L le_rfl
            rw [show (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L from rfl, hpl] at this
            simpa using this
          have := (Finset.mem_filter.mp ha0W).2; have := (Finset.mem_filter.mp ha0).2; omega
        obtain ⟨j, hvW, hrNotW⟩ := hexit_W
        let v := (eS (p j.castSucc)).1
        let r := (eS (p j.succ)).1
        have hvS : v ∈ S := (Finset.mem_filter.mp hvW).1
        have hrS : r ∈ S := (eS _).2
        have hvr : G.adj v r = true := hpa j
        -- `r ∉ A1` (since `v → r` is a 1-walk from `v ∈ W`!), so `d_H^+(r) = 2` (`e(r) = 2`), giving `|B_3^+(v) ∩ ∂S| ≥ 2`!
        have hr_notA1 : r ∉ A1 := fun hrA1 =>
          hno_W_to_A1 v hvS r hrA1 ⟨1, by omega, ⟨r, ⟨hvS, hrS, hvr⟩, rfl⟩⟩ hvW
        have hr_deg2 : (G.outNbrs r ∩ S).card = 2 := by
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs r) S
          have h2 := he_le_κ r hrS; have h3 := outNbrs_card_of_reg hregG r
          have hne1 : (G.outNbrs r ∩ S).card ≠ 1 := fun h => hr_notA1 (Finset.mem_filter.mpr ⟨hrS, h⟩)
          have hlt3 : ¬(3 ≤ (G.outNbrs r ∩ S).card) := fun h => hrNotW (Finset.mem_filter.mpr ⟨hrS, h⟩)
          omega
        have hv_bdry_ge2 : 2 ≤ (G.kOutBall 3 v ∩ outBdry G S).card := by
          have hsub : G.outNbrs r \ S ⊆ G.kOutBall 3 v ∩ outBdry G S := fun b hb =>
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 3 v b).mpr ⟨2, by omega, by omega,
                ⟨r, hvr, ⟨b, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2, rfl⟩⟩⟩⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨r, hrS, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩⟩
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs r) S
          have h2 := outNbrs_card_of_reg hregG r; have h3 := Finset.card_le_card hsub; omega
        -- Every `a ∈ O_H(v)` has `a ∉ A1`, hence `d_H^+(a) ≥ 2`!
        have hv_out_ge2 : ∀ a ∈ G.outNbrs v ∩ S, 2 ≤ (G.outNbrs a ∩ S).card := fun a ha => by
          have haS := (Finset.mem_inter.mp ha).2
          have hva := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
          have ha_notA1 : a ∉ A1 := fun haA1 =>
            hno_W_to_A1 v hvS a haA1 ⟨1, by omega, ⟨a, ⟨hvS, haS, hva⟩, rfl⟩⟩ hvW
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs a) S
          have h2 := he_le_κ a haS; have h3 := outNbrs_card_of_reg hregG a
          have hne1 : (G.outNbrs a ∩ S).card ≠ 1 := fun h => ha_notA1 (Finset.mem_filter.mpr ⟨haS, h⟩)
          omega
        -- Now `|B_3^{H,+}(v)| ≥ 6` (both for `d_H^+(v) = 4` and `d_H^+(v) = 3`), contradicting `6 + 2 ≤ 7`!
        have hv_int_ge6 : 6 ≤ (internalKOutBall G S 3 v).card := by
          have hv_deg := (Finset.mem_filter.mp hvW).2
          change 3 ≤ (G.outNbrs v ∩ S).card at hv_deg
          by_cases hv4 : 4 ≤ (G.outNbrs v ∩ S).card
          · have := hInt_ge_deg2 v hvS; omega
          · have hv3 : (G.outNbrs v ∩ S).card = 3 := by omega
            -- `G[O_H(v)]` has size 3 and is `QFree(3)` ⇒ acyclic, so its sink `a3` sends ≥2 arcs to `S_2^{H,+}(v)`,
            -- plus `S_3^{H,+}(v)` is nonempty (from strong connectivity of `H` + `QFree(3)`), giving `3 + 2 + 1 = 6`!
            obtain ⟨a3, ha3_mem, ha3_sink⟩ := qfree_small_set_exists_sink G hfreeG (G.outNbrs v ∩ S)
              (Finset.card_pos.mp (by omega)) (by omega)
            have ha3S := (Finset.mem_inter.mp ha3_mem).2
            have hva3 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha3_mem).1).2
            have hS2_sub : G.outNbrs a3 ∩ S ⊆ internalKOutBall G S 2 v \ (G.outNbrs v ∩ S) := fun y hy => by
              obtain ⟨ha3y, hyS⟩ := Finset.mem_inter.mp hy
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                2, by omega, le_rfl, ⟨a3, ⟨hvS, ha3S, hva3⟩, ⟨y, ⟨ha3S, hyS, (Finset.mem_filter.mp ha3y).2⟩, rfl⟩⟩⟩,
                fun hyv => by
                  have : y ∈ G.outNbrs a3 ∩ (G.outNbrs v ∩ S) := Finset.mem_inter.mpr ⟨ha3y, hyv⟩
                  rw [ha3_sink] at this; exact Finset.notMem_empty y this⟩
            -- Also show `internalKOutBall G S 3 v \ internalKOutBall G S 2 v` is nonempty (pick `w ∈ I_H(v)`, shortest walk `v → w` in `H` has len ≥ 3)!
            have hS3_ne : (internalKOutBall G S 3 v \ internalKOutBall G S 2 v).Nonempty := by
              let vi : Fin S.card := eS.symm ⟨v, hvS⟩
              have hne_u : ∃ u : Fin S.card, u ≠ vi := by
                by_cases h0 : vi.val = 0
                · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
              obtain ⟨u, hu⟩ := hne_u
              obtain ⟨L', hL'1, hw'⟩ := hH_sc u vi hu
              obtain ⟨q, _, hql, hqa⟩ := fun_of_hasWalk H L' u vi hw'
              let wi := q ⟨L' - 1, by omega⟩
              have hwi_v : H.adj wi vi = true := by
                have h := hqa ⟨L' - 1, by omega⟩
                have hl : (⟨L' - 1, by omega⟩ : Fin L').succ = Fin.last L' := Fin.ext (by dsimp; omega)
                rw [hl, hql] at h; exact h
              have hwi_ne : wi ≠ vi := fun h => by rw [h, H.irrefl] at hwi_v; cases hwi_v
              obtain ⟨M', hM'1, hvw⟩ := hH_sc vi wi hwi_ne.symm
              have hex_vw : ∃ t, 1 ≤ t ∧ H.hasWalk t vi wi := ⟨M', hM'1, hvw⟩
              let d0 := Nat.find hex_vw
              obtain ⟨hd0_1, hwd0⟩ := Nat.find_spec hex_vw
              have hd0_3 : 3 ≤ d0 := by
                by_contra hlt; exact hH_free ⟨d0 + 1, by omega, by omega, vi, H.hasWalk_trans hwd0 ⟨vi, hwi_v, rfl⟩⟩
              obtain ⟨rwalk, hr0, hrl, hra⟩ := fun_of_hasWalk H d0 vi wi hwd0
              let x3 := (eS (rwalk ⟨3, by omega⟩)).1
              have hwalk_H_to_int : ∀ (t : ℕ) (b : Fin S.card), H.hasWalk t vi b →
                  HasWalkRel (fun a c => a ∈ S ∧ c ∈ S ∧ G.adj a c = true) t v (eS b).1 := fun t => by
                induction t with
                | zero => intro b hb; change vi = b at hb; subst hb; dsimp only [vi]; simp only [Equiv.apply_symm_apply]; rfl
                | succ t ih =>
                    intro b ⟨z, hviz, hzb⟩
                    have hrest : ∀ (r : ℕ) (a b : Fin S.card), H.hasWalk r a b →
                        HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ G.adj x y = true) r (eS a).1 (eS b).1 := fun r => by
                      induction r with
                      | zero => intro a b h; change a = b at h; subst h; rfl
                      | succ r ihr => intro a b ⟨c, hac, hcb⟩; exact ⟨(eS c).1, ⟨(eS a).2, (eS c).2, hac⟩, ihr c b hcb⟩
                    have h1 := hrest (t + 1) vi b ⟨z, hviz, hzb⟩
                    simpa [vi] using h1
              have hwalk_int_to_H : ∀ (t : ℕ) (a b : Fin S.card),
                  HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ G.adj x y = true) t (eS a).1 (eS b).1 →
                  H.hasWalk t a b := fun t => by
                induction t with
                | zero => intro a b h; change (eS a).1 = (eS b).1 at h; exact eS.injective (Subtype.ext h)
                | succ t ih =>
                    intro a b ⟨z, ⟨_, hzS, haz⟩, hzb⟩
                    refine ⟨eS.symm ⟨z, hzS⟩, ?_, ih _ b (by simpa using hzb)⟩
                    change G.adj (eS a).1 (eS (eS.symm ⟨z, hzS⟩)).1 = true; simpa using haz
              have h3_reach : H.hasWalk 3 vi (rwalk ⟨3, by omega⟩) := by
                let g : Fin 4 → Fin S.card := fun i => rwalk ⟨i.val, by omega⟩
                simpa [g, hr0] using hasWalk_of_fun H 3 g (fun i => hra ⟨i.val, by omega⟩)
              have h3_tail : H.hasWalk (d0 - 3) (rwalk ⟨3, by omega⟩) wi := by
                let g : Fin (d0 - 3 + 1) → Fin S.card := fun i => rwalk ⟨3 + i.val, by omega⟩
                have hwg := hasWalk_of_fun H (d0 - 3) g (fun i => hra ⟨3 + i.val, by omega⟩)
                have h0 : g 0 = rwalk ⟨3, by omega⟩ := by simp [g]
                have hl : g (Fin.last (d0 - 3)) = wi := by
                  rw [← hrl]; dsimp [g]; congr 1; apply Fin.ext; dsimp [Fin.last]; omega
                rwa [h0, hl] at hwg
              refine ⟨x3, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                3, by omega, le_rfl, hwalk_H_to_int 3 _ h3_reach⟩, fun h2 => ?_⟩⟩
              obtain ⟨t, ht1, ht2, hwt⟩ := (Finset.mem_filter.mp h2).2
              have hwtH : H.hasWalk t vi (rwalk ⟨3, by omega⟩) := hwalk_int_to_H t vi _ (by simpa [vi] using hwt)
              exact Nat.find_min hex_vw (by omega : t + (d0 - 3) < d0) ⟨by omega, H.hasWalk_trans hwtH h3_tail⟩
            have h1_sub_2 : G.outNbrs v ∩ S ⊆ internalKOutBall G S 2 v := fun y hy =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, by omega,
                ⟨y, ⟨hvS, (Finset.mem_inter.mp hy).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2⟩, rfl⟩⟩
            have h2_sub_3 : internalKOutBall G S 2 v ⊆ internalKOutBall G S 3 v := fun y hy => by
              obtain ⟨t, ht1, ht2, hw⟩ := (Finset.mem_filter.mp hy).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht1, by omega, hw⟩
            have hc12 := Finset.card_sdiff_add_card_eq_card h1_sub_2
            have hc23 := Finset.card_sdiff_add_card_eq_card h2_sub_3
            have hS2_ge2 : 2 ≤ (internalKOutBall G S 2 v \ (G.outNbrs v ∩ S)).card :=
              (hv_out_ge2 a3 ha3_mem).trans (Finset.card_le_card hS2_sub)
            have hS3_ge1 : 1 ≤ (internalKOutBall G S 3 v \ internalKOutBall G S 2 v).card := Finset.card_pos.mpr hS3_ne
            omega
        have := hatom_ineq v hvS; omega
      -- Substep 5: Finish `W = ∅`! Every `u ∈ S` has `e(u) ≥ 2` (and `3` on `A1`), so `2 |S| + |A1| ≤ 12` ⇒ `|S| ∈ {4, 5}`!
      have he_sum_le12 : ∑ u ∈ S, (G.outNbrs u \ S).card ≤ 12 := by
        have hL : ∑ u ∈ S, (G.outNbrs u \ S).card =
            ∑ u ∈ S, ∑ b ∈ outBdry G S, if G.adj u b = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.card_filter]; congr 1; ext b
          simp only [Finset.mem_sdiff, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            outBdry, Finset.mem_biUnion]
          exact ⟨fun ⟨hub, hbS⟩ => ⟨⟨⟨u, hu, hub⟩, hbS⟩, hub⟩, fun ⟨⟨_, hbS⟩, hub⟩ => ⟨hub, hbS⟩⟩
        rw [hL, Finset.sum_comm]
        calc ∑ b ∈ outBdry G S, ∑ u ∈ S, (if G.adj u b = true then 1 else 0)
            ≤ ∑ b ∈ outBdry G S, (G.inNbrs b).card := Finset.sum_le_sum fun b _ => by
                rw [← Finset.card_filter]
                exact Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          _ = 12 := by rw [Finset.sum_congr rfl (fun b _ => inNbrs_card_of_reg hregG b), Finset.sum_const, smul_eq_mul, hS_bdry, hκ3]
      have he_eq_sum : ∑ u ∈ S, (G.outNbrs u \ S).card = 2 * S.card + A1.card := by
        have hpt : ∀ u ∈ S, (G.outNbrs u \ S).card = 2 + if u ∈ A1 then 1 else 0 := fun u hu => by
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs u) S
          have h2 := he_le_κ u hu; have h3 := outNbrs_card_of_reg hregG u
          have hnotW : ¬(3 ≤ (G.outNbrs u ∩ S).card) := fun h =>
            Finset.notMem_empty u (hW_empty ▸ Finset.mem_filter.mpr ⟨hu, h⟩)
          by_cases huA1 : u ∈ A1
          · have hd1 := (Finset.mem_filter.mp huA1).2; simp only [huA1, ↓reduceIte]; omega
          · have hd_ne1 : (G.outNbrs u ∩ S).card ≠ 1 := fun h => huA1 (Finset.mem_filter.mpr ⟨hu, h⟩)
            simp only [huA1, ↓reduceIte]; omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ S), mul_comm]
        rfl
      have hA1_pos : 1 ≤ A1.card := Finset.card_pos.mpr hA1_ne
      have hS_45 : S.card = 4 ∨ S.card = 5 := by omega
      have hST_sum : S.card + (extSet G S).card = m - 3 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (outClos G S))
        have h2 := outBdry_add_card_eq_outClos G S
        rw [Finset.card_univ, Fintype.card_fin] at h1
        rw [hS_bdry, hκ3] at h2
        change (extSet G S).card + (outClos G S).card = m at h1; omega
      obtain ⟨u0, hu0A1⟩ := hA1_ne
      have hu0S : u0 ∈ S := (Finset.mem_filter.mp hu0A1).1
      have hA1_dom0 : outBdry G S ⊆ G.outNbrs u0 := by
        have hd1 := (Finset.mem_filter.mp hu0A1).2
        have hsub : G.outNbrs u0 \ S ⊆ outBdry G S := fun b hb =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u0, hu0S, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩
        have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs u0) S
        have h2 := outNbrs_card_of_reg hregG u0
        have heq : G.outNbrs u0 \ S = outBdry G S := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact heq ▸ Finset.sdiff_subset
      rcases hS_45 with hS4 | hS5
      · -- `|S| = 4` ⇒ `|T| ≥ 6`, yet `u0 ∈ A1` has `|B_3^{H,+}(u0)| + |B_3^+(u0) ∩ ∂S| ≥ 3 + 3 = 6`, `6 + 6 = 12 > 11`!
        have hbdry3 : 3 ≤ (G.kOutBall 3 u0 ∩ outBdry G S).card := by
          have hsub : outBdry G S ⊆ G.kOutBall 3 u0 ∩ outBdry G S := fun b hb =>
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 3 u0 b).mpr ⟨1, le_rfl, by omega, ⟨b, (Finset.mem_filter.mp (hA1_dom0 hb)).2, rfl⟩⟩⟩, hb⟩
          have := Finset.card_le_card hsub; rw [hS_bdry, hκ3] at this; exact this
        have hInt3 : 3 ≤ (internalKOutBall G S 3 u0).card := by
          have := hInt_ge_deg2 u0 hu0S; have := (Finset.mem_filter.mp hu0A1).2; omega
        have := hatom_ineq u0 hu0S; omega
      · -- `|S| = 5` ⇒ `|T| ≥ 5`, so every `x ∈ B_2^{H,-}(u0)` hits all 3 of `∂S` ⇒ `|B_3^{H,+}(x)| ≤ 3` ⇒ `x ∈ A1`!
        -- Since `|B_2^{H,-}(u0)| ≥ 2` and `u0 ∉ B_2^{H,-}(u0)`, `|A1| ≥ 3`, contradicting `2 * 5 + |A1| ≤ 12`!
        let B2in_u0 := H.kInBall 2 (eS.symm ⟨u0, hu0S⟩)
        have hB2in_ge2 : 2 ≤ B2in_u0.card := by
          have hHrev_sc : ∀ a b : Fin S.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ H.rev.hasWalk t a b := by
            intro a b hab
            obtain ⟨t, ht1, hw⟩ := hH_sc b a hab.symm
            obtain ⟨p, hp0, hpl, hpa⟩ := fun_of_hasWalk H t b a hw
            let pr : Fin (t + 1) → Fin S.card := fun i => p ⟨t - i.val, by omega⟩
            have hpr : ∀ i : Fin t, H.rev.adj (pr i.castSucc) (pr i.succ) = true := fun i => by
              have h := hpa ⟨t - 1 - i.val, by omega⟩
              have h1 : (⟨t - 1 - i.val, by omega⟩ : Fin t).succ = ⟨t - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
              have h2 : (⟨t - 1 - i.val, by omega⟩ : Fin t).castSucc = ⟨t - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1, h2] at h; exact h
            have hwr := hasWalk_of_fun H.rev t pr hpr
            have h0 : pr 0 = a := by simpa [pr, Fin.last] using hpl
            have hl : pr (Fin.last t) = b := by simpa [pr] using hp0
            rw [h0, hl] at hwr; exact ⟨t, ht1, hwr⟩
          have h1 := sc_qfree_internal_ball_ge_deg_add (k := 2) (by omega) H.rev
            (H.rev_not_hasDirectedCycleLe (fun ⟨t, h1, h2, v, hw⟩ => hH_free ⟨t, h1, by omega, v, hw⟩))
            hHrev_sc (by omega) (eS.symm ⟨u0, hu0S⟩)
          have hin_pos : 1 ≤ (H.rev.outNbrs (eS.symm ⟨u0, hu0S⟩)).card := by
            let ui := eS.symm ⟨u0, hu0S⟩
            have hne_v : ∃ v : Fin S.card, v ≠ ui := by
              by_cases h0 : ui.val = 0
              · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
              · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            obtain ⟨v, hv⟩ := hne_v
            obtain ⟨t, ht1, hw⟩ := hHrev_sc ui v hv.symm
            obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
            obtain ⟨z, hiz, _⟩ := hw
            exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiz⟩⟩
          have heq_rev : H.rev.kOutBall 2 (eS.symm ⟨u0, hu0S⟩) = B2in_u0 := by
            ext x; simp only [B2in_u0, OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter,
              Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
            have hrev_w : ∀ t a b, H.rev.hasWalk t a b ↔ H.hasWalk t b a := fun t => by
              induction t with
              | zero => intro a b; exact ⟨fun h => h.symm, fun h => h.symm⟩
              | succ t ih =>
                  intro a b; constructor
                  · rintro ⟨z, haz, hzb⟩; exact H.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
                  · intro hw
                    obtain ⟨p, hp0, hpl, hpa⟩ := fun_of_hasWalk H (t + 1) b a hw
                    let pr : Fin (t + 2) → Fin S.card := fun i => p ⟨t + 1 - i.val, by omega⟩
                    have hpr : ∀ i : Fin (t + 1), H.rev.adj (pr i.castSucc) (pr i.succ) = true := fun i => by
                      have h := hpa ⟨t - i.val, by omega⟩
                      have h1 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).succ = ⟨t + 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
                      have h2 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).castSucc = ⟨t + 1 - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                      rw [h1, h2] at h; exact h
                    have hwr := hasWalk_of_fun H.rev (t + 1) pr hpr
                    have h0 : pr 0 = a := by simpa [pr, Fin.last] using hpl
                    have hl : pr (Fin.last (t + 1)) = b := by simpa [pr] using hp0
                    rwa [h0, hl] at hwr
            exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hrev_w t _ x
          rw [heq_rev] at h1; omega
        have hB2in_sub_A1 : insert u0 (B2in_u0.image fun i => (eS i).1) ⊆ A1 := by
          refine Finset.insert_subset hu0A1 fun x hx => ?_
          obtain ⟨xi, hxi, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨t, ht1, ht2, hwt⟩ := (H.cumBall_eq_true_iff 2 xi (eS.symm ⟨u0, hu0S⟩)).mp (Finset.mem_filter.mp hxi).2
          have hbdry3 : 3 ≤ (G.kOutBall 3 (eS xi).1 ∩ outBdry G S).card := by
            have hsub : outBdry G S ⊆ G.kOutBall 3 (eS xi).1 ∩ outBdry G S := fun b hb => by
              have hwkG := inducedDigraph_hasWalk G (fun i => (eS i).1) t xi (eS.symm ⟨u0, hu0S⟩) hwt
              simp only [Equiv.apply_symm_apply] at hwkG
              exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (G.cumBall_eq_true_iff 3 (eS xi).1 b).mpr ⟨t + 1, by omega, by omega,
                  G.hasWalk_trans hwkG ⟨b, (Finset.mem_filter.mp (hA1_dom0 hb)).2, rfl⟩⟩⟩, hb⟩
            have := Finset.card_le_card hsub; rw [hS_bdry, hκ3] at this; exact this
          have h1 := hatom_ineq (eS xi).1 (eS xi).2
          have h2 := hInt_ge_deg2 (eS xi).1 (eS xi).2
          have h3 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS xi).1) S
          have h4 := he_le_κ (eS xi).1 (eS xi).2; have h5 := outNbrs_card_of_reg hregG (eS xi).1
          exact Finset.mem_filter.mpr ⟨(eS xi).2, by omega⟩
        have hu0_not_img : u0 ∉ B2in_u0.image (fun i => (eS i).1) := fun h => by
          obtain ⟨xi, hxi, hxeq⟩ := Finset.mem_image.mp h
          have hxieq : xi = eS.symm ⟨u0, hu0S⟩ := eS.injective (Subtype.ext (by simpa using hxeq))
          subst hxieq
          obtain ⟨t, ht1, ht2, hwt⟩ := (H.cumBall_eq_true_iff 2 _ _).mp (Finset.mem_filter.mp hxi).2
          exact hH_free ⟨t, ht1, by omega, _, hwt⟩
        have hA1_ge3 : 3 ≤ A1.card := by
          have hc := Finset.card_le_card hB2in_sub_A1
          rw [Finset.card_insert_of_notMem hu0_not_img,
            Finset.card_image_of_injective _ (fun _ _ h => eS.injective (Subtype.ext h))] at hc
          omega
        omega
  -- Combine forward + reverse + `CH(4)`!
  refine ⟨fun {n} hn D hfree hreg => ⟨hfwd hn D hfree hreg, ?_⟩, fun {n} hn D hfree4 hreg => ?_⟩
  · obtain ⟨v, hv⟩ := hfwd hn D.rev (D.rev_not_hasDirectedCycleLe hfree) ⟨hreg.2, hreg.1⟩
    refine ⟨v, ?_⟩
    have heq : D.rev.kOutBall 3 v = D.kInBall 3 v := by
      ext x; simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff]
      have hrev_w : ∀ t a b, D.rev.hasWalk t a b ↔ D.hasWalk t b a := fun t => by
        induction t with
        | zero => intro a b; exact ⟨fun h => h.symm, fun h => h.symm⟩
        | succ t ih =>
            intro a b; constructor
            · rintro ⟨z, haz, hzb⟩; exact D.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
            · intro hw
              obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk D (t + 1) b a hw
              let fr : Fin (t + 2) → Fin n := fun i => f ⟨t + 1 - i.val, by omega⟩
              have hfr : ∀ i : Fin (t + 1), D.rev.adj (fr i.castSucc) (fr i.succ) = true := fun i => by
                have h := hfa ⟨t - i.val, by omega⟩
                have h1 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).succ = ⟨t + 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).castSucc = ⟨t + 1 - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2] at h; exact h
              have hwr := hasWalk_of_fun D.rev (t + 1) fr hfr
              have h0 : fr 0 = a := by simpa [fr, Fin.last] using hfl
              have hl : fr (Fin.last (t + 1)) = b := by simpa [fr] using hf0
              rwa [h0, hl] at hwr
      exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hrev_w t v x
    rwa [← heq]
  · have hfree3 : ¬D.hasDirectedCycleLe 3 := fun ⟨t, h1, h2, v, hw⟩ => hfree4 ⟨t, h1, by omega, v, hw⟩
    obtain ⟨u, hu⟩ := hfwd hn D hfree3 hreg
    have hd : Disjoint (D.inNbrs u) (D.kOutBall 3 u) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨t, ht1, ht3, hw⟩ := (D.cumBall_eq_true_iff 3 u x).mp (Finset.mem_filter.mp h2).2
      exact hfree4 ⟨t + 1, by omega, by omega, u, D.hasWalk_trans hw ⟨u, (Finset.mem_filter.mp h1).2, rfl⟩⟩
    have hu_not : u ∉ D.inNbrs u ∪ D.kOutBall 3 u := by
      simp only [Finset.mem_union, OrientedDigraph.inNbrs, OrientedDigraph.kOutBall, Finset.mem_filter,
        Finset.mem_univ, true_and, D.irrefl, OrientedDigraph.cumBall_eq_true_iff]
      rintro (h | ⟨t, ht1, ht3, hw⟩)
      · cases h
      · exact hfree4 ⟨t, ht1, by omega, u, hw⟩
    have hc := Finset.card_le_univ (insert u (D.inNbrs u ∪ D.kOutBall 3 u))
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd, inNbrs_card_of_reg hreg u, Fintype.card_fin] at hc
    omega

/-! ### Section 1.7 — Pointwise `|B_4^+(u)| ≥ 12` on `δ^+ ≥ 3` `QFree(4)`, Weighted `3`-Reg `PB(4)`,
    and All-`n` `4`-Regular `PB(4)` / `CH(5)` (`V55` Thm 7) -/

/-- Helper Lemma 7.1: every `7`-vertex `QFree(4)` digraph `H` with `δ^+(H) ≥ 1` has at most `2`
    vertices of out-degree `≥ 3`. -/
private lemma qfree4_sevenVertex_degGe3_le_two {n : ℕ} (hn : n = 7) (H : OrientedDigraph n)
    (hfree : ¬H.hasDirectedCycleLe 4) (hmin1 : ∀ v : Fin n, 1 ≤ (H.outNbrs v).card) :
    (Finset.univ.filter fun v : Fin n => 3 ≤ (H.outNbrs v).card).card ≤ 2 := by
  have hstep : ∀ v ∈ (Finset.univ : Finset (Fin n)), ∃ u ∈ (Finset.univ : Finset (Fin n)), H.adj v u = true :=
    fun v _ => by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (hmin1 v)
      exact ⟨u, Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  obtain ⟨L, hL1, hL_le, f, hf_inj, _, hf_cyc, hf_min⟩ :=
    shortest_cycle_in_subset H Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hstep
  have hL_ge5 : 5 ≤ L := by
    by_contra hlt
    have hwalk : ∀ r (i0 : Fin L), H.hasWalk r (f i0) (f ⟨(i0.val + r) % L, Nat.mod_lt _ (by omega)⟩) := fun r => by
      induction r with
      | zero => intro i0; simp [Nat.mod_eq_of_lt i0.isLt]; rfl
      | succ r ih =>
          intro i0
          have h1 := ih i0
          have h2 := hf_cyc ⟨(i0.val + r) % L, Nat.mod_lt _ (by omega)⟩
          have hidx : (⟨((i0.val + r) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(i0.val + (r + 1)) % L, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp; rw [Nat.mod_add_mod, add_assoc])
          rw [hidx] at h2
          exact H.hasWalk_trans h1 ⟨_, h2, rfl⟩
    have hw := hwalk L ⟨0, by omega⟩
    have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [h0] at hw
    exact hfree ⟨L, hL1, by omega, f ⟨0, by omega⟩, hw⟩
  have hL_le7 : L ≤ 7 := by rw [Finset.card_univ, Fintype.card_fin] at hL_le; omega
  let C : Finset (Fin n) := Finset.univ.image f
  have hC_card : C.card = L := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  -- Helper: walk along `f` of length `r`.
  have hwalk_f : ∀ (r : ℕ) (i0 : Fin L),
      ∃ p : Fin (r + 1) → Fin n, (∀ s, p s ∈ (Finset.univ : Finset (Fin n))) ∧ p 0 = f i0 ∧
        p (Fin.last r) = f ⟨(i0.val + r) % L, Nat.mod_lt _ (by omega)⟩ ∧
        ∀ s : Fin r, H.adj (p s.castSucc) (p s.succ) = true := fun r i0 => by
    refine ⟨fun s => f ⟨(i0.val + s.val) % L, Nat.mod_lt _ (by omega)⟩,
      fun _ => Finset.mem_univ _, by simp [Nat.mod_eq_of_lt i0.isLt], rfl, fun s => ?_⟩
    have hc := hf_cyc ⟨(i0.val + s.val) % L, Nat.mod_lt _ (by omega)⟩
    have hidx : (⟨((i0.val + s.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨(i0.val + (s.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by dsimp; rw [Nat.mod_add_mod, add_assoc])
    rwa [hidx] at hc
  -- `C` is chordless ⇒ every `c ∈ C` has `|(H.outNbrs c ∩ C)| = 1`!
  have hC_out1 : ∀ i : Fin L, (H.outNbrs (f i) ∩ C).card = 1 := fun i => by
    have hchord : ∀ j : Fin L, H.adj (f i) (f j) = true → j.val = (i.val + 1) % L := fun j hij => by
      set r := (j.val + L - i.val) % L
      have hr_lt : r < L := Nat.mod_lt _ (by omega)
      have hr_pos : 0 < r := by
        by_contra h0
        have h1 : (j.val + L - i.val) % L = 0 := by omega
        have hjeq : i.val = j.val := by
          by_cases hle : i.val ≤ j.val
          · rw [show j.val + L - i.val = (j.val - i.val) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        have : i = j := Fin.ext hjeq
        subst this; rw [H.irrefl] at hij; cases hij
      have hr1 : r = 1 := by
        by_contra hne1
        obtain ⟨p, _, hp0, hpe, hpA⟩ := hwalk_f (L - r) j
        have hpe' : p (Fin.last (L - r)) = f i := hpe.trans (congrArg f (Fin.ext (by
          dsimp only
          have hmod : (i.val + r) % L = j.val := by
            by_cases hle : i.val ≤ j.val
            · have h1 : r = j.val - i.val := by
                dsimp only [r]; rw [show j.val + L - i.val = (j.val - i.val) + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt j.isLt]
            · have h1 : r = j.val + L - i.val := by dsimp only [r]; exact Nat.mod_eq_of_lt (by omega)
              rw [h1, show i.val + (j.val + L - i.val) = j.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [← hmod, Nat.mod_add_mod, show i.val + r + (L - r) = i.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])))
        let q : Fin (L - r + 1 + 1) → Fin n := Fin.cons (f i) p
        exact hf_min (L - r + 1) (by omega) (by omega)
          ⟨q, fun _ => Finset.mem_univ _, by simp [q, hpe'],
            fun s => Fin.cases (by simpa [q, hp0] using hij) (fun m => by simpa [q] using hpA m) s⟩
      by_cases hle : i.val ≤ j.val
      · have h1 : r = j.val - i.val := by
          dsimp only [r]; rw [show j.val + L - i.val = (j.val - i.val) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [show j.val = i.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · have h1 : r = j.val + L - i.val := by dsimp only [r]; exact Nat.mod_eq_of_lt (by omega)
        have hji : i.val + 1 = L ∧ j.val = 0 := by omega
        rw [hji.1, hji.2, Nat.mod_self]
    have heq : H.outNbrs (f i) ∩ C = {f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩} := by
      ext v; simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, C, Finset.mem_image]
      constructor
      · rintro ⟨hadj, j, rfl⟩; exact congrArg f (Fin.ext (hchord j hadj))
      · rintro rfl; exact ⟨hf_cyc i, ⟨⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, rfl⟩⟩
    rw [heq, Finset.card_singleton]
  have hL_cases : L = 7 ∨ L = 6 ∨ L = 5 := by omega
  rcases hL_cases with hL7 | hL6 | hL5
  · -- `L = 7`: `C = univ`, every vertex has `outDeg = 1 < 3`, so 0 vertices of `deg ≥ 3`!
    have hC_univ : C = Finset.univ := Finset.eq_univ_of_card C (by rw [hC_card, Fintype.card_fin]; omega)
    have hfilt_e : Finset.univ.filter (fun v : Fin n => 3 ≤ (H.outNbrs v).card) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
      have hvC : v ∈ C := hC_univ.symm ▸ Finset.mem_univ v
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
      have h1 := hC_out1 i; rw [hC_univ, Finset.inter_univ] at h1
      have h3 := (Finset.mem_filter.mp hv).2; omega
    rw [hfilt_e, Finset.card_empty]; omega
  · -- `L = 6`: every `c ∈ C` has `outDeg ≤ 1 + 1 = 2 < 3`, so at most 1 vertex (`V \ C`) has `deg ≥ 3`!
    have hsub : Finset.univ.filter (fun v : Fin n => 3 ≤ (H.outNbrs v).card) ⊆ Finset.univ \ C := fun v hv => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvC => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
      have h1 := Finset.card_sdiff_add_card_inter (H.outNbrs (f i)) C
      have h2 := hC_out1 i
      have h3 : (H.outNbrs (f i) \ C).card ≤ (Finset.univ \ C).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
      have h4 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
      rw [Finset.card_univ, Fintype.card_fin, hC_card] at h4
      have h5 := (Finset.mem_filter.mp hv).2; omega
    have h4 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    rw [Finset.card_univ, Fintype.card_fin, hC_card] at h4
    have := Finset.card_le_card hsub; omega
  · -- `L = 5`: `V \ C = {x, y}` has size 2!
    have hrem2 : (Finset.univ \ C).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
      rw [Finset.card_univ, Fintype.card_fin, hC_card] at this; omega
    obtain ⟨x, y, hxy_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    let Big := Finset.univ.filter fun v : Fin n => 3 ≤ (H.outNbrs v).card
    -- Any `f i ∈ Big` must send arcs to BOTH `x` and `y`!
    have hCi_to_xy : ∀ i : Fin L, f i ∈ Big → H.adj (f i) x = true ∧ H.adj (f i) y = true := fun i hi => by
      have h1 := Finset.card_sdiff_add_card_inter (H.outNbrs (f i)) C
      have h2 := hC_out1 i
      have h3 := (Finset.mem_filter.mp hi).2
      have hsub : H.outNbrs (f i) \ C ⊆ Finset.univ \ C := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
      have heq : H.outNbrs (f i) \ C = {x, y} := by
        rw [← hrem_eq]; exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmx : x ∈ H.outNbrs (f i) \ C := by rw [heq]; exact Finset.mem_insert_self x {y}
      have hmy : y ∈ H.outNbrs (f i) \ C := by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hmx).1).2,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmy).1).2⟩
    -- Whenever `f i → z` (`z ∈ {x, y}`) and `z → f j`, we MUST have `j = (i + 1) % 5` or `j = (i + 2) % 5`!
    have hwin12 : ∀ (i j : Fin L) (z : Fin n), H.adj (f i) z = true → H.adj z (f j) = true →
        j.val = (i.val + 1) % L ∨ j.val = (i.val + 2) % L := fun i j z hiz hzj => by
      have hij_ne : i ≠ j := fun heq => by subst heq; have := H.antisymm (f i) z hiz; rw [this] at hzj; cases hzj
      set r := (j.val + L - i.val) % L
      have hr_lt : r < L := Nat.mod_lt _ (by omega)
      have hr_pos : 0 < r := by
        by_contra h0; have h1 : (j.val + L - i.val) % L = 0 := by omega
        have hjeq : i.val = j.val := by
          by_cases hle : i.val ≤ j.val
          · rw [show j.val + L - i.val = (j.val - i.val) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        exact hij_ne (Fin.ext hjeq)
      have hr12 : r = 1 ∨ r = 2 := by
        by_contra hnot
        have hr3 : 3 ≤ r := by omega
        obtain ⟨p, _, hp0, hpe, hpA⟩ := hwalk_f (L - r) j
        have hpe' : p (Fin.last (L - r)) = f i := hpe.trans (congrArg f (Fin.ext (by
          dsimp only
          have hmod : (i.val + r) % L = j.val := by
            by_cases hle : i.val ≤ j.val
            · have h1 : r = j.val - i.val := by
                dsimp only [r]; rw [show j.val + L - i.val = (j.val - i.val) + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt j.isLt]
            · have h1 : r = j.val + L - i.val := by dsimp only [r]; exact Nat.mod_eq_of_lt (by omega)
              rw [h1, show i.val + (j.val + L - i.val) = j.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [← hmod, Nat.mod_add_mod, show i.val + r + (L - r) = i.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])))
        let q : Fin (L - r + 2 + 1) → Fin n := Fin.cons (f i) (Fin.cons z p)
        have hq2 : q (Fin.succ (Fin.succ 0)) = f j := by
          dsimp only [q]; rw [Fin.cons_succ, Fin.cons_succ, hp0]
        exact hf_min (L - r + 2) (by omega) (by omega)
          ⟨q, fun _ => Finset.mem_univ _, by simp [q, hpe'],
            fun s => Fin.cases hiz (fun s' => Fin.cases (by
              change H.adj (q (Fin.succ 0)) (q (Fin.succ (Fin.succ 0))) = true
              rw [hq2]; exact hzj) (fun m => by simpa [q] using hpA m) s') s⟩
      rcases hr12 with h1 | h2
      · left
        dsimp only [r] at h1
        by_cases hle : i.val ≤ j.val
        · rw [show j.val + L - i.val = (j.val - i.val) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h1
          rw [show i.val + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have : i.val + 1 = L ∧ j.val = 0 := by omega
          rw [this.1, this.2, Nat.mod_self]
      · right
        dsimp only [r] at h2
        by_cases hle : i.val ≤ j.val
        · rw [show j.val + L - i.val = (j.val - i.val) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h2
          rw [show i.val + 2 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          have : i.val + 2 = j.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    -- Helper: if `z ∈ {x, y}` has `f i → z`, then `|(H.outNbrs z ∩ C)| ≤ 2`; if `f i1, f i2 → z` (`i1 ≠ i2`),
    -- then `|(H.outNbrs z ∩ C)| ≤ 1`; if `3` distinct `f i → z`, then `H.outNbrs z ∩ C = ∅`!
    by_contra hBig3; push Not at hBig3
    change 3 ≤ Big.card at hBig3
    have hBig_split : (Big ∩ C).card + (Big \ C).card = Big.card := by
      have := Finset.card_sdiff_add_card_inter Big C; omega
    have hBig_out_le2 : (Big \ C).card ≤ 2 := by
      have hsub : Big \ C ⊆ Finset.univ \ C := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
      have := Finset.card_le_card hsub; omega
    have hBigC_ge1 : 1 ≤ (Big ∩ C).card := by omega
    by_cases hBC1 : (Big ∩ C).card = 1
    · -- `(Big \ C).card = 2`, so BOTH `x, y ∈ Big`, and some `f i0 ∈ Big` sends arcs to both `x, y`!
      -- Then `|(H.outNbrs x ∩ C)| ≤ 2` and `|(H.outNbrs y ∩ C)| ≤ 2`, forcing `x → y` AND `y → x`, contradiction!
      have hrem_Big : Big \ C = {x, y} := by
        rw [← hrem_eq]; exact Finset.eq_of_subset_of_card_le
          (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl) (by omega)
      have hxBig : x ∈ Big := (Finset.mem_sdiff.mp (hrem_Big.symm ▸ Finset.mem_insert_self x {y})).1
      have hyBig : y ∈ Big := (Finset.mem_sdiff.mp (hrem_Big.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
      obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hBigC_ge1
      obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc0).2
      obtain ⟨h0x, h0y⟩ := hCi_to_xy i0 (Finset.mem_inter.mp hc0).1
      have hz_C_le2 : ∀ z : Fin n, H.adj (f i0) z = true → (H.outNbrs z ∩ C).card ≤ 2 := fun z h0z => by
        have hsub : H.outNbrs z ∩ C ⊆ {f ⟨(i0.val + 1) % L, Nat.mod_lt _ (by omega)⟩,
            f ⟨(i0.val + 2) % L, Nat.mod_lt _ (by omega)⟩} := fun v hv => by
          obtain ⟨hzv, hvC⟩ := Finset.mem_inter.mp hv
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvC
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hwin12 i0 j z h0z (Finset.mem_filter.mp hzv).2 with h1 | h2
          · left; exact congrArg f (Fin.ext h1)
          · right; exact congrArg f (Fin.ext h2)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hxy : H.adj x y = true := by
        have h1 := Finset.card_sdiff_add_card_inter (H.outNbrs x) C
        have h2 := hz_C_le2 x h0x; have h3 := (Finset.mem_filter.mp hxBig).2
        have hpos : 1 ≤ (H.outNbrs x \ C).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hw_rem : w ∈ ({x, y} : Finset (Fin n)) :=
          hrem_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩
        rcases Finset.mem_insert.mp hw_rem with rfl | hwy
        · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2; rw [H.irrefl] at this; cases this
        · rw [Finset.mem_singleton.mp hwy] at hw; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hyx : H.adj y x = true := by
        have h1 := Finset.card_sdiff_add_card_inter (H.outNbrs y) C
        have h2 := hz_C_le2 y h0y; have h3 := (Finset.mem_filter.mp hyBig).2
        have hpos : 1 ≤ (H.outNbrs y \ C).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hw_rem : w ∈ ({x, y} : Finset (Fin n)) :=
          hrem_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩
        rcases Finset.mem_insert.mp hw_rem with rfl | hwy
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
        · rw [Finset.mem_singleton.mp hwy] at hw
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2; rw [H.irrefl] at this; cases this
      rw [H.antisymm x y hxy] at hyx; cases hyx
    · by_cases hBC2 : (Big ∩ C).card = 2
      · -- Two distinct `f i1, f i2 ∈ Big ∩ C` AND some `z ∈ Big \ C` (`z ∈ {x, y}`):
        -- `|(H.outNbrs z ∩ C)| ≤ 1` (since `L = 5`!), and `|(H.outNbrs z \ C)| ≤ 1` (can't hit itself!), so `outDeg z ≤ 2 < 3`!
        obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Big ∩ C).card)
        obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc1).2
        obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc2).2
        have hi12 : i1 ≠ i2 := fun h => hc12 (by rw [h])
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Big \ C).card)
        have hzBig := (Finset.mem_sdiff.mp hz).1
        have hz_rem : z ∈ ({x, y} : Finset (Fin n)) := hrem_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
        have h1z : H.adj (f i1) z = true := by
          rcases Finset.mem_insert.mp hz_rem with rfl | hzy
          · exact (hCi_to_xy i1 (Finset.mem_inter.mp hc1).1).1
          · rw [Finset.mem_singleton.mp hzy]; exact (hCi_to_xy i1 (Finset.mem_inter.mp hc1).1).2
        have h2z : H.adj (f i2) z = true := by
          rcases Finset.mem_insert.mp hz_rem with rfl | hzy
          · exact (hCi_to_xy i2 (Finset.mem_inter.mp hc2).1).1
          · rw [Finset.mem_singleton.mp hzy]; exact (hCi_to_xy i2 (Finset.mem_inter.mp hc2).1).2
        -- `H.outNbrs z ∩ C` has card ≤ 1 (since `L = 5` and `i1 ≠ i2` means `{i1+1, i1+2} ∩ {i2+1, i2+2}` has size ≤ 1!).
        have hzC_le1 : (H.outNbrs z ∩ C).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun v1 hv1 v2 hv2 => ?_
          obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv1).2
          obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv2).2
          have h11 := hwin12 i1 j1 z h1z (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).1).2
          have h21 := hwin12 i2 j1 z h2z (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).1).2
          have h12 := hwin12 i1 j2 z h1z (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).1).2
          have h22 := hwin12 i2 j2 z h2z (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).1).2
          congr 1; apply Fin.ext
          have hi1L := i1.isLt; have hi2L := i2.isLt; have hj1L := j1.isLt; have hj2L := j2.isLt
          have hne_val : i1.val ≠ i2.val := fun h => hi12 (Fin.ext h)
          generalize i1.val = a1 at h11 h12 hi1L hne_val
          generalize i2.val = a2 at h21 h22 hi2L hne_val
          generalize j1.val = b1 at h11 h21 hj1L ⊢
          generalize j2.val = b2 at h12 h22 hj2L ⊢
          rw [hL5] at h11 h21 h12 h22 hi1L hi2L hj1L hj2L
          omega
        have hzOut_le1 : (H.outNbrs z \ C).card ≤ 1 := by
          have hsub : H.outNbrs z \ C ⊆ (Finset.univ \ C).erase z := fun w hw =>
            Finset.mem_erase.mpr ⟨fun heq => (by
              subst heq; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2; rw [H.irrefl] at this; cases this),
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩⟩
          have hz_in : z ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hz_in, hrem2] at hc; exact hc
        have h1 := Finset.card_sdiff_add_card_inter (H.outNbrs z) C
        have h3 := (Finset.mem_filter.mp hzBig).2; omega
      · -- `(Big ∩ C).card ≥ 3`: for EVERY `j : Fin L`, at most 2 values of `i : Fin L` satisfy `j ∈ {i+1, i+2} mod 5`,
        -- so BOTH `H.outNbrs x ∩ C = ∅` AND `H.outNbrs y ∩ C = ∅`! Then `δ^+(H) ≥ 1` forces `x → y` and `y → x`!
        have hBC3 : 3 ≤ (Big ∩ C).card := by omega
        have hzC_empty : ∀ z ∈ ({x, y} : Finset (Fin n)), H.outNbrs z ∩ C = ∅ := fun z hz => by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
          have hzj := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
          have hsub : Big ∩ C ⊆ {f ⟨(j.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩,
              f ⟨(j.val + L - 2) % L, Nat.mod_lt _ (by omega)⟩} := fun c hc => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).2
            have hiz : H.adj (f i) z = true := by
              rcases Finset.mem_insert.mp hz with rfl | hzy
              · exact (hCi_to_xy i (Finset.mem_inter.mp hc).1).1
              · rw [Finset.mem_singleton.mp hzy]; exact (hCi_to_xy i (Finset.mem_inter.mp hc).1).2
            have hw := hwin12 i j z hiz hzj
            have hiL := i.isLt; have hjL := j.isLt
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hw with h1 | h2
            · left; apply congrArg f; apply Fin.ext; dsimp only
              generalize i.val = a at h1 hiL ⊢; generalize j.val = b at h1 hjL ⊢
              rw [hL5] at h1 hiL hjL ⊢; omega
            · right; apply congrArg f; apply Fin.ext; dsimp only
              generalize i.val = a at h2 hiL ⊢; generalize j.val = b at h2 hjL ⊢
              rw [hL5] at h2 hiL hjL ⊢; omega
          have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
        have hxy : H.adj x y = true := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (hmin1 x)
          have hw_notC : w ∉ C := fun hwC => by
            have : w ∈ H.outNbrs x ∩ C := Finset.mem_inter.mpr ⟨hw, hwC⟩
            rw [hzC_empty x (Finset.mem_insert_self _ _)] at this; exact Finset.notMem_empty w this
          have hw_rem : w ∈ ({x, y} : Finset (Fin n)) := hrem_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_notC⟩
          rcases Finset.mem_insert.mp hw_rem with rfl | hwy
          · have := (Finset.mem_filter.mp hw).2; rw [H.irrefl] at this; cases this
          · rw [Finset.mem_singleton.mp hwy] at hw; exact (Finset.mem_filter.mp hw).2
        have hyx : H.adj y x = true := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (hmin1 y)
          have hw_notC : w ∉ C := fun hwC => by
            have : w ∈ H.outNbrs y ∩ C := Finset.mem_inter.mpr ⟨hw, hwC⟩
            rw [hzC_empty y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))] at this
            exact Finset.notMem_empty w this
          have hw_rem : w ∈ ({x, y} : Finset (Fin n)) := hrem_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_notC⟩
          rcases Finset.mem_insert.mp hw_rem with rfl | hwy
          · exact (Finset.mem_filter.mp hw).2
          · rw [Finset.mem_singleton.mp hwy] at hw
            have := (Finset.mem_filter.mp hw).2; rw [H.irrefl] at this; cases this
        rw [H.antisymm x y hxy] at hyx; cases hyx

/-- Helper Lemma 7.2: every `QFree(4)` digraph `H'` with `δ^+(H') ≥ 2` satisfies `7 ≤ |B_3^+(w)|`
    at every vertex `w` with `3 ≤ d^+(w)`. -/
private lemma deltaOutGe2_qfree4_deg3_threeBall_ge_seven {n : ℕ} (H : OrientedDigraph n)
    (hfree : ¬H.hasDirectedCycleLe 4) (hmin2 : ∀ v : Fin n, 2 ≤ (H.outNbrs v).card)
    (w : Fin n) (hw3 : 3 ≤ (H.outNbrs w).card) :
    7 ≤ (H.kOutBall 3 w).card := by
  have hfree3 : ¬H.hasDirectedCycleLe 3 := fun ⟨t, h1, h2, v, hw⟩ => hfree ⟨t, h1, by omega, v, hw⟩
  have hge6 : 6 ≤ (H.kOutBall 3 w).card := deltaOutGe2_pointwise_kBall_ge_two_k 3 (by omega) H hfree3 hmin2 w
  by_contra hlt; have hX3_6 : (H.kOutBall 3 w).card = 6 := by omega
  let S1 := H.outNbrs w
  let X2 := H.kOutBall 2 w
  let S2 := X2 \ S1
  let X3 := H.kOutBall 3 w
  let S3 := X3 \ X2
  have hS1_sub : S1 ⊆ X2 := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (H.cumBall_eq_true_iff 2 w x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩
  have hX2_sub : X2 ⊆ X3 := fun x hx => by
    obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 2 w x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 3 w x).mpr ⟨t, h1, by omega, hw⟩⟩
  have hno_back_w : ∀ x ∈ X3, H.adj x w = false := fun x hx => Bool.eq_false_iff.mpr fun hxw => by
    obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 3 w x).mp (Finset.mem_filter.mp hx).2
    exact hfree ⟨t + 1, by omega, by omega, w, H.hasWalk_trans hw ⟨w, hxw, rfl⟩⟩
  have hc12 := Finset.card_sdiff_add_card_eq_card hS1_sub
  have hc23 := Finset.card_sdiff_add_card_eq_card hX2_sub
  change X3.card = 6 at hX3_6
  change 3 ≤ S1.card at hw3
  change S2.card + S1.card = X2.card at hc12
  change S3.card + X2.card = X3.card at hc23
  -- Case `S3 = ∅`: then `X2` is out-closed of size 6 (`δ^+(H[X2]) ≥ 2`), contradicting `G3-1` (`|X2| ≥ 1 + 6 = 7`)!
  by_cases hS3_0 : S3.card = 0
  · have hX2_eq : X2 = X3 := by
      have := Finset.card_eq_zero.mp hS3_0
      exact Finset.eq_of_subset_of_card_le hX2_sub (by omega)
    have hX2_closed : ∀ x ∈ X2, H.outNbrs x ⊆ X2 := fun x hx y hy => by
      obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 2 w x).mp (Finset.mem_filter.mp hx).2
      have hy3 : y ∈ X3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (H.cumBall_eq_true_iff 3 w y).mpr ⟨t + 1, by omega, by omega, H.hasWalk_trans hw ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
      exact hX2_eq ▸ hy3
    let e2 : Fin X2.card ≃ X2 := X2.equivFin.symm
    let H6 : OrientedDigraph X2.card := inducedDigraph H (fun i => (e2 i).val)
    have hH6_min2 : ∀ i : Fin X2.card, 2 ≤ (H6.outNbrs i).card := fun i => by
      have heq : (H6.outNbrs i).card = (H.outNbrs (e2 i).1).card :=
        Finset.card_bij (fun j _ => (e2 j).1)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => e2.injective (Subtype.ext h))
          (fun y hy => ⟨e2.symm ⟨y, hX2_closed (e2 i).1 (e2 i).2 hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change H.adj (e2 i).1 (e2 (e2.symm ⟨y, hX2_closed (e2 i).1 (e2 i).2 hy⟩)).1 = true
            simpa using (Finset.mem_filter.mp hy).2⟩, by simp⟩)
      rw [heq]; exact hmin2 (e2 i).1
    have hH6_free3 : ¬H6.hasDirectedCycleLe 3 := inducedDigraph_not_hasDirectedCycleLe H (fun i => (e2 i).1) hfree3
    let i0 : Fin X2.card := ⟨0, by omega⟩
    have hb6 := deltaOutGe2_pointwise_kBall_ge_two_k 3 (by omega) H6 hH6_free3 hH6_min2 i0
    have hi0_not : i0 ∉ H6.kOutBall 3 i0 := fun h => by
      obtain ⟨t, h1, h2, hw⟩ := (H6.cumBall_eq_true_iff 3 i0 i0).mp (Finset.mem_filter.mp h).2
      exact hH6_free3 ⟨t, h1, h2, i0, hw⟩
    have hc := Finset.card_le_univ (insert i0 (H6.kOutBall 3 i0))
    rw [Finset.card_insert_of_notMem hi0_not, Fintype.card_fin] at hc; omega
  · -- `S3.card ≥ 1`, so `S1.card ∈ {3, 4}`, `S2.card ∈ {1, 2}`!
    have hS1_le4 : S1.card ≤ 4 := by
      -- If `S2 = ∅`, `S1` is out-closed ⇒ `S3 = ∅`, contradiction!
      have hS2_pos : 1 ≤ S2.card := by
        by_contra h0
        have hS1_eq_X2 : S1 = X2 := Finset.eq_of_subset_of_card_le hS1_sub (by omega)
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S3.card)
        obtain ⟨hz3, hzn2⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨t, ht1, ht3, hw⟩ := (H.cumBall_eq_true_iff 3 w z).mp (Finset.mem_filter.mp hz3).2
        have ht_eq3 : t = 3 := by
          by_contra hne; exact hzn2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 w z).mpr ⟨t, ht1, by omega, hw⟩⟩)
        subst ht_eq3
        obtain ⟨a, hwa, ⟨b, hab, ⟨c, hbc, hcz⟩⟩⟩ := hw; change c = z at hcz; subst c
        have hb2 : b ∈ X2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 w b).mpr ⟨2, by omega, le_rfl, ⟨a, hwa, ⟨b, hab, rfl⟩⟩⟩⟩
        have hb1 : b ∈ S1 := hS1_eq_X2 ▸ hb2
        exact hzn2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 w z).mpr ⟨2, by omega, le_rfl, ⟨b, (Finset.mem_filter.mp hb1).2, ⟨z, hbc, rfl⟩⟩⟩⟩)
      omega
    -- `S1` has size `≤ 4` in `QFree(4)` ⇒ acyclic ⇒ has a sink `a* ∈ S1` whose ≥2 out-neighbors all lie in `S2`!
    obtain ⟨aStar, haStar_S1, haStar_sink⟩ := qfree_small_set_exists_sink H hfree S1 (Finset.card_pos.mp (by omega)) hS1_le4
    have haStar_to_S2 : H.outNbrs aStar ⊆ S2 := fun y hy =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (H.cumBall_eq_true_iff 2 w y).mpr ⟨2, by omega, le_rfl,
          ⟨aStar, (Finset.mem_filter.mp haStar_S1).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩,
        fun hy1 => by
          have : y ∈ H.outNbrs aStar ∩ S1 := Finset.mem_inter.mpr ⟨hy, hy1⟩
          rw [haStar_sink] at this; exact Finset.notMem_empty y this⟩
    have hS2_ge2 : 2 ≤ S2.card := (hmin2 aStar).trans (Finset.card_le_card haStar_to_S2)
    -- Hence `(S1.card, S2.card, S3.card) = (3, 2, 1)`!
    have h321 : S1.card = 3 ∧ S2.card = 2 ∧ S3.card = 1 := by omega
    -- Every sink `s` of `S1` dominates ALL of `S2` (`|H.outNbrs s| ≥ 2 = |S2|`), and every `a ∈ S1` reaches a sink
    -- of `S1` in `≤ 2` steps (`|S1| = 3`), so every `a ∈ S1` reaches every `b ∈ S2` in `≤ 3` steps ⇒ `e(S2, S1) = 0`!
    have hno_S2_to_S1 : ∀ b ∈ S2, ∀ a ∈ S1, H.adj b a = false := fun b hb a ha => Bool.eq_false_iff.mpr fun hba => by
      -- Walk greedily inside `S1` from `a` to a sink `s` of `S1` in `≤ 2` steps!
      have hreach_sink : ∃ s ∈ S1, (H.outNbrs s ∩ S1 = ∅) ∧ ∃ t ≤ 2, H.hasWalk t a s := by
        by_cases h0 : H.outNbrs a ∩ S1 = ∅
        · exact ⟨a, ha, h0, 0, by omega, rfl⟩
        · obtain ⟨a1, ha1⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          have ha1S1 := (Finset.mem_inter.mp ha1).2
          have haa1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).1).2
          by_cases h1 : H.outNbrs a1 ∩ S1 = ∅
          · exact ⟨a1, ha1S1, h1, 1, by omega, ⟨a1, haa1, rfl⟩⟩
          · obtain ⟨a2, ha2⟩ := Finset.nonempty_iff_ne_empty.mpr h1
            have ha2S1 := (Finset.mem_inter.mp ha2).2
            have ha1a2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha2).1).2
            have ha2_sink : H.outNbrs a2 ∩ S1 = ∅ := by
              refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
              have hzS1 := (Finset.mem_inter.mp hz).2
              have ha2z := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
              have hne01 : a ≠ a1 := fun h => by subst h; rw [H.irrefl] at haa1; cases haa1
              have hne12 : a1 ≠ a2 := fun h => by subst h; rw [H.irrefl] at ha1a2; cases ha1a2
              have hne02 : a ≠ a2 := fun h => by subst h; exact hfree ⟨2, by omega, by omega, a, ⟨a1, haa1, ⟨a, ha1a2, rfl⟩⟩⟩
              have hS1_eq : S1 = {a, a1, a2} := (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset ha (Finset.insert_subset ha1S1 (Finset.singleton_subset_iff.mpr ha2S1)))
                (by rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
                      Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]; omega)).symm
              rw [hS1_eq] at hzS1
              rcases Finset.mem_insert.mp hzS1 with hza | h12
              · rw [hza] at ha2z
                exact hfree ⟨3, by omega, by omega, a, ⟨a1, haa1, ⟨a2, ha1a2, ⟨a, ha2z, rfl⟩⟩⟩⟩
              · rcases Finset.mem_insert.mp h12 with hza1 | h2'
                · rw [hza1] at ha2z
                  exact hfree ⟨2, by omega, by omega, a1, ⟨a2, ha1a2, ⟨a1, ha2z, rfl⟩⟩⟩
                · rw [Finset.mem_singleton.mp h2'] at ha2z; rw [H.irrefl] at ha2z; cases ha2z
            exact ⟨a2, ha2S1, ha2_sink, 2, le_rfl, ⟨a1, haa1, ⟨a2, ha1a2, rfl⟩⟩⟩
      obtain ⟨s, hsS1, hs_sink, t, ht2, hwas⟩ := hreach_sink
      have hs_sub : H.outNbrs s ⊆ S2 := fun y hy =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (H.cumBall_eq_true_iff 2 w y).mpr ⟨2, by omega, le_rfl,
            ⟨s, (Finset.mem_filter.mp hsS1).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩,
          fun hy1 => by
            have : y ∈ H.outNbrs s ∩ S1 := Finset.mem_inter.mpr ⟨hy, hy1⟩
            rw [hs_sink] at this; exact Finset.notMem_empty y this⟩
      have hs_eq : H.outNbrs s = S2 := Finset.eq_of_subset_of_card_le hs_sub (by have := hmin2 s; omega)
      have hb' : b ∈ H.outNbrs s := by rw [hs_eq]; exact hb
      have hsb : H.adj s b = true := (Finset.mem_filter.mp hb').2
      exact hfree ⟨t + 2, by omega, by omega, a, H.hasWalk_trans hwas ⟨b, hsb, ⟨a, hba, rfl⟩⟩⟩
    -- Now `S2` has size 2 (`QFree(2)`) ⇒ has a sink `b* ∈ S2` whose ≥2 out-neighbors ALL lie in `S3`, contradicting `S3.card = 1`!
    obtain ⟨bStar, hbStar_S2, hbStar_sink⟩ := qfree_small_set_exists_sink H hfree S2 (Finset.card_pos.mp (by omega)) (by omega)
    have hbStar_to_S3 : H.outNbrs bStar ⊆ S3 := fun y hy => by
      have hbStar_X2 : bStar ∈ X2 := (Finset.mem_sdiff.mp hbStar_S2).1
      obtain ⟨t, ht1, ht2, hwb⟩ := (H.cumBall_eq_true_iff 2 w bStar).mp (Finset.mem_filter.mp hbStar_X2).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (H.cumBall_eq_true_iff 3 w y).mpr ⟨t + 1, by omega, by omega, H.hasWalk_trans hwb ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩,
        fun hy2 => ?_⟩
      by_cases hy1 : y ∈ S1
      · have := hno_S2_to_S1 bStar hbStar_S2 y hy1; rw [(Finset.mem_filter.mp hy).2] at this; cases this
      · have hyS2 : y ∈ S2 := Finset.mem_sdiff.mpr ⟨hy2, hy1⟩
        have : y ∈ H.outNbrs bStar ∩ S2 := Finset.mem_inter.mpr ⟨hy, hyS2⟩
        rw [hbStar_sink] at this; exact Finset.notMem_empty y this
    have := (hmin2 bStar).trans (Finset.card_le_card hbStar_to_S3); omega

/-- **Pointwise `|B_4^+(u)| ≥ 12` on ALL `δ^+ ≥ 3` `QFree(4)` Digraphs (`V55` Thm 7A):**
    For every finite `QFree(4)` digraph `D` with `∀ v, 3 ≤ (D.outNbrs v).card`, EVERY vertex
    `u : Fin n` satisfies `12 ≤ (D.kOutBall 4 u).card`! -/
theorem deltaOutGe3_qfree4_fourBall_ge_twelve {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hmin3 : ∀ v : Fin n, 3 ≤ (D.outNbrs v).card) (u : Fin n) :
    12 ≤ (D.kOutBall 4 u).card := by
  have hfree3 : ¬D.hasDirectedCycleLe 3 := fun ⟨t, h1, h2, v, hw⟩ => hfree ⟨t, h1, by omega, v, hw⟩
  let S1 := D.outNbrs u
  let X2 := D.kOutBall 2 u
  let S2 := X2 \ S1
  let X3 := D.kOutBall 3 u
  let S3 := X3 \ X2
  let X4 := D.kOutBall 4 u
  let S4 := X4 \ X3
  have hS1_sub : S1 ⊆ X2 := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (D.cumBall_eq_true_iff 2 u x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩
  have hX2_sub : X2 ⊆ X3 := fun x hx => by
    obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 u x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 3 u x).mpr ⟨t, h1, by omega, hw⟩⟩
  have hX3_sub : X3 ⊆ X4 := fun x hx => by
    obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 3 u x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 4 u x).mpr ⟨t, h1, by omega, hw⟩⟩
  have hX3_ge9 : 9 ≤ X3.card := deltaOutGe3_qfree3_threeBall_ge_nine D hfree3 hmin3 u
  -- Also `6 ≤ X2.card` (since `|S1| ≥ 3`; if `|S1| ≤ 4`, `S1` is acyclic so its sink sends ≥3 arcs to `S2`, giving `≥ 6`;
  -- if `|S1| ≥ 5`, if `|S1| = 5` then either `S1` has a vertex with `≤ 2` out-neighbors in `S1` sending ≥1 arc to `S2`, etc.
  -- In fact, `X2.card ≥ 6` is even simpler: if `|S1| ≥ 6` done; if `|S1| ≤ 4`, acyclic sink gives `|S2| ≥ 3`;
  -- if `|S1| = 5`, average out-degree inside `S1` is `≤ 2` (`∑ ≤ 10`), so some `a ∈ S1` has `d_{S1}^+(a) ≤ 2`, sending ≥1 arc to `S2`!)
  have hX2_ge6 : 6 ≤ X2.card := by
    have hS1_3 : 3 ≤ S1.card := hmin3 u
    have hc12 : S2.card + S1.card = X2.card := Finset.card_sdiff_add_card_eq_card hS1_sub
    by_cases h6 : 6 ≤ S1.card
    · omega
    · by_cases h5 : S1.card = 5
      · -- Sum of internal out-degrees in `S1` is `≤ 5 * 4 / 2 = 10`, so some `a ∈ S1` has `≤ 2` internal out-arcs ⇒ `|S2| ≥ 1`!
        have hsum_le10 : ∑ a ∈ S1, (D.outNbrs a ∩ S1).card ≤ 10 := by
          have h2sum : 2 * ∑ a ∈ S1, (D.outNbrs a ∩ S1).card =
              ∑ a ∈ S1, ∑ b ∈ S1, ((if D.adj a b = true then 1 else 0) + (if D.adj b a = true then 1 else 0)) := by
            have hL : ∑ a ∈ S1, (D.outNbrs a ∩ S1).card = ∑ a ∈ S1, ∑ b ∈ S1, if D.adj a b = true then 1 else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.card_filter]; congr 1; ext b
              simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            simp_rw [Finset.sum_add_distrib]
            rw [hL, Finset.sum_comm (f := fun a b => if D.adj b a = true then 1 else 0)]; ring
          have hle_p : ∑ a ∈ S1, ∑ b ∈ S1, ((if D.adj a b = true then 1 else 0) + (if D.adj b a = true then 1 else 0)) ≤
              ∑ a ∈ S1, ∑ b ∈ S1, if a = b then 0 else 1 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              by_cases hab : a = b
              · subst hab; simp [D.irrefl]
              · simp only [hab, ↓reduceIte]
                by_cases h1 : D.adj a b = true
                · simp [h1, D.antisymm a b h1]
                · by_cases h2 : D.adj b a = true <;> simp [h1, h2]
          have hcp : ∑ a ∈ S1, ∑ b ∈ S1, (if a = b then 0 else 1) = S1.card * (S1.card - 1) := by
            have hpt : ∀ a ∈ S1, ∑ b ∈ S1, (if a = b then 0 else 1) = S1.card - 1 := fun a ha => by
              have := Finset.add_sum_erase S1 (fun b => if a = b then 0 else 1) ha
              simp only [↓reduceIte, zero_add] at this
              rw [← this, Finset.sum_congr rfl (fun b hb => ite_eq_right (fun h => absurd h.symm (Finset.mem_erase.mp hb).1)),
                Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ha]
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
          rw [hcp, h5] at hle_p; omega
        have hex_a : ∃ a ∈ S1, (D.outNbrs a ∩ S1).card ≤ 2 := by
          by_contra hall; push Not at hall
          have hge : ∑ _a ∈ S1, 3 ≤ ∑ a ∈ S1, (D.outNbrs a ∩ S1).card := Finset.sum_le_sum fun a ha => hall a ha
          simp only [Finset.sum_const, smul_eq_mul, h5] at hge; omega
        obtain ⟨a, haS1, ha_le2⟩ := hex_a
        have hsub : D.outNbrs a \ S1 ⊆ S2 := fun y hy =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, le_rfl,
              ⟨a, (Finset.mem_filter.mp haS1).2, ⟨y, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2, rfl⟩⟩⟩⟩,
            (Finset.mem_sdiff.mp hy).2⟩
        have h1 := Finset.card_sdiff_add_card_inter (D.outNbrs a) S1
        have h2 := hmin3 a; have h3 := Finset.card_le_card hsub; omega
      · -- `S1.card ∈ {3, 4}`: acyclic ⇒ sink `a*` sends ≥3 arcs to `S2`!
        obtain ⟨a, haS1, ha_sink⟩ := qfree_small_set_exists_sink D hfree S1 (Finset.card_pos.mp (by omega)) (by omega)
        have hsub : D.outNbrs a ⊆ S2 := fun y hy =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, le_rfl,
              ⟨a, (Finset.mem_filter.mp haS1).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩,
            fun hy1 => by
              have : y ∈ D.outNbrs a ∩ S1 := Finset.mem_inter.mpr ⟨hy, hy1⟩
              rw [ha_sink] at this; exact Finset.notMem_empty y this⟩
        have := (hmin3 a).trans (Finset.card_le_card hsub); omega
  by_contra hlt; push Not at hlt
  change X4.card < 12 at hlt
  have hc34 : S4.card + X3.card = X4.card := Finset.card_sdiff_add_card_eq_card hX3_sub
  -- Every `x ∈ X3` has `D.outNbrs x ⊆ X4 = X3 ∪ S4`, and every `x ∈ X2` has `D.outNbrs x ⊆ X3`!
  have hX3_out_sub : ∀ x ∈ X3, D.outNbrs x ⊆ X3 ∪ S4 := fun x hx y hy => by
    obtain ⟨t, ht1, ht3, hw⟩ := (D.cumBall_eq_true_iff 3 u x).mp (Finset.mem_filter.mp hx).2
    have hy4 : y ∈ X4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 4 u y).mpr ⟨t + 1, by omega, by omega, D.hasWalk_trans hw ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
    by_cases hy3 : y ∈ X3
    · exact Finset.mem_union_left _ hy3
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy4, hy3⟩)
  have hX2_out_sub : ∀ x ∈ X2, D.outNbrs x ⊆ X3 := fun x hx y hy => by
    obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 u x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 3 u y).mpr ⟨t + 1, by omega, by omega, D.hasWalk_trans hw ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
  have hS1_out_sub : ∀ x ∈ S1, D.outNbrs x ⊆ X2 := fun x hx y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, le_rfl,
        ⟨x, (Finset.mem_filter.mp hx).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
  -- Induced digraph `H' = D[X3]`!
  let e3 : Fin X3.card ≃ X3 := X3.equivFin.symm
  let H' : OrientedDigraph X3.card := inducedDigraph D (fun i => (e3 i).val)
  have hH'_free : ¬H'.hasDirectedCycleLe 4 := inducedDigraph_not_hasDirectedCycleLe D (fun i => (e3 i).1) hfree
  have hH'_free3 : ¬H'.hasDirectedCycleLe 3 := fun ⟨t, h1, h2, v, hw⟩ => hH'_free ⟨t, h1, by omega, v, hw⟩
  have hH'_out_eq : ∀ i : Fin X3.card, (H'.outNbrs i).card = (D.outNbrs (e3 i).1 ∩ X3).card := fun i =>
    Finset.card_bij (fun j _ => (e3 j).1)
      (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (e3 j).2⟩)
      (fun _ _ _ _ h => e3.injective (Subtype.ext h))
      (fun w hw => ⟨e3.symm ⟨w, (Finset.mem_inter.mp hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change D.adj (e3 i).1 (e3 (e3.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)).1 = true
        simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩, by simp⟩)
  have hH'_out_ge : ∀ i : Fin X3.card, 3 - S4.card ≤ (H'.outNbrs i).card := fun i => by
    rw [hH'_out_eq i]
    have h1 := Finset.card_sdiff_add_card_inter (D.outNbrs (e3 i).1) X3
    have hsub : D.outNbrs (e3 i).1 \ X3 ⊆ S4 := fun y hy => by
      rcases Finset.mem_union.mp (hX3_out_sub (e3 i).1 (e3 i).2 (Finset.mem_sdiff.mp hy).1) with h3 | h4
      · exact absurd h3 (Finset.mem_sdiff.mp hy).2
      · exact h4
    have h2 := Finset.card_le_card hsub; have h3 := hmin3 (e3 i).1; omega
  have hH'_X2_ge3 : ∀ i : Fin X3.card, (e3 i).1 ∈ X2 → 3 ≤ (H'.outNbrs i).card := fun i hi2 => by
    rw [hH'_out_eq i, Finset.inter_eq_left.mpr (hX2_out_sub (e3 i).1 hi2)]; exact hmin3 (e3 i).1
  -- Disjointness in `H'`: for every `i`, `1 + |inNbrs i| + |kOutBall 3 i| ≤ X3.card`!
  have hH'_in_ball : ∀ i : Fin X3.card, 1 + (H'.inNbrs i).card + (H'.kOutBall 3 i).card ≤ X3.card := fun i => by
    have hd : Disjoint (H'.inNbrs i) (H'.kOutBall 3 i) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨t, ht1, ht3, hw⟩ := (H'.cumBall_eq_true_iff 3 i x).mp (Finset.mem_filter.mp h2).2
      exact hH'_free ⟨t + 1, by omega, by omega, i, H'.hasWalk_trans hw ⟨i, (Finset.mem_filter.mp h1).2, rfl⟩⟩
    have hi_not : i ∉ H'.inNbrs i ∪ H'.kOutBall 3 i := by
      simp only [Finset.mem_union, OrientedDigraph.inNbrs, OrientedDigraph.kOutBall, Finset.mem_filter,
        Finset.mem_univ, true_and, H'.irrefl, OrientedDigraph.cumBall_eq_true_iff]
      rintro (h | ⟨t, ht1, ht3, hw⟩)
      · cases h
      · exact hH'_free ⟨t, ht1, by omega, i, hw⟩
    have hc := Finset.card_le_univ (insert i (H'.inNbrs i ∪ H'.kOutBall 3 i))
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_union_of_disjoint hd, Fintype.card_fin] at hc; omega
  have hH'_deg_sum : ∑ i : Fin X3.card, (H'.inNbrs i).card = ∑ i : Fin X3.card, (H'.outNbrs i).card := by
    simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
  -- Case split on `S4.card ∈ {0, 1, 2}`!
  have hS4_cases : S4.card = 0 ∨ S4.card = 1 ∨ S4.card = 2 := by omega
  rcases hS4_cases with hS4_0 | hS4_1 | hS4_2
  · -- `s_4 = 0`: `δ^+(H') ≥ 3`, pick `w` with `d^-(w) ≥ 3` → `|X3| ≥ 1 + 3 + 9 = 13 > 11`!
    have hH'_min3 : ∀ i : Fin X3.card, 3 ≤ (H'.outNbrs i).card := fun i => by have := hH'_out_ge i; omega
    have hex_in3 : ∃ i : Fin X3.card, 3 ≤ (H'.inNbrs i).card := by
      by_contra hall; push Not at hall
      have h1 : ∑ i : Fin X3.card, (H'.inNbrs i).card ≤ ∑ _i : Fin X3.card, 2 := Finset.sum_le_sum fun i _ => by have := hall i; omega
      have h2 : ∑ _i : Fin X3.card, 3 ≤ ∑ i : Fin X3.card, (H'.outNbrs i).card := Finset.sum_le_sum fun i _ => hH'_min3 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2; omega
    obtain ⟨w, hw_in3⟩ := hex_in3
    have hb9 := deltaOutGe3_qfree3_threeBall_ge_nine H' hH'_free3 hH'_min3 w
    have := hH'_in_ball w; omega
  · -- `s_4 = 1`: `X3.card ∈ {9, 10}`, `δ^+(H') ≥ 2`, `|X2| ≥ 6` vertices have `d^+(H') ≥ 3`!
    have hH'_min2 : ∀ i : Fin X3.card, 2 ≤ (H'.outNbrs i).card := fun i => by have := hH'_out_ge i; omega
    let Q := Finset.univ.filter fun i : Fin X3.card => 3 ≤ (H'.outNbrs i).card
    have hQ_ge6 : 6 ≤ Q.card := by
      have hX2_img : X2.card ≤ Q.card := Finset.card_le_card_of_injOn (fun x => if hx : x ∈ X3 then e3.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
        (fun x hx => by
          have hx3 := hX2_sub hx
          simp only [hx3, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'_X2_ge3 _ (by simpa using hx)⟩)
        (fun x1 hx1 x2 hx2 heq => by
          have hx13 := hX2_sub hx1; have hx23 := hX2_sub hx2
          simp only [hx13, hx23, ↓reduceDIte] at heq
          have := congrArg (fun a => (e3 a).1) heq; simpa using this)
      omega
    have hsum_out_ge : 2 * X3.card + Q.card ≤ ∑ i : Fin X3.card, (H'.outNbrs i).card := by
      have hpt : ∀ i : Fin X3.card, (2 + if i ∈ Q then 1 else 0) ≤ (H'.outNbrs i).card := fun i => by
        by_cases hiQ : i ∈ Q
        · simp only [hiQ, ↓reduceIte]; exact (Finset.mem_filter.mp hiQ).2
        · simp only [hiQ, ↓reduceIte, add_zero]; exact hH'_min2 i
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm] at hsum
      simpa using hsum
    by_cases hX3_9 : X3.card = 9
    · -- `|X3| = 9`: `∑ d^- = ∑ d^+ ≥ 18 + 6 = 24 > 2 * 9`, so some `w` has `d^-(w) ≥ 3`,
      -- yet `G3-1` gives `|B_3^+(w)| ≥ 6` ⇒ `|X3| ≥ 1 + 3 + 6 = 10 > 9`!
      have hex_in3 : ∃ w : Fin X3.card, 3 ≤ (H'.inNbrs w).card := by
        by_contra hall; push Not at hall
        have h1 : ∑ i : Fin X3.card, (H'.inNbrs i).card ≤ ∑ _i : Fin X3.card, 2 :=
          Finset.sum_le_sum fun i _ => by have := hall i; omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1; omega
      obtain ⟨w, hw3⟩ := hex_in3
      have hb6 := deltaOutGe2_pointwise_kBall_ge_two_k 3 (by omega) H' hH'_free3 hH'_min2 w
      have := hH'_in_ball w; omega
    · -- `|X3| = 10`: every `i` has `d^-(i) ≤ 3`, and every `i ∈ Q` has `d^-(i) ≤ 2` (by Lemma 7.2!),
      -- so `20 + |Q| ≤ ∑ d^+ = ∑ d^- ≤ 30 - |Q|` ⇒ `|Q| ≤ 5`, contradicting `|Q| ≥ 6`!
      have hX3_10 : X3.card = 10 := by omega
      have hin_le : ∀ i : Fin X3.card, (H'.inNbrs i).card + (if i ∈ Q then 1 else 0) ≤ 3 := fun i => by
        have hb := hH'_in_ball i
        by_cases hiQ : i ∈ Q
        · simp only [hiQ, ↓reduceIte]
          have hb7 := deltaOutGe2_qfree4_deg3_threeBall_ge_seven H' hH'_free hH'_min2 i (Finset.mem_filter.mp hiQ).2
          omega
        · simp only [hiQ, ↓reduceIte, add_zero]
          have hb6 := deltaOutGe2_pointwise_kBall_ge_two_k 3 (by omega) H' hH'_free3 hH'_min2 i
          omega
      have hsum_in_le : (∑ i : Fin X3.card, (H'.inNbrs i).card) + Q.card ≤ 3 * X3.card := by
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hin_le i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm] at hsum
        simpa using hsum
      omega
  · -- `s_4 = 2`, `|X3| = 9`: case split on `|X2| ∈ {6, 7, 8, 9}`!
    have hX3_9 : X3.card = 9 := by omega
    have hc23 : S3.card + X2.card = X3.card := Finset.card_sdiff_add_card_eq_card hX2_sub
    -- Build induced digraph `H2 = D[X2]`: every `x ∈ X2` has `d_{H2}^+(x) ≥ 3 - |S3|`, and every `x ∈ S1` has `d_{H2}^+(x) ≥ 3`!
    let e2 : Fin X2.card ≃ X2 := X2.equivFin.symm
    let H2 : OrientedDigraph X2.card := inducedDigraph D (fun i => (e2 i).val)
    have hH2_free : ¬H2.hasDirectedCycleLe 4 := inducedDigraph_not_hasDirectedCycleLe D (fun i => (e2 i).1) hfree
    have hH2_free3 : ¬H2.hasDirectedCycleLe 3 := fun ⟨t, h1, h2, v, hw⟩ => hH2_free ⟨t, h1, by omega, v, hw⟩
    have hH2_out_eq : ∀ i : Fin X2.card, (H2.outNbrs i).card = (D.outNbrs (e2 i).1 ∩ X2).card := fun i =>
      Finset.card_bij (fun j _ => (e2 j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (e2 j).2⟩)
        (fun _ _ _ _ h => e2.injective (Subtype.ext h))
        (fun w hw => ⟨e2.symm ⟨w, (Finset.mem_inter.mp hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change D.adj (e2 i).1 (e2 (e2.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)).1 = true
          simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩, by simp⟩)
    have hH2_out_ge : ∀ i : Fin X2.card, 3 - S3.card ≤ (H2.outNbrs i).card := fun i => by
      rw [hH2_out_eq i]
      have h1 := Finset.card_sdiff_add_card_inter (D.outNbrs (e2 i).1) X2
      have hsub : D.outNbrs (e2 i).1 \ X2 ⊆ S3 := fun y hy =>
        Finset.mem_sdiff.mpr ⟨hX2_out_sub (e2 i).1 (e2 i).2 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
      have h2 := Finset.card_le_card hsub; have h3 := hmin3 (e2 i).1; omega
    have hX2_cases : X2.card = 9 ∨ X2.card = 8 ∨ X2.card = 7 ∨ X2.card = 6 := by omega
    rcases hX2_cases with hq9 | hq8 | hq7 | hq6
    · -- `|X2| = 9, |S3| = 0`: `δ^+(H2) ≥ 3` → `|X2| ≥ 1 + 9 = 10 > 9`!
      have hmin3' : ∀ i : Fin X2.card, 3 ≤ (H2.outNbrs i).card := fun i => by have := hH2_out_ge i; omega
      let i0 : Fin X2.card := ⟨0, by omega⟩
      have hb9 := deltaOutGe3_qfree3_threeBall_ge_nine H2 hH2_free3 hmin3' i0
      have hi0_not : i0 ∉ H2.kOutBall 3 i0 := fun h => by
        obtain ⟨t, h1, h2, hw⟩ := (H2.cumBall_eq_true_iff 3 i0 i0).mp (Finset.mem_filter.mp h).2
        exact hH2_free3 ⟨t, h1, h2, i0, hw⟩
      have hc := Finset.card_le_univ (insert i0 (H2.kOutBall 3 i0))
      rw [Finset.card_insert_of_notMem hi0_not, Fintype.card_fin] at hc; omega
    · -- `|X2| = 8, |S3| = 1`: `δ^+(H2) ≥ 2` → `G3-1` gives `|B_4^+(i0)| ≥ 8` ⇒ `|X2| ≥ 9 > 8`!
      have hmin2' : ∀ i : Fin X2.card, 2 ≤ (H2.outNbrs i).card := fun i => by have := hH2_out_ge i; omega
      let i0 : Fin X2.card := ⟨0, by omega⟩
      have hb8 := deltaOutGe2_pointwise_kBall_ge_two_k 4 (by omega) H2 hH2_free hmin2' i0
      have hi0_not : i0 ∉ H2.kOutBall 4 i0 := fun h => by
        obtain ⟨t, h1, h2, hw⟩ := (H2.cumBall_eq_true_iff 4 i0 i0).mp (Finset.mem_filter.mp h).2
        exact hH2_free ⟨t, h1, h2, i0, hw⟩
      have hc := Finset.card_le_univ (insert i0 (H2.kOutBall 4 i0))
      rw [Finset.card_insert_of_notMem hi0_not, Fintype.card_fin] at hc; omega
    · -- `|X2| = 7, |S3| = 2`: `δ^+(H2) ≥ 1`, and ALL `|S1| ≥ 3` vertices of `S1` have `d_{H2}^+ ≥ 3`, contradicting Lemma 7.1!
      have hmin1' : ∀ i : Fin X2.card, 1 ≤ (H2.outNbrs i).card := fun i => by have := hH2_out_ge i; omega
      have hle2 := qfree4_sevenVertex_degGe3_le_two hq7 H2 hH2_free hmin1'
      have hge3 : S1.card ≤ (Finset.univ.filter fun i : Fin X2.card => 3 ≤ (H2.outNbrs i).card).card :=
        Finset.card_le_card_of_injOn (fun x => if hx : x ∈ X2 then e2.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
          (fun x hx => by
            have hx2 := hS1_sub hx
            simp only [hx2, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hH2_out_eq]; simp only [Equiv.apply_symm_apply]
            rw [Finset.inter_eq_left.mpr (hS1_out_sub x hx)]; exact hmin3 x)
          (fun x1 hx1 x2 hx2 heq => by
            have hx12 := hS1_sub hx1; have hx22 := hS1_sub hx2
            simp only [hx12, hx22, ↓reduceDIte] at heq
            have := congrArg (fun a => (e2 a).1) heq; simpa using this)
      have hS1_3 : 3 ≤ S1.card := hmin3 u; omega
    · -- `|X2| = 6, |S3| = 3`: force `s_1 = s_2 = s_3 = 3`, prove `e(S2,S1) = e(S3,S2) = e(S3,S1) = 0`,
      -- then sink `c*` of `S3` sends ≥3 arcs to `S4`, contradicting `|S4| = 2`!
      have hS3_3 : S3.card = 3 := by omega
      have hc12 : S2.card + S1.card = X2.card := Finset.card_sdiff_add_card_eq_card hS1_sub
      have hS1_3 : S1.card = 3 := by
        have h1 : 3 ≤ S1.card := hmin3 u
        by_contra hne3
        have hS1_ge4 : 4 ≤ S1.card := by omega
        by_cases h4 : S1.card = 4
        · obtain ⟨a, haS1, ha_sink⟩ := qfree_small_set_exists_sink D hfree S1 (Finset.card_pos.mp (by omega)) (by omega)
          have hsub : D.outNbrs a ⊆ S2 := fun y hy => Finset.mem_sdiff.mpr ⟨hS1_out_sub a haS1 hy, fun hy1 => by
            have : y ∈ D.outNbrs a ∩ S1 := Finset.mem_inter.mpr ⟨hy, hy1⟩
            rw [ha_sink] at this; exact Finset.notMem_empty y this⟩
          have := (hmin3 a).trans (Finset.card_le_card hsub); omega
        · by_cases h5 : S1.card = 5
          · -- `|S2| = 1`: average out-degree in `S1` is ≤ 2, and sum is ≤ 10; wait: if some `a ∈ S1` has `d_{S1}^+(a) ≤ 1`,
            -- then `|D.outNbrs a \ S1| ≥ 2 > 1 = |S2|`, impossible; else EVERY `a ∈ S1` has `d_{S1}^+(a) = 2` (regular tournament on 5v!),
            -- which has a 3-cycle (`QFree(4)` contradiction: `5`-vertex `QFree(4)` has `≤ 1` arc per pair, and in fact `QFree(3)` ⇒ triangle-free ⇒ Turán ≤ 6 arcs < 10)!
            have hex_le1 : ∃ a ∈ S1, (D.outNbrs a ∩ S1).card ≤ 1 := by
              by_contra hall; push Not at hall
              -- If every `a ∈ S1` has `≥ 2` out-neighbors in `S1`, then `D[S1]` is a 5v `QFree(4)` with `δ^+ ≥ 2`,
              -- contradicting `G3-1` (`|B_4^+| ≥ 8` ⇒ `|S1| ≥ 9`)!
              let e1 : Fin S1.card ≃ S1 := S1.equivFin.symm
              let H5 : OrientedDigraph S1.card := inducedDigraph D (fun i => (e1 i).val)
              have hH5_min2 : ∀ i : Fin S1.card, 2 ≤ (H5.outNbrs i).card := fun i => by
                have heq : (H5.outNbrs i).card = (D.outNbrs (e1 i).1 ∩ S1).card :=
                  Finset.card_bij (fun j _ => (e1 j).1)
                    (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (e1 j).2⟩)
                    (fun _ _ _ _ h => e1.injective (Subtype.ext h))
                    (fun w hw => ⟨e1.symm ⟨w, (Finset.mem_inter.mp hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      change D.adj (e1 i).1 (e1 (e1.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)).1 = true
                      simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩, by simp⟩)
                rw [heq]; exact hall (e1 i).1 (e1 i).2
              have hH5_free := inducedDigraph_not_hasDirectedCycleLe D (fun i => (e1 i).1) hfree
              have hb := deltaOutGe2_pointwise_kBall_ge_two_k 4 (by omega) H5 hH5_free hH5_min2 ⟨0, by omega⟩
              have hc := Finset.card_le_univ (H5.kOutBall 4 ⟨0, by omega⟩)
              rw [Fintype.card_fin] at hc; omega
            obtain ⟨a, haS1, ha_le1⟩ := hex_le1
            have hsub : D.outNbrs a \ S1 ⊆ S2 := fun y hy => Finset.mem_sdiff.mpr ⟨hS1_out_sub a haS1 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
            have h1 := Finset.card_sdiff_add_card_inter (D.outNbrs a) S1
            have h2 := hmin3 a; have h3 := Finset.card_le_card hsub; omega
          · -- `|S1| = 6, |S2| = 0`: `D[S1]` is 6v `QFree(4)` with `δ^+ ≥ 3`, contradicting `G3-2` (`|B_3^+| ≥ 9`)!
            have hS1_eq_X2 : S1 = X2 := Finset.eq_of_subset_of_card_le hS1_sub (by omega)
            let e1 : Fin S1.card ≃ S1 := S1.equivFin.symm
            let H6 : OrientedDigraph S1.card := inducedDigraph D (fun i => (e1 i).val)
            have hH6_min3 : ∀ i : Fin S1.card, 3 ≤ (H6.outNbrs i).card := fun i => by
              have heq : (H6.outNbrs i).card = (D.outNbrs (e1 i).1).card :=
                Finset.card_bij (fun j _ => (e1 j).1)
                  (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
                  (fun _ _ _ _ h => e1.injective (Subtype.ext h))
                  (fun w hw => ⟨e1.symm ⟨w, hS1_eq_X2.symm ▸ hS1_out_sub (e1 i).1 (e1 i).2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    change D.adj (e1 i).1 (e1 (e1.symm ⟨w, hS1_eq_X2.symm ▸ hS1_out_sub (e1 i).1 (e1 i).2 hw⟩)).1 = true
                    simpa using (Finset.mem_filter.mp hw).2⟩, by simp⟩)
              rw [heq]; exact hmin3 (e1 i).1
            have hH6_free3 := inducedDigraph_not_hasDirectedCycleLe D (fun i => (e1 i).1) hfree3
            have hb := deltaOutGe3_qfree3_threeBall_ge_nine H6 hH6_free3 hH6_min3 ⟨0, by omega⟩
            have hc := Finset.card_le_univ (H6.kOutBall 3 ⟨0, by omega⟩)
            rw [Fintype.card_fin] at hc; omega
      have hS2_3 : S2.card = 3 := by omega
      -- Reusable 3-vertex acyclic sink reachability lemma: in any 3-element set `A` of `QFree(4)`, every `x ∈ A`
      -- reaches a sink `s` of `A` in `≤ 2` steps inside `A`!
      have h3_reach_sink : ∀ (A : Finset (Fin n)), A.card = 3 → ∀ x ∈ A,
          ∃ s ∈ A, (D.outNbrs s ∩ A = ∅) ∧ ∃ t ≤ 2, D.hasWalk t x s := fun A hA3 x hx => by
        by_cases h0 : D.outNbrs x ∩ A = ∅
        · exact ⟨x, hx, h0, 0, by omega, rfl⟩
        · obtain ⟨x1, hx1⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          have hx1A := (Finset.mem_inter.mp hx1).2; have hxx1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).1).2
          by_cases h1 : D.outNbrs x1 ∩ A = ∅
          · exact ⟨x1, hx1A, h1, 1, by omega, ⟨x1, hxx1, rfl⟩⟩
          · obtain ⟨x2, hx2⟩ := Finset.nonempty_iff_ne_empty.mpr h1
            have hx2A := (Finset.mem_inter.mp hx2).2; have hx1x2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).1).2
            have hne01 : x ≠ x1 := fun h => by subst h; rw [D.irrefl] at hxx1; cases hxx1
            have hne12 : x1 ≠ x2 := fun h => by subst h; rw [D.irrefl] at hx1x2; cases hx1x2
            have hne02 : x ≠ x2 := fun h => by subst h; exact hfree ⟨2, by omega, by omega, x, ⟨x1, hxx1, ⟨x, hx1x2, rfl⟩⟩⟩
            have hAeq : A = {x, x1, x2} := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hx (Finset.insert_subset hx1A (Finset.singleton_subset_iff.mpr hx2A)))
              (by rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
                    Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]; omega)).symm
            refine ⟨x2, hx2A, Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_, 2, le_rfl, ⟨x1, hxx1, ⟨x2, hx1x2, rfl⟩⟩⟩
            have hzA : z ∈ ({x, x1, x2} : Finset (Fin n)) := hAeq ▸ (Finset.mem_inter.mp hz).2
            have hx2z := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
            rcases Finset.mem_insert.mp hzA with hzx | h12
            · rw [hzx] at hx2z
              exact hfree ⟨3, by omega, by omega, x, ⟨x1, hxx1, ⟨x2, hx1x2, ⟨x, hx2z, rfl⟩⟩⟩⟩
            · rcases Finset.mem_insert.mp h12 with hzx1 | h2'
              · rw [hzx1] at hx2z
                exact hfree ⟨2, by omega, by omega, x1, ⟨x2, hx1x2, ⟨x1, hx2z, rfl⟩⟩⟩
              · rw [Finset.mem_singleton.mp h2'] at hx2z; rw [D.irrefl] at hx2z; cases hx2z
      -- Every sink of `S1` dominates all of `S2` ⇒ `e(S2, S1) = 0`!
      have hS1_sink_dom : ∀ s ∈ S1, D.outNbrs s ∩ S1 = ∅ → S2 ⊆ D.outNbrs s := fun s hs hs_sink => by
        have hsub : D.outNbrs s ⊆ S2 := fun y hy => Finset.mem_sdiff.mpr ⟨hS1_out_sub s hs hy, fun hy1 => by
          have : y ∈ D.outNbrs s ∩ S1 := Finset.mem_inter.mpr ⟨hy, hy1⟩
          rw [hs_sink] at this; exact Finset.notMem_empty y this⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by have := hmin3 s; omega)).symm.subset
      have hno_S2_S1 : ∀ b ∈ S2, ∀ a ∈ S1, D.adj b a = false := fun b hb a ha => Bool.eq_false_iff.mpr fun hba => by
        obtain ⟨s, hsS1, hs_sink, t, ht2, hwas⟩ := h3_reach_sink S1 hS1_3 a ha
        have hsb := (Finset.mem_filter.mp (hS1_sink_dom s hsS1 hs_sink hb)).2
        exact hfree ⟨t + 2, by omega, by omega, a, D.hasWalk_trans hwas ⟨b, hsb, ⟨a, hba, rfl⟩⟩⟩
      -- Every sink of `S2` dominates all of `S3` ⇒ `e(S3, S2) = 0`!
      have hS2_sink_dom : ∀ b ∈ S2, D.outNbrs b ∩ S2 = ∅ → S3 ⊆ D.outNbrs b := fun b hb hb_sink => by
        have hsub : D.outNbrs b ⊆ S3 := fun y hy =>
          Finset.mem_sdiff.mpr ⟨hX2_out_sub b (Finset.mem_sdiff.mp hb).1 hy, fun hy2 => by
            by_cases hy1 : y ∈ S1
            · have := hno_S2_S1 b hb y hy1; rw [(Finset.mem_filter.mp hy).2] at this; cases this
            · have : y ∈ D.outNbrs b ∩ S2 := Finset.mem_inter.mpr ⟨hy, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩
              rw [hb_sink] at this; exact Finset.notMem_empty y this⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by have := hmin3 b; omega)).symm.subset
      have hno_S3_S2 : ∀ c ∈ S3, ∀ b ∈ S2, D.adj c b = false := fun c hc b hb => Bool.eq_false_iff.mpr fun hcb => by
        obtain ⟨s, hsS2, hs_sink, t, ht2, hwbs⟩ := h3_reach_sink S2 hS2_3 b hb
        have hsc := (Finset.mem_filter.mp (hS2_sink_dom s hsS2 hs_sink hc)).2
        exact hfree ⟨t + 2, by omega, by omega, b, D.hasWalk_trans hwbs ⟨c, hsc, ⟨b, hcb, rfl⟩⟩⟩
      -- Also `e(S3, S1) = 0`!
      have hno_S3_S1 : ∀ c ∈ S3, ∀ a ∈ S1, D.adj c a = false := fun c hc a ha => Bool.eq_false_iff.mpr fun hca => by
        obtain ⟨b3, hb3_S2, hb3_sink⟩ := qfree_small_set_exists_sink D hfree S2 (Finset.card_pos.mp (by omega)) (by omega)
        have hb3c : D.adj b3 c = true := (Finset.mem_filter.mp (hS2_sink_dom b3 hb3_S2 hb3_sink hc)).2
        -- Check whether `a` reaches a sink of `S1` in `≤ 1` step:
        by_cases hle1 : ∃ s ∈ S1, (D.outNbrs s ∩ S1 = ∅) ∧ ∃ t ≤ 1, D.hasWalk t a s
        · obtain ⟨s, hsS1, hs_sink, t, ht1, hwas⟩ := hle1
          have hsb3 : D.adj s b3 = true := (Finset.mem_filter.mp (hS1_sink_dom s hsS1 hs_sink hb3_S2)).2
          exact hfree ⟨t + 3, by omega, by omega, a, D.hasWalk_trans hwas ⟨b3, hsb3, ⟨c, hb3c, ⟨a, hca, rfl⟩⟩⟩⟩
        · -- Otherwise `a` has `d_{S1}^+(a) = 1`, so `a` sends `≥ 2` arcs to `S2`!
          have ha_deg1 : (D.outNbrs a ∩ S1).card ≤ 1 := by
            obtain ⟨s, hsS1, hs_sink, t, ht2, hwas⟩ := h3_reach_sink S1 hS1_3 a ha
            have ht_eq2 : t = 2 := by
              by_contra hne; exact hle1 ⟨s, hsS1, hs_sink, t, by omega, hwas⟩
            subst ht_eq2
            obtain ⟨a2, haa2, ⟨a3, ha2a3, h3s⟩⟩ := hwas; change a3 = s at h3s; subst a3
            have ha_not_s : D.adj a s = false := Bool.eq_false_iff.mpr fun has =>
              hle1 ⟨s, hsS1, hs_sink, 1, le_rfl, ⟨s, has, rfl⟩⟩
            have hne_a_s : a ≠ s := fun h => by subst h; exact hle1 ⟨a, ha, hs_sink, 0, by omega, rfl⟩
            have ha_ne_a2 : a ≠ a2 := fun h => by subst h; rw [D.irrefl] at haa2; cases haa2
            have ha2_ne_s : a2 ≠ s := fun h => by subst h; rw [D.irrefl] at ha2a3; cases ha2a3
            have hsub : D.outNbrs a ∩ S1 ⊆ {a2} := fun z hz => by
              have ha2S1 : a2 ∈ S1 := by
                by_contra hnot
                -- `a → a2 → s` with `a2 ∉ S1`: since `a ∈ S1`, `a2 ∈ S2`, contradicting `e(S2, S1) = 0`!
                have ha2S2 : a2 ∈ S2 := Finset.mem_sdiff.mpr ⟨hS1_out_sub a ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haa2⟩), hnot⟩
                have := hno_S2_S1 a2 ha2S2 s hsS1; rw [ha2a3] at this; cases this
              have hS1_eq : S1 = {a, a2, s} := (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset ha (Finset.insert_subset ha2S1 (Finset.singleton_subset_iff.mpr hsS1)))
                (by rw [Finset.card_insert_of_notMem (by simp [ha_ne_a2, hne_a_s]),
                      Finset.card_insert_of_notMem (by simp [ha2_ne_s]), Finset.card_singleton]; omega)).symm
              have hzS1 : z ∈ ({a, a2, s} : Finset (Fin n)) := hS1_eq ▸ (Finset.mem_inter.mp hz).2
              have haz := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
              rcases Finset.mem_insert.mp hzS1 with rfl | h2s
              · rw [D.irrefl] at haz; cases haz
              · rcases Finset.mem_insert.mp h2s with hza2 | hzs
                · rw [hza2]; exact Finset.mem_singleton_self a2
                · rw [Finset.mem_singleton.mp hzs, ha_not_s] at haz; cases haz
            exact (Finset.card_le_card hsub).trans (by simp)
          have ha_to_S2 : 2 ≤ (D.outNbrs a ∩ S2).card := by
            have h1 := Finset.card_sdiff_add_card_inter (D.outNbrs a) S1
            have hsub : D.outNbrs a \ S1 ⊆ D.outNbrs a ∩ S2 := fun y hy =>
              Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1,
                Finset.mem_sdiff.mpr ⟨hS1_out_sub a ha (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩⟩
            have h2 := Finset.card_le_card hsub; have h3 := hmin3 a; omega
          by_cases hab3 : D.adj a b3 = true
          · exact hfree ⟨3, by omega, by omega, a, ⟨b3, hab3, ⟨c, hb3c, ⟨a, hca, rfl⟩⟩⟩⟩
          · -- `D.outNbrs a ∩ S2 = S2 \ {b3}` (size 2)! Pick a sink `b'` of `S2 \ {b3}`:
            -- either `b'` is a sink of `S2` (`a → b' → c → a`, 3-cycle) or `b' → b3` (`a → b' → b3 → c → a`, 4-cycle)!
            have hsub2 : D.outNbrs a ∩ S2 ⊆ S2.erase b3 := fun y hy =>
              Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact hab3 (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2,
                (Finset.mem_inter.mp hy).2⟩
            have heq2 : D.outNbrs a ∩ S2 = S2.erase b3 :=
              Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_erase_of_mem hb3_S2, hS2_3]; omega)
            obtain ⟨b', hb'_mem, hb'_sink⟩ := qfree_small_set_exists_sink D hfree (S2.erase b3)
              (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb3_S2, hS2_3]; omega))
              (by rw [Finset.card_erase_of_mem hb3_S2, hS2_3]; omega)
            have hb'_in : b' ∈ D.outNbrs a ∩ S2 := by rw [heq2]; exact hb'_mem
            have hab' : D.adj a b' = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hb'_in).1).2
            have hb'S2 : b' ∈ S2 := (Finset.mem_erase.mp hb'_mem).2
            by_cases hb'b3 : D.adj b' b3 = true
            · exact hfree ⟨4, by omega, le_rfl, a, ⟨b', hab', ⟨b3, hb'b3, ⟨c, hb3c, ⟨a, hca, rfl⟩⟩⟩⟩⟩
            · -- `b'` is a sink of ALL of `S2`, so `b' → c`!
              have hb'_sink_all : D.outNbrs b' ∩ S2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
                obtain ⟨hyO, hyS2⟩ := Finset.mem_inter.mp hy
                by_cases hyb3 : y = b3
                · subst hyb3; exact hb'b3 (Finset.mem_filter.mp hyO).2
                · have : y ∈ D.outNbrs b' ∩ S2.erase b3 := Finset.mem_inter.mpr ⟨hyO, Finset.mem_erase.mpr ⟨hyb3, hyS2⟩⟩
                  rw [hb'_sink] at this; exact Finset.notMem_empty y this
              have hb'c : D.adj b' c = true := (Finset.mem_filter.mp (hS2_sink_dom b' hb'S2 hb'_sink_all hc)).2
              exact hfree ⟨3, by omega, by omega, a, ⟨b', hab', ⟨c, hb'c, ⟨a, hca, rfl⟩⟩⟩⟩
      -- Finally: `S3` (size 3) has a sink `c*`, whose ≥3 out-neighbors ALL lie in `S4`, contradicting `|S4| = 2`!
      obtain ⟨cStar, hcStar_S3, hcStar_sink⟩ := qfree_small_set_exists_sink D hfree S3 (Finset.card_pos.mp (by omega)) (by omega)
      have hcStar_to_S4 : D.outNbrs cStar ⊆ S4 := fun y hy => by
        have hc3 : cStar ∈ X3 := (Finset.mem_sdiff.mp hcStar_S3).1
        rcases Finset.mem_union.mp (hX3_out_sub cStar hc3 hy) with hy3 | hy4
        · exfalso
          by_cases hy2 : y ∈ X2
          · by_cases hy1 : y ∈ S1
            · have := hno_S3_S1 cStar hcStar_S3 y hy1; rw [(Finset.mem_filter.mp hy).2] at this; cases this
            · have := hno_S3_S2 cStar hcStar_S3 y (Finset.mem_sdiff.mpr ⟨hy2, hy1⟩); rw [(Finset.mem_filter.mp hy).2] at this; cases this
          · have : y ∈ D.outNbrs cStar ∩ S3 := Finset.mem_inter.mpr ⟨hy, Finset.mem_sdiff.mpr ⟨hy3, hy2⟩⟩
            rw [hcStar_sink] at this; exact Finset.notMem_empty y this
        · exact hy4
      have := (hmin3 cStar).trans (Finset.card_le_card hcStar_to_S4); omega

/-- **Corollaries of Theorem 7A (`V55` Thm 7A Cor.):**
    1. Every doubly `3`-regular `QFree(4)` digraph satisfies pointwise `12 ≤ |B_4^+(u)| ∧ 12 ≤ |B_4^-(u)|`
       (hence unconditional weighted `PB(4)` and Half-Girth `Gbar_8` via uniform dual `1/n`);
    2. Every nonempty `QFree(5)` digraph with `δ^+(D) ≥ 3` has order `16 ≤ n` (`δ^+ ≥ 3` `CH(5)`!). -/
theorem threeRegular_qfree4_weighted_pb4_ch5_gBar8 :
    (∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 → D.DoublyRegular 3 →
      ∀ u : Fin n, 12 ≤ (D.kOutBall 4 u).card ∧ 12 ≤ (D.kInBall 4 u).card) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 5 →
      (∀ v : Fin n, 3 ≤ (D.outNbrs v).card) → 16 ≤ n) := by
  constructor
  · intro n D hfree hreg u
    refine ⟨deltaOutGe3_qfree4_fourBall_ge_twelve D hfree (fun v => (hreg.1 v).ge) u, ?_⟩
    have hrev := deltaOutGe3_qfree4_fourBall_ge_twelve D.rev (D.rev_not_hasDirectedCycleLe hfree)
      (fun v => (hreg.2 v).ge) u
    have heq : D.rev.kOutBall 4 u = D.kInBall 4 u := by
      ext x; simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff]
      have hrev_w : ∀ t a b, D.rev.hasWalk t a b ↔ D.hasWalk t b a := fun t => by
        induction t with
        | zero => intro a b; exact ⟨fun h => h.symm, fun h => h.symm⟩
        | succ t ih =>
            intro a b; constructor
            · rintro ⟨z, haz, hzb⟩; exact D.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
            · intro hw
              obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk D (t + 1) b a hw
              let fr : Fin (t + 2) → Fin n := fun i => f ⟨t + 1 - i.val, by omega⟩
              have hfr : ∀ i : Fin (t + 1), D.rev.adj (fr i.castSucc) (fr i.succ) = true := fun i => by
                have h := hfa ⟨t - i.val, by omega⟩
                have h1 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).succ = ⟨t + 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).castSucc = ⟨t + 1 - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2] at h; exact h
              have hwr := hasWalk_of_fun D.rev (t + 1) fr hfr
              have h0 : fr 0 = a := by simpa [fr, Fin.last] using hfl
              have hl : fr (Fin.last (t + 1)) = b := by simpa [fr] using hf0
              rwa [h0, hl] at hwr
      exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hrev_w t u x
    rwa [← heq]
  · intro n hn D hfree5 hmin3
    have hfree4 : ¬D.hasDirectedCycleLe 4 := fun ⟨t, h1, h2, v, hw⟩ => hfree5 ⟨t, h1, by omega, v, hw⟩
    have hex_in3 : ∃ u : Fin n, 3 ≤ (D.inNbrs u).card := by
      by_contra hall; push Not at hall
      have hsum_eq : ∑ v : Fin n, (D.inNbrs v).card = ∑ v : Fin n, (D.outNbrs v).card := by
        simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
      have h1 : ∑ v : Fin n, (D.inNbrs v).card ≤ ∑ _v : Fin n, 2 := Finset.sum_le_sum fun v _ => by have := hall v; omega
      have h2 : ∑ _v : Fin n, 3 ≤ ∑ v : Fin n, (D.outNbrs v).card := Finset.sum_le_sum fun v _ => hmin3 v
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2; omega
    obtain ⟨u, hu_in3⟩ := hex_in3
    have hb12 := deltaOutGe3_qfree4_fourBall_ge_twelve D hfree4 hmin3 u
    have hd : Disjoint (D.inNbrs u) (D.kOutBall 4 u) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨t, ht1, ht4, hw⟩ := (D.cumBall_eq_true_iff 4 u x).mp (Finset.mem_filter.mp h2).2
      exact hfree5 ⟨t + 1, by omega, by omega, u, D.hasWalk_trans hw ⟨u, (Finset.mem_filter.mp h1).2, rfl⟩⟩
    have hu_not : u ∉ D.inNbrs u ∪ D.kOutBall 4 u := by
      simp only [Finset.mem_union, OrientedDigraph.inNbrs, OrientedDigraph.kOutBall, Finset.mem_filter,
        Finset.mem_univ, true_and, D.irrefl, OrientedDigraph.cumBall_eq_true_iff]
      rintro (h | ⟨t, ht1, ht4, hw⟩)
      · cases h
      · exact hfree5 ⟨t, ht1, by omega, u, hw⟩
    have hc := Finset.card_le_univ (insert u (D.inNbrs u ∪ D.kOutBall 4 u))
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd, Fintype.card_fin] at hc; omega

/-- **All-`n` `4`-Regular `QFree(4)` Unweighted `PB(4)` & Self-Contained `4`-Regular `CH(5)` (`V55` Thm 7B):**
    1. Every finite nonempty doubly `4`-regular `QFree(4)` digraph `D` satisfies
       `(∃ u, 16 ≤ (D.kOutBall 4 u).card) ∧ (∃ v, 16 ≤ (D.kInBall 4 v).card)`;
    2. Every finite nonempty doubly `4`-regular `QFree(5)` digraph has order `21 ≤ n`! -/
theorem fourRegular_qfree4_unweighted_pb4_and_ch5 :
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 → D.DoublyRegular 4 →
      (∃ u : Fin n, 16 ≤ (D.kOutBall 4 u).card) ∧ (∃ v : Fin n, 16 ≤ (D.kInBall 4 v).card)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 5 → D.DoublyRegular 4 → 21 ≤ n) := by
  have hfwd : ∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 → D.DoublyRegular 4 →
      ∃ u : Fin n, 16 ≤ (D.kOutBall 4 u).card := by
    intro n hn D hfree hreg
    suffices hsc : ∀ (m : ℕ) (G : OrientedDigraph m), 0 < m → ¬G.hasDirectedCycleLe 4 →
        G.DoublyRegular 4 → (∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b) →
        ∃ u : Fin m, 16 ≤ (G.kOutBall 4 u).card by
      obtain ⟨C, hCne, _, _, hGreg, hGsc⟩ := dRegular_exists_sc_component hn D hreg
      let eC : Fin C.card ≃ C := C.equivFin.symm
      let G : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).val)
      obtain ⟨u0, hu0⟩ := hsc C.card G hCne.card_pos
        (inducedDigraph_not_hasDirectedCycleLe D (fun i => (eC i).val) hfree) hGreg hGsc
      refine ⟨(eC u0).1, hu0.trans (Finset.card_le_card_of_injOn (fun a => (eC a).1) (fun a ha => ?_)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h)))⟩
      obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 4 u0 a).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 4 (eC u0).1 (eC a).1).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D (fun i => (eC i).1) t u0 a hw⟩⟩
    intro m G hm hfreeG hregG hscG
    have hm17 : 17 ≤ m := fourRegular_qfree3_unweighted_pb3_and_ch4.2 hm G hfreeG hregG
    by_contra hall; push Not at hall
    -- Last small layer `j ∈ {2, 3, 4}` from every `u`!
    have hsmall_frag : ∀ u : Fin m, ∃ j : ℕ, (j = 2 ∨ j = 3 ∨ j = 4) ∧
        let F := insert u (G.kOutBall (j - 1) u)
        outBdry G F = G.kOutBall j u \ G.kOutBall (j - 1) u ∧
        outClos G F = insert u (G.kOutBall j u) ∧
        1 ≤ (outBdry G F).card ∧ (outBdry G F).card ≤ 3 ∧
        (extSet G F).Nonempty ∧ (G.kOutBall j u).card ≤ 4 * j - 1 := by
      intro u
      have hB1 : G.kOutBall 1 u = G.outNbrs u := by
        ext x; simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
        constructor
        · rintro ⟨t, h1, h2, hw⟩; have : t = 1 := by omega
          subst this; rcases hw with ⟨z, huz, hzx⟩; change z = x at hzx; rwa [← hzx]
        · intro h; exact ⟨1, le_rfl, le_rfl, ⟨x, h, rfl⟩⟩
      have hmono : ∀ {a b : ℕ}, a ≤ b → G.kOutBall a u ⊆ G.kOutBall b u := fun {a b} hab x hx => by
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff a u x).mp (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff b u x).mpr ⟨t, h1, h2.trans hab, hw⟩⟩
      have hu4 : u ∉ G.kOutBall 4 u := fun h => by
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 4 u u).mp (Finset.mem_filter.mp h).2
        exact hfreeG ⟨t, h1, h2, u, hw⟩
      have hext4 : (Finset.univ \ insert u (G.kOutBall 4 u)).Nonempty := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert u (G.kOutBall 4 u)))
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hu4] at this
        have := hall u; exact Finset.card_pos.mp (by omega)
      -- Layers `L2, L3, L4` are all nonempty by shortest path to `z ∈ ext4`!
      obtain ⟨z, hz⟩ := id hext4
      have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self _ _)
      have hzB4 : z ∉ G.kOutBall 4 u := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem h)
      have hex_uz : ∃ t, 1 ≤ t ∧ G.hasWalk t u z := hscG u z hzu.symm
      let d0 := Nat.find hex_uz
      obtain ⟨hd0_1, hwd0⟩ := Nat.find_spec hex_uz
      have hd0_5 : 5 ≤ d0 := by
        by_contra hlt; exact hzB4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff 4 u z).mpr ⟨d0, hd0_1, by omega, hwd0⟩⟩)
      obtain ⟨p, hp0, hpl, hpa⟩ := fun_of_hasWalk G d0 u z hwd0
      have hL_ne : ∀ r : ℕ, 2 ≤ r → r ≤ 4 → (G.kOutBall r u \ G.kOutBall (r - 1) u).Nonempty := fun r hr2 hr4 => by
        have hreach : G.hasWalk r u (p ⟨r, by omega⟩) := by
          let g : Fin (r + 1) → Fin m := fun i => p ⟨i.val, by omega⟩
          simpa [g, hp0] using hasWalk_of_fun G r g (fun i => hpa ⟨i.val, by omega⟩)
        refine ⟨p ⟨r, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff r u _).mpr ⟨r, by omega, le_rfl, hreach⟩⟩, fun hprev => ?_⟩⟩
        obtain ⟨t, ht1, ht2, hwt⟩ := (G.cumBall_eq_true_iff (r - 1) u _).mp (Finset.mem_filter.mp hprev).2
        let g : Fin (d0 - r + 1) → Fin m := fun i => p ⟨r + i.val, by omega⟩
        have hwg := hasWalk_of_fun G (d0 - r) g (fun i => hpa ⟨r + i.val, by omega⟩)
        have h0 : g 0 = p ⟨r, by omega⟩ := by simp [g]
        have hl : g (Fin.last (d0 - r)) = z := by
          rw [← hpl]; dsimp [g]; congr 1; apply Fin.ext; dsimp [Fin.last]; omega
        rw [h0, hl] at hwg
        exact Nat.find_min hex_uz (by omega : t + (d0 - r) < d0) ⟨by omega, G.hasWalk_trans hwt hwg⟩
      have hbc : ∀ (r : ℕ), 1 ≤ r → r ≤ 3 →
          outBdry G (insert u (G.kOutBall r u)) = G.kOutBall (r + 1) u \ G.kOutBall r u ∧
          outClos G (insert u (G.kOutBall r u)) = insert u (G.kOutBall (r + 1) u) := fun r hr1 hr3 => by
        have hclos : outClos G (insert u (G.kOutBall r u)) = insert u (G.kOutBall (r + 1) u) := by
          ext x; simp only [outClos, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
            OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            OrientedDigraph.cumBall_eq_true_iff]
          constructor
          · rintro ((rfl | ⟨t, h1, h2, hw⟩) | ⟨y, rfl | ⟨t, h1, h2, hw⟩, hyx⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨t, h1, by omega, hw⟩
            · exact Or.inr ⟨1, le_rfl, by omega, ⟨x, hyx, rfl⟩⟩
            · exact Or.inr ⟨t + 1, by omega, by omega, G.hasWalk_trans hw ⟨x, hyx, rfl⟩⟩
          · rintro (rfl | ⟨t, h1, h2, hw⟩)
            · exact Or.inl (Or.inl rfl)
            · by_cases htr : t ≤ r
              · exact Or.inl (Or.inr ⟨t, h1, htr, hw⟩)
              · have hteq : t = r + 1 := by omega
                subst hteq
                obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk G (r + 1) u x hw
                let y := f ⟨r, by omega⟩
                have hyx : G.adj y x = true := by
                  have h := hfa ⟨r, by omega⟩
                  have h2' : (⟨r, by omega⟩ : Fin (r + 1)).succ = Fin.last (r + 1) := Fin.ext rfl
                  rw [h2', hfl] at h; exact h
                have huy : G.hasWalk r u y := by
                  let g : Fin (r + 1) → Fin m := fun i => f ⟨i.val, by omega⟩
                  simpa [g, hf0] using hasWalk_of_fun G r g (fun i => hfa ⟨i.val, by omega⟩)
                exact Or.inr ⟨y, Or.inr ⟨r, hr1, le_rfl, huy⟩, hyx⟩
        have hbdry : outBdry G (insert u (G.kOutBall r u)) = G.kOutBall (r + 1) u \ G.kOutBall r u := by
          have heq : outBdry G (insert u (G.kOutBall r u)) =
              outClos G (insert u (G.kOutBall r u)) \ insert u (G.kOutBall r u) := by
            ext x; simp only [outBdry, outClos, Finset.mem_sdiff, Finset.mem_union]; tauto
          rw [heq, hclos]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hnot⟩; exact absurd (Or.inl rfl) hnot; exact ⟨hx, fun hx' => hnot (Or.inr hx')⟩
          · rintro ⟨hx, hnot⟩
            refine ⟨Or.inr hx, fun h => ?_⟩
            rcases h with rfl | hx'
            · exact hu4 (hmono (by omega) hx)
            · exact hnot hx'
        exact ⟨hbdry, hclos⟩
      have hc12 := Finset.card_sdiff_add_card_eq_card (hmono (by omega : 1 ≤ 2))
      have hc23 := Finset.card_sdiff_add_card_eq_card (hmono (by omega : 2 ≤ 3))
      have hc34 := Finset.card_sdiff_add_card_eq_card (hmono (by omega : 3 ≤ 4))
      have hB1_card : (G.kOutBall 1 u).card = 4 := by rw [hB1, outNbrs_card_of_reg hregG u]
      have hB4_lt := hall u
      by_cases h4 : (G.kOutBall 4 u \ G.kOutBall 3 u).card ≤ 3
      · obtain ⟨hb, hc⟩ := hbc 3 (by omega) le_rfl
        exact ⟨4, Or.inr (Or.inr rfl), hb, hc, by rw [hb]; exact Finset.card_pos.mpr (hL_ne 4 (by omega) le_rfl),
          by rw [hb]; exact h4, by rw [extSet, hc]; exact hext4, by omega⟩
      · by_cases h3 : (G.kOutBall 3 u \ G.kOutBall 2 u).card ≤ 3
        · obtain ⟨hb, hc⟩ := hbc 2 (by omega) (by omega)
          exact ⟨3, Or.inr (Or.inl rfl), hb, hc, by rw [hb]; exact Finset.card_pos.mpr (hL_ne 3 (by omega) (by omega)),
            by rw [hb]; exact h3,
            by rw [extSet, hc]; exact hext4.mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.insert_subset_insert u (hmono (by omega)))),
            by omega⟩
        · obtain ⟨hb, hc⟩ := hbc 1 le_rfl (by omega)
          exact ⟨2, Or.inl rfl, hb, hc, by rw [hb]; exact Finset.card_pos.mpr (hL_ne 2 le_rfl (by omega)),
            by change (outBdry G (insert u (G.kOutBall 1 u))).card ≤ 3; rw [hb]
               change (G.kOutBall 2 u \ G.kOutBall 1 u).card ≤ 3; omega,
            by rw [extSet, hc]; exact hext4.mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.insert_subset_insert u (hmono (by omega)))),
            by omega⟩
    -- Choose minimum atom `S` (minimizing `|outBdry G S|`, then `|S|`)!
    let Frags := Finset.univ.powerset.filter fun X : Finset (Fin m) => X.Nonempty ∧ (extSet G X).Nonempty
    have hFrags_ne : Frags.Nonempty := by
      let u0 : Fin m := ⟨0, hm⟩
      obtain ⟨j, _, _, _, _, _, hext, _⟩ := hsmall_frag u0
      exact ⟨insert u0 (G.kOutBall (j - 1) u0), Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ⟨u0, Finset.mem_insert_self _ _⟩, hext⟩⟩
    obtain ⟨S0, hS0_mem, hS0_min⟩ := Finset.exists_min_image Frags (fun X => (outBdry G X).card) hFrags_ne
    set κ := (outBdry G S0).card
    let MinFrags := Frags.filter fun X => (outBdry G X).card = κ
    obtain ⟨S, hS_mf, hS_min_card⟩ := Finset.exists_min_image MinFrags Finset.card ⟨S0, Finset.mem_filter.mpr ⟨hS0_mem, rfl⟩⟩
    have hS_frag := (Finset.mem_filter.mp hS_mf).1
    have hS_bdry : (outBdry G S).card = κ := (Finset.mem_filter.mp hS_mf).2
    obtain ⟨hSne, hText_ne⟩ := (Finset.mem_filter.mp hS_frag).2
    have hS_loc : IsLocalMinFragment G S := ⟨hSne, hText_ne, fun Y hYext => by
      rw [hS_bdry]
      exact hS0_min (S ∪ Y) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hSne.mono Finset.subset_union_left, hYext⟩)⟩
    have hκ_le3 : κ ≤ 3 := by
      let u0 : Fin m := ⟨0, hm⟩
      obtain ⟨j, _, _, _, _, hb3, hext, _⟩ := hsmall_frag u0
      exact (hS0_min _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        ⟨u0, Finset.mem_insert_self _ _⟩, hext⟩)).trans hb3
    have hκ_ge1 : 1 ≤ κ := by
      by_contra h0; have hB0 : outBdry G S = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨a, haS⟩ := hSne; obtain ⟨t, htT⟩ := hText_ne
      have hat : a ≠ t := fun h => by subst h; exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_left _ haS)
      obtain ⟨L, _, hw⟩ := hscG a t hat
      obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk G L a t hw
      have hexit : ∃ j : Fin L, f j.castSucc ∈ S ∧ f j.succ ∉ S := by
        by_contra hnone; push Not at hnone
        have hind : ∀ (r : ℕ) (hr : r ≤ L), f ⟨r, by omega⟩ ∈ S := fun r => by
          induction r with
          | zero => intro _; simpa [hf0] using haS
          | succ r ih => intro hr; exact hnone ⟨r, by omega⟩ (ih (by omega))
        have htS : t ∈ S := by
          have := hind L le_rfl
          rwa [show (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L from rfl, hfl] at this
        exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_left _ htS)
      obtain ⟨j, hjS, hjnS⟩ := hexit
      have hmem : f j.succ ∈ outBdry G S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f j.castSucc, hjS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa j⟩⟩, hjnS⟩
      rw [hB0] at hmem; exact Finset.notMem_empty _ hmem
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let H : OrientedDigraph S.card := inducedDigraph G (fun i => (eS i).val)
    have hH_free : ¬H.hasDirectedCycleLe 4 := inducedDigraph_not_hasDirectedCycleLe G (fun i => (eS i).1) hfreeG
    have hH_out : ∀ i : Fin S.card, (H.outNbrs i).card = (G.outNbrs (eS i).1 ∩ S).card := fun i =>
      Finset.card_bij (fun j _ => (eS j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (eS j).2⟩)
        (fun _ _ _ _ h => eS.injective (Subtype.ext h))
        (fun w hw => ⟨eS.symm ⟨w, (Finset.mem_inter.mp hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change G.adj (eS i).1 (eS (eS.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)).1 = true
          simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩, by simp⟩)
    have he_le_κ : ∀ u ∈ S, (G.outNbrs u \ S).card ≤ κ := fun u hu => by
      rw [← hS_bdry]; exact Finset.card_le_card fun b hb =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩
    have hex_e_pos : ∃ u ∈ S, 1 ≤ (G.outNbrs u \ S).card := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hS_bdry]; omega)
      obtain ⟨u, huS, hub⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hb).1
      exact ⟨u, huS, Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hub, (Finset.mem_sdiff.mp hb).2⟩⟩⟩
    have hT_ext := dRegular_qfree_exterior_bound (d := 4) (k := 4) (a := κ) (by omega) (by omega)
      G hfreeG hregG S hκ_ge1 (by omega) hS_bdry hText_ne
    have hκ_cases : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
    rcases hκ_cases with hκ1 | hκ2 | hκ3
    · -- `κ = 1`: `|T| ≥ 11 ≥ 3`, `δ^+(H) ≥ 3`, Theorem 7A gives `|B_4^{H,+}(u)| ≥ 12` → `|B_4^+(u)| ≥ 12 + 4 = 16`!
      obtain ⟨u, huS, he1⟩ := hex_e_pos
      have hH_min3 : ∀ i : Fin S.card, 3 ≤ (H.outNbrs i).card := fun i => by
        rw [hH_out i]
        have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS i).1) S
        have h2 := he_le_κ (eS i).1 (eS i).2; have h3 := outNbrs_card_of_reg hregG (eS i).1; omega
      have hB4_int : 12 ≤ (internalKOutBall G S 4 u).card := by
        have h := deltaOutGe3_qfree4_fourBall_ge_twelve H hH_free hH_min3 (eS.symm ⟨u, huS⟩)
        rw [card_internalKOutBall_eq_induced G S 4 u huS] at h; exact h
      have htr := minFragment_ball_transfer (k := 4) (by omega) G S hS_loc u huS
      dsimp only at htr; have := hall u; omega
    · -- `κ = 2`: `|T| ≥ 9 ≥ 6`!
      by_cases hex2 : ∃ u ∈ S, (G.outNbrs u \ S).card = 2
      · obtain ⟨u, huS, he2⟩ := hex2
        have hH_min2 : ∀ i : Fin S.card, 2 ≤ (H.outNbrs i).card := fun i => by
          rw [hH_out i]
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS i).1) S
          have h2 := he_le_κ (eS i).1 (eS i).2; have h3 := outNbrs_card_of_reg hregG (eS i).1; omega
        have hB4_int : 8 ≤ (internalKOutBall G S 4 u).card := by
          have h := deltaOutGe2_pointwise_kBall_ge_two_k 4 (by omega) H hH_free hH_min2 (eS.symm ⟨u, huS⟩)
          rw [card_internalKOutBall_eq_induced G S 4 u huS] at h; exact h
        have htr := minFragment_ball_transfer (k := 4) (by omega) G S hS_loc u huS
        dsimp only at htr; have := hall u; omega
      · push Not at hex2
        obtain ⟨u, huS, he1⟩ := hex_e_pos
        have hH_min3 : ∀ i : Fin S.card, 3 ≤ (H.outNbrs i).card := fun i => by
          rw [hH_out i]
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS i).1) S
          have h2 := he_le_κ (eS i).1 (eS i).2; have h2' := hex2 (eS i).1 (eS i).2
          have h3 := outNbrs_card_of_reg hregG (eS i).1; omega
        have hB4_int : 12 ≤ (internalKOutBall G S 4 u).card := by
          have h := deltaOutGe3_qfree4_fourBall_ge_twelve H hH_free hH_min3 (eS.symm ⟨u, huS⟩)
          rw [card_internalKOutBall_eq_induced G S 4 u huS] at h; exact h
        have htr := minFragment_ball_transfer (k := 4) (by omega) G S hS_loc u huS
        dsimp only at htr; have := hall u; omega
    · -- `κ = 3`: `|T| ≥ 7`, `|S| + |T| ≥ 14`, `H` strongly connected, `|S| ≥ 5`!
      have hT_ge7 : 7 ≤ (extSet G S).card := by omega
      have hH_sc : ∀ a b : Fin S.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ H.hasWalk t a b := by
        intro a b hab
        let Ra : Finset (Fin m) := Finset.univ.filter fun v =>
          ∃ b' : Fin S.card, (eS b').1 = v ∧ ∃ t : ℕ, H.hasWalk t a b'
        have hRa_sub : Ra ⊆ S := fun v hv => by obtain ⟨b', rfl, _⟩ := (Finset.mem_filter.mp hv).2; exact (eS b').2
        have hRa_ne : Ra.Nonempty := ⟨(eS a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, 0, rfl⟩⟩
        have hRa_bdry : outBdry G Ra ⊆ outBdry G S := fun y hy => by
          obtain ⟨hyO, hynR⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨x, hxR, hxy⟩ := Finset.mem_biUnion.mp hyO
          obtain ⟨b', rfl, t, hwb'⟩ := (Finset.mem_filter.mp hxR).2
          have hy_notS : y ∉ S := fun hyS => hynR (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            eS.symm ⟨y, hyS⟩, by simp, t + 1, H.hasWalk_trans hwb' ⟨eS.symm ⟨y, hyS⟩, by
              change G.adj (eS b').1 (eS (eS.symm ⟨y, hyS⟩)).1 = true
              simpa using (Finset.mem_filter.mp hxy).2, rfl⟩⟩)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eS b').1, (eS b').2, hxy⟩, hy_notS⟩
        have hRa_ext : (extSet G Ra).Nonempty := by
          refine hText_ne.mono fun t ht => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcl => ?_⟩
          have hsub : outClos G Ra ⊆ outClos G S := by
            rw [show outClos G Ra = Ra ∪ outBdry G Ra by ext z; simp [outClos, outBdry],
              show outClos G S = S ∪ outBdry G S by ext z; simp [outClos, outBdry]]
            exact Finset.union_subset_union hRa_sub hRa_bdry
          exact (Finset.mem_sdiff.mp ht).2 (hsub hcl)
        have hRa_frag : Ra ∈ Frags := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hRa_ne, hRa_ext⟩
        have hRa_b_eq : (outBdry G Ra).card = κ := le_antisymm ((Finset.card_le_card hRa_bdry).trans hS_bdry.le) (hS0_min Ra hRa_frag)
        have hRa_eq : Ra = S := Finset.eq_of_subset_of_card_le hRa_sub (hS_min_card Ra (Finset.mem_filter.mpr ⟨hRa_frag, hRa_b_eq⟩))
        have hbRa : (eS b).1 ∈ Ra := hRa_eq.symm ▸ (eS b).2
        obtain ⟨b', hb'eq, t, hwt⟩ := (Finset.mem_filter.mp hbRa).2
        have hbb' : b' = b := eS.injective (Subtype.ext hb'eq)
        subst hbb'
        have ht1 : 1 ≤ t := by by_contra h0; have ht0 : t = 0 := (by omega); subst ht0; exact hab hwt
        exact ⟨t, ht1, hwt⟩
      have hS_ge5 : 5 ≤ S.card := by
        by_contra hlt
        by_cases hS1 : S.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
          have hb4 : (outBdry G {x}).card = 4 := by
            have heq : outBdry G {x} = G.outNbrs x := by
              ext y; simp only [outBdry, Finset.singleton_biUnion, Finset.mem_sdiff, Finset.mem_singleton,
                OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.1, fun h => ⟨h, fun hyx => by subst hyx; rw [G.irrefl] at h; cases h⟩⟩
            rw [heq, outNbrs_card_of_reg hregG x]
          omega
        · have hS2 : 2 ≤ S.card := by have := hSne.card_pos; omega
          obtain ⟨a, _, ha_sink⟩ := qfree_small_set_exists_sink H hH_free Finset.univ
            ⟨⟨0, hSne.card_pos⟩, Finset.mem_univ _⟩ (by rw [Finset.card_univ, Fintype.card_fin]; omega)
          have hne_b : ∃ b : Fin S.card, b ≠ a := by
            by_cases h0 : a.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          obtain ⟨b, hba⟩ := hne_b
          obtain ⟨t, ht1, hw⟩ := hH_sc a b hba.symm
          obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          obtain ⟨z, haz, _⟩ := hw
          have hz_in : z ∈ H.outNbrs a ∩ Finset.univ :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz⟩, Finset.mem_univ _⟩
          rw [ha_sink] at hz_in; exact Finset.notMem_empty z hz_in
      -- Universal Atom Inequality: ∀ `u ∈ S`, `|B_4^{H,+}(u)| + |B_4^+(u) ∩ ∂S| + |T| ≤ 15` (so `≤ 8`)!
      have hatom_ineq : ∀ u ∈ S,
          (internalKOutBall G S 4 u).card + (G.kOutBall 4 u ∩ outBdry G S).card + (extSet G S).card ≤ 15 := by
        intro u huS
        obtain ⟨j, hj234, hFb, hFc, _, hFb_le3, _, hBj_le⟩ := hsmall_frag u
        let F := insert u (G.kOutBall (j - 1) u)
        have hex_in_S : ∃ w ∈ S, G.adj w u = true := by
          let ui : Fin S.card := eS.symm ⟨u, huS⟩
          have hne_v : ∃ v : Fin S.card, v ≠ ui := by
            by_cases h0 : ui.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          obtain ⟨v, hv⟩ := hne_v
          obtain ⟨L, hL1, hw⟩ := hH_sc v ui hv
          obtain ⟨p, _, hpl, hpa⟩ := fun_of_hasWalk H L v ui hw
          have hstep := hpa ⟨L - 1, by omega⟩
          have hl : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by dsimp; omega)
          rw [hl, hpl] at hstep
          refine ⟨(eS (p ⟨L - 1, by omega⟩)).1, (eS _).2, ?_⟩
          change G.adj (eS (p ⟨L - 1, by omega⟩)).1 (eS ui).1 = true at hstep
          simpa [ui] using hstep
        obtain ⟨w, hwS, hwu⟩ := hex_in_S
        have hw_notF : w ∉ F := fun hwF => by
          rcases Finset.mem_insert.mp hwF with rfl | hwB
          · rw [G.irrefl] at hwu; cases hwu
          · obtain ⟨t, ht1, ht2, hwt⟩ := (G.cumBall_eq_true_iff (j - 1) u w).mp (Finset.mem_filter.mp hwB).2
            have hj4 : j ≤ 4 := by rcases hj234 with rfl | rfl | rfl <;> omega
            exact hfreeG ⟨t + 1, by omega, by omega, u, G.hasWalk_trans hwt ⟨u, hwu, rfl⟩⟩
        have hSF_ne : (S ∩ F).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_insert_self _ _⟩⟩
        have hSF_lt : (S ∩ F).card < S.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => hw_notF (Finset.mem_inter.mp (heq ▸ hwS)).2⟩)
        have hSF_ext : (extSet G (S ∩ F)).Nonempty := hText_ne.mono fun t ht =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcl =>
            (Finset.mem_sdiff.mp ht).2 (by
              rcases Finset.mem_union.mp hcl with h1 | h2
              · exact Finset.mem_union_left _ (Finset.inter_subset_left h1)
              · obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp h2
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.inter_subset_left hx, hxt⟩))⟩
        have hSF_bdry : 4 ≤ (outBdry G (S ∩ F)).card := by
          have hge := hS0_min (S ∩ F) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hSF_ne, hSF_ext⟩)
          by_contra hlt
          have heq3 : (outBdry G (S ∩ F)).card = κ := by omega
          have hmin := hS_min_card (S ∩ F) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hSF_ne, hSF_ext⟩, heq3⟩)
          omega
        have hsubmod := outBdry_submodular G S F
        rw [hS_bdry] at hsubmod
        change (outBdry G F).card ≤ 3 at hFb_le3
        have hSUF_ext_empty : extSet G (S ∪ F) = ∅ := by
          by_contra hne
          have hmem : S ∪ F ∈ Frags := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            hSne.mono Finset.subset_union_left, Finset.nonempty_iff_ne_empty.mpr hne⟩
          have := hS0_min (S ∪ F) hmem; omega
        have hT_sub : extSet G S ⊆ G.kOutBall j u \ outClos G S := fun t ht => by
          have hnot_SUF : t ∈ outClos G (S ∪ F) := by
            by_contra hnc; have : t ∈ extSet G (S ∪ F) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnc⟩
            rw [hSUF_ext_empty] at this; exact Finset.notMem_empty t this
          rw [outClos_union, hFc] at hnot_SUF
          have hntS := (Finset.mem_sdiff.mp ht).2
          rcases Finset.mem_union.mp hnot_SUF with htS | htF
          · exact absurd htS hntS
          · rcases Finset.mem_insert.mp htF with rfl | htB
            · exact absurd (Finset.mem_union_left _ huS) hntS
            · exact Finset.mem_sdiff.mpr ⟨htB, hntS⟩
        rcases hj234 with rfl | rfl | rfl
        · -- `j = 2`: `|T| ≤ 7 - 4 = 3 < 7`!
          exfalso
          have hS1_sub : G.outNbrs u ⊆ G.kOutBall 2 u ∩ outClos G S := fun x hx =>
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 2 u x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩,
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huS, hx⟩)⟩
          have h1 := Finset.card_sdiff_add_card_inter (G.kOutBall 2 u) (outClos G S)
          have h2 := Finset.card_le_card hT_sub; have h3 := Finset.card_le_card hS1_sub
          rw [outNbrs_card_of_reg hregG u] at h3; omega
        · -- `j = 3`: `|B_3(u) ∩ outClos G S| ≤ 11 - 7 = 4`, yet `S_1(u) ∪ S_2^{H,+}(u)` has size `≥ 4 + 1 = 5`!
          exfalso
          have hS1_sub : G.outNbrs u ⊆ G.kOutBall 3 u ∩ outClos G S := fun x hx =>
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 3 u x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩,
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huS, hx⟩)⟩
          -- `internalKOutBall G S 2 u \ (G.outNbrs u ∩ S)` is nonempty (`sc_qfree_internal_ball_ge_deg_add` at `k = 2`)!
          have hInt2 := sc_qfree_internal_ball_ge_deg_add (k := 2) (by omega) H
            (fun ⟨t, h1, h2, v, hw⟩ => hH_free ⟨t, h1, by omega, v, hw⟩) hH_sc (by omega) (eS.symm ⟨u, huS⟩)
          rw [card_internalKOutBall_eq_induced G S 2 u huS, hH_out] at hInt2
          simp only [Equiv.apply_symm_apply] at hInt2
          have hsub2 : G.outNbrs u ∩ S ⊆ internalKOutBall G S 2 u := fun y hy =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, by omega,
              ⟨y, ⟨huS, (Finset.mem_inter.mp hy).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2⟩, rfl⟩⟩
          have hc_int2 := Finset.card_sdiff_add_card_eq_card hsub2
          obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < (internalKOutBall G S 2 u \ (G.outNbrs u ∩ S)).card)
          have hy2_S : y2 ∈ S := by
            obtain ⟨t, ht1, _, hw⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).2
            have hlast : ∀ (r : ℕ) (a b : Fin m), 1 ≤ r →
                HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ G.adj x y = true) r a b → b ∈ S := fun r => by
              induction r with
              | zero => intro _ _ hr; omega
              | succ r ih => intro a b _ ⟨z, ⟨_, hzS, _⟩, hzb⟩; cases r with | zero => rwa [← hzb] | succ _ => exact ih z b (by omega) hzb
            exact hlast t u y2 ht1 hw
          have hy2_not1 : y2 ∉ G.outNbrs u := fun hy1 => (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mpr ⟨hy1, hy2_S⟩)
          have hy2_in : y2 ∈ G.kOutBall 3 u ∩ outClos G S := by
            obtain ⟨t, ht1, ht2, hw⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).2
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 3 u y2).mpr ⟨t, ht1, by omega, (HasWalkRel_adj_iff G t u y2).mp (hw.mono fun _ _ h => h.2.2)⟩⟩,
              Finset.mem_union_left _ hy2_S⟩
          have hsub5 : insert y2 (G.outNbrs u) ⊆ G.kOutBall 3 u ∩ outClos G S := Finset.insert_subset hy2_in hS1_sub
          have h1 := Finset.card_sdiff_add_card_inter (G.kOutBall 3 u) (outClos G S)
          have h2 := Finset.card_le_card hT_sub; have h3 := Finset.card_le_card hsub5
          rw [Finset.card_insert_of_notMem hy2_not1, outNbrs_card_of_reg hregG u] at h3; omega
        · -- `j = 4`!
          have hsub_int : internalKOutBall G S 4 u ⊆ G.kOutBall 4 u ∩ S := fun v hv => by
            obtain ⟨t, ht1, ht4, hw⟩ := (Finset.mem_filter.mp hv).2
            have hvS : v ∈ S := by
              have hlast : ∀ (r : ℕ) (a b : Fin m), 1 ≤ r →
                  HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ G.adj x y = true) r a b → b ∈ S := fun r => by
                induction r with
                | zero => intro _ _ hr; omega
                | succ r ih => intro a b _ ⟨z, ⟨_, hzS, _⟩, hzb⟩; cases r with | zero => rwa [← hzb] | succ _ => exact ih z b (by omega) hzb
              exact hlast t u v ht1 hw
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 4 u v).mpr ⟨t, ht1, ht4, (HasWalkRel_adj_iff G t u v).mp (hw.mono fun _ _ h => h.2.2)⟩⟩, hvS⟩
          have hsub_all : internalKOutBall G S 4 u ∪ (G.kOutBall 4 u ∩ outBdry G S) ∪ extSet G S ⊆ G.kOutBall 4 u :=
            Finset.union_subset (Finset.union_subset (hsub_int.trans Finset.inter_subset_left) Finset.inter_subset_left)
              (hT_sub.trans Finset.sdiff_subset)
          have hd1 : Disjoint (internalKOutBall G S 4 u) (G.kOutBall 4 u ∩ outBdry G S) :=
            Finset.disjoint_sdiff.mono (hsub_int.trans Finset.inter_subset_right) Finset.inter_subset_right
          have hd2 : Disjoint (internalKOutBall G S 4 u ∪ (G.kOutBall 4 u ∩ outBdry G S)) (extSet G S) :=
            Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_left.mpr fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp (hsub_int hx1)).2),
               Finset.disjoint_left.mpr fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).1)⟩
          have hc := Finset.card_le_card hsub_all
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc; omega
      have hInt_ge_deg3 : ∀ u ∈ S, (G.outNbrs u ∩ S).card + 3 ≤ (internalKOutBall G S 4 u).card := fun u hu => by
        have h := sc_qfree_internal_ball_ge_deg_add (k := 4) (by omega) H hH_free hH_sc (by omega) (eS.symm ⟨u, hu⟩)
        rw [card_internalKOutBall_eq_induced G S 4 u hu, hH_out] at h; simpa using h
      let A1 : Finset (Fin m) := S.filter fun u => (G.outNbrs u ∩ S).card = 1
      have hA1_ne : A1.Nonempty := by
        by_contra hA1_e; rw [Finset.not_nonempty_iff_eq_empty] at hA1_e
        have hH_min2 : ∀ i : Fin S.card, 2 ≤ (H.outNbrs i).card := fun i => by
          rw [hH_out i]
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs (eS i).1) S
          have h2 := he_le_κ (eS i).1 (eS i).2; have h3 := outNbrs_card_of_reg hregG (eS i).1
          have hne1 : (G.outNbrs (eS i).1 ∩ S).card ≠ 1 := fun heq =>
            Finset.notMem_empty (eS i).1 (hA1_e ▸ Finset.mem_filter.mpr ⟨(eS i).2, heq⟩)
          omega
        by_cases hex2 : ∃ u ∈ S, (G.outNbrs u ∩ S).card = 2
        · obtain ⟨u, huS, hd2⟩ := hex2
          have hB4 : 8 ≤ (internalKOutBall G S 4 u).card := by
            have h := deltaOutGe2_pointwise_kBall_ge_two_k 4 (by omega) H hH_free hH_min2 (eS.symm ⟨u, huS⟩)
            rw [card_internalKOutBall_eq_induced G S 4 u huS] at h; exact h
          have hbdry_ge2 : 2 ≤ (G.kOutBall 4 u ∩ outBdry G S).card := by
            have hsub : G.outNbrs u \ S ⊆ G.kOutBall 4 u ∩ outBdry G S := fun b hb =>
              Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (G.cumBall_eq_true_iff 4 u b).mpr ⟨1, le_rfl, by omega, ⟨b, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2, rfl⟩⟩⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huS, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩⟩
            have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs u) S
            have h2 := outNbrs_card_of_reg hregG u; have h3 := Finset.card_le_card hsub; omega
          have := hatom_ineq u huS; omega
        · push Not at hex2
          have hH_min3 : ∀ i : Fin S.card, 3 ≤ (H.outNbrs i).card := fun i => by
            have h1 := hH_min2 i; rw [hH_out i] at h1 ⊢; have h2 := hex2 (eS i).1 (eS i).2; omega
          obtain ⟨u, huS⟩ := hSne
          have hB4 : 12 ≤ (internalKOutBall G S 4 u).card := by
            have h := deltaOutGe3_qfree4_fourBall_ge_twelve H hH_free hH_min3 (eS.symm ⟨u, huS⟩)
            rw [card_internalKOutBall_eq_induced G S 4 u huS] at h; exact h
          have := hatom_ineq u huS; omega
      let W : Finset (Fin m) := S.filter fun u => 3 ≤ (G.outNbrs u ∩ S).card
      have hW_empty : W = ∅ := by
        by_contra hW_ne
        have hW_pos : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW_ne
        have hA1_dom : ∀ u0 ∈ A1, outBdry G S ⊆ G.outNbrs u0 := fun u0 hu0 => by
          have hu0S := (Finset.mem_filter.mp hu0).1; have hd1 := (Finset.mem_filter.mp hu0).2
          have hsub : G.outNbrs u0 \ S ⊆ outBdry G S := fun b hb =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u0, hu0S, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs u0) S; have h2 := outNbrs_card_of_reg hregG u0
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ Finset.sdiff_subset
        have hno_W_to_A1 : ∀ x ∈ S, ∀ u0 ∈ A1,
            (∃ t : ℕ, t ≤ 3 ∧ HasWalkRel (fun a b => a ∈ S ∧ b ∈ S ∧ G.adj a b = true) t x u0) → x ∉ W := by
          intro x hxS u0 hu0 ⟨t, ht3, hwx⟩ hxW
          have hbdry_sub : outBdry G S ⊆ G.kOutBall 4 x ∩ outBdry G S := fun b hb =>
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 4 x b).mpr ⟨t + 1, by omega, by omega,
                G.hasWalk_trans ((HasWalkRel_adj_iff G t x u0).mp (hwx.mono fun _ _ h => h.2.2))
                  ⟨b, (Finset.mem_filter.mp (hA1_dom u0 hu0 hb)).2, rfl⟩⟩⟩, hb⟩
          have h1 := Finset.card_le_card hbdry_sub
          have h2 := hatom_ineq x hxS; have h3 := hInt_ge_deg3 x hxS; have h4 := (Finset.mem_filter.mp hxW).2
          omega
        obtain ⟨w0, hw0⟩ := hW_pos; obtain ⟨a0, ha0⟩ := hA1_ne
        have hw0S := (Finset.mem_filter.mp hw0).1; have ha0S := (Finset.mem_filter.mp ha0).1
        have hwa_ne : w0 ≠ a0 := fun heq => by subst heq; have := (Finset.mem_filter.mp hw0).2; have := (Finset.mem_filter.mp ha0).2; omega
        obtain ⟨L, hL1, hw_wa⟩ := hH_sc (eS.symm ⟨w0, hw0S⟩) (eS.symm ⟨a0, ha0S⟩)
          (fun h => hwa_ne (congrArg (fun z => (eS z).1) h |> fun h' => by simpa using h'))
        obtain ⟨p, hp0, hpl, hpa⟩ := fun_of_hasWalk H L _ _ hw_wa
        have hexit_W : ∃ j : Fin L, (eS (p j.castSucc)).1 ∈ W ∧ (eS (p j.succ)).1 ∉ W := by
          by_contra hnone; push Not at hnone
          have hind : ∀ (r : ℕ) (hr : r ≤ L), (eS (p ⟨r, by omega⟩)).1 ∈ W := fun r => by
            induction r with
            | zero => intro _; simpa [hp0] using hw0
            | succ r ih => intro hr; exact hnone ⟨r, by omega⟩ (ih (by omega))
          have ha0W : a0 ∈ W := by
            have := hind L le_rfl
            rw [show (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L from rfl, hpl] at this
            simpa using this
          have := (Finset.mem_filter.mp ha0W).2; have := (Finset.mem_filter.mp ha0).2; omega
        obtain ⟨j, hvW, hrNotW⟩ := hexit_W
        let v := (eS (p j.castSucc)).1
        let r := (eS (p j.succ)).1
        have hvS : v ∈ S := (Finset.mem_filter.mp hvW).1
        have hrS : r ∈ S := (eS _).2
        have hvr : G.adj v r = true := hpa j
        have hr_notA1 : r ∉ A1 := fun hrA1 =>
          hno_W_to_A1 v hvS r hrA1 ⟨1, by omega, ⟨r, ⟨hvS, hrS, hvr⟩, rfl⟩⟩ hvW
        have hr_deg2 : (G.outNbrs r ∩ S).card = 2 := by
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs r) S
          have h2 := he_le_κ r hrS; have h3 := outNbrs_card_of_reg hregG r
          have hne1 : (G.outNbrs r ∩ S).card ≠ 1 := fun h => hr_notA1 (Finset.mem_filter.mpr ⟨hrS, h⟩)
          have hlt3 : ¬(3 ≤ (G.outNbrs r ∩ S).card) := fun h => hrNotW (Finset.mem_filter.mpr ⟨hrS, h⟩)
          omega
        have hv_bdry_ge2 : 2 ≤ (G.kOutBall 4 v ∩ outBdry G S).card := by
          have hsub : G.outNbrs r \ S ⊆ G.kOutBall 4 v ∩ outBdry G S := fun b hb =>
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 4 v b).mpr ⟨2, by omega, by omega,
                ⟨r, hvr, ⟨b, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2, rfl⟩⟩⟩⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨r, hrS, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩⟩
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs r) S
          have h2 := outNbrs_card_of_reg hregG r; have h3 := Finset.card_le_card hsub; omega
        have hv_out_ge2 : ∀ a ∈ G.outNbrs v ∩ S, 2 ≤ (G.outNbrs a ∩ S).card := fun a ha => by
          have haS := (Finset.mem_inter.mp ha).2; have hva := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
          have ha_notA1 : a ∉ A1 := fun haA1 =>
            hno_W_to_A1 v hvS a haA1 ⟨1, by omega, ⟨a, ⟨hvS, haS, hva⟩, rfl⟩⟩ hvW
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs a) S
          have h2 := he_le_κ a haS; have h3 := outNbrs_card_of_reg hregG a
          have hne1 : (G.outNbrs a ∩ S).card ≠ 1 := fun h => ha_notA1 (Finset.mem_filter.mpr ⟨haS, h⟩)
          omega
        -- `|B_4^{H,+}(v)| ≥ 7` (`4 + 3 = 7` or `3 + 2 + 1 + 1 = 7`), giving `7 + 2 = 9 > 8`!
        have hv_int_ge7 : 7 ≤ (internalKOutBall G S 4 v).card := by
          have hv_deg := (Finset.mem_filter.mp hvW).2
          change 3 ≤ (G.outNbrs v ∩ S).card at hv_deg
          by_cases hv4 : 4 ≤ (G.outNbrs v ∩ S).card
          · have := hInt_ge_deg3 v hvS; omega
          · have hv3 : (G.outNbrs v ∩ S).card = 3 := by omega
            obtain ⟨a3, ha3_mem, ha3_sink⟩ := qfree_small_set_exists_sink G hfreeG (G.outNbrs v ∩ S)
              (Finset.card_pos.mp (by omega)) (by omega)
            have ha3S := (Finset.mem_inter.mp ha3_mem).2
            have hva3 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha3_mem).1).2
            have hS2_sub : G.outNbrs a3 ∩ S ⊆ internalKOutBall G S 2 v \ (G.outNbrs v ∩ S) := fun y hy => by
              obtain ⟨ha3y, hyS⟩ := Finset.mem_inter.mp hy
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                2, by omega, le_rfl, ⟨a3, ⟨hvS, ha3S, hva3⟩, ⟨y, ⟨ha3S, hyS, (Finset.mem_filter.mp ha3y).2⟩, rfl⟩⟩⟩,
                fun hyv => by
                  have : y ∈ G.outNbrs a3 ∩ (G.outNbrs v ∩ S) := Finset.mem_inter.mpr ⟨ha3y, hyv⟩
                  rw [ha3_sink] at this; exact Finset.notMem_empty y this⟩
            -- Pick `w ∈ I_H(v)`, shortest walk `v → w` in `H` has length `d0 ≥ 4` ⇒ layers `3` and `4` are BOTH nonempty!
            let vi : Fin S.card := eS.symm ⟨v, hvS⟩
            have hne_u : ∃ u : Fin S.card, u ≠ vi := by
              by_cases h0 : vi.val = 0
              · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
              · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            obtain ⟨u, hu⟩ := hne_u
            obtain ⟨L', hL'1, hw'⟩ := hH_sc u vi hu
            obtain ⟨q, _, hql, hqa⟩ := fun_of_hasWalk H L' u vi hw'
            let wi := q ⟨L' - 1, by omega⟩
            have hwi_v : H.adj wi vi = true := by
              have h := hqa ⟨L' - 1, by omega⟩
              have hl : (⟨L' - 1, by omega⟩ : Fin L').succ = Fin.last L' := Fin.ext (by dsimp; omega)
              rw [hl, hql] at h; exact h
            have hwi_ne : wi ≠ vi := fun h => by rw [h, H.irrefl] at hwi_v; cases hwi_v
            obtain ⟨M', hM'1, hvw⟩ := hH_sc vi wi hwi_ne.symm
            have hex_vw : ∃ t, 1 ≤ t ∧ H.hasWalk t vi wi := ⟨M', hM'1, hvw⟩
            let d0 := Nat.find hex_vw
            obtain ⟨hd0_1, hwd0⟩ := Nat.find_spec hex_vw
            have hd0_4 : 4 ≤ d0 := by
              by_contra hlt; exact hH_free ⟨d0 + 1, by omega, by omega, vi, H.hasWalk_trans hwd0 ⟨vi, hwi_v, rfl⟩⟩
            obtain ⟨rwalk, hr0, hrl, hra⟩ := fun_of_hasWalk H d0 vi wi hwd0
            have hwalk_H_to_int : ∀ (t : ℕ) (a b : Fin S.card), H.hasWalk t a b →
                HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ G.adj x y = true) t (eS a).1 (eS b).1 := fun t => by
              induction t with
              | zero => intro a b h; change a = b at h; subst h; rfl
              | succ t ih => intro a b ⟨c, hac, hcb⟩; exact ⟨(eS c).1, ⟨(eS a).2, (eS c).2, hac⟩, ih c b hcb⟩
            have hwalk_int_to_H : ∀ (t : ℕ) (a b : Fin S.card),
                HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ G.adj x y = true) t (eS a).1 (eS b).1 →
                H.hasWalk t a b := fun t => by
              induction t with
              | zero => intro a b h; change (eS a).1 = (eS b).1 at h; exact eS.injective (Subtype.ext h)
              | succ t ih =>
                  intro a b ⟨z, ⟨_, hzS, haz⟩, hzb⟩
                  refine ⟨eS.symm ⟨z, hzS⟩, ?_, ih _ b (by simpa using hzb)⟩
                  change G.adj (eS a).1 (eS (eS.symm ⟨z, hzS⟩)).1 = true; simpa using haz
            have hlayer_ne : ∀ r : ℕ, 3 ≤ r → r ≤ 4 →
                (internalKOutBall G S r v \ internalKOutBall G S (r - 1) v).Nonempty := fun r hr3 hr4 => by
              have hreach : H.hasWalk r vi (rwalk ⟨r, by omega⟩) := by
                let g : Fin (r + 1) → Fin S.card := fun i => rwalk ⟨i.val, by omega⟩
                simpa [g, hr0] using hasWalk_of_fun H r g (fun i => hra ⟨i.val, by omega⟩)
              have htail : H.hasWalk (d0 - r) (rwalk ⟨r, by omega⟩) wi := by
                let g : Fin (d0 - r + 1) → Fin S.card := fun i => rwalk ⟨r + i.val, by omega⟩
                have hwg := hasWalk_of_fun H (d0 - r) g (fun i => hra ⟨r + i.val, by omega⟩)
                have h0 : g 0 = rwalk ⟨r, by omega⟩ := by simp [g]
                have hl : g (Fin.last (d0 - r)) = wi := by
                  rw [← hrl]; dsimp [g]; congr 1; apply Fin.ext; dsimp [Fin.last]; omega
                rwa [h0, hl] at hwg
              refine ⟨(eS (rwalk ⟨r, by omega⟩)).1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                r, by omega, le_rfl, by simpa [vi] using hwalk_H_to_int r vi _ hreach⟩, fun hprev => ?_⟩⟩
              obtain ⟨t, ht1, ht2, hwt⟩ := (Finset.mem_filter.mp hprev).2
              have hwtH : H.hasWalk t vi (rwalk ⟨r, by omega⟩) := hwalk_int_to_H t vi _ (by simpa [vi] using hwt)
              exact Nat.find_min hex_vw (by omega : t + (d0 - r) < d0) ⟨by omega, H.hasWalk_trans hwtH htail⟩
            have h12 : G.outNbrs v ∩ S ⊆ internalKOutBall G S 2 v := fun y hy =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, by omega,
                ⟨y, ⟨hvS, (Finset.mem_inter.mp hy).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2⟩, rfl⟩⟩
            have h23 : internalKOutBall G S 2 v ⊆ internalKOutBall G S 3 v := fun y hy => by
              obtain ⟨t, h1, h2, hw⟩ := (Finset.mem_filter.mp hy).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, h1, by omega, hw⟩
            have h34 : internalKOutBall G S 3 v ⊆ internalKOutBall G S 4 v := fun y hy => by
              obtain ⟨t, h1, h2, hw⟩ := (Finset.mem_filter.mp hy).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, h1, by omega, hw⟩
            have hc12 := Finset.card_sdiff_add_card_eq_card h12
            have hc23 := Finset.card_sdiff_add_card_eq_card h23
            have hc34 := Finset.card_sdiff_add_card_eq_card h34
            have hS2_ge2 : 2 ≤ (internalKOutBall G S 2 v \ (G.outNbrs v ∩ S)).card :=
              (hv_out_ge2 a3 ha3_mem).trans (Finset.card_le_card hS2_sub)
            have hS3_1 : 1 ≤ (internalKOutBall G S 3 v \ internalKOutBall G S 2 v).card := Finset.card_pos.mpr (hlayer_ne 3 le_rfl (by omega))
            have hS4_1 : 1 ≤ (internalKOutBall G S 4 v \ internalKOutBall G S 3 v).card := Finset.card_pos.mpr (hlayer_ne 4 (by omega) le_rfl)
            omega
        have := hatom_ineq v hvS; omega
      -- Finish `W = ∅`: `2 |S| + |A1| ≤ 12` and `|A1| ≥ 1`, `|S| ≥ 5` forces `|S| = 5`, so `|T| ≥ 9`!
      -- Yet `u0 ∈ A1` has `|B_4^{H,+}(u0)| + |B_4^+(u0) ∩ ∂S| ≥ 4 + 3 = 7`, `7 + 9 = 16 > 15`!
      have he_sum_le12 : ∑ u ∈ S, (G.outNbrs u \ S).card ≤ 12 := by
        have hL : ∑ u ∈ S, (G.outNbrs u \ S).card =
            ∑ u ∈ S, ∑ b ∈ outBdry G S, if G.adj u b = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.card_filter]; congr 1; ext b
          simp only [Finset.mem_sdiff, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            outBdry, Finset.mem_biUnion]
          exact ⟨fun ⟨hub, hbS⟩ => ⟨⟨⟨u, hu, hub⟩, hbS⟩, hub⟩, fun ⟨⟨_, hbS⟩, hub⟩ => ⟨hub, hbS⟩⟩
        rw [hL, Finset.sum_comm]
        calc ∑ b ∈ outBdry G S, ∑ u ∈ S, (if G.adj u b = true then 1 else 0)
            ≤ ∑ b ∈ outBdry G S, (G.inNbrs b).card := Finset.sum_le_sum fun b _ => by
                rw [← Finset.card_filter]
                exact Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          _ = 12 := by rw [Finset.sum_congr rfl (fun b _ => inNbrs_card_of_reg hregG b), Finset.sum_const, smul_eq_mul, hS_bdry, hκ3]
      have he_eq_sum : ∑ u ∈ S, (G.outNbrs u \ S).card = 2 * S.card + A1.card := by
        have hpt : ∀ u ∈ S, (G.outNbrs u \ S).card = 2 + if u ∈ A1 then 1 else 0 := fun u hu => by
          have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs u) S
          have h2 := he_le_κ u hu; have h3 := outNbrs_card_of_reg hregG u
          have hnotW : ¬(3 ≤ (G.outNbrs u ∩ S).card) := fun h =>
            Finset.notMem_empty u (hW_empty ▸ Finset.mem_filter.mpr ⟨hu, h⟩)
          by_cases huA1 : u ∈ A1
          · have hd1 := (Finset.mem_filter.mp huA1).2; simp only [huA1, ↓reduceIte]; omega
          · have hd_ne1 : (G.outNbrs u ∩ S).card ≠ 1 := fun h => huA1 (Finset.mem_filter.mpr ⟨hu, h⟩)
            simp only [huA1, ↓reduceIte]; omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ S), mul_comm]
        rfl
      have hA1_pos : 1 ≤ A1.card := Finset.card_pos.mpr hA1_ne
      have hS5 : S.card = 5 := by omega
      have hST_sum : S.card + (extSet G S).card = m - 3 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (outClos G S))
        have h2 := outBdry_add_card_eq_outClos G S
        rw [Finset.card_univ, Fintype.card_fin] at h1
        rw [hS_bdry, hκ3] at h2
        change (extSet G S).card + (outClos G S).card = m at h1; omega
      obtain ⟨u0, hu0A1⟩ := hA1_ne
      have hu0S : u0 ∈ S := (Finset.mem_filter.mp hu0A1).1
      have hA1_dom0 : outBdry G S ⊆ G.outNbrs u0 := by
        have hd1 := (Finset.mem_filter.mp hu0A1).2
        have hsub : G.outNbrs u0 \ S ⊆ outBdry G S := fun b hb =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u0, hu0S, (Finset.mem_sdiff.mp hb).1⟩, (Finset.mem_sdiff.mp hb).2⟩
        have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs u0) S; have h2 := outNbrs_card_of_reg hregG u0
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ Finset.sdiff_subset
      have hbdry3 : 3 ≤ (G.kOutBall 4 u0 ∩ outBdry G S).card := by
        have hsub : outBdry G S ⊆ G.kOutBall 4 u0 ∩ outBdry G S := fun b hb =>
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 4 u0 b).mpr ⟨1, le_rfl, by omega, ⟨b, (Finset.mem_filter.mp (hA1_dom0 hb)).2, rfl⟩⟩⟩, hb⟩
        have := Finset.card_le_card hsub; rw [hS_bdry, hκ3] at this; exact this
      have hInt4 : 4 ≤ (internalKOutBall G S 4 u0).card := by
        have := hInt_ge_deg3 u0 hu0S; have := (Finset.mem_filter.mp hu0A1).2; omega
      have := hatom_ineq u0 hu0S; omega
  refine ⟨fun {n} hn D hfree hreg => ⟨hfwd hn D hfree hreg, ?_⟩, fun {n} hn D hfree5 hreg => ?_⟩
  · obtain ⟨v, hv⟩ := hfwd hn D.rev (D.rev_not_hasDirectedCycleLe hfree) ⟨hreg.2, hreg.1⟩
    refine ⟨v, ?_⟩
    have heq : D.rev.kOutBall 4 v = D.kInBall 4 v := by
      ext x; simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff]
      have hrev_w : ∀ t a b, D.rev.hasWalk t a b ↔ D.hasWalk t b a := fun t => by
        induction t with
        | zero => intro a b; exact ⟨fun h => h.symm, fun h => h.symm⟩
        | succ t ih =>
            intro a b; constructor
            · rintro ⟨z, haz, hzb⟩; exact D.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
            · intro hw
              obtain ⟨f, hf0, hfl, hfa⟩ := fun_of_hasWalk D (t + 1) b a hw
              let fr : Fin (t + 2) → Fin n := fun i => f ⟨t + 1 - i.val, by omega⟩
              have hfr : ∀ i : Fin (t + 1), D.rev.adj (fr i.castSucc) (fr i.succ) = true := fun i => by
                have h := hfa ⟨t - i.val, by omega⟩
                have h1 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).succ = ⟨t + 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨t - i.val, by omega⟩ : Fin (t + 1)).castSucc = ⟨t + 1 - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2] at h; exact h
              have hwr := hasWalk_of_fun D.rev (t + 1) fr hfr
              have h0 : fr 0 = a := by simpa [fr, Fin.last] using hfl
              have hl : fr (Fin.last (t + 1)) = b := by simpa [fr] using hf0
              rwa [h0, hl] at hwr
      exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hrev_w t v x
    rwa [← heq]
  · have hfree4 : ¬D.hasDirectedCycleLe 4 := fun ⟨t, h1, h2, v, hw⟩ => hfree5 ⟨t, h1, by omega, v, hw⟩
    obtain ⟨u, hu⟩ := hfwd hn D hfree4 hreg
    have hd : Disjoint (D.inNbrs u) (D.kOutBall 4 u) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨t, ht1, ht4, hw⟩ := (D.cumBall_eq_true_iff 4 u x).mp (Finset.mem_filter.mp h2).2
      exact hfree5 ⟨t + 1, by omega, by omega, u, D.hasWalk_trans hw ⟨u, (Finset.mem_filter.mp h1).2, rfl⟩⟩
    have hu_not : u ∉ D.inNbrs u ∪ D.kOutBall 4 u := by
      simp only [Finset.mem_union, OrientedDigraph.inNbrs, OrientedDigraph.kOutBall, Finset.mem_filter,
        Finset.mem_univ, true_and, D.irrefl, OrientedDigraph.cumBall_eq_true_iff]
      rintro (h | ⟨t, ht1, ht4, hw⟩)
      · cases h
      · exact hfree5 ⟨t, ht1, by omega, u, hw⟩
    have hc := Finset.card_le_univ (insert u (D.inNbrs u ∪ D.kOutBall 4 u))
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hd, inNbrs_card_of_reg hreg u, Fintype.card_fin] at hc; omega

/-! ==========================================================================
    Part 2 — Excavated Sharp-Window Optimal Transport & Weighted DAG / TT-Free /
    Arbitrary-Height `Band_d(N)` / Series-Chain Cyclic `PE` Closures (`V56`)
    ========================================================================== -/

/-! ### Section 2.1 — Excavated Target Envelope & `β`-Tilted Sharp-Window Signed Transport (`V56` Thms 3A / 3A*) -/

/-- Excavated target envelope `ψ_{φ₀}(θ)` (`V56` Eq. 3.2):
    linear roof `1 - φ₀²/4 + (φ₀/2)|θ|` on `|θ| < φ₀`, exact parabola `1 + θ²/4` on `φ₀ ≤ |θ| ≤ 2`,
    and linear cone `|θ|` on `|θ| > 2`. -/
noncomputable def excavatedEnvelope (phi0 θ : ℝ) : ℝ :=
  if |θ| < phi0 then 1 - phi0 ^ 2 / 4 + (phi0 / 2) * |θ|
  else if |θ| ≤ 2 then 1 + θ ^ 2 / 4
  else |θ|

/-- **Exact Excavated Target Envelope Identity (`V56` Eq. 3.2):**
    For any `φ₀ ∈ [0, 2)` and any `θ ∈ [-2, 2]`, the exact excavated integral
    `(φ₀ / 2) |θ| + ((2+θ)|2+θ| - (φ₀+θ)|φ₀+θ| + (-φ₀+θ)|-φ₀+θ| - (-2+θ)|-2+θ|) / 8`
    equals `excavatedEnvelope phi0 θ` identically! -/
theorem excavated_target_envelope_eq {phi0 θ : ℝ} (h0 : 0 ≤ phi0) (_h2 : phi0 < 2)
    (hlo : -2 ≤ θ) (hhi : θ ≤ 2) :
    (phi0 / 2) * |θ| +
      ((2 + θ) * |2 + θ| - (phi0 + θ) * |phi0 + θ| +
       (-phi0 + θ) * |-phi0 + θ| - (-2 + θ) * |-2 + θ|) / 8 =
      excavatedEnvelope phi0 θ := by
  unfold excavatedEnvelope
  have h2p : 0 ≤ 2 + θ := by linarith
  have h2m : -2 + θ ≤ 0 := by linarith
  rw [abs_of_nonneg h2p, abs_of_nonpos h2m]
  by_cases hlt : |θ| < phi0
  · rw [ite_eq_left hlt]
    have h1 : -phi0 < θ := (abs_lt.mp hlt).1
    have h2' : θ < phi0 := (abs_lt.mp hlt).2
    rw [abs_of_pos (by linarith : 0 < phi0 + θ), abs_of_neg (by linarith : -phi0 + θ < 0)]
    ring
  · have hle2 : |θ| ≤ 2 := abs_le.mpr ⟨hlo, hhi⟩
    rw [ite_eq_right hlt, ite_eq_left hle2]
    have hge : phi0 ≤ |θ| := not_lt.mp hlt
    rcases le_total 0 θ with hnn | hnp
    · rw [abs_of_nonneg hnn] at hge ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ phi0 + θ), abs_of_nonneg (by linarith : 0 ≤ -phi0 + θ)]
      ring
    · rw [abs_of_nonpos hnp] at hge ⊢
      rw [abs_of_nonpos (by linarith : phi0 + θ ≤ 0), abs_of_nonpos (by linarith : -phi0 + θ ≤ 0)]
      ring

/-- **Exact Excavated `Band_d(2d)` Margin Identity (`V56` Eq. 3.3):**
    For all `q ≥ 5`, `2(q - 2)/(3q - 8) - 4/q = 2(q - 4)² / (q(3q - 8)) > 0`. -/
theorem excavated_beats_bandDAG_allQ {q : ℕ} (hq : 5 ≤ q) :
    2 * ((q : ℝ) - 2) / (3 * (q : ℝ) - 8) - 4 / (q : ℝ) =
      2 * ((q : ℝ) - 4) ^ 2 / ((q : ℝ) * (3 * (q : ℝ) - 8)) ∧
    0 < 2 * ((q : ℝ) - 4) ^ 2 / ((q : ℝ) * (3 * (q : ℝ) - 8)) := by
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have h3_ne : 3 * (q : ℝ) - 8 ≠ 0 := by linarith
  constructor
  · rw [div_sub_div _ _ h3_ne hq_ne]; congr 1 <;> ring
  · exact div_pos (by nlinarith) (by nlinarith)

/-- **Two-Regime `β`-Tilted Excavated Finite-Knot Signed-Transport Sufficiency (`V56` Thms 3A & 3A*):**
    Fix `φ₀ ∈ [0, 2)` and vectors `a, b : Fin m → ℝ` with `h := ∑ b > 0`:
    1. **Regime 1 (`β ∈ [φ₀/2, (2 + φ₀)/4]`, `φ_* = 4β - φ₀ ∈ [φ₀, 2]`):**
       For ANY sorted knot partition `-2 = z_0 < ... < z_s = 2` containing `{-φ_*, 0, φ_*}` with
       masses `p_j = β·1_{z_j=0} + ((β - φ₀/2)/2)·1_{z_j=±φ_*} + trapezoid on [-2, -φ_*] ∪ [φ_*, 2]`
       (specializing to Blueprint B's fixed excavated transport at `β = φ₀/2`!), if a signed transport
       matrix `c : Fin m → Fin (s + 1) → ℝ` obeys `∑_j |c i j| ≤ 1`, `∑_i c i j * a i = h * p j * z j`,
       and `∑_i c i j * b i = h * p j`, then **`(1 + θ²/4) * h ≤ ∑_i |a i + θ * b i|`** for ALL `φ₀ ≤ |θ| ≤ 2`!
    2. **Regime 2 (`β ∈ [(2 + φ₀)/4, 1/φ₀ + φ₀/4]`, super-unit 3-point measure on `{-2, 0, 2}`):**
       With `c(β) = 1 + φ₀²/4 - β φ₀ ≥ 0` and 3-point masses `(c(β)/4, β, c(β)/4)` at `(-2, 0, 2)`,
       any signed transport `c : Fin m → Fin 3 → ℝ` with `∑_j |c i j| ≤ 1`, `∑_i c i j * a i = h * p j * z j`,
       and `∑_i c i j * b i = h * p j` unconditionally certifies `(1 + θ²/4) * h ≤ ∑_i |a i + θ * b i|`
       for ALL `φ₀ ≤ |θ| ≤ 2`! -/
theorem betaTilted_excavated_transport_implies_sharpWindow_PE {m : ℕ}
    (a b : Fin m → ℝ) (hh_pos : 0 < ∑ i : Fin m, b i)
    (phi0 : ℝ) (hphi0_nn : 0 ≤ phi0) (_hphi0_lt : phi0 < 2) :
    -- Regime 1 (incl. fixed excavated `Thm 3A` at `beta = phi0 / 2`!):
    (∀ {s : ℕ} (_hs : 2 ≤ s) (beta : ℝ), phi0 / 2 ≤ beta → beta ≤ (2 + phi0) / 4 →
      let phiStar : ℝ := 4 * beta - phi0
      ∀ (z : Fin (s + 1) → ℝ), StrictMono z →
        z ⟨0, by omega⟩ = -2 → z ⟨s, by omega⟩ = 2 →
        ∀ (k0 km kp : Fin (s + 1)), z k0 = 0 → z km = -phiStar → z kp = phiStar →
        ∀ (p : Fin (s + 1) → ℝ),
          (∀ j : Fin (s + 1), p j =
            (if j = k0 then beta else 0) +
            (if j = km then (beta - phi0 / 2) / 2 else 0) +
            (if j = kp then (beta - phi0 / 2) / 2 else 0) +
            (if h0 : 0 < j.val then
              if j.val ≤ km.val ∨ kp.val < j.val then (z j - z ⟨j.val - 1, by omega⟩) / 8 else 0
            else 0) +
            (if hlt : j.val < s then
              if j.val < km.val ∨ kp.val ≤ j.val then (z ⟨j.val + 1, by omega⟩ - z j) / 8 else 0
            else 0)) →
        ∀ (c : Fin m → Fin (s + 1) → ℝ),
          (∀ i : Fin m, ∑ j : Fin (s + 1), |c i j| ≤ 1) →
          (∀ j : Fin (s + 1), ∑ i : Fin m, c i j * a i = (∑ i : Fin m, b i) * p j * z j) →
          (∀ j : Fin (s + 1), ∑ i : Fin m, c i j * b i = (∑ i : Fin m, b i) * p j) →
        ∀ θ : ℝ, phi0 ≤ |θ| → |θ| ≤ 2 →
          (1 + θ ^ 2 / 4) * (∑ i : Fin m, b i) ≤ ∑ i : Fin m, |a i + θ * b i|) ∧
    -- Regime 2 (3-point super-unit measure on `{-2, 0, 2}`):
    (∀ (beta : ℝ), (2 + phi0) / 4 ≤ beta → 0 ≤ 1 + phi0 ^ 2 / 4 - beta * phi0 →
      let z3 : Fin 3 → ℝ := ![-2, 0, 2]
      let p3 : Fin 3 → ℝ := ![(1 + phi0 ^ 2 / 4 - beta * phi0) / 4, beta, (1 + phi0 ^ 2 / 4 - beta * phi0) / 4]
      ∀ (c : Fin m → Fin 3 → ℝ),
        (∀ i : Fin m, ∑ j : Fin 3, |c i j| ≤ 1) →
        (∀ j : Fin 3, ∑ i : Fin m, c i j * a i = (∑ i : Fin m, b i) * p3 j * z3 j) →
        (∀ j : Fin 3, ∑ i : Fin m, c i j * b i = (∑ i : Fin m, b i) * p3 j) →
      ∀ θ : ℝ, phi0 ≤ |θ| → |θ| ≤ 2 →
        (1 + θ ^ 2 / 4) * (∑ i : Fin m, b i) ≤ ∑ i : Fin m, |a i + θ * b i|) := by
  set h : ℝ := ∑ i : Fin m, b i
  -- Reusable elementary telescoping bound (from `P54`!):
  have hseg_ge : ∀ (u v θ : ℝ), u ≤ v →
      ((v + θ) * |v + θ| - (u + θ) * |u + θ|) / 8 ≤ (v - u) * (|u + θ| + |v + θ|) / 8 := fun u v θ huv => by
    by_cases hu : 0 ≤ u + θ
    · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
    · by_cases hv : 0 ≤ v + θ
      · push Not at hu; rw [abs_of_neg hu, abs_of_nonneg hv]; nlinarith
      · push Not at hu hv; rw [abs_of_neg hu, abs_of_neg hv]; linarith
  -- Reusable transport-to-L1-norm lemma for ANY finite nonnegative discrete measure `(z, p)`!
  have htrans_gen : ∀ {K : ℕ} (zK pK : Fin K → ℝ) (hpK : ∀ j, 0 ≤ pK j)
      (cK : Fin m → Fin K → ℝ)
      (hc_bd : ∀ i, ∑ j, |cK i j| ≤ 1)
      (hc_a : ∀ j, ∑ i, cK i j * a i = h * pK j * zK j)
      (hc_b : ∀ j, ∑ i, cK i j * b i = h * pK j) (θ : ℝ),
      (∑ j : Fin K, pK j * |zK j + θ|) * h ≤ ∑ i : Fin m, |a i + θ * b i| := by
    intro K zK pK hpK cK hc_bd hc_a hc_b θ
    calc (∑ j : Fin K, pK j * |zK j + θ|) * h
        = ∑ j : Fin K, |h * pK j * (zK j + θ)| := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg hh_pos.le (hpK j))]; ring
      _ = ∑ j : Fin K, |∑ i : Fin m, cK i j * (a i + θ * b i)| :=
            Finset.sum_congr rfl fun j _ => by
              congr 1
              simp_rw [mul_add, Finset.sum_add_distrib,
                show ∀ i, cK i j * (θ * b i) = θ * (cK i j * b i) from fun _ => by ring,
                ← Finset.mul_sum, hc_a j, hc_b j]; ring
      _ ≤ ∑ j : Fin K, ∑ i : Fin m, |cK i j| * |a i + θ * b i| :=
            Finset.sum_le_sum fun j _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
      _ = ∑ i : Fin m, (∑ j : Fin K, |cK i j|) * |a i + θ * b i| := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : Fin m, |a i + θ * b i| :=
            Finset.sum_le_sum fun i _ => by
              calc (∑ j, |cK i j|) * |a i + θ * b i|
                  ≤ 1 * |a i + θ * b i| := mul_le_mul_of_nonneg_right (hc_bd i) (abs_nonneg _)
                _ = |a i + θ * b i| := one_mul _
  constructor
  · -- Regime 1!
    intro s hs beta hbeta_lo hbeta_hi phiStar z hz_mono hz0 hzs k0 km kp hzk0 hzkm hzkp p hp_def c hc_bd hc_a hc_b θ hθ_lo hθ_hi
    have hps_lo : phi0 ≤ phiStar := by dsimp [phiStar]; linarith
    have hps_hi : phiStar ≤ 2 := by dsimp [phiStar]; linarith
    have hps_nn : 0 ≤ phiStar := by linarith
    have hkm_le_kp : km.val ≤ kp.val := by
      by_contra hlt; push Not at hlt
      have := hz_mono (Fin.mk_lt_mk.mpr hlt : kp < km)
      rw [hzkp, hzkm] at this; linarith
    have hp_nn : ∀ j : Fin (s + 1), 0 ≤ p j := fun j => by
      rw [hp_def j]
      have h1 : 0 ≤ if j = k0 then beta else 0 := by split_ifs <;> linarith
      have h2 : 0 ≤ if j = km then (beta - phi0 / 2) / 2 else 0 := by split_ifs <;> linarith
      have h3 : 0 ≤ if j = kp then (beta - phi0 / 2) / 2 else 0 := by split_ifs <;> linarith
      have h4 : 0 ≤ if h0 : 0 < j.val then
          if j.val ≤ km.val ∨ kp.val < j.val then (z j - z ⟨j.val - 1, by omega⟩) / 8 else 0 else 0 := by
        split_ifs
        · have := hz_mono (Fin.mk_lt_mk.mpr (by omega) : (⟨j.val - 1, by omega⟩ : Fin (s + 1)) < j); linarith
        · exact le_rfl
        · exact le_rfl
      have h5 : 0 ≤ if hlt : j.val < s then
          if j.val < km.val ∨ kp.val ≤ j.val then (z ⟨j.val + 1, by omega⟩ - z j) / 8 else 0 else 0 := by
        split_ifs
        · have := hz_mono (Fin.mk_lt_mk.mpr (by omega) : j < (⟨j.val + 1, by omega⟩ : Fin (s + 1))); linarith
        · exact le_rfl
        · exact le_rfl
      linarith
    -- Compute `∑ j, p j * |z j + θ|` by telescoping the active left (`0..km`) and right (`kp..s`) ranges!
    have hsum_ge : 1 + θ ^ 2 / 4 ≤ ∑ j : Fin (s + 1), p j * |z j + θ| := by
      have hdecomp : ∑ j : Fin (s + 1), p j * |z j + θ| =
          beta * |θ| + ((beta - phi0 / 2) / 2) * (|-phiStar + θ| + |phiStar + θ|) +
          (∑ r ∈ Finset.range km.val,
            if hr : r < s then (z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩) *
              (|z ⟨r, by omega⟩ + θ| + |z ⟨r + 1, by omega⟩ + θ|) / 8 else 0) +
          (∑ r ∈ Finset.Ico kp.val s,
            if hr : r < s then (z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩) *
              (|z ⟨r, by omega⟩ + θ| + |z ⟨r + 1, by omega⟩ + θ|) / 8 else 0) := by
        -- Expand `p j` into its 5 summands!
        have h5 : ∀ j : Fin (s + 1), p j * |z j + θ| =
            (if j = k0 then beta * |z j + θ| else 0) +
            (if j = km then ((beta - phi0 / 2) / 2) * |z j + θ| else 0) +
            (if j = kp then ((beta - phi0 / 2) / 2) * |z j + θ| else 0) +
            (if h0 : 0 < j.val then
              if j.val ≤ km.val ∨ kp.val < j.val then ((z j - z ⟨j.val - 1, by omega⟩) / 8) * |z j + θ| else 0 else 0) +
            (if hlt : j.val < s then
              if j.val < km.val ∨ kp.val ≤ j.val then ((z ⟨j.val + 1, by omega⟩ - z j) / 8) * |z j + θ| else 0 else 0) :=
          fun j => by rw [hp_def j]; split_ifs <;> ring
        simp_rw [h5, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hzk0, hzkm, hzkp, zero_add]
        -- Combine the two trapezoid sums into `∑_{r : Fin s, r < km.val ∨ kp.val ≤ r}`!
        have hleft_shift : (∑ j : Fin (s + 1), if h0 : 0 < j.val then
              if j.val ≤ km.val ∨ kp.val < j.val then ((z j - z ⟨j.val - 1, by omega⟩) / 8) * |z j + θ| else 0 else 0) =
            ∑ r : Fin s, if r.val < km.val ∨ kp.val ≤ r.val then
              ((z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) / 8) * |z ⟨r.val + 1, by omega⟩ + θ| else 0 := by
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hc : (r.val + 1 ≤ km.val ∨ kp.val < r.val + 1) ↔ (r.val < km.val ∨ kp.val ≤ r.val) := by omega
          simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hc]; rfl
        have hright_shift : (∑ j : Fin (s + 1), if hlt : j.val < s then
              if j.val < km.val ∨ kp.val ≤ j.val then ((z ⟨j.val + 1, by omega⟩ - z j) / 8) * |z j + θ| else 0 else 0) =
            ∑ r : Fin s, if r.val < km.val ∨ kp.val ≤ r.val then
              ((z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) / 8) * |z ⟨r.val, by omega⟩ + θ| else 0 := by
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte]; rfl
        rw [hleft_shift, hright_shift,
          add_assoc (beta * |θ| + ((beta - phi0 / 2) / 2) * |-phiStar + θ| + ((beta - phi0 / 2) / 2) * |phiStar + θ|),
          ← Finset.sum_add_distrib]
        have hcomb : (∑ r : Fin s,
            ((if r.val < km.val ∨ kp.val ≤ r.val then
                ((z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) / 8) * |z ⟨r.val + 1, by omega⟩ + θ| else 0) +
             (if r.val < km.val ∨ kp.val ≤ r.val then
                ((z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) / 8) * |z ⟨r.val, by omega⟩ + θ| else 0))) =
            (∑ r ∈ Finset.range km.val,
              if hr : r < s then (z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩) *
                (|z ⟨r, by omega⟩ + θ| + |z ⟨r + 1, by omega⟩ + θ|) / 8 else 0) +
            (∑ r ∈ Finset.Ico kp.val s,
              if hr : r < s then (z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩) *
                (|z ⟨r, by omega⟩ + θ| + |z ⟨r + 1, by omega⟩ + θ|) / 8 else 0) := by
          let F (r : ℕ) : ℝ := if hr : r < s then (z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩) *
            (|z ⟨r, by omega⟩ + θ| + |z ⟨r + 1, by omega⟩ + θ|) / 8 else 0
          have h1 : (∑ r : Fin s,
              ((if r.val < km.val ∨ kp.val ≤ r.val then
                  ((z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) / 8) * |z ⟨r.val + 1, by omega⟩ + θ| else 0) +
               (if r.val < km.val ∨ kp.val ≤ r.val then
                  ((z ⟨r.val + 1, by omega⟩ - z ⟨r.val, by omega⟩) / 8) * |z ⟨r.val, by omega⟩ + θ| else 0))) =
              ∑ r ∈ Finset.range s, if r < km.val ∨ kp.val ≤ r then F r else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [F]; simp only [r.isLt, ↓reduceDIte]; split_ifs <;> ring
          rw [h1, ← Finset.sum_filter]
          have hfilt : (Finset.range s).filter (fun r => r < km.val ∨ kp.val ≤ r) =
              Finset.range km.val ∪ Finset.Ico kp.val s := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
            have hkm_le_s : km.val ≤ s := Nat.le_of_lt_succ km.isLt
            omega
          have hdisj : Disjoint (Finset.range km.val) (Finset.Ico kp.val s) :=
            Finset.disjoint_left.mpr fun r h1 h2 => by
              have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
          rw [hfilt, Finset.sum_union hdisj]
        rw [hcomb]; ring
      -- Telescope the left and right trapezoid sums via `hseg_ge`!
      let G (r : ℕ) : ℝ := if hr : r ≤ s then (z ⟨r, by omega⟩ + θ) * |z ⟨r, by omega⟩ + θ| / 8 else 0
      have htel_Ico : ∀ a b : ℕ, a ≤ b → b ≤ s →
          G b - G a ≤ ∑ r ∈ Finset.Ico a b,
            if hr : r < s then (z ⟨r + 1, by omega⟩ - z ⟨r, by omega⟩) *
              (|z ⟨r, by omega⟩ + θ| + |z ⟨r + 1, by omega⟩ + θ|) / 8 else 0 := by
        intro a b hab hbs
        have hsum_tel : ∑ r ∈ Finset.Ico a b, (G (r + 1) - G r) = G b - G a := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear hab hbs
          induction d with
          | zero => simp
          | succ d ih =>
              rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]; ring
        rw [← hsum_tel]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_lt : r < s := by have := (Finset.mem_Ico.mp hr).2; omega
        simp only [hr_lt, ↓reduceDIte, G, show r + 1 ≤ s by omega, show r ≤ s by omega]
        have hle := (hz_mono (Fin.mk_lt_mk.mpr (by omega) : (⟨r, by omega⟩ : Fin (s + 1)) < ⟨r + 1, by omega⟩)).le
        have hg := hseg_ge (z ⟨r, by omega⟩) (z ⟨r + 1, by omega⟩) θ hle
        linarith
      have htel_L := htel_Ico 0 km.val (Nat.zero_le _) (Nat.le_of_lt_succ km.isLt)
      rw [Nat.Ico_zero_eq_range] at htel_L
      have htel_R := htel_Ico kp.val s (Nat.le_of_lt_succ kp.isLt) le_rfl
      have hG0 : G 0 = (-2 + θ) * |-2 + θ| / 8 := by
        have hz0' : z 0 = -2 := hz0; simp [G, hz0']
      have hGs : G s = (2 + θ) * |2 + θ| / 8 := by simp [G, hzs]
      have hGkm : G km.val = (-phiStar + θ) * |-phiStar + θ| / 8 := by
        simp [G, Nat.le_of_lt_succ km.isLt, hzkm]
      have hGkp : G kp.val = (phiStar + θ) * |phiStar + θ| / 8 := by
        simp [G, Nat.le_of_lt_succ kp.isLt, hzkp]
      -- Combine the explicit boundary + Dirac terms and check `≥ 1 + θ² / 4` on `phi0 ≤ |θ| ≤ 2`!
      have hcomb_ge :
          1 + θ ^ 2 / 4 ≤
          beta * |θ| + ((beta - phi0 / 2) / 2) * (|-phiStar + θ| + |phiStar + θ|) +
          (G km.val - G 0) + (G s - G kp.val) := by
        rw [hG0, hGs, hGkm, hGkp]
        have h2p : 0 ≤ 2 + θ := by linarith [(abs_le.mp hθ_hi).1]
        have h2m : -2 + θ ≤ 0 := by linarith [(abs_le.mp hθ_hi).2]
        rw [abs_of_nonneg h2p, abs_of_nonpos h2m]
        by_cases hlt : |θ| < phiStar
        · have h1 := (abs_lt.mp hlt).1; have h2 := (abs_lt.mp hlt).2
          rw [abs_of_pos (by linarith : 0 < phiStar + θ), abs_of_neg (by linarith : -phiStar + θ < 0)]
          have hsec : 0 ≤ (phiStar - |θ|) * (|θ| - phi0) := mul_nonneg (by linarith) (by linarith)
          have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
          have hid : beta * |θ| + ((beta - phi0 / 2) / 2) * (-(-phiStar + θ) + (phiStar + θ)) +
              ((-phiStar + θ) * -(-phiStar + θ) / 8 - (-2 + θ) * -(-2 + θ) / 8) +
              ((2 + θ) * (2 + θ) / 8 - (phiStar + θ) * (phiStar + θ) / 8) - (1 + θ ^ 2 / 4) =
              ((phiStar - |θ|) * (|θ| - phi0) + (|θ| ^ 2 - θ ^ 2)) / 4 := by dsimp only [phiStar]; ring
          linarith [hid, hsec, hsq]
        · have hge : phiStar ≤ |θ| := not_lt.mp hlt
          rcases le_total 0 θ with hnn | hnp
          · rw [abs_of_nonneg hnn] at hge ⊢
            rw [abs_of_nonneg (by linarith : 0 ≤ phiStar + θ), abs_of_nonneg (by linarith : 0 ≤ -phiStar + θ)]
            exact le_of_eq (by dsimp only [phiStar]; ring)
          · rw [abs_of_nonpos hnp] at hge ⊢
            rw [abs_of_nonpos (by linarith : phiStar + θ ≤ 0), abs_of_nonpos (by linarith : -phiStar + θ ≤ 0)]
            exact le_of_eq (by dsimp only [phiStar]; ring)
      linarith [hdecomp, htel_L, htel_R, hcomb_ge]
    exact (mul_le_mul_of_nonneg_right hsum_ge hh_pos.le).trans (htrans_gen z p hp_nn c hc_bd hc_a hc_b θ)
  · -- Regime 2 (3-point super-unit measure on `{-2, 0, 2}`)!
    intro beta hbeta_lo hc_nn z3 p3 c hc_bd hc_a hc_b θ hθ_lo hθ_hi
    have hp3_nn : ∀ j : Fin 3, 0 ≤ p3 j := fun j => by
      fin_cases j <;> dsimp [p3] <;> linarith
    have hsum_ge : 1 + θ ^ 2 / 4 ≤ ∑ j : Fin 3, p3 j * |z3 j + θ| := by
      rw [Fin.sum_univ_three]
      dsimp only [z3, p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [abs_of_nonpos (by linarith [(abs_le.mp hθ_hi).2] : -2 + θ ≤ 0),
        abs_of_nonneg (by linarith [(abs_le.mp hθ_hi).1] : 0 ≤ 2 + θ), zero_add]
      have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
      have hprod : 0 ≤ (|θ| - phi0) * (2 - |θ|) := mul_nonneg (by linarith) (by linarith)
      nlinarith [hbeta_lo, hsq, hprod]
    exact (mul_le_mul_of_nonneg_right hsum_ge hh_pos.le).trans (htrans_gen z3 p3 hp3_nn c hc_bd hc_a hc_b θ)

/-! ### Section 2.2 — 4-Line Height-3 (`q ≥ 3`) & 6-Line Height-4 (`q ≥ 4`) Weighted DAG Closures (`V56` Thm 3B-I) -/

/-- Reversal invariance of `AllQParabolicEnvelopeHolds` (public helper for Module 39). -/
private lemma allQ_PE_rev_iff {n q r : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (phi : ℝ) :
    AllQParabolicEnvelopeHolds D.rev q r w phi ↔ AllQParabolicEnvelopeHolds D q r w (-phi) := by
  have hk_rev : ∀ (t : ℕ) (i j : Fin n), kBallMat t D.rev i j = kBallMat t D j i := fun t i j => by
    simp only [kBallMat, Matrix.of_apply]
    have hiff : D.rev.cumBall t i j = true ↔ D.cumBall t j i = true := by
      rw [D.rev.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨m, h1, h2, hw⟩; exact ⟨m, h1, h2, D.rev_hasWalk_iff hw⟩
      · rintro ⟨m, h1, h2, hw⟩
        have hrr : D.rev.rev = D := by cases D; rfl
        exact ⟨m, h1, h2, D.rev.rev_hasWalk_iff (by rwa [hrr])⟩
    by_cases h : D.cumBall t j i = true <;> simp [h, hiff]
  have hnorm_rev : compNormCoreMat D.rev q r = compNormCoreMat D q r := by
    ext i j
    simp only [compNormCoreMat, Matrix.smul_apply, smul_eq_mul, compSymCoreMat_apply, compBallSymMat_apply,
      hk_rev r i j, hk_rev r j i, hk_rev (q - r) i j, hk_rev (q - r) j i]
    have ha1 : D.rev.adjMat i j = D.adjMat j i := rfl
    have ha2 : D.rev.adjMat j i = D.adjMat i j := rfl
    rw [ha1, ha2]; ring
  unfold AllQParabolicEnvelopeHolds
  rw [hnorm_rev]
  have hskew : ∀ i : Fin n, ((D.rev.adjMat - D.rev.adjMat.transpose).mulVec w) i =
      -((D.adjMat - D.adjMat.transpose).mulVec w) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      have ha1 : D.rev.adjMat i j = D.adjMat j i := rfl
      have ha2 : D.rev.adjMat j i = D.adjMat i j := rfl
      rw [ha1, ha2]; ring
  have hsum : ∑ i : Fin n, |w i * ((D.rev.adjMat - D.rev.adjMat.transpose).mulVec w) i +
        phi * (w i * ((compNormCoreMat D q r).mulVec w) i)| =
      ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
        (-phi) * (w i * ((compNormCoreMat D q r).mulVec w) i)| :=
    Finset.sum_congr rfl fun i _ => by rw [hskew i, ← abs_neg]; congr 1; ring
  rw [hsum, neg_sq]

/-- Helper: if a positive linear combination `t₁ * Q(S₁) + t₂ * Q(S₂) ≤ 0` of two 2-level cut
    energies is nonpositive (`t₁, t₂ > 0`), then `AllQParabolicEnvelopeHolds D q r w phi` holds! -/
private lemma allQ_PE_of_two_cut_avg {n q r : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {phi : ℝ} (hphi_pos : 0 < phi) (hphi_lt2 : phi < 2)
    (S₁ S₂ : Finset (Fin n)) (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hcomb : let lam : ℝ := ((q : ℝ) - 2) / phi
      let s : ℝ := (2 + phi) / (2 - phi)
      t₁ * dotProduct (fun i => w i * if i ∈ S₁ then 1 else s ^ 2) ((compPencilMat D q r lam).mulVec w) +
      t₂ * dotProduct (fun i => w i * if i ∈ S₂ then 1 else s ^ 2) ((compPencilMat D q r lam).mulVec w) ≤ 0) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let lam : ℝ := ((q : ℝ) - 2) / phi
  have hlam : ((q : ℝ) - 2) / 2 < lam := by
    dsimp [lam]; rw [div_lt_div_iff₀ (by norm_num) hphi_pos]; nlinarith
  have hphi_eq : ((q : ℝ) - 2) / lam = phi := by dsimp [lam]; field_simp [hq2_pos.ne', hphi_pos.ne']
  have hcut : ∃ S : Finset (Fin n),
      dotProduct (fun i => w i * if i ∈ S then 1 else ((2 + phi) / (2 - phi)) ^ 2)
        ((compPencilMat D q r lam).mulVec w) ≤ 0 := by
    by_contra hall; push Not at hall
    have h1 := hall S₁; have h2 := hall S₂
    dsimp only at hcomb; nlinarith
  have hres := (allQ_parabolic_iff_cutMin hq D w hw_nn hlam (r := r)).mpr (by simpa [hphi_eq] using hcut)
  rwa [hphi_eq] at hres

/-- Helper: exact edge+ball expansion of `(2 / c) * (w ⊙ γ)ᵀ M^{(q,r)}(λ) w` for `λ = (q-2)/φ`, `s = (2+φ)/(2-φ)`! -/
private lemma compPencilMat_gamma_expansion {n q r : ℕ} (hq : 3 ≤ q) (_hr1 : 1 ≤ r) (_hrq : r < q)
    (D : OrientedDigraph n) (w γ : Fin n → ℝ) {phi : ℝ} (hphi_pos : 0 < phi) (hphi_lt2 : phi < 2) :
    let lam : ℝ := ((q : ℝ) - 2) / phi
    let s : ℝ := (2 + phi) / (2 - phi)
    let c : ℝ := 2 * lam - ((q : ℝ) - 2)
    (2 / c) * dotProduct (fun i => w i * γ i) ((compPencilMat D q r lam).mulVec w) =
      (∑ i : Fin n, ∑ j : Fin n, w i * w j * D.adjMat i j * (s * γ i - γ j)) -
      ((s - 1) / (2 * ((q : ℝ) - 2))) *
        (∑ i : Fin n, ∑ j : Fin n, w i * w j *
          ((kBallMat r D i j - D.adjMat i j) + (kBallMat (q - r) D i j - D.adjMat i j)) * (γ i + γ j)) := by
  intro lam s c
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hc_pos : 0 < c := by
    dsimp [c, lam]; rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hphi_pos]; nlinarith
  have hs_id : 2 * lam + ((q : ℝ) - 2) = s * c := by
    dsimp [s, c, lam]
    have h2p : 2 - phi ≠ 0 := by linarith
    field_simp
  have hq_id : (s - 1) / (2 * ((q : ℝ) - 2)) = 1 / c := by
    dsimp [s, c, lam]
    have h2p : 2 - phi ≠ 0 := by linarith
    field_simp; ring
  rw [hq_id]
  have hM_pt : ∀ i j : Fin n, (2 / c) * compPencilMat D q r lam i j =
      s * D.adjMat i j - D.adjMat j i -
      (1 / c) * ((kBallMat r D i j - D.adjMat i j) + (kBallMat r D j i - D.adjMat j i) +
        (kBallMat (q - r) D i j - D.adjMat i j) + (kBallMat (q - r) D j i - D.adjMat j i)) := fun i j => by
    rw [compPencilMat_apply, compBallSymMat_apply]
    have h1 : 2 * (lam + (q : ℝ) / 2) - 2 = s * c := by linarith [hs_id]
    have h2 : 2 * (lam - (q : ℝ) / 2) + 2 = c := by dsimp [c]; ring
    field_simp [hc_pos.ne']
    linear_combination h1 * D.adjMat i j - h2 * D.adjMat j i
  have hL : (2 / c) * dotProduct (fun i => w i * γ i) ((compPencilMat D q r lam).mulVec w) =
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * γ i * ((2 / c) * compPencilMat D q r lam i j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hL]; simp_rw [hM_pt]
  have hsplit : ∀ i j : Fin n,
      w i * w j * γ i * (s * D.adjMat i j - D.adjMat j i -
        (1 / c) * ((kBallMat r D i j - D.adjMat i j) + (kBallMat r D j i - D.adjMat j i) +
          (kBallMat (q - r) D i j - D.adjMat i j) + (kBallMat (q - r) D j i - D.adjMat j i))) =
      (w i * w j * D.adjMat i j * (s * γ i) - w i * w j * D.adjMat j i * γ i) -
      (1 / c) * (w i * w j * ((kBallMat r D i j - D.adjMat i j) + (kBallMat (q - r) D i j - D.adjMat i j)) * γ i +
                 w i * w j * ((kBallMat r D j i - D.adjMat j i) + (kBallMat (q - r) D j i - D.adjMat j i)) * γ i) :=
    fun i j => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsw1 : ∑ i : Fin n, ∑ j : Fin n, w i * w j * D.adjMat j i * γ i =
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * D.adjMat i j * γ j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsw2 : ∑ i : Fin n, ∑ j : Fin n,
        w i * w j * ((kBallMat r D j i - D.adjMat j i) + (kBallMat (q - r) D j i - D.adjMat j i)) * γ i =
      ∑ i : Fin n, ∑ j : Fin n,
        w i * w j * ((kBallMat r D i j - D.adjMat i j) + (kBallMat (q - r) D i j - D.adjMat i j)) * γ j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsw1, hsw2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  · congr 1; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

/-- **4-Line All-`q ≥ 3` Weighted Height-3 DAG Closure (`V56` Thm 3B-I(a)):**
    For EVERY `q ≥ 3`, EVERY `1 ≤ r < q` (newly closing `q = 3, r = 1`!), EVERY weighted height-3 DAG
    `(D, w)`, and EVERY `φ ∈ [-2, 2]`, `AllQParabolicEnvelopeHolds D q r w φ` holds unconditionally! -/
theorem height3_weighted_dag_PE_allQ {n q r : ℕ} (hq : 3 ≤ q) (hr1 : 1 ≤ r) (hrq : r < q)
    (D : OrientedDigraph n) (layer : Fin n → Fin 3)
    (hlayer : ∀ u v : Fin n, D.adj u v = true → layer u < layer v)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {phi : ℝ} (hlo : -2 ≤ phi) (hhi : phi ≤ 2) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  have hpos_case : ∀ (G : OrientedDigraph n) (lay : Fin n → Fin 3),
      (∀ u v, G.adj u v = true → lay u < lay v) →
      ∀ {φ : ℝ}, 0 < φ → φ < 2 → AllQParabolicEnvelopeHolds G q r w φ := by
    intro G lay hlay φ hφ_pos hφ_lt2
    let lam : ℝ := ((q : ℝ) - 2) / φ
    let s : ℝ := (2 + φ) / (2 - φ)
    let c : ℝ := 2 * lam - ((q : ℝ) - 2)
    have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hs_gt1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hc_pos : 0 < c := by dsimp [c, lam]; rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hφ_pos]; nlinarith
    let S₁ : Finset (Fin n) := Finset.univ.filter fun i => lay i = 0
    let S₂ : Finset (Fin n) := Finset.univ.filter fun i => (lay i).val ≤ 1
    let γ : Fin n → ℝ := fun i => s ^ (lay i).val
    -- Key identity: `(1 + s) * γ i = (if i ∈ S₁ then 1 else s²) + s * (if i ∈ S₂ then 1 else s²)`!
    have hγ_avg : ∀ i : Fin n, (1 : ℝ) * (if i ∈ S₁ then 1 else s ^ 2) + s * (if i ∈ S₂ then 1 else s ^ 2) =
        (1 + s) * γ i := fun i => by
      have hi := (lay i).isLt
      have hcases : (lay i).val = 0 ∨ (lay i).val = 1 ∨ (lay i).val = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hS1 : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h0⟩
        have hS2 : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        simp only [hS1, hS2, ↓reduceIte, γ, h0, pow_zero]; ring
      · have hS1 : i ∉ S₁ := fun h => by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp at this; omega
        have hS2 : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        simp only [hS1, hS2, ↓reduceIte, γ, h1, pow_one]; ring
      · have hS1 : i ∉ S₁ := fun h => by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp at this; omega
        have hS2 : i ∉ S₂ := fun h => by have := (Finset.mem_filter.mp h).2; omega
        simp only [hS1, hS2, ↓reduceIte, γ, h2]; ring
    have hγ_le0 : dotProduct (fun i => w i * γ i) ((compPencilMat G q r lam).mulVec w) ≤ 0 := by
      have hexp := compPencilMat_gamma_expansion hq hr1 hrq G w γ hφ_pos hφ_lt2
      have hterm1 : ∑ i : Fin n, ∑ j : Fin n, w i * w j * G.adjMat i j * (s * γ i - γ j) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
        by_cases hij : G.adj i j = true
        · have hlt := hlay i j hij
          have hpow : s * γ i ≤ γ j := by
            dsimp only [γ]; rw [← pow_succ']
            exact pow_le_pow_right₀ hs_gt1.le (by omega)
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) (G.adjMat_nonneg i j)) (by linarith)
        · simp [OrientedDigraph.adjMat, hij]
      have hk_ge_adj : ∀ (t : ℕ), 1 ≤ t → ∀ i j : Fin n, G.adjMat i j ≤ kBallMat t G i j := fun t ht i j => by
        simp only [OrientedDigraph.adjMat, kBallMat, Matrix.of_apply]
        by_cases ha : G.adj i j = true
        · simp [ha, (G.cumBall_eq_true_iff t i j).mpr ⟨1, le_rfl, ht, ⟨j, ha, rfl⟩⟩]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      have hterm2 : 0 ≤ ((s - 1) / (2 * ((q : ℝ) - 2))) *
          ∑ i : Fin n, ∑ j : Fin n, w i * w j *
            ((kBallMat r G i j - G.adjMat i j) + (kBallMat (q - r) G i j - G.adjMat i j)) * (γ i + γ j) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j))
            (add_nonneg (sub_nonneg.mpr (hk_ge_adj r hr1 i j)) (sub_nonneg.mpr (hk_ge_adj (q - r) (by omega) i j))))
            (add_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)))
      have hmul_le0 : (2 / c) * dotProduct (fun i => w i * γ i) ((compPencilMat G q r lam).mulVec w) ≤ 0 := by
        dsimp only at hexp; linarith
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hc_pos]
    refine allQ_PE_of_two_cut_avg hq G w hw_nn hφ_pos hφ_lt2 S₁ S₂ 1 s zero_lt_one (by linarith) ?_
    have hcomb_eq : (1 : ℝ) * dotProduct (fun i => w i * if i ∈ S₁ then 1 else s ^ 2) ((compPencilMat G q r lam).mulVec w) +
        s * dotProduct (fun i => w i * if i ∈ S₂ then 1 else s ^ 2) ((compPencilMat G q r lam).mulVec w) =
        (1 + s) * dotProduct (fun i => w i * γ i) ((compPencilMat G q r lam).mulVec w) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination w i * ((compPencilMat G q r lam).mulVec w) i * hγ_avg i
    dsimp only; rw [hcomb_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hγ_le0
  by_cases h2 : phi = 2 ∨ phi = -2
  · exact allQ_parabolic_endpoints_unconditional D w h2
  · push Not at h2
    by_cases h0 : phi = 0
    · subst h0
      have hcontL : Continuous fun θ : ℝ =>
          (1 + θ ^ 2 / 4) * ∑ i : Fin n, w i * ((compNormCoreMat D q r).mulVec w) i := by fun_prop
      have hcontR : Continuous fun θ : ℝ =>
          ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            θ * (w i * ((compNormCoreMat D q r).mulVec w) i)| := by fun_prop
      exact le_of_tendsto_of_tendsto
        (hcontL.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (hcontR.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (Filter.Eventually.of_forall fun m =>
          have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
          hpos_case D layer hlayer hp (by linarith))
    · rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have hrev_lay : ∀ u v : Fin n, D.rev.adj u v = true →
            (⟨2 - (layer u).val, by omega⟩ : Fin 3) < ⟨2 - (layer v).val, by omega⟩ :=
          fun u v h => Fin.mk_lt_mk.mpr (by have := hlayer v u h; omega)
        have hrev := hpos_case D.rev (fun u => ⟨2 - (layer u).val, by omega⟩) hrev_lay
          (φ := -phi) (by linarith) (by linarith [lt_of_le_of_ne hlo (Ne.symm h2.2)])
        simpa using (allQ_PE_rev_iff D w (-phi)).mp hrev
      · exact hpos_case D layer hlayer hpos (lt_of_le_of_ne hhi h2.1)

/-- Helper: pairwise positive ratio bound `s * a + b ≤ P + Q / s ⇒ s ≤ P / a + Q / b`. -/
private lemma height4_weighted_ratio_aux {s a b P Q : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hsum : s * a + b ≤ P + Q / s) :
    s ≤ P / a + Q / b := by
  let Mmax := max (s * a) b
  have hM_pos : 0 < Mmax := lt_of_lt_of_le hb (le_max_right _ _)
  have h1 : P / (s * a) ≥ P / Mmax := div_le_div_of_nonneg_left hP (mul_pos hs ha) (le_max_left _ _)
  have h2 : (Q / s) / b ≥ (Q / s) / Mmax := div_le_div_of_nonneg_left (div_nonneg hQ hs.le) hb (le_max_right _ _)
  have h3 : (P + Q / s) / Mmax ≥ (s * a + b) / Mmax := div_le_div_of_nonneg_right hsum hM_pos.le
  have h4 : (1 : ℝ) ≤ (s * a + b) / Mmax := by
    rw [one_le_div hM_pos]; dsimp only [Mmax]
    rcases le_total (s * a) b with hle | hle
    · rw [max_eq_right hle]; linarith [mul_pos hs ha]
    · rw [max_eq_left hle]; linarith
  have h5 : P / a + Q / b = s * (P / (s * a) + (Q / s) / b) := by
    field_simp [hs.ne', ha.ne', hb.ne']
  rw [h5]
  have h6 : 1 ≤ P / (s * a) + (Q / s) / b := by
    have hadd : P / Mmax + (Q / s) / Mmax = (P + Q / s) / Mmax := by ring
    linarith [h1, h2, h3, h4, hadd]
  exact (mul_one s).symm.le.trans (mul_le_mul_of_nonneg_left h6 hs.le)

/-- Helper: exact `(2/c) * M w` on layers `L1, L2` and `γ0` quadratic upper bound for height-4 DAGs. -/
private lemma height4_M_L1_L2_and_gamma0_bound {n q r : ℕ} (hq : 4 ≤ q) (hr2 : 2 ≤ r) (hrq : r ≤ q / 2)
    (G : OrientedDigraph n) (lay : Fin n → Fin 4) (hlay : ∀ u v, G.adj u v = true → lay u < lay v)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {φ : ℝ} (hφ_pos : 0 < φ) (hφ_lt2 : φ < 2) :
    let lam : ℝ := ((q : ℝ) - 2) / φ
    let s : ℝ := (2 + φ) / (2 - φ)
    let c : ℝ := 2 * lam - ((q : ℝ) - 2)
    let M := compPencilMat G q r lam
    let γ0 : Fin n → ℝ := fun i => if lay i = 0 then 1 else if lay i = 3 then s ^ 2 else s
    let L0 := Finset.univ.filter fun i : Fin n => lay i = 0
    let L1 := Finset.univ.filter fun i : Fin n => lay i = 1
    let L2 := Finset.univ.filter fun i : Fin n => lay i = 2
    let L3 := Finset.univ.filter fun i : Fin n => lay i = 3
    let N2 : Fin n → Fin n → ℝ := fun i j => kBallMat 2 G i j - G.adjMat i j
    let n2p : Fin n → ℝ := fun i => ∑ y ∈ L3, N2 i y * w y
    let n2m : Fin n → ℝ := fun j => ∑ x ∈ L0, N2 x j * w x
    let d_w : Fin n → ℝ := fun i => ∑ j : Fin n, G.adjMat i j * w j
    let l_w : Fin n → ℝ := fun j => ∑ i : Fin n, G.adjMat i j * w i
    (∀ i j, 0 ≤ N2 i j) ∧
    (∀ i ∈ L1, (2 / c) * M.mulVec w i = s * d_w i - l_w i - ((s - 1) / ((q : ℝ) - 2)) * n2p i) ∧
    (∀ j ∈ L2, -(2 / c) * M.mulVec w j = l_w j - s * d_w j + ((s - 1) / ((q : ℝ) - 2)) * n2m j) ∧
    ((2 / c) * dotProduct (fun i => w i * γ0 i) (M.mulVec w) ≤
      (s - 1) * (s * (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j) -
        (s * (1 + s) / ((q : ℝ) - 2)) * (∑ i ∈ L1, w i * n2p i) -
        ((1 + s) / ((q : ℝ) - 2)) * (∑ j ∈ L2, w j * n2m j))) := by
  intro lam s c M γ0 L0 L1 L2 L3 N2 n2p n2m d_w l_w
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hs_gt1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hc_pos : 0 < c := by dsimp [c, lam]; rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hφ_pos]; nlinarith
  have h2p : 2 - φ ≠ 0 := by linarith
  have hq_id : 2 * (1 / c) = (s - 1) / ((q : ℝ) - 2) := by
    dsimp [s, c, lam]; field_simp; ring
  have ha_id : 2 * (lam + (q : ℝ) / 2) - 2 = s * c := by
    dsimp [s, c, lam]; field_simp; ring
  have hb_id : 2 * (lam - (q : ℝ) / 2) + 2 = c := by dsimp [c]; ring
  have hk_ge_adj : ∀ (t : ℕ), 1 ≤ t → ∀ i j : Fin n, G.adjMat i j ≤ kBallMat t G i j := fun t ht i j => by
    simp only [OrientedDigraph.adjMat, kBallMat, Matrix.of_apply]
    by_cases ha : G.adj i j = true
    · simp [ha, (G.cumBall_eq_true_iff t i j).mpr ⟨1, le_rfl, ht, ⟨j, ha, rfl⟩⟩]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hwalk_lay : ∀ (t : ℕ) (a b : Fin n), G.hasWalk t a b → (lay a).val + t ≤ (lay b).val := fun t => by
    induction t with
    | zero => intro a b h; change a = b at h; subst h; omega
    | succ t ih => intro a b ⟨z, haz, hzb⟩; have := hlay a z haz; have := ih z b hzb; omega
  have hk_eq2 : ∀ (t : ℕ), 2 ≤ t → ∀ i j : Fin n, (lay j).val ≤ (lay i).val + 2 →
      kBallMat t G i j = kBallMat 2 G i j := fun t ht i j hdiff => by
    simp only [kBallMat, Matrix.of_apply]
    have hiff : G.cumBall t i j = true ↔ G.cumBall 2 i j = true := by
      rw [G.cumBall_eq_true_iff, G.cumBall_eq_true_iff]
      constructor
      · rintro ⟨m, h1, _, hw⟩; have := hwalk_lay m i j hw; exact ⟨m, h1, by omega, hw⟩
      · rintro ⟨m, h1, h2, hw⟩; exact ⟨m, h1, h2.trans ht, hw⟩
    by_cases h : G.cumBall 2 i j = true <;> simp [h, hiff]
  have hN2_nn : ∀ i j, 0 ≤ N2 i j := fun i j => sub_nonneg.mpr (hk_ge_adj 2 (by omega) i j)
  have hN2_supp : ∀ i j : Fin n, N2 i j ≠ 0 → (lay i).val + 2 ≤ (lay j).val := fun i j hne => by
    by_contra hlt
    have hA : G.adjMat i j = kBallMat 2 G i j := by
      simp only [OrientedDigraph.adjMat, kBallMat, Matrix.of_apply]
      have hiff : G.adj i j = true ↔ G.cumBall 2 i j = true := by
        rw [G.cumBall_eq_true_iff]
        constructor
        · intro h; exact ⟨1, le_rfl, by omega, ⟨j, h, rfl⟩⟩
        · rintro ⟨m, hm1, hm2, hw⟩
          have hm_eq1 : m = 1 := by have := hwalk_lay m i j hw; omega
          subst hm_eq1; rcases hw with ⟨z, hiz, hzj⟩; change z = j at hzj; rwa [← hzj]
      by_cases h : G.adj i j = true
      · simp [h, hiff.mp h]
      · have h2 : G.cumBall 2 i j ≠ true := mt hiff.mpr h
        simp [h, h2]
    exact hne (by dsimp [N2]; linarith)
  have hM_L1 : ∀ i ∈ L1, (2 / c) * M.mulVec w i = s * d_w i - l_w i - ((s - 1) / ((q : ℝ) - 2)) * n2p i := by
    intro i hi
    have hi1 : lay i = 1 := (Finset.mem_filter.mp hi).2
    have hM_pt : ∀ j : Fin n, (2 / c) * M i j =
        s * G.adjMat i j - G.adjMat j i -
        ((s - 1) / ((q : ℝ) - 2)) * (if j ∈ L3 then N2 i j else 0) := fun j => by
      have h1 : (2 / c) * M i j = s * G.adjMat i j - G.adjMat j i -
          (1 / c) * ((kBallMat r G i j - G.adjMat i j) + (kBallMat r G j i - G.adjMat j i) +
            (kBallMat (q - r) G i j - G.adjMat i j) + (kBallMat (q - r) G j i - G.adjMat j i)) := by
        dsimp [M]; rw [compPencilMat_apply, compBallSymMat_apply]
        field_simp [hc_pos.ne']; linear_combination ha_id * G.adjMat i j - hb_id * G.adjMat j i
      have hji_0 : ∀ t : ℕ, 1 ≤ t → kBallMat t G j i - G.adjMat j i = 0 := fun t ht => by
        by_contra hne
        have h0 : G.cumBall t j i = true := by
          simp only [kBallMat, OrientedDigraph.adjMat, Matrix.of_apply] at hne
          by_cases ha : G.adj j i = true
          · simp [ha, (G.cumBall_eq_true_iff t j i).mpr ⟨1, le_rfl, ht, ⟨i, ha, rfl⟩⟩] at hne
          · by_contra hf; simp [ha, hf] at hne
        obtain ⟨m, hm1, _, hw⟩ := (G.cumBall_eq_true_iff t j i).mp h0
        have hm1' : m = 1 := by have := hwalk_lay m j i hw; omega
        subst hm1'; rcases hw with ⟨z, hjz, hzi⟩; change z = i at hzi; subst z
        simp [kBallMat, OrientedDigraph.adjMat, hjz, (G.cumBall_eq_true_iff t j i).mpr ⟨1, le_rfl, ht, ⟨i, hjz, rfl⟩⟩] at hne
      have hij_eq : kBallMat r G i j - G.adjMat i j = (if j ∈ L3 then N2 i j else 0) ∧
          kBallMat (q - r) G i j - G.adjMat i j = (if j ∈ L3 then N2 i j else 0) := by
        have hj_le : (lay j).val ≤ (lay i).val + 2 := by have := (lay j).isLt; omega
        rw [hk_eq2 r hr2 i j hj_le, hk_eq2 (q - r) (by omega) i j hj_le]
        by_cases hj3 : j ∈ L3
        · simp [hj3, N2]
        · simp only [hj3, ↓reduceIte]
          have h0 : N2 i j = 0 := by
            by_contra hne; have := hN2_supp i j hne; have hjlt := (lay j).isLt
            exact hj3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by omega)⟩)
          exact ⟨h0, h0⟩
      rw [h1, hji_0 r (by omega), hji_0 (q - r) (by omega), hij_eq.1, hij_eq.2, ← hq_id]; ring
    calc (2 / c) * M.mulVec w i
        = ∑ j : Fin n, ((2 / c) * M i j) * w j := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, (s * (G.adjMat i j * w j) - G.adjMat j i * w j -
            ((s - 1) / ((q : ℝ) - 2)) * (if j ∈ L3 then N2 i j * w j else 0)) :=
            Finset.sum_congr rfl fun j _ => by rw [hM_pt j]; split_ifs <;> ring
      _ = s * d_w i - l_w i - ((s - 1) / ((q : ℝ) - 2)) * n2p i := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, d_w, l_w, n2p]
            congr 1; congr 1
            rw [← Finset.sum_filter]; congr 1; ext j; simp
  have hM_L2 : ∀ j ∈ L2, -(2 / c) * M.mulVec w j = l_w j - s * d_w j + ((s - 1) / ((q : ℝ) - 2)) * n2m j := by
    intro j hj
    have hj2 : lay j = 2 := (Finset.mem_filter.mp hj).2
    have hM_pt : ∀ i : Fin n, -(2 / c) * M j i =
        G.adjMat i j - s * G.adjMat j i +
        ((s - 1) / ((q : ℝ) - 2)) * (if i ∈ L0 then N2 i j else 0) := fun i => by
      have h1 : (2 / c) * M j i = s * G.adjMat j i - G.adjMat i j -
          (1 / c) * ((kBallMat r G j i - G.adjMat j i) + (kBallMat r G i j - G.adjMat i j) +
            (kBallMat (q - r) G j i - G.adjMat j i) + (kBallMat (q - r) G i j - G.adjMat i j)) := by
        dsimp [M]; rw [compPencilMat_apply, compBallSymMat_apply]
        field_simp [hc_pos.ne']; linear_combination ha_id * G.adjMat j i - hb_id * G.adjMat i j
      have hji_0 : ∀ t : ℕ, 1 ≤ t → kBallMat t G j i - G.adjMat j i = 0 := fun t ht => by
        by_contra hne
        have h0 : G.cumBall t j i = true := by
          simp only [kBallMat, OrientedDigraph.adjMat, Matrix.of_apply] at hne
          by_cases ha : G.adj j i = true
          · simp [ha, (G.cumBall_eq_true_iff t j i).mpr ⟨1, le_rfl, ht, ⟨i, ha, rfl⟩⟩] at hne
          · by_contra hf; simp [ha, hf] at hne
        obtain ⟨m, hm1, _, hw⟩ := (G.cumBall_eq_true_iff t j i).mp h0
        have hm1' : m = 1 := by have := hwalk_lay m j i hw; have := (lay i).isLt; omega
        subst hm1'; rcases hw with ⟨z, hjz, hzi⟩; change z = i at hzi; subst z
        simp [kBallMat, OrientedDigraph.adjMat, hjz, (G.cumBall_eq_true_iff t j i).mpr ⟨1, le_rfl, ht, ⟨i, hjz, rfl⟩⟩] at hne
      have hij_eq : kBallMat r G i j - G.adjMat i j = (if i ∈ L0 then N2 i j else 0) ∧
          kBallMat (q - r) G i j - G.adjMat i j = (if i ∈ L0 then N2 i j else 0) := by
        have hj_le : (lay j).val ≤ (lay i).val + 2 := by omega
        rw [hk_eq2 r hr2 i j hj_le, hk_eq2 (q - r) (by omega) i j hj_le]
        by_cases hi0 : i ∈ L0
        · simp [hi0, N2]
        · simp only [hi0, ↓reduceIte]
          have h0 : N2 i j = 0 := by
            by_contra hne; have := hN2_supp i j hne
            exact hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by omega)⟩)
          exact ⟨h0, h0⟩
      have hneg : -(2 / c) * M j i = -((2 / c) * M j i) := by ring
      rw [hneg, h1, hji_0 r (by omega), hji_0 (q - r) (by omega), hij_eq.1, hij_eq.2, ← hq_id]; ring
    calc -(2 / c) * M.mulVec w j
        = ∑ i : Fin n, (-(2 / c) * M j i) * w i := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, (G.adjMat i j * w i - s * (G.adjMat j i * w i) +
            ((s - 1) / ((q : ℝ) - 2)) * (if i ∈ L0 then N2 i j * w i else 0)) :=
            Finset.sum_congr rfl fun i _ => by rw [hM_pt i]; split_ifs <;> ring
      _ = l_w j - s * d_w j + ((s - 1) / ((q : ℝ) - 2)) * n2m j := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, d_w, l_w, n2m]
            congr 1; congr 1
            rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hγ0_bd : (2 / c) * dotProduct (fun i => w i * γ0 i) (M.mulVec w) ≤
      (s - 1) * (s * (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j) -
        (s * (1 + s) / ((q : ℝ) - 2)) * (∑ i ∈ L1, w i * n2p i) -
        ((1 + s) / ((q : ℝ) - 2)) * (∑ j ∈ L2, w j * n2m j)) := by
    rw [compPencilMat_gamma_expansion (by omega : 3 ≤ q) (by omega) (by omega) G w γ0 hφ_pos hφ_lt2]
    have harc_bd : ∑ i : Fin n, ∑ j : Fin n, w i * w j * G.adjMat i j * (s * γ0 i - γ0 j) ≤
        (s - 1) * s * ∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j := by
      have hRHS : (s - 1) * s * ∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j =
          ∑ i : Fin n, ∑ j : Fin n, if i ∈ L1 ∧ j ∈ L2 then w i * w j * G.adjMat i j * (s * (s - 1)) else 0 := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ L1) (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi])]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ L2) (fun j _ hj => by simp [hj])]
        refine Finset.sum_congr rfl fun j hj => by simp only [hi, hj, and_self, ↓reduceIte]; ring
      rw [hRHS]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : G.adj i j = true
      · have hlt := hlay i j hij
        have hi := (lay i).isLt; have hj := (lay j).isLt
        by_cases h12 : i ∈ L1 ∧ j ∈ L2
        · simp only [h12.1, h12.2, and_self, ↓reduceIte]
          have hi1 := (Finset.mem_filter.mp h12.1).2; have hj2 := (Finset.mem_filter.mp h12.2).2
          have hγi : γ0 i = s := by simp [γ0, hi1]
          have hγj : γ0 j = s := by simp [γ0, hj2]
          rw [hγi, hγj]; apply le_of_eq; ring
        · simp only [h12, ↓reduceIte]
          have hle0 : s * γ0 i - γ0 j ≤ 0 := by
            have hci : (lay i).val = 0 ∨ (lay i).val = 1 ∨ (lay i).val = 2 := by omega
            rcases hci with h0 | h1 | h2
            · have h0' : lay i = 0 := Fin.ext h0
              have hγi : γ0 i = 1 := by simp [γ0, h0']
              have hγj : s ≤ γ0 j := by
                have hnj : lay j ≠ 0 := fun h => by have := congrArg Fin.val h; omega
                dsimp only [γ0]; rw [ite_eq_right hnj]; split_ifs <;> nlinarith
              rw [hγi]; linarith
            · have h1' : lay i = 1 := Fin.ext h1
              have hj3 : lay j = 3 := by
                have hnj2 : lay j ≠ 2 := fun h => h12 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
                exact Fin.ext (by have := Fin.val_ne_of_ne hnj2; omega)
              have hγi : γ0 i = s := by simp [γ0, h1']
              have hγj : γ0 j = s ^ 2 := by simp [γ0, hj3]
              rw [hγi, hγj]; linarith
            · have h2' : lay i = 2 := Fin.ext h2
              have hj3 : lay j = 3 := Fin.ext (by omega)
              have hγi : γ0 i = s := by simp [γ0, h2']
              have hγj : γ0 j = s ^ 2 := by simp [γ0, hj3]
              rw [hγi, hγj]; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) (G.adjMat_nonneg i j)) hle0
      · have h0 : G.adjMat i j = 0 := by simp [OrientedDigraph.adjMat, hij]
        simp [h0]
    have hball_ge :
        (s - 1) * ((s * (1 + s) / ((q : ℝ) - 2)) * (∑ i ∈ L1, w i * n2p i) +
          ((1 + s) / ((q : ℝ) - 2)) * (∑ j ∈ L2, w j * n2m j)) ≤
        ((s - 1) / (2 * ((q : ℝ) - 2))) *
          ∑ i : Fin n, ∑ j : Fin n, w i * w j *
            ((kBallMat r G i j - G.adjMat i j) + (kBallMat (q - r) G i j - G.adjMat i j)) * (γ0 i + γ0 j) := by
      have hLHS_eq :
          (s - 1) * ((s * (1 + s) / ((q : ℝ) - 2)) * (∑ i ∈ L1, w i * n2p i) +
            ((1 + s) / ((q : ℝ) - 2)) * (∑ j ∈ L2, w j * n2m j)) =
          ((s - 1) / (2 * ((q : ℝ) - 2))) *
            ((∑ i : Fin n, ∑ j : Fin n, if i ∈ L1 ∧ j ∈ L3 then w i * w j * (2 * N2 i j) * (s + s ^ 2) else 0) +
             (∑ i : Fin n, ∑ j : Fin n, if i ∈ L0 ∧ j ∈ L2 then w i * w j * (2 * N2 i j) * (1 + s) else 0)) := by
        have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i ∈ L1 ∧ j ∈ L3 then w i * w j * (2 * N2 i j) * (s + s ^ 2) else 0) =
            2 * s * (1 + s) * ∑ i ∈ L1, w i * n2p i := by
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ L1) (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi])]
          refine Finset.sum_congr rfl fun i hi => ?_
          dsimp only [n2p]; rw [Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_subset (Finset.subset_univ L3) (fun j _ hj => by simp [hj])]
          refine Finset.sum_congr rfl fun j hj => by simp only [hi, hj, and_self, ↓reduceIte]; ring
        have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i ∈ L0 ∧ j ∈ L2 then w i * w j * (2 * N2 i j) * (1 + s) else 0) =
            2 * (1 + s) * ∑ j ∈ L2, w j * n2m j := by
          rw [Finset.sum_comm, Finset.mul_sum,
            ← Finset.sum_subset (Finset.subset_univ L2) (fun j _ hj => Finset.sum_eq_zero fun i _ => by simp [hj])]
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only [n2m]; rw [Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_subset (Finset.subset_univ L0) (fun i _ hi => by simp [hi])]
          refine Finset.sum_congr rfl fun i hi => by simp only [hi, hj, and_self, ↓reduceIte]; ring
        rw [h1, h2]; field_simp [hq2_pos.ne']
      rw [hLHS_eq, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hγ0_nn : ∀ v, 0 ≤ γ0 v := fun v => by dsimp [γ0]; split_ifs <;> positivity
      have hterm_nn : 0 ≤ w i * w j *
          ((kBallMat r G i j - G.adjMat i j) + (kBallMat (q - r) G i j - G.adjMat i j)) * (γ0 i + γ0 j) :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j))
          (add_nonneg (sub_nonneg.mpr (hk_ge_adj r (by omega) i j)) (sub_nonneg.mpr (hk_ge_adj (q - r) (by omega) i j))))
          (add_nonneg (hγ0_nn i) (hγ0_nn j))
      by_cases h13 : i ∈ L1 ∧ j ∈ L3
      · have hn02 : ¬(i ∈ L0 ∧ j ∈ L2) := fun h => by
          have := (Finset.mem_filter.mp h13.1).2; have := (Finset.mem_filter.mp h.1).2; omega
        simp only [h13.1, h13.2, and_self, hn02, ↓reduceIte, add_zero]
        have hi1 := (Finset.mem_filter.mp h13.1).2; have hj3 := (Finset.mem_filter.mp h13.2).2
        have hle2 : (lay j).val ≤ (lay i).val + 2 := by omega
        rw [hk_eq2 r hr2 i j hle2, hk_eq2 (q - r) (by omega) i j hle2]
        have hγi : γ0 i = s := by simp [γ0, hi1]
        have hγj : γ0 j = s ^ 2 := by simp [γ0, hj3]
        rw [hγi, hγj]; apply le_of_eq; dsimp [N2]; ring
      · by_cases h02 : i ∈ L0 ∧ j ∈ L2
        · simp only [h13, h02.1, h02.2, and_self, ↓reduceIte, zero_add]
          have hi0 := (Finset.mem_filter.mp h02.1).2; have hj2 := (Finset.mem_filter.mp h02.2).2
          have hle2 : (lay j).val ≤ (lay i).val + 2 := by omega
          rw [hk_eq2 r hr2 i j hle2, hk_eq2 (q - r) (by omega) i j hle2]
          have hγi : γ0 i = 1 := by simp [γ0, hi0]
          have hγj : γ0 j = s := by simp [γ0, hj2]
          rw [hγi, hγj]; apply le_of_eq; dsimp [N2]; ring
        · simp only [h13, h02, ↓reduceIte, add_zero]; exact hterm_nn
    linarith
  exact ⟨hN2_nn, hM_L1, hM_L2, hγ0_bd⟩

/-- **6-Line All-`q ≥ 4` Weighted Height-4 DAG Sharp-Window Closure (`V56` Thm 3B-I(b)):**
    For EVERY `q ≥ 4`, EVERY `2 ≤ r ≤ q / 2`, EVERY weighted height-4 DAG `(D, w)`, and EVERY
    `φ` in the entire sharp window `4(1 - 4/q) ≤ φ² ≤ 4` (including full `[-2, 2]` at `q = 4` and
    non-`H_2`-saturated `[2/√5, 2]` at `q = 5`!), `AllQParabolicEnvelopeHolds D q r w φ` holds! -/
theorem height4_weighted_dag_sharpWindow_PE_allQ {n q r : ℕ} (hq : 4 ≤ q) (hr2 : 2 ≤ r) (hrq : r ≤ q / 2)
    (D : OrientedDigraph n) (layer : Fin n → Fin 4)
    (hlayer : ∀ u v : Fin n, D.adj u v = true → layer u < layer v)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    {phi : ℝ} (hlo : 4 * (1 - 4 / (q : ℝ)) ≤ phi ^ 2) (hhi : phi ^ 2 ≤ 4) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  have hpos_case : ∀ (G : OrientedDigraph n) (lay : Fin n → Fin 4),
      (∀ u v, G.adj u v = true → lay u < lay v) →
      ∀ {φ : ℝ}, 0 < φ → φ < 2 → 4 * (1 - 4 / (q : ℝ)) ≤ φ ^ 2 →
      AllQParabolicEnvelopeHolds G q r w φ := by
    intro G lay hlay φ hφ_pos hφ_lt2 hφ_lo
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    let lam : ℝ := ((q : ℝ) - 2) / φ
    let s : ℝ := (2 + φ) / (2 - φ)
    let c : ℝ := 2 * lam - ((q : ℝ) - 2)
    have hs_gt1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hs_pos : 0 < s := by linarith
    have hc_pos : 0 < c := by dsimp [c, lam]; rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hφ_pos]; nlinarith
    have hthresh : s * ((q : ℝ) - 2) ≤ s ^ 2 + 1 := by
      have hmul : 4 * ((q : ℝ) - 4) ≤ (q : ℝ) * φ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hφ_lo hq_pos.le
        have h1 : (q : ℝ) * (4 * (1 - 4 / (q : ℝ))) = 4 * ((q : ℝ) - 4) := by field_simp [hq_pos.ne']
        linarith
      have hratio : s ^ 2 + 1 - s * ((q : ℝ) - 2) =
          (4 * (4 - (q : ℝ)) + (q : ℝ) * φ ^ 2) / (2 - φ) ^ 2 := by
        dsimp only [s]
        have h2p : 2 - φ ≠ 0 := by linarith
        field_simp; ring
      exact sub_nonneg.mp (by rw [hratio]; exact div_nonneg (by linarith) (sq_nonneg _))
    let M := compPencilMat G q r lam
    let S₁ : Finset (Fin n) := Finset.univ.filter fun i => lay i = 0 ∨ (lay i = 1 ∧ 0 < M.mulVec w i)
    let S₂ : Finset (Fin n) := Finset.univ.filter fun i => (lay i).val ≤ 1 ∨ (lay i = 2 ∧ 0 < M.mulVec w i)
    let ubar : Fin n → ℝ := fun i => if 0 < M.mulVec w i then 1 else 0
    let vbar : Fin n → ℝ := fun j => if 0 < M.mulVec w j then 0 else 1
    let γ : Fin n → ℝ := fun i =>
      if lay i = 0 then 1
      else if lay i = 1 then s - (s - 1) * ubar i
      else if lay i = 2 then s + s * (s - 1) * vbar i
      else s ^ 2
    have hγ_avg : ∀ i : Fin n, (1 : ℝ) * (if i ∈ S₁ then 1 else s ^ 2) + s * (if i ∈ S₂ then 1 else s ^ 2) =
        (1 + s) * γ i := fun i => by
      have hi := (lay i).isLt
      have hcases : (lay i).val = 0 ∨ (lay i).val = 1 ∨ (lay i).val = 2 ∨ (lay i).val = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · have h0' : lay i = 0 := Fin.ext h0
        have hS1 : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0'⟩
        have hS2 : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩
        dsimp only [γ]; rw [ite_eq_left hS1, ite_eq_left hS2, ite_eq_left h0']; ring
      · have h1' : lay i = 1 := Fin.ext h1
        have hn0 : lay i ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hS2 : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩
        by_cases hp : 0 < M.mulVec w i
        · have hS1 : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h1', hp⟩⟩
          dsimp only [γ, ubar]; rw [ite_eq_left hS1, ite_eq_left hS2, ite_eq_right hn0, ite_eq_left h1', ite_eq_left hp]; ring
        · have hS1 : i ∉ S₁ := fun h => by rcases (Finset.mem_filter.mp h).2 with ha | ⟨_, hb⟩; exact hn0 ha; exact hp hb
          dsimp only [γ, ubar]; rw [ite_eq_right hS1, ite_eq_left hS2, ite_eq_right hn0, ite_eq_left h1', ite_eq_right hp]; ring
      · have h2' : lay i = 2 := Fin.ext h2
        have hn0 : lay i ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hn1 : lay i ≠ 1 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hS1 : i ∉ S₁ := fun h => by rcases (Finset.mem_filter.mp h).2 with ha | ⟨hb, _⟩; exact hn0 ha; exact hn1 hb
        by_cases hp : 0 < M.mulVec w i
        · have hS2 : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h2', hp⟩⟩
          dsimp only [γ, vbar]; rw [ite_eq_right hS1, ite_eq_left hS2, ite_eq_right hn0, ite_eq_right hn1, ite_eq_left h2', ite_eq_left hp]; ring
        · have hS2 : i ∉ S₂ := fun h => by rcases (Finset.mem_filter.mp h).2 with ha | ⟨_, hb⟩; omega; exact hp hb
          dsimp only [γ, vbar]; rw [ite_eq_right hS1, ite_eq_right hS2, ite_eq_right hn0, ite_eq_right hn1, ite_eq_left h2', ite_eq_right hp]; ring
      · have hn0 : lay i ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hn1 : lay i ≠ 1 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hn2 : lay i ≠ 2 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hS1 : i ∉ S₁ := fun h => by rcases (Finset.mem_filter.mp h).2 with ha | ⟨hb, _⟩; exact hn0 ha; exact hn1 hb
        have hS2 : i ∉ S₂ := fun h => by rcases (Finset.mem_filter.mp h).2 with ha | ⟨hb, _⟩; omega; exact hn2 hb
        dsimp only [γ]; rw [ite_eq_right hS1, ite_eq_right hS2, ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2]; ring
    let γ0 : Fin n → ℝ := fun i => if lay i = 0 then 1 else if lay i = 3 then s ^ 2 else s
    let L0 := Finset.univ.filter fun i : Fin n => lay i = 0
    let L1 := Finset.univ.filter fun i : Fin n => lay i = 1
    let L2 := Finset.univ.filter fun i : Fin n => lay i = 2
    let L3 := Finset.univ.filter fun i : Fin n => lay i = 3
    have hsplit_δ : (2 / c) * dotProduct (fun i => w i * γ i) (M.mulVec w) =
        (2 / c) * dotProduct (fun i => w i * γ0 i) (M.mulVec w) -
        (s - 1) * (∑ i ∈ L1, w i * max 0 ((2 / c) * M.mulVec w i)) -
        s * (s - 1) * (∑ j ∈ L2, w j * max 0 (-(2 / c) * M.mulVec w j)) := by
      have hdiff : ∀ i : Fin n, γ i - γ0 i =
          (if i ∈ L1 then -(s - 1) * ubar i else 0) + (if i ∈ L2 then s * (s - 1) * vbar i else 0) := fun i => by
        have hi := (lay i).isLt
        have hcases : (lay i).val = 0 ∨ (lay i).val = 1 ∨ (lay i).val = 2 ∨ (lay i).val = 3 := by omega
        rcases hcases with h0 | h1 | h2 | h3
        · have h0' : lay i = 0 := Fin.ext h0
          have h1n : i ∉ L1 := fun h => by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp at this; omega
          have h2n : i ∉ L2 := fun h => by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp at this; omega
          dsimp only [γ, γ0]; rw [ite_eq_left h0', ite_eq_left h0', ite_eq_right h1n, ite_eq_right h2n]; ring
        · have h1' : lay i = 1 := Fin.ext h1
          have hn0 : lay i ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hn3 : lay i ≠ 3 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h1m : i ∈ L1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩
          have h2n : i ∉ L2 := fun h => by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp at this; omega
          dsimp only [γ, γ0]; rw [ite_eq_right hn0, ite_eq_left h1', ite_eq_right hn0, ite_eq_right hn3, ite_eq_left h1m, ite_eq_right h2n]; ring
        · have h2' : lay i = 2 := Fin.ext h2
          have hn0 : lay i ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hn1 : lay i ≠ 1 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hn3 : lay i ≠ 3 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h1n : i ∉ L1 := fun h => by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp at this; omega
          have h2m : i ∈ L2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩
          dsimp only [γ, γ0]; rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left h2', ite_eq_right hn0, ite_eq_right hn3, ite_eq_right h1n, ite_eq_left h2m]; ring
        · have h3' : lay i = 3 := Fin.ext h3
          have hn0 : lay i ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hn1 : lay i ≠ 1 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hn2 : lay i ≠ 2 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h1n : i ∉ L1 := fun h => by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp at this; omega
          have h2n : i ∉ L2 := fun h => by have := congrArg Fin.val (Finset.mem_filter.mp h).2; dsimp at this; omega
          dsimp only [γ, γ0]; rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn0, ite_eq_left h3', ite_eq_right h1n, ite_eq_right h2n]; ring
      have h1 : (2 / c) * dotProduct (fun i => w i * γ i) (M.mulVec w) -
          (2 / c) * dotProduct (fun i => w i * γ0 i) (M.mulVec w) =
          ∑ i : Fin n, w i * (γ i - γ0 i) * ((2 / c) * M.mulVec w i) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : Fin n, w i * (γ i - γ0 i) * ((2 / c) * M.mulVec w i) =
          -(s - 1) * (∑ i ∈ L1, w i * max 0 ((2 / c) * M.mulVec w i)) -
          s * (s - 1) * (∑ j ∈ L2, w j * max 0 (-(2 / c) * M.mulVec w j)) := by
        simp_rw [hdiff, mul_add, add_mul, Finset.sum_add_distrib]
        have hL1 : ∑ i : Fin n, w i * (if i ∈ L1 then -(s - 1) * ubar i else 0) * ((2 / c) * M.mulVec w i) =
            -(s - 1) * ∑ i ∈ L1, w i * max 0 ((2 / c) * M.mulVec w i) := by
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.subset_univ L1) (fun i _ hi => by simp [hi])]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [hi, ↓reduceIte, ubar]
          by_cases hp : 0 < M.mulVec w i
          · have hp' : 0 ≤ (2 / c) * M.mulVec w i := mul_nonneg (by positivity) hp.le
            rw [ite_eq_left hp, max_eq_right hp']; ring
          · have hp' : (2 / c) * M.mulVec w i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hp)
            rw [ite_eq_right hp, max_eq_left hp']; ring
        have hL2 : ∑ i : Fin n, w i * (if i ∈ L2 then s * (s - 1) * vbar i else 0) * ((2 / c) * M.mulVec w i) =
            -(s * (s - 1) * ∑ j ∈ L2, w j * max 0 (-(2 / c) * M.mulVec w j)) := by
          rw [← neg_mul, Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.subset_univ L2) (fun i _ hi => by simp [hi])]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [hj, ↓reduceIte, vbar]
          by_cases hp : 0 < M.mulVec w j
          · have hp' : -(2 / c) * M.mulVec w j ≤ 0 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hc_pos]
            rw [ite_eq_left hp, max_eq_left hp']; ring
          · have hp' : 0 ≤ -(2 / c) * M.mulVec w j := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hc_pos, not_lt.mp hp]
            rw [ite_eq_right hp, max_eq_right hp']; ring
        rw [hL1, hL2]; ring
      linarith
    let N2 : Fin n → Fin n → ℝ := fun i j => kBallMat 2 G i j - G.adjMat i j
    let n2p : Fin n → ℝ := fun i => ∑ y ∈ L3, N2 i y * w y
    let n2m : Fin n → ℝ := fun j => ∑ x ∈ L0, N2 x j * w x
    let d_w : Fin n → ℝ := fun i => ∑ j : Fin n, G.adjMat i j * w j
    let l_w : Fin n → ℝ := fun j => ∑ i : Fin n, G.adjMat i j * w i
    obtain ⟨hN2_nn, hM_L1, hM_L2, hγ0_bd⟩ :=
      height4_M_L1_L2_and_gamma0_bound hq hr2 hrq G lay hlay w hw_nn hφ_pos hφ_lt2
    let P_fn (i : Fin n) : ℝ := max 0 ((2 / c) * M.mulVec w i) + (s * (1 + s) / ((q : ℝ) - 2)) * n2p i
    let Q_fn (j : Fin n) : ℝ := s * max 0 (-(2 / c) * M.mulVec w j) + ((1 + s) / ((q : ℝ) - 2)) * n2m j
    have hP_nn : ∀ i, 0 ≤ P_fn i := fun i =>
      add_nonneg (le_max_left _ _) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hN2_nn i y) (hw_nn y)))
    have hQ_nn : ∀ j, 0 ≤ Q_fn j := fun j =>
      add_nonneg (mul_nonneg hs_pos.le (le_max_left _ _)) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun x _ => mul_nonneg (hN2_nn x j) (hw_nn x)))
    let a_fn (i : Fin n) : ℝ := ∑ j ∈ L2, G.adjMat i j * w j
    let b_fn (j : Fin n) : ℝ := ∑ i ∈ L1, G.adjMat i j * w i
    have hP_Q_arc : ∀ i ∈ L1, ∀ j ∈ L2, G.adj i j = true → s * a_fn i + b_fn j ≤ P_fn i + Q_fn j / s := by
      intro i hi j hj hij
      have hi1 := (Finset.mem_filter.mp hi).2; have hj2 := (Finset.mem_filter.mp hj).2
      have hP1 : s * d_w i - l_w i + s * n2p i ≤ P_fn i := by
        have h1 : s * d_w i - l_w i - ((s - 1) / ((q : ℝ) - 2)) * n2p i ≤ max 0 ((2 / c) * M.mulVec w i) := by
          rw [← hM_L1 i hi]; exact le_max_right _ _
        have hn2_nn : 0 ≤ n2p i := Finset.sum_nonneg fun y _ => mul_nonneg (hN2_nn i y) (hw_nn y)
        have hcoef : s ≤ (s ^ 2 + 1) / ((q : ℝ) - 2) := (le_div_iff₀ hq2_pos).mpr hthresh
        have hcomb : -((s - 1) / ((q : ℝ) - 2)) + s * (1 + s) / ((q : ℝ) - 2) = (s ^ 2 + 1) / ((q : ℝ) - 2) := by
          field_simp [hq2_pos.ne']; ring
        have hmul : s * n2p i ≤ ((s ^ 2 + 1) / ((q : ℝ) - 2)) * n2p i := mul_le_mul_of_nonneg_right hcoef hn2_nn
        have hsplit_p : s * d_w i - l_w i + ((s ^ 2 + 1) / ((q : ℝ) - 2)) * n2p i =
            (s * d_w i - l_w i - ((s - 1) / ((q : ℝ) - 2)) * n2p i) + (s * (1 + s) / ((q : ℝ) - 2)) * n2p i := by
          linear_combination -n2p i * hcomb
        dsimp only [P_fn]; linarith [h1, hmul, hsplit_p]
      have hQ1 : l_w j - s * d_w j + n2m j ≤ Q_fn j / s := by
        have h1 : l_w j - s * d_w j + ((s - 1) / ((q : ℝ) - 2)) * n2m j ≤ max 0 (-(2 / c) * M.mulVec w j) := by
          rw [← hM_L2 j hj]; exact le_max_right _ _
        have hn2_nn : 0 ≤ n2m j := Finset.sum_nonneg fun x _ => mul_nonneg (hN2_nn x j) (hw_nn x)
        have hcoef : 1 ≤ (s ^ 2 + 1) / (((q : ℝ) - 2) * s) :=
          (le_div_iff₀ (mul_pos hq2_pos hs_pos)).mpr (by linarith [hthresh])
        have hcomb : (s - 1) / ((q : ℝ) - 2) + (1 + s) / ((q : ℝ) - 2) / s = (s ^ 2 + 1) / (((q : ℝ) - 2) * s) := by
          field_simp [hq2_pos.ne', hs_pos.ne']; ring
        have hQ_eq : Q_fn j / s = max 0 (-(2 / c) * M.mulVec w j) + ((1 + s) / ((q : ℝ) - 2) / s) * n2m j := by
          dsimp only [Q_fn]; field_simp [hs_pos.ne']
        have hmul : 1 * n2m j ≤ ((s ^ 2 + 1) / (((q : ℝ) - 2) * s)) * n2m j := mul_le_mul_of_nonneg_right hcoef hn2_nn
        have hsplit_q : l_w j - s * d_w j + ((s ^ 2 + 1) / (((q : ℝ) - 2) * s)) * n2m j =
            (l_w j - s * d_w j + ((s - 1) / ((q : ℝ) - 2)) * n2m j) + ((1 + s) / ((q : ℝ) - 2) / s) * n2m j := by
          linear_combination -n2m j * hcomb
        rw [hQ_eq]; linarith [h1, hmul, hsplit_q]
      -- 2-path inequalities: `l_w i ≤ (l_w j - b_fn j) + n2m j` and `d_w j ≤ (d_w i - a_fn i) + n2p i`!
      have hl_ineq : l_w i ≤ l_w j - b_fn j + n2m j := by
        have hli : l_w i = ∑ x ∈ L0, G.adjMat x i * w x := by
          dsimp only [l_w]; symm
          refine Finset.sum_subset (Finset.subset_univ L0) fun x _ hx0 => ?_
          have hxf : G.adj x i = false := Bool.eq_false_iff.mpr fun h =>
            hx0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by have := hlay x i h; omega)⟩)
          simp [OrientedDigraph.adjMat, hxf]
        have hlj : l_w j - b_fn j = ∑ x ∈ L0, G.adjMat x j * w x := by
          have htot : l_w j = (∑ x ∈ L0, G.adjMat x j * w x) + b_fn j := by
            dsimp only [l_w, b_fn]
            have hd01 : Disjoint L0 L1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
            rw [← Finset.sum_union hd01]
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            have hxf : G.adj x j = false := Bool.eq_false_iff.mpr fun h => by
              have hlt := hlay x j h
              have h01 : (lay x).val = 0 ∨ (lay x).val = 1 := by omega
              rcases h01 with h0 | h1
              · exact hx (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h0⟩))
              · exact hx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h1⟩))
            simp [OrientedDigraph.adjMat, hxf]
          linarith
        rw [hli, hlj, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hxi : G.adj x i = true
        · have hx2 : kBallMat 2 G x j = 1 := by
            simp [kBallMat, (G.cumBall_eq_true_iff 2 x j).mpr ⟨2, by omega, le_rfl, ⟨i, hxi, ⟨j, hij, rfl⟩⟩⟩]
          dsimp only [N2]; rw [hx2]; simp only [OrientedDigraph.adjMat, Matrix.of_apply, hxi, ↓reduceIte]; linarith
        · have h0 : G.adjMat x i = 0 := by simp [OrientedDigraph.adjMat, hxi]
          rw [h0, zero_mul]
          exact add_nonneg (mul_nonneg (G.adjMat_nonneg x j) (hw_nn x)) (mul_nonneg (hN2_nn x j) (hw_nn x))
      have hd_ineq : d_w j ≤ d_w i - a_fn i + n2p i := by
        have hdj : d_w j = ∑ y ∈ L3, G.adjMat j y * w y := by
          dsimp only [d_w]; symm
          refine Finset.sum_subset (Finset.subset_univ L3) fun y _ hy3 => ?_
          have hyf : G.adj j y = false := Bool.eq_false_iff.mpr fun h =>
            hy3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by have := hlay j y h; have := (lay y).isLt; omega)⟩)
          simp [OrientedDigraph.adjMat, hyf]
        have hdi : d_w i - a_fn i = ∑ y ∈ L3, G.adjMat i y * w y := by
          have htot : d_w i = (∑ y ∈ L3, G.adjMat i y * w y) + a_fn i := by
            dsimp only [d_w, a_fn]
            have hd32 : Disjoint L3 L2 := Finset.disjoint_filter.mpr fun _ _ h3 h2 => by omega
            rw [← Finset.sum_union hd32]
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
            have hyf : G.adj i y = false := Bool.eq_false_iff.mpr fun h => by
              have hlt := hlay i y h; have hylt := (lay y).isLt
              have h23 : (lay y).val = 2 ∨ (lay y).val = 3 := by omega
              rcases h23 with h2 | h3
              · exact hy (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h2⟩))
              · exact hy (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h3⟩))
            simp [OrientedDigraph.adjMat, hyf]
          linarith
        rw [hdj, hdi, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hjy : G.adj j y = true
        · have hy2 : kBallMat 2 G i y = 1 := by
            simp [kBallMat, (G.cumBall_eq_true_iff 2 i y).mpr ⟨2, by omega, le_rfl, ⟨j, hij, ⟨y, hjy, rfl⟩⟩⟩]
          dsimp only [N2]; rw [hy2]; simp only [OrientedDigraph.adjMat, Matrix.of_apply, hjy, ↓reduceIte]; linarith
        · have h0 : G.adjMat j y = 0 := by simp [OrientedDigraph.adjMat, hjy]
          rw [h0, zero_mul]
          exact add_nonneg (mul_nonneg (G.adjMat_nonneg i y) (hw_nn y)) (mul_nonneg (hN2_nn i y) (hw_nn y))
      have hsd := mul_le_mul_of_nonneg_left hd_ineq hs_pos.le
      linarith [hP1, hQ1, hl_ineq, hsd]
    have hmain_bd : s * (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j) ≤
        (∑ i ∈ L1, w i * P_fn i) + (∑ j ∈ L2, w j * Q_fn j) := by
      have hL1_sum : ∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j * (if a_fn i > 0 then P_fn i / a_fn i else 0) ≤
          ∑ i ∈ L1, w i * P_fn i := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hai : 0 < a_fn i
        · simp only [hai, ↓reduceIte]
          have heq : ∑ j ∈ L2, w i * w j * G.adjMat i j * (P_fn i / a_fn i) = w i * P_fn i := by
            rw [← Finset.sum_mul, show ∑ j ∈ L2, w i * w j * G.adjMat i j = w i * a_fn i by
              dsimp only [a_fn]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
            field_simp [hai.ne']
          exact le_of_eq heq
        · simp only [hai, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          exact mul_nonneg (hw_nn i) (hP_nn i)
      have hL2_sum : ∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j * (if b_fn j > 0 then Q_fn j / b_fn j else 0) ≤
          ∑ j ∈ L2, w j * Q_fn j := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hbj : 0 < b_fn j
        · simp only [hbj, ↓reduceIte]
          have heq : ∑ i ∈ L1, w i * w j * G.adjMat i j * (Q_fn j / b_fn j) = w j * Q_fn j := by
            rw [← Finset.sum_mul, show ∑ i ∈ L1, w i * w j * G.adjMat i j = w j * b_fn j by
              dsimp only [b_fn]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
            field_simp [hbj.ne']
          exact le_of_eq heq
        · simp only [hbj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          exact mul_nonneg (hw_nn j) (hQ_nn j)
      have hpair : s * (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j) ≤
          (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j * (if a_fn i > 0 then P_fn i / a_fn i else 0)) +
          (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j * (if b_fn j > 0 then Q_fn j / b_fn j else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        by_cases hpos : 0 < w i * w j * G.adjMat i j
        · have hij : G.adj i j = true := by
            by_contra hf; simp [OrientedDigraph.adjMat, hf] at hpos
          have hwi_pos : 0 < w i := by
            by_contra h0; have : w i = 0 := le_antisymm (not_lt.mp h0) (hw_nn i); simp [this] at hpos
          have hwj_pos : 0 < w j := by
            by_contra h0; have : w j = 0 := le_antisymm (not_lt.mp h0) (hw_nn j); simp [this] at hpos
          have hai_pos : 0 < a_fn i := by
            dsimp only [a_fn]
            have h1 : 0 < G.adjMat i j * w j := by simp [OrientedDigraph.adjMat, hij]; exact hwj_pos
            exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j' => G.adjMat i j' * w j')
              (fun j' _ => mul_nonneg (G.adjMat_nonneg i j') (hw_nn j')) hj)
          have hbj_pos : 0 < b_fn j := by
            dsimp only [b_fn]
            have h1 : 0 < G.adjMat i j * w i := by simp [OrientedDigraph.adjMat, hij]; exact hwi_pos
            exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i' => G.adjMat i' j * w i')
              (fun i' _ => mul_nonneg (G.adjMat_nonneg i' j) (hw_nn i')) hi)
          simp only [hai_pos, hbj_pos, ↓reduceIte]
          have hratio_ge := height4_weighted_ratio_aux hs_pos hai_pos hbj_pos (hP_nn i) (hQ_nn j) (hP_Q_arc i hi j hj hij)
          have hmul := mul_le_mul_of_nonneg_left hratio_ge hpos.le
          linarith [hmul]
        · have h0 : w i * w j * G.adjMat i j = 0 :=
            le_antisymm (not_lt.mp hpos) (mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) (G.adjMat_nonneg i j))
          simp [h0]
      linarith [hpair, hL1_sum, hL2_sum]
    have hγ_le0 : dotProduct (fun i => w i * γ i) (M.mulVec w) ≤ 0 := by
      have hPQ_exp : (∑ i ∈ L1, w i * P_fn i) + (∑ j ∈ L2, w j * Q_fn j) =
          (∑ i ∈ L1, w i * max 0 ((2 / c) * M.mulVec w i)) +
          (s * (1 + s) / ((q : ℝ) - 2)) * (∑ i ∈ L1, w i * n2p i) +
          s * (∑ j ∈ L2, w j * max 0 (-(2 / c) * M.mulVec w j)) +
          ((1 + s) / ((q : ℝ) - 2)) * (∑ j ∈ L2, w j * n2m j) := by
        dsimp only [P_fn, Q_fn]
        have hPsum : ∑ i ∈ L1, w i * (max 0 ((2 / c) * M.mulVec w i) + (s * (1 + s) / ((q : ℝ) - 2)) * n2p i) =
            (∑ i ∈ L1, w i * max 0 ((2 / c) * M.mulVec w i)) +
            (s * (1 + s) / ((q : ℝ) - 2)) * (∑ i ∈ L1, w i * n2p i) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have hQsum : ∑ j ∈ L2, w j * (s * max 0 (-(2 / c) * M.mulVec w j) + ((1 + s) / ((q : ℝ) - 2)) * n2m j) =
            s * (∑ j ∈ L2, w j * max 0 (-(2 / c) * M.mulVec w j)) +
            ((1 + s) / ((q : ℝ) - 2)) * (∑ j ∈ L2, w j * n2m j) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hPsum, hQsum]; ring
      have hmul_le0 : (2 / c) * dotProduct (fun i => w i * γ i) (M.mulVec w) ≤ 0 := by
        have hdiff_le : (s - 1) * (s * (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j) -
            ((∑ i ∈ L1, w i * P_fn i) + (∑ j ∈ L2, w j * Q_fn j))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hmain_bd])
        rw [hPQ_exp] at hdiff_le
        have halg : (s - 1) * (s * (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j) -
            (s * (1 + s) / ((q : ℝ) - 2)) * (∑ i ∈ L1, w i * n2p i) -
            ((1 + s) / ((q : ℝ) - 2)) * (∑ j ∈ L2, w j * n2m j)) -
            (s - 1) * (∑ i ∈ L1, w i * max 0 ((2 / c) * M.mulVec w i)) -
            s * (s - 1) * (∑ j ∈ L2, w j * max 0 (-(2 / c) * M.mulVec w j)) =
            (s - 1) * (s * (∑ i ∈ L1, ∑ j ∈ L2, w i * w j * G.adjMat i j) -
              ((∑ i ∈ L1, w i * max 0 ((2 / c) * M.mulVec w i)) +
               (s * (1 + s) / ((q : ℝ) - 2)) * (∑ i ∈ L1, w i * n2p i) +
               s * (∑ j ∈ L2, w j * max 0 (-(2 / c) * M.mulVec w j)) +
               ((1 + s) / ((q : ℝ) - 2)) * (∑ j ∈ L2, w j * n2m j))) := by ring
        linarith [hsplit_δ, hγ0_bd, hdiff_le, halg]
      exact nonpos_of_mul_nonpos_right hmul_le0 (div_pos (by norm_num : (0 : ℝ) < 2) hc_pos)
    refine allQ_PE_of_two_cut_avg (by omega) G w hw_nn hφ_pos hφ_lt2 S₁ S₂ 1 s zero_lt_one hs_pos ?_
    have hcomb_eq : (1 : ℝ) * dotProduct (fun i => w i * if i ∈ S₁ then 1 else s ^ 2) (M.mulVec w) +
        s * dotProduct (fun i => w i * if i ∈ S₂ then 1 else s ^ 2) (M.mulVec w) =
        (1 + s) * dotProduct (fun i => w i * γ i) (M.mulVec w) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by linear_combination w i * (M.mulVec w) i * hγ_avg i
    dsimp only; rw [hcomb_eq]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hγ_le0
  by_cases h2 : phi = 2 ∨ phi = -2
  · exact allQ_parabolic_endpoints_unconditional D w h2
  · push Not at h2
    have habs_lt2 : |phi| < 2 := abs_lt.mpr ⟨lt_of_le_of_ne (by nlinarith) (Ne.symm h2.2), lt_of_le_of_ne (by nlinarith) h2.1⟩
    rcases lt_trichotomy phi 0 with hneg | rfl | hpos
    · have hrev_lay : ∀ u v : Fin n, D.rev.adj u v = true →
          (⟨3 - (layer u).val, by omega⟩ : Fin 4) < ⟨3 - (layer v).val, by omega⟩ :=
        fun u v h => Fin.mk_lt_mk.mpr (by have := hlayer v u h; omega)
      have hrev := hpos_case D.rev (fun u => ⟨3 - (layer u).val, by omega⟩) hrev_lay
        (φ := -phi) (by linarith) (by linarith [(abs_lt.mp habs_lt2).1]) (by simpa [neg_sq] using hlo)
      simpa using (allQ_PE_rev_iff D w (-phi)).mp hrev
    · -- `phi = 0` forces `q = 4`, closed by continuity from `φ_m = 1 / (m + 1) → 0+`!
      have hq4 : q = 4 := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have h1 : 4 * (1 - 4 / (q : ℝ)) ≤ 0 := by simpa using hlo
        have h2' : 1 ≤ 4 / (q : ℝ) := by linarith
        have h3 : (q : ℝ) ≤ 4 := (one_le_div hq_pos).mp h2'
        have h4 : q ≤ 4 := by exact_mod_cast h3
        omega
      subst hq4
      have hcontL : Continuous fun θ : ℝ =>
          (1 + θ ^ 2 / 4) * ∑ i : Fin n, w i * ((compNormCoreMat D 4 r).mulVec w) i := by fun_prop
      have hcontR : Continuous fun θ : ℝ =>
          ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            θ * (w i * ((compNormCoreMat D 4 r).mulVec w) i)| := by fun_prop
      exact le_of_tendsto_of_tendsto
        (hcontL.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (hcontR.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (Filter.Eventually.of_forall fun m =>
          have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
          hpos_case D layer hlayer hp (by linarith) (by norm_num; positivity))
    · exact hpos_case D layer hlayer hpos (abs_lt.mp habs_lt2).2 hlo

/-! ### Section 2.3 — 5-Line Universal Weighted TT-Free Closure (`V56` Thm 3B-II) -/

/-- **5-Line Universal Weighted TT-Free Min-Degree Bound (`V56` Thm 3B-II(b)):**
    For EVERY finite TT-free oriented digraph `D` (arbitrary height, cyclic allowed!),
    EVERY `w : Fin n → ℝ` with `w ≥ 0`, and EVERY `s ≥ 1`:
    `(1 + 1 / s) * ∑ u, w u * min (s * d_u) l_u ≤ E_A + E_{N_2}`! -/
theorem weighted_ttFree_minDeg_bound {n : ℕ} (D : OrientedDigraph n)
    (htt : ∀ x u v : Fin n, D.adj x u = true → D.adj u v = true → D.adj x v = false)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 ≤ s) :
    (1 + 1 / s) * (∑ u : Fin n, w u * min (s * (D.adjMat.mulVec w u)) (D.adjMat.transpose.mulVec w u)) ≤
      (∑ u : Fin n, w u * (D.adjMat.mulVec w u)) +
      (∑ u : Fin n, w u * ((kBallMat 2 D - D.adjMat).mulVec w u)) := by
  have hs_pos : 0 < s := by linarith
  let d_w : Fin n → ℝ := fun u => D.adjMat.mulVec w u
  let l_w : Fin n → ℝ := fun u => D.adjMat.transpose.mulVec w u
  let m_w : Fin n → ℝ := fun u => min (s * d_w u) (l_w u)
  let p_w : Fin n → ℝ := fun u => if d_w u > 0 then m_w u / (s * d_w u) else 0
  let q_w : Fin n → ℝ := fun u => if l_w u > 0 then m_w u / l_w u else 0
  have hd_nn : ∀ u, 0 ≤ d_w u := fun u => by
    dsimp only [d_w, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (D.adjMat_nonneg u v) (hw_nn v)
  have hl_nn : ∀ u, 0 ≤ l_w u := fun u => by
    dsimp only [l_w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (D.adjMat_nonneg v u) (hw_nn v)
  have hm_nn : ∀ u, 0 ≤ m_w u := fun u => le_min (mul_nonneg hs_pos.le (hd_nn u)) (hl_nn u)
  have hp_bd : ∀ u, 0 ≤ p_w u ∧ p_w u ≤ 1 := fun u => by
    dsimp only [p_w]; by_cases h : 0 < d_w u
    · rw [ite_eq_left h]; exact ⟨div_nonneg (hm_nn u) (mul_pos hs_pos h).le,
        (div_le_one (mul_pos hs_pos h)).mpr (min_le_left _ _)⟩
    · rw [ite_eq_right h]; norm_num
  have hq_bd : ∀ u, 0 ≤ q_w u ∧ q_w u ≤ 1 := fun u => by
    dsimp only [q_w]; by_cases h : 0 < l_w u
    · rw [ite_eq_left h]; exact ⟨div_nonneg (hm_nn u) h.le, (div_le_one h).mpr (min_le_right _ _)⟩
    · rw [ite_eq_right h]; norm_num
  -- Step 1: `(1 + 1/s) ∑ w_u m_u ≤ E_A + ∑_{u,v} w_u w_v A_{uv} p_u q_v` via `(1 - p_u)(1 - q_v) ≥ 0`!
  have hstep1 : (1 + 1 / s) * (∑ u : Fin n, w u * m_w u) ≤
      (∑ u : Fin n, w u * d_w u) + ∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * (p_w u * q_w v) := by
    have hp_sum : ∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * p_w u = (1 / s) * ∑ u : Fin n, w u * m_w u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∑ v : Fin n, w u * w v * D.adjMat u v * p_w u = w u * d_w u * p_w u := by
        dsimp only [d_w, Matrix.mulVec, dotProduct]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [h1]; dsimp only [p_w]
      by_cases hd : 0 < d_w u
      · rw [ite_eq_left hd]; field_simp [hs_pos.ne', hd.ne']
      · have hd0 : d_w u = 0 := le_antisymm (not_lt.mp hd) (hd_nn u)
        have hm0 : m_w u = 0 := le_antisymm ((min_le_left _ _).trans (by rw [hd0, mul_zero])) (hm_nn u)
        rw [ite_eq_right hd, hd0, hm0]; ring
    have hq_sum : ∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * q_w v = ∑ v : Fin n, w v * m_w v := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : ∑ u : Fin n, w u * w v * D.adjMat u v * q_w v = w v * l_w v * q_w v := by
        dsimp only [l_w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [h1]; dsimp only [q_w]
      by_cases hl : 0 < l_w v
      · rw [ite_eq_left hl]; field_simp [hl.ne']
      · have hl0 : l_w v = 0 := le_antisymm (not_lt.mp hl) (hl_nn v)
        have hm0 : m_w v = 0 := le_antisymm ((min_le_right _ _).trans (by rw [hl0])) (hm_nn v)
        rw [ite_eq_right hl, hl0, hm0]; ring
    have hEA : ∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v = ∑ u : Fin n, w u * d_w u :=
      Finset.sum_congr rfl fun u _ => by
        dsimp only [d_w, Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    have hnn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * ((1 - p_w u) * (1 - q_w v)) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hw_nn u) (hw_nn v)) (D.adjMat_nonneg u v))
          (mul_nonneg (by linarith [(hp_bd u).2]) (by linarith [(hq_bd v).2]))
    have hexp : ∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * ((1 - p_w u) * (1 - q_w v)) =
        (∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v) -
        (∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * p_w u) -
        (∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * q_w v) +
        (∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * (p_w u * q_w v)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hexp, hEA, hp_sum, hq_sum] at hnn; linarith
  -- Step 2: By TT-freeness, for every arc `u → v`, `l_w u ≤ ((kBallMat 2 D - D.adjMat)ᵀ w)_v` and `d_w v ≤ ((kBallMat 2 D - D.adjMat) w)_u`!
  let N2 : Matrix (Fin n) (Fin n) ℝ := kBallMat 2 D - D.adjMat
  have hN2_nn : ∀ a b, 0 ≤ N2 a b := fun a b => by
    simp only [N2, Matrix.sub_apply, kBallMat, OrientedDigraph.adjMat, Matrix.of_apply]
    by_cases h : D.adj a b = true
    · simp [h, (D.cumBall_eq_true_iff 2 a b).mpr ⟨1, le_rfl, by omega, ⟨b, h, rfl⟩⟩]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have htt_l : ∀ u v : Fin n, D.adj u v = true → l_w u ≤ (N2.transpose.mulVec w) v := fun u v huv => by
    dsimp only [l_w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxu : D.adj x u = true
    · have hxv : D.adj x v = false := htt x u v hxu huv
      have hx2 : D.cumBall 2 x v = true := (D.cumBall_eq_true_iff 2 x v).mpr ⟨2, by omega, le_rfl, ⟨u, hxu, ⟨v, huv, rfl⟩⟩⟩
      simp [N2, OrientedDigraph.adjMat, kBallMat, hxu, hxv, hx2]
    · simp only [OrientedDigraph.adjMat, Matrix.of_apply, hxu, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact mul_nonneg (hN2_nn x v) (hw_nn x)
  have htt_d : ∀ u v : Fin n, D.adj u v = true → d_w v ≤ (N2.mulVec w) u := fun u v huv => by
    dsimp only [d_w, Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hvy : D.adj v y = true
    · have huy : D.adj u y = false := htt u v y huv hvy
      have hy2 : D.cumBall 2 u y = true := (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, le_rfl, ⟨v, huv, ⟨y, hvy, rfl⟩⟩⟩
      simp [N2, OrientedDigraph.adjMat, kBallMat, hvy, huy, hy2]
    · simp only [OrientedDigraph.adjMat, Matrix.of_apply, hvy, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact mul_nonneg (hN2_nn u y) (hw_nn y)
  -- Step 3: AM–GM without `Real.sqrt`: `p_u q_v ≤ (1/2) (l_u / l_v + d_v / d_u)` when `d_u, l_v > 0`!
  have hstep2 : ∑ u : Fin n, ∑ v : Fin n, w u * w v * D.adjMat u v * (p_w u * q_w v) ≤
      ∑ u : Fin n, w u * (N2.mulVec w u) := by
    have hpt : ∀ u v : Fin n,
        w u * w v * D.adjMat u v * (p_w u * q_w v) ≤
        (1 / 2 : ℝ) * (w u * w v * D.adjMat u v * (if l_w v > 0 then (N2.transpose.mulVec w v) / l_w v else 0)) +
        (1 / 2 : ℝ) * (w u * w v * D.adjMat u v * (if d_w u > 0 then (N2.mulVec w u) / d_w u else 0)) := fun u v => by
      by_cases huv : D.adj u v = true
      · by_cases hboth : d_w u > 0 ∧ l_w v > 0
        · obtain ⟨hdu, hlv⟩ := hboth
          have hpq_le : p_w u * q_w v ≤ (1 / 2 : ℝ) * ((N2.transpose.mulVec w v) / l_w v) +
              (1 / 2 : ℝ) * ((N2.mulVec w u) / d_w u) := by
            have h1 : (p_w u * q_w v) ^ 2 ≤ p_w u * q_w v := by
              have hp := hp_bd u; have hq := hq_bd v
              have hle1 : p_w u * q_w v ≤ 1 := by nlinarith [hp.1, hp.2, hq.1, hq.2]
              nlinarith [mul_nonneg hp.1 hq.1, hle1]
            have h2 : p_w u * q_w v ≤ (l_w u / l_w v) * (d_w v / d_w u) := by
              dsimp only [p_w, q_w]; rw [ite_eq_left hdu, ite_eq_left hlv]
              have hm1 : m_w u ≤ l_w u := min_le_right _ _
              have hm2 : m_w v ≤ s * d_w v := min_le_left _ _
              have hprod : m_w u * m_w v ≤ l_w u * (s * d_w v) :=
                mul_le_mul hm1 hm2 (hm_nn v) (hl_nn u)
              calc (m_w u / (s * d_w u)) * (m_w v / l_w v)
                  = (m_w u * m_w v) / (s * d_w u * l_w v) := by ring
                _ ≤ (l_w u * (s * d_w v)) / (s * d_w u * l_w v) :=
                      div_le_div_of_nonneg_right hprod (by positivity)
                _ = (l_w u / l_w v) * (d_w v / d_w u) := by field_simp [hs_pos.ne', hdu.ne', hlv.ne']
            have h3 : (l_w u / l_w v) * (d_w v / d_w u) ≤
                ((N2.transpose.mulVec w v) / l_w v) * ((N2.mulVec w u) / d_w u) :=
              mul_le_mul (div_le_div_of_nonneg_right (htt_l u v huv) hlv.le)
                (div_le_div_of_nonneg_right (htt_d u v huv) hdu.le)
                (div_nonneg (hd_nn v) hdu.le) (div_nonneg ((hl_nn u).trans (htt_l u v huv)) hlv.le)
            have hRHS_nn : 0 ≤ (1 / 2 : ℝ) * ((N2.transpose.mulVec w v) / l_w v) +
                (1 / 2 : ℝ) * ((N2.mulVec w u) / d_w u) :=
              add_nonneg (mul_nonneg (by norm_num) (div_nonneg ((hl_nn u).trans (htt_l u v huv)) hlv.le))
                (mul_nonneg (by norm_num) (div_nonneg ((hd_nn v).trans (htt_d u v huv)) hdu.le))
            have hsq : (p_w u * q_w v) ^ 2 ≤ ((1 / 2 : ℝ) * ((N2.transpose.mulVec w v) / l_w v) +
                (1 / 2 : ℝ) * ((N2.mulVec w u) / d_w u)) ^ 2 := by
              nlinarith [sq_nonneg ((N2.transpose.mulVec w v) / l_w v - (N2.mulVec w u) / d_w u)]
            nlinarith [mul_nonneg (hp_bd u).1 (hq_bd v).1, hRHS_nn]
          simp only [hdu, hlv, ↓reduceIte]
          have hnn : 0 ≤ w u * w v * D.adjMat u v := mul_nonneg (mul_nonneg (hw_nn u) (hw_nn v)) (D.adjMat_nonneg u v)
          nlinarith
        · have hpq0 : p_w u * q_w v = 0 := by
            by_cases hdu : 0 < d_w u
            · have hlv : ¬(0 < l_w v) := fun h => hboth ⟨hdu, h⟩
              simp [q_w, hlv]
            · simp [p_w, hdu]
          rw [hpq0, mul_zero]
          have hN2_mv_nn : ∀ x, 0 ≤ N2.mulVec w x := fun x => by
            dsimp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_nonneg fun y _ => mul_nonneg (hN2_nn x y) (hw_nn y)
          have hN2T_mv_nn : ∀ x, 0 ≤ N2.transpose.mulVec w x := fun x => by
            dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            exact Finset.sum_nonneg fun y _ => mul_nonneg (hN2_nn y x) (hw_nn y)
          exact add_nonneg
            (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (hw_nn u) (hw_nn v)) (D.adjMat_nonneg u v))
              (by split_ifs with h; exact div_nonneg (hN2T_mv_nn v) h.le; exact le_rfl)))
            (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (hw_nn u) (hw_nn v)) (D.adjMat_nonneg u v))
              (by split_ifs with h; exact div_nonneg (hN2_mv_nn u) h.le; exact le_rfl)))
      · have h0 : D.adjMat u v = 0 := by simp [OrientedDigraph.adjMat, huv]
        simp [h0]
    have hsum1 : ∑ u : Fin n, ∑ v : Fin n,
        w u * w v * D.adjMat u v * (if l_w v > 0 then (N2.transpose.mulVec w v) / l_w v else 0) ≤
        ∑ v : Fin n, w v * (N2.transpose.mulVec w v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ => ?_
      have h1 : ∑ u : Fin n, w u * w v * D.adjMat u v * (if l_w v > 0 then (N2.transpose.mulVec w v) / l_w v else 0) =
          w v * l_w v * (if l_w v > 0 then (N2.transpose.mulVec w v) / l_w v else 0) := by
        dsimp only [l_w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [h1]; by_cases hlv : 0 < l_w v
      · rw [ite_eq_left hlv]; apply le_of_eq; field_simp [hlv.ne']
      · rw [ite_eq_right hlv, mul_zero]
        dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact mul_nonneg (hw_nn v) (Finset.sum_nonneg fun x _ => mul_nonneg (hN2_nn x v) (hw_nn x))
    have hsum2 : ∑ u : Fin n, ∑ v : Fin n,
        w u * w v * D.adjMat u v * (if d_w u > 0 then (N2.mulVec w u) / d_w u else 0) ≤
        ∑ u : Fin n, w u * (N2.mulVec w u) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have h1 : ∑ v : Fin n, w u * w v * D.adjMat u v * (if d_w u > 0 then (N2.mulVec w u) / d_w u else 0) =
          w u * d_w u * (if d_w u > 0 then (N2.mulVec w u) / d_w u else 0) := by
        dsimp only [d_w, Matrix.mulVec, dotProduct]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [h1]; by_cases hdu : 0 < d_w u
      · rw [ite_eq_left hdu]; apply le_of_eq; field_simp [hdu.ne']
      · rw [ite_eq_right hdu, mul_zero]
        dsimp only [Matrix.mulVec, dotProduct]
        exact mul_nonneg (hw_nn u) (Finset.sum_nonneg fun y _ => mul_nonneg (hN2_nn u y) (hw_nn y))
    have hT_eq : ∑ v : Fin n, w v * (N2.transpose.mulVec w v) = ∑ u : Fin n, w u * (N2.mulVec w u) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have htot := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt u v
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    linarith [htot, hsum1, hsum2, hT_eq]
  linarith

/-- **Corollaries of Universal Weighted TT-Free Closure (`V56` Thm 3B-II(b) Cor.):**
    1. Every finite TT-free oriented digraph `D` and EVERY `w ≥ 0` satisfies weighted `M-EQC2` /
       `AllQParabolicEnvelopeHolds D 4 2 w 0`;
    2. Every finite TT-free `QFree(4)` digraph `D` with Eulerian probability vector `w ∈ Δ_n`
       satisfies `∑_i w_i² + 4 wᵀ A w ≤ 1` and `∃ i, 0 < w i ∧ w i + 4 ∑_{j ∈ O(i)} w j ≤ 1`! -/
theorem weighted_ttFree_qfree4_meqc2_and_ch4 {n : ℕ} (D : OrientedDigraph n)
    (htt : ∀ x u v : Fin n, D.adj x u = true → D.adj u v = true → D.adj x v = false) :
    (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → AllQParabolicEnvelopeHolds D 4 2 w 0) ∧
    (¬D.hasDirectedCycleLe 4 → ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) →
      ((∑ i : Fin n, (w i) ^ 2) + 4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) ≤ 1) ∧
      (∃ i : Fin n, 0 < w i ∧ w i + 4 * (∑ j ∈ D.outNbrs i, w j) ≤ 1)) := by
  have hmeqc2 : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → AllQParabolicEnvelopeHolds D 4 2 w 0 := by
    intro w hw_nn
    have hb := weighted_ttFree_minDeg_bound D htt w hw_nn (s := 1) le_rfl
    unfold AllQParabolicEnvelopeHolds
    simp only [zero_pow (by omega : 2 ≠ 0), zero_div, add_zero, one_mul, zero_mul]
    have hLHS : ∑ i : Fin n, w i * ((compNormCoreMat D 4 2).mulVec w) i =
        (∑ u : Fin n, w u * (D.adjMat.mulVec w u)) -
        (∑ u : Fin n, w u * ((kBallMat 2 D - D.adjMat).mulVec w u)) := by
      have hsym : ∀ M : Matrix (Fin n) (Fin n) ℝ,
          ∑ i : Fin n, w i * (M.transpose.mulVec w i) = ∑ i : Fin n, w i * (M.mulVec w i) := fun M => by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h1 : ∀ i : Fin n, ((compNormCoreMat D 4 2).mulVec w) i =
          ((D.adjMat.mulVec w i + D.adjMat.transpose.mulVec w i) -
           ((kBallMat 2 D - D.adjMat).mulVec w i + (kBallMat 2 D - D.adjMat).transpose.mulVec w i)) / 2 := fun i => by
        simp only [Matrix.mulVec, dotProduct, compNormCoreMat, Matrix.smul_apply, smul_eq_mul,
          compSymCoreMat_apply, compBallSymMat_apply, Matrix.transpose_apply, Matrix.sub_apply]
        rw [show (4 : ℕ) - 2 = 2 by omega, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by norm_num; ring
      simp_rw [h1, show ∀ i, w i * ((D.adjMat.mulVec w i + D.adjMat.transpose.mulVec w i -
          ((kBallMat 2 D - D.adjMat).mulVec w i + (kBallMat 2 D - D.adjMat).transpose.mulVec w i)) / 2) =
          (1 / 2 : ℝ) * (w i * D.adjMat.mulVec w i + w i * D.adjMat.transpose.mulVec w i -
            (w i * (kBallMat 2 D - D.adjMat).mulVec w i + w i * (kBallMat 2 D - D.adjMat).transpose.mulVec w i))
          from fun _ => by ring,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym D.adjMat, hsym (kBallMat 2 D - D.adjMat)]
      ring
    have hRHS : ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i| =
        2 * (∑ u : Fin n, w u * (D.adjMat.mulVec w u)) -
        2 * (∑ u : Fin n, w u * min (D.adjMat.mulVec w u) (D.adjMat.transpose.mulVec w u)) := by
      have hpt : ∀ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i| =
          w i * (D.adjMat.mulVec w i) + w i * (D.adjMat.transpose.mulVec w i) -
          2 * (w i * min (D.adjMat.mulVec w i) (D.adjMat.transpose.mulVec w i)) := fun i => by
        have hsub : ((D.adjMat - D.adjMat.transpose).mulVec w) i =
            D.adjMat.mulVec w i - D.adjMat.transpose.mulVec w i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [hsub, abs_mul, abs_of_nonneg (hw_nn i)]
        rcases le_total (D.adjMat.mulVec w i) (D.adjMat.transpose.mulVec w i) with hle | hle
        · rw [abs_of_nonpos (by linarith), min_eq_left hle]; ring
        · rw [abs_of_nonneg (by linarith), min_eq_right hle]; ring
      have hsym : ∑ i : Fin n, w i * (D.adjMat.transpose.mulVec w i) = ∑ i : Fin n, w i * (D.adjMat.mulVec w i) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsym]; ring
    rw [hLHS, hRHS]; norm_num at hb; linarith
  refine ⟨hmeqc2, fun hfree w hw_nn hw_sum heul => ?_⟩
  have hpe0 := hmeqc2 w hw_nn
  unfold AllQParabolicEnvelopeHolds at hpe0
  simp only [zero_pow (by omega : 2 ≠ 0), zero_div, add_zero, one_mul, zero_mul] at hpe0
  have hskew0 : ∀ i : Fin n, ((D.adjMat - D.adjMat.transpose).mulVec w) i = 0 := fun i => by
    have h1 : ((D.adjMat - D.adjMat.transpose).mulVec w) i =
        D.adjMat.mulVec w i - D.adjMat.transpose.mulVec w i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [D.adjMat_mulVec_eq_sum_outNbrs w i, D.adjMat_transpose_mulVec_eq_sum_inNbrs w i, heul i, sub_self]
  have hRHS0 : ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i| = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hskew0 i, mul_zero, abs_zero]
  rw [hRHS0] at hpe0
  -- So `wᵀ (2 A - H_2) w ≤ 0`! Since `D` is `QFree(4)`, `H_2 + H_2ᵀ ≤ J - I`, hence `4 wᵀ A w ≤ 1 - ∑ w_i²`!
  have hquad_le : (∑ i : Fin n, (w i) ^ 2) + 4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) ≤ 1 := by
    have hpair : ∀ i j : Fin n, kBallMat 2 D i j + kBallMat 2 D j i ≤ if i = j then 0 else 1 := fun i j => by
      simp only [kBallMat, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        have hno : D.cumBall 2 i i ≠ true := fun h => by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp h
          exact hfree ⟨t, h1, by omega, i, hw⟩
        simp [hno]
      · simp only [hij, ↓reduceIte]
        by_cases h1 : D.cumBall 2 i j = true
        · have h2 : D.cumBall 2 j i ≠ true := fun h => by
            obtain ⟨t1, a1, a2, hw1⟩ := (D.cumBall_eq_true_iff 2 i j).mp h1
            obtain ⟨t2, b1, b2, hw2⟩ := (D.cumBall_eq_true_iff 2 j i).mp h
            exact hfree ⟨t1 + t2, by omega, by omega, i, D.hasWalk_trans hw1 hw2⟩
          simp [h1, h2]
        · by_cases h2 : D.cumBall 2 j i = true <;> simp [h1, h2]
    have hH2_le : ∑ i : Fin n, ∑ j : Fin n, w i * w j * (kBallMat 2 D i j + kBallMat 2 D j i) ≤
        1 - ∑ i : Fin n, (w i) ^ 2 := by
      calc ∑ i, ∑ j, w i * w j * (kBallMat 2 D i j + kBallMat 2 D j i)
          ≤ ∑ i, ∑ j, w i * w j * (if i = j then (0 : ℝ) else 1) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (hw_nn i) (hw_nn j))
        _ = (∑ i, w i) ^ 2 - ∑ i, (w i) ^ 2 := by
              rw [sq, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hpt : ∀ j : Fin n, w i * w j * (if i = j then (0 : ℝ) else 1) =
                  w i * w j - (if i = j then (w i) ^ 2 else 0) := fun j => by
                split_ifs with h
                · subst h; ring
                · ring
              simp_rw [hpt, Finset.sum_sub_distrib]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = 1 - ∑ i, (w i) ^ 2 := by rw [hw_sum, one_pow]
    have hcore_eq : 2 * (∑ i : Fin n, w i * ((compNormCoreMat D 4 2).mulVec w) i) =
        4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) -
        ∑ i : Fin n, ∑ j : Fin n, w i * w j * (kBallMat 2 D i j + kBallMat 2 D j i) := by
      have h1 : ∀ i j : Fin n, 2 * compNormCoreMat D 4 2 i j =
          2 * (D.adjMat i j + D.adjMat j i) - (kBallMat 2 D i j + kBallMat 2 D j i) := fun i j => by
        simp only [compNormCoreMat, Matrix.smul_apply, smul_eq_mul, compSymCoreMat_apply, compBallSymMat_apply]
        rw [show (4 : ℕ) - 2 = 2 by omega]; norm_num; ring
      have hL : 2 * (∑ i : Fin n, w i * ((compNormCoreMat D 4 2).mulVec w) i) =
          ∑ i : Fin n, ∑ j : Fin n, w i * w j * (2 * compNormCoreMat D 4 2 i j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hL]; simp_rw [h1, mul_sub, Finset.sum_sub_distrib]
      congr 1
      have hsw : ∑ i : Fin n, ∑ j : Fin n, w i * w j * D.adjMat j i =
          ∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hA : ∑ i : Fin n, ∑ j : Fin n, w i * w j * (2 * (D.adjMat i j + D.adjMat j i)) =
          2 * (∑ i, ∑ j, w i * D.adjMat i j * w j) + 2 * (∑ i, ∑ j, w i * w j * D.adjMat j i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hA, hsw]; ring
    linarith
  refine ⟨hquad_le, ?_⟩
  by_contra hall; push Not at hall
  have hsum_gt : 1 < ∑ i : Fin n, w i * (w i + 4 * ∑ j ∈ D.outNbrs i, w j) := by
    have hex_pos : ∃ i0 : Fin n, 0 < w i0 := by
      by_contra h0; push Not at h0
      have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw_nn i)
      linarith
    obtain ⟨i0, hi0⟩ := hex_pos
    have hgt : ∑ i : Fin n, w i * (1 : ℝ) < ∑ i : Fin n, w i * (w i + 4 * ∑ j ∈ D.outNbrs i, w j) :=
      Finset.sum_lt_sum (fun i _ => by
        by_cases hwi : 0 < w i
        · exact mul_le_mul_of_nonneg_left (hall i hwi).le hwi.le
        · have h0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw_nn i); simp [h0])
        ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hall i0 hi0) hi0⟩
    simpa [hw_sum] using hgt
  have hsum_eq : ∑ i : Fin n, w i * (w i + 4 * ∑ j ∈ D.outNbrs i, w j) =
      (∑ i : Fin n, (w i) ^ 2) + 4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← sq]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← D.adjMat_mulVec_eq_sum_outNbrs w i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-! ### Section 2.4 — Complete Closed-Form Arbitrary-Height Unweighted `Band_d(N)` Closure (`V56` Thm 3B-III) -/

/-- Unweighted bandwidth-`d` DAG `Band_d(N)` on `Fin N`: `i → j ↔ i + 1 ≤ j ∧ j ≤ i + d`. -/
def bandDAG (d N : ℕ) : OrientedDigraph N where
  adj := fun i j => decide (i.val + 1 ≤ j.val ∧ j.val ≤ i.val + d)
  irrefl := fun i => by simp
  antisymm := fun i j hij => by
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hij ⊢; omega

/-- Helper: reachability characterization `cumBall t i j = true ↔ 1 ≤ t ∧ i + 1 ≤ j ≤ i + t*d` on `bandDAG d N`. -/
private lemma bandDAG_cumBall_iff (d N : ℕ) (hd : 1 ≤ d) (t : ℕ) (i j : Fin N) :
    (bandDAG d N).cumBall t i j = true ↔ (1 ≤ t ∧ i.val + 1 ≤ j.val ∧ j.val ≤ i.val + t * d) := by
  rw [(bandDAG d N).cumBall_eq_true_iff]
  constructor
  · rintro ⟨m, hm1, hmt, hw⟩
    have hstep : ∀ m' a b, (bandDAG d N).hasWalk m' a b → a.val + m' ≤ b.val ∧ b.val ≤ a.val + m' * d := fun m' => by
      induction m' with
      | zero => intro a b h; change a = b at h; subst h; simp
      | succ m' ih =>
          intro a b ⟨z, haz, hzb⟩
          have h1 : a.val + 1 ≤ z.val ∧ z.val ≤ a.val + d := by simpa [bandDAG] using haz
          have h2 := ih z b hzb
          have hmul : (m' + 1) * d = m' * d + d := by ring
          omega
    have h := hstep m i j hw
    have hle : m * d ≤ t * d := Nat.mul_le_mul_right d hmt
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨ht1, hij1, hij2⟩
    have hgreedy : ∀ (rem : ℕ) (a b : Fin N), 1 ≤ rem → b.val - a.val ≤ rem * d → a.val < b.val →
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ rem ∧ (bandDAG d N).hasWalk m a b := fun rem => by
      induction rem with
      | zero => intro _ _ h; omega
      | succ rem ih =>
          intro a b _ hle hlt
          by_cases h1 : b.val ≤ a.val + d
          · exact ⟨1, le_rfl, by omega, ⟨b, by simp [bandDAG]; omega, rfl⟩⟩
          · have hbN := b.isLt
            let nxt : Fin N := ⟨a.val + d, by omega⟩
            have hadj : (bandDAG d N).adj a nxt = true := by
              simp only [bandDAG, decide_eq_true_eq]
              change a.val + 1 ≤ a.val + d ∧ a.val + d ≤ a.val + d; omega
            have hrem : b.val - nxt.val ≤ rem * d := by
              have hmul : (rem + 1) * d = rem * d + d := by ring
              change b.val - (a.val + d) ≤ rem * d; omega
            have hrem1 : 1 ≤ rem := by
              by_contra h0; have h0' : rem = 0 := by omega
              subst h0'; simp at hrem; change b.val - (a.val + d) = 0 at hrem; omega
            obtain ⟨m', hm1, hmle, hwm⟩ := ih nxt b hrem1 hrem (by change a.val + d < b.val; omega)
            exact ⟨m' + 1, by omega, by omega, ⟨nxt, hadj, hwm⟩⟩
    exact hgreedy t i j ht1 (by omega) (by omega)

/-- Helper: discrete triangle-sum bound `A² / B ≤ 2 * ∑_{i : Fin d} max 0 (A - B * i)`. -/
private lemma bandDAG_tri_sum_aux {d : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A / B ≤ (d : ℝ)) :
    A ^ 2 / B ≤ 2 * ∑ i : Fin d, max 0 (A - B * (i.val : ℝ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => max 0 (A - B * (i : ℝ)))]
  let k : ℕ := Nat.floor (A / B)
  have hk_le_t : (k : ℝ) ≤ A / B := Nat.floor_le (div_nonneg hA.le hB.le)
  have ht_lt_k1 : A / B < (k : ℝ) + 1 := Nat.lt_floor_add_one (A / B)
  have hk_le_d : k ≤ d := by
    have : (k : ℝ) ≤ (d : ℝ) := hk_le_t.trans hAB
    exact_mod_cast this
  have hsum_k : 2 * ∑ i ∈ Finset.range d, max 0 (A - B * (i : ℝ)) ≥
      2 * ∑ i ∈ Finset.range (min (k + 1) d), (A - B * (i : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ i ∈ Finset.range (min (k + 1) d), (A - B * (i : ℝ))
        ≤ ∑ i ∈ Finset.range (min (k + 1) d), max 0 (A - B * (i : ℝ)) :=
            Finset.sum_le_sum fun _ _ => le_max_right _ _
      _ ≤ ∑ i ∈ Finset.range d, max 0 (A - B * (i : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _)) fun _ _ _ => le_max_left _ _
  have harith : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (A - B * (i : ℝ)) =
      (m : ℝ) * (2 * A - B * ((m : ℝ) - 1)) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [harith] at hsum_k
  by_cases hkd : k + 1 ≤ d
  · rw [min_eq_left hkd] at hsum_k
    have h1 : B * ((k : ℝ) + 1) * (2 * A - B * (k : ℝ)) - A ^ 2 =
        (B * ((k : ℝ) + 1) - A) * (A - B * (k : ℝ)) + A * B := by ring
    have hAk : 0 ≤ A - B * (k : ℝ) := by have := (le_div_iff₀ hB).mp hk_le_t; linarith
    have hk1A : 0 ≤ B * ((k : ℝ) + 1) - A := by have := (div_lt_iff₀ hB).mp ht_lt_k1; linarith
    have hnum : A ^ 2 ≤ ((k : ℝ) + 1) * (2 * A - B * (k : ℝ)) * B := by nlinarith [mul_pos hA hB]
    have hdiv : A ^ 2 / B ≤ ((k : ℝ) + 1) * (2 * A - B * (k : ℝ)) := (div_le_iff₀ hB).mpr hnum
    push_cast at hsum_k; linarith
  · have hkeq : k = d := by omega
    have hAdB : A = (d : ℝ) * B := by
      have h1 : (d : ℝ) ≤ A / B := by rw [← hkeq]; exact hk_le_t
      have h2 : A / B = (d : ℝ) := le_antisymm hAB h1
      exact (div_eq_iff hB.ne').mp h2
    rw [min_eq_right (by omega : d ≤ k + 1)] at hsum_k
    have heq : (d : ℝ) * (2 * A - B * ((d : ℝ) - 1)) = A ^ 2 / B + A := by
      rw [hAdB]; field_simp [hB.ne']; ring
    linarith

/-- Helper: cubic sharp-window inequality for odd `q ≥ 5` in `Band_d(N)`. -/
private lemma bandDAG_odd_cubic_aux {q : ℕ} (hq5 : 5 ≤ q) (hodd : q ≠ 6) {θ : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_lt2 : θ < 2) (hθ_lo : 4 * (1 - 4 / (q : ℝ)) ≤ θ ^ 2) :
    ((q : ℝ) - 1) ^ 2 * (4 * ((q : ℝ) - 1) - (q : ℝ) * (2 - θ)) * (2 - θ) ^ 2 ≤
      8 * (2 * ((q : ℝ) - 3) + (2 - θ)) ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set t : ℝ := 2 - θ
  have ht_pos : 0 < t := by linarith
  by_cases hq5_eq : q = 5
  · subst hq5_eq
    have hθ_gt : (89 / 100 : ℝ) ≤ θ := by
      have : (4 / 5 : ℝ) ≤ θ ^ 2 := by norm_num at hθ_lo; linarith
      nlinarith
    have ht_le : t ≤ 111 / 100 := by linarith
    norm_num
    by_cases ht_half : t ≤ 1 / 2
    · nlinarith [sq_nonneg t]
    · push Not at ht_half
      have hfac : 10 * t ^ 3 - 31 * t ^ 2 + 8 * t + 16 =
          (111 / 100 - t) * (31 * (t + 111 / 100) - 10 * (t ^ 2 + (111 / 100) * t + (111 / 100) ^ 2) - 8) +
          36121 / 100000 := by ring
      have hmid : 0 ≤ 31 * (t + 111 / 100) - 10 * (t ^ 2 + (111 / 100) * t + (111 / 100) ^ 2) - 8 := by
        nlinarith [sq_nonneg (t - 111 / 100)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 111 / 100 - t) hmid]
  · have hq7 : 7 ≤ q := by omega
    have hq7R : (7 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq7
    have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have hq3_nn : (0 : ℝ) ≤ (q : ℝ) - 3 := by linarith
    have hθ_ge : (6 / 5 : ℝ) ≤ θ := by
      have h1 : (12 / 7 : ℝ) ≤ 4 * (1 - 4 / (q : ℝ)) := by
        have : 4 / (q : ℝ) ≤ 4 / 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq7R
        linarith
      nlinarith
    have ht_le : t ≤ 5 / (q : ℝ) := by
      have h1 : (q : ℝ) * (4 - θ ^ 2) ≤ 16 := by
        have := mul_le_mul_of_nonneg_left hθ_lo hq_pos.le
        have hL : (q : ℝ) * (4 * (1 - 4 / (q : ℝ))) = 4 * (q : ℝ) - 16 := by field_simp [hq_pos.ne']; ring
        linarith
      have h2 : (q : ℝ) * t * (2 + θ) = (q : ℝ) * (4 - θ ^ 2) := by dsimp [t]; ring
      rw [le_div_iff₀ hq_pos]; nlinarith
    have hqt : (q : ℝ) * t ≤ 5 := by linarith [(le_div_iff₀ hq_pos).mp ht_le]
    have hpoly : 100 * ((q : ℝ) - 1) ^ 3 ≤ 32 * (q : ℝ) ^ 2 * ((q : ℝ) - 3) ^ 2 := by
      set u : ℝ := (q : ℝ) - 7
      have hu : 0 ≤ u := by linarith
      have hq_u : (q : ℝ) = u + 7 := by dsimp [u]; ring
      rw [hq_u]
      have hid : 32 * (u + 7) ^ 2 * (u + 7 - 3) ^ 2 - 100 * (u + 7 - 1) ^ 3 =
          32 * u ^ 4 + 604 * u ^ 3 + 3864 * u ^ 2 + 8912 * u + 3488 := by ring
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
    have hsq_t : (q : ℝ) ^ 2 * t ^ 2 ≤ 25 := by nlinarith [mul_nonneg hq_pos.le ht_pos.le]
    have hmain_q : 4 * ((q : ℝ) - 1) ^ 3 * t ^ 2 ≤ 32 * ((q : ℝ) - 3) ^ 2 := by
      have h1 : 4 * ((q : ℝ) - 1) ^ 3 * ((q : ℝ) ^ 2 * t ^ 2) ≤ 4 * ((q : ℝ) - 1) ^ 3 * 25 :=
        mul_le_mul_of_nonneg_left hsq_t (by positivity)
      have h2 : 4 * ((q : ℝ) - 1) ^ 3 * t ^ 2 * (q : ℝ) ^ 2 ≤ 32 * ((q : ℝ) - 3) ^ 2 * (q : ℝ) ^ 2 := by
        linarith
      exact le_of_mul_le_mul_right h2 (sq_pos_of_pos hq_pos)
    have hident : 8 * (2 * ((q : ℝ) - 3) + t) ^ 2 -
        ((q : ℝ) - 1) ^ 2 * (4 * ((q : ℝ) - 1) - (q : ℝ) * t) * t ^ 2 =
        (32 * ((q : ℝ) - 3) ^ 2 - 4 * ((q : ℝ) - 1) ^ 3 * t ^ 2) +
        ((q : ℝ) * ((q : ℝ) - 1) ^ 2 * t ^ 3 + 8 * t ^ 2 + 32 * ((q : ℝ) - 3) * t) := by ring
    have hextra_nn : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) ^ 2 * t ^ 3 + 8 * t ^ 2 + 32 * ((q : ℝ) - 3) * t := by
      positivity
    linarith

/-- Helper: exact row/column sums of `kBallMat t (bandDAG d N)`. -/
private lemma bandDAG_row_sums (d N : ℕ) (hd : 1 ≤ d) (t : ℕ) (ht : 1 ≤ t) (i : Fin N) :
    (∑ j : Fin N, kBallMat t (bandDAG d N) i j) = (min (t * d) (N - 1 - i.val) : ℕ) ∧
    (∑ j : Fin N, kBallMat t (bandDAG d N) j i) = (min (t * d) i.val : ℕ) := by
  have hband_walk := bandDAG_cumBall_iff d N hd
  constructor
  · have hcard : (Finset.univ.filter fun j : Fin N => (bandDAG d N).cumBall t i j = true).card =
        min (t * d) (N - 1 - i.val) := by
      have hbij : (Finset.univ.filter fun j : Fin N => (bandDAG d N).cumBall t i j = true).card =
          (Finset.Icc (i.val + 1) (min (N - 1) (i.val + t * d))).card :=
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => by
            have h := (hband_walk t i j).mp (Finset.mem_filter.mp hj).2
            exact Finset.mem_Icc.mpr ⟨h.2.1, le_min (by omega) h.2.2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => by
            obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
            have hkN : k < N := by have := le_trans hk2 (min_le_left _ _); omega
            exact ⟨⟨k, hkN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hband_walk t i ⟨k, hkN⟩).mpr ⟨ht, hk1, le_trans hk2 (min_le_right _ _)⟩⟩, rfl⟩)
      rw [hbij, Nat.card_Icc]; omega
    simp only [kBallMat, Matrix.of_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  · have hcard : (Finset.univ.filter fun j : Fin N => (bandDAG d N).cumBall t j i = true).card =
        min (t * d) i.val := by
      by_cases hi0 : i.val = 0
      · have he : Finset.univ.filter (fun j : Fin N => (bandDAG d N).cumBall t j i = true) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
            have := (hband_walk t j i).mp (Finset.mem_filter.mp hj).2; omega
        rw [he, Finset.card_empty, hi0]; simp
      · have hiN := i.isLt
        have hbij : (Finset.univ.filter fun j : Fin N => (bandDAG d N).cumBall t j i = true).card =
            (Finset.Icc (i.val - min (t * d) i.val) (i.val - 1)).card :=
          Finset.card_bij (fun j _ => j.val)
            (fun j hj => by
              have h := (hband_walk t j i).mp (Finset.mem_filter.mp hj).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => by
              obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
              have hkN : k < N := by omega
              exact ⟨⟨k, hkN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hband_walk t ⟨k, hkN⟩ i).mpr ⟨ht, by change k + 1 ≤ i.val; omega,
                  by change i.val ≤ k + t * d; have := min_le_left (t * d) i.val; have := min_le_right (t * d) i.val; omega⟩⟩, rfl⟩)
        rw [hbij, Nat.card_Icc]; omega
    simp only [kBallMat, Matrix.of_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

private lemma bandDAG_sym_phi {q r d N : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : AllQParabolicEnvelopeHolds (bandDAG d N) q r (fun _ => 1) θ) :
    AllQParabolicEnvelopeHolds (bandDAG d N) q r (fun _ => 1) (-θ) := by
  have hband_walk := bandDAG_cumBall_iff d N hd
  have hrev := (allQ_PE_rev_iff (bandDAG d N) (fun _ => 1) (-θ)).mpr (by simpa using hθ)
  let σ : Fin N ≃ Fin N :=
    { toFun := fun i => ⟨N - 1 - i.val, by omega⟩
      invFun := fun i => ⟨N - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  have hadj_σ : ∀ i j : Fin N, (bandDAG d N).rev.adj (σ i) (σ j) = (bandDAG d N).adj i j := fun i j => by
    simp only [OrientedDigraph.rev, bandDAG, σ, Equiv.coe_fn_mk, decide_eq_decide]; omega
  have hball_σ : ∀ t i j, kBallMat t (bandDAG d N).rev (σ i) (σ j) = kBallMat t (bandDAG d N) i j := fun t i j => by
    simp only [kBallMat, Matrix.of_apply]
    have hiff : (bandDAG d N).rev.cumBall t (σ i) (σ j) = true ↔ (bandDAG d N).cumBall t i j = true := by
      rw [(bandDAG d N).rev.cumBall_eq_true_iff, hband_walk]
      constructor
      · rintro ⟨m, h1, h2, hw⟩
        exact (hband_walk t i j).mp ((bandDAG d N).cumBall_eq_true_iff t i j |>.mpr
          ⟨m, h1, h2, by
            have hwalk : ∀ m' a b, (bandDAG d N).rev.hasWalk m' (σ a) (σ b) → (bandDAG d N).hasWalk m' a b := fun m' => by
              induction m' with
              | zero => intro a b h; exact σ.injective h
              | succ m' ih => intro a b ⟨z, haz, hzb⟩; refine ⟨σ.symm z, ?_, ih _ b (by simpa using hzb)⟩
                              have h1 := hadj_σ a (σ.symm z)
                              rw [Equiv.apply_symm_apply] at h1
                              exact h1.symm.trans haz
            exact hwalk m i j hw⟩)
      · rintro ⟨ht1, h1, h2⟩
        obtain ⟨m, hm1, hmt, hw⟩ := ((bandDAG d N).cumBall_eq_true_iff t i j).mp ((hband_walk t i j).mpr ⟨ht1, h1, h2⟩)
        refine ⟨m, hm1, hmt, ?_⟩
        have hwalk : ∀ m' a b, (bandDAG d N).hasWalk m' a b → (bandDAG d N).rev.hasWalk m' (σ a) (σ b) := fun m' => by
          induction m' with
          | zero => intro a b h; change a = b at h; subst h; rfl
          | succ m' ih => intro a b ⟨z, haz, hzb⟩; exact ⟨σ z, (hadj_σ a z).trans haz, ih z b hzb⟩
        exact hwalk m i j hw
    by_cases h : (bandDAG d N).cumBall t i j = true <;> simp [h, hiff]
  have hcore_σ : ∀ i j, compNormCoreMat (bandDAG d N).rev q r (σ i) (σ j) =
      compNormCoreMat (bandDAG d N) q r i j := fun i j => by
    simp only [compNormCoreMat, Matrix.smul_apply, smul_eq_mul, compSymCoreMat_apply, compBallSymMat_apply,
      hball_σ r i j, hball_σ r j i, hball_σ (q - r) i j, hball_σ (q - r) j i]
    have ha1 : (bandDAG d N).rev.adjMat (σ i) (σ j) = (bandDAG d N).adjMat i j := by
      simp [OrientedDigraph.adjMat, hadj_σ]
    have ha2 : (bandDAG d N).rev.adjMat (σ j) (σ i) = (bandDAG d N).adjMat j i := by
      simp [OrientedDigraph.adjMat, hadj_σ]
    rw [ha1, ha2]
  have hmv_core : ∀ i, ((compNormCoreMat (bandDAG d N).rev q r).mulVec (fun _ => 1)) (σ i) =
      ((compNormCoreMat (bandDAG d N) q r).mulVec (fun _ => 1)) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    rw [← Equiv.sum_comp σ]; exact Finset.sum_congr rfl fun j _ => hcore_σ i j
  have hmv_skew : ∀ i, (((bandDAG d N).rev.adjMat - (bandDAG d N).rev.adjMat.transpose).mulVec (fun _ => 1)) (σ i) =
      (((bandDAG d N).adjMat - (bandDAG d N).adjMat.transpose).mulVec (fun _ => 1)) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, mul_one]
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun j _ => by
      have ha1 : (bandDAG d N).rev.adjMat (σ i) (σ j) = (bandDAG d N).adjMat i j := by
        simp [OrientedDigraph.adjMat, hadj_σ]
      have ha2 : (bandDAG d N).rev.adjMat (σ j) (σ i) = (bandDAG d N).adjMat j i := by
        simp [OrientedDigraph.adjMat, hadj_σ]
      rw [ha1, ha2]
  unfold AllQParabolicEnvelopeHolds at hrev ⊢
  rw [← Equiv.sum_comp σ (fun x => (1 : ℝ) * ((compNormCoreMat (bandDAG d N).rev q r).mulVec (fun _ => 1)) x),
    ← Equiv.sum_comp σ (fun x => |(1 : ℝ) * (((bandDAG d N).rev.adjMat - (bandDAG d N).rev.adjMat.transpose).mulVec (fun _ => 1)) x +
      (-θ) * ((1 : ℝ) * ((compNormCoreMat (bandDAG d N).rev q r).mulVec (fun _ => 1)) x)|)] at hrev
  simpa [hmv_core, hmv_skew] using hrev

private lemma bandDAG_core_bound {q d N : ℕ} (hq : 4 ≤ q) (hd : 1 ≤ d)
    (hN_ge : (q / 2) * d + 2 ≤ N) {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt2 : θ < 2)
    (hθ_lo : 4 * (1 - 4 / (q : ℝ)) ≤ θ ^ 2) :
    let r := q / 2
    let gR := fun x : ℕ => (q : ℝ) * (min d x : ℕ) - (min (r * d) x : ℕ) - (min ((q - r) * d) x : ℕ)
    let b_v := fun i : Fin N => (gR i.val + gR (N - 1 - i.val)) / (2 * ((q : ℝ) - 2))
    let h_max := (((r : ℝ) ^ 2 + ((q - r : ℕ) : ℝ) ^ 2 - (q : ℝ)) / (2 * ((q : ℝ) - 2))) * (d : ℝ) ^ 2
    (1 - θ / 2) ^ 2 * h_max ≤
      2 * ∑ i : Fin d, max 0 ((d : ℝ) - (i.val : ℝ) - θ * b_v ⟨i.val, by have := i.isLt; have h2 : 2 ≤ q / 2 := (by omega); nlinarith⟩) := by
  intro r gR b_v h_max
  have hN_r : r * d + 2 ≤ N := hN_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h2d_lt_N : 2 * d + 1 < N := by
    have hr2 : 2 ≤ r := by omega
    nlinarith
  by_cases heven : q = 2 * r
  · have hb_le : ∀ i : Fin d, b_v ⟨i.val, by omega⟩ ≤ (i.val : ℝ) := fun i => by
      have hid : i.val < d := i.isLt
      have hr2 : 2 ≤ r := by omega
      have hqr2 : 2 ≤ q - r := by omega
      have hg1 : gR i.val = ((q : ℝ) - 2) * (i.val : ℝ) := by
        dsimp only [gR]
        rw [min_eq_right hid.le, min_eq_right (by nlinarith : i.val ≤ r * d),
          min_eq_right (by nlinarith : i.val ≤ (q - r) * d)]; ring
      have hg2 : gR (N - 1 - i.val) ≤ 2 * (i.val : ℝ) := by
        set x := N - 1 - i.val
        have hqr_eq : q - r = r := by omega
        dsimp only [gR]; rw [hqr_eq]
        have hxd : d ≤ x := by omega
        rw [min_eq_left hxd]
        by_cases hxr : x ≤ r * d
        · rw [min_eq_right hxr]
          have hqR : (q : ℝ) = 2 * (r : ℝ) := by exact_mod_cast heven
          have hx_ge : (r : ℝ) * (d : ℝ) - (i.val : ℝ) ≤ (x : ℝ) := by
            have : r * d ≤ x + i.val := by omega
            have hR : ((r * d : ℕ) : ℝ) ≤ ((x + i.val : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at hR; linarith
          rw [hqR]; linarith
        · rw [min_eq_left (by omega : r * d ≤ x)]
          have hqR : (q : ℝ) = 2 * (r : ℝ) := by exact_mod_cast heven
          push_cast; rw [hqR]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
      dsimp only [b_v]; rw [hg1]
      have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ((q : ℝ) - 2))]
      nlinarith
    have htri := bandDAG_tri_sum_aux (d := d) hd_pos (by linarith : (0 : ℝ) < 1 + θ) (by
      rw [div_le_iff₀ (by linarith)]; nlinarith)
    have hmono : ∑ i : Fin d, max 0 ((d : ℝ) - (1 + θ) * (i.val : ℝ)) ≤
        ∑ i : Fin d, max 0 ((d : ℝ) - (i.val : ℝ) - θ * b_v ⟨i.val, by omega⟩) :=
      Finset.sum_le_sum fun i _ => max_le_max_left 0 (by nlinarith [hb_le i])
    have hhmax_eq : h_max = ((q : ℝ) / 4) * (d : ℝ) ^ 2 := by
      dsimp only [h_max]
      have hqr : ((q - r : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (show q - r = r by omega)
      have hqR : (q : ℝ) = 2 * (r : ℝ) := by exact_mod_cast heven
      have hr1 : (r : ℝ) - 1 ≠ 0 := by
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
        linarith
      rw [hqr, hqR]; field_simp; ring
    rw [hhmax_eq]
    have halg : (1 - θ / 2) ^ 2 * ((q : ℝ) / 4) * (1 + θ) ≤ 1 := by
      have h1 : (q : ℝ) * (4 - θ ^ 2) ≤ 16 := by
        have := mul_le_mul_of_nonneg_left hθ_lo hq_pos.le
        have hL : (q : ℝ) * (4 * (1 - 4 / (q : ℝ))) = 4 * (q : ℝ) - 16 := by field_simp [hq_pos.ne']; ring
        linarith
      have h2 : (2 - θ) * (1 + θ) ≤ 2 + θ := by
        have : 2 + θ - (2 - θ) * (1 + θ) = θ ^ 2 := by ring
        linarith [sq_nonneg θ]
      have h3 : (1 - θ / 2) ^ 2 * ((q : ℝ) / 4) * (1 + θ) * (2 + θ) =
          ((q : ℝ) * (4 - θ ^ 2)) * ((2 - θ) * (1 + θ)) / 16 := by ring
      have h4 : (1 - θ / 2) ^ 2 * ((q : ℝ) / 4) * (1 + θ) * (2 + θ) ≤ 2 + θ := by
        rw [h3]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
        have hnn2 : 0 ≤ (2 - θ) * (1 + θ) := mul_nonneg (by linarith) (by linarith)
        have hprod := mul_le_mul h1 h2 hnn2 (by norm_num : (0 : ℝ) ≤ 16)
        linarith [hprod]
      have h2p : 0 < 2 + θ := by linarith
      exact le_of_mul_le_mul_right (by simpa [one_mul] using h4) h2p
    have hdiv : (1 - θ / 2) ^ 2 * ((q : ℝ) / 4) * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 / (1 + θ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + θ)]
      calc (1 - θ / 2) ^ 2 * ((q : ℝ) / 4) * (d : ℝ) ^ 2 * (1 + θ)
          = ((1 - θ / 2) ^ 2 * ((q : ℝ) / 4) * (1 + θ)) * (d : ℝ) ^ 2 := by ring
        _ ≤ 1 * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right halg (sq_nonneg (d : ℝ))
        _ = (d : ℝ) ^ 2 := one_mul _
    linarith [hdiv, htri, hmono]
  · have hq_odd : q = 2 * r + 1 := by omega
    have hq5 : 5 ≤ q := by omega
    have hq5R : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    have hb_le : ∀ i : Fin d, b_v ⟨i.val, by omega⟩ ≤ ((d : ℝ) + (q : ℝ) * (i.val : ℝ)) / (2 * ((q : ℝ) - 2)) := by
      intro i
      have hid : i.val < d := i.isLt
      have hr2 : 2 ≤ r := by omega
      have hqr2 : 2 ≤ q - r := by omega
      have hg1 : gR i.val = ((q : ℝ) - 2) * (i.val : ℝ) := by
        dsimp only [gR]
        rw [min_eq_right hid.le, min_eq_right (by nlinarith : i.val ≤ r * d),
          min_eq_right (by nlinarith : i.val ≤ (q - r) * d)]; ring
      have hg2 : gR (N - 1 - i.val) ≤ (d : ℝ) + 2 * (i.val : ℝ) := by
        set x := N - 1 - i.val
        have hxd : d ≤ x := by omega
        have hqR : (q : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hq_odd
        have hqr_eq : ((q - r : ℕ) : ℝ) = (r : ℝ) + 1 := by exact_mod_cast (show q - r = r + 1 by omega)
        have hx_ge : (r : ℝ) * (d : ℝ) - (i.val : ℝ) ≤ (x : ℝ) := by
          have : r * d ≤ x + i.val := by omega
          have hR : ((r * d : ℕ) : ℝ) ≤ ((x + i.val : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hR; linarith
        dsimp only [gR]; rw [min_eq_left hxd]
        by_cases hxr : x ≤ r * d
        · rw [min_eq_right hxr, min_eq_right (le_trans hxr (Nat.mul_le_mul_right d (by omega))), hqR]; linarith
        · by_cases hxqr : x ≤ (q - r) * d
          · rw [min_eq_left (by omega : r * d ≤ x), min_eq_right hxqr]; push_cast; rw [hqR]; linarith
          · rw [min_eq_left (by omega : r * d ≤ x), min_eq_left (by omega : (q - r) * d ≤ x)]
            push_cast; rw [hqr_eq, hqR]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
      dsimp only [b_v]; rw [hg1]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    let A : ℝ := (d : ℝ) * (1 - θ / (2 * ((q : ℝ) - 2)))
    let B : ℝ := 1 + (q : ℝ) * θ / (2 * ((q : ℝ) - 2))
    have hA_pos : 0 < A := mul_pos hd_pos (by
      rw [sub_pos, div_lt_one (by linarith)]; linarith)
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hAB_le : A / B ≤ (d : ℝ) := by
      rw [div_le_iff₀ hB_pos]; dsimp [A, B]
      have h1 : 0 ≤ θ / (2 * ((q : ℝ) - 2)) := by positivity
      have h2 : 0 ≤ (q : ℝ) * θ / (2 * ((q : ℝ) - 2)) := by positivity
      nlinarith
    have htri := bandDAG_tri_sum_aux (d := d) hA_pos hB_pos hAB_le
    have hmono : ∑ i : Fin d, max 0 (A - B * (i.val : ℝ)) ≤
        ∑ i : Fin d, max 0 ((d : ℝ) - (i.val : ℝ) - θ * b_v ⟨i.val, by omega⟩) :=
      Finset.sum_le_sum fun i _ => max_le_max_left 0 (by
        have hbi := hb_le i
        have h1 : θ * b_v ⟨i.val, by omega⟩ ≤ θ * (((d : ℝ) + (q : ℝ) * (i.val : ℝ)) / (2 * ((q : ℝ) - 2))) :=
          mul_le_mul_of_nonneg_left hbi hθ_nn
        have heq : (d : ℝ) * (1 - θ / (2 * ((q : ℝ) - 2))) - (1 + (q : ℝ) * θ / (2 * ((q : ℝ) - 2))) * (i.val : ℝ) =
            (d : ℝ) - (i.val : ℝ) - θ * (((d : ℝ) + (q : ℝ) * (i.val : ℝ)) / (2 * ((q : ℝ) - 2))) := by ring
        dsimp only [A, B]; linarith)
    have hhmax_eq : h_max = (((q : ℝ) - 1) ^ 2 / (4 * ((q : ℝ) - 2))) * (d : ℝ) ^ 2 := by
      dsimp only [h_max]
      have hqr : ((q - r : ℕ) : ℝ) = (r : ℝ) + 1 := by exact_mod_cast (show q - r = r + 1 by omega)
      have hqR : (q : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hq_odd
      rw [hqr, hqR]; field_simp [(show 2 * (r : ℝ) + 1 - 2 ≠ 0 by linarith)]; ring
    rw [hhmax_eq]
    have hcubic := bandDAG_odd_cubic_aux hq5 (by omega) hθ_nn hθ_lt2 hθ_lo
    have hAB_ge : (1 - θ / 2) ^ 2 * (((q : ℝ) - 1) ^ 2 / (4 * ((q : ℝ) - 2))) * (d : ℝ) ^ 2 ≤ A ^ 2 / B := by
      rw [le_div_iff₀ hB_pos]
      have hLHS_eq : (1 - θ / 2) ^ 2 * (((q : ℝ) - 1) ^ 2 / (4 * ((q : ℝ) - 2))) * (d : ℝ) ^ 2 * B =
          (((q : ℝ) - 1) ^ 2 * (4 * ((q : ℝ) - 1) - (q : ℝ) * (2 - θ)) * (2 - θ) ^ 2) *
            ((d : ℝ) ^ 2 / (32 * ((q : ℝ) - 2) ^ 2)) := by
        dsimp only [B]; field_simp [hq2_pos.ne']; ring
      have hRHS_eq : A ^ 2 = (8 * (2 * ((q : ℝ) - 3) + (2 - θ)) ^ 2) * ((d : ℝ) ^ 2 / (32 * ((q : ℝ) - 2) ^ 2)) := by
        dsimp only [A]; field_simp [hq2_pos.ne']; ring
      rw [hLHS_eq, hRHS_eq]
      exact mul_le_mul_of_nonneg_right hcubic (by positivity)
    linarith [hAB_ge, htri, hmono]

/-- **Complete Closed-Form Arbitrary-Height Unweighted `Band_d(N)` Sharp-Window Closure (`V56` Thm 3B-III):**
    For EVERY `q ≥ 4`, EVERY bandwidth `d ≥ 1`, EVERY arbitrary height `N ≥ 1`, and EVERY `φ` in
    the sharp window `4(1 - 4/q) ≤ φ² ≤ 4`, unweighted `Band_d(N)` satisfies
    `AllQParabolicEnvelopeHolds (bandDAG d N) q (q / 2) (fun _ => 1) φ`! -/
theorem unweighted_bandDAG_sharpWindow_PE_allQ {q d N : ℕ} (hq : 4 ≤ q) (hd : 1 ≤ d) (_hN : 1 ≤ N)
    {phi : ℝ} (hlo : 4 * (1 - 4 / (q : ℝ)) ≤ phi ^ 2) (hhi : phi ^ 2 ≤ 4) :
    AllQParabolicEnvelopeHolds (bandDAG d N) q (q / 2) (fun _ => 1) phi := by
  set r := q / 2
  have hband_walk := bandDAG_cumBall_iff d N hd
  -- Case 1: `N ≤ r * d + 1` → `H_r = TC`, closed unconditionally by `P54` (`allQ_PE_hrSaturated_dags_sharpWindow`)!
  by_cases hsmall : N ≤ r * d + 1
  · have hacyc : (bandDAG d N).IsAcyclic := fun t ht1 u hw => by
      have hstep : ∀ m' a b, (bandDAG d N).hasWalk m' a b → a.val + m' ≤ b.val := fun m' => by
        induction m' with
        | zero => intro a b h; change a = b at h; subst h; omega
        | succ m' ih => intro a b ⟨z, haz, hzb⟩; have h1 : a.val + 1 ≤ z.val ∧ z.val ≤ a.val + d := by simpa [bandDAG] using haz
                        have := ih z b hzb; omega
      have := hstep t u u hw; omega
    have hsat : ∀ u v : Fin N, (∃ t : ℕ, 1 ≤ t ∧ (bandDAG d N).hasWalk t u v) → (bandDAG d N).cumBall r u v = true := by
      rintro u v ⟨t, ht1, hw⟩
      have hstep : ∀ m' a b, (bandDAG d N).hasWalk m' a b → a.val + m' ≤ b.val := fun m' => by
        induction m' with
        | zero => intro a b h; change a = b at h; subst h; omega
        | succ m' ih => intro a b ⟨z, haz, hzb⟩; have h1 : a.val + 1 ≤ z.val ∧ z.val ≤ a.val + d := by simpa [bandDAG] using haz
                        have := ih z b hzb; omega
      have h1 := hstep t u v hw
      exact (hband_walk r u v).mpr ⟨by omega, by omega, by have := v.isLt; omega⟩
    exact allQ_PE_hrSaturated_dags_sharpWindow hq (by omega) le_rfl (bandDAG d N) hacyc hsat
      (fun _ => 1) (fun _ => zero_le_one) hlo hhi
  · -- Case 2: `N ≥ r * d + 2`!
    push Not at hsmall
    have hN_ge : r * d + 2 ≤ N := hsmall
    have h2d_lt_N : 2 * d + 1 < N := by
      have hr2 : 2 ≤ r := by omega
      nlinarith
    suffices hnonneg : ∀ θ : ℝ, 0 ≤ θ → θ < 2 → 4 * (1 - 4 / (q : ℝ)) ≤ θ ^ 2 →
        AllQParabolicEnvelopeHolds (bandDAG d N) q r (fun _ => 1) θ by
      by_cases h2 : phi = 2 ∨ phi = -2
      · exact allQ_parabolic_endpoints_unconditional (bandDAG d N) (fun _ => 1) h2
      · push Not at h2
        have habs_lt2 : |phi| < 2 := abs_lt.mpr ⟨lt_of_le_of_ne (by nlinarith) (Ne.symm h2.2), lt_of_le_of_ne (by nlinarith) h2.1⟩
        rcases le_total 0 phi with hnn | hnp
        · exact hnonneg phi hnn (abs_lt.mp habs_lt2).2 hlo
        · simpa using bandDAG_sym_phi hd (hnonneg (-phi) (by linarith) (by linarith [(abs_lt.mp habs_lt2).1]) (by simpa [neg_sq] using hlo))
    intro θ hθ_nn hθ_lt2 hθ_lo
    have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    -- Compute exact `a_i` and `b_i` via `g(x) := q * min(d, x) - min(r * d, x) - min((q - r) * d, x)`!
    let gNat (x : ℕ) : ℕ := q * min d x - (min (r * d) x + min ((q - r) * d) x)
    have hg_exact : ∀ x : ℕ, (min (r * d) x + min ((q - r) * d) x) ≤ q * min d x := fun x => by
      have hqr : r + (q - r) = q := by omega
      by_cases hxd : x ≤ d
      · have h1 : min d x = x := min_eq_right hxd
        have h2 : min (r * d) x ≤ x := min_le_right _ _
        have h3 : min ((q - r) * d) x ≤ x := min_le_right _ _
        rw [h1]; nlinarith
      · have h1 : min d x = d := min_eq_left (by omega)
        have h2 : min (r * d) x ≤ r * d := min_le_left _ _
        have h3 : min ((q - r) * d) x ≤ (q - r) * d := min_le_left _ _
        rw [h1]; have : r * d + (q - r) * d = q * d := by rw [← Nat.add_mul, hqr]
        omega
    let gR (x : ℕ) : ℝ := (q : ℝ) * (min d x : ℕ) - (min (r * d) x : ℕ) - (min ((q - r) * d) x : ℕ)
    have hgR_nn : ∀ x : ℕ, 0 ≤ gR x := fun x => by
      have h := hg_exact x
      have hR : ((min (r * d) x : ℕ) : ℝ) + ((min ((q - r) * d) x : ℕ) : ℝ) ≤ (q : ℝ) * ((min d x : ℕ) : ℝ) := by
        exact_mod_cast h
      dsimp only [gR]; linarith
    have hrow_ball := bandDAG_row_sums d N hd
    have hrow_adj : ∀ i : Fin N,
        (∑ j : Fin N, (bandDAG d N).adjMat i j) = (min d (N - 1 - i.val) : ℕ) ∧
        (∑ j : Fin N, (bandDAG d N).adjMat j i) = (min d i.val : ℕ) := fun i => by
      have hk1 : kBallMat 1 (bandDAG d N) = (bandDAG d N).adjMat := by
        ext a b; simp only [kBallMat, OrientedDigraph.adjMat, Matrix.of_apply]
        have hiff : (bandDAG d N).cumBall 1 a b = true ↔ (bandDAG d N).adj a b = true := by
          rw [hband_walk 1 a b]; simp [bandDAG]
        by_cases h : (bandDAG d N).adj a b = true <;> simp [h, hiff]
      simpa [hk1] using hrow_ball 1 le_rfl i
    -- Exact `a_i` and `b_i` at every vertex `i : Fin N`!
    let a_v (i : Fin N) : ℝ := ((min d (N - 1 - i.val) : ℕ) : ℝ) - ((min d i.val : ℕ) : ℝ)
    let b_v (i : Fin N) : ℝ := (gR i.val + gR (N - 1 - i.val)) / (2 * ((q : ℝ) - 2))
    have ha_eq : ∀ i : Fin N, ((bandDAG d N).adjMat - (bandDAG d N).adjMat.transpose).mulVec (fun _ => 1) i = a_v i := fun i => by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, mul_one, Finset.sum_sub_distrib,
        (hrow_adj i).1, (hrow_adj i).2, a_v]
    have hb_eq : ∀ i : Fin N, (compNormCoreMat (bandDAG d N) q r).mulVec (fun _ => 1) i = b_v i := fun i => by
      simp only [Matrix.mulVec, dotProduct, mul_one, compNormCoreMat, Matrix.smul_apply, smul_eq_mul,
        compSymCoreMat_apply, compBallSymMat_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        (hrow_adj i).1, (hrow_adj i).2, (hrow_ball r (by omega) i).1, (hrow_ball r (by omega) i).2,
        (hrow_ball (q - r) (by omega) i).1, (hrow_ball (q - r) (by omega) i).2]
      dsimp only [b_v, gR]; field_simp [hq2_pos.ne']; ring
    have hb_nn : ∀ i : Fin N, 0 ≤ b_v i := fun i => div_nonneg (add_nonneg (hgR_nn _) (hgR_nn _)) (by linarith)
    -- Bound total energy `h̃ = ∑ b_v ≤ h_max := (r^2 + (q-r)^2 - q) / (2*(q-2)) * d^2`!
    let h_max : ℝ := (((r : ℝ) ^ 2 + ((q - r : ℕ) : ℝ) ^ 2 - (q : ℝ)) / (2 * ((q : ℝ) - 2))) * (d : ℝ) ^ 2
    have hh_le : ∑ i : Fin N, b_v i ≤ h_max := by
      have hsym_g : ∑ i : Fin N, gR (N - 1 - i.val) = ∑ i : Fin N, gR i.val := by
        let σ : Fin N ≃ Fin N := ⟨fun i => ⟨N - 1 - i.val, by omega⟩, fun i => ⟨N - 1 - i.val, by omega⟩,
          fun i => Fin.ext (by dsimp; omega), fun i => Fin.ext (by dsimp; omega)⟩
        exact Equiv.sum_comp σ (fun i => gR i.val)
      have htot_g : ∑ i : Fin N, b_v i = (∑ x ∈ Finset.range N, gR x) / ((q : ℝ) - 2) := by
        dsimp only [b_v]
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsym_g, ← two_mul,
          Fin.sum_univ_eq_sum_range gR N]; field_simp [hq2_pos.ne']
      have hgR_zero : ∀ x : ℕ, (q - r) * d ≤ x → gR x = 0 := fun x hx => by
        dsimp only [gR]
        have hqr_ge1 : 1 ≤ q - r := by omega
        have hr_le : r ≤ q - r := by omega
        have h1 : min d x = d := min_eq_left (by nlinarith)
        have h2 : min (r * d) x = r * d := min_eq_left (by nlinarith)
        have h3 : min ((q - r) * d) x = (q - r) * d := min_eq_left hx
        rw [h1, h2, h3]; push_cast [Nat.cast_sub (show r ≤ q by omega)]; ring
      have hsum_le_full : ∑ x ∈ Finset.range N, gR x ≤ ∑ x ∈ Finset.range ((q - r) * d), gR x := by
        by_cases hlt : N ≤ (q - r) * d
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) fun x _ _ => hgR_nn x
        · rw [← Finset.sum_subset (Finset.range_mono (by omega : (q - r) * d ≤ N))
            (fun x _ hx => hgR_zero x (by simp only [Finset.mem_range] at hx; omega))]
      have hsum_min : ∀ a K : ℕ, a ≤ K →
          2 * (∑ x ∈ Finset.range K, ((min a x : ℕ) : ℝ)) = 2 * (a : ℝ) * (K : ℝ) - (a : ℝ) * ((a : ℝ) + 1) := by
        intro a K haK
        have hsplit : ∑ x ∈ Finset.range K, ((min a x : ℕ) : ℝ) =
            (∑ x ∈ Finset.range a, (x : ℝ)) + (∑ _x ∈ Finset.Ico a K, (a : ℝ)) := by
          have hun : Finset.range a ∪ Finset.Ico a K = Finset.range K := by
            ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          have hd' : Disjoint (Finset.range a) (Finset.Ico a K) :=
            Finset.disjoint_left.mpr fun x h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
          rw [← hun, Finset.sum_union hd']
          congr 1
          · exact Finset.sum_congr rfl fun x hx => by rw [min_eq_right (Finset.mem_range.mp hx).le]
          · exact Finset.sum_congr rfl fun x hx => by rw [min_eq_left (Finset.mem_Ico.mp hx).1]
        have htri : 2 * (∑ x ∈ Finset.range a, (x : ℝ)) = (a : ℝ) * ((a : ℝ) - 1) := by
          clear haK hsplit
          induction a with
          | zero => simp
          | succ a ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
        rw [hsplit, mul_add, htri, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub haK]; ring
      have hfull_eq : ∑ x ∈ Finset.range ((q - r) * d), gR x =
          (((r : ℝ) ^ 2 + ((q - r : ℕ) : ℝ) ^ 2 - (q : ℝ)) / 2) * (d : ℝ) ^ 2 := by
        dsimp only [gR]
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hqr_ge1 : 1 ≤ q - r := by omega
        have h1 := hsum_min d ((q - r) * d) (by nlinarith)
        have h2 := hsum_min (r * d) ((q - r) * d) (Nat.mul_le_mul_right d (by omega))
        have h3 := hsum_min ((q - r) * d) ((q - r) * d) le_rfl
        have hqr : (r : ℝ) + ((q - r : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast (show r + (q - r) = q by omega)
        push_cast at h1 h2 h3 ⊢
        linear_combination ((q : ℝ) / 2) * h1 - (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h3 +
          ((d : ℝ) / 2 - (d : ℝ) * (((q - r : ℕ) : ℝ) * (d : ℝ))) * hqr
      rw [htot_g]
      calc (∑ x ∈ Finset.range N, gR x) / ((q : ℝ) - 2)
          ≤ (∑ x ∈ Finset.range ((q - r) * d), gR x) / ((q : ℝ) - 2) := div_le_div_of_nonneg_right hsum_le_full hq2_pos.le
        _ = h_max := by rw [hfull_eq]; dsimp only [h_max]; rw [mul_div_right_comm, div_div, mul_comm 2]
    -- Reduce `AllQParabolicEnvelopeHolds` to `2 * ∑_{i : Fin d} max 0 (d - i - θ * b_v i) ≥ (1 - θ / 2)² * h_max`!
    have hL1_ge : θ * (∑ i : Fin N, b_v i) + 2 * (∑ i : Fin d, max 0 ((d : ℝ) - (i.val : ℝ) - θ * b_v ⟨i.val, by omega⟩)) ≤
        ∑ i : Fin N, |a_v i + θ * b_v i| := by
      let Left : Finset (Fin N) := Finset.univ.filter fun i => i.val < d
      let Right : Finset (Fin N) := Finset.univ.filter fun i => N - d ≤ i.val
      let Mid : Finset (Fin N) := Finset.univ.filter fun i => d ≤ i.val ∧ i.val < N - d
      have hdLR : Disjoint Left Right := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
      have hdLM : Disjoint (Left ∪ Right) Mid := Finset.disjoint_left.mpr fun i h1 h2 => by
        have hm := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hL | hR
        · have := (Finset.mem_filter.mp hL).2; omega
        · have := (Finset.mem_filter.mp hR).2; omega
      have hun : Left ∪ Right ∪ Mid = Finset.univ := by
        ext i; simp only [Left, Right, Mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have hsplit_sum : ∀ f : Fin N → ℝ, ∑ i : Fin N, f i = (∑ i ∈ Left, f i) + (∑ i ∈ Right, f i) + (∑ i ∈ Mid, f i) := fun f => by
        rw [← hun, Finset.sum_union hdLM, Finset.sum_union hdLR]
      have hRight_eq : ∀ f : Fin N → ℝ, ∑ i ∈ Right, f i = ∑ i ∈ Left, f ⟨N - 1 - i.val, by omega⟩ := fun f =>
        (Finset.sum_bij (fun i _ => (⟨N - 1 - i.val, by omega⟩ : Fin N))
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; change N - d ≤ N - 1 - i.val; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; change N - 1 - a.val = N - 1 - b.val at this; omega))
          (fun j hj => ⟨⟨N - 1 - j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; change N - 1 - j.val < d; omega⟩,
            Fin.ext (by change N - 1 - (N - 1 - j.val) = j.val; omega)⟩)
          (fun _ _ => rfl)).symm
      rw [hsplit_sum (fun i => |a_v i + θ * b_v i|), hsplit_sum b_v,
        hRight_eq (fun i => |a_v i + θ * b_v i|), hRight_eq b_v]
      have hMid_eq : ∑ i ∈ Mid, |a_v i + θ * b_v i| = θ * ∑ i ∈ Mid, b_v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        have hm := (Finset.mem_filter.mp hi).2
        have ha0 : a_v i = 0 := by
          dsimp only [a_v]; rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]
        rw [ha0, zero_add, abs_of_nonneg (mul_nonneg hθ_nn (hb_nn i))]
      have hLR_eq : (∑ i ∈ Left, |a_v i + θ * b_v i|) + (∑ i ∈ Left, |a_v ⟨N - 1 - i.val, by omega⟩ + θ * b_v ⟨N - 1 - i.val, by omega⟩|) =
          θ * ((∑ i ∈ Left, b_v i) + (∑ i ∈ Left, b_v ⟨N - 1 - i.val, by omega⟩)) +
          2 * ∑ i ∈ Left, max 0 ((d : ℝ) - (i.val : ℝ) - θ * b_v i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i.val < d := (Finset.mem_filter.mp hi).2
        have hai : a_v i = (d : ℝ) - (i.val : ℝ) := by
          dsimp only [a_v]; rw [min_eq_left (by omega), min_eq_right hid.le]
        have har : a_v ⟨N - 1 - i.val, by omega⟩ = -((d : ℝ) - (i.val : ℝ)) := by
          dsimp only [a_v]; rw [show N - 1 - (N - 1 - i.val) = i.val by omega, min_eq_right hid.le, min_eq_left (by omega)]; ring
        have hbr : b_v ⟨N - 1 - i.val, by omega⟩ = b_v i := by
          dsimp only [b_v]; rw [show N - 1 - (N - 1 - i.val) = i.val by omega]; ring
        rw [hai, har, hbr]
        have hpos : 0 ≤ (d : ℝ) - (i.val : ℝ) + θ * b_v i := by
          have : (i.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast hid.le
          linarith [mul_nonneg hθ_nn (hb_nn i)]
        rw [abs_of_nonneg hpos]
        rcases le_total ((d : ℝ) - (i.val : ℝ)) (θ * b_v i) with hle | hle
        · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
      have hLeft_range : ∑ i ∈ Left, max 0 ((d : ℝ) - (i.val : ℝ) - θ * b_v i) =
          ∑ i : Fin d, max 0 ((d : ℝ) - (i.val : ℝ) - θ * b_v ⟨i.val, by omega⟩) :=
        Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      exact le_of_eq (by rw [hMid_eq, hLR_eq, hLeft_range]; ring)
    have hcore_goal : (1 - θ / 2) ^ 2 * h_max ≤
        2 * ∑ i : Fin d, max 0 ((d : ℝ) - (i.val : ℝ) - θ * b_v ⟨i.val, by omega⟩) :=
      bandDAG_core_bound hq hd hN_ge hθ_nn hθ_lt2 hθ_lo
    -- Assemble `AllQParabolicEnvelopeHolds`!
    unfold AllQParabolicEnvelopeHolds
    simp only [one_mul, ha_eq, hb_eq]
    have h1 : (1 + θ ^ 2 / 4) * (∑ i : Fin N, b_v i) =
        θ * (∑ i : Fin N, b_v i) + (1 - θ / 2) ^ 2 * (∑ i : Fin N, b_v i) := by ring
    have h2 : (1 - θ / 2) ^ 2 * (∑ i : Fin N, b_v i) ≤ (1 - θ / 2) ^ 2 * h_max :=
      mul_le_mul_of_nonneg_left hh_le (sq_nonneg _)
    linarith

/-! ### Section 2.5 — Single-Cycle AM–GM & Arbitrary-Height Series-Chain Cyclic `PE` Lift (`V56` Thm 3B-IV) -/

/-- **2-Line AM–GM Single-Cycle Uniform-Flow Energy Bound (`V56` Thm 3B-IV(a)):**
    On any directed cycle `C_L` (`L ≥ q + 1`) with positive vertex weights `w_i > 0` and uniform
    cycle flow `κ ≤ min_i (w_i * w_{i+1})`,
    `q * L * κ ≤ (∑_{t=1}^r + ∑_{t=1}^{q-r}) ∑_{i : Fin L} w_i * w_{(i + t) % L}`! -/
theorem directedCycle_uniformFlow_nonpos_energy {L q r : ℕ} (hL : q + 1 ≤ L) (hr1 : 1 ≤ r)
    (hrq : r < q) (w : Fin L → ℝ) (hw_pos : ∀ i, 0 < w i) (κ : ℝ)
    (hκ : ∀ i : Fin L, κ ≤ w i * w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) :
    (q : ℝ) * (L : ℝ) * κ ≤
      (∑ t ∈ Finset.Icc 1 r, ∑ i : Fin L, w i * w ⟨(i.val + t) % L, Nat.mod_lt _ (by omega)⟩) +
      (∑ t ∈ Finset.Icc 1 (q - r), ∑ i : Fin L, w i * w ⟨(i.val + t) % L, Nat.mod_lt _ (by omega)⟩) := by
  have hL_pos : 0 < L := by omega
  have hL_Rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  -- For EVERY shift `t : ℕ`, AM–GM on `Fin L` gives `L * κ ≤ ∑ i, w i * w (i + t)`!
  have hshift_ge : ∀ t : ℕ, (L : ℝ) * κ ≤ ∑ i : Fin L, w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩ := fun t => by
    by_cases hκ_nn : κ ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hL_Rpos.le hκ_nn).trans
        (Finset.sum_nonneg fun i _ => mul_nonneg (hw_pos i).le (hw_pos _).le)
    · push Not at hκ_nn
      -- Cyclic shift bijection `σ_t : i ↦ (i + t) % L` preserves `∏ i, w i`!
      have hprod_shift : ∀ s : ℕ, ∏ i : Fin L, w ⟨(i.val + s) % L, Nat.mod_lt _ hL_pos⟩ = ∏ i : Fin L, w i := fun s => by
        let σ : Fin L ≃ Fin L :=
          { toFun := fun i => ⟨(i.val + s) % L, Nat.mod_lt _ hL_pos⟩
            invFun := fun i => ⟨(i.val + (L - s % L)) % L, Nat.mod_lt _ hL_pos⟩
            left_inv := fun i => Fin.ext (by
              dsimp; have hsL : s % L < L := Nat.mod_lt s hL_pos
              rw [Nat.mod_add_mod, show i.val + s + (L - s % L) = i.val + L * (s / L + 1) by
                have := Nat.div_add_mod s L; rw [mul_add, mul_one]; omega,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])
            right_inv := fun i => Fin.ext (by
              dsimp; have hsL : s % L < L := Nat.mod_lt s hL_pos
              rw [Nat.mod_add_mod, show i.val + (L - s % L) + s = i.val + L * (s / L + 1) by
                have := Nat.div_add_mod s L; rw [mul_add, mul_one]; omega,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]) }
        exact Equiv.prod_comp σ w
      have hprod_eq : ∏ i : Fin L, (w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩) =
          ∏ i : Fin L, (w i * w ⟨(i.val + 1) % L, Nat.mod_lt _ hL_pos⟩) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod_shift t, hprod_shift 1]
      have hκ_pow : κ ^ L ≤ ∏ i : Fin L, (w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩) := by
        rw [hprod_eq]
        have hprod_le : ∀ s : Finset (Fin L),
            ∏ _i ∈ s, κ ≤ ∏ i ∈ s, (w i * w ⟨(i.val + 1) % L, Nat.mod_lt _ hL_pos⟩) := fun s => by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              exact mul_le_mul (hκ a) ih (Finset.prod_nonneg fun _ _ => hκ_nn.le)
                (mul_nonneg (hw_pos a).le (hw_pos _).le)
        calc κ ^ L = ∏ _i : Fin L, κ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ i : Fin L, (w i * w ⟨(i.val + 1) % L, Nat.mod_lt _ hL_pos⟩) := hprod_le Finset.univ
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin L => (1 : ℝ) / (L : ℝ))
        (fun i : Fin L => w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩)
        (fun _ _ => by positivity)
        (by simp [Finset.sum_const, hL_Rpos.ne'])
        (fun i _ => mul_nonneg (hw_pos i).le (hw_pos _).le)
      have hLHS_eq : ∏ i : Fin L, (w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩) ^ ((1 : ℝ) / (L : ℝ)) =
          (∏ i : Fin L, (w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩)) ^ ((1 : ℝ) / (L : ℝ)) :=
        Real.finsetProd_rpow Finset.univ _ (fun i _ => mul_nonneg (hw_pos i).le (hw_pos _).le) _
      rw [hLHS_eq, ← Finset.mul_sum] at hamgm
      have hκ_le : κ ≤ (∏ i : Fin L, (w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩)) ^ ((1 : ℝ) / (L : ℝ)) := by
        have h1 : (κ ^ L) ^ ((1 : ℝ) / (L : ℝ)) ≤
            (∏ i : Fin L, (w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩)) ^ ((1 : ℝ) / (L : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hκ_nn.le L) hκ_pow (by positivity)
        have h2 : (κ ^ L) ^ ((1 : ℝ) / (L : ℝ)) = κ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hκ_nn.le, mul_one_div_cancel hL_Rpos.ne', Real.rpow_one]
        rwa [h2] at h1
      have h3 : κ ≤ (1 / (L : ℝ)) * ∑ i : Fin L, w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩ := hκ_le.trans hamgm
      rw [one_div_mul_eq_div, le_div_iff₀ hL_Rpos, mul_comm] at h3; exact h3
  have h1 : (r : ℝ) * ((L : ℝ) * κ) ≤
      ∑ t ∈ Finset.Icc 1 r, ∑ i : Fin L, w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩ := by
    calc (r : ℝ) * ((L : ℝ) * κ) = ∑ _t ∈ Finset.Icc 1 r, ((L : ℝ) * κ) := by
            rw [Finset.sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ => hshift_ge t
  have h2 : ((q - r : ℕ) : ℝ) * ((L : ℝ) * κ) ≤
      ∑ t ∈ Finset.Icc 1 (q - r), ∑ i : Fin L, w i * w ⟨(i.val + t) % L, Nat.mod_lt _ hL_pos⟩ := by
    calc ((q - r : ℕ) : ℝ) * ((L : ℝ) * κ) = ∑ _t ∈ Finset.Icc 1 (q - r), ((L : ℝ) * κ) := by
            rw [Finset.sum_const, Nat.card_Icc, show q - r + 1 - 1 = q - r by omega, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ => hshift_ge t
  have hqr : (r : ℝ) + ((q - r : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast (show r + (q - r) = q by omega)
  have hsum_eq : (r : ℝ) * ((L : ℝ) * κ) + ((q - r : ℕ) : ℝ) * ((L : ℝ) * κ) = (q : ℝ) * (L : ℝ) * κ := by
    linear_combination ((L : ℝ) * κ) * hqr
  linarith [h1, h2, hsum_eq]

/-- Helper: exact prefix cut-energy identity for a complete series chain of `k` blocks. -/
private lemma seriesChain_prefix_cut_energy {n k q r : ℕ} (hq : 3 ≤ q) (hr1 : 1 ≤ r) (hrq : r < q)
    (G : OrientedDigraph n) (b : Fin n → Fin k)
    (hf : ∀ u v : Fin n, b u < b v → G.adj u v = true)
    (hb : ∀ u v : Fin n, b v < b u → G.adj u v = false)
    (w : Fin n → ℝ) {φ : ℝ} (hφ_pos : 0 < φ) (hφ_lt2 : φ < 2) (m : ℕ) :
    let lam : ℝ := ((q : ℝ) - 2) / φ
    let s : ℝ := (2 + φ) / (2 - φ)
    let W : Fin k → ℝ := fun t => ∑ u ∈ Finset.univ.filter (fun i => b i = t), w u
    let S : Finset (Fin n) := Finset.univ.filter fun i => (b i).val < m
    let A : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), W t
    let B : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin k => m ≤ t.val), W t
    dotProduct (fun i => w i * if i ∈ S then 1 else s ^ 2) ((compPencilMat G q r lam).mulVec w) =
    ((q : ℝ) - 2) * (
      (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m),
        ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
          w u * w v * compNormCoreMat G q r u v) +
      s ^ 2 * (∑ t ∈ Finset.univ.filter (fun t : Fin k => m ≤ t.val),
        ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
          w u * w v * compNormCoreMat G q r u v) +
      (1 / 2 : ℝ) * (A - s * B) ^ 2 -
      (1 / 2 : ℝ) * (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), (W t) ^ 2) -
      (s ^ 2 / 2) * (∑ t ∈ Finset.univ.filter (fun t : Fin k => m ≤ t.val), (W t) ^ 2)) := by
  intro lam s W S A B
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hcross_ball : ∀ (t : ℕ), 1 ≤ t → ∀ u v : Fin n, b u ≠ b v → kBallMat t G u v = G.adjMat u v := by
    intro t ht u v hne
    have hmono : ∀ (m' : ℕ) (x y : Fin n), G.hasWalk m' x y → b x ≤ b y := fun m' => by
      induction m' with
      | zero => intro x y h; change x = y at h; subst h; exact le_rfl
      | succ m' ih =>
          intro x y ⟨z, hxz, hzy⟩
          have h1 : b x ≤ b z := by
            by_contra hlt; push Not at hlt; rw [hb x z hlt] at hxz; cases hxz
          exact h1.trans (ih z y hzy)
    simp only [kBallMat, OrientedDigraph.adjMat, Matrix.of_apply]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : G.adj u v = true := hf u v hlt
      simp [ha, (G.cumBall_eq_true_iff t u v).mpr ⟨1, le_rfl, ht, ⟨v, ha, rfl⟩⟩]
    · have ha : G.adj u v = false := hb u v hgt
      have hnc : G.cumBall t u v ≠ true := fun hc => by
        obtain ⟨m', _, _, hw⟩ := (G.cumBall_eq_true_iff t u v).mp hc
        exact absurd (hmono m' u v hw) (not_le.mpr hgt)
      simp [ha, hnc]
  let α (t : Fin k) : ℝ := if t.val < m then 1 else s ^ 2
  have hα_eq : ∀ i : Fin n, (if i ∈ S then (1 : ℝ) else s ^ 2) = α (b i) := fun i => by simp [S, α]
  have hL : dotProduct (fun i => w i * if i ∈ S then 1 else s ^ 2) ((compPencilMat G q r lam).mulVec w) =
      ∑ t₁ : Fin k, ∑ t₂ : Fin k, α t₁ *
        (∑ u ∈ Finset.univ.filter (fun i => b i = t₁),
          ∑ v ∈ Finset.univ.filter (fun i => b i = t₂),
            w u * w v * compPencilMat G q r lam u v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hα_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hbu := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun v _ => by rw [hbu]; ring
  have hdiag : ∀ t : Fin k,
      ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
        w u * w v * compPencilMat G q r lam u v =
      ((q : ℝ) - 2) * ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
        w u * w v * compNormCoreMat G q r u v := fun t => by
    let Bt := Finset.univ.filter (fun i => b i = t)
    have hskew : ∑ u ∈ Bt, ∑ v ∈ Bt, w u * w v * (lam * (G.adjMat u v - G.adjMat v u)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsw : ∑ u ∈ Bt, ∑ v ∈ Bt, w u * w v * (lam * G.adjMat v u) =
          ∑ u ∈ Bt, ∑ v ∈ Bt, w u * w v * (lam * G.adjMat u v) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      linarith
    have h1 : ∀ u v : Fin n, w u * w v * compPencilMat G q r lam u v =
        ((q : ℝ) - 2) * (w u * w v * compNormCoreMat G q r u v) + w u * w v * (lam * (G.adjMat u v - G.adjMat v u)) :=
      fun u v => by
        simp only [compPencilMat, compNormCoreMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.transpose_apply, smul_eq_mul]
        field_simp [hq2_pos.ne']
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hskew, add_zero]
  have hoff : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ →
      ∑ u ∈ Finset.univ.filter (fun i => b i = t₁), ∑ v ∈ Finset.univ.filter (fun i => b i = t₂),
        w u * w v * compPencilMat G q r lam u v =
      W t₁ * W t₂ * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam) := fun t₁ t₂ hne => by
    have hconst : ∀ u ∈ Finset.univ.filter (fun i => b i = t₁),
        ∀ v ∈ Finset.univ.filter (fun i => b i = t₂),
        compPencilMat G q r lam u v = if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam := by
      intro u hu v hv
      have hbu := (Finset.mem_filter.mp hu).2; have hbv := (Finset.mem_filter.mp hv).2
      have hne_uv : b u ≠ b v := by rw [hbu, hbv]; exact hne
      rw [compPencilMat_apply, compBallSymMat_apply,
        hcross_ball r hr1 u v hne_uv, hcross_ball r hr1 v u hne_uv.symm,
        hcross_ball (q - r) (by omega) u v hne_uv, hcross_ball (q - r) (by omega) v u hne_uv.symm]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_left hlt]
        have h1 : G.adjMat u v = 1 := by simp [OrientedDigraph.adjMat, hf u v (by rw [hbu, hbv]; exact hlt)]
        have h2 : G.adjMat v u = 0 := by simp [OrientedDigraph.adjMat, hb v u (by rw [hbu, hbv]; exact hlt)]
        rw [h1, h2]; ring
      · rw [ite_eq_right (not_lt.mpr hgt.le)]
        have h1 : G.adjMat u v = 0 := by simp [OrientedDigraph.adjMat, hb u v (by rw [hbu, hbv]; exact hgt)]
        have h2 : G.adjMat v u = 1 := by simp [OrientedDigraph.adjMat, hf v u (by rw [hbu, hbv]; exact hgt)]
        rw [h1, h2]; ring
    calc ∑ u ∈ Finset.univ.filter (fun i => b i = t₁), ∑ v ∈ Finset.univ.filter (fun i => b i = t₂),
          w u * w v * compPencilMat G q r lam u v
        = ∑ u ∈ Finset.univ.filter (fun i => b i = t₁), ∑ v ∈ Finset.univ.filter (fun i => b i = t₂),
          w u * w v * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam) :=
          Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by rw [hconst u hu v hv]
      _ = W t₁ * W t₂ * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam) := by
          dsimp only [W]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL]
  have hsplit_all :
      (∑ t₁ : Fin k, ∑ t₂ : Fin k, α t₁ *
        (∑ u ∈ Finset.univ.filter (fun i => b i = t₁), ∑ v ∈ Finset.univ.filter (fun i => b i = t₂),
          w u * w v * compPencilMat G q r lam u v)) =
      (∑ t : Fin k, α t * ((q : ℝ) - 2) *
        (∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
          w u * w v * compNormCoreMat G q r u v)) +
      (∑ t₁ : Fin k, ∑ t₂ : Fin k, if t₁ = t₂ then (0 : ℝ) else
        α t₁ * (W t₁ * W t₂ * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam))) := by
    have h1 : ∀ t₁ : Fin k,
        (∑ t₂ : Fin k, α t₁ * (∑ u ∈ Finset.univ.filter (fun i => b i = t₁),
          ∑ v ∈ Finset.univ.filter (fun i => b i = t₂), w u * w v * compPencilMat G q r lam u v)) =
        α t₁ * ((q : ℝ) - 2) * (∑ u ∈ Finset.univ.filter (fun i => b i = t₁),
          ∑ v ∈ Finset.univ.filter (fun i => b i = t₁), w u * w v * compNormCoreMat G q r u v) +
        (∑ t₂ : Fin k, if t₁ = t₂ then (0 : ℝ) else
          α t₁ * (W t₁ * W t₂ * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam))) := by
      intro t₁
      have hadd := Finset.add_sum_erase Finset.univ
        (fun t₂ => α t₁ * (∑ u ∈ Finset.univ.filter (fun i => b i = t₁),
          ∑ v ∈ Finset.univ.filter (fun i => b i = t₂), w u * w v * compPencilMat G q r lam u v))
        (Finset.mem_univ t₁)
      rw [← hadd, hdiag t₁]; congr 1; · ring
      have hadd2 := Finset.add_sum_erase Finset.univ
        (fun t₂ => if t₁ = t₂ then (0 : ℝ) else
          α t₁ * (W t₁ * W t₂ * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam)))
        (Finset.mem_univ t₁)
      simp only [↓reduceIte, zero_add] at hadd2
      rw [← hadd2]
      refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
      have hne : t₁ ≠ t₂ := (Finset.mem_erase.mp ht₂).1.symm
      rw [ite_eq_right hne, hoff t₁ t₂ hne]
    simp_rw [h1, Finset.sum_add_distrib]
  let Lt := Finset.univ.filter fun t : Fin k => t.val < m
  let Ge := Finset.univ.filter fun t : Fin k => m ≤ t.val
  have hdLG : Disjoint Lt Ge := Finset.disjoint_filter.mpr fun t _ h1 h2 => by omega
  have hunLG : Lt ∪ Ge = Finset.univ := by ext t; simp only [Lt, Ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdiag_split :
      (∑ t : Fin k, α t * ((q : ℝ) - 2) *
        (∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
          w u * w v * compNormCoreMat G q r u v)) =
      ((q : ℝ) - 2) * (
        (∑ t ∈ Lt, ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
          w u * w v * compNormCoreMat G q r u v) +
        s ^ 2 * (∑ t ∈ Ge, ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
          w u * w v * compNormCoreMat G q r u v)) := by
    rw [← hunLG, Finset.sum_union hdLG, mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => by simp [α, (Finset.mem_filter.mp ht).2]
    · refine Finset.sum_congr rfl fun t ht => by
        have hge := (Finset.mem_filter.mp ht).2
        simp only [α, show ¬(t.val < m) by omega, ↓reduceIte]; ring
  have hcross_val : ((q : ℝ) - 2) / 2 + lam + s ^ 2 * (((q : ℝ) - 2) / 2 - lam) = -((q : ℝ) - 2) * s := by
    dsimp only [s, lam]; field_simp [hφ_pos.ne', (show 2 - φ ≠ 0 by linarith)]; ring
  have hoff_sym :
      (∑ t₁ : Fin k, ∑ t₂ : Fin k, if t₁ = t₂ then (0 : ℝ) else
        α t₁ * (W t₁ * W t₂ * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam))) =
      ((q : ℝ) - 2) * ((1 / 2 : ℝ) * (A - s * B) ^ 2 -
        (1 / 2 : ℝ) * (∑ t ∈ Lt, (W t) ^ 2) - (s ^ 2 / 2) * (∑ t ∈ Ge, (W t) ^ 2)) := by
    let fpair (t₁ t₂ : Fin k) : ℝ := if t₁ = t₂ then 0 else
      W t₁ * W t₂ * (if t₁ < t₂ then α t₁ * (((q : ℝ) - 2) / 2 + lam) + α t₂ * (((q : ℝ) - 2) / 2 - lam)
        else α t₂ * (((q : ℝ) - 2) / 2 + lam) + α t₁ * (((q : ℝ) - 2) / 2 - lam))
    have h2L : 2 * (∑ t₁ : Fin k, ∑ t₂ : Fin k, if t₁ = t₂ then (0 : ℝ) else
        α t₁ * (W t₁ * W t₂ * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam))) =
        ∑ t₁ : Fin k, ∑ t₂ : Fin k, fpair t₁ t₂ := by
      have hsw : ∑ t₁ : Fin k, ∑ t₂ : Fin k, (if t₁ = t₂ then (0 : ℝ) else
          α t₁ * (W t₁ * W t₂ * (if t₁ < t₂ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam))) =
          ∑ t₁ : Fin k, ∑ t₂ : Fin k, (if t₁ = t₂ then (0 : ℝ) else
          α t₂ * (W t₁ * W t₂ * (if t₂ < t₁ then ((q : ℝ) - 2) / 2 + lam else ((q : ℝ) - 2) / 2 - lam))) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
        by_cases heq : t₁ = t₂
        · simp [heq]
        · simp only [heq, Ne.symm heq, ↓reduceIte]; ring
      rw [two_mul]; conv_lhs => arg 2; rw [hsw]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      dsimp only [fpair]
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · simp only [hlt.ne, hlt, not_lt.mpr hlt.le, ↓reduceIte]; ring
      · simp
      · simp only [hgt.ne', hgt, not_lt.mpr hgt.le, ↓reduceIte]; ring
    have hfpair_eq : ∀ t₁ t₂ : Fin k, fpair t₁ t₂ =
        ((q : ℝ) - 2) * ((if t₁ ∈ Lt then (1 : ℝ) else -s) * W t₁ * ((if t₂ ∈ Lt then (1 : ℝ) else -s) * W t₂)) -
        (if t₁ = t₂ then ((q : ℝ) - 2) * (α t₁ * (W t₁) ^ 2) else 0) := by
      intro t₁ t₂
      dsimp only [fpair]
      by_cases heq : t₁ = t₂
      · subst heq
        by_cases h1 : t₁ ∈ Lt
        · have h1' := (Finset.mem_filter.mp h1).2
          simp only [h1, α, h1', ↓reduceIte]; ring
        · have h1' : ¬(t₁.val < m) := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp only [h1, α, h1', ↓reduceIte]; ring
      · rw [ite_eq_right heq, ite_eq_right heq, sub_zero]
        by_cases h1 : t₁ ∈ Lt <;> by_cases h2 : t₂ ∈ Lt
        · have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
          simp only [h1, h2, α, h1', h2', ↓reduceIte]; split_ifs <;> ring
        · have h1' := (Finset.mem_filter.mp h1).2
          have h2' : ¬(t₂.val < m) := fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hlt : t₁ < t₂ := Fin.mk_lt_mk.mpr (by omega)
          simp only [h1, h2, α, h1', h2', hlt, ↓reduceIte]
          linear_combination W t₁ * W t₂ * hcross_val
        · have h1' : ¬(t₁.val < m) := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have h2' := (Finset.mem_filter.mp h2).2
          have hgt : ¬(t₁ < t₂) := by intro h; have : t₁.val < t₂.val := h; omega
          simp only [h1, h2, α, h1', h2', hgt, ↓reduceIte]
          linear_combination W t₁ * W t₂ * hcross_val
        · have h1' : ¬(t₁.val < m) := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have h2' : ¬(t₂.val < m) := fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp only [h1, h2, α, h1', h2', ↓reduceIte]; split_ifs <;> ring
    have hsum_fpair : ∑ t₁ : Fin k, ∑ t₂ : Fin k, fpair t₁ t₂ =
        ((q : ℝ) - 2) * ((A - s * B) ^ 2 - (∑ t ∈ Lt, (W t) ^ 2) - s ^ 2 * (∑ t ∈ Ge, (W t) ^ 2)) := by
      simp_rw [hfpair_eq, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h1 : ∑ t₁ : Fin k, ∑ t₂ : Fin k,
          ((q : ℝ) - 2) * ((if t₁ ∈ Lt then (1 : ℝ) else -s) * W t₁ * ((if t₂ ∈ Lt then (1 : ℝ) else -s) * W t₂)) =
          ((q : ℝ) - 2) * (∑ t : Fin k, (if t ∈ Lt then (1 : ℝ) else -s) * W t) ^ 2 := by
        simp_rw [← Finset.mul_sum]; rw [sq, Finset.sum_mul]
      have h2 : ∑ t : Fin k, (if t ∈ Lt then (1 : ℝ) else -s) * W t = A - s * B := by
        rw [← hunLG, Finset.sum_union hdLG]
        have hL1 : ∑ t ∈ Lt, (if t ∈ Lt then (1 : ℝ) else -s) * W t = A :=
          Finset.sum_congr rfl fun t ht => by change t ∈ Lt at ht; simp [ht]
        have hG1 : ∑ t ∈ Ge, (if t ∈ Lt then (1 : ℝ) else -s) * W t = -s * B := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
          have hnot : t ∉ Lt := Finset.disjoint_right.mp hdLG ht
          simp [hnot]
        rw [hL1, hG1]; ring
      have h3 : ∑ t₁ : Fin k, ((q : ℝ) - 2) * (α t₁ * (W t₁) ^ 2) =
          ((q : ℝ) - 2) * ((∑ t ∈ Lt, (W t) ^ 2) + s ^ 2 * (∑ t ∈ Ge, (W t) ^ 2)) := by
        rw [← Finset.mul_sum, ← hunLG, Finset.sum_union hdLG, Finset.mul_sum]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun t ht => by simp [α, (Finset.mem_filter.mp ht).2]
        · refine Finset.sum_congr rfl fun t ht => by
            have hge := (Finset.mem_filter.mp ht).2
            simp [α, show ¬(t.val < m) by omega]
      rw [h1, h2, h3]; ring
    linarith [h2L, hsum_fpair]
  rw [hsplit_all, hdiag_split, hoff_sym]; ring

/-- **Arbitrary-Height Series-Chain Cyclic `QFree(q)` `PE` Lift (`V56` Thm 3B-IV(c)):**
    Let `D` be an arbitrary complete series chain of `k ≥ 1` blocks (`blk : Fin n → Fin k`,
    with `blk u < blk v → D.adj u v = true` and `blk v < blk u → D.adj u v = false`, allowing
    arbitrary cyclic `QFree(q)` structure inside every block!). If `w ≥ 0` satisfies nonpositive
    internal core energy `∑_{u,v ∈ block t} w_u w_v Ẽ^{(q,r)}_{uv} ≤ 0` on every block `t : Fin k`,
    then **`AllQParabolicEnvelopeHolds D q r w φ` holds across the ENTIRE interval `φ ∈ [-2, 2]`**! -/
theorem seriesChain_cyclic_PE_lift {n k q r : ℕ} (_hk : 1 ≤ k) (hq : 3 ≤ q) (hr1 : 1 ≤ r) (hrq : r < q)
    (D : OrientedDigraph n) (blk : Fin n → Fin k)
    (hchain_fwd : ∀ u v : Fin n, blk u < blk v → D.adj u v = true)
    (hchain_bwd : ∀ u v : Fin n, blk v < blk u → D.adj u v = false)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hblk_nonpos : ∀ t : Fin k,
      ∑ u ∈ Finset.univ.filter (fun i => blk i = t),
        ∑ v ∈ Finset.univ.filter (fun i => blk i = t),
          w u * w v * compNormCoreMat D q r u v ≤ 0)
    {phi : ℝ} (hlo : -2 ≤ phi) (hhi : phi ≤ 2) :
    AllQParabolicEnvelopeHolds D q r w phi := by
  have hpos_case : ∀ (G : OrientedDigraph n) (b : Fin n → Fin k),
      (∀ u v, b u < b v → G.adj u v = true) → (∀ u v, b v < b u → G.adj u v = false) →
      (∀ t : Fin k, ∑ u ∈ Finset.univ.filter (fun i => b i = t),
        ∑ v ∈ Finset.univ.filter (fun i => b i = t), w u * w v * compNormCoreMat G q r u v ≤ 0) →
      ∀ {φ : ℝ}, 0 < φ → φ < 2 → AllQParabolicEnvelopeHolds G q r w φ := by
    intro G b hf hb hbn φ hφ_pos hφ_lt2
    have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    let lam : ℝ := ((q : ℝ) - 2) / φ
    let s : ℝ := (2 + φ) / (2 - φ)
    let c : ℝ := 2 * lam - ((q : ℝ) - 2)
    have hlam : ((q : ℝ) - 2) / 2 < lam := by dsimp [lam]; rw [div_lt_div_iff₀ (by norm_num) hφ_pos]; nlinarith
    have hs_gt1 : 1 < s := by dsimp [s]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hc_pos : 0 < c := by dsimp [c, lam]; rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hφ_pos]; nlinarith
    have hphi_eq : ((q : ℝ) - 2) / lam = φ := by dsimp [lam]; field_simp [hq2_pos.ne', hφ_pos.ne']
    let W : Fin k → ℝ := fun t => ∑ u ∈ Finset.univ.filter (fun i => b i = t), w u
    have hW_nn : ∀ t, 0 ≤ W t := fun t => Finset.sum_nonneg fun u _ => hw_nn u
    let Wtot : ℝ := ∑ t : Fin k, W t
    have hcut_eq : ∀ m : ℕ, m ≤ k →
        let S : Finset (Fin n) := Finset.univ.filter fun i => (b i).val < m
        let A : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), W t
        let B : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin k => m ≤ t.val), W t
        dotProduct (fun i => w i * if i ∈ S then 1 else s ^ 2) ((compPencilMat G q r lam).mulVec w) =
        ((q : ℝ) - 2) * (
          (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m),
            ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
              w u * w v * compNormCoreMat G q r u v) +
          s ^ 2 * (∑ t ∈ Finset.univ.filter (fun t : Fin k => m ≤ t.val),
            ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
              w u * w v * compNormCoreMat G q r u v) +
          (1 / 2 : ℝ) * (A - s * B) ^ 2 -
          (1 / 2 : ℝ) * (∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), (W t) ^ 2) -
          (s ^ 2 / 2) * (∑ t ∈ Finset.univ.filter (fun t : Fin k => m ≤ t.val), (W t) ^ 2)) :=
      fun m _ => seriesChain_prefix_cut_energy hq hr1 hrq G b hf hb w hφ_pos hφ_lt2 m
    -- Pick threshold block `t*`: minimal `m ≤ k` with `(s / (s + 1)) * Wtot ≤ ∑_{t < m} W t`!
    by_cases hW0 : Wtot = 0
    · -- All `W t = 0`, so `m = 0` gives cut energy `≤ 0`!
      have hc0 := hcut_eq 0 (Nat.zero_le k)
      have hA0 : ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < 0), W t = 0 := by simp
      have hB0 : ∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 ≤ t.val), W t = 0 := by
        simpa [Wtot] using hW0
      have hcut_le0 : dotProduct (fun i => w i * if i ∈ Finset.univ.filter (fun i : Fin n => (b i).val < 0) then 1 else s ^ 2)
          ((compPencilMat G q r lam).mulVec w) ≤ 0 := by
        dsimp only at hc0; rw [hc0, hA0, hB0]
        refine mul_nonpos_of_nonneg_of_nonpos hq2_pos.le ?_
        have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < 0),
            ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
              w u * w v * compNormCoreMat G q r u v ≤ 0 := Finset.sum_nonpos fun t _ => hbn t
        have h2 : ∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 ≤ t.val),
            ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
              w u * w v * compNormCoreMat G q r u v ≤ 0 := Finset.sum_nonpos fun t _ => hbn t
        have h3 : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < 0), (W t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h4 : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 ≤ t.val), (W t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h2
        have h4' := mul_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2) h4
        linarith [h1, h2', h3, h4']
      have hres := (allQ_parabolic_iff_cutMin hq G w hw_nn hlam (r := r)).mpr
        ⟨Finset.univ.filter (fun i : Fin n => (b i).val < 0), by simpa [hphi_eq] using hcut_le0⟩
      rwa [hphi_eq] at hres
    · have hW_pos : 0 < Wtot := lt_of_le_of_ne (Finset.sum_nonneg fun t _ => hW_nn t) (Ne.symm hW0)
      let pref (m : ℕ) : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m), W t
      have hex_m : ∃ m : ℕ, m ≤ k ∧ (s / (s + 1)) * Wtot ≤ pref m := by
        refine ⟨k, le_rfl, ?_⟩
        have hpk : pref k = Wtot := by
          dsimp only [pref, Wtot]
          have : Finset.univ.filter (fun t : Fin k => t.val < k) = Finset.univ := by ext t; simp
          rw [this]
        rw [hpk]; rw [mul_le_iff_le_one_left hW_pos, div_le_one (by linarith)]; linarith
      let mStar := Nat.find hex_m
      obtain ⟨hmStar_le, hmStar_ge⟩ := Nat.find_spec hex_m
      have hmStar_pos : 1 ≤ mStar := by
        by_contra h0; have hm0 : mStar = 0 := by omega
        have hp0 : pref 0 = 0 := by simp [pref]
        change (s / (s + 1)) * Wtot ≤ pref mStar at hmStar_ge
        rw [hm0, hp0] at hmStar_ge
        have : 0 < (s / (s + 1)) * Wtot := by positivity
        linarith
      let tStar : Fin k := ⟨mStar - 1, by omega⟩
      have hprev_lt : pref (mStar - 1) < (s / (s + 1)) * Wtot := by
        by_contra hge; push Not at hge
        exact Nat.find_min hex_m (by omega : mStar - 1 < mStar) ⟨by omega, hge⟩
      let A := pref (mStar - 1)
      let B := ∑ t ∈ Finset.univ.filter (fun t : Fin k => mStar ≤ t.val), W t
      have hsplit_W : A + W tStar + B = Wtot := by
        have h1 : Finset.univ.filter (fun t : Fin k => t.val < mStar) =
            insert tStar (Finset.univ.filter (fun t : Fin k => t.val < mStar - 1)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, tStar]; omega
        have hnot : tStar ∉ Finset.univ.filter (fun t : Fin k => t.val < mStar - 1) := by simp [tStar]
        have hpm : pref mStar = A + W tStar := by dsimp [pref, A]; rw [h1, Finset.sum_insert hnot]; ring
        have hd : Disjoint (Finset.univ.filter (fun t : Fin k => t.val < mStar))
            (Finset.univ.filter (fun t : Fin k => mStar ≤ t.val)) :=
          Finset.disjoint_filter.mpr fun t _ h1 h2 => by omega
        have hun : Finset.univ.filter (fun t : Fin k => t.val < mStar) ∪
            Finset.univ.filter (fun t : Fin k => mStar ≤ t.val) = Finset.univ := by
          ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        have htot : pref mStar + B = Wtot := by dsimp [pref, B, Wtot]; rw [← Finset.sum_union hd, hun]
        linarith
      have hA_lt : A < s * (B + W tStar) := by
        have h1 : (s + 1) * A < s * Wtot := by
          have := mul_lt_mul_of_pos_left hprev_lt (by linarith : 0 < s + 1)
          have hR : (s + 1) * ((s / (s + 1)) * Wtot) = s * Wtot := by field_simp [(show s + 1 ≠ 0 by linarith)]
          linarith
        rw [← hsplit_W] at h1; linarith
      have hsB_le : s * B ≤ A + W tStar := by
        have h1 : s * Wtot ≤ (s + 1) * (A + W tStar) := by
          have hpm : pref mStar = A + W tStar := by
            have h1' : Finset.univ.filter (fun t : Fin k => t.val < mStar) =
                insert tStar (Finset.univ.filter (fun t : Fin k => t.val < mStar - 1)) := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, tStar]; omega
            have hnot : tStar ∉ Finset.univ.filter (fun t : Fin k => t.val < mStar - 1) := by simp [tStar]
            dsimp [pref, A]; rw [h1', Finset.sum_insert hnot]; ring
          change (s / (s + 1)) * Wtot ≤ pref mStar at hmStar_ge
          rw [hpm] at hmStar_ge
          have := mul_le_mul_of_nonneg_left hmStar_ge (by linarith : 0 ≤ s + 1)
          have hL : (s + 1) * ((s / (s + 1)) * Wtot) = s * Wtot := by field_simp [(show s + 1 ≠ 0 by linarith)]
          linarith
        rw [← hsplit_W] at h1; linarith
      -- Choose `S = {i | b i < mStar - 1}` if `A - s * B ≥ 0`, else `S = {i | b i < mStar}`!
      by_cases hΔ : 0 ≤ A - s * B
      · have hc := hcut_eq (mStar - 1) (by omega)
        have hGe_eq : Finset.univ.filter (fun t : Fin k => mStar - 1 ≤ t.val) =
            insert tStar (Finset.univ.filter (fun t : Fin k => mStar ≤ t.val)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, tStar]; omega
        have hnot : tStar ∉ Finset.univ.filter (fun t : Fin k => mStar ≤ t.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, tStar]; omega
        have hB_ins : ∑ t ∈ Finset.univ.filter (fun t : Fin k => mStar - 1 ≤ t.val), W t = W tStar + B := by
          rw [hGe_eq, Finset.sum_insert hnot]
        have hsq_ins : (W tStar) ^ 2 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k => mStar - 1 ≤ t.val), (W t) ^ 2 := by
          rw [hGe_eq, Finset.sum_insert hnot]
          linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun t : Fin k => mStar ≤ t.val)) fun t _ => sq_nonneg (W t)]
        have hcut_le0 : dotProduct (fun i => w i * if i ∈ Finset.univ.filter (fun i : Fin n => (b i).val < mStar - 1) then 1 else s ^ 2)
            ((compPencilMat G q r lam).mulVec w) ≤ 0 := by
          dsimp only at hc; rw [hc, hB_ins]
          refine mul_nonpos_of_nonneg_of_nonpos hq2_pos.le ?_
          have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < mStar - 1),
              ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
                w u * w v * compNormCoreMat G q r u v ≤ 0 := Finset.sum_nonpos fun t _ => hbn t
          have h2 : ∑ t ∈ Finset.univ.filter (fun t : Fin k => mStar - 1 ≤ t.val),
              ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
                w u * w v * compNormCoreMat G q r u v ≤ 0 := Finset.sum_nonpos fun t _ => hbn t
          have h3 : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < mStar - 1), (W t) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hquad_neg : (1 / 2 : ℝ) * (A - s * (W tStar + B)) ^ 2 - (s ^ 2 / 2) * (W tStar) ^ 2 ≤ 0 := by
            have hid : (1 / 2 : ℝ) * (A - s * (W tStar + B)) ^ 2 - (s ^ 2 / 2) * (W tStar) ^ 2 =
                (1 / 2 : ℝ) * (A - s * B) * (A - s * B - 2 * s * W tStar) := by ring
            have hfac2 : A - s * B - 2 * s * W tStar ≤ 0 := by nlinarith [hA_lt, hs_gt1, hW_nn tStar]
            rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hΔ) hfac2
          have h2' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h2
          have hsq' := mul_le_mul_of_nonneg_left hsq_ins (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)
          linarith [h1, h2', h3, hquad_neg, hsq']
        have hres := (allQ_parabolic_iff_cutMin hq G w hw_nn hlam (r := r)).mpr
          ⟨Finset.univ.filter (fun i : Fin n => (b i).val < mStar - 1), by simpa [hphi_eq] using hcut_le0⟩
        rwa [hphi_eq] at hres
      · push Not at hΔ
        have hc := hcut_eq mStar hmStar_le
        have hLt_eq : Finset.univ.filter (fun t : Fin k => t.val < mStar) =
            insert tStar (Finset.univ.filter (fun t : Fin k => t.val < mStar - 1)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, tStar]; omega
        have hnot : tStar ∉ Finset.univ.filter (fun t : Fin k => t.val < mStar - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, tStar]; omega
        have hA_ins : ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < mStar), W t = W tStar + A := by
          rw [hLt_eq, Finset.sum_insert hnot]
        have hsq_ins : (W tStar) ^ 2 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < mStar), (W t) ^ 2 := by
          rw [hLt_eq, Finset.sum_insert hnot]
          linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun t : Fin k => t.val < mStar - 1)) fun t _ => sq_nonneg (W t)]
        have hcut_le0 : dotProduct (fun i => w i * if i ∈ Finset.univ.filter (fun i : Fin n => (b i).val < mStar) then 1 else s ^ 2)
            ((compPencilMat G q r lam).mulVec w) ≤ 0 := by
          dsimp only at hc; rw [hc, hA_ins]
          refine mul_nonpos_of_nonneg_of_nonpos hq2_pos.le ?_
          have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < mStar),
              ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
                w u * w v * compNormCoreMat G q r u v ≤ 0 := Finset.sum_nonpos fun t _ => hbn t
          have h2 : ∑ t ∈ Finset.univ.filter (fun t : Fin k => mStar ≤ t.val),
              ∑ u ∈ Finset.univ.filter (fun i => b i = t), ∑ v ∈ Finset.univ.filter (fun i => b i = t),
                w u * w v * compNormCoreMat G q r u v ≤ 0 := Finset.sum_nonpos fun t _ => hbn t
          have h4 : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k => mStar ≤ t.val), (W t) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hquad_neg : (1 / 2 : ℝ) * (W tStar + A - s * B) ^ 2 - (1 / 2 : ℝ) * (W tStar) ^ 2 ≤ 0 := by
            have hid : (1 / 2 : ℝ) * (W tStar + A - s * B) ^ 2 - (1 / 2 : ℝ) * (W tStar) ^ 2 =
                (1 / 2 : ℝ) * (s * B - A) * (s * B - A - 2 * W tStar) := by ring
            have hfac2 : s * B - A - 2 * W tStar ≤ 0 := by linarith [hsB_le, hW_nn tStar]
            rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (by linarith)) hfac2
          have h2' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h2
          have h4' := mul_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2) h4
          linarith [h1, h2', h4', hquad_neg, hsq_ins]
        have hres := (allQ_parabolic_iff_cutMin hq G w hw_nn hlam (r := r)).mpr
          ⟨Finset.univ.filter (fun i : Fin n => (b i).val < mStar), by simpa [hphi_eq] using hcut_le0⟩
        rwa [hphi_eq] at hres
  by_cases h2 : phi = 2 ∨ phi = -2
  · exact allQ_parabolic_endpoints_unconditional D w h2
  · push Not at h2
    by_cases h0 : phi = 0
    · subst h0
      have hcontL : Continuous fun θ : ℝ =>
          (1 + θ ^ 2 / 4) * ∑ i : Fin n, w i * ((compNormCoreMat D q r).mulVec w) i := by fun_prop
      have hcontR : Continuous fun θ : ℝ =>
          ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
            θ * (w i * ((compNormCoreMat D q r).mulVec w) i)| := by fun_prop
      exact le_of_tendsto_of_tendsto
        (hcontL.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (hcontR.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (Filter.Eventually.of_forall fun m =>
          have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
          hpos_case D blk hchain_fwd hchain_bwd hblk_nonpos hp (by linarith))
    · rcases lt_or_gt_of_ne h0 with hneg | hpos
      · let revBlk : Fin n → Fin k := fun u => ⟨k - 1 - (blk u).val, by omega⟩
        have hrev_fwd : ∀ u v, revBlk u < revBlk v → D.rev.adj u v = true := fun u v h =>
          hchain_fwd v u (Fin.mk_lt_mk.mpr (by have : k - 1 - (blk u).val < k - 1 - (blk v).val := h; omega))
        have hrev_bwd : ∀ u v, revBlk v < revBlk u → D.rev.adj u v = false := fun u v h =>
          hchain_bwd v u (Fin.mk_lt_mk.mpr (by have : k - 1 - (blk v).val < k - 1 - (blk u).val := h; omega))
        have hrev_nonpos : ∀ t : Fin k,
            ∑ u ∈ Finset.univ.filter (fun i => revBlk i = t),
              ∑ v ∈ Finset.univ.filter (fun i => revBlk i = t),
                w u * w v * compNormCoreMat D.rev q r u v ≤ 0 := by
          intro t
          let t' : Fin k := ⟨k - 1 - t.val, by omega⟩
          have hfilt : Finset.univ.filter (fun i => revBlk i = t) = Finset.univ.filter (fun i => blk i = t') := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, revBlk, t', Fin.ext_iff]; omega
          have hcore_eq : compNormCoreMat D.rev q r = compNormCoreMat D q r := by
            have hk_rev : ∀ (s : ℕ) (i j : Fin n), kBallMat s D.rev i j = kBallMat s D j i := fun s i j => by
              simp only [kBallMat, Matrix.of_apply]
              have hiff : D.rev.cumBall s i j = true ↔ D.cumBall s j i = true := by
                rw [D.rev.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
                constructor
                · rintro ⟨m, h1, h2, hw⟩; exact ⟨m, h1, h2, D.rev_hasWalk_iff hw⟩
                · rintro ⟨m, h1, h2, hw⟩
                  have hrr : D.rev.rev = D := by cases D; rfl
                  exact ⟨m, h1, h2, D.rev.rev_hasWalk_iff (by rwa [hrr])⟩
              by_cases h : D.cumBall s j i = true <;> simp [h, hiff]
            ext i j
            simp only [compNormCoreMat, Matrix.smul_apply, smul_eq_mul, compSymCoreMat_apply, compBallSymMat_apply,
              hk_rev r i j, hk_rev r j i, hk_rev (q - r) i j, hk_rev (q - r) j i]
            have ha1 : D.rev.adjMat i j = D.adjMat j i := rfl
            have ha2 : D.rev.adjMat j i = D.adjMat i j := rfl
            rw [ha1, ha2]; ring
          rw [hfilt, hcore_eq]; exact hblk_nonpos t'
        have hrev := hpos_case D.rev revBlk hrev_fwd hrev_bwd hrev_nonpos
          (φ := -phi) (by linarith) (by linarith [lt_of_le_of_ne hlo (Ne.symm h2.2)])
        simpa using (allQ_PE_rev_iff D w (-phi)).mp hrev
      · exact hpos_case D blk hchain_fwd hchain_bwd hblk_nonpos hpos (lt_of_le_of_ne hhi h2.1)

end DATG.Capstone
