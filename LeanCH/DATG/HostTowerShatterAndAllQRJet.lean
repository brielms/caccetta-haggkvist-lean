/-
  LeanCH/DATG/HostTowerShatterAndAllQRJet.lean
  Stage `§5.28` Modular Leaf Module #3 (Module 42) — Host-Tower Potential Telescoping &
  Bilateral Mass Floor (`V62` Thm 1.4, `V63` Thm 2(c)), Universal All-`q`, All-`a`
  Closed-Form Depth-`2q` Step-Circle Obstruction (`V62` Thm 3.3), Exact 3-Way `r`-Jet
  Integral Cocycle / `r`-Sync Interval Equivalence & Width-to-Depth Trimming (`V62` Thm 3.1),
  All-`q` Interval-Host Non-Singleton Depth-1 DAG Law (`V63` Thm 2(a)), Component-Collapsed &
  One-Sided Closure Biclique Nerves (`V63` Thm 1), Exact Line-Digraph One-Step Obstruction
  (`V63` Thm 4 / `W54`), and Double-Girth Bernstein Binomial Lock (`V63` Thm 5):

  - **Part 1 — Host-Tower Potential Telescoping Law & Bilateral Partition Mass Floor:**
    `hostTower_potential_telescoping_law`, `bilateral_partition_mass_floor`.
  - **Part 2 — All-`q`, All-`a` Floor Embedding & Closed-Form Depth-`2q` Step-Circle Obstruction:**
    `stepCircleDigraph`, `stepCircleDigraph_not_hasDirectedCycleLe`,
    `universal_floor_embedding_stepCircle`, `allQ_allA_stepCircle_not_hom_depth_2q`.
  - **Part 3 — Integer Bellman–Ford Potential & Exact 3-Way `r`-Jet Equivalence:**
    `integer_bellman_ford_potential`, `HasRJetIntegralCocycle`, `HasRSyncIntervals`,
    `rJet_cocycle_iff_rSync_intervals`, `rSync_intervals_width_trimming_to_hostTower`,
    `rSync_intervals_pred_implies_no_strict_test`.
  - **Part 4 — All-`q` Interval-Host Non-Singleton Depth-1 DAG Law:**
    `intervalHost_nonSingleton_depth1_dag`.
  - **Part 5 — Rota–Möbius Intersection Nerve, Additive Impossibility, & One-Sided Closure Nerve:**
    `rotaMobiusWeights`, `intersectionNerve_exact_factorization`,
    `connected_weights_additive_impossibility`, `oneSided_closure_nerve_farkas_bound`.
  - **Part 6 — Exact Line-Digraph One-Step Obstruction & Double-Girth Bernstein Binomial Lock:**
    `lineDigraph_beta_le_inv_girth`, `activeHost_lineDigraph_iso_self`,
    `coupled_doubleGirth_bernstein_binomial_lock`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.NerveCollapseSpinAndJetCocycle

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Universal Host-Tower Potential Telescoping & Bilateral Mass Floor
    ========================================================================== -/

/-- **Universal All-`q`, All-`k` Host-Tower Potential Telescoping Law (`V62` Thm 1.4):**
    For ANY finite family of nonempty left/right pairs `(T_i, U_i)` (`i : Fin h`) in `Fin n`
    and ANY real potential `f : Fin n → ℝ`, define `Φ_f(i) := max_{T_i} f`,
    `Ψ_f(i) := min_{U_i} f`, and `g_f(i) := Ψ_f(i) - Φ_f(i)`. Then:
    1. On every arc `(U_i ∩ T_j).Nonempty`, `g_f(i) ≤ Φ_f(j) - Φ_f(i)` and `g_f(j) ≤ Ψ_f(j) - Ψ_f(i)`.
    2. Around every closed `m`-walk (`m > 0`), `∑_t g_f(γ_t) ≤ 0`.
    3. The induced subgraph `{i | 0 < g_f(i)}` is a pure DAG (no closed walks of length `≥ 1`).
    4. Every closed walk in `{i | 0 ≤ g_f(i)}` is trapped in a single constant level
       `Φ_f = Ψ_f ≡ c` with `g_f ≡ 0` and every witness `w ∈ U_{γ_t} ∩ T_{γ_{t+1}}` obeying `f w = c`. -/
theorem hostTower_potential_telescoping_law {n h : ℕ}
    (T U : Fin h → Finset (Fin n))
    (hT : ∀ i : Fin h, (T i).Nonempty) (hU : ∀ i : Fin h, (U i).Nonempty)
    (f : Fin n → ℝ) :
    let Φ : Fin h → ℝ := fun i => (T i).sup' (hT i) f
    let Ψ : Fin h → ℝ := fun i => (U i).inf' (hU i) f
    let g : Fin h → ℝ := fun i => Ψ i - Φ i
    (∀ i j : Fin h, (U i ∩ T j).Nonempty → g i ≤ Φ j - Φ i ∧ g j ≤ Ψ j - Ψ i) ∧
    (∀ {m : ℕ} (hm : 0 < m) (γ : Fin m → Fin h),
      (∀ t : Fin m, (U (γ t) ∩ T (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩)).Nonempty) →
      ∑ t : Fin m, g (γ t) ≤ 0) ∧
    (∀ {m : ℕ} (hm : 0 < m) (γ : Fin m → Fin h),
      (∀ t : Fin m, (U (γ t) ∩ T (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩)).Nonempty) →
      ¬∀ t : Fin m, 0 < g (γ t)) ∧
    (∀ {m : ℕ} (hm : 0 < m) (γ : Fin m → Fin h),
      (∀ t : Fin m, (U (γ t) ∩ T (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩)).Nonempty) →
      (∀ t : Fin m, 0 ≤ g (γ t)) →
      ∃ c : ℝ, ∀ t : Fin m, g (γ t) = 0 ∧ Φ (γ t) = c ∧ Ψ (γ t) = c ∧
        ∀ w ∈ U (γ t) ∩ T (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩), f w = c) := by
  intro Φ Ψ g
  have harc : ∀ i j : Fin h, (U i ∩ T j).Nonempty → g i ≤ Φ j - Φ i ∧ g j ≤ Ψ j - Ψ i := by
    rintro i j ⟨w, hw⟩
    have hwU : w ∈ U i := (Finset.mem_inter.mp hw).1
    have hwT : w ∈ T j := (Finset.mem_inter.mp hw).2
    have h1 : Ψ i ≤ f w := Finset.inf'_le f hwU
    have h2 : f w ≤ Φ j := Finset.le_sup' f hwT
    dsimp only [g]; constructor <;> linarith
  have htel_sum : ∀ {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ),
      ∑ t : Fin m, (a ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩ - a t) = 0 := by
    intro m hm a
    rw [Finset.sum_sub_distrib]
    let σ : Fin m → Fin m := fun t => ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩
    have hbij : Function.Bijective σ := by
      refine (Fintype.bijective_iff_injective_and_card σ).mpr ⟨fun x y hxy => Fin.ext ?_, rfl⟩
      have hv := congrArg Fin.val hxy; dsimp [σ] at hv
      have hx := x.isLt; have hy := y.isLt
      by_cases hx1 : x.val + 1 < m <;> by_cases hy1 : y.val + 1 < m
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hv; omega
      · rw [Nat.mod_eq_of_lt hx1, show y.val + 1 = m by omega, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt hy1, show x.val + 1 = m by omega, Nat.mod_self] at hv; omega
      · omega
    rw [Fintype.sum_bijective σ hbij _ _ (fun _ => rfl), sub_self]
  have hcyc : ∀ {m : ℕ} (hm : 0 < m) (γ : Fin m → Fin h),
      (∀ t : Fin m, (U (γ t) ∩ T (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩)).Nonempty) →
      ∑ t : Fin m, g (γ t) ≤ 0 := fun {m} hm γ hwalk => by
    calc ∑ t : Fin m, g (γ t)
        ≤ ∑ t : Fin m, (Φ (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) - Φ (γ t)) :=
          Finset.sum_le_sum fun t _ => (harc _ _ (hwalk t)).1
      _ = 0 := htel_sum hm (fun t => Φ (γ t))
  refine ⟨harc, hcyc, fun {m} hm γ hwalk hpos => ?_, fun {m} hm γ hwalk hnn => ?_⟩
  · have hsum_pos : 0 < ∑ t : Fin m, g (γ t) :=
      Finset.sum_pos (fun t _ => hpos t) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    linarith [hcyc hm γ hwalk]
  · have hsum0 : ∑ t : Fin m, g (γ t) = 0 :=
      le_antisymm (hcyc hm γ hwalk) (Finset.sum_nonneg fun t _ => hnn t)
    have hg0 : ∀ t : Fin m, g (γ t) = 0 := fun t =>
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hnn s).mp hsum0 t (Finset.mem_univ t)
    have hstep_le : ∀ t : Fin m, Φ (γ t) ≤ Φ (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) := fun t => by
      have h1 := (harc _ _ (hwalk t)).1; linarith [hg0 t]
    have hstep_eq : ∀ t : Fin m, Φ (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) = Φ (γ t) := by
      have hdiff0 : ∑ t : Fin m, (Φ (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) - Φ (γ t)) = 0 :=
        htel_sum hm (fun t => Φ (γ t))
      intro t
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => by linarith [hstep_le s]).mp hdiff0 t (Finset.mem_univ t)
      linarith
    have hconst : ∀ (k : ℕ) (hk : k < m), Φ (γ ⟨k, hk⟩) = Φ (γ ⟨0, hm⟩) := fun k => by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          have h1 := hstep_eq ⟨k, by omega⟩
          have hmod : (⟨(k + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨k + 1, hk⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hk)
          rw [hmod] at h1; exact h1.trans (ih (by omega))
    refine ⟨Φ (γ ⟨0, hm⟩), fun t => ?_⟩
    have hΦt : Φ (γ t) = Φ (γ ⟨0, hm⟩) := hconst t.val t.isLt
    have hΨt : Ψ (γ t) = Φ (γ ⟨0, hm⟩) := by have := hg0 t; dsimp only [g] at this; linarith
    refine ⟨hg0 t, hΦt, hΨt, fun w hw => ?_⟩
    have hwU := (Finset.mem_inter.mp hw).1
    have hwT := (Finset.mem_inter.mp hw).2
    have hlo : Ψ (γ t) ≤ f w := Finset.inf'_le f hwU
    have hhi : f w ≤ Φ (γ ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) := Finset.le_sup' f hwT
    have hnext := hconst ((t.val + 1) % m) (Nat.mod_lt _ hm)
    linarith

/-- **Bilateral Partition Mass Floor (`V63` Thm 2(c)(3)):**
    For ANY finite nonempty digraph `G`, positive equilibrium `A x = 1, Aᵀ p = 1`
    (`x, p ≥ 0`, `∑ x = ∑ p = s`), partition `P ⊆ univ` (`Q := univ \ P`), and `0 ≤ b < 1`:
    if `G[Q]` admits no strict `b`-test (in forward AND reverse directions), then
    BOTH `x` and `p` place mass at least `(1 - b * s) / (1 - b)` on `P`! -/
theorem bilateral_partition_mass_floor {n : ℕ} (hn : 0 < n) (G : OrientedDigraph n)
    (x p : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 ≤ p i)
    (hAx : G.adjMat.mulVec x = fun _ => 1) (hAp : G.adjMat.transpose.mulVec p = fun _ => 1)
    (s b : ℝ) (hsx : ∑ i : Fin n, x i = s) (hsp : ∑ i : Fin n, p i = s)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (P : Finset (Fin n))
    (hnoQ : let Q := Finset.univ \ P
      let H := inducedDigraph G (fun i : Fin Q.card => (Q.equivFin.symm i).1)
      (∀ w : Fin Q.card → ℝ, ¬PassesStrictTest H.adjMat b w) ∧
      (∀ w : Fin Q.card → ℝ, ¬PassesStrictTest H.adjMat.transpose b w)) :
    (1 - b * s) / (1 - b) ≤ ∑ i ∈ P, x i ∧ (1 - b * s) / (1 - b) ≤ ∑ i ∈ P, p i := by
  let Q : Finset (Fin n) := Finset.univ \ P
  let eQ : Fin Q.card ≃ Q := Q.equivFin.symm
  let H : OrientedDigraph Q.card := inducedDigraph G (fun i => (eQ i).1)
  have h1s : 1 ≤ s := by
    have h0 := congrFun hAx ⟨0, hn⟩
    simp only [Matrix.mulVec, dotProduct] at h0
    have hle : ∑ j : Fin n, G.adjMat ⟨0, hn⟩ j * x j ≤ ∑ j : Fin n, x j :=
      Finset.sum_le_sum fun j _ => by
        have hA1 : G.adjMat ⟨0, hn⟩ j ≤ 1 := by dsimp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
        nlinarith [hx j]
    linarith
  have hcore : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ),
      (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) →
      (∀ i, 0 ≤ z i) →
      M.mulVec z = (fun _ => 1) →
      ∑ i : Fin n, z i = s →
      (∀ w : Fin Q.card → ℝ, ¬PassesStrictTest (M.submatrix (fun i => (eQ i).1) (fun j => (eQ j).1)) b w) →
      (1 - b * s) / (1 - b) ≤ ∑ i ∈ P, z i := by
    intro M z hM01 hz hMz hsz hno
    by_cases hQe : Q.card = 0
    · have hQ0 : Q = ∅ := Finset.card_eq_zero.mp hQe
      have hPu : P = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]
        by_contra hiP
        have : i ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiP⟩
        rw [hQ0] at this; exact Finset.notMem_empty i this
      rw [hPu, hsz, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - b)]
      nlinarith
    · have hQpos : 0 < Q.card := Nat.pos_of_ne_zero hQe
      let MQ := M.submatrix (fun i : Fin Q.card => (eQ i).1) (fun j : Fin Q.card => (eQ j).1)
      rcases exists_dual_or_strict_primal hQpos (MQ - b • allOnesMat Q.card) with
        ⟨y, hy_nn, hy_sum, hy_le⟩ | ⟨w, hw_nn, hw_sum, hw_pos⟩
      · -- Pair `y` on `Q` with `(M z)_i = 1`!
        have hcol : ∀ j : Fin Q.card, (MQ.transpose.mulVec y) j ≤ b := fun j => by
          have hj := hy_le j
          have hrew : ((MQ - b • allOnesMat Q.card).transpose.mulVec y) j =
              (MQ.transpose.mulVec y) j - b := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
              Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one,
              sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sum]
          linarith
        have h1eq : (1 : ℝ) = ∑ i : Fin Q.card, y i * (M.mulVec z) (eQ i).1 := by
          simp_rw [congrFun hMz, mul_one]; exact hy_sum.symm
        have hsplit : ∑ i : Fin Q.card, y i * (M.mulVec z) (eQ i).1 =
            (∑ j ∈ P, (∑ i : Fin Q.card, y i * M (eQ i).1 j) * z j) +
            (∑ j ∈ Q, (∑ i : Fin Q.card, y i * M (eQ i).1 j) * z j) := by
          have h1 : ∀ i : Fin Q.card, y i * (M.mulVec z) (eQ i).1 =
              ∑ j : Fin n, y i * M (eQ i).1 j * z j := fun i => by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          have h2 : ∑ j : Fin n, ∑ i : Fin Q.card, y i * M (eQ i).1 j * z j =
              ∑ j : Fin n, (∑ i : Fin Q.card, y i * M (eQ i).1 j) * z j :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          rw [h2]
          have hdisj : Disjoint P Q := disjoint_sdiff_self_right
          have hu : P ∪ Q = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ P)
          rw [← hu, Finset.sum_union hdisj]
        have hP_le : ∑ j ∈ P, (∑ i : Fin Q.card, y i * M (eQ i).1 j) * z j ≤ ∑ j ∈ P, z j :=
          Finset.sum_le_sum fun j _ => by
            have hcoef : ∑ i : Fin Q.card, y i * M (eQ i).1 j ≤ 1 := by
              calc _ ≤ ∑ i : Fin Q.card, y i * 1 :=
                    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM01 _ _).2 (hy_nn i)
                _ = 1 := by simp [hy_sum]
            nlinarith [hz j]
        have hQ_le : ∑ j ∈ Q, (∑ i : Fin Q.card, y i * M (eQ i).1 j) * z j ≤ b * ∑ j ∈ Q, z j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have hcoef : ∑ i : Fin Q.card, y i * M (eQ i).1 j ≤ b := by
            have hjj := hcol (eQ.symm ⟨j, hj⟩)
            have heq : (MQ.transpose.mulVec y) (eQ.symm ⟨j, hj⟩) = ∑ i : Fin Q.card, y i * M (eQ i).1 j := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, MQ, Matrix.submatrix_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hv : (eQ (eQ.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (eQ.apply_symm_apply ⟨j, hj⟩)
              rw [hv, mul_comm]
            linarith
          nlinarith [hz j]
        have hPQ_sum : (∑ j ∈ P, z j) + (∑ j ∈ Q, z j) = s := by
          have hdisj : Disjoint P Q := disjoint_sdiff_self_right
          have hu : P ∪ Q = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ P)
          rw [← Finset.sum_union hdisj, hu, hsz]
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - b)]
        nlinarith
      · exfalso
        refine hno w ⟨⟨hw_nn, hw_sum⟩, fun i _ => ?_⟩
        have hi := hw_pos i
        have hrew : ((MQ - b • allOnesMat Q.card).mulVec w) i = (MQ.mulVec w) i - b := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, allOnesMat,
            Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
        linarith
  have hG01 : ∀ i j : Fin n, 0 ≤ G.adjMat i j ∧ G.adjMat i j ≤ 1 := fun i j => by
    dsimp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
  have hsub_eq : G.adjMat.submatrix (fun i => (eQ i).1) (fun j => (eQ j).1) = H.adjMat := by
    ext i j; simp [H, inducedDigraph, OrientedDigraph.adjMat]
  have hsubT_eq : G.adjMat.transpose.submatrix (fun i => (eQ i).1) (fun j => (eQ j).1) = H.adjMat.transpose := by
    ext i j; simp [H, inducedDigraph, OrientedDigraph.adjMat]
  exact ⟨hcore G.adjMat x hG01 hx hAx hsx (hsub_eq ▸ hnoQ.1),
    hcore G.adjMat.transpose p (fun i j => hG01 j i) hp hAp hsp (hsubT_eq ▸ hnoQ.2)⟩

/-! ==========================================================================
    Part 2 — All-`q`, All-`a` Floor Embedding & Depth-`2q` Step-Circle Obstruction
    ========================================================================== -/

/-- The extremal `q`-free step-circle circulant `F_a(q) = C_{qa + 1}^{1, ..., a}` (`V62` §3.3). -/
def stepCircleDigraph (q a : ℕ) (hq : 2 ≤ q) (_ha : 1 ≤ a) : OrientedDigraph (q * a + 1) where
  adj := fun i j =>
    let n := q * a + 1
    let d := (j.val + n - i.val) % n
    decide (1 ≤ d ∧ d ≤ a)
  irrefl := fun i => by
    simp only [decide_eq_false_iff_not]
    have h : (i.val + (q * a + 1) - i.val) % (q * a + 1) = 0 := by
      rw [show i.val + (q * a + 1) - i.val = q * a + 1 by omega, Nat.mod_self]
    rw [h]; omega
  antisymm := fun i j hij => by
    simp only [decide_eq_true_eq] at hij
    simp only [decide_eq_false_iff_not]
    intro hji
    have hi := i.isLt; have hj := j.isLt
    have hsum : ((j.val + (q * a + 1) - i.val) % (q * a + 1) +
        (i.val + (q * a + 1) - j.val) % (q * a + 1)) % (q * a + 1) = 0 := by
      rw [← Nat.add_mod, show (j.val + (q * a + 1) - i.val) + (i.val + (q * a + 1) - j.val) = 2 * (q * a + 1) by omega,
        Nat.mul_mod_left]
    have hpos : 2 ≤ (j.val + (q * a + 1) - i.val) % (q * a + 1) +
        (i.val + (q * a + 1) - j.val) % (q * a + 1) := by omega
    have hlt : (j.val + (q * a + 1) - i.val) % (q * a + 1) +
        (i.val + (q * a + 1) - j.val) % (q * a + 1) < q * a + 1 := by
      have h2a : 2 * a ≤ q * a := Nat.mul_le_mul_right a hq
      omega
    rw [Nat.mod_eq_of_lt hlt] at hsum; omega

/-- Every step-circle `F_a(q) = C_{qa+1}^{1..a}` (`q ≥ 2, a ≥ 1`) is `QFree(q)`. -/
theorem stepCircleDigraph_not_hasDirectedCycleLe (q a : ℕ) (hq : 2 ≤ q) (ha : 1 ≤ a) :
    ¬(stepCircleDigraph q a hq ha).hasDirectedCycleLe q := by
  rintro ⟨L, hL1, hLq, v, hw⟩
  have hadv : ∀ (t : ℕ) (x y : Fin (q * a + 1)), (stepCircleDigraph q a hq ha).hasWalk t x y →
      ∃ s : ℕ, t ≤ s ∧ s ≤ t * a ∧ y.val = (x.val + s) % (q * a + 1) := by
    intro t; induction t with
    | zero =>
        intro x y h; change x = y at h; subst h
        exact ⟨0, le_rfl, Nat.zero_le _, (Nat.mod_eq_of_lt x.isLt).symm⟩
    | succ t ih =>
        intro x y ⟨z, hxz, hzy⟩
        obtain ⟨s, hs1, hs2, hz⟩ := ih z y hzy
        have hd : 1 ≤ (z.val + (q * a + 1) - x.val) % (q * a + 1) ∧
            (z.val + (q * a + 1) - x.val) % (q * a + 1) ≤ a :=
          decide_eq_true_iff.mp hxz
        set d := (z.val + (q * a + 1) - x.val) % (q * a + 1)
        have hz_mod : z.val = (x.val + d) % (q * a + 1) := by
          have hx := x.isLt; have hzz := z.isLt
          by_cases hle : x.val ≤ z.val
          · have hd_eq : d = z.val - x.val := by
              dsimp only [d]
              rw [show z.val + (q * a + 1) - x.val = (z.val - x.val) + (q * a + 1) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hd_eq, show x.val + (z.val - x.val) = z.val by omega, Nat.mod_eq_of_lt hzz]
          · have hd_eq : d = z.val + (q * a + 1) - x.val := by
              dsimp only [d]; rw [Nat.mod_eq_of_lt (by omega)]
            rw [hd_eq, show x.val + (z.val + (q * a + 1) - x.val) = z.val + (q * a + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hzz]
        refine ⟨d + s, by omega, by nlinarith, ?_⟩
        rw [hz, hz_mod, Nat.mod_add_mod, add_assoc]
  obtain ⟨s, hs1, hs2, hmod⟩ := hadv L v v hw
  have hs_lt : s < q * a + 1 := by
    have : L * a ≤ q * a := Nat.mul_le_mul_right a hLq
    omega
  have hv := v.isLt
  by_cases hlt : v.val + s < q * a + 1
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · rw [show v.val + s = (v.val + s - (q * a + 1)) + (q * a + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- **Universal Floor-Embedding `F_q(q) ↪ F_a(q)` (`V62` Lem 3.3A):**
    For ALL `q ≥ 3` and ALL `a ≥ q`, `j ↦ ⌊j(qa+1)/(q²+1)⌋` is an injective digraph homomorphism
    `stepCircleDigraph q q ↪ stepCircleDigraph q a`! -/
theorem universal_floor_embedding_stepCircle {q a : ℕ} (hq : 3 ≤ q) (ha : q ≤ a) :
    ∃ φ : DigraphHom (stepCircleDigraph q q (by omega) (by omega))
      (stepCircleDigraph q a (by omega) (by omega)), Function.Injective φ.map := by
  set N := q * q + 1
  set M := q * a + 1
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hNM : N ≤ M := by dsimp [N, M]; nlinarith
  let f : Fin N → Fin M := fun j =>
    ⟨(j.val * M) / N, Nat.div_lt_of_lt_mul (by nlinarith [j.isLt])⟩
  have hf_diff : ∀ i j : Fin N,
      let s := (j.val + N - i.val) % N
      1 ≤ s → s ≤ q →
      let d := ((f j).val + M - (f i).val) % M
      1 ≤ d ∧ d ≤ a := by
    intro i j s hs1 hsq
    set q1 := (i.val * M) / N
    set r1 := (i.val * M) % N
    set q2 := (j.val * M) / N
    set r2 := (j.val * M) % N
    have hdiv1 : q1 * N + r1 = i.val * M := by
      have := Nat.div_add_mod (i.val * M) N; dsimp [q1, r1]; linarith
    have hdiv2 : q2 * N + r2 = j.val * M := by
      have := Nat.div_add_mod (j.val * M) N; dsimp [q2, r2]; linarith
    have hr1 : r1 < N := Nat.mod_lt _ hN_pos
    have hr2 : r2 < N := Nat.mod_lt _ hN_pos
    have hq1_lt : q1 < M := (f i).isLt
    have hq2_lt : q2 < M := (f j).isLt
    have hup : s * M + r1 < (a + 1) * N + r2 := by
      have h1 : s * M ≤ q * M := Nat.mul_le_mul_right M hsq
      have h2 : q * M + (N - 1) < (a + 1) * N := by dsimp [N, M]; nlinarith
      omega
    have hlo : 1 ≤ s * M + r1 - r2 := by
      have h1 : M ≤ s * M := Nat.le_mul_of_pos_left M (by omega)
      omega
    have hi_lt := i.isLt; have hj_lt := j.isLt
    by_cases hle : i.val ≤ j.val
    · have hs_eq : s = j.val - i.val := by
        dsimp only [s]; rw [show j.val + N - i.val = (j.val - i.val) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hq_le : q1 ≤ q2 := Nat.div_le_div_right (Nat.mul_le_mul_right M hle)
      have hmul_eq : (q2 - q1) * N + r2 = s * M + r1 := by
        have : j.val * M = i.val * M + s * M := by rw [← add_mul, hs_eq, Nat.add_sub_of_le hle]
        have : (q2 - q1) * N + q1 * N = q2 * N := by rw [← add_mul, Nat.sub_add_cancel hq_le]
        linarith
      have hq21_pos : 1 ≤ q2 - q1 := by
        by_contra h0
        have hz : q2 - q1 = 0 := by omega
        rw [hz, zero_mul, zero_add] at hmul_eq; omega
      have hq21_le : q2 - q1 ≤ a := by
        by_contra hgt
        have hge : (a + 1) * N ≤ (q2 - q1) * N := Nat.mul_le_mul_right N (by omega)
        omega
      have ha_lt_M : a < M := by dsimp [M]; nlinarith
      have hd_eq : ((f j).val + M - (f i).val) % M = q2 - q1 := by
        change (q2 + M - q1) % M = q2 - q1
        rw [show q2 + M - q1 = (q2 - q1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd_eq]; exact ⟨hq21_pos, hq21_le⟩
    · have hs_eq : s = j.val + N - i.val := by
        dsimp only [s]; rw [Nat.mod_eq_of_lt (by omega)]
      have hq1_le : q1 ≤ q2 + M := le_trans (le_of_lt hq1_lt) (Nat.le_add_left M q2)
      have hmul_eq : (q2 + M - q1) * N + r2 = s * M + r1 := by
        have h1 : j.val * M + N * M = i.val * M + s * M := by
          rw [← add_mul, ← add_mul, hs_eq]; congr 1; omega
        have h2 : (q2 + M - q1) * N + q1 * N = q2 * N + M * N := by
          rw [← add_mul, Nat.sub_add_cancel hq1_le, add_mul]
        linarith
      have hq21_pos : 1 ≤ q2 + M - q1 := by
        by_contra h0
        have hz : q2 + M - q1 = 0 := by omega
        rw [hz, zero_mul, zero_add] at hmul_eq; omega
      have hq21_le : q2 + M - q1 ≤ a := by
        by_contra hgt
        have hge : (a + 1) * N ≤ (q2 + M - q1) * N := Nat.mul_le_mul_right N (by omega)
        omega
      have ha_lt_M : a < M := by dsimp [M]; nlinarith
      have hd_eq : ((f j).val + M - (f i).val) % M = q2 + M - q1 := by
        change (q2 + M - q1) % M = q2 + M - q1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hd_eq]; exact ⟨hq21_pos, hq21_le⟩
  refine ⟨⟨f, fun i j hij => ?_⟩, fun i j hij => Fin.ext ?_⟩
  · have h := decide_eq_true_iff.mp hij
    exact decide_eq_true_iff.mpr (hf_diff i j h.1 h.2)
  · have hv := congrArg Fin.val hij
    change (i.val * M) / N = (j.val * M) / N at hv
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hv.symm (Ne.symm hne) (by omega)
    have hge : i.val * M + N ≤ j.val * M := by
      have : (i.val + 1) * M ≤ j.val * M := Nat.mul_le_mul_right M (by omega)
      nlinarith
    have hlt_div : (i.val * M) / N + 1 ≤ (j.val * M) / N := by
      calc (i.val * M) / N + 1 = (i.val * M + N) / N := (Nat.add_div_right _ hN_pos).symm
        _ ≤ (j.val * M) / N := Nat.div_le_div_right hge
    omega

/-- Local extensionality lemma for `WalkK`. -/
private lemma m42_walkK_ext {n k : ℕ} {F : OrientedDigraph n} {w₁ w₂ : WalkK F k}
    (h : w₁.vert = w₂.vert) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [WalkK.mk.injEq]; exact h

/-- Helper: cyclic prefix sum of a Boolean step word (`false ↦ 1`, `true ↦ a`) over `Fin L`. -/
private def stepWordPrefix (a L : ℕ) (u : Fin L → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => stepWordPrefix a L u t + if h : t < L then (if u ⟨t, h⟩ then a else 1) else 0

private lemma stepWordPrefix_succ {a L : ℕ} (u : Fin L → Bool) (t : ℕ) (ht : t < L) :
    stepWordPrefix a L u (t + 1) = stepWordPrefix a L u t + (if u ⟨t, ht⟩ then a else 1) := by
  simp [stepWordPrefix, ht]

/-- Helper: construct a closed `WalkK` in `stepCircleDigraph q a` from a Bool word `u` whose
    total step sum is divisible by `n = q * a + 1`. -/
private def stepWordWalk {q a L : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (u : Fin L → Bool)
    (_hsum_dvd : (q * a + 1) ∣ stepWordPrefix a L u L) (x : Fin (q * a + 1)) :
    WalkK (stepCircleDigraph q a hq ha) L where
  vert := fun i => ⟨(x.val + stepWordPrefix a L u i.val) % (q * a + 1), Nat.mod_lt _ (by omega)⟩
  step := fun i => by
    simp only [stepCircleDigraph, decide_eq_true_eq]
    have hi := i.isLt
    have hstep_val : stepWordPrefix a L u (i.val + 1) =
        stepWordPrefix a L u i.val + (if u i then a else 1) := by
      simpa using stepWordPrefix_succ (a := a) u i.val hi
    have h1a : 1 ≤ (if u i then a else 1) ∧ (if u i then a else 1) ≤ a := by
      split_ifs <;> omega
    have hlt_n : (if u i then a else 1) < q * a + 1 := by
      have : a ≤ q * a := Nat.le_mul_of_pos_left a (by omega)
      omega
    have hmod_eq : (((x.val + stepWordPrefix a L u i.succ.val) % (q * a + 1)) + (q * a + 1) -
        (x.val + stepWordPrefix a L u i.castSucc.val) % (q * a + 1)) % (q * a + 1) =
        (if u i then a else 1) := by
      set A := (x.val + stepWordPrefix a L u i.val) % (q * a + 1)
      set d := if u i then a else 1
      have hA : A < q * a + 1 := Nat.mod_lt _ (by omega)
      have hB : (x.val + stepWordPrefix a L u i.succ.val) % (q * a + 1) = (A + d) % (q * a + 1) := by
        change (x.val + stepWordPrefix a L u (i.val + 1)) % (q * a + 1) = (A + d) % (q * a + 1)
        rw [hstep_val, ← add_assoc, Nat.add_mod]
        change (A + d % (q * a + 1)) % (q * a + 1) = (A + d) % (q * a + 1)
        rw [Nat.mod_eq_of_lt hlt_n]
      change ((x.val + stepWordPrefix a L u i.succ.val) % (q * a + 1) + (q * a + 1) - A) % (q * a + 1) = d
      rw [hB]
      by_cases hAd : A + d < q * a + 1
      · rw [Nat.mod_eq_of_lt hAd, show A + d + (q * a + 1) - A = d + (q * a + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt_n]
      · have hmod1 : (A + d) % (q * a + 1) = A + d - (q * a + 1) := by
          have h1 : (A + d) % (q * a + 1) = ((A + d - (q * a + 1)) + (q * a + 1)) % (q * a + 1) :=
            congrArg (· % (q * a + 1)) (by omega)
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, show A + d - (q * a + 1) + (q * a + 1) - A = d by omega, Nat.mod_eq_of_lt hlt_n]
    exact hmod_eq ▸ h1a

private lemma stepWordWalk_closed {q a L : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (u : Fin L → Bool)
    (hsum_dvd : (q * a + 1) ∣ stepWordPrefix a L u L) (x : Fin (q * a + 1)) :
    (stepWordWalk hq ha u hsum_dvd x).vert ⟨L, Nat.lt_succ_self L⟩ =
      (stepWordWalk hq ha u hsum_dvd x).vert 0 := by
  apply Fin.ext
  obtain ⟨k, hk⟩ := hsum_dvd
  change (x.val + stepWordPrefix a L u L) % (q * a + 1) = (x.val + 0) % (q * a + 1)
  rw [hk, add_zero, Nat.add_mul_mod_self_left]

/-- Exact step-sum formula: summing `periodicWindowCount (stepWordWalk x u) e` over all `x : Fin n`
    counts exactly the positions `j : Fin L` whose cyclic `(q+1)`-window matches `e`'s pattern! -/
private lemma sum_periodicWindowCount_stepWord {q a L : ℕ} (hq : 2 ≤ q) (ha : 2 ≤ a) (hL : 0 < L)
    (u : Fin L → Bool) (hsum_dvd : (q * a + 1) ∣ stepWordPrefix a L u L)
    (e : WalkK (stepCircleDigraph q a hq (by omega)) (q + 1)) :
    let n := q * a + 1
    let pat : Fin (q + 1) → Bool := fun i =>
      decide ((e.vert i.succ).val = ((e.vert i.castSucc).val + a) % n)
    (∀ i : Fin (q + 1), (e.vert i.succ).val = ((e.vert i.castSucc).val + (if pat i then a else 1)) % n) →
    ∑ x : Fin n, (periodicWindowCount (stepWordWalk hq (by omega) u hsum_dvd x) hL
      (stepWordWalk_closed hq (by omega) u hsum_dvd x) e : ℝ) =
    ((Finset.univ.filter fun j : Fin L =>
      ∀ i : Fin (q + 1), u ⟨(j.val + i.val) % L, Nat.mod_lt _ hL⟩ = pat i).card : ℝ) := by
  intro n pat he_pat
  have hn_pos : 0 < n := by dsimp [n]; omega
  have ha_lt_n : a < n := by dsimp [n]; nlinarith
  have hstep_uniq : ∀ (x : Fin n) (b₁ b₂ : Bool),
      (x.val + (if b₁ then a else 1)) % n = (x.val + (if b₂ then a else 1)) % n → b₁ = b₂ := by
    intro x b₁ b₂ h
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
    · exfalso
      have h1 : (1 : ℕ) % n = a % n := by
        have hZ : (((x.val + 1 : ℕ) : ℤ)) % (n : ℤ) = (((x.val + a : ℕ) : ℤ)) % (n : ℤ) := by exact_mod_cast h
        have hsub := Int.ModEq.add_left (-(x.val : ℤ)) hZ
        have hm : (1 : ℤ) % (n : ℤ) = (a : ℤ) % (n : ℤ) := by simpa [Int.ModEq, add_assoc] using hsub
        exact_mod_cast hm
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt ha_lt_n] at h1; omega
    · exfalso
      have h1 : a % n = 1 % n := by
        have hZ : (((x.val + a : ℕ) : ℤ)) % (n : ℤ) = (((x.val + 1 : ℕ) : ℤ)) % (n : ℤ) := by exact_mod_cast h
        have hsub := Int.ModEq.add_left (-(x.val : ℤ)) hZ
        have hm : (a : ℤ) % (n : ℤ) = (1 : ℤ) % (n : ℤ) := by simpa [Int.ModEq, add_assoc] using hsub
        exact_mod_cast hm
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt ha_lt_n] at h1; omega
  -- Helper: periodic step of `stepWordWalk x u` from `t` to `t+1` advances by `u (t % L)`.
  have hper_step : ∀ (x : Fin n) (t : ℕ),
      ((stepWordWalk hq (by omega) u hsum_dvd x).vert ⟨(t + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val =
      (((stepWordWalk hq (by omega) u hsum_dvd x).vert ⟨t % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val +
        (if u ⟨t % L, Nat.mod_lt _ hL⟩ then a else 1)) % n := by
    intro x t
    set r := t % L
    have hr : r < L := Nat.mod_lt _ hL
    have hstep := stepWordPrefix_succ (a := a) u r hr
    by_cases hlast : r + 1 < L
    · have hmod : (t + 1) % L = r + 1 := by
        rw [Nat.add_mod]
        have h1 : (r + 1 % L) % L = r + 1 := by
          by_cases hL1 : 1 < L
          · rw [Nat.mod_eq_of_lt hL1, Nat.mod_eq_of_lt hlast]
          · omega
        exact h1
      change (x.val + stepWordPrefix a L u ((t + 1) % L)) % n =
        ((x.val + stepWordPrefix a L u r) % n + (if u ⟨r, hr⟩ then a else 1)) % n
      rw [hmod, hstep, ← add_assoc, Nat.mod_add_mod]
    · have hrL : r + 1 = L := by omega
      have hmod : (t + 1) % L = 0 := by
        rw [Nat.add_mod]
        by_cases hL1 : 1 < L
        · rw [Nat.mod_eq_of_lt hL1, hrL, Nat.mod_self]
        · have hL_eq : L = 1 := by omega
          subst hL_eq; simp [Nat.mod_one]
      change (x.val + stepWordPrefix a L u ((t + 1) % L)) % n =
        ((x.val + stepWordPrefix a L u r) % n + (if u ⟨r, hr⟩ then a else 1)) % n
      rw [hmod, show stepWordPrefix a L u 0 = 0 from rfl, add_zero, Nat.mod_add_mod, add_assoc, ← hstep, hrL]
      obtain ⟨k, hk⟩ := hsum_dvd
      change x.val % n = (x.val + stepWordPrefix a L u L) % n
      rw [hk, Nat.add_mul_mod_self_left]
  -- Equivalence: `periodicWindow (stepWordWalk x u) (q+1) j = e` iff starting vertex & all `q+1` steps match.
  have hwin_iff : ∀ (x : Fin n) (j : Fin L),
      periodicWindow (stepWordWalk hq (by omega) u hsum_dvd x) hL
        (stepWordWalk_closed hq (by omega) u hsum_dvd x) (q + 1) j.val = e ↔
      ((x.val + stepWordPrefix a L u j.val) % n = (e.vert 0).val ∧
        ∀ i : Fin (q + 1), u ⟨(j.val + i.val) % L, Nat.mod_lt _ hL⟩ = pat i) := by
    intro x j
    constructor
    · intro heq
      have hv0 : ((periodicWindow (stepWordWalk hq (by omega) u hsum_dvd x) hL
          (stepWordWalk_closed hq (by omega) u hsum_dvd x) (q + 1) j.val).vert 0).val = (e.vert 0).val := by
        rw [heq]
      have hj0 : (j.val + 0) % L = j.val := by rw [add_zero, Nat.mod_eq_of_lt j.isLt]
      have hstart : (x.val + stepWordPrefix a L u j.val) % n = (e.vert 0).val := by
        simpa [periodicWindow, stepWordWalk, Nat.mod_eq_of_lt j.isLt] using hv0
      refine ⟨hstart, fun i => ?_⟩
      have h1 := hper_step x (j.val + i.val)
      have hcur : ((stepWordWalk hq (by omega) u hsum_dvd x).vert
          ⟨(j.val + i.val) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val = (e.vert i.castSucc).val := by
        have := congrArg (fun w => (w.vert i.castSucc).val) heq
        simpa [periodicWindow] using this
      have hnxt : ((stepWordWalk hq (by omega) u hsum_dvd x).vert
          ⟨(j.val + i.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val = (e.vert i.succ).val := by
        have := congrArg (fun w => (w.vert i.succ).val) heq
        simpa [periodicWindow, add_assoc] using this
      rw [hcur, hnxt] at h1
      exact hstep_uniq (e.vert i.castSucc) _ _ (h1.symm.trans (he_pat i))
    · rintro ⟨hstart, hmatch⟩
      apply m42_walkK_ext; funext t
      apply Fin.ext
      -- Prove by induction on `t.val` that the `(t.val)`-th vertices match.
      have hind : ∀ (m : ℕ) (hm : m < q + 2),
          ((periodicWindow (stepWordWalk hq (by omega) u hsum_dvd x) hL
            (stepWordWalk_closed hq (by omega) u hsum_dvd x) (q + 1) j.val).vert ⟨m, hm⟩).val =
          (e.vert ⟨m, hm⟩).val := fun m => by
        induction m with
        | zero =>
            intro _
            simp only [periodicWindow, stepWordWalk, add_zero, Nat.mod_eq_of_lt j.isLt]
            exact hstart
        | succ m ihm =>
            intro hm
            have h1 := hper_step x (j.val + m)
            have hprev := ihm (by omega)
            have hcur : ((stepWordWalk hq (by omega) u hsum_dvd x).vert
                ⟨(j.val + m) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val = (e.vert ⟨m, by omega⟩).val := by
              simpa [periodicWindow] using hprev
            have hnxt : ((periodicWindow (stepWordWalk hq (by omega) u hsum_dvd x) hL
                (stepWordWalk_closed hq (by omega) u hsum_dvd x) (q + 1) j.val).vert ⟨m + 1, hm⟩).val =
              ((stepWordWalk hq (by omega) u hsum_dvd x).vert
                ⟨(j.val + m + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val := by
              simp [periodicWindow, add_assoc]
            rw [hnxt, h1, hcur, hmatch ⟨m, by omega⟩]
            exact (he_pat ⟨m, by omega⟩).symm
      exact hind t.val t.isLt
  -- Swap sums over `x : Fin n` and `j : Fin L`: for each `j`, exactly ONE `x : Fin n` matches `e.vert 0`.
  have huniq_x : ∀ j : Fin L,
      (Finset.univ.filter fun x : Fin n => (x.val + stepWordPrefix a L u j.val) % n = (e.vert 0).val).card = 1 := by
    intro j
    set s := stepWordPrefix a L u j.val % n
    have hs : s < n := Nat.mod_lt _ hn_pos
    let x0 : Fin n := ⟨((e.vert 0).val + n - s) % n, Nat.mod_lt _ hn_pos⟩
    have hx0_eq : (Finset.univ.filter fun x : Fin n => (x.val + stepWordPrefix a L u j.val) % n = (e.vert 0).val) = {x0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hmod_s : (x.val + stepWordPrefix a L u j.val) % n = (x.val + s) % n := by
        dsimp only [s]; exact (Nat.add_mod_mod x.val (stepWordPrefix a L u j.val) n).symm
      rw [hmod_s]
      constructor
      · intro hx
        apply Fin.ext
        change x.val = ((e.vert 0).val + n - s) % n
        have hlt_x := x.isLt; have hlt_e := (e.vert 0).isLt
        by_cases hxs : x.val + s < n
        · rw [Nat.mod_eq_of_lt hxs] at hx
          rw [← hx, show x.val + s + n - s = x.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_x]
        · rw [show x.val + s = (x.val + s - n) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hx
          rw [← hx, show x.val + s - n + n - s = x.val by omega, Nat.mod_eq_of_lt hlt_x]
      · intro hx; subst hx
        change (((e.vert 0).val + n - s) % n + s) % n = (e.vert 0).val
        rw [Nat.mod_add_mod]
        have hlt_e := (e.vert 0).isLt
        rw [show (e.vert 0).val + n - s + s = (e.vert 0).val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt_e]
    rw [hx0_eq, Finset.card_singleton]
  have hnat : ∑ x : Fin n, periodicWindowCount (stepWordWalk hq (by omega) u hsum_dvd x) hL
        (stepWordWalk_closed hq (by omega) u hsum_dvd x) e =
      (Finset.univ.filter fun j : Fin L =>
        ∀ i : Fin (q + 1), u ⟨(j.val + i.val) % L, Nat.mod_lt _ hL⟩ = pat i).card := by
    simp only [periodicWindowCount, hwin_iff, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : ∀ i : Fin (q + 1), u ⟨(j.val + i.val) % L, Nat.mod_lt _ hL⟩ = pat i
    · have h1 : (∑ x : Fin n, if (x.val + stepWordPrefix a L u j.val) % n = (e.vert 0).val ∧
          ∀ i : Fin (q + 1), u ⟨(j.val + i.val) % L, Nat.mod_lt _ hL⟩ = pat i then 1 else 0) =
          (Finset.univ.filter fun x : Fin n => (x.val + stepWordPrefix a L u j.val) % n = (e.vert 0).val).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => by simp [hp]
      rw [h1, huniq_x j, ite_eq_left hp]
    · simp [hp]
  exact_mod_cast hnat

/-- Helper: if `e` has any step not in `{1, a}` mod `n`, then NO `stepWordWalk` can match `e`. -/
private lemma periodicWindowCount_stepWord_eq_zero_of_bad_step {q a L : ℕ} (hq : 2 ≤ q) (ha : 2 ≤ a)
    (hL : 0 < L) (u : Fin L → Bool) (hsum_dvd : (q * a + 1) ∣ stepWordPrefix a L u L)
    (x : Fin (q * a + 1)) (e : WalkK (stepCircleDigraph q a hq (by omega)) (q + 1))
    (hbad : ¬∀ i : Fin (q + 1),
      (e.vert i.succ).val = ((e.vert i.castSucc).val +
        (if decide ((e.vert i.succ).val = ((e.vert i.castSucc).val + a) % (q * a + 1)) then a else 1)) % (q * a + 1)) :
    periodicWindowCount (stepWordWalk hq (by omega) u hsum_dvd x) hL
      (stepWordWalk_closed hq (by omega) u hsum_dvd x) e = 0 := by
  rw [periodicWindowCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ heq
  apply hbad; intro i
  have hcur : ((stepWordWalk hq (by omega) u hsum_dvd x).vert
      ⟨(j.val + i.val) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val = (e.vert i.castSucc).val := by
    have := congrArg (fun w => (w.vert i.castSucc).val) heq
    simpa [periodicWindow] using this
  have hnxt : ((stepWordWalk hq (by omega) u hsum_dvd x).vert
      ⟨(j.val + i.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val = (e.vert i.succ).val := by
    have := congrArg (fun w => (w.vert i.succ).val) heq
    simpa [periodicWindow, add_assoc] using this
  set r := (j.val + i.val) % L
  have hr : r < L := Nat.mod_lt _ hL
  have hstep := stepWordPrefix_succ (a := a) u r hr
  have hper : ((stepWordWalk hq (by omega) u hsum_dvd x).vert
      ⟨(j.val + i.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hL)⟩).val =
    (((stepWordWalk hq (by omega) u hsum_dvd x).vert
      ⟨r, Nat.lt_succ_of_lt hr⟩).val + (if u ⟨r, hr⟩ then a else 1)) % (q * a + 1) := by
    by_cases hlast : r + 1 < L
    · have hmod : (j.val + i.val + 1) % L = r + 1 := by
        rw [Nat.add_mod]
        by_cases hL1 : 1 < L
        · rw [Nat.mod_eq_of_lt hL1, Nat.mod_eq_of_lt hlast]
        · omega
      change (x.val + stepWordPrefix a L u ((j.val + i.val + 1) % L)) % (q * a + 1) =
        ((x.val + stepWordPrefix a L u r) % (q * a + 1) + (if u ⟨r, hr⟩ then a else 1)) % (q * a + 1)
      rw [hmod, hstep, ← add_assoc, Nat.mod_add_mod]
    · have hrL : r + 1 = L := by omega
      have hmod : (j.val + i.val + 1) % L = 0 := by
        rw [Nat.add_mod]
        by_cases hL1 : 1 < L
        · rw [Nat.mod_eq_of_lt hL1, hrL, Nat.mod_self]
        · have hL_eq : L = 1 := by omega
          subst hL_eq; simp [Nat.mod_one]
      change (x.val + stepWordPrefix a L u ((j.val + i.val + 1) % L)) % (q * a + 1) =
        ((x.val + stepWordPrefix a L u r) % (q * a + 1) + (if u ⟨r, hr⟩ then a else 1)) % (q * a + 1)
      rw [hmod, show stepWordPrefix a L u 0 = 0 from rfl, add_zero, Nat.mod_add_mod, add_assoc, ← hstep, hrL]
      obtain ⟨k, hk⟩ := hsum_dvd
      change x.val % (q * a + 1) = (x.val + stepWordPrefix a L u L) % (q * a + 1)
      rw [hk, Nat.add_mul_mod_self_left]
  rw [hcur, hnxt] at hper
  cases hub : u ⟨r, hr⟩
  · simp only [hub, Bool.false_eq_true, ↓reduceIte] at hper
    by_cases hdec : (e.vert i.succ).val = ((e.vert i.castSucc).val + a) % (q * a + 1)
    · simp only [hdec, decide_true, ↓reduceIte]
    · simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hper
  · simp only [hub, ↓reduceIte] at hper
    simp only [hper, decide_true, ↓reduceIte]

/-- Prefix sum helper: sum of `if u i then a else 1` over `Fin L` equals `stepWordPrefix a L u L`. -/
private lemma stepWordPrefix_eq_sum {a L : ℕ} (u : Fin L → Bool) :
    ∀ k (_hk : k ≤ L), stepWordPrefix a L u k =
      ∑ i : Fin L, if i.val < k then (if u i then a else 1) else 0 := fun k => by
  induction k with
  | zero => intro _hk; simp [stepWordPrefix]
  | succ k ih =>
      intro hk
      rw [stepWordPrefix_succ (a := a) u k (by omega), ih (by omega)]
      let kFin : Fin L := ⟨k, by omega⟩
      have hsplit : ∀ i : Fin L,
          (if i.val < k + 1 then (if u i then a else 1) else 0) =
          (if i.val < k then (if u i then a else 1) else 0) +
            (if i = kFin then (if u kFin then a else 1) else 0) := fun i => by
        by_cases hlt : i.val < k
        · have hne : i ≠ kFin := fun h => by have := congrArg Fin.val h; dsimp [kFin] at this; omega
          simp [hlt, hne, show i.val < k + 1 by omega]
        · by_cases heq : i.val = k
          · have hi : i = kFin := Fin.ext heq
            rw [hi]; simp [kFin]
          · have hne : i ≠ kFin := fun h => heq (congrArg Fin.val h)
            simp [hlt, hne, show ¬(i.val < k + 1) by omega]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ kFin)]

/-- Standalone 5-branch bijection for the `(q + 1)`-window cancellation identity on the 6 step-words (`V62` Thm 3.3). -/
private lemma m42_stepCircle_word_balance {q a : ℕ} (hq : 3 ≤ q) (ha3 : 3 ≤ a)
    (ha_lo : q - 1 ≤ a) (ha_hi : a ≤ q) (pat : Fin (q + 1) → Bool) :
    let LA1 := 2 * q + a + 1
    let LA2 := 2 * q + 2
    let LB1 := 2 * q + a + 1
    let LB2 := q + 1
    let uA1 : Fin LA1 → Bool := fun i => decide (a + 2 ≤ i.val)
    let uA2 : Fin LA2 → Bool := fun i => decide (i.val ≠ 0 ∧ i.val ≠ q)
    let uB1 : Fin LB1 → Bool := fun i => decide (a + 1 ≤ i.val ∧ i.val ≠ a + q)
    let uB2 : Fin LB2 → Bool := fun i => decide (i.val ≠ 0)
    ((Finset.univ.filter fun j : Fin LA1 =>
      ∀ i : Fin (q + 1), uA1 ⟨(j.val + i.val) % LA1, Nat.mod_lt _ (by omega)⟩ = pat i).card : ℝ) +
    ((Finset.univ.filter fun j : Fin LA2 =>
      ∀ i : Fin (q + 1), uA2 ⟨(j.val + i.val) % LA2, Nat.mod_lt _ (by omega)⟩ = pat i).card : ℝ) =
    ((Finset.univ.filter fun j : Fin LB1 =>
      ∀ i : Fin (q + 1), uB1 ⟨(j.val + i.val) % LB1, Nat.mod_lt _ (by omega)⟩ = pat i).card : ℝ) +
    ((Finset.univ.filter fun j : Fin LB2 =>
      ∀ i : Fin (q + 1), uB2 ⟨(j.val + i.val) % LB2, Nat.mod_lt _ (by omega)⟩ = pat i).card : ℝ) +
    (if ∀ i : Fin (q + 1), pat i = false then (1 : ℝ) else 0) +
    (q : ℝ) * (if ∀ i : Fin (q + 1), pat i = true then (1 : ℝ) else 0) := by
  intro LA1 LA2 LB1 LB2 uA1 uA2 uB1 uB2
  let fA1 : ℕ → Bool := fun k => decide (a + 2 ≤ k)
  let fA2 : ℕ → Bool := fun k => decide (k ≠ 0 ∧ k ≠ q)
  let fB1 : ℕ → Bool := fun k => decide (a + 1 ≤ k ∧ k ≠ a + q)
  let fB2 : ℕ → Bool := fun k => decide (k ≠ 0)
  let PA : Fin LA1 ⊕ Fin LA2 → Prop := fun z => match z with
    | Sum.inl j => ∀ i : Fin (q + 1), fA1 ((j.val + i.val) % LA1) = pat i
    | Sum.inr j => ∀ i : Fin (q + 1), fA2 ((j.val + i.val) % LA2) = pat i
  let PB : (Fin LB1 ⊕ Fin LB2) ⊕ (Unit ⊕ Fin q) → Prop := fun z => match z with
    | Sum.inl (Sum.inl j) => ∀ i : Fin (q + 1), fB1 ((j.val + i.val) % LB1) = pat i
    | Sum.inl (Sum.inr j) => ∀ i : Fin (q + 1), fB2 ((j.val + i.val) % LB2) = pat i
    | Sum.inr (Sum.inl ()) => ∀ i : Fin (q + 1), pat i = false
    | Sum.inr (Sum.inr _) => ∀ i : Fin (q + 1), pat i = true
  let fwd : (Fin LB1 ⊕ Fin LB2) ⊕ (Unit ⊕ Fin q) → Fin LA1 ⊕ Fin LA2 := fun z => match z with
    | Sum.inl (Sum.inl j) =>
        if h1 : j.val < a then Sum.inl ⟨j.val + 1, by dsimp [LA1]; omega⟩
        else if h2 : j.val = a then Sum.inr ⟨0, by dsimp [LA2]; omega⟩
        else if h3 : j.val ≤ a + q then Sum.inr ⟨j.val - a, by dsimp [LA2]; omega⟩
        else Sum.inl ⟨j.val, by have := j.isLt; dsimp [LA1, LB1] at this ⊢; omega⟩
    | Sum.inl (Sum.inr j) =>
        if h0 : j.val = 0 then Sum.inl ⟨a + 1, by dsimp [LA1]; omega⟩
        else Sum.inr ⟨q + 1 + j.val, by have := j.isLt; dsimp [LA2, LB2] at this ⊢; omega⟩
    | Sum.inr (Sum.inl ()) => Sum.inl ⟨0, by dsimp [LA1]; omega⟩
    | Sum.inr (Sum.inr k) =>
        if hk : k.val < q - 1 then Sum.inl ⟨a + 2 + k.val, by dsimp [LA1]; omega⟩
        else Sum.inr ⟨q + 1, by dsimp [LA2]; omega⟩
  let inv : Fin LA1 ⊕ Fin LA2 → (Fin LB1 ⊕ Fin LB2) ⊕ (Unit ⊕ Fin q) := fun z => match z with
    | Sum.inl j =>
        if h0 : j.val = 0 then Sum.inr (Sum.inl ())
        else if h1 : j.val ≤ a then Sum.inl (Sum.inl ⟨j.val - 1, by dsimp [LB1]; omega⟩)
        else if h2 : j.val = a + 1 then Sum.inl (Sum.inr ⟨0, by dsimp [LB2]; omega⟩)
        else if h3 : j.val ≤ a + q then Sum.inr (Sum.inr ⟨j.val - (a + 2), by omega⟩)
        else Sum.inl (Sum.inl ⟨j.val, by have := j.isLt; dsimp [LA1, LB1] at this ⊢; omega⟩)
    | Sum.inr j =>
        if h0 : j.val = 0 then Sum.inl (Sum.inl ⟨a, by dsimp [LB1]; omega⟩)
        else if h1 : j.val ≤ q then Sum.inl (Sum.inl ⟨a + j.val, by dsimp [LB1]; omega⟩)
        else if h2 : j.val = q + 1 then Sum.inr (Sum.inr ⟨q - 1, by omega⟩)
        else Sum.inl (Sum.inr ⟨j.val - (q + 1), by have := j.isLt; dsimp [LA2, LB2] at this ⊢; omega⟩)
  have hleft : Function.LeftInverse inv fwd := by
    rintro ((j | j) | (⟨⟩ | k))
    · dsimp only [fwd]
      by_cases h1 : j.val < a
      · rw [dite_eq_left h1]; dsimp only [inv]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 2
      · rw [dite_eq_right h1]
        by_cases h2 : j.val = a
        · rw [dite_eq_left h2]; dsimp only [inv]
          rw [dite_eq_left rfl]; congr 2; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right h2]
          by_cases h3 : j.val ≤ a + q
          · rw [dite_eq_left h3]; dsimp only [inv]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
          · rw [dite_eq_right h3]; dsimp only [inv]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    · dsimp only [fwd]
      by_cases h0 : j.val = 0
      · rw [dite_eq_left h0]; dsimp only [inv]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
        congr 2; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right h0]; dsimp only [inv]
        have hj := j.isLt
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 2; exact Fin.ext (by dsimp; omega)
    · dsimp only [fwd, inv]; rw [dite_eq_left rfl]
    · dsimp only [fwd]
      by_cases hk : k.val < q - 1
      · rw [dite_eq_left hk]; dsimp only [inv]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 2; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right hk]; dsimp only [inv]
        have hklt := k.isLt
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
        congr 2; exact Fin.ext (by dsimp; omega)
  have hright : Function.RightInverse inv fwd := by
    rintro (j | j)
    · dsimp only [inv]
      by_cases h0 : j.val = 0
      · rw [dite_eq_left h0]; dsimp only [fwd]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right h0]
        by_cases h1 : j.val ≤ a
        · rw [dite_eq_left h1]; dsimp only [fwd]
          rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right h1]
          by_cases h2 : j.val = a + 1
          · rw [dite_eq_left h2]; dsimp only [fwd]
            rw [dite_eq_left rfl]; congr 1; exact Fin.ext (by dsimp; omega)
          · rw [dite_eq_right h2]
            by_cases h3 : j.val ≤ a + q
            · rw [dite_eq_left h3]; dsimp only [fwd]
              rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
            · rw [dite_eq_right h3]; dsimp only [fwd]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    · dsimp only [inv]
      by_cases h0 : j.val = 0
      · rw [dite_eq_left h0]; dsimp only [fwd]
        rw [dite_eq_right (by omega), dite_eq_left rfl]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right h0]
        by_cases h1 : j.val ≤ q
        · rw [dite_eq_left h1]; dsimp only [fwd]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right h1]
          by_cases h2 : j.val = q + 1
          · rw [dite_eq_left h2]; dsimp only [fwd]
            rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
          · rw [dite_eq_right h2]; dsimp only [fwd]
            have hj := j.isLt
            rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have hpres : ∀ z, PB z ↔ PA (fwd z) := by
    rintro ((j | j) | (⟨⟩ | k))
    · dsimp only [fwd]
      by_cases h1 : j.val < a
      · rw [dite_eq_left h1]; simp only [PA, PB, fA1, fB1]
        refine forall_congr' fun i => ?_
        have hi := i.isLt
        rw [Nat.mod_eq_of_lt (by dsimp [LB1]; omega), Nat.mod_eq_of_lt (by dsimp [LA1]; omega)]
        have : (a + 1 ≤ j.val + i.val ∧ j.val + i.val ≠ a + q) ↔ a + 2 ≤ j.val + 1 + i.val := by omega
        simp only [this]
      · rw [dite_eq_right h1]
        by_cases h2 : j.val = a
        · rw [dite_eq_left h2]; simp only [PA, PB, fA2, fB1]
          refine forall_congr' fun i => ?_
          have hi := i.isLt
          rw [Nat.mod_eq_of_lt (by dsimp [LB1]; omega), Nat.mod_eq_of_lt (by dsimp [LA2]; omega)]
          have : (a + 1 ≤ j.val + i.val ∧ j.val + i.val ≠ a + q) ↔ (0 + i.val ≠ 0 ∧ 0 + i.val ≠ q) := by omega
          simp only [this]
        · rw [dite_eq_right h2]
          by_cases h3 : j.val ≤ a + q
          · rw [dite_eq_left h3]; simp only [PA, PB, fA2, fB1]
            refine forall_congr' fun i => ?_
            have hi := i.isLt
            rw [Nat.mod_eq_of_lt (by dsimp [LB1]; omega), Nat.mod_eq_of_lt (by dsimp [LA2]; omega)]
            have : (a + 1 ≤ j.val + i.val ∧ j.val + i.val ≠ a + q) ↔
                (j.val - a + i.val ≠ 0 ∧ j.val - a + i.val ≠ q) := by omega
            simp only [this]
          · rw [dite_eq_right h3]; simp only [PA, PB, fA1, fB1]
            refine forall_congr' fun i => ?_
            have hi := i.isLt; have hj := j.isLt
            by_cases hwrap : j.val + i.val < LA1
            · rw [Nat.mod_eq_of_lt hwrap]
              have : (a + 1 ≤ j.val + i.val ∧ j.val + i.val ≠ a + q) ↔ a + 2 ≤ j.val + i.val := by omega
              simp only [this]
            · have hm1 : (j.val + i.val) % LB1 = j.val + i.val - LB1 := by
                have h := congrArg (· % LB1) (show j.val + i.val = (j.val + i.val - LB1) + LB1 by dsimp [LA1, LB1] at hwrap ⊢; omega)
                rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [LA1, LB1] at hj hwrap ⊢; omega)]
              rw [hm1]
              have : (a + 1 ≤ j.val + i.val - LB1 ∧ j.val + i.val - LB1 ≠ a + q) ↔
                  a + 2 ≤ j.val + i.val - LB1 := by dsimp [LA1, LB1] at hj hwrap ⊢; omega
              simp only [this]
    · dsimp only [fwd]
      by_cases h0 : j.val = 0
      · rw [dite_eq_left h0]; simp only [PA, PB, fA1, fB2]
        refine forall_congr' fun i => ?_
        have hi := i.isLt
        rw [Nat.mod_eq_of_lt (by dsimp [LB2]; omega), Nat.mod_eq_of_lt (by dsimp [LA1]; omega)]
        have : j.val + i.val ≠ 0 ↔ a + 2 ≤ a + 1 + i.val := by omega
        simp only [this]
      · rw [dite_eq_right h0]; simp only [PA, PB, fA2, fB2]
        refine forall_congr' fun i => ?_
        have hi := i.isLt; have hj := j.isLt
        by_cases hwrap : j.val + i.val < LB2
        · rw [Nat.mod_eq_of_lt hwrap, Nat.mod_eq_of_lt (by dsimp [LA2, LB2] at hwrap ⊢; omega)]
          have : j.val + i.val ≠ 0 ↔ (q + 1 + j.val + i.val ≠ 0 ∧ q + 1 + j.val + i.val ≠ q) := by omega
          simp only [this]
        · have hm1 : (j.val + i.val) % LB2 = j.val + i.val - LB2 := by
            have h := congrArg (· % LB2) (show j.val + i.val = (j.val + i.val - LB2) + LB2 by omega)
            rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [LB2] at hj ⊢; omega)]
          have hm2 : (q + 1 + j.val + i.val) % LA2 = j.val + i.val - LB2 := by
            have h := congrArg (· % LA2) (show q + 1 + j.val + i.val = (j.val + i.val - LB2) + LA2 by dsimp [LA2, LB2] at hwrap ⊢; omega)
            rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [LA2, LB2] at hj ⊢; omega)]
          rw [hm1, hm2]
          have hne_q : j.val + i.val - LB2 ≠ q := by dsimp [LB2] at hj hwrap ⊢; omega
          have hdec_eq : decide (j.val + i.val - LB2 ≠ 0 ∧ j.val + i.val - LB2 ≠ q) =
              decide (j.val + i.val - LB2 ≠ 0) := by simp [hne_q]
          rw [hdec_eq]
    · simp only [fwd, PA, PB, fA1]
      refine forall_congr' fun i => ?_
      have hi := i.isLt
      rw [Nat.mod_eq_of_lt (by dsimp [LA1]; omega)]
      have hne : ¬(a + 2 ≤ 0 + i.val) := by omega
      rw [decide_eq_false hne]; exact eq_comm
    · dsimp only [fwd]
      by_cases hk : k.val < q - 1
      · rw [dite_eq_left hk]; simp only [PA, PB, fA1]
        refine forall_congr' fun i => ?_
        have hi := i.isLt
        rw [Nat.mod_eq_of_lt (by dsimp [LA1]; omega)]
        have hok : a + 2 ≤ a + 2 + k.val + i.val := by omega
        rw [decide_eq_true hok]; exact eq_comm
      · rw [dite_eq_right hk]; simp only [PA, PB, fA2]
        refine forall_congr' fun i => ?_
        have hi := i.isLt
        rw [Nat.mod_eq_of_lt (by dsimp [LA2]; omega)]
        have hok : q + 1 + i.val ≠ 0 ∧ q + 1 + i.val ≠ q := by omega
        rw [decide_eq_true hok]; exact eq_comm
  let e_bij : { z : (Fin LB1 ⊕ Fin LB2) ⊕ (Unit ⊕ Fin q) // PB z } ≃
      { z : Fin LA1 ⊕ Fin LA2 // PA z } :=
    { toFun := fun z => ⟨fwd z.1, (hpres z.1).mp z.2⟩
      invFun := fun z => ⟨inv z.1, (hpres (inv z.1)).mpr (by rw [hright z.1]; exact z.2)⟩
      left_inv := fun z => Subtype.ext (hleft z.1)
      right_inv := fun z => Subtype.ext (hright z.1) }
  have hcard_eq : (Finset.univ.filter PA).card = (Finset.univ.filter PB).card := by
    rw [← Fintype.card_subtype PA, ← Fintype.card_subtype PB, Fintype.card_congr e_bij.symm]
  have hPA_card : (Finset.univ.filter PA).card =
      (Finset.univ.filter fun j : Fin LA1 =>
        ∀ i : Fin (q + 1), uA1 ⟨(j.val + i.val) % LA1, Nat.mod_lt _ (by omega)⟩ = pat i).card +
      (Finset.univ.filter fun j : Fin LA2 =>
        ∀ i : Fin (q + 1), uA2 ⟨(j.val + i.val) % LA2, Nat.mod_lt _ (by omega)⟩ = pat i).card := by
    simp only [Finset.card_filter, Fintype.sum_sum_type, PA]
    congr 1 <;> (refine Finset.sum_congr rfl fun j _ => by simp only [uA1, uA2, fA1, fA2]; split_ifs <;> rfl)
  have hPB_card : (Finset.univ.filter PB).card =
      (Finset.univ.filter fun j : Fin LB1 =>
        ∀ i : Fin (q + 1), uB1 ⟨(j.val + i.val) % LB1, Nat.mod_lt _ (by omega)⟩ = pat i).card +
      (Finset.univ.filter fun j : Fin LB2 =>
        ∀ i : Fin (q + 1), uB2 ⟨(j.val + i.val) % LB2, Nat.mod_lt _ (by omega)⟩ = pat i).card +
      (if ∀ i : Fin (q + 1), pat i = false then 1 else 0) +
      q * (if ∀ i : Fin (q + 1), pat i = true then 1 else 0) := by
    have h1 : (Finset.univ.filter PB).card =
        ((Finset.univ.filter fun j : Fin LB1 =>
          ∀ i : Fin (q + 1), uB1 ⟨(j.val + i.val) % LB1, Nat.mod_lt _ (by omega)⟩ = pat i).card +
        (Finset.univ.filter fun j : Fin LB2 =>
          ∀ i : Fin (q + 1), uB2 ⟨(j.val + i.val) % LB2, Nat.mod_lt _ (by omega)⟩ = pat i).card) +
        ((Finset.univ.filter fun _ : Unit => ∀ i : Fin (q + 1), pat i = false).card +
        (Finset.univ.filter fun _ : Fin q => ∀ i : Fin (q + 1), pat i = true).card) := by
      simp only [Finset.card_filter, Fintype.sum_sum_type, PB]
      congr 1
      · congr 1 <;> (refine Finset.sum_congr rfl fun j _ => by simp only [uB1, uB2, fB1, fB2]; split_ifs <;> rfl)
      · congr 1 <;> (refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl)
    rw [h1]
    have hU : (Finset.univ.filter fun _ : Unit => ∀ i : Fin (q + 1), pat i = false).card =
        if ∀ i : Fin (q + 1), pat i = false then 1 else 0 := by
      by_cases hp : ∀ i : Fin (q + 1), pat i = false
      · simp [hp]
      · simp [hp]
    have hQ : (Finset.univ.filter fun _ : Fin q => ∀ i : Fin (q + 1), pat i = true).card =
        q * (if ∀ i : Fin (q + 1), pat i = true then 1 else 0) := by
      by_cases hp : ∀ i : Fin (q + 1), pat i = true
      · simp [hp]
      · simp [hp]
    rw [hU, hQ]; omega
  have hnat_eq : (Finset.univ.filter fun j : Fin LA1 =>
      ∀ i : Fin (q + 1), uA1 ⟨(j.val + i.val) % LA1, Nat.mod_lt _ (by omega)⟩ = pat i).card +
    (Finset.univ.filter fun j : Fin LA2 =>
      ∀ i : Fin (q + 1), uA2 ⟨(j.val + i.val) % LA2, Nat.mod_lt _ (by omega)⟩ = pat i).card =
    (Finset.univ.filter fun j : Fin LB1 =>
      ∀ i : Fin (q + 1), uB1 ⟨(j.val + i.val) % LB1, Nat.mod_lt _ (by omega)⟩ = pat i).card +
    (Finset.univ.filter fun j : Fin LB2 =>
      ∀ i : Fin (q + 1), uB2 ⟨(j.val + i.val) % LB2, Nat.mod_lt _ (by omega)⟩ = pat i).card +
    (if ∀ i : Fin (q + 1), pat i = false then 1 else 0) +
    q * (if ∀ i : Fin (q + 1), pat i = true then 1 else 0) := by
    omega
  exact_mod_cast hnat_eq

private def m42_castWalk {m : ℕ} {D : OrientedDigraph m} {L₁ L₂ : ℕ} (hEq : L₁ = L₂) (w : WalkK D L₁) : WalkK D L₂ :=
  { vert := fun i => w.vert ⟨i.val, by omega⟩
    step := fun i => w.step ⟨i.val, by omega⟩ }

private lemma m42_castWalk_closed {m : ℕ} {D : OrientedDigraph m} {L₁ L₂ : ℕ} (hEq : L₁ = L₂) (w : WalkK D L₁)
    (hcl : w.vert ⟨L₁, Nat.lt_succ_self L₁⟩ = w.vert 0) :
    (m42_castWalk hEq w).vert ⟨L₂, Nat.lt_succ_self L₂⟩ = (m42_castWalk hEq w).vert 0 := by
  subst hEq; exact hcl

private lemma m42_periodicWindowCount_congr {m : ℕ} {D : OrientedDigraph m} {L₁ L₂ K : ℕ}
    (hEq : L₁ = L₂) {w₁ : WalkK D L₁} {w₂ : WalkK D L₂}
    (hv : ∀ (k : ℕ) (h1 : k < L₁ + 1) (h2 : k < L₂ + 1), w₁.vert ⟨k, h1⟩ = w₂.vert ⟨k, h2⟩)
    (hL1 : 0 < L₁) (hL2 : 0 < L₂) (hc1 hc2) (e : WalkK D (K + 1)) :
    periodicWindowCount w₁ hL1 hc1 e = periodicWindowCount w₂ hL2 hc2 e := by
  subst hEq
  have hw : w₁ = w₂ := m42_walkK_ext (funext fun i => hv i.val i.isLt i.isLt)
  subst hw; rfl

private lemma m42_stepCircle_winding_surplus {q a : ℕ} (hq : 3 ≤ q) (ha3 : 3 ≤ a)
    (ha_lo : q - 1 ≤ a) (ha_hi : a ≤ q) :
    (q + 1) * ((2 * (q * a + 1)) / (2 * q + 1)) < q * a + 1 := by
  have hdiv_eq : ∀ (x m k : ℕ), 0 < m → k * m ≤ x → x < (k + 1) * m → x / m = k := fun x m k hm h1 h2 => by
    have ha' := (Nat.le_div_iff_mul_le hm).mpr h1
    have hb' := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
    omega
  have hcases : a = q ∨ a = q - 1 := by omega
  rcases hcases with ha_eq | ha_eq
  · rw [ha_eq]
    have hdiv : (2 * (q * q + 1)) / (2 * q + 1) = q - 1 := by
      have hlo : (q - 1) * (2 * q + 1) ≤ 2 * (q * q + 1) := by
        have hZ : (((q - 1) * (2 * q + 1) : ℕ) : ℤ) ≤ ((2 * (q * q + 1) : ℕ) : ℤ) := by
          zify [show 1 ≤ q by omega]; nlinarith only [hq]
        exact_mod_cast hZ
      have hhi : 2 * (q * q + 1) < q * (2 * q + 1) := by nlinarith only [hq]
      exact hdiv_eq _ _ (q - 1) (by omega) hlo (by rwa [Nat.sub_add_cancel (by omega)])
    rw [hdiv]
    have hZ : (((q + 1) * (q - 1) : ℕ) : ℤ) < ((q * q + 1 : ℕ) : ℤ) := by
      zify [show 1 ≤ q by omega]; nlinarith only [hq]
    exact_mod_cast hZ
  · rw [ha_eq]
    have hq4 : 4 ≤ q := by omega
    have hdiv : (2 * (q * (q - 1) + 1)) / (2 * q + 1) = q - 2 := by
      have hlo : (q - 2) * (2 * q + 1) ≤ 2 * (q * (q - 1) + 1) := by
        have hZ : (((q - 2) * (2 * q + 1) : ℕ) : ℤ) ≤ ((2 * (q * (q - 1) + 1) : ℕ) : ℤ) := by
          zify [show 2 ≤ q by omega, show 1 ≤ q by omega]; nlinarith only [hq4]
        exact_mod_cast hZ
      have hhi : 2 * (q * (q - 1) + 1) < (q - 1) * (2 * q + 1) := by
        have hZ : ((2 * (q * (q - 1) + 1) : ℕ) : ℤ) < (((q - 1) * (2 * q + 1) : ℕ) : ℤ) := by
          zify [show 1 ≤ q by omega]; nlinarith only [hq4]
        exact_mod_cast hZ
      exact hdiv_eq _ _ (q - 2) (by omega) hlo (by rwa [show q - 2 + 1 = q - 1 by omega])
    rw [hdiv]
    have hZ : (((q + 1) * (q - 2) : ℕ) : ℤ) < ((q * (q - 1) + 1 : ℕ) : ℤ) := by
      zify [show 2 ≤ q by omega, show 1 ≤ q by omega]; nlinarith only [hq4]
    exact_mod_cast hZ

/-- Core case `a ∈ {q - 1, q}` (`a ≥ 3`) of the Flagship 6-Cycle Depth-`2q` Obstruction (`V62` Thm 3.3):
    proves `¬Nonempty (DigraphHom (stepCircleDigraph q a) (hostTower q (2 * q)))` directly via the
    explicit 6 closed step-words `A1, A2, B1, B2, C, D` and `rJet_integral_cocycle_depth_obstruction`! -/
private lemma stepCircle_not_hom_depth_2q_core {q a : ℕ} (hq : 3 ≤ q) (ha3 : 3 ≤ a)
    (ha_lo : q - 1 ≤ a) (ha_hi : a ≤ q) :
    ¬Nonempty (DigraphHom (stepCircleDigraph q a (by omega) (by omega)) (hostTower q (by omega) (2 * q))) := by
  set n := q * a + 1
  set F := stepCircleDigraph q a (by omega) (by omega)
  have hn_pos : 0 < n := by dsimp [n]; omega
  -- Lengths and Boolean words for the 6 closed step-words.
  set LA1 := 2 * q + a + 1
  set LA2 := 2 * q + 2
  set LB1 := 2 * q + a + 1
  set LB2 := q + 1
  let uA1 : Fin LA1 → Bool := fun i => decide (a + 2 ≤ i.val)
  let uA2 : Fin LA2 → Bool := fun i => decide (i.val ≠ 0 ∧ i.val ≠ q)
  let uB1 : Fin LB1 → Bool := fun i => decide (a + 1 ≤ i.val ∧ i.val ≠ a + q)
  let uB2 : Fin LB2 → Bool := fun i => decide (i.val ≠ 0)
  let uC : Fin n → Bool := fun _ => false
  let uD : Fin n → Bool := fun _ => true
  -- Verify divisibility by `n` of each step-word's total step sum.
  have hdvd_A1 : n ∣ stepWordPrefix a LA1 uA1 LA1 := by
    rw [stepWordPrefix_eq_sum uA1 LA1 le_rfl]
    have hsum : ∑ i : Fin LA1, (if i.val < LA1 then (if uA1 i then a else 1) else 0) = 2 * n := by
      have h1 : ∀ i : Fin LA1, (if i.val < LA1 then (if uA1 i then a else 1) else 0) =
          1 + (if a + 2 ≤ i.val then a - 1 else 0) := fun i => by
        simp only [i.isLt, ↓reduceIte, uA1, decide_eq_true_eq]
        split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter fun i : Fin LA1 => a + 2 ≤ i.val).card = 2 * q - 1 := by
        have hbij : (Finset.univ.filter fun i : Fin LA1 => a + 2 ≤ i.val) =
            (Finset.range (2 * q - 1)).attach.image (fun t => ⟨a + 2 + t.1, by
              have := Finset.mem_range.mp t.2; dsimp [LA1]; omega⟩) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; refine ⟨i.val - (a + 2), by have := i.isLt; dsimp [LA1] at this; omega, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨t, _, rfl⟩; simp
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_attach, Finset.card_range]
      rw [hcard]; dsimp [LA1, n]
      have : (2 * q - 1) * (a - 1) + (2 * q + a + 1) = 2 * (q * a + 1) := by
        zify [show 1 ≤ 2 * q by omega, show 1 ≤ a by omega]; ring
      omega
    exact ⟨2, by rw [hsum, mul_comm]⟩
  have hdvd_A2 : n ∣ stepWordPrefix a LA2 uA2 LA2 := by
    rw [stepWordPrefix_eq_sum uA2 LA2 le_rfl]
    have hsum : ∑ i : Fin LA2, (if i.val < LA2 then (if uA2 i then a else 1) else 0) = 2 * n := by
      let i0 : Fin LA2 := ⟨0, by dsimp [LA2]; omega⟩
      let iq : Fin LA2 := ⟨q, by dsimp [LA2]; omega⟩
      have h1 : ∀ i : Fin LA2, (if i.val < LA2 then (if uA2 i then a else 1) else 0) =
          a - (if i = i0 ∨ i = iq then a - 1 else 0) := fun i => by
        simp only [i.isLt, ↓reduceIte, uA2, decide_eq_true_eq]
        by_cases h0 : i.val = 0
        · have hi : i = i0 := Fin.ext h0; rw [hi]; simp [i0]; omega
        · by_cases hq' : i.val = q
          · have hi : i = iq := Fin.ext hq'; rw [hi]; simp [iq, show q ≠ 0 by omega]; omega
          · have hne : ¬(i = i0 ∨ i = iq) := by rintro (rfl | rfl) <;> simp_all [i0, iq]
            simp [h0, hq', hne]
      have hZ : ((∑ i : Fin LA2, (if i.val < LA2 then (if uA2 i then a else 1) else 0) : ℕ) : ℤ) =
          ((2 * n : ℕ) : ℤ) := by
        simp_rw [h1]
        have hsub : ∀ i : Fin LA2,
            ((a - (if i = i0 ∨ i = iq then a - 1 else 0) : ℕ) : ℤ) =
            (a : ℤ) - (if i = i0 ∨ i = iq then ((a - 1 : ℕ) : ℤ) else 0) := fun i => by
          split_ifs <;> omega
        push_cast; simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hpair : (Finset.univ.filter fun i : Fin LA2 => i = i0 ∨ i = iq) = {i0, iq} := by
          ext i; simp
        rw [hpair, Finset.card_pair (fun h => by have := congrArg Fin.val h; dsimp [i0, iq] at this; omega)]
        have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
        rw [ha1]; dsimp [LA2, n]; ring
      exact_mod_cast hZ
    exact ⟨2, by rw [hsum, mul_comm]⟩
  have hdvd_B1 : n ∣ stepWordPrefix a LB1 uB1 LB1 := by
    rw [stepWordPrefix_eq_sum uB1 LB1 le_rfl]
    have hsum : ∑ i : Fin LB1, (if i.val < LB1 then (if uB1 i then a else 1) else 0) = 2 * n := by
      have h1 : ∀ i : Fin LB1, (if i.val < LB1 then (if uB1 i then a else 1) else 0) =
          1 + (if a + 1 ≤ i.val ∧ i.val ≠ a + q then a - 1 else 0) := fun i => by
        simp only [i.isLt, ↓reduceIte, uB1, decide_eq_true_eq]
        split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter fun i : Fin LB1 => a + 1 ≤ i.val ∧ i.val ≠ a + q).card = 2 * q - 1 := by
        have hfull : (Finset.univ.filter fun i : Fin LB1 => a + 1 ≤ i.val).card = 2 * q := by
          have hbij : (Finset.univ.filter fun i : Fin LB1 => a + 1 ≤ i.val) =
              (Finset.range (2 * q)).attach.image (fun t => ⟨a + 1 + t.1, by
                have := Finset.mem_range.mp t.2; dsimp [LB1]; omega⟩) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi; refine ⟨i.val - (a + 1), by have := i.isLt; dsimp [LB1] at this; omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨t, _, rfl⟩; simp
          rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_attach, Finset.card_range]
        have hmem : (⟨a + q, by dsimp [LB1]; omega⟩ : Fin LB1) ∈
            Finset.univ.filter (fun i : Fin LB1 => a + 1 ≤ i.val) := by simp; omega
        have herase : (Finset.univ.filter fun i : Fin LB1 => a + 1 ≤ i.val ∧ i.val ≠ a + q) =
            (Finset.univ.filter fun i : Fin LB1 => a + 1 ≤ i.val).erase ⟨a + q, by dsimp [LB1]; omega⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff]
          tauto
        rw [herase, Finset.card_erase_of_mem hmem, hfull]
      rw [hcard]; dsimp [LB1, n]
      have : (2 * q - 1) * (a - 1) + (2 * q + a + 1) = 2 * (q * a + 1) := by
        zify [show 1 ≤ 2 * q by omega, show 1 ≤ a by omega]; ring
      omega
    exact ⟨2, by rw [hsum, mul_comm]⟩
  have hdvd_B2 : n ∣ stepWordPrefix a LB2 uB2 LB2 := by
    rw [stepWordPrefix_eq_sum uB2 LB2 le_rfl]
    have hsum : ∑ i : Fin LB2, (if i.val < LB2 then (if uB2 i then a else 1) else 0) = n := by
      let i0 : Fin LB2 := ⟨0, by dsimp [LB2]; omega⟩
      have h1 : ∀ i : Fin LB2, (if i.val < LB2 then (if uB2 i then a else 1) else 0) =
          1 + (if i ≠ i0 then a - 1 else 0) := fun i => by
        simp only [i.isLt, ↓reduceIte, uB2, decide_eq_true_eq]
        by_cases h0 : i.val = 0
        · have hi : i = i0 := Fin.ext h0; rw [hi]; simp [i0]
        · have hne : i ≠ i0 := fun h => h0 (congrArg Fin.val h)
          simp [h0, hne]; omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have herase : (Finset.univ.filter fun i : Fin LB2 => i ≠ i0) = Finset.univ.erase i0 := by ext i; simp
      rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      dsimp [LB2, n]
      have hZ : (((q + 1) + q * (a - 1) : ℕ) : ℤ) = ((q * a + 1 : ℕ) : ℤ) := by
        zify [show 1 ≤ a by omega]; ring
      exact_mod_cast hZ
    exact ⟨1, by rw [hsum, mul_one]⟩
  have hdvd_C : n ∣ stepWordPrefix a n uC n := by
    rw [stepWordPrefix_eq_sum uC n le_rfl]
    have : ∑ i : Fin n, (if i.val < n then (if uC i then a else 1) else 0) = n := by
      simp [uC]
    exact ⟨1, by rw [this, mul_one]⟩
  have hdvd_D : n ∣ stepWordPrefix a n uD n := by
    rw [stepWordPrefix_eq_sum uD n le_rfl]
    have : ∑ i : Fin n, (if i.val < n then (if uD i then a else 1) else 0) = n * a := by
      simp [uD]
    exact ⟨a, this⟩
  -- Explicit prefix sums for `uC` and `uD` (`j ↦ j` and `j ↦ j * a`).
  have hpref_C : ∀ t ≤ n, stepWordPrefix a n uC t = t := fun t => by
    induction t with
    | zero => intro _; rfl
    | succ t ih => intro ht; rw [stepWordPrefix_succ uC t (by omega), ih (by omega)]; simp [uC]
  have hpref_D : ∀ t ≤ n, stepWordPrefix a n uD t = t * a := fun t => by
    induction t with
    | zero => intro _; simp [stepWordPrefix]
    | succ t ih => intro ht; rw [stepWordPrefix_succ uD t (by omega), ih (by omega)]; simp [uD]; ring
  -- Single-walk window counts for `C = stepWordWalk 0 uC` and `D = stepWordWalk 0 uD`!
  have hcount_C : ∀ e : WalkK F (q + 1),
      let pat : Fin (q + 1) → Bool := fun i => decide ((e.vert i.succ).val = ((e.vert i.castSucc).val + a) % n)
      (∀ i : Fin (q + 1), (e.vert i.succ).val = ((e.vert i.castSucc).val + (if pat i then a else 1)) % n) →
      (periodicWindowCount (stepWordWalk (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩) hn_pos
        (stepWordWalk_closed (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩) e : ℝ) =
      if (∀ i : Fin (q + 1), pat i = false) then 1 else 0 := by
    intro e pat he_pat
    have hC_step : ∀ j : Fin n,
        periodicWindow (stepWordWalk (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩) hn_pos
          (stepWordWalk_closed (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩) (q + 1) j.val = e ↔
        (j = e.vert 0 ∧ ∀ i : Fin (q + 1), pat i = false) := by
      intro j
      constructor
      · intro heq
        have hv0 : ((periodicWindow (stepWordWalk (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩) hn_pos
            (stepWordWalk_closed (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩) (q + 1) j.val).vert 0).val =
            (e.vert 0).val := by rw [heq]
        have hj0 : (j.val + 0) % n = j.val := by rw [add_zero, Nat.mod_eq_of_lt j.isLt]
        have hj_eq : j = e.vert 0 := Fin.ext (by
          simp only [periodicWindow, stepWordWalk, Fin.val_zero, hj0, hpref_C j.val (le_of_lt j.isLt), zero_add] at hv0
          rwa [Nat.mod_eq_of_lt j.isLt] at hv0)
        refine ⟨hj_eq, fun i => ?_⟩
        have hcur := congrArg (fun w => (w.vert i.castSucc).val) heq
        have hnxt := congrArg (fun w => (w.vert i.succ).val) heq
        dsimp [periodicWindow, stepWordWalk] at hcur hnxt
        rw [hpref_C _ (le_of_lt (Nat.mod_lt _ hn_pos)), zero_add, Nat.mod_mod] at hcur hnxt
        have h1 : (e.vert i.succ).val = ((e.vert i.castSucc).val + 1) % n := by
          rw [← hcur, ← hnxt, Nat.mod_add_mod, add_assoc]
        by_cases hp : pat i = true
        · exfalso
          have h2 := he_pat i; simp only [hp, ↓reduceIte] at h2
          have h12 : ((e.vert i.castSucc).val + 1) % n = ((e.vert i.castSucc).val + a) % n := h1.symm.trans h2
          have hZ : (((e.vert i.castSucc).val + 1 : ℕ) : ℤ) % (n : ℤ) =
              (((e.vert i.castSucc).val + a : ℕ) : ℤ) % (n : ℤ) := by exact_mod_cast h12
          have hsub := Int.ModEq.add_left (-((e.vert i.castSucc).val : ℤ)) hZ
          have hm : (1 : ℤ) % (n : ℤ) = (a : ℤ) % (n : ℤ) := by simpa [Int.ModEq, add_assoc] using hsub
          have hnat : 1 % n = a % n := by exact_mod_cast hm
          rw [Nat.mod_eq_of_lt (by dsimp [n]; nlinarith only [hq, ha3]),
            Nat.mod_eq_of_lt (by dsimp [n]; nlinarith only [hq, ha3])] at hnat; omega
        · cases hpi : pat i <;> simp_all
      · rintro ⟨rfl, hall⟩
        apply m42_walkK_ext; funext t; apply Fin.ext
        have hind : ∀ (m : ℕ) (hm : m < q + 2),
            ((e.vert 0).val + m) % n = (e.vert ⟨m, hm⟩).val := fun m => by
          induction m with
          | zero => intro _; rw [add_zero, Nat.mod_eq_of_lt (e.vert 0).isLt]; rfl
          | succ m ihm =>
              intro hm
              have h1 := he_pat ⟨m, by omega⟩
              simp only [hall ⟨m, by omega⟩, Bool.false_eq_true, ↓reduceIte] at h1
              have hsucc : (⟨m, by omega⟩ : Fin (q + 1)).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
              have hcast : (⟨m, by omega⟩ : Fin (q + 1)).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
              rw [← hsucc, h1, hcast, ← ihm (by omega), Nat.mod_add_mod]; congr 1
        change (0 + stepWordPrefix a n uC (((e.vert 0).val + t.val) % n)) % n = (e.vert t).val
        rw [hpref_C _ (le_of_lt (Nat.mod_lt _ hn_pos)), zero_add, Nat.mod_mod]
        exact hind t.val t.isLt
    simp only [periodicWindowCount, hC_step]
    by_cases hall : ∀ i : Fin (q + 1), pat i = false
    · rw [ite_eq_left hall]
      have : (Finset.univ.filter fun j : Fin n => j = e.vert 0 ∧ ∀ i : Fin (q + 1), pat i = false) = {e.vert 0} := by
        ext j; simp [hall]
      rw [this, Finset.card_singleton, Nat.cast_one]
    · rw [ite_eq_right hall]
      have : (Finset.univ.filter fun j : Fin n => j = e.vert 0 ∧ ∀ i : Fin (q + 1), pat i = false) = ∅ := by
        ext j; simp [hall]
      rw [this, Finset.card_empty, Nat.cast_zero]
  have hcount_D : ∀ e : WalkK F (q + 1),
      let pat : Fin (q + 1) → Bool := fun i => decide ((e.vert i.succ).val = ((e.vert i.castSucc).val + a) % n)
      (∀ i : Fin (q + 1), (e.vert i.succ).val = ((e.vert i.castSucc).val + (if pat i then a else 1)) % n) →
      (periodicWindowCount (stepWordWalk (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩) hn_pos
        (stepWordWalk_closed (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩) e : ℝ) =
      if (∀ i : Fin (q + 1), pat i = true) then 1 else 0 := by
    intro e pat he_pat
    let j0 : Fin n := ⟨((n - q) * (e.vert 0).val) % n, Nat.mod_lt _ hn_pos⟩
    have hj_iff : ∀ j : Fin n, (j.val * a) % n = (e.vert 0).val ↔ j = j0 := by
      intro j
      have hmul_inv : ((n - q) * a) % n = 1 := by
        have h1 : (n - q) * a = (a - 1) * n + 1 := by
          dsimp [n]; zify [show q ≤ q * a + 1 by nlinarith only [hq, ha3], show 1 ≤ a by omega]; ring
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp [n]; nlinarith only [hq, ha3])]
      constructor
      · intro hj
        apply Fin.ext; dsimp [j0]
        have h1 : ((n - q) * (j.val * a)) % n = ((n - q) * (e.vert 0).val) % n := by
          rw [Nat.mul_mod, hj, Nat.mul_mod (n - q), Nat.mod_eq_of_lt (e.vert 0).isLt]
        have h2 : ((n - q) * (j.val * a)) % n = j.val := by
          rw [show (n - q) * (j.val * a) = j.val * ((n - q) * a) by ring,
            Nat.mul_mod, hmul_inv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
        exact h2.symm.trans h1
      · intro hj; subst hj; dsimp [j0]
        rw [Nat.mod_mul_mod, show (n - q) * (e.vert 0).val * a = (e.vert 0).val * ((n - q) * a) by ring,
          Nat.mul_mod, hmul_inv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (e.vert 0).isLt]
    have hD_step : ∀ j : Fin n,
        periodicWindow (stepWordWalk (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩) hn_pos
          (stepWordWalk_closed (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩) (q + 1) j.val = e ↔
        (j = j0 ∧ ∀ i : Fin (q + 1), pat i = true) := by
      intro j
      constructor
      · intro heq
        have hv0 : ((periodicWindow (stepWordWalk (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩) hn_pos
            (stepWordWalk_closed (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩) (q + 1) j.val).vert 0).val =
            (e.vert 0).val := by rw [heq]
        have hj0 : (j.val + 0) % n = j.val := by rw [add_zero, Nat.mod_eq_of_lt j.isLt]
        have hj_eq : j = j0 := (hj_iff j).mp (by
          simp only [periodicWindow, stepWordWalk, Fin.val_zero, hj0, hpref_D j.val (le_of_lt j.isLt), zero_add] at hv0
          exact hv0)
        refine ⟨hj_eq, fun i => ?_⟩
        have hcur := congrArg (fun w => (w.vert i.castSucc).val) heq
        have hnxt := congrArg (fun w => (w.vert i.succ).val) heq
        dsimp [periodicWindow, stepWordWalk] at hcur hnxt
        rw [hpref_D _ (le_of_lt (Nat.mod_lt _ hn_pos)), zero_add] at hcur hnxt
        have h1 : (e.vert i.succ).val = ((e.vert i.castSucc).val + a) % n := by
          rw [← hcur, ← hnxt, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_add_mod]
          congr 1; ring
        simp [pat, h1]
      · rintro ⟨rfl, hall⟩
        apply m42_walkK_ext; funext t; apply Fin.ext
        have hind : ∀ (m : ℕ) (hm : m < q + 2),
            (((j0.val + m) % n) * a) % n = (e.vert ⟨m, hm⟩).val := fun m => by
          induction m with
          | zero =>
              intro _; rw [add_zero, Nat.mod_eq_of_lt j0.isLt]
              exact (hj_iff j0).mpr rfl
          | succ m ihm =>
              intro hm
              have h1 := he_pat ⟨m, by omega⟩
              simp only [hall ⟨m, by omega⟩, ↓reduceIte] at h1
              have hsucc : (⟨m, by omega⟩ : Fin (q + 1)).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
              have hcast : (⟨m, by omega⟩ : Fin (q + 1)).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
              rw [← hsucc, h1, hcast, ← ihm (by omega), Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_add_mod]
              congr 1; ring
        change (0 + stepWordPrefix a n uD ((j0.val + t.val) % n)) % n = (e.vert t).val
        rw [hpref_D _ (le_of_lt (Nat.mod_lt _ hn_pos)), zero_add]
        exact hind t.val t.isLt
    simp only [periodicWindowCount, hD_step]
    by_cases hall : ∀ i : Fin (q + 1), pat i = true
    · rw [ite_eq_left hall]
      have : (Finset.univ.filter fun j : Fin n => j = j0 ∧ ∀ i : Fin (q + 1), pat i = true) = {j0} := by
        ext j; simp [hall]
      rw [this, Finset.card_singleton, Nat.cast_one]
    · rw [ite_eq_right hall]
      have : (Finset.univ.filter fun j : Fin n => j = j0 ∧ ∀ i : Fin (q + 1), pat i = true) = ∅ := by
        ext j; simp [hall]
      rw [this, Finset.card_empty, Nat.cast_zero]
  have hword_bal := m42_stepCircle_word_balance hq ha3 ha_lo ha_hi
  have hn2 : 2 ≤ n := by dsimp [n]; nlinarith only [hq, ha3]
  have hout : ∀ v : Fin n, ∃ u, F.adj v u = true := fun v =>
    ⟨⟨(v.val + 1) % n, Nat.mod_lt _ hn_pos⟩, by
      simp only [F, stepCircleDigraph, decide_eq_true_eq]
      have hmod : ((v.val + 1) % n + n - v.val) % n = 1 := by
        have hv := v.isLt
        by_cases h1 : v.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1, show v.val + 1 + n - v.val = 1 + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [show v.val + 1 = n by omega, Nat.mod_self, zero_add,
            show n - v.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega⟩
  have hin : ∀ v : Fin n, ∃ u, F.adj u v = true := fun v =>
    ⟨⟨(v.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩, by
      simp only [F, stepCircleDigraph, decide_eq_true_eq]
      have hmod : (v.val + n - (v.val + n - 1) % n) % n = 1 := by
        have hv := v.isLt
        by_cases h0 : v.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
            show n - (n - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · rw [show v.val + n - 1 = (v.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : v.val - 1 < n),
            show v.val + n - (v.val - 1) = 1 + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega⟩
  let L1 : Fin (n + n) → ℕ := fun idx => if idx.val < n then LA1 else LA2
  have hL1_pos : ∀ i, 0 < L1 i := fun i => by dsimp [L1, LA1, LA2]; split_ifs <;> omega
  let W1 : ∀ i : Fin (n + n), WalkK F (L1 i) := fun idx =>
    if h : idx.val < n then
      m42_castWalk (by simp [L1, h]) (stepWordWalk (by omega) (by omega) uA1 hdvd_A1 ⟨idx.val, h⟩)
    else
      m42_castWalk (by simp [L1, h]) (stepWordWalk (by omega) (by omega) uA2 hdvd_A2 ⟨idx.val - n, by omega⟩)
  have hW1_cl : ∀ i : Fin (n + n), (W1 i).vert ⟨L1 i, Nat.lt_succ_self _⟩ = (W1 i).vert 0 := fun idx => by
    dsimp only [W1]; split_ifs with h
    · exact m42_castWalk_closed _ _ (stepWordWalk_closed (by omega) (by omega) uA1 hdvd_A1 ⟨idx.val, h⟩)
    · exact m42_castWalk_closed _ _ (stepWordWalk_closed (by omega) (by omega) uA2 hdvd_A2 ⟨idx.val - n, by omega⟩)
  let w1 : Fin (n + n) → ℝ := fun _ => 1
  let L0 : Fin (n + n + 2) → ℕ := fun idx =>
    if idx.val < n then LB1 else if idx.val < n + n then LB2 else n
  have hL0_pos : ∀ j, 0 < L0 j := fun j => by dsimp [L0, LB1, LB2, n]; split_ifs <;> omega
  let W0 : ∀ j : Fin (n + n + 2), WalkK F (L0 j) := fun idx =>
    if h1 : idx.val < n then
      m42_castWalk (by simp [L0, h1]) (stepWordWalk (by omega) (by omega) uB1 hdvd_B1 ⟨idx.val, h1⟩)
    else if h2 : idx.val < n + n then
      m42_castWalk (by simp [L0, h1, h2]) (stepWordWalk (by omega) (by omega) uB2 hdvd_B2 ⟨idx.val - n, by omega⟩)
    else if h3 : idx.val = n + n then
      m42_castWalk (by simp [L0, h1, h2]) (stepWordWalk (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩)
    else
      m42_castWalk (by simp [L0, h1, h2]) (stepWordWalk (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩)
  have hW0_cl : ∀ j : Fin (n + n + 2), (W0 j).vert ⟨L0 j, Nat.lt_succ_self _⟩ = (W0 j).vert 0 := fun idx => by
    by_cases h1 : idx.val < n
    · dsimp only [W0]; rw [dite_eq_left h1]
      exact m42_castWalk_closed _ _ (stepWordWalk_closed (by omega) (by omega) uB1 hdvd_B1 ⟨idx.val, h1⟩)
    · by_cases h2 : idx.val < n + n
      · dsimp only [W0]; rw [dite_eq_right h1, dite_eq_left h2]
        exact m42_castWalk_closed _ _ (stepWordWalk_closed (by omega) (by omega) uB2 hdvd_B2 ⟨idx.val - n, by omega⟩)
      · by_cases h3 : idx.val = n + n
        · dsimp only [W0]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
          exact m42_castWalk_closed _ _ (stepWordWalk_closed (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩)
        · dsimp only [W0]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
          exact m42_castWalk_closed _ _ (stepWordWalk_closed (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩)
  let w0 : Fin (n + n + 2) → ℝ := fun idx => if idx.val = n + n + 1 then (q : ℝ) else 1
  have hsum_L1 : ∀ g : Fin (n + n) → ℝ,
      ∑ i : Fin (n + n), g i =
      (∑ x : Fin n, g ⟨x.val, by omega⟩) + (∑ x : Fin n, g ⟨n + x.val, by omega⟩) := fun g => by
    rw [Fin.sum_univ_add]; rfl
  have hsum_L0 : ∀ g : Fin (n + n + 2) → ℝ,
      ∑ j : Fin (n + n + 2), g j =
      (∑ x : Fin n, g ⟨x.val, by omega⟩) + (∑ x : Fin n, g ⟨n + x.val, by omega⟩) +
      g ⟨n + n, by omega⟩ + g ⟨n + n + 1, by omega⟩ := fun g => by
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]
    have h1 : ∑ x : Fin n, g (Fin.castAdd 2 (Fin.castAdd n x)) = ∑ x : Fin n, g ⟨x.val, by omega⟩ :=
      Finset.sum_congr rfl fun x _ => congrArg g (Fin.ext rfl)
    have h2 : ∑ x : Fin n, g (Fin.castAdd 2 (Fin.natAdd n x)) = ∑ x : Fin n, g ⟨n + x.val, by omega⟩ :=
      Finset.sum_congr rfl fun x _ => congrArg g (Fin.ext rfl)
    have h3 : g (Fin.natAdd (n + n) 0) = g ⟨n + n, by omega⟩ := congrArg g (Fin.ext (by simp))
    have h4 : g (Fin.natAdd (n + n) 1) = g ⟨n + n + 1, by omega⟩ := congrArg g (Fin.ext (by simp))
    rw [h1, h2, h3, h4]; ring
  refine rJet_integral_cocycle_depth_obstruction (q := q) (r := q) (k := 2 * q) (by omega) (by omega)
    hout hin L1 hL1_pos W1 hW1_cl w1 (fun _ => by norm_num)
    L0 hL0_pos W0 hW0_cl w0 (fun j => by dsimp only [w0]; split_ifs <;> positivity) ?_ ?_
  · intro e
    rw [hsum_L1, hsum_L0]
    have hA1_term : ∀ x : Fin n,
        w1 ⟨x.val, by omega⟩ * (periodicWindowCount (W1 ⟨x.val, by omega⟩) (hL1_pos _) (hW1_cl _) e : ℝ) =
        (periodicWindowCount (stepWordWalk (by omega) (by omega) uA1 hdvd_A1 x) (by dsimp [LA1]; omega)
          (stepWordWalk_closed (by omega) (by omega) uA1 hdvd_A1 x) e : ℝ) := fun x => by
      have hx : x.val < n := x.isLt
      dsimp only [w1]; rw [one_mul]
      refine congrArg Nat.cast (m42_periodicWindowCount_congr (by dsimp only [L1]; rw [ite_eq_left hx])
        (fun k h1 h2 => by dsimp only [W1]; rw [dite_eq_left hx]; rfl) _ _ _ _ e)
    have hA2_term : ∀ x : Fin n,
        w1 ⟨n + x.val, by omega⟩ * (periodicWindowCount (W1 ⟨n + x.val, by omega⟩) (hL1_pos _) (hW1_cl _) e : ℝ) =
        (periodicWindowCount (stepWordWalk (by omega) (by omega) uA2 hdvd_A2 x) (by dsimp [LA2]; omega)
          (stepWordWalk_closed (by omega) (by omega) uA2 hdvd_A2 x) e : ℝ) := fun x => by
      have hx : ¬(n + x.val < n) := by omega
      dsimp only [w1]; rw [one_mul]
      refine congrArg Nat.cast (m42_periodicWindowCount_congr (by dsimp only [L1]; rw [ite_eq_right hx])
        (fun k h1 h2 => by
          dsimp only [W1]; rw [dite_eq_right hx]
          have hfin : (⟨n + x.val - n, by omega⟩ : Fin n) = x := Fin.ext (Nat.add_sub_cancel_left n x.val)
          rw [hfin]; rfl) _ _ _ _ e)
    have hB1_term : ∀ x : Fin n,
        w0 ⟨x.val, by omega⟩ * (periodicWindowCount (W0 ⟨x.val, by omega⟩) (hL0_pos _) (hW0_cl _) e : ℝ) =
        (periodicWindowCount (stepWordWalk (by omega) (by omega) uB1 hdvd_B1 x) (by dsimp [LB1]; omega)
          (stepWordWalk_closed (by omega) (by omega) uB1 hdvd_B1 x) e : ℝ) := fun x => by
      have hx : x.val < n := x.isLt
      have hne : x.val ≠ n + n + 1 := by omega
      dsimp only [w0]; rw [ite_eq_right hne, one_mul]
      refine congrArg Nat.cast (m42_periodicWindowCount_congr (by dsimp only [L0]; rw [ite_eq_left hx])
        (fun k h1 h2 => by dsimp only [W0]; rw [dite_eq_left hx]; rfl) _ _ _ _ e)
    have hB2_term : ∀ x : Fin n,
        w0 ⟨n + x.val, by omega⟩ * (periodicWindowCount (W0 ⟨n + x.val, by omega⟩) (hL0_pos _) (hW0_cl _) e : ℝ) =
        (periodicWindowCount (stepWordWalk (by omega) (by omega) uB2 hdvd_B2 x) (by dsimp [LB2]; omega)
          (stepWordWalk_closed (by omega) (by omega) uB2 hdvd_B2 x) e : ℝ) := fun x => by
      have hx1 : ¬(n + x.val < n) := by omega
      have hx2 : n + x.val < n + n := by omega
      have hne : n + x.val ≠ n + n + 1 := by omega
      dsimp only [w0]; rw [ite_eq_right hne, one_mul]
      refine congrArg Nat.cast (m42_periodicWindowCount_congr
        (by dsimp only [L0]; rw [ite_eq_right hx1, ite_eq_left hx2])
        (fun k h1 h2 => by
          dsimp only [W0]; rw [dite_eq_right hx1, dite_eq_left hx2]
          have hfin : (⟨n + x.val - n, by omega⟩ : Fin n) = x := Fin.ext (Nat.add_sub_cancel_left n x.val)
          rw [hfin]; rfl) _ _ _ _ e)
    have hC_term :
        w0 ⟨n + n, by omega⟩ * (periodicWindowCount (W0 ⟨n + n, by omega⟩) (hL0_pos _) (hW0_cl _) e : ℝ) =
        (periodicWindowCount (stepWordWalk (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩) hn_pos
          (stepWordWalk_closed (by omega) (by omega) uC hdvd_C ⟨0, hn_pos⟩) e : ℝ) := by
      have h1 : ¬(n + n < n) := by omega
      have h2 : ¬(n + n < n + n) := by omega
      have hne : n + n ≠ n + n + 1 := by omega
      dsimp only [w0]; rw [ite_eq_right hne, one_mul]
      refine congrArg Nat.cast (m42_periodicWindowCount_congr
        (by dsimp only [L0]; rw [ite_eq_right h1, ite_eq_right h2])
        (fun k h1' h2' => by dsimp only [W0]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left rfl]; rfl)
        _ _ _ _ e)
    have hD_term :
        w0 ⟨n + n + 1, by omega⟩ * (periodicWindowCount (W0 ⟨n + n + 1, by omega⟩) (hL0_pos _) (hW0_cl _) e : ℝ) =
        (q : ℝ) * (periodicWindowCount (stepWordWalk (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩) hn_pos
          (stepWordWalk_closed (by omega) (by omega) uD hdvd_D ⟨0, hn_pos⟩) e : ℝ) := by
      have h1 : ¬(n + n + 1 < n) := by omega
      have h2 : ¬(n + n + 1 < n + n) := by omega
      have h3 : n + n + 1 ≠ n + n := by omega
      dsimp only [w0]; rw [ite_eq_left rfl]
      congr 1
      refine congrArg Nat.cast (m42_periodicWindowCount_congr
        (by dsimp only [L0]; rw [ite_eq_right h1, ite_eq_right h2])
        (fun k h1' h2' => by dsimp only [W0]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]; rfl)
        _ _ _ _ e)
    have hA1_s : (∑ x : Fin n, w1 ⟨x.val, by omega⟩ * (periodicWindowCount (W1 ⟨x.val, by omega⟩) (hL1_pos _) (hW1_cl _) e : ℝ)) =
        ∑ x : Fin n, (periodicWindowCount (stepWordWalk (by omega) (by omega) uA1 hdvd_A1 x) (by dsimp [LA1]; omega)
          (stepWordWalk_closed (by omega) (by omega) uA1 hdvd_A1 x) e : ℝ) := Finset.sum_congr rfl fun x _ => hA1_term x
    have hA2_s : (∑ x : Fin n, w1 ⟨n + x.val, by omega⟩ * (periodicWindowCount (W1 ⟨n + x.val, by omega⟩) (hL1_pos _) (hW1_cl _) e : ℝ)) =
        ∑ x : Fin n, (periodicWindowCount (stepWordWalk (by omega) (by omega) uA2 hdvd_A2 x) (by dsimp [LA2]; omega)
          (stepWordWalk_closed (by omega) (by omega) uA2 hdvd_A2 x) e : ℝ) := Finset.sum_congr rfl fun x _ => hA2_term x
    have hB1_s : (∑ x : Fin n, w0 ⟨x.val, by omega⟩ * (periodicWindowCount (W0 ⟨x.val, by omega⟩) (hL0_pos _) (hW0_cl _) e : ℝ)) =
        ∑ x : Fin n, (periodicWindowCount (stepWordWalk (by omega) (by omega) uB1 hdvd_B1 x) (by dsimp [LB1]; omega)
          (stepWordWalk_closed (by omega) (by omega) uB1 hdvd_B1 x) e : ℝ) := Finset.sum_congr rfl fun x _ => hB1_term x
    have hB2_s : (∑ x : Fin n, w0 ⟨n + x.val, by omega⟩ * (periodicWindowCount (W0 ⟨n + x.val, by omega⟩) (hL0_pos _) (hW0_cl _) e : ℝ)) =
        ∑ x : Fin n, (periodicWindowCount (stepWordWalk (by omega) (by omega) uB2 hdvd_B2 x) (by dsimp [LB2]; omega)
          (stepWordWalk_closed (by omega) (by omega) uB2 hdvd_B2 x) e : ℝ) := Finset.sum_congr rfl fun x _ => hB2_term x
    rw [hA1_s, hA2_s, hB1_s, hB2_s, hC_term, hD_term]
    let pat : Fin (q + 1) → Bool := fun i => decide ((e.vert i.succ).val = ((e.vert i.castSucc).val + a) % n)
    by_cases hgood : ∀ i : Fin (q + 1), (e.vert i.succ).val = ((e.vert i.castSucc).val + (if pat i then a else 1)) % n
    · rw [sum_periodicWindowCount_stepWord (by omega) (by omega) (by dsimp [LA1]; omega) uA1 hdvd_A1 e hgood,
        sum_periodicWindowCount_stepWord (by omega) (by omega) (by dsimp [LA2]; omega) uA2 hdvd_A2 e hgood,
        sum_periodicWindowCount_stepWord (by omega) (by omega) (by dsimp [LB1]; omega) uB1 hdvd_B1 e hgood,
        sum_periodicWindowCount_stepWord (by omega) (by omega) (by dsimp [LB2]; omega) uB2 hdvd_B2 e hgood,
        hcount_C e hgood, hcount_D e hgood]
      exact hword_bal pat
    · have h0 : ∀ (L : ℕ) (hL : 0 < L) (u : Fin L → Bool) (hd : n ∣ stepWordPrefix a L u L) (x : Fin n),
          (periodicWindowCount (stepWordWalk (by omega) (by omega) u hd x) hL
            (stepWordWalk_closed (by omega) (by omega) u hd x) e : ℝ) = 0 := fun L hL u hd x => by
        exact_mod_cast periodicWindowCount_stepWord_eq_zero_of_bad_step (by omega) (by omega) hL u hd x e hgood
      simp_rw [h0]; simp only [Finset.sum_const_zero, add_zero, mul_zero]
  · -- Winding surplus: `+2` for `a = q`, `+3` for `a = q - 1`!
    rw [hsum_L1, hsum_L0]
    have hdiv_eq : ∀ (x m k : ℕ), 0 < m → k * m ≤ x → x < (k + 1) * m → x / m = k := fun x m k hm h1 h2 => by
      have ha' := (Nat.le_div_iff_mul_le hm).mpr h1
      have hb' := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
      omega
    have hceil_A1 : (LA1 + 2 * q) / (2 * q + 1) = 2 :=
      hdiv_eq _ _ 2 (by omega) (by dsimp [LA1]; omega) (by dsimp [LA1]; omega)
    have hceil_A2 : (LA2 + 2 * q) / (2 * q + 1) = 2 :=
      hdiv_eq _ _ 2 (by omega) (by dsimp [LA2]; omega) (by dsimp [LA2]; omega)
    have hfl_B1 : (2 * LB1) / (2 * q + 1) = 2 :=
      hdiv_eq _ _ 2 (by omega) (by dsimp [LB1]; omega) (by dsimp [LB1]; omega)
    have hfl_B2 : (2 * LB2) / (2 * q + 1) = 1 :=
      hdiv_eq _ _ 1 (by omega) (by dsimp [LB2]; omega) (by dsimp [LB2]; omega)
    have hLHS : (∑ x : Fin n, w1 ⟨x.val, by omega⟩ * (((L1 ⟨x.val, by omega⟩ + 2 * q) / (2 * q + 1) : ℕ) : ℝ)) +
        (∑ x : Fin n, w1 ⟨n + x.val, by omega⟩ * (((L1 ⟨n + x.val, by omega⟩ + 2 * q) / (2 * q + 1) : ℕ) : ℝ)) =
        4 * (n : ℝ) := by
      have h1 : ∀ x : Fin n, w1 ⟨x.val, by omega⟩ * (((L1 ⟨x.val, by omega⟩ + 2 * q) / (2 * q + 1) : ℕ) : ℝ) = 2 := fun x => by
        dsimp only [w1, L1]; rw [ite_eq_left x.isLt, hceil_A1]; norm_num
      have h2 : ∀ x : Fin n, w1 ⟨n + x.val, by omega⟩ * (((L1 ⟨n + x.val, by omega⟩ + 2 * q) / (2 * q + 1) : ℕ) : ℝ) = 2 := fun x => by
        dsimp only [w1, L1]; rw [ite_eq_right (by omega : ¬(n + x.val < n)), hceil_A2]; norm_num
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_congr rfl (fun x _ => h2 x)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hRHS : (∑ x : Fin n, w0 ⟨x.val, by omega⟩ * (((2 * L0 ⟨x.val, by omega⟩) / (2 * q + 1) : ℕ) : ℝ)) +
        (∑ x : Fin n, w0 ⟨n + x.val, by omega⟩ * (((2 * L0 ⟨n + x.val, by omega⟩) / (2 * q + 1) : ℕ) : ℝ)) +
        w0 ⟨n + n, by omega⟩ * (((2 * L0 ⟨n + n, by omega⟩) / (2 * q + 1) : ℕ) : ℝ) +
        w0 ⟨n + n + 1, by omega⟩ * (((2 * L0 ⟨n + n + 1, by omega⟩) / (2 * q + 1) : ℕ) : ℝ) =
        3 * (n : ℝ) + ((q : ℝ) + 1) * (((2 * n) / (2 * q + 1) : ℕ) : ℝ) := by
      have h1 : ∀ x : Fin n, w0 ⟨x.val, by omega⟩ * (((2 * L0 ⟨x.val, by omega⟩) / (2 * q + 1) : ℕ) : ℝ) = 2 := fun x => by
        dsimp only [w0, L0]; rw [ite_eq_right (by omega : x.val ≠ n + n + 1), ite_eq_left x.isLt, hfl_B1]; norm_num
      have h2 : ∀ x : Fin n, w0 ⟨n + x.val, by omega⟩ * (((2 * L0 ⟨n + x.val, by omega⟩) / (2 * q + 1) : ℕ) : ℝ) = 1 := fun x => by
        dsimp only [w0, L0]
        rw [ite_eq_right (by omega : n + x.val ≠ n + n + 1), ite_eq_right (by omega : ¬(n + x.val < n)),
          ite_eq_left (by omega : n + x.val < n + n), hfl_B2]; norm_num
      have h3 : w0 ⟨n + n, by omega⟩ * (((2 * L0 ⟨n + n, by omega⟩) / (2 * q + 1) : ℕ) : ℝ) =
          (((2 * n) / (2 * q + 1) : ℕ) : ℝ) := by
        dsimp only [w0, L0]
        rw [ite_eq_right (by omega : n + n ≠ n + n + 1), ite_eq_right (by omega : ¬(n + n < n)),
          ite_eq_right (by omega : ¬(n + n < n + n)), one_mul]
      have h4 : w0 ⟨n + n + 1, by omega⟩ * (((2 * L0 ⟨n + n + 1, by omega⟩) / (2 * q + 1) : ℕ) : ℝ) =
          (q : ℝ) * (((2 * n) / (2 * q + 1) : ℕ) : ℝ) := by
        dsimp only [w0, L0]
        rw [ite_eq_left rfl, ite_eq_right (by omega : ¬(n + n + 1 < n)),
          ite_eq_right (by omega : ¬(n + n + 1 < n + n))]
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_congr rfl (fun x _ => h2 x), h3, h4]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hLHS, hRHS]
    have hsurp_R : (((q + 1) * ((2 * n) / (2 * q + 1)) : ℕ) : ℝ) < (n : ℝ) := by
      exact_mod_cast m42_stepCircle_winding_surplus hq ha3 ha_lo ha_hi
    push_cast at hsurp_R; linarith

/-- **Flagship All-`q`, All-`a` Closed-Form Depth-`2q` Step-Circle Obstruction (`V62` Thm 3.3):**
    For EVERY `q ≥ 3` and EVERY `a ≥ max 3 (q - 1)`, the extremal step-circle `F_a(q) = C_{qa+1}^{1..a}`
    does NOT admit a homomorphism into `hostTower q (2 * q)` (with ZERO enumeration of `G_{2q}`)! -/
theorem allQ_allA_stepCircle_not_hom_depth_2q {q a : ℕ} (hq : 3 ≤ q) (ha3 : 3 ≤ a) (ha : q - 1 ≤ a) :
    ¬Nonempty (DigraphHom (stepCircleDigraph q a (by omega) (by omega)) (hostTower q (by omega) (2 * q))) := by
  by_cases hle : a ≤ q
  · exact stepCircle_not_hom_depth_2q_core hq ha3 ha hle
  · rintro ⟨ψ⟩
    obtain ⟨φ, _⟩ := universal_floor_embedding_stepCircle hq (by omega : q ≤ a)
    exact stepCircle_not_hom_depth_2q_core hq (by omega) (by omega) le_rfl ⟨{
      map := fun v => ψ.map (φ.map v)
      map_adj := fun u v huv => ψ.map_adj _ _ (φ.map_adj u v huv)
    }⟩

/-! ==========================================================================
    Part 3 — Integer Bellman–Ford Potential & Exact 3-Way `r`-Jet Equivalence
    ========================================================================== -/

/-- **Integer Bellman–Ford Potential Theorem:**
    On ANY finite directed graph `adj : Fin m → Fin m → Bool` with integer edge weights
    `w : Fin m → Fin m → ℤ`, if every nonempty closed directed walk has nonnegative total weight,
    then there exists an integer potential `φ : Fin m → ℤ` with `φ v - φ u ≤ w u v` on every arc! -/
theorem integer_bellman_ford_potential {m : ℕ} (adj : Fin m → Fin m → Bool) (w : Fin m → Fin m → ℤ)
    (hcyc : ∀ (L : ℕ) (hL : 0 < L) (γ : Fin L → Fin m),
      (∀ t : Fin L, adj (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) = true) →
      0 ≤ ∑ t : Fin L, w (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩)) :
    ∃ φ : Fin m → ℤ, ∀ u v : Fin m, adj u v = true → φ v - φ u ≤ w u v := by
  -- Bellman–Ford DP: `dp k v` = min weight of any directed walk of length `≤ k` ending at `v`.
  let stepDP : (Fin m → ℤ) → (Fin m → ℤ) := fun d v =>
    (insert (d v) ((Finset.univ.filter fun u => adj u v = true).image fun u => d u + w u v)).min'
      (Finset.insert_nonempty _ _)
  let dp : ℕ → Fin m → ℤ := fun k => Nat.rec (fun _ => (0 : ℤ)) (fun _ d => stepDP d) k
  have hdp_le : ∀ k v, dp (k + 1) v ≤ dp k v := fun k v =>
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hdp_arc : ∀ k u v, adj u v = true → dp (k + 1) v ≤ dp k u + w u v := fun k u v huv =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩))
  -- Lower bound: EVERY walk of length `L` ending at `v` has weight `≥ dp L v` (and by monotonicity `≥ dp k v` for `L ≤ k`).
  have hdp_mono : ∀ {a b : ℕ}, a ≤ b → ∀ v, dp b v ≤ dp a v := by
    intro a b hab
    induction hab with
    | refl => intro _; exact le_rfl
    | @step k _ ih => intro v; exact le_trans (hdp_le k v) (ih v)
  have hwalk_ge : ∀ (L : ℕ) (p : Fin (L + 1) → Fin m),
      (∀ t : Fin L, adj (p t.castSucc) (p t.succ) = true) →
      dp L (p ⟨L, Nat.lt_succ_self L⟩) ≤ ∑ t : Fin L, w (p t.castSucc) (p t.succ) := fun L => by
    induction L with
    | zero => intro _ _; simp [dp]
    | succ L ih =>
        intro p hp
        let p' : Fin (L + 1) → Fin m := fun i => p i.castSucc
        have hp' : ∀ t : Fin L, adj (p' t.castSucc) (p' t.succ) = true := fun t => hp t.castSucc
        have h1 := ih p' hp'
        have h2 := hdp_arc L (p ⟨L, by omega⟩) (p ⟨L + 1, Nat.lt_succ_self _⟩) (hp ⟨L, Nat.lt_succ_self L⟩)
        rw [Fin.sum_univ_castSucc]
        exact le_trans h2 (add_le_add h1 le_rfl)
  -- Realizability: for every `k` and `v`, `dp k v` is attained by an explicit walk of length `L ≤ k`.
  have hdp_realize : ∀ (k : ℕ) (v : Fin m),
      ∃ (L : ℕ) (p : Fin (L + 1) → Fin m), L ≤ k ∧ p ⟨L, Nat.lt_succ_self L⟩ = v ∧
        (∀ t : Fin L, adj (p t.castSucc) (p t.succ) = true) ∧
        ∑ t : Fin L, w (p t.castSucc) (p t.succ) = dp k v := fun k => by
    induction k with
    | zero =>
        intro v
        refine ⟨0, fun _ => v, le_rfl, rfl, fun t => t.elim0, by simp [dp]⟩
    | succ k ih =>
        intro v
        have hmem := Finset.min'_mem
          (insert (dp k v) ((Finset.univ.filter fun u => adj u v = true).image fun u => dp k u + w u v))
          (Finset.insert_nonempty _ _)
        rcases Finset.mem_insert.mp hmem with hsame | himg
        · obtain ⟨L, p, hLk, hpv, hpa, hps⟩ := ih v
          exact ⟨L, p, by omega, hpv, hpa, hps.trans hsame.symm⟩
        · obtain ⟨u, hu, hval⟩ := Finset.mem_image.mp himg
          have huv : adj u v = true := (Finset.mem_filter.mp hu).2
          obtain ⟨L, p, hLk, hpu, hpa, hps⟩ := ih u
          let p' : Fin (L + 1 + 1) → Fin m := fun i =>
            if h : i.val ≤ L then p ⟨i.val, by omega⟩ else v
          refine ⟨L + 1, p', by omega, by simp [p'], fun t => ?_, ?_⟩
          · by_cases ht : t.val < L
            · simp only [p', show t.castSucc.val ≤ L by simp; omega, show t.succ.val ≤ L by simp; omega, ↓reduceDIte]
              exact hpa ⟨t.val, ht⟩
            · have htL : t.val = L := by omega
              simp only [p', show t.castSucc.val ≤ L by simp; omega, show ¬(t.succ.val ≤ L) by simp; omega, ↓reduceDIte]
              have : p ⟨t.castSucc.val, by simp; omega⟩ = u := by
                convert hpu using 2; apply Fin.ext; simp [htL]
              rw [this]; exact huv
          · rw [Fin.sum_univ_castSucc]
            have hprefix : ∑ t : Fin L, w (p' t.castSucc.castSucc) (p' t.castSucc.succ) =
                ∑ t : Fin L, w (p t.castSucc) (p t.succ) :=
              Finset.sum_congr rfl fun t _ => by
                have ht : t.val < L := t.isLt
                simp only [p', Fin.val_castSucc, Fin.val_succ, show t.val ≤ L by omega,
                  show t.val + 1 ≤ L by omega, ↓reduceDIte]
                rfl
            have hlast : w (p' (Fin.last L).castSucc) (p' (Fin.last L).succ) = w u v := by
              simp only [p', Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceDIte, Fin.val_succ,
                show ¬(L + 1 ≤ L) by omega]
              rw [hpu]
            rw [hprefix, hlast, hps]; exact hval
  -- Cycle-excision shortening: any walk of length `L` ending at `v` has weight `≥ dp m v`.
  have hshorten : ∀ (L : ℕ) (p : Fin (L + 1) → Fin m),
      (∀ t : Fin L, adj (p t.castSucc) (p t.succ) = true) →
      dp m (p ⟨L, Nat.lt_succ_self L⟩) ≤ ∑ t : Fin L, w (p t.castSucc) (p t.succ) := fun L => by
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro p hp
      by_cases hLm : L ≤ m
      · exact le_trans (hdp_mono hLm _) (hwalk_ge L p hp)
      · -- `m < L`, so `m < L + 1 = Fintype.card (Fin (L + 1))`: pigeonhole gives `i < j` with `p i = p j`!
        have hnotinj : ¬Function.Injective p := fun hinj => by
          have := Fintype.card_le_of_injective p hinj
          simp only [Fintype.card_fin] at this; omega
        obtain ⟨a, b, hab_eq, hab_ne⟩ := Function.not_injective_iff.mp hnotinj
        have hex_lt : ∃ i j : Fin (L + 1), i.val < j.val ∧ p i = p j := by
          rcases lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with hlt | hgt
          · exact ⟨a, b, hlt, hab_eq⟩
          · exact ⟨b, a, hgt, hab_eq.symm⟩
        obtain ⟨i, j, hij, hpij⟩ := hex_lt
        -- Split the walk `[0..L]` into `[0..i] + [i..j] (nonnegative closed cycle!) + [j..L]`.
        set d := j.val - i.val
        have hd_pos : 0 < d := by omega
        let γ : Fin d → Fin m := fun t => p ⟨i.val + t.val, by omega⟩
        have hγ_cyc : ∀ t : Fin d, adj (γ t) (γ ⟨(t.val + 1) % d, Nat.mod_lt _ hd_pos⟩) = true := fun t => by
          by_cases hlast : t.val + 1 < d
          · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt hlast
            simp only [γ, hmod]
            have h1 := hp ⟨i.val + t.val, by omega⟩
            have heq1 : (⟨i.val + t.val, by omega⟩ : Fin L).castSucc = ⟨i.val + t.val, by omega⟩ := Fin.ext rfl
            have heq2 : (⟨i.val + t.val, by omega⟩ : Fin L).succ = ⟨i.val + (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [heq1, heq2] at h1
          · have ht_eq : t.val + 1 = d := by omega
            have hmod : (t.val + 1) % d = 0 := by rw [ht_eq, Nat.mod_self]
            simp only [γ, hmod, add_zero]
            have h1 := hp ⟨i.val + t.val, by omega⟩
            have heq1 : (⟨i.val + t.val, by omega⟩ : Fin L).castSucc = ⟨i.val + t.val, by omega⟩ := Fin.ext rfl
            have heq2 : (⟨i.val + t.val, by omega⟩ : Fin L).succ = j := Fin.ext (by dsimp; omega)
            have hi_eq : (⟨i.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext rfl
            rw [heq1, heq2, ← hpij] at h1
            rwa [hi_eq]
        have hγ_nn : 0 ≤ ∑ t : Fin d, w (γ t) (γ ⟨(t.val + 1) % d, Nat.mod_lt _ hd_pos⟩) :=
          hcyc d hd_pos γ hγ_cyc
        -- Shortened walk `q` of length `L' = L - d < L` stitching `[0..i]` and `[j..L]`.
        set L' := L - d
        let q : Fin (L' + 1) → Fin m := fun t =>
          if h : t.val ≤ i.val then p ⟨t.val, by omega⟩ else p ⟨t.val + d, by omega⟩
        have hq_adj : ∀ t : Fin L', adj (q t.castSucc) (q t.succ) = true := fun t => by
          by_cases h1 : t.val < i.val
          · simp only [q, Fin.val_castSucc, Fin.val_succ, show t.val ≤ i.val by omega,
              show t.val + 1 ≤ i.val by omega, ↓reduceDIte]
            exact hp ⟨t.val, by omega⟩
          · by_cases h2 : t.val = i.val
            · simp only [q, Fin.val_castSucc, Fin.val_succ, show t.val ≤ i.val by omega,
                show ¬(t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
              have hi_eq : (⟨t.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext h2
              rw [hi_eq, hpij]
              have h1 := hp ⟨j.val, by omega⟩
              have heq1 : (⟨j.val, by omega⟩ : Fin L).castSucc = j := Fin.ext rfl
              have heq2 : (⟨j.val, by omega⟩ : Fin L).succ = ⟨t.val + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [heq1, heq2] at h1
            · simp only [q, Fin.val_castSucc, Fin.val_succ, show ¬(t.val ≤ i.val) by omega,
                show ¬(t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
              have h1 := hp ⟨t.val + d, by omega⟩
              have heq1 : (⟨t.val + d, by omega⟩ : Fin L).castSucc = ⟨t.val + d, by omega⟩ := Fin.ext rfl
              have heq2 : (⟨t.val + d, by omega⟩ : Fin L).succ = ⟨t.val + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [heq1, heq2] at h1
        have hq_end : q ⟨L', Nat.lt_succ_self L'⟩ = p ⟨L, Nat.lt_succ_self L⟩ := by
          dsimp [q]
          by_cases h : L' ≤ i.val
          · have hL_eq : j.val = L := by omega
            have hiL' : L' = i.val := by omega
            rw [dite_eq_left h]
            have : (⟨L', by omega⟩ : Fin (L + 1)) = i := Fin.ext hiL'
            rw [this, hpij]; congr 1; exact Fin.ext hL_eq
          · rw [dite_eq_right h]; congr 1; apply Fin.ext; dsimp; omega
        -- Sum identity: `∑_p = ∑_q + ∑_γ`!
        have hsum_eq : ∑ t : Fin L, w (p t.castSucc) (p t.succ) =
            (∑ t : Fin L', w (q t.castSucc) (q t.succ)) +
            (∑ t : Fin d, w (γ t) (γ ⟨(t.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) := by
          let e_idx : Fin L' ⊕ Fin d ≃ Fin L :=
            { toFun := fun z => match z with
                | Sum.inl t => if t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + d, by omega⟩
                | Sum.inr t => ⟨i.val + t.val, by omega⟩
              invFun := fun t =>
                if h1 : t.val < i.val then Sum.inl ⟨t.val, by omega⟩
                else if h2 : t.val < j.val then Sum.inr ⟨t.val - i.val, by omega⟩
                else Sum.inl ⟨t.val - d, by omega⟩
              left_inv := by
                rintro (t | t)
                · by_cases h : t.val < i.val
                  · simp only [h, ↓reduceIte, ↓reduceDIte]
                  · simp only [h, ↓reduceIte]
                    have h1 : ¬(t.val + d < i.val) := by omega
                    have h2 : ¬(t.val + d < j.val) := by omega
                    simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
                · have h1 : ¬(i.val + t.val < i.val) := by omega
                  have h2 : i.val + t.val < j.val := by omega
                  simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
              right_inv := fun t => by
                by_cases h1 : t.val < i.val
                · simp only [h1, ↓reduceDIte, ↓reduceIte]
                · by_cases h2 : t.val < j.val
                  · simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp; omega
                  · simp only [h1, h2, ↓reduceDIte, show ¬(t.val - d < i.val) by omega, ↓reduceIte]
                    apply Fin.ext; dsimp; omega }
          rw [← Equiv.sum_comp e_idx, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [e_idx, q]
            by_cases h1 : t.val < i.val
            · simp only [h1, ↓reduceIte, show t.val ≤ i.val by omega,
                show t.val + 1 ≤ i.val by omega, ↓reduceDIte]; rfl
            · by_cases h2 : t.val = i.val
              · simp only [h1, ↓reduceIte, show t.val ≤ i.val by omega,
                  show ¬(t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
                have hi_eq : (⟨t.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext h2
                rw [hi_eq, hpij]
                have heq1 : (⟨t.val + d, by omega⟩ : Fin L).castSucc = j := Fin.ext (by dsimp; omega)
                have heq2 : (⟨t.val + d, by omega⟩ : Fin L).succ = ⟨t.val + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq1, heq2]
              · simp only [h1, ↓reduceIte, show ¬(t.val ≤ i.val) by omega,
                  show ¬(t.val + 1 ≤ i.val) by omega, ↓reduceDIte]
                have heq1 : (⟨t.val + d, by omega⟩ : Fin L).castSucc = ⟨t.val + d, by omega⟩ := Fin.ext rfl
                have heq2 : (⟨t.val + d, by omega⟩ : Fin L).succ = ⟨t.val + 1 + d, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq1, heq2]
          · refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [e_idx, γ]
            by_cases hlast : t.val + 1 < d
            · simp only [Nat.mod_eq_of_lt hlast]
              exact congrArg (w _) (congrArg p (Fin.ext (by dsimp; omega)))
            · have ht_eq : t.val + 1 = d := by omega
              simp only [show (t.val + 1) % d = 0 by rw [ht_eq, Nat.mod_self], add_zero]
              have h1 : (⟨i.val + t.val + 1, by omega⟩ : Fin (L + 1)) = j := Fin.ext (by dsimp; omega)
              have h2 : (⟨i.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext rfl
              rw [h1, h2, hpij]
        have hih := ih L' (by omega) q hq_adj
        rw [hq_end] at hih
        linarith
  -- Stabilize at `k = m`: `dp (m + 1) v = dp m v` for all `v`!
  refine ⟨dp m, fun u v huv => ?_⟩
  obtain ⟨L, p, _, hpv, hpa, hps⟩ := hdp_realize (m + 1) v
  have hge := hshorten L p hpa
  rw [hpv, hps] at hge
  have hle := hdp_arc m u v huv
  linarith

/-- Suffix `r`-walk of an `(r + 1)`-walk (dropping vertex `0`). -/
def walkSuffix {n r : ℕ} {F : OrientedDigraph n} (e : WalkK F (r + 1)) : WalkK F r where
  vert := fun i => e.vert i.succ
  step := fun i => e.step i.succ

/-- Existence of an integral `r`-Jet cocycle `φ : WalkK F (r + 1) → ℤ` with
    `m ≤ (2q + 1) * ∑_γ φ ≤ 2m` on every nonempty closed walk `γ` in `F` (`V62` Thm 3.1(i)). -/
def HasRJetIntegralCocycle (q r : ℕ) {n : ℕ} (F : OrientedDigraph n) : Prop :=
  ∃ φ : WalkK F (r + 1) → ℤ,
    ∀ (m : ℕ) (hm : 0 < m) (W : WalkK F m) (hclosed : W.vert ⟨m, Nat.lt_succ_self m⟩ = W.vert 0),
      (m : ℤ) ≤ ((2 * q + 1 : ℕ) : ℤ) * ∑ j : Fin m, φ (periodicWindow W hm hclosed (r + 1) j.val) ∧
      ((2 * q + 1 : ℕ) : ℤ) * ∑ j : Fin m, φ (periodicWindow W hm hclosed (r + 1) j.val) ≤ 2 * (m : ℤ)

/-- Existence of single-vertex integer `r`-synchronizing intervals `I_π = [a π, b π]` on `L^r(F)`
    with `I_π - (2q + 1) φ(e) ⊆ W(I_{π'}) = [a π' - 2, b π' - 1]` (`V62` Thm 3.1(ii)–(iii)). -/
def HasRSyncIntervals (q r : ℕ) {n : ℕ} (F : OrientedDigraph n) : Prop :=
  ∃ (a b : WalkK F r → ℤ) (φ : WalkK F (r + 1) → ℤ),
    (∀ π, a π ≤ b π) ∧
    ∀ e : WalkK F (r + 1),
      a (walkSuffix e) - 2 ≤ a (walkPrefix (Nat.le_succ r) e) - ((2 * q + 1 : ℕ) : ℤ) * φ e ∧
      b (walkPrefix (Nat.le_succ r) e) - ((2 * q + 1 : ℕ) : ℤ) * φ e ≤ b (walkSuffix e) - 1

/-- **Exact 3-Way `r`-Jet Integral Cocycle ↔ `r`-Synchronizing Interval Equivalence (`V62` Thm 3.1(i)–(iii)):**
    For ALL `q ≥ 2`, ALL `r : ℕ`, and ANY finite digraph `F`, an integral `r`-Jet cocycle exists
    if and only if single-vertex integer `r`-synchronizing intervals exist on `L^r(F)`! -/
theorem rJet_cocycle_iff_rSync_intervals {q r n : ℕ} (_hq : 2 ≤ q) (F : OrientedDigraph n) :
    HasRJetIntegralCocycle q r F ↔ HasRSyncIntervals q r F := by
  set p := ((2 * q + 1 : ℕ) : ℤ)
  constructor
  · rintro ⟨φ, hφ⟩
    -- Build the line digraph `L^r(F)` on `Fin (walkKCard F r)` and apply `integer_bellman_ford_potential`!
    set m := walkKCard F r
    let adj : Fin m → Fin m → Bool := fun u v => decide (IsWalkShift (walkKOfFin F u) (walkKOfFin F v))
    have hmerge : ∀ u v : Fin m, adj u v = true →
        ∃ e : WalkK F (r + 1), walkPrefix (Nat.le_succ r) e = walkKOfFin F u ∧ walkSuffix e = walkKOfFin F v := by
      intro u v huv
      obtain ⟨e, h1, h2⟩ := decide_eq_true_iff.mp huv
      exact ⟨e, m42_walkK_ext (funext fun i => (h1 i).symm), m42_walkK_ext (funext fun i => (h2 i).symm)⟩
    have hmerge_uniq : ∀ {e₁ e₂ : WalkK F (r + 1)},
        walkPrefix (Nat.le_succ r) e₁ = walkPrefix (Nat.le_succ r) e₂ →
        walkSuffix e₁ = walkSuffix e₂ → e₁ = e₂ := fun h1 h2 => by
      apply m42_walkK_ext; funext i
      by_cases hi : i.val ≤ r
      · exact congrArg (fun w => w.vert ⟨i.val, by omega⟩) h1
      · have hi' : i = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        subst hi'; exact congrArg (fun w => w.vert ⟨r, Nat.lt_succ_self r⟩) h2
    let edgeOf (u v : Fin m) (h : adj u v = true) : WalkK F (r + 1) := (hmerge u v h).choose
    let w1 : Fin m → Fin m → ℤ := fun u v => if h : adj u v = true then p * φ (edgeOf u v h) - 1 else 0
    let w2 : Fin m → Fin m → ℤ := fun u v => if h : adj u v = true then 2 - p * φ (edgeOf u v h) else 0
    -- Lift any nonempty closed walk in `L^r(F)` to a closed walk in `F` whose `(r+1)`-windows are `edgeOf`!
    have hlift : ∀ (L : ℕ) (hL : 0 < L) (γ : Fin L → Fin m)
        (hγ : ∀ t : Fin L, adj (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) = true),
        (L : ℤ) ≤ p * ∑ t : Fin L, φ (edgeOf (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) (hγ t)) ∧
        p * ∑ t : Fin L, φ (edgeOf (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) (hγ t)) ≤ 2 * (L : ℤ) := by
      intro L hL γ hγ
      let seq (t : ℕ) : Fin m := γ ⟨t % L, Nat.mod_lt _ hL⟩
      have hshift : ∀ t : ℕ, IsWalkShift (walkKOfFin F (seq t)) (walkKOfFin F (seq (t + 1))) := fun t => by
        have hmod : (t + 1) % L = (t % L + 1) % L := (Nat.mod_add_mod t L 1).symm
        have := decide_eq_true_iff.mp (hγ ⟨t % L, Nat.mod_lt _ hL⟩)
        simpa only [seq, hmod] using this
      let W : WalkK F L :=
        { vert := fun i => (walkKOfFin F (seq i.val)).vert 0
          step := fun i => by
            obtain ⟨e, he1, he2⟩ := hshift i.val
            change F.adj ((walkKOfFin F (seq i.val)).vert 0) ((walkKOfFin F (seq (i.val + 1))).vert 0) = true
            rw [he1 0, he2 0]; exact e.step 0 }
      have hclosed : W.vert ⟨L, Nat.lt_succ_self L⟩ = W.vert 0 := by simp [W, seq]
      have hrec : ∀ (d : ℕ) (hd : d ≤ r) (s : ℕ),
          (walkKOfFin F (seq (s + d))).vert 0 = (walkKOfFin F (seq s)).vert ⟨d, by omega⟩ := fun d => by
        induction d with
        | zero => intro _ _; rfl
        | succ d ihd =>
            intro hd s
            obtain ⟨e, he1, he2⟩ := hshift s
            have h1 := ihd (by omega) (s + 1)
            rw [show s + 1 + d = s + (d + 1) by omega] at h1
            rw [h1, he2 ⟨d, by omega⟩,
              show (⟨d, by omega⟩ : Fin (r + 1)).succ = (⟨d + 1, by omega⟩ : Fin (r + 1)).castSucc from Fin.ext rfl,
              ← he1 ⟨d + 1, by omega⟩]
      have hwin_eq : ∀ t : Fin L,
          periodicWindow W hL hclosed (r + 1) t.val =
            edgeOf (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) (hγ t) := fun t => by
        apply hmerge_uniq
        · rw [(hmerge _ _ (hγ t)).choose_spec.1]
          apply m42_walkK_ext; funext i
          change (walkKOfFin F (seq ((t.val + i.val) % L))).vert 0 = (walkKOfFin F (γ t)).vert i
          have hseq_mod : seq ((t.val + i.val) % L) = seq (t.val + i.val) := by simp [seq]
          have hst : seq t.val = γ t := by simp [seq, Nat.mod_eq_of_lt t.isLt]
          rw [hseq_mod, hrec i.val (Nat.le_of_lt_succ i.isLt) t.val, hst]
        · rw [(hmerge _ _ (hγ t)).choose_spec.2]
          apply m42_walkK_ext; funext i
          change (walkKOfFin F (seq ((t.val + (i.val + 1)) % L))).vert 0 =
            (walkKOfFin F (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩)).vert i
          have hseq_mod : seq ((t.val + (i.val + 1)) % L) = seq (t.val + 1 + i.val) := by
            simp only [seq, show t.val + (i.val + 1) = t.val + 1 + i.val by omega, Nat.mod_mod]
          have hst1 : seq (t.val + 1) = γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩ := rfl
          rw [hseq_mod, hrec i.val (Nat.le_of_lt_succ i.isLt) (t.val + 1), hst1]
      have hres := hφ L hL W hclosed
      simp_rw [hwin_eq] at hres
      exact hres
    obtain ⟨α, hα⟩ := integer_bellman_ford_potential adj w2 (fun L hL γ hγ => by
      have hsum : ∑ t : Fin L, w2 (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) =
          2 * (L : ℤ) - p * ∑ t : Fin L, φ (edgeOf (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) (hγ t)) := by
        have hterm : ∀ t : Fin L, w2 (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) =
            2 - p * φ (edgeOf (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) (hγ t)) := fun t => by
          dsimp only [w2]; rw [dite_eq_left (hγ t)]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]; ring
      linarith [(hlift L hL γ hγ).2])
    obtain ⟨β, hβ⟩ := integer_bellman_ford_potential adj w1 (fun L hL γ hγ => by
      have hsum : ∑ t : Fin L, w1 (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) =
          p * ∑ t : Fin L, φ (edgeOf (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) (hγ t)) - (L : ℤ) := by
        have hterm : ∀ t : Fin L, w1 (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) =
            p * φ (edgeOf (γ t) (γ ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩) (hγ t)) - 1 := fun t => by
          dsimp only [w1]; rw [dite_eq_left (hγ t)]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]; ring
      linarith [(hlift L hL γ hγ).1])
    let toFin (π : WalkK F r) : Fin m := (Fintype.equivFin { f : Fin (r + 1) → Fin n // ∀ i : Fin r, F.adj (f i.castSucc) (f i.succ) = true }) ⟨π.vert, π.step⟩
    have hof_to : ∀ π : WalkK F r, walkKOfFin F (toFin π) = π := fun π =>
      m42_walkK_ext (congrArg Subtype.val ((Fintype.equivFin { f : Fin (r + 1) → Fin n // ∀ i : Fin r, F.adj (f i.castSucc) (f i.succ) = true }).symm_apply_apply ⟨π.vert, π.step⟩))
    let C : ℤ := if hm : 0 < m then
        (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun u => α u + β u)
      else 0
    have hC_ge : ∀ u : Fin m, α u + β u ≤ C := fun u => by
      have hm : 0 < m := Fin.pos u
      dsimp only [C]; rw [dite_eq_left hm]
      exact Finset.le_sup' (fun x => α x + β x) (Finset.mem_univ u)
    refine ⟨fun π => α (toFin π), fun π => -β (toFin π) + C, φ, fun π => by linarith [hC_ge (toFin π)], fun e => ?_⟩
    set u := toFin (walkPrefix (Nat.le_succ r) e)
    set v := toFin (walkSuffix e)
    have huv : adj u v = true := by
      simp only [adj, decide_eq_true_eq, u, v, hof_to]
      exact ⟨e, fun i => rfl, fun i => rfl⟩
    have he_eq : edgeOf u v huv = e := hmerge_uniq
      ((hmerge u v huv).choose_spec.1.trans (hof_to _))
      ((hmerge u v huv).choose_spec.2.trans (hof_to _))
    have h1 := hα u v huv
    have h2 := hβ u v huv
    simp only [w2, w1, huv, ↓reduceDIte, he_eq] at h1 h2
    constructor <;> linarith
  · rintro ⟨a, b, φ, _, hfit⟩
    refine ⟨φ, fun m hm W hclosed => ?_⟩
    -- Telescope `a` and `b` around the closed `m`-walk `W`!
    have hpre_eq : ∀ j : Fin m,
        walkPrefix (Nat.le_succ r) (periodicWindow W hm hclosed (r + 1) j.val) =
        periodicWindow W hm hclosed r j.val := fun j => m42_walkK_ext rfl
    have hsuf_eq : ∀ j : Fin m,
        walkSuffix (periodicWindow W hm hclosed (r + 1) j.val) =
        periodicWindow W hm hclosed r ((j.val + 1) % m) := fun j => by
      apply m42_walkK_ext; funext i
      simp only [walkSuffix, periodicWindow, Fin.val_succ]
      congr 2
      rw [Nat.mod_add_mod, show j.val + (i.val + 1) = j.val + 1 + i.val by omega]
    have htel : ∀ f : Fin m → ℤ,
        ∑ j : Fin m, (f ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ - f j) = 0 := fun f => by
      rw [Finset.sum_sub_distrib]
      let σ : Fin m → Fin m := fun j => ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
      have hbij : Function.Bijective σ := by
        refine (Fintype.bijective_iff_injective_and_card σ).mpr ⟨fun x y hxy => Fin.ext ?_, rfl⟩
        have hv := congrArg Fin.val hxy; dsimp [σ] at hv
        have hx := x.isLt; have hy := y.isLt
        by_cases hx1 : x.val + 1 < m <;> by_cases hy1 : y.val + 1 < m
        · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hv; omega
        · rw [Nat.mod_eq_of_lt hx1, show y.val + 1 = m by omega, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt hy1, show x.val + 1 = m by omega, Nat.mod_self] at hv; omega
        · omega
      rw [Fintype.sum_bijective σ hbij _ _ (fun _ => rfl), sub_self]
    have hlo : (m : ℤ) ≤ p * ∑ j : Fin m, φ (periodicWindow W hm hclosed (r + 1) j.val) := by
      have h1 : ∑ j : Fin m, (b (periodicWindow W hm hclosed r j.val) -
          b (periodicWindow W hm hclosed r ((j.val + 1) % m))) ≤
          ∑ j : Fin m, (p * φ (periodicWindow W hm hclosed (r + 1) j.val) - 1) :=
        Finset.sum_le_sum fun j _ => by
          have hj := (hfit (periodicWindow W hm hclosed (r + 1) j.val)).2
          rw [hpre_eq, hsuf_eq] at hj; linarith
      have h0 := htel (fun j : Fin m => b (periodicWindow W hm hclosed r j.val))
      have hneg0 : ∑ j : Fin m, (b (periodicWindow W hm hclosed r j.val) -
          b (periodicWindow W hm hclosed r ((j.val + 1) % m))) = 0 := by
        have : ∀ j : Fin m, b (periodicWindow W hm hclosed r j.val) -
            b (periodicWindow W hm hclosed r ((j.val + 1) % m)) =
            -(b (periodicWindow W hm hclosed r ((j.val + 1) % m)) - b (periodicWindow W hm hclosed r j.val)) :=
          fun _ => by ring
        simp_rw [this, Finset.sum_neg_distrib, h0, neg_zero]
      rw [hneg0, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
      linarith
    have hhi : p * ∑ j : Fin m, φ (periodicWindow W hm hclosed (r + 1) j.val) ≤ 2 * (m : ℤ) := by
      have h1 : ∑ j : Fin m, (a (periodicWindow W hm hclosed r ((j.val + 1) % m)) -
          a (periodicWindow W hm hclosed r j.val)) ≤
          ∑ j : Fin m, (2 - p * φ (periodicWindow W hm hclosed (r + 1) j.val)) :=
        Finset.sum_le_sum fun j _ => by
          have hj := (hfit (periodicWindow W hm hclosed (r + 1) j.val)).1
          rw [hpre_eq, hsuf_eq] at hj; linarith
      have h0 := htel (fun j : Fin m => a (periodicWindow W hm hclosed r j.val))
      rw [h0, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    exact ⟨hlo, hhi⟩

/-- **Width-to-Depth Trimming Converse (`V62` Thm 3.1(iv)):**
    If `F` admits `r`-synchronizing integer intervals `[a π, b π]` of maximum width `≤ M`,
    then `M` trimming steps collapse every interval to a singleton, proving `F → hostTower q (r + M)`! -/
theorem rSync_intervals_width_trimming_to_hostTower {q n : ℕ} (hq : 2 ≤ q) (F : OrientedDigraph n) :
    ∀ (M r : ℕ) (a b : WalkK F r → ℤ) (φ : WalkK F (r + 1) → ℤ),
      (∀ π, a π ≤ b π) →
      (∀ π, b π - a π ≤ (M : ℤ)) →
      (∀ e : WalkK F (r + 1),
        a (walkSuffix e) - 2 ≤ a (walkPrefix (Nat.le_succ r) e) - ((2 * q + 1 : ℕ) : ℤ) * φ e ∧
        b (walkPrefix (Nat.le_succ r) e) - ((2 * q + 1 : ℕ) : ℤ) * φ e ≤ b (walkSuffix e) - 1) →
      Nonempty (DigraphHom F (hostTower q hq (r + M))) := fun M => by
  set p := 2 * q + 1
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  induction M with
  | zero =>
      intro r a b φ hab hwid hfit
      rw [add_zero, hom_hostTower_iff_isWalkHom]
      let c : WalkK F r → Fin p := fun π =>
        ⟨(a π % (p : ℤ)).toNat, by
          have h1 := Int.emod_nonneg (a π) (ne_of_gt hp_pos)
          have h2 := Int.emod_lt_of_pos (a π) hp_pos
          omega⟩
      refine ⟨c, fun u v ⟨e, he1, he2⟩ => ?_⟩
      have hpre : walkPrefix (Nat.le_succ r) e = u := m42_walkK_ext (funext fun i => (he1 i).symm)
      have hsuf : walkSuffix e = v := m42_walkK_ext (funext fun i => (he2 i).symm)
      have hf := hfit e; rw [hpre, hsuf] at hf
      have hau : b u = a u := by have := hwid u; simp at this; linarith [hab u]
      have hav : b v = a v := by have := hwid v; simp at this; linarith [hab v]
      rw [hau, hav] at hf
      set d : ℤ := a v - a u + (p : ℤ) * φ e
      have hd12 : d = 1 ∨ d = 2 := by dsimp only [d]; omega
      simp only [baseHost, decide_eq_true_eq]
      have hdiff_mod : (((c v).val + p - (c u).val) % p : ℕ) = d.toNat := by
        have hcv : ((c v).val : ℤ) = a v % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp_pos))
        have hcu : ((c u).val : ℤ) = a u % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp_pos))
        have hZ : (((((c v).val + p - (c u).val) % p : ℕ) : ℤ)) = d % (p : ℤ) := by
          rw [Int.natCast_emod, show (((c v).val + p - (c u).val : ℕ) : ℤ) = ((c v).val : ℤ) + (p : ℤ) - ((c u).val : ℤ) by
            have := (c u).isLt; omega, hcv, hcu]
          have h1 : (a v % (p : ℤ) + (p : ℤ) - a u % (p : ℤ)) % (p : ℤ) = (a v - a u) % (p : ℤ) := by
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            have hdiv1 := Int.emod_add_mul_ediv (a v) (p : ℤ)
            have hdiv2 := Int.emod_add_mul_ediv (a u) (p : ℤ)
            exact Int.emod_eq_zero_of_dvd ⟨1 - a v / (p : ℤ) + a u / (p : ℤ), by linarith⟩
          rw [h1]; dsimp only [d]; rw [Int.add_mul_emod_self_left]
        have hd_mod : d % (p : ℤ) = d := Int.emod_eq_of_lt (by omega) (by dsimp [p]; omega)
        rw [hd_mod] at hZ; omega
      rw [hdiff_mod]; rcases hd12 with hd1 | hd2
      · simp [hd1]
      · simp [hd2]
  | succ M ih =>
      intro r a b φ hab hwid hfit
      -- One trimming step on `L^{r+1}(F)` strictly shrinks max width from `M + 1` to `M`!
      let a1 : WalkK F (r + 1) → ℤ := fun e =>
        let π := walkPrefix (Nat.le_succ r) e
        let π' := walkSuffix e
        if a π < b π then a π - (p : ℤ) * φ e + 2
        else if a π' ≤ a π - (p : ℤ) * φ e + 1 ∧ a π - (p : ℤ) * φ e + 1 ≤ b π' then a π - (p : ℤ) * φ e + 1
        else a π - (p : ℤ) * φ e + 2
      let b1 : WalkK F (r + 1) → ℤ := fun e =>
        let π := walkPrefix (Nat.le_succ r) e
        let π' := walkSuffix e
        if a π < b π then b π - (p : ℤ) * φ e + 1
        else if a π' ≤ a π - (p : ℤ) * φ e + 1 ∧ a π - (p : ℤ) * φ e + 1 ≤ b π' then a π - (p : ℤ) * φ e + 1
        else a π - (p : ℤ) * φ e + 2
      let φ1 : WalkK F (r + 2) → ℤ := fun e2 => φ (walkSuffix e2)
      have hsub : ∀ e : WalkK F (r + 1), a (walkSuffix e) ≤ a1 e ∧ b1 e ≤ b (walkSuffix e) := fun e => by
        have hf := hfit e; dsimp only [a1, b1]
        split_ifs with h1 h2
        · exact ⟨by linarith, by linarith⟩
        · exact h2
        · have heq : b (walkPrefix (Nat.le_succ r) e) = a (walkPrefix (Nat.le_succ r) e) :=
            le_antisymm (not_lt.mp h1) (hab _)
          rw [heq] at hf
          have hsuf := hab (walkSuffix e)
          constructor <;> omega
      have ha1b1 : ∀ e, a1 e ≤ b1 e := fun e => by
        dsimp only [a1, b1]; split_ifs <;> omega
      have hwid1 : ∀ e, b1 e - a1 e ≤ (M : ℤ) := fun e => by
        have hw := hwid (walkPrefix (Nat.le_succ r) e)
        dsimp only [a1, b1]; split_ifs <;> omega
      have hfit1 : ∀ e2 : WalkK F (r + 2),
          a1 (walkSuffix e2) - 2 ≤ a1 (walkPrefix (Nat.le_succ (r + 1)) e2) - (p : ℤ) * φ1 e2 ∧
          b1 (walkPrefix (Nat.le_succ (r + 1)) e2) - (p : ℤ) * φ1 e2 ≤ b1 (walkSuffix e2) - 1 := fun e2 => by
        set e := walkPrefix (Nat.le_succ (r + 1)) e2
        set e' := walkSuffix e2
        have hmid : walkSuffix e = walkPrefix (Nat.le_succ r) e' := m42_walkK_ext rfl
        have hs := hsub e; rw [hmid] at hs
        have hfe' := hfit e'
        dsimp only [φ1]
        have h1 : a1 e' - 2 ≤ a (walkPrefix (Nat.le_succ r) e') - (p : ℤ) * φ e' := by
          dsimp only [a1]; split_ifs <;> omega
        have h2 : b (walkPrefix (Nat.le_succ r) e') - (p : ℤ) * φ e' ≤ b1 e' - 1 := by
          dsimp only [b1]
          split_ifs with hlt hmem
          · omega
          · have heq : b (walkPrefix (Nat.le_succ r) e') = a (walkPrefix (Nat.le_succ r) e') :=
              le_antisymm (not_lt.mp hlt) (hab _)
            omega
          · have heq : b (walkPrefix (Nat.le_succ r) e') = a (walkPrefix (Nat.le_succ r) e') :=
              le_antisymm (not_lt.mp hlt) (hab _)
            omega
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [show r + (M + 1) = (r + 1) + M by omega]
      exact ih (r + 1) a1 b1 φ1 ha1b1 hwid1 hfit1

/-- **Exact `(q - 1)`-Jet Density Barrier (`V62` Thm 3.1(v)):**
    At `r = q - 1`, `HasRSyncIntervals q (q - 1) F` (equivalently `HasRJetIntegralCocycle q (q - 1) F`)
    on any finite digraph `F` with `δ⁻(F) ≥ 1` constructs exact `IntervalStateData q F` and hence
    unconditionally forbids any strict `2 / (2q + 1)`-test on `F`! -/
theorem rSync_intervals_pred_implies_no_strict_test {q n : ℕ} (hq : 2 ≤ q) (F : OrientedDigraph n)
    (hin : ∀ v : Fin n, ∃ u, F.adj u v = true)
    (hsync : HasRSyncIntervals q (q - 1) F) :
    ∀ w : Fin n → ℝ, ¬PassesStrictTest F.adjMat (2 / ((2 * q + 1 : ℕ) : ℝ)) w := by
  let r := q - 1
  obtain ⟨a, b, φ, hab, hfit⟩ := hsync
  let S := walkKCard F r
  let toFin (π : WalkK F r) : Fin S := (Fintype.equivFin { f : Fin (r + 1) → Fin n // ∀ i : Fin r, F.adj (f i.castSucc) (f i.succ) = true }) ⟨π.vert, π.step⟩
  have hof_to : ∀ π : WalkK F r, walkKOfFin F (toFin π) = π := fun π =>
    m42_walkK_ext (congrArg Subtype.val ((Fintype.equivFin { f : Fin (r + 1) → Fin n // ∀ i : Fin r, F.adj (f i.castSucc) (f i.succ) = true }).symm_apply_apply ⟨π.vert, π.step⟩))
  -- Every vertex `v` is the endpoint of at least one `r`-walk since `δ⁻(F) ≥ 1`.
  have hex_walk : ∀ (k : ℕ) (v : Fin n), ∃ π : WalkK F k, π.vert ⟨k, Nat.lt_succ_self k⟩ = v := fun k => by
    induction k with
    | zero => intro v; exact ⟨⟨fun _ => v, fun i => i.elim0⟩, rfl⟩
    | succ k ih =>
        intro v
        obtain ⟨u, huv⟩ := hin v
        obtain ⟨π, hπ⟩ := ih u
        refine ⟨{
          vert := fun i => if h : i.val ≤ k then π.vert ⟨i.val, by omega⟩ else v
          step := fun i => by
            by_cases hi : i.val < k
            · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ k by omega,
                show i.val + 1 ≤ k by omega, ↓reduceDIte]
              exact π.step ⟨i.val, hi⟩
            · have hik : i.val = k := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ k by omega,
                show ¬(i.val + 1 ≤ k) by omega, ↓reduceDIte]
              have : π.vert ⟨i.val, by omega⟩ = u := by convert hπ using 2; exact Fin.ext hik
              rw [this]; exact huv
        }, by simp⟩
  -- Append vertex `w` to an `r`-walk `π` ending at `v` along `F.adj v w = true`.
  let extWalk {v w : Fin n} (hvw : F.adj v w = true) (π : WalkK F r) (hπ : π.vert ⟨r, Nat.lt_succ_self r⟩ = v) :
      WalkK F (r + 1) :=
    { vert := fun i => if h : i.val ≤ r then π.vert ⟨i.val, by omega⟩ else w
      step := fun i => by
        by_cases hi : i.val < r
        · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ r by omega,
            show i.val + 1 ≤ r by omega, ↓reduceDIte]
          exact π.step ⟨i.val, hi⟩
        · have hir : i.val = r := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ r by omega,
            show ¬(i.val + 1 ≤ r) by omega, ↓reduceDIte]
          have : π.vert ⟨i.val, by omega⟩ = v := by convert hπ using 2; exact Fin.ext hir
          rw [this]; exact hvw }
  let D : IntervalStateData q F :=
    { S := S
      states := fun v => Finset.univ.filter fun s : Fin S => (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v
      states_nonempty := fun v => by
        obtain ⟨π, hπ⟩ := hex_walk r v
        exact ⟨toFin π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hof_to]; exact hπ⟩⟩
      lo := fun _ s => a (walkKOfFin F s)
      hi := fun _ s => b (walkKOfFin F s)
      lo_le_hi := fun _ s _ => hab (walkKOfFin F s)
      trans := fun {v w} hvw s =>
        if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
          toFin (walkSuffix (extWalk hvw (walkKOfFin F s) hs))
        else s
      trans_mem := fun {v w} hvw s hs => by
        have hsv : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v := (Finset.mem_filter.mp hs).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsv, ↓reduceDIte, hof_to]
        simp [walkSuffix, extWalk]
      shift := fun {v w} hvw s =>
        if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
          -((2 * q + 1 : ℕ) : ℤ) * φ (extWalk hvw (walkKOfFin F s) hs)
        else 0
      shift_dvd := fun {v w} hvw s _ => by
        split_ifs
        · exact ⟨-φ _, by ring⟩
        · exact dvd_zero _
      window_fit := fun {v w} hvw s hs => by
        have hsv : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v := (Finset.mem_filter.mp hs).2
        simp only [hsv, ↓reduceDIte, hof_to]
        have hf := hfit (extWalk hvw (walkKOfFin F s) hsv)
        have hpre : walkPrefix (Nat.le_succ r) (extWalk hvw (walkKOfFin F s) hsv) = walkKOfFin F s := by
          apply m42_walkK_ext; funext i; simp [walkPrefix, extWalk, Nat.le_of_lt_succ i.isLt]
        rw [hpre] at hf
        constructor <;> linarith
      const_after_pred := fun W {s₁ s₂} hs₁ hs₂ => by
        -- After `t` steps along `W`, the last `t + 1` vertices of `walkTransRaw` are fixed by `W`!
        have htrack : ∀ (t : ℕ) (ht : t ≤ r) (U : WalkK F t) (s : Fin S),
            (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = U.vert 0 →
            (walkKOfFin F (walkTransRaw (fun {v w} hvw s =>
              if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
                toFin (walkSuffix (extWalk hvw (walkKOfFin F s) hs))
              else s) U s)).vert ⟨r, Nat.lt_succ_self r⟩ = U.vert ⟨t, Nat.lt_succ_self t⟩ ∧
            ∀ j : Fin (t + 1),
              (walkKOfFin F (walkTransRaw (fun {v w} hvw s =>
                if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
                  toFin (walkSuffix (extWalk hvw (walkKOfFin F s) hs))
                else s) U s)).vert ⟨r - t + j.val, by omega⟩ = U.vert j := fun t => by
          induction t with
          | zero =>
              intro _ U s hs
              refine ⟨hs, fun j => ?_⟩
              have hj0 : j = 0 := Fin.ext (by omega)
              subst hj0
              change (walkKOfFin F s).vert ⟨r - 0 + 0, by omega⟩ = U.vert 0
              exact (congrArg (walkKOfFin F s).vert (Fin.ext rfl)).trans hs
          | succ t iht =>
              intro ht U s hs
              have hfull : ∀ (k : ℕ) (hk : k ≤ r) (V : WalkK F k) (s0 : Fin S),
                  (walkKOfFin F s0).vert ⟨r, Nat.lt_succ_self r⟩ = V.vert 0 →
                  ∀ i : Fin (r + 1),
                    (walkKOfFin F (walkTransRaw (fun {v w} hvw s =>
                      if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
                        toFin (walkSuffix (extWalk hvw (walkKOfFin F s) hs))
                      else s) V s0)).vert i =
                    if h : i.val + k ≤ r then (walkKOfFin F s0).vert ⟨i.val + k, by omega⟩
                    else V.vert ⟨i.val + k - r, by omega⟩ := fun k => by
                induction k with
                | zero =>
                    intro _ V s0 _ i
                    have hi : i.val + 0 ≤ r := Nat.le_of_lt_succ i.isLt
                    rw [dite_eq_left hi]
                    change (walkKOfFin F s0).vert i = (walkKOfFin F s0).vert ⟨i.val + 0, by omega⟩
                    exact congrArg (walkKOfFin F s0).vert (Fin.ext (by simp))
                | succ k ihk =>
                    intro hk V s0 hs0 i
                    let V' : WalkK F k := ⟨fun m => V.vert m.succ, fun m => V.step m.succ⟩
                    let s1 : Fin S := toFin (walkSuffix (extWalk (V.step ⟨0, Nat.zero_lt_succ k⟩) (walkKOfFin F s0) hs0))
                    have hs1 : (walkKOfFin F s1).vert ⟨r, Nat.lt_succ_self r⟩ = V'.vert 0 := by
                      dsimp only [s1, V']; rw [hof_to]; simp [walkSuffix, extWalk]
                    have heq_rec : walkTransRaw (fun {v w} hvw s =>
                        if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
                          toFin (walkSuffix (extWalk hvw (walkKOfFin F s) hs))
                        else s) V s0 =
                      walkTransRaw (fun {v w} hvw s =>
                        if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
                          toFin (walkSuffix (extWalk hvw (walkKOfFin F s) hs))
                        else s) V' s1 := by
                      change walkTransRaw _ V' (if hs' : (walkKOfFin F s0).vert ⟨r, Nat.lt_succ_self r⟩ = V.vert 0 then
                        toFin (walkSuffix (extWalk (V.step ⟨0, Nat.zero_lt_succ k⟩) (walkKOfFin F s0) hs')) else s0) = _
                      rw [dite_eq_left hs0]
                    rw [heq_rec, ihk (by omega) V' s1 hs1 i]
                    by_cases h1 : i.val + k ≤ r
                    · rw [dite_eq_left h1]
                      dsimp only [s1]; rw [hof_to]; dsimp only [walkSuffix, extWalk]
                      by_cases h2 : i.val + (k + 1) ≤ r
                      · rw [dite_eq_left h2, dite_eq_left (by simp; omega)]
                        exact congrArg (walkKOfFin F s0).vert (Fin.ext (by simp; omega))
                      · have heq_r : i.val + k = r := by omega
                        rw [dite_eq_right h2, dite_eq_right (by simp; omega)]
                        exact congrArg V.vert (Fin.ext (by simp; omega))
                    · rw [dite_eq_right h1, dite_eq_right (by omega)]
                      dsimp only [V']; exact congrArg V.vert (Fin.ext (by simp; omega))
              have hu := hfull (t + 1) ht U s hs
              refine ⟨by simpa using hu ⟨r, Nat.lt_succ_self r⟩, fun j => ?_⟩
              have hj := hu ⟨r - (t + 1) + j.val, by omega⟩
              by_cases hj0 : j.val = 0
              · have hle : r - (t + 1) + j.val + (t + 1) ≤ r := by omega
                rw [dite_eq_left hle] at hj
                have : (⟨r - (t + 1) + j.val + (t + 1), by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [this, hs] at hj
                rw [hj]; congr 1; exact Fin.ext hj0.symm
              · have hgt : ¬(r - (t + 1) + j.val + (t + 1) ≤ r) := by omega
                rw [dite_eq_right hgt] at hj
                rw [hj]; congr 1; apply Fin.ext; dsimp; omega
        have h1 := (htrack r le_rfl W s₁ (Finset.mem_filter.mp hs₁).2).2
        have h2 := (htrack r le_rfl W s₂ (Finset.mem_filter.mp hs₂).2).2
        have hwalk_eq : walkKOfFin F (walkTransRaw (fun {v w} hvw s =>
            if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
              toFin (walkSuffix (extWalk hvw (walkKOfFin F s) hs))
            else s) W s₁) =
          walkKOfFin F (walkTransRaw (fun {v w} hvw s =>
            if hs : (walkKOfFin F s).vert ⟨r, Nat.lt_succ_self r⟩ = v then
              toFin (walkSuffix (extWalk hvw (walkKOfFin F s) hs))
            else s) W s₂) := by
          apply m42_walkK_ext; funext j
          have h1j := h1 j; have h2j := h2 j
          have hidx : (⟨r - r + j.val, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp)
          rw [hidx] at h1j h2j; exact h1j.trans h2j.symm
        -- `walkKOfFin F` is injective!
        have hinj : Function.Injective (walkKOfFin F (k := r)) := fun x y hxy => by
          apply (Fintype.equivFin _).symm.injective
          apply Subtype.ext
          exact congrArg WalkK.vert hxy
        exact hinj hwalk_eq }
  intro w hw
  exact (intervalStateData_no_strict_test_and_min_order hq F D w hw.1).1 hw.2

/-! ==========================================================================
    Part 4 — All-`q` Interval-Host Non-Singleton Depth-1 DAG Law (`V63` Thm 2(a))
    ========================================================================== -/

/-- Fast helper: `|x| < p` and `x = p * k` forces `k = 0` without calling `nlinarith` on huge contexts! -/
private lemma m42_int_mul_eq_zero_of_lt {p k x : ℤ} (hp : 0 < p) (hx1 : -p < x) (hx2 : x < p)
    (h : x = p * k) : k = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : k ≤ -1 := by omega
    have h2 : p * k ≤ -p := by nlinarith only [hp, h1]
    omega
  · have h1 : 1 ≤ k := by omega
    have h2 : p ≤ p * k := by nlinarith only [hp, h1]
    omega

/-- Helper characterization of `cyclicIntAdj` via `cyclicIntSub`:
    for `r = 0`, `N^+((a, 0)) = ↑(a + 1, 0) ∪ ↑(a + 2, 0)`;
    for `r ≥ 1`, `N^+((a, r)) = ↑(a + 2, r - 1)`! -/
private lemma cyclicIntAdj_iff_sub {q l : ℕ} (hq : 2 ≤ q) (_hl : l ≤ q)
    (x y : Fin (2 * q + 1) × Fin l) :
    cyclicIntAdj q l x y = true ↔
      if h : x.2.val = 0 then
        cyclicIntSub q l (⟨(x.1.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩) y ∨
        cyclicIntSub q l (⟨(x.1.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩) y
      else
        cyclicIntSub q l (⟨(x.1.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩, ⟨x.2.val - 1, by omega⟩) y := by
  let p := 2 * q + 1
  simp only [cyclicIntAdj, decide_eq_true_eq]
  split_ifs with hx0
  · constructor
    · rintro ⟨d, hd2, hmod, hlen⟩
      by_cases hd_eq2 : d = 2
      · right; refine ⟨0, ?_, by dsimp; omega⟩
        simp only [add_zero]
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
        have hZ : ((x.1.val + 2 : ℕ) : ℤ) % (p : ℤ) = (y.1.val : ℤ) % (p : ℤ) := by
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          exact Int.emod_eq_zero_of_dvd ⟨-k, by dsimp [p]; push_cast at hk ⊢; linarith⟩
        have hN : (x.1.val + 2) % p = y.1.val % p := by exact_mod_cast hZ
        rw [hN, Nat.mod_eq_of_lt y.1.isLt]
      · left
        have hd1 : d ≤ 1 := by omega
        set s : ℕ := (1 - d).toNat
        have hsZ : (s : ℤ) = 1 - d := Int.toNat_of_nonneg (by omega)
        refine ⟨s, ?_, by dsimp; omega⟩
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
        have hZ : ((x.1.val + 1 : ℕ) : ℤ) % (p : ℤ) = ((y.1.val + s : ℕ) : ℤ) % (p : ℤ) := by
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          exact Int.emod_eq_zero_of_dvd ⟨-k, by dsimp [p]; push_cast at hk ⊢; linarith⟩
        exact_mod_cast hZ
    · rintro (⟨s, hseq, hslen⟩ | ⟨s, hseq, hslen⟩)
      · refine ⟨1 - (s : ℤ), by omega, ?_, by dsimp at hslen; omega⟩
        have hZ : ((x.1.val + 1 : ℕ) : ℤ) % (p : ℤ) = ((y.1.val + s : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hseq
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ)
        exact Int.emod_eq_zero_of_dvd ⟨-k, by dsimp [p] at hk; push_cast at hk ⊢; linarith⟩
      · refine ⟨2 - (s : ℤ), by omega, ?_, by dsimp at hslen; omega⟩
        have hZ : ((x.1.val + 2 : ℕ) : ℤ) % (p : ℤ) = ((y.1.val + s : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hseq
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ)
        exact Int.emod_eq_zero_of_dvd ⟨-k, by dsimp [p] at hk; push_cast at hk ⊢; linarith⟩
  · constructor
    · rintro ⟨d, hd2, hmod, hlen⟩
      set s : ℕ := (2 - d).toNat
      have hsZ : (s : ℤ) = 2 - d := Int.toNat_of_nonneg (by omega)
      refine ⟨s, ?_, by dsimp; omega⟩
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
      have hZ : ((x.1.val + 2 : ℕ) : ℤ) % (p : ℤ) = ((y.1.val + s : ℕ) : ℤ) % (p : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact Int.emod_eq_zero_of_dvd ⟨-k, by dsimp [p]; push_cast at hk ⊢; linarith⟩
      exact_mod_cast hZ
    · rintro ⟨s, hseq, hslen⟩
      refine ⟨2 - (s : ℤ), by omega, ?_, by dsimp at hslen; omega⟩
      have hZ : ((x.1.val + 2 : ℕ) : ℤ) % (p : ℤ) = ((y.1.val + s : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hseq
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ)
      exact Int.emod_eq_zero_of_dvd ⟨-k, by dsimp [p] at hk; push_cast at hk ⊢; linarith⟩

/-- Helper: cyclic-interval containment `cyclicIntSub` is reflexive, antisymmetric, and transitive (for `l ≤ q`). -/
private lemma cyclicIntSub_refl {q l : ℕ} (x : Fin (2 * q + 1) × Fin l) : cyclicIntSub q l x x :=
  ⟨0, by rw [add_zero, Nat.mod_eq_of_lt x.1.isLt], by omega⟩

private lemma cyclicIntSub_trans {q l : ℕ} {x y z : Fin (2 * q + 1) × Fin l}
    (h1 : cyclicIntSub q l x y) (h2 : cyclicIntSub q l y z) : cyclicIntSub q l x z := by
  obtain ⟨s1, h1m, h1l⟩ := h1
  obtain ⟨s2, h2m, h2l⟩ := h2
  refine ⟨s2 + s1, ?_, by omega⟩
  rw [h1m, h2m, Nat.mod_add_mod, add_assoc]

private lemma cyclicIntSub_antisymm {q l : ℕ} (_hl : l ≤ q) {x y : Fin (2 * q + 1) × Fin l}
    (h1 : cyclicIntSub q l x y) (h2 : cyclicIntSub q l y x) : x = y := by
  obtain ⟨s1, h1m, h1l⟩ := h1
  obtain ⟨s2, h2m, h2l⟩ := h2
  have hlen : x.2.val = y.2.val := by omega
  have hs1 : s1 = 0 := by omega
  subst hs1; rw [add_zero, Nat.mod_eq_of_lt y.1.isLt] at h1m
  exact Prod.ext (Fin.ext h1m) (Fin.ext hlen)

/-- Helper: in `cyclicIntervalHost q l` (`l ≤ q`), any two cyclic intervals with a common upper bound
    admit a unique least upper bound (join) contained in every common upper bound! -/
private lemma cyclicIntSub_exists_join {q l : ℕ} (hq : 2 ≤ q) (hl : l ≤ q)
    (x₁ x₂ z₀ : Fin (2 * q + 1) × Fin l)
    (h1 : cyclicIntSub q l x₁ z₀) (h2 : cyclicIntSub q l x₂ z₀) :
    ∃ j : Fin (2 * q + 1) × Fin l,
      cyclicIntSub q l x₁ j ∧ cyclicIntSub q l x₂ j ∧
      ∀ z : Fin (2 * q + 1) × Fin l, cyclicIntSub q l x₁ z → cyclicIntSub q l x₂ z → cyclicIntSub q l j z := by
  let p := 2 * q + 1
  obtain ⟨s1, h1m, h1l⟩ := h1
  obtain ⟨s2, h2m, h2l⟩ := h2
  have hz0_lt : z₀.2.val < l := z₀.2.isLt
  -- Explicit join inside `z₀`: start at `z₀.1 + min s1 s2`, end at `z₀.1 + max (s1 + len1) (s2 + len2) - 1`.
  set lo := min s1 s2
  set hi := max (s1 + x₁.2.val + 1) (s2 + x₂.2.val + 1)
  have hlo_lt_hi : lo < hi := by dsimp [lo, hi]; omega
  have hhi_le : hi ≤ z₀.2.val + 1 := by dsimp [hi]; omega
  let j : Fin p × Fin l :=
    (⟨(z₀.1.val + lo) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨hi - lo - 1, by omega⟩)
  have hj1 : cyclicIntSub q l x₁ j := by
    refine ⟨s1 - lo, ?_, by dsimp [j, lo, hi]; omega⟩
    rw [h1m, Nat.mod_add_mod, add_assoc, show lo + (s1 - lo) = s1 by dsimp [lo]; omega]
  have hj2 : cyclicIntSub q l x₂ j := by
    refine ⟨s2 - lo, ?_, by dsimp [j, lo, hi]; omega⟩
    rw [h2m, Nat.mod_add_mod, add_assoc, show lo + (s2 - lo) = s2 by dsimp [lo]; omega]
  refine ⟨j, hj1, hj2, fun z hz1 hz2 => ?_⟩
  obtain ⟨t1, ht1m, ht1l⟩ := hz1
  obtain ⟨t2, ht2m, ht2l⟩ := hz2
  have hz_lt : z.2.val < l := z.2.isLt
  -- Compare `t1 - t2` vs `s1 - s2` mod `p`: since both lie in `[-(l-1), l-1]` and `2l ≤ 2q < p`, they are EQUAL in `ℤ`!
  have hdiff_eq : (t1 : ℤ) - (t2 : ℤ) = (s1 : ℤ) - (s2 : ℤ) := by
    have hZ1 : ((z.1.val + t1 : ℕ) : ℤ) % (p : ℤ) = ((z₀.1.val + s1 : ℕ) : ℤ) % (p : ℤ) := by
      exact_mod_cast ht1m.symm.trans h1m
    have hZ2 : ((z.1.val + t2 : ℕ) : ℤ) % (p : ℤ) = ((z₀.1.val + s2 : ℕ) : ℤ) % (p : ℤ) := by
      exact_mod_cast ht2m.symm.trans h2m
    have hd1 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ1)
    have hd2 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ2)
    have hd : (p : ℤ) ∣ (((t1 : ℤ) - (t2 : ℤ)) - ((s1 : ℤ) - (s2 : ℤ))) := by
      convert dvd_sub hd1 hd2 using 1; push_cast; ring
    obtain ⟨k, hk⟩ := hd
    have hbd1 : -(l : ℤ) < (t1 : ℤ) - (t2 : ℤ) ∧ (t1 : ℤ) - (t2 : ℤ) < (l : ℤ) := by omega
    have hbd2 : -(l : ℤ) < (s1 : ℤ) - (s2 : ℤ) ∧ (s1 : ℤ) - (s2 : ℤ) < (l : ℤ) := by omega
    have hk0 : k = 0 := m42_int_mul_eq_zero_of_lt (by dsimp [p]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega) hk
    rw [hk0, mul_zero] at hk; linarith
  -- Thus `min t1 t2` aligns with `lo = min s1 s2`, giving `j ⊆ z` directly!
  refine ⟨min t1 t2, ?_, ?_⟩
  · by_cases hle : s1 ≤ s2
    · have hlo : lo = s1 := min_eq_left hle
      have hmt : min t1 t2 = t1 := min_eq_left (by omega)
      dsimp only [j]; rw [hlo, hmt, ← h1m, ht1m]
    · have hlo : lo = s2 := min_eq_right (by omega)
      have hmt : min t1 t2 = t2 := min_eq_right (by omega)
      dsimp only [j]; rw [hlo, hmt, ← h2m, ht2m]
  · dsimp only [j, lo, hi]
    omega

/-- **All-`q` Interval-Host Non-Singleton Depth-1 DAG Law (`V63` Thm 2(a)):**
    For ALL `q ≥ 2` and ALL `1 ≤ l ≤ q`, in `R_act(cyclicIntervalHost q l hq)`:
    1. Every active maximal biclique `i` with `2 ≤ (bicliqueLeft G i).card` has a **principal**
       upper filter `U_i = ↑u₀` (hence `|(minU G i)| = 1`).
    2. Consequently, on EVERY non-singleton minimal-antichain arc `i → j`
       (`2 ≤ (minU G i ∩ bicliqueLeft G j).card`), `(bicliqueLeft G i).card = 1` and
       `2 ≤ (bicliqueLeft G j).card`, so NO two such arcs compose into a directed 2-path
       (strict depth-1 bipartite DAG) AND `(T_i).card - (U_i).card < (T_j).card - (U_j).card` strictly! -/
theorem intervalHost_nonSingleton_depth1_dag {q l : ℕ} (hq : 2 ≤ q) (hl1 : 1 ≤ l) (hl : l ≤ q) :
    let G := cyclicIntervalHost q l hq
    let minU : Fin (maxPairCard G) → Finset (Fin ((2 * q + 1) * l)) := fun i =>
      (bicliqueRight G i).filter fun u =>
        ∀ v ∈ bicliqueRight G i, cyclicIntSub q l (finProdFinEquiv.symm v) (finProdFinEquiv.symm u) → v = u
    (∀ i : Fin (maxPairCard G), (bicliqueRight G i).Nonempty → 2 ≤ (bicliqueLeft G i).card →
      (minU i).card = 1) ∧
    (∀ i j : Fin (maxPairCard G), (bicliqueLeft G i).Nonempty →
      2 ≤ (minU i ∩ bicliqueLeft G j).card →
      (bicliqueLeft G i).card = 1 ∧ 2 ≤ (bicliqueLeft G j).card ∧
      ((bicliqueLeft G i).card : ℤ) - (bicliqueRight G i).card <
        ((bicliqueLeft G j).card : ℤ) - (bicliqueRight G j).card) ∧
    (∀ i j k : Fin (maxPairCard G),
      ¬(2 ≤ (minU i ∩ bicliqueLeft G j).card ∧ 2 ≤ (minU j ∩ bicliqueLeft G k).card)) := by
  intro G minU
  let p := 2 * q + 1
  -- Key helper 1: intersecting a principal filter `↑z` with `N^+(x)` is principal (whenever nonempty)!
  have hinter_princ : ∀ (z x : Fin p × Fin l) (y₀ : Fin p × Fin l),
      cyclicIntSub q l z y₀ → cyclicIntAdj q l x y₀ = true →
      ∃ z' : Fin p × Fin l, ∀ y : Fin p × Fin l,
        (cyclicIntSub q l z y ∧ cyclicIntAdj q l x y = true) ↔ cyclicIntSub q l z' y := by
    intro z x y₀ hzy0 hxy0
    rw [cyclicIntAdj_iff_sub hq hl] at hxy0
    by_cases hx0 : x.2.val = 0
    · simp only [hx0, ↓reduceDIte] at hxy0
      set c1 : Fin p × Fin l := (⟨(x.1.val + 1) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨0, by omega⟩)
      set c2 : Fin p × Fin l := (⟨(x.1.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨0, by omega⟩)
      -- Case A: `c1 ⊆ z` or `c2 ⊆ z` ⇒ `z' = z`!
      by_cases hcz : cyclicIntSub q l c1 z ∨ cyclicIntSub q l c2 z
      · refine ⟨z, fun y => ?_⟩
        rw [cyclicIntAdj_iff_sub hq hl]; simp only [hx0, ↓reduceDIte]
        exact ⟨fun h => h.1, fun hzy => ⟨hzy, hcz.elim (fun h => Or.inl (cyclicIntSub_trans h hzy))
          (fun h => Or.inr (cyclicIntSub_trans h hzy))⟩⟩
      · -- Neither `c1` nor `c2` lies in `z`. Either one side has no upper bound with `z`, or one join ⊆ the other!
        have hex12 : (∃ u, cyclicIntSub q l z u ∧ cyclicIntSub q l c1 u) ∨
            (∃ u, cyclicIntSub q l z u ∧ cyclicIntSub q l c2 u) :=
          hxy0.elim (fun h => Or.inl ⟨y₀, hzy0, h⟩) (fun h => Or.inr ⟨y₀, hzy0, h⟩)
        by_cases h1e : ∃ u, cyclicIntSub q l z u ∧ cyclicIntSub q l c1 u
        · by_cases h2e : ∃ u, cyclicIntSub q l z u ∧ cyclicIntSub q l c2 u
          · obtain ⟨u1, hu1z, hu1c⟩ := h1e
            obtain ⟨u2, hu2z, hu2c⟩ := h2e
            obtain ⟨j1, hj1z, hj1c, hj1m⟩ := cyclicIntSub_exists_join hq hl z c1 u1 hu1z hu1c
            obtain ⟨j2, hj2z, hj2c, hj2m⟩ := cyclicIntSub_exists_join hq hl z c2 u2 hu2z hu2c
            -- Prove `j1 ⊆ j2 ∨ j2 ⊆ j1` using that `c2 = c1 + 1` and neither is in `z`!
            have hcomp : cyclicIntSub q l j1 j2 ∨ cyclicIntSub q l j2 j1 := by
              -- Express `c1` inside `u1` and `z` inside `u1`: either `c1` lies to the left or right of `z` in `u1`.
              have ⟨sz1, hsz1m, hsz1l⟩ := hu1z
              have ⟨sc1, hsc1m, hsc1l⟩ := hu1c
              have hnot1 : ¬(sz1 ≤ sc1 ∧ sc1 < sz1 + z.2.val + 1) := by
                rintro ⟨hlo, hhi⟩
                apply hcz; left; refine ⟨sc1 - sz1, ?_, by dsimp [c1]; omega⟩
                rw [hsc1m, hsz1m, Nat.mod_add_mod, add_assoc, show sz1 + (sc1 - sz1) = sc1 by omega]
              have hord1 : sc1 < sz1 ∨ sz1 + z.2.val + 1 ≤ sc1 := by omega
              rcases hord1 with hleft | hright
              · -- `c1` is strictly before `z` in `u1`, so `c1 + 1 = c2` is STILL inside `[sc1, sz1 + len(z) - 1] ⊆ u1`, hence `c2 ⊆ j1`!
                right
                apply hj2m j1 hj1z
                have ⟨tz, htzm, htzl⟩ := hj1z
                have ⟨tc, htcm, htcl⟩ := hj1c
                -- `sc1 + 1 ≤ sz1`, so `c2` sits at offset `tc + 1` inside `j1`!
                have htc_lt : tc + 1 ≤ tz + z.2.val := by
                  obtain ⟨tu, htum, htul⟩ := hj1m u1 hu1z hu1c
                  have h1 : (tu + tc) % p = sc1 % p := by
                    have hA : (u1.1.val + (tu + tc)) % p = (u1.1.val + sc1) % p := by
                      rw [← add_assoc, ← Nat.mod_add_mod, ← htum, ← htcm, hsc1m]
                    have hZ : ((u1.1.val + (tu + tc) : ℕ) : ℤ) % (p : ℤ) = ((u1.1.val + sc1 : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hA
                    have := Int.ModEq.add_left (-(u1.1.val : ℤ)) hZ
                    exact_mod_cast (by simpa [Int.ModEq, add_assoc] using this : ((tu + tc : ℕ) : ℤ) % (p : ℤ) = (sc1 : ℤ) % (p : ℤ))
                  have h2 : (tu + tz) % p = sz1 % p := by
                    have hA : (u1.1.val + (tu + tz)) % p = (u1.1.val + sz1) % p := by
                      rw [← add_assoc, ← Nat.mod_add_mod, ← htum, ← htzm, hsz1m]
                    have hZ : ((u1.1.val + (tu + tz) : ℕ) : ℤ) % (p : ℤ) = ((u1.1.val + sz1 : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hA
                    have := Int.ModEq.add_left (-(u1.1.val : ℤ)) hZ
                    exact_mod_cast (by simpa [Int.ModEq, add_assoc] using this : ((tu + tz : ℕ) : ℤ) % (p : ℤ) = (sz1 : ℤ) % (p : ℤ))
                  have hlt1 : tu + tc < p := by have := u1.2.isLt; omega
                  have hlt2 : tu + tz < p := by have := u1.2.isLt; omega
                  have hlt3 : sc1 < p := by have := u1.2.isLt; omega
                  have hlt4 : sz1 < p := by have := u1.2.isLt; omega
                  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt3] at h1
                  rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt4] at h2
                  omega
                refine ⟨tc + 1, ?_, by dsimp [c2]; omega⟩
                change (x.1.val + 2) % p = (j1.1.val + (tc + 1)) % p
                have hc1m : (x.1.val + 1) % p = (j1.1.val + tc) % p := htcm
                rw [show x.1.val + 2 = (x.1.val + 1) + 1 by omega, Nat.add_mod, hc1m,
                  ← Nat.add_mod, add_assoc]
              · -- `c1` is strictly after `z` in `u1` (`sz1 + len(z) ≤ sc1`). Check `c2` in `u2`:
                have ⟨sz2, hsz2m, hsz2l⟩ := hu2z
                have ⟨sc2, hsc2m, hsc2l⟩ := hu2c
                have hnot2 : ¬(sz2 ≤ sc2 ∧ sc2 < sz2 + z.2.val + 1) := by
                  rintro ⟨hlo, hhi⟩
                  apply hcz; right; refine ⟨sc2 - sz2, ?_, by dsimp [c2]; omega⟩
                  rw [hsc2m, hsz2m, Nat.mod_add_mod, add_assoc, show sz2 + (sc2 - sz2) = sc2 by omega]
                -- Compute `(c2 - z) mod p`: since `c1 - z = sc1 - sz1 ∈ [len(z), l - 1]` and `c2 = c1 + 1`,
                -- `c2 - z ≡ sc1 - sz1 + 1 ∈ [len(z) + 1, l]`! So inside `u2`, `sc2` MUST also be `> sz2`!
                have hsc2_gt : sz2 + z.2.val + 1 ≤ sc2 := by
                  have hZ1 : ((z.1.val + (sc1 - sz1) : ℕ) : ℤ) % (p : ℤ) = (c1.1.val : ℤ) % (p : ℤ) := by
                    have hA : (z.1.val + (sc1 - sz1)) % p = c1.1.val % p := by
                      rw [hsz1m, Nat.mod_add_mod, add_assoc, show sz1 + (sc1 - sz1) = sc1 by omega,
                        ← hsc1m, Nat.mod_eq_of_lt c1.1.isLt]
                    exact_mod_cast hA
                  have hZ2 : ((c1.1.val + 1 : ℕ) : ℤ) % (p : ℤ) = (c2.1.val : ℤ) % (p : ℤ) := by
                    have hA : (c1.1.val + 1) % p = c2.1.val % p := by
                      dsimp [c1, c2]; rw [Nat.mod_add_mod, show x.1.val + 1 + 1 = x.1.val + 2 by omega, Nat.mod_mod]
                    exact_mod_cast hA
                  have hZ3 : ((z.1.val + sc2 : ℕ) : ℤ) % (p : ℤ) = ((c2.1.val + sz2 : ℕ) : ℤ) % (p : ℤ) := by
                    have hA : (z.1.val + sc2) % p = (c2.1.val + sz2) % p := by
                      rw [hsz2m, hsc2m, Nat.mod_add_mod, Nat.mod_add_mod, show u2.1.val + sz2 + sc2 = u2.1.val + sc2 + sz2 by omega]
                    exact_mod_cast hA
                  have hd1 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ1)
                  have hd2 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ2)
                  have hd3 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ3)
                  have hd : (p : ℤ) ∣ (((sc1 - sz1 + 1 : ℕ) : ℤ) + (sz2 : ℤ) - (sc2 : ℤ)) := by
                    convert dvd_sub (dvd_add hd1 hd2) hd3 using 1; push_cast; ring
                  obtain ⟨k, hk⟩ := hd
                  have hu1l := u1.2.isLt; have hu2l := u2.2.isLt
                  have hk0 : k = 0 := m42_int_mul_eq_zero_of_lt (by dsimp [p]; omega)
                    (by dsimp [p]; omega) (by dsimp [p]; omega) hk
                  rw [hk0, mul_zero] at hk; omega
                -- Therefore `c1 = c2 - 1` sits right before `c2` inside `j2`, hence `c1 ⊆ j2` and `j1 ⊆ j2`!
                left
                apply hj1m j2 hj2z
                have ⟨tz, htzm, htzl⟩ := hj2z
                have ⟨tc, htcm, htcl⟩ := hj2c
                have htc_ge : tz + z.2.val + 1 ≤ tc := by
                  obtain ⟨tu, htum, htul⟩ := hj2m u2 hu2z hu2c
                  have h1 : (tu + tc) % p = sc2 % p := by
                    have hA : (u2.1.val + (tu + tc)) % p = (u2.1.val + sc2) % p := by
                      rw [← add_assoc, ← Nat.mod_add_mod, ← htum, ← htcm, hsc2m]
                    have hZ : ((u2.1.val + (tu + tc) : ℕ) : ℤ) % (p : ℤ) = ((u2.1.val + sc2 : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hA
                    have := Int.ModEq.add_left (-(u2.1.val : ℤ)) hZ
                    exact_mod_cast (by simpa [Int.ModEq, add_assoc] using this : ((tu + tc : ℕ) : ℤ) % (p : ℤ) = (sc2 : ℤ) % (p : ℤ))
                  have h2 : (tu + tz) % p = sz2 % p := by
                    have hA : (u2.1.val + (tu + tz)) % p = (u2.1.val + sz2) % p := by
                      rw [← add_assoc, ← Nat.mod_add_mod, ← htum, ← htzm, hsz2m]
                    have hZ : ((u2.1.val + (tu + tz) : ℕ) : ℤ) % (p : ℤ) = ((u2.1.val + sz2 : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hA
                    have := Int.ModEq.add_left (-(u2.1.val : ℤ)) hZ
                    exact_mod_cast (by simpa [Int.ModEq, add_assoc] using this : ((tu + tz : ℕ) : ℤ) % (p : ℤ) = (sz2 : ℤ) % (p : ℤ))
                  have hlt1 : tu + tc < p := by have := u2.2.isLt; omega
                  have hlt2 : tu + tz < p := by have := u2.2.isLt; omega
                  have hlt3 : sc2 < p := by have := u2.2.isLt; omega
                  have hlt4 : sz2 < p := by have := u2.2.isLt; omega
                  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt3] at h1
                  rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt4] at h2
                  omega
                refine ⟨tc - 1, ?_, by dsimp [c1]; omega⟩
                have hc2m : (x.1.val + 2) % p = (j2.1.val + tc) % p := htcm
                have hZ : ((x.1.val + 1 + 1 : ℕ) : ℤ) % (p : ℤ) = ((j2.1.val + (tc - 1) + 1 : ℕ) : ℤ) % (p : ℤ) := by
                  have : j2.1.val + (tc - 1) + 1 = j2.1.val + tc := by omega
                  rw [this, show x.1.val + 1 + 1 = x.1.val + 2 by omega]; exact_mod_cast hc2m
                have := Int.ModEq.add_right (-1 : ℤ) hZ
                exact_mod_cast (by simpa [Int.ModEq] using this : ((x.1.val + 1 : ℕ) : ℤ) % (p : ℤ) = ((j2.1.val + (tc - 1) : ℕ) : ℤ) % (p : ℤ))
            rcases hcomp with h12 | h21
            · refine ⟨j1, fun y => ?_⟩
              rw [cyclicIntAdj_iff_sub hq hl]; simp only [hx0, ↓reduceDIte]
              constructor
              · rintro ⟨hzy, h1 | h2⟩
                · exact hj1m y hzy h1
                · exact cyclicIntSub_trans h12 (hj2m y hzy h2)
              · intro hjy; exact ⟨cyclicIntSub_trans hj1z hjy, Or.inl (cyclicIntSub_trans hj1c hjy)⟩
            · refine ⟨j2, fun y => ?_⟩
              rw [cyclicIntAdj_iff_sub hq hl]; simp only [hx0, ↓reduceDIte]
              constructor
              · rintro ⟨hzy, h1 | h2⟩
                · exact cyclicIntSub_trans h21 (hj1m y hzy h1)
                · exact hj2m y hzy h2
              · intro hjy; exact ⟨cyclicIntSub_trans hj2z hjy, Or.inr (cyclicIntSub_trans hj2c hjy)⟩
          · obtain ⟨u1, hu1z, hu1c⟩ := h1e
            obtain ⟨j1, hj1z, hj1c, hj1m⟩ := cyclicIntSub_exists_join hq hl z c1 u1 hu1z hu1c
            refine ⟨j1, fun y => ?_⟩
            rw [cyclicIntAdj_iff_sub hq hl]; simp only [hx0, ↓reduceDIte]
            constructor
            · rintro ⟨hzy, h1 | h2⟩
              · exact hj1m y hzy h1
              · exact absurd ⟨y, hzy, h2⟩ h2e
            · intro hjy; exact ⟨cyclicIntSub_trans hj1z hjy, Or.inl (cyclicIntSub_trans hj1c hjy)⟩
        · have h2e : ∃ u, cyclicIntSub q l z u ∧ cyclicIntSub q l c2 u := hex12.resolve_left h1e
          obtain ⟨u2, hu2z, hu2c⟩ := h2e
          obtain ⟨j2, hj2z, hj2c, hj2m⟩ := cyclicIntSub_exists_join hq hl z c2 u2 hu2z hu2c
          refine ⟨j2, fun y => ?_⟩
          rw [cyclicIntAdj_iff_sub hq hl]; simp only [hx0, ↓reduceDIte]
          constructor
          · rintro ⟨hzy, h1 | h2⟩
            · exact absurd ⟨y, hzy, h1⟩ h1e
            · exact hj2m y hzy h2
          · intro hjy; exact ⟨cyclicIntSub_trans hj2z hjy, Or.inr (cyclicIntSub_trans hj2c hjy)⟩
    · simp only [hx0, ↓reduceDIte] at hxy0
      set x' : Fin p × Fin l := (⟨(x.1.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨x.2.val - 1, by omega⟩)
      obtain ⟨j, hjz, hjx, hjm⟩ := cyclicIntSub_exists_join hq hl z x' y₀ hzy0 hxy0
      refine ⟨j, fun y => ?_⟩
      rw [cyclicIntAdj_iff_sub hq hl]; simp only [hx0, ↓reduceDIte]
      exact ⟨fun ⟨h1, h2⟩ => hjm y h1 h2, fun hjy => ⟨cyclicIntSub_trans hjz hjy, cyclicIntSub_trans hjx hjy⟩⟩
  -- Key helper 2: intersecting `N^+(x₁) ∩ N^+(x₂)` for DISTINCT length-1 vertices `x₁ ≠ x₂` is principal!
  have hinter_two_len1 : ∀ (x₁ x₂ y₀ : Fin p × Fin l), x₁ ≠ x₂ → x₁.2.val = 0 → x₂.2.val = 0 →
      cyclicIntAdj q l x₁ y₀ = true → cyclicIntAdj q l x₂ y₀ = true →
      ∃ z : Fin p × Fin l, ∀ y : Fin p × Fin l,
        (cyclicIntAdj q l x₁ y = true ∧ cyclicIntAdj q l x₂ y = true) ↔ cyclicIntSub q l z y := by
    intro x₁ x₂ y₀ hne hx1 hx2 h1y0 h2y0
    have hne1 : x₁.1.val ≠ x₂.1.val := fun h => hne (Prod.ext (Fin.ext h) (Fin.ext (hx1.trans hx2.symm)))
    -- Split by the 2-branch `N^+(x₁) = ↑c1 ∪ ↑c2` where `c1 = x₁ + 1, c2 = x₁ + 2`!
    -- Even better: compute `d = (x₂.1 - x₁.1) % p` (`1 ≤ d ≤ 2q`).
    -- By symmetry swap if `d > q`: then `1 ≤ d ≤ q`!
    have hcore : ∀ (a₁ a₂ : Fin p) (y₀ : Fin p × Fin l),
        let d := (a₂.val + p - a₁.val) % p
        1 ≤ d → d ≤ q →
        cyclicIntAdj q l (a₁, ⟨0, by omega⟩) y₀ = true →
        cyclicIntAdj q l (a₂, ⟨0, by omega⟩) y₀ = true →
        ∃ z : Fin p × Fin l, ∀ y : Fin p × Fin l,
          (cyclicIntAdj q l (a₁, ⟨0, by omega⟩) y = true ∧ cyclicIntAdj q l (a₂, ⟨0, by omega⟩) y = true) ↔
          cyclicIntSub q l z y := by
      intro a₁ a₂ y₀ d hd1 hdq h10 h20
      -- Since `1 ≤ d ≤ q`: `a₂ = a₁ + d`. The inner endpoints of `{a₁+1, a₁+2}` and `{a₂+1, a₂+2}` are `a₁ + 2` and `a₂ + 1`!
      -- Wait: if `d = 1`, `a₁ + 2 = a₂ + 1` is a SINGLETON common point `(a₁ + 2, 0)`!
      -- If `2 ≤ d ≤ l`, the minimal spanning interval is `[a₁ + 2, a₂ + 1]` of length `d`!
      -- If `d > l`, NO interval of length `≤ l` can hit both `{a₁+1, a₁+2}` and `{a₂+1, a₂+2}`!
      have hdl : d ≤ l := by
        -- From `y₀`, both `a₁ + r1` (`r1 ∈ {1,2}`) and `a₂ + r2` (`r2 ∈ {1,2}`) lie in `y₀` (len `≤ l`)!
        rw [cyclicIntAdj_iff_sub hq hl] at h10 h20
        simp only [↓reduceDIte] at h10 h20
        have hpt : ∀ (a : Fin p),
            cyclicIntSub q l (⟨(a.val + 1) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨0, by omega⟩) y₀ ∨
            cyclicIntSub q l (⟨(a.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨0, by omega⟩) y₀ →
            ∃ r s : ℕ, (r = 1 ∨ r = 2) ∧ (a.val + r) % p = (y₀.1.val + s) % p ∧ s < l := by
          rintro a (⟨s, hsm, hsl⟩ | ⟨s, hsm, hsl⟩)
          · exact ⟨1, s, Or.inl rfl, hsm, by have := y₀.2.isLt; omega⟩
          · exact ⟨2, s, Or.inr rfl, hsm, by have := y₀.2.isLt; omega⟩
        obtain ⟨r1, s1, hr1, hm1, hs1⟩ := hpt a₁ h10
        obtain ⟨r2, s2, hr2, hm2, hs2⟩ := hpt a₂ h20
        have hda : (a₁.val + d) % p = a₂.val := by
          dsimp only [d]; have h1 := a₁.isLt; have h2 := a₂.isLt
          by_cases hle : a₁.val ≤ a₂.val
          · have hlt : a₂.val - a₁.val < p := by omega
            rw [show a₂.val + p - a₁.val = (a₂.val - a₁.val) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hlt, show a₁.val + (a₂.val - a₁.val) = a₂.val by omega, Nat.mod_eq_of_lt h2]
          · have hlt : a₂.val + p - a₁.val < p := by omega
            rw [Nat.mod_eq_of_lt hlt, show a₁.val + (a₂.val + p - a₁.val) = a₂.val + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        -- Compare `(d + r2 - r1)` vs `(s2 - s1)` mod `p`:
        have hZ : ((d + r2 + s1 : ℕ) : ℤ) % (p : ℤ) = ((r1 + s2 : ℕ) : ℤ) % (p : ℤ) := by
          have hA : (a₁.val + d + r2 + (y₀.1.val + s1)) % p = (a₁.val + r1 + (y₀.1.val + s2)) % p := by
            have h12 : (a₁.val + d + r2) % p = (a₂.val + r2) % p := by
              rw [← Nat.mod_add_mod (a₁.val + d), hda]
            rw [Nat.add_mod (a₁.val + d + r2), h12, hm2, Nat.add_mod (a₁.val + r1), hm1]
            congr 1; omega
          have hAZ : ((a₁.val + y₀.1.val + (d + r2 + s1) : ℕ) : ℤ) % (p : ℤ) =
              ((a₁.val + y₀.1.val + (r1 + s2) : ℕ) : ℤ) % (p : ℤ) := by
            exact_mod_cast (by convert hA using 2 <;> ring)
          have := Int.ModEq.add_left (-((a₁.val + y₀.1.val : ℕ) : ℤ)) hAZ
          simpa [Int.ModEq, add_assoc] using this
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ)
        have hk0 : k = 0 := m42_int_mul_eq_zero_of_lt (by dsimp [p]; omega)
          (by dsimp [p]; rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;> omega)
          (by dsimp [p]; rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;> omega) hk
        rw [hk0, mul_zero] at hk
        rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;> omega
      let z : Fin p × Fin l := (⟨(a₁.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨d - 1, by omega⟩)
      refine ⟨z, fun y => ?_⟩
      rw [cyclicIntAdj_iff_sub hq hl, cyclicIntAdj_iff_sub hq hl]
      simp only [↓reduceDIte]
      have hda : (a₁.val + d) % p = a₂.val := by
        dsimp only [d]; have h1 := a₁.isLt; have h2 := a₂.isLt
        by_cases hle : a₁.val ≤ a₂.val
        · have hlt : a₂.val - a₁.val < p := by omega
          rw [show a₂.val + p - a₁.val = (a₂.val - a₁.val) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hlt, show a₁.val + (a₂.val - a₁.val) = a₂.val by omega, Nat.mod_eq_of_lt h2]
        · have hlt : a₂.val + p - a₁.val < p := by omega
          rw [Nat.mod_eq_of_lt hlt, show a₁.val + (a₂.val + p - a₁.val) = a₂.val + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      constructor
      · rintro ⟨h1, h2⟩
        have hpt : ∀ (a : Fin p),
            cyclicIntSub q l (⟨(a.val + 1) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨0, by omega⟩) y ∨
            cyclicIntSub q l (⟨(a.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨0, by omega⟩) y →
            ∃ r s : ℕ, (r = 1 ∨ r = 2) ∧ (a.val + r) % p = (y.1.val + s) % p ∧ s ≤ y.2.val := by
          rintro a (⟨s, hsm, hsl⟩ | ⟨s, hsm, hsl⟩)
          · exact ⟨1, s, Or.inl rfl, hsm, by omega⟩
          · exact ⟨2, s, Or.inr rfl, hsm, by omega⟩
        obtain ⟨r1, s1, hr1, hm1, hs1⟩ := hpt a₁ h1
        obtain ⟨r2, s2, hr2, hm2, hs2⟩ := hpt a₂ h2
        have hZ : ((d + r2 + s1 : ℕ) : ℤ) % (p : ℤ) = ((r1 + s2 : ℕ) : ℤ) % (p : ℤ) := by
          have hA : (a₁.val + d + r2 + (y.1.val + s1)) % p = (a₁.val + r1 + (y.1.val + s2)) % p := by
            have h12 : (a₁.val + d + r2) % p = (a₂.val + r2) % p := by
              rw [← Nat.mod_add_mod (a₁.val + d), hda]
            rw [Nat.add_mod (a₁.val + d + r2), h12, hm2, Nat.add_mod (a₁.val + r1), hm1]
            congr 1; omega
          have hAZ : ((a₁.val + y.1.val + (d + r2 + s1) : ℕ) : ℤ) % (p : ℤ) =
              ((a₁.val + y.1.val + (r1 + s2) : ℕ) : ℤ) % (p : ℤ) := by
            exact_mod_cast (by convert hA using 2 <;> ring)
          have := Int.ModEq.add_left (-((a₁.val + y.1.val : ℕ) : ℤ)) hAZ
          simpa [Int.ModEq, add_assoc] using this
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ)
        have hy_lt := y.2.isLt
        have hk0 : k = 0 := m42_int_mul_eq_zero_of_lt (by dsimp [p]; omega)
          (by dsimp [p]; rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;> omega)
          (by dsimp [p]; rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;> omega) hk
        rw [hk0, mul_zero] at hk
        -- Hence `s2 - (r2 - 1) - (d - 1) = s1 + (2 - r1)` sits in `[0, y.2.val - (d - 1)]` and matches `(a₁ + 2) % p`!
        refine ⟨s1 + (2 - r1), ?_, by dsimp [z]; rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;> omega⟩
        dsimp only [z]
        rw [show a₁.val + 2 = (a₁.val + r1) + (2 - r1) by rcases hr1 with rfl | rfl <;> omega,
          Nat.add_mod, hm1, ← Nat.add_mod, add_assoc]
      · intro hzy
        constructor
        · right
          exact cyclicIntSub_trans ⟨0, by dsimp only [z, p]; rw [add_zero, Nat.mod_mod], by dsimp [z]; omega⟩ hzy
        · left
          refine cyclicIntSub_trans ⟨d - 1, ?_, by dsimp [z]; omega⟩ hzy
          dsimp only [z]
          change (a₂.val + 1) % p = ((a₁.val + 2) % p + (d - 1)) % p
          rw [Nat.mod_add_mod, show a₁.val + 2 + (d - 1) = (a₁.val + d) + 1 by omega,
            ← Nat.mod_add_mod (a₁.val + d), hda]
    have hsum : (x₂.1.val + p - x₁.1.val) % p + (x₁.1.val + p - x₂.1.val) % p = p := by
      have h1 := x₁.1.isLt; have h2 := x₂.1.isLt
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · rw [show x₂.1.val + p - x₁.1.val = (x₂.1.val - x₁.1.val) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show x₁.1.val + p - x₂.1.val = (x₁.1.val - x₂.1.val) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hx1' : x₁ = (x₁.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hx1)
    have hx2' : x₂ = (x₂.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hx2)
    rw [hx1'] at h1y0 ⊢; rw [hx2'] at h2y0 ⊢
    by_cases hd : (x₂.1.val + p - x₁.1.val) % p ≤ q
    · have hd1 : 1 ≤ (x₂.1.val + p - x₁.1.val) % p := by
        have : (x₁.1.val + p - x₂.1.val) % p < p := Nat.mod_lt _ (by dsimp [p]; omega)
        omega
      exact hcore x₁.1 x₂.1 y₀ hd1 hd h1y0 h2y0
    · have hd2 : (x₁.1.val + p - x₂.1.val) % p ≤ q := by omega
      have hd1 : 1 ≤ (x₁.1.val + p - x₂.1.val) % p := by
        have : (x₂.1.val + p - x₁.1.val) % p < p := Nat.mod_lt _ (by dsimp [p]; omega)
        omega
      obtain ⟨z, hz⟩ := hcore x₂.1 x₁.1 y₀ hd1 hd2 h2y0 h1y0
      exact ⟨z, fun y => by rw [and_comm]; exact hz y⟩
  -- Key helper 3: ANY active biclique `i` with `|T_i| ≥ 2` has a principal upper filter `U_i = ↑z`!
  have hTge2_princ : ∀ i : Fin (maxPairCard G), (bicliqueRight G i).Nonempty → 2 ≤ (bicliqueLeft G i).card →
      ∃ z : Fin p × Fin l, ∀ v : Fin (p * l),
        v ∈ bicliqueRight G i ↔ cyclicIntSub q l z (finProdFinEquiv.symm v) := by
    intro i ⟨v0, hv0⟩ hT2
    have hU_eq : bicliqueRight G i = outCommon G (bicliqueLeft G i) := (bicliqueAdj_isMax G i).1
    have hv0_adj : ∀ t ∈ bicliqueLeft G i, cyclicIntAdj q l (finProdFinEquiv.symm t) (finProdFinEquiv.symm v0) = true :=
      fun t ht => mem_outCommon.mp (hU_eq ▸ hv0) t ht
    obtain ⟨t1, ht1, t2, ht2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (bicliqueLeft G i).card)
    -- First obtain a principal generator `z0` for `{y | t1 → y ∧ t2 → y}`!
    have hbase : ∃ z0 : Fin p × Fin l, ∀ y : Fin p × Fin l,
        (cyclicIntAdj q l (finProdFinEquiv.symm t1) y = true ∧
          cyclicIntAdj q l (finProdFinEquiv.symm t2) y = true) ↔ cyclicIntSub q l z0 y := by
      set x1 := finProdFinEquiv.symm t1
      set x2 := finProdFinEquiv.symm t2
      by_cases h1 : x1.2.val = 0
      · by_cases h2 : x2.2.val = 0
        · exact hinter_two_len1 x1 x2 (finProdFinEquiv.symm v0)
            (fun h => hne (finProdFinEquiv.symm.injective h)) h1 h2 (hv0_adj t1 ht1) (hv0_adj t2 ht2)
        · set z2 : Fin p × Fin l := (⟨(x2.1.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨x2.2.val - 1, by omega⟩)
          have hz2_iff : ∀ y, cyclicIntAdj q l x2 y = true ↔ cyclicIntSub q l z2 y := fun y => by
            rw [cyclicIntAdj_iff_sub hq hl]; simp only [h2, ↓reduceDIte]; rfl
          obtain ⟨z0, hz0⟩ := hinter_princ z2 x1 (finProdFinEquiv.symm v0)
            ((hz2_iff _).mp (hv0_adj t2 ht2)) (hv0_adj t1 ht1)
          exact ⟨z0, fun y => by rw [and_comm, hz2_iff]; exact hz0 y⟩
      · set z1 : Fin p × Fin l := (⟨(x1.1.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨x1.2.val - 1, by omega⟩)
        have hz1_iff : ∀ y, cyclicIntAdj q l x1 y = true ↔ cyclicIntSub q l z1 y := fun y => by
          rw [cyclicIntAdj_iff_sub hq hl]; simp only [h1, ↓reduceDIte]; rfl
        obtain ⟨z0, hz0⟩ := hinter_princ z1 x2 (finProdFinEquiv.symm v0)
          ((hz1_iff _).mp (hv0_adj t1 ht1)) (hv0_adj t2 ht2)
        exact ⟨z0, fun y => by rw [hz1_iff]; exact hz0 y⟩
    obtain ⟨z0, hz0⟩ := hbase
    -- Fold `hinter_princ` over the remaining elements of `bicliqueLeft G i`!
    have hfold : ∀ S : Finset (Fin (p * l)), S ⊆ bicliqueLeft G i →
        ∃ z : Fin p × Fin l, ∀ y : Fin p × Fin l,
          (cyclicIntSub q l z0 y ∧ ∀ t ∈ S, cyclicIntAdj q l (finProdFinEquiv.symm t) y = true) ↔
          cyclicIntSub q l z y := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨z0, fun y => by simp⟩
      | @insert a S ha ih =>
          intro hsub
          obtain ⟨z, hz⟩ := ih ((Finset.subset_insert a S).trans hsub)
          have hzy0 : cyclicIntSub q l z (finProdFinEquiv.symm v0) := (hz _).mp
            ⟨(hz0 _).mp ⟨hv0_adj t1 ht1, hv0_adj t2 ht2⟩, fun t ht => hv0_adj t (hsub (Finset.mem_insert_of_mem ht))⟩
          obtain ⟨z', hz'⟩ := hinter_princ z (finProdFinEquiv.symm a) (finProdFinEquiv.symm v0)
            hzy0 (hv0_adj a (hsub (Finset.mem_insert_self a S)))
          refine ⟨z', fun y => ?_⟩
          rw [← hz', ← hz]
          simp only [Finset.mem_insert, forall_eq_or_imp]; tauto
    obtain ⟨z, hz⟩ := hfold (bicliqueLeft G i) subset_rfl
    refine ⟨z, fun v => ?_⟩
    rw [hU_eq, mem_outCommon, ← hz (finProdFinEquiv.symm v)]
    exact ⟨fun hall => ⟨(hz0 _).mp ⟨hall t1 ht1, hall t2 ht2⟩, hall⟩, fun h => h.2⟩
  -- Part 1: `(minU i).card = 1` whenever `U_i` nonempty and `2 ≤ |T_i|`.
  have hpart1 : ∀ i : Fin (maxPairCard G), (bicliqueRight G i).Nonempty → 2 ≤ (bicliqueLeft G i).card →
      (minU i).card = 1 := by
    intro i hUne hT2
    obtain ⟨z, hz⟩ := hTge2_princ i hUne hT2
    let u0 : Fin (p * l) := finProdFinEquiv z
    have hmin_eq : minU i = {u0} := by
      ext v; simp only [minU, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hvU, hmin⟩
        have hz_sub : cyclicIntSub q l z (finProdFinEquiv.symm v) := (hz v).mp hvU
        have hu0U : u0 ∈ bicliqueRight G i := (hz u0).mpr (by simpa [u0] using cyclicIntSub_refl z)
        exact (hmin u0 hu0U (by simpa [u0] using hz_sub)).symm
      · rintro rfl
        refine ⟨(hz u0).mpr (by simpa [u0] using cyclicIntSub_refl z), fun w hwU hwsub => ?_⟩
        have hzw : cyclicIntSub q l z (finProdFinEquiv.symm w) := (hz w).mp hwU
        have hEq : finProdFinEquiv.symm w = z := cyclicIntSub_antisymm hl (by simpa [u0] using hwsub) hzw
        exact (finProdFinEquiv.symm.injective (hEq.trans (finProdFinEquiv.symm_apply_apply z).symm))
    rw [hmin_eq, Finset.card_singleton]
  -- Helper for Part 2: cardinality of a principal filter `↑z` is `≤` cardinality of `↑(a+1,0) ∪ ↑(a+2,0)` strictly!
  have hcard_princ_lt_union : ∀ (z : Fin p × Fin l) (a : Fin p),
      (Finset.univ.filter fun v : Fin (p * l) => cyclicIntSub q l z (finProdFinEquiv.symm v)).card <
      (Finset.univ.filter fun v : Fin (p * l) =>
        cyclicIntAdj q l (a, ⟨0, by omega⟩) (finProdFinEquiv.symm v) = true).card := by
    intro z a
    -- First show `|↑z| ≤ |↑(a+1, 0)|` (by shifting `z` to `(a+1, 0)` — in fact `|↑(b, r)|` depends only on `r` and decreases with `r`!).
    let c1 : Fin p × Fin l := (⟨(a.val + 1) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨0, by omega⟩)
    let c2 : Fin p × Fin l := (⟨(a.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨0, by omega⟩)
    -- Inject `↑z` into `↑c1` by cyclic shift `y.1 ↦ y.1 + c1.1 - z.1 (mod p)`!
    let shift : Fin (p * l) → Fin (p * l) := fun v =>
      let y := finProdFinEquiv.symm v
      finProdFinEquiv (⟨(y.1.val + c1.1.val + p - z.1.val) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, y.2)
    have hshift_inj : Function.Injective shift := fun v1 v2 hv => by
      have hpair := finProdFinEquiv.injective hv
      have ⟨h1p, h2⟩ := Prod.mk.inj hpair
      have h1m : ((finProdFinEquiv.symm v1).1.val + c1.1.val + p - z.1.val) % p =
          ((finProdFinEquiv.symm v2).1.val + c1.1.val + p - z.1.val) % p := congrArg Fin.val h1p
      have hZ : (((finProdFinEquiv.symm v1).1.val : ℤ) + ((c1.1.val + p - z.1.val : ℕ) : ℤ)) % (p : ℤ) =
          (((finProdFinEquiv.symm v2).1.val : ℤ) + ((c1.1.val + p - z.1.val : ℕ) : ℤ)) % (p : ℤ) := by
        have := z.1.isLt
        exact_mod_cast (by convert h1m using 2 <;> omega)
      have hsub := Int.ModEq.add_right (-((c1.1.val + p - z.1.val : ℕ) : ℤ)) hZ
      have hm : (finProdFinEquiv.symm v1).1.val % p = (finProdFinEquiv.symm v2).1.val % p :=
        by exact_mod_cast (by simpa [Int.ModEq, add_assoc] using hsub :
          ((finProdFinEquiv.symm v1).1.val : ℤ) % (p : ℤ) = ((finProdFinEquiv.symm v2).1.val : ℤ) % (p : ℤ))
      rw [Nat.mod_eq_of_lt (finProdFinEquiv.symm v1).1.isLt, Nat.mod_eq_of_lt (finProdFinEquiv.symm v2).1.isLt] at hm
      exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext hm) h2)
    have hle1 : (Finset.univ.filter fun v : Fin (p * l) => cyclicIntSub q l z (finProdFinEquiv.symm v)).card ≤
        (Finset.univ.filter fun v : Fin (p * l) => cyclicIntSub q l c1 (finProdFinEquiv.symm v)).card := by
      refine Finset.card_le_card_of_injOn shift (fun v hv => ?_) (fun x _ y _ h => hshift_inj h)
      obtain ⟨s, hsm, hsl⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [shift, Equiv.symm_apply_apply]
      refine ⟨s, ?_, by dsimp [c1]; omega⟩
      have hzlt := z.1.isLt
      have hmod_step : (((finProdFinEquiv.symm v).1.val + c1.1.val + p - z.1.val) % p + s) % p =
          ((finProdFinEquiv.symm v).1.val + c1.1.val + p - z.1.val + s) % p := Nat.mod_add_mod _ _ _
      have hZ : (c1.1.val : ℤ) % (p : ℤ) =
          (((finProdFinEquiv.symm v).1.val + c1.1.val + p - z.1.val + s : ℕ) : ℤ) % (p : ℤ) := by
        have h1 : (((finProdFinEquiv.symm v).1.val + c1.1.val + p - z.1.val + s : ℕ) : ℤ) =
            (((finProdFinEquiv.symm v).1.val + s : ℕ) : ℤ) + (c1.1.val : ℤ) + (p : ℤ) - (z.1.val : ℤ) := by omega
        rw [h1]
        have hzm : (((finProdFinEquiv.symm v).1.val + s : ℕ) : ℤ) % (p : ℤ) = (z.1.val : ℤ) % (p : ℤ) := by
          have h1 : ((finProdFinEquiv.symm v).1.val + s) % p = z.1.val % p :=
            hsm.symm.trans (Nat.mod_eq_of_lt hzlt).symm
          exact_mod_cast h1
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hzm)
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact Int.emod_eq_zero_of_dvd ⟨-k - 1, by linarith⟩
      change c1.1.val = (((finProdFinEquiv.symm v).1.val + c1.1.val + p - z.1.val) % p + s) % p
      rw [hmod_step]
      conv_lhs => rw [← Nat.mod_eq_of_lt c1.1.isLt]
      exact_mod_cast hZ
    have hlt2 : (Finset.univ.filter fun v : Fin (p * l) => cyclicIntSub q l c1 (finProdFinEquiv.symm v)).card <
        (Finset.univ.filter fun v : Fin (p * l) =>
          cyclicIntAdj q l (a, ⟨0, by omega⟩) (finProdFinEquiv.symm v) = true).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun heq => ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [cyclicIntAdj_iff_sub hq hl]; simp only [↓reduceDIte]; exact Or.inl hv
      · -- `finProdFinEquiv c2` is in the RHS filter but NOT in the LHS filter!
        have hmemR : finProdFinEquiv c2 ∈ Finset.univ.filter (fun v : Fin (p * l) =>
            cyclicIntAdj q l (a, ⟨0, by omega⟩) (finProdFinEquiv.symm v) = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          rw [cyclicIntAdj_iff_sub hq hl]; simp only [↓reduceDIte]; exact Or.inr (cyclicIntSub_refl c2)
        rw [← heq] at hmemR
        obtain ⟨s, hsm, hsl⟩ := (Finset.mem_filter.mp hmemR).2
        simp only [Equiv.symm_apply_apply] at hsm hsl
        have hs0 : s = 0 := by dsimp [c1, c2] at hsl; omega
        subst hs0; rw [add_zero, Nat.mod_eq_of_lt c2.1.isLt] at hsm
        have hZ : ((a.val + 1 : ℕ) : ℤ) % (p : ℤ) = ((a.val + 2 : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hsm
        have hsub := Int.ModEq.add_left (-(a.val : ℤ)) hZ
        have hm : (1 : ℕ) % p = 2 % p := by exact_mod_cast (by simpa [Int.ModEq, add_assoc] using hsub : (1 : ℤ) % (p : ℤ) = (2 : ℤ) % (p : ℤ))
        rw [Nat.mod_eq_of_lt (by dsimp [p]; omega), Nat.mod_eq_of_lt (by dsimp [p]; omega)] at hm; omega
    omega
  -- Part 2 & Part 3!
  have hpart2 : ∀ i j : Fin (maxPairCard G), (bicliqueLeft G i).Nonempty →
      2 ≤ (minU i ∩ bicliqueLeft G j).card →
      (bicliqueLeft G i).card = 1 ∧ 2 ≤ (bicliqueLeft G j).card ∧
      ((bicliqueLeft G i).card : ℤ) - (bicliqueRight G i).card <
        ((bicliqueLeft G j).card : ℤ) - (bicliqueRight G j).card := by
    intro i j hTi_ne h2
    have hminU2 : 2 ≤ (minU i).card := le_trans h2 (Finset.card_le_card Finset.inter_subset_left)
    have hTj2 : 2 ≤ (bicliqueLeft G j).card := le_trans h2 (Finset.card_le_card Finset.inter_subset_right)
    have hUi_ne : (bicliqueRight G i).Nonempty := by
      have : 0 < (minU i).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp this
      exact ⟨u, (Finset.mem_filter.mp hu).1⟩
    have hTi_le1 : (bicliqueLeft G i).card ≤ 1 := by
      by_contra hgt
      have := hpart1 i hUi_ne (by omega)
      omega
    have hTi1 : (bicliqueLeft G i).card = 1 := le_antisymm hTi_le1 (Finset.card_pos.mpr hTi_ne)
    obtain ⟨t0, ht0_eq⟩ := Finset.card_eq_one.mp hTi1
    set x0 := finProdFinEquiv.symm t0
    -- `x0` MUST have `x0.2.val = 0`, otherwise `U_i = outCommon {t0}` is principal (`|minU i| = 1`)!
    have hx0_len : x0.2.val = 0 := by
      by_contra hne0
      set z0 : Fin p × Fin l :=
        (⟨(x0.1.val + 2) % p, Nat.mod_lt _ (by dsimp [p]; omega)⟩, ⟨x0.2.val - 1, by omega⟩)
      have hU_eq : ∀ v : Fin (p * l), v ∈ bicliqueRight G i ↔ cyclicIntSub q l z0 (finProdFinEquiv.symm v) := by
        intro v
        have hUi_out : bicliqueRight G i = outCommon G (bicliqueLeft G i) := (bicliqueAdj_isMax G i).1
        rw [hUi_out, ht0_eq, mem_outCommon]
        simp only [Finset.mem_singleton, forall_eq]
        change cyclicIntAdj q l x0 (finProdFinEquiv.symm v) = true ↔ _
        rw [cyclicIntAdj_iff_sub hq hl]; simp only [hne0, ↓reduceDIte]; rfl
      let u0 : Fin (p * l) := finProdFinEquiv z0
      have hmin_eq : minU i = {u0} := by
        ext v; simp only [minU, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hvU, hmin⟩
          have hz_sub : cyclicIntSub q l z0 (finProdFinEquiv.symm v) := (hU_eq v).mp hvU
          have hu0U : u0 ∈ bicliqueRight G i := (hU_eq u0).mpr (by simpa [u0] using cyclicIntSub_refl z0)
          exact (hmin u0 hu0U (by simpa [u0] using hz_sub)).symm
        · rintro rfl
          refine ⟨(hU_eq u0).mpr (by simpa [u0] using cyclicIntSub_refl z0), fun w hwU hwsub => ?_⟩
          have hzw : cyclicIntSub q l z0 (finProdFinEquiv.symm w) := (hU_eq w).mp hwU
          have hEq : finProdFinEquiv.symm w = z0 := cyclicIntSub_antisymm hl (by simpa [u0] using hwsub) hzw
          exact finProdFinEquiv.symm.injective (hEq.trans (finProdFinEquiv.symm_apply_apply z0).symm)
      rw [hmin_eq, Finset.card_singleton] at hminU2; omega
    have hUi_card : (bicliqueRight G i).card =
        (Finset.univ.filter fun v : Fin (p * l) =>
          cyclicIntAdj q l (x0.1, ⟨0, by omega⟩) (finProdFinEquiv.symm v) = true).card := by
      congr 1; ext v
      have hUi_out : bicliqueRight G i = outCommon G (bicliqueLeft G i) := (bicliqueAdj_isMax G i).1
      rw [hUi_out, ht0_eq, mem_outCommon]
      simp only [Finset.mem_singleton, forall_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx0_eq : x0 = (x0.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hx0_len)
      change cyclicIntAdj q l x0 (finProdFinEquiv.symm v) = true ↔ _
      rw [hx0_eq]
    have hUj_lt : (bicliqueRight G j).card < (bicliqueRight G i).card := by
      by_cases hUj_ne : (bicliqueRight G j).Nonempty
      · obtain ⟨zj, hzj⟩ := hTge2_princ j hUj_ne hTj2
        have hUj_card : (bicliqueRight G j).card =
            (Finset.univ.filter fun v : Fin (p * l) => cyclicIntSub q l zj (finProdFinEquiv.symm v)).card := by
          congr 1; ext v; simp [hzj v]
        rw [hUj_card, hUi_card]
        exact hcard_princ_lt_union zj x0.1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hUj_ne, Finset.card_empty]
        exact Finset.card_pos.mpr hUi_ne
    refine ⟨hTi1, hTj2, ?_⟩
    omega
  refine ⟨hpart1, hpart2, fun i j k ⟨h1, h2⟩ => ?_⟩
  have hTj2 : 2 ≤ (bicliqueLeft G j).card := le_trans h1 (Finset.card_le_card Finset.inter_subset_right)
  have hminUj2 : 2 ≤ (minU j).card := le_trans h2 (Finset.card_le_card Finset.inter_subset_left)
  have hUj_ne : (bicliqueRight G j).Nonempty := by
    have : 0 < (minU j).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp this
    exact ⟨u, (Finset.mem_filter.mp hu).1⟩
  have := hpart1 j hUj_ne hTj2
  omega

/-! ==========================================================================
    Part 5 — Rota–Möbius Intersection Nerve, Additive Impossibility, & One-Sided Closure Nerve
    ========================================================================== -/

/-- Inductive Rota–Möbius weights on any finite family `F : Fin m → Finset (Fin n)` (`V63` Thm 1(a)):
    `ω(s) := 1 - ∑_{F t ⊂ F s} ω(t)`. -/
noncomputable def rotaMobiusWeights {n m : ℕ} (F : Fin m → Finset (Fin n)) (s : Fin m) : ℝ :=
  1 - ∑ t ∈ (Finset.univ.filter fun t : Fin m => F t ⊂ F s).attach,
    rotaMobiusWeights F t.1
termination_by (F s).card
decreasing_by
  exact Finset.card_lt_card (Finset.mem_filter.mp t.2).2

/-- Fundamental Möbius inversion property: for any injective family `F : Fin m → Finset (Fin n)`,
    `∑_{t : F t ⊆ F s} rotaMobiusWeights F t = 1` for every `s : Fin m`! -/
theorem rotaMobiusWeights_sum_subset {n m : ℕ} (F : Fin m → Finset (Fin n))
    (hinj : Function.Injective F) (s : Fin m) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin m => F t ⊆ F s), rotaMobiusWeights F t = 1 := by
  have hsplit : Finset.univ.filter (fun t : Fin m => F t ⊆ F s) =
      insert s (Finset.univ.filter fun t : Fin m => F t ⊂ F s) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hsub
      by_cases heq : t = s
      · exact Or.inl heq
      · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hFeq => heq (hinj hFeq)⟩)
    · rintro (rfl | hssub)
      · exact subset_rfl
      · exact hssub.subset
  have hs_not : s ∉ Finset.univ.filter (fun t : Fin m => F t ⊂ F s) := by
    simp
  rw [hsplit, Finset.sum_insert hs_not]
  conv_lhs => arg 1; rw [rotaMobiusWeights]
  rw [Finset.sum_attach (Finset.univ.filter fun t : Fin m => F t ⊂ F s) (fun t => rotaMobiusWeights F t)]
  ring

/-- **Polynomial Rota–Möbius & Component-Collapsed Intersection Nerve Theorem (`V63` Thm 1(a),(b)(3)):**
    For ANY finite digraph `G`, biclique pairs `(T_i, U_i)` (`i : Fin h`), and ANY injective
    nonempty family `F : Fin m → Finset (Fin n)` containing every nonempty intersection `U_i ∩ T_j`
    (instantiating BOTH `Q(A)` and `N_comp(A) = C_0(A) ∪ Q(A)` simultaneously!), with
    `ω := rotaMobiusWeights F`, `B_U := nerveIncidence U F`, `B_T := nerveIncidence T F`,
    and `A := bicliquePairAdj T U`:
    1. Exact zero-loss factorization `A = B_U * diag(ω) * B_Tᵀ`.
    2. Exact two-sided Weinstein–Aronszajn determinant identity for ALL diagonal scalings `dl, dr : Fin h → ℝ`
       (including `P_t = D_t⁻¹ A (I + t D_x)` for every `t > 0`!).
    3. Parent homomorphism `nerveDigraph G F hne → G` and strict-test reflection `β(N) ≤ β(G)`. -/
theorem intersectionNerve_exact_factorization {n h m : ℕ} (G : OrientedDigraph n)
    (T U : Fin h → Finset (Fin n)) (F : Fin m → Finset (Fin n))
    (hinj : Function.Injective F) (hne : ∀ s : Fin m, (F s).Nonempty)
    (hcover : ∀ i j : Fin h, (U i ∩ T j).Nonempty → ∃ s : Fin m, F s = U i ∩ T j) :
    let ω := rotaMobiusWeights F
    let B_U := nerveIncidence U F
    let B_T := nerveIncidence T F
    let A := bicliquePairAdj T U
    (A = B_U * Matrix.diagonal ω * B_Tᵀ) ∧
    (∀ dl dr : Fin h → ℝ,
      Matrix.det (1 - Matrix.diagonal dl * A * Matrix.diagonal dr) =
        Matrix.det (1 - Matrix.diagonal ω * (B_Tᵀ * Matrix.diagonal (fun i => dr i * dl i) * B_U))) ∧
    (Nonempty (DigraphHom (nerveDigraph G F hne) G) ∧
      ∀ (b : ℝ) (w : Fin m → ℝ), PassesStrictTest (nerveDigraph G F hne).adjMat b w →
        ∃ w' : Fin n → ℝ, PassesStrictTest G.adjMat b w') := by
  intro ω B_U B_T A
  have hω : ∀ i j : Fin h,
      ∑ s ∈ Finset.univ.filter (fun s => F s ⊆ U i ∩ T j), ω s =
        if (U i ∩ T j).Nonempty then 1 else 0 := fun i j => by
    by_cases hne_ij : (U i ∩ T j).Nonempty
    · obtain ⟨s0, hs0⟩ := hcover i j hne_ij
      rw [ite_eq_left hne_ij, ← hs0]
      exact rotaMobiusWeights_sum_subset F hinj s0
    · rw [ite_eq_right hne_ij]
      have hempty : Finset.univ.filter (fun s : Fin m => F s ⊆ U i ∩ T j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s _ hsub
        obtain ⟨x, hx⟩ := hne s
        exact hne_ij ⟨x, hsub hx⟩
      rw [hempty, Finset.sum_empty]
  have hfac : A = B_U * Matrix.diagonal ω * B_Tᵀ :=
    (rotaMobius_biclique_nerve_factorization T U F ω hω).1
  have hwa : ∀ dl dr : Fin h → ℝ,
      Matrix.det (1 - Matrix.diagonal dl * A * Matrix.diagonal dr) =
        Matrix.det (1 - Matrix.diagonal ω * (B_Tᵀ * Matrix.diagonal (fun i => dr i * dl i) * B_U)) := by
    intro dl dr
    rw [hfac]
    have h1 : (1 : Matrix (Fin h) (Fin h) ℝ) - Matrix.diagonal dl * (B_U * Matrix.diagonal ω * B_Tᵀ) * Matrix.diagonal dr =
        1 + (-(Matrix.diagonal dl * B_U)) * (Matrix.diagonal ω * (B_Tᵀ * Matrix.diagonal dr)) := by
      simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
    have h2 : (1 : Matrix (Fin m) (Fin m) ℝ) - Matrix.diagonal ω * (B_Tᵀ * Matrix.diagonal (fun i => dr i * dl i) * B_U) =
        1 + (Matrix.diagonal ω * (B_Tᵀ * Matrix.diagonal dr)) * (-(Matrix.diagonal dl * B_U)) := by
      have hdiag : Matrix.diagonal dr * Matrix.diagonal dl = Matrix.diagonal (fun i => dr i * dl i) := by
        rw [Matrix.diagonal_mul_diagonal]
      simp only [Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal dr) (Matrix.diagonal dl) B_U, hdiag]; abel
    rw [h1, h2, Matrix.det_one_add_mul_comm]
  have hpar := biclique_nerve_parent_hom G F hne (fun s => (hne s).choose) (fun s => (hne s).choose_spec)
  exact ⟨hfac, hwa, hpar.1, hpar.2.2⟩

/-- **Additive Impossibility Lemma (`V63` Thm 1(b)(2)):**
    Let `P₁, P₂ ⊆ Fin n` be disjoint subsets, and let `C : Fin m → Finset (Fin n)` be any family
    of nonempty subsets (such as connected subsets of a comparability graph with no edges between
    `P₁` and `P₂`) such that every `C s ⊆ P₁ ∪ P₂` lies entirely in `P₁` or entirely in `P₂`.
    Then NO real weight function `w : Fin m → ℝ` can simultaneously satisfy `∑_{C s ⊆ P₁} w s = 1`,
    `∑_{C s ⊆ P₂} w s = 1`, and `∑_{C s ⊆ P₁ ∪ P₂} w s = 1` (the union sum is forced to equal `2`)! -/
theorem connected_weights_additive_impossibility {n m : ℕ}
    (P₁ P₂ : Finset (Fin n)) (hdisj : Disjoint P₁ P₂)
    (C : Fin m → Finset (Fin n)) (hne : ∀ s : Fin m, (C s).Nonempty)
    (hconn : ∀ s : Fin m, C s ⊆ P₁ ∪ P₂ → C s ⊆ P₁ ∨ C s ⊆ P₂)
    (w : Fin m → ℝ)
    (h1 : ∑ s ∈ Finset.univ.filter (fun s => C s ⊆ P₁), w s = 1)
    (h2 : ∑ s ∈ Finset.univ.filter (fun s => C s ⊆ P₂), w s = 1) :
    ∑ s ∈ Finset.univ.filter (fun s => C s ⊆ P₁ ∪ P₂), w s = 2 := by
  set S1 := Finset.univ.filter fun s : Fin m => C s ⊆ P₁
  set S2 := Finset.univ.filter fun s : Fin m => C s ⊆ P₂
  have hunion : Finset.univ.filter (fun s : Fin m => C s ⊆ P₁ ∪ P₂) = S1 ∪ S2 := by
    ext s; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨hconn s, fun h => h.elim (fun h1 => h1.trans Finset.subset_union_left)
      (fun h2 => h2.trans Finset.subset_union_right)⟩
  have hSdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨x, hx⟩ := hne s
    exact Finset.disjoint_left.mp hdisj ((Finset.mem_filter.mp hs1).2 hx) ((Finset.mem_filter.mp hs2).2 hx)
  rw [hunion, Finset.sum_union hSdisj, h1, h2]; norm_num

/-- **One-Sided Closure Möbius Nerve & Farkas Negative-Variation Lower Bound (`V63` Thm 1(c)):**
    Given a finite digraph `G` with no strict `b`-test (`b > 0`), biclique pairs `(T_i, U_i)`
    satisfying equilibrium `A x = 1` (`x ≥ 0, ∑ x = s > 0`), and a finite injective nonempty
    one-sided closure family `F : Fin m → Finset (Fin n)` (`m > 0`) containing all `T_j`,
    dominated by `{U_i}`, and closed under nonempty `outCommon G (F r) ∩ T_j`, the Rota–Möbius
    signed measure `ν r := rotaMobiusWeights F r * ∑_{F r ⊆ T_j} x j` satisfies:
    1. Exact total mass `∑ r, ν r = s`.
    2. Exact dominance `1 ≤ (A_N ν)_r` on every vertex `r` of `nerveDigraph G F hne`.
    3. Exact Farkas negative-variation lower bound `1 / (b * s) - 1 ≤ (∑ r, max (-ν r) 0) / s`! -/
theorem oneSided_closure_nerve_farkas_bound {n h m : ℕ} (hm : 0 < m)
    (G : OrientedDigraph n) (b : ℝ) (hb : 0 < b)
    (hnoG : ∀ w : Fin n → ℝ, ¬PassesStrictTest G.adjMat b w)
    (T U : Fin h → Finset (Fin n)) (x : Fin h → ℝ) (hx : ∀ j, 0 ≤ x j)
    (s : ℝ) (hs_pos : 0 < s) (hsx : ∑ j : Fin h, x j = s)
    (hAx : ∀ i : Fin h, ∑ j ∈ Finset.univ.filter (fun j => (U i ∩ T j).Nonempty), x j = 1)
    (F : Fin m → Finset (Fin n)) (hinj : Function.Injective F) (hne : ∀ r : Fin m, (F r).Nonempty)
    (hT_mem : ∀ j : Fin h, ∃ r : Fin m, F r = T j)
    (hdom : ∀ r : Fin m, ∃ i : Fin h, U i ⊆ outCommon G (F r))
    (hclos : ∀ (r : Fin m) (j : Fin h), (outCommon G (F r) ∩ T j).Nonempty →
      ∃ r' : Fin m, F r' = outCommon G (F r) ∩ T j) :
    let ω := rotaMobiusWeights F
    let ν : Fin m → ℝ := fun r => ω r * ∑ j ∈ Finset.univ.filter (fun j => F r ⊆ T j), x j
    let N := nerveDigraph G F hne
    (∑ r : Fin m, ν r = s) ∧
    (∀ r₀ : Fin m, 1 ≤ (N.adjMat.mulVec ν) r₀) ∧
    (1 / (b * s) - 1 ≤ (∑ r : Fin m, max (-ν r) 0) / s) := by
  intro ω ν N
  -- 1. Exact total mass `∑ ν = s`.
  have hmass : ∑ r : Fin m, ν r = s := by
    have h1 : ∀ r : Fin m, ν r = ∑ j : Fin h, if F r ⊆ T j then ω r * x j else 0 := fun r => by
      dsimp only [ν]; rw [Finset.mul_sum, Finset.sum_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
    have h2 : ∀ j : Fin h, ∑ r : Fin m, (if F r ⊆ T j then ω r * x j else 0) = x j := fun j => by
      obtain ⟨rj, hrj⟩ := hT_mem j
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← hrj, rotaMobiusWeights_sum_subset F hinj rj, one_mul]
    simp_rw [h2]; exact hsx
  -- 2. Exact dominance `1 ≤ (A_N ν)_{r₀}` for every `r₀`.
  have hdomin : ∀ r₀ : Fin m, 1 ≤ (N.adjMat.mulVec ν) r₀ := by
    intro r₀
    have hadj_iff : ∀ r' : Fin m, N.adj r₀ r' = true ↔ F r' ⊆ outCommon G (F r₀) := fun r' => by
      simp only [N, nerveDigraph, decide_eq_true_eq]
      constructor
      · intro h y hy; exact mem_outCommon.mpr fun x hx => h x hx y hy
      · intro h x hx y hy; exact mem_outCommon.mp (h hy) x hx
    have hmul : (N.adjMat.mulVec ν) r₀ =
        ∑ j : Fin h, (∑ r' ∈ Finset.univ.filter (fun r' : Fin m => F r' ⊆ outCommon G (F r₀) ∩ T j), ω r') * x j := by
      simp only [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply]
      have hterm : ∀ r' : Fin m, (if N.adj r₀ r' = true then (1 : ℝ) else 0) * ν r' =
          ∑ j : Fin h, if F r' ⊆ outCommon G (F r₀) ∩ T j then ω r' * x j else 0 := fun r' => by
        dsimp only [ν]; rw [Finset.sum_filter]
        by_cases h1 : N.adj r₀ r' = true
        · rw [ite_eq_left h1, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : F r' ⊆ outCommon G (F r₀) := (hadj_iff r').mp h1
          have hiff : F r' ⊆ outCommon G (F r₀) ∩ T j ↔ F r' ⊆ T j :=
            ⟨fun h => h.trans Finset.inter_subset_right, fun h => Finset.subset_inter hsub h⟩
          by_cases h2 : F r' ⊆ T j
          · rw [ite_eq_left h2, ite_eq_left (hiff.mpr h2)]
          · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mp h)), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬(F r' ⊆ outCommon G (F r₀) ∩ T j) := fun h =>
            h1 ((hadj_iff r').mpr (h.trans Finset.inter_subset_left))
          rw [ite_eq_right hnot]
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]
    rw [hmul]
    have hcoeff : ∀ j : Fin h,
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin m => F r' ⊆ outCommon G (F r₀) ∩ T j), ω r' =
        if (outCommon G (F r₀) ∩ T j).Nonempty then 1 else 0 := fun j => by
      by_cases hne_j : (outCommon G (F r₀) ∩ T j).Nonempty
      · obtain ⟨rj, hrj⟩ := hclos r₀ j hne_j
        rw [ite_eq_left hne_j, ← hrj]
        exact rotaMobiusWeights_sum_subset F hinj rj
      · rw [ite_eq_right hne_j]
        have hempty : Finset.univ.filter (fun r' : Fin m => F r' ⊆ outCommon G (F r₀) ∩ T j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r' _ hsub
          obtain ⟨y, hy⟩ := hne r'
          exact hne_j ⟨y, hsub hy⟩
        rw [hempty, Finset.sum_empty]
    simp_rw [hcoeff]
    obtain ⟨i₀, hi₀⟩ := hdom r₀
    calc (1 : ℝ) = ∑ j ∈ Finset.univ.filter (fun j => (U i₀ ∩ T j).Nonempty), x j := (hAx i₀).symm
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => (outCommon G (F r₀) ∩ T j).Nonempty), x j :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            obtain ⟨y, hy⟩ := hj
            exact ⟨y, Finset.mem_inter.mpr ⟨hi₀ (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩)
            (fun j _ _ => hx j)
      _ = ∑ j : Fin h, (if (outCommon G (F r₀) ∩ T j).Nonempty then (1 : ℝ) else 0) * x j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  -- 3. Farkas negative-variation lower bound via `exists_dual_or_strict_primal` + `biclique_nerve_parent_hom`!
  have hnoN : ∀ w : Fin m → ℝ, ¬PassesStrictTest N.adjMat b w := fun w hw => by
    obtain ⟨w', hw'⟩ := (biclique_nerve_parent_hom G F hne (fun s => (hne s).choose)
      (fun s => (hne s).choose_spec)).2.2 b w hw
    exact hnoG w' hw'
  rcases exists_dual_or_strict_primal hm (N.adjMat - b • allOnesMat m) with
    ⟨y, hy_nn, hy_sum, hy_le⟩ | ⟨w, hw_nn, hw_sum, hw_pos⟩
  · have hcol : ∀ r : Fin m, (N.adjMat.transpose.mulVec y) r ≤ b := fun r => by
      have hr := hy_le r
      have hrew : ((N.adjMat - b • allOnesMat m).transpose.mulVec y) r = (N.adjMat.transpose.mulVec y) r - b := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
          allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hy_sum]
      linarith
    have hcol_nn : ∀ r : Fin m, 0 ≤ (N.adjMat.transpose.mulVec y) r := fun r => by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, OrientedDigraph.adjMat, Matrix.of_apply]
      exact Finset.sum_nonneg fun r₀ _ => mul_nonneg (by split_ifs <;> norm_num) (hy_nn r₀)
    have h1_le : (1 : ℝ) ≤ b * ∑ r : Fin m, max (ν r) 0 := by
      calc (1 : ℝ) = ∑ r₀ : Fin m, y r₀ * 1 := by simp [hy_sum]
        _ ≤ ∑ r₀ : Fin m, y r₀ * (N.adjMat.mulVec ν) r₀ :=
            Finset.sum_le_sum fun r₀ _ => mul_le_mul_of_nonneg_left (hdomin r₀) (hy_nn r₀)
        _ = ∑ r : Fin m, (N.adjMat.transpose.mulVec y) r * ν r := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r₀ _ => by ring
        _ ≤ ∑ r : Fin m, (N.adjMat.transpose.mulVec y) r * max (ν r) 0 :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hcol_nn r)
        _ ≤ ∑ r : Fin m, b * max (ν r) 0 :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hcol r) (le_max_right _ _)
        _ = b * ∑ r : Fin m, max (ν r) 0 := (Finset.mul_sum _ _ _).symm
    have hpos_sub_neg : (∑ r : Fin m, max (ν r) 0) - (∑ r : Fin m, max (-ν r) 0) = s := by
      rw [← Finset.sum_sub_distrib, ← hmass]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases le_total 0 (ν r) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hbs_pos : 0 < b * s := mul_pos hb hs_pos
    refine ⟨hmass, hdomin, ?_⟩
    rw [sub_le_iff_le_add, div_le_iff₀ hbs_pos]
    have hrew : ((∑ r : Fin m, max (-ν r) 0) / s + 1) * (b * s) =
        b * (s + ∑ r : Fin m, max (-ν r) 0) := by field_simp [ne_of_gt hs_pos]; ring
    have hsum_pos : s + ∑ r : Fin m, max (-ν r) 0 = ∑ r : Fin m, max (ν r) 0 := by linarith
    rw [hrew, hsum_pos]; exact h1_le
  · exfalso
    refine hnoN w ⟨⟨hw_nn, hw_sum⟩, fun i _ => ?_⟩
    have hi := hw_pos i
    have hrew : ((N.adjMat - b • allOnesMat m).mulVec w) i = (N.adjMat.mulVec w) i - b := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, allOnesMat,
        Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
    linarith

/-! ==========================================================================
    Part 6 — Exact Line-Digraph One-Step Obstruction & Double-Girth Bernstein Lock
    ========================================================================== -/

/-- **Exact Line-Digraph One-Step Obstruction Part 1 (`V63` Thm 4(1) / `W54`):**
    For ANY finite `QFree(q)` digraph `F` (`q ≥ 1`), its directed line digraph `G = L¹(F)` is
    `QFree(q)` AND satisfies `β(L¹(F)) ≤ 1 / (q + 1)` unconditionally (NO strict `1/(q+1)`-test)! -/
theorem lineDigraph_beta_le_inv_girth {n q : ℕ} (hq : 1 ≤ q) (F : OrientedDigraph n)
    (hfree : ¬F.hasDirectedCycleLe q) :
    ¬(lineDigraph F).hasDirectedCycleLe q ∧
    ∀ w : Fin (arcCard F) → ℝ, ¬PassesStrictTest (lineDigraph F).adjMat (1 / ((q + 1 : ℕ) : ℝ)) w := by
  let eA : Fin (arcCard F) ≃ ArcType F := (Fintype.equivFin (ArcType F)).symm
  have hfreeL : ¬(lineDigraph F).hasDirectedCycleLe q := by
    rintro ⟨L, hL1, hLq, a0, hwalk⟩
    have hproj : ∀ (t : ℕ) (a b : Fin (arcCard F)), (lineDigraph F).hasWalk t a b →
        F.hasWalk t (eA a).1.2 (eA b).1.2 := fun t => by
      induction t with
      | zero => intro a b h; change a = b at h; subst h; rfl
      | succ t ih =>
          intro a b ⟨c, hac, hcb⟩
          have hhead : (eA a).1.2 = (eA c).1.1 := decide_eq_true_iff.mp hac
          exact ⟨(eA c).1.2, hhead ▸ (eA c).2, ih c b hcb⟩
    exact hfree ⟨L, hL1, hLq, (eA a0).1.2, hproj L a0 a0 hwalk⟩
  refine ⟨hfreeL, fun w hw => ?_⟩
  let S : Finset (Fin (arcCard F)) := Finset.univ.filter fun a => 0 < w a
  let W : Finset (Fin n) := S.image fun a => (eA a).1.2
  -- Every `v ∈ W` has outgoing weight `> 1 / (q + 1)` inside `S`, hence has an outgoing arc into `W`!
  have hv_gt : ∀ v ∈ W, 1 / ((q + 1 : ℕ) : ℝ) <
      ∑ b ∈ S.filter (fun b => (eA b).1.1 = v), w b := by
    intro v hv
    obtain ⟨a, haS, hav⟩ := Finset.mem_image.mp hv
    have ha_pos : 0 < w a := (Finset.mem_filter.mp haS).2
    have hstr := hw.2 a ha_pos
    have hrow : ((lineDigraph F).adjMat.mulVec w) a =
        ∑ b ∈ S.filter (fun b => (eA b).1.1 = v), w b := by
      simp only [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply, lineDigraph,
        decide_eq_true_eq]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      change (if (eA a).1.2 = (eA b).1.1 then (1 : ℝ) else 0) * w b =
        if 0 < w b then (if (eA b).1.1 = v then w b else 0) else 0
      rw [hav]
      by_cases h1 : v = (eA b).1.1
      · have h1' : (eA b).1.1 = v := h1.symm
        rw [ite_eq_left h1, ite_eq_left h1', one_mul]
        by_cases hpos : 0 < w b
        · rw [ite_eq_left hpos]
        · have h0 : w b = 0 := le_antisymm (not_lt.mp hpos) (hw.1.1 b)
          rw [ite_eq_right hpos, h0]
      · have h1' : (eA b).1.1 ≠ v := fun h => h1 h.symm
        rw [ite_eq_right h1, zero_mul]
        by_cases hpos : 0 < w b
        · rw [ite_eq_left hpos, ite_eq_right h1']
        · rw [ite_eq_right hpos]
    rwa [← hrow]
  have hW_ne : W.Nonempty := by
    have hS_ne : S.Nonempty := by
      by_contra h
      have h0 : ∑ a : Fin (arcCard F), w a = 0 := Finset.sum_eq_zero fun a _ =>
        le_antisymm (not_lt.mp fun hp => h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩) (hw.1.1 a)
      linarith [hw.1.2]
    exact hS_ne.image _
  have hW_out : ∀ v ∈ W, ∃ u ∈ W, F.adj v u = true := by
    intro v hv
    have hpos : 0 < ∑ b ∈ S.filter (fun b => (eA b).1.1 = v), w b :=
      lt_trans (by positivity) (hv_gt v hv)
    have hne_f : (S.filter (fun b => (eA b).1.1 = v)).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hpos; linarith
    obtain ⟨b, hb⟩ := hne_f
    obtain ⟨hbS, hbtail⟩ := Finset.mem_filter.mp hb
    exact ⟨(eA b).1.2, Finset.mem_image.mpr ⟨b, hbS, rfl⟩, hbtail ▸ (eA b).2⟩
  -- Any nonempty finite `W` with internal `δ⁺ ≥ 1` in a `QFree(q)` digraph has `|W| ≥ q + 1`!
  have hW_card : q + 1 ≤ W.card := by
    obtain ⟨v0, hv0⟩ := hW_ne
    have hnext : ∀ v : Fin n, v ∈ W → { u : Fin n // u ∈ W ∧ F.adj v u = true } := fun v hv =>
      ⟨(hW_out v hv).choose, (hW_out v hv).choose_spec⟩
    let seq : ℕ → { v : Fin n // v ∈ W } := Nat.rec ⟨v0, hv0⟩ (fun _ x => ⟨(hnext x.1 x.2).1, (hnext x.1 x.2).2.1⟩)
    have hseq_adj : ∀ k : ℕ, F.adj (seq k).1 (seq (k + 1)).1 = true := fun k => (hnext (seq k).1 (seq k).2).2.2
    have hseq_walk : ∀ (a d : ℕ), F.hasWalk d (seq a).1 (seq (a + d)).1 := fun a d => by
      induction d with
      | zero => rfl
      | succ d ih => exact F.hasWalk_trans ih ⟨(seq (a + d + 1)).1, hseq_adj (a + d), rfl⟩
    by_contra hlt
    have hnotinj : ¬Function.Injective (fun t : Fin (W.card + 1) => seq t.val) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
    obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnotinj
    have hex : ∃ a b : Fin (W.card + 1), a.val < b.val ∧ (seq a.val).1 = (seq b.val).1 := by
      rcases lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h)) with h | h
      · exact ⟨i, j, h, congrArg Subtype.val hij_eq⟩
      · exact ⟨j, i, h, (congrArg Subtype.val hij_eq).symm⟩
    obtain ⟨a, b, hab, hseq_eq⟩ := hex
    have hcyc := hseq_walk a.val (b.val - a.val)
    rw [show a.val + (b.val - a.val) = b.val by omega, ← hseq_eq] at hcyc
    exact hfree ⟨b.val - a.val, by omega, by omega, (seq a.val).1, hcyc⟩
  -- Sum `1/(q+1) < ∑_{tail(b) = v} w b` over all `v ∈ W` to get `1 < 1`!
  have hsum_gt : (W.card : ℝ) / ((q + 1 : ℕ) : ℝ) <
      ∑ v ∈ W, ∑ b ∈ S.filter (fun b => (eA b).1.1 = v), w b := by
    calc (W.card : ℝ) / ((q + 1 : ℕ) : ℝ) = ∑ _v ∈ W, (1 / ((q + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ < ∑ v ∈ W, ∑ b ∈ S.filter (fun b => (eA b).1.1 = v), w b :=
          Finset.sum_lt_sum_of_nonempty hW_ne hv_gt
  have hsum_le : ∑ v ∈ W, ∑ b ∈ S.filter (fun b => (eA b).1.1 = v), w b ≤ 1 := by
    have h1 : ∑ v ∈ W, ∑ b ∈ S.filter (fun b => (eA b).1.1 = v), w b =
        ∑ b ∈ S.filter (fun b => (eA b).1.1 ∈ W), w b := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => (eA b).1.1) (t := W)
        (fun b hb => (Finset.mem_filter.mp hb).2)]
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hpos, h3⟩ => ⟨⟨hpos, h3 ▸ hv⟩, h3⟩, fun ⟨⟨hpos, _⟩, h3⟩ => ⟨hpos, h3⟩⟩
    rw [h1, ← hw.1.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hw.1.1 b)
  have h1_le : (1 : ℝ) ≤ (W.card : ℝ) / ((q + 1 : ℕ) : ℝ) := by
    rw [one_le_div (by positivity : (0 : ℝ) < ((q + 1 : ℕ) : ℝ))]
    exact_mod_cast hW_card
  linarith

/-- **Exact Line-Digraph One-Step Obstruction Part 2 (`V63` Thm 4(2)–(3) / `W54`):**
    For ANY finite digraph `F` with `δ⁺(F) ≥ 1` and `δ⁻(F) ≥ 1`, the active maximal-biclique
    digraph `R_act(L¹(F))` is **isomorphic to `F` itself**, with ZERO outside active vertices and
    100% singleton intersections `|U_u ∩ T_v| = 1` on every arc `u → v`! -/
theorem activeHost_lineDigraph_iso_self {n : ℕ} (F : OrientedDigraph n)
    (hout : ∀ v : Fin n, ∃ u, F.adj v u = true) (hin : ∀ v : Fin n, ∃ u, F.adj u v = true) :
    let G := lineDigraph F
    let Active := { b : Fin (maxPairCard G) // (bicliqueLeft G b).Nonempty ∧ (bicliqueRight G b).Nonempty }
    ∃ e : Fin n ≃ Active,
      (∀ u v : Fin n, F.adj u v = true ↔ (bicliqueAdj G).adj (e u).1 (e v).1 = true) ∧
      (∀ u v : Fin n, F.adj u v = true → (bicliqueRight G (e u).1 ∩ bicliqueLeft G (e v).1).card = 1) := by
  intro G Active
  let eA : Fin (arcCard F) ≃ ArcType F := (Fintype.equivFin (ArcType F)).symm
  let Tv (v : Fin n) : Finset (Fin (arcCard F)) := Finset.univ.filter fun a => (eA a).1.2 = v
  let Uv (v : Fin n) : Finset (Fin (arcCard F)) := Finset.univ.filter fun a => (eA a).1.1 = v
  have hTv_ne : ∀ v : Fin n, (Tv v).Nonempty := fun v => by
    obtain ⟨u, huv⟩ := hin v
    exact ⟨eA.symm ⟨(u, v), huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hUv_ne : ∀ v : Fin n, (Uv v).Nonempty := fun v => by
    obtain ⟨w, hvw⟩ := hout v
    exact ⟨eA.symm ⟨(v, w), hvw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hmax_v : ∀ v : Fin n, IsMaxCompletePair G (Tv v, Uv v) := fun v => by
    constructor
    · ext b; rw [mem_outCommon]
      simp only [Uv, Tv, Finset.mem_filter, Finset.mem_univ, true_and, G, lineDigraph, decide_eq_true_eq]
      constructor
      · intro h a ha; exact ha.trans h.symm
      · intro h
        obtain ⟨a, ha⟩ := hTv_ne v
        have ha' : (eA a).1.2 = v := (Finset.mem_filter.mp ha).2
        exact (h a ha').symm.trans ha'
    · ext a; rw [mem_inCommon]
      simp only [Uv, Tv, Finset.mem_filter, Finset.mem_univ, true_and, G, lineDigraph, decide_eq_true_eq]
      constructor
      · intro h b hb; exact h.trans hb.symm
      · intro h
        obtain ⟨b, hb⟩ := hUv_ne v
        have hb' : (eA b).1.1 = v := (Finset.mem_filter.mp hb).2
        exact (h b hb').trans hb'
  let fwd (v : Fin n) : Active :=
    ⟨bicliqueMk G ⟨(Tv v, Uv v), hmax_v v⟩,
      by rw [bicliqueLeft_mk]; exact hTv_ne v,
      by rw [bicliqueRight_mk]; exact hUv_ne v⟩
  -- Every active maximal pair `(T, U)` of `G = lineDigraph F` equals `(Tv v, Uv v)` for a unique `v`!
  have hclass : ∀ b : Active, ∃ v : Fin n, bicliqueLeft G b.1 = Tv v ∧ bicliqueRight G b.1 = Uv v := by
    intro b
    obtain ⟨a0, ha0⟩ := b.2.1
    obtain ⟨c0, hc0⟩ := b.2.2
    have hmax := bicliqueAdj_isMax G b.1
    set v := (eA a0).1.2
    have hU_eq : bicliqueRight G b.1 = Uv v := by
      have hb_out : bicliqueRight G b.1 = outCommon G (bicliqueLeft G b.1) := hmax.1
      ext c; rw [hb_out, mem_outCommon]
      simp only [Uv, Finset.mem_filter, Finset.mem_univ, true_and, G, lineDigraph, decide_eq_true_eq]
      constructor
      · intro h; exact (h a0 ha0).symm
      · intro h a ha
        have hac0 : (eA a).1.2 = (eA c0).1.1 :=
          decide_eq_true_iff.mp (mem_outCommon.mp (hb_out ▸ hc0) a ha)
        have ha0c0 : (eA a0).1.2 = (eA c0).1.1 :=
          decide_eq_true_iff.mp (mem_outCommon.mp (hb_out ▸ hc0) a0 ha0)
        exact hac0.trans (ha0c0.symm.trans h.symm)
    have hT_eq : bicliqueLeft G b.1 = Tv v := by
      have hb_in : bicliqueLeft G b.1 = inCommon G (bicliqueRight G b.1) := hmax.2
      have hv_in : Tv v = inCommon G (Uv v) := (hmax_v v).2
      rw [hb_in, hU_eq, ← hv_in]
    exact ⟨v, hT_eq, hU_eq⟩
  let inv (b : Active) : Fin n := (hclass b).choose
  have hleft : Function.LeftInverse inv fwd := fun v => by
    have hTv : Tv v = Tv (inv (fwd v)) :=
      (bicliqueLeft_mk G ⟨(Tv v, Uv v), hmax_v v⟩).symm.trans (hclass (fwd v)).choose_spec.1
    obtain ⟨a, ha⟩ := hTv_ne v
    have ha1 : (eA a).1.2 = v := (Finset.mem_filter.mp ha).2
    rw [hTv] at ha
    exact ((Finset.mem_filter.mp ha).2).symm.trans ha1
  have hright : Function.RightInverse inv fwd := fun b => by
    apply Subtype.ext
    have hspec := (hclass b).choose_spec
    have hp_eq : ((Fintype.equivFin (MaxPairType G)).symm b.1) = ⟨(Tv (inv b), Uv (inv b)), hmax_v (inv b)⟩ :=
      Subtype.ext (Prod.ext hspec.1 hspec.2)
    change bicliqueMk G ⟨(Tv (inv b), Uv (inv b)), hmax_v (inv b)⟩ = b.1
    rw [← hp_eq]; unfold bicliqueMk; exact Equiv.apply_symm_apply _ _
  let e : Fin n ≃ Active := ⟨fwd, inv, hleft, hright⟩
  refine ⟨e, fun u v => ?_, fun u v huv => ?_⟩
  · rw [bicliqueAdj_adj_iff]
    change F.adj u v = true ↔ (bicliqueRight G (fwd u).1 ∩ bicliqueLeft G (fwd v).1).Nonempty
    rw [bicliqueRight_mk, bicliqueLeft_mk]
    constructor
    · intro huv
      refine ⟨eA.symm ⟨(u, v), huv⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · rintro ⟨a, ha⟩
      have hu : (eA a).1.1 = u := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have hv : (eA a).1.2 = v := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
      rw [← hu, ← hv]; exact (eA a).2
  · change (bicliqueRight G (fwd u).1 ∩ bicliqueLeft G (fwd v).1).card = 1
    rw [bicliqueRight_mk, bicliqueLeft_mk]
    have hsing : Uv u ∩ Tv v = {eA.symm ⟨(u, v), huv⟩} := by
      ext a; simp only [Uv, Tv, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hv⟩
        exact eA.injective (by rw [eA.apply_symm_apply]; exact Subtype.ext (Prod.ext hu hv))
      · rintro rfl; simp
    rw [hsing, Finset.card_singleton]

/-- Inductive Newton's identity on any multiset `Λ : Multiset ℂ`:
    for `Q Λ = ∏_{λ ∈ Λ} (1 - C λ * X)` and `p Λ k = ∑_{λ ∈ Λ} λ ^ k`,
    `j * (Q Λ).coeff j = - ∑_{t < j} (Q Λ).coeff t * p Λ (j - t)` for all `j : ℕ`! -/
private lemma multiset_newton_identity (Λ : Multiset ℂ) :
    let Q : Polynomial ℂ := (Λ.map fun lam => 1 - Polynomial.C lam * Polynomial.X).prod
    let p : ℕ → ℂ := fun k => (Λ.map fun lam => lam ^ k).sum
    ∀ j : ℕ, (j : ℂ) * Q.coeff j = - ∑ t ∈ Finset.range j, Q.coeff t * p (j - t) := by
  induction Λ using Multiset.induction_on with
  | empty =>
      intro Q p j
      dsimp only [Q, p]
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, mul_zero,
        Finset.sum_const_zero, neg_zero]
      cases j with
      | zero => simp
      | succ j => simp [Polynomial.coeff_one]
  | @cons lam Λ ih =>
      intro Q p j
      set Q0 : Polynomial ℂ := (Λ.map fun z => 1 - Polynomial.C z * Polynomial.X).prod
      set p0 : ℕ → ℂ := fun k => (Λ.map fun z => z ^ k).sum
      have hQ : Q = (1 - Polynomial.C lam * Polynomial.X) * Q0 := by
        dsimp only [Q, Q0]; rw [Multiset.map_cons, Multiset.prod_cons]
      have hp : ∀ k, p k = lam ^ k + p0 k := fun k => by
        dsimp only [p, p0]; rw [Multiset.map_cons, Multiset.sum_cons]
      cases j with
      | zero => simp
      | succ j =>
          have hcoeff_succ : ∀ k, Q.coeff (k + 1) = Q0.coeff (k + 1) - lam * Q0.coeff k := fun k => by
            rw [hQ, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_mul]
          have hcoeff_0 : Q.coeff 0 = Q0.coeff 0 := by
            rw [hQ, Polynomial.mul_coeff_zero]; simp
          -- Split `∑_{t < j+1} Q.coeff t * (lam^(j+1-t) + p0(j+1-t))` into the `lam`-telescoping sum and the `p0` sum!
          have hsum_lam : ∑ t ∈ Finset.range (j + 1), Q.coeff t * lam ^ (j + 1 - t) = Q0.coeff j * lam := by
            rw [Finset.sum_range_succ']
            have htail : ∑ k ∈ Finset.range j, Q.coeff (k + 1) * lam ^ (j + 1 - (k + 1)) =
                ∑ k ∈ Finset.range j, (Q0.coeff (k + 1) * lam ^ (j - k) - Q0.coeff k * lam ^ (j + 1 - k)) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkj : k < j := Finset.mem_range.mp hk
              rw [hcoeff_succ k, show j + 1 - (k + 1) = j - k by omega,
                show j + 1 - k = (j - k) + 1 by omega, pow_succ]
              ring
            rw [htail, hcoeff_0, Nat.sub_zero]
            have htel : ∑ k ∈ Finset.range j, (Q0.coeff (k + 1) * lam ^ (j - k) - Q0.coeff k * lam ^ (j + 1 - k)) =
                Q0.coeff j * lam - Q0.coeff 0 * lam ^ (j + 1) := by
              clear htail hcoeff_succ hcoeff_0 hQ hp ih
              induction j with
              | zero => simp
              | succ m ihm =>
                  rw [Finset.sum_range_succ]
                  have hshift : ∑ k ∈ Finset.range m,
                      (Q0.coeff (k + 1) * lam ^ (m + 1 - k) - Q0.coeff k * lam ^ (m + 1 + 1 - k)) =
                      lam * ∑ k ∈ Finset.range m, (Q0.coeff (k + 1) * lam ^ (m - k) - Q0.coeff k * lam ^ (m + 1 - k)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have hkm : k < m := Finset.mem_range.mp hk
                    rw [show m + 1 + 1 - k = (m - k) + 2 by omega, show m + 1 - k = (m - k) + 1 by omega,
                      pow_succ, pow_succ, pow_succ]
                    ring
                  rw [hshift, ihm, show m + 1 - m = 1 by omega, show m + 1 + 1 - m = 2 by omega, pow_one, pow_succ]
                  ring
            rw [htel]; ring
          have hsum_p0 : ∑ t ∈ Finset.range (j + 1), Q.coeff t * p0 (j + 1 - t) =
              (∑ t ∈ Finset.range (j + 1), Q0.coeff t * p0 (j + 1 - t)) -
              lam * (∑ k ∈ Finset.range j, Q0.coeff k * p0 (j - k)) := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun t => Q0.coeff t * p0 (j + 1 - t)),
              hcoeff_0, Finset.mul_sum]
            have h1 : ∑ k ∈ Finset.range j, Q.coeff (k + 1) * p0 (j + 1 - (k + 1)) =
                (∑ k ∈ Finset.range j, Q0.coeff (k + 1) * p0 (j + 1 - (k + 1))) -
                ∑ k ∈ Finset.range j, lam * (Q0.coeff k * p0 (j - k)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hcoeff_succ k, show j + 1 - (k + 1) = j - k by omega]; ring
            rw [h1]; ring
          have hsplit : ∑ t ∈ Finset.range (j + 1), Q.coeff t * p (j + 1 - t) =
              (∑ t ∈ Finset.range (j + 1), Q.coeff t * lam ^ (j + 1 - t)) +
              (∑ t ∈ Finset.range (j + 1), Q.coeff t * p0 (j + 1 - t)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by rw [hp, mul_add]
          rw [hsplit, hsum_lam, hsum_p0, hcoeff_succ j]
          have ih1 := ih (j + 1)
          have ih2 := ih j
          push_cast at ih1 ⊢
          linear_combination ih1 - lam * ih2

/-- Pure polynomial degree-`N` Bernstein expansion helper (separated for fast elaboration). -/
private lemma poly_bernstein_expansion (N : ℕ) (Φ : Polynomial ℝ) (hdeg : Φ.natDegree ≤ N) :
    Φ = ∑ r ∈ Finset.range (N + 1),
      Polynomial.C (∑ j ∈ Finset.range (r + 1), Φ.coeff j * (Nat.choose (N - j) (r - j) : ℝ)) *
      Polynomial.X ^ r * (1 - Polynomial.X) ^ (N - r) := by
  have hpoly : Φ = ∑ j ∈ Finset.range (N + 1), Polynomial.C (Φ.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' Φ (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hpoly]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      Polynomial.C (Φ.coeff j) * Polynomial.X ^ j =
      ∑ r ∈ Finset.range (N + 1),
        if j ≤ r then
          Polynomial.C (Φ.coeff j * (Nat.choose (N - j) (r - j) : ℝ)) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (N - r)
        else 0 := fun j hj => by
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (1 : Polynomial ℝ) = (Polynomial.X + (1 - Polynomial.X)) ^ (N - j) := by
      rw [show Polynomial.X + (1 - Polynomial.X) = (1 : Polynomial ℝ) by ring, one_pow]
    calc Polynomial.C (Φ.coeff j) * Polynomial.X ^ j
        = Polynomial.C (Φ.coeff j) * Polynomial.X ^ j * (Polynomial.X + (1 - Polynomial.X)) ^ (N - j) := by
            rw [← h1, mul_one]
      _ = Polynomial.C (Φ.coeff j) * Polynomial.X ^ j *
            ∑ s ∈ Finset.range (N - j + 1), Polynomial.X ^ s * (1 - Polynomial.X) ^ (N - j - s) * (Nat.choose (N - j) s : Polynomial ℝ) := by
            rw [add_pow]
      _ = ∑ s ∈ Finset.range (N - j + 1),
            Polynomial.C (Φ.coeff j * (Nat.choose (N - j) s : ℝ)) * Polynomial.X ^ (j + s) * (1 - Polynomial.X) ^ (N - (j + s)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [map_mul, Polynomial.C_eq_natCast, pow_add, show N - j - s = N - (j + s) by omega]
            ac_rfl
      _ = ∑ r ∈ Finset.range (N + 1),
            if j ≤ r then
              Polynomial.C (Φ.coeff j * (Nat.choose (N - j) (r - j) : ℝ)) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (N - r)
            else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun s _ => j + s) (fun s hs => ?_) (fun s1 _ s2 _ h => by omega)
              (fun r hr => ?_) (fun s _ => ?_)
            · have := Finset.mem_range.mp hs
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
            · obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
              have := Finset.mem_range.mp hr1
              exact ⟨r - j, Finset.mem_range.mpr (by omega), by omega⟩
            · rw [Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- **Coupled Double-Girth Bernstein Binomial Lock (`V63` Thm 5(1)–(2)):**
    On ANY finite `QFree(q)` digraph `F` (`q ≥ 2`), ANY `k`-walk coloring `c : WalkK F k → Fin (2q + 1)`
    into `baseHost q hq`, and ANY transition matrix `P` supported on `L^k(F)` (even non-regular!),
    the coupled characteristic polynomial of degree `N = 2 * walkKCard F k`:
    `Φ(X) := det(I - X * P) * det(I - X * P_hat)`
    obeys:
    1. `Φ.coeff 0 = 1` and **`Φ.coeff j = 0` for ALL `1 ≤ j ≤ 2 * q`** (double-girth vanishing!).
    2. Exact degree-`N` Bernstein expansion `Φ = ∑_{r=0}^N τ̃_r X^r (1 - X)^{N - r}` with
       **`τ̃_r = Nat.choose N r` for ALL `0 ≤ r ≤ 2 * q`**! -/
theorem coupled_doubleGirth_bernstein_binomial_lock {n q k : ℕ} (hq : 2 ≤ q)
    {F : OrientedDigraph n} (hfree : ¬F.hasDirectedCycleLe q)
    (c : WalkK F k → Fin (2 * q + 1)) (hc : IsWalkHom F (baseHost q hq) k c)
    (P : Matrix (Fin (walkKCard F k)) (Fin (walkKCard F k)) ℝ)
    (hsupp : ∀ u v, P u v ≠ 0 → IsWalkShift (walkKOfFin F u) (walkKOfFin F v)) :
    let m := walkKCard F k
    let N := m + m
    let Φ : Polynomial ℝ :=
      (1 - (Polynomial.X : Polynomial ℝ) • P.map Polynomial.C).det *
      (1 - (Polynomial.X : Polynomial ℝ) • (spinTwistedOp F c P).map Polynomial.C).det
    let tauTilde : ℕ → ℝ := fun r =>
      ∑ j ∈ Finset.range (r + 1), Φ.coeff j * (Nat.choose (N - j) (r - j) : ℝ)
    Φ.coeff 0 = 1 ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 2 * q → Φ.coeff j = 0) ∧
    Φ = ∑ r ∈ Finset.range (N + 1), Polynomial.C (tauTilde r) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (N - r) ∧
    (∀ r : ℕ, r ≤ 2 * q → tauTilde r = (Nat.choose N r : ℝ)) := by
  intro m N Φ tauTilde
  -- Build the complex block-diagonal matrix `B = diag(P_ℂ, P_hat_ℂ)` on `Fin N` (`N = m + m`).
  let P1C : Matrix (Fin m) (Fin m) ℂ := P.map Complex.ofReal
  let P2C : Matrix (Fin m) (Fin m) ℂ := (spinTwistedOp F c P).map Complex.ofReal
  let Bsum : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks P1C 0 0 P2C
  let B : Matrix (Fin N) (Fin N) ℂ := Bsum.reindex finSumFinEquiv finSumFinEquiv
  -- Trace of `B^j` equals `tr(P^j) + tr(P_hat^j)` (in `ℂ`) for every `j ≥ 1`.
  have hBpow_tr : ∀ j : ℕ, 1 ≤ j →
      (B ^ j).trace = (((Matrix.trace (P ^ j) + Matrix.trace (spinTwistedOp F c P ^ j)) : ℝ) : ℂ) := by
    intro j hj
    have hpow_reindex : B ^ j = (Bsum ^ j).reindex finSumFinEquiv finSumFinEquiv := by
      clear hj
      induction j with
      | zero => ext a b; simp [B, Matrix.reindex_apply, Matrix.one_apply]
      | succ j ih =>
          rw [pow_succ, pow_succ, ih, Matrix.reindex_apply, Matrix.reindex_apply]
          simp [B, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hpow_blocks : ∀ t : ℕ, Bsum ^ t = Matrix.fromBlocks (P1C ^ t) 0 0 (P2C ^ t) := fun t => by
      induction t with
      | zero =>
          ext a b; rcases a with a | a <;> rcases b with b | b <;>
            simp [Matrix.one_apply, Matrix.fromBlocks]
      | succ t ih =>
          rw [pow_succ, pow_succ, pow_succ, ih]
          simp [Bsum, Matrix.fromBlocks_multiply]
    have htr_reindex : ((Bsum ^ j).reindex finSumFinEquiv finSumFinEquiv).trace = (Bsum ^ j).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp finSumFinEquiv.symm (fun x => (Bsum ^ j) x x)
    have htr_fb : (Matrix.fromBlocks (P1C ^ j) 0 0 (P2C ^ j)).trace = (P1C ^ j).trace + (P2C ^ j).trace := by
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
    rw [hpow_reindex, htr_reindex, hpow_blocks j, htr_fb]
    have hmap_pow : ∀ (M : Matrix (Fin m) (Fin m) ℝ), (M.map Complex.ofReal) ^ j = (M ^ j).map Complex.ofReal := fun M => by
      have hring : ∀ (A : Matrix (Fin m) (Fin m) ℝ), A.map Complex.ofReal = Complex.ofRealHom.mapMatrix A := fun _ => rfl
      rw [hring, ← map_pow Complex.ofRealHom.mapMatrix M j]; rfl
    rw [hmap_pow P, hmap_pow (spinTwistedOp F c P)]
    simp [Matrix.trace, Matrix.diag_apply, Complex.ofReal_add, Complex.ofReal_sum]; rfl
  -- Extract Schur eigenvalues `Λ = B.charpoly.roots` (`Λ.card = N`, `(B^j).trace = ∑ λ^j`)!
  obtain ⟨Λ, hΛ_roots, hΛ_card, hΛ_tr, _⟩ := complex_matrix_eigen_trace_and_frob B
  -- Prove `Φ.map Complex.ofRealHom = ∏_{λ ∈ Λ} (1 - C λ * X)` by pointwise evaluation on infinite `ℂ`!
  have hB_charpoly : B.charpoly = (Λ.map fun lam => Polynomial.X - Polynomial.C lam).prod := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic B)
      (by rw [← hΛ_roots, hΛ_card]; simp [Matrix.charpoly_natDegree_eq_dim])
    rw [← hΛ_roots] at h1
    exact h1.symm
  have hΦ_eq_prod : Φ.map Complex.ofRealHom = (Λ.map fun lam => 1 - Polynomial.C lam * Polynomial.X).prod := by
    apply Polynomial.funext; intro z
    -- Evaluate LHS at `z`: `det(1 - z • P1C) * det(1 - z • P2C) = det(1 - z • B)`.
    have hdet_eval : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ),
        (((1 - (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det).map Complex.ofRealHom).eval z =
        (1 - z • M.map Complex.ofReal).det := fun M => by
      have h1 : ((1 - (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det).map Complex.ofRealHom =
          ((1 - (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).map (Polynomial.mapRingHom Complex.ofRealHom)).det :=
        RingHom.map_det (Polynomial.mapRingHom Complex.ofRealHom) _
      rw [h1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      simp [Matrix.one_apply, Polynomial.mapRingHom, Polynomial.eval_map]
      split_ifs <;> simp [mul_comm]
    have hLHS : (Φ.map Complex.ofRealHom).eval z = (1 - z • B).det := by
      dsimp only [Φ]
      rw [Polynomial.map_mul, Polynomial.eval_mul, hdet_eval P, hdet_eval (spinTwistedOp F c P)]
      have hblock : (1 - z • B) = (Matrix.fromBlocks (1 - z • P1C) 0 0 (1 - z • P2C)).reindex finSumFinEquiv finSumFinEquiv := by
        ext a b
        simp only [B, Bsum, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, smul_eq_mul]
        rcases ha : finSumFinEquiv.symm a with i | i <;> rcases hb : finSumFinEquiv.symm b with j | j
        · have hab : a = b ↔ i = j := by rw [← finSumFinEquiv.symm.injective.eq_iff, ha, hb]; simp
          simp [Matrix.fromBlocks, Matrix.one_apply, hab]
        · have hab : a ≠ b := fun h => by rw [h, hb] at ha; cases ha
          simp [Matrix.fromBlocks, hab]
        · have hab : a ≠ b := fun h => by rw [h, hb] at ha; cases ha
          simp [Matrix.fromBlocks, hab]
        · have hab : a = b ↔ i = j := by rw [← finSumFinEquiv.symm.injective.eq_iff, ha, hb]; simp
          simp [Matrix.fromBlocks, Matrix.one_apply, hab]
      rw [hblock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    rw [hLHS]
    by_cases hz : z = 0
    · subst hz
      simp only [zero_smul, sub_zero, Matrix.det_one]
      rw [Polynomial.eval_multiset_prod]
      simp [Multiset.map_map]
    · -- For `z ≠ 0`: `det(1 - z • B) = z^N * det(z⁻¹ • 1 - B) = z^N * charpoly(z⁻¹) = ∏ (1 - λ z)`!
      have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) - z • B = z • (z⁻¹ • 1 - B) := by
        ext i j; simp [Matrix.one_apply]; split_ifs
        · field_simp [hz]
        · ring
      rw [h1, Matrix.det_smul, Fintype.card_fin]
      have hchar_eval : (z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) - B).det = B.charpoly.eval z⁻¹ := by
        have hmap : (Polynomial.evalRingHom z⁻¹).mapMatrix B.charmatrix = z⁻¹ • 1 - B := by
          ext i j; simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs <;> simp
        rw [← hmap, ← RingHom.map_det]; rfl
      rw [hchar_eval, hB_charpoly, Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod]
      have hprod_z : z ^ N * (Multiset.map (Polynomial.eval z⁻¹) (Λ.map fun lam => Polynomial.X - Polynomial.C lam)).prod =
          (Multiset.map (Polynomial.eval z) (Λ.map fun lam => 1 - Polynomial.C lam * Polynomial.X)).prod := by
        rw [← hΛ_card, Multiset.map_map, Multiset.map_map]
        have h2 : z ^ Λ.card = (Λ.map fun _ => z).prod := by simp
        rw [h2, ← Multiset.prod_map_mul]
        congr 1
        refine Multiset.map_congr rfl fun lam _ => ?_
        simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_one, Polynomial.eval_mul]
        field_simp [hz]
      exact hprod_z
  -- Step 1: `Φ.coeff 0 = 1`.
  have hΦ0 : Φ.coeff 0 = 1 := by
    apply Complex.ofReal_injective
    have h0 := congrArg (fun f : Polynomial ℂ => f.coeff 0) hΦ_eq_prod
    rw [Polynomial.coeff_map] at h0
    change (Complex.ofRealHom (Φ.coeff 0)) = 1
    rw [h0, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod]
    simp [Multiset.map_map]
  -- Step 2: `Φ.coeff j = 0` for all `1 ≤ j ≤ 2 * q` by strong induction + `multiset_newton_identity`!
  have hΦ_zero : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * q → Φ.coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj1 hj2
      apply Complex.ofReal_injective
      have hjC : ((Φ.coeff j : ℝ) : ℂ) = ((Λ.map fun lam => 1 - Polynomial.C lam * Polynomial.X).prod).coeff j := by
        rw [← hΦ_eq_prod, Polynomial.coeff_map]; rfl
      rw [hjC, Complex.ofReal_zero]
      have hnewt := multiset_newton_identity Λ j
      have hrhs : ∑ t ∈ Finset.range j,
          ((Λ.map fun lam => 1 - Polynomial.C lam * Polynomial.X).prod).coeff t *
          (Λ.map fun lam => lam ^ (j - t)).sum = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have htj : t < j := Finset.mem_range.mp ht
        have htr : (Λ.map fun lam => lam ^ (j - t)).sum = 0 := by
          rw [← hΛ_tr (j - t), hBpow_tr (j - t) (by omega),
            spinTwisted_doubleGirth_trace_annihilation hq hfree c hc P hsupp (by omega) (by omega),
            Complex.ofReal_zero]
        rw [htr, mul_zero]
      rw [hrhs, neg_zero] at hnewt
      have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hnewt).resolve_left hj_ne
  -- Step 3: Exact degree-`N` Bernstein expansion (`Φ.natDegree ≤ N`).
  have hΦ_deg : Φ.natDegree ≤ N := by
    have hC : (Φ.map Complex.ofRealHom).natDegree ≤ N := by
      rw [hΦ_eq_prod]
      have h1 : ∀ M : Multiset ℂ, ((M.map fun lam => 1 - Polynomial.C lam * Polynomial.X).prod).natDegree ≤ M.card := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | @cons a M ihM =>
            rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
            have hdeg1 : (1 - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
              calc (1 - Polynomial.C a * Polynomial.X).natDegree
                  ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.C a * Polynomial.X).natDegree := Polynomial.natDegree_sub_le _ _
                _ ≤ 1 := max_le (by simp) (by
                    calc (Polynomial.C a * Polynomial.X).natDegree
                        ≤ (Polynomial.C a).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
                      _ ≤ 1 := by simp)
            exact le_trans Polynomial.natDegree_mul_le (by omega)
      exact (h1 Λ).trans (le_of_eq hΛ_card)
    rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at hC
  have hbern : Φ = ∑ r ∈ Finset.range (N + 1), Polynomial.C (tauTilde r) * Polynomial.X ^ r * (1 - Polynomial.X) ^ (N - r) :=
    poly_bernstein_expansion N Φ hΦ_deg
  -- Step 4: `tauTilde r = choose N r` for all `0 ≤ r ≤ 2 * q`!
  have hτ_lock : ∀ r : ℕ, r ≤ 2 * q → tauTilde r = (Nat.choose N r : ℝ) := fun r hr => by
    dsimp only [tauTilde]
    rw [Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range r, Φ.coeff (j + 1) * (Nat.choose (N - (j + 1)) (r - (j + 1)) : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have := Finset.mem_range.mp hj
        rw [hΦ_zero (j + 1) (by omega) (by omega), zero_mul]
    rw [htail, zero_add, hΦ0, one_mul, Nat.sub_zero, Nat.sub_zero]
  exact ⟨hΦ0, hΦ_zero, hbern, hτ_lock⟩

end DATG.Capstone
