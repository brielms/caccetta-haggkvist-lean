/-
  LeanCH/DATG/RecursiveHostAndTransfer.lean
  Stage `§5.25` Modular Leaf Module #1 (Module 31) — Universal All-`q`
  Recursive Host Tower, Explicit Window Bound, Unconditional Descent Through
  Depth `q`, Forced Nonreal `O(1/q)` Spectral Mode, and Level-to-Level Transfer
  / Schur-Perturbation Theory (`V47`, `astra_full_ch_sovereign/report.md`,
  §§1 intro, 2, 2.1, 3, 5, 6).

  - **Part 1 — Strict Test, Strictification, & Rational Blowup (§1 intro):**
    `IsProbLaw`, `PassesStrictTest`, `HasStrictPosWitness`, `IsMinimalStrictKernel`,
    `strictify`, `strictify_not_hasDirectedCycleLe`, `strictify_outDeg`,
    `passesStrictTest_imp_literal_counterexample`,
    `literalAllQCH_iff_no_strict_test_qfree`.
  - **Part 2 — Digraph Homomorphisms, Line Digraph, Maximal-Biclique Right Adjoint `R`,
    Host Tower, & Explicit Window Bound (§§2, 2.1, Eq. 3):**
    `DigraphHom`, `PassesStrictTest.pushforward`, `lineDigraph`, `bicliqueAdj`,
    `bicliqueAdj_not_hasDirectedCycleLe`, `lineDigraph_hom_iff_bicliqueAdj_hom` (`Eq. 3`),
    `hom_to_bicliqueAdj`, `baseHost`, `baseHost_not_hasDirectedCycleLe`,
    `hostTowerCard`, `hostTower`, `hostTower_not_hasDirectedCycleLe`,
    `hostTower_hom_succ`, `hostTower_hom_le`,
    `qfree_hom_hostTower_explicit` (`F → G_{2(N+3)q}`),
    `IsHostAntichain`, `literalAllQCH_iff_no_strict_test_on_tower_antichains`.
  - **Part 3 — Unconditional Descent Through Depth `k ≤ q` (§3, Eq. 4):**
    `cyclicIntervalHost`, `baseHost_exists_row_le_one`, `baseHost_no_strict_test`,
    `cyclicIntervalHost_no_strict_test`, `bicliqueAdj_cyclicIntervalHost_hom_succ`,
    `hostTower_no_strict_test_le_q`.
  - **Part 4 — Forced Nonreal `O(1/q)` Spectral Mode (§5, Eqs. 12–13):**
    `fejerT`, `fejerH`, `fejer_disk_ineq` (`Eq. 13`),
    `schur_triangularize_complex`, `qfree_forced_nonreal_mode` (`Eq. 12`),
    `exists_stationary_law_of_stochastic`, `stationary_walk_phase_error`.
  - **Part 5 — Level-to-Level Transfer, Simultaneous Private-Representative Alternative,
    Exact Deletion Test, & Outside-Vertex Schur Perturbation (§6, Eqs. 14–21):**
    `parent_lift_score_eq` (`Eq. 14`), `level_transfer_dual_minimax` (`Eq. 16`),
    `private_representative_alternative` (`Eq. 17`),
    `selector_loss_lower_bound` (`Eq. 19`),
    `exact_deletion_test` (§6.1),
    `outside_schur_perturbation_impossible` (`Eq. 21`),
    `complete_pair_score_min_le_one` (`Eq. 20`).

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.ClosureReductions

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.25A. Recursive Host Tower, Descent Through `q`, Forced Nonreal Mode,
            and Level-to-Level Transfer (`V47` §§1 intro, 2, 3, 5, 6)
    ========================================================================== -/

/-! ### Part 1 — Strict Test, Strictification, & Rational Blowup (`V47` §1 intro) -/

/-- A probability law on `Fin n`. -/
def IsProbLaw {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ w i) ∧ ∑ i : Fin n, w i = 1

/-- Matrix `A` and probability law `w` pass the strict test at threshold `b`. -/
def PassesStrictTest {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (w : Fin n → ℝ) : Prop :=
  IsProbLaw w ∧ ∀ i : Fin n, 0 < w i → b < (A.mulVec w) i

/-- Matrix `K` admits a nonnegative vector `u ≥ 0` with `K u > 0` everywhere. -/
def HasStrictPosWitness {h : ℕ} (K : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  ∃ u : Fin h → ℝ, (∀ i : Fin h, 0 ≤ u i) ∧ ∀ i : Fin h, 0 < (K.mulVec u) i

/-- `K` is a minimal strict kernel: `K u > 0` for some `u ≥ 0`, and no proper nonempty
    principal submatrix admits such a witness. -/
def IsMinimalStrictKernel {h : ℕ} (K : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  HasStrictPosWitness K ∧
    ∀ S : Finset (Fin h), S.Nonempty → S ≠ Finset.univ →
      let emb : Fin S.card → Fin h := fun i => (S.equivFin.symm i).1
      ¬HasStrictPosWitness (K.submatrix emb emb)

lemma IsMinimalStrictKernel.no_proper_witness {h : ℕ} {K : Matrix (Fin h) (Fin h) ℝ}
    (hmin : IsMinimalStrictKernel K) (S : Finset (Fin h)) (hSne : S.Nonempty)
    (hSprop : S ≠ Finset.univ) (u : Fin h → ℝ)
    (hu_nn : ∀ i ∈ S, 0 ≤ u i) (hu_pos : ∀ i ∈ S, 0 < ∑ j ∈ S, K i j * u j) : False := by
  let emb : Fin S.card → Fin h := fun i => (S.equivFin.symm i).1
  refine hmin.2 S hSne hSprop ⟨fun i => u (emb i), fun i => hu_nn _ (S.equivFin.symm i).2, fun i => ?_⟩
  have heq : ((K.submatrix emb emb).mulVec (fun j => u (emb j))) i = ∑ j ∈ S, K (emb i) j * u j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    calc ∑ j : Fin S.card, K (emb i) (emb j) * u (emb j)
        = ∑ x : S, K (emb i) x.1 * u x.1 := Equiv.sum_comp S.equivFin.symm (fun x : S => K (emb i) x.1 * u x.1)
      _ = ∑ j ∈ S, K (emb i) j * u j := Finset.sum_coe_sort S (fun j => K (emb i) j * u j)
  rw [heq]; exact hu_pos _ (S.equivFin.symm i).2

private lemma adjMat_mulVec_eq_outNbrs {n : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ) (i : Fin n) :
    (D.adjMat.mulVec x) i = ∑ j ∈ D.outNbrs i, x j :=
  D.adjMat_mulVec_eq_sum_outNbrs x i

/-- All-ones matrix `J = 1 1ᵀ`. -/
def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ)

/-- Every vertex of a `q`-free digraph passing a strict test at `b > 0` restricts to a
    strictly positive law on its support. -/
lemma passesStrictTest_restrict {n : ℕ} {D : OrientedDigraph n} {b : ℝ} {w : Fin n → ℝ}
    (hw : PassesStrictTest D.adjMat b w) :
    ∃ (S : Finset (Fin n)), S.Nonempty ∧
      let emb : Fin S.card → Fin n := fun i => (S.equivFin.symm i).1
      ∃ w' : Fin S.card → ℝ,
        IsProbLaw w' ∧ (∀ i, 0 < w' i) ∧
        (∀ i, b < ((inducedDigraph D emb).adjMat.mulVec w') i) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < w i
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : ∑ i : Fin n, w i = 0 := Finset.sum_eq_zero fun i _ => by
      by_contra hne
      have hp : 0 < w i := lt_of_le_of_ne (hw.1.1 i) (Ne.symm hne)
      have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      rw [hemp] at hm; exact Finset.notMem_empty _ hm
    linarith [hw.1.2]
  let emb : Fin S.card → Fin n := fun i => (S.equivFin.symm i).1
  let w' : Fin S.card → ℝ := fun i => w (emb i)
  have hw'_pos : ∀ i, 0 < w' i := fun i => (Finset.mem_filter.mp (S.equivFin.symm i).2).2
  have hw'_sum : ∑ i : Fin S.card, w' i = 1 := by
    calc ∑ i : Fin S.card, w (S.equivFin.symm i).1
        = ∑ x : S, w x.1 := Equiv.sum_comp S.equivFin.symm (fun x : S => w x.1)
      _ = ∑ j ∈ S, w j := Finset.sum_coe_sort S w
      _ = ∑ j : Fin n, w j := by
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
          have : ¬(0 < w j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          linarith [hw.1.1 j]
      _ = 1 := hw.1.2
  refine ⟨S, hS_ne, w', ⟨fun i => le_of_lt (hw'_pos i), hw'_sum⟩, hw'_pos, fun i => ?_⟩
  have hstrict := hw.2 (emb i) (hw'_pos i)
  have heq : ((inducedDigraph D emb).adjMat.mulVec w') i = (D.adjMat.mulVec w) (emb i) := by
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ j : Fin S.card, D.adjMat (emb i) (emb j) * w (emb j)
        = ∑ x : S, D.adjMat (emb i) x.1 * w x.1 :=
            Equiv.sum_comp S.equivFin.symm (fun x : S => D.adjMat (emb i) x.1 * w x.1)
      _ = ∑ j ∈ S, D.adjMat (emb i) j * w j := Finset.sum_coe_sort S (fun j => D.adjMat (emb i) j * w j)
      _ = ∑ j : Fin n, D.adjMat (emb i) j * w j := by
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
          have : w j = 0 := le_antisymm (by
            by_contra hgt; push Not at hgt
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) (hw.1.1 j)
          simp [this]
  linarith

/-- Strictification of `D`: replace every vertex by a directed `(q + 1)`-cycle and every
    arc `u → v` by a complete join (`V47` §1 intro). -/
def strictify {n q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph n) :
    OrientedDigraph (n * (q + 1)) where
  adj := fun x y =>
    let p := finProdFinEquiv.symm x
    let r := finProdFinEquiv.symm y
    if p.1 = r.1 then decide (r.2.val = (p.2.val + 1) % (q + 1)) else D.adj p.1 r.1
  irrefl := fun x => by
    simp only [↓reduceIte, decide_eq_false_iff_not]
    have ha := (finProdFinEquiv.symm x).2.isLt
    by_cases h : (finProdFinEquiv.symm x).2.val + 1 < q + 1
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : (finProdFinEquiv.symm x).2.val = q := by omega
      rw [this, Nat.mod_self]; omega
  antisymm := fun x y hxy => by
    by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · simp only [h, ↓reduceIte, decide_eq_true_eq] at hxy
      simp only [h.symm, ↓reduceIte, decide_eq_false_iff_not]
      have ha := (finProdFinEquiv.symm x).2.isLt
      have hb := (finProdFinEquiv.symm y).2.isLt
      intro hyx
      have h1 : (finProdFinEquiv.symm x).2.val = ((finProdFinEquiv.symm x).2.val + 2) % (q + 1) := by
        calc (finProdFinEquiv.symm x).2.val
            = ((finProdFinEquiv.symm y).2.val + 1) % (q + 1) := hyx
          _ = (((finProdFinEquiv.symm x).2.val + 1) % (q + 1) + 1) % (q + 1) := by rw [hxy]
          _ = ((finProdFinEquiv.symm x).2.val + 2) % (q + 1) := by
              rw [Nat.mod_add_mod, add_assoc]
      by_cases h2 : (finProdFinEquiv.symm x).2.val + 2 < q + 1
      · rw [Nat.mod_eq_of_lt h2] at h1; omega
      · rw [show (finProdFinEquiv.symm x).2.val + 2 =
          ((finProdFinEquiv.symm x).2.val + 2 - (q + 1)) + (q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
        omega
    · have h' : (finProdFinEquiv.symm y).1 ≠ (finProdFinEquiv.symm x).1 := Ne.symm h
      simp only [h, ↓reduceIte] at hxy
      simp only [h', ↓reduceIte]
      exact D.antisymm _ _ hxy

private lemma strictify_walk_dichotomy {n q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph n) :
    ∀ (k : ℕ) (x y : Fin (n * (q + 1))), (strictify hq D).hasWalk k x y →
      ((finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 ∧
        (finProdFinEquiv.symm y).2.val = ((finProdFinEquiv.symm x).2.val + k) % (q + 1)) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
        D.hasWalk r (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1)
  | 0, x, y, h => by
      change x = y at h; subst h
      exact Or.inl ⟨rfl, by rw [add_zero, Nat.mod_eq_of_lt (finProdFinEquiv.symm x).2.isLt]⟩
  | k + 1, x, y, ⟨z, hxz, hzy⟩ => by
      have ih := strictify_walk_dichotomy hq D k z y hzy
      by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm z).1
      · simp only [strictify, h, ↓reduceIte, decide_eq_true_eq] at hxz
        rcases ih with ⟨hzy_eq, hzy_mod⟩ | ⟨r, hr1, hrk, hw⟩
        · left
          refine ⟨h.trans hzy_eq, ?_⟩
          rw [hzy_mod, hxz, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        · right
          exact ⟨r, hr1, by omega, h ▸ hw⟩
      · simp only [strictify, h, ↓reduceIte] at hxz
        rcases ih with ⟨hzy_eq, _⟩ | ⟨r, hr1, hrk, hw⟩
        · right
          refine ⟨1, le_rfl, by omega, (finProdFinEquiv.symm y).1, ?_, rfl⟩
          rw [← hzy_eq]; exact hxz
        · right
          exact ⟨r + 1, by omega, by omega, (finProdFinEquiv.symm z).1, hxz, hw⟩

/-- `strictify` preserves `QFree(q)` for all `q ≥ 2`. -/
lemma strictify_not_hasDirectedCycleLe {n q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) : ¬(strictify hq D).hasDirectedCycleLe q := by
  rintro ⟨k, hk1, hkq, x, hx⟩
  rcases strictify_walk_dichotomy hq D k x x hx with ⟨_, hmod⟩ | ⟨r, hr1, hrk, hw⟩
  · have ha := (finProdFinEquiv.symm x).2.isLt
    by_cases h : (finProdFinEquiv.symm x).2.val + k < q + 1
    · rw [Nat.mod_eq_of_lt h] at hmod; omega
    · rw [show (finProdFinEquiv.symm x).2.val + k =
        ((finProdFinEquiv.symm x).2.val + k - (q + 1)) + (q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  · exact hfree ⟨r, hr1, by omega, (finProdFinEquiv.symm x).1, hw⟩

/-- Out-degree of `(u, a)` in `strictify hq D` is `(q + 1) * outDeg u + 1`. -/
lemma strictify_outDeg {n q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph n)
    (x : Fin (n * (q + 1))) :
    (strictify hq D).outDeg x = (q + 1) * D.outDeg (finProdFinEquiv.symm x).1 + 1 := by
  let p := finProdFinEquiv.symm x
  have hcard : (strictify hq D).outDeg x =
      (Finset.univ.filter fun r : Fin n × Fin (q + 1) =>
        (if p.1 = r.1 then decide (r.2.val = (p.2.val + 1) % (q + 1)) else D.adj p.1 r.1) = true).card := by
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
    exact Finset.card_bij (fun y _ => finProdFinEquiv.symm y)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h => finProdFinEquiv.symm.injective h)
      (fun r hr => ⟨finProdFinEquiv r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm (finProdFinEquiv r)).1
            then decide ((finProdFinEquiv.symm (finProdFinEquiv r)).2.val = ((finProdFinEquiv.symm x).2.val + 1) % (q + 1))
            else D.adj (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm (finProdFinEquiv r)).1) = true
          rw [Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp hr).2⟩,
        finProdFinEquiv.symm_apply_apply r⟩)
  rw [hcard]
  let S₁ : Finset (Fin n × Fin (q + 1)) :=
    {(p.1, ⟨(p.2.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩)}
  let S₂ : Finset (Fin n × Fin (q + 1)) :=
    D.outNbrs p.1 ×ˢ Finset.univ
  have heq : (Finset.univ.filter fun r : Fin n × Fin (q + 1) =>
        (if p.1 = r.1 then decide (r.2.val = (p.2.val + 1) % (q + 1)) else D.adj p.1 r.1) = true) =
      S₁ ∪ S₂ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂,
      Finset.mem_singleton, Finset.mem_product, and_true]
    by_cases h : p.1 = r.1
    · simp only [h, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hr; left; exact Prod.ext rfl (Fin.ext hr)
      · rintro (hr | ha)
        · exact congrArg (fun z : Fin n × Fin (q + 1) => z.2.val) hr
        · rw [← h] at ha
          have := (Finset.mem_filter.mp ha).2
          rw [D.irrefl] at this; cases this
    · simp only [h, ↓reduceIte]
      constructor
      · intro ha; exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      · rintro (hr | ha)
        · exact absurd (congrArg Prod.fst hr).symm h
        · exact (Finset.mem_filter.mp ha).2
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [S₁, Finset.mem_singleton] at hr1
    subst hr1
    have := (Finset.mem_filter.mp (Finset.mem_product.mp hr2).1).2
    rw [D.irrefl] at this; cases this
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_product,
    Finset.card_fin, mul_comm, add_comm]
  rfl

/-- Strictification turns any literal `CH(q)` counterexample of order `n` into a `QFree(q)`
    digraph of order `N = n * (q + 1)` where the uniform law achieves out-mass
    `≥ 1/q + 1/N` at every vertex (`V47` §1 intro & §4.2). -/
lemma strictify_uniform_margin {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hdeg : ∀ v : Fin n, q * D.outDeg v ≥ n) :
    let N := n * (q + 1)
    0 < N ∧ ¬(strictify hq D).hasDirectedCycleLe q ∧
    IsProbLaw (fun _ : Fin N => (1 : ℝ) / N) ∧
    (∀ x : Fin N, 1 / (q : ℝ) + 1 / (N : ℝ) ≤
      ((strictify hq D).adjMat.mulVec (fun _ => (1 : ℝ) / N)) x) := by
  intro N
  have hN_pos : 0 < N := Nat.mul_pos hn (by omega)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨hN_pos, strictify_not_hasDirectedCycleLe hq D hfree,
    ⟨fun _ => by positivity, by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hNR]⟩,
    fun x => ?_⟩
  rw [adjMat_mulVec_eq_outNbrs, Finset.sum_const, nsmul_eq_mul]
  change 1 / (q : ℝ) + 1 / (N : ℝ) ≤ ((strictify hq D).outDeg x : ℝ) * (1 / (N : ℝ))
  rw [strictify_outDeg hq D x]
  have hd : n ≤ q * D.outDeg (finProdFinEquiv.symm x).1 := hdeg _
  have hnat : N + q ≤ q * ((q + 1) * D.outDeg (finProdFinEquiv.symm x).1 + 1) := by
    dsimp [N]; nlinarith
  have hcast : (N : ℝ) + (q : ℝ) ≤
      (q : ℝ) * (((q + 1) * D.outDeg (finProdFinEquiv.symm x).1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h1 : 1 / (q : ℝ) + 1 / (N : ℝ) = ((N : ℝ) + (q : ℝ)) / ((q : ℝ) * (N : ℝ)) := by
    field_simp [ne_of_gt hqR, ne_of_gt hNR]
  rw [h1, mul_one_div, div_le_div_iff₀ (mul_pos hqR hNR) hNR]
  nlinarith

/-- Rational approximation + independent-set blowup converts any strict `1/q`-test on a
    `QFree(q)` digraph into a literal `CH(q)` counterexample (`V47` §1 intro). -/
lemma passesStrictTest_imp_literal_counterexample {n q : ℕ} (hq : 1 ≤ q)
    {D : OrientedDigraph n} (hfree : ¬D.hasDirectedCycleLe q)
    {w : Fin n → ℝ} (hw : PassesStrictTest D.adjMat (1 / (q : ℝ)) w) :
    ∃ (M : ℕ), 0 < M ∧ ∃ E : OrientedDigraph M,
      ¬E.hasDirectedCycleLe q ∧ ∀ v : Fin M, q * E.outDeg v ≥ M := by
  obtain ⟨S, hS_ne, w', hw'_law, hw'_pos, hw'_strict⟩ := passesStrictTest_restrict hw
  let emb : Fin S.card → Fin n := fun i => (S.equivFin.symm i).1
  let D₀ : OrientedDigraph S.card := inducedDigraph D emb
  have hD₀_free : ¬D₀.hasDirectedCycleLe q := inducedDigraph_not_hasDirectedCycleLe D emb hfree
  have hScard_pos : 0 < S.card := hS_ne.card_pos
  have hne_fin : Nonempty (Fin S.card) := ⟨⟨0, hScard_pos⟩⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- Choose `η > 0` with `(1 + η) / q < (D₀.adjMat.mulVec w') i` for all `i`.
  obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin S.card => (D₀.adjMat.mulVec w') i) Finset.univ_nonempty
  set μ : ℝ := (D₀.adjMat.mulVec w') i0
  have hμ_gt : 1 / (q : ℝ) < μ := hw'_strict i0
  let η : ℝ := (q : ℝ) * μ - 1
  have hη_pos : 0 < η := by
    have : 1 < μ * (q : ℝ) := (div_lt_iff₀ hqR).mp hμ_gt
    dsimp [η]; linarith
  have hrat : ∀ i : Fin S.card, ∃ r : ℚ, w' i < (r : ℝ) ∧ (r : ℝ) < w' i * (1 + η / 2) :=
    fun i => exists_rat_btwn (by nlinarith [hw'_pos i, hη_pos])
  choose r hr_lo hr_hi using hrat
  have hr_pos : ∀ i, 0 < r i := fun i => by
    exact_mod_cast lt_trans (hw'_pos i) (hr_lo i)
  have hr_sum_lt : ∑ i : Fin S.card, (r i : ℝ) < 1 + η / 2 := by
    calc ∑ i : Fin S.card, (r i : ℝ)
        < ∑ i : Fin S.card, w' i * (1 + η / 2) :=
          Finset.sum_lt_sum (fun i _ => le_of_lt (hr_hi i)) ⟨⟨0, hScard_pos⟩, Finset.mem_univ _, hr_hi _⟩
      _ = (∑ i : Fin S.card, w' i) * (1 + η / 2) := (Finset.sum_mul _ _ _).symm
      _ = 1 + η / 2 := by rw [hw'_law.2, one_mul]
  have hrow_r : ∀ i : Fin S.card,
      ∑ j : Fin S.card, (r j : ℝ) < (q : ℝ) * ∑ j ∈ D₀.outNbrs i, (r j : ℝ) := by
    intro i
    have hge_w : μ ≤ ∑ j ∈ D₀.outNbrs i, w' j := by
      have h1 := hi0_min i (Finset.mem_univ i)
      rwa [adjMat_mulVec_eq_outNbrs] at h1
    have hle_r : ∑ j ∈ D₀.outNbrs i, w' j ≤ ∑ j ∈ D₀.outNbrs i, (r j : ℝ) :=
      Finset.sum_le_sum fun j _ => le_of_lt (hr_lo j)
    have hqm : (q : ℝ) * μ = 1 + η := by dsimp [η]; ring
    nlinarith
  -- Clear denominators using `L = ∏ j, (r j).den`.
  let L : ℕ := ∏ j : Fin S.card, (r j).den
  have hL_pos : 0 < L := Finset.prod_pos fun j _ => (r j).pos
  let m : Fin S.card → ℕ := fun j => ((r j) * (L : ℚ)).num.toNat
  have hm_cast : ∀ j : Fin S.card, (m j : ℝ) = (r j : ℝ) * (L : ℝ) := fun j => by
    have hdvd : (r j).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    rcases hdvd with ⟨k, hk⟩
    have hrq : r j * (L : ℚ) = (((r j).num * (k : ℤ) : ℤ) : ℚ) := by
      rw [hk, Nat.cast_mul]
      calc r j * (((r j).den : ℚ) * (k : ℚ))
          = (r j * ((r j).den : ℚ)) * (k : ℚ) := by ring
        _ = ((r j).num : ℚ) * (k : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (((r j).num * (k : ℤ) : ℤ) : ℚ) := by push_cast; ring
    have hnum_eq : (r j * (L : ℚ)).num = (r j).num * (k : ℤ) := by
      rw [hrq]
      exact Rat.num_intCast ((r j).num * (k : ℤ))
    have hnum_pos : 0 < (r j * (L : ℚ)).num := by
      have hqp : (0 : ℚ) < r j * (L : ℚ) := mul_pos (hr_pos j) (by exact_mod_cast hL_pos)
      exact Rat.num_pos.mpr hqp
    have hmt : ((m j : ℕ) : ℚ) = r j * (L : ℚ) := by
      dsimp [m]
      have hto : (((r j * (L : ℚ)).num.toNat : ℕ) : ℤ) = (r j * (L : ℚ)).num :=
        Int.toNat_of_nonneg (le_of_lt hnum_pos)
      have hcastZ : ((r j * (L : ℚ)).num.toNat : ℚ) = ((r j * (L : ℚ)).num : ℚ) := by exact_mod_cast hto
      rw [hcastZ, hnum_eq, ← hrq]
    have hmr : ((m j : ℕ) : ℝ) = ((r j * (L : ℚ) : ℚ) : ℝ) := by exact_mod_cast hmt
    simpa [Rat.cast_mul, Rat.cast_natCast] using hmr
  have hm_pos : ∀ j, 0 < m j := fun j => by
    have : (0 : ℝ) < (m j : ℝ) := by
      rw [hm_cast j]
      exact mul_pos (by exact_mod_cast hr_pos j) (by exact_mod_cast hL_pos)
    exact_mod_cast this
  let E := indepBlowup D₀ m
  let M : ℕ := ∑ j : Fin S.card, m j
  have hM_pos : 0 < M := Finset.sum_pos (fun j _ => hm_pos j) Finset.univ_nonempty
  refine ⟨M, hM_pos, E, indepBlowup_not_hasDirectedCycleLe D₀ m hD₀_free, fun v => ?_⟩
  let e : Fin M ≃ Σ i : Fin S.card, Fin (m i) :=
    (Fintype.equivFinOfCardEq (by simp [M, Fintype.card_sigma, Fintype.card_fin])).symm
  have hdeg_eq : E.outDeg v = ∑ j ∈ D₀.outNbrs (e v).1, m j := by
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
    have hbij : (Finset.univ.filter fun u : Fin M => E.adj v u = true).card =
        ((D₀.outNbrs (e v).1).sigma fun j => (Finset.univ : Finset (Fin (m j)))).card := by
      refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
      · intro u hu
        have ha : D₀.adj (e v).1 (e u).1 = true := (Finset.mem_filter.mp hu).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Finset.mem_univ _⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro ⟨j, r⟩ hj
        have ha : D₀.adj (e v).1 j = true := (Finset.mem_filter.mp (Finset.mem_sigma.mp hj).1).2
        refine ⟨e.symm ⟨j, r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply _⟩
        change D₀.adj (e v).1 (e (e.symm ⟨j, r⟩)).1 = true
        rw [e.apply_symm_apply]; exact ha
    rw [hbij, Finset.card_sigma]
    simp [OrientedDigraph.outNbrs]
  rw [hdeg_eq]
  have hineqR : (M : ℝ) < (q : ℝ) * (∑ j ∈ D₀.outNbrs (e v).1, m j : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right (hrow_r (e v).1) (by exact_mod_cast hL_pos : (0 : ℝ) < L)
    dsimp [M]
    push_cast
    simp_rw [hm_cast, ← Finset.sum_mul]
    linarith
  have hineqN : M < q * ∑ j ∈ D₀.outNbrs (e v).1, m j := by exact_mod_cast hineqR
  omega

/-- Exact equivalence between `LiteralAllQCH q` and absence of a strict `1/q`-test on all
    `QFree(q)` oriented digraphs (`V47` §1 intro). -/
theorem literalAllQCH_iff_no_strict_test_qfree {q : ℕ} (hq : 2 ≤ q) :
    LiteralAllQCH q ↔
      ∀ (n : ℕ) (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        ∀ w : Fin n → ℝ, ¬PassesStrictTest D.adjMat (1 / (q : ℝ)) w := by
  constructor
  · intro hCH n D hfree w hw
    obtain ⟨M, hM, E, hEfree, hEdeg⟩ :=
      passesStrictTest_imp_literal_counterexample (by omega) hfree hw
    exact hEfree (hCH M hM E hEdeg)
  · intro hno n hn D hdeg
    by_contra hfree
    obtain ⟨hN, hSfree, hlaw, hmargin⟩ := strictify_uniform_margin hq hn D hfree hdeg
    have hNR : (0 : ℝ) < (n * (q + 1) : ℕ) := by exact_mod_cast hN
    exact hno (n * (q + 1)) (strictify hq D) hSfree (fun _ => (1 : ℝ) / (n * (q + 1) : ℕ))
      ⟨hlaw, fun x _ => lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / (n * (q + 1) : ℕ) by positivity])
        (hmargin x)⟩

/-! ### Part 2 — Digraph Homomorphisms, Line Digraph, Maximal-Biclique Right Adjoint `R`,
    Host Tower, & Explicit Window Bound (`V47` §§2, 2.1, Eq. 3) -/

/-- A homomorphism of oriented digraphs preserving directed arcs. -/
@[ext]
structure DigraphHom {n₁ n₂ : ℕ} (D₁ : OrientedDigraph n₁) (D₂ : OrientedDigraph n₂) where
  map : Fin n₁ → Fin n₂
  map_adj : ∀ u v : Fin n₁, D₁.adj u v = true → D₂.adj (map u) (map v) = true

/-- Identity digraph homomorphism. -/
def DigraphHom.id {n : ℕ} (D : OrientedDigraph n) : DigraphHom D D where
  map := _root_.id
  map_adj := fun _ _ h => h

/-- Composition of digraph homomorphisms. -/
def DigraphHom.comp {n₁ n₂ n₃ : ℕ} {D₁ : OrientedDigraph n₁} {D₂ : OrientedDigraph n₂}
    {D₃ : OrientedDigraph n₃} (g : DigraphHom D₂ D₃) (f : DigraphHom D₁ D₂) :
    DigraphHom D₁ D₃ where
  map := g.map ∘ f.map
  map_adj := fun u v h => g.map_adj _ _ (f.map_adj u v h)

/-- Homomorphisms preserve walks of every length. -/
lemma DigraphHom.map_hasWalk {n₁ n₂ : ℕ} {D₁ : OrientedDigraph n₁} {D₂ : OrientedDigraph n₂}
    (f : DigraphHom D₁ D₂) : ∀ {k : ℕ} {u v : Fin n₁}, D₁.hasWalk k u v → D₂.hasWalk k (f.map u) (f.map v)
  | 0, _, _, h => congrArg f.map h
  | _ + 1, _, _, ⟨w, huw, hwv⟩ => ⟨f.map w, f.map_adj _ _ huw, f.map_hasWalk hwv⟩

/-- Homomorphisms reflect `QFree(q)`. -/
lemma DigraphHom.not_hasDirectedCycleLe {n₁ n₂ q : ℕ} {D₁ : OrientedDigraph n₁}
    {D₂ : OrientedDigraph n₂} (f : DigraphHom D₁ D₂) (hfree : ¬D₂.hasDirectedCycleLe q) :
    ¬D₁.hasDirectedCycleLe q :=
  fun ⟨k, h1, h2, v, hv⟩ => hfree ⟨k, h1, h2, f.map v, f.map_hasWalk hv⟩

/-- Pushforward of a strict test along a digraph homomorphism preserves the strict test (`V47` §1). -/
lemma PassesStrictTest.pushforward {n₁ n₂ : ℕ} {D₁ : OrientedDigraph n₁} {D₂ : OrientedDigraph n₂}
    (f : DigraphHom D₁ D₂) {b : ℝ} {w : Fin n₁ → ℝ}
    (hw : PassesStrictTest D₁.adjMat b w) :
    PassesStrictTest D₂.adjMat b (fun y => ∑ x ∈ Finset.univ.filter (fun x => f.map x = y), w x) := by
  let w' : Fin n₂ → ℝ := fun y => ∑ x ∈ Finset.univ.filter (fun x => f.map x = y), w x
  refine ⟨⟨fun y => Finset.sum_nonneg fun x _ => hw.1.1 x, ?_⟩, fun y hy => ?_⟩
  · calc ∑ y : Fin n₂, ∑ x ∈ Finset.univ.filter (fun x => f.map x = y), w x
        = ∑ x : Fin n₁, w x := by
            rw [← Finset.sum_biUnion]
            · convert rfl
              ext x; simp
            · intro y₁ _ y₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro x h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ = 1 := hw.1.2
  · have hex : ∃ x ∈ Finset.univ.filter (fun x => f.map x = y), 0 < w x := by
      by_contra hall; push Not at hall
      have : w' y ≤ 0 := Finset.sum_nonpos hall
      linarith
    obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := hex
    have hfx₀ : f.map x₀ = y := (Finset.mem_filter.mp hx₀_mem).2
    have hstrict := hw.2 x₀ hx₀_pos
    rw [adjMat_mulVec_eq_outNbrs] at hstrict
    rw [adjMat_mulVec_eq_outNbrs]
    have hsum_le : ∑ u ∈ D₁.outNbrs x₀, w u ≤ ∑ z ∈ D₂.outNbrs y, w' z := by
      calc ∑ u ∈ D₁.outNbrs x₀, w u
          ≤ ∑ z ∈ D₂.outNbrs y, ∑ u ∈ (D₁.outNbrs x₀).filter (fun u => f.map u = z), w u := by
              rw [← Finset.sum_biUnion]
              · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hw.1.1 u)
                intro u hu
                refine Finset.mem_biUnion.mpr ⟨f.map u, ?_, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [← hfx₀]; exact f.map_adj x₀ u (Finset.mem_filter.mp hu).2
              · intro z₁ _ z₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro u h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ z ∈ D₂.outNbrs y, w' z :=
            Finset.sum_le_sum fun z _ =>
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
                (fun u _ _ => hw.1.1 u)
    linarith

/-- Outgoing common neighborhood `C(T) = ⋂_{v ∈ T} O_G(v)` (all vertices when `T = ∅`). -/
def outCommon {n : ℕ} (G : OrientedDigraph n) (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∀ v ∈ T, G.adj v u = true

/-- Incoming common neighborhood `⋂_{u ∈ U} I_G(u)` (all vertices when `U = ∅`). -/
def inCommon {n : ℕ} (G : OrientedDigraph n) (U : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ u ∈ U, G.adj v u = true

lemma mem_outCommon {n : ℕ} {G : OrientedDigraph n} {T : Finset (Fin n)} {u : Fin n} :
    u ∈ outCommon G T ↔ ∀ v ∈ T, G.adj v u = true := by
  simp [outCommon]

lemma mem_inCommon {n : ℕ} {G : OrientedDigraph n} {U : Finset (Fin n)} {v : Fin n} :
    v ∈ inCommon G U ↔ ∀ u ∈ U, G.adj v u = true := by
  simp [inCommon]

/-- A maximal complete pair `(T, U)` of `G`: `U = C(T)` and `T = inCommon G U`. -/
def IsMaxCompletePair {n : ℕ} (G : OrientedDigraph n) (p : Finset (Fin n) × Finset (Fin n)) : Prop :=
  p.2 = outCommon G p.1 ∧ p.1 = inCommon G p.2

/-- Every complete pair `(T, U)` (`T × U ⊆ A(G)`) enlarges to a maximal complete pair:
    `T' = inCommon G (outCommon G T)`, `U' = outCommon G T`. -/
lemma enlarge_complete_pair {n : ℕ} (G : OrientedDigraph n) (T U : Finset (Fin n))
    (hcomp : ∀ t ∈ T, ∀ u ∈ U, G.adj t u = true) :
    let T' := inCommon G (outCommon G T)
    let U' := outCommon G T
    T ⊆ T' ∧ U ⊆ U' ∧ IsMaxCompletePair G (T', U') := by
  intro T' U'
  have hTT' : T ⊆ T' := fun t ht => mem_inCommon.mpr fun u hu => mem_outCommon.mp hu t ht
  have hUU' : U ⊆ U' := fun u hu => mem_outCommon.mpr fun t ht => hcomp t ht u hu
  have hUeq : U' = outCommon G T' := by
    ext u; dsimp [U']; rw [mem_outCommon, mem_outCommon]
    constructor
    · intro hu t ht; exact mem_inCommon.mp ht u (mem_outCommon.mpr hu)
    · intro hu t ht; exact hu t (hTT' ht)
  exact ⟨hTT', hUU', hUeq, rfl⟩

/-- Maximal complete pair subtype (finite, decidable). -/
abbrev MaxPairType {n : ℕ} (G : OrientedDigraph n) :=
  { p : Finset (Fin n) × Finset (Fin n) // IsMaxCompletePair G p }

noncomputable def maxPairCard {n : ℕ} (G : OrientedDigraph n) : ℕ :=
  Fintype.card (MaxPairType G)

/-- Maximal-biclique right adjoint digraph `R(G)`: `(T, U) → (T', U') ↔ (U ∩ T').Nonempty` (`V47` §2). -/
noncomputable def bicliqueAdj {n : ℕ} (G : OrientedDigraph n) : OrientedDigraph (maxPairCard G) :=
  let e : Fin (maxPairCard G) ≃ MaxPairType G := (Fintype.equivFin (MaxPairType G)).symm
  { adj := fun i j => decide ((e i).1.2 ∩ (e j).1.1).Nonempty
    irrefl := fun i => by
      simp only [decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxU hxT
      have h2 := (e i).2.1
      have ha : G.adj x x = true := by
        have := mem_outCommon.mp (h2 ▸ hxU) x hxT; exact this
      rw [G.irrefl] at ha; exact Bool.false_ne_true ha
    antisymm := fun i j hij => by
      simp only [decide_eq_true_eq] at hij
      obtain ⟨x, hx⟩ := hij
      simp only [Finset.mem_inter] at hx
      simp only [decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]
      ext y; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hyUj hyTi
      have hxy : G.adj x y = true := mem_outCommon.mp ((e j).2.1 ▸ hyUj) x hx.2
      have hyx : G.adj y x = true := mem_outCommon.mp ((e i).2.1 ▸ hx.1) y hyTi
      rw [G.antisymm x y hxy] at hyx; exact Bool.false_ne_true hyx }

/-- Extraction of the `T` (left) and `U` (right) sets of a vertex of `bicliqueAdj G`. -/
noncomputable def bicliqueLeft {n : ℕ} (G : OrientedDigraph n) (i : Fin (maxPairCard G)) :
    Finset (Fin n) :=
  ((Fintype.equivFin (MaxPairType G)).symm i).1.1

noncomputable def bicliqueRight {n : ℕ} (G : OrientedDigraph n) (i : Fin (maxPairCard G)) :
    Finset (Fin n) :=
  ((Fintype.equivFin (MaxPairType G)).symm i).1.2

lemma bicliqueAdj_adj_iff {n : ℕ} (G : OrientedDigraph n) (i j : Fin (maxPairCard G)) :
    (bicliqueAdj G).adj i j = true ↔ (bicliqueRight G i ∩ bicliqueLeft G j).Nonempty := by
  unfold bicliqueAdj bicliqueLeft bicliqueRight
  exact decide_eq_true_iff

lemma bicliqueAdj_complete {n : ℕ} (G : OrientedDigraph n) (i : Fin (maxPairCard G))
    {t u : Fin n} (ht : t ∈ bicliqueLeft G i) (hu : u ∈ bicliqueRight G i) :
    G.adj t u = true := by
  have hmax := ((Fintype.equivFin (MaxPairType G)).symm i).2.1
  change u ∈ ((Fintype.equivFin (MaxPairType G)).symm i).1.2 at hu
  rw [hmax] at hu
  exact mem_outCommon.mp hu t ht

lemma bicliqueAdj_isMax {n : ℕ} (G : OrientedDigraph n) (i : Fin (maxPairCard G)) :
    IsMaxCompletePair G (bicliqueLeft G i, bicliqueRight G i) :=
  ((Fintype.equivFin (MaxPairType G)).symm i).2

/-- Equivalence creating a vertex of `bicliqueAdj G` from a maximal pair. -/
noncomputable def bicliqueMk {n : ℕ} (G : OrientedDigraph n) (p : MaxPairType G) :
    Fin (maxPairCard G) :=
  Fintype.equivFin (MaxPairType G) p

lemma bicliqueLeft_mk {n : ℕ} (G : OrientedDigraph n) (p : MaxPairType G) :
    bicliqueLeft G (bicliqueMk G p) = p.1.1 := by
  unfold bicliqueLeft bicliqueMk
  rw [Equiv.symm_apply_apply]

lemma bicliqueRight_mk {n : ℕ} (G : OrientedDigraph n) (p : MaxPairType G) :
    bicliqueRight G (bicliqueMk G p) = p.1.2 := by
  unfold bicliqueRight bicliqueMk
  rw [Equiv.symm_apply_apply]

/-- `R` preserves `QFree(q)` for all `q` (`V47` §2). -/
theorem bicliqueAdj_not_hasDirectedCycleLe {n q : ℕ} (G : OrientedDigraph n)
    (hfree : ¬G.hasDirectedCycleLe q) : ¬(bicliqueAdj G).hasDirectedCycleLe q := by
  rintro ⟨k, hk1, hkq, v0, hw⟩
  have hextract : ∀ (t : ℕ) (a b : Fin (maxPairCard G)),
      (bicliqueAdj G).hasWalk t a b →
      ∀ x ∈ bicliqueLeft G a, ∃ y ∈ bicliqueLeft G b, G.hasWalk t x y := by
    intro t; induction t with
    | zero => intro a b h x hx; subst h; exact ⟨x, hx, rfl⟩
    | succ t ih =>
        intro a b ⟨c, hac, hcb⟩ x hx
        obtain ⟨z, hz⟩ := (bicliqueAdj_adj_iff G a c).mp hac
        simp only [Finset.mem_inter] at hz
        have hxz : G.adj x z = true := bicliqueAdj_complete G a hx hz.1
        obtain ⟨y, hy, hzy⟩ := ih c b hcb z hz.2
        exact ⟨y, hy, z, hxz, hzy⟩
  -- For a closed `k`-walk `v0 → c → ... → v0`, pick `x0 ∈ U_{v0} ∩ T_c` and trace around.
  cases k with
  | zero => omega
  | succ k' =>
      rcases hw with ⟨c, hvc, hcv⟩
      obtain ⟨x0, hx0⟩ := (bicliqueAdj_adj_iff G v0 c).mp hvc
      simp only [Finset.mem_inter] at hx0
      obtain ⟨y, hy, hxy⟩ := hextract k' c v0 hcv x0 hx0.2
      have hyx0 : G.adj y x0 = true := bicliqueAdj_complete G v0 hy hx0.1
      exact hfree ⟨k' + 1, hk1, hkq, x0, G.hasWalk_trans hxy ⟨x0, hyx0, rfl⟩⟩

/-- Canonical embedding `G → R(G)` via enlarging `({i}, outNbrs i)` (`V47` §2). -/
noncomputable def hom_to_bicliqueAdj {n : ℕ} (G : OrientedDigraph n) :
    DigraphHom G (bicliqueAdj G) where
  map := fun i =>
    let he := enlarge_complete_pair G {i} (G.outNbrs i)
      (fun t ht u hu => by rw [Finset.mem_singleton.mp ht]; exact (Finset.mem_filter.mp hu).2)
    bicliqueMk G ⟨(inCommon G (outCommon G {i}), outCommon G {i}), he.2.2⟩
  map_adj := fun i j hij => by
    rw [bicliqueAdj_adj_iff, bicliqueRight_mk, bicliqueLeft_mk]
    refine ⟨j, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_outCommon.mpr fun t ht => by rwa [Finset.mem_singleton.mp ht]
    · exact mem_inCommon.mpr fun u hu => mem_outCommon.mp hu j (Finset.mem_singleton_self j)

/-- Arc subtype of `F`. -/
abbrev ArcType {n : ℕ} (F : OrientedDigraph n) :=
  { p : Fin n × Fin n // F.adj p.1 p.2 = true }

noncomputable def arcCard {n : ℕ} (F : OrientedDigraph n) : ℕ :=
  Fintype.card (ArcType F)

/-- Directed line digraph `L(F)`: vertices are arcs of `F`, with `(u, v) → (v, w)` (`V47` §2). -/
noncomputable def lineDigraph {n : ℕ} (F : OrientedDigraph n) : OrientedDigraph (arcCard F) :=
  let e : Fin (arcCard F) ≃ ArcType F := (Fintype.equivFin (ArcType F)).symm
  { adj := fun a b => decide ((e a).1.2 = (e b).1.1)
    irrefl := fun a => by
      simp only [decide_eq_false_iff_not]
      intro h
      have ha := (e a).2
      rw [h, F.irrefl] at ha; exact Bool.false_ne_true ha
    antisymm := fun a b hab => by
      simp only [decide_eq_true_eq] at hab
      simp only [decide_eq_false_iff_not]
      intro hba
      have ha := (e a).2
      have hb := (e b).2
      rw [hab] at ha; rw [hba] at hb
      rw [F.antisymm _ _ ha] at hb; exact Bool.false_ne_true hb }

/-- **Exact adjunction `Eq. (3)` (`V47` §2):** `L(F) → G ↔ F → R(G)`. -/
theorem lineDigraph_hom_iff_bicliqueAdj_hom {n₁ n₂ : ℕ} (F : OrientedDigraph n₁)
    (G : OrientedDigraph n₂) :
    Nonempty (DigraphHom (lineDigraph F) G) ↔ Nonempty (DigraphHom F (bicliqueAdj G)) := by
  let eA : Fin (arcCard F) ≃ ArcType F := (Fintype.equivFin (ArcType F)).symm
  constructor
  · rintro ⟨φ⟩
    let T (v : Fin n₁) : Finset (Fin n₂) :=
      Finset.univ.filter fun x => ∃ a : ArcType F, a.1.2 = v ∧ φ.map (eA.symm a) = x
    let U (v : Fin n₁) : Finset (Fin n₂) :=
      Finset.univ.filter fun y => ∃ b : ArcType F, b.1.1 = v ∧ φ.map (eA.symm b) = y
    have hcomp : ∀ v : Fin n₁, ∀ t ∈ T v, ∀ u ∈ U v, G.adj t u = true := by
      intro v t ht u hu
      obtain ⟨a, ha_end, ha_map⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨b, hb_start, hb_map⟩ := (Finset.mem_filter.mp hu).2
      have hadj : (lineDigraph F).adj (eA.symm a) (eA.symm b) = true := by
        unfold lineDigraph; simp only [decide_eq_true_eq]
        change ((eA (eA.symm a)).1.2) = ((eA (eA.symm b)).1.1)
        rw [eA.apply_symm_apply, eA.apply_symm_apply]
        exact ha_end.trans hb_start.symm
      have hg := φ.map_adj _ _ hadj
      rwa [ha_map, hb_map] at hg
    refine ⟨{
      map := fun v =>
        bicliqueMk G ⟨(inCommon G (outCommon G (T v)), outCommon G (T v)),
          (enlarge_complete_pair G (T v) (U v) (hcomp v)).2.2⟩
      map_adj := fun u v huv => by
        rw [bicliqueAdj_adj_iff, bicliqueRight_mk, bicliqueLeft_mk]
        let a : ArcType F := ⟨(u, v), huv⟩
        refine ⟨φ.map (eA.symm a), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact (enlarge_complete_pair G (T u) (U u) (hcomp u)).2.1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩)
        · exact (enlarge_complete_pair G (T v) (U v) (hcomp v)).1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩)
    }⟩
  · rintro ⟨ψ⟩
    have hpick : ∀ a : Fin (arcCard F),
        ∃ c : Fin n₂, c ∈ bicliqueRight G (ψ.map (eA a).1.1) ∩ bicliqueLeft G (ψ.map (eA a).1.2) :=
      fun a => (bicliqueAdj_adj_iff G _ _).mp (ψ.map_adj _ _ (eA a).2)
    choose c hc using hpick
    refine ⟨{
      map := c
      map_adj := fun a b hab => by
        simp only [lineDigraph, decide_eq_true_eq] at hab
        have h1 : c a ∈ bicliqueLeft G (ψ.map (eA a).1.2) := (Finset.mem_inter.mp (hc a)).2
        have h2 : c b ∈ bicliqueRight G (ψ.map (eA b).1.1) := (Finset.mem_inter.mp (hc b)).1
        rw [hab] at h1
        exact bicliqueAdj_complete G (ψ.map (eA b).1.1) h1 h2
    }⟩

/-- Base host `G_0 = C_{2q+1}^{1,2}` on `Fin (2 * q + 1)` (`V47` §2). -/
def baseHost (q : ℕ) (hq : 2 ≤ q) : OrientedDigraph (2 * q + 1) where
  adj := fun i j =>
    let d := (j.val + (2 * q + 1) - i.val) % (2 * q + 1)
    decide (d = 1 ∨ d = 2)
  irrefl := fun i => by
    simp only [decide_eq_false_iff_not]
    rw [show i.val + (2 * q + 1) - i.val = 2 * q + 1 by omega, Nat.mod_self]; omega
  antisymm := fun i j hij => by
    simp only [decide_eq_true_eq] at hij
    simp only [decide_eq_false_iff_not]
    have hi := i.isLt; have hj := j.isLt
    have hne : i.val ≠ j.val := by
      intro h; rw [h, show j.val + (2 * q + 1) - j.val = 2 * q + 1 by omega, Nat.mod_self] at hij
      omega
    have hsum : (j.val + (2 * q + 1) - i.val) % (2 * q + 1) +
        (i.val + (2 * q + 1) - j.val) % (2 * q + 1) = 2 * q + 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [show j.val + (2 * q + 1) - i.val = (j.val - i.val) + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show i.val + (2 * q + 1) - j.val = (i.val - j.val) + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    omega

private lemma baseHost_walk_mod {q : ℕ} (hq : 2 ≤ q) :
    ∀ (k : ℕ) (i j : Fin (2 * q + 1)), (baseHost q hq).hasWalk k i j →
      ∃ s : ℕ, k ≤ s ∧ s ≤ 2 * k ∧ j.val = (i.val + s) % (2 * q + 1)
  | 0, i, j, h => by
      change i = j at h; subst h
      exact ⟨0, le_rfl, le_rfl, by rw [add_zero, Nat.mod_eq_of_lt i.isLt]⟩
  | k + 1, i, j, ⟨w, hiw, hwj⟩ => by
      simp only [baseHost, decide_eq_true_eq] at hiw
      let d := (w.val + (2 * q + 1) - i.val) % (2 * q + 1)
      have hd : d = 1 ∨ d = 2 := hiw
      have hw_eq : w.val = (i.val + d) % (2 * q + 1) := by
        have hi := i.isLt; have hw := w.isLt
        by_cases hle : i.val ≤ w.val
        · have hd_eq : d = w.val - i.val := by
            dsimp [d]
            rw [show w.val + (2 * q + 1) - i.val = (w.val - i.val) + (2 * q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd_eq, show i.val + (w.val - i.val) = w.val by omega, Nat.mod_eq_of_lt hw]
        · have hd_eq : d = w.val + (2 * q + 1) - i.val := by
            dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd_eq, show i.val + (w.val + (2 * q + 1) - i.val) = w.val + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hw]
      obtain ⟨s, hs1, hs2, hj_eq⟩ := baseHost_walk_mod hq k w j hwj
      refine ⟨d + s, by omega, by omega, ?_⟩
      rw [hj_eq, hw_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- `G_0 = C_{2q+1}^{1,2}` is `QFree(q)` for all `q ≥ 2` (`V47` §2). -/
theorem baseHost_not_hasDirectedCycleLe {q : ℕ} (hq : 2 ≤ q) :
    ¬(baseHost q hq).hasDirectedCycleLe q := by
  rintro ⟨k, hk1, hkq, i, hi⟩
  obtain ⟨s, hs1, hs2, hmod⟩ := baseHost_walk_mod hq k i i hi
  have hiLt := i.isLt
  have hsLt : s < 2 * q + 1 := by omega
  by_cases h : i.val + s < 2 * q + 1
  · rw [Nat.mod_eq_of_lt h] at hmod; omega
  · rw [show i.val + s = (i.val + s - (2 * q + 1)) + (2 * q + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
    omega

/-- Universal all-`q` recursive host tower `G_0 = C_{2q+1}^{1,2}`, `G_{k+1} = R(G_k)` (`V47` §2). -/
noncomputable def hostTowerSigma (q : ℕ) (hq : 2 ≤ q) : ℕ → Σ m : ℕ, OrientedDigraph m
  | 0 => ⟨2 * q + 1, baseHost q hq⟩
  | k + 1 => ⟨maxPairCard (hostTowerSigma q hq k).2, bicliqueAdj (hostTowerSigma q hq k).2⟩

noncomputable def hostTowerCard (q : ℕ) (hq : 2 ≤ q) (k : ℕ) : ℕ :=
  (hostTowerSigma q hq k).1

noncomputable def hostTower (q : ℕ) (hq : 2 ≤ q) (k : ℕ) : OrientedDigraph (hostTowerCard q hq k) :=
  (hostTowerSigma q hq k).2

/-- Every depth `k` of the recursive host tower is `QFree(q)` (`V47` §2). -/
theorem hostTower_not_hasDirectedCycleLe (q : ℕ) (hq : 2 ≤ q) :
    ∀ k : ℕ, ¬(hostTower q hq k).hasDirectedCycleLe q
  | 0 => baseHost_not_hasDirectedCycleLe hq
  | k + 1 => bicliqueAdj_not_hasDirectedCycleLe _ (hostTower_not_hasDirectedCycleLe q hq k)

/-- Step embedding `G_k → G_{k+1}`. -/
noncomputable def hostTower_hom_succ (q : ℕ) (hq : 2 ≤ q) (k : ℕ) :
    DigraphHom (hostTower q hq k) (hostTower q hq (k + 1)) :=
  hom_to_bicliqueAdj (hostTower q hq k)

/-- Monotone embedding `G_{k₁} → G_{k₂}` for `k₁ ≤ k₂`. -/
noncomputable def hostTower_hom_le (q : ℕ) (hq : 2 ≤ q) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → DigraphHom (hostTower q hq k₁) (hostTower q hq k₂)
  | _, 0, h => by
      have : _ = 0 := Nat.eq_zero_of_le_zero h
      subst this; exact DigraphHom.id _
  | k₁, k₂ + 1, h =>
      if heq : k₁ = k₂ + 1 then heq ▸ DigraphHom.id _
      else (hostTower_hom_succ q hq k₂).comp (hostTower_hom_le q hq (by omega))

/-! ### §2.1 Explicit Window Bound: `F → G_{2(N+3)q}` -/

/-- A directed `k`-walk in `F` (length `k`, `k + 1` vertices). -/
structure WalkK {n : ℕ} (F : OrientedDigraph n) (k : ℕ) where
  vert : Fin (k + 1) → Fin n
  step : ∀ i : Fin k, F.adj (vert i.castSucc) (vert i.succ) = true

/-- Finite equivalence between `WalkK F k` and a decidable subtype. -/
noncomputable def walkKCard {n : ℕ} (F : OrientedDigraph n) (k : ℕ) : ℕ :=
  Fintype.card { f : Fin (k + 1) → Fin n // ∀ i : Fin k, F.adj (f i.castSucc) (f i.succ) = true }

/-- Iterated line digraph `L^k(F)` on `k`-walks (`k ≥ 1`), with shift arrows. -/
noncomputable def iterLineDigraph {n : ℕ} (F : OrientedDigraph n) (k : ℕ) (hk : 1 ≤ k) :
    OrientedDigraph (walkKCard F k) :=
  let e : Fin (walkKCard F k) ≃
      { f : Fin (k + 1) → Fin n // ∀ i : Fin k, F.adj (f i.castSucc) (f i.succ) = true } :=
    (Fintype.equivFin _).symm
  { adj := fun a b => decide (∀ i : Fin k, (e a).1 i.succ = (e b).1 i.castSucc)
    irrefl := fun a => by
      simp only [decide_eq_false_iff_not]
      intro h
      have h0 := h ⟨0, hk⟩
      have hs := (e a).2 ⟨0, hk⟩
      rw [← h0, F.irrefl] at hs; exact Bool.false_ne_true hs
    antisymm := fun a b hab => by
      simp only [decide_eq_true_eq] at hab
      simp only [decide_eq_false_iff_not]
      intro hba
      have h1 := hab ⟨0, hk⟩
      have h2 := hba ⟨0, hk⟩
      have hs1 := (e a).2 ⟨0, hk⟩
      have hs2 := (e b).2 ⟨0, hk⟩
      rw [h1] at hs1; rw [h2] at hs2
      rw [F.antisymm _ _ hs1] at hs2; exact Bool.false_ne_true hs2 }

/-- Iterated adjunction: for any `k ≥ 1`, `L^k(F) → G` implies `F → R^k(G)`!
    More cleanly, we state it for `k` steps of `R` starting from any `G` via `iterLineDigraph_succ`. -/
private noncomputable def iterBicliqueSigma {m : ℕ} (G : OrientedDigraph m) :
    ℕ → Σ s : ℕ, OrientedDigraph s
  | 0 => ⟨m, G⟩
  | k + 1 => ⟨maxPairCard (iterBicliqueSigma G k).2, bicliqueAdj (iterBicliqueSigma G k).2⟩

private lemma iterBicliqueSigma_baseHost (q : ℕ) (hq : 2 ≤ q) :
    ∀ k : ℕ, iterBicliqueSigma (baseHost q hq) k = hostTowerSigma q hq k
  | 0 => rfl
  | k + 1 => by
      change (⟨maxPairCard (iterBicliqueSigma (baseHost q hq) k).2,
        bicliqueAdj (iterBicliqueSigma (baseHost q hq) k).2⟩ : Σ s, OrientedDigraph s) =
        ⟨maxPairCard (hostTowerSigma q hq k).2, bicliqueAdj (hostTowerSigma q hq k).2⟩
      rw [iterBicliqueSigma_baseHost q hq k]

private lemma lineDigraph_hom_iterLine_succ {n : ℕ} (F : OrientedDigraph n) (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (DigraphHom (lineDigraph (iterLineDigraph F k hk)) (iterLineDigraph F (k + 1) (by omega))) := by
  let e1 : Fin (walkKCard F k) ≃
      { f : Fin (k + 1) → Fin n // ∀ i : Fin k, F.adj (f i.castSucc) (f i.succ) = true } :=
    (Fintype.equivFin _).symm
  let e2 : Fin (walkKCard F (k + 1)) ≃
      { f : Fin (k + 2) → Fin n // ∀ i : Fin (k + 1), F.adj (f i.castSucc) (f i.succ) = true } :=
    (Fintype.equivFin _).symm
  let eA : Fin (arcCard (iterLineDigraph F k hk)) ≃ ArcType (iterLineDigraph F k hk) :=
    (Fintype.equivFin _).symm
  let mkWalk (a : ArcType (iterLineDigraph F k hk)) :
      { f : Fin (k + 2) → Fin n // ∀ i : Fin (k + 1), F.adj (f i.castSucc) (f i.succ) = true } :=
    ⟨fun i => if h : i.val < k + 1 then (e1 a.1.1).1 ⟨i.val, h⟩
              else (e1 a.1.2).1 ⟨k, by omega⟩,
     fun i => by
       have hsh : ∀ j : Fin k, (e1 a.1.1).1 j.succ = (e1 a.1.2).1 j.castSucc := by
         have := a.2; unfold iterLineDigraph at this; exact decide_eq_true_iff.mp this
       by_cases h : i.val + 1 < k + 1
       · simp only [Fin.val_castSucc, Fin.val_succ, show i.val < k + 1 by omega, h, ↓reduceDIte]
         exact (e1 a.1.1).2 ⟨i.val, by omega⟩
       · have hik : i.val = k := by omega
         simp only [Fin.val_castSucc, Fin.val_succ, hik, show k < k + 1 by omega,
           show ¬(k + 1 < k + 1) by omega, ↓reduceDIte]
         have hk1 : k - 1 < k := by omega
         have hl : (e1 a.1.1).1 ⟨k, by omega⟩ = (e1 a.1.2).1 ⟨k - 1, by omega⟩ := by
           have := hsh ⟨k - 1, hk1⟩
           have hfs : (⟨k - 1, hk1⟩ : Fin k).succ = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
           have hfc : (⟨k - 1, hk1⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := rfl
           rwa [hfs, hfc] at this
         rw [hl]
         have hstep := (e1 a.1.2).2 ⟨k - 1, hk1⟩
         have hfs : (⟨k - 1, hk1⟩ : Fin k).succ = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
         have hfc : (⟨k - 1, hk1⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := rfl
         rwa [hfs, hfc] at hstep⟩
  refine ⟨{
    map := fun p => e2.symm (mkWalk (eA p))
    map_adj := fun p₁ p₂ hp => by
      unfold lineDigraph at hp; have hp' := decide_eq_true_iff.mp hp
      unfold iterLineDigraph; rw [decide_eq_true_iff]
      intro i
      change (e2 (e2.symm (mkWalk (eA p₁)))).1 i.succ = (e2 (e2.symm (mkWalk (eA p₂)))).1 i.castSucc
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hsh1 : ∀ j : Fin k, (e1 (eA p₁).1.1).1 j.succ = (e1 (eA p₁).1.2).1 j.castSucc := by
        have := (eA p₁).2; unfold iterLineDigraph at this; exact decide_eq_true_iff.mp this
      dsimp [mkWalk]
      by_cases h1 : i.val + 1 < k + 1
      · simp only [h1, show i.val < k + 1 by omega, ↓reduceDIte]
        have := hsh1 ⟨i.val, by omega⟩
        change (e1 (eA p₁).1.1).1 ⟨i.val + 1, h1⟩ = (e1 (eA p₁).1.2).1 ⟨i.val, by omega⟩ at this
        rwa [hp'] at this
      · have hik : i.val = k := by omega
        simp only [hik, show ¬(k + 1 < k + 1) by omega,
          show k < k + 1 by omega, ↓reduceDIte]
        rw [show (e1 (eA p₁).1.2).1 ⟨k, by omega⟩ = (e1 (eA p₂).1.1).1 ⟨k, by omega⟩ from
          congrArg (fun z => (e1 z).1 ⟨k, by omega⟩) hp']
        exact congrArg (e1 (eA p₂).1.1).1 (Fin.ext hik.symm)
  }⟩

private lemma hom_iterLine_imp_hom_biclique {n m : ℕ} (F : OrientedDigraph n) (G : OrientedDigraph m) :
    ∀ (k : ℕ) (hk : 1 ≤ k),
      Nonempty (DigraphHom (iterLineDigraph F k hk) G) →
      Nonempty (DigraphHom F (iterBicliqueSigma G k).2)
  | 0, hk, _ => by omega
  | 1, _, ⟨φ⟩ => by
      let e1 : Fin (walkKCard F 1) ≃
          { f : Fin 2 → Fin n // ∀ i : Fin 1, F.adj (f i.castSucc) (f i.succ) = true } :=
        (Fintype.equivFin _).symm
      let eA : Fin (arcCard F) ≃ ArcType F := (Fintype.equivFin _).symm
      have hL : Nonempty (DigraphHom (lineDigraph F) G) := ⟨{
        map := fun a => φ.map (e1.symm ⟨fun i => if i.val = 0 then (eA a).1.1 else (eA a).1.2,
          fun i => by have := (eA a).2; fin_cases i; simpa⟩)
        map_adj := fun a b hab => by
          unfold lineDigraph at hab; have hab' := decide_eq_true_iff.mp hab
          apply φ.map_adj
          unfold iterLineDigraph; rw [decide_eq_true_iff]
          intro i; fin_cases i
          change (e1 (e1.symm _)).1 1 = (e1 (e1.symm _)).1 0
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hab'
      }⟩
      exact (lineDigraph_hom_iff_bicliqueAdj_hom F G).mp hL
  | k + 2, _, ⟨φ⟩ => by
      obtain ⟨ι⟩ := lineDigraph_hom_iterLine_succ F (k + 1) (by omega)
      have h1 : Nonempty (DigraphHom (iterLineDigraph F (k + 1) (by omega)) (bicliqueAdj G)) :=
        (lineDigraph_hom_iff_bicliqueAdj_hom _ G).mp ⟨φ.comp ι⟩
      have h2 : Nonempty (DigraphHom F (iterBicliqueSigma (bicliqueAdj G) (k + 1)).2) :=
        hom_iterLine_imp_hom_biclique F (bicliqueAdj G) (k + 1) (by omega) h1
      have hshift : ∀ t : ℕ, iterBicliqueSigma (bicliqueAdj G) t = iterBicliqueSigma G (t + 1) := by
        intro t; induction t with
        | zero => rfl
        | succ t ih =>
            change (⟨maxPairCard (iterBicliqueSigma (bicliqueAdj G) t).2,
              bicliqueAdj (iterBicliqueSigma (bicliqueAdj G) t).2⟩ : Σ s, OrientedDigraph s) =
              ⟨maxPairCard (iterBicliqueSigma G (t + 1)).2,
              bicliqueAdj (iterBicliqueSigma G (t + 1)).2⟩
            rw [ih]
      rwa [hshift (k + 1)] at h2

/-- Greedy marker scan on a walk `w : Fin (L + 1) → Fin N` after processing labels `0, ..., i - 1`
    (`V47` §2.1): mark every position of label `c` at index distance `> q` from all earlier marks. -/
private noncomputable def greedyMark {N : ℕ} (q : ℕ) {L : ℕ} (w : Fin (L + 1) → Fin N) :
    ℕ → Fin (L + 1) → Bool
  | 0, _ => false
  | i + 1, t =>
      let prev := greedyMark q w i
      prev t || decide ((w t).val = i ∧
        ∀ s : Fin (L + 1), t.val ≤ s.val + q → s.val ≤ t.val + q → prev s = false)

private lemma greedyMark_mono {N q L : ℕ} (w : Fin (L + 1) → Fin N) :
    ∀ {i j : ℕ}, i ≤ j → ∀ t : Fin (L + 1), greedyMark q w i t = true → greedyMark q w j t = true := by
  intro i j hij
  induction hij with
  | refl => intro t h; exact h
  | @step m _ ih =>
      intro t h
      simp only [greedyMark, Bool.or_eq_true]
      exact Or.inl (ih t h)

/-- Radius-`i*q` locality of `greedyMark` (`V47` §2.1). -/
private lemma greedyMark_local {N q L₁ L₂ : ℕ} (w₁ : Fin (L₁ + 1) → Fin N)
    (w₂ : Fin (L₂ + 1) → Fin N) (off₁ off₂ : ℕ) :
    ∀ (i : ℕ) (t : ℕ),
      (ht_lo : i * q ≤ t) →
      (ht_hi₁ : t + i * q ≤ L₁ - off₁) →
      (hoff₁ : off₁ ≤ L₁) →
      (ht_hi₂ : t + i * q ≤ L₂ - off₂) →
      (hoff₂ : off₂ ≤ L₂) →
      (∀ d : ℕ, (hd : d ≤ 2 * i * q) →
        w₁ ⟨off₁ + (t - i * q) + d, by
          have h2iq : 2 * i * q = i * q + i * q := by ring
          omega⟩ =
        w₂ ⟨off₂ + (t - i * q) + d, by
          have h2iq : 2 * i * q = i * q + i * q := by ring
          omega⟩) →
      ∀ (h1 : off₁ + t < L₁ + 1) (h2 : off₂ + t < L₂ + 1),
        greedyMark q w₁ i ⟨off₁ + t, h1⟩ = greedyMark q w₂ i ⟨off₂ + t, h2⟩ := by
  intro i
  induction i with
  | zero => intro _ _ _ _ _ _ _ _ _; rfl
  | succ i ih =>
      intro t ht_lo ht_hi₁ hoff₁ ht_hi₂ hoff₂ hagree h1 h2
      have hmul : (i + 1) * q = i * q + q := by ring
      have h2iq : 2 * i * q = i * q + i * q := by ring
      have h2mul : 2 * (i + 1) * q = 2 * i * q + q + q := by ring
      have hprev : greedyMark q w₁ i ⟨off₁ + t, h1⟩ = greedyMark q w₂ i ⟨off₂ + t, h2⟩ := by
        apply ih t (by omega) (by omega) hoff₁ (by omega) hoff₂
        intro d hd
        have h := hagree (q + d) (by omega)
        have hidx1 : (⟨off₁ + (t - (i + 1) * q) + (q + d), by omega⟩ : Fin (L₁ + 1)) =
            ⟨off₁ + (t - i * q) + d, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨off₂ + (t - (i + 1) * q) + (q + d), by omega⟩ : Fin (L₂ + 1)) =
            ⟨off₂ + (t - i * q) + d, by omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [hidx1, hidx2] at h
      have hwt : w₁ ⟨off₁ + t, h1⟩ = w₂ ⟨off₂ + t, h2⟩ := by
        have h := hagree ((i + 1) * q) (by omega)
        have hidx1 : (⟨off₁ + (t - (i + 1) * q) + (i + 1) * q, by omega⟩ : Fin (L₁ + 1)) =
            ⟨off₁ + t, h1⟩ := Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨off₂ + (t - (i + 1) * q) + (i + 1) * q, by omega⟩ : Fin (L₂ + 1)) =
            ⟨off₂ + t, h2⟩ := Fin.ext (by dsimp only; omega)
        rwa [hidx1, hidx2] at h
      have hall_iff :
          (∀ s₁ : Fin (L₁ + 1), off₁ + t ≤ s₁.val + q → s₁.val ≤ off₁ + t + q →
            greedyMark q w₁ i s₁ = false) ↔
          (∀ s₂ : Fin (L₂ + 1), off₂ + t ≤ s₂.val + q → s₂.val ≤ off₂ + t + q →
            greedyMark q w₂ i s₂ = false) := by
        constructor
        · intro h s₂ hs₂a hs₂b
          let t' : ℕ := s₂.val - off₂
          have ht'_eq : off₂ + t' = s₂.val := by dsimp [t']; omega
          have hs₁_lt : off₁ + t' < L₁ + 1 := by omega
          have hs₂_lt : off₂ + t' < L₂ + 1 := by omega
          have hloc : greedyMark q w₁ i ⟨off₁ + t', hs₁_lt⟩ = greedyMark q w₂ i s₂ := by
            have h' := ih t' (by omega) (by omega) hoff₁ (by omega) hoff₂ (by
              intro d hd
              have ha := hagree (t' + q - t + d) (by omega)
              have hidx1 : (⟨off₁ + (t - (i + 1) * q) + (t' + q - t + d), by omega⟩ : Fin (L₁ + 1)) =
                  ⟨off₁ + (t' - i * q) + d, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hidx2 : (⟨off₂ + (t - (i + 1) * q) + (t' + q - t + d), by omega⟩ : Fin (L₂ + 1)) =
                  ⟨off₂ + (t' - i * q) + d, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [hidx1, hidx2] at ha) hs₁_lt hs₂_lt
            have hs2_eq : (⟨off₂ + t', hs₂_lt⟩ : Fin (L₂ + 1)) = s₂ := Fin.ext ht'_eq
            rwa [hs2_eq] at h'
          rw [← hloc]; exact h ⟨off₁ + t', hs₁_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
        · intro h s₁ hs₁a hs₁b
          let t' : ℕ := s₁.val - off₁
          have ht'_eq : off₁ + t' = s₁.val := by dsimp [t']; omega
          have hs₁_lt : off₁ + t' < L₁ + 1 := by omega
          have hs₂_lt : off₂ + t' < L₂ + 1 := by omega
          have hloc : greedyMark q w₁ i s₁ = greedyMark q w₂ i ⟨off₂ + t', hs₂_lt⟩ := by
            have h' := ih t' (by omega) (by omega) hoff₁ (by omega) hoff₂ (by
              intro d hd
              have ha := hagree (t' + q - t + d) (by omega)
              have hidx1 : (⟨off₁ + (t - (i + 1) * q) + (t' + q - t + d), by omega⟩ : Fin (L₁ + 1)) =
                  ⟨off₁ + (t' - i * q) + d, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hidx2 : (⟨off₂ + (t - (i + 1) * q) + (t' + q - t + d), by omega⟩ : Fin (L₂ + 1)) =
                  ⟨off₂ + (t' - i * q) + d, by omega⟩ := Fin.ext (by dsimp only; omega)
              rwa [hidx1, hidx2] at ha) hs₁_lt hs₂_lt
            have hs1_eq : (⟨off₁ + t', hs₁_lt⟩ : Fin (L₁ + 1)) = s₁ := Fin.ext ht'_eq
            rwa [hs1_eq] at h'
          rw [hloc]; exact h ⟨off₂ + t', hs₂_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
      simp only [greedyMark, hprev, hwt, decide_eq_decide.mpr (and_congr_right fun _ => hall_iff)]

private lemma greedyMark_props {N q L : ℕ} {F : OrientedDigraph N}
    (hfree : ¬F.hasDirectedCycleLe q) (w : Fin (L + 1) → Fin N)
    (hstep : ∀ i : Fin L, F.adj (w i.castSucc) (w i.succ) = true) :
    let mk := greedyMark q w N
    (∀ s t : Fin (L + 1), s.val < t.val → mk s = true → mk t = true → q + 1 ≤ t.val - s.val) ∧
    (∀ t : Fin (L + 1), ∃ s : Fin (L + 1), mk s = true ∧ t.val ≤ s.val + q ∧ s.val ≤ t.val + q) := by
  intro mk
  have hno_eq : ∀ s t : Fin (L + 1), s.val < t.val → t.val - s.val ≤ q → w s ≠ w t := by
    intro s t hlt hd heq
    have hwalk : ∀ (d : ℕ) (a : ℕ) (ha : a + d < L + 1),
        F.hasWalk d (w ⟨a, by omega⟩) (w ⟨a + d, ha⟩) := by
      intro d; induction d with
      | zero => intro a _; exact rfl
      | succ d ih =>
          intro a ha
          refine ⟨w ⟨a + 1, by omega⟩, ?_, ?_⟩
          · have hs := hstep ⟨a, by omega⟩
            have h1 : (⟨a, by omega⟩ : Fin L).castSucc = ⟨a, by omega⟩ := rfl
            have h2 : (⟨a, by omega⟩ : Fin L).succ = ⟨a + 1, by omega⟩ := rfl
            rwa [h1, h2] at hs
          · have := ih (a + 1) (by omega)
            have hf : (⟨a + 1 + d, by omega⟩ : Fin (L + 1)) = ⟨a + (d + 1), ha⟩ := Fin.ext (by dsimp only; omega)
            rwa [hf] at this
    have hw := hwalk (t.val - s.val) s.val (by omega)
    have hteq : (⟨s.val + (t.val - s.val), by omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp only; omega)
    rw [hteq, ← heq] at hw
    exact hfree ⟨t.val - s.val, by omega, hd, w s, hw⟩
  have hsep : ∀ (i : ℕ) (s t : Fin (L + 1)), s.val < t.val →
      greedyMark q w i s = true → greedyMark q w i t = true → q + 1 ≤ t.val - s.val := by
    intro i; induction i with
    | zero => intro _ _ _ h; cases h
    | succ i ih =>
        intro s t hlt hs ht
        simp only [greedyMark, Bool.or_eq_true, decide_eq_true_eq] at hs ht
        rcases hs with hs | ⟨hws, hns⟩ <;> rcases ht with ht | ⟨hwt, hnt⟩
        · exact ih s t hlt hs ht
        · by_contra hle; push Not at hle
          have := hnt s (by omega) (by omega)
          rw [hs] at this; cases this
        · by_contra hle; push Not at hle
          have := hns t (by omega) (by omega)
          rw [ht] at this; cases this
        · by_contra hle; push Not at hle
          exact hno_eq s t hlt (by omega) (Fin.ext (hws.trans hwt.symm))
  have hcov : ∀ t : Fin (L + 1), ∃ s : Fin (L + 1), mk s = true ∧
      t.val ≤ s.val + q ∧ s.val ≤ t.val + q := by
    intro t
    by_contra hnone; push Not at hnone
    let c := (w t).val
    have hc_lt : c < N := (w t).isLt
    have hnone_c : ∀ s : Fin (L + 1), t.val ≤ s.val + q → s.val ≤ t.val + q →
        greedyMark q w c s = false := by
      intro s h1 h2
      by_contra hne
      have ht : greedyMark q w c s = true := Bool.eq_true_of_not_eq_false hne
      have hmk := greedyMark_mono w (Nat.le_of_lt hc_lt) s ht
      exact absurd h2 (not_le_of_gt (hnone s hmk h1))
    have hmark : greedyMark q w (c + 1) t = true := by
      simp only [greedyMark, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨rfl, hnone_c⟩
    have hmk := greedyMark_mono w hc_lt t hmark
    exact absurd (by omega : t.val ≤ t.val + q) (not_le_of_gt (hnone t hmk (by omega)))
  exact ⟨hsep N, hcov⟩

/-- Color assignment from a mark function `mk` on a walk of length `L`, reading the gap
    bracketing position `p` into `Fin (2 * q + 1)` (`V47` §2.1). -/
private def gapColor {q L : ℕ} (hq : 2 ≤ q) (mk : Fin (L + 1) → Bool) (p : ℕ)
    (hlo : ∃ s : Fin (L + 1), mk s = true ∧ s.val ≤ p)
    (hhi : ∃ t : Fin (L + 1), mk t = true ∧ p < t.val) : Fin (2 * q + 1) :=
  let lefts := Finset.univ.filter fun s : Fin (L + 1) => mk s = true ∧ s.val ≤ p
  let rights := Finset.univ.filter fun t : Fin (L + 1) => mk t = true ∧ p < t.val
  let m₁ := (lefts.sup fun s => s.val)
  let m₂ := (rights.inf' (by
    obtain ⟨t, ht1, ht2⟩ := hhi
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, ht2⟩⟩) fun t => t.val)
  let g := m₂ - m₁
  let d := p - m₁
  let a := 2 * q + 1 - g
  ⟨(if d ≤ a then 2 * d else a + d) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩

/-- **Explicit Window Bound (`V47` §2.1):**
    Every `N`-vertex `QFree(q)` oriented digraph (`q ≥ 2`) maps homomorphically into
    `G_{2(N+3)q}` of the recursive host tower! -/
theorem qfree_hom_hostTower_explicit {N q : ℕ} (hq : 2 ≤ q) (F : OrientedDigraph N)
    (hfree : ¬F.hasDirectedCycleLe q) :
    Nonempty (DigraphHom F (hostTower q hq (2 * (N + 3) * q))) := by
  let r : ℕ := (N + 3) * q
  let K : ℕ := 2 * r
  have hK_pos : 1 ≤ K := by dsimp [K, r]; nlinarith
  have hK_eq : K = 2 * (N + 3) * q := by dsimp [K, r]; ring
  suffices hL : Nonempty (DigraphHom (iterLineDigraph F K hK_pos) (baseHost q hq)) by
    have h1 := hom_iterLine_imp_hom_biclique F (baseHost q hq) K hK_pos hL
    have hs : iterBicliqueSigma (baseHost q hq) K = hostTowerSigma q hq (2 * (N + 3) * q) := by
      rw [← hK_eq]; exact iterBicliqueSigma_baseHost q hq K
    change Nonempty (DigraphHom F (hostTowerSigma q hq (2 * (N + 3) * q)).2)
    rw [← hs]; exact h1
  let eW : Fin (walkKCard F K) ≃
      { f : Fin (K + 1) → Fin N // ∀ i : Fin K, F.adj (f i.castSucc) (f i.succ) = true } :=
    (Fintype.equivFin _).symm
  have hbracket : ∀ (L : ℕ) (w : Fin (L + 1) → Fin N)
      (hstep : ∀ i : Fin L, F.adj (w i.castSucc) (w i.succ) = true) (p : ℕ)
      (hp1 : q ≤ p) (hp2 : p + q + 1 ≤ L),
      (∃ s : Fin (L + 1), greedyMark q w N s = true ∧ s.val ≤ p ∧ p - s.val ≤ 2 * q) ∧
      (∃ t : Fin (L + 1), greedyMark q w N t = true ∧ p < t.val ∧ t.val - p ≤ 2 * q + 1) := by
    intro L w hstep p hp1 hp2
    have ⟨_, hcov⟩ := greedyMark_props hfree w hstep
    obtain ⟨s, hs_mk, hs1, hs2⟩ := hcov ⟨p - q, by omega⟩
    obtain ⟨t, ht_mk, ht1, ht2⟩ := hcov ⟨p + q + 1, by omega⟩
    exact ⟨⟨s, hs_mk, by dsimp only at hs1 hs2 ⊢; omega, by dsimp only at hs1 hs2 ⊢; omega⟩,
      ⟨t, ht_mk, by dsimp only at ht1 ht2 ⊢; omega, by dsimp only at ht1 ht2 ⊢; omega⟩⟩
  let colOf (w : Fin (walkKCard F K)) : Fin (2 * q + 1) :=
    let b := hbracket K (eW w).1 (eW w).2 r (by dsimp [r]; nlinarith) (by dsimp [K, r]; nlinarith)
    gapColor hq (greedyMark q (eW w).1 N) r
      (let ⟨s, h1, h2, _⟩ := b.1; ⟨s, h1, h2⟩)
      (let ⟨t, h1, h2, _⟩ := b.2; ⟨t, h1, h2⟩)
  refine ⟨{
    map := colOf
    map_adj := fun w₁ w₂ hw => by
      unfold iterLineDigraph at hw; have hw' := decide_eq_true_iff.mp hw
      change ∀ i : Fin K, (eW w₁).1 i.succ = (eW w₂).1 i.castSucc at hw'
      -- Form the union `(K + 1)`-walk `u` matching `w₁` on `0..K` and `w₂` on `1..K+1`.
      let u : Fin (K + 2) → Fin N := fun i =>
        if h : i.val < K + 1 then (eW w₁).1 ⟨i.val, h⟩ else (eW w₂).1 ⟨K, by omega⟩
      have hu_step : ∀ i : Fin (K + 1), F.adj (u i.castSucc) (u i.succ) = true := by
        intro i
        by_cases h : i.val + 1 < K + 1
        · dsimp [u]
          simp only [show i.val < K + 1 by omega, h, ↓reduceDIte]
          exact (eW w₁).2 ⟨i.val, by omega⟩
        · have hik : i.val = K := by omega
          dsimp [u]
          simp only [hik, show K < K + 1 by omega,
            show ¬(K + 1 < K + 1) by omega, ↓reduceDIte]
          have hlast := hw' ⟨K - 1, by omega⟩
          have hl : (eW w₁).1 ⟨K, by omega⟩ = (eW w₂).1 ⟨K - 1, by omega⟩ := by
            simpa [Fin.succ_mk, Fin.castSucc_mk, show K - 1 + 1 = K by omega] using hlast
          have hi_eq : i = ⟨K, by omega⟩ := Fin.ext hik
          rw [hi_eq, ite_eq_left trivial, hl]
          have hstep2 := (eW w₂).2 ⟨K - 1, by omega⟩
          have hcs : (⟨K - 1, by omega⟩ : Fin K).castSucc = ⟨K - 1, by omega⟩ := rfl
          have hsc : (⟨K - 1, by omega⟩ : Fin K).succ = ⟨K, by omega⟩ :=
            Fin.ext (by dsimp only [Fin.val_succ]; omega)
          rwa [hcs, hsc] at hstep2
      -- Agreement of `greedyMark` on `u` vs `w₁` (offset `0`) and `w₂` (offset `1`) on `[r - 2q - 1, r + 2q + 2]`.
      have hr_eq : r = N * q + 3 * q := by dsimp [r]; ring
      have hK_val : K = 2 * r := rfl
      have h2Nq : 2 * N * q = N * q + N * q := by ring
      have hmk_u1 : ∀ s : ℕ, r - 2 * q - 1 ≤ s → s ≤ r + 2 * q + 1 →
          ∀ (hs1 : s < K + 1) (hsu : s < K + 2),
            greedyMark q (eW w₁).1 N ⟨s, hs1⟩ = greedyMark q u N ⟨s, hsu⟩ := by
        intro s hlo hhi hs1 hsu
        have hloc := greedyMark_local (q := q) (eW w₁).1 u 0 0 N s
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun d hd => by
            dsimp [u]
            have hlt' : s - N * q + d < K + 1 := by omega
            simp only [zero_add, hlt', ↓reduceDIte])
          (by omega) (by omega)
        simpa using hloc
      have hmk_u2 : ∀ s : ℕ, r - 2 * q ≤ s → s ≤ r + 2 * q + 2 →
          ∀ (hs2 : s - 1 < K + 1) (hsu : s < K + 2),
            greedyMark q (eW w₂).1 N ⟨s - 1, hs2⟩ = greedyMark q u N ⟨s, hsu⟩ := by
        intro s hlo hhi hs2 hsu
        have hloc := greedyMark_local (q := q) (eW w₂).1 u 0 1 N (s - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun d hd => by
            dsimp [u]
            have hlt : 1 + (s - 1 - N * q) + d < K + 1 := by omega
            simp only [hlt, ↓reduceDIte, zero_add]
            have he := hw' ⟨s - 1 - N * q + d, by omega⟩
            have hf1 : (⟨1 + (s - 1 - N * q) + d, hlt⟩ : Fin (K + 1)) =
                (⟨s - 1 - N * q + d, by omega⟩ : Fin K).succ :=
              Fin.ext (by dsimp only [Fin.val_succ]; omega)
            rw [hf1, he]; rfl)
          (by omega) (by omega)
        have hidx1 : (⟨0 + (s - 1), by omega⟩ : Fin (K + 1)) = ⟨s - 1, hs2⟩ := Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨1 + (s - 1), by omega⟩ : Fin (K + 2)) = ⟨s, hsu⟩ := Fin.ext (by dsimp only; omega)
        rwa [hidx1, hidx2] at hloc
      -- Compute `colOf w₁` and `colOf w₂` directly on `u` at `r` and `r + 1`.
      have hbu1 := hbracket (K + 1) u hu_step r (by dsimp [r]; nlinarith) (by dsimp [K, r]; nlinarith)
      have hbu2 := hbracket (K + 1) u hu_step (r + 1) (by dsimp [r]; nlinarith) (by dsimp [K, r]; nlinarith)
      let c1 := gapColor hq (greedyMark q u N) r
        (let ⟨s, h1, h2, _⟩ := hbu1.1; ⟨s, h1, h2⟩)
        (let ⟨t, h1, h2, _⟩ := hbu1.2; ⟨t, h1, h2⟩)
      let c2 := gapColor hq (greedyMark q u N) (r + 1)
        (let ⟨s, h1, h2, _⟩ := hbu2.1; ⟨s, h1, h2⟩)
        (let ⟨t, h1, h2, _⟩ := hbu2.2; ⟨t, h1, h2⟩)
      have hc1_eq : colOf w₁ = c1 := by
        dsimp [colOf, c1, gapColor]
        apply Fin.ext
        have hsup : (Finset.univ.filter fun s : Fin (K + 1) =>
              greedyMark q (eW w₁).1 N s = true ∧ s.val ≤ r).sup (fun s => s.val) =
            (Finset.univ.filter fun s : Fin (K + 2) =>
              greedyMark q u N s = true ∧ s.val ≤ r).sup (fun s => s.val) := by
          apply le_antisymm
          · refine Finset.sup_le fun s hs => ?_
            obtain ⟨hm, hsr⟩ := (Finset.mem_filter.mp hs).2
            by_cases hwin : r - 2 * q - 1 ≤ s.val
            · have hm' : greedyMark q u N ⟨s.val, by omega⟩ = true := by
                rw [← hmk_u1 s.val hwin (by omega) s.isLt (by omega)]; exact hm
              exact Finset.le_sup (f := fun x : Fin (K + 2) => x.val)
                (show (⟨s.val, by omega⟩ : Fin (K + 2)) ∈ _ from
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', hsr⟩)
            · obtain ⟨s0, hs0m, hs0r, hs0d⟩ := hbu1.1
              exact le_trans (by omega : s.val ≤ s0.val)
                (Finset.le_sup (f := fun x : Fin (K + 2) => x.val)
                  (show s0 ∈ _ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0m, hs0r⟩))
          · refine Finset.sup_le fun s hs => ?_
            obtain ⟨hm, hsr⟩ := (Finset.mem_filter.mp hs).2
            by_cases hwin : r - 2 * q - 1 ≤ s.val
            · have hm' : greedyMark q (eW w₁).1 N ⟨s.val, by dsimp [K, r] at hsr ⊢; omega⟩ = true := by
                rw [hmk_u1 s.val hwin (by omega) (by dsimp [K, r] at hsr ⊢; omega) s.isLt]; exact hm
              exact Finset.le_sup (f := fun x : Fin (K + 1) => x.val)
                (show (⟨s.val, by dsimp [K, r] at hsr ⊢; omega⟩ : Fin (K + 1)) ∈ _ from
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', hsr⟩)
            · have hb1 := hbracket K (eW w₁).1 (eW w₁).2 r (by dsimp [r]; nlinarith) (by dsimp [K, r]; nlinarith)
              obtain ⟨s0, hs0m, hs0r, hs0d⟩ := hb1.1
              exact le_trans (by omega : s.val ≤ s0.val)
                (Finset.le_sup (f := fun x : Fin (K + 1) => x.val)
                  (show s0 ∈ _ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0m, hs0r⟩))
        have hinf : (Finset.univ.filter fun t : Fin (K + 1) =>
              greedyMark q (eW w₁).1 N t = true ∧ r < t.val).inf'
                (by
                  have hb1 := hbracket K (eW w₁).1 (eW w₁).2 r (by dsimp [r]; nlinarith) (by dsimp [K, r]; nlinarith)
                  obtain ⟨t0, ht0m, ht0r, _⟩ := hb1.2
                  exact ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0m, ht0r⟩⟩) (fun t => t.val) =
            (Finset.univ.filter fun t : Fin (K + 2) =>
              greedyMark q u N t = true ∧ r < t.val).inf'
                (by
                  obtain ⟨t0, ht0m, ht0r, _⟩ := hbu1.2
                  exact ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0m, ht0r⟩⟩) (fun t => t.val) := by
          apply le_antisymm
          · refine Finset.le_inf' _ _ fun t ht => ?_
            obtain ⟨hm, hrt⟩ := (Finset.mem_filter.mp ht).2
            by_cases hwin : t.val ≤ r + 2 * q + 1
            · have hm' : greedyMark q (eW w₁).1 N ⟨t.val, by dsimp [K, r] at hwin ⊢; omega⟩ = true := by
                rw [hmk_u1 t.val (by omega) hwin (by dsimp [K, r] at hwin ⊢; omega) t.isLt]; exact hm
              exact Finset.inf'_le (fun x : Fin (K + 1) => x.val)
                (show (⟨t.val, by dsimp [K, r] at hwin ⊢; omega⟩ : Fin (K + 1)) ∈ _ from
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', hrt⟩)
            · have hb1 := hbracket K (eW w₁).1 (eW w₁).2 r (by dsimp [r]; nlinarith) (by dsimp [K, r]; nlinarith)
              obtain ⟨t0, ht0m, ht0r, ht0d⟩ := hb1.2
              exact le_trans (Finset.inf'_le (fun x : Fin (K + 1) => x.val)
                (show t0 ∈ _ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0m, ht0r⟩)) (by omega)
          · refine Finset.le_inf' _ _ fun t ht => ?_
            obtain ⟨hm, hrt⟩ := (Finset.mem_filter.mp ht).2
            by_cases hwin : t.val ≤ r + 2 * q + 1
            · have hm' : greedyMark q u N ⟨t.val, by omega⟩ = true := by
                rw [← hmk_u1 t.val (by omega) hwin t.isLt (by omega)]; exact hm
              exact Finset.inf'_le (fun x : Fin (K + 2) => x.val)
                (show (⟨t.val, by omega⟩ : Fin (K + 2)) ∈ _ from
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', hrt⟩)
            · obtain ⟨t0, ht0m, ht0r, ht0d⟩ := hbu1.2
              exact le_trans (Finset.inf'_le (fun x : Fin (K + 2) => x.val)
                (show t0 ∈ _ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0m, ht0r⟩)) (by omega)
        dsimp only
        simp only [hsup, hinf]
      have hc2_eq : colOf w₂ = c2 := by
        dsimp [colOf, c2, gapColor]
        apply Fin.ext
        have hsup : (Finset.univ.filter fun s : Fin (K + 1) =>
              greedyMark q (eW w₂).1 N s = true ∧ s.val ≤ r).sup (fun s => s.val) + 1 =
            (Finset.univ.filter fun s : Fin (K + 2) =>
              greedyMark q u N s = true ∧ s.val ≤ r + 1).sup (fun s => s.val) := by
          apply le_antisymm
          · have hle : (Finset.univ.filter fun s : Fin (K + 1) =>
                greedyMark q (eW w₂).1 N s = true ∧ s.val ≤ r).sup (fun s => s.val) ≤
                (Finset.univ.filter fun s : Fin (K + 2) =>
                  greedyMark q u N s = true ∧ s.val ≤ r + 1).sup (fun s => s.val) - 1 := by
              refine Finset.sup_le fun s hs => ?_
              obtain ⟨hm, hsr⟩ := (Finset.mem_filter.mp hs).2
              by_cases hwin : r - 2 * q - 1 ≤ s.val
              · have hm' : greedyMark q u N ⟨s.val + 1, by omega⟩ = true := by
                  rw [← hmk_u2 (s.val + 1) (by omega) (by omega) (by simpa using s.isLt) (by omega)]
                  exact hm
                have hmem : (⟨s.val + 1, by omega⟩ : Fin (K + 2)) ∈
                    Finset.univ.filter (fun s : Fin (K + 2) => greedyMark q u N s = true ∧ s.val ≤ r + 1) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', by dsimp only; omega⟩
                have hle' := Finset.le_sup (f := fun x : Fin (K + 2) => x.val) hmem
                change s.val + 1 ≤ _ at hle'; omega
              · obtain ⟨s0, hs0m, hs0r, hs0d⟩ := hbu2.1
                have hmem : s0 ∈
                    Finset.univ.filter (fun s : Fin (K + 2) => greedyMark q u N s = true ∧ s.val ≤ r + 1) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0m, hs0r⟩
                have hle' := Finset.le_sup (f := fun x : Fin (K + 2) => x.val) hmem
                omega
            obtain ⟨s0, hs0m, hs0r, hs0d⟩ := hbu2.1
            have hpos : 1 ≤ (Finset.univ.filter fun s : Fin (K + 2) =>
                greedyMark q u N s = true ∧ s.val ≤ r + 1).sup (fun s => s.val) := by
              have hmem : s0 ∈
                  Finset.univ.filter (fun s : Fin (K + 2) => greedyMark q u N s = true ∧ s.val ≤ r + 1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0m, hs0r⟩
              have := Finset.le_sup (f := fun x : Fin (K + 2) => x.val) hmem
              omega
            omega
          · refine Finset.sup_le fun s hs => ?_
            obtain ⟨hm, hsr⟩ := (Finset.mem_filter.mp hs).2
            by_cases hwin : r - 2 * q ≤ s.val
            · have hm' : greedyMark q (eW w₂).1 N ⟨s.val - 1, by omega⟩ = true := by
                rw [hmk_u2 s.val hwin (by omega) (by omega) s.isLt]; exact hm
              have hmem : (⟨s.val - 1, by omega⟩ : Fin (K + 1)) ∈
                  Finset.univ.filter (fun s : Fin (K + 1) => greedyMark q (eW w₂).1 N s = true ∧ s.val ≤ r) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', by dsimp only; omega⟩
              have hle' := Finset.le_sup (f := fun x : Fin (K + 1) => x.val) hmem
              change s.val - 1 ≤ _ at hle'; omega
            · have hb2 := hbracket K (eW w₂).1 (eW w₂).2 r (by omega) (by omega)
              obtain ⟨s0, hs0m, hs0r, hs0d⟩ := hb2.1
              have hmem : s0 ∈
                  Finset.univ.filter (fun s : Fin (K + 1) => greedyMark q (eW w₂).1 N s = true ∧ s.val ≤ r) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0m, hs0r⟩
              have hle' := Finset.le_sup (f := fun x : Fin (K + 1) => x.val) hmem
              omega
        have hinf : (Finset.univ.filter fun t : Fin (K + 1) =>
              greedyMark q (eW w₂).1 N t = true ∧ r < t.val).inf'
                (by
                  have hb2 := hbracket K (eW w₂).1 (eW w₂).2 r (by omega) (by omega)
                  obtain ⟨t0, ht0m, ht0r, _⟩ := hb2.2
                  exact ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0m, ht0r⟩⟩) (fun t => t.val) + 1 =
            (Finset.univ.filter fun t : Fin (K + 2) =>
              greedyMark q u N t = true ∧ r + 1 < t.val).inf'
                (by
                  obtain ⟨t0, ht0m, ht0r, _⟩ := hbu2.2
                  exact ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0m, ht0r⟩⟩) (fun t => t.val) := by
          apply le_antisymm
          · refine Finset.le_inf' _ _ fun t ht => ?_
            obtain ⟨hm, hrt⟩ := (Finset.mem_filter.mp ht).2
            by_cases hwin : t.val ≤ r + 2 * q + 2
            · have hm' : greedyMark q (eW w₂).1 N ⟨t.val - 1, by omega⟩ = true := by
                rw [hmk_u2 t.val (by omega) hwin (by omega) t.isLt]; exact hm
              have hmem : (⟨t.val - 1, by omega⟩ : Fin (K + 1)) ∈
                  Finset.univ.filter (fun t : Fin (K + 1) => greedyMark q (eW w₂).1 N t = true ∧ r < t.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', by dsimp only; omega⟩
              have hle := Finset.inf'_le (fun x : Fin (K + 1) => x.val) hmem
              change _ ≤ t.val - 1 at hle; omega
            · have hb2 := hbracket K (eW w₂).1 (eW w₂).2 r (by omega) (by omega)
              obtain ⟨t0, ht0m, ht0r, ht0d⟩ := hb2.2
              have hmem : t0 ∈
                  Finset.univ.filter (fun t : Fin (K + 1) => greedyMark q (eW w₂).1 N t = true ∧ r < t.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0m, ht0r⟩
              have hle := Finset.inf'_le (fun x : Fin (K + 1) => x.val) hmem
              omega
          · have hne_w2 : (Finset.univ.filter fun t : Fin (K + 1) =>
                greedyMark q (eW w₂).1 N t = true ∧ r < t.val).Nonempty := by
              have hb2 := hbracket K (eW w₂).1 (eW w₂).2 r (by omega) (by omega)
              obtain ⟨t0, ht0m, ht0r, _⟩ := hb2.2
              exact ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ht0m, ht0r⟩⟩
            obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_inf' hne_w2 (fun t : Fin (K + 1) => t.val)
            obtain ⟨hm, hrt⟩ := (Finset.mem_filter.mp ht).2
            rw [show (Finset.univ.filter fun t : Fin (K + 1) =>
                greedyMark q (eW w₂).1 N t = true ∧ r < t.val).inf' _ (fun t => t.val) = t.val from hteq]
            by_cases hwin : t.val ≤ r + 2 * q + 1
            · have hm' : greedyMark q u N ⟨t.val + 1, by omega⟩ = true := by
                rw [← hmk_u2 (t.val + 1) (by omega) (by omega) (by simpa using t.isLt) (by omega)]
                exact hm
              have hmem : (⟨t.val + 1, by omega⟩ : Fin (K + 2)) ∈
                  Finset.univ.filter (fun t : Fin (K + 2) => greedyMark q u N t = true ∧ r + 1 < t.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', by dsimp only; omega⟩
              have hle := Finset.inf'_le (fun x : Fin (K + 2) => x.val) hmem
              change _ ≤ t.val + 1 at hle; omega
            · obtain ⟨t0, ht0m, ht0r, ht0d⟩ := hbu2.2
              have hmem : t0 ∈
                  Finset.univ.filter (fun t : Fin (K + 2) => greedyMark q u N t = true ∧ r + 1 < t.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0m, ht0r⟩
              have hle := Finset.inf'_le (fun x : Fin (K + 2) => x.val) hmem
              omega
        dsimp only
        rw [← hsup, ← hinf, Nat.add_sub_add_right, Nat.add_sub_add_right]
      rw [hc1_eq, hc2_eq]
      -- Now compare `c1` and `c2`: adjacent positions in `u` step by `1` or `2` mod `2q + 1`!
      have ⟨hsep, hcov⟩ := greedyMark_props hfree u hu_step
      set L1 := Finset.univ.filter fun s : Fin (K + 2) => greedyMark q u N s = true ∧ s.val ≤ r
      set R1 := Finset.univ.filter fun t : Fin (K + 2) => greedyMark q u N t = true ∧ r < t.val
      set L2 := Finset.univ.filter fun s : Fin (K + 2) => greedyMark q u N s = true ∧ s.val ≤ r + 1
      set R2 := Finset.univ.filter fun t : Fin (K + 2) => greedyMark q u N t = true ∧ r + 1 < t.val
      have hR1_ne : R1.Nonempty := by
        obtain ⟨t, h1, h2, _⟩ := hbu1.2
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
      have hR2_ne : R2.Nonempty := by
        obtain ⟨t, h1, h2, _⟩ := hbu2.2
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
      set m1 := L1.sup (fun s => s.val)
      set m2 := R1.inf' hR1_ne (fun t => t.val)
      have hm1_mk : greedyMark q u N ⟨m1, by
          have : m1 ≤ r := Finset.sup_le fun s hs => (Finset.mem_filter.mp hs).2.2
          dsimp [K, r] at this ⊢; omega⟩ = true ∧ m1 ≤ r := by
        have hL1_ne : L1.Nonempty := by
          obtain ⟨s, h1, h2, _⟩ := hbu1.1
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
        obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup L1 hL1_ne (fun s => s.val)
        obtain ⟨hm, hsr⟩ := (Finset.mem_filter.mp hs).2
        have hidx : (⟨m1, by
            have : m1 ≤ r := Finset.sup_le fun x hx => (Finset.mem_filter.mp hx).2.2
            dsimp [K, r] at this ⊢; omega⟩ : Fin (K + 2)) = s := Fin.ext hseq
        exact ⟨hidx ▸ hm, by change m1 = s.val at hseq; rw [hseq]; exact hsr⟩
      have hm2_lt : m2 < K + 2 := by
        obtain ⟨t, _, hteq⟩ := Finset.exists_mem_eq_inf' hR1_ne (fun t => t.val)
        change m2 = t.val at hteq; rw [hteq]; exact t.isLt
      have hm2_mk : greedyMark q u N ⟨m2, hm2_lt⟩ = true ∧ r < m2 := by
        obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_inf' hR1_ne (fun t => t.val)
        change m2 = t.val at hteq
        obtain ⟨hm, hrt⟩ := (Finset.mem_filter.mp ht).2
        have hidx : (⟨m2, hm2_lt⟩ : Fin (K + 2)) = t := Fin.ext hteq
        exact ⟨hidx ▸ hm, by rw [hteq]; exact hrt⟩
      have hg_lo : q + 1 ≤ m2 - m1 :=
        hsep ⟨m1, by omega⟩ ⟨m2, hm2_lt⟩ (by dsimp only; omega) hm1_mk.1 hm2_mk.1
      have hg_hi : m2 - m1 ≤ 2 * q + 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨s, hsm, hs1, hs2⟩ := hcov ⟨m1 + q + 1, by omega⟩
        by_cases hsr : s.val ≤ r
        · have hmem : s ∈ L1 := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsm, hsr⟩
          have hle := Finset.le_sup (f := fun x : Fin (K + 2) => x.val) hmem
          dsimp at hs1 hs2 hle; omega
        · have hmem : s ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsm, by omega⟩
          have hle := Finset.inf'_le (fun x : Fin (K + 2) => x.val) hmem
          dsimp at hs1 hs2 hle; omega
      simp only [baseHost, decide_eq_true_eq]
      by_cases hr1 : m2 = r + 1
      · -- `r + 1` is itself a mark, so `c2 = 0` and `c1` is 1 or 2 steps before `0` mod `2q + 1`!
        have hL2_eq : L2.sup (fun s => s.val) = r + 1 := by
          apply le_antisymm
          · exact Finset.sup_le fun s hs => (Finset.mem_filter.mp hs).2.2
          · have hm_r1 : greedyMark q u N ⟨r + 1, by dsimp [K, r]; nlinarith⟩ = true := by
              have hidx : (⟨r + 1, by dsimp [K, r]; nlinarith⟩ : Fin (K + 2)) = ⟨m2, hm2_lt⟩ :=
                Fin.ext hr1.symm
              rw [hidx]; exact hm2_mk.1
            have hmem : (⟨r + 1, by dsimp [K, r]; nlinarith⟩ : Fin (K + 2)) ∈ L2 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_r1, le_rfl⟩
            exact Finset.le_sup (f := fun x : Fin (K + 2) => x.val) hmem
        have hc2_val : c2.val = 0 := by
          dsimp [c2, gapColor]; rw [hL2_eq]; simp
        have hc1_step : (2 * q + 1 - c1.val) % (2 * q + 1) = 1 ∨
            (2 * q + 1 - c1.val) % (2 * q + 1) = 2 := by
          set g := m2 - m1
          set d := r - m1
          set a := 2 * q + 1 - g
          have hc1_val : c1.val = (if d ≤ a then 2 * d else a + d) % (2 * q + 1) := rfl
          rw [hc1_val]
          have hd_eq : d = g - 1 := by omega
          by_cases hda : d ≤ a
          · left
            rw [ite_eq_left hda, Nat.mod_eq_of_lt (show 2 * d < 2 * q + 1 by omega),
              show 2 * q + 1 - 2 * d = 1 by omega, Nat.mod_eq_of_lt (show 1 < 2 * q + 1 by omega)]
          · left
            rw [ite_eq_right hda, show a + d = 2 * q by omega,
              Nat.mod_eq_of_lt (show 2 * q < 2 * q + 1 by omega),
              show 2 * q + 1 - 2 * q = 1 by omega, Nat.mod_eq_of_lt (show 1 < 2 * q + 1 by omega)]
        rw [hc2_val, zero_add]; exact hc1_step
      · -- `r + 1 < m2`, so both `r` and `r + 1` sit in the exact same gap `[m1, m2]`!
        have hL2_eq : L2.sup (fun s => s.val) = m1 := by
          apply le_antisymm
          · refine Finset.sup_le fun s hs => ?_
            obtain ⟨hm, hsr⟩ := (Finset.mem_filter.mp hs).2
            by_cases hle : s.val ≤ r
            · exact Finset.le_sup (f := fun x : Fin (K + 2) => x.val)
                (show s ∈ L1 from Finset.mem_filter.mpr ⟨Finset.mem_univ s, hm, hle⟩)
            · have hs_eq : s.val = r + 1 := by omega
              have hmem : s ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hm, by omega⟩
              have hm2_le := Finset.inf'_le (fun x : Fin (K + 2) => x.val) hmem
              change m2 ≤ s.val at hm2_le
              omega
          · exact Finset.sup_le fun s hs =>
              Finset.le_sup (f := fun x : Fin (K + 2) => x.val)
                (show s ∈ L2 from Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.1, by
                  have := (Finset.mem_filter.mp hs).2.2; omega⟩)
        have hR2_eq : R2.inf' hR2_ne (fun t => t.val) = m2 := by
          apply le_antisymm
          · have hmem : (⟨m2, hm2_lt⟩ : Fin (K + 2)) ∈ R2 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2_mk.1, by dsimp only; omega⟩
            exact Finset.inf'_le (fun x : Fin (K + 2) => x.val) hmem
          · refine Finset.le_inf' _ _ fun t ht => ?_
            obtain ⟨hm, hrt⟩ := (Finset.mem_filter.mp ht).2
            have hmem : t ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hm, by omega⟩
            exact Finset.inf'_le (fun x : Fin (K + 2) => x.val) hmem
        set g := m2 - m1
        set d := r - m1
        set a := 2 * q + 1 - g
        have hc1_val : c1.val = (if d ≤ a then 2 * d else a + d) % (2 * q + 1) := rfl
        have hc2_val : c2.val = (if d + 1 ≤ a then 2 * (d + 1) else a + (d + 1)) % (2 * q + 1) := by
          dsimp [c2, gapColor]
          rw [hL2_eq, hR2_eq, show r + 1 - m1 = d + 1 by omega]
        rw [hc1_val, hc2_val]
        by_cases hlt : d < a
        · right
          rw [ite_eq_left (by omega : d ≤ a), ite_eq_left (by omega : d + 1 ≤ a),
            Nat.mod_eq_of_lt (show 2 * (d + 1) < 2 * q + 1 by omega),
            Nat.mod_eq_of_lt (show 2 * d < 2 * q + 1 by omega),
            show 2 * (d + 1) + (2 * q + 1) - 2 * d = 2 + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (show 2 < 2 * q + 1 by omega)]
        · left
          by_cases heq : d = a
          · rw [heq, ite_eq_left le_rfl, ite_eq_right (by omega : ¬(a + 1 ≤ a)),
              Nat.mod_eq_of_lt (show a + (a + 1) < 2 * q + 1 by omega),
              Nat.mod_eq_of_lt (show 2 * a < 2 * q + 1 by omega),
              show a + (a + 1) + (2 * q + 1) - 2 * a = 1 + (2 * q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (show 1 < 2 * q + 1 by omega)]
          · rw [ite_eq_right (by omega : ¬(d ≤ a)), ite_eq_right (by omega : ¬(d + 1 ≤ a)),
              Nat.mod_eq_of_lt (show a + (d + 1) < 2 * q + 1 by omega),
              Nat.mod_eq_of_lt (show a + d < 2 * q + 1 by omega),
              show a + (d + 1) + (2 * q + 1) - (a + d) = 1 + (2 * q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (show 1 < 2 * q + 1 by omega)]
  }⟩

/-- A subset `S` of vertices of `G_{k+1} = R(G_k)` is an antichain pair support if both the
    left sets `T_i` and the right sets `U_i` are pairwise incomparable under `⊆`. At `k = 0`,
    all subsets are allowed (`V47` §2.1 & §4). -/
def IsHostAntichain (q : ℕ) (hq : 2 ≤ q) :
    (k : ℕ) → Finset (Fin (hostTowerCard q hq k)) → Prop
  | 0, _ => True
  | k + 1, S =>
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        ¬bicliqueLeft (hostTower q hq k) i ⊆ bicliqueLeft (hostTower q hq k) j ∧
        ¬bicliqueRight (hostTower q hq k) i ⊆ bicliqueRight (hostTower q hq k) j

/-- Every minimal strict support of `R(G)` is an antichain in both coordinates (`V47` §2.1). -/
lemma minimal_strict_support_biclique_is_antichain {n : ℕ} (G : OrientedDigraph n) {b : ℝ}
    (_hb : 0 < b) {S : Finset (Fin (maxPairCard G))}
    (hmin : IsMinimalStrictKernel
      (((inducedDigraph (bicliqueAdj G) (fun i : Fin S.card => (S.equivFin.symm i).1)).adjMat) -
        b • allOnesMat S.card)) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ¬bicliqueLeft G i ⊆ bicliqueLeft G j ∧ ¬bicliqueRight G i ⊆ bicliqueRight G j := by
  let emb : Fin S.card → Fin (maxPairCard G) := fun a => (S.equivFin.symm a).1
  let H := inducedDigraph (bicliqueAdj G) emb
  let K := H.adjMat - b • allOnesMat S.card
  obtain ⟨u, hu_nn, hu_pos⟩ := hmin.1
  have hu_strict : ∀ a : Fin S.card, 0 < u a := by
    intro a; by_contra hle; push Not at hle
    have ha0 : u a = 0 := le_antisymm hle (hu_nn a)
    let S' : Finset (Fin S.card) := Finset.univ.erase a
    have hS'_ne : S'.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hcard : S.card = 1 := by
        have := Finset.card_erase_of_mem (Finset.mem_univ a)
        change S'.card = _ at this
        rw [hemp, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
        have := a.isLt; omega
      have h0 : (K.mulVec u) a = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hca : c = a := Fin.ext (by have := c.isLt; have := a.isLt; omega)
        rw [hca, ha0, mul_zero]
      linarith [hu_pos a]
    refine hmin.no_proper_witness S' hS'_ne
      (fun h => Finset.notMem_erase a _ (h ▸ Finset.mem_univ a)) u (fun x _ => hu_nn x) (fun x _ => ?_)
    have heq : ∑ j ∈ S', K x j * u j = (K.mulVec u) x := by
      rw [Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ (fun j => K x j * u j) (Finset.mem_univ a),
        ha0, mul_zero, zero_add]
    rw [heq]; exact hu_pos x
  have hin_mono : ∀ i j : Fin (maxPairCard G),
      bicliqueLeft G i ⊆ bicliqueLeft G j →
      ∀ k : Fin (maxPairCard G), (bicliqueAdj G).adj k i = true → (bicliqueAdj G).adj k j = true := by
    intro i j hsub k hki
    obtain ⟨x, hx⟩ := (bicliqueAdj_adj_iff G k i).mp hki
    exact (bicliqueAdj_adj_iff G k j).mpr
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hsub (Finset.mem_inter.mp hx).2⟩⟩
  have hout_mono : ∀ i j : Fin (maxPairCard G),
      bicliqueRight G i ⊆ bicliqueRight G j →
      ∀ k : Fin (maxPairCard G), (bicliqueAdj G).adj i k = true → (bicliqueAdj G).adj j k = true := by
    intro i j hsub k hik
    obtain ⟨x, hx⟩ := (bicliqueAdj_adj_iff G i k).mp hik
    exact (bicliqueAdj_adj_iff G j k).mpr
      ⟨x, Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
  intro i hi j hj hij
  let a : Fin S.card := S.equivFin ⟨i, hi⟩
  let c : Fin S.card := S.equivFin ⟨j, hj⟩
  have hac : a ≠ c := fun h => hij (congrArg Subtype.val (S.equivFin.injective h))
  have hea : emb a = i := by simp [emb, a]
  have hec : emb c = j := by simp [emb, c]
  constructor
  · intro hsub
    let S' : Finset (Fin S.card) := Finset.univ.erase a
    have hS'_ne : S'.Nonempty := ⟨c, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
    refine hmin.no_proper_witness S' hS'_ne
      (fun h => Finset.notMem_erase a _ (h ▸ Finset.mem_univ a))
      (fun y => if y = c then u c + u a else u y)
      (fun y _ => by split_ifs <;> linarith [hu_nn c, hu_nn a, hu_nn y])
      (fun x _ => ?_)
    have hrow : ∑ y ∈ S', K x y * (if y = c then u c + u a else u y) =
        (K.mulVec u) x + (H.adjMat x c - H.adjMat x a) * u a := by
      have hsplit : ∑ y ∈ S', K x y * (if y = c then u c + u a else u y) =
          (∑ y ∈ S', K x y * u y) + K x c * u a := by
        have hcm : c ∈ S' := Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩
        rw [← Finset.add_sum_erase S' _ hcm,
            ← Finset.add_sum_erase S' (fun y => K x y * u y) hcm]
        have hrest : ∑ y ∈ S'.erase c, K x y * (if y = c then u c + u a else u y) =
            ∑ y ∈ S'.erase c, K x y * u y :=
          Finset.sum_congr rfl fun y hy => by rw [ite_eq_right (Finset.mem_erase.mp hy).1]
        rw [hrest, ite_eq_left rfl]; ring
      have hfull : (K.mulVec u) x = (∑ y ∈ S', K x y * u y) + K x a * u a := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ (fun y => K x y * u y) (Finset.mem_univ a)]; ring
      rw [hsplit, hfull]
      simp only [K, Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul]
      ring
    have hge : H.adjMat x a ≤ H.adjMat x c := by
      dsimp [OrientedDigraph.adjMat, H, inducedDigraph]
      simp only [hea, hec]
      by_cases hadj : (bicliqueAdj G).adj (emb x) i = true
      · rw [ite_eq_left hadj, ite_eq_left (hin_mono i j hsub (emb x) hadj)]
      · rw [ite_eq_right hadj]; split_ifs <;> norm_num
    rw [hrow]
    nlinarith [hu_pos x, hu_nn a]
  · intro hsub
    have hTsub : bicliqueLeft G j ⊆ bicliqueLeft G i := by
      intro x hx
      have hmax_i : bicliqueLeft G i = inCommon G (bicliqueRight G i) := (bicliqueAdj_isMax G i).2
      rw [hmax_i]
      refine mem_inCommon.mpr fun y hy => ?_
      exact bicliqueAdj_complete G j hx (hsub hy)
    let S' : Finset (Fin S.card) := Finset.univ.erase c
    have hS'_ne : S'.Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩⟩
    refine hmin.no_proper_witness S' hS'_ne
      (fun h => Finset.notMem_erase c _ (h ▸ Finset.mem_univ c))
      (fun y => if y = a then u a + u c else u y)
      (fun y _ => by split_ifs <;> linarith [hu_nn a, hu_nn c, hu_nn y])
      (fun x _ => ?_)
    have hrow : ∑ y ∈ S', K x y * (if y = a then u a + u c else u y) =
        (K.mulVec u) x + (H.adjMat x a - H.adjMat x c) * u c := by
      have hsplit : ∑ y ∈ S', K x y * (if y = a then u a + u c else u y) =
          (∑ y ∈ S', K x y * u y) + K x a * u c := by
        have ham : a ∈ S' := Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩
        rw [← Finset.add_sum_erase S' _ ham,
            ← Finset.add_sum_erase S' (fun y => K x y * u y) ham]
        have hrest : ∑ y ∈ S'.erase a, K x y * (if y = a then u a + u c else u y) =
            ∑ y ∈ S'.erase a, K x y * u y :=
          Finset.sum_congr rfl fun y hy => by rw [ite_eq_right (Finset.mem_erase.mp hy).1]
        rw [hrest, ite_eq_left rfl]; ring
      have hfull : (K.mulVec u) x = (∑ y ∈ S', K x y * u y) + K x c * u c := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ (fun y => K x y * u y) (Finset.mem_univ c)]; ring
      rw [hsplit, hfull]
      simp only [K, Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul]
      ring
    have hge : H.adjMat x c ≤ H.adjMat x a := by
      dsimp [OrientedDigraph.adjMat, H, inducedDigraph]
      simp only [hea, hec]
      by_cases hadj : (bicliqueAdj G).adj (emb x) j = true
      · rw [ite_eq_left hadj, ite_eq_left (hin_mono j i hTsub (emb x) hadj)]
      · rw [ite_eq_right hadj]; split_ifs <;> norm_num
    rw [hrow]
    nlinarith [hu_pos x, hu_nn c]

/-- Helper: given any strict test on a digraph `G`, there exists a nonempty induced subset `S`
    forming a minimal strict kernel for `A_S - b J`. -/
lemma exists_minimal_strict_support {n : ℕ} (G : OrientedDigraph n) {b : ℝ}
    {w : Fin n → ℝ} (hw : PassesStrictTest G.adjMat b w) :
    ∃ (S : Finset (Fin n)), S.Nonempty ∧
      IsMinimalStrictKernel
        ((inducedDigraph G (fun i : Fin S.card => (S.equivFin.symm i).1)).adjMat -
          b • allOnesMat S.card) := by
  have hex : ∃ k : ℕ, ∃ S : Finset (Fin n), S.card = k ∧ S.Nonempty ∧
      HasStrictPosWitness
        ((inducedDigraph G (fun i : Fin S.card => (S.equivFin.symm i).1)).adjMat -
          b • allOnesMat S.card) := by
    obtain ⟨S, hS_ne, w', hw'_law, _, hw'_strict⟩ := passesStrictTest_restrict hw
    refine ⟨S.card, S, rfl, hS_ne, w', hw'_law.1, fun i => ?_⟩
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hJ : ((allOnesMat S.card).mulVec w') i = 1 := by
      simp only [allOnesMat, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]; exact hw'_law.2
    rw [hJ, mul_one]; linarith [hw'_strict i]
  classical
  let k0 := Nat.find hex
  obtain ⟨S, hSk, hSne, hSw⟩ := Nat.find_spec hex
  refine ⟨S, hSne, hSw, fun T hTne hTprop ⟨u, hu_nn, hu_pos⟩ => ?_⟩
  let embS : Fin S.card → Fin n := fun i => (S.equivFin.symm i).1
  let S' : Finset (Fin n) := T.image embS
  have hS'_card : S'.card = T.card :=
    Finset.card_image_of_injective T (fun a b h =>
      S.equivFin.symm.injective (Subtype.ext h))
  have hS'_lt : S'.card < k0 := by
    dsimp only [k0]
    rw [hS'_card, ← hSk]
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTprop⟩)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hS'_ne : S'.Nonempty := hTne.image embS
  let eT : Fin S'.card ≃ T := (Fintype.equivFinOfCardEq (by
    simp [Fintype.card_coe, hS'_card])).symm
  let eMatch : Fin S'.card ≃ T :=
    { toFun := fun i =>
        ⟨(Finset.mem_image.mp (S'.equivFin.symm i).2).choose,
         (Finset.mem_image.mp (S'.equivFin.symm i).2).choose_spec.1⟩
      invFun := fun t =>
        S'.equivFin ⟨embS t.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩
      left_inv := fun i => by
        apply S'.equivFin.symm.injective; apply Subtype.ext
        have hs := (Finset.mem_image.mp (S'.equivFin.symm i).2).choose_spec.2
        simpa using hs
      right_inv := fun t => by
        apply Subtype.ext
        have hmem_t : embS t.1 ∈ S' := Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩
        have hspec : embS (Finset.mem_image.mp (S'.equivFin.symm (S'.equivFin ⟨embS t.1, hmem_t⟩)).2).choose =
            (S'.equivFin.symm (S'.equivFin ⟨embS t.1, hmem_t⟩)).1 :=
          (Finset.mem_image.mp (S'.equivFin.symm (S'.equivFin ⟨embS t.1, hmem_t⟩)).2).choose_spec.2
        have heq_sub : (S'.equivFin.symm (S'.equivFin ⟨embS t.1, hmem_t⟩)).1 = embS t.1 :=
          congrArg Subtype.val (S'.equivFin.symm_apply_apply ⟨embS t.1, hmem_t⟩)
        exact S.equivFin.symm.injective (Subtype.ext (hspec.trans heq_sub)) }
  have hmatch_emb : ∀ i : Fin S'.card, embS (eMatch i).1 = (S'.equivFin.symm i).1 := fun i =>
    (Finset.mem_image.mp (S'.equivFin.symm i).2).choose_spec.2
  have hwit : HasStrictPosWitness
      ((inducedDigraph G (fun i : Fin S'.card => (S'.equivFin.symm i).1)).adjMat -
        b • allOnesMat S'.card) := by
    refine ⟨fun i => u (T.equivFin (eMatch i)), fun i => hu_nn (T.equivFin (eMatch i)), fun i => ?_⟩
    have heq : (((inducedDigraph G (fun i : Fin S'.card => (S'.equivFin.symm i).1)).adjMat -
          b • allOnesMat S'.card).mulVec (fun j => u (T.equivFin (eMatch j)))) i =
        (((inducedDigraph G embS).adjMat - b • allOnesMat S.card).submatrix
          (fun k : Fin T.card => (T.equivFin.symm k).1) (fun k : Fin T.card => (T.equivFin.symm k).1)
          |>.mulVec u) (T.equivFin (eMatch i)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      calc ∑ j : Fin S'.card,
              ((inducedDigraph G (fun k => (S'.equivFin.symm k).1)).adjMat - b • allOnesMat S'.card) i j *
                u (T.equivFin (eMatch j))
          = ∑ j : Fin S'.card,
              ((inducedDigraph G embS).adjMat - b • allOnesMat S.card) (eMatch i).1 (eMatch j).1 *
                u (T.equivFin (eMatch j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply,
                OrientedDigraph.adjMat, inducedDigraph, hmatch_emb]
              convert rfl using 3
              exact if_congr Iff.rfl rfl rfl
        _ = ∑ k : Fin T.card,
              ((inducedDigraph G embS).adjMat - b • allOnesMat S.card) (eMatch i).1 (T.equivFin.symm k).1 *
                u k := by
              let eFT : Fin S'.card ≃ Fin T.card := eMatch.trans T.equivFin
              have := Equiv.sum_comp eFT (fun k : Fin T.card =>
                ((inducedDigraph G embS).adjMat - b • allOnesMat S.card) (eMatch i).1 (T.equivFin.symm k).1 * u k)
              simpa [eFT] using this
        _ = _ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [Equiv.symm_apply_apply]
    rw [heq]; exact hu_pos (T.equivFin (eMatch i))
  exact Nat.find_min hex hS'_lt ⟨S', rfl, hS'_ne, hwit⟩

/-- **Exact Host-Tower Antichain Reduction (`V47` §2.1):**
    `LiteralAllQCH q` holds iff no nonempty induced antichain of `hostTower q hq k`
    (for any depth `k`) passes the strict `1/q`-test! -/
theorem literalAllQCH_iff_no_strict_test_on_tower_antichains {q : ℕ} (hq : 2 ≤ q) :
    LiteralAllQCH q ↔
      ∀ (k : ℕ) (S : Finset (Fin (hostTowerCard q hq k))),
        S.Nonempty → IsHostAntichain q hq k S →
        ∀ w : Fin S.card → ℝ,
          ¬PassesStrictTest
            (inducedDigraph (hostTower q hq k) (fun i => (S.equivFin.symm i).1)).adjMat
            (1 / (q : ℝ)) w := by
  rw [literalAllQCH_iff_no_strict_test_qfree hq]
  constructor
  · intro hno k S _ _ w hw
    exact hno S.card _
      (inducedDigraph_not_hasDirectedCycleLe _ _ (hostTower_not_hasDirectedCycleLe q hq k)) w hw
  · intro hno n D hfree w hw
    obtain ⟨φ⟩ := qfree_hom_hostTower_explicit hq D hfree
    let k := 2 * (n + 3) * q
    have hw' := hw.pushforward φ
    obtain ⟨S, hS_ne, hmin⟩ := exists_minimal_strict_support (hostTower q hq k) hw'
    have hanti_of_min : ∀ (m : ℕ) (T : Finset (Fin (hostTowerCard q hq m))),
        IsMinimalStrictKernel
          ((inducedDigraph (hostTower q hq m) (fun i => (T.equivFin.symm i).1)).adjMat -
            (1 / (q : ℝ)) • allOnesMat T.card) →
        IsHostAntichain q hq m T := by
      intro m
      cases m with
      | zero => intro _ _; trivial
      | succ k' =>
          intro T hTm
          exact minimal_strict_support_biclique_is_antichain (hostTower q hq k') (by positivity) hTm
    have hanti : IsHostAntichain q hq k S := hanti_of_min k S hmin
    obtain ⟨⟨u, hu_nn, hu_pos⟩, _⟩ := hmin
    have hsum_pos : 0 < ∑ i : Fin S.card, u i := by
      by_contra hle; push Not at hle
      have hz : ∀ i, u i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hu_nn j).mp
          (le_antisymm hle (Finset.sum_nonneg fun j _ => hu_nn j)) i (Finset.mem_univ i)
      have := hu_pos ⟨0, hS_ne.card_pos⟩
      simp [Matrix.mulVec, dotProduct, hz] at this
    refine hno k S hS_ne hanti (fun i => u i / ∑ j, u j)
      ⟨⟨fun i => div_nonneg (hu_nn i) (le_of_lt hsum_pos),
        by rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]⟩, fun i _ => ?_⟩
    have hi := hu_pos i
    have hi' : 0 < (∑ j : Fin S.card,
        (inducedDigraph (hostTower q hq k) (fun a => (S.equivFin.symm a).1)).adjMat i j * u j) -
        (1 / (q : ℝ)) * ∑ j : Fin S.card, u j := by
      have hrew : ((inducedDigraph (hostTower q hq k) (fun a => (S.equivFin.symm a).1)).adjMat -
          (1 / (q : ℝ)) • allOnesMat S.card).mulVec u i =
        (∑ j : Fin S.card,
          (inducedDigraph (hostTower q hq k) (fun a => (S.equivFin.symm a).1)).adjMat i j * u j) -
        (1 / (q : ℝ)) * ∑ j : Fin S.card, u j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [hrew ▸ hi]
    have hdiv : ((inducedDigraph (hostTower q hq k) (fun a => (S.equivFin.symm a).1)).adjMat.mulVec
        (fun j => u j / ∑ a, u a)) i =
        (∑ j : Fin S.card,
          (inducedDigraph (hostTower q hq k) (fun a => (S.equivFin.symm a).1)).adjMat i j * u j) /
          ∑ a, u a := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiv, lt_div_iff₀ hsum_pos]
    linarith

/-! ### Part 3 — Unconditional Descent Through Depth `k ≤ q` (`V47` §3, Eq. 4) -/

/-- Every probability law on `baseHost q` (`C_{2q+1}^{1,2}`) has a supported vertex with
    `w_i + q * w(O_i) ≤ 1` (`V47` §3). -/
theorem baseHost_exists_row_le_one {q : ℕ} (hq : 2 ≤ q) {w : Fin (2 * q + 1) → ℝ}
    (hw : IsProbLaw w) :
    ∃ i : Fin (2 * q + 1), 0 < w i ∧
      w i + (q : ℝ) * (∑ j ∈ (baseHost q hq).outNbrs i, w j) ≤ 1 := by
  let p₀ := 2 * q + 1
  let G := baseHost q hq
  let supp : Finset (Fin p₀) := Finset.univ.filter fun i => 0 < w i
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => by
      by_contra hne
      have hm : i ∈ supp := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (hw.1 i) (Ne.symm hne)⟩
      rw [hemp] at hm; exact Finset.notMem_empty _ hm
    linarith [hw.2]
  have hstep1_adj : ∀ i : Fin p₀, G.adj i ⟨(i.val + 1) % p₀, Nat.mod_lt _ (by omega)⟩ = true := by
    intro i; unfold G baseHost; rw [decide_eq_true_iff]; left
    have hi : i.val < 2 * q + 1 := i.isLt
    change ((i.val + 1) % (2 * q + 1) + (2 * q + 1) - i.val) % (2 * q + 1) = 1
    by_cases h : i.val + 1 < 2 * q + 1
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + (2 * q + 1) - i.val = 1 + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have heq : i.val = 2 * q := by omega
      rw [heq, Nat.mod_self, zero_add, show 2 * q + 1 - 2 * q = 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  have hstep2_adj : ∀ i : Fin p₀, G.adj i ⟨(i.val + 2) % p₀, Nat.mod_lt _ (by omega)⟩ = true := by
    intro i; unfold G baseHost; rw [decide_eq_true_iff]; right
    have hi : i.val < 2 * q + 1 := i.isLt
    change ((i.val + 2) % (2 * q + 1) + (2 * q + 1) - i.val) % (2 * q + 1) = 2
    by_cases h : i.val + 2 < 2 * q + 1
    · rw [Nat.mod_eq_of_lt h, show i.val + 2 + (2 * q + 1) - i.val = 2 + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show i.val + 2 = (i.val + 2 - (2 * q + 1)) + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val + 2 - (2 * q + 1) < 2 * q + 1 by omega),
        show i.val + 2 - (2 * q + 1) + (2 * q + 1) - i.val = 2 by omega,
        Nat.mod_eq_of_lt (show 2 < 2 * q + 1 by omega)]
  have hout_eq : ∀ i : Fin p₀, G.outNbrs i =
      {⟨(i.val + 1) % p₀, Nat.mod_lt _ (by omega)⟩,
       ⟨(i.val + 2) % p₀, Nat.mod_lt _ (by omega)⟩} := by
    intro i; ext j
    simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have hi : i.val < 2 * q + 1 := i.isLt
    have hj : j.val < 2 * q + 1 := j.isLt
    constructor
    · intro ha
      unfold G baseHost at ha; rw [decide_eq_true_iff] at ha
      rcases ha with h1 | h2
      · left; apply Fin.ext; dsimp only [p₀]
        by_cases hle : i.val ≤ j.val
        · rw [show j.val + (2 * q + 1) - i.val = (j.val - i.val) + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
          have hjeq : j.val = i.val + 1 := by omega
          rw [hjeq, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have hieq : i.val = 2 * q := by omega
          have hjeq : j.val = 0 := by omega
          rw [hieq, hjeq, Nat.mod_self]
      · right; apply Fin.ext; dsimp only [p₀]
        by_cases hle : i.val ≤ j.val
        · rw [show j.val + (2 * q + 1) - i.val = (j.val - i.val) + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
          have hjeq : j.val = i.val + 2 := by omega
          rw [hjeq, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          have heq : i.val + 2 = j.val + (2 * q + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · rintro (rfl | rfl)
      · exact hstep1_adj i
      · exact hstep2_adj i
  -- If any supported vertex has no supported out-neighbor, done!
  by_cases hsink : ∃ i ∈ supp, ∀ j ∈ G.outNbrs i, w j = 0
  · obtain ⟨i, hi, hz⟩ := hsink
    have hwi : w i ≤ 1 := by
      rw [← hw.2]; exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    exact ⟨i, (Finset.mem_filter.mp hi).2, by rw [Finset.sum_eq_zero hz]; linarith⟩
  push Not at hsink
  -- Farthest supported successor map `f : Fin p₀ → Fin p₀`.
  let nxt1 (i : Fin p₀) : Fin p₀ := ⟨(i.val + 1) % p₀, Nat.mod_lt _ (by omega)⟩
  let nxt2 (i : Fin p₀) : Fin p₀ := ⟨(i.val + 2) % p₀, Nat.mod_lt _ (by omega)⟩
  let f (i : Fin p₀) : Fin p₀ := if 0 < w (nxt2 i) then nxt2 i else nxt1 i
  let δ (i : Fin p₀) : ℕ := if 0 < w (nxt2 i) then 2 else 1
  have hf_supp : ∀ i ∈ supp, f i ∈ supp := by
    intro i hi; dsimp [f]
    by_cases h2 : 0 < w (nxt2 i)
    · rw [ite_eq_left h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    · rw [ite_eq_right h2]
      obtain ⟨j, hj, hjne⟩ := hsink i hi
      rw [hout_eq i, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hw.1 _) (Ne.symm hjne)⟩
      · exact absurd (lt_of_le_of_ne (hw.1 _) (Ne.symm hjne)) h2
  have hf_val : ∀ i : Fin p₀, (f i).val = (i.val + δ i) % p₀ := by
    intro i; dsimp [f, δ]; split_ifs <;> rfl
  -- Iterate `f` from some `s0 ∈ supp` to find a cycle `c_0, ..., c_{r-1}` of distinct elements in `supp`.
  obtain ⟨s0, hs0⟩ := hsupp_ne
  have hiter_supp : ∀ k : ℕ, f^[k] s0 ∈ supp := fun k => by
    induction k with
    | zero => exact hs0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf_supp _ ih
  have hcoll : ∃ a b : ℕ, a < b ∧ f^[a] s0 = f^[b] s0 := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective (fun k : Fin (p₀ + 1) => f^[k.val] s0) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hno a.val b.val hlt hab
      · exact hno b.val a.val hgt hab.symm
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  classical
  let r0 : ℕ := Nat.find (show ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f^[a + d] s0 = f^[a] s0 from by
    obtain ⟨a, b, hab, heq⟩ := hcoll
    exact ⟨b - a, by omega, a, by rw [show a + (b - a) = b by omega]; exact heq.symm⟩)
  have hr0_spec := Nat.find_spec (show ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f^[a + d] s0 = f^[a] s0 from by
    obtain ⟨a, b, hab, heq⟩ := hcoll
    exact ⟨b - a, by omega, a, by rw [show a + (b - a) = b by omega]; exact heq.symm⟩)
  obtain ⟨hr0_pos, a0, ha0⟩ := hr0_spec
  let c (t : ℕ) : Fin p₀ := f^[a0 + t] s0
  have hc_supp : ∀ t : ℕ, c t ∈ supp := fun t => hiter_supp (a0 + t)
  have hc_step : ∀ t : ℕ, c (t + 1) = f (c t) := fun t => by
    dsimp [c]; rw [show a0 + (t + 1) = (a0 + t) + 1 by omega, Function.iterate_succ_apply']
  have hc_per : c r0 = c 0 := by simpa [c] using ha0
  have hc_inj : ∀ t₁ t₂ : Fin r0, c t₁.val = c t₂.val → t₁ = t₂ := by
    intro t₁ t₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Nat.find_min _ (show t₂.val - t₁.val < r0 by omega)
        ⟨by omega, a0 + t₁.val, by
          rw [show a0 + t₁.val + (t₂.val - t₁.val) = a0 + t₂.val by omega]; exact heq.symm⟩
    · exact Nat.find_min _ (show t₁.val - t₂.val < r0 by omega)
        ⟨by omega, a0 + t₂.val, by
          rw [show a0 + t₂.val + (t₁.val - t₂.val) = a0 + t₁.val by omega]; exact heq⟩
  -- Total advance `S = ∑_{t < r0} δ(c t)` is a positive multiple `h * p₀` with `S ≤ 2 * r0`.
  let S : ℕ := ∑ t ∈ Finset.range r0, δ (c t)
  have hc_mod : ∀ k : ℕ, (c k).val = ((c 0).val + ∑ t ∈ Finset.range k, δ (c t)) % p₀ := by
    intro k; induction k with
    | zero => simp [Nat.mod_eq_of_lt (c 0).isLt]
    | succ k ih =>
        rw [hc_step k, hf_val, ih, Finset.sum_range_succ, Nat.add_mod, Nat.mod_mod,
          ← Nat.add_mod, add_assoc]
  have hS_dvd : p₀ ∣ S := by
    have hmod := hc_mod r0
    rw [hc_per] at hmod
    have h0 := (c 0).isLt
    have heqm : ((c 0).val + S) % p₀ = (c 0).val % p₀ := by rw [← hmod, Nat.mod_eq_of_lt h0]
    have h1 : (S % p₀) = 0 := by
      have := Nat.add_mod (c 0).val S p₀
      rw [heqm, Nat.mod_eq_of_lt h0] at this
      have hm := Nat.mod_lt S (by omega : 0 < p₀)
      by_cases hlt : (c 0).val + S % p₀ < p₀
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · rw [show (c 0).val + S % p₀ = ((c 0).val + S % p₀ - p₀) + p₀ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
    exact Nat.dvd_of_mod_eq_zero h1
  obtain ⟨h, hS_eq⟩ := hS_dvd
  have hS_pos : 1 ≤ S := by
    have : 1 ≤ δ (c 0) := by dsimp [δ]; split_ifs <;> omega
    exact le_trans this (Finset.single_le_sum (f := fun t => δ (c t))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr0_pos))
  have hh_pos : 1 ≤ h := by
    by_contra h0; have : h = 0 := by omega
    rw [this, mul_zero] at hS_eq; omega
  have hS_le : S ≤ 2 * r0 := by
    calc ∑ t ∈ Finset.range r0, δ (c t)
        ≤ ∑ _t ∈ Finset.range r0, 2 := Finset.sum_le_sum fun t _ => by dsimp [δ]; split_ifs <;> omega
      _ = 2 * r0 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hr_ge : q * h + 1 ≤ r0 := by
    have : (2 * q + 1) * h ≤ 2 * r0 := hS_eq ▸ hS_le
    nlinarith [hh_pos]
  -- Sum of half-open arc weights equals `h`, since each point mod `p₀` is hit exactly `h` times.
  have harc_sum : ∑ t ∈ Finset.range r0,
      (∑ j ∈ G.outNbrs (c t), w j) ≤ (h : ℝ) := by
    have hstep_arc : ∀ t : ℕ, ∑ j ∈ G.outNbrs (c t), w j ≤
        ∑ d ∈ Finset.range (δ (c t)), w ⟨((c t).val + 1 + d) % p₀, Nat.mod_lt _ (by omega)⟩ := by
      intro t
      have hne12 : nxt1 (c t) ≠ nxt2 (c t) := by
        intro heq
        have hv := congrArg Fin.val heq; dsimp [nxt1, nxt2] at hv
        have hc := (c t).isLt
        by_cases h1 : (c t).val + 1 < p₀
        · rw [Nat.mod_eq_of_lt h1] at hv
          by_cases h2 : (c t).val + 2 < p₀
          · rw [Nat.mod_eq_of_lt h2] at hv; omega
          · rw [show (c t).val + 2 = p₀ by omega, Nat.mod_self] at hv; omega
        · rw [show (c t).val + 1 = p₀ by omega, Nat.mod_self,
            show (c t).val + 2 = 1 + p₀ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      rw [hout_eq (c t), Finset.sum_pair hne12]
      dsimp [δ]
      by_cases h2 : 0 < w (nxt2 (c t))
      · rw [ite_eq_left h2, Finset.sum_range_succ, Finset.sum_range_one]
      · rw [ite_eq_right h2, Finset.sum_range_one]
        have hw2 : w (nxt2 (c t)) = 0 := le_antisymm (not_lt.mp h2) (hw.1 _)
        simp [nxt1, hw2]
    have hwalk_sum : ∀ k : ℕ,
        ∑ t ∈ Finset.range k,
          ∑ d ∈ Finset.range (δ (c t)), w ⟨((c t).val + 1 + d) % p₀, Nat.mod_lt _ (by omega)⟩ =
        ∑ m ∈ Finset.range (∑ t ∈ Finset.range k, δ (c t)),
          w ⟨((c 0).val + 1 + m) % p₀, Nat.mod_lt _ (by omega)⟩ := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_add, ih]
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          congr 1; apply Fin.ext; dsimp only
          rw [hc_mod k, show ((c 0).val + ∑ t ∈ Finset.range k, δ (c t)) % p₀ + 1 + d =
              ((c 0).val + ∑ t ∈ Finset.range k, δ (c t)) % p₀ + (1 + d) by omega,
            Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; ring
    have hfull_eq : ∀ m : ℕ, ∑ k ∈ Finset.range (p₀ * m),
          w ⟨((c 0).val + 1 + k) % p₀, Nat.mod_lt _ (by omega)⟩ = (m : ℝ) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih]
          have hblock : ∑ k ∈ Finset.range p₀,
              w ⟨((c 0).val + 1 + (p₀ * m + k)) % p₀, Nat.mod_lt _ (by omega)⟩ = 1 := by
            have hbij : ∑ k ∈ Finset.range p₀,
                  w ⟨((c 0).val + 1 + (p₀ * m + k)) % p₀, Nat.mod_lt _ (by omega)⟩ =
                ∑ j : Fin p₀, w j := by
              refine Finset.sum_bij
                (fun k _ => (⟨((c 0).val + 1 + (p₀ * m + k)) % p₀, Nat.mod_lt _ (by omega)⟩ : Fin p₀))
                (fun _ _ => Finset.mem_univ _)
                (fun m1 hm1 m2 hm2 heq => by
                  have h1 := Finset.mem_range.mp hm1
                  have h2 := Finset.mem_range.mp hm2
                  have hv := congrArg Fin.val heq; dsimp at hv
                  have hsimp : ∀ x : ℕ, ((c 0).val + 1 + (p₀ * m + x)) % p₀ =
                      ((c 0).val + 1 + x) % p₀ := fun x => by
                    rw [show (c 0).val + 1 + (p₀ * m + x) = ((c 0).val + 1 + x) + p₀ * m by ring,
                      Nat.add_mul_mod_self_left]
                  rw [hsimp, hsimp] at hv
                  have : (m1 : ℤ) ≡ (m2 : ℤ) [ZMOD (p₀ : ℤ)] := by
                    have hm : (((c 0).val + 1 + m1 : ℕ) : ℤ) % (p₀ : ℤ) =
                        (((c 0).val + 1 + m2 : ℕ) : ℤ) % (p₀ : ℤ) := by exact_mod_cast hv
                    have : (((c 0).val + 1 + m1 : ℕ) : ℤ) ≡ (((c 0).val + 1 + m2 : ℕ) : ℤ) [ZMOD (p₀ : ℤ)] := hm
                    have := this.add_left (-((c 0).val + 1 : ℤ))
                    simpa [add_assoc] using this
                  have hmod12 : m1 % p₀ = m2 % p₀ := by exact_mod_cast this
                  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod12)
                (fun j _ => by
                  let k : ℕ := (j.val + p₀ - ((c 0).val + 1) % p₀) % p₀
                  refine ⟨k, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
                  apply Fin.ext; dsimp [k]
                  rw [show (c 0).val + 1 + (p₀ * m + (j.val + p₀ - ((c 0).val + 1) % p₀) % p₀) =
                    ((c 0).val + 1 + (j.val + p₀ - ((c 0).val + 1) % p₀) % p₀) + p₀ * m by ring,
                    Nat.add_mul_mod_self_left]
                  have hlt := Nat.mod_lt ((c 0).val + 1) (by omega : 0 < p₀)
                  have hj := j.isLt
                  calc ((c 0).val + 1 + (j.val + p₀ - ((c 0).val + 1) % p₀) % p₀) % p₀
                      = ((c 0).val + 1 + (j.val + p₀ - ((c 0).val + 1) % p₀)) % p₀ := by
                          rw [Nat.add_mod_mod]
                    _ = (((c 0).val + 1) % p₀ + (j.val + p₀ - ((c 0).val + 1) % p₀)) % p₀ := by
                          rw [Nat.mod_add_mod]
                    _ = (j.val + p₀) % p₀ := by congr 1; omega
                    _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj])
                (fun _ _ => rfl)
            rw [hbij, hw.2]
          rw [hblock, Nat.cast_succ]
    calc ∑ t ∈ Finset.range r0, ∑ j ∈ G.outNbrs (c t), w j
        ≤ ∑ t ∈ Finset.range r0,
            ∑ d ∈ Finset.range (δ (c t)), w ⟨((c t).val + 1 + d) % p₀, Nat.mod_lt _ (by omega)⟩ :=
          Finset.sum_le_sum fun t _ => hstep_arc t
      _ = ∑ m ∈ Finset.range S, w ⟨((c 0).val + 1 + m) % p₀, Nat.mod_lt _ (by omega)⟩ := hwalk_sum r0
      _ = (h : ℝ) := by rw [hS_eq]; exact hfull_eq h
  -- Distinct cycle vertices have `∑ w(c_t) ≤ 1`.
  have hc_wsum : ∑ t ∈ Finset.range r0, w (c t) ≤ 1 := by
    calc ∑ t ∈ Finset.range r0, w (c t)
        = ∑ t : Fin r0, w (c t.val) := (Fin.sum_univ_eq_sum_range (fun t => w (c t)) r0).symm
      _ = ∑ j ∈ Finset.univ.image (fun t : Fin r0 => c t.val), w j :=
          (Finset.sum_image fun a _ b _ h => hc_inj a b h).symm
      _ ≤ ∑ j : Fin p₀, w j := Finset.sum_le_univ_sum_of_nonneg hw.1
      _ = 1 := hw.2
  -- Total sum of `w(c_t) + q * w(O(c_t))` is `≤ 1 + q * h ≤ r0`.
  have htot : ∑ t ∈ Finset.range r0, (w (c t) + (q : ℝ) * ∑ j ∈ G.outNbrs (c t), w j) ≤ (r0 : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrh : (1 : ℝ) + (q : ℝ) * (h : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast (show 1 + q * h ≤ r0 by omega)
    nlinarith
  by_contra hall; push Not at hall
  have hgt : (r0 : ℝ) < ∑ t ∈ Finset.range r0,
      (w (c t) + (q : ℝ) * ∑ j ∈ G.outNbrs (c t), w j) := by
    calc (r0 : ℝ) = ∑ _t ∈ Finset.range r0, (1 : ℝ) := by simp
      _ < ∑ t ∈ Finset.range r0, (w (c t) + (q : ℝ) * ∑ j ∈ G.outNbrs (c t), w j) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
            (fun t _ => hall (c t) (Finset.mem_filter.mp (hc_supp t)).2)
  linarith

/-- No strict `1/q`-test exists on `baseHost q` (`V47` §3). -/
theorem baseHost_no_strict_test {q : ℕ} (hq : 2 ≤ q) (w : Fin (2 * q + 1) → ℝ) :
    ¬PassesStrictTest (baseHost q hq).adjMat (1 / (q : ℝ)) w := by
  intro hw
  obtain ⟨i, hi_pos, hi_le⟩ := baseHost_exists_row_le_one hq hw.1
  have hstrict := hw.2 i hi_pos
  rw [adjMat_mulVec_eq_outNbrs] at hstrict
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have : 1 < (q : ℝ) * ∑ j ∈ (baseHost q hq).outNbrs i, w j := by
    have := (div_lt_iff₀ hqR).mp hstrict; linarith
  linarith

/-- Cyclic-interval vertex type on `ZMod (2q + 1)` with length in `[1, l]` (`V47` §3). -/
abbrev CyclicIntType (q l : ℕ) :=
  { _p : Fin (2 * q + 1) × Fin l // True }

/-- Arrow relation of `D_l` (`Eq. 4`): there exists integer lift `d ≤ 2` with
    `d ≡ c - a (mod 2q + 1)` and `len₁ + 1 ≤ d + len₂`. -/
noncomputable def cyclicIntAdj (q l : ℕ) (x y : Fin (2 * q + 1) × Fin l) : Bool :=
  decide (∃ d : ℤ, d ≤ 2 ∧
    ((y.1.val : ℤ) - (x.1.val : ℤ) - d) % ((2 * q + 1 : ℕ) : ℤ) = 0 ∧
    (x.2.val + 1 : ℤ) + 1 ≤ d + (y.2.val + 1 : ℤ))

/-- Containment `[a, a + len₁ - 1] ⊆ [c, c + len₂ - 1]` in `ZMod (2q + 1)`. -/
def cyclicIntSub (q l : ℕ) (x y : Fin (2 * q + 1) × Fin l) : Prop :=
  ∃ s : ℕ, (x.1.val : ℕ) = (y.1.val + s) % (2 * q + 1) ∧ s + (x.2.val + 1) ≤ y.2.val + 1

private lemma cyclicIntAdj_loop_false {q l : ℕ} (hq : 2 ≤ q) (x : Fin (2 * q + 1) × Fin l) :
    cyclicIntAdj q l x x = false := by
  simp only [cyclicIntAdj, decide_eq_false_iff_not]
  rintro ⟨d, hd2, hmod, hlen⟩
  have hd1 : 1 ≤ d := by omega
  have hlt : (0 : ℤ) < d ∧ d < ((2 * q + 1 : ℕ) : ℤ) := ⟨by omega, by omega⟩
  have hzero : (-d) % ((2 * q + 1 : ℕ) : ℤ) = 0 := by simpa using hmod
  have hdvd : ((2 * q + 1 : ℕ) : ℤ) ∣ d := by
    have := Int.dvd_of_emod_eq_zero hzero
    exact dvd_neg.mp this
  have := Int.le_of_dvd (by omega) hdvd
  omega

private lemma cyclicIntAdj_antisymm {q l : ℕ} (hq : 2 ≤ q)
    (x y : Fin (2 * q + 1) × Fin l) (hxy : cyclicIntAdj q l x y = true) :
    cyclicIntAdj q l y x = false := by
  simp only [cyclicIntAdj, decide_eq_true_eq] at hxy
  simp only [cyclicIntAdj, decide_eq_false_iff_not]
  rintro ⟨d₂, hd₂, hm₂, hl₂⟩
  obtain ⟨d₁, hd₁, hm₁, hl₁⟩ := hxy
  have hsum_lo : 2 ≤ d₁ + d₂ := by omega
  have hsum_hi : d₁ + d₂ ≤ 4 := by omega
  have hdvd1 : ((2 * q + 1 : ℕ) : ℤ) ∣ ((y.1.val : ℤ) - (x.1.val : ℤ) - d₁) :=
    Int.dvd_of_emod_eq_zero hm₁
  have hdvd2 : ((2 * q + 1 : ℕ) : ℤ) ∣ ((x.1.val : ℤ) - (y.1.val : ℤ) - d₂) :=
    Int.dvd_of_emod_eq_zero hm₂
  have hdvd : ((2 * q + 1 : ℕ) : ℤ) ∣ -(d₁ + d₂) := by
    convert dvd_add hdvd1 hdvd2 using 1; ring
  have hdvd' : ((2 * q + 1 : ℕ) : ℤ) ∣ (d₁ + d₂) := dvd_neg.mp hdvd
  have := Int.le_of_dvd (by omega) hdvd'
  omega

/-- Cyclic-interval host digraph `D_l` (`V47` §3, Eq. 4), valid for all `q ≥ 2` and any `l`. -/
noncomputable def cyclicIntervalHost (q l : ℕ) (hq : 2 ≤ q) : OrientedDigraph ((2 * q + 1) * l) where
  adj := fun a b => cyclicIntAdj q l (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)
  irrefl := fun a => cyclicIntAdj_loop_false hq (finProdFinEquiv.symm a)
  antisymm := fun a b h => cyclicIntAdj_antisymm hq (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) h

/-- Target enlargement preserves arrows in `D_l`. -/
private lemma cyclicIntAdj_mono_right {q l : ℕ} {x y z : Fin (2 * q + 1) × Fin l}
    (hxy : cyclicIntAdj q l x y = true) (hyz : cyclicIntSub q l y z) :
    cyclicIntAdj q l x z = true := by
  simp only [cyclicIntAdj, decide_eq_true_eq] at hxy ⊢
  obtain ⟨d, hd2, hmod, hlen⟩ := hxy
  obtain ⟨s, hseq, hslen⟩ := hyz
  refine ⟨d - (s : ℤ), by omega, ?_, by omega⟩
  have hys : ((y.1.val : ℤ) - ((z.1.val : ℤ) + (s : ℤ))) % ((2 * q + 1 : ℕ) : ℤ) = 0 := by
    have : (y.1.val : ℤ) = ((z.1.val + s : ℕ) : ℤ) % ((2 * q + 1 : ℕ) : ℤ) := by exact_mod_cast hseq
    rw [this]; push_cast
    exact Int.emod_eq_zero_of_dvd ⟨-(((z.1.val : ℤ) + (s : ℤ)) / ((2 * q + 1 : ℕ) : ℤ)), by
      have := Int.emod_add_mul_ediv ((z.1.val : ℤ) + (s : ℤ)) ((2 * q + 1 : ℕ) : ℤ)
      push_cast at this ⊢; linarith⟩
  have hd1 := Int.dvd_of_emod_eq_zero hmod
  have hd2' := Int.dvd_of_emod_eq_zero hys
  exact Int.emod_eq_zero_of_dvd (by convert dvd_sub hd1 hd2' using 1; ring)

/-- If `x ⊊ y` (strict length), `y` never points to `x` in `D_l` (for `l ≤ 2q`). -/
private lemma cyclicInt_not_adj_of_ssub {q l : ℕ} (_hq : 2 ≤ q) (hl : l ≤ 2 * q)
    {x y : Fin (2 * q + 1) × Fin l} (hsub : cyclicIntSub q l x y) (hlt : x.2.val < y.2.val) :
    cyclicIntAdj q l y x = false := by
  simp only [cyclicIntAdj, decide_eq_false_iff_not]
  rintro ⟨d, hd2, hmod, hlen⟩
  obtain ⟨s, hseq, hslen⟩ := hsub
  have hd_lo : (s : ℤ) + 1 ≤ d := by omega
  have hdiff_lo : 1 ≤ d - (s : ℤ) := by omega
  have hdiff_hi : d - (s : ℤ) ≤ 2 := by omega
  have hxs : ((x.1.val : ℤ) - ((y.1.val : ℤ) + (s : ℤ))) % ((2 * q + 1 : ℕ) : ℤ) = 0 := by
    have : (x.1.val : ℤ) = ((y.1.val + s : ℕ) : ℤ) % ((2 * q + 1 : ℕ) : ℤ) := by exact_mod_cast hseq
    rw [this]; push_cast
    exact Int.emod_eq_zero_of_dvd ⟨-(((y.1.val : ℤ) + (s : ℤ)) / ((2 * q + 1 : ℕ) : ℤ)), by
      have := Int.emod_add_mul_ediv ((y.1.val : ℤ) + (s : ℤ)) ((2 * q + 1 : ℕ) : ℤ)
      push_cast at this ⊢; linarith⟩
  have hdvd : ((2 * q + 1 : ℕ) : ℤ) ∣ (d - (s : ℤ)) := by
    have h1 := Int.dvd_of_emod_eq_zero hmod
    have h2 := Int.dvd_of_emod_eq_zero hxs
    exact dvd_neg.mp (by convert dvd_sub h1 h2 using 1; ring)
  have := Int.le_of_dvd (by omega) hdvd
  omega

/-- No strict `1/q`-test exists on `cyclicIntervalHost q l` for all `l ≤ 2 * q` (`V47` §3). -/
theorem cyclicIntervalHost_no_strict_test {q l : ℕ} (hq : 2 ≤ q) (hl : l ≤ 2 * q)
    (w : Fin ((2 * q + 1) * l) → ℝ) :
    ¬PassesStrictTest (cyclicIntervalHost q l hq).adjMat (1 / (q : ℝ)) w := by
  intro hw
  -- Choose a strict test minimizing `(sum of lengths of supported intervals)`?
  -- Better: minimize `|supp w|`, which forces the support to be an antichain under `cyclicIntSub`!
  have hex : ∃ k : ℕ, ∃ v : Fin ((2 * q + 1) * l) → ℝ,
      (Finset.univ.filter fun a => 0 < v a).card = k ∧
      PassesStrictTest (cyclicIntervalHost q l hq).adjMat (1 / (q : ℝ)) v :=
    ⟨_, w, rfl, hw⟩
  classical
  let k0 := Nat.find hex
  obtain ⟨v, hvc, hv⟩ := Nat.find_spec hex
  let supp := Finset.univ.filter fun a => 0 < v a
  have hanti : ∀ a ∈ supp, ∀ b ∈ supp, a ≠ b →
      ¬cyclicIntSub q l (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := by
    intro a ha b hb hab hsub
    let x := finProdFinEquiv.symm a
    let y := finProdFinEquiv.symm b
    have hlen_lt : x.2.val < y.2.val := by
      obtain ⟨s, hseq, hslen⟩ := hsub
      by_contra hge; push Not at hge
      have hs0 : s = 0 := by
        change (finProdFinEquiv.symm b).2.val ≤ (finProdFinEquiv.symm a).2.val at hge; omega
      have hlen_eq : x.2 = y.2 := Fin.ext (by
        change (finProdFinEquiv.symm b).2.val ≤ (finProdFinEquiv.symm a).2.val at hge
        change (finProdFinEquiv.symm a).2.val = (finProdFinEquiv.symm b).2.val; omega)
      have hf_eq : x.1 = y.1 := Fin.ext (by
        rw [hs0, add_zero, Nat.mod_eq_of_lt y.1.isLt] at hseq; exact hseq)
      exact hab (finProdFinEquiv.symm.injective (Prod.ext hf_eq hlen_eq))
    have hby : cyclicIntAdj q l y x = false := cyclicInt_not_adj_of_ssub hq hl hsub hlen_lt
    -- Transfer mass from `a` to `b`, strictly shrinking `supp`!
    let v' : Fin ((2 * q + 1) * l) → ℝ := fun c =>
      if c = a then 0 else if c = b then v b + v a else v c
    have hva : 0 < v a := (Finset.mem_filter.mp ha).2
    have hvb : 0 < v b := (Finset.mem_filter.mp hb).2
    have hv'_law : IsProbLaw v' := by
      refine ⟨fun c => by dsimp [v']; split_ifs <;> linarith [hv.1.1 c], ?_⟩
      dsimp [v']
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      rw [ite_eq_left rfl, zero_add]
      rw [← Finset.add_sum_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      rw [ite_eq_right hab.symm, ite_eq_left rfl]
      have hrest : ∑ c ∈ (Finset.univ.erase a).erase b,
            (if c = a then 0 else if c = b then v b + v a else v c) =
          ∑ c ∈ (Finset.univ.erase a).erase b, v c :=
        Finset.sum_congr rfl fun c hc => by
          rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1,
              ite_eq_right (Finset.mem_erase.mp hc).1]
      rw [hrest]
      have horig := hv.1.2
      rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ a),
          ← Finset.add_sum_erase (Finset.univ.erase a) v
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)] at horig
      linarith
    have hv'_strict : PassesStrictTest (cyclicIntervalHost q l hq).adjMat (1 / (q : ℝ)) v' := by
      refine ⟨hv'_law, fun c hc => ?_⟩
      have hca : c ≠ a := by rintro rfl; simp [v'] at hc
      have hcv_pos : 0 < v c := by
        by_cases hcb : c = b
        · subst hcb; exact hvb
        · dsimp [v'] at hc; rwa [ite_eq_right hca, ite_eq_right hcb] at hc
      have hold := hv.2 c hcv_pos
      rw [adjMat_mulVec_eq_outNbrs] at hold ⊢
      have hge : ∑ d ∈ (cyclicIntervalHost q l hq).outNbrs c, v d ≤
          ∑ d ∈ (cyclicIntervalHost q l hq).outNbrs c, v' d := by
        by_cases hca_adj : (cyclicIntervalHost q l hq).adj c a = true
        · have hcb_adj : (cyclicIntervalHost q l hq).adj c b = true :=
            cyclicIntAdj_mono_right hca_adj hsub
          have ha_m : a ∈ (cyclicIntervalHost q l hq).outNbrs c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca_adj⟩
          have hb_m : b ∈ ((cyclicIntervalHost q l hq).outNbrs c).erase a :=
            Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb_adj⟩⟩
          rw [← Finset.add_sum_erase _ v ha_m, ← Finset.add_sum_erase _ v' ha_m,
              ← Finset.add_sum_erase _ v hb_m, ← Finset.add_sum_erase _ v' hb_m]
          have h1 : v' a = 0 := by simp [v']
          have h2 : v' b = v b + v a := by simp [v', hab.symm]
          have h3 : ∑ d ∈ ((cyclicIntervalHost q l hq).outNbrs c |>.erase a |>.erase b), v' d =
              ∑ d ∈ ((cyclicIntervalHost q l hq).outNbrs c |>.erase a |>.erase b), v d :=
            Finset.sum_congr rfl fun d hd => by
              simp [v', (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1,
                (Finset.mem_erase.mp hd).1]
          rw [h1, h2, h3]; linarith
        · refine Finset.sum_le_sum fun d hd => ?_
          have hda : d ≠ a := fun h => hca_adj (h ▸ (Finset.mem_filter.mp hd).2)
          dsimp [v']; rw [ite_eq_right hda]
          by_cases hdb : d = b
          · rw [ite_eq_left hdb, hdb]; linarith
          · rw [ite_eq_right hdb]
      linarith
    have hcard_lt : (Finset.univ.filter fun c => 0 < v' c).card < k0 := by
      dsimp only [k0]; rw [← hvc]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc => ?_, fun heq => ?_⟩)
      · have hp := (Finset.mem_filter.mp hc).2
        have hca : c ≠ a := by rintro rfl; simp [v'] at hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hcb : c = b
        · subst hcb; exact hvb
        · dsimp [v'] at hp; rwa [ite_eq_right hca, ite_eq_right hcb] at hp
      · have : a ∈ Finset.univ.filter fun c => 0 < v' c := heq ▸ ha
        simp [v'] at this
    exact Nat.find_min hex hcard_lt ⟨v', rfl, hv'_strict⟩
  -- Project the antichain support to `baseHost q` via start vertex!
  have hproj_strict : PassesStrictTest (baseHost q hq).adjMat (1 / (q : ℝ))
      (fun s => ∑ a ∈ Finset.univ.filter (fun a => (finProdFinEquiv.symm a).1 = s), v a) := by
    let w' : Fin (2 * q + 1) → ℝ :=
      fun s => ∑ a ∈ Finset.univ.filter (fun a => (finProdFinEquiv.symm a).1 = s), v a
    refine ⟨⟨fun s => Finset.sum_nonneg fun a _ => hv.1.1 a, ?_⟩, fun s hs => ?_⟩
    · calc ∑ s, w' s
          = ∑ a : Fin ((2 * q + 1) * l), v a := by
              rw [← Finset.sum_biUnion]
              · convert rfl; ext a; simp
              · intro s1 _ s2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = 1 := hv.1.2
    · obtain ⟨a, ha_f, hva⟩ : ∃ a ∈ Finset.univ.filter (fun a => (finProdFinEquiv.symm a).1 = s),
          0 < v a := by
        by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
      have hsa : (finProdFinEquiv.symm a).1 = s := (Finset.mem_filter.mp ha_f).2
      have hstrict := hv.2 a hva
      rw [adjMat_mulVec_eq_outNbrs] at hstrict
      rw [adjMat_mulVec_eq_outNbrs]
      have hsum_le : ∑ b ∈ (cyclicIntervalHost q l hq).outNbrs a, v b ≤
          ∑ t ∈ (baseHost q hq).outNbrs s, w' t := by
        calc ∑ b ∈ (cyclicIntervalHost q l hq).outNbrs a, v b
            = ∑ b ∈ ((cyclicIntervalHost q l hq).outNbrs a).filter (fun b => 0 < v b), v b :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun b hb hbf => by
                have : ¬(0 < v b) := fun h => hbf (Finset.mem_filter.mpr ⟨hb, h⟩)
                linarith [hv.1.1 b]).symm
          _ ≤ ∑ t ∈ (baseHost q hq).outNbrs s,
                ∑ b ∈ ((cyclicIntervalHost q l hq).outNbrs a).filter
                  (fun b => 0 < v b ∧ (finProdFinEquiv.symm b).1 = t), v b := by
                rw [← Finset.sum_biUnion]
                · refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun b _ _ => hv.1.1 b)
                  obtain ⟨hb_out, hvb⟩ := Finset.mem_filter.mp hb
                  refine Finset.mem_biUnion.mpr ⟨(finProdFinEquiv.symm b).1, ?_,
                    Finset.mem_filter.mpr ⟨hb_out, hvb, rfl⟩⟩
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hab : a ≠ b := fun h => by
                    have := (Finset.mem_filter.mp hb_out).2
                    rw [h, (cyclicIntervalHost q l hq).irrefl] at this; exact Bool.false_ne_true this
                  have hadj := (Finset.mem_filter.mp hb_out).2
                  simp only [cyclicIntervalHost, cyclicIntAdj, decide_eq_true_eq] at hadj
                  obtain ⟨d, hd2, hmod, hlen⟩ := hadj
                  have hd1 : 1 ≤ d := by
                    by_contra hle; push Not at hle
                    have hsub : cyclicIntSub q l (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := by
                      refine ⟨(-d).toNat, ?_, by omega⟩
                      have hdvd := Int.dvd_of_emod_eq_zero hmod
                      have heqZ : ((finProdFinEquiv.symm a).1.val : ℤ) % ((2 * q + 1 : ℕ) : ℤ) =
                          ((finProdFinEquiv.symm b).1.val + (-d) : ℤ) % ((2 * q + 1 : ℕ) : ℤ) :=
                        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
                          (Int.emod_eq_zero_of_dvd (by convert dvd_neg.mpr hdvd using 1; ring))
                      have hnat_m : (finProdFinEquiv.symm a).1.val % (2 * q + 1) =
                          ((finProdFinEquiv.symm b).1.val + (-d).toNat) % (2 * q + 1) := by
                        have ht : (((-d).toNat : ℕ) : ℤ) = -d := Int.toNat_of_nonneg (by omega)
                        have : ((finProdFinEquiv.symm a).1.val : ℤ) % ((2 * q + 1 : ℕ) : ℤ) =
                            ((finProdFinEquiv.symm b).1.val + ((-d).toNat : ℕ) : ℤ) % ((2 * q + 1 : ℕ) : ℤ) := by
                          simpa [ht] using heqZ
                        exact_mod_cast this
                      rwa [Nat.mod_eq_of_lt (finProdFinEquiv.symm a).1.isLt] at hnat_m
                    exact hanti a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩)
                      b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩) hab hsub
                  simp only [baseHost, decide_eq_true_eq, ← hsa]
                  have hd12 : d = 1 ∨ d = 2 := by omega
                  rcases hd12 with rfl | rfl
                  · left
                    have h1 : (((finProdFinEquiv.symm b).1.val + (2 * q + 1) -
                        (finProdFinEquiv.symm a).1.val : ℕ) : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = 1 := by
                      have hdvd := Int.dvd_of_emod_eq_zero hmod
                      have h2 : (finProdFinEquiv.symm b).1.val + (2 * q + 1) ≥
                          (finProdFinEquiv.symm a).1.val := by
                        have := (finProdFinEquiv.symm a).1.isLt; omega
                      push_cast [Nat.cast_sub h2]
                      have hmod1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
                        (Int.emod_eq_zero_of_dvd (by convert hdvd using 1))
                      have h1lt : (1 : ℤ) % (2 * (q : ℤ) + 1) = 1 :=
                        Int.emod_eq_of_lt (by omega) (by omega)
                      have hsh : (((finProdFinEquiv.symm b).1.val : ℤ) + (2 * (q : ℤ) + 1) -
                          (finProdFinEquiv.symm a).1.val) % (2 * (q : ℤ) + 1) =
                          (((finProdFinEquiv.symm b).1.val : ℤ) -
                          (finProdFinEquiv.symm a).1.val) % (2 * (q : ℤ) + 1) := by
                        rw [show ((finProdFinEquiv.symm b).1.val : ℤ) + (2 * (q : ℤ) + 1) -
                          (finProdFinEquiv.symm a).1.val =
                          (((finProdFinEquiv.symm b).1.val : ℤ) - (finProdFinEquiv.symm a).1.val) +
                          (2 * (q : ℤ) + 1) by ring, Int.add_emod_right]
                      push_cast at hmod1 ⊢; rw [hsh, hmod1, h1lt]
                    exact_mod_cast h1
                  · right
                    have h2 : (((finProdFinEquiv.symm b).1.val + (2 * q + 1) -
                        (finProdFinEquiv.symm a).1.val : ℕ) : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = 2 := by
                      have hdvd := Int.dvd_of_emod_eq_zero hmod
                      have hge : (finProdFinEquiv.symm b).1.val + (2 * q + 1) ≥
                          (finProdFinEquiv.symm a).1.val := by
                        have := (finProdFinEquiv.symm a).1.isLt; omega
                      push_cast [Nat.cast_sub hge]
                      have hmod2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
                        (Int.emod_eq_zero_of_dvd (by convert hdvd using 1))
                      have h2lt : (2 : ℤ) % (2 * (q : ℤ) + 1) = 2 :=
                        Int.emod_eq_of_lt (by omega) (by omega)
                      have hsh : (((finProdFinEquiv.symm b).1.val : ℤ) + (2 * (q : ℤ) + 1) -
                          (finProdFinEquiv.symm a).1.val) % (2 * (q : ℤ) + 1) =
                          (((finProdFinEquiv.symm b).1.val : ℤ) -
                          (finProdFinEquiv.symm a).1.val) % (2 * (q : ℤ) + 1) := by
                        rw [show ((finProdFinEquiv.symm b).1.val : ℤ) + (2 * (q : ℤ) + 1) -
                          (finProdFinEquiv.symm a).1.val =
                          (((finProdFinEquiv.symm b).1.val : ℤ) - (finProdFinEquiv.symm a).1.val) +
                          (2 * (q : ℤ) + 1) by ring, Int.add_emod_right]
                      push_cast at hmod2 ⊢; rw [hsh, hmod2, h2lt]
                    exact_mod_cast h2
                · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro b h1 h2
                  exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
          _ ≤ ∑ t ∈ (baseHost q hq).outNbrs s, w' t :=
              Finset.sum_le_sum fun t _ => Finset.sum_le_sum_of_subset_of_nonneg
                (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩)
                (fun b _ _ => hv.1.1 b)
      linarith
  exact baseHost_no_strict_test hq _ hproj_strict

/-- **Coherent cyclic-hull map (`V47` §3):** whenever `2 * l < 2 * q + 1`, every active vertex
    `(T, U)` of `R(D_l)` with both sides nonempty maps into `D_{l+1}` preserving all arrows! -/
theorem bicliqueAdj_cyclicIntervalHost_hom_succ {q l : ℕ} (hq : 2 ≤ q) (_hl1 : 1 ≤ l)
    (hl : 2 * l < 2 * q + 1) {m : ℕ} (F : OrientedDigraph m)
    (hno_sink : ∀ v : Fin m, ∃ u : Fin m, F.adj v u = true)
    (hno_src : ∀ v : Fin m, ∃ u : Fin m, F.adj u v = true)
    (φ : DigraphHom F (bicliqueAdj (cyclicIntervalHost q l hq))) :
    Nonempty (DigraphHom F (cyclicIntervalHost q (l + 1) hq)) := by
  let p₀ : ℕ := 2 * q + 1
  let D_l := cyclicIntervalHost q l hq
  -- For any `v`, `T_v` and `U_v` are both nonempty.
  have hT_ne : ∀ v : Fin m, (bicliqueLeft D_l (φ.map v)).Nonempty := fun v => by
    obtain ⟨u, huv⟩ := hno_src v
    obtain ⟨x, hx⟩ := (bicliqueAdj_adj_iff D_l _ _).mp (φ.map_adj u v huv)
    exact ⟨x, (Finset.mem_inter.mp hx).2⟩
  have hU_ne : ∀ v : Fin m, (bicliqueRight D_l (φ.map v)).Nonempty := fun v => by
    obtain ⟨u, huv⟩ := hno_sink v
    obtain ⟨x, hx⟩ := (bicliqueAdj_adj_iff D_l _ _).mp (φ.map_adj v u huv)
    exact ⟨x, (Finset.mem_inter.mp hx).1⟩
  -- For any `Y ∈ U_v` and `X ∈ T_v`, `X` embeds into `[c - 2, c + lenY - 1]` with offset `t ∈ [0, l]`.
  have hfit : ∀ (X Y : Fin p₀ × Fin l), cyclicIntAdj q l X Y = true →
      ∃ t : ℕ, t ≤ l ∧ (X.1.val : ℤ) % (p₀ : ℤ) = ((Y.1.val : ℤ) - 2 + (t : ℤ)) % (p₀ : ℤ) ∧
        t + (X.2.val + 1) ≤ Y.2.val + 2 := by
    intro X Y hadj
    simp only [cyclicIntAdj, decide_eq_true_eq] at hadj
    obtain ⟨d, hd2, hmod, hlen⟩ := hadj
    let t : ℕ := (2 - d).toNat
    have htZ : (t : ℤ) = 2 - d := Int.toNat_of_nonneg (by omega)
    have htl : t ≤ l := by omega
    have hpos : (X.1.val : ℤ) % (p₀ : ℤ) = ((Y.1.val : ℤ) - 2 + (t : ℤ)) % (p₀ : ℤ) := by
      have hdvd := Int.dvd_of_emod_eq_zero hmod
      rw [htZ]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd (by convert dvd_neg.mpr hdvd using 1; ring))
    exact ⟨t, htl, hpos, by omega⟩
  -- Given a reference `Y ∈ U_v`, compute the hull `(a_H, len_H)` of `T_v` in `W_Y`.
  have hhull_exists : ∀ (v : Fin m) (y : Fin (p₀ * l)), y ∈ bicliqueRight D_l (φ.map v) →
      ∃ h : Fin p₀ × Fin (l + 1),
        (∀ x ∈ bicliqueLeft D_l (φ.map v), cyclicIntSub q (l + 1)
          ((finProdFinEquiv.symm x).1, ⟨(finProdFinEquiv.symm x).2.val, by omega⟩) h) ∧
        (cyclicIntAdj q (l + 1) h
          ((finProdFinEquiv.symm y).1, ⟨(finProdFinEquiv.symm y).2.val, by omega⟩) = true) ∧
        (∃ x₁ ∈ bicliqueLeft D_l (φ.map v), (finProdFinEquiv.symm x₁).1 = h.1) ∧
        (∃ x₂ ∈ bicliqueLeft D_l (φ.map v),
          ((finProdFinEquiv.symm x₂).1.val + (finProdFinEquiv.symm x₂).2.val) % p₀ =
          (h.1.val + h.2.val) % p₀) := by
    intro v y hy
    let Y := finProdFinEquiv.symm y
    let Tv := bicliqueLeft D_l (φ.map v)
    have hTv_ne : Tv.Nonempty := hT_ne v
    have hoff : ∀ x : Fin (p₀ * l), x ∈ Tv →
        ∃ t : ℕ, t ≤ l ∧
          ((finProdFinEquiv.symm x).1.val : ℤ) % (p₀ : ℤ) = ((Y.1.val : ℤ) - 2 + (t : ℤ)) % (p₀ : ℤ) ∧
          t + ((finProdFinEquiv.symm x).2.val + 1) ≤ Y.2.val + 2 :=
      fun x hx => hfit (finProdFinEquiv.symm x) Y (bicliqueAdj_complete D_l (φ.map v) hx hy)
    classical
    let tOf (x : Fin (p₀ * l)) : ℕ := if hx : x ∈ Tv then (hoff x hx).choose else 0
    have htOf_spec : ∀ x (hx : x ∈ Tv),
        tOf x ≤ l ∧
        ((finProdFinEquiv.symm x).1.val : ℤ) % (p₀ : ℤ) =
          ((Y.1.val : ℤ) - 2 + (tOf x : ℤ)) % (p₀ : ℤ) ∧
        tOf x + ((finProdFinEquiv.symm x).2.val + 1) ≤ Y.2.val + 2 := by
      intro x hx; simp only [tOf, hx, ↓reduceDIte]; exact (hoff x hx).choose_spec
    let sMin : ℕ := Tv.inf' hTv_ne tOf
    let eMax : ℕ := Tv.sup' hTv_ne fun x => tOf x + (finProdFinEquiv.symm x).2.val + 1
    obtain ⟨x₁, hx₁, hx₁_eq⟩ := Finset.exists_mem_eq_inf' hTv_ne tOf
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := Finset.exists_mem_eq_sup' hTv_ne
      (fun x => tOf x + (finProdFinEquiv.symm x).2.val + 1)
    have hs_le_e : sMin < eMax := by
      have h1 : sMin ≤ tOf x₁ := Finset.inf'_le tOf hx₁
      have h2 : tOf x₁ + (finProdFinEquiv.symm x₁).2.val + 1 ≤ eMax :=
        Finset.le_sup' (fun x => tOf x + (finProdFinEquiv.symm x).2.val + 1) hx₁
      omega
    have he_le : eMax ≤ Y.2.val + 2 := Finset.sup'_le hTv_ne _ fun x hx => (htOf_spec x hx).2.2
    have hlen_le : eMax - sMin ≤ l + 1 := by omega
    let aH : Fin p₀ := ⟨((Y.1.val + p₀ - 2 + sMin) % p₀), Nat.mod_lt _ (by omega)⟩
    let lenH : Fin (l + 1) := ⟨eMax - sMin - 1, by omega⟩
    have haH_int : ((aH.val : ℕ) : ℤ) % (p₀ : ℤ) = (((Y.1.val : ℕ) : ℤ) - 2 + (sMin : ℤ)) % (p₀ : ℤ) := by
      dsimp [aH]
      have h1 : ((Y.1.val + p₀ - 2 + sMin : ℕ) : ℤ) = ((Y.1.val : ℕ) : ℤ) - 2 + (sMin : ℤ) + (p₀ : ℤ) := by
        have : 2 ≤ Y.1.val + p₀ := by omega
        omega
      change (((Y.1.val + p₀ - 2 + sMin) % p₀ : ℕ) : ℤ) % (p₀ : ℤ) = _
      rw [Int.natCast_emod, Int.emod_emod, h1, Int.add_emod_right]
    refine ⟨(aH, lenH), ?_, ?_, ?_, ?_⟩
    · intro x hx
      have ⟨_, hxp, hxlen⟩ := htOf_spec x hx
      have hts : sMin ≤ tOf x := Finset.inf'_le tOf hx
      have hte : tOf x + (finProdFinEquiv.symm x).2.val + 1 ≤ eMax :=
        Finset.le_sup' (fun z => tOf z + (finProdFinEquiv.symm z).2.val + 1) hx
      refine ⟨tOf x - sMin, ?_, by dsimp [lenH]; omega⟩
      have hmZ : (((finProdFinEquiv.symm x).1.val : ℕ) : ℤ) % (p₀ : ℤ) =
          (((aH.val : ℕ) : ℤ) + ((tOf x - sMin : ℕ) : ℤ)) % (p₀ : ℤ) := by
        rw [hxp, Int.add_emod ((aH.val : ℕ) : ℤ), haH_int, ← Int.add_emod]
        congr 1; omega
      have hmN : (finProdFinEquiv.symm x).1.val % p₀ = (aH.val + (tOf x - sMin)) % p₀ := by
        exact_mod_cast hmZ
      rwa [Nat.mod_eq_of_lt (finProdFinEquiv.symm x).1.isLt] at hmN
    · simp only [cyclicIntAdj, decide_eq_true_eq]
      refine ⟨2 - (sMin : ℤ), by omega, ?_, by
        have : eMax ≤ (finProdFinEquiv.symm y).2.val + 2 := he_le
        dsimp [lenH]; omega⟩
      have hdvd : (p₀ : ℤ) ∣ (((Y.1.val : ℕ) : ℤ) - ((aH.val : ℕ) : ℤ) - (2 - (sMin : ℤ))) := by
        have h0 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp haH_int)
        convert dvd_neg.mpr h0 using 1; ring
      exact Int.emod_eq_zero_of_dvd hdvd
    · refine ⟨x₁, hx₁, Fin.ext ?_⟩
      have ⟨_, hxp, _⟩ := htOf_spec x₁ hx₁
      have hmZ : (((finProdFinEquiv.symm x₁).1.val : ℕ) : ℤ) % (p₀ : ℤ) =
          ((aH.val : ℕ) : ℤ) % (p₀ : ℤ) := by
        change sMin = tOf x₁ at hx₁_eq
        rw [hxp, haH_int, hx₁_eq]
      have hmN : (finProdFinEquiv.symm x₁).1.val % p₀ = aH.val % p₀ := by exact_mod_cast hmZ
      rwa [Nat.mod_eq_of_lt (finProdFinEquiv.symm x₁).1.isLt, Nat.mod_eq_of_lt aH.isLt] at hmN
    · refine ⟨x₂, hx₂, ?_⟩
      have ⟨_, hxp, _⟩ := htOf_spec x₂ hx₂
      have hmZ : ((((finProdFinEquiv.symm x₂).1.val : ℕ) : ℤ) + ((finProdFinEquiv.symm x₂).2.val : ℤ)) % (p₀ : ℤ) =
          (((aH.val : ℕ) : ℤ) + (lenH.val : ℤ)) % (p₀ : ℤ) := by
        rw [Int.add_emod, hxp, ← Int.add_emod, Int.add_emod ((aH.val : ℕ) : ℤ), haH_int, ← Int.add_emod]
        congr 1; dsimp [lenH]; omega
      exact_mod_cast hmZ
  -- Uniqueness of the hull when `2 * l < p₀`!
  have hhull_unique : ∀ (h₁ h₂ : Fin p₀ × Fin (l + 1)),
      (∃ a₁ : Fin p₀, a₁ = h₁.1 ∧ ∃ s₁ ≤ h₂.2.val, a₁.val = (h₂.1.val + s₁) % p₀) →
      (∃ a₂ : Fin p₀, a₂ = h₂.1 ∧ ∃ s₂ ≤ h₁.2.val, a₂.val = (h₁.1.val + s₂) % p₀) →
      h₁.1 = h₂.1 := by
    rintro h₁ h₂ ⟨_, rfl, s₁, hs₁, he₁⟩ ⟨_, rfl, s₂, hs₂, he₂⟩
    by_contra hne
    have hs₁_pos : 1 ≤ s₁ := by
      by_contra h0; have : s₁ = 0 := by omega
      rw [this, add_zero, Nat.mod_eq_of_lt h₂.1.isLt] at he₁
      exact hne (Fin.ext he₁)
    have hs₂_pos : 1 ≤ s₂ := by
      by_contra h0; have : s₂ = 0 := by omega
      rw [this, add_zero, Nat.mod_eq_of_lt h₁.1.isLt] at he₂
      exact hne (Fin.ext he₂.symm)
    have hsum_mod : (s₁ + s₂) % p₀ = 0 := by
      have hm1 : ((h₁.1.val : ℕ) : ℤ) % (p₀ : ℤ) = (((h₂.1.val : ℕ) : ℤ) + (s₁ : ℤ)) % (p₀ : ℤ) := by
        have : (h₁.1.val : ℤ) = ((h₂.1.val + s₁ : ℕ) : ℤ) % (p₀ : ℤ) := by exact_mod_cast he₁
        rw [this, Int.emod_emod]; push_cast; rfl
      have hm2 : ((h₂.1.val : ℕ) : ℤ) % (p₀ : ℤ) = (((h₁.1.val : ℕ) : ℤ) + (s₂ : ℤ)) % (p₀ : ℤ) := by
        have : (h₂.1.val : ℤ) = ((h₁.1.val + s₂ : ℕ) : ℤ) % (p₀ : ℤ) := by exact_mod_cast he₂
        rw [this, Int.emod_emod]; push_cast; rfl
      have hd1 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm1)
      have hd2 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm2)
      have hds : (p₀ : ℤ) ∣ (s₁ + s₂ : ℤ) := dvd_neg.mp (by convert dvd_add hd1 hd2 using 1; ring)
      have hmZ : ((s₁ + s₂ : ℕ) : ℤ) % (p₀ : ℤ) = 0 := by push_cast; exact Int.emod_eq_zero_of_dvd hds
      exact_mod_cast hmZ
    rw [Nat.mod_eq_of_lt (by omega : s₁ + s₂ < p₀)] at hsum_mod
    omega
  -- Choose canonical hull `H(v)` for each `v`.
  let y₀ (v : Fin m) : Fin (p₀ * l) := (hU_ne v).choose
  have hy₀_mem (v : Fin m) : y₀ v ∈ bicliqueRight D_l (φ.map v) := (hU_ne v).choose_spec
  let H (v : Fin m) : Fin p₀ × Fin (l + 1) := (hhull_exists v (y₀ v) (hy₀_mem v)).choose
  have hH_spec (v : Fin m) := (hhull_exists v (y₀ v) (hy₀_mem v)).choose_spec
  -- Show any other `y ∈ U_v` yields the EXACT same `H(v)`!
  have hH_indep : ∀ (v : Fin m) (y : Fin (p₀ * l)), y ∈ bicliqueRight D_l (φ.map v) →
      cyclicIntAdj q (l + 1) (H v)
        ((finProdFinEquiv.symm y).1, ⟨(finProdFinEquiv.symm y).2.val, by omega⟩) = true := by
    intro v y hy
    obtain ⟨h', hh'_sub, hh'_adj, ⟨x₁', hx₁', hx₁'_eq⟩, ⟨x₂', hx₂', hx₂'_eq⟩⟩ :=
      hhull_exists v y hy
    have hH_sub := (hH_spec v).1
    obtain ⟨x₁, hx₁, hx₁_eq⟩ := (hH_spec v).2.2.1
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := (hH_spec v).2.2.2
    have hstart_eq : (H v).1 = h'.1 := by
      apply hhull_unique (H v) h'
      · obtain ⟨s, hs, hslen⟩ := hh'_sub x₁ hx₁
        exact ⟨(finProdFinEquiv.symm x₁).1, hx₁_eq, s, by dsimp only at hslen; omega, hs⟩
      · obtain ⟨s, hs, hslen⟩ := hH_sub x₁' hx₁'
        exact ⟨(finProdFinEquiv.symm x₁').1, hx₁'_eq, s, by
          change s + ((finProdFinEquiv.symm x₁').2.val + 1) ≤ (H v).2.val + 1 at hslen; omega, hs⟩
    have hlen_eq : (H v).2 = h'.2 := by
      apply Fin.ext
      have hle1 : h'.2.val ≤ (H v).2.val := by
        obtain ⟨s, hs, hslen⟩ := hH_sub x₂' hx₂'
        have hm1 : (((finProdFinEquiv.symm x₂').1.val : ℤ) + (finProdFinEquiv.symm x₂').2.val) % (p₀ : ℤ) =
            ((h'.1.val : ℤ) + h'.2.val) % (p₀ : ℤ) := by exact_mod_cast hx₂'_eq
        have hm2 : ((finProdFinEquiv.symm x₂').1.val : ℤ) % (p₀ : ℤ) =
            (((H v).1.val : ℤ) + s) % (p₀ : ℤ) := by
          have hs' : (finProdFinEquiv.symm x₂').1.val % p₀ = ((H v).1.val + s) % p₀ := by
            rw [Nat.mod_eq_of_lt (finProdFinEquiv.symm x₂').1.isLt]; exact hs
          exact_mod_cast hs'
        have hmod : ((h'.2.val : ℤ) - ((s : ℤ) + (finProdFinEquiv.symm x₂').2.val)) % (p₀ : ℤ) = 0 := by
          have : (((H v).1.val : ℤ) + h'.2.val) % (p₀ : ℤ) =
              (((H v).1.val : ℤ) + s + (finProdFinEquiv.symm x₂').2.val) % (p₀ : ℤ) := by
            rw [← hstart_eq] at hm1
            rw [← hm1, Int.add_emod, hm2, ← Int.add_emod]
          have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp this)
          exact Int.emod_eq_zero_of_dvd (by convert hd using 1; ring)
        have hdvd := Int.dvd_of_emod_eq_zero hmod
        have heq_val : h'.2.val = s + (finProdFinEquiv.symm x₂').2.val := by
          have h1 : h'.2.val < p₀ := by omega
          have h2 : s + (finProdFinEquiv.symm x₂').2.val < p₀ := by
            change s + ((finProdFinEquiv.symm x₂').2.val + 1) ≤ (H v).2.val + 1 at hslen
            have : (H v).2.val < l + 1 := (H v).2.isLt; omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd); omega
          · have := Int.le_of_dvd (by omega) hdvd; omega
        change s + ((finProdFinEquiv.symm x₂').2.val + 1) ≤ (H v).2.val + 1 at hslen; omega
      have hle2 : (H v).2.val ≤ h'.2.val := by
        obtain ⟨s, hs, hslen⟩ := hh'_sub x₂ hx₂
        have hm1 : (((finProdFinEquiv.symm x₂).1.val : ℤ) + (finProdFinEquiv.symm x₂).2.val) % (p₀ : ℤ) =
            (((H v).1.val : ℤ) + (H v).2.val) % (p₀ : ℤ) := by exact_mod_cast hx₂_eq
        have hm2 : ((finProdFinEquiv.symm x₂).1.val : ℤ) % (p₀ : ℤ) =
            ((h'.1.val : ℤ) + s) % (p₀ : ℤ) := by
          have hs' : (finProdFinEquiv.symm x₂).1.val % p₀ = (h'.1.val + s) % p₀ := by
            rw [Nat.mod_eq_of_lt (finProdFinEquiv.symm x₂).1.isLt]; exact hs
          exact_mod_cast hs'
        have hmod : (((H v).2.val : ℤ) - ((s : ℤ) + (finProdFinEquiv.symm x₂).2.val)) % (p₀ : ℤ) = 0 := by
          have : ((h'.1.val : ℤ) + (H v).2.val) % (p₀ : ℤ) =
              ((h'.1.val : ℤ) + s + (finProdFinEquiv.symm x₂).2.val) % (p₀ : ℤ) := by
            rw [hstart_eq] at hm1
            rw [← hm1, Int.add_emod, hm2, ← Int.add_emod]
          have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp this)
          exact Int.emod_eq_zero_of_dvd (by convert hd using 1; ring)
        have hdvd := Int.dvd_of_emod_eq_zero hmod
        have heq_val : (H v).2.val = s + (finProdFinEquiv.symm x₂).2.val := by
          have h1 : (H v).2.val < p₀ := by omega
          have h2 : s + (finProdFinEquiv.symm x₂).2.val < p₀ := by
            dsimp only at hslen; omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd); omega
          · have := Int.le_of_dvd (by omega) hdvd; omega
        dsimp only at hslen; omega
      omega
    have hHeq : H v = h' := Prod.ext hstart_eq hlen_eq
    rw [hHeq]; exact hh'_adj
  refine ⟨{
    map := fun v => finProdFinEquiv (H v)
    map_adj := fun u v huv => by
      obtain ⟨y, hy⟩ := (bicliqueAdj_adj_iff D_l _ _).mp (φ.map_adj u v huv)
      simp only [Finset.mem_inter] at hy
      have h1 := hH_indep u y hy.1
      have h2 := (hH_spec v).1 y hy.2
      simp only [cyclicIntervalHost, Equiv.symm_apply_apply]
      exact cyclicIntAdj_mono_right h1 h2
  }⟩

/-- **Unconditional Descent Through Depth `k ≤ q` (`V47` §3):**
    For all `q ≥ 2` and `k ≤ q`, no probability law on `hostTower q hq k` passes the strict `1/q`-test! -/
theorem hostTower_no_strict_test_le_q {q : ℕ} (hq : 2 ≤ q) :
    ∀ k : ℕ, k ≤ q →
      ∀ w : Fin (hostTowerCard q hq k) → ℝ,
        ¬PassesStrictTest (hostTower q hq k).adjMat (1 / (q : ℝ)) w := by
  intro k hkq w hw
  -- Restrict to a minimal strict support `S` (size `m > 0`), which has no sinks and no sources!
  obtain ⟨S, hS_ne, hmin⟩ := exists_minimal_strict_support (hostTower q hq k) hw
  let emb : Fin S.card → Fin (hostTowerCard q hq k) := fun i => (S.equivFin.symm i).1
  let F := inducedDigraph (hostTower q hq k) emb
  -- Lift `F → G_k` down to `F → D_{k+1}` by induction on `k` using `Eq. 3` and cyclic hulls!
  have hstep : ∀ (t : ℕ), t ≤ q → ∀ (m : ℕ) (H : OrientedDigraph m),
      (∀ v : Fin m, ∃ u : Fin m, H.adj v u = true) →
      (∀ v : Fin m, ∃ u : Fin m, H.adj u v = true) →
      Nonempty (DigraphHom H (hostTower q hq t)) →
      Nonempty (DigraphHom H (cyclicIntervalHost q (t + 1) hq)) := by
    intro t
    induction t with
    | zero =>
        intro _ m H _ _ ⟨φ⟩
        refine ⟨{
          map := fun v => finProdFinEquiv (φ.map v, ⟨0, by omega⟩)
          map_adj := fun u v huv => by
            have ha := φ.map_adj u v huv
            simp only [cyclicIntervalHost, Equiv.symm_apply_apply, cyclicIntAdj,
              decide_eq_true_eq]
            simp only [hostTower, hostTowerSigma, baseHost, decide_eq_true_eq] at ha
            have hu : (φ.map u).val < 2 * q + 1 := (φ.map u).isLt
            have hv : (φ.map v).val < 2 * q + 1 := (φ.map v).isLt
            rcases ha with h1 | h2
            · refine ⟨1, by omega, ?_, by change 0 + 1 + 1 ≤ 1 + (0 + 1); omega⟩
              have hge : (φ.map v).val + (2 * q + 1) ≥ (φ.map u).val := by omega
              have hz : (((φ.map v).val + (2 * q + 1) - (φ.map u).val : ℕ) : ℤ) %
                  ((2 * q + 1 : ℕ) : ℤ) = 1 := by exact_mod_cast h1
              push_cast [Nat.cast_sub hge] at hz
              have hmod1 : (((φ.map v).val : ℤ) + (2 * (q : ℤ) + 1) - (φ.map u).val) %
                  (2 * (q : ℤ) + 1) = (1 : ℤ) % (2 * (q : ℤ) + 1) := by
                rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega)]; exact hz
              have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod1)
              exact Int.emod_eq_zero_of_dvd (by
                push_cast; convert dvd_sub hd (dvd_refl (2 * (q : ℤ) + 1)) using 1; ring)
            · refine ⟨2, by omega, ?_, by change 0 + 1 + 1 ≤ 2 + (0 + 1); omega⟩
              have hge : (φ.map v).val + (2 * q + 1) ≥ (φ.map u).val := by omega
              have hz : (((φ.map v).val + (2 * q + 1) - (φ.map u).val : ℕ) : ℤ) %
                  ((2 * q + 1 : ℕ) : ℤ) = 2 := by exact_mod_cast h2
              push_cast [Nat.cast_sub hge] at hz
              have hmod2 : (((φ.map v).val : ℤ) + (2 * (q : ℤ) + 1) - (φ.map u).val) %
                  (2 * (q : ℤ) + 1) = (2 : ℤ) % (2 * (q : ℤ) + 1) := by
                rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 2) (by omega)]; exact hz
              have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod2)
              exact Int.emod_eq_zero_of_dvd (by
                push_cast; convert dvd_sub hd (dvd_refl (2 * (q : ℤ) + 1)) using 1; ring)
        }⟩
    | succ t ih =>
        intro htq m H hns hnsr ⟨φ⟩
        obtain ⟨ψ⟩ := (lineDigraph_hom_iff_bicliqueAdj_hom H (hostTower q hq t)).mpr ⟨φ⟩
        -- `lineDigraph H` also has no sinks and no sources!
        let eA : Fin (arcCard H) ≃ ArcType H := (Fintype.equivFin _).symm
        have hl_ns : ∀ a : Fin (arcCard H), ∃ b : Fin (arcCard H), (lineDigraph H).adj a b = true := by
          intro a
          obtain ⟨w, hw⟩ := hns (eA a).1.2
          refine ⟨eA.symm ⟨((eA a).1.2, w), hw⟩, ?_⟩
          unfold lineDigraph; rw [decide_eq_true_eq]
          change (eA a).1.2 = (eA (eA.symm ⟨((eA a).1.2, w), hw⟩)).1.1
          rw [eA.apply_symm_apply]
        have hl_nsr : ∀ a : Fin (arcCard H), ∃ b : Fin (arcCard H), (lineDigraph H).adj b a = true := by
          intro a
          obtain ⟨w, hw⟩ := hnsr (eA a).1.1
          refine ⟨eA.symm ⟨(w, (eA a).1.1), hw⟩, ?_⟩
          unfold lineDigraph; rw [decide_eq_true_eq]
          change (eA (eA.symm ⟨(w, (eA a).1.1), hw⟩)).1.2 = (eA a).1.1
          rw [eA.apply_symm_apply]
        obtain ⟨χ⟩ := ih (by omega) (arcCard H) (lineDigraph H) hl_ns hl_nsr ⟨ψ⟩
        obtain ⟨ρ⟩ := (lineDigraph_hom_iff_bicliqueAdj_hom H (cyclicIntervalHost q (t + 1) hq)).mp ⟨χ⟩
        exact bicliqueAdj_cyclicIntervalHost_hom_succ hq (by omega) (by omega) H hns hnsr ρ
  -- Extract strict law on `F`, show `F` has no sinks, pass to terminal SCC (no sinks & no sources)!
  have ⟨u, hu_nn, hu_pos⟩ := hmin.1
  have hsum_pos : 0 < ∑ i : Fin S.card, u i := by
    by_contra hle; push Not at hle
    have hz : ∀ i, u i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hu_nn j).mp
        (le_antisymm hle (Finset.sum_nonneg fun j _ => hu_nn j)) i (Finset.mem_univ i)
    have := hu_pos ⟨0, hS_ne.card_pos⟩; simp [Matrix.mulVec, dotProduct, hz] at this
  let wF : Fin S.card → ℝ := fun i => u i / ∑ j, u j
  have hwF : PassesStrictTest F.adjMat (1 / (q : ℝ)) wF := by
    refine ⟨⟨fun i => div_nonneg (hu_nn i) (le_of_lt hsum_pos),
      by rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]⟩, fun i _ => ?_⟩
    have hi := hu_pos i
    have hrew : ((inducedDigraph (hostTower q hq k) (fun a => (S.equivFin.symm a).1)).adjMat -
        (1 / (q : ℝ)) • allOnesMat S.card).mulVec u i =
      (∑ j : Fin S.card, F.adjMat i j * u j) - (1 / (q : ℝ)) * ∑ j : Fin S.card, u j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    have hi' : (1 / (q : ℝ)) * ∑ j : Fin S.card, u j < ∑ j : Fin S.card, F.adjMat i j * u j := by
      linarith [hrew ▸ hi]
    have hdiv : (F.adjMat.mulVec wF) i =
        (∑ j : Fin S.card, F.adjMat i j * u j) / ∑ a, u a := by
      simp only [Matrix.mulVec, dotProduct, wF]
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiv, lt_div_iff₀ hsum_pos]; linarith
  -- Take a minimal closed nonempty set `T` (terminal SCC) in `F`.
  let Closed (T : Finset (Fin S.card)) : Prop :=
    T.Nonempty ∧ ∀ i ∈ T, ∀ j : Fin S.card, F.adj i j = true → j ∈ T
  have hexC : ∃ c : ℕ, ∃ T : Finset (Fin S.card), T.card = c ∧ Closed T :=
    ⟨S.card, Finset.univ, by simp, ⟨⟨⟨0, hS_ne.card_pos⟩, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  classical
  obtain ⟨T, hTc, hT_ne, hT_closed⟩ := Nat.find_spec hexC
  have hT_sc : ∀ i ∈ T, ∀ j ∈ T, ∃ d : ℕ, 1 ≤ d ∧ F.hasWalk d i j := by
    intro i hi j hj
    let R : Finset (Fin S.card) := Finset.univ.filter fun v => ∃ d : ℕ, 1 ≤ d ∧ F.hasWalk d i v
    have hR_sub : R ⊆ T := by
      intro v hv
      obtain ⟨d, hd, hwv⟩ := (Finset.mem_filter.mp hv).2
      have hwalk_T : ∀ (t : ℕ) (a b : Fin S.card), a ∈ T → F.hasWalk t a b → b ∈ T := by
        intro t; induction t with
        | zero => intro a b ha h; exact h ▸ ha
        | succ t ih => intro a b ha ⟨c, hac, hcb⟩; exact ih c b (hT_closed a ha c hac) hcb
      exact hwalk_T d i v hi hwv
    have hR_ne : R.Nonempty := by
      have hi_out := hwF.2 i (by
        have hi0 := hu_pos i
        have : 0 < wF i := by
          -- Every vertex of a minimal strict support has `u i > 0`.
          by_contra hle; push Not at hle
          have hui : u i = 0 := by
            have := le_antisymm hle (div_nonneg (hu_nn i) (le_of_lt hsum_pos))
            have := (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hsum_pos); exact this
          exact absurd (by
            have hT' : (Finset.univ.erase i).Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
              have hcard1 : S.card = 1 := by
                have := Finset.card_erase_of_mem (Finset.mem_univ i)
                rw [he, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
                have := i.isLt; omega
              have h0 : ((F.adjMat - (1 / (q : ℝ)) • allOnesMat S.card).mulVec u) i = 0 := by
                simp only [Matrix.mulVec, dotProduct]
                refine Finset.sum_eq_zero fun c _ => ?_
                have : c = i := Fin.ext (by have := c.isLt; have := i.isLt; omega)
                rw [this, hui, mul_zero]
              linarith [hu_pos i]
            exact hmin.no_proper_witness (Finset.univ.erase i) hT'
              (fun h => Finset.notMem_erase i _ (h ▸ Finset.mem_univ i)) u (fun x _ => hu_nn x) (fun x _ => by
                have heq : ∑ c ∈ Finset.univ.erase i, (F.adjMat - (1 / (q : ℝ)) • allOnesMat S.card) x c * u c =
                    ((F.adjMat - (1 / (q : ℝ)) • allOnesMat S.card).mulVec u) x := by
                  simp only [Matrix.mulVec, dotProduct]
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp [hui]
                rw [heq]; exact hu_pos x)) not_false
        exact this)
      rw [adjMat_mulVec_eq_outNbrs] at hi_out
      have : (F.outNbrs i).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he, Finset.sum_empty] at hi_out; linarith [show (0 : ℝ) < 1 / (q : ℝ) by positivity]
      obtain ⟨v, hv⟩ := this
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, v, (Finset.mem_filter.mp hv).2, rfl⟩⟩
    have hR_closed : Closed R := ⟨hR_ne, fun a ha b hab => by
      obtain ⟨d, hd, hwv⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d + 1, by omega,
        F.hasWalk_trans hwv ⟨b, hab, rfl⟩⟩⟩
    have hR_eq : R = T := by
      by_contra hne
      have hlt : R.card < Nat.find hexC := by
        rw [← hTc]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR_sub, fun h => hne h⟩)
      exact Nat.find_min hexC hlt ⟨R, rfl, hR_closed⟩
    exact (Finset.mem_filter.mp (show j ∈ R from hR_eq ▸ hj)).2
  -- Restrict to `T`: strongly connected ⇒ no sinks and no sources!
  let embT : Fin T.card → Fin S.card := fun i => (T.equivFin.symm i).1
  let H := inducedDigraph F embT
  have hH_ns : ∀ v : Fin T.card, ∃ u : Fin T.card, H.adj v u = true := by
    intro v
    obtain ⟨d, hd, hwv⟩ := hT_sc (embT v) (T.equivFin.symm v).2 (embT v) (T.equivFin.symm v).2
    cases d with
    | zero => omega
    | succ d' =>
        rcases hwv with ⟨z, hvz, _⟩
        exact ⟨T.equivFin ⟨z, hT_closed _ (T.equivFin.symm v).2 z hvz⟩, by simpa [H, inducedDigraph, embT] using hvz⟩
  have hH_nsr : ∀ v : Fin T.card, ∃ u : Fin T.card, H.adj u v = true := by
    intro v
    obtain ⟨d, hd, hwv⟩ := hT_sc (embT v) (T.equivFin.symm v).2 (embT v) (T.equivFin.symm v).2
    have hlast : ∀ (t : ℕ) (a b : Fin S.card), a ∈ T → 1 ≤ t → F.hasWalk t a b →
        ∃ c ∈ T, F.adj c b = true := by
      intro t; induction t with
      | zero => intro _ _ _ h _; omega
      | succ t ih =>
          intro a b ha _ ⟨z, haz, hzb⟩
          cases t with
          | zero => change z = b at hzb; subst hzb; exact ⟨a, ha, haz⟩
          | succ t' => exact ih z b (hT_closed a ha z haz) (by omega) hzb
    obtain ⟨c, hcT, hcv⟩ := hlast d _ _ (T.equivFin.symm v).2 hd hwv
    exact ⟨T.equivFin ⟨c, hcT⟩, by simpa [H, inducedDigraph, embT] using hcv⟩
  have hH_hom : Nonempty (DigraphHom H (hostTower q hq k)) :=
    ⟨{ map := fun v => emb (embT v), map_adj := fun _ _ h => h }⟩
  obtain ⟨φ⟩ := hstep k hkq T.card H hH_ns hH_nsr hH_hom
  -- Restrict `wF` to `T` and push forward along `φ` into `D_{k+1}`!
  have hwF_pos : ∀ i : Fin S.card, 0 < wF i := by
    intro i; by_contra hle; push Not at hle
    have hui : u i = 0 := (div_eq_zero_iff.mp (le_antisymm hle
      (div_nonneg (hu_nn i) (le_of_lt hsum_pos)))).resolve_right (ne_of_gt hsum_pos)
    have hT' : (Finset.univ.erase i).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hcard1 : S.card = 1 := by
        have := Finset.card_erase_of_mem (Finset.mem_univ i)
        rw [he, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
        have := i.isLt; omega
      have h0 : ((F.adjMat - (1 / (q : ℝ)) • allOnesMat S.card).mulVec u) i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun c _ => ?_
        have : c = i := Fin.ext (by have := c.isLt; have := i.isLt; omega)
        rw [this, hui, mul_zero]
      linarith [hu_pos i]
    exact hmin.no_proper_witness (Finset.univ.erase i) hT'
      (fun h => Finset.notMem_erase i _ (h ▸ Finset.mem_univ i)) u (fun x _ => hu_nn x) (fun x _ => by
        have heq : ∑ c ∈ Finset.univ.erase i, (F.adjMat - (1 / (q : ℝ)) • allOnesMat S.card) x c * u c =
            ((F.adjMat - (1 / (q : ℝ)) • allOnesMat S.card).mulVec u) x := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp [hui]
        rw [heq]; exact hu_pos x)
  have hsumT_pos : 0 < ∑ j ∈ T, wF j := Finset.sum_pos (fun j _ => hwF_pos j) hT_ne
  let wH : Fin T.card → ℝ := fun v => wF (embT v) / ∑ j ∈ T, wF j
  have hwH : PassesStrictTest H.adjMat (1 / (q : ℝ)) wH := by
    refine ⟨⟨fun v => div_nonneg (le_of_lt (hwF_pos _)) (le_of_lt hsumT_pos), by
      dsimp [wH]; rw [← Finset.sum_div]
      have h1 : ∑ v : Fin T.card, wF (embT v) = ∑ j ∈ T, wF j := by
        rw [← Finset.sum_coe_sort T wF]; exact Equiv.sum_comp T.equivFin.symm (fun x : T => wF x.1)
      rw [h1, div_self (ne_of_gt hsumT_pos)]⟩, fun v _ => ?_⟩
    have hst := hwF.2 (embT v) (hwF_pos _)
    rw [adjMat_mulVec_eq_outNbrs] at hst
    rw [adjMat_mulVec_eq_outNbrs]
    have hle_sum : ∑ j ∈ F.outNbrs (embT v), wF j = ∑ v' ∈ H.outNbrs v, wF (embT v') := by
      refine Finset.sum_bij (fun j hj => T.equivFin ⟨j, hT_closed _ (T.equivFin.symm v).2 j
          (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [H, inducedDigraph, embT] using (Finset.mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ heq; exact congrArg Subtype.val (T.equivFin.injective heq)
      · intro v' hv'; exact ⟨embT v', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hv').2⟩, by simp [embT]⟩
      · intro j _; simp [embT]
    have hsumT_le : ∑ j ∈ T, wF j ≤ 1 := by
      rw [← hwF.1.2]; exact Finset.sum_le_univ_sum_of_nonneg hwF.1.1
    dsimp [wH]; rw [← Finset.sum_div, ← hle_sum, lt_div_iff₀ hsumT_pos]
    nlinarith [show (0 : ℝ) < 1 / (q : ℝ) by positivity]
  exact cyclicIntervalHost_no_strict_test hq (by omega) _ (hwH.pushforward φ)

/-! ### Part 4 — Forced Nonreal `O(1/q)` Spectral Mode (`V47` §5, Eqs. 12–13) -/

/-- Cesàro polynomial `T_r(z) = (1 + z + ... + z^{r-1}) / r`. -/
noncomputable def fejerT (r : ℕ) (z : ℂ) : ℂ :=
  (∑ j ∈ Finset.range r, z ^ j) / (r : ℂ)

/-- Companion Fejér tail polynomial `H_r(z) = ∑_{j=2}^{r-1} (1 - j/r) z^j`. -/
noncomputable def fejerH (r : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico 2 r, (1 - (j : ℂ) / (r : ℂ)) * z ^ j

/-- **Fejér-like complex unit-disk inequality `Eq. (13)` (`V47` §5):**
    For `r ≥ 1` and `‖z‖ ≤ 1`, `r ‖z T_r(z)‖² ≤ 8 ‖z‖² + 2 Re H_r(z)`. -/
theorem fejer_disk_ineq {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (r : ℝ) * ‖z * fejerT r z‖ ^ 2 ≤ 8 * ‖z‖ ^ 2 + 2 * (fejerH r z).re := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  by_cases hhalf : ‖z‖ < 1 / 2
  · have hT_le : ‖fejerT r z‖ ≤ 2 / (r : ℝ) := by
      dsimp [fejerT]; rw [norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hrR)
      calc ‖∑ j ∈ Finset.range r, z ^ j‖
          ≤ ∑ j ∈ Finset.range r, ‖z ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range r, ‖z‖ ^ j := by simp [norm_pow]
        _ ≤ ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hhalf) j
        _ ≤ 2 := by
            have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
              intro n; induction n with
              | zero => simp
              | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
            rw [hgeom r]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity]
    have hH_le : ‖fejerH r z‖ ≤ 2 * ‖z‖ ^ 2 := by
      dsimp [fejerH]
      calc ‖∑ j ∈ Finset.Ico 2 r, (1 - (j : ℂ) / (r : ℂ)) * z ^ j‖
          ≤ ∑ j ∈ Finset.Ico 2 r, ‖(1 - (j : ℂ) / (r : ℂ)) * z ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico 2 r, ‖z‖ ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul, norm_pow]
            have hjr : j ≤ r := le_of_lt (Finset.mem_Ico.mp hj).2
            have hc : ‖(1 - (j : ℂ) / (r : ℂ))‖ ≤ 1 := by
              have hval : (1 - (j : ℂ) / (r : ℂ)) = ((((r - j : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ) := by
                push_cast [Nat.cast_sub hjr]; field_simp [hrC]
              rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              rw [div_le_one hrR]; exact_mod_cast Nat.sub_le r j
            nlinarith [pow_nonneg (norm_nonneg z) j]
        _ ≤ ‖z‖ ^ 2 * ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            calc ∑ j ∈ Finset.Ico 2 r, ‖z‖ ^ j
                = ∑ k ∈ Finset.range (r - 2), ‖z‖ ^ (k + 2) := by
                    refine Finset.sum_bij (fun j _ => j - 2)
                      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
                      (fun a ha b hb h => by
                        have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
                      (fun k hk => ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega,
                        by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
                      (fun j hj => by have := (Finset.mem_Ico.mp hj).1; rw [show j - 2 + 2 = j by omega])
              _ ≤ ∑ k ∈ Finset.range (r - 2), ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ k := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    rw [pow_add, mul_comm (‖z‖ ^ k)]
                    exact mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hhalf) k) (sq_nonneg _)
              _ ≤ ∑ k ∈ Finset.range r, ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ k :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                      (fun _ _ _ => by positivity)
        _ ≤ 2 * ‖z‖ ^ 2 := by
            have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
              intro n; induction n with
              | zero => simp
              | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
            rw [hgeom r]; nlinarith [sq_nonneg ‖z‖, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity]
    have hre_ge : -2 * ‖z‖ ^ 2 ≤ (fejerH r z).re := by
      have := neg_abs_le (fejerH r z).re
      have := Complex.abs_re_le_norm (fejerH r z)
      linarith
    have hT_sq : (r : ℝ) * ‖z * fejerT r z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have h1 : ‖fejerT r z‖ ^ 2 ≤ (2 / (r : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hT_le 2
      have h2 : (r : ℝ) * (2 / (r : ℝ)) ^ 2 ≤ 4 := by
        have h1r : (1 : ℝ) ≤ r := by exact_mod_cast hr
        field_simp [ne_of_gt hrR]; nlinarith
      calc (r : ℝ) * (‖z‖ ^ 2 * ‖fejerT r z‖ ^ 2)
          = ‖z‖ ^ 2 * ((r : ℝ) * ‖fejerT r z‖ ^ 2) := by ring
        _ ≤ ‖z‖ ^ 2 * ((r : ℝ) * (2 / (r : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (le_of_lt hrR)) (sq_nonneg _)
        _ ≤ ‖z‖ ^ 2 * 4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = 4 * ‖z‖ ^ 2 := by ring
    linarith
  · push Not at hhalf
    -- For `‖z‖ ≥ 1/2`, use `r ‖T_r z‖² ≤ 1 + 2 Re(∑_{j=1}^{r-1} (1-j/r) z^j) ≤ 1 + 2‖z‖ + 2 Re H_r(z)`.
    have hfejer_le : (r : ℝ) * ‖fejerT r z‖ ^ 2 ≤
        1 + 2 * (∑ j ∈ Finset.Ico 1 r, (1 - (j : ℂ) / (r : ℂ)) * z ^ j).re := by
      have haux : ∀ n : ℕ, ‖∑ t ∈ Finset.range n, z ^ t‖ ^ 2 +
          (1 - ‖z‖ ^ 2) * (∑ j ∈ Finset.Ico 1 n, ‖∑ t ∈ Finset.range j, z ^ t‖ ^ 2) =
          (n : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 n, ((n - j : ℕ) : ℝ) * (z ^ j).re := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
            cases n with
            | zero => simp
            | succ m =>
                set S := ∑ t ∈ Finset.range (m + 1), z ^ t
                have hS_shift : ∑ t ∈ Finset.range (m + 2), z ^ t = 1 + z * S := by
                  rw [Finset.sum_range_succ', pow_zero, add_comm]
                  congr 1; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']
                have hIco_step : ∑ j ∈ Finset.Ico 1 (m + 2), ‖∑ t ∈ Finset.range j, z ^ t‖ ^ 2 =
                    (∑ j ∈ Finset.Ico 1 (m + 1), ‖∑ t ∈ Finset.range j, z ^ t‖ ^ 2) + ‖S‖ ^ 2 := by
                  rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
                have hnorm_shift : ‖1 + z * S‖ ^ 2 = 1 + ‖z‖ ^ 2 * ‖S‖ ^ 2 + 2 * (z * S).re := by
                  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                      ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
                      Complex.normSq_mul]
                  simp [Complex.mul_re]
                have hre_shift : (z * S).re = ∑ j ∈ Finset.Ico 1 (m + 2), (z ^ j).re := by
                  have hmul : z * S = ∑ t ∈ Finset.range (m + 1), z ^ (t + 1) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']
                  rw [hmul, Complex.re_sum]
                  refine Finset.sum_bij (fun t _ => t + 1)
                    (fun t ht => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)
                    (fun _ _ _ _ h => by omega)
                    (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
                      by have := Finset.mem_Ico.mp hj; omega⟩)
                    (fun _ _ => rfl)
                have hrhs_step : ∑ j ∈ Finset.Ico 1 (m + 2), ((m + 2 - j : ℕ) : ℝ) * (z ^ j).re =
                    (∑ j ∈ Finset.Ico 1 (m + 1), ((m + 1 - j : ℕ) : ℝ) * (z ^ j).re) +
                    ∑ j ∈ Finset.Ico 1 (m + 2), (z ^ j).re := by
                  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
                      Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
                  have heq : ∑ j ∈ Finset.Ico 1 (m + 1), ((m + 2 - j : ℕ) : ℝ) * (z ^ j).re =
                      (∑ j ∈ Finset.Ico 1 (m + 1), ((m + 1 - j : ℕ) : ℝ) * (z ^ j).re) +
                      (∑ j ∈ Finset.Ico 1 (m + 1), (z ^ j).re) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j hj => ?_
                    have hjlt := (Finset.mem_Ico.mp hj).2
                    have hsub : ((m + 2 - j : ℕ) : ℝ) = ((m + 1 - j : ℕ) : ℝ) + 1 := by
                      exact_mod_cast (show m + 2 - j = (m + 1 - j) + 1 by omega)
                    rw [hsub]; ring
                  rw [heq]; have : ((m + 2 - (m + 1) : ℕ) : ℝ) = 1 := by norm_num
                  rw [this]; ring
                rw [hS_shift, hnorm_shift, hIco_step, hre_shift, hrhs_step]
                push_cast at ih ⊢; linarith
      have hnn : 0 ≤ (1 - ‖z‖ ^ 2) * ∑ j ∈ Finset.Ico 1 r, ‖∑ t ∈ Finset.range j, z ^ t‖ ^ 2 :=
        mul_nonneg (by nlinarith [norm_nonneg z]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsum_re : (∑ j ∈ Finset.Ico 1 r, (1 - (j : ℂ) / (r : ℂ)) * z ^ j).re =
          (∑ j ∈ Finset.Ico 1 r, ((r - j : ℕ) : ℝ) * (z ^ j).re) / (r : ℝ) := by
        rw [Complex.re_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j ≤ r := le_of_lt (Finset.mem_Ico.mp hj).2
        have hcoef : (1 - (j : ℂ) / (r : ℂ)) = ((((r - j : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ) := by
          push_cast [Nat.cast_sub hjr]; field_simp [hrC]
        rw [hcoef, Complex.re_ofReal_mul]; ring
      have hnormT : (r : ℝ) * ‖fejerT r z‖ ^ 2 = ‖∑ t ∈ Finset.range r, z ^ t‖ ^ 2 / (r : ℝ) := by
        dsimp [fejerT]; rw [norm_div, Complex.norm_natCast, div_pow]; field_simp [ne_of_gt hrR]
      rw [hsum_re, hnormT]
      have hle_raw : ‖∑ t ∈ Finset.range r, z ^ t‖ ^ 2 ≤
          (r : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 r, ((r - j : ℕ) : ℝ) * (z ^ j).re := by linarith [haux r]
      have hdiv := div_le_div_of_nonneg_right hle_raw (le_of_lt hrR)
      field_simp [ne_of_gt hrR] at hdiv ⊢
      linarith
    have hsplit_H : (∑ j ∈ Finset.Ico 1 r, (1 - (j : ℂ) / (r : ℂ)) * z ^ j).re ≤
        ‖z‖ + (fejerH r z).re := by
      by_cases hr1 : r = 1
      · subst hr1; simp [fejerH]
      · have : Finset.Ico 1 r = insert 1 (Finset.Ico 2 r) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert (by simp), Complex.add_re, pow_one, Nat.cast_one]
        change ((1 - 1 / (r : ℂ)) * z).re + (fejerH r z).re ≤ ‖z‖ + (fejerH r z).re
        have hc : ‖(1 - 1 / (r : ℂ))‖ ≤ 1 := by
          have hval : (1 - 1 / (r : ℂ)) = ((((r - 1 : ℕ) : ℝ) / (r : ℝ) : ℝ) : ℂ) := by
            push_cast [Nat.cast_sub hr]; field_simp [hrC]
          rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one hrR]
          exact_mod_cast Nat.sub_le r 1
        have hre : ((1 - 1 / (r : ℂ)) * z).re ≤ ‖z‖ := by
          calc ((1 - 1 / (r : ℂ)) * z).re ≤ ‖(1 - 1 / (r : ℂ)) * z‖ := Complex.re_le_norm _
            _ = ‖1 - 1 / (r : ℂ)‖ * ‖z‖ := norm_mul _ _
            _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
            _ = ‖z‖ := one_mul _
        linarith
    have hzT : ‖z * fejerT r z‖ ^ 2 ≤ ‖fejerT r z‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖fejerT r z‖, hsq]
    have h12 : 1 + 2 * ‖z‖ ≤ 8 * ‖z‖ ^ 2 := by nlinarith
    nlinarith

/-- Schur triangularization trace-and-Frobenius lemma for complex matrices:
    there exists a multiset `Λ` of `h` complex numbers (the roots of `M.charpoly`) such that
    `(M ^ j).trace = (Λ.map (· ^ j)).sum` for all `j` and `∑_{λ ∈ Λ} ‖λ‖² ≤ ∑_{i,j} ‖M i j‖²`. -/
lemma complex_matrix_eigen_trace_and_frob {h : ℕ} (M : Matrix (Fin h) (Fin h) ℂ) :
    ∃ Λ : Multiset ℂ,
      Λ = M.charpoly.roots ∧
      Λ.card = h ∧
      (∀ j : ℕ, (M ^ j).trace = (Λ.map (· ^ j)).sum) ∧
      (Λ.map (fun z => ‖z‖ ^ 2)).sum ≤ ∑ i : Fin h, ∑ j : Fin h, ‖M i j‖ ^ 2 := by
  have hschur : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      ∃ (U : Matrix (Fin n) (Fin n) ℂ) (T : Matrix (Fin n) (Fin n) ℂ),
        U.conjTranspose * U = 1 ∧
        U * U.conjTranspose = 1 ∧
        A = U * T * U.conjTranspose ∧
        ∀ i j : Fin n, j < i → T i j = 0 := by
    intro n; induction n with
    | zero =>
        intro A
        exact ⟨1, 0, by simp, by simp, by ext i; exact i.elim0, fun i => i.elim0⟩
    | succ n ih =>
        intro A
        -- Find a complex eigenvalue `μ` and nonzero eigenvector `v` of `A`.
        have hdeg : A.charpoly.natDegree = n + 1 := by
          simp [Matrix.charpoly_natDegree_eq_dim A]
        obtain ⟨μ, hμ_root⟩ := IsAlgClosed.exists_root A.charpoly (by
          intro hd
          have hd_eq := Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (Matrix.charpoly_monic A))
          rw [hd, hdeg] at hd_eq
          exact absurd (by exact_mod_cast hd_eq : (0 : ℕ) = n + 1) (Nat.succ_ne_zero n).symm)
        have hdet : (A - μ • 1).det = 0 := by
          have hr : A.charpoly.eval μ = 0 := Polynomial.IsRoot.def.mp hμ_root
          have hmap : (Polynomial.evalRingHom μ).mapMatrix A.charmatrix = μ • 1 - A := by
            ext i j; simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs <;> simp
          have hchar : (μ • 1 - A).det = 0 := by
            rw [← hmap, ← RingHom.map_det]; exact hr
          have hneg : A - μ • 1 = -(μ • 1 - A) := by ext i j; simp
          rw [hneg, Matrix.det_neg, hchar, mul_zero]
        obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
        have hAv : A.mulVec v = μ • v := by
          have : A.mulVec v - μ • v = 0 := by
            simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv_eq
          exact sub_eq_zero.mp this
        -- Normalize `v` in `EuclideanSpace ℂ (Fin (n + 1))` and extend to an orthonormal basis.
        let vE : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 v
        have hvE_ne : vE ≠ 0 := fun h0 => hv_ne (by ext i; exact congrArg (fun x => x.ofLp i) h0)
        let e0 : EuclideanSpace ℂ (Fin (n + 1)) := (‖vE‖⁻¹ : ℂ) • vE
        have he0_norm : ‖e0‖ = 1 := by
          simp [e0, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvE_ne)]
        have horth : Orthonormal ℂ (({0} : Set (Fin (n + 1))).domRestrict (fun _ => e0)) :=
          ⟨fun _ => he0_norm, fun i j hne => absurd (Subtype.ext (i.2.trans j.2.symm)) hne⟩
        have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = Fintype.card (Fin (n + 1)) := by
          rw [finrank_euclideanSpace_fin, Fintype.card_fin]
        obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
          (v := fun _ : Fin (n + 1) => e0) hcard
        have hb0 : b 0 = e0 := hb 0 rfl
        let U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => (b j).ofLp i
        have hU₁_left : U₁.conjTranspose * U₁ = 1 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U₁, Matrix.of_apply,
            Matrix.one_apply]
          have hinner : @inner ℂ (EuclideanSpace ℂ (Fin (n + 1))) _ (b i) (b j) =
              if i = j then 1 else 0 := by
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
            · rw [ite_eq_right hij, b.orthonormal.2 hij]
          rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
          simpa [dotProduct, mul_comm] using hinner
        have hU₁_right : U₁ * U₁.conjTranspose = 1 := mul_eq_one_comm.mp hU₁_left
        let B := U₁.conjTranspose * A * U₁
        have hB_col0 : ∀ i : Fin (n + 1), B i 0 = if i = 0 then μ else 0 := by
          intro i
          have hAe0 : A.mulVec e0.ofLp = μ • e0.ofLp := by
            change A.mulVec ((‖vE‖⁻¹ : ℂ) • v) = μ • ((‖vE‖⁻¹ : ℂ) • v)
            rw [Matrix.mulVec_smul, hAv, smul_comm]
          have hU1_col0 : ∀ k : Fin (n + 1), U₁ k 0 = e0.ofLp k := fun k => by simp [U₁, hb0]
          have hAU1 : ∀ k : Fin (n + 1), (A * U₁) k 0 = μ * e0.ofLp k := fun k => by
            rw [Matrix.mul_apply]
            have := congrFun hAe0 k
            simpa [Matrix.mulVec, dotProduct, hU1_col0] using this
          rw [show B = U₁.conjTranspose * (A * U₁) by dsimp [B]; rw [Matrix.mul_assoc],
            Matrix.mul_apply]
          have hsum : ∑ k : Fin (n + 1), U₁.conjTranspose i k * (A * U₁) k 0 =
              μ * (U₁.conjTranspose * U₁) i 0 := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hAU1, hU1_col0]; ring
          rw [hsum, hU₁_left, Matrix.one_apply]; split_ifs <;> ring
        let B' : Matrix (Fin n) (Fin n) ℂ := B.submatrix Fin.succ Fin.succ
        obtain ⟨U₂, T₂, hU₂L, hU₂R, hB'_eq, hT₂_ut⟩ := ih B'
        let U₂big : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U₂ i' j') j) i
        let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j =>
          Fin.cases (Fin.cases μ (fun j' => ∑ k' : Fin n, B 0 k'.succ * U₂ k' j') j)
            (fun i' => Fin.cases 0 (fun j' => T₂ i' j') j) i
        let U := U₁ * U₂big
        have hU₂bigL : U₂big.conjTranspose * U₂big = 1 := by
          ext i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₂big]
          · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₂big, (Fin.succ_ne_zero _).symm]
          · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₂big]
          · have := congrFun (congrFun hU₂L i') j'
            simpa [Matrix.mul_apply, Fin.sum_univ_succ, U₂big, Matrix.one_apply,
              Fin.succ_inj] using this
        have hU₂bigR : U₂big * U₂big.conjTranspose = 1 := mul_eq_one_comm.mp hU₂bigL
        refine ⟨U, T, ?_, ?_, ?_, ?_⟩
        · calc (U₁ * U₂big).conjTranspose * (U₁ * U₂big)
              = U₂big.conjTranspose * (U₁.conjTranspose * U₁) * U₂big := by
                  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hU₁_left, Matrix.mul_one, hU₂bigL]
        · calc (U₁ * U₂big) * (U₁ * U₂big).conjTranspose
              = U₁ * (U₂big * U₂big.conjTranspose) * U₁.conjTranspose := by
                  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hU₂bigR, Matrix.mul_one, hU₁_right]
        · have hB_eq : B = U₂big * T * U₂big.conjTranspose := by
            have hBT : B * U₂big = U₂big * T := by
              ext i j
              refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
              · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₂big, T, hB_col0]
              · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₂big, T, hB_col0]
              · simp [Matrix.mul_apply, Fin.sum_univ_succ, U₂big, T, hB_col0]
              · have hsub := congrFun (congrFun hB'_eq i') j'
                have hmul : B' * U₂ = U₂ * T₂ := by
                  calc B' * U₂ = (U₂ * T₂ * U₂.conjTranspose) * U₂ := by rw [← hB'_eq]
                    _ = U₂ * T₂ := by rw [Matrix.mul_assoc, hU₂L, Matrix.mul_one]
                have := congrFun (congrFun hmul i') j'
                simpa [Matrix.mul_apply, Fin.sum_univ_succ, U₂big, T, B'] using this
            calc B = B * (U₂big * U₂big.conjTranspose) := by rw [hU₂bigR, Matrix.mul_one]
              _ = (B * U₂big) * U₂big.conjTranspose := (Matrix.mul_assoc B U₂big U₂big.conjTranspose).symm
              _ = U₂big * T * U₂big.conjTranspose := by rw [hBT]
          calc A = (U₁ * U₁.conjTranspose) * A * (U₁ * U₁.conjTranspose) := by
                  rw [hU₁_right, Matrix.one_mul, Matrix.mul_one]
            _ = U₁ * B * U₁.conjTranspose := by simp [B, Matrix.mul_assoc]
            _ = U * T * U.conjTranspose := by
                  rw [hB_eq]; simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        · intro i j hji
          refine Fin.cases (fun h => by exact absurd h (Fin.not_lt_zero j)) (fun i' => ?_) i hji
          refine Fin.cases (fun _ => by simp [T]) (fun j' h => by
            simp only [T, Matrix.of_apply, Fin.cases_succ]
            exact hT₂_ut i' j' (Fin.succ_lt_succ_iff.mp h)) j
  obtain ⟨U, T, hUL, hUR, hM_eq, hT_ut⟩ := hschur h M
  have hchar_eq : M.charpoly = T.charpoly := by
    have h1 : M.charpoly = (U * (T * U⁻¹)).charpoly := by
      have hUinv : U.conjTranspose = U⁻¹ := (Matrix.inv_eq_right_inv hUR).symm
      rw [hM_eq, hUinv, Matrix.mul_assoc]
    have hU_det : IsUnit U.det := by
      have := congrArg Matrix.det hUR
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact isUnit_iff_exists_inv.mpr ⟨U.conjTranspose.det, this⟩
    rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hU_det, Matrix.mul_one]
  have hT_bt : T.BlockTriangular _root_.id := fun i j hji => hT_ut i j hji
  have hchar_prod : T.charpoly = ∏ i : Fin h, (Polynomial.X - Polynomial.C (T i i)) :=
    Matrix.charpoly_of_isUpperTriangular T hT_bt
  let Λ : Multiset ℂ := Finset.univ.val.map (fun i : Fin h => T i i)
  have hΛ_eq : Λ = M.charpoly.roots := by
    rw [hchar_eq, hchar_prod]
    rw [Polynomial.roots_prod]
    · simp [Λ]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (T i i)
  have hΛ_card : Λ.card = h := by simp [Λ]
  have htrace : ∀ j : ℕ, (M ^ j).trace = (Λ.map (· ^ j)).sum := by
    intro j
    have hpow : M ^ j = U * T ^ j * U.conjTranspose := by
      induction j with
      | zero => simp [hUR]
      | succ j ih =>
          rw [pow_succ, ih, hM_eq]
          calc (U * T ^ j * U.conjTranspose) * (U * T * U.conjTranspose)
              = U * T ^ j * (U.conjTranspose * U) * T * U.conjTranspose := by
                  simp only [Matrix.mul_assoc]
            _ = U * (T ^ j * T) * U.conjTranspose := by
                  rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U * T ^ (j + 1) * U.conjTranspose := by rw [← pow_succ]
    rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUL, Matrix.one_mul]
    have hTpow_diag : ∀ (k : ℕ) (i : Fin h), (T ^ k) i i = (T i i) ^ k := by
      intro k; induction k with
      | zero => intro i; simp
      | succ k ih =>
          intro i
          rw [pow_succ, Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · rw [ih i, pow_succ]
          · intro l _ hli
            rcases lt_or_gt_of_ne hli with hlt | hgt
            · have hTpow_ut : ∀ (m : ℕ) (a b : Fin h), b < a → (T ^ m) a b = 0 := by
                intro m; induction m with
                | zero => intro a b hba; simp [ne_of_gt hba]
                | succ m ihm =>
                    intro a b hba
                    rw [pow_succ, Matrix.mul_apply]
                    refine Finset.sum_eq_zero fun c _ => ?_
                    by_cases hca : c < a
                    · rw [ihm a c hca, zero_mul]
                    · rw [hT_ut c b (lt_of_lt_of_le hba (not_lt.mp hca)), mul_zero]
              rw [hTpow_ut k i l hlt, zero_mul]
            · rw [hT_ut l i hgt, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [Matrix.trace, Matrix.diag, hTpow_diag, Λ, Multiset.map_map, Function.comp_def]
    rfl
  have hfrob : (Λ.map (fun z => ‖z‖ ^ 2)).sum ≤ ∑ i : Fin h, ∑ j : Fin h, ‖M i j‖ ^ 2 := by
    have hT_frob : ∑ i : Fin h, ∑ j : Fin h, ‖T i j‖ ^ 2 =
        ∑ i : Fin h, ∑ j : Fin h, ‖M i j‖ ^ 2 := by
      have htr_eq : ∀ X : Matrix (Fin h) (Fin h) ℂ,
          ((X.conjTranspose * X).trace).re = ∑ i : Fin h, ∑ j : Fin h, ‖X i j‖ ^ 2 := by
        intro X
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [← htr_eq T, ← htr_eq M]
      congr 1
      have hMM : M.conjTranspose * M = U * (T.conjTranspose * T) * U.conjTranspose := by
        rw [hM_eq]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.conjTranspose U, hUL, Matrix.one_mul]
      rw [hMM, Matrix.trace_mul_comm (U * (T.conjTranspose * T)) U.conjTranspose,
        ← Matrix.mul_assoc, hUL, Matrix.one_mul]
    rw [← hT_frob]
    have hdiag : (Λ.map (fun z => ‖z‖ ^ 2)).sum = ∑ i : Fin h, ‖T i i‖ ^ 2 := by
      show ((Finset.univ.val.map fun i : Fin h => T i i).map fun z => ‖z‖ ^ 2).sum =
        (Finset.univ.val.map fun i : Fin h => ‖T i i‖ ^ 2).sum
      rw [Multiset.map_map]; rfl
    rw [hdiag]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg ‖T i j‖) (Finset.mem_univ i)
  exact ⟨Λ, hΛ_eq, hΛ_card, htrace, hfrob⟩

/-- **Forced Nonreal `O(1/q)` Spectral Mode (`V47` §5, Eq. 12):**
    For `QFree(q)` (`q ≥ 3`) with `A x = 1`, `x > 0`, `s = ∑ x_i ≤ q`, `P = A diag(x)`,
    and `r = (q - 2)/4 + 1`, `P` has a nonreal eigenvalue `λ` with
    `π/(2q) < |arg λ|` and `‖1 - λ‖ ≤ (2/r) * √(8s/r)`. -/
theorem qfree_forced_nonreal_mode {h q : ℕ} (hq : 3 ≤ q) (hh : 0 < h)
    (D : OrientedDigraph h) (hfree : ¬D.hasDirectedCycleLe q)
    (x : Fin h → ℝ) (hx_pos : ∀ i, 0 < x i)
    (hAx : ∀ i, (D.adjMat.mulVec x) i = 1)
    (_hs_le : ∑ i : Fin h, x i ≤ (q : ℝ)) :
    let P : Matrix (Fin h) (Fin h) ℝ := D.adjMat * Matrix.diagonal x
    let r : ℕ := (q - 2) / 4 + 1
    let s : ℝ := ∑ i : Fin h, x i
    ∃ lam : ℂ, lam ∈ (P.map Complex.ofReal).charpoly.roots ∧
      lam.im ≠ 0 ∧
      Real.pi / (2 * (q : ℝ)) < |lam.arg| ∧
      ‖1 - lam‖ ≤ (2 / (r : ℝ)) * Real.sqrt (8 * s / (r : ℝ)) := by
  intro P r s
  have hr_pos : 1 ≤ r := by dsimp [r]; omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ => hx_pos i) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  let M : Matrix (Fin h) (Fin h) ℂ := P.map Complex.ofReal
  obtain ⟨Λ, hΛ_eq, _, htrace, _⟩ := complex_matrix_eigen_trace_and_frob M
  -- Also apply `complex_matrix_eigen_trace_and_frob` to the similar matrix `S_{ij} = √x_i A_{ij} √x_j`!
  let Dsqrt : Matrix (Fin h) (Fin h) ℂ := Matrix.diagonal fun i => (Real.sqrt (x i) : ℂ)
  let Dinv : Matrix (Fin h) (Fin h) ℂ := Matrix.diagonal fun i => ((Real.sqrt (x i))⁻¹ : ℂ)
  let S : Matrix (Fin h) (Fin h) ℂ := Dsqrt * M * Dinv
  have hS_sim : S.charpoly = M.charpoly := by
    have hinv : Dinv * Dsqrt = 1 := by
      ext i j; simp only [Dinv, Dsqrt, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
        Matrix.diagonal_apply]
      split_ifs with h1
      · subst h1
        have hne : (Real.sqrt (x i) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (hx_pos i)).ne'
        exact inv_mul_cancel₀ hne
      · rfl
    rw [show S = (Dsqrt * M) * Dinv from rfl, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hinv, Matrix.one_mul]
  obtain ⟨ΛS, hΛS_eq, _, _, hΛS_frob⟩ := complex_matrix_eigen_trace_and_frob S
  have hΛ_eq_S : Λ = ΛS := by rw [hΛ_eq, hΛS_eq, hS_sim]
  -- Bound `∑_{λ ∈ Λ} ‖λ‖² ≤ s`.
  have hnorm_sq_sum : (Λ.map (fun z => ‖z‖ ^ 2)).sum ≤ s := by
    rw [hΛ_eq_S]
    refine le_trans hΛS_frob ?_
    have hS_ent : ∀ i j : Fin h, ‖S i j‖ ^ 2 = x i * D.adjMat i j * x j := by
      intro i j
      have hsqi : 0 ≤ Real.sqrt (x i) := Real.sqrt_nonneg _
      have hsqj : 0 ≤ Real.sqrt (x j) := Real.sqrt_nonneg _
      have hne_j : Real.sqrt (x j) ≠ 0 := (Real.sqrt_pos.mpr (hx_pos j)).ne'
      have hval : S i j = ((Real.sqrt (x i) * D.adjMat i j * Real.sqrt (x j) : ℝ) : ℂ) := by
        simp only [S, M, P, Dsqrt, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Matrix.map_apply, Complex.ofReal_mul]
        have hx_eq : ((x j : ℝ) : ℂ) = (Real.sqrt (x j) : ℂ) * (Real.sqrt (x j) : ℂ) := by
          exact_mod_cast (Real.mul_self_sqrt (le_of_lt (hx_pos j))).symm
        rw [hx_eq]
        have hneC : (Real.sqrt (x j) : ℂ) ≠ 0 := by exact_mod_cast hne_j
        field_simp [hneC]
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hsqi (D.adjMat_nonneg i j)) hsqj)]
      have hA_sq : D.adjMat i j ^ 2 = D.adjMat i j := by
        dsimp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
      calc (Real.sqrt (x i) * D.adjMat i j * Real.sqrt (x j)) ^ 2
          = (Real.sqrt (x i)) ^ 2 * D.adjMat i j ^ 2 * (Real.sqrt (x j)) ^ 2 := by ring
        _ = x i * D.adjMat i j * x j := by
            rw [Real.sq_sqrt (le_of_lt (hx_pos i)), Real.sq_sqrt (le_of_lt (hx_pos j)), hA_sq]
    calc ∑ i : Fin h, ∑ j : Fin h, ‖S i j‖ ^ 2
        = ∑ i : Fin h, x i * (D.adjMat.mulVec x) i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hS_ent, Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin h, x i := Finset.sum_congr rfl fun i _ => by rw [hAx i, mul_one]
      _ ≤ s := le_rfl
  -- Every `λ ∈ Λ` lies in the closed unit disk `‖λ‖ ≤ 1`.
  have hdisk : ∀ z ∈ Λ, ‖z‖ ≤ 1 := by
    intro z hz
    rw [hΛ_eq] at hz
    have hroot : M.charpoly.IsRoot z := Polynomial.isRoot_of_mem_roots hz
    have hdet : (M - z • 1).det = 0 := by
      have hr : M.charpoly.eval z = 0 := Polynomial.IsRoot.def.mp hroot
      have hmap : (Polynomial.evalRingHom z).mapMatrix M.charmatrix = z • 1 - M := by
        ext i j; simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> simp
      have h3 : (z • 1 - M).det = 0 := by rw [← hmap, ← RingHom.map_det]; exact hr
      have : M - z • 1 = -(z • 1 - M) := by ext i j; simp
      rw [this, Matrix.det_neg, h3, mul_zero]
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hMv : M.mulVec v = z • v := sub_eq_zero.mp (by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv_eq)
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin h => ‖v i‖)
      ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    have hv_pos : 0 < ‖v i0‖ := by
      by_contra hle; push Not at hle
      exact hv_ne (funext fun i => norm_eq_zero.mp (le_antisymm
        (le_trans (hi0_max i (Finset.mem_univ i)) hle) (norm_nonneg _)))
    have hrow : ‖z‖ * ‖v i0‖ ≤ ‖v i0‖ := by
      calc ‖z‖ * ‖v i0‖ = ‖(M.mulVec v) i0‖ := by rw [hMv, Pi.smul_apply, smul_eq_mul, norm_mul]
        _ = ‖∑ j : Fin h, M i0 j * v j‖ := rfl
        _ ≤ ∑ j : Fin h, ‖M i0 j * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin h, P i0 j * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul]; congr 1
            simp only [M, Matrix.map_apply, Complex.norm_real]
            exact Real.norm_of_nonneg (by
              simp only [P, Matrix.mul_diagonal]
              exact mul_nonneg (D.adjMat_nonneg i0 j) (le_of_lt (hx_pos j)))
        _ ≤ ∑ j : Fin h, P i0 j * ‖v i0‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j))
              (by simp only [P, Matrix.mul_diagonal]
                  exact mul_nonneg (D.adjMat_nonneg i0 j) (le_of_lt (hx_pos j)))
        _ = (D.adjMat.mulVec x) i0 * ‖v i0‖ := by
            rw [← Finset.sum_mul]; congr 1
            simp only [P, Matrix.mul_diagonal, Matrix.mulVec, dotProduct]
        _ = ‖v i0‖ := by rw [hAx i0, one_mul]
    nlinarith
  -- `1 ∈ Λ` since `M *ᵥ 1 = 1`.
  have h1_mem : (1 : ℂ) ∈ Λ := by
    rw [hΛ_eq]
    refine Polynomial.mem_roots'.mpr ⟨Matrix.charpoly_monic M |>.ne_zero, ?_⟩
    rw [Polynomial.IsRoot.def]
    have hmap : (Polynomial.evalRingHom (1 : ℂ)).mapMatrix M.charmatrix = (1 : ℂ) • 1 - M := by
      ext i j; simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp
    change (Polynomial.evalRingHom (1 : ℂ)) M.charmatrix.det = 0
    rw [RingHom.map_det, hmap]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ : Fin h => (1 : ℂ),
      fun h0 => by have := congrFun h0 ⟨0, hh⟩; norm_num at this, ?_⟩
    ext i
    simp only [one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply]
    have hM1 : (M.mulVec (fun _ => (1 : ℂ))) i = 1 := by
      simp only [M, P, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_diagonal, mul_one]
      have : ∑ j : Fin h, ((D.adjMat i j * x j : ℝ) : ℂ) = (((D.adjMat.mulVec x) i : ℝ) : ℂ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [this, hAx i, Complex.ofReal_one]
    rw [hM1, sub_self]
  -- Trace vanishing: `∑_{z ∈ Λ} z^j = 0` for `1 ≤ j ≤ q`!
  have htrace_zero : ∀ j : ℕ, 1 ≤ j → j ≤ q → (Λ.map (· ^ j)).sum = 0 := by
    intro j hj1 hjq
    rw [← htrace j]
    have hpow_le : ∀ (k : ℕ) (a b : Fin h),
        (P ^ k) a b ≤ (∑ i, x i) ^ k * (D.adjMat ^ k) a b ∧ 0 ≤ (P ^ k) a b := by
      intro k; induction k with
      | zero =>
          intro a b; simp only [pow_zero, one_mul, Matrix.one_apply]
          split_ifs <;> norm_num
      | succ k ih =>
          intro a b
          have hP_nn : ∀ u v : Fin h, 0 ≤ P u v := fun u v => by
            simp only [P, Matrix.mul_diagonal]
            exact mul_nonneg (D.adjMat_nonneg u v) (le_of_lt (hx_pos v))
          have hP_le : ∀ u v : Fin h, P u v ≤ s * D.adjMat u v := fun u v => by
            simp only [P, Matrix.mul_diagonal]
            have hxv : x v ≤ s := Finset.single_le_sum (fun i _ => le_of_lt (hx_pos i)) (Finset.mem_univ v)
            nlinarith [D.adjMat_nonneg u v]
          constructor
          · rw [pow_succ' P k, pow_succ' D.adjMat k, Matrix.mul_apply, Matrix.mul_apply,
              pow_succ' s k, mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun w _ => ?_
            have h1 := hP_le a w
            have h2 := (ih w b).1
            have h3 := (ih w b).2
            have h4 := D.adjMat_nonneg a w
            calc P a w * (P ^ k) w b
                ≤ (s * D.adjMat a w) * (s ^ k * (D.adjMat ^ k) w b) :=
                    mul_le_mul h1 h2 h3 (mul_nonneg (le_of_lt hs_pos) h4)
              _ = s * (s ^ k * (D.adjMat a w * (D.adjMat ^ k) w b)) := by ring
          · rw [pow_succ', Matrix.mul_apply]
            exact Finset.sum_nonneg fun w _ => mul_nonneg (hP_nn a w) (ih w b).2
    have hPtr_zero : (P ^ j).trace = 0 := by
      have hnn : 0 ≤ (P ^ j).trace := Finset.sum_nonneg fun i _ => (hpow_le j i i).2
      have hle : (P ^ j).trace ≤ s ^ j * (D.adjMat ^ j).trace := by
        show ∑ i : Fin h, (P ^ j) i i ≤ s ^ j * ∑ i : Fin h, (D.adjMat ^ j) i i
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => (hpow_le j i i).1
      rw [D.no_cycle_trace_zero hfree hj1 hjq, mul_zero] at hle
      exact le_antisymm hle hnn
    have hMpow : ∀ k : ℕ, M ^ k = (P ^ k).map Complex.ofReal := by
      intro k; induction k with
      | zero => ext a b; simp [Matrix.one_apply]; split_ifs <;> simp
      | succ k ih =>
          rw [pow_succ, pow_succ, ih]; ext a b
          simp [Matrix.mul_apply, M]
    rw [hMpow j]
    simp [Matrix.trace, Matrix.diag, ← Complex.ofReal_sum]
    exact_mod_cast hPtr_zero
  -- Summing Eq. (13) over `Λ` gives `∑ ‖z * T_r z‖² ≤ 8 * s / r`.
  have hsum_T_sq : (Λ.map (fun z => ‖z * fejerT r z‖ ^ 2)).sum ≤ 8 * s / (r : ℝ) := by
    have hH_zero : (Λ.map (fun z => (fejerH r z).re)).sum = 0 := by
      have hsumC : (Λ.map (fejerH r)).sum = 0 := by
        have hswap : ∀ S : Multiset ℂ,
            (S.map (fun z => ∑ j ∈ Finset.Ico 2 r, (1 - (j : ℂ) / (r : ℂ)) * z ^ j)).sum =
            ∑ j ∈ Finset.Ico 2 r, (1 - (j : ℂ) / (r : ℂ)) * (S.map (· ^ j)).sum := by
          intro S; induction S using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons, ih, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
        rw [show Λ.map (fejerH r) =
          Λ.map (fun z => ∑ j ∈ Finset.Ico 2 r, (1 - (j : ℂ) / (r : ℂ)) * z ^ j) from rfl, hswap]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hj2 := (Finset.mem_Ico.mp hj).2
        rw [htrace_zero j (by omega) (by dsimp [r] at hj2; omega), mul_zero]
      have hre_map : ∀ S : Multiset ℂ, (S.map (fun z => (fejerH r z).re)).sum = ((S.map (fejerH r)).sum).re := by
        intro S; induction S using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih]
      rw [hre_map Λ, hsumC, Complex.zero_re]
    have hpoint : (r : ℝ) * (Λ.map (fun z => ‖z * fejerT r z‖ ^ 2)).sum ≤
        8 * (Λ.map (fun z => ‖z‖ ^ 2)).sum + 2 * (Λ.map (fun z => (fejerH r z).re)).sum := by
      clear hH_zero
      have : ∀ S : Multiset ℂ, (∀ z ∈ S, ‖z‖ ≤ 1) →
          (r : ℝ) * (S.map (fun z => ‖z * fejerT r z‖ ^ 2)).sum ≤
          8 * (S.map (fun z => ‖z‖ ^ 2)).sum + 2 * (S.map (fun z => (fejerH r z).re)).sum := by
        intro S; induction S using Multiset.induction_on with
        | empty => intro _; simp
        | cons a t ih =>
            intro ha
            have h1 := fejer_disk_ineq hr_pos (ha a (Multiset.mem_cons_self a t))
            have h2 := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz))
            simp only [Multiset.map_cons, Multiset.sum_cons]
            linarith
      exact this Λ hdisk
    rw [hH_zero, mul_zero, add_zero] at hpoint
    rw [le_div_iff₀ hrR]; linarith
  -- Expand `z^2 * T_r(z)^4` into nonnegative coefficients with degrees in `[2, q]`.
  let Q (z : ℂ) : ℂ := z ^ 2 * (fejerT r z) ^ 4
  have hQ_trace : (Λ.map Q).sum = 0 := by
    have hpoly : ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧
        ∀ z : ℂ, Q z = ∑ k ∈ Finset.Icc 2 q, (c k : ℂ) * z ^ k := by
      -- Expand `T_r(z)^4 = r^{-4} * ∑_{a,b,c,d < r} z^{a+b+c+d}`.
      let coeff (k : ℕ) : ℝ :=
        (((Finset.univ : Finset (Fin r × Fin r × Fin r × Fin r)).filter
          (fun p => 2 + p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val = k)).card : ℝ) /
          (r : ℝ) ^ 4
      refine ⟨coeff, fun k => by dsimp [coeff]; positivity, fun z => ?_⟩
      dsimp [Q, fejerT, coeff]
      rw [div_pow, show z ^ 2 * ((∑ j ∈ Finset.range r, z ^ j) ^ 4 / (r : ℂ) ^ 4) =
          (z ^ 2 * (∑ j ∈ Finset.range r, z ^ j) ^ 4) / (r : ℂ) ^ 4 by ring]
      have hpow4 : (∑ j ∈ Finset.range r, z ^ j) ^ 4 =
          ∑ p : Fin r × Fin r × Fin r × Fin r,
            z ^ (p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val) := by
        rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, sq]
        simp_rw [← Fin.sum_univ_eq_sum_range (fun j => z ^ j) r]
        have hsq : (∑ a : Fin r, z ^ a.val) * (∑ b : Fin r, z ^ b.val) =
            ∑ a : Fin r, ∑ b : Fin r, z ^ (a.val + b.val) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => (pow_add z a.val b.val).symm
        rw [hsq]
        calc (∑ a : Fin r, ∑ b : Fin r, z ^ (a.val + b.val)) *
              (∑ c : Fin r, ∑ d : Fin r, z ^ (c.val + d.val))
            = ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
                z ^ (a.val + b.val + c.val + d.val) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, ← pow_add]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
                congr 1; ring
          _ = ∑ p : Fin r × Fin r × Fin r × Fin r,
                z ^ (p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val) := by
                simp_rw [Fintype.sum_prod_type]
      rw [hpow4, Finset.mul_sum, Finset.sum_div]
      calc ∑ p : Fin r × Fin r × Fin r × Fin r,
              z ^ 2 * z ^ (p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val) / (r : ℂ) ^ 4
          = ∑ k ∈ Finset.Icc 2 q,
              ∑ p ∈ Finset.univ.filter
                (fun p : Fin r × Fin r × Fin r × Fin r =>
                  2 + p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val = k),
                z ^ k / (r : ℂ) ^ 4 := by
              have huniv : (Finset.univ : Finset (Fin r × Fin r × Fin r × Fin r)) =
                  (Finset.Icc 2 q).biUnion fun k =>
                    Finset.univ.filter fun p : Fin r × Fin r × Fin r × Fin r =>
                      2 + p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val = k := by
                ext p; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc,
                  Finset.mem_filter, true_and, true_iff]
                refine ⟨2 + p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val, ⟨by omega, ?_⟩, rfl⟩
                have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.1.isLt; have := p.2.2.2.isLt
                dsimp [r] at *; omega
              conv_lhs => rw [huniv]
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
                have hkeq := (Finset.mem_filter.mp hp).2
                rw [← pow_add, show 2 + (p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val) = k by omega]
              · intro k1 _ k2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = ∑ k ∈ Finset.Icc 2 q,
              ((((Finset.univ.filter fun p : Fin r × Fin r × Fin r × Fin r =>
                2 + p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val = k).card : ℝ) /
                (r : ℝ) ^ 4 : ℝ) : ℂ) * z ^ k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    obtain ⟨c, _, hQ_eq⟩ := hpoly
    have hmap : (Λ.map Q).sum = ∑ k ∈ Finset.Icc 2 q, (c k : ℂ) * (Λ.map (· ^ k)).sum := by
      have : Λ.map Q = Λ.map (fun z => ∑ k ∈ Finset.Icc 2 q, (c k : ℂ) * z ^ k) :=
        congrArg (Multiset.map · Λ) (funext hQ_eq)
      rw [this]
      have hswap : ∀ S : Multiset ℂ,
          (S.map (fun z => ∑ k ∈ Finset.Icc 2 q, (c k : ℂ) * z ^ k)).sum =
          ∑ k ∈ Finset.Icc 2 q, (c k : ℂ) * (S.map (· ^ k)).sum := by
        intro S; induction S using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, ih, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
      exact hswap Λ
    rw [hmap]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [htrace_zero k (by have := (Finset.mem_Icc.mp hk).1; omega) (Finset.mem_Icc.mp hk).2, mul_zero]
  -- Erase one copy of `1`: `Q 1 = 1`, so `∑_{z ∈ Λ'} (Q z).re = -1`.
  let Λ' := Λ.erase 1
  have hQ1 : Q 1 = 1 := by
    dsimp [Q, fejerT]; simp
  have hre_Λ' : (Λ'.map (fun z => (Q z).re)).sum = -1 := by
    have hcons : Λ = 1 ::ₘ Λ' := (Multiset.cons_erase h1_mem).symm
    have htot : (Λ.map (fun z => (Q z).re)).sum = 0 := by
      have hr_map : ∀ S : Multiset ℂ, (S.map (fun z => (Q z).re)).sum = ((S.map Q).sum).re := by
        intro S; induction S using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp [ih]
      rw [hr_map, hQ_trace, Complex.zero_re]
    rw [hcons, Multiset.map_cons, Multiset.sum_cons, hQ1, Complex.one_re] at htot
    linarith
  -- Collect `Λneg = Λ'.filter (fun z => (Q z).re < 0)`.
  let Λneg := Λ'.filter fun z => (Q z).re < 0
  have hneg_sum_ge : 1 ≤ (Λneg.map (fun z => ‖Q z‖)).sum := by
    have hsplit : (Λ'.map (fun z => (Q z).re)).sum =
        (Λneg.map (fun z => (Q z).re)).sum +
        ((Λ'.filter fun z => ¬(Q z).re < 0).map (fun z => (Q z).re)).sum := by
      have := Multiset.filter_add_not (fun z => (Q z).re < 0) Λ'
      rw [← Multiset.sum_add, ← Multiset.map_add, this]
    have hnn : 0 ≤ ((Λ'.filter fun z => ¬(Q z).re < 0).map (fun z => (Q z).re)).sum := by
      have : ∀ S : Multiset ℂ, (∀ z ∈ S, 0 ≤ (Q z).re) → 0 ≤ (S.map (fun z => (Q z).re)).sum := by
        intro S; induction S using Multiset.induction_on with
        | empty => intro _; simp
        | cons a t ih =>
            intro h; simp only [Multiset.map_cons, Multiset.sum_cons]
            exact add_nonneg (h a (Multiset.mem_cons_self a t))
              (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))
      exact this _ fun z hz => not_lt.mp (Multiset.mem_filter.mp hz).2
    have hneg_le : -(Λneg.map (fun z => ‖Q z‖)).sum ≤ (Λneg.map (fun z => (Q z).re)).sum := by
      have : ∀ S : Multiset ℂ, -(S.map (fun z => ‖Q z‖)).sum ≤ (S.map (fun z => (Q z).re)).sum := by
        intro S; induction S using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            have := neg_abs_le (Q a).re
            have := Complex.abs_re_le_norm (Q a)
            linarith
      exact this Λneg
    linarith
  have hneg_ne : Λneg.toFinset.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have : Λneg = 0 := Multiset.toFinset_eq_empty.mp he
    rw [this] at hneg_sum_ge; norm_num at hneg_sum_ge
  -- Pick `λ ∈ Λneg` maximizing `‖T_r z‖²`.
  obtain ⟨z0, hz0_fin, hz0_max⟩ := Finset.exists_max_image Λneg.toFinset
    (fun z => ‖fejerT r z‖ ^ 2) hneg_ne
  have hz0_neg : z0 ∈ Λneg := Multiset.mem_toFinset.mp hz0_fin
  have hz0_Qneg : (Q z0).re < 0 := (Multiset.mem_filter.mp hz0_neg).2
  have hz0_Λ : z0 ∈ Λ := Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hz0_neg).1
  have hz0_im : z0.im ≠ 0 := by
    intro him
    have hzR : z0 = (z0.re : ℂ) := Complex.ext rfl (by simp [him])
    have hQR : Q z0 = ((z0.re ^ 2 * ((∑ j ∈ Finset.range r, z0.re ^ j) / (r : ℝ)) ^ 4 : ℝ) : ℂ) := by
      rw [hzR]; dsimp [Q, fejerT]; push_cast; rfl
    rw [hQR, Complex.ofReal_re] at hz0_Qneg
    have hnn : 0 ≤ z0.re ^ 2 * ((∑ j ∈ Finset.range r, z0.re ^ j) / (r : ℝ)) ^ 4 := by
      positivity
    linarith
  have hz0_arg : Real.pi / (2 * (q : ℝ)) < |z0.arg| := by
    by_contra hle; push Not at hle
    have hQ_re_nn : 0 ≤ (Q z0).re := by
      -- For `|arg z| ≤ π/(2q)`, every `z^k` (`2 ≤ k ≤ q`) has `Re(z^k) ≥ 0`.
      have hpow_re : ∀ k : ℕ, 1 ≤ k → k ≤ q → 0 ≤ (z0 ^ k).re := by
        intro k hk1 hkq
        have hpol : z0 = (‖z0‖ : ℂ) * Complex.exp (z0.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z0).symm
        rw [hpol, mul_pow, ← Complex.exp_nat_mul]
        have hcos : (Complex.exp (↑k * (↑z0.arg * Complex.I))).re = Real.cos ((k : ℝ) * z0.arg) := by
          rw [show (↑k * (↑z0.arg * Complex.I) : ℂ) = (((k : ℝ) * z0.arg : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_ofReal_mul_I_re]
        have hre : ((‖z0‖ : ℂ) ^ k * Complex.exp (↑k * (↑z0.arg * Complex.I))).re =
            ‖z0‖ ^ k * Real.cos ((k : ℝ) * z0.arg) := by
          rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, hcos]
        rw [hre]
        refine mul_nonneg (pow_nonneg (norm_nonneg z0) k) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
        · have hkR : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
          have h1 := (abs_le.mp hle).1
          have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
          have h2 : (k : ℝ) * (Real.pi / (2 * (q : ℝ))) ≤ Real.pi / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [Real.pi_pos]
          linarith
        · have hkR : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
          have h1 := (abs_le.mp hle).2
          have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
          have h2 : (k : ℝ) * (Real.pi / (2 * (q : ℝ))) ≤ Real.pi / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [Real.pi_pos]
          linarith
      -- Expand `Q z0` as nonnegative combination of `z0^k` (`2 ≤ k ≤ q`).
      dsimp [Q, fejerT]
      rw [div_pow, show z0 ^ 2 * ((∑ j ∈ Finset.range r, z0 ^ j) ^ 4 / (r : ℂ) ^ 4) =
          (z0 ^ 2 * (∑ j ∈ Finset.range r, z0 ^ j) ^ 4) / (r : ℂ) ^ 4 by ring]
      have hre_div : ∀ w : ℂ, (w / ((r : ℝ) ^ 4 : ℂ)).re = w.re / (r : ℝ) ^ 4 := fun w => by
        rw [show ((r : ℝ) ^ 4 : ℂ) = (((r : ℝ) ^ 4 : ℝ) : ℂ) by push_cast; rfl,
          Complex.div_ofReal_re]
      rw [show (r : ℂ) ^ 4 = ((r : ℝ) ^ 4 : ℂ) by push_cast; rfl, hre_div]
      refine div_nonneg ?_ (by positivity)
      have hsq : (∑ a : Fin r, z0 ^ a.val) * (∑ b : Fin r, z0 ^ b.val) =
          ∑ a : Fin r, ∑ b : Fin r, z0 ^ (a.val + b.val) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => (pow_add z0 a.val b.val).symm
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, sq, sq]
      simp_rw [← Fin.sum_univ_eq_sum_range (fun j => z0 ^ j) r]
      rw [hsq]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => ?_
      have heq_p : z0 * z0 * (z0 ^ (a.val + b.val) * z0 ^ (c.val + d.val)) =
          z0 ^ (2 + a.val + b.val + c.val + d.val) := by
        rw [← sq]; simp only [← pow_add]; congr 1; ring
      rw [heq_p]
      exact hpow_re _ (by omega) (by
        have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; dsimp [r] at *; omega)
    linarith
  -- Bound `1 ≤ (8s/r) * ‖T_r z0‖²`.
  have h1_le : 1 ≤ (8 * s / (r : ℝ)) * ‖fejerT r z0‖ ^ 2 := by
    have hprod_le : (Λneg.map (fun z => ‖Q z‖)).sum ≤
        (Λneg.map (fun z => ‖z * fejerT r z‖ ^ 2)).sum * ‖fejerT r z0‖ ^ 2 := by
      have haux : ∀ S : Multiset ℂ, (∀ z ∈ S, z ∈ Λneg) →
          (S.map (fun z => ‖Q z‖)).sum ≤
          (S.map (fun z => ‖z * fejerT r z‖ ^ 2)).sum * ‖fejerT r z0‖ ^ 2 := by
        intro S; induction S using Multiset.induction_on with
        | empty => intro _; simp
        | cons a t ih =>
            intro h
            have ha := h a (Multiset.mem_cons_self a t)
            have ht := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
            have hQa : ‖Q a‖ = ‖a * fejerT r a‖ ^ 2 * ‖fejerT r a‖ ^ 2 := by
              dsimp [Q]; rw [norm_mul, norm_mul, norm_pow, norm_pow]; ring
            have hmax := hz0_max a (Multiset.mem_toFinset.mpr ha)
            simp only [Multiset.map_cons, Multiset.sum_cons, hQa]
            nlinarith [sq_nonneg ‖a * fejerT r a‖]
      exact haux Λneg fun _ h => h
    have hsub_le : (Λneg.map (fun z => ‖z * fejerT r z‖ ^ 2)).sum ≤
        (Λ.map (fun z => ‖z * fejerT r z‖ ^ 2)).sum := by
      have hsub : Λneg ≤ Λ := le_trans (Multiset.filter_le _ _) (Multiset.erase_le 1 Λ)
      have hmap_le : Λneg.map (fun z => ‖z * fejerT r z‖ ^ 2) ≤
          Λ.map (fun z => ‖z * fejerT r z‖ ^ 2) := Multiset.map_le_map hsub
      obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hmap_le
      have hrest_nn : 0 ≤ rest.sum := Multiset.sum_nonneg fun y hy => by
        have hym : y ∈ Λ.map (fun z => ‖z * fejerT r z‖ ^ 2) := by
          rw [hrest]; exact Multiset.mem_add.mpr (Or.inr hy)
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hym
        exact sq_nonneg _
      rw [hrest, Multiset.sum_add]; linarith
    nlinarith [sq_nonneg ‖fejerT r z0‖]
  -- Use `‖T_r z0‖ ≤ 2 / (r * ‖1 - z0‖)` to conclude `‖1 - z0‖ ≤ (2/r) * √(8s/r)`.
  have hz0_ne1 : 1 - z0 ≠ 0 := by
    intro h0; have : z0 = 1 := (sub_eq_zero.mp h0).symm
    rw [this] at hz0_im; norm_num at hz0_im
  have hT_bound : ‖fejerT r z0‖ ≤ 2 / ((r : ℝ) * ‖1 - z0‖) := by
    have hgeom : (1 - z0) * ∑ j ∈ Finset.range r, z0 ^ j = 1 - z0 ^ r := by
      have := geom_sum_mul z0 r
      linear_combination -this
    have hnorm_g : ‖∑ j ∈ Finset.range r, z0 ^ j‖ ≤ 2 / ‖1 - z0‖ := by
      rw [le_div_iff₀ (norm_pos_iff.mpr hz0_ne1), mul_comm, ← norm_mul, hgeom]
      calc ‖1 - z0 ^ r‖ ≤ ‖(1 : ℂ)‖ + ‖z0 ^ r‖ := norm_sub_le _ _
        _ = 1 + ‖z0‖ ^ r := by simp [norm_pow]
        _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg z0) (hdisk z0 hz0_Λ) (n := r)]
        _ = 2 := by norm_num
    dsimp [fejerT]; rw [norm_div, Complex.norm_natCast]
    calc ‖∑ j ∈ Finset.range r, z0 ^ j‖ / (r : ℝ)
        ≤ (2 / ‖1 - z0‖) / (r : ℝ) := div_le_div_of_nonneg_right hnorm_g (le_of_lt hrR)
      _ = 2 / ((r : ℝ) * ‖1 - z0‖) := by ring
  have hdist_sq : ‖1 - z0‖ ^ 2 ≤ (2 / (r : ℝ)) ^ 2 * (8 * s / (r : ℝ)) := by
    have hTsq : ‖fejerT r z0‖ ^ 2 ≤ (2 / ((r : ℝ) * ‖1 - z0‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hT_bound 2
    have hpos_d : 0 < ((r : ℝ) * ‖1 - z0‖) ^ 2 := by
      have := norm_pos_iff.mpr hz0_ne1; positivity
    have h1 : 1 ≤ (8 * s / (r : ℝ)) * (4 / ((r : ℝ) * ‖1 - z0‖) ^ 2) := by
      calc (1 : ℝ) ≤ (8 * s / (r : ℝ)) * ‖fejerT r z0‖ ^ 2 := h1_le
        _ ≤ (8 * s / (r : ℝ)) * (2 / ((r : ℝ) * ‖1 - z0‖)) ^ 2 :=
            mul_le_mul_of_nonneg_left hTsq (by positivity)
        _ = (8 * s / (r : ℝ)) * (4 / ((r : ℝ) * ‖1 - z0‖) ^ 2) := by ring
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos_d)
    have hne_d : ((r : ℝ) * ‖1 - z0‖) ^ 2 ≠ 0 := ne_of_gt hpos_d
    have h3 : ((r : ℝ) * ‖1 - z0‖) ^ 2 ≤ 4 * (8 * s / (r : ℝ)) := by
      rw [one_mul, mul_assoc, div_mul_cancel₀ _ hne_d] at h2
      linarith
    have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
    field_simp [ne_of_gt hrR] at h4 ⊢; linarith
  refine ⟨z0, hΛ_eq ▸ hz0_Λ, hz0_im, hz0_arg, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (1 - z0)),
      show (2 / (r : ℝ)) * Real.sqrt (8 * s / (r : ℝ)) =
        Real.sqrt ((2 / (r : ℝ)) ^ 2 * (8 * s / (r : ℝ))) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt hdist_sq

/-- Existence of a stationary probability law for any row-stochastic matrix (Cesàro averages,
    `V47` §5). -/
theorem exists_stationary_law_of_stochastic {h : ℕ} (hh : 0 < h)
    (P : Matrix (Fin h) (Fin h) ℝ) (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j, P i j = 1) :
    ∃ π : Fin h → ℝ, IsProbLaw π ∧ P.transpose.mulVec π = π := by
  let e0 : Fin h → ℝ := Pi.single ⟨0, hh⟩ 1
  let avg (N : ℕ) : Fin h → ℝ := fun j =>
    (∑ t ∈ Finset.range (N + 1), (Matrix.vecMul e0 (P ^ t)) j) / ((N + 1 : ℕ) : ℝ)
  have hpow_stoch : ∀ t : ℕ, (∀ i j, 0 ≤ (P ^ t) i j) ∧ (∀ i, ∑ j, (P ^ t) i j = 1) := by
    intro t; induction t with
    | zero =>
        exact ⟨fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
          fun i => by simp [Matrix.one_apply]⟩
    | succ t ih =>
        refine ⟨fun i j => by
          rw [pow_succ', Matrix.mul_apply]
          exact Finset.sum_nonneg fun k _ => mul_nonneg (hP_nn i k) (ih.1 k j), fun i => by
          rw [pow_succ']
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          calc ∑ k, ∑ j, P i k * (P ^ t) k j
              = ∑ k, P i k * (∑ j, (P ^ t) k j) :=
                  Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ k, P i k := by simp_rw [ih.2, mul_one]
            _ = 1 := hP_row i⟩
  let Δ : Set (Fin h → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.univ.pi fun _ : Fin h => Set.Icc (0 : ℝ) 1 := fun p hp i _ =>
      ⟨hp.1 i, by rw [← hp.2]; exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)⟩
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    rw [show Δ = (⋂ i : Fin h, {b | 0 ≤ b i}) ∩ {y | ∑ i, y i = 1} by ext b; simp [Δ]]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
  have havg_mem : ∀ N : ℕ, avg N ∈ Δ := fun N => by
    refine ⟨fun j => div_nonneg (Finset.sum_nonneg fun t _ => ?_) (by positivity), ?_⟩
    · simp only [Matrix.vecMul, dotProduct, e0, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hpow_stoch t).1 ⟨0, hh⟩ j
    · dsimp [avg]; rw [← Finset.sum_div, Finset.sum_comm]
      have : ∀ t, ∑ j : Fin h, Matrix.vecMul e0 (P ^ t) j = 1 := fun t => by
        simp only [Matrix.vecMul, dotProduct, e0, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (hpow_stoch t).2 ⟨0, hh⟩
      simp_rw [this]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        div_self (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)]
  obtain ⟨π, hπ_mem, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.tendsto_subseq havg_mem
  refine ⟨π, hπ_mem, funext fun j => ?_⟩
  have hlim_L : Filter.Tendsto (fun m => (P.transpose.mulVec (avg (φ m))) j)
      Filter.atTop (nhds ((P.transpose.mulVec π) j)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun i _ =>
      ((tendsto_pi_nhds.mp hφ_lim) i).const_mul (P.transpose j i)
  have hlim_R : Filter.Tendsto (fun m => avg (φ m) j) Filter.atTop (nhds (π j)) :=
    (tendsto_pi_nhds.mp hφ_lim) j
  have hdiff_zero : Filter.Tendsto
      (fun m => (P.transpose.mulVec (avg (φ m))) j - avg (φ m) j) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun m => 2 / ((φ m + 1 : ℕ) : ℝ)) (fun m => ?_) ?_
    · have htele : (P.transpose.mulVec (avg (φ m))) j - avg (φ m) j =
          ((Matrix.vecMul e0 (P ^ (φ m + 1))) j - (Matrix.vecMul e0 (P ^ 0)) j) /
            ((φ m + 1 : ℕ) : ℝ) := by
        have hstep : (P.transpose.mulVec (avg (φ m))) j =
            (∑ t ∈ Finset.range (φ m + 1), (Matrix.vecMul e0 (P ^ (t + 1))) j) /
              ((φ m + 1 : ℕ) : ℝ) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, avg, mul_div_assoc',
            ← Finset.sum_div]
          congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_succ, ← Matrix.vecMul_vecMul]
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [hstep, show avg (φ m) j =
            (∑ t ∈ Finset.range (φ m + 1), (Matrix.vecMul e0 (P ^ t)) j) /
              ((φ m + 1 : ℕ) : ℝ) from rfl, ← sub_div]
        congr 1
        have h1 := Finset.sum_range_succ (fun t => (Matrix.vecMul e0 (P ^ t)) j) (φ m + 1)
        have h2 := Finset.sum_range_succ' (fun t => (Matrix.vecMul e0 (P ^ t)) j) (φ m + 1)
        linarith
      rw [htele, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hbnd : ∀ t : ℕ, 0 ≤ Matrix.vecMul e0 (P ^ t) j ∧ Matrix.vecMul e0 (P ^ t) j ≤ 1 := fun t => by
        simp only [Matrix.vecMul, dotProduct, e0, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact ⟨(hpow_stoch t).1 ⟨0, hh⟩ j, by
          rw [← (hpow_stoch t).2 ⟨0, hh⟩]
          exact Finset.single_le_sum (fun k _ => (hpow_stoch t).1 ⟨0, hh⟩ k) (Finset.mem_univ j)⟩
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hbnd (φ m + 1), hbnd 0]
    · have htop : Filter.Tendsto (fun m => ((φ m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun m => Nat.le_succ (φ m)) hφ_mono.tendsto_atTop)
      simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul (2 : ℝ) (tendsto_inv_atTop_zero.comp htop)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hlim_L.sub hlim_R) hdiff_zero)

/-- **Stationary walk phase observable error identity (`V47` §5):**
    For stationary `π` (`Pᵀ π = π`), eigenfunction `P f = λ f`, and `∑ π_i ‖f i‖² = 1`,
    `∑_{i,k} π_i (P^j)_{ik} ‖f k - λ^j f i‖² = 1 - ‖λ‖^{2j}`. -/
theorem stationary_walk_phase_error {h : ℕ} (P : Matrix (Fin h) (Fin h) ℝ)
    (π : Fin h → ℝ) (hstat : P.transpose.mulVec π = π)
    (hrow : ∀ i : Fin h, ∑ k : Fin h, P i k = 1)
    (f : Fin h → ℂ) (lam : ℂ) (heig : (P.map Complex.ofReal).mulVec f = lam • f)
    (hnorm : ∑ i : Fin h, π i * ‖f i‖ ^ 2 = 1) (j : ℕ) :
    ∑ i : Fin h, ∑ k : Fin h, π i * (P ^ j) i k * ‖f k - lam ^ j * f i‖ ^ 2 =
      1 - ‖lam‖ ^ (2 * j) := by
  have hstat_pow : ∀ t : ℕ, (P ^ t).transpose.mulVec π = π := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hstat, ih]
  have hrow_pow : ∀ t : ℕ, ∀ i : Fin h, ∑ k : Fin h, (P ^ t) i k = 1 := by
    intro t; induction t with
    | zero => intro i; simp [Matrix.one_apply]
    | succ t ih =>
        intro i; rw [pow_succ']; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
        calc ∑ m, ∑ k, P i m * (P ^ t) m k
            = ∑ m, P i m * ∑ k, (P ^ t) m k :=
                Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ m, P i m := by simp_rw [ih, mul_one]
          _ = 1 := hrow i
  have heig_pow : ∀ t : ℕ, ((P ^ t).map Complex.ofReal).mulVec f = lam ^ t • f := by
    intro t; induction t with
    | zero => ext i; simp
    | succ t ih =>
        have hMpow : (P ^ (t + 1)).map Complex.ofReal =
            P.map Complex.ofReal * (P ^ t).map Complex.ofReal := by
          rw [pow_succ']; ext a b; simp [Matrix.mul_apply]
        rw [hMpow, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have hexp : ∀ i k : Fin h, ‖f k - lam ^ j * f i‖ ^ 2 =
      ‖f k‖ ^ 2 + ‖lam‖ ^ (2 * j) * ‖f i‖ ^ 2 -
        2 * (starRingEnd ℂ (lam ^ j * f i) * f k).re := by
    intro i k
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        show f k - lam ^ j * f i = f k + (-(lam ^ j * f i)) by ring, Complex.normSq_add,
        Complex.normSq_neg, Complex.normSq_mul, map_pow, Complex.normSq_eq_norm_sq lam, ← pow_mul,
        mul_comm 2 j]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      mul_neg, neg_mul, neg_neg]
    ring
  simp_rw [hexp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin h, ∑ k : Fin h, π i * (P ^ j) i k * ‖f k‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    calc ∑ k : Fin h, ∑ i : Fin h, π i * (P ^ j) i k * ‖f k‖ ^ 2
        = ∑ k : Fin h, ((P ^ j).transpose.mulVec π) k * ‖f k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin h, π k * ‖f k‖ ^ 2 := by simp_rw [hstat_pow j]
      _ = 1 := hnorm
  have h2 : ∑ i : Fin h, ∑ k : Fin h, π i * (P ^ j) i k * (‖lam‖ ^ (2 * j) * ‖f i‖ ^ 2) =
      ‖lam‖ ^ (2 * j) := by
    calc ∑ i : Fin h, ∑ k : Fin h, π i * (P ^ j) i k * (‖lam‖ ^ (2 * j) * ‖f i‖ ^ 2)
        = ∑ i : Fin h, (∑ k : Fin h, (P ^ j) i k) * (‖lam‖ ^ (2 * j) * (π i * ‖f i‖ ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = ‖lam‖ ^ (2 * j) * ∑ i : Fin h, π i * ‖f i‖ ^ 2 := by
            simp_rw [hrow_pow j, one_mul, ← Finset.mul_sum]
      _ = ‖lam‖ ^ (2 * j) := by rw [hnorm, mul_one]
  have h3 : ∑ i : Fin h, ∑ k : Fin h,
        π i * (P ^ j) i k * (2 * (starRingEnd ℂ (lam ^ j * f i) * f k).re) =
      2 * ‖lam‖ ^ (2 * j) := by
    have hinner : ∀ i : Fin h,
        ∑ k : Fin h, (P ^ j) i k * (starRingEnd ℂ (lam ^ j * f i) * f k).re =
        ‖lam‖ ^ (2 * j) * ‖f i‖ ^ 2 := by
      intro i
      have hre : ∑ k : Fin h, (P ^ j) i k * (starRingEnd ℂ (lam ^ j * f i) * f k).re =
          (starRingEnd ℂ (lam ^ j * f i) * (((P ^ j).map Complex.ofReal).mulVec f) i).re := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show starRingEnd ℂ (lam ^ j * f i) * (((P ^ j) i k : ℂ) * f k) =
          (((P ^ j) i k : ℝ) : ℂ) * (starRingEnd ℂ (lam ^ j * f i) * f k) by ring,
          Complex.re_ofReal_mul]
      rw [hre, heig_pow j, Pi.smul_apply, smul_eq_mul, mul_comm, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, norm_pow, ← pow_mul,
        mul_comm j 2]
    calc ∑ i : Fin h, ∑ k : Fin h,
            π i * (P ^ j) i k * (2 * (starRingEnd ℂ (lam ^ j * f i) * f k).re)
        = 2 * ∑ i : Fin h, π i *
            ∑ k : Fin h, (P ^ j) i k * (starRingEnd ℂ (lam ^ j * f i) * f k).re := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = 2 * ‖lam‖ ^ (2 * j) * ∑ i : Fin h, π i * ‖f i‖ ^ 2 := by
            simp_rw [hinner]; rw [mul_assoc, Finset.mul_sum (a := ‖lam‖ ^ (2 * j))]
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * ‖lam‖ ^ (2 * j) := by rw [hnorm, mul_one]
  linarith

/-! ### Part 5 — Level-to-Level Transfer, Simultaneous Private-Representative Alternative,
    Exact Deletion Test, & Outside-Vertex Schur Perturbation (`V47` §6, Eqs. 14–21) -/

/-- **Parent lift score identity `Eq. (14)` (`V47` §6):**
    Given `A *ᵥ x = 1` on `h` maximal pairs `(T_j, U_j)` over `G`, subsets `W_j ⊆ T_j`, and
    distributions `θ_j` supported on `W_j`, let `y_v = ∑_j x_j θ_j(v)`. Then for every `i` and `u`,
    `y(O_G(u)) = 1 - D_i(u) + E_i(u)`. -/
theorem parent_lift_score_eq {m h : ℕ} (G : OrientedDigraph m) (A : Matrix (Fin h) (Fin h) ℝ)
    (x : Fin h → ℝ) (hAx : ∀ i, (A.mulVec x) i = 1)
    (_hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (W : Fin h → Finset (Fin m)) (θ : Fin h → Fin m → ℝ)
    (hθ_sum : ∀ j, ∑ v ∈ W j, θ j v = 1)
    (hθ_supp : ∀ j v, v ∉ W j → θ j v = 0)
    (i : Fin h) (u : Fin m) :
    let y (v : Fin m) : ℝ := ∑ j : Fin h, x j * θ j v
    let D_i : ℝ := ∑ j : Fin h, A i j * x j * ∑ v ∈ W j \ G.outNbrs u, θ j v
    let E_i : ℝ := ∑ j : Fin h, (1 - A i j) * x j * ∑ v ∈ (W j).filter (fun v => v ∈ G.outNbrs u), θ j v
    ∑ v ∈ G.outNbrs u, y v = 1 - D_i + E_i := by
  intro y D_i E_i
  have hy_out : ∑ v ∈ G.outNbrs u, y v =
      ∑ j : Fin h, x j * ∑ v ∈ (W j).filter (fun v => v ∈ G.outNbrs u), θ j v := by
    dsimp [y]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    calc ∑ v ∈ G.outNbrs u, θ j v
        = ∑ v ∈ (G.outNbrs u).filter (fun v => v ∈ W j), θ j v :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvf =>
              hθ_supp j v (fun h => hvf (Finset.mem_filter.mpr ⟨hv, h⟩))).symm
      _ = ∑ v ∈ (W j).filter (fun v => v ∈ G.outNbrs u), θ j v := by
            congr 1; ext v; simp [and_comm]
  have hpart : ∀ j : Fin h,
      (∑ v ∈ (W j).filter (fun v => v ∈ G.outNbrs u), θ j v) +
      (∑ v ∈ W j \ G.outNbrs u, θ j v) = 1 := fun j => by
    have : W j \ G.outNbrs u = (W j).filter (fun v => v ∉ G.outNbrs u) := by
      ext v; simp [Finset.mem_sdiff]
    rw [this, Finset.sum_filter_add_sum_filter_not, hθ_sum j]
  rw [hy_out]
  have h1 : (1 : ℝ) = ∑ j : Fin h, A i j * x j := by
    have := hAx i; simpa [Matrix.mulVec, dotProduct] using this.symm
  rw [h1]
  dsimp [D_i, E_i]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hpart j
  linear_combination A i j * x j * this

/-- **Dual minimax certificate `Eq. (16)` (`V47` §6):**
    If no choice of distributions `θ_j` on nonempty `W_j` yields `y(O_G(u)) > s/q` for all
    `u ∈ W' = ⋃_j W_j`, then there exists a single law `α` on `W'` such that
    `∑_j x_j max_{v ∈ W_j} α(I_G(v) ∩ W') ≤ s/q`. -/
theorem level_transfer_dual_minimax {m h : ℕ} (G : OrientedDigraph m) (x : Fin h → ℝ)
    (_hx_nn : ∀ j, 0 ≤ x j) (W : Fin h → Finset (Fin m)) (hW_ne : ∀ j, (W j).Nonempty)
    (W' : Finset (Fin m)) (_hW'_eq : W' = Finset.univ.biUnion W) (_hW'_ne : W'.Nonempty)
    (c : ℝ)
    (hno : ∀ (θ : Fin h → Fin m → ℝ),
      (∀ j v, 0 ≤ θ j v) → (∀ j, ∑ v ∈ W j, θ j v = 1) →
      (∀ j v, v ∉ W j → θ j v = 0) →
      ∃ u ∈ W', ∑ v ∈ G.outNbrs u, (∑ j : Fin h, x j * θ j v) ≤ c) :
    ∃ α : Fin m → ℝ, (∀ u, 0 ≤ α u) ∧ (∑ u ∈ W', α u = 1) ∧
      (∀ u, u ∉ W' → α u = 0) ∧
      ∑ j : Fin h, x j * (W j).sup' (hW_ne j) (fun v => ∑ u ∈ W' ∩ G.inNbrs v, α u) ≤ c := by
  -- Apply `exists_dual_or_strict_primal` to the finite matrix `M` indexed by `u ∈ W'` and choices `f ∈ Π_j W_j`!
  -- Actually `K` is the compact convex set of row-score vectors `r ∈ ℝ^{W'}` achieved by `θ` minus `c`.
  let emb : Fin W'.card → Fin m := fun i => (W'.equivFin.symm i).1
  let Choice := (j : Fin h) → { v : Fin m // v ∈ W j }
  have : Nonempty Choice := ⟨fun j => ⟨(hW_ne j).choose, (hW_ne j).choose_spec⟩⟩
  let eC : Fin (Fintype.card Choice) ≃ Choice := (Fintype.equivFin Choice).symm
  -- Build the payoff matrix `M_{u, f} = ∑_j x_j * 1_{u → f(j)} - c`.
  let P (u : Fin W'.card) (f : Fin (Fintype.card Choice)) : ℝ :=
    (∑ j : Fin h, x j * if G.adj (emb u) (eC f j).1 = true then 1 else 0) - c
  -- Show no mixed strategy over `Choice` makes `P` strictly positive on all `u ∈ W'`.
  -- Embed into a square matrix or apply geometric Hahn–Banach directly on `K = conv {P_{:,f}}`.
  let K : Set (Fin W'.card → ℝ) := {r | ∃ p : Fin (Fintype.card Choice) → ℝ,
    (∀ f, 0 ≤ p f) ∧ ∑ f, p f = 1 ∧ ∀ u, r u ≤ ∑ f, p f * P u f}
  have hK_conv : Convex ℝ K := by
    rintro r1 ⟨p1, hp1, hs1, hr1⟩ r2 ⟨p2, hp2, hs2, hr2⟩ a b ha hb hab
    refine ⟨a • p1 + b • p2,
      fun f => add_nonneg (mul_nonneg ha (hp1 f)) (mul_nonneg hb (hp2 f)),
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hs1, hs2, mul_one, hab],
      fun u => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hr1 u) ha) (mul_le_mul_of_nonneg_left (hr2 u) hb)
  have hΔC_comp : IsCompact {p : Fin (Fintype.card Choice) → ℝ | (∀ f, 0 ≤ p f) ∧ ∑ f, p f = 1} := by
    have hsub : {p : Fin (Fintype.card Choice) → ℝ | (∀ f, 0 ≤ p f) ∧ ∑ f, p f = 1} ⊆
        Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun p hp f _ =>
      ⟨hp.1 f, by rw [← hp.2]; exact Finset.single_le_sum (fun g _ => hp.1 g) (Finset.mem_univ f)⟩
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    rw [show {p : Fin (Fintype.card Choice) → ℝ | (∀ f, 0 ≤ p f) ∧ ∑ f, p f = 1} =
        (⋂ f, {p | 0 ≤ p f}) ∩ {p | ∑ f, p f = 1} by ext p; simp]
    exact (isClosed_iInter fun f => isClosed_le continuous_const (continuous_apply f)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun f _ => continuous_apply f) continuous_const)
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro rs r hrs hlim
    choose ps hps_nn hps_sum hps_le using hrs
    obtain ⟨p, hp_mem, φ, hφ_mono, hφ_lim⟩ :=
      hΔC_comp.tendsto_subseq (fun n => ⟨hps_nn n, hps_sum n⟩)
    refine ⟨p, hp_mem.1, hp_mem.2, fun u => ?_⟩
    exact le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hlim u).comp hφ_mono.tendsto_atTop)
      (tendsto_finsetSum Finset.univ fun f _ => ((tendsto_pi_nhds.mp hφ_lim) f).mul_const (P u f))
      (Filter.Eventually.of_forall fun n => hps_le (φ n) u)
  -- For every `ε > 0`, `fun _ => ε` is NOT in `K`!
  have hnot_in : ∀ l : ℕ, (fun _ : Fin W'.card => (1 : ℝ) / (l + 1)) ∉ K := by
    intro l ⟨p, hp_nn, hp_sum, hle⟩
    let θ (j : Fin h) (v : Fin m) : ℝ :=
      ∑ f ∈ Finset.univ.filter (fun f : Fin (Fintype.card Choice) => (eC f j).1 = v), p f
    have hθ_nn : ∀ j v, 0 ≤ θ j v := fun j v => Finset.sum_nonneg fun f _ => hp_nn f
    have hθ_supp : ∀ j v, v ∉ W j → θ j v = 0 := fun j v hv =>
      Finset.sum_eq_zero fun f hf => absurd ((Finset.mem_filter.mp hf).2 ▸ (eC f j).2) hv
    have hθ_sum : ∀ j, ∑ v ∈ W j, θ j v = 1 := fun j => by
      dsimp [θ]
      rw [← Finset.sum_biUnion]
      · rw [show (W j).biUnion (fun v => Finset.univ.filter fun f => (eC f j).1 = v) = Finset.univ by
          ext f; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨(eC f j).1, (eC f j).2, rfl⟩]
        exact hp_sum
      · intro v1 _ v2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro f h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    obtain ⟨u, huW', hu_le⟩ := hno θ hθ_nn hθ_sum hθ_supp
    let ui : Fin W'.card := W'.equivFin ⟨u, huW'⟩
    have hui : emb ui = u := by simp [emb, ui]
    have hscore_eq : ∑ f : Fin (Fintype.card Choice), p f * P ui f =
        (∑ v ∈ G.outNbrs u, ∑ j : Fin h, x j * θ j v) - c := by
      dsimp [P]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, hui]
      congr 1
      calc ∑ f : Fin (Fintype.card Choice), p f * ∑ j : Fin h, x j * (if G.adj u (eC f j).1 = true then 1 else 0)
          = ∑ j : Fin h, ∑ f : Fin (Fintype.card Choice), x j * (p f * (if G.adj u (eC f j).1 = true then 1 else 0)) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => by ring
        _ = ∑ j : Fin h, x j * ∑ v ∈ G.outNbrs u, θ j v := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum]; congr 1
              dsimp [θ]
              calc ∑ f : Fin (Fintype.card Choice), p f * (if G.adj u (eC f j).1 = true then 1 else 0)
                  = ∑ f ∈ Finset.univ.filter (fun f => G.adj u (eC f j).1 = true), p f := by
                      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
                _ = ∑ v ∈ G.outNbrs u, ∑ f ∈ Finset.univ.filter (fun f => (eC f j).1 = v), p f := by
                      rw [← Finset.sum_biUnion]
                      · congr 1; ext f
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                          OrientedDigraph.outNbrs]
                        exact ⟨fun ha => ⟨(eC f j).1, ha, rfl⟩, fun ⟨v, ha, he⟩ => he ▸ ha⟩
                      · intro v1 _ v2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro f h1 h2
                        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = ∑ v ∈ G.outNbrs u, ∑ j : Fin h, x j * θ j v := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have h1 := hle ui
    have hpos : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
    change 1 / ((l : ℝ) + 1) ≤ _ at h1
    linarith
  -- Separate `fun _ => 1/(l+1)` from `K` for each `l`, extract compact subsequence limit `α`!
  have hsep : ∀ l : ℕ, ∃ αl : Fin W'.card → ℝ, (∀ u, 0 ≤ αl u) ∧ ∑ u, αl u = 1 ∧
      ∀ f : Fin (Fintype.card Choice), ∑ u, αl u * P u f ≤ 1 / (l + 1 : ℕ) := by
    intro l
    obtain ⟨φ, t, hφ_K, hφ_pt⟩ :=
      geometric_hahn_banach_closed_point hK_conv hK_closed (hnot_in l)
    let r : Fin W'.card → ℝ := fun u => φ (Pi.single u 1)
    have hφ_eq : ∀ v : Fin W'.card → ℝ, φ v = ∑ u, v u * r u := fun v => by
      have hv : v = ∑ u, v u • Pi.single u (1 : ℝ) := by ext u; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; exact Finset.sum_congr rfl fun u _ => by simp [r, smul_eq_mul]
    have hr_nn : ∀ u, 0 ≤ r u := fun u => by
      by_contra hneg; push Not at hneg
      let f0 : Fin (Fintype.card Choice) := ⟨0, Fintype.card_pos⟩
      let s : ℝ := max 0 ((φ (fun v => P v f0) - t) / r u) + 1
      have hs_nn : 0 ≤ s := by dsimp [s]; positivity
      have hmem : (fun v => P v f0 - s * (Pi.single u (1 : ℝ) : Fin W'.card → ℝ) v) ∈ K :=
        ⟨Pi.single f0 1, fun g => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
          by simp, fun v => by
            have hsingle : ∑ g, (Pi.single f0 (1 : ℝ) : Fin _ → ℝ) g * P v g = P v f0 := by
              rw [Finset.sum_eq_single f0] <;> simp +contextual [Pi.single_eq_of_ne]
            rw [hsingle]
            have : 0 ≤ (Pi.single u (1 : ℝ) : Fin W'.card → ℝ) v := by
              simp only [Pi.single_apply]; split_ifs <;> norm_num
            nlinarith⟩
      have hlt := hφ_K _ hmem
      have heval : φ (fun v => P v f0 - s * (Pi.single u (1 : ℝ) : Fin W'.card → ℝ) v) =
          φ (fun v => P v f0) - s * r u := by
        rw [hφ_eq, hφ_eq]
        have h1 : r u = ∑ v, (Pi.single u (1 : ℝ) : Fin W'.card → ℝ) v * r v := by
          rw [Finset.sum_eq_single u] <;> simp +contextual [Pi.single_eq_of_ne]
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← h1]
      rw [heval] at hlt
      have hsm : (φ (fun v => P v f0) - t) / r u < s := by
        dsimp [s]; linarith [le_max_right 0 ((φ (fun v => P v f0) - t) / r u)]
      have hmul := mul_lt_mul_of_neg_right hsm hneg
      rw [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
      linarith
    have hr_sum_pos : 0 < ∑ u, r u := by
      by_contra hle; push Not at hle
      have hz : ∀ u, r u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hr_nn v).mp
          (le_antisymm hle (Finset.sum_nonneg fun v _ => hr_nn v)) u (Finset.mem_univ u)
      let f0 : Fin (Fintype.card Choice) := ⟨0, Fintype.card_pos⟩
      have hmem : (fun v => P v f0) ∈ K :=
        ⟨Pi.single f0 1, fun g => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
          by simp, fun v => by
            rw [Finset.sum_eq_single f0] <;> simp +contextual [Pi.single_eq_of_ne]⟩
      have h1 := hφ_K _ hmem
      rw [hφ_eq] at h1 hφ_pt; simp [hz] at h1 hφ_pt; linarith
    refine ⟨fun u => r u / ∑ v, r v, fun u => div_nonneg (hr_nn u) (le_of_lt hr_sum_pos),
      by rw [← Finset.sum_div, div_self (ne_of_gt hr_sum_pos)], fun f => ?_⟩
    have hmem : (fun v => P v f) ∈ K :=
      ⟨Pi.single f 1, fun g => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
        by simp, fun v => by
          rw [Finset.sum_eq_single f] <;> simp +contextual [Pi.single_eq_of_ne]⟩
    have h1 := lt_trans (hφ_K _ hmem) hφ_pt
    rw [hφ_eq, hφ_eq] at h1
    have hR : ∑ u, (1 / ((l : ℝ) + 1)) * r u = (1 / ((l : ℝ) + 1)) * ∑ u, r u :=
      (Finset.mul_sum _ _ _).symm
    rw [hR] at h1
    calc ∑ u, r u / (∑ v, r v) * P u f
        = (∑ u, P u f * r u) / ∑ v, r v := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ 1 / (l + 1 : ℕ) := by push_cast; rw [div_le_iff₀ hr_sum_pos]; linarith
  choose αs hαs_nn hαs_sum hαs_le using hsep
  have hΔW_comp : IsCompact {p : Fin W'.card → ℝ | (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1} := by
    have hsub : {p : Fin W'.card → ℝ | (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1} ⊆
        Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun p hp u _ =>
      ⟨hp.1 u, by rw [← hp.2]; exact Finset.single_le_sum (fun v _ => hp.1 v) (Finset.mem_univ u)⟩
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    rw [show {p : Fin W'.card → ℝ | (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1} =
        (⋂ u, {p | 0 ≤ p u}) ∩ {p | ∑ u, p u = 1} by ext p; simp]
    exact (isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun u _ => continuous_apply u) continuous_const)
  obtain ⟨α0, hα0_mem, φ, hφ_mono, hφ_lim⟩ :=
    hΔW_comp.tendsto_subseq (fun l => ⟨hαs_nn l, hαs_sum l⟩)
  have hα0_le : ∀ f : Fin (Fintype.card Choice), ∑ u, α0 u * P u f ≤ 0 := fun f => by
    have hL := tendsto_finsetSum Finset.univ fun u _ =>
      ((tendsto_pi_nhds.mp hφ_lim) u).mul_const (P u f)
    have hR : Filter.Tendsto (fun m => (1 : ℝ) / (φ m + 1 : ℕ)) Filter.atTop (nhds 0) := by
      have htop : Filter.Tendsto (fun m => ((φ m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun m => Nat.le_succ (φ m)) hφ_mono.tendsto_atTop)
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp htop
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hαs_le (φ m) f)
  let α (u : Fin m) : ℝ := if hu : u ∈ W' then α0 (W'.equivFin ⟨u, hu⟩) else 0
  refine ⟨α, fun u => by dsimp [α]; split_ifs; exact hα0_mem.1 _; rfl, ?_,
    fun u hu => by simp [α, hu], ?_⟩
  · calc ∑ u ∈ W', α u = ∑ x : W', α0 (W'.equivFin x) := by
          rw [← Finset.sum_coe_sort W' α]; refine Finset.sum_congr rfl fun x _ => by simp [α, x.2]
      _ = ∑ i : Fin W'.card, α0 i := Equiv.sum_comp W'.equivFin α0
      _ = 1 := hα0_mem.2
  · -- Pick `f*` maximizing `α(I_G(v) ∩ W')` independently on each `W j`!
    let fstar_choice : Choice := fun j =>
      ⟨(Finset.exists_max_image (W j) (fun v => ∑ u ∈ W' ∩ G.inNbrs v, α u) (hW_ne j)).choose,
       (Finset.exists_max_image (W j) (fun v => ∑ u ∈ W' ∩ G.inNbrs v, α u) (hW_ne j)).choose_spec.1⟩
    let fstar : Fin (Fintype.card Choice) := eC.symm fstar_choice
    have hspec := hα0_le fstar
    have hsup_eq : ∀ j : Fin h,
        (W j).sup' (hW_ne j) (fun v => ∑ u ∈ W' ∩ G.inNbrs v, α u) =
        ∑ u ∈ W' ∩ G.inNbrs (eC fstar j).1, α u := fun j => by
      have hch := (Finset.exists_max_image (W j) (fun v => ∑ u ∈ W' ∩ G.inNbrs v, α u) (hW_ne j)).choose_spec
      have heq : (eC fstar j).1 = (Finset.exists_max_image (W j)
          (fun v => ∑ u ∈ W' ∩ G.inNbrs v, α u) (hW_ne j)).choose := by
        simp [fstar, fstar_choice, eC]
      rw [heq]
      exact le_antisymm (Finset.sup'_le _ _ hch.2)
        (Finset.le_sup' (f := fun v => ∑ u ∈ W' ∩ G.inNbrs v, α u) hch.1)
    have hsum_eq : ∑ u, α0 u * P u fstar =
        (∑ j : Fin h, x j * ∑ u ∈ W' ∩ G.inNbrs (eC fstar j).1, α u) - c := by
      dsimp [P]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα0_mem.2, one_mul]
      congr 1
      calc ∑ u : Fin W'.card, α0 u * ∑ j : Fin h, x j * (if G.adj (emb u) (eC fstar j).1 = true then 1 else 0)
          = ∑ j : Fin h, x j * ∑ u : Fin W'.card, α0 u * (if G.adj (emb u) (eC fstar j).1 = true then 1 else 0) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ j : Fin h, x j * ∑ u ∈ W' ∩ G.inNbrs (eC fstar j).1, α u := by
              refine Finset.sum_congr rfl fun j _ => ?_; congr 1
              calc ∑ u : Fin W'.card, α0 u * (if G.adj (emb u) (eC fstar j).1 = true then 1 else 0)
                  = ∑ x : W', α0 (W'.equivFin x) * (if G.adj x.1 (eC fstar j).1 = true then 1 else 0) := by
                      rw [← Equiv.sum_comp W'.equivFin]; congr 1; ext x; simp [emb]
                _ = ∑ u ∈ W', α u * (if G.adj u (eC fstar j).1 = true then 1 else 0) := by
                      rw [← Finset.sum_coe_sort W']; refine Finset.sum_congr rfl fun x _ => by simp [α, x.2]
                _ = ∑ u ∈ W' ∩ G.inNbrs (eC fstar j).1, α u := by
                      rw [show W' ∩ G.inNbrs (eC fstar j).1 =
                        W'.filter (fun u => G.adj u (eC fstar j).1 = true) by
                          ext u; simp [OrientedDigraph.inNbrs]]
                      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp_rw [hsup_eq]; linarith

/-- **Exact Deletion Test (`V47` §6.1):**
    For `K = A - b J` minimal strict (`H = K⁻¹ ≥ 0`, `A` nonnegative) and `0 ≤ D ≤ A`,
    `A - D` passes the strict test at `b` on some nonempty support iff there exists `a > 0`
    with `H D a < a` (note `H D a ≥ 0` automatically since `H ≥ 0, D ≥ 0`). -/
theorem exact_deletion_test {h : ℕ} (hh : 0 < h)
    (A D : Matrix (Fin h) (Fin h) ℝ) (b : ℝ) (_hb : 0 < b)
    (hmin : IsMinimalStrictKernel (A - b • allOnesMat h))
    (hH_unit : IsUnit (A - b • allOnesMat h).det)
    (hH_nn : ∀ i j, 0 ≤ (A - b • allOnesMat h)⁻¹ i j)
    (hD_nn : ∀ i j, 0 ≤ D i j) :
    let H := (A - b • allOnesMat h)⁻¹
    (∃ w : Fin h → ℝ, PassesStrictTest (A - D) b w) ↔
      ∃ a : Fin h → ℝ, (∀ i, 0 < a i) ∧ (∀ i, ((H * D).mulVec a) i < a i) := by
  intro H
  have hHK : H * (A - b • allOnesMat h) = 1 := Matrix.nonsing_inv_mul _ hH_unit
  have hKH : (A - b • allOnesMat h) * H = 1 := Matrix.mul_nonsing_inv _ hH_unit
  have hH_row_pos : ∀ i : Fin h, ∃ j : Fin h, 0 < H i j := by
    intro i; by_contra hall; push Not at hall
    have hz : ∀ j, H i j = 0 := fun j => le_antisymm (hall j) (hH_nn i j)
    have h1 := congrFun (congrFun hHK i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [hz] at h1
  constructor
  · rintro ⟨w, hw_law, hw_strict⟩
    -- By minimality of `A - b J`, `w` has full support `w > 0`!
    have hw_pos : ∀ i : Fin h, 0 < w i := by
      intro i; by_contra hle; push Not at hle
      have hwi : w i = 0 := le_antisymm hle (hw_law.1 i)
      let S := Finset.univ.filter fun j : Fin h => 0 < w j
      have hS_ne : S.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hz : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ => by
          by_contra hne
          have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hw_law.1 j) (Ne.symm hne)⟩
          rw [he] at hm; exact Finset.notMem_empty _ hm
        linarith [hw_law.2]
      have hS_prop : S ≠ Finset.univ := fun heq => by
        have := heq ▸ Finset.mem_univ i
        have := (Finset.mem_filter.mp this).2; linarith
      refine hmin.no_proper_witness S hS_ne hS_prop w (fun x _ => hw_law.1 x) (fun x hxS => ?_)
      have hxpos : 0 < w x := (Finset.mem_filter.mp hxS).2
      have hst := hw_strict x hxpos
      have hle_D : ((A - D).mulVec w) x ≤ (A.mulVec w) x := by
        simp only [Matrix.sub_mulVec, Pi.sub_apply]
        have : 0 ≤ (D.mulVec w) x := by
          dsimp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hD_nn x j) (hw_law.1 j)
        linarith
      have hsub_eq : ∑ j ∈ S, (A - b • allOnesMat h) x j * w j = ((A - b • allOnesMat h).mulVec w) x := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
        have : w j = 0 := le_antisymm (not_lt.mp fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (hw_law.1 j)
        simp [this]
      rw [hsub_eq]
      have hA_sub : ((A - b • allOnesMat h).mulVec w) x = (A.mulVec w) x - b := by
        have hJ : ((allOnesMat h).mulVec w) x = 1 := by
          simp only [allOnesMat, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]; exact hw_law.2
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hJ, mul_one]
      rw [hA_sub]
      simp only [Matrix.sub_mulVec, Pi.sub_apply] at hst hle_D
      linarith
    refine ⟨w, hw_pos, fun i => ?_⟩
    have hdiff : ∀ j : Fin h, 0 < ((A - b • allOnesMat h - D).mulVec w) j := fun j => by
      have hst := hw_strict j (hw_pos j)
      have heq : ((A - b • allOnesMat h - D).mulVec w) j = ((A - D).mulVec w) j - b := by
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hw_law.2]
        ring
      linarith
    obtain ⟨j0, hj0⟩ := hH_row_pos i
    have hpos : 0 < (H.mulVec ((A - b • allOnesMat h - D).mulVec w)) i :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hH_nn i j) (le_of_lt (hdiff j)))
        ⟨j0, Finset.mem_univ j0, mul_pos hj0 (hdiff j0)⟩
    have hsimp : (H.mulVec ((A - b • allOnesMat h - D).mulVec w)) i = w i - ((H * D).mulVec w) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hHK, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
    linarith
  · rintro ⟨a, ha_pos, ha_lt⟩
    -- Contracting norm `‖u‖_a = max_i |u_i| / a_i`: `ρ := max_i (HDa)_i / a_i < 1`.
    let M := H * D
    have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => by
      dsimp only [M, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hH_nn i k) (hD_nn k j)
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin h => (M.mulVec a) i / a i) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    set ρ : ℝ := (M.mulVec a) i0 / a i0
    have hρ_nn : 0 ≤ ρ := div_nonneg (by
      dsimp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hM_nn i0 j) (le_of_lt (ha_pos j)))
      (le_of_lt (ha_pos i0))
    have hρ_lt : ρ < 1 := (div_lt_one (ha_pos i0)).mpr (ha_lt i0)
    have hpow_le : ∀ (k : ℕ) (i : Fin h), ((M ^ k).mulVec a) i ≤ ρ ^ k * a i := by
      intro k; induction k with
      | zero => intro i; simp
      | succ k ih =>
          intro i
          rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
          have h1 : (M.mulVec ((M ^ k).mulVec a)) i ≤ (M.mulVec (fun j => ρ ^ k * a j)) i := by
            dsimp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM_nn i j)
          have h2 : (M.mulVec (fun j => ρ ^ k * a j)) i = ρ ^ k * (M.mulVec a) i := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          have h3 : (M.mulVec a) i ≤ ρ * a i := by
            have := hi0_max i (Finset.mem_univ i)
            rwa [div_le_iff₀ (ha_pos i)] at this
          nlinarith [pow_nonneg hρ_nn k]
    have hpow_nn : ∀ (k : ℕ) (i j : Fin h), 0 ≤ (M ^ k) i j := by
      intro k; induction k with
      | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
      | succ k ih =>
          intro i j; rw [pow_succ', Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (hM_nn i l) (ih l j)
    let u0 : Fin h → ℝ := H.mulVec (fun _ => 1)
    have hu0_pos : ∀ i, 0 < u0 i := fun i => by
      obtain ⟨j0, hj0⟩ := hH_row_pos i
      dsimp only [u0, Matrix.mulVec, dotProduct]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hH_nn i j) zero_le_one)
        ⟨j0, Finset.mem_univ j0, by linarith⟩
    obtain ⟨im, _, him_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin h => u0 i / a i) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    set C : ℝ := u0 im / a im
    have hC_pos : 0 < C := div_pos (hu0_pos im) (ha_pos im)
    have hu0_le : ∀ i, u0 i ≤ C * a i := fun i => (div_le_iff₀ (ha_pos i)).mp (him_max i (Finset.mem_univ i))
    have hterm_le : ∀ (k : ℕ) (i : Fin h),
        0 ≤ ((M ^ k).mulVec u0) i ∧ ((M ^ k).mulVec u0) i ≤ C * a i * ρ ^ k := by
      intro k i
      refine ⟨by
          dsimp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hpow_nn k i j) (le_of_lt (hu0_pos j)), ?_⟩
      calc ((M ^ k).mulVec u0) i
          ≤ ((M ^ k).mulVec (fun j => C * a j)) i := by
              dsimp only [Matrix.mulVec, dotProduct]
              exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu0_le j) (hpow_nn k i j)
        _ = C * ((M ^ k).mulVec a) i := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ C * (ρ ^ k * a i) := mul_le_mul_of_nonneg_left (hpow_le k i) (le_of_lt hC_pos)
        _ = C * a i * ρ ^ k := by ring
    -- Define Neumann series `w = ∑' k, M^k *ᵥ u0`.
    let v (i : Fin h) : ℝ := ∑' k : ℕ, ((M ^ k).mulVec u0) i
    have hsumm : ∀ i : Fin h, Summable (fun k : ℕ => ((M ^ k).mulVec u0) i) := fun i =>
      Summable.of_nonneg_of_le (fun k => (hterm_le k i).1) (fun k => (hterm_le k i).2)
        ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left (C * a i))
    have hv_pos : ∀ i : Fin h, 0 < v i := fun i =>
      lt_of_lt_of_le (by simpa using hu0_pos i)
        ((hsumm i).le_tsum 0 fun k _ => (hterm_le k i).1)
    have hMv : ∀ i : Fin h, v i - (M.mulVec v) i = u0 i := fun i => by
      have htsum_step := (hsumm i).tsum_eq_zero_add
      have h0 : ((M ^ 0).mulVec u0) i = u0 i := by simp
      have hshift : ∑' k : ℕ, ((M ^ (k + 1)).mulVec u0) i = (M.mulVec v) i := by
        have hsum_in : ∀ k : ℕ, ((M ^ (k + 1)).mulVec u0) i =
            ∑ j : Fin h, M i j * ((M ^ k).mulVec u0) j := fun k => by
          rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
        simp_rw [hsum_in]
        rw [Summable.tsum_finsetSum (fun j _ => (hsumm j).mul_left (M i j))]
        simp only [Matrix.mulVec, dotProduct, v]
        exact Finset.sum_congr rfl fun j _ => tsum_mul_left
      rw [h0, hshift] at htsum_step
      linarith
    have hKv : ∀ i : Fin h, ((A - b • allOnesMat h - D).mulVec v) i = 1 := fun i => by
      have h1 : (A - b • allOnesMat h).mulVec (v - M.mulVec v) = (A - b • allOnesMat h).mulVec u0 :=
        congrArg _ (funext hMv)
      have hL : (A - b • allOnesMat h).mulVec (v - M.mulVec v) = (A - b • allOnesMat h - D).mulVec v := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          show (A - b • allOnesMat h) * M = D by dsimp [M]; rw [← Matrix.mul_assoc, hKH, Matrix.one_mul],
          ← Matrix.sub_mulVec]
      have hR : (A - b • allOnesMat h).mulVec u0 = fun _ => 1 := by
        dsimp [u0]; rw [Matrix.mulVec_mulVec, hKH, Matrix.one_mulVec]
      rw [hL, hR] at h1; exact congrFun h1 i
    have hv_sum_pos : 0 < ∑ i : Fin h, v i :=
      Finset.sum_pos (fun i _ => hv_pos i) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    refine ⟨fun i => v i / ∑ j, v j,
      ⟨fun i => div_nonneg (le_of_lt (hv_pos i)) (le_of_lt hv_sum_pos),
       by rw [← Finset.sum_div, div_self (ne_of_gt hv_sum_pos)]⟩,
      fun i _ => ?_⟩
    have hi : ((A - D).mulVec v) i - b * ∑ k : Fin h, v k = 1 := by
      have hKv_i := hKv i
      have heq : ((A - b • allOnesMat h - D).mulVec v) i =
          ((A - D).mulVec v) i - b * ∑ k : Fin h, v k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          allOnesMat, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        ring
      linarith
    have hdiv : ((A - D).mulVec (fun j => v j / ∑ k, v k)) i =
        ((A - D).mulVec v) i / ∑ k, v k := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiv, lt_div_iff₀ hv_sum_pos]
    linarith

/-- **Simultaneous Private-Representative Alternative (`V47` §6.1, Eq. 17) &
    Universal Selector Loss Lower Bound (`Eq. 19`):**
    On minimal strict `K = A - b J` (`b > 0`, `H = K⁻¹ ≥ 0`), with nonempty representative sets
    `T_j` (`W = ⋃_j T_j`) and guaranteed columns `0 ≤ B_v ≤ A_{:j}` for `v ∈ T_j`,
    **EXACTLY ONE** of:
    1. Private representatives `g : Fin h → Fin m` (`g j ∈ T j` and `∀ j' ≠ j, g j ∉ T j'`)
       with probability law `w` satisfying `∀ i, b < ∑_j w_j B i (g j)`;
    2. Single row law `α` satisfying `∀ j, b ≤ αᵀ A_{:j}` and `∀ v ∈ W, αᵀ B_{:v} ≤ b`. -/
theorem private_representative_alternative {h m : ℕ} (hh : 0 < h)
    (A : Matrix (Fin h) (Fin h) ℝ) (b : ℝ) (hb : 0 < b)
    (_hA_nn : ∀ i j, 0 ≤ A i j)
    (hmin : IsMinimalStrictKernel (A - b • allOnesMat h))
    (hH_unit : IsUnit (A - b • allOnesMat h).det)
    (hH_nn : ∀ i j, 0 ≤ (A - b • allOnesMat h)⁻¹ i j)
    (T : Fin h → Finset (Fin m)) (hT_ne : ∀ j, (T j).Nonempty)
    (B : Matrix (Fin h) (Fin m) ℝ)
    (_hB_nn : ∀ i v, 0 ≤ B i v)
    (hB_le : ∀ j v, v ∈ T j → ∀ i, B i v ≤ A i j) :
    let W := Finset.univ.biUnion T
    Xor
      (∃ (g : Fin h → Fin m) (w : Fin h → ℝ),
        (∀ j, g j ∈ T j) ∧ (∀ j j', j ≠ j' → g j ∉ T j') ∧
        IsProbLaw w ∧ ∀ i, b < ∑ j : Fin h, w j * B i (g j))
      (∃ α : Fin h → ℝ, IsProbLaw α ∧
        (∀ j, b ≤ ∑ i : Fin h, α i * A i j) ∧
        (∀ v ∈ W, ∑ i : Fin h, α i * B i v ≤ b)) := by
  intro W
  let H := (A - b • allOnesMat h)⁻¹
  have hHK : H * (A - b • allOnesMat h) = 1 := Matrix.nonsing_inv_mul _ hH_unit
  have hKH : (A - b • allOnesMat h) * H = 1 := Matrix.mul_nonsing_inv _ hH_unit
  have hH_row_pos : ∀ i : Fin h, ∃ j : Fin h, 0 < H i j := by
    intro i; by_contra hall; push Not at hall
    have hz : ∀ j, H i j = 0 := fun j => le_antisymm (hall j) (hH_nn i j)
    have h1 := congrFun (congrFun hHK i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1; simp [hz] at h1
  -- Mutual exclusion first: (1) and (2) cannot coexist!
  have hnot_both : ¬((∃ (g : Fin h → Fin m) (w : Fin h → ℝ),
      (∀ j, g j ∈ T j) ∧ (∀ j j', j ≠ j' → g j ∉ T j') ∧
      IsProbLaw w ∧ ∀ i, b < ∑ j, w j * B i (g j)) ∧
      (∃ α : Fin h → ℝ, IsProbLaw α ∧ (∀ j, b ≤ ∑ i, α i * A i j) ∧
        (∀ v ∈ W, ∑ i, α i * B i v ≤ b))) := by
    rintro ⟨⟨g, w, hg_mem, _, hw_law, hw_st⟩, ⟨α, hα_law, _, hα_B⟩⟩
    obtain ⟨i0, hi0⟩ : ∃ i0, 0 < α i0 := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hα_law.1 i), hα_law.2]
    have hL : b < ∑ i : Fin h, α i * ∑ j : Fin h, w j * B i (g j) := by
      calc b = ∑ i : Fin h, α i * b := by rw [← Finset.sum_mul, hα_law.2, one_mul]
        _ < ∑ i : Fin h, α i * ∑ j : Fin h, w j * B i (g j) :=
            Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hw_st i)) (hα_law.1 i))
              ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hw_st i0) hi0⟩
    have hR : ∑ i : Fin h, α i * ∑ j : Fin h, w j * B i (g j) ≤ b := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ j : Fin h, ∑ i : Fin h, α i * (w j * B i (g j))
          = ∑ j : Fin h, w j * ∑ i : Fin h, α i * B i (g j) :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ j : Fin h, w j * b :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (hα_B (g j) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hg_mem j⟩)) (hw_law.1 j)
        _ = b := by rw [← Finset.sum_mul, hw_law.2, one_mul]
    linarith
  -- Helper: Carathéodory thinning turns ANY law `z` on `W` with `B z > b 1` into private outcome 1!
  have hpriv_of_any : (∃ z : Fin m → ℝ, (∀ v, 0 ≤ z v) ∧ (∀ v, v ∉ W → z v = 0) ∧
      (∑ v ∈ W, z v = 1) ∧ ∀ i : Fin h, b < ∑ v ∈ W, B i v * z v) →
      ∃ (g : Fin h → Fin m) (w : Fin h → ℝ),
        (∀ j, g j ∈ T j) ∧ (∀ j j', j ≠ j' → g j ∉ T j') ∧
        IsProbLaw w ∧ ∀ i, b < ∑ j : Fin h, w j * B i (g j) := by
    rintro ⟨z, hz_nn, hz_supp, hz_sum, hz_st⟩
    -- Rescale to `a ≥ 0` with `B a ≥ 1` and `∑ a < 1/b`.
    obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin h => ∑ v ∈ W, B i v * z v) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    set μ := ∑ v ∈ W, B i0 v * z v
    have hμ_gt : b < μ := hz_st i0
    have hμ_pos : 0 < μ := lt_trans hb hμ_gt
    have hex_thin : ∃ k : ℕ, ∃ a : Fin m → ℝ, (Finset.univ.filter fun v => 0 < a v).card = k ∧
        (∀ v, 0 ≤ a v) ∧ (∀ v, v ∉ W → a v = 0) ∧
        (∑ v ∈ W, a v < 1 / b) ∧ (∀ i : Fin h, 1 ≤ ∑ v ∈ W, B i v * a v) := by
      refine ⟨_, fun v => z v / μ, rfl, fun v => div_nonneg (hz_nn v) (le_of_lt hμ_pos),
        fun v hv => by simp [hz_supp v hv], ?_, fun i => ?_⟩
      · rw [← Finset.sum_div, hz_sum, div_lt_div_iff₀ hμ_pos hb]; linarith
      · rw [show ∑ v ∈ W, B i v * (z v / μ) = (∑ v ∈ W, B i v * z v) / μ by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by ring]
        exact (one_le_div hμ_pos).mpr (hi0_min i (Finset.mem_univ i))
    classical
    obtain ⟨a, ha_card, ha_nn, ha_supp, ha_sum, ha_ge⟩ := Nat.find_spec hex_thin
    let supp := Finset.univ.filter fun v : Fin m => 0 < a v
    have hsupp_sub : supp ⊆ W := fun v hv => by
      by_contra hnot; have := ha_supp v hnot; linarith [(Finset.mem_filter.mp hv).2]
    have hsupp_card_le : supp.card ≤ h := by
      by_contra hgt; push Not at hgt
      let Lmap : (supp → ℝ) →ₗ[ℝ] (Fin h → ℝ) :=
        { toFun := fun c i => ∑ v : supp, B i v.1 * c v
          map_add' := fun c1 c2 => funext fun i => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r c => funext fun i => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring }
      have hker_nt : 0 < Module.finrank ℝ (LinearMap.ker Lmap) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Lmap
        have hdom : Module.finrank ℝ (supp → ℝ) = supp.card := by simp
        have hrange : Module.finrank ℝ (LinearMap.range Lmap) ≤ h := by
          have := Submodule.finrank_le (LinearMap.range Lmap)
          simpa [Module.finrank_pi] using this
        omega
      have hne_bot : LinearMap.ker Lmap ≠ ⊥ := fun hbot => by
        rw [hbot] at hker_nt; simp at hker_nt
      obtain ⟨c0, hc0_mem, hc0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      -- Orient `c0` so `∑ c ≤ 0` and at least one coordinate is negative!
      obtain ⟨c, hc_ker, hc_ne, hc_sum⟩ :
          ∃ c : supp → ℝ, Lmap c = 0 ∧ c ≠ 0 ∧ ∑ v : supp, c v ≤ 0 := by
        by_cases h1 : ∑ v : supp, c0 v ≤ 0
        · exact ⟨c0, LinearMap.mem_ker.mp hc0_mem, hc0_ne, h1⟩
        · have h1' : 0 < ∑ v : supp, c0 v := lt_of_not_ge h1
          exact ⟨-c0, by rw [map_neg, LinearMap.mem_ker.mp hc0_mem, neg_zero],
            neg_ne_zero.mpr hc0_ne, by
              change ∑ v : supp, -c0 v ≤ 0; rw [Finset.sum_neg_distrib]; linarith⟩
      have hnonzero : ∃ v : supp, c v ≠ 0 := by
        by_contra hall; push Not at hall; exact hc_ne (funext hall)
      have hc_neg : (supp.filter fun v => ∃ hv : v ∈ supp, c ⟨v, hv⟩ < 0).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hc_nn : ∀ v : supp, 0 ≤ c v := fun v => by
          by_contra hlt; push Not at hlt
          have hm : v.1 ∈ supp.filter fun x => ∃ hx : x ∈ supp, c ⟨x, hx⟩ < 0 :=
            Finset.mem_filter.mpr ⟨v.2, v.2, hlt⟩
          rw [he] at hm; exact Finset.notMem_empty _ hm
        have hc_zero : ∀ v : supp, c v = 0 := fun v =>
          (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hc_nn u).mp
            (le_antisymm hc_sum (Finset.sum_nonneg fun u _ => hc_nn u)) v (Finset.mem_univ v)
        obtain ⟨v, hv⟩ := hnonzero
        exact hv (hc_zero v)
      let negS := Finset.univ.filter fun v : supp => c v < 0
      have hnegS_ne : negS.Nonempty := by
        obtain ⟨v, hv⟩ := hc_neg
        obtain ⟨hv_s, hlt⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨⟨v, hv_s⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      obtain ⟨v0, hv0, hv0_min⟩ := Finset.exists_min_image negS (fun v : supp => a v.1 / (-c v)) hnegS_ne
      set t := a v0.1 / (-c v0)
      have ht_pos : 0 < t := div_pos (Finset.mem_filter.mp v0.2).2 (by linarith [(Finset.mem_filter.mp hv0).2])
      let a' : Fin m → ℝ := fun v => if hv : v ∈ supp then a v + t * c ⟨v, hv⟩ else 0
      have ha'_nn : ∀ v, 0 ≤ a' v := fun v => by
        dsimp [a']; split_ifs with hv
        · by_cases hcneg : c ⟨v, hv⟩ < 0
          · have hle := hv0_min ⟨v, hv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcneg⟩)
            have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ -c ⟨v, hv⟩)
            rw [div_mul_cancel₀ _ (by linarith : -c ⟨v, hv⟩ ≠ 0)] at hmul
            linarith
          · nlinarith [ht_pos, (Finset.mem_filter.mp hv).2]
        · rfl
      have ha'_supp : ∀ v, v ∉ W → a' v = 0 := fun v hv => by
        dsimp [a']; rw [dite_eq_right (fun h => hv (hsupp_sub h))]
      have ha'_sum : ∑ v ∈ W, a' v < 1 / b := by
        have h1 : ∑ v ∈ W, a' v = ∑ v ∈ W, a v + t * ∑ v : supp, c v := by
          calc ∑ v ∈ W, a' v = ∑ v ∈ supp, a' v :=
                (Finset.sum_subset hsupp_sub fun v _ hvn => by simp [a', hvn]).symm
            _ = ∑ v : supp, (a v.1 + t * c v) := by
                rw [← Finset.sum_coe_sort supp]; refine Finset.sum_congr rfl fun v _ => by simp [a', v.2]
            _ = (∑ v : supp, a v.1) + t * ∑ v : supp, c v := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = (∑ v ∈ W, a v) + t * ∑ v : supp, c v := by
                congr 1; rw [Finset.sum_coe_sort supp]
                exact Finset.sum_subset hsupp_sub fun v _ hvn =>
                  le_antisymm (not_lt.mp fun hp => hvn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (ha_nn v)
        nlinarith [ha_sum, ht_pos, hc_sum]
      have ha'_ge : ∀ i : Fin h, 1 ≤ ∑ v ∈ W, B i v * a' v := fun i => by
        have h1 : ∑ v ∈ W, B i v * a' v = ∑ v ∈ W, B i v * a v + t * (Lmap c) i := by
          calc ∑ v ∈ W, B i v * a' v = ∑ v ∈ supp, B i v * a' v :=
                (Finset.sum_subset hsupp_sub fun v _ hvn => by simp [a', hvn]).symm
            _ = ∑ v : supp, (B i v.1 * a v.1 + t * (B i v.1 * c v)) := by
                rw [← Finset.sum_coe_sort supp]; refine Finset.sum_congr rfl fun v _ => by simp [a', v.2]; ring
            _ = (∑ v : supp, B i v.1 * a v.1) + t * ∑ v : supp, B i v.1 * c v := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = (∑ v ∈ W, B i v * a v) + t * (Lmap c) i := by
                congr 1
                calc ∑ v : supp, B i v.1 * a v.1
                    = ∑ v ∈ supp, B i v * a v := Finset.sum_coe_sort supp (fun x => B i x * a x)
                  _ = ∑ v ∈ W, B i v * a v := Finset.sum_subset hsupp_sub fun v _ hvn => by
                        have : a v = 0 := le_antisymm (not_lt.mp fun hp => hvn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (ha_nn v)
                        simp [this]
        rw [h1, hc_ker, Pi.zero_apply, mul_zero, add_zero]; exact ha_ge i
      have hcard_lt : (Finset.univ.filter fun v => 0 < a' v).card < Nat.find hex_thin := by
        rw [← ha_card]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun heq => ?_⟩)
        · have hp := (Finset.mem_filter.mp hv).2
          by_contra hvn
          have hvn' : v ∉ supp := hvn
          dsimp [a'] at hp; rw [dite_eq_right hvn'] at hp; linarith
        · have hm : v0.1 ∈ Finset.univ.filter fun v => 0 < a' v := heq ▸ v0.2
          have hp := (Finset.mem_filter.mp hm).2
          simp only [a', v0.2, ↓reduceDIte] at hp
          have hzero : a v0.1 + t * c v0 = 0 := by
            dsimp [t]; have hne : c v0 ≠ 0 := ne_of_lt (Finset.mem_filter.mp hv0).2
            field_simp [hne]; ring
          linarith
      exact Nat.find_min hex_thin hcard_lt ⟨a', rfl, ha'_nn, ha'_supp, ha'_sum, ha'_ge⟩
    -- Every assignment `assign : supp → Fin h` with `v ∈ T (assign v)` MUST be surjective onto `Fin h`!
    have hassign_surj : ∀ (assign : Fin m → Fin h),
        (∀ v ∈ supp, v ∈ T (assign v)) →
        ∀ j : Fin h, ∃ v ∈ supp, assign v = j := by
      intro assign hvalid
      let S : Finset (Fin h) := supp.image assign
      have hS_ne : S.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hsupp_e : supp = ∅ := Finset.image_eq_empty.mp he
        have := ha_ge ⟨0, hh⟩
        have h0 : ∑ v ∈ W, B ⟨0, hh⟩ v * a v = 0 := Finset.sum_eq_zero fun v _ => by
          have : a v = 0 := le_antisymm (not_lt.mp fun hp => by
            have : v ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
            rw [hsupp_e] at this; exact Finset.notMem_empty _ this) (ha_nn v)
          simp [this]
        linarith
      by_contra hnot_surj; push Not at hnot_surj
      obtain ⟨jmiss, hjmiss⟩ := hnot_surj
      have hS_prop : S ≠ Finset.univ := fun heq => by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ jmiss)
        exact hjmiss v hv hveq
      let u : Fin h → ℝ := fun j => ∑ v ∈ supp.filter (fun v => assign v = j), a v
      have hu_sum : ∑ j ∈ S, u j = ∑ v ∈ W, a v := by
        dsimp [u]
        rw [← Finset.sum_biUnion]
        · rw [show S.biUnion (fun j => supp.filter fun v => assign v = j) = supp by
            ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_image]
            exact ⟨fun ⟨_, _, hv, _⟩ => hv, fun hv => ⟨assign v, ⟨v, hv, rfl⟩, hv, rfl⟩⟩]
          exact Finset.sum_subset hsupp_sub fun v _ hvn =>
            le_antisymm (not_lt.mp fun hp => hvn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (ha_nn v)
        · intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      refine hmin.no_proper_witness S hS_ne hS_prop u
        (fun j _ => Finset.sum_nonneg fun v _ => ha_nn v) (fun i _ => ?_)
      have hge1 := ha_ge i
      have hA_ge : ∑ v ∈ W, B i v * a v ≤ ∑ j ∈ S, A i j * u j := by
        calc ∑ v ∈ W, B i v * a v = ∑ v ∈ supp, B i v * a v :=
              (Finset.sum_subset hsupp_sub fun v _ hvn => by
                have : a v = 0 := le_antisymm (not_lt.mp fun hp => hvn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (ha_nn v)
                simp [this]).symm
          _ = ∑ j ∈ S, ∑ v ∈ supp.filter (fun v => assign v = j), B i v * a v := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_image]
                exact ⟨fun hv => ⟨assign v, ⟨v, hv, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
              · intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ ≤ ∑ j ∈ S, A i j * ∑ v ∈ supp.filter (fun v => assign v = j), a v := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun v hv => ?_
              have ⟨hvs, hveq⟩ := Finset.mem_filter.mp hv
              exact mul_le_mul_of_nonneg_right (hB_le j v (hveq ▸ hvalid v hvs) i) (ha_nn v)
      have hK_val : ∑ j ∈ S, (A - b • allOnesMat h) i j * u j =
          (∑ j ∈ S, A i j * u j) - b * ∑ j ∈ S, u j := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply,
          smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hK_val, hu_sum]
      have : b * ∑ v ∈ W, a v < 1 := by
        have := (lt_div_iff₀ hb).mp ha_sum; linarith
      linarith
    -- Pick any valid assignment `assign`, prove `supp.card = h`, bijective, and every vertex is PRIVATE!
    let assign (v : Fin m) : Fin h :=
      if hv : v ∈ W then (Finset.mem_biUnion.mp hv).choose else ⟨0, hh⟩
    have hassign_valid : ∀ v ∈ supp, v ∈ T (assign v) := fun v hv => by
      have hvW := hsupp_sub hv
      simp only [assign, hvW, ↓reduceDIte]
      exact (Finset.mem_biUnion.mp hvW).choose_spec.2
    have hsurj := hassign_surj assign hassign_valid
    have hcard_eq : supp.card = h := by
      have hge : h ≤ supp.card := by
        have : (Finset.univ : Finset (Fin h)) ⊆ supp.image assign := fun j _ =>
          Finset.mem_image.mpr (hsurj j)
        calc h = (Finset.univ : Finset (Fin h)).card := by simp
          _ ≤ (supp.image assign).card := Finset.card_le_card this
          _ ≤ supp.card := Finset.card_image_le
      omega
    have hbij : Set.BijOn assign (supp : Set (Fin m)) (Set.univ : Set (Fin h)) := by
      refine ⟨fun _ _ => Set.mem_univ _, ?_, fun j _ => hsurj j⟩
      have hcard_img : (supp.image assign).card = supp.card := by
        have : supp.image assign = Finset.univ := Finset.eq_univ_of_forall fun j =>
          Finset.mem_image.mpr (hsurj j)
        rw [this, Finset.card_univ, Fintype.card_fin, hcard_eq]
      exact Finset.injOn_of_card_image_eq hcard_img
    let g (j : Fin h) : Fin m := (hsurj j).choose
    have hg_supp : ∀ j, g j ∈ supp := fun j => (hsurj j).choose_spec.1
    have hg_assign : ∀ j, assign (g j) = j := fun j => (hsurj j).choose_spec.2
    have hg_mem : ∀ j, g j ∈ T j := fun j => by
      have := hassign_valid (g j) (hg_supp j); rwa [hg_assign j] at this
    have hg_priv : ∀ j j', j ≠ j' → g j ∉ T j' := by
      intro j j' hne hmem
      let assign' (v : Fin m) : Fin h := if v = g j then j' else assign v
      have hval' : ∀ v ∈ supp, v ∈ T (assign' v) := fun v hv => by
        dsimp [assign']; split_ifs with h1
        · rwa [h1]
        · exact hassign_valid v hv
      obtain ⟨v, hv, hveq⟩ := hassign_surj assign' hval' j
      dsimp [assign'] at hveq
      split_ifs at hveq with h1
      · exact hne hveq.symm
      · have hvgj : v = g j := hbij.injOn hv (hg_supp j) (hveq.trans (hg_assign j).symm)
        exact h1 hvgj
    have hS_pos : 0 < ∑ j : Fin h, a (g j) :=
      Finset.sum_pos (fun j _ => (Finset.mem_filter.mp (hg_supp j)).2) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    have hS_eq : ∑ j : Fin h, a (g j) = ∑ v ∈ W, a v := by
      have hg_inj : Function.Injective g := fun j1 j2 h => by
        have := congrArg assign h; rwa [hg_assign, hg_assign] at this
      calc ∑ j : Fin h, a (g j) = ∑ v ∈ Finset.univ.image g, a v :=
            (Finset.sum_image fun a _ b _ h => hg_inj h).symm
        _ = ∑ v ∈ supp, a v := by
            congr 1; refine Finset.eq_of_subset_of_card_le
              (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hg_supp j)
              (by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin, hcard_eq])
        _ = ∑ v ∈ W, a v := Finset.sum_subset hsupp_sub fun v _ hvn =>
            le_antisymm (not_lt.mp fun hp => hvn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (ha_nn v)
    refine ⟨g, fun j => a (g j) / ∑ k, a (g k), hg_mem, hg_priv,
      ⟨fun j => div_nonneg (ha_nn _) (le_of_lt hS_pos),
       by rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]⟩,
      fun i => ?_⟩
    have hge1 := ha_ge i
    have hsum_eq : ∑ v ∈ W, B i v * a v = ∑ j : Fin h, a (g j) * B i (g j) := by
      have hg_inj : Function.Injective g := fun j1 j2 h => by
        have := congrArg assign h; rwa [hg_assign, hg_assign] at this
      calc ∑ v ∈ W, B i v * a v = ∑ v ∈ supp, B i v * a v :=
            (Finset.sum_subset hsupp_sub fun v _ hvn => by
              have : a v = 0 := le_antisymm (not_lt.mp fun hp => hvn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (ha_nn v)
              simp [this]).symm
        _ = ∑ v ∈ Finset.univ.image g, B i v * a v := by
            congr 1; refine (Finset.eq_of_subset_of_card_le
              (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hg_supp j)
              (by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin, hcard_eq])).symm
        _ = ∑ j : Fin h, a (g j) * B i (g j) := by
            rw [Finset.sum_image fun a _ b _ h => hg_inj h]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hdiv : ∑ j : Fin h, (a (g j) / ∑ k, a (g k)) * B i (g j) =
        (∑ j : Fin h, a (g j) * B i (g j)) / ∑ k, a (g k) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiv, lt_div_iff₀ hS_pos, ← hsum_eq, hS_eq]
    have : b * ∑ v ∈ W, a v < 1 := by
      have := (lt_div_iff₀ hb).mp ha_sum; linarith
    linarith
  -- Construct the finite set of vectors `e_j - H (A_{:j} - B_{:v})` (`Eq. 18`) and separate from `ℝ_{>0}^h`!
  let Pair := Σ j : Fin h, { v : Fin m // v ∈ T j }
  have : Nonempty Pair := ⟨⟨⟨0, hh⟩, ⟨(hT_ne ⟨0, hh⟩).choose, (hT_ne ⟨0, hh⟩).choose_spec⟩⟩⟩
  let eP : Fin (Fintype.card Pair) ≃ Pair := (Fintype.equivFin Pair).symm
  let colVec (p : Fin (Fintype.card Pair)) : Fin h → ℝ :=
    let j := (eP p).1
    let v := (eP p).2.1
    fun i => (if i = j then 1 else 0) - ∑ k : Fin h, H i k * (A k j - B k v)
  -- Apply `exists_dual_or_strict_primal` via convex hull separation of `conv {colVec p}` vs `{u : ∀ i, 0 < u i}`!
  let Q : Set (Fin h → ℝ) := {u | ∃ c : Fin (Fintype.card Pair) → ℝ,
    (∀ p, 0 ≤ c p) ∧ ∑ p, c p = 1 ∧ ∀ i, u i ≤ ∑ p, c p * colVec p i}
  by_cases hpos_in : ∃ u ∈ Q, ∀ i : Fin h, 0 < u i
  · have h1_proof : ∃ (g : Fin h → Fin m) (w : Fin h → ℝ),
        (∀ j, g j ∈ T j) ∧ (∀ j j', j ≠ j' → g j ∉ T j') ∧
        IsProbLaw w ∧ ∀ i, b < ∑ j : Fin h, w j * B i (g j) := by
      obtain ⟨u, ⟨c, hc_nn, hc_sum, hcu⟩, hu_pos⟩ := hpos_in
      let a (j : Fin h) : ℝ := ∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j), c p
      have ha_nn : ∀ j, 0 ≤ a j := fun j => Finset.sum_nonneg fun p _ => hc_nn p
      let D : Matrix (Fin h) (Fin h) ℝ := Matrix.of fun k j =>
        if 0 < a j then
          (∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j), c p * (A k j - B k (eP p).2.1)) / a j
        else 0
      have hD_nn : ∀ k j, 0 ≤ D k j := fun k j => by
        dsimp [D]; split_ifs with haj
        · refine div_nonneg (Finset.sum_nonneg fun p hp => ?_) (le_of_lt haj)
          have hjp : (eP p).1 = j := (Finset.mem_filter.mp hp).2
          have hsub : 0 ≤ A k j - B k (eP p).2.1 :=
            sub_nonneg.mpr (hB_le j (eP p).2.1 (hjp ▸ (eP p).2.2) k)
          exact mul_nonneg (hc_nn p) hsub
        · rfl
      have hDa_eq : ∀ k : Fin h, (D.mulVec a) k =
          ∑ p : Fin (Fintype.card Pair), c p * (A k (eP p).1 - B k (eP p).2.1) := by
        intro k; simp only [Matrix.mulVec, dotProduct]
        have : ∑ j : Fin h, D k j * a j =
            ∑ j : Fin h, ∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j),
              c p * (A k j - B k (eP p).2.1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [D]; split_ifs with haj
          · exact div_mul_cancel₀ _ (ne_of_gt haj)
          · have ha0 : a j = 0 := le_antisymm (not_lt.mp haj) (ha_nn j)
            have hcz : ∀ p ∈ Finset.univ.filter (fun p => (eP p).1 = j), c p = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hc_nn p).mp ha0
            rw [zero_mul, Finset.sum_eq_zero fun p hp => by rw [hcz p hp, zero_mul]]
        rw [this]
        calc ∑ j : Fin h, ∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j),
              c p * (A k j - B k (eP p).2.1)
            = ∑ j : Fin h, ∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j),
              c p * (A k (eP p).1 - B k (eP p).2.1) :=
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => by
                  rw [((Finset.mem_filter.mp hp).2).symm]
          _ = ∑ p : Fin (Fintype.card Pair), c p * (A k (eP p).1 - B k (eP p).2.1) :=
                Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      have ha_strict : ∀ i : Fin h, ((H * D).mulVec a) i < a i := fun i => by
        have h1 : 0 < ∑ p : Fin (Fintype.card Pair), c p * colVec p i :=
          lt_of_lt_of_le (hu_pos i) (hcu i)
        have heq : ∑ p : Fin (Fintype.card Pair), c p * colVec p i =
            a i - ((H * D).mulVec a) i := by
          dsimp [colVec]; simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · dsimp [a]; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => by
              by_cases hp : i = (eP p).1
              · rw [ite_eq_left hp, ite_eq_left hp.symm, mul_one]
              · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), mul_zero]
          · rw [← Matrix.mulVec_mulVec]
            calc ∑ p : Fin (Fintype.card Pair), c p * (∑ k : Fin h, H i k * A k (eP p).1 - ∑ k : Fin h, H i k * B k (eP p).2.1)
                = ∑ p : Fin (Fintype.card Pair), ∑ k : Fin h, H i k * (c p * (A k (eP p).1 - B k (eP p).2.1)) :=
                    Finset.sum_congr rfl fun p _ => by
                      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ k : Fin h, H i k * ∑ p : Fin (Fintype.card Pair), c p * (A k (eP p).1 - B k (eP p).2.1) := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
              _ = H.mulVec (D.mulVec a) i := by
                    simp_rw [← hDa_eq]; rfl
        linarith
      have ha_pos : ∀ i : Fin h, 0 < a i := fun i =>
        lt_of_le_of_lt (show 0 ≤ ((H * D).mulVec a) i by
          dsimp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
          exact Finset.sum_nonneg fun j _ =>
            mul_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hH_nn i k) (hD_nn k j)) (ha_nn j))
          (ha_strict i)
      obtain ⟨w, hw_law, hw_strict⟩ := (exact_deletion_test hh A D b hb hmin hH_unit hH_nn hD_nn).mpr
        ⟨a, ha_pos, ha_strict⟩
      -- Distribute `w_j` to `v` via `c p / a j`, producing a strict law on `B`!
      let z (v : Fin m) : ℝ :=
        ∑ p ∈ Finset.univ.filter (fun p => (eP p).2.1 = v), w (eP p).1 * (c p / a (eP p).1)
      refine hpriv_of_any ⟨z, fun v => Finset.sum_nonneg fun p _ =>
          mul_nonneg (hw_law.1 _) (div_nonneg (hc_nn p) (le_of_lt (ha_pos _))),
        fun v hv => Finset.sum_eq_zero fun p hp => by
          have hvT : v ∈ T (eP p).1 := (Finset.mem_filter.mp hp).2 ▸ (eP p).2.2
          exact absurd (Finset.mem_biUnion.mpr ⟨(eP p).1, Finset.mem_univ _, hvT⟩) hv,
        ?_, fun i => ?_⟩
      · calc ∑ v ∈ W, z v = ∑ p : Fin (Fintype.card Pair), w (eP p).1 * (c p / a (eP p).1) := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter,
                  Finset.mem_univ, true_and, iff_true]
                exact ⟨(eP p).2.1, Finset.mem_biUnion.mpr ⟨(eP p).1, Finset.mem_univ _, (eP p).2.2⟩, rfl⟩
              · intro v1 _ v2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ = ∑ j : Fin h, ∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j),
                w j * (c p / a j) := by
              symm
              calc ∑ j : Fin h, ∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j), w j * (c p / a j)
                  = ∑ j : Fin h, ∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j),
                      w (eP p).1 * (c p / a (eP p).1) :=
                        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => by
                          have hjp : (eP p).1 = j := (Finset.mem_filter.mp hp).2
                          rw [show w (eP p).1 = w j by rw [hjp], show a (eP p).1 = a j by rw [hjp]]
                _ = ∑ p : Fin (Fintype.card Pair), w (eP p).1 * (c p / a (eP p).1) :=
                      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
          _ = ∑ j : Fin h, w j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum, ← Finset.sum_div, show ∑ p ∈ Finset.univ.filter
                (fun p => (eP p).1 = j), c p = a j from rfl, div_self (ne_of_gt (ha_pos j)), mul_one]
          _ = 1 := hw_law.2
      · -- `w` has full support `w > 0` by minimality of `A - b J`!
        have hw_pos : ∀ j, 0 < w j := by
          intro j; by_contra hle; push Not at hle
          have hwj : w j = 0 := le_antisymm hle (hw_law.1 j)
          let S := Finset.univ.filter fun k : Fin h => 0 < w k
          have hS_ne : S.Nonempty := by
            by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
            have hz : ∑ k : Fin h, w k = 0 := Finset.sum_eq_zero fun k _ => by
              by_contra hne
              have hm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hw_law.1 k) (Ne.symm hne)⟩
              rw [he] at hm; exact Finset.notMem_empty _ hm
            linarith [hw_law.2]
          have hS_prop : S ≠ Finset.univ := fun heq => by
            have := (Finset.mem_filter.mp (heq ▸ Finset.mem_univ j)).2; linarith
          refine hmin.no_proper_witness S hS_ne hS_prop w (fun x _ => hw_law.1 x) (fun x hxS => ?_)
          have hst := hw_strict x (Finset.mem_filter.mp hxS).2
          have hD_nn_x : 0 ≤ (D.mulVec w) x := by
            dsimp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_nonneg fun k _ => mul_nonneg (hD_nn x k) (hw_law.1 k)
          have hsub_eq : ∑ k ∈ S, (A - b • allOnesMat h) x k * w k = ((A - b • allOnesMat h).mulVec w) x := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by
              have : w k = 0 := le_antisymm (not_lt.mp fun hp => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (hw_law.1 k)
              simp [this]
          rw [hsub_eq]
          have hA_sub : ((A - b • allOnesMat h).mulVec w) x = (A.mulVec w) x - b := by
            have hJ : ((allOnesMat h).mulVec w) x = 1 := by
              simp only [allOnesMat, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]; exact hw_law.2
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              hJ, mul_one]
          rw [hA_sub]
          simp only [Matrix.sub_mulVec, Pi.sub_apply] at hst
          linarith
        have hBz : ∑ v ∈ W, B i v * z v = ((A - D).mulVec w) i := by
          calc ∑ v ∈ W, B i v * z v
              = ∑ v ∈ W, ∑ p ∈ Finset.univ.filter (fun p => (eP p).2.1 = v),
                  w (eP p).1 * (c p / a (eP p).1) * B i (eP p).2.1 :=
                    Finset.sum_congr rfl fun v _ => by
                      dsimp [z]; rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun p hp => by
                        rw [(Finset.mem_filter.mp hp).2]; ring
            _ = ∑ p : Fin (Fintype.card Pair), w (eP p).1 * (c p / a (eP p).1) * B i (eP p).2.1 := by
                  rw [← Finset.sum_biUnion]
                  · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter,
                      Finset.mem_univ, true_and, iff_true]
                    exact ⟨(eP p).2.1, Finset.mem_biUnion.mpr ⟨(eP p).1, Finset.mem_univ _, (eP p).2.2⟩, rfl⟩
                  · intro v1 _ v2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
                    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            _ = ∑ j : Fin h, w j * (A i j - D i j) := by
                  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin (Fintype.card Pair) => (eP p).1)
                    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp [D]; split_ifs with haj
                  · have hsub : A i j - (∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j),
                        c p * (A i j - B i (eP p).2.1)) / a j =
                        (∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j), c p * B i (eP p).2.1) / a j := by
                      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
                      have hca : ∑ p ∈ Finset.univ.filter (fun p => (eP p).1 = j), c p = a j := rfl
                      rw [hca]; field_simp [ne_of_gt haj]; ring
                    rw [hsub, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
                    refine Finset.sum_congr rfl fun p hp => ?_
                    have hjp : (eP p).1 = j := (Finset.mem_filter.mp hp).2
                    rw [show w (eP p).1 = w j by rw [hjp], show a (eP p).1 = a j by rw [hjp]]
                    ring
                  · exact absurd (ha_pos j) (not_lt.mpr (not_lt.mp haj))
            _ = ((A - D).mulVec w) i := by
                  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
                  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hBz]; exact hw_strict i (hw_pos i)
    exact Or.inl ⟨h1_proof, fun h2 => hnot_both ⟨h1_proof, h2⟩⟩
  · right
    -- `Q` misses `{u : ∀ i, 0 < u i}` ⇒ separate `fun _ => 1/(l+1)` from `Q`!
    have hQ_conv : Convex ℝ Q := by
      rintro r1 ⟨c1, hc1, hs1, hr1⟩ r2 ⟨c2, hc2, hs2, hr2⟩ s t hs ht hst
      refine ⟨s • c1 + t • c2,
        fun p => add_nonneg (mul_nonneg hs (hc1 p)) (mul_nonneg ht (hc2 p)),
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hs1, hs2, mul_one, hst],
        fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hr1 i) hs) (mul_le_mul_of_nonneg_left (hr2 i) ht)
    have hΔP_comp : IsCompact {c : Fin (Fintype.card Pair) → ℝ | (∀ p, 0 ≤ c p) ∧ ∑ p, c p = 1} := by
      have hsub : {c : Fin (Fintype.card Pair) → ℝ | (∀ p, 0 ≤ c p) ∧ ∑ p, c p = 1} ⊆
          Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun c hc p _ =>
        ⟨hc.1 p, by rw [← hc.2]; exact Finset.single_le_sum (fun q _ => hc.1 q) (Finset.mem_univ p)⟩
      refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
      rw [show {c : Fin (Fintype.card Pair) → ℝ | (∀ p, 0 ≤ c p) ∧ ∑ p, c p = 1} =
          (⋂ p, {c | 0 ≤ c p}) ∩ {c | ∑ p, c p = 1} by ext c; simp]
      exact (isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun p _ => continuous_apply p) continuous_const)
    have hQ_closed : IsClosed Q := by
      rw [← isSeqClosed_iff_isClosed]
      intro rs r hrs hlim
      choose cs hc_nn hc_sum hc_le using hrs
      obtain ⟨c, hc_mem, φ, hφ_mono, hφ_lim⟩ :=
        hΔP_comp.tendsto_subseq (fun l => ⟨hc_nn l, hc_sum l⟩)
      refine ⟨c, hc_mem.1, hc_mem.2, fun i => ?_⟩
      exact le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hlim i).comp hφ_mono.tendsto_atTop)
        (tendsto_finsetSum Finset.univ fun p _ => ((tendsto_pi_nhds.mp hφ_lim) p).mul_const (colVec p i))
        (Filter.Eventually.of_forall fun l => hc_le (φ l) i)
    have hsep : ∀ l : ℕ, ∃ r : Fin h → ℝ, IsProbLaw r ∧
        ∀ p : Fin (Fintype.card Pair), ∑ i : Fin h, r i * colVec p i ≤ 1 / (l + 1 : ℕ) := by
      intro l
      have hnot : (fun _ : Fin h => (1 : ℝ) / (l + 1 : ℕ)) ∉ Q := fun hmem =>
        hpos_in ⟨_, hmem, fun _ => by positivity⟩
      obtain ⟨φ, t, hφ_Q, hφ_pt⟩ := geometric_hahn_banach_closed_point hQ_conv hQ_closed hnot
      let r (i : Fin h) : ℝ := φ (Pi.single i 1)
      have hφ_eq : ∀ v : Fin h → ℝ, φ v = ∑ i, v i * r i := fun v => by
        have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by simp [r, smul_eq_mul]
      have hr_nn : ∀ i, 0 ≤ r i := fun i => by
        by_contra hneg; push Not at hneg
        let p0 : Fin (Fintype.card Pair) := ⟨0, Fintype.card_pos⟩
        let s : ℝ := max 0 ((φ (colVec p0) - t) / r i) + 1
        have hs_nn : 0 ≤ s := by dsimp [s]; positivity
        have hmem : (fun k => colVec p0 k - s * (Pi.single i (1 : ℝ) : Fin h → ℝ) k) ∈ Q :=
          ⟨Pi.single p0 1, fun q => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
            by simp, fun k => by
              rw [Finset.sum_eq_single p0] <;> simp +contextual [Pi.single_eq_of_ne]
              have : 0 ≤ (Pi.single i (1 : ℝ) : Fin h → ℝ) k := by
                simp only [Pi.single_apply]; split_ifs <;> norm_num
              nlinarith⟩
        have hlt := hφ_Q _ hmem
        have heval : φ (fun k => colVec p0 k - s * (Pi.single i (1 : ℝ) : Fin h → ℝ) k) =
            φ (colVec p0) - s * r i := by
          rw [hφ_eq, hφ_eq]
          have h1 : r i = ∑ k, (Pi.single i (1 : ℝ) : Fin h → ℝ) k * r k := by
            rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_eq_of_ne]
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← h1]
        rw [heval] at hlt
        have hsm : (φ (colVec p0) - t) / r i < s := by
          dsimp [s]; linarith [le_max_right 0 ((φ (colVec p0) - t) / r i)]
        have hmul := mul_lt_mul_of_neg_right hsm hneg
        rw [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
        linarith
      have hr_sum_pos : 0 < ∑ i, r i := by
        by_contra hle; push Not at hle
        have hz : ∀ i, r i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hr_nn k).mp
            (le_antisymm hle (Finset.sum_nonneg fun k _ => hr_nn k)) i (Finset.mem_univ i)
        let p0 : Fin (Fintype.card Pair) := ⟨0, Fintype.card_pos⟩
        have hmem : colVec p0 ∈ Q :=
          ⟨Pi.single p0 1, fun q => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
            by simp, fun k => by rw [Finset.sum_eq_single p0] <;> simp +contextual [Pi.single_eq_of_ne]⟩
        have h1 := hφ_Q _ hmem
        rw [hφ_eq] at h1 hφ_pt; simp [hz] at h1 hφ_pt; linarith
      refine ⟨fun i => r i / ∑ k, r k,
        ⟨fun i => div_nonneg (hr_nn i) (le_of_lt hr_sum_pos),
         by rw [← Finset.sum_div, div_self (ne_of_gt hr_sum_pos)]⟩,
        fun p => ?_⟩
      have hmem : colVec p ∈ Q :=
        ⟨Pi.single p 1, fun q => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
          by simp, fun k => by rw [Finset.sum_eq_single p] <;> simp +contextual [Pi.single_eq_of_ne]⟩
      have h1 := lt_trans (hφ_Q _ hmem) hφ_pt
      rw [hφ_eq, hφ_eq] at h1
      rw [show ∑ i, (1 / (l + 1 : ℕ)) * r i = (1 / (l + 1 : ℕ)) * ∑ i, r i from
        (Finset.mul_sum _ _ _).symm] at h1
      calc ∑ i, r i / (∑ k, r k) * colVec p i
          = (∑ i, colVec p i * r i) / ∑ k, r k := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 1 / (l + 1 : ℕ) := by rw [div_le_iff₀ hr_sum_pos]; linarith
    choose rs hrs_law hrs_le using hsep
    have hΔh_comp : IsCompact {p : Fin h → ℝ | IsProbLaw p} := by
      have hsub : {p : Fin h → ℝ | IsProbLaw p} ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 :=
        fun p hp i _ => ⟨hp.1 i, by rw [← hp.2]; exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)⟩
      refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
      rw [show {p : Fin h → ℝ | IsProbLaw p} = (⋂ i, {p | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} by ext p; simp [IsProbLaw]]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
    obtain ⟨r, hr_law, φ, hφ_mono, hφ_lim⟩ := hΔh_comp.tendsto_subseq hrs_law
    have hr_le : ∀ p : Fin (Fintype.card Pair), ∑ i : Fin h, r i * colVec p i ≤ 0 := fun p =>
      le_of_tendsto_of_tendsto
        (tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (colVec p i))
        (by
          have ht : Filter.Tendsto (fun l : ℕ => ((φ l + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
            Filter.Tendsto.comp tendsto_inv_atTop_zero
              (Filter.Tendsto.comp tendsto_natCast_atTop_atTop
                (Filter.tendsto_atTop_mono (fun l => Nat.le_succ (φ l)) hφ_mono.tendsto_atTop))
          simpa [one_div] using ht)
        (Filter.Eventually.of_forall fun l => hrs_le (φ l) p)
    -- Normalize `α = rᵀ H` to a probability law!
    let αraw : Fin h → ℝ := H.transpose.mulVec r
    have hαraw_nn : ∀ k, 0 ≤ αraw k := fun k => by
      dsimp only [αraw, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hH_nn i k) (hr_law.1 i)
    have hαraw_sum_pos : 0 < ∑ k : Fin h, αraw k := by
      obtain ⟨i0, hi0⟩ : ∃ i0, 0 < r i0 := by
        by_contra h0; push Not at h0
        linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hr_law.1 i), hr_law.2]
      obtain ⟨k0, hk0⟩ := hH_row_pos i0
      have : ∑ k : Fin h, αraw k = ∑ i : Fin h, r i * ∑ k : Fin h, H i k := by
        dsimp [αraw]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hr_law.1 i) (Finset.sum_nonneg fun k _ => hH_nn i k))
        ⟨i0, Finset.mem_univ _, mul_pos hi0
          (Finset.sum_pos' (fun k _ => hH_nn i0 k) ⟨k0, Finset.mem_univ _, hk0⟩)⟩
    let S := ∑ k : Fin h, αraw k
    have hα_A : ∀ j : Fin h, ∑ k : Fin h, αraw k * A k j = r j + b * S := fun j => by
      have h1 : ∑ k : Fin h, αraw k * (A k j - b) = r j := by
        calc ∑ k : Fin h, αraw k * (A k j - b)
            = ∑ i : Fin h, r i * ∑ k : Fin h, H i k * (A - b • allOnesMat h) k j := by
                dsimp [αraw]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                  Finset.sum_mul]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                simp [allOnesMat]; ring
          _ = ∑ i : Fin h, r i * (H * (A - b • allOnesMat h)) i j := rfl
          _ = r j := by rw [hHK]; simp [Matrix.one_apply]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
      linarith
    have hα_B : ∀ j : Fin h, ∀ v ∈ T j, ∑ k : Fin h, αraw k * B k v ≤ b * S := by
      intro j v hv
      let p : Fin (Fintype.card Pair) := eP.symm ⟨j, ⟨v, hv⟩⟩
      have hle := hr_le p
      have heq : ∑ i : Fin h, r i * colVec p i =
          r j - ∑ k : Fin h, αraw k * (A k j - B k v) := by
        dsimp [colVec]; simp only [p, Equiv.apply_symm_apply]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · simp
        · dsimp [αraw]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
          simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
              rw [Equiv.apply_symm_apply]; ring
      rw [heq] at hle
      have hA := hα_A j
      have hsub : ∑ k : Fin h, αraw k * (A k j - B k v) =
          (∑ k : Fin h, αraw k * A k j) - ∑ k : Fin h, αraw k * B k v := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have h2 : ∃ α : Fin h → ℝ, IsProbLaw α ∧
        (∀ j, b ≤ ∑ i, α i * A i j) ∧ (∀ v ∈ W, ∑ i, α i * B i v ≤ b) := by
      refine ⟨fun k => αraw k / S,
        ⟨fun k => div_nonneg (hαraw_nn k) (le_of_lt hαraw_sum_pos),
         by rw [← Finset.sum_div, div_self (ne_of_gt hαraw_sum_pos)]⟩,
        fun j => ?_, fun v hv => ?_⟩
      · rw [show ∑ i, αraw i / S * A i j = (∑ i, αraw i * A i j) / S by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring,
            le_div_iff₀ hαraw_sum_pos, hα_A j]
        linarith [hr_law.1 j]
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
        rw [show ∑ i, αraw i / S * B i v = (∑ i, αraw i * B i v) / S by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring,
            div_le_iff₀ hαraw_sum_pos]
        exact hα_B j v hj
    exact ⟨h2, fun h1 => hnot_both ⟨h1, h2⟩⟩

/-- **Universal Selector Loss Lower Bound (`V47` §6.2, Eq. 19):**
    For any `α` satisfying `Eq. (17)`, `A x = 1`, `s = ∑ x_j`, and ANY selector `g` with
    `g j ∈ T j`, `∑_j x_j ∑_{i : A_{ij} = 1, B_{i, g j} = 0} α_i ≥ 1 - b * s`. -/
theorem selector_loss_lower_bound {h m : ℕ} (A : Matrix (Fin h) (Fin h) ℝ)
    (B : Matrix (Fin h) (Fin m) ℝ) (x α : Fin h → ℝ) (b : ℝ)
    (hAx : ∀ i, (A.mulVec x) i = 1) (hx_nn : ∀ j, 0 ≤ x j)
    (_hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (_hα_A : ∀ j, b ≤ ∑ i, α i * A i j)
    (g : Fin h → Fin m) (hα_B : ∀ j, ∑ i, α i * B i (g j) ≤ b) :
    1 - b * (∑ j : Fin h, x j) ≤
      ∑ j : Fin h, x j * ∑ i : Fin h, (A i j - B i (g j)) * α i := by
  have h1 : ∑ j : Fin h, x j * (∑ i : Fin h, α i * A i j) = 1 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ i : Fin h, ∑ j : Fin h, x j * (α i * A i j)
        = ∑ i : Fin h, α i * (A.mulVec x) i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin h, α i := by simp_rw [hAx, mul_one]
      _ = 1 := hα_sum
  have h2 : ∑ j : Fin h, x j * (∑ i : Fin h, α i * B i (g j)) ≤ b * ∑ j : Fin h, x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_left (hα_B j) (hx_nn j); linarith
  have h3 : ∑ j : Fin h, x j * ∑ i : Fin h, (A i j - B i (g j)) * α i =
      (∑ j : Fin h, x j * ∑ i : Fin h, α i * A i j) -
      (∑ j : Fin h, x j * ∑ i : Fin h, α i * B i (g j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Level-Maximum Outside-Vertex Schur-Complement Perturbation Obstruction (`V47` §6.3, Eq. 21):**
    At a level-maximizing support with block adjacency `[[A, B], [C, D]]`, `A x = 1`, `x > 0`,
    `pᵀ A = 1ᵀ`, `s = ∑ x_i`, no nonzero `z ≥ 0` on outside vertices satisfies
    `pᵀ B z > 1ᵀ z`, `(C x)_i ≥ 1` (`z_i > 0`), and `((D - C A⁻¹ B) z)_i ≥ 0`
    (`z_i > 0, (C x)_i = 1`). -/
theorem outside_schur_perturbation_impossible {h k : ℕ}
    (A : Matrix (Fin h) (Fin h) ℝ) (B : Matrix (Fin h) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin h) ℝ) (D : Matrix (Fin k) (Fin k) ℝ)
    (hA_unit : IsUnit A.det) (x p : Fin h → ℝ)
    (hx_pos : ∀ i, 0 < x i) (_hp_nn : ∀ i, 0 ≤ p i) (hAx : A.mulVec x = fun _ => 1)
    (hpA : A.transpose.mulVec p = fun _ => 1)
    (hmax : ∀ (u : Fin h → ℝ) (v : Fin k → ℝ),
      (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) →
      (∀ i, 0 < u i → 1 ≤ (A.mulVec u + B.mulVec v) i) →
      (∀ j, 0 < v j → 1 ≤ (C.mulVec u + D.mulVec v) j) →
      ∑ i, x i ≤ ∑ i, u i + ∑ j, v j)
    (z : Fin k → ℝ) (hz_nn : ∀ j, 0 ≤ z j) (_hz_ne : ∃ j, 0 < z j)
    (hpBz : ∑ j : Fin k, z j < dotProduct p (B.mulVec z))
    (hCx : ∀ j : Fin k, 0 < z j → 1 ≤ (C.mulVec x) j)
    (hSchur : ∀ j : Fin k, 0 < z j → (C.mulVec x) j = 1 →
      0 ≤ ((D - C * A⁻¹ * B).mulVec z) j) : False := by
  let y : Fin h → ℝ := A⁻¹.mulVec (B.mulVec z)
  let σ : Fin k → ℝ := (D - C * A⁻¹ * B).mulVec z
  have hε_x : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ i : Fin h, 0 ≤ x i - ε₁ * y i := by
    by_cases hpos : ∃ i : Fin h, 0 < y i
    · let S := Finset.univ.filter fun i : Fin h => 0 < y i
      have hS_ne : S.Nonempty := by obtain ⟨i, hi⟩ := hpos; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S (fun i => x i / y i) hS_ne
      refine ⟨x i0 / y i0, div_pos (hx_pos i0) (Finset.mem_filter.mp hi0).2, fun i => ?_⟩
      by_cases hyi : 0 < y i
      · have hle := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩)
        have := mul_le_mul_of_nonneg_right hle (le_of_lt hyi)
        rw [div_mul_cancel₀ _ (ne_of_gt hyi)] at this; linarith
      · have : x i0 / y i0 * y i ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt (div_pos (hx_pos i0) (Finset.mem_filter.mp hi0).2)) (not_lt.mp hyi)
        linarith [hx_pos i]
    · push Not at hpos; exact ⟨1, one_pos, fun i => by linarith [hx_pos i, hpos i]⟩
  have hε_c : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ j : Fin k, 0 < z j → 1 ≤ (C.mulVec x) j + ε₂ * σ j := by
    let T := Finset.univ.filter fun j : Fin k => 0 < z j ∧ 1 < (C.mulVec x) j ∧ σ j < 0
    by_cases hT : T.Nonempty
    · obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image T (fun j => ((C.mulVec x) j - 1) / (-σ j)) hT
      have hj0p := (Finset.mem_filter.mp hj0).2
      refine ⟨((C.mulVec x) j0 - 1) / (-σ j0), div_pos (by linarith) (by linarith), fun j hj => ?_⟩
      by_cases hgt : 1 < (C.mulVec x) j
      · by_cases hs : σ j < 0
        · have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hgt, hs⟩)
          have := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ -σ j)
          rw [div_mul_cancel₀ _ (by linarith : -σ j ≠ 0)] at this; linarith
        · nlinarith [div_pos (by linarith : 0 < (C.mulVec x) j0 - 1) (by linarith : 0 < -σ j0)]
      · have heq : (C.mulVec x) j = 1 := le_antisymm (not_lt.mp hgt) (hCx j hj)
        rw [heq]; nlinarith [hSchur j hj heq,
          div_pos (by linarith : 0 < (C.mulVec x) j0 - 1) (by linarith : 0 < -σ j0)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      refine ⟨1, one_pos, fun j hj => ?_⟩
      by_cases heq : (C.mulVec x) j = 1
      · rw [heq]; linarith [hSchur j hj heq]
      · have hgt : 1 < (C.mulVec x) j := lt_of_le_of_ne (hCx j hj) (Ne.symm heq)
        have hsnn : 0 ≤ σ j := by
          by_contra hs; push Not at hs
          have hm : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hgt, hs⟩
          rw [hT] at hm; exact Finset.notMem_empty _ hm
        linarith
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hε_x
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := hε_c
  let ε := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := min_le_right _ _
  let u : Fin h → ℝ := fun i => x i - ε * y i
  let v : Fin k → ℝ := fun j => ε * z j
  have hu_nn : ∀ i, 0 ≤ u i := fun i => by
    dsimp [u]
    by_cases hy : 0 ≤ y i
    · nlinarith [hε₁ i]
    · nlinarith [hx_pos i]
  have hv_nn : ∀ j, 0 ≤ v j := fun j => mul_nonneg (le_of_lt hε_pos) (hz_nn j)
  have hA_row : ∀ i, (A.mulVec u + B.mulVec v) i = 1 := fun i => by
    have hAy : A.mulVec y = B.mulVec z := by
      dsimp [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
    have : A.mulVec u + B.mulVec v = A.mulVec x := by
      have hu_eq : u = x - ε • y := rfl
      have hv_eq : v = ε • z := rfl
      rw [hu_eq, hv_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hAy]; ext l; simp
    rw [this, hAx]
  have hC_row : ∀ j, 0 < v j → 1 ≤ (C.mulVec u + D.mulVec v) j := fun j hvj => by
    have hzj : 0 < z j := pos_of_mul_pos_right hvj (le_of_lt hε_pos)
    have hrow : (C.mulVec u + D.mulVec v) j = (C.mulVec x) j + ε * σ j := by
      have hu_eq : u = x - ε • y := rfl
      have hv_eq : v = ε • z := rfl
      have hσ_eq : σ = D.mulVec z - C.mulVec y := by
        dsimp [σ, y]; rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hu_eq, hv_eq, hσ_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrow]
    by_cases hs : 0 ≤ σ j
    · nlinarith [hCx j hzj]
    · nlinarith [hε₂ j hzj]
  have hge := hmax u v hu_nn hv_nn (fun i _ => le_of_eq (hA_row i).symm) hC_row
  have hsum_y : ∑ i : Fin h, y i = dotProduct p (B.mulVec z) := by
    calc ∑ i : Fin h, y i = dotProduct (fun _ => 1) y := by simp [dotProduct]
      _ = dotProduct (A.transpose.mulVec p) y := by rw [hpA]
      _ = dotProduct p (A.mulVec y) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      _ = dotProduct p (B.mulVec z) := by
            dsimp [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
  have htot : ∑ i, u i + ∑ j, v j = ∑ i, x i + ε * (∑ j, z j - dotProduct p (B.mulVec z)) := by
    dsimp [u, v]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_y]; ring
  nlinarith

/-- **Complete-Pair Score Bound (`V47` §6.3, Eq. 20):**
    At a level-maximizing support of `R(G)`, for every complete pair `S × R` in `G`,
    `min (∑_{U_i ∩ S ≠ ∅} p_i) (∑_{T_j ∩ R ≠ ∅} x_j) ≤ 1`. -/
theorem complete_pair_score_min_le_one {m h : ℕ} (G : OrientedDigraph m)
    (T U : Fin h → Finset (Fin m)) (hmax_pair : ∀ i, IsMaxCompletePair G (T i, U i))
    (A : Matrix (Fin h) (Fin h) ℝ)
    (hA_def : ∀ i j, A i j = if (U i ∩ T j).Nonempty then 1 else 0)
    (hA_unit : IsUnit A.det) (x p : Fin h → ℝ)
    (hx_pos : ∀ i, 0 < x i) (hp_nn : ∀ i, 0 ≤ p i) (hAx : A.mulVec x = fun _ => 1)
    (hpA : A.transpose.mulVec p = fun _ => 1)
    (hopt : ∀ (w : Fin (maxPairCard G) → ℝ), (∀ a, 0 ≤ w a) →
      (∀ a, 0 < w a → 1 ≤ ((bicliqueAdj G).adjMat.mulVec w) a) →
      ∑ i : Fin h, x i ≤ ∑ a : Fin (maxPairCard G), w a)
    (S R : Finset (Fin m)) (hcomp : ∀ s ∈ S, ∀ r ∈ R, G.adj s r = true) :
    min (∑ i ∈ Finset.univ.filter (fun i => (U i ∩ S).Nonempty), p i)
        (∑ j ∈ Finset.univ.filter (fun j => (T j ∩ R).Nonempty), x j) ≤ 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨hpS, hxR⟩ := lt_min_iff.mp hgt
  -- Enlarge `S × R` to a maximal pair `v0 = (S', R')` in `bicliqueAdj G`!
  obtain ⟨hSS', hRR', hv0_max⟩ := enlarge_complete_pair G S R hcomp
  let S' := inCommon G (outCommon G S)
  let R' := outCommon G S
  let v0 : Fin (maxPairCard G) := bicliqueMk G ⟨(S', R'), hv0_max⟩
  let emb (i : Fin h) : Fin (maxPairCard G) := bicliqueMk G ⟨(T i, U i), hmax_pair i⟩
  have hB_ge : ∀ i : Fin h, (if (U i ∩ S).Nonempty then (1 : ℝ) else 0) ≤
      (bicliqueAdj G).adjMat (emb i) v0 := fun i => by
    dsimp [OrientedDigraph.adjMat]
    split_ifs with h1 h2
    · rfl
    · exfalso; obtain ⟨z, hz⟩ := h1; simp only [Finset.mem_inter] at hz
      apply h2; rw [bicliqueAdj_adj_iff, bicliqueRight_mk, bicliqueLeft_mk]
      exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, hSS' hz.2⟩⟩
    · norm_num
    · rfl
  have hC_ge : ∀ j : Fin h, (if (T j ∩ R).Nonempty then (1 : ℝ) else 0) ≤
      (bicliqueAdj G).adjMat v0 (emb j) := fun j => by
    dsimp [OrientedDigraph.adjMat]
    split_ifs with h1 h2
    · rfl
    · exfalso; obtain ⟨z, hz⟩ := h1; simp only [Finset.mem_inter] at hz
      apply h2; rw [bicliqueAdj_adj_iff, bicliqueRight_mk, bicliqueLeft_mk]
      exact ⟨z, Finset.mem_inter.mpr ⟨hRR' hz.2, hz.1⟩⟩
    · norm_num
    · rfl
  have hA_emb : ∀ i j : Fin h, (bicliqueAdj G).adjMat (emb i) (emb j) = A i j := fun i j => by
    rw [hA_def i j]; dsimp [OrientedDigraph.adjMat, emb]
    simp only [bicliqueAdj_adj_iff, bicliqueRight_mk, bicliqueLeft_mk]
  let B : Matrix (Fin h) (Fin 1) ℝ := Matrix.of fun i _ => (bicliqueAdj G).adjMat (emb i) v0
  let C : Matrix (Fin 1) (Fin h) ℝ := Matrix.of fun _ j => (bicliqueAdj G).adjMat v0 (emb j)
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hemb_inj : Function.Injective emb := fun i j heq => by
    by_contra hne
    -- If `emb i = emb j`, then `A`'s rows `i` and `j` are identical, contradicting `hA_unit`!
    have hrow : ∀ l : Fin h, A i l = A j l := fun l => by
      rw [← hA_emb i l, ← hA_emb j l, heq]
    have hdet0 : A.det = 0 := Matrix.det_zero_of_row_eq hne (funext hrow)
    exact (isUnit_iff_ne_zero.mp hA_unit) hdet0
  by_cases hv0_in : ∃ i0 : Fin h, emb i0 = v0
  · obtain ⟨i0, hi0⟩ := hv0_in
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => (T j ∩ R).Nonempty), x j ≤ 1 := by
      calc ∑ j ∈ Finset.univ.filter (fun j => (T j ∩ R).Nonempty), x j
          = ∑ j : Fin h, (if (T j ∩ R).Nonempty then (1 : ℝ) else 0) * x j := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ ≤ ∑ j : Fin h, (bicliqueAdj G).adjMat v0 (emb j) * x j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC_ge j) (le_of_lt (hx_pos j))
        _ = (A.mulVec x) i0 := by
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun j _ => by rw [← hi0, hA_emb]
        _ = 1 := congrFun hAx i0
    linarith
  · have hmax_loc : ∀ (u : Fin h → ℝ) (v : Fin 1 → ℝ),
        (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) →
        (∀ i, 0 < u i → 1 ≤ (A.mulVec u + B.mulVec v) i) →
        (∀ j, 0 < v j → 1 ≤ (C.mulVec u + D.mulVec v) j) →
        ∑ i, x i ≤ ∑ i, u i + ∑ j, v j := by
      intro u v hu hv hAu hCv
      let w (a : Fin (maxPairCard G)) : ℝ :=
        if a = v0 then v 0
        else if h : ∃ i : Fin h, emb i = a then u h.choose else 0
      have hw_nn : ∀ a, 0 ≤ w a := fun a => by
        dsimp [w]; split_ifs
        · exact hv 0
        · exact hu _
        · rfl
      have hw_emb : ∀ i, w (emb i) = u i := fun i => by
        have hne : emb i ≠ v0 := fun heq => hv0_in ⟨i, heq⟩
        dsimp [w]; rw [ite_eq_right hne, dite_eq_left ⟨i, rfl⟩]
        congr 1; exact hemb_inj (Exists.choose_spec (show ∃ j : Fin h, emb j = emb i from ⟨i, rfl⟩))
      have hw_v0 : w v0 = v 0 := by simp [w]
      have hw_sum : ∑ a : Fin (maxPairCard G), w a = ∑ i, u i + ∑ j : Fin 1, v j := by
        have hsum_emb : ∑ a ∈ Finset.univ.image emb, w a = ∑ i : Fin h, u i := by
          rw [Finset.sum_image fun a _ b _ h => hemb_inj h]
          exact Finset.sum_congr rfl fun i _ => hw_emb i
        have hv0_nm : v0 ∉ Finset.univ.image emb := fun h => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hv0_in ⟨i, hi⟩
        have hrest : ∑ a ∈ Finset.univ, w a =
            w v0 + ∑ a ∈ Finset.univ.image emb, w a := by
          rw [← Finset.sum_insert hv0_nm]
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
            simp only [Finset.mem_insert, not_or] at ha
            dsimp only [w]
            rw [ite_eq_right ha.1, dite_eq_right (fun hex => ha.2 (Finset.mem_image.mpr
              ⟨hex.choose, Finset.mem_univ _, hex.choose_spec⟩))]
        rw [hrest, hw_v0, hsum_emb]; simp [add_comm]
      have hmul_eq : ∀ a : Fin (maxPairCard G),
          ((bicliqueAdj G).adjMat.mulVec w) a =
          (∑ j : Fin h, (bicliqueAdj G).adjMat a (emb j) * u j) +
            (bicliqueAdj G).adjMat a v0 * v 0 := by
        intro a; simp only [Matrix.mulVec, dotProduct]
        have hv0_nm : v0 ∉ Finset.univ.image emb := fun h => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hv0_in ⟨i, hi⟩
        calc ∑ b : Fin (maxPairCard G), (bicliqueAdj G).adjMat a b * w b
            = ∑ b ∈ insert v0 (Finset.univ.image emb), (bicliqueAdj G).adjMat a b * w b := by
                symm; exact Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by
                  simp only [Finset.mem_insert, not_or] at hb
                  have hwb : w b = 0 := by
                    dsimp only [w]
                    rw [ite_eq_right hb.1, dite_eq_right (fun hex => hb.2 (Finset.mem_image.mpr
                      ⟨hex.choose, Finset.mem_univ _, hex.choose_spec⟩))]
                  simp [hwb]
          _ = (bicliqueAdj G).adjMat a v0 * v 0 +
                ∑ j : Fin h, (bicliqueAdj G).adjMat a (emb j) * u j := by
                rw [Finset.sum_insert hv0_nm, hw_v0, Finset.sum_image fun x _ y _ h => hemb_inj h]
                congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hw_emb]
          _ = _ := add_comm _ _
      rw [← hw_sum]
      refine hopt w hw_nn fun a hwa => ?_
      rw [hmul_eq a]
      by_cases ha0 : a = v0
      · subst ha0
        have hv0p : 0 < v 0 := by rwa [hw_v0] at hwa
        have := hCv 0 hv0p
        have hd0 : (bicliqueAdj G).adjMat v0 v0 = 0 := (bicliqueAdj G).adjMat_diag v0
        simpa [C, D, hd0, Matrix.mulVec, dotProduct] using this
      · by_cases hex : ∃ i : Fin h, emb i = a
        · obtain ⟨i, rfl⟩ := hex
          have huip : 0 < u i := by rwa [hw_emb] at hwa
          have := hAu i huip
          simpa [B, hA_emb, Matrix.mulVec, dotProduct] using this
        · exfalso; simp [w, ha0, hex] at hwa
    refine outside_schur_perturbation_impossible A B C D hA_unit x p hx_pos hp_nn hAx hpA hmax_loc
      (fun _ => 1) (fun _ => zero_le_one) ⟨0, one_pos⟩ ?_ ?_ ?_
    · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_one]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i => (U i ∩ S).Nonempty), p i ≤
          dotProduct p (B.mulVec (fun _ => 1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ => ?_
        have hpi : 0 ≤ p i := hp_nn i
        have hB1 : (B.mulVec (fun _ => 1)) i = (bicliqueAdj G).adjMat (emb i) v0 := by
          simp [B, Matrix.mulVec, dotProduct]
        rw [hB1]
        have := hB_ge i
        split_ifs at this ⊢ <;> nlinarith
      linarith
    · intro j _
      have h1 : ∑ l ∈ Finset.univ.filter (fun l => (T l ∩ R).Nonempty), x l ≤ (C.mulVec x) j := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun l _ => ?_
        have := hC_ge l
        have hx := le_of_lt (hx_pos l)
        change (if (T l ∩ R).Nonempty then x l else 0) ≤ (bicliqueAdj G).adjMat v0 (emb l) * x l
        split_ifs at this ⊢ <;> nlinarith
      linarith
    · intro j _ heq
      exfalso
      have h1 : ∑ l ∈ Finset.univ.filter (fun l => (T l ∩ R).Nonempty), x l ≤ (C.mulVec x) j := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun l _ => ?_
        have := hC_ge l
        have hx := le_of_lt (hx_pos l)
        change (if (T l ∩ R).Nonempty then x l else 0) ≤ (bicliqueAdj G).adjMat v0 (emb l) * x l
        split_ifs at this ⊢ <;> nlinarith
      linarith

end DATG.Capstone
