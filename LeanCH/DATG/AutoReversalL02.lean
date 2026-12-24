/-
  LeanCH/DATG/AutoReversalL02.lean
  Wave 10 Strike #4 (`DATG v10-MR`, Lead `L20`) — Modular Leaf Module:
  - **Theorem 4 (Universal All-`q` Auto-Reversal Digraph Integral Gap-Packing):**
    Zero group theory! Defines `HasAutoReversal D`, proves the 10-line shell-translate
    lemma (`autoReversal_shell_translate`), elementary Hahn–Banach stationary-distribution
    existence (`exists_stationary_dist`), `autoReversal_integral_gap_packing_allQ`,
    `autoReversal_weighted_l02_allQ`, `autoReversal_weighted_CH_allQ`, non-abelian
    shift-symmetric Cayley subsumption (`shiftSym_cayley_hasAutoReversal`), and
    arbitrary iterated `lexSub` blowup closures (`weightedL02_lexSub_closure`,
    `weightedCH_lexSub_closure`, `l02_packing_lexSub_indep_closure`).
  - **Theorem 5(a):** Unconditional all-`q` weighted `CH(q)` + `lexSub` blowup closure
    from uniform averaging (`1 + q * d ≤ n`), covering `QFree(q)` vertex-transitive and
    Abelian Cayley digraphs (plus unconditional `q ≤ 3` via vendored `OAI`).
  - **Theorem 2:** The 5-line all-`q` algebraic immunity inequality
    `(n - 2)^2 / (q * (n - 2) - 2) < (n - 1) / q` for `q ≥ 3, n ≥ 5`, and the full
    symmetric zero-hole density ceiling (`symmetric_zeroHole_density_ceiling`).

  Imports `LeanCH.DATG.CayleyPBAndL03` to reuse `DATG.Capstone.lexSub` directly.
  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.CayleyPBAndL03

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.16A. Universal All-`q` Auto-Reversal `L02(q)`, Weighted `CH(q)` Blowups,
            and Symmetric Zero-Hole Algebraic Immunity (`Wave 10 Strike #4`)
    ========================================================================== -/

/-! ### Part 1 — Auto-Reversal Predicate (Zero Group Theory) -/
-- Reuses `OrientedDigraph.rev`, `rev_hasWalk_iff`, `rev_not_hasDirectedCycleLe`,
-- `rev_outNbrs`, and `rev_inNbrs` from `GapComplex` / `AllQTower`.

/-- Auto-reversal property on a finite oriented digraph:
    `∃ σ : Perm (Fin n), ∀ x u, D.adj x u = D.adj u (σ x)`.
    Note this automatically implies `σ ∈ Aut(D)` (`HasAutoReversal.isAut`). -/
def HasAutoReversal {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ x u : Fin n, D.adj x u = D.adj u (σ x)

/-- Any auto-reversing bijection `σ` is automatically a digraph automorphism. -/
lemma isAut_of_autoReversal {n : ℕ} {D : OrientedDigraph n} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ x u : Fin n, D.adj x u = D.adj u (σ x)) (x u : Fin n) :
    D.adj (σ x) (σ u) = D.adj x u := by
  rw [hσ x u, hσ u (σ x)]

/-- `σ⁻¹` satisfies `D.adj (σ⁻¹ x) u = D.adj u x`, i.e., `O(σ⁻¹ x) = I(x)`. -/
lemma autoReversal_outNbrs_symm {n : ℕ} {D : OrientedDigraph n} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ x u : Fin n, D.adj x u = D.adj u (σ x)) (x : Fin n) :
    D.outNbrs (σ.symm x) = D.inNbrs x := by
  ext u
  simp only [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [hσ (σ.symm x) u, σ.apply_symm_apply]

/-- `σ⁻¹` is auto-reversing on the reversed digraph `D.rev`. -/
lemma autoReversal_rev {n : ℕ} {D : OrientedDigraph n} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ x u : Fin n, D.adj x u = D.adj u (σ x)) :
    ∀ x u : Fin n, D.rev.adj x u = D.rev.adj u (σ.symm x) := by
  intro x u
  change D.adj u x = D.adj (σ.symm x) u
  rw [hσ (σ.symm x) u, σ.apply_symm_apply]

lemma HasAutoReversal.rev {n : ℕ} {D : OrientedDigraph n} (h : HasAutoReversal D) :
    HasAutoReversal D.rev := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, autoReversal_rev hσ⟩

/-- **Corollary 4A (Subsumes Non-Abelian Shift-Symmetric Cayley Digraphs):**
    For ANY finite group `G` (even non-abelian, with non-central `t`), if `S = S⁻¹ · t`
    (`s ∈ S ↔ s⁻¹ * t ∈ S`) and `1 ∉ S`, `S ∩ S⁻¹ = ∅`, then `Cay(G, S)` is auto-reversing
    via `σ(x) = x * t`. -/
theorem shiftSym_cayley_hasAutoReversal {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1 : (1 : G) ∉ S) (h2 : ∀ s ∈ S, s⁻¹ ∉ S)
    (t : G) (hsym : ∀ s : G, s ∈ S ↔ s⁻¹ * t ∈ S) :
    let e := Fintype.equivFin G
    let D : OrientedDigraph (Fintype.card G) :=
      { adj := fun i j => decide ((e.symm i)⁻¹ * e.symm j ∈ S)
        irrefl := fun i => by simp [h1]
        antisymm := fun i j hij => by
          simp only [decide_eq_true_eq] at hij
          simp only [decide_eq_false_iff_not]
          have hinv : ((e.symm j)⁻¹ * e.symm i) = ((e.symm i)⁻¹ * e.symm j)⁻¹ := by group
          rw [hinv]; exact h2 _ hij }
    HasAutoReversal D := by
  intro e D
  let σ : Equiv.Perm (Fin (Fintype.card G)) :=
    e.symm.trans ((Equiv.mulRight t).trans e)
  refine ⟨σ, fun x u => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [D, σ, Equiv.trans_apply, Equiv.symm_apply_apply, decide_eq_true_eq]
  rw [hsym ((e.symm x)⁻¹ * e.symm u)]
  have heq : ((e.symm x)⁻¹ * e.symm u)⁻¹ * t = (e.symm u)⁻¹ * (e.symm x * t) := by group
  rw [heq]; rfl

/-! ### Part 2 — Theorem 4: Universal All-`q` Auto-Reversal Shell-Translate & Packing -/

/-- **Lemma 4.1 (Universal Auto-Reversal Shell-Translate Lemma):**
    On any `QFree(2k - 2)` (`k ≥ 2`) digraph with auto-reversal `σ`, every vertex `v0`
    with nonempty out-neighborhood admits a vertex `a` with `O(a) ⊆ U_k^+(v0) \ U_{k-1}^+(v0)`. -/
theorem autoReversal_shell_translate {n k : ℕ} (hk : 2 ≤ k) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (2 * k - 2))
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ x u : Fin n, D.adj x u = D.adj u (σ x))
    (v0 : Fin n) (hO_ne : (D.outNbrs v0).Nonempty) :
    ∃ a : Fin n, ∀ w ∈ D.outNbrs a, w ∈ D.kOutBall k v0 ∧ w ∉ D.kOutBall (k - 1) v0 := by
  have haut : ∀ x u : Fin n, D.adj (σ x) (σ u) = D.adj x u := isAut_of_autoReversal hσ
  have hwalk_aut : ∀ (m : ℕ) (x y : Fin n), D.hasWalk m x y → D.hasWalk m (σ x) (σ y) := by
    intro m; induction m with
    | zero => intro x y h; change x = y at h; subst h; rfl
    | succ m ih =>
        intro x y ⟨w, hxw, hwy⟩
        exact ⟨σ w, by rw [haut x w]; exact hxw, ih w y hwy⟩
  have hwalk_aut_pow : ∀ (r m : ℕ) (x y : Fin n),
      D.hasWalk m x y → D.hasWalk m ((σ ^ r) x) ((σ ^ r) y) := by
    intro r; induction r with
    | zero => intro m x y h; simpa using h
    | succ r ih =>
        intro m x y h
        have h1 := hwalk_aut m ((σ ^ r) x) ((σ ^ r) y) (ih m x y h)
        simpa [pow_succ', Equiv.Perm.mul_apply] using h1
  have hmem_ball_step : ∀ {m : ℕ} {x y : Fin n},
      x ∈ D.kOutBall m v0 → D.adj x y = true → y ∈ D.kOutBall (m + 1) v0 := by
    intro m x y hx hxy
    obtain ⟨j, hj1, hjm, hwalk⟩ := (D.cumBall_eq_true_iff m v0 x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      (D.cumBall_eq_true_iff (m + 1) v0 y).mpr
        ⟨j + 1, by omega, by omega, D.hasWalk_trans hwalk ⟨y, hxy, rfl⟩⟩⟩
  by_contra hno
  push Not at hno
  have hσ_Ak : ∀ a : Fin n, (∀ w ∈ D.outNbrs a, w ∈ D.kOutBall k v0) →
      σ a ∈ D.kOutBall k v0 := fun a ha => by
    obtain ⟨w, hwO, hwm⟩ := hno a
    have hwk := ha w hwO
    have haw : D.adj a w = true := (Finset.mem_filter.mp hwO).2
    have hwσ : D.adj w (σ a) = true := by rwa [← hσ a w]
    have h1 := hmem_ball_step (hwm hwk) hwσ
    rwa [show k - 1 + 1 = k by omega] at h1
  have hind : ∀ r : ℕ, r ≤ k - 2 → ∀ b : Fin n,
      b ∈ D.kOutBall (k - 1 - r) v0 → (σ ^ (r + 1)) b ∈ D.kOutBall k v0 := by
    intro r
    induction r with
    | zero =>
        intro _ b hb
        have hsub : ∀ w ∈ D.outNbrs b, w ∈ D.kOutBall k v0 := fun w hw => by
          have h1 := hmem_ball_step hb (Finset.mem_filter.mp hw).2
          rwa [show k - 1 - 0 + 1 = k by omega] at h1
        simpa using hσ_Ak b hsub
    | succ r ih =>
        intro hr b hb
        have hsub : ∀ w ∈ D.outNbrs ((σ ^ (r + 1)) b), w ∈ D.kOutBall k v0 := fun w hw => by
          let y := (σ ^ (r + 1)).symm w
          have hby : D.adj b y = true := by
            have hw' : D.adj ((σ ^ (r + 1)) b) ((σ ^ (r + 1)) y) = true := by
              simpa [y] using (Finset.mem_filter.mp hw).2
            have hpow_aut : ∀ (s : ℕ) (p q : Fin n), D.adj ((σ ^ s) p) ((σ ^ s) q) = D.adj p q := by
              intro s; induction s with
              | zero => intro p q; simp
              | succ s ihs =>
                  intro p q
                  rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, haut, ihs]
            rwa [hpow_aut (r + 1) b y] at hw'
          have hy_mem : y ∈ D.kOutBall (k - 1 - r) v0 := by
            have h1 := hmem_ball_step hb hby
            rwa [show k - 1 - (r + 1) + 1 = k - 1 - r by omega] at h1
          have hres := ih (by omega) y hy_mem
          simpa [y] using hres
        have hres := hσ_Ak ((σ ^ (r + 1)) b) hsub
        simpa [pow_succ', Equiv.Perm.mul_apply] using hres
  have hσk1_sub : ∀ w ∈ D.outNbrs ((σ ^ (k - 1)) v0), w ∈ D.kOutBall k v0 := by
    intro w hw
    have hpow_aut : ∀ (s : ℕ) (p q : Fin n), D.adj ((σ ^ s) p) ((σ ^ s) q) = D.adj p q := by
      intro s; induction s with
      | zero => intro p q; simp
      | succ s ihs =>
          intro p q
          rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, haut, ihs]
    let y := (σ ^ (k - 1)).symm w
    have hv0y : D.adj v0 y = true := by
      have hw' : D.adj ((σ ^ (k - 1)) v0) ((σ ^ (k - 1)) y) = true := by
        simpa [y] using (Finset.mem_filter.mp hw).2
      rwa [hpow_aut (k - 1) v0 y] at hw'
    have hy1 : y ∈ D.kOutBall (k - 1 - (k - 2)) v0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        (D.cumBall_eq_true_iff _ v0 y).mpr ⟨1, le_rfl, by omega, ⟨y, hv0y, rfl⟩⟩⟩
    have hres := hind (k - 2) le_rfl y hy1
    have hk_eq : k - 2 + 1 = k - 1 := by omega
    rw [hk_eq] at hres
    simpa [y] using hres
  obtain ⟨w, hwO, hw_in⟩ := hno ((σ ^ (k - 1)) v0)
  have hwk := hσk1_sub w hwO
  obtain ⟨j, hj1, hjk1, hwalk_vw⟩ := (D.cumBall_eq_true_iff (k - 1) v0 w).mp (Finset.mem_filter.mp (hw_in hwk)).2
  -- Walk reversal: `hasWalk j a b → hasWalk j b ((σ ^ j) a)`.
  have hrev_walk : ∀ (m : ℕ) (a b : Fin n), D.hasWalk m a b → D.hasWalk m b ((σ ^ m) a) := by
    intro m; induction m with
    | zero => intro a b h; change a = b at h; subst h; simp [OrientedDigraph.hasWalk]
    | succ m ih =>
        intro a b ⟨z, haz, hzb⟩
        have h1 : D.hasWalk m b ((σ ^ m) z) := ih z b hzb
        have h2 : D.adj ((σ ^ m) z) ((σ ^ (m + 1)) a) = true := by
          have ha_z : D.adj z (σ a) = true := by rwa [← hσ a z]
          have hpow_aut : ∀ (s : ℕ) (p q : Fin n), D.adj ((σ ^ s) p) ((σ ^ s) q) = D.adj p q := by
            intro s; induction s with
            | zero => intro p q; simp
            | succ s ihs =>
                intro p q
                rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, haut, ihs]
          have hstep : D.adj ((σ ^ m) z) ((σ ^ m) (σ a)) = true := by rwa [hpow_aut m z (σ a)]
          simpa [pow_succ, Equiv.Perm.mul_apply] using hstep
        exact D.hasWalk_trans h1 ⟨(σ ^ (m + 1)) a, h2, rfl⟩
  have hwalk_w_σj : D.hasWalk j w ((σ ^ j) v0) := hrev_walk j v0 w hwalk_vw
  -- 2-step shift walk: `hasWalk (2 * t) ((σ ^ s) v0) ((σ ^ (s + t)) v0)`.
  obtain ⟨u0, hu0⟩ := hO_ne
  have hv0u0 : D.adj v0 u0 = true := (Finset.mem_filter.mp hu0).2
  have h2walk : D.hasWalk 2 v0 (σ v0) := ⟨u0, hv0u0, σ v0, by rwa [← hσ v0 u0], rfl⟩
  have hshift_walk : ∀ (t s : ℕ), D.hasWalk (2 * t) ((σ ^ s) v0) ((σ ^ (s + t)) v0) := by
    intro t; induction t with
    | zero => intro s; simp [OrientedDigraph.hasWalk]
    | succ t ih =>
        intro s
        have h1 : D.hasWalk 2 ((σ ^ s) v0) ((σ ^ (s + 1)) v0) := by
          simpa [pow_succ, Equiv.Perm.mul_apply] using hwalk_aut_pow s 2 v0 (σ v0) h2walk
        have h2 : D.hasWalk (2 * t) ((σ ^ (s + 1)) v0) ((σ ^ (s + 1 + t)) v0) := ih (s + 1)
        have h3 := D.hasWalk_trans h1 h2
        rw [show 2 + 2 * t = 2 * (t + 1) by omega, show s + 1 + t = s + (t + 1) by omega] at h3
        exact h3
  have hwalk_σj_σk1 : D.hasWalk (2 * (k - 1 - j)) ((σ ^ j) v0) ((σ ^ (k - 1)) v0) := by
    have h := hshift_walk (k - 1 - j) j
    rwa [show j + (k - 1 - j) = k - 1 by omega] at h
  have hclosed : D.hasWalk (1 + j + 2 * (k - 1 - j)) ((σ ^ (k - 1)) v0) ((σ ^ (k - 1)) v0) :=
    D.hasWalk_trans
      (D.hasWalk_trans ⟨w, (Finset.mem_filter.mp hwO).2, rfl⟩ hwalk_w_σj)
      hwalk_σj_σk1
  exact hfree ⟨1 + j + 2 * (k - 1 - j), by omega, by omega, (σ ^ (k - 1)) v0, hclosed⟩

/-- Elementary Hahn–Banach proof that every finite row-stochastic matrix `P`
    admits a stationary distribution `ν ∈ Δ_n` (`ν^T P = ν^T`). -/
theorem exists_stationary_dist {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j) (hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = 1) :
    ∃ ν : Fin n → ℝ, (∀ i : Fin n, 0 ≤ ν i) ∧ (∑ i : Fin n, ν i = 1) ∧
      ∀ j : Fin n, ∑ i : Fin n, ν i * P i j = ν j := by
  let Q : Matrix (Fin n) (Fin n) ℝ := P - 1
  have hQ_row : ∀ i : Fin n, ∑ j : Fin n, Q i j = 0 := fun i => by
    simp only [Q, Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib, hP_row i,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  let Δ : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  let K : Set (Fin n → ℝ) := {u | ∃ p ∈ Δ, ∀ j, ∑ i, p i * Q i j ≤ u j}
  have hΔ_conv : Convex ℝ Δ := fun p hp q hq a b ha hb hab =>
    ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]⟩
  have hK_conv : Convex ℝ K := by
    rintro u ⟨p, hp, hpu⟩ v ⟨q, hq, hqv⟩ a b ha hb hab
    refine ⟨a • p + b • q, hΔ_conv hp hq ha hb hab, fun j => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hpu j) ha) (mul_le_mul_of_nonneg_left (hqv j) hb)
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 := fun p hp i _ =>
      ⟨hp.1 i, by rw [← hp.2]; exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)⟩
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    have hΔ_eq : Δ = (⋂ i : Fin n, {b : Fin n → ℝ | 0 ≤ b i}) ∩ {y : Fin n → ℝ | ∑ i, y i = 1} := by
      ext b; simp [Δ]
    rw [hΔ_eq]
    exact (isClosed_iInter fun i : Fin n =>
        isClosed_le (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : ℝ)) (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => continuous_apply i)
        (continuous_const : Continuous fun _ : Fin n → ℝ => (1 : ℝ)))
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro us u hus hlim
    choose ps hps_mem hps_le using hus
    obtain ⟨p, hp_mem, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.tendsto_subseq hps_mem
    refine ⟨p, hp_mem, fun j => ?_⟩
    have hL : Filter.Tendsto (fun m => ∑ i : Fin n, ps (φ m) i * Q i j) Filter.atTop
        (nhds (∑ i : Fin n, p i * Q i j)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (Q i j)
    have hR : Filter.Tendsto (fun m => us (φ m) j) Filter.atTop (nhds (u j)) :=
      (tendsto_pi_nhds.mp hlim j).comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hps_le (φ m) j)
  have h0_mem : (0 : Fin n → ℝ) ∈ K := by
    by_contra hnotK
    obtain ⟨f, c, hsep_pt, hsep_K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnotK
    rw [map_zero] at hsep_pt
    let r : Fin n → ℝ := fun j => f (Pi.single j 1)
    have hf_eq : ∀ v : Fin n → ℝ, f v = ∑ j : Fin n, v j * r j := fun v => by
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [r, smul_eq_mul]
    have hp_mem : ∀ i : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ Δ := fun i =>
      ⟨fun k => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have hsingle_sum : ∀ (i j : Fin n),
        ∑ k : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) k * Q k j = Q i j := fun i j => by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    have hr_nn : ∀ j : Fin n, 0 ≤ r j := fun j => by
      by_contra hneg; push Not at hneg
      let i0 : Fin n := ⟨0, hn⟩
      let s : ℝ := max 0 ((f (fun k => Q i0 k) - c) / (-r j)) + 1
      have hs_nn : 0 ≤ s := by dsimp [s]; positivity
      have hu_mem : (fun k => Q i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) ∈ K :=
        ⟨Pi.single i0 1, hp_mem i0, fun k => by
          rw [hsingle_sum i0 k]
          have hpk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          linarith [mul_nonneg hs_nn hpk]⟩
      have hgt := hsep_K _ hu_mem
      have hf_add : f (fun k => Q i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          f (fun k => Q i0 k) + s * r j := by
        rw [hf_eq, hf_eq]
        have h1 : r j = ∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k := by
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        calc ∑ k : Fin n, (Q i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) * r k
            = (∑ k : Fin n, Q i0 k * r k) +
              s * (∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [← h1]
      rw [hf_add] at hgt
      have hsm : (f (fun k => Q i0 k) - c) / (-r j) < s := by
        dsimp [s]; linarith [le_max_right 0 ((f (fun k => Q i0 k) - c) / (-r j))]
      have hmul := mul_lt_mul_of_pos_right hsm (by linarith : 0 < -r j)
      rw [div_mul_cancel₀ _ (by linarith : -r j ≠ 0)] at hmul
      linarith
    have hQr_pos : ∀ i : Fin n, 0 < ∑ j : Fin n, Q i j * r j := fun i => by
      have hu : (fun k => Q i k) ∈ K := ⟨Pi.single i 1, hp_mem i, fun k => by rw [hsingle_sum]⟩
      have hgt := hsep_K _ hu
      rw [hf_eq] at hgt
      linarith
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ r ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hmax_le : ∑ j : Fin n, Q i0 j * r j ≤ 0 := by
      have hP_le : ∑ j : Fin n, P i0 j * r j ≤ r i0 := by
        calc ∑ j : Fin n, P i0 j * r j
            ≤ ∑ j : Fin n, P i0 j * r i0 :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ j)) (hP_nn i0 j)
          _ = (∑ j : Fin n, P i0 j) * r i0 := (Finset.sum_mul _ _ _).symm
          _ = r i0 := by rw [hP_row i0, one_mul]
      have hQ_eq : ∑ j : Fin n, Q i0 j * r j = (∑ j : Fin n, P i0 j * r j) - r i0 := by
        simp only [Q, Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith
    linarith [hQr_pos i0]
  obtain ⟨ν, ⟨hν_nn, hν_sum⟩, hν_le⟩ := h0_mem
  have hsum_zero : ∑ j : Fin n, ∑ i : Fin n, ν i * Q i j = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hQ_row i, mul_zero]
  have heq_zero : ∀ j : Fin n, ∑ i : Fin n, ν i * Q i j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonpos fun k _ => hν_le k).mp hsum_zero j (Finset.mem_univ j)
  refine ⟨ν, hν_nn, hν_sum, fun j => ?_⟩
  have h := heq_zero j
  simp only [Q, Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  linarith

/-- **Theorem 4.2 (Integral Gap-Packing for All-`q` Auto-Reversing Digraphs):**
    On any finite `QFree(q)` (`q ≥ 3`) auto-reversing digraph with no sinks, there exist
    a permutation matrix `T0 = P_{σ⁻¹}` (`T0 A = Aᵀ`) and a `0/1` matrix `W` selecting
    `q - 2` vertices per row whose out-neighborhoods are pairwise disjoint subsets of `gapNbrs v`,
    so `T0 * A ≤ Aᵀ` and `W * A ≤ G`. -/
theorem autoReversal_integral_gap_packing_allQ {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (hAR : HasAutoReversal D)
    (hnoSink : ∀ v : Fin n, (D.outNbrs v).Nonempty) :
    ∃ (T0 W : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ T0 i j) ∧ (∀ i, ∑ j, T0 i j = 1) ∧
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j = (q : ℝ) - 2) ∧
      (∀ i j, (T0 * D.adjMat) i j ≤ D.adjMat.transpose i j) ∧
      (∀ i j, (W * D.adjMat) i j ≤ D.gapMat i j) := by
  classical
  obtain ⟨σ, hσ⟩ := hAR
  have hnoSrc : ∀ v : Fin n, (D.rev.outNbrs v).Nonempty := fun v => by
    rw [D.rev_outNbrs, ← autoReversal_outNbrs_symm hσ v]
    exact hnoSink (σ.symm v)
  let m : ℕ := q / 2
  let kmax : ℕ := (q + 1) / 2
  have hk_fwd : ∀ k : ℕ, 2 ≤ k → k ≤ kmax → ¬D.hasDirectedCycleLe (2 * k - 2) := fun k hk1 hk2 =>
    D.not_hasDirectedCycleLe_of_le (by omega) hfree
  have hk_bwd : ∀ k : ℕ, 2 ≤ k → k ≤ m → ¬D.rev.hasDirectedCycleLe (2 * k - 2) := fun k hk1 hk2 =>
    D.rev_not_hasDirectedCycleLe (D.not_hasDirectedCycleLe_of_le (by omega) hfree)
  have hfwd_ex : ∀ (v : Fin n) (k : Fin (kmax - 1)),
      ∃ a : Fin n, ∀ w ∈ D.outNbrs a,
        w ∈ D.kOutBall (k.val + 2) v ∧ w ∉ D.kOutBall (k.val + 1) v := fun v k => by
    have := autoReversal_shell_translate (by omega : 2 ≤ k.val + 2) D
      (hk_fwd (k.val + 2) (by omega) (by omega)) hσ v (hnoSink v)
    simpa [show k.val + 2 - 1 = k.val + 1 by omega] using this
  have hbwd_ex : ∀ (v : Fin n) (k : Fin (m - 1)),
      ∃ c : Fin n, ∀ w ∈ D.outNbrs c,
        w ∈ D.rev.kOutBall (k.val + 2) v ∧ w ∉ D.rev.kOutBall (k.val + 1) v := fun v k => by
    obtain ⟨b, hb⟩ := autoReversal_shell_translate (by omega : 2 ≤ k.val + 2) D.rev
      (hk_bwd (k.val + 2) (by omega) (by omega)) (autoReversal_rev hσ) v (hnoSrc v)
    refine ⟨σ.symm b, fun w hw => ?_⟩
    rw [autoReversal_outNbrs_symm hσ b, ← D.rev_outNbrs b] at hw
    simpa [show k.val + 2 - 1 = k.val + 1 by omega] using hb w hw
  choose aFwd haFwd using hfwd_ex
  choose cBwd hcBwd using hbwd_ex
  let totalIdx := Fin (kmax - 1) ⊕ Fin (m - 1)
  let pick : Fin n → totalIdx → Fin n := fun v idx =>
    match idx with
    | Sum.inl k => aFwd v k
    | Sum.inr k => cBwd v k
  have hcard_idx : Fintype.card totalIdx = q - 2 := by
    simp only [totalIdx, Fintype.card_sum, Fintype.card_fin]; omega
  -- All picked out-neighborhoods lie in `gapNbrs v`.
  have hpick_gap : ∀ (v : Fin n) (idx : totalIdx) (w : Fin n),
      D.adj (pick v idx) w = true → D.isGap v w = true := by
    intro v idx w hpw
    have hwO : w ∈ D.outNbrs (pick v idx) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpw⟩
    rw [D.isGap_eq_true_iff]
    cases idx with
    | inl k =>
        obtain ⟨hin, _⟩ := haFwd v k w hwO
        obtain ⟨t, ht1, htk, hwalk⟩ := (D.cumBall_eq_true_iff (k.val + 2) v w).mp
          (Finset.mem_filter.mp hin).2
        have htk_le : t ≤ q := by omega
        refine ⟨fun heq => hfree ⟨t, ht1, htk_le, v, heq ▸ hwalk⟩, ?_, ?_⟩
        · by_contra ha
          have hvt : D.adj v w = true := Bool.eq_true_of_not_eq_false ha
          have hin1 : w ∈ D.kOutBall (k.val + 1) v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w,
              (D.cumBall_eq_true_iff (k.val + 1) v w).mpr ⟨1, le_rfl, by omega, ⟨w, hvt, rfl⟩⟩⟩
          exact (haFwd v k w hwO).2 hin1
        · by_contra ha
          have hwv : D.adj w v = true := Bool.eq_true_of_not_eq_false ha
          exact hfree ⟨t + 1, by omega, by omega, v, D.hasWalk_trans hwalk ⟨v, hwv, rfl⟩⟩
    | inr k =>
        obtain ⟨hin, _⟩ := hcBwd v k w hwO
        obtain ⟨t, ht1, htk, hwalk_r⟩ := (D.rev.cumBall_eq_true_iff (k.val + 2) v w).mp
          (Finset.mem_filter.mp hin).2
        have hwalk : D.hasWalk t w v := D.rev_hasWalk_iff hwalk_r
        have htk_le : t ≤ q := by omega
        refine ⟨fun heq => hfree ⟨t, ht1, htk_le, v, heq ▸ hwalk⟩, ?_, ?_⟩
        · by_contra ha
          have hvw : D.adj v w = true := Bool.eq_true_of_not_eq_false ha
          exact hfree ⟨t + 1, by omega, by omega, w, D.hasWalk_trans hwalk ⟨w, hvw, rfl⟩⟩
        · by_contra ha
          have hwv : D.adj w v = true := Bool.eq_true_of_not_eq_false ha
          have hin1 : w ∈ D.rev.kOutBall (k.val + 1) v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w,
              (D.rev.cumBall_eq_true_iff (k.val + 1) v w).mpr ⟨1, le_rfl, by omega, ⟨w, hwv, rfl⟩⟩⟩
          exact (hcBwd v k w hwO).2 hin1
  -- Pairwise disjointness of picked out-neighborhoods.
  have hpick_disj : ∀ (v : Fin n) (i₁ i₂ : totalIdx) (w : Fin n),
      D.adj (pick v i₁) w = true → D.adj (pick v i₂) w = true → i₁ = i₂ := by
    intro v i₁ i₂ w h1 h2
    have hw1 : w ∈ D.outNbrs (pick v i₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩
    have hw2 : w ∈ D.outNbrs (pick v i₂) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2⟩
    cases i₁ with
    | inl k₁ =>
        cases i₂ with
        | inl k₂ =>
            by_contra hne
            have hval_ne : k₁.val ≠ k₂.val := fun h => hne (congrArg Sum.inl (Fin.ext h))
            rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
            · obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff (k₁.val + 2) v w).mp
                (Finset.mem_filter.mp (haFwd v k₁ w hw1).1).2
              exact (haFwd v k₂ w hw2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
                (D.cumBall_eq_true_iff (k₂.val + 1) v w).mpr ⟨t, ht1, by omega, hw⟩⟩)
            · obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff (k₂.val + 2) v w).mp
                (Finset.mem_filter.mp (haFwd v k₂ w hw2).1).2
              exact (haFwd v k₁ w hw1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
                (D.cumBall_eq_true_iff (k₁.val + 1) v w).mpr ⟨t, ht1, by omega, hw⟩⟩)
        | inr k₂ =>
            obtain ⟨t₁, ht₁1, ht₁2, hw1'⟩ := (D.cumBall_eq_true_iff (k₁.val + 2) v w).mp
              (Finset.mem_filter.mp (haFwd v k₁ w hw1).1).2
            obtain ⟨t₂, ht₂1, ht₂2, hw2_r⟩ := (D.rev.cumBall_eq_true_iff (k₂.val + 2) v w).mp
              (Finset.mem_filter.mp (hcBwd v k₂ w hw2).1).2
            have hw2' : D.hasWalk t₂ w v := D.rev_hasWalk_iff hw2_r
            exact False.elim (hfree ⟨t₁ + t₂, by omega, by omega, v, D.hasWalk_trans hw1' hw2'⟩)
    | inr k₁ =>
        cases i₂ with
        | inl k₂ =>
            obtain ⟨t₁, ht₁1, ht₁2, hw1_r⟩ := (D.rev.cumBall_eq_true_iff (k₁.val + 2) v w).mp
              (Finset.mem_filter.mp (hcBwd v k₁ w hw1).1).2
            obtain ⟨t₂, ht₂1, ht₂2, hw2'⟩ := (D.cumBall_eq_true_iff (k₂.val + 2) v w).mp
              (Finset.mem_filter.mp (haFwd v k₂ w hw2).1).2
            have hw1' : D.hasWalk t₁ w v := D.rev_hasWalk_iff hw1_r
            exact False.elim (hfree ⟨t₂ + t₁, by omega, by omega, v, D.hasWalk_trans hw2' hw1'⟩)
        | inr k₂ =>
            by_contra hne
            have hval_ne : k₁.val ≠ k₂.val := fun h => hne (congrArg Sum.inr (Fin.ext h))
            rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
            · obtain ⟨t, ht1, ht2, hw⟩ := (D.rev.cumBall_eq_true_iff (k₁.val + 2) v w).mp
                (Finset.mem_filter.mp (hcBwd v k₁ w hw1).1).2
              exact (hcBwd v k₂ w hw2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
                (D.rev.cumBall_eq_true_iff (k₂.val + 1) v w).mpr ⟨t, ht1, by omega, hw⟩⟩)
            · obtain ⟨t, ht1, ht2, hw⟩ := (D.rev.cumBall_eq_true_iff (k₂.val + 2) v w).mp
                (Finset.mem_filter.mp (hcBwd v k₂ w hw2).1).2
              exact (hcBwd v k₁ w hw1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
                (D.rev.cumBall_eq_true_iff (k₁.val + 1) v w).mpr ⟨t, ht1, by omega, hw⟩⟩)
  -- Since each vertex has a nonempty out-neighborhood, `pick v` is automatically injective!
  have hpick_inj : ∀ v : Fin n, Function.Injective (pick v) := fun v i₁ i₂ heq => by
    obtain ⟨w, hw⟩ := hnoSink (pick v i₁)
    have h1 : D.adj (pick v i₁) w = true := (Finset.mem_filter.mp hw).2
    have h2 : D.adj (pick v i₂) w = true := by rwa [← heq]
    exact hpick_disj v i₁ i₂ w h1 h2
  let T0 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if j = σ.symm i then 1 else 0
  let W : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ idx : totalIdx, if j = pick i idx then 1 else 0
  refine ⟨T0, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp [T0]; split_ifs <;> norm_num
  · intro i; simp [T0]
  · intro i j; dsimp [W]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · intro i
    calc ∑ j : Fin n, W i j
        = ∑ idx : totalIdx, ∑ j : Fin n, (if j = pick i idx then (1 : ℝ) else 0) := by
            dsimp [W]; exact Finset.sum_comm
      _ = ∑ _idx : totalIdx, (1 : ℝ) := by simp
      _ = (Fintype.card totalIdx : ℝ) := by simp
      _ = (q : ℝ) - 2 := by rw [hcard_idx, Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  · intro i j
    rw [Matrix.mul_apply]
    have hL : ∑ k : Fin n, T0 i k * D.adjMat k j = D.adjMat (σ.symm i) j := by
      simp [T0]
    rw [hL, Matrix.transpose_apply]
    simp only [OrientedDigraph.adjMat, Matrix.of_apply]
    rw [hσ (σ.symm i) j, σ.apply_symm_apply]
  · intro i j
    rw [Matrix.mul_apply]
    have hL : ∑ k : Fin n, W i k * D.adjMat k j =
        ∑ idx : totalIdx, D.adjMat (pick i idx) j := by
      calc ∑ k : Fin n, (∑ idx : totalIdx, if k = pick i idx then (1 : ℝ) else 0) * D.adjMat k j
          = ∑ k : Fin n, ∑ idx : totalIdx, (if k = pick i idx then D.adjMat k j else 0) :=
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun idx _ => by split_ifs <;> ring
        _ = ∑ idx : totalIdx, ∑ k : Fin n, (if k = pick i idx then D.adjMat k j else 0) :=
              Finset.sum_comm
        _ = ∑ idx : totalIdx, D.adjMat (pick i idx) j := by simp
    rw [hL]
    by_cases hex : ∃ idx : totalIdx, D.adj (pick i idx) j = true
    · obtain ⟨idx0, hidx0⟩ := hex
      rw [Finset.sum_eq_single_of_mem idx0 (Finset.mem_univ _)]
      · simp only [OrientedDigraph.adjMat, OrientedDigraph.gapMat, Matrix.of_apply,
          ite_eq_left hidx0, ite_eq_left (hpick_gap i idx0 j hidx0), le_refl]
      · intro idx _ hne
        have hf : ¬(D.adj (pick i idx) j = true) := fun h => hne (hpick_disj i idx idx0 j h hidx0)
        simp [OrientedDigraph.adjMat, hf]
    · push Not at hex
      have h0 : ∑ idx : totalIdx, D.adjMat (pick i idx) j = 0 :=
        Finset.sum_eq_zero fun idx _ => by simp [OrientedDigraph.adjMat, hex idx]
      rw [h0]
      simp only [OrientedDigraph.gapMat, Matrix.of_apply]; split_ifs <;> norm_num

/-- **Theorem 4.2 (Unconditional Weighted `L02(q)` Closure for Auto-Reversing Digraphs):**
    Combines `autoReversal_integral_gap_packing_allQ`, `exists_stationary_dist`, and
    `l02_allQ_matrix_packing_closure` (`P26`) — zero group theory! -/
theorem autoReversal_weighted_l02_allQ {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hAR : HasAutoReversal D)
    (hnoSink : ∀ v : Fin n, (D.outNbrs v).Nonempty)
    (p : Fin n → ℝ) (hp_pos : ∀ i : Fin n, 0 < p i) :
    let d (i : Fin n) := ∑ j ∈ D.outNbrs i, p j
    let l (i : Fin n) := ∑ j ∈ D.inNbrs i, p j
    let g (i : Fin n) := ∑ j ∈ D.gapNbrs i, p j
    let r (i : Fin n) := l i * g i ^ (q - 2) / (((q : ℝ) - 2) ^ (q - 2) * d i ^ (q - 1))
    ∃ ν : Fin n → ℝ, (∀ i, 0 ≤ ν i) ∧ (∑ i, ν i = 1) ∧
      0 ≤ ∑ i, ν i * Real.log (r i) ∧
      (∃ i : Fin n, 0 < ν i ∧
        ((q : ℝ) - 2) ^ (q - 2) * d i ^ (q - 1) ≤ l i * g i ^ (q - 2)) := by
  intro d l g r
  obtain ⟨T0, W, hT0_nn, hT0_row, hW_nn, hW_row, hT0_pack, hW_pack⟩ :=
    autoReversal_integral_gap_packing_allQ hq D hfree hAR hnoSink
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (T0 i j + W i j) / ((q : ℝ) - 1)
  have hP_nn : ∀ i j, 0 ≤ P i j := fun i j =>
    div_nonneg (add_nonneg (hT0_nn i j) (hW_nn i j)) (le_of_lt hq1_pos)
  have hP_row : ∀ i, ∑ j, P i j = 1 := fun i => by
    simp only [P, Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib, hT0_row i, hW_row i]
    have : (1 : ℝ) + ((q : ℝ) - 2) = (q : ℝ) - 1 := by ring
    rw [this, div_self (ne_of_gt hq1_pos)]
  obtain ⟨ν, hν_nn, hν_sum, hstat⟩ := exists_stationary_dist hn P hP_nn hP_row
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i => by
    obtain ⟨w, hw⟩ := hnoSink i
    exact Finset.sum_pos (fun j _ => hp_pos j) ⟨w, hw⟩
  obtain ⟨hlog, hex⟩ := l02_allQ_matrix_packing_closure hq D T0 W
    hT0_nn hT0_row hW_nn hW_row hT0_pack hW_pack ν hν_nn hstat p hp_pos hd_pos
  exact ⟨ν, hν_nn, hν_sum, hlog, hex hν_sum⟩

/-- Weighted `L02(q)` at a vertex implies weighted `CH(q)` at that vertex via AM–GM. -/
lemma weighted_ch_of_l02_at_vertex {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (p : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (i : Fin n)
    (hl02 : ((q : ℝ) - 2) ^ (q - 2) * (∑ j ∈ D.outNbrs i, p j) ^ (q - 1) ≤
      (∑ j ∈ D.inNbrs i, p j) * (∑ j ∈ D.gapNbrs i, p j) ^ (q - 2)) :
    p i + (q : ℝ) * (∑ j ∈ D.outNbrs i, p j) ≤ 1 := by
  set d := ∑ j ∈ D.outNbrs i, p j
  set l := ∑ j ∈ D.inNbrs i, p j
  set g := ∑ j ∈ D.gapNbrs i, p j
  have hd_nn : 0 ≤ d := Finset.sum_nonneg fun j _ => hp_nn j
  have hl_nn : 0 ≤ l := Finset.sum_nonneg fun j _ => hp_nn j
  have hg_nn : 0 ≤ g := Finset.sum_nonneg fun j _ => hp_nn j
  have hpart : p i + d + l + g = 1 := by
    have h := gapNbrs_partition_sum D p i
    rw [hp_sum] at h; exact h
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hprod : ((q : ℝ) - 1) * d ≤ l + g := by
    have ham := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 / ((q : ℝ) - 1) by positivity)
      (show 0 ≤ ((q : ℝ) - 2) / ((q : ℝ) - 1) by positivity)
      hl_nn
      (div_nonneg hg_nn (le_of_lt hq2_pos))
      (by field_simp [ne_of_gt hq1_pos]; ring)
    have hpow_le : d ^ (q - 1) ≤ l * (g / ((q : ℝ) - 2)) ^ (q - 2) := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hq2_pos _)]
      linarith
    have h1 : d ≤ l ^ (1 / ((q : ℝ) - 1)) * (g / ((q : ℝ) - 2)) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) := by
      have hrpow := Real.rpow_le_rpow (pow_nonneg hd_nn _) hpow_le (show 0 ≤ 1 / ((q : ℝ) - 1) by positivity)
      have hL : (d ^ (q - 1)) ^ (1 / ((q : ℝ) - 1)) = d := by
        rw [← Real.rpow_natCast d (q - 1), ← Real.rpow_mul hd_nn,
          Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, mul_one_div_cancel (ne_of_gt hq1_pos),
          Real.rpow_one]
      have hR : (l * (g / ((q : ℝ) - 2)) ^ (q - 2)) ^ (1 / ((q : ℝ) - 1)) =
          l ^ (1 / ((q : ℝ) - 1)) * (g / ((q : ℝ) - 2)) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) := by
        rw [Real.mul_rpow hl_nn (pow_nonneg (div_nonneg hg_nn (le_of_lt hq2_pos)) _),
          ← Real.rpow_natCast (g / ((q : ℝ) - 2)) (q - 2),
          ← Real.rpow_mul (div_nonneg hg_nn (le_of_lt hq2_pos)),
          Nat.cast_sub (by omega : 2 ≤ q), show ((2 : ℕ) : ℝ) = 2 by norm_num, mul_one_div]
      rwa [hL, hR] at hrpow
    have hRHS : 1 / ((q : ℝ) - 1) * l + ((q : ℝ) - 2) / ((q : ℝ) - 1) * (g / ((q : ℝ) - 2)) =
        (l + g) / ((q : ℝ) - 1) := by
      field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]
    have hle := h1.trans (ham.trans (le_of_eq hRHS))
    exact (le_div_iff₀ hq1_pos).mp hle |>.trans_eq' (mul_comm _ _)
  linarith

/-- **Theorem 4.2 (Unconditional Weighted `CH(q)` for All-`q` Auto-Reversing Digraphs, incl. Sinks):** -/
theorem autoReversal_weighted_CH_allQ {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hAR : HasAutoReversal D)
    (p : Fin n → ℝ) (hp_pos : ∀ i : Fin n, 0 < p i) (hp_sum : ∑ i : Fin n, p i = 1) :
    ∃ i : Fin n, p i + (q : ℝ) * (∑ j ∈ D.outNbrs i, p j) ≤ 1 := by
  by_cases hnoSink : ∀ v : Fin n, (D.outNbrs v).Nonempty
  · obtain ⟨_, _, _, _, i, _, hl02⟩ :=
      autoReversal_weighted_l02_allQ hn hq D hfree hAR hnoSink p hp_pos
    exact ⟨i, weighted_ch_of_l02_at_vertex hq D p (fun k => le_of_lt (hp_pos k)) hp_sum i hl02⟩
  · push Not at hnoSink
    obtain ⟨v0, hv0⟩ := hnoSink
    refine ⟨v0, ?_⟩
    rw [hv0, Finset.sum_empty, mul_zero, add_zero, ← hp_sum]
    exact Finset.single_le_sum (fun k _ => le_of_lt (hp_pos k)) (Finset.mem_univ v0)

/-! ### Part 3 — Exact `lexSub` Closure for Weighted `L02(q)`, `P26` Packing, & Weighted `CH(q)` -/

/-- Weighted `L02(q)` property on a finite oriented digraph (strictly positive `p ∈ Δ_n^\circ`). -/
def WeightedL02 (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ p : Fin n → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
    ∃ i : Fin n,
      ((q : ℝ) - 2) ^ (q - 2) * (∑ j ∈ D.outNbrs i, p j) ^ (q - 1) ≤
        (∑ j ∈ D.inNbrs i, p j) * (∑ j ∈ D.gapNbrs i, p j) ^ (q - 2)

/-- Weighted `CH(q)` property on a finite oriented digraph (strictly positive `p ∈ Δ_n^\circ`). -/
def WeightedCHAt (q : ℕ) {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ p : Fin n → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
    ∃ i : Fin n, p i + (q : ℝ) * (∑ j ∈ D.outNbrs i, p j) ≤ 1

/-- Neighborhood-sum decomposition in `lexSub H B` for `outNbrs`, `inNbrs`, and `gapNbrs`. -/
lemma lexSub_nbr_sum_decomp {r : ℕ} (H : OrientedDigraph r) {sz : Fin r → ℕ}
    (B : (a : Fin r) → OrientedDigraph (sz a))
    (p : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))) → ℝ)
    (a0 : Fin r) (u0 : Fin (sz a0)) :
    let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
    let w : Fin r → ℝ := fun a => ∑ u : Fin (sz a), p (e ⟨a, u⟩)
    (∑ x ∈ (lexSub H B).outNbrs (e ⟨a0, u0⟩), p x =
      (∑ a ∈ H.outNbrs a0, w a) + ∑ u ∈ (B a0).outNbrs u0, p (e ⟨a0, u⟩)) ∧
    (∑ x ∈ (lexSub H B).inNbrs (e ⟨a0, u0⟩), p x =
      (∑ a ∈ H.inNbrs a0, w a) + ∑ u ∈ (B a0).inNbrs u0, p (e ⟨a0, u⟩)) ∧
    (∑ x ∈ (lexSub H B).gapNbrs (e ⟨a0, u0⟩), p x =
      (∑ a ∈ H.gapNbrs a0, w a) + ∑ u ∈ (B a0).gapNbrs u0, p (e ⟨a0, u⟩)) := by
  intro e w
  have hsplit : ∀ (P : Fin r → Prop) [DecidablePred P] (Q : Fin (sz a0) → Prop) [DecidablePred Q]
      (hPirr : ¬P a0) (F : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))) → Prop) [DecidablePred F],
      (∀ a u, F (e ⟨a, u⟩) ↔ if h : a = a0 then Q (h ▸ u) else P a) →
      ∑ x ∈ Finset.univ.filter F, p x =
        (∑ a ∈ Finset.univ.filter P, w a) + ∑ u ∈ Finset.univ.filter Q, p (e ⟨a0, u⟩) := by
    intro P _ Q _ hPirr F _ hF
    calc ∑ x ∈ Finset.univ.filter F, p x
        = ∑ x, if F x then p x else 0 := Finset.sum_filter _ _
      _ = ∑ s : Σ a : Fin r, Fin (sz a), if F (e s) then p (e s) else 0 :=
            (Equiv.sum_comp e _).symm
      _ = ∑ a : Fin r, ∑ u : Fin (sz a), if F (e ⟨a, u⟩) then p (e ⟨a, u⟩) else 0 :=
            Fintype.sum_sigma _
      _ = ∑ a : Fin r, ((if P a then w a else 0) +
            if h : a = a0 then ∑ u : Fin (sz a), if Q (h ▸ u) then p (e ⟨a, u⟩) else 0 else 0) :=
            Finset.sum_congr rfl fun a _ => by
              by_cases h : a = a0
              · subst h; simp [hPirr, hF]
              · simp [h, hF, w]
      _ = (∑ a : Fin r, if P a then w a else 0) +
            ∑ a : Fin r, if h : a = a0 then ∑ u : Fin (sz a), if Q (h ▸ u) then p (e ⟨a, u⟩) else 0 else 0 :=
            Finset.sum_add_distrib
      _ = (∑ a ∈ Finset.univ.filter P, w a) + ∑ u ∈ Finset.univ.filter Q, p (e ⟨a0, u⟩) := by
            rw [← Finset.sum_filter]
            congr 1
            rw [Finset.sum_eq_single a0]
            · simp [Finset.sum_filter]
            · intro a _ ha; simp [ha]
            · intro h; exact absurd (Finset.mem_univ a0) h
  have hadj_same : ∀ (a : Fin r) (u v : Fin (sz a)),
      (lexSub H B).adj (e ⟨a, u⟩) (e ⟨a, v⟩) = (B a).adj u v := fun a u v => by
    let f : (Σ x : Fin r, Fin (sz x)) → (Σ x : Fin r, Fin (sz x)) → Bool :=
      fun p q => if h : p.1 = q.1 then (B p.1).adj p.2 (h ▸ q.2) else H.adj p.1 q.1
    change f (e.symm (e ⟨a, u⟩)) (e.symm (e ⟨a, v⟩)) = (B a).adj u v
    rw [e.symm_apply_apply, e.symm_apply_apply]; simp [f]
  have hadj_diff : ∀ {a b : Fin r} (_ : a ≠ b) (u : Fin (sz a)) (v : Fin (sz b)),
      (lexSub H B).adj (e ⟨a, u⟩) (e ⟨b, v⟩) = H.adj a b := fun h u v => by
    let f : (Σ x : Fin r, Fin (sz x)) → (Σ x : Fin r, Fin (sz x)) → Bool :=
      fun p q => if h' : p.1 = q.1 then (B p.1).adj p.2 (h' ▸ q.2) else H.adj p.1 q.1
    change f (e.symm (e ⟨_, u⟩)) (e.symm (e ⟨_, v⟩)) = H.adj _ _
    rw [e.symm_apply_apply, e.symm_apply_apply]; simp [f, h]
  refine ⟨?_, ?_, ?_⟩
  · exact hsplit (fun a => H.adj a0 a = true) (fun u => (B a0).adj u0 u = true)
      (by simp [H.irrefl]) (fun x => (lexSub H B).adj (e ⟨a0, u0⟩) x = true) fun a u => by
      by_cases h : a = a0
      · subst h; simp only [dite_true, hadj_same]
      · simp only [dite_eq_right h, hadj_diff (Ne.symm h)]
  · exact hsplit (fun a => H.adj a a0 = true) (fun u => (B a0).adj u u0 = true)
      (by simp [H.irrefl]) (fun x => (lexSub H B).adj x (e ⟨a0, u0⟩) = true) fun a u => by
      by_cases h : a = a0
      · subst h; simp only [dite_true, hadj_same]
      · simp only [dite_eq_right h, hadj_diff h]
  · have hgap_eq : ∀ {m : ℕ} (G : OrientedDigraph m) (i : Fin m),
        G.gapNbrs i = Finset.univ.filter (fun j => G.isGap i j = true) := fun G i => by
      ext j; simp [OrientedDigraph.gapNbrs, OrientedDigraph.isGap_eq_true_iff, ne_comm]
    rw [hgap_eq, hgap_eq, hgap_eq]
    exact hsplit (fun a => H.isGap a0 a = true) (fun u => (B a0).isGap u0 u = true)
      (by simp [OrientedDigraph.isGap]) (fun x => (lexSub H B).isGap (e ⟨a0, u0⟩) x = true) fun a u => by
      by_cases h : a = a0
      · subst h
        have h1 := hadj_same a u0 u
        have h2 := hadj_same a u u0
        simp only [dite_true, OrientedDigraph.isGap_eq_true_iff, ne_eq,
          EmbeddingLike.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and, h1, h2]
      · have hne : e ⟨a0, u0⟩ ≠ e ⟨a, u⟩ := fun heq => h (congrArg Sigma.fst (e.injective heq)).symm
        have h1 := hadj_diff (Ne.symm h) u0 u
        have h2 := hadj_diff h u u0
        simp only [dite_eq_right h, OrientedDigraph.isGap_eq_true_iff, ne_eq, hne, Ne.symm h,
          not_false_eq_true, true_and, h1, h2]

/-- Weighted `L02(q)` superadditivity (weighted Hölder / AM–GM):
    if `(d1, l1, g1)` and `(d2, l2, g2)` each satisfy `C * d^(q-1) ≤ l * g^(q-2)`, then
    so does `(d1 + d2, l1 + l2, g1 + g2)`. -/
private lemma l02_superadditive {q : ℕ} (hq : 3 ≤ q) {d1 l1 g1 d2 l2 g2 : ℝ}
    (hd1 : 0 ≤ d1) (hl1 : 0 ≤ l1) (hg1 : 0 ≤ g1)
    (hd2 : 0 ≤ d2) (hl2 : 0 ≤ l2) (hg2 : 0 ≤ g2)
    (h1 : ((q : ℝ) - 2) ^ (q - 2) * d1 ^ (q - 1) ≤ l1 * g1 ^ (q - 2))
    (h2 : ((q : ℝ) - 2) ^ (q - 2) * d2 ^ (q - 1) ≤ l2 * g2 ^ (q - 2)) :
    ((q : ℝ) - 2) ^ (q - 2) * (d1 + d2) ^ (q - 1) ≤ (l1 + l2) * (g1 + g2) ^ (q - 2) := by
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  set C : ℝ := ((q : ℝ) - 2) ^ (q - 2)
  have hC_pos : 0 < C := pow_pos hq2_pos _
  set θ : ℝ := 1 / ((q : ℝ) - 1)
  have hθ_nn : 0 ≤ θ := by positivity
  have h1θ_nn : 0 ≤ 1 - θ := by
    dsimp [θ]; rw [show 1 - 1 / ((q : ℝ) - 1) = ((q : ℝ) - 2) / ((q : ℝ) - 1) by
      field_simp [ne_of_gt hq1_pos]; ring]; positivity
  by_cases hL0 : l1 + l2 = 0
  · have hl10 : l1 = 0 := by linarith
    have hl20 : l2 = 0 := by linarith
    have hd10 : d1 = 0 := by
      have : d1 ^ (q - 1) = 0 := le_antisymm (by rw [hl10, zero_mul] at h1; nlinarith) (pow_nonneg hd1 _)
      exact pow_eq_zero_iff (by omega : q - 1 ≠ 0) |>.mp this
    have hd20 : d2 = 0 := by
      have : d2 ^ (q - 1) = 0 := le_antisymm (by rw [hl20, zero_mul] at h2; nlinarith) (pow_nonneg hd2 _)
      exact pow_eq_zero_iff (by omega : q - 1 ≠ 0) |>.mp this
    simp [hd10, hd20, hl10, hl20, zero_pow (by omega : q - 1 ≠ 0)]
  · by_cases hG0 : g1 + g2 = 0
    · have hg10 : g1 = 0 := by linarith
      have hg20 : g2 = 0 := by linarith
      have hpow0 : (0 : ℝ) ^ (q - 2) = 0 := zero_pow (by omega : q - 2 ≠ 0)
      have hd10 : d1 = 0 := by
        have : d1 ^ (q - 1) = 0 := le_antisymm (by rw [hg10, hpow0, mul_zero] at h1; nlinarith) (pow_nonneg hd1 _)
        exact pow_eq_zero_iff (by omega : q - 1 ≠ 0) |>.mp this
      have hd20 : d2 = 0 := by
        have : d2 ^ (q - 1) = 0 := le_antisymm (by rw [hg20, hpow0, mul_zero] at h2; nlinarith) (pow_nonneg hd2 _)
        exact pow_eq_zero_iff (by omega : q - 1 ≠ 0) |>.mp this
      simp [hd10, hd20, hg10, hg20, hpow0, zero_pow (by omega : q - 1 ≠ 0)]
    · have hL_pos : 0 < l1 + l2 := lt_of_le_of_ne (add_nonneg hl1 hl2) (Ne.symm hL0)
      have hG_pos : 0 < g1 + g2 := lt_of_le_of_ne (add_nonneg hg1 hg2) (Ne.symm hG0)
      have hgm : ∀ d l g : ℝ, 0 ≤ d → 0 ≤ l → 0 ≤ g → C * d ^ (q - 1) ≤ l * g ^ (q - 2) →
          C ^ θ * d ≤ l ^ θ * g ^ (1 - θ) := fun d l g hd hl hg h => by
        have hr := Real.rpow_le_rpow (mul_nonneg (le_of_lt hC_pos) (pow_nonneg hd _)) h hθ_nn
        have hL : (C * d ^ (q - 1)) ^ θ = C ^ θ * d := by
          rw [Real.mul_rpow (le_of_lt hC_pos) (pow_nonneg hd _), ← Real.rpow_natCast d (q - 1),
            ← Real.rpow_mul hd, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
            mul_one_div_cancel (ne_of_gt hq1_pos), Real.rpow_one]
        have hR : (l * g ^ (q - 2)) ^ θ = l ^ θ * g ^ (1 - θ) := by
          rw [Real.mul_rpow hl (pow_nonneg hg _), ← Real.rpow_natCast g (q - 2),
            ← Real.rpow_mul hg]
          congr 2; dsimp [θ]
          rw [Nat.cast_sub (by omega : 2 ≤ q), show ((2 : ℕ) : ℝ) = 2 by norm_num]
          field_simp [ne_of_gt hq1_pos]; ring
        rwa [hL, hR] at hr
      have hholder : l1 ^ θ * g1 ^ (1 - θ) + l2 ^ θ * g2 ^ (1 - θ) ≤
          (l1 + l2) ^ θ * (g1 + g2) ^ (1 - θ) := by
        have hpart : ∀ l g : ℝ, 0 ≤ l → 0 ≤ g →
            (l / (l1 + l2)) ^ θ * (g / (g1 + g2)) ^ (1 - θ) ≤
              θ * (l / (l1 + l2)) + (1 - θ) * (g / (g1 + g2)) := fun l g hl hg =>
          Real.geom_mean_le_arith_mean2_weighted hθ_nn h1θ_nn
            (div_nonneg hl (le_of_lt hL_pos)) (div_nonneg hg (le_of_lt hG_pos)) (by ring)
        have hsum := add_le_add (hpart l1 g1 hl1 hg1) (hpart l2 g2 hl2 hg2)
        have hR1 : θ * (l1 / (l1 + l2)) + (1 - θ) * (g1 / (g1 + g2)) +
            (θ * (l2 / (l1 + l2)) + (1 - θ) * (g2 / (g1 + g2))) = 1 := by
          field_simp [ne_of_gt hL_pos, ne_of_gt hG_pos]; ring
        rw [hR1] at hsum
        have hden_pos : 0 < (l1 + l2) ^ θ * (g1 + g2) ^ (1 - θ) :=
          mul_pos (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hG_pos _)
        have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt hden_pos)
        rw [one_mul] at hmul
        have hsimp : ∀ l g : ℝ, 0 ≤ l → 0 ≤ g →
            (l / (l1 + l2)) ^ θ * (g / (g1 + g2)) ^ (1 - θ) *
              ((l1 + l2) ^ θ * (g1 + g2) ^ (1 - θ)) = l ^ θ * g ^ (1 - θ) := fun l g hl hg => by
          rw [Real.div_rpow hl (le_of_lt hL_pos), Real.div_rpow hg (le_of_lt hG_pos)]
          have h1ne : (l1 + l2) ^ θ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL_pos _)
          have h2ne : (g1 + g2) ^ (1 - θ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hG_pos _)
          field_simp [h1ne, h2ne]
        rw [add_mul, hsimp l1 g1 hl1 hg1, hsimp l2 g2 hl2 hg2] at hmul
        exact hmul
      have hcomb : C ^ θ * (d1 + d2) ≤ (l1 + l2) ^ θ * (g1 + g2) ^ (1 - θ) :=
        calc C ^ θ * (d1 + d2) = C ^ θ * d1 + C ^ θ * d2 := by ring
          _ ≤ l1 ^ θ * g1 ^ (1 - θ) + l2 ^ θ * g2 ^ (1 - θ) :=
                add_le_add (hgm d1 l1 g1 hd1 hl1 hg1 h1) (hgm d2 l2 g2 hd2 hl2 hg2 h2)
          _ ≤ (l1 + l2) ^ θ * (g1 + g2) ^ (1 - θ) := hholder
      have hpow := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (le_of_lt hC_pos) _) (add_nonneg hd1 hd2))
        hcomb (q - 1)
      have hL : (C ^ θ * (d1 + d2)) ^ (q - 1) = C * (d1 + d2) ^ (q - 1) := by
        rw [mul_pow, ← Real.rpow_natCast (C ^ θ) (q - 1), ← Real.rpow_mul (le_of_lt hC_pos)]
        congr 1; dsimp [θ]
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
          one_div_mul_cancel (ne_of_gt hq1_pos), Real.rpow_one]
      have hR : ((l1 + l2) ^ θ * (g1 + g2) ^ (1 - θ)) ^ (q - 1) = (l1 + l2) * (g1 + g2) ^ (q - 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((l1 + l2) ^ θ) (q - 1),
          ← Real.rpow_mul (le_of_lt hL_pos),
          ← Real.rpow_natCast ((g1 + g2) ^ (1 - θ)) (q - 1),
          ← Real.rpow_mul (le_of_lt hG_pos)]
        have he1 : θ * ((q - 1 : ℕ) : ℝ) = 1 := by
          dsimp [θ]; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
            one_div_mul_cancel (ne_of_gt hq1_pos)]
        have he2 : (1 - θ) * ((q - 1 : ℕ) : ℝ) = ((q - 2 : ℕ) : ℝ) := by
          dsimp [θ]; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q),
            Nat.cast_one, show ((2 : ℕ) : ℝ) = 2 by norm_num]
          field_simp [ne_of_gt hq1_pos]; ring
        rw [he1, he2, Real.rpow_one, Real.rpow_natCast]
      rwa [hL, hR] at hpow

/-- Weighted `L02(q)` is closed under arbitrary nonempty lexicographic substitution `lexSub H B`,
    hence under ALL iterated `lexSub` blowups! -/
theorem weightedL02_lexSub_closure {r q : ℕ} (hq : 3 ≤ q) (H : OrientedDigraph r)
    {sz : Fin r → ℕ} (hsz : ∀ a : Fin r, 0 < sz a)
    (B : (a : Fin r) → OrientedDigraph (sz a))
    (hH : WeightedL02 q H) (hB : ∀ a : Fin r, WeightedL02 q (B a)) :
    WeightedL02 q (lexSub H B) := by
  intro p hp_pos hp_sum
  let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
  let w : Fin r → ℝ := fun a => ∑ u : Fin (sz a), p (e ⟨a, u⟩)
  have hw_pos : ∀ a, 0 < w a := fun a =>
    Finset.sum_pos (fun u _ => hp_pos _) ⟨⟨0, hsz a⟩, Finset.mem_univ _⟩
  have hw_sum : ∑ a, w a = 1 := by
    rw [← hp_sum]
    calc ∑ a : Fin r, ∑ u : Fin (sz a), p (e ⟨a, u⟩)
        = ∑ s : Σ a : Fin r, Fin (sz a), p (e s) := (Fintype.sum_sigma (fun s => p (e s))).symm
      _ = ∑ x : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))), p x := Equiv.sum_comp e p
  obtain ⟨a0, ha0⟩ := hH w hw_pos hw_sum
  let pb : Fin (sz a0) → ℝ := fun u => p (e ⟨a0, u⟩) / w a0
  have hpb_pos : ∀ u, 0 < pb u := fun u => div_pos (hp_pos _) (hw_pos a0)
  have hpb_sum : ∑ u, pb u = 1 := by
    simp only [pb, ← Finset.sum_div]; exact div_self (ne_of_gt (hw_pos a0))
  obtain ⟨u0, hu0⟩ := hB a0 pb hpb_pos hpb_sum
  have hB_scaled : ((q : ℝ) - 2) ^ (q - 2) * (∑ u ∈ (B a0).outNbrs u0, p (e ⟨a0, u⟩)) ^ (q - 1) ≤
      (∑ u ∈ (B a0).inNbrs u0, p (e ⟨a0, u⟩)) * (∑ u ∈ (B a0).gapNbrs u0, p (e ⟨a0, u⟩)) ^ (q - 2) := by
    simp only [pb, ← Finset.sum_div] at hu0
    have hw_ne : w a0 ≠ 0 := ne_of_gt (hw_pos a0)
    have hpow_pos : 0 < (w a0) ^ (q - 1) := pow_pos (hw_pos a0) _
    have hmul := mul_le_mul_of_nonneg_right hu0 (le_of_lt hpow_pos)
    have hpow_split : (w a0) ^ (q - 1) = w a0 * (w a0) ^ (q - 2) := by
      rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
    have hL : ((q : ℝ) - 2) ^ (q - 2) * ((∑ u ∈ (B a0).outNbrs u0, p (e ⟨a0, u⟩)) / w a0) ^ (q - 1) *
        (w a0) ^ (q - 1) =
        ((q : ℝ) - 2) ^ (q - 2) * (∑ u ∈ (B a0).outNbrs u0, p (e ⟨a0, u⟩)) ^ (q - 1) := by
      rw [div_pow]; field_simp [hw_ne]
    have hR : ((∑ u ∈ (B a0).inNbrs u0, p (e ⟨a0, u⟩)) / w a0) *
        ((∑ u ∈ (B a0).gapNbrs u0, p (e ⟨a0, u⟩)) / w a0) ^ (q - 2) * (w a0) ^ (q - 1) =
        (∑ u ∈ (B a0).inNbrs u0, p (e ⟨a0, u⟩)) *
          (∑ u ∈ (B a0).gapNbrs u0, p (e ⟨a0, u⟩)) ^ (q - 2) := by
      rw [div_pow, hpow_split]; field_simp [hw_ne]
    rwa [hL, hR] at hmul
  obtain ⟨hO, hI, hG⟩ := lexSub_nbr_sum_decomp H B p a0 u0
  refine ⟨e ⟨a0, u0⟩, ?_⟩
  rw [hO, hI, hG]
  exact l02_superadditive hq
    (Finset.sum_nonneg fun _ _ => le_of_lt (hw_pos _))
    (Finset.sum_nonneg fun _ _ => le_of_lt (hw_pos _))
    (Finset.sum_nonneg fun _ _ => le_of_lt (hw_pos _))
    (Finset.sum_nonneg fun _ _ => le_of_lt (hp_pos _))
    (Finset.sum_nonneg fun _ _ => le_of_lt (hp_pos _))
    (Finset.sum_nonneg fun _ _ => le_of_lt (hp_pos _))
    ha0 hB_scaled

/-- Weighted `CH(q)` is closed under arbitrary nonempty lexicographic substitution `lexSub H B`. -/
theorem weightedCH_lexSub_closure {r q : ℕ} (H : OrientedDigraph r)
    {sz : Fin r → ℕ} (hsz : ∀ a : Fin r, 0 < sz a)
    (B : (a : Fin r) → OrientedDigraph (sz a))
    (hH : WeightedCHAt q H) (hB : ∀ a : Fin r, WeightedCHAt q (B a)) :
    WeightedCHAt q (lexSub H B) := by
  intro p hp_pos hp_sum
  let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
  let w : Fin r → ℝ := fun a => ∑ u : Fin (sz a), p (e ⟨a, u⟩)
  have hw_pos : ∀ a, 0 < w a := fun a =>
    Finset.sum_pos (fun u _ => hp_pos _) ⟨⟨0, hsz a⟩, Finset.mem_univ _⟩
  have hw_sum : ∑ a, w a = 1 := by
    rw [← hp_sum]
    calc ∑ a : Fin r, ∑ u : Fin (sz a), p (e ⟨a, u⟩)
        = ∑ s : Σ a : Fin r, Fin (sz a), p (e s) := (Fintype.sum_sigma (fun s => p (e s))).symm
      _ = ∑ x : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))), p x := Equiv.sum_comp e p
  obtain ⟨a0, ha0⟩ := hH w hw_pos hw_sum
  let pb : Fin (sz a0) → ℝ := fun u => p (e ⟨a0, u⟩) / w a0
  have hpb_pos : ∀ u, 0 < pb u := fun u => div_pos (hp_pos _) (hw_pos a0)
  have hpb_sum : ∑ u, pb u = 1 := by
    simp only [pb, ← Finset.sum_div]; exact div_self (ne_of_gt (hw_pos a0))
  obtain ⟨u0, hu0⟩ := hB a0 pb hpb_pos hpb_sum
  have hB_scaled : p (e ⟨a0, u0⟩) + (q : ℝ) * (∑ u ∈ (B a0).outNbrs u0, p (e ⟨a0, u⟩)) ≤ w a0 := by
    simp only [pb, ← Finset.sum_div] at hu0
    have hmul := mul_le_mul_of_nonneg_right hu0 (le_of_lt (hw_pos a0))
    have hne : w a0 ≠ 0 := ne_of_gt (hw_pos a0)
    rw [add_mul, div_mul_cancel₀ _ hne, mul_assoc, div_mul_cancel₀ _ hne, one_mul] at hmul
    exact hmul
  obtain ⟨hO, _, _⟩ := lexSub_nbr_sum_decomp H B p a0 u0
  exact ⟨e ⟨a0, u0⟩, by rw [hO]; linarith⟩

/-- **Theorem 4.2 (`WeightedL02 q` for ALL `QFree(q)` Auto-Reversing Digraphs, incl. Sinks):** -/
theorem autoReversal_WeightedL02 {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hAR : HasAutoReversal D) :
    WeightedL02 q D := by
  intro p hp_pos _
  by_cases hnoSink : ∀ v : Fin n, (D.outNbrs v).Nonempty
  · obtain ⟨_, _, _, _, i, _, hl02⟩ :=
      autoReversal_weighted_l02_allQ hn hq D hfree hAR hnoSink p hp_pos
    exact ⟨i, hl02⟩
  · push Not at hnoSink
    obtain ⟨v0, hv0⟩ := hnoSink
    refine ⟨v0, ?_⟩
    rw [hv0, Finset.sum_empty, zero_pow (by omega : q - 1 ≠ 0), mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (hp_pos _))
      (pow_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (hp_pos _)) _)

/-- **Direct `P26` Matrix-Packing Lift under Independent-Set `lexSub` Blowups:**
    For any `H` with an `L02(q)` matrix packing `(T0H, WH)` and any nonempty independent-set
    blowup `B` (`(B a).adj = false`), `(T0H, WH)` lifts directly to a matrix packing `(T0, W)`
    on `lexSub H B` (and preserves any stationary distribution via `ν(b, 0) = ν_H(b)`). -/
theorem l02_packing_lexSub_indep_closure {r q : ℕ} (_hq : 3 ≤ q) (H : OrientedDigraph r)
    {sz : Fin r → ℕ} (hsz : ∀ a : Fin r, 0 < sz a)
    (B : (a : Fin r) → OrientedDigraph (sz a))
    (hBindep : ∀ (a : Fin r) (u v : Fin (sz a)), (B a).adj u v = false)
    (T0H WH : Matrix (Fin r) (Fin r) ℝ)
    (hT0_nn : ∀ a b, 0 ≤ T0H a b) (hT0_row : ∀ a, ∑ b, T0H a b = 1)
    (hW_nn : ∀ a b, 0 ≤ WH a b) (hW_row : ∀ a, ∑ b, WH a b = (q : ℝ) - 2)
    (hT0_pack : ∀ a b, (T0H * H.adjMat) a b ≤ H.adjMat.transpose a b)
    (hW_pack : ∀ a b, (WH * H.adjMat) a b ≤ H.gapMat a b) :
    let D := lexSub H B
    ∃ (T0 W : Matrix (Fin (Fintype.card (Σ a : Fin r, Fin (sz a))))
        (Fin (Fintype.card (Σ a : Fin r, Fin (sz a)))) ℝ),
      (∀ i j, 0 ≤ T0 i j) ∧ (∀ i, ∑ j, T0 i j = 1) ∧
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j = (q : ℝ) - 2) ∧
      (∀ i j, (T0 * D.adjMat) i j ≤ D.adjMat.transpose i j) ∧
      (∀ i j, (W * D.adjMat) i j ≤ D.gapMat i j) := by
  intro D
  let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
  let wt : (b : Fin r) → Fin (sz b) → ℝ := fun _ v => if v.val = 0 then 1 else 0
  have hwt_nn : ∀ b v, 0 ≤ wt b v := fun _ _ => by dsimp [wt]; split_ifs <;> norm_num
  have hwt_sum : ∀ b, ∑ v : Fin (sz b), wt b v = 1 := fun b => by
    rw [Finset.sum_eq_single_of_mem ⟨0, hsz b⟩ (Finset.mem_univ _)]
    · simp [wt]
    · intro v _ hv; simp [wt, show v.val ≠ 0 from fun h => hv (Fin.ext h)]
  let T0 : Matrix (Fin (Fintype.card (Σ a : Fin r, Fin (sz a))))
      (Fin (Fintype.card (Σ a : Fin r, Fin (sz a)))) ℝ :=
    Matrix.of fun i j => T0H (e.symm i).1 (e.symm j).1 * wt (e.symm j).1 (e.symm j).2
  let W : Matrix (Fin (Fintype.card (Σ a : Fin r, Fin (sz a))))
      (Fin (Fintype.card (Σ a : Fin r, Fin (sz a)))) ℝ :=
    Matrix.of fun i j => WH (e.symm i).1 (e.symm j).1 * wt (e.symm j).1 (e.symm j).2
  have hsum_lift : ∀ (MH : Matrix (Fin r) (Fin r) ℝ) (a : Fin r),
      ∑ j, MH a (e.symm j).1 * wt (e.symm j).1 (e.symm j).2 = ∑ b, MH a b := fun MH a => by
    calc ∑ j, MH a (e.symm j).1 * wt (e.symm j).1 (e.symm j).2
        = ∑ s : Σ b : Fin r, Fin (sz b), MH a s.1 * wt s.1 s.2 :=
            Equiv.sum_comp e.symm (fun s => MH a s.1 * wt s.1 s.2)
      _ = ∑ b : Fin r, ∑ v : Fin (sz b), MH a b * wt b v := Fintype.sum_sigma _
      _ = ∑ b : Fin r, MH a b * ∑ v : Fin (sz b), wt b v :=
            Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ b : Fin r, MH a b := Finset.sum_congr rfl fun b _ => by rw [hwt_sum b, mul_one]
  have hmul_eq : ∀ (MH : Matrix (Fin r) (Fin r) ℝ) (i j),
      ((Matrix.of fun x y => MH (e.symm x).1 (e.symm y).1 * wt (e.symm y).1 (e.symm y).2) *
        D.adjMat) i j = (MH * H.adjMat) (e.symm i).1 (e.symm j).1 := by
    intro MH i j
    set a := (e.symm i).1
    rcases hj : e.symm j with ⟨c, w'⟩
    change ((Matrix.of fun x y => MH (e.symm x).1 (e.symm y).1 * wt (e.symm y).1 (e.symm y).2) *
      D.adjMat) i j = (MH * H.adjMat) a c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ k, MH a (e.symm k).1 * wt (e.symm k).1 (e.symm k).2 * D.adjMat k j
        = ∑ s : Σ b : Fin r, Fin (sz b), MH a s.1 * wt s.1 s.2 * D.adjMat (e s) j := by
            rw [← Equiv.sum_comp e (fun k => MH a (e.symm k).1 * wt (e.symm k).1 (e.symm k).2 * D.adjMat k j)]
            exact Finset.sum_congr rfl fun s _ => by rw [e.symm_apply_apply]
      _ = ∑ b : Fin r, ∑ v : Fin (sz b), MH a b * wt b v * D.adjMat (e ⟨b, v⟩) j :=
            Fintype.sum_sigma _
      _ = ∑ b : Fin r, ∑ v : Fin (sz b), MH a b * wt b v * H.adjMat b c :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => by
              congr 1
              simp only [OrientedDigraph.adjMat, Matrix.of_apply]
              have hbv : (Fintype.equivFin (Σ x : Fin r, Fin (sz x))).symm (e ⟨b, v⟩) = ⟨b, v⟩ :=
                Equiv.symm_apply_apply _ _
              have hj' : (Fintype.equivFin (Σ x : Fin r, Fin (sz x))).symm j = ⟨c, w'⟩ := hj
              by_cases hbc : b = c
              · subst hbc
                have hD0 : D.adj (e ⟨b, v⟩) j = false := by
                  dsimp only [D, lexSub]; simp only [hbv, hj', dite_true, hBindep]
                simp [hD0, H.irrefl]
              · have hD : D.adj (e ⟨b, v⟩) j = H.adj b c := by
                  dsimp only [D, lexSub]; simp only [hbv, hj', hbc, dite_false]
                simp [hD]
      _ = ∑ b : Fin r, MH a b * H.adjMat b c :=
            Finset.sum_congr rfl fun b _ => by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hwt_sum b, mul_one]
  refine ⟨T0, W,
    fun i j => mul_nonneg (hT0_nn _ _) (hwt_nn _ _),
    fun i => (hsum_lift T0H (e.symm i).1).trans (hT0_row _),
    fun i j => mul_nonneg (hW_nn _ _) (hwt_nn _ _),
    fun i => (hsum_lift WH (e.symm i).1).trans (hW_row _),
    fun i j => ?_, fun i j => ?_⟩
  · rw [hmul_eq T0H i j]
    refine (hT0_pack _ _).trans ?_
    simp only [Matrix.transpose_apply, OrientedDigraph.adjMat, Matrix.of_apply]
    rcases hi : e.symm i with ⟨a, u⟩
    rcases hj : e.symm j with ⟨c, w⟩
    by_cases h : c = a
    · subst h; simp [D, lexSub, e, hi, hj, H.irrefl, hBindep]
    · simp [D, lexSub, e, hi, hj, h]
  · rw [hmul_eq WH i j]
    refine (hW_pack _ _).trans ?_
    simp only [OrientedDigraph.gapMat, Matrix.of_apply]
    rcases hi : e.symm i with ⟨a, u⟩
    rcases hj : e.symm j with ⟨c, w⟩
    by_cases h : a = c
    · subst h
      have hH0 : H.isGap a a = false := by simp [OrientedDigraph.isGap]
      simp only [hH0, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
    · have hij : i ≠ j := fun heq => h (by
        have := congrArg (fun x => (e.symm x).1) heq; simpa [hi, hj] using this)
      have hG : D.isGap i j = H.isGap a c := by
        apply Bool.eq_iff_iff.mpr
        simp only [OrientedDigraph.isGap_eq_true_iff, hij, ne_eq, not_false_eq_true,
          true_and, show ¬(a = c) from h]
        have h1 : D.adj i j = H.adj a c := by simp [D, lexSub, e, hi, hj, h]
        have h2 : D.adj j i = H.adj c a := by simp [D, lexSub, e, hi, hj, Ne.symm h]
        rw [h1, h2]
      simp [hG]

/-! ### Part 4 — Theorem 5(a): All-`q` Weighted `CH(q)` + `lexSub` Blowup Closure -/

/-- **Uniform-Averaging Weighted `CH(q)` Lemma (6 lines):**
    Any `d`-out-regular oriented digraph with `1 + q * d ≤ n` satisfies weighted `CH(q)`
    for every `p ∈ Δ_n` — in particular every `QFree(q)` Abelian Cayley digraph (`1 + q|S| ≤ |H|`
    by Kneser) and every `QFree(q)` vertex-transitive digraph (`1 + q d ≤ n` by Hamidoune 1981). -/
theorem uniform_averaging_weighted_CH_allQ {n q d : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hreg : D.DoublyRegular d) (hbound : 1 + q * d ≤ n)
    (p : Fin n → ℝ) (_hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    ∃ i : Fin n, p i + (q : ℝ) * (∑ j ∈ D.outNbrs i, p j) ≤ 1 := by
  have hsum : ∑ i : Fin n, (p i + (q : ℝ) * (∑ j ∈ D.outNbrs i, p j)) = 1 + (q : ℝ) * (d : ℝ) := by
    rw [Finset.sum_add_distrib, hp_sum, ← Finset.mul_sum]
    congr 2
    calc ∑ i : Fin n, ∑ j ∈ D.outNbrs i, p j
        = ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then p j else 0) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
      _ = ∑ j : Fin n, ∑ i : Fin n, (if D.adj i j = true then p j else 0) := Finset.sum_comm
      _ = ∑ j : Fin n, (D.inDeg j : ℝ) * p j := Finset.sum_congr rfl fun j _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      _ = ∑ j : Fin n, (d : ℝ) * p j := Finset.sum_congr rfl fun j _ => by rw [hreg.2 j]
      _ = (d : ℝ) * ∑ j : Fin n, p j := (Finset.mul_sum _ _ _).symm
      _ = (d : ℝ) := by rw [hp_sum, mul_one]
  by_contra hno; push Not at hno
  have hgt : (n : ℝ) < ∑ i : Fin n, (p i + (q : ℝ) * (∑ j ∈ D.outNbrs i, p j)) := by
    have := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => hno i
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hle : 1 + (q : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbound
  linarith

/-- **Theorem 5(a) (Vertex-Transitive & Abelian Cayley Weighted `CH(q)` + `lexSub` Closure):**
    Every `d`-doubly-regular digraph with `1 + q * d ≤ n` satisfies `WeightedCHAt q`
    (and every vertex-transitive `QFree(q)` digraph satisfies `DoublyRegular d`),
    closed under ALL nonempty iterated `lexSub` blowups via `weightedCH_lexSub_closure`. -/
theorem vertexTransitive_isDoublyRegular {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n), σ u = v ∧ ∀ a b, D.adj (σ a) (σ b) = D.adj a b) :
    D.DoublyRegular (D.outDeg ⟨0, hn⟩) := by
  have hout : ∀ v : Fin n, D.outDeg v = D.outDeg ⟨0, hn⟩ := fun v => by
    obtain ⟨σ, hσ0, haut⟩ := hvt ⟨0, hn⟩ v
    unfold OrientedDigraph.outDeg
    exact Finset.card_bij (fun j _ => σ.symm j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hj).2
        rw [← hσ0] at h
        have h' : D.adj (σ ⟨0, hn⟩) (σ (σ.symm j)) = true := by simpa using h
        rwa [haut] at h'⟩)
      (fun _ _ _ _ h => σ.symm.injective h)
      (fun a ha => ⟨σ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hσ0, haut]; exact (Finset.mem_filter.mp ha).2⟩, σ.symm_apply_apply a⟩)
  have hsum_eq : ∑ v : Fin n, D.inDeg v = ∑ v : Fin n, D.outDeg v := by
    calc ∑ v : Fin n, (D.inNbrs v).card
        = ∑ v : Fin n, ∑ u : Fin n, if D.adj u v = true then 1 else 0 :=
            Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      _ = ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then 1 else 0 := Finset.sum_comm
      _ = ∑ u : Fin n, (D.outNbrs u).card :=
            Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
  have hin_eq : ∀ v : Fin n, D.inDeg v = D.inDeg ⟨0, hn⟩ := fun v => by
    obtain ⟨σ, hσ0, haut⟩ := hvt ⟨0, hn⟩ v
    unfold OrientedDigraph.inDeg
    exact Finset.card_bij (fun j _ => σ.symm j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hj).2
        rw [← hσ0] at h
        have h' : D.adj (σ (σ.symm j)) (σ ⟨0, hn⟩) = true := by simpa using h
        rwa [haut] at h'⟩)
      (fun _ _ _ _ h => σ.symm.injective h)
      (fun a ha => ⟨σ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hσ0, haut]; exact (Finset.mem_filter.mp ha).2⟩, σ.symm_apply_apply a⟩)
  refine ⟨hout, fun v => ?_⟩
  have hL : ∑ u : Fin n, D.inDeg u = n * D.inDeg ⟨0, hn⟩ := by
    simp [hin_eq, Finset.sum_const]
  have hR : ∑ u : Fin n, D.outDeg u = n * D.outDeg ⟨0, hn⟩ := by
    simp [hout, Finset.sum_const]
  rw [hL, hR] at hsum_eq
  rw [hin_eq v]
  exact Nat.eq_of_mul_eq_mul_left hn hsum_eq

theorem vertexTransitive_weighted_CH_of_order_ge {n q : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n), σ u = v ∧ ∀ a b, D.adj (σ a) (σ b) = D.adj a b)
    (hbound : 1 + q * D.outDeg ⟨0, hn⟩ ≤ n) :
    WeightedCHAt q D := fun p hp_pos hp_sum =>
  uniform_averaging_weighted_CH_allQ hn D (vertexTransitive_isDoublyRegular hn D hvt) hbound
    p (fun i => le_of_lt (hp_pos i)) hp_sum

/-- Unconditional `q = 3` vertex-transitive weighted `CH(3)` (via vendored `OAI`, zero external assumptions). -/
theorem vertexTransitive_qfree3_weighted_CH3 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n), σ u = v ∧ ∀ a b, D.adj (σ a) (σ b) = D.adj a b) :
    WeightedCHAt 3 D := by
  have hreg := vertexTransitive_isDoublyRegular hn D hvt
  have hnt : ¬D.hasDirectedTriangle := fun ⟨u, v, w, h1, h2, h3⟩ =>
    hfree ⟨3, by omega, le_rfl, u, ⟨v, h1, w, h2, u, h3, rfl⟩⟩
  let x : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, hi⟩ := weighted_oai_triangle_free_row_le_one hn D hnt x
    (fun _ => div_nonneg zero_le_one (le_of_lt hnR))
    (by simp [x, Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR])
  simp only [x, Finset.sum_const, nsmul_eq_mul] at hi
  have h1 : (1 : ℝ) + 2 * (D.outDeg i : ℝ) + (D.inDeg i : ℝ) ≤ (n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hi (le_of_lt hnR)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
    unfold OrientedDigraph.outDeg OrientedDigraph.inDeg
    field_simp [hne] at hm; linarith
  rw [hreg.1 i, hreg.2 i] at h1
  have hbound : 1 + 3 * D.outDeg ⟨0, hn⟩ ≤ n := by
    exact_mod_cast (show ((1 + 3 * D.outDeg ⟨0, hn⟩ : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith)
  exact vertexTransitive_weighted_CH_of_order_ge hn D hvt hbound

/-- Finite Abelian Cayley digraphs are vertex-transitive (via translation `x ↦ x + (v - u)`). -/
theorem abelianCayley_isVertexTransitive {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (S : Finset H) (h0 : (0 : H) ∉ S) (hanti : ∀ s ∈ S, -s ∉ S) :
    let e := Fintype.equivFin H
    let D : OrientedDigraph (Fintype.card H) :=
      { adj := fun i j => decide (e.symm j - e.symm i ∈ S)
        irrefl := fun i => by simp [h0]
        antisymm := fun i j hij => by
          simp only [decide_eq_true_eq] at hij
          simp only [decide_eq_false_iff_not]
          rw [show e.symm i - e.symm j = -(e.symm j - e.symm i) by abel]
          exact hanti _ hij }
    ∀ u v : Fin (Fintype.card H),
      ∃ σ : Equiv.Perm (Fin (Fintype.card H)), σ u = v ∧ ∀ a b, D.adj (σ a) (σ b) = D.adj a b := by
  intro e D u v
  let δ : H := e.symm v - e.symm u
  let σ : Equiv.Perm (Fin (Fintype.card H)) :=
    e.symm.trans ((Equiv.addRight δ).trans e)
  refine ⟨σ, ?_, ?_⟩
  · apply e.symm.injective; simp [σ, δ]
  · intro a b; simp [D, σ, e, δ]

/-- **Theorem 5(a) (Abelian Cayley Weighted `CH(q)` + `lexSub` Closure from Kneser Bound):** -/
theorem abelianCayley_weighted_CH_of_order_ge {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {q : ℕ} (S : Finset H) (h0 : (0 : H) ∉ S) (hanti : ∀ s ∈ S, -s ∉ S)
    (hkneser : 1 + q * S.card ≤ Fintype.card H) :
    let e := Fintype.equivFin H
    let D : OrientedDigraph (Fintype.card H) :=
      { adj := fun i j => decide (e.symm j - e.symm i ∈ S)
        irrefl := fun i => by simp [h0]
        antisymm := fun i j hij => by
          simp only [decide_eq_true_eq] at hij
          simp only [decide_eq_false_iff_not]
          rw [show e.symm i - e.symm j = -(e.symm j - e.symm i) by abel]
          exact hanti _ hij }
    WeightedCHAt q D := by
  intro e D
  have hn : 0 < Fintype.card H := by omega
  have hd : D.outDeg ⟨0, hn⟩ = S.card := by
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
    exact Finset.card_bij (fun j _ => e.symm j - e.symm ⟨0, hn⟩)
      (fun j hj => of_decide_eq_true (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => e.symm.injective (sub_left_injective h))
      (fun s hs => ⟨e (e.symm ⟨0, hn⟩ + s), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [D, e, hs]⟩, by simp [e]⟩)
  exact vertexTransitive_weighted_CH_of_order_ge hn D
    (abelianCayley_isVertexTransitive S h0 hanti) (by rwa [hd])

/-! ### Part 5 — Theorem 2: All-`q` Algebraic Immunity of Actual `L02(q)` -/

/-- **Theorem 2 (5-Line Algebraic Immunity Inequality):**
    For every `q ≥ 3` and `n ≥ 5`, `(n - 2)^2 / (q * (n - 2) - 2) < (n - 1) / q`,
    with exact slack `((q - 2) * (n - 2) - 2) / (q * (q * (n - 2) - 2)) > 0`. -/
theorem autoReversal_thm2_algebraic_immunity_ineq {q n : ℕ} (hq : 3 ≤ q) (hn : 5 ≤ n) :
    ((n : ℝ) - 2) ^ 2 / ((q : ℝ) * ((n : ℝ) - 2) - 2) =
      ((n : ℝ) - 1) / (q : ℝ) -
        (((q : ℝ) - 2) * ((n : ℝ) - 2) - 2) / ((q : ℝ) * ((q : ℝ) * ((n : ℝ) - 2) - 2)) ∧
    ((n : ℝ) - 2) ^ 2 / ((q : ℝ) * ((n : ℝ) - 2) - 2) < ((n : ℝ) - 1) / (q : ℝ) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (q : ℝ) * ((n : ℝ) - 2) - 2 := by nlinarith
  have hnum_pos : (0 : ℝ) < ((q : ℝ) - 2) * ((n : ℝ) - 2) - 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hd_ne : (q : ℝ) * ((n : ℝ) - 2) - 2 ≠ 0 := ne_of_gt hden_pos
    rw [div_sub_div _ _ hq_ne (mul_ne_zero hq_ne hd_ne),
      div_eq_div_iff hd_ne (mul_ne_zero hq_ne (mul_ne_zero hq_ne hd_ne))]
    ring
  · rw [div_lt_div_iff₀ hden_pos hq_pos]; nlinarith

/-- **Theorem 2.1 (Full All-`q` Symmetric Zero-Hole Density Ceiling):**
    Let `q ≥ 3`, `Q` a finite abelian group of order `n ≥ 3`, `u* ∈ Q` with `u* ≠ -u*`,
    and `x0 : Q → ℝ≥0` a symmetric kernel vanishing on `{u*, -u*}` such that every
    `k`-sum (`1 ≤ k ≤ q`) in `supp(x0)` equal to `0` obeys `∑ x0(a_i) ≤ 1`.
    Then `∑ u, x0 u < (n - 1) / q`. -/
theorem symmetric_zeroHole_density_ceiling {Q : Type*} [AddCommGroup Q] [Fintype Q]
    [DecidableEq Q] {q : ℕ} (hq : 3 ≤ q) (hn : 3 ≤ Fintype.card Q)
    (uStar : Q) (hu_ne : uStar ≠ -uStar)
    (x0 : Q → ℝ) (hx_nn : ∀ u, 0 ≤ x0 u) (hx_sym : ∀ u, x0 (-u) = x0 u)
    (hx_u : x0 uStar = 0)
    (hqfree : ∀ (k : ℕ) (a : Fin k → Q), 1 ≤ k → k ≤ q →
      (∀ i, 0 < x0 (a i)) → (∑ i, a i = 0) → ∑ i, x0 (a i) ≤ 1) :
    ∑ u : Q, x0 u < ((Fintype.card Q : ℝ) - 1) / (q : ℝ) := by
  have hx_negu : x0 (-uStar) = 0 := by rw [hx_sym, hx_u]
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hzero_le : x0 0 ≤ 1 / (q : ℝ) := by
    by_cases h0 : 0 < x0 0
    · have h := hqfree q (fun _ => (0 : Q)) (by omega) le_rfl (fun _ => h0) (by simp)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
      exact (le_div_iff₀ hq_pos).mpr (by linarith)
    · have : x0 0 = 0 := le_antisymm (not_lt.mp h0) (hx_nn 0)
      rw [this]; positivity
  have heven_le : ∀ (m : ℕ), 1 ≤ m → 2 * m ≤ q → ∀ a : Q, x0 a ≤ 1 / (2 * (m : ℝ)) := by
    intro m hm h2m a
    by_cases ha : 0 < x0 a
    · let f : Fin (2 * m) → Q := fun i => if i.val < m then a else -a
      have hf_pos : ∀ i, 0 < x0 (f i) := fun i => by
        dsimp [f]; split_ifs; exact ha; rwa [hx_sym]
      have hf_sum0 : ∑ i : Fin (2 * m), f i = 0 := by
        have h1 : ∑ i : Fin (2 * m), f i =
            (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.val < m), a) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬i.val < m), (-a)) := by
          rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by dsimp [f]; split_ifs <;> simp
        have hc1 : (Finset.univ.filter (fun i : Fin (2 * m) => i.val < m)).card = m := by
          refine (Finset.card_bij (fun (i : Fin (2 * m)) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun (j : Fin m) _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)).trans (by simp)
        have hc2 : (Finset.univ.filter (fun i : Fin (2 * m) => ¬i.val < m)).card = m := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * m))))
            (p := fun i => i.val < m)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
        rw [h1, Finset.sum_const, Finset.sum_const, hc1, hc2, ← nsmul_add, add_neg_cancel, smul_zero]
      have h := hqfree (2 * m) f (by omega) h2m hf_pos hf_sum0
      have hval : ∑ i : Fin (2 * m), x0 (f i) = (2 * (m : ℝ)) * x0 a := by
        calc ∑ i : Fin (2 * m), x0 (f i)
            = ∑ _i : Fin (2 * m), x0 a := Finset.sum_congr rfl fun i _ => by
                dsimp [f]; split_ifs; rfl; exact hx_sym a
          _ = (2 * (m : ℝ)) * x0 a := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hval] at h
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mpr (by linarith)
    · have : x0 a = 0 := le_antisymm (not_lt.mp ha) (hx_nn a)
      rw [this]; positivity
  let R : Finset Q := (Finset.univ.erase uStar).erase (-uStar)
  have hR_card : R.card = Fintype.card Q - 2 := by
    have hmem : -uStar ∈ Finset.univ.erase uStar :=
      Finset.mem_erase.mpr ⟨Ne.symm hu_ne, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hsum_R : ∑ u : Q, x0 u = ∑ r ∈ R, x0 r := by
    symm
    refine Finset.sum_subset (Finset.subset_univ R) fun u _ hu => ?_
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hu
    by_cases h1 : u = -uStar
    · rwa [h1]
    · rw [hu h1, hx_u]
  rw [hsum_R]
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have hbd : ∀ r ∈ R, x0 r ≤ 1 / (2 * (m : ℝ)) := fun r _ => heven_le m hm1 (by omega) r
    have hle : ∑ r ∈ R, x0 r ≤ (R.card : ℝ) * (1 / (2 * (m : ℝ))) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hbd
    rw [hR_card, Nat.cast_sub (by omega : 2 ≤ Fintype.card Q)] at hle
    have hq_eq : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hq_eq] at hq_pos ⊢
    have hlt : ((Fintype.card Q : ℝ) - 2) * (1 / (2 * (m : ℝ))) <
        ((Fintype.card Q : ℝ) - 1) / (2 * (m : ℝ)) := by
      rw [mul_one_div]; exact div_lt_div_of_pos_right (by linarith) hq_pos
    linarith
  · have hm1 : 1 ≤ m := by omega
    have hq1_le : ∀ a : Q, x0 a ≤ 1 / ((2 * m + 1 : ℝ) - 1) := fun a => by
      have := heven_le m hm1 (by omega) a
      rwa [show ((2 * m + 1 : ℝ) - 1) = 2 * (m : ℝ) by ring]
    have hq_cast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [hq_cast] at hzero_le ⊢
    have hu0 : uStar ≠ 0 := fun h => hu_ne (by simp [h])
    have h0R : (0 : Q) ∈ R := Finset.mem_erase.mpr ⟨by
      intro h; exact hu0 (neg_eq_zero.mp h.symm),
      Finset.mem_erase.mpr ⟨hu0.symm, Finset.mem_univ _⟩⟩
    by_cases hn3 : Fintype.card Q = 3
    · have hcR : R.card = 1 := by omega
      have hReq : R = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0R, fun y hy => by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcR
        rw [hz] at h0R hy; rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp h0R]⟩
      rw [hReq, Finset.sum_singleton, hn3]
      calc x0 0 ≤ 1 / (2 * (m : ℝ) + 1) := hzero_le
        _ < ((3 : ℝ) - 1) / (2 * (m : ℝ) + 1) := div_lt_div_of_pos_right (by norm_num) (by positivity)
    · by_cases hn4 : Fintype.card Q = 4
      · have hcR : (R.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0R]; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcR
        rw [← Finset.add_sum_erase R x0 h0R, hz, Finset.sum_singleton, hn4]
        have hz_le := hq1_le z
        have hlt : 1 / (2 * (m : ℝ) + 1) + 1 / (2 * (m : ℝ) + 1 - 1) <
            ((4 : ℝ) - 1) / (2 * (m : ℝ) + 1) := by
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hd1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
          have hd2 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
          rw [show (2 * (m : ℝ) + 1 - 1) = 2 * (m : ℝ) by ring]
          field_simp [ne_of_gt hd1, ne_of_gt hd2]; nlinarith
        linarith
      · have hn5 : 5 ≤ Fintype.card Q := by omega
        -- Double-counting over `R^(q-1)` with `q - 1 = 2m ≥ 2`.
        let k : ℕ := 2 * m
        have hk2 : 2 ≤ k := by omega
        have htupl : ∀ f : Fin k → Q, (∀ i, f i ∈ R) →
            (∑ i : Fin k, x0 (f i)) + x0 (-(∑ i : Fin k, f i)) ≤ 1 := fun f _ => by
          let g : Fin (k + 1) → Q := Fin.snoc f (-(∑ j : Fin k, f j))
          have hsum_g : ∑ i : Fin (k + 1), g i = 0 := by
            rw [Fin.sum_univ_castSucc]; simp [g]
          by_cases hall : ∀ i : Fin (k + 1), 0 < x0 (g i)
          · have h := hqfree (k + 1) g (by omega) (by omega) hall hsum_g
            rw [Fin.sum_univ_castSucc] at h
            simpa [g] using h
          · push Not at hall
            obtain ⟨i0, hi0⟩ := hall
            have hgi0 : x0 (g i0) = 0 := le_antisymm hi0 (hx_nn _)
            have hsum_le : ∑ i : Fin (k + 1), x0 (g i) ≤ ∑ i ∈ Finset.univ.erase i0, (1 / (k : ℝ)) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), hgi0, zero_add]
              exact Finset.sum_le_sum fun i _ => by
                have := hq1_le (g i)
                rwa [show ((2 * m + 1 : ℝ) - 1) = (k : ℝ) by dsimp [k]; push_cast; ring] at this
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
            have hsimp : ((k + 1 - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 1 := by
              simp [ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ))]
            rw [hsimp] at hsum_le
            rw [Fin.sum_univ_castSucc] at hsum_le
            simpa [g] using hsum_le
        let Tuples : Finset (Fin k → Q) := Fintype.piFinset fun _ => R
        have hTcard : Tuples.card = R.card ^ k := by
          simp [Tuples, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
        have hsum_all : ∑ f ∈ Tuples, ((∑ i : Fin k, x0 (f i)) + x0 (-(∑ i : Fin k, f i))) ≤
            (R.card : ℝ) ^ k := by
          have := Finset.sum_le_sum fun f hf => htupl f (Fintype.mem_piFinset.mp hf)
          simpa [Finset.sum_const, hTcard, nsmul_eq_mul] using this
        have hslot : ∀ i : Fin k,
            ∑ f ∈ Tuples, x0 (f i) = (R.card : ℝ) ^ (k - 1) * ∑ r ∈ R, x0 r := fun i => by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → Q => f i)
            (fun f hf => Fintype.mem_piFinset.mp hf i)]
          have hfib : ∀ r ∈ R,
              ∑ f ∈ Tuples.filter (fun f => f i = r), x0 (f i) =
                (R.card : ℝ) ^ (k - 1) * x0 r := fun r hr => by
            have hconst : ∑ f ∈ Tuples.filter (fun f => f i = r), x0 (f i) =
                ((Tuples.filter (fun f => f i = r)).card : ℝ) * x0 r := by
              rw [show ∑ f ∈ Tuples.filter (fun f => f i = r), x0 (f i) =
                  ∑ _f ∈ Tuples.filter (fun f => f i = r), x0 r from
                Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]]
              simp [Finset.sum_const, nsmul_eq_mul]
            rw [hconst]; congr 1
            have hcard_fib : (Tuples.filter (fun f => f i = r)).card = R.card ^ (k - 1) := by
              have haux : ∀ (t : ℕ) (ht : 1 ≤ t) (i0 : Fin t),
                  ((Fintype.piFinset fun _ : Fin t => R).filter (fun f => f i0 = r)).card =
                    R.card ^ (t - 1) := by
                intro t ht i0
                cases t with
                | zero => omega
                | succ t' =>
                    have hbij : ((Fintype.piFinset fun _ : Fin (t' + 1) => R).filter (fun f => f i0 = r)).card =
                        (Fintype.piFinset fun _ : Fin t' => R).card :=
                      Finset.card_bij
                        (fun f _ j => f (i0.succAbove j))
                        (fun f hf => Fintype.mem_piFinset.mpr fun j =>
                          Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 _)
                        (fun f1 hf1 f2 hf2 h => by
                          ext s
                          refine i0.succAboveCases ?_ (fun j => congrFun h j) s
                          rw [(Finset.mem_filter.mp hf1).2, (Finset.mem_filter.mp hf2).2])
                        (fun g hg => ⟨i0.insertNth r g,
                          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s => by
                            refine i0.succAboveCases (by simpa using hr) (fun j => by
                              simpa using Fintype.mem_piFinset.mp hg j) s, by simp⟩,
                          by ext j; simp⟩)
                    rw [hbij, Fintype.card_piFinset]; simp [Finset.prod_const, Fintype.card_fin]
              exact haux k (by omega) i
            exact_mod_cast hcard_fib
          rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
        have hlast : (R.card - 2 : ℝ) * (R.card : ℝ) ^ (k - 2) * ∑ r ∈ R, x0 r ≤
            ∑ f ∈ Tuples, x0 (-(∑ i : Fin k, f i)) := by
          have hsub : ∑ f ∈ Tuples.filter (fun f => -(∑ i : Fin k, f i) ∈ R),
              x0 (-(∑ i : Fin k, f i)) ≤ ∑ f ∈ Tuples, x0 (-(∑ i : Fin k, f i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hx_nn _
          have hfib_eq : ∑ f ∈ Tuples.filter (fun f => -(∑ i : Fin k, f i) ∈ R),
              x0 (-(∑ i : Fin k, f i)) =
              ∑ r ∈ R, ((Tuples.filter (fun f => -(∑ i : Fin k, f i) = r)).card : ℝ) * x0 r := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → Q => -(∑ i : Fin k, f i))
              (fun _ hf => (Finset.mem_filter.mp hf).2)]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hfset : (Tuples.filter (fun f => -(∑ i : Fin k, f i) ∈ R)).filter
                (fun f => -(∑ i : Fin k, f i) = r) =
                Tuples.filter (fun f => -(∑ i : Fin k, f i) = r) := by
              ext f; simp only [Finset.mem_filter]
              exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hr⟩, h3⟩⟩
            rw [hfset, show ∑ f ∈ Tuples.filter (fun f => -(∑ i : Fin k, f i) = r),
                x0 (-(∑ i : Fin k, f i)) =
                ∑ _f ∈ Tuples.filter (fun f => -(∑ i : Fin k, f i) = r), x0 r from
              Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]]
            simp [Finset.sum_const, nsmul_eq_mul]
          have hcard_ge : ∀ r ∈ R,
              (R.card - 2) * R.card ^ (k - 2) ≤
                (Tuples.filter (fun f => -(∑ i : Fin k, f i) = r)).card := fun r hr => by
            let P : Finset (Fin (k - 2) → Q) := Fintype.piFinset fun _ => R
            let bad : (Fin (k - 2) → Q) → Finset Q := fun g =>
              let s := ∑ j : Fin (k - 2), g j
              {-r - s - uStar, -r - s + uStar}
            have hchoice : ∀ g ∈ P,
                R.card - 2 ≤ (R.filter fun a => -r - (∑ j, g j) - a ∈ R).card := fun g _ => by
              set s := ∑ j : Fin (k - 2), g j
              have hsub : R \ bad g ⊆ R.filter fun a => -r - s - a ∈ R := fun a ha => by
                obtain ⟨haR, hanot⟩ := Finset.mem_sdiff.mp ha
                simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hanot
                refine Finset.mem_filter.mpr ⟨haR, Finset.mem_erase.mpr ⟨?_,
                  Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩⟩
                · intro h; apply hanot.2
                  calc a = -r - s - (-r - s - a) := by abel
                    _ = -r - s - (-uStar) := by rw [h]
                    _ = -r - s + uStar := by abel
                · intro h; apply hanot.1
                  calc a = -r - s - (-r - s - a) := by abel
                    _ = -r - s - uStar := by rw [h]
              have hc1 := Finset.card_le_card hsub
              have hc2 : (bad g).card ≤ 2 := Finset.card_le_two
              have hc3 : R.card - (bad g).card ≤ (R \ bad g).card := by
                have := Finset.card_sdiff_add_card_inter R (bad g)
                have := Finset.card_le_card (Finset.inter_subset_right (s₁ := R) (s₂ := bad g))
                omega
              omega
            have hfiber_inj : (P.sigma fun g => R.filter fun a => -r - (∑ j, g j) - a ∈ R).card ≤
                (Tuples.filter (fun f => -(∑ i : Fin k, f i) = r)).card := by
              obtain ⟨k', hk'⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
              let mk : (Σ g : Fin (k - 2) → Q, Q) → (Fin k → Q) := fun ⟨g, a⟩ i =>
                if h1 : i.val < k - 2 then g ⟨i.val, h1⟩
                else if i.val = k - 2 then a
                else -r - (∑ j : Fin (k - 2), g j) - a
              refine Finset.card_le_card_of_injOn mk ?_ ?_
              · intro ⟨g, a⟩ hga
                simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hga
                obtain ⟨hgP, haR, hlastR⟩ := hga
                refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
                · dsimp [mk]; split_ifs with h1 h2
                  · exact Fintype.mem_piFinset.mp hgP _
                  · exact haR
                  · exact hlastR
                · have hsum_mk : ∑ i : Fin k, mk ⟨g, a⟩ i =
                      (∑ j : Fin (k - 2), g j) + a + (-r - (∑ j : Fin (k - 2), g j) - a) := by
                    have hsplit1 : ∑ i : Fin k, mk ⟨g, a⟩ i =
                        (∑ i : Fin (k' + 2), mk ⟨g, a⟩ ⟨i.val, by omega⟩) :=
                      Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
                        (fun _ _ => Finset.mem_univ _)
                        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
                        (fun _ _ => rfl)
                    rw [hsplit1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
                    have hpref : ∑ j : Fin k', mk ⟨g, a⟩ ⟨j.val, by omega⟩ =
                        ∑ j : Fin (k - 2), g j :=
                      Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
                        (fun _ _ => Finset.mem_univ _)
                        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
                        (fun j _ => by simp [mk, show j.val < k - 2 by omega])
                    have hmid : mk ⟨g, a⟩ ⟨k', by omega⟩ = a := by
                      simp [mk, show k' = k - 2 by omega]
                    have hend : mk ⟨g, a⟩ ⟨k' + 1, by omega⟩ =
                        -r - (∑ j : Fin (k - 2), g j) - a := by
                      simp [mk, show ¬k' + 1 < k - 2 by omega, show k' + 1 ≠ k - 2 by omega]
                    simp only [Fin.val_castSucc, Fin.val_last]
                    rw [hpref, hmid, hend]
                  rw [hsum_mk]; abel
              · intro ⟨g1, a1⟩ _ ⟨g2, a2⟩ _ heq
                have hg : g1 = g2 := funext fun j => by
                  have h := congrFun heq ⟨j.val, by omega⟩
                  simpa [mk, j.isLt] using h
                have ha : a1 = a2 := by
                  have h := congrFun heq ⟨k - 2, by omega⟩
                  simpa [mk] using h
                subst hg; subst ha; rfl
            have hsig_ge : P.card * (R.card - 2) ≤
                (P.sigma fun g => R.filter fun a => -r - (∑ j, g j) - a ∈ R).card := by
              rw [Finset.card_sigma]
              calc P.card * (R.card - 2) = ∑ _g ∈ P, (R.card - 2) := by simp
                _ ≤ ∑ g ∈ P, (R.filter fun a => -r - (∑ j, g j) - a ∈ R).card :=
                      Finset.sum_le_sum hchoice
            have hPcard : P.card = R.card ^ (k - 2) := by
              simp [P, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
            rw [hPcard, mul_comm] at hsig_ge
            exact hsig_ge.trans hfiber_inj
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (hx_nn r)).trans
            (hfib_eq.symm.le.trans hsub)
          have h := hcard_ge r hr
          have hcR_ge2 : 2 ≤ R.card := by omega
          exact_mod_cast h
        have hLHS : ∑ f ∈ Tuples, ((∑ i : Fin k, x0 (f i)) + x0 (-(∑ i : Fin k, f i))) =
            (∑ i : Fin k, ∑ f ∈ Tuples, x0 (f i)) + ∑ f ∈ Tuples, x0 (-(∑ i : Fin k, f i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
        rw [hLHS] at hsum_all
        have hslots : ∑ i : Fin k, ∑ f ∈ Tuples, x0 (f i) =
            (k : ℝ) * (R.card : ℝ) ^ (k - 1) * ∑ r ∈ R, x0 r := by
          rw [Finset.sum_congr rfl fun i _ => hslot i]
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        rw [hslots] at hsum_all
        have hcomb : (((2 * m + 1 : ℝ) * (R.card : ℝ) - 2) * (R.card : ℝ) ^ (k - 2)) *
            ∑ r ∈ R, x0 r ≤ (R.card : ℝ) ^ k := by
          have hp1 : (R.card : ℝ) ^ (k - 1) = (R.card : ℝ) * (R.card : ℝ) ^ (k - 2) := by
            rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
          have hkR : (k : ℝ) = 2 * (m : ℝ) := by dsimp [k]; push_cast; ring
          rw [hp1, hkR] at hsum_all
          linarith [hsum_all, hlast]
        have hR_pos : (0 : ℝ) < (R.card : ℝ) := by
          have : 3 ≤ R.card := by omega
          exact_mod_cast (show 0 < R.card by omega)
        have hpow_pos : (0 : ℝ) < (R.card : ℝ) ^ (k - 2) := pow_pos hR_pos _
        have hpk : (R.card : ℝ) ^ k = (R.card : ℝ) ^ 2 * (R.card : ℝ) ^ (k - 2) := by
          rw [← pow_add, show 2 + (k - 2) = k by omega]
        rw [hpk] at hcomb
        have hdiv_pow : ((2 * m + 1 : ℝ) * (R.card : ℝ) - 2) * ∑ r ∈ R, x0 r ≤ (R.card : ℝ) ^ 2 :=
          le_of_mul_le_mul_right (by linarith) hpow_pos
        have hR_eq : (R.card : ℝ) = (Fintype.card Q : ℝ) - 2 := by
          rw [hR_card, Nat.cast_sub (by omega : 2 ≤ Fintype.card Q)]; norm_num
        rw [hR_eq] at hdiv_pow
        have hden_pos : (0 : ℝ) < (2 * (m : ℝ) + 1) * ((Fintype.card Q : ℝ) - 2) - 2 := by
          have h1 : (5 : ℝ) ≤ (Fintype.card Q : ℝ) := by exact_mod_cast hn5
          have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith
        have hceil : ∑ r ∈ R, x0 r ≤
            ((Fintype.card Q : ℝ) - 2) ^ 2 /
              ((2 * (m : ℝ) + 1) * ((Fintype.card Q : ℝ) - 2) - 2) :=
          (le_div_iff₀ hden_pos).mpr (by linarith)
        have himm := (autoReversal_thm2_algebraic_immunity_ineq hq hn5).2
        rw [hq_cast] at himm
        exact hceil.trans_lt himm

end DATG.Capstone
