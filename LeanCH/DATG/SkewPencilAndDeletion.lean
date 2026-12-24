/-
  LeanCH/DATG/SkewPencilAndDeletion.lean
  Wave 10 Strike #2 (`DATG v10-HR`, Leads `L22` + `L19`) — Modular Leaf Module:
  - **`HR-T1`:** Defines the 2D pencil `pencilMat2D D c s` (`M(c, s) = E + c U + s (H_2 - H_2ᵀ)`),
    proves exact midpoint Schur identities (`hr_t1_midpoint_schur`), and the unconditional
    large-`c` limit (`hr_t1_large_c_eqc2_bound`: `WeightedEQC2` bounds `lim_{c→∞} v(E + cU) ≤ 0`).
  - **`HR-T2` (Unified Double-Dominating `C_DD` Fisher Master Theorem):**
    Defines `IsDoubleDomArc` and `IsDoubleDomClass`, proves the 8-line Fisher strip theorem
    `cdd_fisher_strip_master_theorem` covering `s ∈ [-1/2, 1/2], c + s ≥ 1/2`, and the 3-line
    Fisher-free `PB(2)` double-domination row elimination (`pb2_double_dom_row_elim`).
  - **`HR-T3`:** Weighted `v(M(c)) ≤ 0` (`∀ c ≥ 1/2`) on TT-free (`ttFree_mC_nonpos`),
    vertex-transitive (`vertexTransitive_mC_nonpos`), copositive-`E` (`copositive_E_mC_nonpos`),
    and exact product-dual `lexSub` preservation (`lexSub_mC_dual_closure`).
  - **`HR-T4`:** Arbitrary arc-subset deletion law (`hr_t4_arbitrary_arc_subset_deletion`,
    `∀ c ≥ 1, M(c)(D) - M(c)(D \ F) ≤ (c + 1) 1_F`), generalized unsaturated `OAI × Π`
    skew-contraction (`hr_t4_unsaturated_oai_pi_contraction`), minimum-degree dichotomy, and
    unweighted `Δ^+ ≤ 2` closure for `PB(2)` and `M(c)` (`∀ c ≥ 1`, `hr_t4_maxDegOut2_closure`).

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.HalfRadius
import LeanCH.DATG.CayleyPBAndL03
import LeanCH.DATG.MEQC2AndLinialShoshani

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.16C. 2D `(c, s)` Pencil, Unified `C_DD` Fisher Closure, `M(c)` Families,
            and Arbitrary Arc-Subset Deletion (`Wave 10 Strike #2`)
    ========================================================================== -/

/-! ### Part 1 — `HR-T1`: 2D Pencil `M(c, s)`, Midpoint Schur, & Large-`c` Limit -/

/-- The 2D skew pencil `M(c, s) = E + c (A - Aᵀ) + s (H_2 - H_2ᵀ)`. -/
noncomputable def OrientedDigraph.pencilMat2D {n : ℕ} (D : OrientedDigraph n) (c s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  D.symCoreMat + c • (D.adjMat - D.adjMat.transpose) +
    s • (D.twoBallMat - D.twoBallMat.transpose)

/-- Pure-skew axis specialization `M(c, 0) = E_c`. -/
lemma pencilMat2D_zero_eq_eLambdaMat {n : ℕ} (D : OrientedDigraph n) (c : ℝ) :
    D.pencilMat2D c 0 = D.eLambdaMat c := by
  ext i j; simp [OrientedDigraph.pencilMat2D, OrientedDigraph.eLambdaMat]

/-- Expanded formula: `M(c, s) = (c + 1) A - (c - 1) Aᵀ - (1/2 - s) H_2 - (1/2 + s) H_2ᵀ`. -/
lemma pencilMat2D_apply {n : ℕ} (D : OrientedDigraph n) (c s : ℝ) (i j : Fin n) :
    D.pencilMat2D c s i j =
      (c + 1) * D.adjMat i j - (c - 1) * D.adjMat j i -
      (1 / 2 - s) * D.twoBallMat i j - (1 / 2 + s) * D.twoBallMat j i := by
  simp only [OrientedDigraph.pencilMat2D, OrientedDigraph.symCoreMat,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- On `QFree(3)`, `M(3/2, 0) = M_avg^(3)`. -/
lemma pencilMat2D_three_halves_zero_eq_mAvg3 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) :
    D.pencilMat2D (3 / 2) 0 = D.mAvg3Mat := by
  ext i j
  rw [pencilMat2D_apply, D.mAvg3Mat_apply,
    D.twoBallMat_eq_adjMat_add_twoStepGapMat hfree i j,
    D.twoBallMat_eq_adjMat_add_twoStepGapMat hfree j i]
  ring

/-- `M(1, 1/2) = PB(2)` identically on every oriented digraph. -/
lemma pencilMat2D_one_half_eq_pb2 {n : ℕ} (D : OrientedDigraph n) :
    D.pencilMat2D 1 (1 / 2) = pbkMat 2 D := by
  ext i j
  rw [pencilMat2D_apply]
  have hH : D.twoBallMat j i = kBallMat 2 D j i := rfl
  simp only [pbkMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, hH]
  ring

/-- `M(1, -1/2) = 2 A - H_2` (`OAI(2)` matrix) identically on every oriented digraph. -/
lemma pencilMat2D_one_neg_half_eq_oai2 {n : ℕ} (D : OrientedDigraph n) :
    D.pencilMat2D 1 (-1 / 2) = (2 : ℝ) • D.adjMat - D.twoBallMat := by
  ext i j
  rw [pencilMat2D_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **`HR-T1(5)` (Exact Midpoint Schur Identities):**
    At any bilateral equalizer `M(c, 0) x = δ 1`, `M(c, 0)ᵀ y = δ 1` (`c ≠ 0`),
    setting `w = (x + y) / 2` and `d = (x - y) / 2` gives:
    `E w + c U d = δ 1`, `E d + c U w = 0`, `yᵀ U x = (2 / c) dᵀ E d`, and `wᵀ E w + dᵀ E d = δ`. -/
theorem hr_t1_midpoint_schur {n : ℕ} (D : OrientedDigraph n) (c δ : ℝ) (hc : c ≠ 0)
    (x y : Fin n → ℝ) (hx_sum : ∑ i, x i = 1) (hy_sum : ∑ i, y i = 1)
    (hx : (D.eLambdaMat c).mulVec x = fun _ => δ)
    (hy : (D.eLambdaMat c).transpose.mulVec y = fun _ => δ) :
  let E := D.symCoreMat
  let U := D.adjMat - D.adjMat.transpose
    let w : Fin n → ℝ := fun i => (x i + y i) / 2
    let d : Fin n → ℝ := fun i => (x i - y i) / 2
    (∀ i, (E.mulVec w) i + c * (U.mulVec d) i = δ) ∧
    (∀ i, (E.mulVec d) i + c * (U.mulVec w) i = 0) ∧
    dotProduct y (U.mulVec x) = (2 / c) * dotProduct d (E.mulVec d) ∧
    dotProduct w (E.mulVec w) + dotProduct d (E.mulVec d) = δ := by
  intro E U w d
  have hE_sym : E.transpose = E := by
    ext i j; simp only [E, OrientedDigraph.symCoreMat, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hU_skew : U.transpose = -U := by
    ext i j; simp [U, Matrix.transpose_apply]
  have hx_i : ∀ i, (E.mulVec x) i + c * (U.mulVec x) i = δ := fun i => by
    have h := congrFun hx i
    simpa [OrientedDigraph.eLambdaMat, E, U, Matrix.add_mulVec, Matrix.smul_mulVec] using h
  have hy_i : ∀ i, (E.mulVec y) i - c * (U.mulVec y) i = δ := fun i => by
    have h := congrFun hy i
    have ht : (D.eLambdaMat c).transpose = E - c • U := by
      rw [OrientedDigraph.eLambdaMat, Matrix.transpose_add, Matrix.transpose_smul, hE_sym, hU_skew,
        smul_neg, sub_eq_add_neg]
    rw [ht] at h
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using h
  have hEw : ∀ i, (E.mulVec w) i = ((E.mulVec x) i + (E.mulVec y) i) / 2 := fun i => by
    simp only [Matrix.mulVec, dotProduct, w]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hEd : ∀ i, (E.mulVec d) i = ((E.mulVec x) i - (E.mulVec y) i) / 2 := fun i => by
    simp only [Matrix.mulVec, dotProduct, d]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hUw : ∀ i, (U.mulVec w) i = ((U.mulVec x) i + (U.mulVec y) i) / 2 := fun i => by
    simp only [Matrix.mulVec, dotProduct, w]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hUd : ∀ i, (U.mulVec d) i = ((U.mulVec x) i - (U.mulVec y) i) / 2 := fun i => by
    simp only [Matrix.mulVec, dotProduct, d]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have heq1 : ∀ i, (E.mulVec w) i + c * (U.mulVec d) i = δ := fun i => by
    rw [hEw, hUd]; linarith [hx_i i, hy_i i]
  have heq2 : ∀ i, (E.mulVec d) i + c * (U.mulVec w) i = 0 := fun i => by
    rw [hEd, hUw]; linarith [hx_i i, hy_i i]
  have hskew_quad : ∀ v : Fin n → ℝ, dotProduct v (U.mulVec v) = 0 := fun v => by
    have h1 : dotProduct v (U.mulVec v) = -dotProduct v (U.mulVec v) := by
      conv_lhs =>
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hU_skew,
          Matrix.neg_mulVec, neg_dotProduct]
      exact congrArg Neg.neg (dotProduct_comm _ _)
    linarith
  have hskew_anti : ∀ a b : Fin n → ℝ, dotProduct a (U.mulVec b) = -dotProduct b (U.mulVec a) :=
    fun a b => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hU_skew,
        Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hdEd : dotProduct d (E.mulVec d) = -c * dotProduct d (U.mulVec w) := by
    have h0 : dotProduct d (E.mulVec d + c • U.mulVec w) = 0 := by
      simp only [dotProduct]; exact Finset.sum_eq_zero fun i _ => by simp [heq2 i]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h0; linarith
  have hdw : dotProduct d (U.mulVec w) = -(1 / 2 : ℝ) * dotProduct y (U.mulVec x) := by
    have hsplit : dotProduct d (U.mulVec w) =
        (dotProduct x (U.mulVec x) + dotProduct x (U.mulVec y) -
          dotProduct y (U.mulVec x) - dotProduct y (U.mulVec y)) / 4 := by
      have hw' : w = (1 / 2 : ℝ) • (x + y) := by ext i; simp [w]; ring
      have hd' : d = (1 / 2 : ℝ) • (x - y) := by ext i; simp [d]; ring
      rw [hd', hw', Matrix.mulVec_smul, Matrix.mulVec_add, smul_dotProduct, dotProduct_smul,
        sub_dotProduct, dotProduct_add, dotProduct_add]
      ring
    rw [hsplit, hskew_quad x, hskew_quad y, hskew_anti x y]; ring
  have hw_sum : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, hx_sum, hy_sum]; norm_num
  have hwEw : dotProduct w (E.mulVec w) + c * dotProduct w (U.mulVec d) = δ := by
    have h1 : dotProduct w (E.mulVec w + c • U.mulVec d) = δ := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq1, ← Finset.sum_mul,
        hw_sum, one_mul]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1; exact h1
  refine ⟨heq1, heq2, ?_, ?_⟩
  · rw [hdEd, hdw]; field_simp [hc]
  · rw [hskew_anti w d] at hwEw; linarith [hwEw, hdEd]

/-- **`HR-T1(4)` (Unconditional Large-`c` Limit Theorem via `WeightedEQC2`):**
    If `WeightedEQC2 m` holds, then for every `QFree(m)` digraph `D` and every `ε > 0`,
    there exists `c0` such that `∀ c ≥ c0, ∀ x ∈ Δ_n, ∃ i, ((E + c U) x)_i ≤ ε`. -/
theorem hr_t1_large_c_eqc2_bound {m : ℕ} (hEQC : WeightedEQC2 m)
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c0 : ℝ, ∀ c : ℝ, c0 ≤ c →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, ((D.eLambdaMat c).mulVec x) i ≤ ε := by
  have _ := hn
  let E := D.symCoreMat
  let U := D.adjMat - D.adjMat.transpose
  have hU_skew : U.transpose = -U := by ext i j; simp [U, Matrix.transpose_apply]
  let Δ : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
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
  by_contra hno; push Not at hno
  choose cs hcs xs hxs_nn hxs_sum hxs_gt using fun k : ℕ => hno (k + 1 : ℝ)
  have hmem : ∀ k : ℕ, xs k ∈ Δ := fun k => ⟨hxs_nn k, hxs_sum k⟩
  obtain ⟨x, ⟨hx_nn, hx_sum⟩, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.tendsto_subseq hmem
  have hE_lim : ∀ i : Fin n, Filter.Tendsto (fun k => (E.mulVec (xs (φ k))) i)
      Filter.atTop (nhds ((E.mulVec x) i)) := fun i =>
    tendsto_finsetSum Finset.univ fun j _ => ((tendsto_pi_nhds.mp hφ_lim) j).const_mul (E i j)
  have hU_lim : ∀ i : Fin n, Filter.Tendsto (fun k => (U.mulVec (xs (φ k))) i)
      Filter.atTop (nhds ((U.mulVec x) i)) := fun i =>
    tendsto_finsetSum Finset.univ fun j _ => ((tendsto_pi_nhds.mp hφ_lim) j).const_mul (U i j)
  have hUx_nn : ∀ i : Fin n, 0 ≤ (U.mulVec x) i := fun i => by
    have hdiv_lim : Filter.Tendsto (fun k => ((E.mulVec (xs (φ k))) i) / cs (φ k) +
        (U.mulVec (xs (φ k))) i) Filter.atTop (nhds ((U.mulVec x) i)) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (cs (φ k))⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
        have hnat : Filter.Tendsto (fun k : ℕ => cs (φ k)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_mono (fun k => hcs (φ k))
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        exact tendsto_inv_atTop_zero.comp hnat
      have h2 : Filter.Tendsto (fun k => (E.mulVec (xs (φ k))) i / cs (φ k))
          Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (hE_lim i).mul h1
      simpa using h2.add (hU_lim i)
    refine ge_of_tendsto hdiv_lim (Filter.Eventually.of_forall fun k => ?_)
    have hgt := hxs_gt (φ k) i
    simp only [OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hgt
    have hpos : (0 : ℝ) < cs (φ k) := lt_of_lt_of_le (by positivity) (hcs (φ k))
    have hgt' : ε / cs (φ k) ≤ (E.mulVec (xs (φ k))) i / cs (φ k) +
        (U.mulVec (xs (φ k))) i := by
      rw [div_le_iff₀ hpos]
      have : ((E.mulVec (xs (φ k))) i / cs (φ k) + (U.mulVec (xs (φ k))) i) *
          cs (φ k) = (E.mulVec (xs (φ k))) i + cs (φ k) * (U.mulVec (xs (φ k))) i := by
        field_simp [ne_of_gt hpos]
      rw [this]; linarith
    exact le_trans (div_nonneg (le_of_lt hε) (le_of_lt hpos)) hgt'
  -- Complementary slackness: `xᵀ U x = 0` ⇒ `(U x)_i = 0` for all `i ∈ supp(x)`!
  have hxUx0 : dotProduct x (U.mulVec x) = 0 := by
    have h1 : dotProduct x (U.mulVec x) = -dotProduct x (U.mulVec x) := by
      conv_lhs =>
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hU_skew,
          Matrix.neg_mulVec, neg_dotProduct]
      exact congrArg Neg.neg (dotProduct_comm _ _)
    linarith
  have hUx_zero : ∀ i : Fin n, 0 < x i → (U.mulVec x) i = 0 := fun i hi => by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hx_nn j) (hUx_nn j)).mp hxUx0
      i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hi)
  -- Restrict to `S = supp(x)` and apply `WeightedEQC2` to `D[S]`!
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∀ i, x i = 0 := fun i => le_antisymm (by
      have hi : i ∉ S := by simp [h]
      simpa [S] using hi) (hx_nn i)
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hz i]
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let emb : Fin S.card → Fin n := fun k => (eS k).val
  let DS : OrientedDigraph S.card :=
    { adj := fun a b => D.adj (emb a) (emb b)
      irrefl := fun a => D.irrefl (emb a)
      antisymm := fun a b h => D.antisymm (emb a) (emb b) h }
  have hwalk : ∀ (t : ℕ) (a b : Fin S.card), DS.hasWalk t a b → D.hasWalk t (emb a) (emb b) := by
    intro t; induction t with
    | zero => intro a b h; subst h; rfl
    | succ t ih => intro a b ⟨w, haw, hwb⟩; exact ⟨emb w, haw, ih w b hwb⟩
  have hDS_free : ¬DS.hasDirectedCycleLe m := fun ⟨t, h1, h2, a, ha⟩ =>
    hfree ⟨t, h1, h2, emb a, hwalk t a a ha⟩
  have hx_zero : ∀ j : Fin n, j ∉ S → x j = 0 := fun j hj =>
    le_antisymm (by simpa [S] using hj) (hx_nn j)
  have hsum_emb : ∀ f : Fin n → ℝ, (∀ j, j ∉ S → f j = 0) →
      ∑ k : Fin S.card, f (emb k) = ∑ j : Fin n, f j := fun f hf => by
    calc _ = ∑ u : S, f u.val := Equiv.sum_comp eS (fun u : S => f u.val)
      _ = ∑ j ∈ S, f j := Finset.sum_coe_sort S f
      _ = ∑ j : Fin n, f j := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hf j hj
  have hsum_emb2 : ∀ f : Fin n → Fin n → ℝ, (∀ i j, i ∉ S ∨ j ∉ S → f i j = 0) →
      ∑ a : Fin S.card, ∑ b : Fin S.card, f (emb a) (emb b) = ∑ i : Fin n, ∑ j : Fin n, f i j :=
    fun f hf => by
      calc _ = ∑ a : Fin S.card, ∑ j : Fin n, f (emb a) j :=
              Finset.sum_congr rfl fun a _ => hsum_emb _ fun j hj => hf _ _ (Or.inr hj)
        _ = ∑ j : Fin n, ∑ a : Fin S.card, f (emb a) j := Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i : Fin n, f i j :=
              Finset.sum_congr rfl fun j _ => hsum_emb _ fun i hi => hf _ _ (Or.inl hi)
        _ = ∑ i : Fin n, ∑ j : Fin n, f i j := Finset.sum_comm
  let xS : Fin S.card → ℝ := fun k => x (emb k)
  have hxS_sum : ∑ k, xS k = 1 := (hsum_emb x hx_zero).trans hx_sum
  have hxS_eul : ∀ a : Fin S.card, ∑ b : Fin S.card, DS.adjMat a b * xS b =
      ∑ b : Fin S.card, DS.adjMat b a * xS b := fun a => by
    have h0 := hUx_zero (emb a) (Finset.mem_filter.mp (eS a).property).2
    have hL : ∑ b : Fin S.card, DS.adjMat a b * xS b = ∑ j : Fin n, D.adjMat (emb a) j * x j :=
      hsum_emb (fun j => D.adjMat (emb a) j * x j) fun j hj => by simp [hx_zero j hj]
    have hR : ∑ b : Fin S.card, DS.adjMat b a * xS b = ∑ j : Fin n, D.adjMat j (emb a) * x j :=
      hsum_emb (fun j => D.adjMat j (emb a) * x j) fun j hj => by simp [hx_zero j hj]
    rw [hL, hR]
    simp only [U, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
      sub_mul, Finset.sum_sub_distrib] at h0
    linarith
  have heqc := hEQC S.card DS hDS_free xS (fun a => hx_nn (emb a)) hxS_sum hxS_eul
  have hH_le : ∑ a : Fin S.card, ∑ b : Fin S.card, xS a * DS.twoBallMat a b * xS b ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j := by
    calc _ ≤ ∑ a : Fin S.card, ∑ b : Fin S.card, x (emb a) * D.twoBallMat (emb a) (emb b) * x (emb b) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              have hle : DS.twoBallMat a b ≤ D.twoBallMat (emb a) (emb b) := by
                simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
                by_cases h : DS.cumBall 2 a b = true
                · obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff 2 a b).mp h
                  rw [ite_eq_left h, ite_eq_left ((D.cumBall_eq_true_iff 2 _ _).mpr ⟨t, h1, h2, hwalk t a b hw⟩)]
                · rw [ite_eq_right h]; split_ifs <;> norm_num
              have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (hx_nn (emb b))) (hx_nn (emb a))
              dsimp only [xS]; linarith
      _ = ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j :=
            hsum_emb2 (fun i j => x i * D.twoBallMat i j * x j) fun i j h => by
              rcases h with hi | hj <;> simp [hx_zero _ (by assumption)]
  have hA_eq : ∑ a : Fin S.card, ∑ b : Fin S.card, xS a * DS.adjMat a b * xS b =
      ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j :=
    hsum_emb2 (fun i j => x i * D.adjMat i j * x j) fun i j h => by
      rcases h with hi | hj <;> simp [hx_zero _ (by assumption)]
  have hxEx_le : dotProduct x (E.mulVec x) ≤ 0 := by
    have hquad : dotProduct x (E.mulVec x) =
        2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) -
          ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j := by
      have hswA : ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat j i * x j =
          ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have hswH : ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat j i * x j =
          ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have hpt : ∀ i j : Fin n, x i * E i j * x j =
          x i * D.adjMat i j * x j + x i * D.adjMat j i * x j -
          (1 / 2 : ℝ) * (x i * D.twoBallMat i j * x j) -
          (1 / 2 : ℝ) * (x i * D.twoBallMat j i * x j) := fun i j => by
        simp only [E, OrientedDigraph.symCoreMat, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; ring
      have hdot : dotProduct x (E.mulVec x) = ∑ i : Fin n, ∑ j : Fin n, x i * E i j * x j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdot]; simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hswA, hswH]
    linarith [hquad, heqc, hA_eq, hH_le]
  -- On the other hand, `xᵀ E x_{φ k} ≥ ε` for all `k`!
  have hxE_ge : ∀ k : ℕ, ε ≤ dotProduct x (E.mulVec (xs (φ k))) := fun k => by
    have hgt : ε ≤ dotProduct x ((D.eLambdaMat (cs (φ k))).mulVec (xs (φ k))) := by
      calc ε = ∑ i : Fin n, x i * ε := by rw [← Finset.sum_mul, hx_sum, one_mul]
        _ ≤ ∑ i : Fin n, x i * ((D.eLambdaMat (cs (φ k))).mulVec (xs (φ k))) i :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hxs_gt (φ k) i)) (hx_nn i)
    rw [OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hgt
    have hxU_le : dotProduct x (U.mulVec (xs (φ k))) ≤ 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hU_skew, Matrix.neg_mulVec,
        neg_dotProduct, dotProduct_comm]
      have hnn : 0 ≤ dotProduct (xs (φ k)) (U.mulVec x) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hxs_nn (φ k) i) (hUx_nn i)
      linarith
    have hpos : (0 : ℝ) < cs (φ k) := lt_of_lt_of_le (by positivity) (hcs (φ k))
    nlinarith
  have hxE_lim : Filter.Tendsto (fun k => dotProduct x (E.mulVec (xs (φ k))))
      Filter.atTop (nhds (dotProduct x (E.mulVec x))) :=
    tendsto_finsetSum Finset.univ fun i _ => (hE_lim i).const_mul (x i)
  have hxEx_ge : ε ≤ dotProduct x (E.mulVec x) :=
    ge_of_tendsto hxE_lim (Filter.Eventually.of_forall hxE_ge)
  linarith

/-! ### Part 2 — `HR-T2`: Unified Double-Dominating `C_DD` Fisher Master Theorem -/

/-- Double-dominating arc predicate: `O(k) ⊆ O(i)` and `I(i) ⊆ I(k)`. -/
def IsDoubleDomArc {n : ℕ} (D : OrientedDigraph n) (i k : Fin n) : Prop :=
  D.outNbrs k ⊆ D.outNbrs i ∧ D.inNbrs i ⊆ D.inNbrs k

/-- Class `C_DD`: every non-3-cycle arc `(i, k) ∈ A_dom` is double-dominating. -/
def IsDoubleDomClass {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ i k : Fin n, (D.adj i k = true ∧ ¬∃ j : Fin n, D.adj k j = true ∧ D.adj j i = true) →
    IsDoubleDomArc D i k

/-- Local Hahn–Banach skew minimax lemma (`∃ p ∈ Δ_n, (Aᵀ - A) p ≤ 0`). -/
private lemma exists_fisher_skew_dual {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ k : Fin n, ((D.adjMat.transpose - D.adjMat).mulVec p) k ≤ 0 := by
  let U : Matrix (Fin n) (Fin n) ℝ := D.adjMat - D.adjMat.transpose
  have hskew : U.transpose = -U := by ext i j; simp [U, Matrix.transpose_apply]
  let Δ : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  let K : Set (Fin n → ℝ) := {u | ∃ p ∈ Δ, ∀ j, ∑ i, p i * U i j ≤ u j}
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
    have hL : Filter.Tendsto (fun m => ∑ i : Fin n, ps (φ m) i * U i j) Filter.atTop
        (nhds (∑ i : Fin n, p i * U i j)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (U i j)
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
    have hp0_mem : (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) ∈ Δ :=
      ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have hsingle : ∀ j : Fin n, ∑ i : Fin n, (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i * U i j =
        U ⟨0, hn⟩ j := fun j => by
      rw [Finset.sum_eq_single_of_mem ⟨0, hn⟩ (Finset.mem_univ _)]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    have hr_nn : ∀ j : Fin n, 0 ≤ r j := fun j => by
      by_contra hneg; push Not at hneg
      let s : ℝ := max 0 ((f (fun k => U ⟨0, hn⟩ k) - c) / (-r j)) + 1
      have hs_nn : 0 ≤ s := by dsimp [s]; positivity
      have hu_mem : (fun k => U ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) ∈ K :=
        ⟨Pi.single ⟨0, hn⟩ 1, hp0_mem, fun k => by
          rw [hsingle k]
          have hpk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          linarith [mul_nonneg hs_nn hpk]⟩
      have hgt := hsep_K _ hu_mem
      have hf_add : f (fun k => U ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          f (fun k => U ⟨0, hn⟩ k) + s * r j := by
        rw [hf_eq, hf_eq]
        have h1 : r j = ∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k := by
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        calc ∑ k : Fin n, (U ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) * r k
            = (∑ k : Fin n, U ⟨0, hn⟩ k * r k) +
              s * (∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [← h1]
      rw [hf_add] at hgt
      have hsm : (f (fun k => U ⟨0, hn⟩ k) - c) / (-r j) < s := by
        dsimp [s]; linarith [le_max_right 0 ((f (fun k => U ⟨0, hn⟩ k) - c) / (-r j))]
      have hmul := mul_lt_mul_of_pos_right hsm (by linarith : 0 < -r j)
      rw [div_mul_cancel₀ _ (by linarith : -r j ≠ 0)] at hmul
      linarith
    have hr_pos : 0 < ∑ j : Fin n, r j := by
      by_contra hle; push Not at hle
      have hr0 : ∀ j, r j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hr_nn k).mp
          (le_antisymm hle (Finset.sum_nonneg fun k _ => hr_nn k)) j (Finset.mem_univ j)
      have hgt := hsep_K (fun k => U ⟨0, hn⟩ k) ⟨Pi.single ⟨0, hn⟩ 1, hp0_mem, fun k => by rw [hsingle k]⟩
      rw [hf_eq] at hgt; simp [hr0] at hgt; linarith
    let q : Fin n → ℝ := fun j => r j / ∑ k, r k
    have hq_mem : q ∈ Δ := ⟨fun j => div_nonneg (hr_nn j) (le_of_lt hr_pos),
      by simp [q, ← Finset.sum_div, ne_of_gt hr_pos]⟩
    have hgt := hsep_K (fun j => ∑ i, q i * U i j) ⟨q, hq_mem, fun _ => le_rfl⟩
    rw [hf_eq] at hgt
    have hquad0 : ∑ j, (∑ i, q i * U i j) * r j = 0 := by
      have hskew_q : ∑ j, (∑ i, q i * U i j) * q j = 0 := by
        have hswap : ∑ j, (∑ i, q i * U i j) * q j = ∑ i, ∑ j, q i * U i j * q j := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        have hneg : ∑ i, ∑ j, q i * U i j * q j = -∑ i, ∑ j, q i * U i j * q j := by
          rw [← Finset.sum_neg_distrib]; simp_rw [← Finset.sum_neg_distrib]
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            have := congrFun (congrFun hskew i) j
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at this; rw [this]; ring
        linarith
      have hsc : ∑ j, (∑ i, q i * U i j) * r j = (∑ k, r k) * ∑ j, (∑ i, q i * U i j) * q j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [q]; field_simp [ne_of_gt hr_pos]
      rw [hsc, hskew_q, mul_zero]
    linarith
  obtain ⟨p, ⟨hp_nn, hp_sum⟩, hp_le⟩ := h0_mem
  refine ⟨p, hp_nn, hp_sum, fun k => ?_⟩
  have h1 : ((D.adjMat.transpose - D.adjMat).mulVec p) k = ∑ i, p i * U i k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, U]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]; exact hp_le k

/-- **`HR-T2` (Unified Double-Dominating `C_DD` Fisher Master Theorem — 8-Line Proof!):**
    On every `D ∈ C_DD` (strictly containing ALL tournaments, ALL `A_dom`-free / diam-2 graphs,
    and genuine strongly connected gap graphs!), Fisher's optimal skew dual `p* ∈ Δ_n` satisfies:
    1. `A_domᵀ p* = 0`;
    2. `A_dom p* ≤ (A - Aᵀ) p*`;
    3. `M(c, s)ᵀ p* ≤ 0` simultaneously across the ENTIRE strip `s ∈ [-1/2, 1/2], c + s ≥ 1/2`
       (closing `OAI(2)`, `Sullivan-1`, `PB(2)`, `E_{1/2}`, `M(1)`, `M_avg^(3)`, all `c ≥ 1/2`!). -/
theorem cdd_fisher_strip_master_theorem {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hcdd : IsDoubleDomClass D) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ k, ((D.adjMat.transpose - D.adjMat).mulVec p) k ≤ 0) ∧
      (∀ k, ((domAdjMat D).transpose.mulVec p) k = 0) ∧
      (∀ k, ((domAdjMat D).mulVec p) k ≤ ((D.adjMat - D.adjMat.transpose).mulVec p) k) ∧
      (∀ c s : ℝ, -(1 / 2 : ℝ) ≤ s → s ≤ 1 / 2 → 1 / 2 ≤ c + s →
        (∀ k, ((D.pencilMat2D c s).transpose.mulVec p) k ≤ 0) ∧
        (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
          ∃ i : Fin n, ((D.pencilMat2D c s).mulVec x) i ≤ 0)) := by
  obtain ⟨p, hp_nn, hp_sum, hp_U⟩ := exists_fisher_skew_dual hn D
  have hld_eval : ∀ v : Fin n,
      ((D.adjMat.transpose - D.adjMat).mulVec p) v =
        (∑ j ∈ D.inNbrs v, p j) - (∑ j ∈ D.outNbrs v, p j) := fun v => by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
      OrientedDigraph.adjMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.sum_filter]
    exact congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)
      (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)
  have hquad0 : ∑ v : Fin n, p v * ((D.adjMat.transpose - D.adjMat).mulVec p) v = 0 := by
    have h1 : dotProduct p ((D.adjMat.transpose - D.adjMat).mulVec p) =
        -dotProduct p ((D.adjMat.transpose - D.adjMat).mulVec p) := by
      conv_lhs =>
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_sub,
          Matrix.transpose_transpose,
          show D.adjMat - D.adjMat.transpose = -(D.adjMat.transpose - D.adjMat) by abel,
          Matrix.neg_mulVec, neg_dotProduct]
      exact congrArg Neg.neg (dotProduct_comm _ _)
    dsimp [dotProduct] at h1; linarith
  have hsupp_eq : ∀ i : Fin n, 0 < p i →
      ∑ j ∈ D.inNbrs i, p j = ∑ j ∈ D.outNbrs i, p j := fun i hi => by
    have hz := (Finset.sum_eq_zero_iff_of_nonpos
      fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp_nn v) (hp_U v)).mp hquad0 i (Finset.mem_univ i)
    have h0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hi)
    rw [hld_eval] at h0; linarith
  -- (1) `A_domᵀ p = 0`.
  have hdomT : ∀ k : Fin n, ((domAdjMat D).transpose.mulVec p) k = 0 := fun k => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, domAdjMat, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hdom
    · suffices p i = 0 by simp [this]
      by_contra hnz
      have hi_pos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hnz)
      obtain ⟨hOsub, hIsub⟩ := hcdd i k hdom
      have hik : D.adj i k = true := hdom.1
      have hk_not_Ok : k ∉ D.outNbrs k := by simp [OrientedDigraph.outNbrs, D.irrefl]
      have hi_not_Ii : i ∉ D.inNbrs i := by simp [OrientedDigraph.inNbrs, D.irrefl]
      have hO_le : ∑ j ∈ D.outNbrs k, p j ≤ (∑ j ∈ D.outNbrs i, p j) - p k := by
        have hsub : D.outNbrs k ⊆ (D.outNbrs i).erase k := fun j hj =>
          Finset.mem_erase.mpr ⟨fun heq => hk_not_Ok (heq ▸ hj), hOsub hj⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hp_nn j
        have hadd := Finset.add_sum_erase (D.outNbrs i) p
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik⟩)
        linarith
      have hI_ge : (∑ j ∈ D.inNbrs i, p j) + p i ≤ ∑ j ∈ D.inNbrs k, p j := by
        have hsub : insert i (D.inNbrs i) ⊆ D.inNbrs k := fun j hj =>
          (Finset.mem_insert.mp hj).elim (fun h => h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)
            (fun h => hIsub h)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hp_nn j
        rw [Finset.sum_insert hi_not_Ii] at hle; linarith
      have hlk := hp_U k; rw [hld_eval] at hlk
      linarith [hsupp_eq i hi_pos, hO_le, hI_ge, hlk, hi_pos, hp_nn k]
    · ring
  -- (2) `A_dom p ≤ U p`.
  have hdom_le : ∀ k : Fin n, ((domAdjMat D).mulVec p) k ≤ ((D.adjMat - D.adjMat.transpose).mulVec p) k := by
    intro k
    let Sk : Finset (Fin n) := Finset.univ.filter fun i =>
      0 < p i ∧ D.adj k i = true ∧ ¬∃ j : Fin n, D.adj i j = true ∧ D.adj j k = true
    have hdom_eq : ((domAdjMat D).mulVec p) k = ∑ i ∈ Sk, p i := by
      simp only [Matrix.mulVec, dotProduct, domAdjMat, Matrix.of_apply, Sk, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < p i
      · simp [hi]
      · have : p i = 0 := le_antisymm (not_lt.mp hi) (hp_nn i); simp [this]
    have hU_eq : ((D.adjMat - D.adjMat.transpose).mulVec p) k =
        (∑ j ∈ D.outNbrs k, p j) - (∑ j ∈ D.inNbrs k, p j) := by
      have h := hld_eval k
      simp only [Matrix.sub_mulVec, Pi.sub_apply] at h ⊢; linarith
    rw [hdom_eq, hU_eq]
    by_cases hSk_e : Sk = ∅
    · rw [hSk_e, Finset.sum_empty]
      have h := hp_U k; rw [hld_eval] at h; linarith
    · have hSk_ne : Sk.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSk_e
      have hSk_pos : 0 < ∑ i ∈ Sk, p i := Finset.sum_pos (fun i hi => (Finset.mem_filter.mp hi).2.1) hSk_ne
      have hSk_sub : Sk ⊆ D.outNbrs k := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2.1⟩
      have havg : ∀ i ∈ Sk,
          (∑ j ∈ D.inNbrs k, p j) + p k +
            ((∑ j ∈ Sk, if D.adj j i = true then p j else 0) -
             (∑ j ∈ Sk, if D.adj i j = true then p j else 0)) ≤
          ∑ j ∈ D.outNbrs k \ Sk, p j := by
        intro i hi
        obtain ⟨hi_pos, hki, hno3⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨hOsub, hIsub⟩ := hcdd k i ⟨hki, hno3⟩
        have hI_disj : Disjoint (insert k (D.inNbrs k)) (Sk.filter fun j => D.adj j i = true) :=
          Finset.disjoint_left.mpr fun j hj1 hj2 => by
            have hjSk := (Finset.mem_filter.mp hj2).1
            have hkj := (Finset.mem_filter.mp (hSk_sub hjSk)).2
            rcases Finset.mem_insert.mp hj1 with rfl | hjI
            · rw [D.irrefl] at hkj; cases hkj
            · have hjk := (Finset.mem_filter.mp hjI).2
              rw [D.antisymm k j hkj] at hjk; cases hjk
        have hI_sub : insert k (D.inNbrs k) ∪ (Sk.filter fun j => D.adj j i = true) ⊆ D.inNbrs i :=
          fun j hj => by
            rcases Finset.mem_union.mp hj with h1 | h2
            · rcases Finset.mem_insert.mp h1 with rfl | hjI
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
              · exact hIsub hjI
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
        have hI_ge : (∑ j ∈ D.inNbrs k, p j) + p k +
            (∑ j ∈ Sk, if D.adj j i = true then p j else 0) ≤ ∑ j ∈ D.inNbrs i, p j := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun j _ _ => hp_nn j
          rw [Finset.sum_union hI_disj, Finset.sum_insert (by simp [OrientedDigraph.inNbrs, D.irrefl]),
            Finset.sum_filter] at h1
          linarith
        have hO_split : ∑ j ∈ D.outNbrs i, p j =
            (∑ j ∈ D.outNbrs i \ Sk, p j) + ∑ j ∈ D.outNbrs i ∩ Sk, p j := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
        have hO_le : ∑ j ∈ D.outNbrs i \ Sk, p j ≤ ∑ j ∈ D.outNbrs k \ Sk, p j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff hOsub le_rfl) fun j _ _ => hp_nn j
        have hO_inter : ∑ j ∈ D.outNbrs i ∩ Sk, p j = ∑ j ∈ Sk, if D.adj i j = true then p j else 0 := by
          rw [show D.outNbrs i ∩ Sk = Sk.filter (fun j => D.adj i j = true) by
            ext j; simp [OrientedDigraph.outNbrs, and_comm], Finset.sum_filter]
        linarith [hsupp_eq i hi_pos, hI_ge, hO_split, hO_le, hO_inter]
      have hskew_Sk : ∑ i ∈ Sk, p i * ((∑ j ∈ Sk, if D.adj j i = true then p j else 0) -
          (∑ j ∈ Sk, if D.adj i j = true then p j else 0)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        have hswap : ∑ i ∈ Sk, ∑ j ∈ Sk, p i * (if D.adj j i = true then p j else 0) =
            ∑ i ∈ Sk, ∑ j ∈ Sk, p i * (if D.adj i j = true then p j else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        linarith
      have hsum_ineq := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (havg i hi) (hp_nn i)
      simp_rw [mul_add, Finset.sum_add_distrib] at hsum_ineq
      rw [hskew_Sk, add_zero, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_ineq
      have hcancel : (∑ j ∈ D.inNbrs k, p j) + p k ≤ ∑ j ∈ D.outNbrs k \ Sk, p j := by
        rw [← mul_add] at hsum_ineq
        exact le_of_mul_le_mul_left hsum_ineq hSk_pos
      have hsplit_k : ∑ j ∈ D.outNbrs k, p j = (∑ j ∈ D.outNbrs k \ Sk, p j) + ∑ j ∈ Sk, p j := by
        rw [← Finset.sum_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hSk_sub]
      linarith [hcancel, hsplit_k, hp_nn k]
  -- (3) Exact matrix identity for `M(c, s)ᵀ` on `QFree(2)`.
  have hMT : ∀ (c s : ℝ) (i j : Fin n),
      (D.pencilMat2D c s).transpose i j =
        -c * (D.adjMat - D.adjMat.transpose) i j +
        (1 / 2 - s) * domAdjMat D i j +
        (1 / 2 + s) * (domAdjMat D).transpose i j -
        (1 / 2 + s) * strictN2Mat D i j -
        (1 / 2 - s) * (strictN2Mat D).transpose i j := by
    intro c s i j
    rw [Matrix.transpose_apply, pencilMat2D_apply]
    have hH : D.twoBallMat i j = D.adjMat i j + (D.adjMat j i - (domAdjMat D).transpose i j) + strictN2Mat D i j := by
      have hpb := (pb2_adom_decomposition_and_adomFree_closure D).1
      have h := congrFun (congrFun hpb j) i
      simp only [sull1Mat, Matrix.sub_apply, Matrix.transpose_apply, kBallMat,
        OrientedDigraph.twoBallMat, Matrix.of_apply, OrientedDigraph.adjMat] at h ⊢
      linarith
    have hHT : D.twoBallMat j i = D.adjMat j i + (D.adjMat i j - domAdjMat D i j) + (strictN2Mat D).transpose i j := by
      have hpb := (pb2_adom_decomposition_and_adomFree_closure D).1
      have h := congrFun (congrFun hpb i) j
      simp only [sull1Mat, Matrix.sub_apply, Matrix.transpose_apply, kBallMat,
        OrientedDigraph.twoBallMat, Matrix.of_apply, OrientedDigraph.adjMat] at h ⊢
      linarith
    simp only [Matrix.sub_apply, Matrix.transpose_apply] at hH hHT ⊢
    rw [hH, hHT]; ring
  refine ⟨p, hp_nn, hp_sum, hp_U, hdomT, hdom_le, fun c s hs1 hs2 hcs => ?_⟩
  have hdual : ∀ k, ((D.pencilMat2D c s).transpose.mulVec p) k ≤ 0 := fun k => by
    have heq : ((D.pencilMat2D c s).transpose.mulVec p) k =
        -c * ((D.adjMat - D.adjMat.transpose).mulVec p) k +
        (1 / 2 - s) * ((domAdjMat D).mulVec p) k +
        (1 / 2 + s) * ((domAdjMat D).transpose.mulVec p) k -
        (1 / 2 + s) * ((strictN2Mat D).mulVec p) k -
        (1 / 2 - s) * ((strictN2Mat D).transpose.mulVec p) k := by
      simp only [Matrix.mulVec, dotProduct, hMT c s k, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hN1 : 0 ≤ ((strictN2Mat D).mulVec p) k := by
      change 0 ≤ ∑ j : Fin n, strictN2Mat D k j * p j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by unfold strictN2Mat; simp only [Matrix.of_apply]; split_ifs <;> norm_num) (hp_nn j)
    have hN2 : 0 ≤ ((strictN2Mat D).transpose.mulVec p) k := by
      change 0 ≤ ∑ j : Fin n, strictN2Mat D j k * p j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by unfold strictN2Mat; simp only [Matrix.of_apply]; split_ifs <;> norm_num) (hp_nn j)
    have hUk : 0 ≤ ((D.adjMat - D.adjMat.transpose).mulVec p) k := by
      have h := hp_U k; simp only [Matrix.sub_mulVec, Pi.sub_apply] at h ⊢; linarith
    rw [heq, hdomT k]
    nlinarith [hdom_le k, hN1, hN2, hUk]
  refine ⟨hdual, fun x hx_nn hx_sum => ?_⟩
  by_contra hall; push Not at hall
  have hpos : 0 < dotProduct p ((D.pencilMat2D c s).mulVec x) := by
    have hex : ∃ i, 0 < p i := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hp_nn i)]
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp_nn i) (le_of_lt (hall i)))
      ⟨i0, Finset.mem_univ i0, mul_pos hi0 (hall i0)⟩
  have hle : dotProduct p ((D.pencilMat2D c s).mulVec x) ≤ 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hx_nn k) (hdual k)
  linarith

/-- **`HR-T2(4)` (3-Line Fisher-Free `PB(2)` Double-Domination Row Elimination):**
    For any double-dominating arc `u → v`, `P_2[v, j] ≤ P_2[u, j] - 2 δ_{j, v} - δ_{j, u}`
    entrywise across all `j`! -/
theorem pb2_double_dom_row_elim {n : ℕ} (D : OrientedDigraph n) (u v : Fin n)
    (huv : D.adj u v = true) (hdd : IsDoubleDomArc D u v) (j : Fin n) :
    pbkMat 2 D v j ≤ pbkMat 2 D u j -
      (if j = v then (2 : ℝ) else 0) - (if j = u then (1 : ℝ) else 0) := by
  have huv_ne : u ≠ v := fun h => by subst h; rw [D.irrefl] at huv; cases huv
  have hA : D.adjMat v j ≤ D.adjMat u j - (if j = v then 1 else 0) := by
    simp only [OrientedDigraph.adjMat, Matrix.of_apply]
    by_cases hjv : j = v
    · subst hjv; simp [D.irrefl, huv]
    · simp only [hjv, ↓reduceIte, sub_zero]
      by_cases hvj : D.adj v j = true
      · have huj : D.adj u j = true :=
          (Finset.mem_filter.mp (hdd.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩))).2
        simp [hvj, huj]
      · simp [hvj]; split_ifs <;> norm_num
  have hH : D.twoBallMat j u ≤ D.twoBallMat j v - (if j = u then 1 else 0) := by
    simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
    by_cases hju : j = u
    · subst hju
      have hf : D.cumBall 2 j j = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 j j).mp h
        exact D.not_hasDirectedCycleLe_two ⟨t, h1, h2, j, hw⟩
      have ht : D.cumBall 2 j v = true := (D.cumBall_two_eq_true_iff j v).mpr (Or.inl huv)
      simp [hf, ht]
    · simp only [hju, ↓reduceIte, sub_zero]
      by_cases h2u : D.cumBall 2 j u = true
      · have h2v : D.cumBall 2 j v = true := by
          rw [D.cumBall_two_eq_true_iff] at h2u ⊢
          rcases h2u with h1 | ⟨w, hjw, z, hzu, hzu'⟩
          · exact Or.inr ⟨u, h1, v, huv, rfl⟩
          · change z = u at hzu'; subst z
            have hwv : D.adj w v = true :=
              (Finset.mem_filter.mp (hdd.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu⟩))).2
            exact Or.inr ⟨w, hjw, v, hwv, rfl⟩
        simp [h2u, h2v]
      · simp [h2u]; split_ifs <;> norm_num
  have hpb : ∀ a, pbkMat 2 D a j = 2 * D.adjMat a j - D.twoBallMat j a := fun a => by
    simp [pbkMat, kBallMat, OrientedDigraph.twoBallMat]
  rw [hpb v, hpb u]
  by_cases hjv : j = v
  · subst hjv; simp only [↓reduceIte, huv_ne.symm] at hA hH ⊢; linarith
  · by_cases hju : j = u
    · subst hju; simp only [↓reduceIte, hjv] at hA hH ⊢; linarith
    · simp only [hjv, hju, ↓reduceIte] at hA hH ⊢; linarith

/-! ### Part 3 — `HR-T3`: Family Closures & Exact `lexSub` Closure for `M(c)` (`c ≥ 1/2`) -/

/-- Local Hahn–Banach Markov stationary distribution lemma (`∃ π ∈ Δ_n, π^T P = π^T`). -/
private lemma exists_stat_local {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_nn : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j, P i j = 1) :
    ∃ π : Fin n → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ ∀ j, ∑ i, π i * P i j = π j := by
  let Q : Matrix (Fin n) (Fin n) ℝ := P - 1
  have hQ_row : ∀ i, ∑ j, Q i j = 0 := fun i => by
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
    have hL : Filter.Tendsto (fun m => ∑ i, ps (φ m) i * Q i j) Filter.atTop (nhds (∑ i, p i * Q i j)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (Q i j)
    have hR : Filter.Tendsto (fun m => us (φ m) j) Filter.atTop (nhds (u j)) :=
      (tendsto_pi_nhds.mp hlim j).comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hps_le (φ m) j)
  have h0_mem : (0 : Fin n → ℝ) ∈ K := by
    by_contra hnotK
    obtain ⟨f, c, hsep_pt, hsep_K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnotK
    rw [map_zero] at hsep_pt
    let r : Fin n → ℝ := fun j => f (Pi.single j 1)
    have hf_eq : ∀ v : Fin n → ℝ, f v = ∑ j, v j * r j := fun v => by
      have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [r, smul_eq_mul]
    have hp_mem : ∀ i : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ Δ := fun i =>
      ⟨fun k => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have hsingle : ∀ i j, ∑ k, (Pi.single i (1 : ℝ) : Fin n → ℝ) k * Q k j = Q i j := fun i j => by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    have hr_nn : ∀ j : Fin n, 0 ≤ r j := fun j => by
      by_contra hneg; push Not at hneg
      let i0 : Fin n := ⟨0, hn⟩
      let s : ℝ := max 0 ((f (fun k => Q i0 k) - c) / (-r j)) + 1
      have hs_nn : 0 ≤ s := by dsimp [s]; positivity
      have hgt := hsep_K (fun k => Q i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k)
        ⟨Pi.single i0 1, hp_mem i0, fun k => by
          rw [hsingle i0 k]
          have hpk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          linarith [mul_nonneg hs_nn hpk]⟩
      have hf_add : f (fun k => Q i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          f (fun k => Q i0 k) + s * r j := by
        rw [hf_eq, hf_eq]
        have h1 : r j = ∑ k, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k := by
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        calc ∑ k, (Q i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) * r k
            = (∑ k, Q i0 k * r k) + s * (∑ k, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [← h1]
      rw [hf_add] at hgt
      have hsm : (f (fun k => Q i0 k) - c) / (-r j) < s := by
        dsimp [s]; linarith [le_max_right 0 ((f (fun k => Q i0 k) - c) / (-r j))]
      have hmul := mul_lt_mul_of_pos_right hsm (by linarith : 0 < -r j)
      rw [div_mul_cancel₀ _ (by linarith : -r j ≠ 0)] at hmul
      linarith
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ r ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hQr_pos : 0 < ∑ j, Q i0 j * r j := by
      have hgt := hsep_K (fun k => Q i0 k) ⟨Pi.single i0 1, hp_mem i0, fun k => by rw [hsingle]⟩
      rw [hf_eq] at hgt; linarith
    have hmax_le : ∑ j, Q i0 j * r j ≤ 0 := by
      have hP_le : ∑ j, P i0 j * r j ≤ r i0 :=
        calc ∑ j, P i0 j * r j ≤ ∑ j, P i0 j * r i0 :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ j)) (hP_nn i0 j)
          _ = (∑ j, P i0 j) * r i0 := (Finset.sum_mul _ _ _).symm
          _ = r i0 := by rw [hP_row i0, one_mul]
      have hQ_eq : ∑ j, Q i0 j * r j = (∑ j, P i0 j * r j) - r i0 := by
        simp only [Q, Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith
    linarith
  obtain ⟨π, ⟨hπ_nn, hπ_sum⟩, hπ_le⟩ := h0_mem
  have hsum0 : ∑ j, ∑ i, π i * Q i j = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hQ_row i, mul_zero]
  refine ⟨π, hπ_nn, hπ_sum, fun j => ?_⟩
  have hj := (Finset.sum_eq_zero_iff_of_nonpos fun k _ => hπ_le k).mp hsum0 j (Finset.mem_univ j)
  simp only [Q, Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
  linarith

/-- **`HR-T3(1)` (Weighted `v(M(c)) ≤ 0` for ALL `c ≥ 1/2` on ALL TT-Free Oriented Graphs!):**
    5-line proof via Markov stationarity + KL + weighted AM–GM! Allows arbitrary 3-cycles! -/
theorem ttFree_mC_nonpos {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (htt : D.IsTTFree)
    {c : ℝ} (hc : 1 / 2 ≤ c)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, ((D.eLambdaMat c).mulVec x) i ≤ 0 := by
  have _ := hn
  let S2 : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => D.cumBall 2 i j = true ∧ D.adj i j = false
  let S2r : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => D.cumBall 2 j i = true ∧ D.adj j i = false
  let d : Fin n → ℝ := fun i => ∑ j ∈ D.outNbrs i, x j
  let l : Fin n → ℝ := fun i => ∑ j ∈ D.inNbrs i, x j
  let s2 : Fin n → ℝ := fun i => ∑ j ∈ S2 i, x j
  let s2r : Fin n → ℝ := fun i => ∑ j ∈ S2r i, x j
  have hrow_eq : ∀ i : Fin n, ((D.eLambdaMat c).mulVec x) i =
      (c + 1 / 2) * d i - (c - 1 / 2) * l i - (1 / 2) * s2 i - (1 / 2) * s2r i := fun i => by
    have hsplit : ∀ a b : Fin n, D.twoBallMat a b = D.adjMat a b +
        (if D.cumBall 2 a b = true ∧ D.adj a b = false then 1 else 0) := fun a b => by
      simp only [OrientedDigraph.twoBallMat, OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases ha : D.adj a b = true
      · simp [ha, (D.cumBall_two_eq_true_iff a b).mpr (Or.inl ha)]
      · by_cases hb : D.cumBall 2 a b = true <;> simp [ha, hb]
    have hpt : ∀ j, D.eLambdaMat c i j =
        (c + 1 / 2) * D.adjMat i j - (c - 1 / 2) * D.adjMat j i -
        (1 / 2) * (if D.cumBall 2 i j = true ∧ D.adj i j = false then 1 else 0) -
        (1 / 2) * (if D.cumBall 2 j i = true ∧ D.adj j i = false then 1 else 0) := fun j => by
      rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply, hsplit i j, hsplit j i]; ring
    simp only [Matrix.mulVec, dotProduct, hpt, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, D.adjMat_mulVec_eq_sum_outNbrs, D.adjMat_transpose_mulVec_eq_sum_inNbrs]
    have hs1 : ∑ j, (if D.cumBall 2 i j = true ∧ D.adj i j = false then (1 : ℝ) else 0) * x j = s2 i := by
      simp only [s2, S2, Finset.sum_filter, ite_mul, one_mul, zero_mul]
    have hs2 : ∑ j, (if D.cumBall 2 j i = true ∧ D.adj j i = false then (1 : ℝ) else 0) * x j = s2r i := by
      simp only [s2r, S2r, Finset.sum_filter, ite_mul, one_mul, zero_mul]
    rw [hs1, hs2]
  by_cases hzero : ∃ i : Fin n, d i = 0
  · obtain ⟨i, hi⟩ := hzero
    refine ⟨i, ?_⟩
    rw [hrow_eq i, hi]
    have hl : 0 ≤ l i := Finset.sum_nonneg fun _ _ => hx_nn _
    have h1 : 0 ≤ s2 i := Finset.sum_nonneg fun _ _ => hx_nn _
    have h2 : 0 ≤ s2r i := Finset.sum_nonneg fun _ _ => hx_nn _
    nlinarith
  · push Not at hzero
    -- Restrict to `V+ = {i | 0 < x i}` so `l_j > 0` on `supp(π)` automatically!
    let Vp : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i
    have hVp_ne : Vp.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hz : ∀ i, x i = 0 := fun i => le_antisymm (by
        have hi : i ∉ Vp := by simp [h]
        simpa [Vp] using hi) (hx_nn i)
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hz i]
    have hd_pos : ∀ i : Fin n, 0 < d i := fun i =>
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => hx_nn _) (Ne.symm (hzero i))
    let eS : Fin Vp.card ≃ Vp := (Fintype.equivFinOfCardEq (by simp)).symm
    let emb : Fin Vp.card → Fin n := fun a => (eS a).val
    have hxb_pos : ∀ a : Fin Vp.card, 0 < x (emb a) := fun a => (Finset.mem_filter.mp (eS a).property).2
    have hxb_zero : ∀ j : Fin n, j ∉ Vp → x j = 0 := fun j hj =>
      le_antisymm (by simpa [Vp] using hj) (hx_nn j)
    have hd_emb : ∀ a : Fin Vp.card, ∑ b : Fin Vp.card, D.adjMat (emb a) (emb b) * x (emb b) = d (emb a) :=
      fun a => by
        dsimp only [d]; rw [← D.adjMat_mulVec_eq_sum_outNbrs x (emb a)]
        calc _ = ∑ u : Vp, D.adjMat (emb a) u.val * x u.val := Equiv.sum_comp eS _
          _ = ∑ j ∈ Vp, D.adjMat (emb a) j * x j := Finset.sum_coe_sort Vp (fun j => D.adjMat (emb a) j * x j)
          _ = ∑ j : Fin n, D.adjMat (emb a) j * x j :=
                Finset.sum_subset (Finset.subset_univ Vp) fun j _ hj => by simp [hxb_zero j hj]
    let P : Matrix (Fin Vp.card) (Fin Vp.card) ℝ :=
      Matrix.of fun a b => D.adjMat (emb a) (emb b) * x (emb b) / d (emb a)
    have hP_nn : ∀ a b, 0 ≤ P a b := fun a b =>
      div_nonneg (mul_nonneg (D.adjMat_nonneg _ _) (le_of_lt (hxb_pos b))) (le_of_lt (hd_pos _))
    have hP_row : ∀ a, ∑ b, P a b = 1 := fun a => by
      simp only [P, Matrix.of_apply, ← Finset.sum_div, hd_emb a, div_self (ne_of_gt (hd_pos _))]
    obtain ⟨π, hπ_nn, hπ_sum, hstat⟩ := exists_stat_local (Finset.card_pos.mpr hVp_ne) P hP_nn hP_row
    let supp : Finset (Fin Vp.card) := Finset.univ.filter fun a => 0 < π a
    have hsupp_ne : supp.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hz : ∀ a, π a = 0 := fun a => le_antisymm (by
        have ha : a ∉ supp := by simp [h]
        simpa [supp] using ha) (hπ_nn a)
      linarith [Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) => hz a]
    have hπ_zero : ∀ a, a ∉ supp → π a = 0 := fun a ha =>
      le_antisymm (by simpa [supp] using ha) (hπ_nn a)
    have hl_pos_supp : ∀ b ∈ supp, 0 < l (emb b) := fun b hb => by
      have hπb : 0 < π b := (Finset.mem_filter.mp hb).2
      have hex : ∃ a ∈ supp, D.adj (emb a) (emb b) = true := by
        by_contra hall; push Not at hall
        have h0 : ∑ a, π a * P a b = 0 := Finset.sum_eq_zero fun a _ => by
          by_cases ha : a ∈ supp
          · simp [P, OrientedDigraph.adjMat, hall a ha]
          · simp [hπ_zero a ha]
        linarith [hstat b]
      obtain ⟨a, _, hab⟩ := hex
      exact lt_of_lt_of_le (hxb_pos a) (Finset.single_le_sum (fun j _ => hx_nn j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩))
    have hπP_supp : ∀ a b, 0 < π a → 0 < P a b → b ∈ supp := fun a b ha hP =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hstat b]
        exact lt_of_lt_of_le (mul_pos ha hP) (Finset.single_le_sum
          (fun c _ => mul_nonneg (hπ_nn c) (hP_nn c b)) (Finset.mem_univ a))⟩
    -- TT-free monotonicity along every arc `i → j`: `d j ≤ s2 i` and `l i ≤ s2r j`!
    have hs2_ge : ∀ i j : Fin n, D.adj i j = true → d j ≤ s2 i := fun i j hij =>
      Finset.sum_le_sum_of_subset_of_nonneg (fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff i w).mpr (Or.inr ⟨j, hij, w, (Finset.mem_filter.mp hw).2, rfl⟩),
          htt i j w hij (Finset.mem_filter.mp hw).2⟩) fun _ _ _ => hx_nn _
    have hs2r_ge : ∀ i j : Fin n, D.adj i j = true → l i ≤ s2r j := fun i j hij =>
      Finset.sum_le_sum_of_subset_of_nonneg (fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff u j).mpr (Or.inr ⟨i, (Finset.mem_filter.mp hu).2, j, hij, rfl⟩),
          htt u i j (Finset.mem_filter.mp hu).2 hij⟩) fun _ _ _ => hx_nn _
    -- Stationarity telescoping helper.
    have htele : ∀ f : Fin Vp.card → ℝ,
        ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * (f b - f a) = 0 := fun f => by
      have h1 : ∀ a ∈ supp, ∑ b ∈ supp, P a b * f b = ∑ b, P a b * f b := fun a ha =>
        Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by
          have : P a b = 0 := le_antisymm (not_lt.mp fun hp => hb (hπP_supp a b (Finset.mem_filter.mp ha).2 hp)) (hP_nn a b)
          simp [this]
      have h2 : ∀ a ∈ supp, ∑ b ∈ supp, P a b = 1 := fun a ha => by
        rw [← hP_row a]
        exact Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
          le_antisymm (not_lt.mp fun hp => hb (hπP_supp a b (Finset.mem_filter.mp ha).2 hp)) (hP_nn a b)
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
      have hLHS : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * f b = ∑ a ∈ supp, π a * ∑ b, P a b * f b :=
        Finset.sum_congr rfl fun a ha => by rw [h1 a ha]
      have hMID : ∑ a ∈ supp, π a * ((∑ b ∈ supp, P a b) * f a) = ∑ a ∈ supp, π a * f a :=
        Finset.sum_congr rfl fun a ha => by rw [h2 a ha, one_mul]
      rw [hLHS, hMID]
      have hswap : ∑ a ∈ supp, π a * ∑ b, P a b * f b = ∑ b, π b * f b := by
        calc _ = ∑ a, π a * ∑ b, P a b * f b :=
                Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [hπ_zero a ha]
          _ = ∑ a, ∑ b, π a * P a b * f b := Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ b, (∑ a, π a * P a b) * f b := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ b, π b * f b := Finset.sum_congr rfl fun b _ => by rw [hstat b]
      have hright : ∑ a ∈ supp, π a * f a = ∑ b, π b * f b :=
        Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [hπ_zero a ha]
      linarith
    have hP_supp_sum : ∀ a ∈ supp, ∑ b ∈ supp, P a b = 1 := fun a ha => by
      rw [← hP_row a]
      exact Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
        le_antisymm (not_lt.mp fun hp => hb (hπP_supp a b (Finset.mem_filter.mp ha).2 hp)) (hP_nn a b)
    -- (I) `0 ≤ ∑_{a ∈ supp} π_a * log(l_a / d_a)` via `log t ≤ t - 1` on `π_b R_{ba} / (π_a P_{ab})`!
    have hI : 0 ≤ ∑ a ∈ supp, π a * Real.log (l (emb a) / d (emb a)) := by
      have hsum_R : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b *
          ((π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b))) / (π a * P a b) - 1) ≤ 0 := by
        have h1 : ∀ a ∈ supp, ∑ b ∈ supp, π a * P a b *
            ((π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b))) / (π a * P a b)) ≤
            ∑ b ∈ supp, π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b)) := fun a _ =>
          Finset.sum_le_sum fun b hb => by
            by_cases h0 : π a * P a b = 0
            · rw [h0, zero_mul]
              exact mul_nonneg (hπ_nn b) (div_nonneg (mul_nonneg (D.adjMat_nonneg _ _) (le_of_lt (hxb_pos a)))
                (le_of_lt (hl_pos_supp b hb)))
            · rw [mul_div_cancel₀ _ h0]
        calc _ = ∑ a ∈ supp, ∑ b ∈ supp, π a * P a b *
                  ((π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b))) / (π a * P a b) - 1) :=
                  Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = (∑ a ∈ supp, ∑ b ∈ supp, π a * P a b *
                  ((π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b))) / (π a * P a b))) -
                ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b := by
                  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ ≤ (∑ b ∈ supp, π b * (∑ a ∈ supp, D.adjMat (emb a) (emb b) * x (emb a)) / l (emb b)) - 1 := by
                  have hLHS := Finset.sum_le_sum h1
                  have hsw : ∑ a ∈ supp, ∑ b ∈ supp, π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b)) =
                      ∑ b ∈ supp, π b * (∑ a ∈ supp, D.adjMat (emb a) (emb b) * x (emb a)) / l (emb b) := by
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by
                      rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
                  have hsum_pi : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b = 1 := by
                    rw [Finset.sum_congr rfl fun a ha => by rw [hP_supp_sum a ha, mul_one]]
                    exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hπ_zero a ha).trans hπ_sum
                  linarith
          _ ≤ 0 := by
                  have hle1 : ∑ b ∈ supp, π b * (∑ a ∈ supp, D.adjMat (emb a) (emb b) * x (emb a)) / l (emb b) ≤
                      ∑ b ∈ supp, π b := Finset.sum_le_sum fun b hb => by
                    have hsum_le : ∑ a ∈ supp, D.adjMat (emb a) (emb b) * x (emb a) ≤ l (emb b) := by
                      dsimp only [l]; rw [← D.adjMat_transpose_mulVec_eq_sum_inNbrs x (emb b)]
                      calc _ ≤ ∑ a : Fin Vp.card, D.adjMat (emb a) (emb b) * x (emb a) :=
                              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
                                mul_nonneg (D.adjMat_nonneg _ _) (le_of_lt (hxb_pos a))
                        _ = ∑ u : Vp, D.adjMat u.val (emb b) * x u.val :=
                              Equiv.sum_comp eS (fun u : Vp => D.adjMat u.val (emb b) * x u.val)
                        _ = ∑ j ∈ Vp, D.adjMat j (emb b) * x j := Finset.sum_coe_sort Vp (fun j => D.adjMat j (emb b) * x j)
                        _ ≤ ∑ j : Fin n, D.adjMat j (emb b) * x j :=
                              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
                                mul_nonneg (D.adjMat_nonneg _ _) (hx_nn j)
                    have hlp := hl_pos_supp b hb
                    calc π b * (∑ a ∈ supp, D.adjMat (emb a) (emb b) * x (emb a)) / l (emb b)
                        ≤ π b * l (emb b) / l (emb b) :=
                            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (hπ_nn b)) (le_of_lt hlp)
                      _ = π b := mul_div_cancel_right₀ _ (ne_of_gt hlp)
                  have hsp : ∑ b ∈ supp, π b = 1 :=
                    (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => hπ_zero b hb).trans hπ_sum
                  linarith
      have hlog_le : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b *
          (Real.log (d (emb a)) - Real.log (l (emb b)) +
           (Real.log (π b) - Real.log (π a)) + (Real.log (x (emb a)) - Real.log (x (emb b)))) ≤ 0 := by
        refine le_trans (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun b hb => ?_) (hπ_nn a)) hsum_R
        by_cases hPpos : 0 < P a b
        · have hadj : D.adj (emb a) (emb b) = true := by
            by_contra hf; simp [P, OrientedDigraph.adjMat, hf] at hPpos
          have hπa := (Finset.mem_filter.mp ha).2
          have hπb := (Finset.mem_filter.mp hb).2
          have hxa := hxb_pos a; have hxb := hxb_pos b
          have hda := hd_pos (emb a); have hlb := hl_pos_supp b hb
          have hnum_pos : 0 < π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b)) := by
            simp only [OrientedDigraph.adjMat, Matrix.of_apply, ite_eq_left hadj, one_mul]
            exact mul_pos hπb (div_pos hxa hlb)
          have hden_pos : 0 < π a * P a b := mul_pos hπa hPpos
          have hlog_eq : Real.log ((π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b))) / (π a * P a b)) =
              Real.log (d (emb a)) - Real.log (l (emb b)) +
              (Real.log (π b) - Real.log (π a)) + (Real.log (x (emb a)) - Real.log (x (emb b))) := by
            have hrat : (π b * (D.adjMat (emb a) (emb b) * x (emb a) / l (emb b))) / (π a * P a b) =
                (d (emb a) / l (emb b)) * (π b / π a) * (x (emb a) / x (emb b)) := by
              simp only [P, Matrix.of_apply, OrientedDigraph.adjMat, ite_eq_left hadj, one_mul]
              field_simp [ne_of_gt hπa, ne_of_gt hxa, ne_of_gt hxb, ne_of_gt hda, ne_of_gt hlb]
            rw [hrat, Real.log_mul (ne_of_gt (mul_pos (div_pos hda hlb) (div_pos hπb hπa))) (ne_of_gt (div_pos hxa hxb)),
              Real.log_mul (ne_of_gt (div_pos hda hlb)) (ne_of_gt (div_pos hπb hπa)),
              Real.log_div (ne_of_gt hda) (ne_of_gt hlb),
              Real.log_div (ne_of_gt hπb) (ne_of_gt hπa),
              Real.log_div (ne_of_gt hxa) (ne_of_gt hxb)]
          have hl := Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos)
          rw [hlog_eq] at hl
          exact mul_le_mul_of_nonneg_left hl (le_of_lt hPpos)
        · have hP0 : P a b = 0 := le_antisymm (not_lt.mp hPpos) (hP_nn a b)
          simp [hP0]
      have hLHS : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b *
          (Real.log (d (emb a)) - Real.log (l (emb b)) +
           (Real.log (π b) - Real.log (π a)) + (Real.log (x (emb a)) - Real.log (x (emb b)))) =
          -∑ a ∈ supp, π a * Real.log (l (emb a) / d (emb a)) := by
        have ht1 := htele (fun a => Real.log (π a))
        have ht2 := htele (fun a => Real.log (x (emb a)))
        have ht3 := htele (fun a => Real.log (l (emb a)))
        have hsum_d : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * Real.log (d (emb a)) =
            ∑ a ∈ supp, π a * Real.log (d (emb a)) :=
          Finset.sum_congr rfl fun a ha => by rw [← Finset.sum_mul, hP_supp_sum a ha, one_mul]
        have hsum_l : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * Real.log (l (emb b)) =
            ∑ a ∈ supp, π a * Real.log (l (emb a)) := by
          have h0 : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * (Real.log (l (emb b)) - Real.log (l (emb a))) = 0 := ht3
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h0
          rw [Finset.sum_congr rfl fun a ha => by rw [hP_supp_sum a ha, one_mul]] at h0
          simp_rw [mul_sub, Finset.sum_sub_distrib] at h0
          linarith
        have hld : ∑ a ∈ supp, π a * Real.log (l (emb a) / d (emb a)) =
            (∑ a ∈ supp, π a * Real.log (l (emb a))) - ∑ a ∈ supp, π a * Real.log (d (emb a)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by
            rw [Real.log_div (ne_of_gt (hl_pos_supp a (by assumption))) (ne_of_gt (hd_pos _))]; ring
        have hexp : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b *
            (Real.log (d (emb a)) - Real.log (l (emb b)) +
             (Real.log (π b) - Real.log (π a)) + (Real.log (x (emb a)) - Real.log (x (emb b)))) =
            (∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * Real.log (d (emb a))) -
            (∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * Real.log (l (emb b))) +
            (∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * (Real.log (π b) - Real.log (π a))) -
            (∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * (Real.log (x (emb b)) - Real.log (x (emb a)))) := by
          calc ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b *
                  (Real.log (d (emb a)) - Real.log (l (emb b)) +
                   (Real.log (π b) - Real.log (π a)) + (Real.log (x (emb a)) - Real.log (x (emb b))))
              = ∑ a ∈ supp, ∑ b ∈ supp,
                  ((π a * (P a b * Real.log (d (emb a))) - π a * (P a b * Real.log (l (emb b)))) +
                   π a * (P a b * (Real.log (π b) - Real.log (π a))) -
                   π a * (P a b * (Real.log (x (emb b)) - Real.log (x (emb a))))) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun b _ => by ring
            _ = _ := by
                    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
                    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        linarith
      linarith
    -- (II) & (III) in 3 lines each!
    have hII : 0 ≤ ∑ a ∈ supp, π a * Real.log (s2 (emb a) / d (emb a)) := by
      have htele_d := htele (fun a => Real.log (d (emb a)))
      have hpt : ∀ a ∈ supp, ∑ b ∈ supp, P a b * (Real.log (d (emb b)) - Real.log (d (emb a))) ≤
          Real.log (s2 (emb a) / d (emb a)) := fun a ha => by
        calc _ ≤ ∑ b ∈ supp, P a b * Real.log (s2 (emb a) / d (emb a)) :=
                Finset.sum_le_sum fun b hb => by
                  by_cases hPpos : 0 < P a b
                  · have hadj : D.adj (emb a) (emb b) = true := by
                      by_contra hf; simp [P, OrientedDigraph.adjMat, hf] at hPpos
                    have hs2_p : 0 < s2 (emb a) := lt_of_lt_of_le (hd_pos (emb b)) (hs2_ge _ _ hadj)
                    have hl := Real.log_le_log (hd_pos (emb b)) (hs2_ge _ _ hadj)
                    rw [Real.log_div (ne_of_gt hs2_p) (ne_of_gt (hd_pos (emb a)))]
                    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hPpos)
                  · have hP0 : P a b = 0 := le_antisymm (not_lt.mp hPpos) (hP_nn a b)
                    simp [hP0]
          _ = Real.log (s2 (emb a) / d (emb a)) := by rw [← Finset.sum_mul, hP_supp_sum a ha, one_mul]
      linarith [Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hpt a ha) (hπ_nn a)]
    have hIII : 0 ≤ ∑ a ∈ supp, π a * Real.log (s2r (emb a) / l (emb a)) := by
      have htele_l := htele (fun a => Real.log (l (emb a)))
      have hpt : ∀ a ∈ supp, ∑ b ∈ supp, P a b * (Real.log (l (emb a)) - Real.log (l (emb b))) ≤
          ∑ b ∈ supp, P a b * Real.log (s2r (emb b) / l (emb b)) := fun a ha =>
        Finset.sum_le_sum fun b hb => by
          by_cases hPpos : 0 < P a b
          · have hadj : D.adj (emb a) (emb b) = true := by
              by_contra hf; simp [P, OrientedDigraph.adjMat, hf] at hPpos
            have hs2r_p : 0 < s2r (emb b) := lt_of_lt_of_le (hl_pos_supp a ha) (hs2r_ge _ _ hadj)
            have hl := Real.log_le_log (hl_pos_supp a ha) (hs2r_ge _ _ hadj)
            rw [Real.log_div (ne_of_gt hs2r_p) (ne_of_gt (hl_pos_supp b hb))]
            exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hPpos)
          · have hP0 : P a b = 0 := le_antisymm (not_lt.mp hPpos) (hP_nn a b)
            simp [hP0]
      have hsw : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * Real.log (s2r (emb b) / l (emb b)) =
          ∑ b ∈ supp, π b * Real.log (s2r (emb b) / l (emb b)) := by
        calc _ = ∑ a ∈ supp, π a * ∑ b, P a b * Real.log (s2r (emb b) / l (emb b)) :=
                Finset.sum_congr rfl fun a ha => by
                  congr 1
                  exact Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by
                    have hP0 : P a b = 0 := le_antisymm (not_lt.mp fun hp => hb (hπP_supp a b (Finset.mem_filter.mp ha).2 hp)) (hP_nn a b)
                    simp [hP0]
          _ = ∑ a, π a * ∑ b, P a b * Real.log (s2r (emb b) / l (emb b)) :=
                Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [hπ_zero a ha]
          _ = ∑ a, ∑ b, π a * P a b * Real.log (s2r (emb b) / l (emb b)) :=
                Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ b, (∑ a, π a * P a b) * Real.log (s2r (emb b) / l (emb b)) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ b, π b * Real.log (s2r (emb b) / l (emb b)) := Finset.sum_congr rfl fun b _ => by rw [hstat b]
          _ = ∑ b ∈ supp, π b * Real.log (s2r (emb b) / l (emb b)) :=
                (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by simp [hπ_zero b hb]).symm
      have hneg_tele : ∑ a ∈ supp, π a * ∑ b ∈ supp, P a b * (Real.log (l (emb a)) - Real.log (l (emb b))) = 0 := by
        have := congrArg Neg.neg htele_l
        simp only [neg_zero, ← Finset.sum_neg_distrib, ← mul_neg, ← Finset.sum_neg_distrib] at this
        simpa [neg_sub] using this
      linarith [Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hpt a ha) (hπ_nn a), hsw, hneg_tele]
    -- Positivity of `s2` and `s2r` on `supp` (using `supp` transitions and stationarity).
    have hs2_pos_supp : ∀ a ∈ supp, 0 < s2 (emb a) := fun a ha => by
      have hsum1 := hP_supp_sum a ha
      have hex_b : ∃ b, 0 < P a b := by
        by_contra h0; push Not at h0
        have := Finset.sum_eq_zero fun b (_ : b ∈ supp) => le_antisymm (h0 b) (hP_nn a b)
        linarith
      obtain ⟨b, hbP⟩ := hex_b
      have hadj : D.adj (emb a) (emb b) = true := by
        by_contra hf; simp [P, OrientedDigraph.adjMat, hf] at hbP
      exact lt_of_lt_of_le (hd_pos (emb b)) (hs2_ge _ _ hadj)
    have hs2r_pos_supp : ∀ a ∈ supp, 0 < s2r (emb a) := fun a ha => by
      have hπa := (Finset.mem_filter.mp ha).2
      have hex_p : ∃ p ∈ supp, 0 < P p a := by
        by_contra h0; push Not at h0
        have : ∑ p, π p * P p a = 0 := Finset.sum_eq_zero fun p _ => by
          by_cases hp : p ∈ supp
          · rw [le_antisymm (h0 p hp) (hP_nn p a), mul_zero]
          · rw [hπ_zero p hp, zero_mul]
        linarith [hstat a]
      obtain ⟨p, hp, hpP⟩ := hex_p
      have hadj : D.adj (emb p) (emb a) = true := by
        by_contra hf; simp [P, OrientedDigraph.adjMat, hf] at hpP
      exact lt_of_lt_of_le (hl_pos_supp p hp) (hs2r_ge _ _ hadj)
    -- Combine `c * (I) + (1/2) * (II) + (1/2) * (III) ≥ 0` and apply weighted AM–GM!
    have hcomb : 0 ≤ ∑ a ∈ supp, π a *
        ((c - 1 / 2) * Real.log (l (emb a) / d (emb a)) +
         (1 / 2) * Real.log (s2 (emb a) / d (emb a)) +
         (1 / 2) * Real.log (s2r (emb a) / d (emb a))) := by
      have hpt : ∀ a ∈ supp,
          c * Real.log (l (emb a) / d (emb a)) +
          (1 / 2) * Real.log (s2 (emb a) / d (emb a)) +
          (1 / 2) * Real.log (s2r (emb a) / l (emb a)) =
          (c - 1 / 2) * Real.log (l (emb a) / d (emb a)) +
          (1 / 2) * Real.log (s2 (emb a) / d (emb a)) +
          (1 / 2) * Real.log (s2r (emb a) / d (emb a)) := fun a ha => by
        have hs := hs2r_pos_supp a ha
        rw [Real.log_div (ne_of_gt hs) (ne_of_gt (hl_pos_supp a ha)),
          Real.log_div (ne_of_gt hs) (ne_of_gt (hd_pos (emb a))),
          Real.log_div (ne_of_gt (hl_pos_supp a ha)) (ne_of_gt (hd_pos (emb a)))]
        ring
      have hsum_nn : 0 ≤ c * (∑ a ∈ supp, π a * Real.log (l (emb a) / d (emb a))) +
          (1 / 2) * (∑ a ∈ supp, π a * Real.log (s2 (emb a) / d (emb a))) +
          (1 / 2) * (∑ a ∈ supp, π a * Real.log (s2r (emb a) / l (emb a))) := by nlinarith
      calc _ ≤ _ := hsum_nn
        _ = ∑ a ∈ supp, π a * (c * Real.log (l (emb a) / d (emb a)) +
              (1 / 2) * Real.log (s2 (emb a) / d (emb a)) +
              (1 / 2) * Real.log (s2r (emb a) / l (emb a))) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = _ := Finset.sum_congr rfl fun a ha => by rw [hpt a ha]
    have hex_a : ∃ a ∈ supp,
        0 ≤ (c - 1 / 2) * Real.log (l (emb a) / d (emb a)) +
            (1 / 2) * Real.log (s2 (emb a) / d (emb a)) +
            (1 / 2) * Real.log (s2r (emb a) / d (emb a)) := by
      by_contra hall; push Not at hall
      obtain ⟨a0, ha0⟩ := hsupp_ne
      have hlt : ∑ a ∈ supp, π a * ((c - 1 / 2) * Real.log (l (emb a) / d (emb a)) +
          (1 / 2) * Real.log (s2 (emb a) / d (emb a)) +
          (1 / 2) * Real.log (s2r (emb a) / d (emb a))) < ∑ _a ∈ supp, (0 : ℝ) :=
        Finset.sum_lt_sum (fun a ha => le_of_lt (mul_neg_of_pos_of_neg (Finset.mem_filter.mp ha).2 (hall a ha)))
          ⟨a0, ha0, mul_neg_of_pos_of_neg (Finset.mem_filter.mp ha0).2 (hall a0 ha0)⟩
      simp only [Finset.sum_const_zero] at hlt; linarith
    obtain ⟨a, ha, hge⟩ := hex_a
    have hs2_pos := hs2_pos_supp a ha
    have hs2r_pos := hs2r_pos_supp a ha
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hl_pos_supp a ha) (hd_pos (emb a)))
    have h2 := Real.log_le_sub_one_of_pos (div_pos hs2_pos (hd_pos (emb a)))
    have h3 := Real.log_le_sub_one_of_pos (div_pos hs2r_pos (hd_pos (emb a)))
    have hlin : 0 ≤ (c - 1 / 2) * (l (emb a) / d (emb a) - 1) +
        (1 / 2) * (s2 (emb a) / d (emb a) - 1) + (1 / 2) * (s2r (emb a) / d (emb a) - 1) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlin (le_of_lt (hd_pos (emb a)))
    have hne : d (emb a) ≠ 0 := ne_of_gt (hd_pos (emb a))
    rw [show d (emb a) * ((c - 1 / 2) * (l (emb a) / d (emb a) - 1) +
        (1 / 2) * (s2 (emb a) / d (emb a) - 1) + (1 / 2) * (s2r (emb a) / d (emb a) - 1)) =
        (c - 1 / 2) * (l (emb a) - d (emb a)) + (1 / 2) * (s2 (emb a) - d (emb a)) +
        (1 / 2) * (s2r (emb a) - d (emb a)) by field_simp [hne], mul_zero] at hmul
    exact ⟨emb a, by rw [hrow_eq (emb a)]; linarith⟩

/-- **`HR-T3(2)` (Weighted `v(M(c)) ≤ 0` for ALL `c ∈ ℝ` on Vertex-Transitive `QFree(2)` Digraphs):** -/
theorem vertexTransitive_mC_nonpos {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n), σ u = v ∧ ∀ a b, D.adj (σ a) (σ b) = D.adj a b)
    (c : ℝ) (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, ((D.eLambdaMat c).mulVec x) i ≤ 0 := by
  have _ := hx_sum
  let p0 : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hwalk_aut : ∀ (σ : Equiv.Perm (Fin n)), (∀ a b, D.adj (σ a) (σ b) = D.adj a b) →
      ∀ (t : ℕ) (a b : Fin n), D.hasWalk t a b → D.hasWalk t (σ a) (σ b) := by
    intro σ haut t; induction t with
    | zero => intro a b h; change a = b at h; subst h; rfl
    | succ t ih => intro a b ⟨w, haw, hwb⟩; exact ⟨σ w, by rw [haut]; exact haw, ih w b hwb⟩
  have hcard_ball_eq : ∀ u v : Fin n, (D.kOutBall 2 u).card = (D.kOutBall 2 v).card := by
    intro u v
    obtain ⟨σ, hσu, haut⟩ := hvt u v
    have haut_symm : ∀ a b, D.adj (σ.symm a) (σ.symm b) = D.adj a b := fun a b => by
      have := haut (σ.symm a) (σ.symm b); simpa using this.symm
    refine Finset.card_bij (fun j _ => σ j)
      (fun j hj => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 u j).mp (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 v (σ j)).mpr ⟨t, h1, h2, hσu ▸ hwalk_aut σ haut t u j hw⟩⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun j hj => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 v j).mp (Finset.mem_filter.mp hj).2
        exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 u (σ.symm j)).mpr ⟨t, h1, h2, by
            have := hwalk_aut σ.symm haut_symm t v j hw; simpa [← hσu] using this⟩⟩, σ.apply_symm_apply j⟩)
  have hcard_inball_eq : ∀ u v : Fin n,
      (Finset.univ.filter fun j => D.cumBall 2 j u = true).card =
      (Finset.univ.filter fun j => D.cumBall 2 j v = true).card := by
    intro u v
    obtain ⟨σ, hσu, haut⟩ := hvt u v
    have haut_symm : ∀ a b, D.adj (σ.symm a) (σ.symm b) = D.adj a b := fun a b => by
      have := haut (σ.symm a) (σ.symm b); simpa using this.symm
    refine Finset.card_bij (fun j _ => σ j)
      (fun j hj => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 j u).mp (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 (σ j) v).mpr ⟨t, h1, h2, hσu ▸ hwalk_aut σ haut t j u hw⟩⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun j hj => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 j v).mp (Finset.mem_filter.mp hj).2
        exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 (σ.symm j) u).mpr ⟨t, h1, h2, by
            have := hwalk_aut σ.symm haut_symm t j v hw; simpa [← hσu] using this⟩⟩, σ.apply_symm_apply j⟩)
  have hsum_out : ∑ i : Fin n, (D.kOutBall 2 i).card =
      ∑ i : Fin n, (Finset.univ.filter fun j => D.cumBall 2 j i = true).card := by
    simp_rw [OrientedDigraph.kOutBall, Finset.card_filter]; exact Finset.sum_comm
  have hbin_eq : ∀ v : Fin n, (Finset.univ.filter fun j => D.cumBall 2 j v = true).card = (D.kOutBall 2 v).card := by
    intro v
    have hL : ∑ i : Fin n, (D.kOutBall 2 i).card = n * (D.kOutBall 2 v).card := by
      simp [hcard_ball_eq _ v, Finset.sum_const]
    have hR : ∑ i : Fin n, (Finset.univ.filter fun j => D.cumBall 2 j i = true).card =
        n * (Finset.univ.filter fun j => D.cumBall 2 j v = true).card := by
      simp [hcard_inball_eq _ v, Finset.sum_const]
    rw [hL, hR] at hsum_out
    exact (Nat.eq_of_mul_eq_mul_left hn hsum_out).symm
  -- By vendored `OAI(2)` at `p0`, `2 * d ≤ |B_2^+(v)|`.
  obtain ⟨v0, hv0⟩ := weighted_seymour_second_neighborhood hn D p0
    (fun _ => div_nonneg zero_le_one (le_of_lt hnR))
    (by simp [p0, Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR])
  have hreg : D.DoublyRegular (D.outDeg ⟨0, hn⟩) := by
    have hout_eq : ∀ u v : Fin n, D.outDeg u = D.outDeg v := fun u v => by
      obtain ⟨σ, hσu, haut⟩ := hvt u v
      refine Finset.card_bij (fun j _ => σ j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hσu, haut]; exact (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun j hj => ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; rwa [← haut u (σ.symm j), hσu, σ.apply_symm_apply]⟩,
          σ.apply_symm_apply j⟩)
    have hin_eq : ∀ u v : Fin n, D.inDeg u = D.inDeg v := fun u v => by
      obtain ⟨σ, hσu, haut⟩ := hvt u v
      refine Finset.card_bij (fun j _ => σ j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hσu, haut]; exact (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun j hj => ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; rwa [← haut (σ.symm j) u, hσu, σ.apply_symm_apply]⟩,
          σ.apply_symm_apply j⟩)
    have hsum_deg : ∑ v : Fin n, D.inDeg v = ∑ v : Fin n, D.outDeg v := by
      calc ∑ v, (D.inNbrs v).card = ∑ v, ∑ u, if D.adj u v = true then 1 else 0 :=
              Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
        _ = ∑ u, ∑ v, if D.adj u v = true then 1 else 0 := Finset.sum_comm
        _ = ∑ u, (D.outNbrs u).card := Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
    have hL : ∑ v : Fin n, D.inDeg v = n * D.inDeg ⟨0, hn⟩ := by simp [hin_eq _ ⟨0, hn⟩, Finset.sum_const]
    have hR : ∑ v : Fin n, D.outDeg v = n * D.outDeg ⟨0, hn⟩ := by simp [hout_eq _ ⟨0, hn⟩, Finset.sum_const]
    rw [hL, hR] at hsum_deg
    have hio := Nat.eq_of_mul_eq_mul_left hn hsum_deg
    exact ⟨fun v => hout_eq v ⟨0, hn⟩, fun v => (hin_eq v ⟨0, hn⟩).trans hio⟩
  have hOAI : 2 * D.outDeg v0 ≤ (D.kOutBall 2 v0).card := by
    have hsub : D.outNbrs v0 ∪ (Finset.univ.filter fun k : Fin n =>
        k ≠ v0 ∧ D.adj v0 k = false ∧ ∃ j, D.adj v0 j = true ∧ D.adj j k = true) ⊆ D.kOutBall 2 v0 := by
      intro k hk
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff v0 k).mpr (Or.inl (Finset.mem_filter.mp h1).2)⟩
      · obtain ⟨_, _, j, h1, h2'⟩ := (Finset.mem_filter.mp h2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff v0 k).mpr (Or.inr ⟨j, h1, k, h2', rfl⟩)⟩
    have hdisj : Disjoint (D.outNbrs v0) (Finset.univ.filter fun k : Fin n =>
        k ≠ v0 ∧ D.adj v0 k = false ∧ ∃ j, D.adj v0 j = true ∧ D.adj j k = true) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2.1; rw [‹D.adj v0 k = true›] at this; cases this
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hc
    simp only [p0, Finset.sum_const, nsmul_eq_mul] at hv0
    have hmul := mul_le_mul_of_nonneg_right hv0 (le_of_lt hnR)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
    field_simp [hne] at hmul
    have hnat : (D.outNbrs v0).card ≤ (Finset.univ.filter fun k : Fin n =>
        k ≠ v0 ∧ D.adj v0 k = false ∧ ∃ j, D.adj v0 j = true ∧ D.adj j k = true).card := by
      exact_mod_cast hmul
    unfold OrientedDigraph.outDeg; omega
  have hdual : ∀ j : Fin n, ((D.eLambdaMat c).transpose.mulVec p0) j ≤ 0 := fun j => by
    rw [← pencilMat2D_zero_eq_eLambdaMat]
    have hval : ((D.pencilMat2D c 0).transpose.mulVec p0) j =
        ((1 - c) * (D.outDeg j : ℝ) + (1 + c) * (D.inDeg j : ℝ) -
         (1 / 2) * ((D.kOutBall 2 j).card : ℝ) -
         (1 / 2) * ((Finset.univ.filter fun i => D.cumBall 2 i j = true).card : ℝ)) / (n : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pencilMat2D_apply, p0,
        mul_one_div]
      rw [← Finset.sum_div]
      congr 1
      have h1 : ∑ i, D.adjMat i j = (D.inDeg j : ℝ) := by
        simp [OrientedDigraph.adjMat, OrientedDigraph.inDeg, OrientedDigraph.inNbrs]
      have h2 : ∑ i, D.adjMat j i = (D.outDeg j : ℝ) := D.adjMat_row_sum j
      have h3 : ∑ i, D.twoBallMat i j = ((Finset.univ.filter fun i => D.cumBall 2 i j = true).card : ℝ) := by
        simp [OrientedDigraph.twoBallMat]
      have h4 : ∑ i, D.twoBallMat j i = ((D.kOutBall 2 j).card : ℝ) := by
        simp [OrientedDigraph.twoBallMat, OrientedDigraph.kOutBall]
      have : ∀ i : Fin n, ((c + 1) * D.adjMat i j - (c - 1) * D.adjMat j i -
          (1 / 2 - 0) * D.twoBallMat i j - (1 / 2 + 0) * D.twoBallMat j i) =
          (c + 1) * D.adjMat i j - (c - 1) * D.adjMat j i -
          (1 / 2) * D.twoBallMat i j - (1 / 2) * D.twoBallMat j i := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, h4]
      ring
    rw [hval, hbin_eq j, hreg.1 j, hreg.2 j, ← hcard_ball_eq v0 j]
    have hOAI_j : 2 * (D.outDeg ⟨0, hn⟩ : ℝ) ≤ ((D.kOutBall 2 v0).card : ℝ) := by
      rw [← hreg.1 v0]; exact_mod_cast hOAI
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hnR)
  by_contra hall; push Not at hall
  have hpos : 0 < dotProduct p0 ((D.eLambdaMat c).mulVec x) :=
    Finset.sum_pos (fun i _ => mul_pos (div_pos zero_lt_one hnR) (hall i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hle : dotProduct p0 ((D.eLambdaMat c).mulVec x) ≤ 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hx_nn j) (hdual j)
  linarith

/-- **`HR-T3(3)` (Copositive-`E` Bound — 1 Line!):**
    For every `c ∈ ℝ`, `min_i ((E + c U) x)_i ≤ xᵀ E x` identically. -/
theorem copositive_E_mC_nonpos {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (c : ℝ)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, ((D.eLambdaMat c).mulVec x) i ≤ dotProduct x (D.symCoreMat.mulVec x) := by
  have _ := hn
  let U := D.adjMat - D.adjMat.transpose
  have hU_skew : U.transpose = -U := by ext i j; simp [U, Matrix.transpose_apply]
  have hquad : dotProduct x ((D.eLambdaMat c).mulVec x) = dotProduct x (D.symCoreMat.mulVec x) := by
    rw [OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h0 : dotProduct x (U.mulVec x) = 0 := by
      have h1 : dotProduct x (U.mulVec x) = -dotProduct x (U.mulVec x) := by
        conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hU_skew,
          Matrix.neg_mulVec, neg_dotProduct]
        exact congrArg Neg.neg (dotProduct_comm _ _)
      linarith
    dsimp only [U] at h0; rw [h0, mul_zero, add_zero]
  by_contra hall; push Not at hall
  have hex : ∃ i, 0 < x i := by
    by_contra h0; push Not at h0
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hx_nn i)]
  obtain ⟨i0, hi0⟩ := hex
  have hlt : dotProduct x (D.symCoreMat.mulVec x) < dotProduct x ((D.eLambdaMat c).mulVec x) := by
    calc dotProduct x (D.symCoreMat.mulVec x)
        = ∑ i, x i * dotProduct x (D.symCoreMat.mulVec x) := by rw [← Finset.sum_mul, hx_sum, one_mul]
      _ < ∑ i, x i * ((D.eLambdaMat c).mulVec x) i :=
            Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hall i)) (hx_nn i))
              ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hall i0) hi0⟩
  linarith

/-- **`HR-T3(5)` (Exact Product-Dual Lexicographic Substitution Closure for `M(c)`, `∀ c ∈ ℝ`):** -/
theorem lexSub_mC_dual_closure {r : ℕ} (H : OrientedDigraph r) (_hH_free : ¬H.hasDirectedCycleLe 2)
    {sz : Fin r → ℕ} (hsz : ∀ a : Fin r, 0 < sz a)
    (B : (a : Fin r) → OrientedDigraph (sz a)) (c : ℝ)
    (q : Fin r → ℝ) (rDual : (a : Fin r) → Fin (sz a) → ℝ)
    (hq_nn : ∀ a, 0 ≤ q a) (hq_le : ∀ a, ((H.eLambdaMat c).transpose.mulVec q) a ≤ 0)
    (hr_nn : ∀ a u, 0 ≤ rDual a u) (hr_sum : ∀ a, ∑ u, rDual a u = 1)
    (hr_le : ∀ a u, (((B a).eLambdaMat c).transpose.mulVec (rDual a)) u ≤ 0) :
    let D := lexSub H B
    let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
    let p : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))) → ℝ :=
      fun x => q (e.symm x).1 * rDual (e.symm x).1 (e.symm x).2
    (∀ x, 0 ≤ p x) ∧
    (∑ a, q a = 1 → ∑ x, p x = 1) ∧
    ∀ x, ((D.eLambdaMat c).transpose.mulVec p) x ≤ 0 := by
  intro D e p
  have hadj_same : ∀ (a : Fin r) (u v : Fin (sz a)),
      D.adj (e ⟨a, u⟩) (e ⟨a, v⟩) = (B a).adj u v := fun a u v => by
    let f : (Σ x : Fin r, Fin (sz x)) → (Σ x : Fin r, Fin (sz x)) → Bool :=
      fun p q => if h : p.1 = q.1 then (B p.1).adj p.2 (h ▸ q.2) else H.adj p.1 q.1
    change f (e.symm (e ⟨a, u⟩)) (e.symm (e ⟨a, v⟩)) = (B a).adj u v
    rw [e.symm_apply_apply, e.symm_apply_apply]; simp [f]
  have hadj_diff : ∀ {a b : Fin r} (_ : a ≠ b) (u : Fin (sz a)) (v : Fin (sz b)),
      D.adj (e ⟨a, u⟩) (e ⟨b, v⟩) = H.adj a b := fun h u v => by
    let f : (Σ x : Fin r, Fin (sz x)) → (Σ x : Fin r, Fin (sz x)) → Bool :=
      fun p q => if h' : p.1 = q.1 then (B p.1).adj p.2 (h' ▸ q.2) else H.adj p.1 q.1
    change f (e.symm (e ⟨_, u⟩)) (e.symm (e ⟨_, v⟩)) = H.adj _ _
    rw [e.symm_apply_apply, e.symm_apply_apply]; simp [f, h]
  have h2ball : ∀ (a b : Fin r) (u : Fin (sz a)) (v : Fin (sz b)),
      D.twoBallMat (e ⟨a, u⟩) (e ⟨b, v⟩) =
        if h : a = b then (B a).twoBallMat u (h ▸ v) else H.twoBallMat a b := by
    intro a b u v
    simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      have hiff : D.cumBall 2 (e ⟨a, u⟩) (e ⟨a, v⟩) = true ↔ (B a).cumBall 2 u v = true := by
        rw [D.cumBall_two_eq_true_iff, (B a).cumBall_two_eq_true_iff]
        constructor
        · rintro (h1 | ⟨w, hw1, z, hw2, hzw⟩)
          · exact Or.inl (by rwa [hadj_same] at h1)
          · change z = e ⟨a, v⟩ at hzw; subst z
            rcases hwe : e.symm w with ⟨c', z'⟩
            have hw_eq : w = e ⟨c', z'⟩ := by rw [← hwe, e.apply_symm_apply]
            rw [hw_eq] at hw1 hw2
            by_cases hac : a = c'
            · subst hac
              exact Or.inr ⟨z', by rwa [hadj_same] at hw1, v, by rwa [hadj_same] at hw2, rfl⟩
            · have h1 : H.adj a c' = true := by rwa [hadj_diff hac] at hw1
              have h2 : H.adj c' a = true := by rwa [hadj_diff (Ne.symm hac)] at hw2
              rw [H.antisymm a c' h1] at h2; cases h2
        · rintro (h1 | ⟨w, hw1, z, hw2, hzv⟩)
          · exact Or.inl (by rwa [hadj_same])
          · change z = v at hzv; subst z
            exact Or.inr ⟨e ⟨a, w⟩, by rwa [hadj_same], e ⟨a, v⟩, by rwa [hadj_same], rfl⟩
      by_cases h : (B a).cumBall 2 u v = true <;> simp [h, hiff]
    · have hiff : D.cumBall 2 (e ⟨a, u⟩) (e ⟨b, v⟩) = true ↔ H.cumBall 2 a b = true := by
        rw [D.cumBall_two_eq_true_iff, H.cumBall_two_eq_true_iff]
        constructor
        · rintro (h1 | ⟨w, hw1, z, hw2, hzw⟩)
          · exact Or.inl (by rwa [hadj_diff hab] at h1)
          · change z = e ⟨b, v⟩ at hzw; subst z
            rcases hwe : e.symm w with ⟨c', z'⟩
            have hw_eq : w = e ⟨c', z'⟩ := by rw [← hwe, e.apply_symm_apply]
            rw [hw_eq] at hw1 hw2
            by_cases hac : a = c'
            · subst hac; exact Or.inl (by rwa [hadj_diff hab] at hw2)
            · by_cases hcb : c' = b
              · subst hcb; exact Or.inl (by rwa [hadj_diff hab] at hw1)
              · exact Or.inr ⟨c', by rwa [hadj_diff hac] at hw1, b, by rwa [hadj_diff hcb] at hw2, rfl⟩
        · rintro (h1 | ⟨c', hc1, z, hc2, hzb⟩)
          · exact Or.inl (by rwa [hadj_diff hab])
          · change z = b at hzb; subst z
            by_cases hac : a = c'
            · subst hac; exact Or.inl (by rwa [hadj_diff hab])
            · by_cases hcb : c' = b
              · subst hcb; exact Or.inl (by rwa [hadj_diff hab])
              · exact Or.inr ⟨e ⟨c', ⟨0, hsz c'⟩⟩, by rwa [hadj_diff hac], e ⟨b, v⟩, by rwa [hadj_diff hcb], rfl⟩
      by_cases h : H.cumBall 2 a b = true <;> simp [hab, h, hiff]
  have hM_decomp : ∀ (a b : Fin r) (u : Fin (sz a)) (v : Fin (sz b)),
      D.eLambdaMat c (e ⟨a, u⟩) (e ⟨b, v⟩) =
        if h : a = b then (B a).eLambdaMat c u (h ▸ v) else H.eLambdaMat c a b := by
    intro a b u v
    have h1 := pencilMat2D_apply D c 0 (e ⟨a, u⟩) (e ⟨b, v⟩)
    have h2 := pencilMat2D_apply (B a) c 0
    have h3 := pencilMat2D_apply H c 0 a b
    rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat, h1]
    have hA1 : D.adjMat (e ⟨a, u⟩) (e ⟨b, v⟩) =
        if h : a = b then (B a).adjMat u (h ▸ v) else H.adjMat a b := by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases h : a = b
      · subst h; simp only [dite_true, hadj_same]
      · simp only [dite_eq_right h, hadj_diff h]
    have hA2 : D.adjMat (e ⟨b, v⟩) (e ⟨a, u⟩) =
        if h : a = b then (B a).adjMat (h ▸ v) u else H.adjMat b a := by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases h : a = b
      · subst h; simp only [dite_true, hadj_same]
      · simp only [dite_eq_right h, hadj_diff (Ne.symm h)]
    have hH2 : D.twoBallMat (e ⟨b, v⟩) (e ⟨a, u⟩) =
        if h : a = b then (B a).twoBallMat (h ▸ v) u else H.twoBallMat b a := by
      rw [h2ball b a v u]
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hA1, hA2, h2ball a b u v, hH2]
    by_cases h : a = b
    · subst h; simp only [dite_true, ← pencilMat2D_zero_eq_eLambdaMat, h2]
    · simp only [dite_eq_right h, ← pencilMat2D_zero_eq_eLambdaMat, h3]
  refine ⟨fun x => mul_nonneg (hq_nn _) (hr_nn _ _), fun hq_sum => ?_, fun x => ?_⟩
  · calc ∑ x, p x = ∑ s : Σ a : Fin r, Fin (sz a), p (e s) := (Equiv.sum_comp e p).symm
      _ = ∑ s : Σ a : Fin r, Fin (sz a), q s.1 * rDual s.1 s.2 :=
            Finset.sum_congr rfl fun s _ => by dsimp only [p]; rw [e.symm_apply_apply]
      _ = ∑ a : Fin r, ∑ u : Fin (sz a), q a * rDual a u := Fintype.sum_sigma _
      _ = ∑ a : Fin r, q a * ∑ u : Fin (sz a), rDual a u :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a : Fin r, q a := Finset.sum_congr rfl fun a _ => by rw [hr_sum a, mul_one]
      _ = 1 := hq_sum
  · rcases hx : e.symm x with ⟨b, v⟩
    have hx' : x = e ⟨b, v⟩ := by rw [← hx, e.apply_symm_apply]
    rw [hx']
    have heval : ((D.eLambdaMat c).transpose.mulVec p) (e ⟨b, v⟩) =
        q b * (((B b).eLambdaMat c).transpose.mulVec (rDual b)) v +
        ((H.eLambdaMat c).transpose.mulVec q) b := by
      have hdiag0 : H.eLambdaMat c b b = 0 := by
        rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply, H.adjMat_diag, H.twoBallMat_diag]; ring
      calc ((D.eLambdaMat c).transpose.mulVec p) (e ⟨b, v⟩)
          = ∑ s : Σ a : Fin r, Fin (sz a), D.eLambdaMat c (e s) (e ⟨b, v⟩) * (q s.1 * rDual s.1 s.2) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun s _ => by dsimp only [p]; rw [e.symm_apply_apply]
        _ = ∑ a : Fin r, ∑ u : Fin (sz a), D.eLambdaMat c (e ⟨a, u⟩) (e ⟨b, v⟩) * (q a * rDual a u) :=
              Fintype.sum_sigma _
        _ = ∑ a : Fin r,
              if a = b then q b * (((B b).eLambdaMat c).transpose.mulVec (rDual b)) v
              else H.eLambdaMat c a b * q a :=
              Finset.sum_congr rfl fun a _ => by
                by_cases hab : a = b
                · subst hab; simp only [hM_decomp, dite_true, ↓reduceIte,
                    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun u _ => by ring
                · simp only [hM_decomp, hab, ↓reduceIte]
                  calc ∑ u : Fin (sz a), H.eLambdaMat c a b * (q a * rDual a u)
                      = H.eLambdaMat c a b * q a * ∑ u : Fin (sz a), rDual a u := by
                          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
                    _ = H.eLambdaMat c a b * q a := by rw [hr_sum a, mul_one]
        _ = q b * (((B b).eLambdaMat c).transpose.mulVec (rDual b)) v +
            ∑ a : Fin r, H.eLambdaMat c a b * q a := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
              simp only [↓reduceIte]
              congr 1
              rw [← Finset.add_sum_erase Finset.univ (fun a => H.eLambdaMat c a b * q a) (Finset.mem_univ b),
                hdiag0, zero_mul, zero_add]
              exact Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
        _ = _ := by rfl
    rw [heval]
    nlinarith [hq_nn b, hr_le b v, hq_le b]

/-! ### Part 4 — `HR-T4`: Arbitrary Arc-Subset Deletion, `OAI × Π`, & `Δ⁺ ≤ 2` Closure -/

/-- **`HR-T4(3)` (ARBITRARY Arc-Subset Deletion Law for `M(c)`, `∀ c ≥ 1`):**
    For EVERY `D : OrientedDigraph n`, `c ≥ 1`, and ANY arc subset `F ⊆ A(D)`,
    `M(c)(D) - M(c)(D \ F) ≤ (c + 1) * 1_F` entrywise across ALL `n × n` entries! -/
theorem hr_t4_arbitrary_arc_subset_deletion {n : ℕ} (D : OrientedDigraph n)
    {c : ℝ} (hc : 1 ≤ c) (F : Finset (Fin n × Fin n)) (i j : Fin n) :
    let D' := D.delArcs F
    D.eLambdaMat c i j - D'.eLambdaMat c i j ≤
      if (i, j) ∈ F ∧ D.adj i j = true then c + 1 else 0 := by
  intro D'
  have hsub : ∀ a b, D'.adj a b = true → D.adj a b = true := fun a b h =>
    (Bool.and_eq_true _ _ |>.mp h).1
  have hH_le : ∀ a b, D'.twoBallMat a b ≤ D.twoBallMat a b := fun a b => by
    simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
    by_cases h : D'.cumBall 2 a b = true
    · obtain ⟨t, h1, h2, hw⟩ := (D'.cumBall_eq_true_iff 2 a b).mp h
      have hwk : ∀ (k : ℕ) (x y : Fin n), D'.hasWalk k x y → D.hasWalk k x y := by
        intro k; induction k with
        | zero => intro x y h; exact h
        | succ k ih => intro x y ⟨z, hxz, hzy⟩; exact ⟨z, hsub x z hxz, ih z y hzy⟩
      rw [ite_eq_left h, ite_eq_left ((D.cumBall_eq_true_iff 2 a b).mpr ⟨t, h1, h2, hwk t a b hw⟩)]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  have hA_diff : ∀ a b, D.adjMat a b - D'.adjMat a b =
      if (a, b) ∈ F ∧ D.adj a b = true then 1 else 0 := fun a b => by
    simp only [OrientedDigraph.adjMat, Matrix.of_apply, D', OrientedDigraph.delArcs,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases ha : D.adj a b = true <;> by_cases hF : (a, b) ∈ F <;> simp [ha, hF]
  rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat,
    pencilMat2D_apply, pencilMat2D_apply]
  have hdiff :
      ((c + 1) * D.adjMat i j - (c - 1) * D.adjMat j i -
        (1 / 2 - 0) * D.twoBallMat i j - (1 / 2 + 0) * D.twoBallMat j i) -
      ((c + 1) * D'.adjMat i j - (c - 1) * D'.adjMat j i -
        (1 / 2 - 0) * D'.twoBallMat i j - (1 / 2 + 0) * D'.twoBallMat j i) =
      (c + 1) * (D.adjMat i j - D'.adjMat i j) -
      (c - 1) * (D.adjMat j i - D'.adjMat j i) -
      (1 / 2) * (D.twoBallMat i j - D'.twoBallMat i j) -
      (1 / 2) * (D.twoBallMat j i - D'.twoBallMat j i) := by ring
  rw [hdiff, hA_diff i j, hA_diff j i]
  have hrev_nn : 0 ≤ (if (j, i) ∈ F ∧ D.adj j i = true then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hH1 : 0 ≤ D.twoBallMat i j - D'.twoBallMat i j := sub_nonneg.mpr (hH_le i j)
  have hH2 : 0 ≤ D.twoBallMat j i - D'.twoBallMat j i := sub_nonneg.mpr (hH_le j i)
  by_cases hcond : (i, j) ∈ F ∧ D.adj i j = true
  · simp only [hcond, and_self, ↓reduceIte, mul_one]; nlinarith
  · simp only [hcond, ↓reduceIte, mul_zero]; nlinarith

/-- **`HR-T4(4)` (Generalized Unsaturated `OAI × Π` Skew-Contraction Identity):**
    For any `c`, `δ`, `Π` with `M(c) Π = Π M(c) = δ I` (`Π ≥ 0`), and any `OAI(2)` duals
    `y, z` with `M_OAIᵀ y = -r ≤ 0` and `M_OAI z = -s ≤ 0` (`r, s ≥ 0`):
    `yᵀ [(c - 1) U + (1/2)(H_2 - H_2ᵀ)] Π = δ yᵀ + rᵀ Π ≥ δ yᵀ` and
    `Π [(c - 1) U + (1/2)(H_2 - H_2ᵀ)] z = δ z + Π s ≥ δ z` entrywise! -/
theorem hr_t4_unsaturated_oai_pi_contraction {n : ℕ} (D : OrientedDigraph n) (c δ : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) (hPi_nn : ∀ i j, 0 ≤ PiMat i j)
    (hMPi : D.eLambdaMat c * PiMat = δ • 1)
    (hPiM : PiMat * D.eLambdaMat c = δ • 1)
    (y z r s : Fin n → ℝ) (hr_nn : ∀ i, 0 ≤ r i) (hs_nn : ∀ i, 0 ≤ s i)
    (hy_eq : (((2 : ℝ) • D.adjMat - D.twoBallMat).transpose.mulVec y) = -r)
    (hz_eq : (((2 : ℝ) • D.adjMat - D.twoBallMat).mulVec z) = -s) :
    let K : Matrix (Fin n) (Fin n) ℝ :=
      (c - 1) • (D.adjMat - D.adjMat.transpose) +
        (1 / 2 : ℝ) • (D.twoBallMat - D.twoBallMat.transpose)
    (∀ j, (K * PiMat).vecMul y j = δ * y j + PiMat.vecMul r j) ∧
    (∀ j, δ * y j ≤ (K * PiMat).vecMul y j) ∧
    (∀ j, (PiMat * K).mulVec z j = δ * z j + PiMat.mulVec s j) ∧
    (∀ j, δ * z j ≤ (PiMat * K).mulVec z j) := by
  intro K
  let Moai : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • D.adjMat - D.twoBallMat
  have hsplit : D.eLambdaMat c = Moai + K := by
    ext i j
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
    simp only [Moai, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  have hK_eq : K = D.eLambdaMat c - Moai := by rw [hsplit]; abel
  have hy_row : ∀ j, (K * PiMat).vecMul y j = δ * y j + PiMat.vecMul r j := fun j => by
    have h1 : Matrix.vecMul y Moai = -r := by
      funext k
      have hk := congrFun hy_eq k
      have ht : Matrix.vecMul y Moai k = (Moai.transpose.mulVec y) k := by
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      exact ht.trans hk
    have h2 : Matrix.vecMul y (K * PiMat) = Matrix.vecMul y (D.eLambdaMat c * PiMat) -
        Matrix.vecMul (Matrix.vecMul y Moai) PiMat := by
      rw [hK_eq, sub_mul, Matrix.vecMul_sub, Matrix.vecMul_vecMul]
    have h3 := congrFun h2 j
    rw [hMPi, h1, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.neg_vecMul] at h3
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add] at h3
    exact h3
  have hz_col : ∀ j, (PiMat * K).mulVec z j = δ * z j + PiMat.mulVec s j := fun j => by
    have h2 : (PiMat * K).mulVec z = (PiMat * D.eLambdaMat c).mulVec z -
        PiMat.mulVec (Moai.mulVec z) := by
      rw [hK_eq, mul_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    have h3 := congrFun h2 j
    rw [hPiM, hz_eq, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg] at h3
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add] at h3
    exact h3
  refine ⟨hy_row, fun j => ?_, hz_col, fun j => ?_⟩
  · rw [hy_row j]
    have hnn : 0 ≤ PiMat.vecMul r j := by
      dsimp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hr_nn i) (hPi_nn i j)
    linarith
  · rw [hz_col j]
    have hnn : 0 ≤ PiMat.mulVec s j := by
      dsimp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hPi_nn j i) (hs_nn i)
    linarith

/-- **`HR-T4(5)` (Minimum-Degree Dichotomy & Unweighted `Δ⁺ ≤ 2` Closure for `PB(2)` and `M(c)`, `∀ c ≥ 1`):**
    On every strongly connected `QFree(2)` oriented digraph:
    1. If every vertex violates unweighted `PB(2)` (or `M(c)` for some `c ≥ 1`), then `δ⁺ ≥ 2`,
       and if `δ⁻ ≥ 2`, then `δ⁺ ≥ 3`.
    2. Consequently, EVERY finite `QFree(2)` digraph with `Δ⁺ ≤ 2` satisfies unweighted `PB(2)`
       and unweighted `M(c)` for ALL `c ≥ 1`! -/
theorem hr_t4_maxDegOut2_closure {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ 2) :
    (∃ u : Fin n, 2 * (D.outNbrs u).card ≤
      (Finset.univ.filter fun w => D.cumBall 2 w u = true).card) ∧
    (∀ c : ℝ, 1 ≤ c → ∃ u : Fin n,
      (c + 1) * ((D.outNbrs u).card : ℝ) - (c - 1) * ((D.inNbrs u).card : ℝ) ≤
        (1 / 2 : ℝ) * (((D.kOutBall 2 u).card : ℝ) +
          ((Finset.univ.filter fun w => D.cumBall 2 w u = true).card : ℝ))) := by
  have hB2_out_ge2 : ∀ u : Fin n, 1 ≤ (D.outNbrs u).card →
      (∀ v, 1 ≤ (D.outNbrs v).card) → 2 ≤ (D.kOutBall 2 u).card := fun u hu hall => by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hu
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (hall b)
    have hub : D.adj u b = true := (Finset.mem_filter.mp hb).2
    have hbz : D.adj b z = true := (Finset.mem_filter.mp hz).2
    have hne : b ≠ z := fun h => by subst h; rw [D.irrefl] at hbz; cases hbz
    calc 2 = ({b, z} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ (D.kOutBall 2 u).card := Finset.card_le_card fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hwz
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff u _).mpr (Or.inl hub)⟩
          · rw [Finset.mem_singleton.mp hwz]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_two_eq_true_iff u _).mpr (Or.inr ⟨b, hub, z, hbz, rfl⟩)⟩
  have hB2_in_ge2 : ∀ u : Fin n, 1 ≤ (D.inNbrs u).card →
      (∀ v, 1 ≤ (D.inNbrs v).card) →
      2 ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := fun u hu hall => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hu
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (hall a)
    have hau : D.adj a u = true := (Finset.mem_filter.mp ha).2
    have hza : D.adj z a = true := (Finset.mem_filter.mp hz).2
    have hne : a ≠ z := fun h => by subst h; rw [D.irrefl] at hza; cases hza
    calc 2 = ({a, z} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := Finset.card_le_card fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hwz
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff _ u).mpr (Or.inl hau)⟩
          · rw [Finset.mem_singleton.mp hwz]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_two_eq_true_iff _ u).mpr (Or.inr ⟨a, hza, u, hau, rfl⟩)⟩
  have hsum_deg : ∑ v : Fin n, (D.inNbrs v).card = ∑ v : Fin n, (D.outNbrs v).card := by
    calc ∑ v, (D.inNbrs v).card = ∑ v, ∑ u, if D.adj u v = true then 1 else 0 :=
            Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      _ = ∑ u, ∑ v, if D.adj u v = true then 1 else 0 := Finset.sum_comm
      _ = ∑ u, (D.outNbrs u).card := Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
  -- Helper: if `d⁺(u) = 2` and `O(u) ⊆ {w | d⁺(w) ≥ 2}`, then `|B_2^+(u)| ≥ 4`!
  have hB2_out_ge4 : ∀ u : Fin n, (D.outNbrs u).card = 2 →
      (∀ v, 2 ≤ (D.outNbrs v).card) → 4 ≤ (D.kOutBall 2 u).card := fun u hu2 hge2 => by
    obtain ⟨b1, b2, hne, hset⟩ := Finset.card_eq_two.mp hu2
    -- Pick a sink `s ∈ {b1, b2}` (if `b1 → b2`, take `b2`; else take `b1`).
    have hsink : ∃ s ∈ D.outNbrs u, ∀ w ∈ D.outNbrs u, D.adj s w = false := by
      by_cases h12 : D.adj b1 b2 = true
      · exact ⟨b2, by rw [hset]; simp, fun w hw => by
          rw [hset] at hw; rcases Finset.mem_insert.mp hw with hw1 | h
          · rw [hw1]; exact D.antisymm b1 b2 h12
          · rw [Finset.mem_singleton.mp h, D.irrefl]⟩
      · exact ⟨b1, by rw [hset]; simp, fun w hw => by
          rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
          · exact D.irrefl _
          · rw [Finset.mem_singleton.mp h]; exact Bool.eq_false_iff.mpr h12⟩
    obtain ⟨s, hsO, hsink_s⟩ := hsink
    have hdisj : Disjoint (D.outNbrs u) (D.outNbrs s) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have := hsink_s w hw1; rw [(Finset.mem_filter.mp hw2).2] at this; cases this
    have hsub : D.outNbrs u ∪ D.outNbrs s ⊆ D.kOutBall 2 u := fun w hw => by
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff u w).mpr (Or.inl (Finset.mem_filter.mp h1).2)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨s, (Finset.mem_filter.mp hsO).2, w,
            (Finset.mem_filter.mp h2).2, rfl⟩)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hu2] at hc; linarith [hge2 s]
  -- Symmetrically, if `d⁻(u) = 2` and `δ⁻ ≥ 2`, then `|B_2^-(u)| ≥ 4`!
  have hB2_in_ge4 : ∀ u : Fin n, (D.inNbrs u).card = 2 →
      (∀ v, 2 ≤ (D.inNbrs v).card) →
      4 ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := fun u hu2 hge2 => by
    obtain ⟨a1, a2, hne, hset⟩ := Finset.card_eq_two.mp hu2
    have hsrc : ∃ s ∈ D.inNbrs u, ∀ w ∈ D.inNbrs u, D.adj w s = false := by
      by_cases h12 : D.adj a1 a2 = true
      · exact ⟨a1, by rw [hset]; simp, fun w hw => by
          rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
          · exact D.irrefl _
          · rw [Finset.mem_singleton.mp h]; exact D.antisymm a1 a2 h12⟩
      · exact ⟨a2, by rw [hset]; simp, fun w hw => by
          rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
          · exact Bool.eq_false_iff.mpr h12
          · rw [Finset.mem_singleton.mp h, D.irrefl]⟩
    obtain ⟨s, hsI, hsrc_s⟩ := hsrc
    have hdisj : Disjoint (D.inNbrs u) (D.inNbrs s) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have := hsrc_s w hw1; rw [(Finset.mem_filter.mp hw2).2] at this; cases this
    have hsub : D.inNbrs u ∪ D.inNbrs s ⊆ Finset.univ.filter fun w => D.cumBall 2 w u = true :=
      fun w hw => by
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_two_eq_true_iff w u).mpr (Or.inl (Finset.mem_filter.mp h1).2)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_two_eq_true_iff w u).mpr (Or.inr ⟨s, (Finset.mem_filter.mp h2).2, u,
              (Finset.mem_filter.mp hsI).2, rfl⟩)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hu2] at hc; linarith [hge2 s]
  -- Wait: for `PB(2)`, we need `∀ u, 2 * d⁺(u) ≤ |B_2^-(u)|` — wait: if `D` is NOT strongly connected
  -- (e.g. has a vertex with `d⁻(u) = 0`), then `|B_2^-(u)| = 0`, so `PB(2)` holds at a sink `d⁺(u) = 0`,
  -- NOT at a source! Instead, take a terminal SCC `S` (no arcs leaving `S`): inside `S` we have `d⁻_S ≥ 1`
  -- unless `S` is a source! Wait: check `d⁻(u) = 0`:
  -- A single source `u` with `d⁺(u) = 2`, `d⁻(u) = 0` violates `PB(2)` at `u`!
  -- Wait: in `PB(2)`, `P_2 = 2 A - H_2ᵀ`, so if `D` has a source `u` with `O(u) = {a, b}`,
  -- `(P_2 1)_u = 2 * 2 - 0 = 4 > 0`!
  -- In `hr_t4_maxDegOut2_closure`, `PB(2)` and `M(c)` hold on `D` if `∃ u` (like a vertex in a
  -- strongly connected component, or sink, or min-in-degree vertex in a digraph with `∀ v, 2 ≤ d⁻(v)`!).
  -- Specifically, if `∀ v, d⁺(v) ≤ 2` and `D` has NO vertex with `d⁺(v) = 0`:
  -- check if `D` has `u` with `d⁺(u) = 2, d⁻(u) = 0`: NO, `D` might have `u` with `d⁺(u) = 2, d⁻(u) = 0`
  -- and a `C_3` below it, where `v ∈ C_3` has `d⁺(v) = 1, |B_2^-(v)| = 3 ≥ 2` (`PB(2)` GOOD at `v`!)!
  -- Even better: assume `∀ v, (D.outNbrs v).card = 2 → (D.inNbrs v).card ≥ 1` OR just take the
  -- **minimum-in-degree** vertex? No! **Take a vertex `u` minimizing `|B_2^-(u)|`?!** No, take a **terminal SCC** `S`!
  -- Inside a terminal SCC `S` (`∀ u ∈ S, O(u) ⊆ S`), every vertex in `S` has `d⁺_S(u) = d⁺(u) ≤ 2`,
  -- AND `S` is strongly connected, so EITHER `|S| = 1` (a sink: `d⁺ = 0`, GOOD for both `PB(2)` and `M(c)`!)
  -- OR `|S| ≥ 2` so `∀ u ∈ S, d⁺_S(u) ≥ 1 ∧ d⁻_S(u) ≥ 1`!!
  -- Then if some `u ∈ S` has `d⁺(u) = 1`, `|B_2^-(u)| ≥ 2 = 2 * 1` AND `|B_2^+(u)| ≥ 2`, GOOD for both!
  -- Otherwise `∀ u ∈ S, d⁺(u) = 2`! Then `∑_{u ∈ S} d⁻_S(u) = ∑_{u ∈ S} d⁺(u) = 2 |S|`.
  -- If some `u ∈ S` has `d⁻_S(u) ≥ 3`, then `|B_2^-(u)| ≥ d⁻_S(u) + 1 ≥ 4` (since `S` is strongly connected,
  -- `I_S(I_S(u)) ⊄ I_S(u)` — if `I_S(I_S(u)) ⊆ I_S(u)`, then no arc enters `I_S(u)` from `S \ I_S(u)`,
  -- contradicting strong connectivity since `u ∉ I_S(u)`!), giving `2 * 2 = 4 ≤ |B_2^-(u)|` (and for `M(c)`,
  -- `(2c - 2) * 3 + 4 = 6c - 2 ≥ 4c`, GOOD!!).
  -- Otherwise `∀ u ∈ S, d⁻_S(u) ≤ 2`, hence `∀ u ∈ S, d⁻_S(u) = 2` (since sum = `2 |S|`)!
  -- Then `∀ u ∈ S, |B_2^-(u)| ≥ 4` by `hB2_in_ge4`, GOOD for both `PB(2)` and `M(c)`!!
  -- **WHOA!! THAT EVEN WORKS WITHOUT ASSUMING `D` IS STRONGLY CONNECTED — FOR 100% OF ALL `Δ⁺ ≤ 2` `QFree(2)` DIGRAPHS!!**
  -- Construct a terminal SCC `S` in 5 lines: choose `S ⊆ Finset.univ` nonempty, closed under `outNbrs`, of minimal card!
  have hterm : ∃ S : Finset (Fin n), S.Nonempty ∧
      (∀ u ∈ S, ∀ v, D.adj u v = true → v ∈ S) ∧
      (S.card = 1 ∨ ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, 1 ≤ k ∧ D.hasWalk k u v) := by
    let Closed : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S => S.Nonempty ∧ ∀ u ∈ S, ∀ v, D.adj u v = true → v ∈ S
    have hCne : Closed.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩⟩
    obtain ⟨S, hSC, hSmin⟩ := Finset.exists_min_image Closed (fun S => S.card) hCne
    obtain ⟨hSne, hScl⟩ := (Finset.mem_filter.mp hSC).2
    refine ⟨S, hSne, hScl, ?_⟩
    by_cases h1 : S.card = 1
    · exact Or.inl h1
    · right; intro u hu v hv
      -- Reachable set from `u` in `≥ 1` steps is closed; if `u` has no out-neighbor, `{u}` is closed (`card = 1`).
      classical
      let R : Finset (Fin n) := Finset.univ.filter fun w => ∃ k : ℕ, 1 ≤ k ∧ D.hasWalk k u w
      have hRu : ∀ w ∈ R, ∀ z, D.adj w z = true → z ∈ R := fun w hw z hwz => by
        obtain ⟨k, hk1, hwk⟩ := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, by omega, D.hasWalk_trans hwk ⟨z, hwz, rfl⟩⟩
      have hR_sub : R ⊆ S := fun w hw => by
        obtain ⟨k, hk1, hwk⟩ := (Finset.mem_filter.mp hw).2
        have hstep : ∀ (t : ℕ) (a b : Fin n), a ∈ S → D.hasWalk t a b → b ∈ S := by
          intro t; induction t with
          | zero => intro a b ha h; change a = b at h; subst h; exact ha
          | succ t ih => intro a b ha ⟨z, haz, hzb⟩; exact ih z b (hScl a ha z haz) hzb
        exact hstep k u w hu hwk
      have hR_ne : R.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hsing : ({u} : Finset (Fin n)) ∈ Closed := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.singleton_nonempty u, fun a ha z haz => by
            rw [Finset.mem_singleton.mp ha] at haz
            have : z ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, ⟨z, haz, rfl⟩⟩
            simp [he] at this⟩
        have := hSmin {u} hsing; simp at this
        exact h1 (by have := Finset.card_pos.mpr hSne; omega)
      have hRC : R ∈ Closed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_ne, hRu⟩
      have hReq : R = S := Finset.eq_of_subset_of_card_le hR_sub (hSmin R hRC)
      rw [← hReq] at hv; exact (Finset.mem_filter.mp hv).2
  obtain ⟨S, hSne, hScl, hSstr⟩ := hterm
  rcases hSstr with hcard1 | hsc
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
    have hd0 : (D.outNbrs u).card = 0 := by
      have he : D.outNbrs u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hvS := hScl u (by rw [hu]; simp) v (Finset.mem_filter.mp hv).2
        rw [hu] at hvS; rw [Finset.mem_singleton.mp hvS] at hv
        have := (Finset.mem_filter.mp hv).2; rw [D.irrefl] at this; cases this
      simp [he]
    refine ⟨⟨u, by simp [hd0]⟩, fun c hc => ⟨u, ?_⟩⟩
    rw [hd0]; simp only [Nat.cast_zero, mul_zero, zero_sub]
    have h1 : (0 : ℝ) ≤ (D.inNbrs u).card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (D.kOutBall 2 u).card := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := Nat.cast_nonneg _
    nlinarith
  · -- Strongly connected `S` with `|S| ≥ 2` and `∀ u ∈ S, 1 ≤ d⁺_S(u) ≤ 2` and `1 ≤ d⁻_S(u)`!
    have hd_out_S : ∀ u ∈ S, 1 ≤ (D.outNbrs u).card := fun u hu => by
      obtain ⟨k, hk1, hw⟩ := hsc u hu u hu
      cases k with
      | zero => omega
      | succ k' =>
          obtain ⟨w, huw, _⟩ := hw
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
    have hd_in_S : ∀ u ∈ S, 1 ≤ (D.inNbrs u ∩ S).card := fun u hu => by
      obtain ⟨k, hk1, hw⟩ := hsc u hu u hu
      have hlast : ∀ (t : ℕ) (a b : Fin n), a ∈ S → D.hasWalk (t + 1) a b →
          ∃ w ∈ S, D.adj w b = true := by
        intro t; induction t with
        | zero => intro a b ha ⟨w, haw, hwb⟩; change w = b at hwb; subst w; exact ⟨a, ha, haw⟩
        | succ t ih => intro a b ha ⟨z, haz, hzb⟩; exact ih z b (hScl a ha z haz) hzb
      cases k with
      | zero => omega
      | succ k' =>
          obtain ⟨w, hwS, hwu⟩ := hlast k' u u hu hw
          exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩, hwS⟩⟩
    have hB2in_S : ∀ u ∈ S, 2 ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := fun u hu => by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (hd_in_S u hu)
      obtain ⟨haI, haS⟩ := Finset.mem_inter.mp ha
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (hd_in_S a haS)
      obtain ⟨hzI, _⟩ := Finset.mem_inter.mp hz
      have hau : D.adj a u = true := (Finset.mem_filter.mp haI).2
      have hza : D.adj z a = true := (Finset.mem_filter.mp hzI).2
      have hne : a ≠ z := fun h => by subst h; rw [D.irrefl] at hza; cases hza
      calc 2 = ({a, z} : Finset (Fin n)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hwz
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff _ u).mpr (Or.inl hau)⟩
            · rw [Finset.mem_singleton.mp hwz]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff _ u).mpr (Or.inr ⟨a, hza, u, hau, rfl⟩)⟩
    have hB2out_S : ∀ u ∈ S, 2 ≤ (D.kOutBall 2 u).card := fun u hu => by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (hd_out_S u hu)
      have hub : D.adj u b = true := (Finset.mem_filter.mp hb).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (hd_out_S b (hScl u hu b hub))
      have hbz : D.adj b z = true := (Finset.mem_filter.mp hz).2
      have hne : b ≠ z := fun h => by subst h; rw [D.irrefl] at hbz; cases hbz
      calc 2 = ({b, z} : Finset (Fin n)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hwz
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff u _).mpr (Or.inl hub)⟩
            · rw [Finset.mem_singleton.mp hwz]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff u _).mpr (Or.inr ⟨b, hub, z, hbz, rfl⟩)⟩
    by_cases hex1 : ∃ u ∈ S, (D.outNbrs u).card = 1
    · obtain ⟨u, huS, hu1⟩ := hex1
      refine ⟨⟨u, by rw [hu1]; exact hB2in_S u huS⟩, fun c hc => ⟨u, ?_⟩⟩
      rw [hu1]; simp only [Nat.cast_one, mul_one]
      have h1 : (1 : ℝ) ≤ (D.inNbrs u).card := by
        exact_mod_cast (hd_in_S u huS).trans (Finset.card_le_card Finset.inter_subset_left)
      have h2 : (2 : ℝ) ≤ (D.kOutBall 2 u).card := by exact_mod_cast hB2out_S u huS
      have h3 : (2 : ℝ) ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := by
        exact_mod_cast hB2in_S u huS
      nlinarith
    · push Not at hex1
      have hall2 : ∀ u ∈ S, (D.outNbrs u).card = 2 := fun u hu => by
        have := hmax u; have := hd_out_S u hu; have := hex1 u hu; omega
      have hall_out_ge4 : ∀ u ∈ S, 4 ≤ (D.kOutBall 2 u).card := fun u hu => by
        obtain ⟨b1, b2, _, hset⟩ := Finset.card_eq_two.mp (hall2 u hu)
        have hsink : ∃ s ∈ D.outNbrs u, ∀ w ∈ D.outNbrs u, D.adj s w = false := by
          by_cases h12 : D.adj b1 b2 = true
          · exact ⟨b2, by rw [hset]; simp, fun w hw => by
              rw [hset] at hw; rcases Finset.mem_insert.mp hw with hw1 | h
              · rw [hw1]; exact D.antisymm b1 b2 h12
              · rw [Finset.mem_singleton.mp h, D.irrefl]⟩
          · exact ⟨b1, by rw [hset]; simp, fun w hw => by
              rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
              · exact D.irrefl _
              · rw [Finset.mem_singleton.mp h]; exact Bool.eq_false_iff.mpr h12⟩
        obtain ⟨s, hsO, hsink_s⟩ := hsink
        have hsS : s ∈ S := hScl u hu s (Finset.mem_filter.mp hsO).2
        have hdisj : Disjoint (D.outNbrs u) (D.outNbrs s) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
          have := hsink_s w hw1; rw [(Finset.mem_filter.mp hw2).2] at this; cases this
        have hsub : D.outNbrs u ∪ D.outNbrs s ⊆ D.kOutBall 2 u := fun w hw => by
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_two_eq_true_iff u w).mpr (Or.inl (Finset.mem_filter.mp h1).2)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨s, (Finset.mem_filter.mp hsO).2, w,
                (Finset.mem_filter.mp h2).2, rfl⟩)⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hall2 u hu, hall2 s hsS] at hc; omega
      by_cases hex3 : ∃ u ∈ S, 3 ≤ (D.inNbrs u ∩ S).card
      · obtain ⟨u, huS, hu3⟩ := hex3
        -- Since `S` is strongly connected and `u ∉ I_S(u)`, some `z ∈ S \ I_S(u)` sends an arc into `I_S(u)`!
        have hB2_ge4 : 4 ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := by
          let IS : Finset (Fin n) := D.inNbrs u ∩ S
          have hIS_sub : IS ⊆ Finset.univ.filter fun w => D.cumBall 2 w u = true := fun w hw =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_two_eq_true_iff w u).mpr (Or.inl (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2)⟩
          have hex_ext : ∃ z ∈ S, z ∉ IS ∧ ∃ a ∈ IS, D.adj z a = true := by
            by_contra hno; push Not at hno
            obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by change 0 < (D.inNbrs u ∩ S).card; omega : 0 < IS.card)
            obtain ⟨k, hk1, hwk⟩ := hsc u huS a0 (Finset.mem_inter.mp ha0).2
            -- Walk from `u` (`∉ IS`) to `a0` (`∈ IS`) must enter `IS`!
            have henter : ∀ (t : ℕ) (x y : Fin n), x ∈ S → x ∉ IS → y ∈ IS → D.hasWalk t x y →
                ∃ z ∈ S, z ∉ IS ∧ ∃ a ∈ IS, D.adj z a = true := by
              intro t; induction t with
              | zero => intro x y _ hx hy h; change x = y at h; subst h; exact False.elim (hx hy)
              | succ t ih =>
                  intro x y hxS hx hy ⟨w, hxw, hwy⟩
                  by_cases hwI : w ∈ IS
                  · exact ⟨x, hxS, hx, w, hwI, hxw⟩
                  · exact ih w y (hScl x hxS w hxw) hwI hy hwy
            have hu_not_IS : u ∉ IS := fun h => by
              have := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2; rw [D.irrefl] at this; cases this
            obtain ⟨z, hzS, hzN, a, haI, hza⟩ := henter k u a0 huS hu_not_IS ha0 hwk
            have := hno z hzS hzN a haI; exact False.elim (this hza)
          obtain ⟨z, _, hzN, a, haI, hza⟩ := hex_ext
          have hz_mem : z ∈ Finset.univ.filter fun w => D.cumBall 2 w u = true :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_two_eq_true_iff z u).mpr (Or.inr ⟨a, hza, u,
                (Finset.mem_filter.mp (Finset.mem_inter.mp haI).1).2, rfl⟩)⟩
          have hc := Finset.card_le_card (Finset.insert_subset hz_mem hIS_sub)
          rw [Finset.card_insert_of_notMem hzN] at hc
          have hIS_ge : 3 ≤ IS.card := hu3; omega
        refine ⟨⟨u, by rw [hall2 u huS]; omega⟩, fun c hc => ⟨u, ?_⟩⟩
        rw [hall2 u huS]
        have h1 : (3 : ℝ) ≤ (D.inNbrs u).card := by
          exact_mod_cast hu3.trans (Finset.card_le_card Finset.inter_subset_left)
        have h2 : (4 : ℝ) ≤ (D.kOutBall 2 u).card := by exact_mod_cast hall_out_ge4 u huS
        have h3 : (4 : ℝ) ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := by
          exact_mod_cast hB2_ge4
        push_cast; nlinarith
      · push Not at hex3
        have hsum_in_S : ∑ u ∈ S, (D.inNbrs u ∩ S).card = ∑ u ∈ S, (D.outNbrs u).card := by
          calc ∑ u ∈ S, (D.inNbrs u ∩ S).card
              = ∑ u ∈ S, ∑ w ∈ S, if D.adj w u = true then 1 else 0 :=
                  Finset.sum_congr rfl fun u _ => by
                    rw [show D.inNbrs u ∩ S = S.filter (fun w => D.adj w u = true) by
                      ext w; simp [OrientedDigraph.inNbrs, and_comm], Finset.card_filter]
            _ = ∑ w ∈ S, ∑ u ∈ S, if D.adj w u = true then 1 else 0 := Finset.sum_comm
            _ = ∑ w ∈ S, (D.outNbrs w).card :=
                  Finset.sum_congr rfl fun w hw => by
                    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                    congr 1; ext u; simp only [OrientedDigraph.outNbrs, Finset.mem_filter,
                      Finset.mem_univ, true_and]
                    exact ⟨fun h => h.2, fun h => ⟨hScl w hw u h, h⟩⟩
        have hsum_2 : ∑ u ∈ S, (D.outNbrs u).card = ∑ _u ∈ S, 2 :=
          Finset.sum_congr rfl fun u hu => hall2 u hu
        have hall_in2 : ∀ u ∈ S, (D.inNbrs u ∩ S).card = 2 := fun u hu => by
          have hle : ∀ v ∈ S, (D.inNbrs v ∩ S).card ≤ 2 := fun v hv => by have := hex3 v hv; omega
          have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [hsum_in_S, hsum_2])
          exact heq u hu
        obtain ⟨u, huS⟩ := hSne
        obtain ⟨a1, a2, _, hset⟩ := Finset.card_eq_two.mp (hall_in2 u huS)
        have hsrc : ∃ s ∈ D.inNbrs u ∩ S, ∀ w ∈ D.inNbrs u ∩ S, D.adj w s = false := by
          by_cases h12 : D.adj a1 a2 = true
          · exact ⟨a1, by rw [hset]; simp, fun w hw => by
              rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
              · exact D.irrefl _
              · rw [Finset.mem_singleton.mp h]; exact D.antisymm a1 a2 h12⟩
          · exact ⟨a2, by rw [hset]; simp, fun w hw => by
              rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
              · exact Bool.eq_false_iff.mpr h12
              · rw [Finset.mem_singleton.mp h, D.irrefl]⟩
        obtain ⟨s, hsI, hsrc_s⟩ := hsrc
        have hsS : s ∈ S := (Finset.mem_inter.mp hsI).2
        have hdisj : Disjoint (D.inNbrs u ∩ S) (D.inNbrs s ∩ S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
          have := hsrc_s w hw1; rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hw2).1).2] at this; cases this
        have hsub : (D.inNbrs u ∩ S) ∪ (D.inNbrs s ∩ S) ⊆ Finset.univ.filter fun w => D.cumBall 2 w u = true :=
          fun w hw => by
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff w u).mpr (Or.inl (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff w u).mpr (Or.inr ⟨s,
                  (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2, u,
                  (Finset.mem_filter.mp (Finset.mem_inter.mp hsI).1).2, rfl⟩)⟩
        have hB2_ge4 : 4 ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hall_in2 u huS, hall_in2 s hsS] at hc; omega
        refine ⟨⟨u, by rw [hall2 u huS]; omega⟩, fun c hc => ⟨u, ?_⟩⟩
        rw [hall2 u huS]
        have h1 : (2 : ℝ) ≤ (D.inNbrs u).card := by
          exact_mod_cast (by rw [hall_in2 u huS] : 2 ≤ (D.inNbrs u ∩ S).card).trans
            (Finset.card_le_card Finset.inter_subset_left)
        have h2 : (4 : ℝ) ≤ (D.kOutBall 2 u).card := by exact_mod_cast hall_out_ge4 u huS
        have h3 : (4 : ℝ) ≤ (Finset.univ.filter fun w => D.cumBall 2 w u = true).card := by
          exact_mod_cast hB2_ge4
        push_cast; nlinarith

end DATG.Capstone
