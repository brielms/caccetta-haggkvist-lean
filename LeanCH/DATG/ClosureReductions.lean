/-
  LeanCH/DATG/ClosureReductions.lean
  Stage `§5.17` Pure-`CH`-Closure Modular Leaf Module #1:
  - **Part 1 — Unrestricted `CH(4)` via `E_1` (`2 E_1 = 4 A - H_2 - H_2ᵀ` on `QFree(4)`):**
    `qfree4_two_e1_ge_b4_sub_one`, `qfree4_e1_primal_implies_row_le_one`,
    `qfree4_e1_dual_implies_row_le_one`, `qfree4_e1_le_zero_implies_weightedAllQCH4`,
    `qfree4_e1_le_zero_implies_literalCH4`, and `qfree4_e1_dual_le_zero_implies_literalCH4`.
  - **Part 2 — Signed-Energy Bisection Cut Bridge (`Shot #2 §5`):**
    `signed_bisection_cut_implies_exchange_ineq`,
    `signed_bisection_cut_implies_mC_nonpos`,
    `unweighted_bisection_cut_implies_mC_nonpos`,
    and immediate corollaries closing unrestricted `LiteralCH3` (`c = 3/2`) and
    unrestricted `LiteralAllQCH 4` (`c = 1`).
  - **Part 3 — Unweighted Single-Vertex Balance Reduction (`Shot #2 §4`):**
    `unweighted_single_vertex_CH3_reduction` (rank-free `M(3/2) 1 = 2 e_r` on `QFree(3)` ⇒ `LiteralCH3`),
    `unweighted_single_vertex_CH4_reduction` (`M(1) 1 = 2 e_r ∧ det M(1) ≠ 0` on `QFree(4)` ⇒ `LiteralAllQCH 4`).
  - **Part 4 — Sylvester Jacobian Bridge & Tournament/`C_DD` Weighted `M-EQC2` (`Astra v11 Thms A, B`):**
    `sylvester_jacobian_injective_implies_two_arc_le_twoBall`,
    `sylvester_jacobian_injective_on_qfree4_implies_weightedEulerianCH4`,
    `weighted_peeling_dom_poset`, `weighted_meqc2_cdd`, and `weighted_meqc2_all_tournaments`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.SkewPencilAndDeletion
import LeanCH.DATG.MEQC2AndLinialShoshani
import LeanCH.DATG.HalfRadius
import LeanCH.DATG.AutoReversalL02

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.17A. Pure-`CH` Closure Reductions (`E_1`, Bisection Cut, Single-Vertex
            Balance `M(c) 1 = 2 e_r`, Sylvester Jacobian, & `C_DD` `M-EQC2`)
    ========================================================================== -/

/-! ### Part 0 — Compact Reusable Helpers (Minimax, Blowup `H_2`, & Positivity) -/

/-- General finite matrix-game minimax: for any `M : Matrix (Fin n) (Fin n) ℝ` (`n > 0`),
    either `∃ x ∈ Δ_n, ∀ i, 0 < (M x)_i` or `∃ y ∈ Δ_n, ∀ j, (Mᵀ y)_j ≤ 0`. -/
lemma exists_dual_or_strict_primal {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧ ∀ j, (M.transpose.mulVec y) j ≤ 0) ∨
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧ ∀ i, 0 < (M.mulVec x) i) := by
  let Δ : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  let K : Set (Fin n → ℝ) := {u | ∃ p ∈ Δ, ∀ j, ∑ i, p i * M i j ≤ u j}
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
    have hL : Filter.Tendsto (fun m => ∑ i, ps (φ m) i * M i j) Filter.atTop (nhds (∑ i, p i * M i j)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (M i j)
    have hR : Filter.Tendsto (fun m => us (φ m) j) Filter.atTop (nhds (u j)) :=
      (tendsto_pi_nhds.mp hlim j).comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hps_le (φ m) j)
  by_cases h0 : (0 : Fin n → ℝ) ∈ K
  · left
    obtain ⟨y, ⟨hy_nn, hy_sum⟩, hy_le⟩ := h0
    refine ⟨y, hy_nn, hy_sum, fun j => ?_⟩
    have h := hy_le j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h
  · right
    obtain ⟨f, c, hsep_pt, hsep_K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed h0
    rw [map_zero] at hsep_pt
    let r : Fin n → ℝ := fun j => f (Pi.single j 1)
    have hf_eq : ∀ v : Fin n → ℝ, f v = ∑ j, v j * r j := fun v => by
      have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [r, smul_eq_mul]
    have hp_mem : ∀ i : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ Δ := fun i =>
      ⟨fun k => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have hsingle : ∀ i j, ∑ k, (Pi.single i (1 : ℝ) : Fin n → ℝ) k * M k j = M i j := fun i j => by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    have hr_nn : ∀ j : Fin n, 0 ≤ r j := fun j => by
      by_contra hneg; push Not at hneg
      let i0 : Fin n := ⟨0, hn⟩
      let s : ℝ := max 0 ((f (fun k => M i0 k) - c) / (-r j)) + 1
      have hs_nn : 0 ≤ s := by dsimp [s]; positivity
      have hgt := hsep_K (fun k => M i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k)
        ⟨Pi.single i0 1, hp_mem i0, fun k => by
          rw [hsingle i0 k]
          have hpk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          linarith [mul_nonneg hs_nn hpk]⟩
      have hf_add : f (fun k => M i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          f (fun k => M i0 k) + s * r j := by
        rw [hf_eq, hf_eq]
        have h1 : r j = ∑ k, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k := by
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        calc ∑ k, (M i0 k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) * r k
            = (∑ k, M i0 k * r k) + s * (∑ k, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [← h1]
      rw [hf_add] at hgt
      have hsm : (f (fun k => M i0 k) - c) / (-r j) < s := by
        dsimp [s]; linarith [le_max_right 0 ((f (fun k => M i0 k) - c) / (-r j))]
      have hmul := mul_lt_mul_of_pos_right hsm (by linarith : 0 < -r j)
      rw [div_mul_cancel₀ _ (by linarith : -r j ≠ 0)] at hmul
      linarith
    have hMr_pos : ∀ i : Fin n, 0 < ∑ j, M i j * r j := fun i => by
      have hgt := hsep_K (fun k => M i k) ⟨Pi.single i 1, hp_mem i, fun k => by rw [hsingle]⟩
      rw [hf_eq] at hgt; linarith
    have hr_sum_pos : 0 < ∑ j, r j := by
      by_contra hle; push Not at hle
      have hz : ∀ j, r j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hr_nn k).mp
          (le_antisymm hle (Finset.sum_nonneg fun k _ => hr_nn k)) j (Finset.mem_univ j)
      have := hMr_pos ⟨0, hn⟩; simp [hz] at this
    refine ⟨fun j => r j / ∑ k, r k,
      fun j => div_nonneg (hr_nn j) (le_of_lt hr_sum_pos),
      by rw [← Finset.sum_div, div_self (ne_of_gt hr_sum_pos)],
      fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct]
    have : ∑ j, M i j * (r j / ∑ k, r k) = (∑ j, M i j * r j) / ∑ k, r k := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; exact div_pos (hMr_pos i) hr_sum_pos

/-- Local Fisher skew minimax lemma (`∃ p ∈ Δ_n, Uᵀ p ≤ 0`). -/
lemma exists_skew_dual_local {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ k : Fin n, ((D.adjMat.transpose - D.adjMat).mulVec p) k ≤ 0 := by
  let U : Matrix (Fin n) (Fin n) ℝ := D.adjMat - D.adjMat.transpose
  have hskew : U.transpose = -U := by ext i j; simp [U, Matrix.transpose_apply]
  rcases exists_dual_or_strict_primal hn U with ⟨y, hy_nn, hy_sum, hy_le⟩ | ⟨x, hx_nn, hx_sum, hx_gt⟩
  · refine ⟨y, hy_nn, hy_sum, fun k => ?_⟩
    have := hy_le k
    simpa [U, Matrix.transpose_sub, Matrix.transpose_transpose] using this
  · exfalso
    have hpos : 0 < dotProduct x (U.mulVec x) := by
      have hex : ∃ i, 0 < x i := by
        by_contra h0; push Not at h0
        linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hx_nn i)]
      obtain ⟨i0, hi0⟩ := hex
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hx_nn i) (le_of_lt (hx_gt i)))
        ⟨i0, Finset.mem_univ i0, mul_pos hi0 (hx_gt i0)⟩
    have hzero : dotProduct x (U.mulVec x) = 0 := by
      have h1 : dotProduct x (U.mulVec x) = -dotProduct x (U.mulVec x) := by
        conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskew,
          Matrix.neg_mulVec, neg_dotProduct]
        exact congrArg Neg.neg (dotProduct_comm _ _)
      linarith
    linarith

/-- Walks of length `≤ 2` in `indepBlowup D m` match those of `D` when all `m i > 0`. -/
lemma indepBlowup_cumBall_two_eq_pub {s : ℕ} (D : OrientedDigraph s) (m : Fin s → ℕ)
    (hm : ∀ i : Fin s, 0 < m i) (u v : Fin (∑ i : Fin s, m i)) :
    let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
    (indepBlowup D m).cumBall 2 u v = D.cumBall 2 (e u).1 (e v).1 := by
  intro e
  have hproj : ∀ (k : ℕ) (a b : Fin (∑ i : Fin s, m i)),
      (indepBlowup D m).hasWalk k a b → D.hasWalk k (e a).1 (e b).1 := by
    intro k; induction k with
    | zero => intro a b h; subst h; rfl
    | succ k ih =>
        intro a b ⟨w, haw, hwb⟩
        exact ⟨(e w).1, by simpa [indepBlowup, e] using haw, ih w b hwb⟩
  apply Bool.eq_iff_iff.mpr
  rw [(indepBlowup D m).cumBall_two_eq_true_iff, D.cumBall_two_eq_true_iff]
  constructor
  · rintro (ha | hw2)
    · exact Or.inl ha
    · exact Or.inr (hproj 2 u v hw2)
  · rintro (ha | ⟨w, huw, z, hwz, hzv⟩)
    · exact Or.inl ha
    · change z = (e v).1 at hzv; subst hzv
      let wm : Fin (∑ i : Fin s, m i) := e.symm ⟨w, ⟨0, hm w⟩⟩
      have hwm : (e wm).1 = w := congrArg Sigma.fst (e.apply_symm_apply ⟨w, ⟨0, hm w⟩⟩)
      exact Or.inr ⟨wm, by change D.adj (e u).1 (e wm).1 = true; rwa [hwm],
        v, by change D.adj (e wm).1 (e v).1 = true; rwa [hwm], rfl⟩

/-- Entrywise monotonicity of `H_2` under passing to a subdigraph. -/
lemma subdigraph_twoBallMat_le {n : ℕ} (D' D : OrientedDigraph n)
    (hsub : ∀ u v : Fin n, D'.adj u v = true → D.adj u v = true) (i j : Fin n) :
    D'.twoBallMat i j ≤ D.twoBallMat i j := by
  have hwalk : ∀ (k : ℕ) (u v : Fin n), D'.hasWalk k u v → D.hasWalk k u v := by
    intro k; induction k with
    | zero => intro u v h; exact h
    | succ k ih => intro u v ⟨w, huw, hwv⟩; exact ⟨w, hsub u w huw, ih w v hwv⟩
  simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
  by_cases h : D'.cumBall 2 i j = true
  · obtain ⟨t, ht1, ht2, hw⟩ := (D'.cumBall_eq_true_iff 2 i j).mp h
    rw [ite_eq_left h, ite_eq_left ((D.cumBall_eq_true_iff 2 i j).mpr ⟨t, ht1, ht2, hwalk t i j hw⟩)]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- Induced subdigraph on an embedding `emb : Fin m → Fin n` preserves `QFree(q)` and shrinks `H_2`. -/
def inducedDigraph {n m : ℕ} (D : OrientedDigraph n) (emb : Fin m → Fin n) :
    OrientedDigraph m where
  adj := fun a b => D.adj (emb a) (emb b)
  irrefl := fun a => D.irrefl (emb a)
  antisymm := fun a b h => D.antisymm (emb a) (emb b) h

lemma inducedDigraph_hasWalk {n m : ℕ} (D : OrientedDigraph n) (emb : Fin m → Fin n) :
    ∀ (k : ℕ) (a b : Fin m), (inducedDigraph D emb).hasWalk k a b → D.hasWalk k (emb a) (emb b)
  | 0, a, b, h => by subst h; rfl
  | k + 1, a, b, ⟨w, haw, hwb⟩ => ⟨emb w, haw, inducedDigraph_hasWalk D emb k w b hwb⟩

lemma inducedDigraph_not_hasDirectedCycleLe {n m q : ℕ} (D : OrientedDigraph n)
    (emb : Fin m → Fin n) (hfree : ¬D.hasDirectedCycleLe q) :
    ¬(inducedDigraph D emb).hasDirectedCycleLe q :=
  fun ⟨k, hk1, hkq, a, ha⟩ => hfree ⟨k, hk1, hkq, emb a, inducedDigraph_hasWalk D emb k a a ha⟩

lemma inducedDigraph_twoBallMat_le {n m : ℕ} (D : OrientedDigraph n) (emb : Fin m → Fin n)
    (a b : Fin m) :
    (inducedDigraph D emb).twoBallMat a b ≤ D.twoBallMat (emb a) (emb b) := by
  simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
  by_cases h : (inducedDigraph D emb).cumBall 2 a b = true
  · obtain ⟨t, ht1, ht2, hw⟩ := ((inducedDigraph D emb).cumBall_eq_true_iff 2 a b).mp h
    rw [ite_eq_left h,
      ite_eq_left ((D.cumBall_eq_true_iff 2 (emb a) (emb b)).mpr
        ⟨t, ht1, ht2, inducedDigraph_hasWalk D emb t a b hw⟩)]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

lemma inducedDigraph_eLambdaMat_ge {n m : ℕ} (D : OrientedDigraph n) (emb : Fin m → Fin n)
    (c : ℝ) (a b : Fin m) :
    D.eLambdaMat c (emb a) (emb b) ≤ (inducedDigraph D emb).eLambdaMat c a b := by
  rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat,
    pencilMat2D_apply, pencilMat2D_apply]
  have h1 := inducedDigraph_twoBallMat_le D emb a b
  have h2 := inducedDigraph_twoBallMat_le D emb b a
  have hA1 : (inducedDigraph D emb).adjMat a b = D.adjMat (emb a) (emb b) := rfl
  have hA2 : (inducedDigraph D emb).adjMat b a = D.adjMat (emb b) (emb a) := rfl
  rw [hA1, hA2]; linarith

/-- Elementary `M`-matrix positivity lemma: if `R ≥ 0`, `x > 0`, and `R x < x`, then
    `1 - R` is invertible with `(1 - R)⁻¹ ≥ 0` (zero `tsum`, zero norms!). -/
lemma one_sub_isUnit_and_inv_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR_nn : ∀ i j, 0 ≤ R i j) (x : Fin n → ℝ) (hx_pos : ∀ i, 0 < x i)
    (hRx_lt : ∀ i, (R.mulVec x) i < x i) :
    IsUnit (1 - R).det ∧ ∀ i j, 0 ≤ (1 - R)⁻¹ i j := by
  have hmono : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ ((1 - R).mulVec v) i) → ∀ i, 0 ≤ v i := by
    intro v hv
    by_cases hn0 : n = 0
    · intro i; exact Fin.elim0 (hn0 ▸ i)
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      by_contra hneg; push Not at hneg
      obtain ⟨i0, hi0⟩ := hneg
      obtain ⟨im, _, him⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => v i / x i)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      set m : ℝ := v im / x im
      have hm_lt : m < 0 := lt_of_le_of_lt (him i0 (Finset.mem_univ i0)) (div_neg_of_neg_of_pos hi0 (hx_pos i0))
      have hv_ge : ∀ j, m * x j ≤ v j := fun j =>
        (le_div_iff₀ (hx_pos j)).mp (him j (Finset.mem_univ j))
      have hvim : v im = m * x im := (div_mul_cancel₀ _ (ne_of_gt (hx_pos im))).symm
      have hR_ge : m * (R.mulVec x) im ≤ (R.mulVec v) im := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by nlinarith [hR_nn im j, hv_ge j]
      have hS_lt : ((1 - R).mulVec v) im < 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        have hmx : m * x im < m * (R.mulVec x) im := mul_lt_mul_of_neg_left (hRx_lt im) hm_lt
        linarith
      linarith [hv im]
  have hinj : Function.Injective (1 - R).mulVecLin := fun u v huv => by
    have h0 : (1 - R).mulVec (u - v) = 0 := by
      have : (1 - R).mulVecLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
      exact this
    have h1 : ∀ i, 0 ≤ (u - v) i := hmono (u - v) fun i => by rw [h0]; rfl
    have h2 : ∀ i, 0 ≤ (-(u - v)) i := hmono (-(u - v)) fun i => by
      rw [Matrix.mulVec_neg, h0, neg_zero]; rfl
    ext i
    have hi1 := h1 i
    have hi2 := h2 i
    simp only [Pi.sub_apply, Pi.neg_apply] at hi1 hi2
    linarith
  have hunit : IsUnit (1 - R).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - R)).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  refine ⟨hunit, fun i j => ?_⟩
  have hmul := Matrix.mul_nonsing_inv (1 - R) hunit
  have hvec : (1 - R).mulVec (fun k => (1 - R)⁻¹ k j) = Pi.single j 1 := by
    ext a
    have h := congrFun (congrFun hmul a) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  exact hmono (fun k => (1 - R)⁻¹ k j) (fun a => by
    rw [hvec]; simp only [Pi.single_apply]; split_ifs <;> norm_num) i

/-- Helper: `eLambdaMat c` is `E + c U`, and its quadratic form equals `wᵀ E w`. -/
lemma eLambdaMat_quad_eq_symCore {n : ℕ} (D : OrientedDigraph n) (c : ℝ) (w : Fin n → ℝ) :
    ∑ i : Fin n, w i * ((D.eLambdaMat c).mulVec w) i =
      ∑ i : Fin n, w i * (D.symCoreMat.mulVec w) i := by
  let U : Matrix (Fin n) (Fin n) ℝ := D.adjMat - D.adjMat.transpose
  have hskew : U.transpose = -U := by ext i j; simp [U, Matrix.transpose_apply]
  have h0 : dotProduct w (U.mulVec w) = 0 := by
    have h1 : dotProduct w (U.mulVec w) = -dotProduct w (U.mulVec w) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskew,
        Matrix.neg_mulVec, neg_dotProduct]
      exact congrArg Neg.neg (dotProduct_comm _ _)
    linarith
  change dotProduct w ((D.eLambdaMat c).mulVec w) = dotProduct w (D.symCoreMat.mulVec w)
  rw [OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  change dotProduct w (D.symCoreMat.mulVec w) + c * dotProduct w (U.mulVec w) = _
  rw [h0, mul_zero, add_zero]

/-! ### Part 1 — Unrestricted `CH(4)` via `E_1` (`2 E_1 = 4 A - H_2 - H_2ᵀ`) -/

/-- On any `QFree(4)` oriented digraph, `I + 4 A - J ≤ 2 E_1` entrywise. -/
theorem qfree4_two_e1_ge_b4_sub_one {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (i j : Fin n) :
    (if i = j then (1 : ℝ) else 0) + 4 * D.adjMat i j - 1 ≤
      2 * D.eLambdaMat 1 i j := by
  have hE : 2 * D.eLambdaMat 1 i j =
      4 * D.adjMat i j - D.twoBallMat i j - D.twoBallMat j i := by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]; ring
  rw [hE]
  by_cases hij : i = j
  · subst hij; simp [D.adjMat_diag, D.twoBallMat_diag]
  · simp only [hij, ↓reduceIte, zero_add]
    linarith [qfree4_half_radius_matrix_bound D hfree i j hij]

/-- Primal `E_1` nonpositivity on `QFree(4)` yields `∃ i, x_i + 4 x(O_i) ≤ 1`. -/
theorem qfree4_e1_primal_implies_row_le_one {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (x : Fin n → ℝ)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hprimal : ∃ i : Fin n, ((D.eLambdaMat 1).mulVec x) i ≤ 0) :
    ∃ i : Fin n, x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨i, hi⟩ := hprimal
  refine ⟨i, ?_⟩
  have h1 : x i + 4 * (∑ j ∈ D.outNbrs i, x j) - 1 ≤ 2 * ((D.eLambdaMat 1).mulVec x) i := by
    rw [← D.adjMat_mulVec_eq_sum_outNbrs x i]
    simp only [Matrix.mulVec, dotProduct]
    calc x i + 4 * ∑ j, D.adjMat i j * x j - 1
        = ∑ j, ((if i = j then (1 : ℝ) else 0) + 4 * D.adjMat i j - 1) * x j := by
            simp_rw [sub_mul, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx_sum, one_mul]
      _ ≤ ∑ j, (2 * D.eLambdaMat 1 i j) * x j :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (qfree4_two_e1_ge_b4_sub_one D hfree i j) (hx_nn j)
      _ = 2 * ∑ j, D.eLambdaMat 1 i j * x j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Dual `E_1` nonpositivity on `QFree(4)` yields `∃ i, x_i + 4 x(O_i) ≤ 1` for every `x ∈ Δ_n`. -/
theorem qfree4_e1_dual_implies_row_le_one {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (y : Fin n → ℝ) (hy_nn : ∀ i, 0 ≤ y i) (hy_sum : ∑ i, y i = 1)
    (hy_le : ∀ j, ((D.eLambdaMat 1).transpose.mulVec y) j ≤ 0)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (_hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  have hsum_le : ∑ i : Fin n, y i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j) - 1) ≤ 0 := by
    calc ∑ i, y i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j) - 1)
        = ∑ i, ∑ j, y i * ((if i = j then (1 : ℝ) else 0) + 4 * D.adjMat i j - 1) * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← D.adjMat_mulVec_eq_sum_outNbrs x i]
            have h1 : x i + 4 * ∑ j, D.adjMat i j * x j - 1 =
                ∑ j, ((if i = j then (1 : ℝ) else 0) + 4 * D.adjMat i j - 1) * x j := by
              simp_rw [sub_mul, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, _hx_sum, one_mul]
            rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, ∑ j, y i * (2 * D.eLambdaMat 1 i j) * x j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have hnn : 0 ≤ y i * x j := mul_nonneg (hy_nn i) (hx_nn j)
              nlinarith [qfree4_two_e1_ge_b4_sub_one D hfree i j]
      _ = 2 * ∑ j, ((D.eLambdaMat 1).transpose.mulVec y) j * x j := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hy_le j) (hx_nn j))
  by_contra hno; push Not at hno
  have hex : ∃ i, 0 < y i := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hall i]
  obtain ⟨i0, hi0⟩ := hex
  have hpos : 0 < ∑ i, y i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j) - 1) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hy_nn i) (by linarith [hno i]))
      ⟨i0, Finset.mem_univ i0, mul_pos hi0 (by linarith [hno i0])⟩
  linarith

/-- If every `QFree(4)` digraph satisfies `v(E_1) ≤ 0`, then NO `WeightedAllQCHCE 4` exists
    (unrestricted, non-Eulerian weighted `CH(4)`!). -/
theorem qfree4_e1_le_zero_implies_weightedAllQCH4
    (hE1 : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, ((D.eLambdaMat 1).mulVec x) i ≤ 0)
    {n : ℕ} (D : OrientedDigraph n) (p : Fin n → ℝ) :
    ¬WeightedAllQCHCE 4 n D p := by
  rintro ⟨hn, hfree, hp_pos, hrow, hP_lt⟩
  set P : ℝ := ∑ k : Fin n, p k
  have hP_pos : 0 < P := Finset.sum_pos (fun k _ => hp_pos k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let x : Fin n → ℝ := fun i => p i / P
  have hx_nn : ∀ i, 0 ≤ x i := fun i => div_nonneg (le_of_lt (hp_pos i)) (le_of_lt hP_pos)
  have hx_sum : ∑ i, x i = 1 := by simp only [x, ← Finset.sum_div]; exact div_self (ne_of_gt hP_pos)
  obtain ⟨i, hi⟩ := qfree4_e1_primal_implies_row_le_one D hfree x hx_nn hx_sum
    (hE1 n hn D hfree x hx_nn hx_sum)
  simp only [x, ← Finset.sum_div] at hi
  have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hP_pos)
  field_simp [ne_of_gt hP_pos] at hmul
  have hr := hrow i; push_cast at hr; linarith

/-- Unrestricted `LiteralAllQCH 4` from primal `v(E_1) ≤ 0` on `QFree(4)`. -/
theorem qfree4_e1_le_zero_implies_literalCH4
    (hE1 : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, ((D.eLambdaMat 1).mulVec x) i ≤ 0) :
    LiteralAllQCH 4 := by
  intro n hn D hdeg
  by_contra hfree
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hx_nn : ∀ i, 0 ≤ x i := fun _ => div_nonneg zero_le_one (le_of_lt hnR)
  have hx_sum : ∑ i, x i = 1 := by simp [x, Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR]
  obtain ⟨i, hi⟩ := qfree4_e1_primal_implies_row_le_one D hfree x hx_nn hx_sum
    (hE1 n hn D hfree x hx_nn hx_sum)
  simp only [x, Finset.sum_const, nsmul_eq_mul] at hi
  have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hnR)
  field_simp [ne_of_gt hnR] at hmul
  have hd : (n : ℝ) ≤ 4 * ((D.outNbrs i).card : ℝ) := by exact_mod_cast hdeg i
  linarith

/-- Unrestricted `LiteralAllQCH 4` from dual `v(E_1) ≤ 0` on `QFree(4)`. -/
theorem qfree4_e1_dual_le_zero_implies_literalCH4
    (hE1 : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
        ∀ j, ((D.eLambdaMat 1).transpose.mulVec y) j ≤ 0) :
    LiteralAllQCH 4 := by
  intro n hn D hdeg
  by_contra hfree
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨y, hy_nn, hy_sum, hy_le⟩ := hE1 n hn D hfree
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hx_nn : ∀ i, 0 ≤ x i := fun _ => div_nonneg zero_le_one (le_of_lt hnR)
  have hx_sum : ∑ i, x i = 1 := by simp [x, Finset.sum_const, nsmul_eq_mul, ne_of_gt hnR]
  obtain ⟨i, hi⟩ := qfree4_e1_dual_implies_row_le_one D hfree y hy_nn hy_sum hy_le x hx_nn hx_sum
  simp only [x, Finset.sum_const, nsmul_eq_mul] at hi
  have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hnR)
  field_simp [ne_of_gt hnR] at hmul
  have hd : (n : ℝ) ≤ 4 * ((D.outNbrs i).card : ℝ) := by exact_mod_cast hdeg i
  linarith

/-! ### Part 2 — Signed-Energy Bisection Cut Bridge (`Shot #2 §5`) -/

/-- Exact algebraic equivalence between the `M(c)` exchange inequality
    `(c - 1) ∑ w_i r_i^+ ≤ (c + 1) ∑ w_i r_i^-` and `c * h ≤ ∑ w_i |r_i|`. -/
lemma mC_exchange_iff_abs_ge {n : ℕ} (D : OrientedDigraph n) (c : ℝ) (w : Fin n → ℝ)
    (_hw_nn : ∀ i, 0 ≤ w i) :
    let r : Fin n → ℝ := (D.eLambdaMat c).mulVec w
    let h : ℝ := ∑ i, w i * (D.symCoreMat.mulVec w) i
    ((c - 1) * (∑ i, w i * max (r i) 0) ≤ (c + 1) * (∑ i, w i * max (-r i) 0)) ↔
      c * h ≤ ∑ i, w i * |r i| := by
  intro r h
  have hsum_r : ∑ i, w i * r i = h := eLambdaMat_quad_eq_symCore D c w
  have hdiff : ∑ i, w i * max (r i) 0 - ∑ i, w i * max (-r i) 0 = h := by
    rw [← Finset.sum_sub_distrib, ← hsum_r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (r i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
  have hadd : ∑ i, w i * max (r i) 0 + ∑ i, w i * max (-r i) 0 = ∑ i, w i * |r i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (r i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (by linarith), abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, max_eq_left (by linarith), abs_of_nonpos hi]; ring
  have hlin : (c - 1) * ∑ i, w i * max (r i) 0 - (c + 1) * ∑ i, w i * max (-r i) 0 =
      c * h - ∑ i, w i * |r i| := by linear_combination c * hdiff - hadd
  constructor <;> intro H <;> linarith [hlin]

/-- A signed-energy bisection cut `f ∈ [0, 1]^V` with `∑ f_i b_i = h / 2` and `h ≤ 2 ∑ f_i a_i`
    implies the exact `M(c)` exchange inequality for every `c ≥ 1` (and `∑ |a_i + b_i / c| ≥ h`). -/
theorem signed_bisection_cut_implies_exchange_ineq {n : ℕ} (D : OrientedDigraph n)
    {c : ℝ} (hc : 1 ≤ c) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (f : Fin n → ℝ) (hf_0 : ∀ i, 0 ≤ f i) (hf_1 : ∀ i, f i ≤ 1)
    (hbis : ∑ i, f i * (w i * (D.symCoreMat.mulVec w) i) =
      (∑ i, w i * (D.symCoreMat.mulVec w) i) / 2)
    (hcut : ∑ i, w i * (D.symCoreMat.mulVec w) i ≤
      2 * ∑ i, f i * (w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i)) :
    let r : Fin n → ℝ := (D.eLambdaMat c).mulVec w
    let h : ℝ := ∑ i, w i * (D.symCoreMat.mulVec w) i
    (h ≤ ∑ i, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
      c⁻¹ * (w i * (D.symCoreMat.mulVec w) i)|) ∧
    ((c - 1) * (∑ i, w i * max (r i) 0) ≤ (c + 1) * (∑ i, w i * max (-r i) 0)) := by
  intro r h
  let a : Fin n → ℝ := fun i => w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i
  let b : Fin n → ℝ := fun i => w i * (D.symCoreMat.mulVec w) i
  let z : Fin n → ℝ := fun i => 2 * f i - 1
  have hz_abs : ∀ i, |z i| ≤ 1 := fun i => abs_le.mpr ⟨by linarith [hf_0 i], by linarith [hf_1 i]⟩
  have hsum_a : ∑ i, a i = 0 := by
    let U : Matrix (Fin n) (Fin n) ℝ := D.adjMat - D.adjMat.transpose
    have hskew : U.transpose = -U := by ext i j; simp [U, Matrix.transpose_apply]
    have h1 : dotProduct w (U.mulVec w) = -dotProduct w (U.mulVec w) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskew,
        Matrix.neg_mulVec, neg_dotProduct]
      exact congrArg Neg.neg (dotProduct_comm _ _)
    change dotProduct w (U.mulVec w) = 0; linarith
  have hzb : ∑ i, z i * b i = 0 := by
    calc ∑ i, z i * b i = 2 * ∑ i, f i * b i - ∑ i, b i := by
            simp_rw [z, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      _ = 0 := by linarith [hbis]
  have hza : h ≤ ∑ i, z i * a i := by
    calc h ≤ 2 * ∑ i, f i * a i - ∑ i, a i := by linarith [hcut, hsum_a]
      _ = ∑ i, z i * a i := by
            simp_rw [z, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have habs_div : h ≤ ∑ i, |a i + c⁻¹ * b i| := by
    calc h ≤ ∑ i, z i * a i := hza
      _ = ∑ i, z i * (a i + c⁻¹ * b i) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have : ∑ i, z i * (c⁻¹ * b i) = c⁻¹ * ∑ i, z i * b i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            rw [this, hzb, mul_zero, add_zero]
      _ ≤ ∑ i, |a i + c⁻¹ * b i| := Finset.sum_le_sum fun i _ => by
            calc z i * (a i + c⁻¹ * b i) ≤ |z i * (a i + c⁻¹ * b i)| := le_abs_self _
              _ = |z i| * |a i + c⁻¹ * b i| := abs_mul _ _
              _ ≤ 1 * |a i + c⁻¹ * b i| := mul_le_mul_of_nonneg_right (hz_abs i) (abs_nonneg _)
              _ = |a i + c⁻¹ * b i| := one_mul _
  refine ⟨habs_div, (mC_exchange_iff_abs_ge D c w hw_nn).mpr ?_⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hmul := mul_le_mul_of_nonneg_left habs_div (le_of_lt hc_pos)
  have hscale : c * ∑ i, |a i + c⁻¹ * b i| = ∑ i, w i * |r i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hri : r i = (D.symCoreMat.mulVec w) i + c * ((D.adjMat - D.adjMat.transpose).mulVec w) i := by
      simp only [r, OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have heq : c * (a i + c⁻¹ * b i) = w i * r i := by
      dsimp only [a, b]; rw [hri]; field_simp [ne_of_gt hc_pos]; ring
    calc c * |a i + c⁻¹ * b i| = |c| * |a i + c⁻¹ * b i| := by rw [abs_of_pos hc_pos]
      _ = |c * (a i + c⁻¹ * b i)| := (abs_mul _ _).symm
      _ = |w i * r i| := by rw [heq]
      _ = |w i| * |r i| := abs_mul _ _
      _ = w i * |r i| := by rw [abs_of_nonneg (hw_nn i)]
  linarith [hmul, hscale]

/-- **Signed-Energy Bisection Cut Bridge (Continuous Version, `Shot #2 §5`):**
    If every `QFree(q)` digraph and `w ≥ 0` with `h = wᵀ E w > 0` admits a fractional
    signed-energy bisection cut `f ∈ [0, 1]^n` (`∑ f_i b_i = h/2 ∧ h ≤ 2 ∑ f_i a_i`),
    then `v(M(c)) ≤ 0` for ALL `c ≥ 1` on ALL `QFree(q)` digraphs! -/
theorem signed_bisection_cut_implies_mC_nonpos {q : ℕ}
    (hcut_hyp : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
        0 < ∑ i, w i * (D.symCoreMat.mulVec w) i →
        ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
          ∑ i, f i * (w i * (D.symCoreMat.mulVec w) i) =
            (∑ i, w i * (D.symCoreMat.mulVec w) i) / 2 ∧
          ∑ i, w i * (D.symCoreMat.mulVec w) i ≤
            2 * ∑ i, f i * (w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i))
    {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (_hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, ((D.eLambdaMat c).mulVec x) i ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨im, _, him⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n => ((D.eLambdaMat c).mulVec x) i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set δ : ℝ := ((D.eLambdaMat c).mulVec x) im
  have hδ_pos : 0 < δ := hpos im
  let B : ℝ := 1 + ∑ i : Fin n, |((D.adjMat - D.adjMat.transpose).mulVec x) i|
  have hB_pos : 0 < B := by positivity
  let ε : ℝ := δ / (2 * B)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  set c' : ℝ := c + ε
  have hc'_gt1 : 1 < c' := by linarith
  have hr'_pos : ∀ i, 0 < ((D.eLambdaMat c').mulVec x) i := fun i => by
    have hdiff : ((D.eLambdaMat c').mulVec x) i =
        ((D.eLambdaMat c).mulVec x) i + ε * ((D.adjMat - D.adjMat.transpose).mulVec x) i := by
      simp only [OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, c']; ring
    rw [hdiff]
    have hbd : |((D.adjMat - D.adjMat.transpose).mulVec x) i| ≤ B := by
      dsimp only [B]
      linarith [Finset.single_le_sum
        (f := fun j => |((D.adjMat - D.adjMat.transpose).mulVec x) j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)]
    have hlow : -ε * B ≤ ε * ((D.adjMat - D.adjMat.transpose).mulVec x) i := by
      nlinarith [neg_abs_le (((D.adjMat - D.adjMat.transpose).mulVec x) i), hbd, hε_pos]
    have hεB : ε * B = δ / 2 := by dsimp only [ε]; field_simp [ne_of_gt hB_pos]
    linarith [him i (Finset.mem_univ i), hlow, hεB]
  have hh_pos : 0 < ∑ i, x i * (D.symCoreMat.mulVec x) i := by
    rw [← eLambdaMat_quad_eq_symCore D c' x]
    have hex : ∃ i, 0 < x i := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hx_nn i)]
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hx_nn i) (le_of_lt (hr'_pos i)))
      ⟨i0, Finset.mem_univ i0, mul_pos hi0 (hr'_pos i0)⟩
  obtain ⟨f, hf_b, hbis, hcut⟩ := hcut_hyp n hn D hfree x hx_nn hh_pos
  have hexch := (signed_bisection_cut_implies_exchange_ineq D (le_of_lt hc'_gt1) x hx_nn f
    (fun i => (hf_b i).1) (fun i => (hf_b i).2) hbis hcut).2
  have hneg0 : ∑ i, x i * max (-((D.eLambdaMat c').mulVec x) i) 0 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [max_eq_right (by linarith [hr'_pos i]), mul_zero]
  have hpos_eq : ∑ i, x i * max (((D.eLambdaMat c').mulVec x) i) 0 =
      ∑ i, x i * (D.symCoreMat.mulVec x) i := by
    rw [← eLambdaMat_quad_eq_symCore D c' x]
    exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (le_of_lt (hr'_pos i))]
  rw [hneg0, mul_zero, hpos_eq] at hexch
  nlinarith

/-- **Unweighted Signed-Energy Bisection Cut Bridge (`Shot #2 §5`):**
    If every unweighted `QFree(q)` digraph (`q ≥ 2`) with `1ᵀ E 1 > 0` admits a vertex subset `S`
    with `∑_{i ∈ S} (E 1)_i = (1ᵀ E 1) / 2` and `1ᵀ E 1 ≤ 2 (e(S, Sᶜ) - e(Sᶜ, S))`,
    then `v(M(c)) ≤ 0` for ALL `c ≥ 1` on ALL weighted `QFree(q)` digraphs! -/
theorem unweighted_bisection_cut_implies_mC_nonpos {q : ℕ}
    (hcut_unw : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      0 < ∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j →
      ∃ S : Finset (Fin n),
        (∑ i ∈ S, ∑ j : Fin n, D.symCoreMat i j =
          (∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j) / 2) ∧
        (∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j ≤
          2 * ((∑ i ∈ S, ∑ j ∈ Sᶜ, D.adjMat i j) - (∑ i ∈ Sᶜ, ∑ j ∈ S, D.adjMat i j))))
    {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (_hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n, ((D.eLambdaMat c).mulVec x) i ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨im, _, him⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n => ((D.eLambdaMat c).mulVec x) i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set δ : ℝ := ((D.eLambdaMat c).mulVec x) im
  have hδ_pos : 0 < δ := hpos im
  let B : ℝ := 1 + ∑ i : Fin n, |((D.adjMat - D.adjMat.transpose).mulVec x) i|
  have hB_pos : 0 < B := by positivity
  set ε : ℝ := δ / (2 * B)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  set c' : ℝ := c + ε
  have hc'_gt1 : 1 < c' := by linarith
  have hr'_ge : ∀ i, δ / 2 ≤ ((D.eLambdaMat c').mulVec x) i := fun i => by
    have hdiff : ((D.eLambdaMat c').mulVec x) i =
        ((D.eLambdaMat c).mulVec x) i + ε * ((D.adjMat - D.adjMat.transpose).mulVec x) i := by
      simp only [OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, c']; ring
    rw [hdiff]
    have hbd : |((D.adjMat - D.adjMat.transpose).mulVec x) i| ≤ B := by
      dsimp only [B]
      linarith [Finset.single_le_sum
        (f := fun j => |((D.adjMat - D.adjMat.transpose).mulVec x) j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)]
    have hlow : -ε * B ≤ ε * ((D.adjMat - D.adjMat.transpose).mulVec x) i := by
      nlinarith [neg_abs_le (((D.adjMat - D.adjMat.transpose).mulVec x) i), hbd, hε_pos]
    have hεB : ε * B = δ / 2 := by dsimp only [ε]; field_simp [ne_of_gt hB_pos]
    linarith [him i (Finset.mem_univ i), hlow, hεB]
  -- Perturb `x` to a strictly positive rational vector `w : Fin n → ℚ` with `M(c') w > 0`.
  let Mbound : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |D.eLambdaMat c' i j|
  have hMb_pos : 0 < Mbound := by positivity
  set η : ℝ := δ / (4 * Mbound)
  have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
  have hex_q : ∀ i : Fin n, ∃ qi : ℚ, 0 < qi ∧ x i < (qi : ℝ) ∧ (qi : ℝ) < x i + η := fun i => by
    obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (show x i < x i + η by linarith)
    exact ⟨qi, by exact_mod_cast (lt_of_le_of_lt (hx_nn i) h1), h1, h2⟩
  choose qw hqw_pos hqw_gt hqw_lt using hex_q
  let w : Fin n → ℝ := fun i => (qw i : ℝ)
  have hw_pos : ∀ i, 0 < w i := fun i => show (0 : ℝ) < (qw i : ℝ) by exact_mod_cast hqw_pos i
  have hrw_pos : ∀ i, 0 < ((D.eLambdaMat c').mulVec w) i := fun i => by
    have hdiff : |((D.eLambdaMat c').mulVec w) i - ((D.eLambdaMat c').mulVec x) i| ≤ η * Mbound := by
      calc |((D.eLambdaMat c').mulVec w) i - ((D.eLambdaMat c').mulVec x) i|
          = |∑ j, D.eLambdaMat c' i j * (w j - x j)| := by
              simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
        _ ≤ ∑ j, |D.eLambdaMat c' i j * (w j - x j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |D.eLambdaMat c' i j| * |w j - x j| := by simp_rw [abs_mul]
        _ ≤ ∑ j, |D.eLambdaMat c' i j| * η := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hqw_gt j], by linarith [hqw_lt j]⟩)
                (abs_nonneg _)
        _ = η * ∑ j, |D.eLambdaMat c' i j| := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ η * Mbound := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hη_pos)
              dsimp only [Mbound]
              linarith [Finset.single_le_sum
                (f := fun a => ∑ b : Fin n, |D.eLambdaMat c' a b|)
                (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
                (Finset.mem_univ i)]
    have hηM : η * Mbound = δ / 4 := by dsimp only [η]; field_simp [ne_of_gt hMb_pos]
    linarith [(abs_le.mp hdiff).1, hr'_ge i, hηM]
  -- Clear denominators of `qw` to build `indepBlowup D mult`.
  let K : ℕ := ∏ i : Fin n, (qw i).den
  have hK_pos : 0 < K := Finset.prod_pos fun i _ => (qw i).den_pos
  let mult : Fin n → ℕ := fun i => (qw i * (K : ℚ)).num.toNat
  have hmult_eq : ∀ i : Fin n, (mult i : ℚ) = qw i * (K : ℚ) := fun i => by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j : Fin n => (qw j).den) (Finset.mem_univ i)
    have hqK : qw i * (K : ℚ) = ((qw i).num * (t : ℤ) : ℚ) := by
      have hdne : ((qw i).den : ℚ) ≠ 0 := by exact_mod_cast (qw i).den_pos.ne'
      calc qw i * (K : ℚ) = (((qw i).num : ℚ) / ((qw i).den : ℚ)) * (((qw i).den : ℚ) * (t : ℚ)) := by
            rw [Rat.num_div_den]; dsimp only [K]; rw [ht, Nat.cast_mul]
        _ = ((qw i).num : ℚ) * (t : ℚ) := by field_simp [hdne]
        _ = ((qw i).num * (t : ℤ) : ℚ) := by push_cast; rfl
    have hnn : 0 ≤ (qw i).num * (t : ℤ) := by
      have : 0 ≤ qw i * (K : ℚ) := mul_nonneg (le_of_lt (hqw_pos i)) (by positivity)
      rw [hqK] at this; exact_mod_cast this
    rw [show mult i = ((qw i).num * (t : ℤ)).toNat by dsimp [mult]; rw [hqK]; norm_cast, hqK]
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hmult_pos : ∀ i, 0 < mult i := fun i => by
    have : (0 : ℚ) < (mult i : ℚ) := by rw [hmult_eq i]; exact mul_pos (hqw_pos i) (by exact_mod_cast hK_pos)
    exact_mod_cast this
  let m : Fin n → ℝ := fun i => (mult i : ℝ)
  have hm_eq : ∀ i, m i = w i * (K : ℝ) := fun i =>
    show (mult i : ℝ) = (qw i : ℝ) * (K : ℝ) by exact_mod_cast hmult_eq i
  have hN_pos : 0 < ∑ i : Fin n, mult i :=
    Finset.sum_pos (fun i _ => hmult_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let G := indepBlowup D mult
  let e : Fin (∑ i : Fin n, mult i) ≃ Σ i : Fin n, Fin (mult i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  have hG_free : ¬G.hasDirectedCycleLe q := indepBlowup_not_hasDirectedCycleLe D mult hfree
  have hG_adj : ∀ u v, G.adjMat u v = D.adjMat (e u).1 (e v).1 := fun u v => rfl
  have hG_H2 : ∀ u v, G.twoBallMat u v = D.twoBallMat (e u).1 (e v).1 := fun u v => by
    simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
    rw [indepBlowup_cumBall_two_eq_pub D mult hmult_pos u v]
  have hG_E : ∀ u v, G.symCoreMat u v = D.symCoreMat (e u).1 (e v).1 := fun u v => by
    simp only [OrientedDigraph.symCoreMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, hG_adj, hG_H2]
  have hG_U : ∀ u v, (G.adjMat - G.adjMat.transpose) u v =
      (D.adjMat - D.adjMat.transpose) (e u).1 (e v).1 := fun u v => by
    simp only [Matrix.sub_apply, Matrix.transpose_apply, hG_adj]
  have hsum_G : ∀ g : Fin n → ℝ, ∑ u : Fin (∑ i, mult i), g (e u).1 = ∑ i, m i * g i := fun g => by
    calc _ = ∑ s : Σ i : Fin n, Fin (mult i), g s.1 := Equiv.sum_comp e (fun s => g s.1)
      _ = ∑ i : Fin n, ∑ _a : Fin (mult i), g i := Fintype.sum_sigma _
      _ = ∑ i : Fin n, m i * g i := Finset.sum_congr rfl fun i _ => by simp [m, Finset.sum_const]
  have hsum_G_E_row : ∀ u, ∑ v, G.symCoreMat u v = (D.symCoreMat.mulVec m) (e u).1 := fun u => by
    simp_rw [hG_E u]; rw [hsum_G (fun j => D.symCoreMat (e u).1 j)]
    simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ => by ring
  have hsum_G_E : ∑ u, ∑ v, G.symCoreMat u v = ∑ i, m i * (D.symCoreMat.mulVec m) i := by
    simp_rw [hsum_G_E_row]; exact hsum_G (fun i => (D.symCoreMat.mulVec m) i)
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hscale_m : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      (M.mulVec m) i = (K : ℝ) * (M.mulVec w) i := fun M i => by
    simp only [Matrix.mulVec, dotProduct, hm_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hGE_pos : 0 < ∑ u, ∑ v, G.symCoreMat u v := by
    rw [hsum_G_E]
    have h1 : ∑ i, m i * (D.symCoreMat.mulVec m) i =
        (K : ℝ) ^ 2 * ∑ i, w i * ((D.eLambdaMat c').mulVec w) i := by
      rw [eLambdaMat_quad_eq_symCore D c' w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hm_eq i, hscale_m]; ring
    rw [h1]
    exact mul_pos (sq_pos_of_pos hK_posR)
      (Finset.sum_pos (fun i _ => mul_pos (hw_pos i) (hrw_pos i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  obtain ⟨S, hS_bis, hS_cut⟩ := hcut_unw (∑ i, mult i) hN_pos G hG_free hGE_pos
  -- Average `1_S` over clone classes to get `f : Fin n → ℝ` in `[0, 1]`.
  let f : Fin n → ℝ := fun i =>
    (∑ u ∈ S, if (e u).1 = i then (1 : ℝ) else 0) / m i
  have hm_posR : ∀ i, 0 < m i := fun i => show (0 : ℝ) < (mult i : ℝ) by exact_mod_cast hmult_pos i
  have hf_0 : ∀ i, 0 ≤ f i := fun i =>
    div_nonneg (Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num) (le_of_lt (hm_posR i))
  have hf_1 : ∀ i, f i ≤ 1 := fun i => by
    rw [div_le_one (hm_posR i)]
    calc ∑ u ∈ S, (if (e u).1 = i then (1 : ℝ) else 0)
        ≤ ∑ u : Fin (∑ j, mult j), (if (e u).1 = i then (1 : ℝ) else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun u => by split_ifs <;> norm_num
      _ = ∑ j : Fin n, m j * (if j = i then (1 : ℝ) else 0) := hsum_G (fun j => if j = i then (1 : ℝ) else 0)
      _ = m i := by simp
  have hf_avg : ∀ g : Fin n → ℝ, ∑ u ∈ S, g (e u).1 = ∑ i, f i * (m i * g i) := fun g => by
    calc ∑ u ∈ S, g (e u).1
        = ∑ u ∈ S, ∑ i : Fin n, (if (e u).1 = i then (1 : ℝ) else 0) * g i :=
            Finset.sum_congr rfl fun u _ => by simp
      _ = ∑ i : Fin n, (∑ u ∈ S, if (e u).1 = i then (1 : ℝ) else 0) * g i := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin n, f i * (m i * g i) := Finset.sum_congr rfl fun i _ => by
            dsimp only [f]; have hne := ne_of_gt (hm_posR i); field_simp [hne]
  have hf_bis : ∑ i, f i * (m i * (D.symCoreMat.mulVec m) i) =
      (∑ i, m i * (D.symCoreMat.mulVec m) i) / 2 := by
    rw [← hf_avg (fun i => (D.symCoreMat.mulVec m) i), ← hsum_G_E]
    simpa [hsum_G_E_row] using hS_bis
  have hcut_eq : (∑ u ∈ S, ∑ v ∈ Sᶜ, G.adjMat u v) - (∑ u ∈ Sᶜ, ∑ v ∈ S, G.adjMat u v) =
      ∑ u ∈ S, ((D.adjMat - D.adjMat.transpose).mulVec m) (e u).1 := by
    have h1 : ∀ u, ((D.adjMat - D.adjMat.transpose).mulVec m) (e u).1 =
        ∑ v, (G.adjMat u v - G.adjMat v u) := fun u => by
      have := hsum_G (fun j => (D.adjMat - D.adjMat.transpose) (e u).1 j)
      have hL : ∑ v, (G.adjMat u v - G.adjMat v u) = ∑ v, (G.adjMat - G.adjMat.transpose) u v := rfl
      rw [hL]; simp_rw [hG_U u]; rw [this]
      simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    have hsplit : ∑ u ∈ S, ∑ v, (G.adjMat u v - G.adjMat v u) =
        (∑ u ∈ S, ∑ v ∈ S, (G.adjMat u v - G.adjMat v u)) +
        (∑ u ∈ S, ∑ v ∈ Sᶜ, (G.adjMat u v - G.adjMat v u)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl S _).symm
    have hSS : ∑ u ∈ S, ∑ v ∈ S, (G.adjMat u v - G.adjMat v u) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; rw [Finset.sum_comm (s := S) (t := S) (f := fun u v => G.adjMat v u), sub_self]
    rw [hsplit, hSS, zero_add]
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := S) (t := Sᶜ) (f := fun u v => G.adjMat v u)]
  have hf_cut : ∑ i, m i * (D.symCoreMat.mulVec m) i ≤
      2 * ∑ i, f i * (m i * ((D.adjMat - D.adjMat.transpose).mulVec m) i) := by
    rw [← hf_avg (fun i => ((D.adjMat - D.adjMat.transpose).mulVec m) i), ← hcut_eq, ← hsum_G_E]
    exact hS_cut
  have hexch := (signed_bisection_cut_implies_exchange_ineq D (le_of_lt hc'_gt1) m
    (fun i => le_of_lt (hm_posR i)) f hf_0 hf_1 hf_bis hf_cut).2
  have hrm_pos : ∀ i, 0 < ((D.eLambdaMat c').mulVec m) i := fun i => by
    rw [hscale_m]; exact mul_pos hK_posR (hrw_pos i)
  have hneg0 : ∑ i, m i * max (-((D.eLambdaMat c').mulVec m) i) 0 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [max_eq_right (by linarith [hrm_pos i]), mul_zero]
  have hpos_pos : 0 < ∑ i, m i * max (((D.eLambdaMat c').mulVec m) i) 0 :=
    Finset.sum_pos (fun i _ => by
      rw [max_eq_left (le_of_lt (hrm_pos i))]; exact mul_pos (hm_posR i) (hrm_pos i))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [hneg0, mul_zero] at hexch
  nlinarith

/-- Corollary (`Shot #2 §5`): continuous signed-energy bisection cut on `QFree(3)` ⇒ `LiteralCH3`. -/
theorem signed_bisection_cut_qfree3_implies_literalCH3
    (hcut_hyp : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
        0 < ∑ i, w i * (D.symCoreMat.mulVec w) i →
        ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
          ∑ i, f i * (w i * (D.symCoreMat.mulVec w) i) =
            (∑ i, w i * (D.symCoreMat.mulVec w) i) / 2 ∧
          ∑ i, w i * (D.symCoreMat.mulVec w) i ≤
            2 * ∑ i, f i * (w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i)) :
    LiteralCH3 := by
  refine qfree3_mavg3_le_zero_implies_literalCH3 fun n hn D hfree x hx_nn hx_sum => ?_
  have heq : D.eLambdaMat (3 / 2) = D.mAvg3Mat := by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_three_halves_zero_eq_mAvg3 D hfree]
  rw [← heq]
  exact signed_bisection_cut_implies_mC_nonpos hcut_hyp (by norm_num) hn D hfree x hx_nn hx_sum

/-- Corollary (`Shot #2 §5`): continuous signed-energy bisection cut on `QFree(4)` ⇒ `LiteralAllQCH 4`. -/
theorem signed_bisection_cut_qfree4_implies_literalCH4
    (hcut_hyp : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
        0 < ∑ i, w i * (D.symCoreMat.mulVec w) i →
        ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
          ∑ i, f i * (w i * (D.symCoreMat.mulVec w) i) =
            (∑ i, w i * (D.symCoreMat.mulVec w) i) / 2 ∧
          ∑ i, w i * (D.symCoreMat.mulVec w) i ≤
            2 * ∑ i, f i * (w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i)) :
    LiteralAllQCH 4 :=
  qfree4_e1_le_zero_implies_literalCH4 fun _n hn D hfree x hx_nn hx_sum =>
    signed_bisection_cut_implies_mC_nonpos hcut_hyp le_rfl hn D hfree x hx_nn hx_sum

/-- Corollary (`Shot #2 §5`): unweighted bisection cut on `QFree(3)` ⇒ `LiteralCH3`. -/
theorem unweighted_bisection_cut_qfree3_implies_literalCH3
    (hcut_unw : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      0 < ∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j →
      ∃ S : Finset (Fin n),
        (∑ i ∈ S, ∑ j : Fin n, D.symCoreMat i j =
          (∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j) / 2) ∧
        (∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j ≤
          2 * ((∑ i ∈ S, ∑ j ∈ Sᶜ, D.adjMat i j) - (∑ i ∈ Sᶜ, ∑ j ∈ S, D.adjMat i j)))) :
    LiteralCH3 := by
  refine qfree3_mavg3_le_zero_implies_literalCH3 fun n hn D hfree x hx_nn hx_sum => ?_
  have heq : D.eLambdaMat (3 / 2) = D.mAvg3Mat := by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_three_halves_zero_eq_mAvg3 D hfree]
  rw [← heq]
  exact unweighted_bisection_cut_implies_mC_nonpos hcut_unw (by norm_num) hn D hfree x hx_nn hx_sum

/-- Corollary (`Shot #2 §5`): unweighted bisection cut on `QFree(4)` ⇒ `LiteralAllQCH 4`. -/
theorem unweighted_bisection_cut_qfree4_implies_literalCH4
    (hcut_unw : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      0 < ∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j →
      ∃ S : Finset (Fin n),
        (∑ i ∈ S, ∑ j : Fin n, D.symCoreMat i j =
          (∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j) / 2) ∧
        (∑ i : Fin n, ∑ j : Fin n, D.symCoreMat i j ≤
          2 * ((∑ i ∈ S, ∑ j ∈ Sᶜ, D.adjMat i j) - (∑ i ∈ Sᶜ, ∑ j ∈ S, D.adjMat i j)))) :
    LiteralAllQCH 4 :=
  qfree4_e1_le_zero_implies_literalCH4 fun _n hn D hfree x hx_nn hx_sum =>
    unweighted_bisection_cut_implies_mC_nonpos hcut_unw le_rfl hn D hfree x hx_nn hx_sum

/-! ### Part 3 — Unweighted Single-Vertex Balance Reduction (`Shot #2 §4`) -/

/-- Exact formula for `(M(c) 1)_i` in terms of degrees and 2-ball sizes. -/
lemma eLambdaMat_mulVec_ones {n : ℕ} (D : OrientedDigraph n) (c : ℝ) (i : Fin n) :
    ((D.eLambdaMat c).mulVec (fun _ => 1)) i =
      (c + 1) * ((D.outNbrs i).card : ℝ) - (c - 1) * ((D.inNbrs i).card : ℝ) -
        (1 / 2 : ℝ) * (((D.kOutBall 2 i).card : ℝ) + ((D.kInBall 2 i).card : ℝ)) := by
  have h1 : ∑ j : Fin n, D.adjMat i j = ((D.outNbrs i).card : ℝ) := by
    rw [OrientedDigraph.outNbrs, Finset.card_filter]; simp [OrientedDigraph.adjMat]
  have h2 : ∑ j : Fin n, D.adjMat j i = ((D.inNbrs i).card : ℝ) := by
    rw [OrientedDigraph.inNbrs, Finset.card_filter]; simp [OrientedDigraph.adjMat]
  have h3 : ∑ j : Fin n, D.twoBallMat i j = ((D.kOutBall 2 i).card : ℝ) := by
    rw [OrientedDigraph.kOutBall, Finset.card_filter]; simp [OrientedDigraph.twoBallMat]
  have h4 : ∑ j : Fin n, D.twoBallMat j i = ((D.kInBall 2 i).card : ℝ) := by
    rw [OrientedDigraph.kInBall, Finset.card_filter]; simp [OrientedDigraph.twoBallMat]
  simp only [Matrix.mulVec, dotProduct, mul_one, ← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
  have : ∀ j : Fin n,
      (c + 1) * D.adjMat i j - (c - 1) * D.adjMat j i -
        (1 / 2 - 0) * D.twoBallMat i j - (1 / 2 + 0) * D.twoBallMat j i =
      (c + 1) * D.adjMat i j - (c - 1) * D.adjMat j i -
        (1 / 2) * D.twoBallMat i j - (1 / 2) * D.twoBallMat j i := fun _ => by ring
  simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, h4]
  ring

/-- Vertex-minimal counterexample structure for `M(c)` (`Q ≥ 2, c ≥ 1`):
    strongly connected, full-support strict primal `x > 0`, invertible `M(c)` with
    `T = M(c)⁻¹ ≥ 0` irreducible and `∀ i, 0 < (T 1)_i`. -/
lemma minimal_mC_ce_invertible_nonneg {Q : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (hex : ∃ (n : ℕ), 0 < n ∧ ∃ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe Q ∧
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
        ∀ i, 0 < ((D.eLambdaMat c).mulVec x) i) :
    ∃ (n : ℕ) (D : OrientedDigraph n), 2 ≤ n ∧ ¬D.hasDirectedCycleLe Q ∧
      (∀ i j : Fin n, i ≠ j → ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t i j) ∧
      IsUnit (D.eLambdaMat c).det ∧
      (∀ i j : Fin n, 0 ≤ (D.eLambdaMat c)⁻¹ i j) ∧
      (∀ i : Fin n, 0 < ((D.eLambdaMat c)⁻¹.mulVec (fun _ => 1)) i) ∧
      (∀ i j : Fin n, ∃ t : ℕ, 0 < ((D.eLambdaMat c)⁻¹ ^ t) i j) := by
  classical
  let n : ℕ := Nat.find hex
  obtain ⟨hn, D, hfree, x0, hx0_nn, hx0_sum, hx0_pos⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < n → 0 < m → ∀ (E : OrientedDigraph m), ¬E.hasDirectedCycleLe Q →
      ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
        ∀ j, ((E.eLambdaMat c).transpose.mulVec y) j ≤ 0 := by
    intro m hmn hm E hEf
    rcases exists_dual_or_strict_primal hm (E.eLambdaMat c) with hd | ⟨x, hxn, hxs, hxp⟩
    · exact hd
    · exact False.elim (Nat.find_min hex hmn ⟨hm, E, hEf, x, hxn, hxs, hxp⟩)
  -- `M(c)` off-diagonal arc entries are `c + 1/2 > 0`, and non-arc entries are `≤ 0`.
  have hM_nonarc_np : ∀ i j : Fin n, D.adj i j = false → D.eLambdaMat c i j ≤ 0 := fun i j h => by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
    have hA0 : D.adjMat i j = 0 := by simp [OrientedDigraph.adjMat, h]
    have hA1 := D.adjMat_nonneg j i
    have hH1 := D.twoBallMat_nonneg i j
    have hH2 := D.twoBallMat_nonneg j i
    rw [hA0]; nlinarith
  have hM_arc_pos' : ∀ i j : Fin n, D.adj i j = true → 0 < D.eLambdaMat c i j := fun i j h => by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
    have hA1 : D.adjMat i j = 1 := by simp [OrientedDigraph.adjMat, h]
    have hA2 : D.adjMat j i = 0 := by simp [OrientedDigraph.adjMat, D.antisymm i j h]
    have hH1 := D.twoBallMat_le_one i j
    have hH2 := D.twoBallMat_le_one j i
    rw [hA1, hA2]; linarith
  -- Full support of `x0`!
  have hx0_strict : ∀ i : Fin n, 0 < x0 i := by
    let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < x0 i
    have hS_ne : S.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have h0 : ∑ i : Fin n, x0 i = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm (by
          have hi : i ∉ S := by simp [he]
          exact le_of_not_gt (by simpa [S] using hi)) (hx0_nn i)
      linarith
    by_contra hnot; push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    have hS_lt : S.card < n := by
      have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => by
        have : i0 ∈ S := by simp [h]
        linarith [(Finset.mem_filter.mp this).2]
      simpa using Finset.card_lt_card hsub
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    let emb : Fin S.card → Fin n := fun a => (eS a).val
    let DS := inducedDigraph D emb
    have hx_zero : ∀ j, j ∉ S → x0 j = 0 := fun j hj => le_antisymm (by simpa [S] using hj) (hx0_nn j)
    have hsum_emb : ∀ f : Fin n → ℝ, (∀ j, j ∉ S → f j = 0) →
        ∑ a : Fin S.card, f (emb a) = ∑ j : Fin n, f j := fun f hf => by
      calc _ = ∑ u : S, f u.val := Equiv.sum_comp eS (fun u : S => f u.val)
        _ = ∑ j ∈ S, f j := Finset.sum_coe_sort S f
        _ = ∑ j : Fin n, f j := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hf j hj
    let xS : Fin S.card → ℝ := fun a => x0 (emb a)
    have hxS_sum : ∑ a, xS a = 1 := (hsum_emb x0 hx_zero).trans hx0_sum
    have hxS_pos : ∀ a, 0 < ((DS.eLambdaMat c).mulVec xS) a := fun a => by
      have h1 : ((D.eLambdaMat c).mulVec x0) (emb a) ≤ ((DS.eLambdaMat c).mulVec xS) a := by
        change ∑ j : Fin n, D.eLambdaMat c (emb a) j * x0 j ≤
          ∑ b : Fin S.card, DS.eLambdaMat c a b * xS b
        rw [← hsum_emb (fun j => D.eLambdaMat c (emb a) j * x0 j) (fun j hj => by simp [hx_zero j hj])]
        exact Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_right (inducedDigraph_eLambdaMat_ge D emb c a b) (hx0_nn (emb b))
      linarith [hx0_pos (emb a)]
    exact Nat.find_min hex hS_lt ⟨Finset.card_pos.mpr hS_ne, DS,
      inducedDigraph_not_hasDirectedCycleLe D emb hfree, xS, fun a => hx0_nn _, hxS_sum, hxS_pos⟩
  -- Strong connectivity of `D` (restrict to any terminal closed subset `S`).
  have hsc : ∀ i j : Fin n, i ≠ j → ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t i j := by
    intro i j hij
    let R : Finset (Fin n) := Finset.univ.filter fun w => ∃ t : ℕ, D.hasWalk t i w
    have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
    have hR_closed : ∀ u ∈ R, ∀ v, D.adj u v = true → v ∈ R := fun u hu v huv => by
      obtain ⟨t, hwt⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, D.hasWalk_trans hwt ⟨v, huv, rfl⟩⟩
    have hR_eq : R = Finset.univ := by
      by_contra hne
      have hR_lt : R.card < n := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      let eR : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (by simp)).symm
      let emb : Fin R.card → Fin n := fun a => (eR a).val
      let DR := inducedDigraph D emb
      have hsumR_pos : 0 < ∑ u ∈ R, x0 u := Finset.sum_pos (fun u _ => hx0_strict u) ⟨i, hiR⟩
      let xR : Fin R.card → ℝ := fun a => x0 (emb a) / ∑ u ∈ R, x0 u
      have hxR_sum : ∑ a, xR a = 1 := by
        simp only [xR, ← Finset.sum_div]
        have : ∑ a : Fin R.card, x0 (emb a) = ∑ u ∈ R, x0 u :=
          (Equiv.sum_comp eR (fun u : R => x0 u.val)).trans (Finset.sum_coe_sort R x0)
        rw [this, div_self (ne_of_gt hsumR_pos)]
      have hxR_pos : ∀ a, 0 < ((DR.eLambdaMat c).mulVec xR) a := fun a => by
        have hnum : 0 < ∑ b : Fin R.card, DR.eLambdaMat c a b * x0 (emb b) := by
          have h1 : ((D.eLambdaMat c).mulVec x0) (emb a) ≤
              ∑ u ∈ R, D.eLambdaMat c (emb a) u * x0 u := by
            change ∑ u : Fin n, D.eLambdaMat c (emb a) u * x0 u ≤ _
            rw [← Finset.sum_add_sum_compl R (fun u => D.eLambdaMat c (emb a) u * x0 u)]
            have hout_np : ∑ u ∈ Rᶜ, D.eLambdaMat c (emb a) u * x0 u ≤ 0 :=
              Finset.sum_nonpos fun u hu => by
                have haf : D.adj (emb a) u = false := Bool.eq_false_iff.mpr fun ht =>
                  Finset.mem_compl.mp hu (hR_closed (emb a) (eR a).property u ht)
                exact mul_nonpos_of_nonpos_of_nonneg (hM_nonarc_np _ _ haf) (hx0_nn u)
            linarith
          have h2 : ∑ u ∈ R, D.eLambdaMat c (emb a) u * x0 u =
              ∑ b : Fin R.card, D.eLambdaMat c (emb a) (emb b) * x0 (emb b) := by
            symm
            calc ∑ b : Fin R.card, D.eLambdaMat c (emb a) (emb b) * x0 (emb b)
                = ∑ u : R, D.eLambdaMat c (emb a) u.val * x0 u.val :=
                    Equiv.sum_comp eR (fun u : R => D.eLambdaMat c (emb a) u.val * x0 u.val)
              _ = ∑ u ∈ R, D.eLambdaMat c (emb a) u * x0 u :=
                    Finset.sum_coe_sort R (fun u => D.eLambdaMat c (emb a) u * x0 u)
          have h3 : ∑ b : Fin R.card, D.eLambdaMat c (emb a) (emb b) * x0 (emb b) ≤
              ∑ b : Fin R.card, DR.eLambdaMat c a b * x0 (emb b) :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right (inducedDigraph_eLambdaMat_ge D emb c a b) (hx0_nn _)
          linarith [hx0_pos (emb a), h1, h2, h3]
        have : ((DR.eLambdaMat c).mulVec xR) a =
            (∑ b, DR.eLambdaMat c a b * x0 (emb b)) / ∑ u ∈ R, x0 u := by
          simp only [Matrix.mulVec, dotProduct, xR, Finset.sum_div]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [this]; exact div_pos hnum hsumR_pos
      exact Nat.find_min hex hR_lt ⟨Finset.card_pos.mpr ⟨i, hiR⟩, DR,
        inducedDigraph_not_hasDirectedCycleLe D emb hfree, xR,
        fun a => div_nonneg (hx0_nn _) (le_of_lt hsumR_pos), hxR_sum, hxR_pos⟩
    have hjR : j ∈ R := by rw [hR_eq]; exact Finset.mem_univ j
    obtain ⟨t, hwt⟩ := (Finset.mem_filter.mp hjR).2
    cases t with
    | zero => exact False.elim (hij hwt)
    | succ t' => exact ⟨t' + 1, by omega, hwt⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt; push Not at hlt
    have hn1 : n = 1 := by omega
    have h0 := hx0_pos ⟨0, hn⟩
    change 0 < ∑ j : Fin n, D.eLambdaMat c ⟨0, hn⟩ j * x0 j at h0
    have hsum1 : ∑ j : Fin n, D.eLambdaMat c ⟨0, hn⟩ j * x0 j = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have heq : j = ⟨0, hn⟩ := Fin.ext (by omega)
        subst heq
        have hd : D.eLambdaMat c ⟨0, hn⟩ ⟨0, hn⟩ = 0 := by
          rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply, D.adjMat_diag, D.twoBallMat_diag]; ring
        simp [hd]
    rw [hsum1] at h0; linarith
  -- Stack proper-deletion duals `y_j` for each `j : Fin n`: `Y M = B (1 - R)`.
  have hdel : ∀ j : Fin n, ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ y j = 0 ∧
      (∀ k, k ≠ j → ((D.eLambdaMat c).transpose.mulVec y) k ≤ 0) ∧
      0 < ((D.eLambdaMat c).transpose.mulVec y) j := by
    intro j
    let S : Finset (Fin n) := Finset.univ.erase j
    have hScard : S.card = n - 1 := by simp [S]
    let eS : Fin (n - 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let emb : Fin (n - 1) → Fin n := fun a => (eS a).val
    let DS := inducedDigraph D emb
    obtain ⟨ys, hys_nn, hys_sum, hys_le⟩ := hmin (n - 1) (by omega) (by omega) DS
      (inducedDigraph_not_hasDirectedCycleLe D emb hfree)
    let y : Fin n → ℝ := fun i => if hi : i ∈ S then ys (eS.symm ⟨i, hi⟩) else 0
    have hy_nn : ∀ i, 0 ≤ y i := fun i => by dsimp only [y]; split_ifs <;> [exact hys_nn _; norm_num]
    have hy_j : y j = 0 := by dsimp only [y]; simp [S]
    have hy_sum : ∑ i, y i = 1 := by
      calc ∑ i, y i = ∑ i ∈ S, y i :=
              (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [y, hi]).symm
        _ = ∑ u : S, y u.val := (Finset.sum_coe_sort S y).symm
        _ = ∑ a : Fin (n - 1), y (emb a) := (Equiv.sum_comp eS (fun u : S => y u.val)).symm
        _ = ∑ a : Fin (n - 1), ys a := Finset.sum_congr rfl fun a _ => by
              simp only [y, emb, (eS a).property, ↓reduceDIte, Subtype.coe_eta, eS.symm_apply_apply]
        _ = 1 := hys_sum
    have hy_off : ∀ k, k ≠ j → ((D.eLambdaMat c).transpose.mulVec y) k ≤ 0 := fun k hkj => by
      have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
      let b : Fin (n - 1) := eS.symm ⟨k, hkS⟩
      have hbk : emb b = k := congrArg Subtype.val (eS.apply_symm_apply ⟨k, hkS⟩)
      have h1 : ((D.eLambdaMat c).transpose.mulVec y) k =
          ∑ a : Fin (n - 1), D.eLambdaMat c (emb a) (emb b) * ys a := by
        rw [← hbk]; simp only [Matrix.mulVec, dotProduct]
        calc ∑ i, D.eLambdaMat c i (emb b) * y i
            = ∑ i ∈ S, D.eLambdaMat c i (emb b) * y i :=
                (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [y, hi]).symm
          _ = ∑ u : S, D.eLambdaMat c u.val (emb b) * y u.val := (Finset.sum_coe_sort S _).symm
          _ = ∑ a, D.eLambdaMat c (emb a) (emb b) * y (emb a) := (Equiv.sum_comp eS _).symm
          _ = ∑ a, D.eLambdaMat c (emb a) (emb b) * ys a := Finset.sum_congr rfl fun a _ => by
                simp only [y, emb, (eS a).property, ↓reduceDIte, Subtype.coe_eta, eS.symm_apply_apply]
      rw [h1]
      calc ∑ a, D.eLambdaMat c (emb a) (emb b) * ys a
          ≤ ∑ a, DS.eLambdaMat c a b * ys a := Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (inducedDigraph_eLambdaMat_ge D emb c a b) (hys_nn a)
        _ = ((DS.eLambdaMat c).transpose.mulVec ys) b := by simp [Matrix.mulVec, dotProduct]
        _ ≤ 0 := hys_le b
    have hy_diag : 0 < ((D.eLambdaMat c).transpose.mulVec y) j := by
      have hex_y : ∃ i, 0 < y i := by
        by_contra h0; push Not at h0
        linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hy_nn i)]
      obtain ⟨i0, hi0⟩ := hex_y
      have hpos : 0 < dotProduct y ((D.eLambdaMat c).mulVec x0) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (hy_nn i) (le_of_lt (hx0_pos i)))
          ⟨i0, Finset.mem_univ i0, mul_pos hi0 (hx0_pos i0)⟩
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm] at hpos
      have hoff : ∑ k ∈ S, x0 k * ((D.eLambdaMat c).transpose.mulVec y) k ≤ 0 :=
        Finset.sum_nonpos fun k hk =>
          mul_nonpos_of_nonneg_of_nonpos (hx0_nn k) (hy_off k (Finset.mem_erase.mp hk).1)
      have hsp := Finset.add_sum_erase Finset.univ
        (fun k => x0 k * ((D.eLambdaMat c).transpose.mulVec y) k) (Finset.mem_univ j)
      change 0 < ∑ k, x0 k * ((D.eLambdaMat c).transpose.mulVec y) k at hpos
      change ∑ k ∈ S, _ ≤ 0 at hoff
      have hmul_pos : 0 < x0 j * ((D.eLambdaMat c).transpose.mulVec y) j := by linarith
      exact pos_of_mul_pos_right hmul_pos (hx0_nn j)
    exact ⟨y, hy_nn, hy_j, hy_off, hy_diag⟩
  choose ys hys_nn hys_j hys_off hys_diag using hdel
  let M : Matrix (Fin n) (Fin n) ℝ := D.eLambdaMat c
  let b : Fin n → ℝ := fun j => (M.transpose.mulVec (ys j)) j
  have hb_pos : ∀ j, 0 < b j := hys_diag
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => ys j i / b j
  have hY_nn : ∀ j i, 0 ≤ Y j i := fun j i => div_nonneg (hys_nn j i) (le_of_lt (hb_pos j))
  let R : Matrix (Fin n) (Fin n) ℝ := 1 - Y * M
  have hR_nn : ∀ j k, 0 ≤ R j k := fun j k => by
    have hYM : (Y * M) j k = (M.transpose.mulVec (ys j)) k / b j := by
      simp only [Matrix.mul_apply, Y, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [R, Matrix.sub_apply, Matrix.one_apply, hYM]
    by_cases hjk : j = k
    · subst hjk; simp [b, div_self (ne_of_gt (hb_pos j))]
    · rw [ite_eq_right hjk, zero_sub]
      have : (M.transpose.mulVec (ys j)) k / b j ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hys_off j k (Ne.symm hjk)) (le_of_lt (hb_pos j))
      linarith
  have hRx_lt : ∀ j, (R.mulVec x0) j < x0 j := fun j => by
    have hYMx : ((Y * M).mulVec x0) j = dotProduct (fun i => Y j i) (M.mulVec x0) := by
      rw [← Matrix.mulVec_mulVec]; rfl
    have hpos : 0 < dotProduct (fun i => Y j i) (M.mulVec x0) := by
      have hex_i : ∃ i, 0 < Y j i := by
        by_contra h0; push Not at h0
        have hsum0 : ∑ i, Y j i * M i j = 0 := Finset.sum_eq_zero fun i _ => by
          rw [le_antisymm (h0 i) (hY_nn j i), zero_mul]
        have hsum1 : ∑ i, Y j i * M i j = 1 := by
          simp only [Y, Matrix.of_apply]
          have : ∑ i, ys j i / b j * M i j = (M.transpose.mulVec (ys j)) j / b j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, div_self (ne_of_gt (hb_pos j))]
        linarith
      obtain ⟨i0, hi0⟩ := hex_i
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hY_nn j i) (le_of_lt (hx0_pos i)))
        ⟨i0, Finset.mem_univ i0, mul_pos hi0 (hx0_pos i0)⟩
    have : (R.mulVec x0) j = x0 j - ((Y * M).mulVec x0) j := by
      simp [R, Matrix.sub_mulVec, Matrix.one_mulVec]
    linarith
  obtain ⟨h1R_unit, h1R_inv_nn⟩ := one_sub_isUnit_and_inv_nonneg R hR_nn x0 hx0_strict hRx_lt
  have hYM_eq : Y * M = 1 - R := by ext i j; simp [R]
  have hdet_YM : IsUnit (Y * M).det := by rwa [hYM_eq]
  rw [Matrix.det_mul, IsUnit.mul_iff] at hdet_YM
  have hM_unit : IsUnit M.det := hdet_YM.2
  have hT_eq : M⁻¹ = (1 - R)⁻¹ * Y := by
    have hmul : ((1 - R)⁻¹ * Y) * M = 1 := by
      rw [Matrix.mul_assoc, hYM_eq, Matrix.nonsing_inv_mul (1 - R) h1R_unit]
    calc M⁻¹ = 1 * M⁻¹ := (Matrix.one_mul _).symm
      _ = (((1 - R)⁻¹ * Y) * M) * M⁻¹ := by rw [hmul]
      _ = (1 - R)⁻¹ * Y := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
  let T : Matrix (Fin n) (Fin n) ℝ := M⁻¹
  have hT_nn : ∀ i j, 0 ≤ T i j := fun i j => by
    change 0 ≤ M⁻¹ i j; rw [hT_eq, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h1R_inv_nn i k) (hY_nn k j)
  have hT1_pos : ∀ i, 0 < (T.mulVec (fun _ => 1)) i := fun i => by
    have hnn : 0 ≤ (T.mulVec (fun _ => 1)) i := by
      change 0 ≤ ∑ j, T i j * 1
      exact Finset.sum_nonneg fun j _ => by rw [mul_one]; exact hT_nn i j
    by_contra hle; push Not at hle
    have hz : ∀ j, T i j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hT_nn i k).mp
        (by simpa [Matrix.mulVec, dotProduct] using le_antisymm hle hnn) j (Finset.mem_univ j)
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul M hM_unit) i) i
    simp [T, Matrix.mul_apply, hz] at h1
  -- Irreducibility of `T`: if `S` is nonempty proper with `T_{S, Sᶜ} = 0`, then `M_{S, Sᶜ} = 0`.
  have hT_step : ∀ i j : Fin n, i ≠ j → ∃ t : ℕ, 0 < (T ^ t) i j := by
    intro i j hij
    let Reach : Finset (Fin n) := Finset.univ.filter fun w => ∃ t : ℕ, 0 < (T ^ t) i w
    have hiR : i ∈ Reach := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩
    have hno_out : ∀ u ∈ Reach, ∀ v, v ∉ Reach → T u v = 0 := fun u hu v hv => by
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hu).2
      by_contra hne
      have hpos : 0 < T u v := lt_of_le_of_ne (hT_nn u v) (Ne.symm hne)
      have hpow : 0 < (T ^ (t + 1)) i v := by
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_pos' (fun w _ => mul_nonneg (by
          have : ∀ k a b, 0 ≤ (T ^ k) a b := fun k => by
            induction k with
            | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
            | succ k ih => intro a b; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (ih a z) (hT_nn z b)
          exact this t i w) (hT_nn w v)) ⟨u, Finset.mem_univ u, mul_pos ht hpos⟩
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, hpow⟩)
    have hR_eq : Reach = Finset.univ := by
      by_contra hne
      -- Show `M_{Reach, Reachᶜ} = 0`!
      have hSc_ne : Reachᶜ.Nonempty := by
        by_contra hc; apply hne
        rw [Finset.not_nonempty_iff_eq_empty] at hc
        ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have : x ∈ Reachᶜ := Finset.mem_compl.mpr hx
        simp [hc] at this
      let eC : Fin Reachᶜ.card ≃ ↥Reachᶜ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let TC : Matrix (Fin Reachᶜ.card) (Fin Reachᶜ.card) ℝ := Matrix.of fun a b => T (eC a).val (eC b).val
      have hTC_inj : Function.Injective TC.mulVecLin := fun u v huv => by
        let w : Fin n → ℝ := fun k => if hk : k ∈ Reachᶜ then (u - v) (eC.symm ⟨k, hk⟩) else 0
        have hTw : T.mulVec w = 0 := by
          ext a
          by_cases ha : a ∈ Reach
          · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            exact Finset.sum_eq_zero fun k _ => by
              by_cases hk : k ∈ Reachᶜ
              · simp [hno_out a ha k (Finset.mem_compl.mp hk)]
              · dsimp only [w]; rw [dite_eq_right hk, mul_zero]
          · have haC : a ∈ Reachᶜ := Finset.mem_compl.mpr ha
            let r := eC.symm ⟨a, haC⟩
            have h1 : (T.mulVec w) a = (TC.mulVecLin (u - v)) r := by
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, TC, Matrix.of_apply]
              have hara : (eC r).val = a := congrArg Subtype.val (eC.apply_symm_apply ⟨a, haC⟩)
              rw [hara]
              calc ∑ k, T a k * w k
                  = ∑ k ∈ Reachᶜ, T a k * w k :=
                      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
                        dsimp only [w]; rw [dite_eq_right hk, mul_zero]).symm
                _ = ∑ p : ↥Reachᶜ, T a p.val * w p.val := (Finset.sum_coe_sort Reachᶜ _).symm
                _ = ∑ b, T a (eC b).val * w (eC b).val := (Equiv.sum_comp eC _).symm
                _ = ∑ b, T a (eC b).val * (u - v) b := Finset.sum_congr rfl fun b _ => by
                      simp only [w, (eC b).property, ↓reduceDIte, Subtype.coe_eta, eC.symm_apply_apply]
            rw [h1, map_sub, huv, sub_self]; rfl
        have hw0 : w = 0 := by
          have := congrArg M.mulVec hTw
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
          exact this
        ext b
        have hb := congrFun hw0 (eC b).val
        simp only [w, (eC b).property, ↓reduceDIte, Subtype.coe_eta, eC.symm_apply_apply,
          Pi.sub_apply, Pi.zero_apply] at hb
        linarith
      have hM_zero : ∀ a ∈ Reach, ∀ b ∈ Reachᶜ, M a b = 0 := fun a ha b hb => by
        have hcol0 : ∀ s : Fin Reachᶜ.card, ∑ t : Fin Reachᶜ.card, M a (eC t).val * TC t s = 0 := fun s => by
          have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv M hM_unit) a) (eC s).val
          have hne_as : a ≠ (eC s).val := fun heq => Finset.mem_compl.mp (eC s).property (heq ▸ ha)
          rw [Matrix.one_apply, ite_eq_right hne_as, Matrix.mul_apply] at h1
          calc ∑ t, M a (eC t).val * TC t s
              = ∑ p : ↥Reachᶜ, M a p.val * T p.val (eC s).val := by
                  dsimp only [TC]
                  exact Equiv.sum_comp eC (fun p : ↥Reachᶜ => M a p.val * T p.val (eC s).val)
            _ = ∑ k ∈ Reachᶜ, M a k * T k (eC s).val :=
                  Finset.sum_coe_sort Reachᶜ (fun k => M a k * T k (eC s).val)
            _ = ∑ k, M a k * T k (eC s).val := Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
                  have hkR : k ∈ Reach := by by_contra h; exact hk (Finset.mem_compl.mpr h)
                  simp [hno_out k hkR (eC s).val (Finset.mem_compl.mp (eC s).property)]
            _ = 0 := h1
        have hlin : TC.transpose.mulVecLin (fun t => M a (eC t).val) = 0 := by
          ext s
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
          calc ∑ t, TC t s * M a (eC t).val = ∑ t, M a (eC t).val * TC t s :=
                  Finset.sum_congr rfl fun t _ => mul_comm _ _
            _ = 0 := hcol0 s
        have hunitTC : IsUnit TC := (Matrix.mulVec_injective_iff_isUnit).mp hTC_inj
        have hunitTCT : IsUnit TC.transpose := by
          rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
          exact (Matrix.isUnit_iff_isUnit_det TC).mp hunitTC
        have hvec0 : (fun t => M a (eC t).val) = 0 :=
          (Matrix.mulVec_injective_iff_isUnit).mpr hunitTCT (by
            rw [Matrix.mulVec_zero]; exact hlin)
        let r := eC.symm ⟨b, hb⟩
        have := congrFun hvec0 r
        have hbr : (eC r).val = b := congrArg Subtype.val (eC.apply_symm_apply ⟨b, hb⟩)
        simpa [hbr] using this
      -- Contradicts strong connectivity of `D`!
      obtain ⟨b0, hb0⟩ := hSc_ne
      obtain ⟨t, _, hwk⟩ := hsc i b0 (fun heq => Finset.mem_compl.mp hb0 (heq ▸ hiR))
      have henter : ∀ (k : ℕ) (u v : Fin n), u ∈ Reach → v ∈ Reachᶜ → D.hasWalk k u v →
          ∃ a ∈ Reach, ∃ b ∈ Reachᶜ, D.adj a b = true := by
        intro k; induction k with
        | zero => intro u v hu hv h; change u = v at h; subst h; exact False.elim (Finset.mem_compl.mp hv hu)
        | succ k ih =>
            intro u v hu hv ⟨w, huw, hwv⟩
            by_cases hwR : w ∈ Reach
            · exact ih w v hwR hv hwv
            · exact ⟨u, hu, w, Finset.mem_compl.mpr hwR, huw⟩
      obtain ⟨a, ha, b, hb, hab⟩ := henter t i b0 hiR hb0 hwk
      linarith [hM_zero a ha b hb, hM_arc_pos' a b hab]
    have hjR : j ∈ Reach := by rw [hR_eq]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hjR).2
  exact ⟨n, D, hn2, hfree, hsc, hM_unit, hT_nn, hT1_pos, fun i j => by
    by_cases hij : i = j
    · subst hij; exact ⟨0, by simp⟩
    · exact hT_step i j hij⟩

/-- Helper: cyclic shift distance on `Fin h` (`(t2 - t1) mod h`). -/
private def crShift {h : ℕ} (t1 t2 : Fin h) : ℕ := (t2.val + h - t1.val) % h

private lemma crShift_self {h : ℕ} (t : Fin h) : crShift t t = 0 := by
  dsimp only [crShift]; rw [show t.val + h - t.val = h by have := t.isLt; omega, Nat.mod_self]

private lemma crShift_eq_zero_iff {h : ℕ} (t1 t2 : Fin h) : crShift t1 t2 = 0 ↔ t1 = t2 := by
  constructor
  · intro hz; apply Fin.ext; dsimp only [crShift] at hz
    have := t1.isLt; have := t2.isLt
    by_cases hle : t1.val ≤ t2.val
    · rw [show t2.val + h - t1.val = (t2.val - t1.val) + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hz; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
  · rintro rfl; exact crShift_self t1

private lemma crShift_add_mod {h : ℕ} (t1 t2 t3 : Fin h) :
    (crShift t1 t2 + crShift t2 t3) % h = crShift t1 t3 := by
  have h1 := t1.isLt; have h2 := t2.isLt; have h3 := t3.isLt
  have hh : 0 < h := by omega
  have hstep : ∀ a b : Fin h, (a.val + crShift a b) % h = b.val := fun a b => by
    dsimp only [crShift]; have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · rw [show b.val + h - a.val = (b.val - a.val) + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : b.val - a.val < h), show a.val + (b.val - a.val) = b.val by omega,
        Nat.mod_eq_of_lt hb]
    · rw [Nat.mod_eq_of_lt (by omega : b.val + h - a.val < h), show a.val + (b.val + h - a.val) = b.val + h by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hsum : (t1.val + (crShift t1 t2 + crShift t2 t3)) % h = t3.val := by
    have hm1 : (t1.val + (crShift t1 t2 + crShift t2 t3)) % h =
        ((t1.val + crShift t1 t2) % h + crShift t2 t3) % h := by
      rw [← add_assoc, Nat.mod_add_mod]
    rw [hm1, hstep t1 t2, hstep t2 t3]
  have hval : ((t1.val + (crShift t1 t2 + crShift t2 t3)) % h + h - t1.val) % h =
      (crShift t1 t2 + crShift t2 t3) % h := by
    set s := (crShift t1 t2 + crShift t2 t3) % h
    have hs : s < h := Nat.mod_lt _ hh
    have hm : (t1.val + (crShift t1 t2 + crShift t2 t3)) % h = (t1.val + s) % h := by
      dsimp only [s]; rw [Nat.add_mod_mod]
    rw [hm]
    by_cases hlt : t1.val + s < h
    · rw [Nat.mod_eq_of_lt hlt, show t1.val + s + h - t1.val = s + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hs]
    · rw [show t1.val + s = (t1.val + s - h) + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : t1.val + s - h < h), show t1.val + s - h + h - t1.val = s by omega,
        Nat.mod_eq_of_lt hs]
  rw [hsum] at hval; exact hval.symm

private lemma crShift_out_card {h bound : ℕ} (hh : 0 < h) (hb : bound < h) (t1 : Fin h) :
    (Finset.univ.filter fun t2 : Fin h => 1 ≤ crShift t1 t2 ∧ crShift t1 t2 ≤ bound).card = bound := by
  have hadd : ∀ s : ℕ, s < h → crShift t1 ⟨(t1.val + s) % h, Nat.mod_lt _ hh⟩ = s := fun s hs => by
    dsimp only [crShift]; have ht1 := t1.isLt
    by_cases hlt : t1.val + s < h
    · rw [Nat.mod_eq_of_lt hlt, show t1.val + s + h - t1.val = s + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hs]
    · rw [show t1.val + s = (t1.val + s - h) + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : t1.val + s - h < h), show t1.val + s - h + h - t1.val = s by omega,
        Nat.mod_eq_of_lt hs]
  have hinj : ∀ a b : Fin h, crShift t1 a = crShift t1 b → a = b := fun a b hab => by
    have hstep : ∀ x : Fin h, (t1.val + crShift t1 x) % h = x.val := fun x => by
      dsimp only [crShift]; have ht1 := t1.isLt; have hx := x.isLt
      by_cases hle : t1.val ≤ x.val
      · rw [show x.val + h - t1.val = (x.val - t1.val) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x.val - t1.val < h), show t1.val + (x.val - t1.val) = x.val by omega,
          Nat.mod_eq_of_lt hx]
      · rw [Nat.mod_eq_of_lt (by omega : x.val + h - t1.val < h), show t1.val + (x.val + h - t1.val) = x.val + h by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    exact Fin.ext (by rw [← hstep a, hab, hstep b])
  exact (Finset.card_bij (fun t2 _ => crShift t1 t2 - 1)
    (fun t2 ht2 => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht2).2; omega))
    (fun a ha b hb' heq => hinj a b (by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb').2; omega))
    (fun s hs => by
      have hs' := Finset.mem_range.mp hs
      refine ⟨⟨(t1.val + (s + 1)) % h, Nat.mod_lt _ hh⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hadd (s + 1) (by omega)]; omega⟩,
        by rw [hadd (s + 1) (by omega)]; omega⟩)).trans (Finset.card_range bound)

private lemma crShift_in_card {h bound : ℕ} (hh : 0 < h) (hb : bound < h) (t2 : Fin h) :
    (Finset.univ.filter fun t1 : Fin h => 1 ≤ crShift t1 t2 ∧ crShift t1 t2 ≤ bound).card = bound := by
  have hsub : ∀ s : ℕ, s < h → crShift ⟨(t2.val + h - s) % h, Nat.mod_lt _ hh⟩ t2 = s := fun s hs => by
    dsimp only [crShift]; have ht2 := t2.isLt
    by_cases hle : s ≤ t2.val
    · rw [show t2.val + h - s = (t2.val - s) + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : t2.val - s < h), show t2.val + h - (t2.val - s) = s + h by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · rw [Nat.mod_eq_of_lt (by omega : t2.val + h - s < h), show t2.val + h - (t2.val + h - s) = s by omega,
        Nat.mod_eq_of_lt hs]
  have hinj : ∀ a b : Fin h, crShift a t2 = crShift b t2 → a = b := fun a b hab => by
    have hstep : ∀ x : Fin h, (t2.val + h - crShift x t2) % h = x.val := fun x => by
      dsimp only [crShift]; have ht2 := t2.isLt; have hx := x.isLt
      by_cases hle : x.val ≤ t2.val
      · rw [show t2.val + h - x.val = (t2.val - x.val) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : t2.val - x.val < h), show t2.val + h - (t2.val - x.val) = x.val + h by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · rw [Nat.mod_eq_of_lt (by omega : t2.val + h - x.val < h), show t2.val + h - (t2.val + h - x.val) = x.val by omega,
          Nat.mod_eq_of_lt hx]
    exact Fin.ext (by rw [← hstep a, hab, hstep b])
  exact (Finset.card_bij (fun t1 _ => crShift t1 t2 - 1)
    (fun t1 ht1 => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht1).2; omega))
    (fun a ha b hb' heq => hinj a b (by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb').2; omega))
    (fun s hs => by
      have hs' := Finset.mem_range.mp hs
      refine ⟨⟨(t2.val + h - (s + 1)) % h, Nat.mod_lt _ hh⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsub (s + 1) (by omega)]; omega⟩,
        by rw [hsub (s + 1) (by omega)]; omega⟩)).trans (Finset.card_range bound)

/-- Helper: build an `h`-layer matching-omitted digraph from a base `B` (`M_B 1 = 2 k 1`). -/
private noncomputable def layeredMatchDigraph {m h : ℕ} (B : OrientedDigraph m) (k : ℕ)
    (h2kh : 2 * k < h) : OrientedDigraph (Fintype.card (Fin h × Fin m)) :=
  let e := Fintype.equivFin (Fin h × Fin m)
  { adj := fun x y =>
      let (t1, u) := e.symm x
      let (t2, v) := e.symm y
      if t1 = t2 then B.adj u v
      else decide (1 ≤ crShift t1 t2 ∧ crShift t1 t2 ≤ k ∧ u ≠ v)
    irrefl := fun x => by simp [B.irrefl]
    antisymm := fun x y hxy => by
      rcases hx : e.symm x with ⟨t1, u⟩
      rcases hy : e.symm y with ⟨t2, v⟩
      simp only [hx, hy] at hxy ⊢
      by_cases ht : t1 = t2
      · subst ht; simpa using B.antisymm u v (by simpa using hxy)
      · have ht' : t2 ≠ t1 := Ne.symm ht
        simp only [ht, ↓reduceIte, decide_eq_true_eq] at hxy
        simp only [ht', ↓reduceIte, decide_eq_false_iff_not]
        intro ⟨h1, h2, _⟩
        have hsum := crShift_add_mod t1 t2 t1
        rw [crShift_self] at hsum
        have hlt : crShift t1 t2 + crShift t2 t1 < h := by omega
        rw [Nat.mod_eq_of_lt hlt] at hsum; omega }

/-- Shared setup from a hypothetical `v(M(c)) > 0` counterexample at rational `c ≥ 1`:
    extracts minimal `D`, positive integer blowup `mult ≥ 4`, `k ≥ 2`, `B = indepBlowup D mult`
    with `M(c)_B 1 = 2 k 1`, `C = M(c)_D diag(mult)` invertible, and `T = M(c)_D⁻¹ ≥ 0` irreducible. -/
private lemma minimal_rat_mC_blowup_setup {Q : ℕ} {cq : ℚ} (hcq : 1 ≤ cq)
    (hex : ∃ (n : ℕ), 0 < n ∧ ∃ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe Q ∧
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
        ∀ i, 0 < ((D.eLambdaMat (cq : ℝ)).mulVec x) i) :
    ∃ (n : ℕ) (D : OrientedDigraph n) (k : ℕ) (mult : Fin n → ℕ),
      2 ≤ n ∧ 2 ≤ k ∧ (∀ i, 4 ≤ mult i) ∧ ¬D.hasDirectedCycleLe Q ∧
      (∀ i j : Fin n, i ≠ j → ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t i j) ∧
      IsUnit (D.eLambdaMat (cq : ℝ)).det ∧
      (∀ i j : Fin n, 0 ≤ (D.eLambdaMat (cq : ℝ))⁻¹ i j) ∧
      (∀ i j : Fin n, ∃ t : ℕ, 0 < ((D.eLambdaMat (cq : ℝ))⁻¹ ^ t) i j) ∧
      (∀ i : Fin n, (D.eLambdaMat (cq : ℝ)).mulVec (fun j => (mult j : ℝ)) i = 2 * (k : ℝ)) := by
  have hcR : (1 : ℝ) ≤ (cq : ℝ) := by exact_mod_cast hcq
  obtain ⟨n, D, hn2, hfree, hsc, hM_unit, hT_nn, hT1_pos, hT_step⟩ :=
    minimal_mC_ce_invertible_nonneg hcR hex
  -- Express `M` over `ℚ` to clear denominators of `T 1` cleanly!
  let Mq : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j =>
      (cq + 1) * (if D.adj i j = true then 1 else 0) -
      (cq - 1) * (if D.adj j i = true then 1 else 0) -
      (1 / 2 : ℚ) * (if D.cumBall 2 i j = true then 1 else 0) -
      (1 / 2 : ℚ) * (if D.cumBall 2 j i = true then 1 else 0)
  have hcast : ∀ i j, ((Mq i j : ℚ) : ℝ) = D.eLambdaMat (cq : ℝ) i j := fun i j => by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
    simp only [Mq, Matrix.of_apply, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat]
    push_cast; split_ifs <;> ring
  have hMq_map : Mq.map (algebraMap ℚ ℝ) = D.eLambdaMat (cq : ℝ) := by
    ext i j; simp [hcast]
  have hdet_q : Mq.det ≠ 0 := fun hz => by
    have : (D.eLambdaMat (cq : ℝ)).det = 0 := by
      rw [← hMq_map]
      change ((algebraMap ℚ ℝ).mapMatrix Mq).det = 0
      rw [← RingHom.map_det, hz, map_zero]
    exact hM_unit.ne_zero this
  let Tq : Matrix (Fin n) (Fin n) ℚ := Mq⁻¹
  have hTq_map : Tq.map (algebraMap ℚ ℝ) = (D.eLambdaMat (cq : ℝ))⁻¹ := by
    have h1 : IsUnit Mq.det := isUnit_iff_ne_zero.mpr hdet_q
    have hmul : Tq.map (algebraMap ℚ ℝ) * D.eLambdaMat (cq : ℝ) = 1 := by
      rw [← hMq_map, ← Matrix.map_mul, Matrix.nonsing_inv_mul Mq h1]
      ext i j; simp [Matrix.one_apply]
    calc Tq.map (algebraMap ℚ ℝ)
        = (Tq.map (algebraMap ℚ ℝ) * D.eLambdaMat (cq : ℝ)) * (D.eLambdaMat (cq : ℝ))⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_unit, Matrix.mul_one]
      _ = (D.eLambdaMat (cq : ℝ))⁻¹ := by rw [hmul, Matrix.one_mul]
  let uq : Fin n → ℚ := Tq.mulVec (fun _ => 1)
  have huq_pos : ∀ i, 0 < uq i := fun i => by
    have hR : ((uq i : ℚ) : ℝ) = ((D.eLambdaMat (cq : ℝ))⁻¹.mulVec (fun _ => 1)) i := by
      simp only [uq, ← hTq_map, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one]
      push_cast; rfl
    exact_mod_cast (hR.symm ▸ hT1_pos i)
  let den : ℕ := ∏ i : Fin n, (uq i).den
  have hden_pos : 0 < den := Finset.prod_pos fun i _ => (uq i).den_pos
  let k : ℕ := 2 * den
  have hk2 : 2 ≤ k := by omega
  let mult : Fin n → ℕ := fun i => (uq i * (2 * (k : ℚ))).num.toNat
  have hmult_eq : ∀ i, (mult i : ℚ) = uq i * (2 * (k : ℚ)) := fun i => by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j : Fin n => (uq j).den) (Finset.mem_univ i)
    have hval : uq i * (2 * (k : ℚ)) = ((uq i).num * (4 * (t : ℤ)) : ℚ) := by
      have hdne : ((uq i).den : ℚ) ≠ 0 := by exact_mod_cast (uq i).den_pos.ne'
      calc uq i * (2 * (k : ℚ))
          = (((uq i).num : ℚ) / ((uq i).den : ℚ)) * (4 * (((uq i).den : ℚ) * (t : ℚ))) := by
              rw [Rat.num_div_den]; dsimp only [k, den]; rw [ht]; push_cast; ring
        _ = ((uq i).num : ℚ) * (4 * (t : ℚ)) := by field_simp [hdne]
        _ = ((uq i).num * (4 * (t : ℤ)) : ℚ) := by push_cast; rfl
    have hnn : 0 ≤ (uq i).num * (4 * (t : ℤ)) := by
      have : 0 ≤ uq i * (2 * (k : ℚ)) := mul_nonneg (le_of_lt (huq_pos i)) (by positivity)
      rw [hval] at this; exact_mod_cast this
    rw [show mult i = ((uq i).num * (4 * (t : ℤ))).toNat by dsimp [mult]; rw [hval]; norm_cast, hval]
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hmult_ge4 : ∀ i, 4 ≤ mult i := fun i => by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j : Fin n => (uq j).den) (Finset.mem_univ i)
    have ht_pos : 0 < t := by
      by_contra h0; push Not at h0
      have hd0 : den = 0 := by dsimp only [den]; rw [ht, Nat.le_zero.mp h0, mul_zero]
      omega
    have hnum_pos : 1 ≤ (uq i).num := by
      have hpos_q : (0 : ℚ) < uq i := huq_pos i
      have : 0 < (uq i).num := Rat.num_pos.mpr hpos_q
      omega
    have hval : (mult i : ℚ) = (4 * ((uq i).num * (t : ℤ)) : ℚ) := by
      rw [hmult_eq i]
      have hdne : ((uq i).den : ℚ) ≠ 0 := by exact_mod_cast (uq i).den_pos.ne'
      calc uq i * (2 * (k : ℚ))
          = (((uq i).num : ℚ) / ((uq i).den : ℚ)) * (4 * (((uq i).den : ℚ) * (t : ℚ))) := by
              rw [Rat.num_div_den]; dsimp only [k, den]; rw [ht]; push_cast; ring
        _ = (4 * ((uq i).num * (t : ℤ)) : ℚ) := by field_simp [hdne]; push_cast; ring
    have hZ : (4 : ℤ) ≤ (mult i : ℤ) := by
      have : (mult i : ℤ) = 4 * ((uq i).num * (t : ℤ)) := by exact_mod_cast hval
      nlinarith
    exact_mod_cast hZ
  have hM_mult : ∀ i, (D.eLambdaMat (cq : ℝ)).mulVec (fun j => (mult j : ℝ)) i = 2 * (k : ℝ) := by
    intro i
    have hR : ∀ j, (mult j : ℝ) = (2 * (k : ℝ)) * ((D.eLambdaMat (cq : ℝ))⁻¹.mulVec (fun _ => 1)) j := by
      intro j
      have hj : (mult j : ℝ) = ((uq j : ℚ) : ℝ) * (2 * (k : ℝ)) := by exact_mod_cast hmult_eq j
      rw [hj]
      have h2 : ((uq j : ℚ) : ℝ) = ((D.eLambdaMat (cq : ℝ))⁻¹.mulVec (fun _ => 1)) j := by
        simp only [uq, ← hTq_map, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one]
        push_cast; rfl
      rw [h2]; ring
    have hvec : (fun j => (mult j : ℝ)) =
        (2 * (k : ℝ)) • (D.eLambdaMat (cq : ℝ))⁻¹.mulVec (fun _ => 1) := by ext j; exact hR j
    rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hM_unit, Matrix.one_mulVec]
    simp
  exact ⟨n, D, k, mult, hn2, hk2, hmult_ge4, hfree, hsc, hM_unit, hT_nn, hT_step, hM_mult⟩

private lemma ch3_diff_pt_aux {h N k : ℕ}
    (shift : Fin h → Fin h → ℕ) (B : OrientedDigraph N)
    (t0 t1 t2 : Fin h) (v0 v1 : Fin N)
    (ht01 : t0 ≠ t1) (ht12 : t1 ≠ t2) (ht02 : t0 ≠ t2) (hv01 : v0 ≠ v1)
    (hsc01 : 1 ≤ shift t0 t1 ∧ shift t0 t1 ≤ k)
    (hsc12 : 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k)
    (hsc02 : 1 ≤ shift t0 t2 ∧ shift t0 t2 ≤ k)
    (a' b : Fin h) (u' w : Fin N) :
    let ga : Bool :=
      if a' = b then B.adj u' w
      else if a' = t0 ∧ b = t1 ∧ u' = v0 ∧ w = v0 then true
      else if a' = t1 ∧ b = t2 ∧ u' = v0 ∧ w = v0 then true
      else if a' = t0 ∧ b = t2 ∧ u' = v0 ∧ w = v0 then false
      else if a' = t0 ∧ b = t2 ∧ u' = v0 ∧ w = v1 then false
      else if a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v0 then false
      else if a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v1 then true
      else decide (1 ≤ shift a' b ∧ shift a' b ≤ k ∧ u' ≠ w)
    let fa : Bool :=
      if a' = b then B.adj u' w
      else decide (1 ≤ shift a' b ∧ shift a' b ≤ k ∧ u' ≠ w)
    ((if ga = true then (1 : ℤ) else 0) - (if fa = true then (1 : ℤ) else 0)) =
      (if a' = t0 ∧ b = t1 ∧ u' = v0 ∧ w = v0 then 1 else 0) +
      (if a' = t1 ∧ b = t2 ∧ u' = v0 ∧ w = v0 then 1 else 0) -
      (if a' = t0 ∧ b = t2 ∧ u' = v0 ∧ w = v1 then 1 else 0) -
      (if a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v0 then 1 else 0) +
      (if a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v1 then 1 else 0) := by
  intro ga fa
  dsimp only [ga, fa]
  by_cases hab : a' = b
  · subst hab
    have n1 : ¬(a' = t0 ∧ a' = t1 ∧ u' = v0 ∧ w = v0) := fun h => ht01 (h.1.symm.trans h.2.1)
    have n2 : ¬(a' = t1 ∧ a' = t2 ∧ u' = v0 ∧ w = v0) := fun h => ht12 (h.1.symm.trans h.2.1)
    have n3 : ¬(a' = t0 ∧ a' = t2 ∧ u' = v0 ∧ w = v1) := fun h => ht02 (h.1.symm.trans h.2.1)
    have n4 : ¬(a' = t0 ∧ a' = t2 ∧ u' = v1 ∧ w = v0) := fun h => ht02 (h.1.symm.trans h.2.1)
    have n5 : ¬(a' = t0 ∧ a' = t2 ∧ u' = v1 ∧ w = v1) := fun h => ht02 (h.1.symm.trans h.2.1)
    simp [n1, n2, n3, n4, n5]
  · simp only [hab, ↓reduceIte]
    by_cases c1 : a' = t0 ∧ b = t1 ∧ u' = v0 ∧ w = v0
    · rcases c1 with ⟨rfl, rfl, rfl, rfl⟩
      simp only [ht12, ht01, hsc01, ↓reduceIte, and_true, and_false,
        hv01, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
      norm_num
    · by_cases c2 : a' = t1 ∧ b = t2 ∧ u' = v0 ∧ w = v0
      · rcases c2 with ⟨rfl, rfl, rfl, rfl⟩
        simp only [ht01.symm, hsc12, ↓reduceIte, and_true, true_and, and_false, false_and,
          ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
        norm_num
      · by_cases c3 : a' = t0 ∧ b = t2 ∧ u' = v0 ∧ w = v0
        · rcases c3 with ⟨rfl, rfl, rfl, rfl⟩
          simp only [ht01, hv01, ↓reduceIte, and_true, true_and, and_false,
            ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
          norm_num
        · by_cases c4 : a' = t0 ∧ b = t2 ∧ u' = v0 ∧ w = v1
          · rcases c4 with ⟨rfl, rfl, rfl, rfl⟩
            simp [ht01, hv01, hv01.symm, hsc02]
          · by_cases c5 : a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v0
            · rcases c5 with ⟨rfl, rfl, rfl, rfl⟩
              simp [ht01, hv01, hv01.symm, hsc02]
            · by_cases c6 : a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v1
              · rcases c6 with ⟨rfl, rfl, rfl, rfl⟩
                simp [ht01, hv01.symm, hsc02]
              · simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte, sub_self, zero_add]

private lemma ch3_deg_diff_out_aux {h N k : ℕ} (shift : Fin h → Fin h → ℕ)
    (B : OrientedDigraph N) (t0 t1 t2 : Fin h) (v0 v1 : Fin N)
    (ht01 : t0 ≠ t1) (ht12 : t1 ≠ t2) (ht02 : t0 ≠ t2) (hv01 : v0 ≠ v1)
    (hsc01 : 1 ≤ shift t0 t1 ∧ shift t0 t1 ≤ k)
    (hsc12 : 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k)
    (hsc02 : 1 ≤ shift t0 t2 ∧ shift t0 t2 ≤ k)
    (ga_fn fa_fn : Fin h → Fin h → Fin N → Fin N → Bool)
    (hga : ∀ a' b u' w, ga_fn a' b u' w =
      if a' = b then B.adj u' w
      else if a' = t0 ∧ b = t1 ∧ u' = v0 ∧ w = v0 then true
      else if a' = t1 ∧ b = t2 ∧ u' = v0 ∧ w = v0 then true
      else if a' = t0 ∧ b = t2 ∧ u' = v0 ∧ w = v0 then false
      else if a' = t0 ∧ b = t2 ∧ u' = v0 ∧ w = v1 then false
      else if a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v0 then false
      else if a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v1 then true
      else decide (1 ≤ shift a' b ∧ shift a' b ≤ k ∧ u' ≠ w))
    (hfa : ∀ a' b u' w, fa_fn a' b u' w =
      if a' = b then B.adj u' w
      else decide (1 ≤ shift a' b ∧ shift a' b ≤ k ∧ u' ≠ w))
    (a' : Fin h) (u' : Fin N) :
    ∑ b : Fin h, ∑ w : Fin N,
      ((if ga_fn a' b u' w = true then (1 : ℤ) else 0) -
       (if fa_fn a' b u' w = true then (1 : ℤ) else 0)) =
    if a' = t1 ∧ u' = v0 then 1 else 0 := by
  have hpt : ∀ b w,
      ((if ga_fn a' b u' w = true then (1 : ℤ) else 0) -
       (if fa_fn a' b u' w = true then (1 : ℤ) else 0)) =
      (if a' = t0 ∧ b = t1 ∧ u' = v0 ∧ w = v0 then 1 else 0) +
      (if a' = t1 ∧ b = t2 ∧ u' = v0 ∧ w = v0 then 1 else 0) -
      (if a' = t0 ∧ b = t2 ∧ u' = v0 ∧ w = v1 then 1 else 0) -
      (if a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v0 then 1 else 0) +
      (if a' = t0 ∧ b = t2 ∧ u' = v1 ∧ w = v1 then 1 else 0) := fun b w => by
    rw [hga, hfa]
    exact ch3_diff_pt_aux shift B t0 t1 t2 v0 v1 ht01 ht12 ht02 hv01 hsc01 hsc12 hsc02 a' b u' w
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm : ∀ (p q : Fin h) (x y : Fin N),
      ∑ b : Fin h, ∑ w : Fin N, (if a' = p ∧ b = q ∧ u' = x ∧ w = y then (1 : ℤ) else 0) =
        if a' = p ∧ u' = x then 1 else 0 := fun p q x y => by
    by_cases hp : a' = p ∧ u' = x
    · simp only [hp, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
      · simp
      · intro b _ hb; simp [hb]
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun w _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, _, h2, _⟩; exact hp ⟨h1, h2⟩
  rw [hterm t0 t1 v0 v0, hterm t1 t2 v0 v0, hterm t0 t2 v0 v1, hterm t0 t2 v1 v0, hterm t0 t2 v1 v1]
  by_cases h00 : a' = t0 ∧ u' = v0
  · rcases h00 with ⟨rfl, rfl⟩; simp [ht01, hv01]
  · by_cases h01 : a' = t0 ∧ u' = v1
    · rcases h01 with ⟨rfl, rfl⟩; simp [ht01, hv01.symm]
    · by_cases h10 : a' = t1 ∧ u' = v0
      · rcases h10 with ⟨rfl, rfl⟩; simp [ht01.symm]
      · simp [h00, h01, h10]

private lemma ch3_deg_diff_in_aux {h N k : ℕ} (shift : Fin h → Fin h → ℕ)
    (B : OrientedDigraph N) (t0 t1 t2 : Fin h) (v0 v1 : Fin N)
    (ht01 : t0 ≠ t1) (ht12 : t1 ≠ t2) (ht02 : t0 ≠ t2) (hv01 : v0 ≠ v1)
    (hsc01 : 1 ≤ shift t0 t1 ∧ shift t0 t1 ≤ k)
    (hsc12 : 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k)
    (hsc02 : 1 ≤ shift t0 t2 ∧ shift t0 t2 ≤ k)
    (ga_fn fa_fn : Fin h → Fin h → Fin N → Fin N → Bool)
    (hga : ∀ a b' u w', ga_fn a b' u w' =
      if a = b' then B.adj u w'
      else if a = t0 ∧ b' = t1 ∧ u = v0 ∧ w' = v0 then true
      else if a = t1 ∧ b' = t2 ∧ u = v0 ∧ w' = v0 then true
      else if a = t0 ∧ b' = t2 ∧ u = v0 ∧ w' = v0 then false
      else if a = t0 ∧ b' = t2 ∧ u = v0 ∧ w' = v1 then false
      else if a = t0 ∧ b' = t2 ∧ u = v1 ∧ w' = v0 then false
      else if a = t0 ∧ b' = t2 ∧ u = v1 ∧ w' = v1 then true
      else decide (1 ≤ shift a b' ∧ shift a b' ≤ k ∧ u ≠ w'))
    (hfa : ∀ a b' u w', fa_fn a b' u w' =
      if a = b' then B.adj u w'
      else decide (1 ≤ shift a b' ∧ shift a b' ≤ k ∧ u ≠ w'))
    (b' : Fin h) (w' : Fin N) :
    ∑ a : Fin h, ∑ u : Fin N,
      ((if ga_fn a b' u w' = true then (1 : ℤ) else 0) -
       (if fa_fn a b' u w' = true then (1 : ℤ) else 0)) =
    if b' = t1 ∧ w' = v0 then 1 else 0 := by
  have hpt : ∀ a u,
      ((if ga_fn a b' u w' = true then (1 : ℤ) else 0) -
       (if fa_fn a b' u w' = true then (1 : ℤ) else 0)) =
      (if a = t0 ∧ b' = t1 ∧ u = v0 ∧ w' = v0 then 1 else 0) +
      (if a = t1 ∧ b' = t2 ∧ u = v0 ∧ w' = v0 then 1 else 0) -
      (if a = t0 ∧ b' = t2 ∧ u = v0 ∧ w' = v1 then 1 else 0) -
      (if a = t0 ∧ b' = t2 ∧ u = v1 ∧ w' = v0 then 1 else 0) +
      (if a = t0 ∧ b' = t2 ∧ u = v1 ∧ w' = v1 then 1 else 0) := fun a u => by
    rw [hga, hfa]
    exact ch3_diff_pt_aux shift B t0 t1 t2 v0 v1 ht01 ht12 ht02 hv01 hsc01 hsc12 hsc02 a b' u w'
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm : ∀ (p q : Fin h) (x y : Fin N),
      ∑ a : Fin h, ∑ u : Fin N, (if a = p ∧ b' = q ∧ u = x ∧ w' = y then (1 : ℤ) else 0) =
        if b' = q ∧ w' = y then 1 else 0 := fun p q x y => by
    by_cases hq : b' = q ∧ w' = y
    · simp only [hq, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
      · simp
      · intro a _ ha; simp [ha]
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ => ?_
      rw [ite_eq_right]; rintro ⟨_, h1, _, h2⟩; exact hq ⟨h1, h2⟩
  rw [hterm t0 t1 v0 v0, hterm t1 t2 v0 v0, hterm t0 t2 v0 v1, hterm t0 t2 v1 v0, hterm t0 t2 v1 v1]
  by_cases h20 : b' = t2 ∧ w' = v0
  · rcases h20 with ⟨rfl, rfl⟩; simp [ht12.symm, hv01]
  · by_cases h21 : b' = t2 ∧ w' = v1
    · rcases h21 with ⟨rfl, rfl⟩; simp [ht12.symm, hv01.symm]
    · by_cases h10 : b' = t1 ∧ w' = v0
      · rcases h10 with ⟨rfl, rfl⟩; simp [ht12]
      · simp [h20, h21, h10]

private lemma ch3_gadget_row_aux {h N k : ℕ} (_hk2 : 2 ≤ k) (hN1 : 1 ≤ N)
    (hh_pos : 0 < h) (h2kh : 2 * k < h)
    (B : OrientedDigraph N) (G : OrientedDigraph (Fintype.card (Fin h × Fin N)))
    (eL : Fin h × Fin N ≃ Fin (Fintype.card (Fin h × Fin N)))
    (t0 t1 t2 : Fin h) (v0 v1 : Fin N)
    (ht01 : t0 ≠ t1) (ht12 : t1 ≠ t2) (ht02 : t0 ≠ t2) (hv01 : v0 ≠ v1)
    (hsc01 : 1 ≤ crShift t0 t1 ∧ crShift t0 t1 ≤ k)
    (hsc12 : 1 ≤ crShift t1 t2 ∧ crShift t1 t2 ≤ k)
    (hsc02 : 1 ≤ crShift t0 t2 ∧ crShift t0 t2 ≤ k)
    (hG_adj_e : ∀ a b u w, G.adj (eL (a, u)) (eL (b, w)) =
      if a = b then B.adj u w
      else if a = t0 ∧ b = t1 ∧ u = v0 ∧ w = v0 then true
      else if a = t1 ∧ b = t2 ∧ u = v0 ∧ w = v0 then true
      else if a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v0 then false
      else if a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v1 then false
      else if a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v0 then false
      else if a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v1 then true
      else decide (1 ≤ crShift a b ∧ crShift a b ≤ k ∧ u ≠ w))
    (hG_ball2 : ∀ a b u w, G.cumBall 2 (eL (a, u)) (eL (b, w)) = true ↔
      if a = b then B.cumBall 2 u w = true
      else 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k)
    (hB_row : ∀ u : Fin N, (B.eLambdaMat (3 / 2)).mulVec (fun _ => 1) u = 2 * (k : ℝ))
    (F : OrientedDigraph (Fintype.card (Fin h × Fin N)))
    (hF_adj_e : ∀ a' b' u' w', F.adj (eL (a', u')) (eL (b', w')) =
      if a' = b' then B.adj u' w'
      else decide (1 ≤ crShift a' b' ∧ crShift a' b' ≤ k ∧ u' ≠ w'))
    (x : Fin (Fintype.card (Fin h × Fin N))) :
    (G.eLambdaMat (3 / 2)).mulVec (fun _ => 1) x = if x = eL (t1, v0) then 2 else 0 := by
  let r := eL (t1, v0)
  rcases hx : eL.symm x with ⟨a, u⟩
  have hx' : x = eL (a, u) := by rw [← hx, eL.apply_symm_apply]
  subst hx'
  rw [eLambdaMat_mulVec_ones]
  have houtB : (G.kOutBall 2 (eL (a, u))).card = (B.kOutBall 2 u).card + 2 * k * N := by
    have hbij : (G.kOutBall 2 (eL (a, u))).card =
        (Finset.univ.filter fun p : Fin h × Fin N => G.cumBall 2 (eL (a, u)) (eL p) = true).card :=
      Finset.card_bij (fun y _ => eL.symm y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ heq => eL.symm.injective heq)
        (fun p hp => ⟨eL p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, eL.symm_apply_apply p⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have ht : ∀ b : Fin h, ∑ w : Fin N, (if G.cumBall 2 (eL (a, u)) (eL (b, w)) = true then 1 else 0) =
        if b = a then (B.kOutBall 2 u).card
        else if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then N else 0 := fun b => by
      simp_rw [hG_ball2 a b u]
      by_cases hba : b = a
      · subst hba
        have he : (Finset.univ.filter fun w : Fin N => B.cumBall 2 u w = true).card = (B.kOutBall 2 u).card := rfl
        rw [← he, Finset.card_filter]; simp only [↓reduceIte]
      · have hab : a ≠ b := Ne.symm hba
        simp only [hab, hba, ↓reduceIte]
        by_cases hs : 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k <;> simp [hs]
    simp_rw [ht]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]; congr 1
    have hrest : ∑ b ∈ Finset.univ.erase a,
        (if b = a then (B.kOutBall 2 u).card
          else if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then N else 0) =
        ∑ b : Fin h, if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then N else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [crShift_self, show ¬(1 ≤ 0 ∧ 0 ≤ 2 * k) by omega, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
    rw [hrest, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      crShift_out_card hh_pos h2kh a]
  have hinB : (G.kInBall 2 (eL (a, u))).card = (B.kInBall 2 u).card + 2 * k * N := by
    have hbij : (G.kInBall 2 (eL (a, u))).card =
        (Finset.univ.filter fun p : Fin h × Fin N => G.cumBall 2 (eL p) (eL (a, u)) = true).card :=
      Finset.card_bij (fun y _ => eL.symm y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ heq => eL.symm.injective heq)
        (fun p hp => ⟨eL p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, eL.symm_apply_apply p⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have ht : ∀ b : Fin h, ∑ w : Fin N, (if G.cumBall 2 (eL (b, w)) (eL (a, u)) = true then 1 else 0) =
        if b = a then (B.kInBall 2 u).card
        else if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then N else 0 := fun b => by
      simp_rw [hG_ball2 b a]
      by_cases hba : b = a
      · subst hba
        have he : (Finset.univ.filter fun w : Fin N => B.cumBall 2 w u = true).card = (B.kInBall 2 u).card := rfl
        rw [← he, Finset.card_filter]; simp only [↓reduceIte]
      · simp only [hba, ↓reduceIte]
        by_cases hs : 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k <;> simp [hs]
    simp_rw [ht]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]; congr 1
    have hrest : ∑ b ∈ Finset.univ.erase a,
        (if b = a then (B.kInBall 2 u).card
          else if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then N else 0) =
        ∑ b : Fin h, if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then N else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [crShift_self, show ¬(1 ≤ 0 ∧ 0 ≤ 2 * k) by omega, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
    rw [hrest, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      crShift_in_card hh_pos h2kh a]
  have hdiff_out := ch3_deg_diff_out_aux crShift B t0 t1 t2 v0 v1 ht01 ht12 ht02 hv01
    hsc01 hsc12 hsc02
    (fun a' b' u' w' => G.adj (eL (a', u')) (eL (b', w')))
    (fun a' b' u' w' => F.adj (eL (a', u')) (eL (b', w')))
    hG_adj_e hF_adj_e a u
  have hdiff_in := ch3_deg_diff_in_aux crShift B t0 t1 t2 v0 v1 ht01 ht12 ht02 hv01
    hsc01 hsc12 hsc02
    (fun a' b' u' w' => G.adj (eL (a', u')) (eL (b', w')))
    (fun a' b' u' w' => F.adj (eL (a', u')) (eL (b', w')))
    hG_adj_e hF_adj_e a u
  have hF_out : (F.outNbrs (eL (a, u))).card = (B.outNbrs u).card + k * (N - 1) := by
    have hbij : (F.outNbrs (eL (a, u))).card =
        (Finset.univ.filter fun p : Fin h × Fin N => F.adj (eL (a, u)) (eL p) = true).card :=
      Finset.card_bij (fun y _ => eL.symm y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ heq => eL.symm.injective heq)
        (fun p hp => ⟨eL p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, eL.symm_apply_apply p⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have ht : ∀ b : Fin h, ∑ w : Fin N, (if F.adj (eL (a, u)) (eL (b, w)) = true then 1 else 0) =
        if b = a then (B.outNbrs u).card
        else if 1 ≤ crShift a b ∧ crShift a b ≤ k then N - 1 else 0 := fun b => by
      simp_rw [hF_adj_e a b u]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte]
        rw [OrientedDigraph.outNbrs, Finset.card_filter]
      · have hab : a ≠ b := Ne.symm hba
        simp only [hab, hba, ↓reduceIte]
        by_cases hs : 1 ≤ crShift a b ∧ crShift a b ≤ k
        · simp only [hs, true_and, ↓reduceIte, decide_eq_true_eq]
          rw [← Finset.card_filter, show (Finset.univ.filter fun w : Fin N => u ≠ w) = Finset.univ.erase u by
            ext w; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        · simp only [hs, ↓reduceIte]
          exact Finset.sum_eq_zero fun w _ => by
            split_ifs with h
            · rw [decide_eq_true_eq] at h; exact absurd ⟨h.1, h.2.1⟩ hs
            · rfl
    simp_rw [ht]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]; congr 1
    have hrest : ∑ b ∈ Finset.univ.erase a,
        (if b = a then (B.outNbrs u).card
          else if 1 ≤ crShift a b ∧ crShift a b ≤ k then N - 1 else 0) =
        ∑ b : Fin h, if 1 ≤ crShift a b ∧ crShift a b ≤ k then N - 1 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [crShift_self, show ¬(1 ≤ 0 ∧ 0 ≤ k) by omega, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
    rw [hrest, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      crShift_out_card hh_pos (by omega) a]
  have hF_in : (F.inNbrs (eL (a, u))).card = (B.inNbrs u).card + k * (N - 1) := by
    have hbij : (F.inNbrs (eL (a, u))).card =
        (Finset.univ.filter fun p : Fin h × Fin N => F.adj (eL p) (eL (a, u)) = true).card :=
      Finset.card_bij (fun y _ => eL.symm y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ heq => eL.symm.injective heq)
        (fun p hp => ⟨eL p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, eL.symm_apply_apply p⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have ht : ∀ b : Fin h, ∑ w : Fin N, (if F.adj (eL (b, w)) (eL (a, u)) = true then 1 else 0) =
        if b = a then (B.inNbrs u).card
        else if 1 ≤ crShift b a ∧ crShift b a ≤ k then N - 1 else 0 := fun b => by
      simp_rw [hF_adj_e b a]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte]
        rw [OrientedDigraph.inNbrs, Finset.card_filter]
      · simp only [hba, ↓reduceIte]
        by_cases hs : 1 ≤ crShift b a ∧ crShift b a ≤ k
        · simp only [hs, true_and, ↓reduceIte, decide_eq_true_eq]
          rw [← Finset.card_filter, show (Finset.univ.filter fun w : Fin N => w ≠ u) = Finset.univ.erase u by
            ext w; simp, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        · simp only [hs, ↓reduceIte]
          exact Finset.sum_eq_zero fun w _ => by
            split_ifs with h
            · rw [decide_eq_true_eq] at h; exact absurd ⟨h.1, h.2.1⟩ hs
            · rfl
    simp_rw [ht]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]; congr 1
    have hrest : ∑ b ∈ Finset.univ.erase a,
        (if b = a then (B.inNbrs u).card
          else if 1 ≤ crShift b a ∧ crShift b a ≤ k then N - 1 else 0) =
        ∑ b : Fin h, if 1 ≤ crShift b a ∧ crShift b a ≤ k then N - 1 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [crShift_self, show ¬(1 ≤ 0 ∧ 0 ≤ k) by omega, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
    rw [hrest, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      crShift_in_card hh_pos (by omega) a]
  have hout_card : ∀ (H : OrientedDigraph (Fintype.card (Fin h × Fin N))),
      ((H.outNbrs (eL (a, u))).card : ℤ) =
        ∑ b : Fin h, ∑ w : Fin N, if H.adj (eL (a, u)) (eL (b, w)) = true then (1 : ℤ) else 0 := fun H => by
    have hbij : (H.outNbrs (eL (a, u))).card =
        (Finset.univ.filter fun p : Fin h × Fin N => H.adj (eL (a, u)) (eL p) = true).card :=
      Finset.card_bij (fun y _ => eL.symm y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ heq => eL.symm.injective heq)
        (fun p hp => ⟨eL p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, eL.symm_apply_apply p⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]; push_cast; rfl
  have hin_card : ∀ (H : OrientedDigraph (Fintype.card (Fin h × Fin N))),
      ((H.inNbrs (eL (a, u))).card : ℤ) =
        ∑ b : Fin h, ∑ w : Fin N, if H.adj (eL (b, w)) (eL (a, u)) = true then (1 : ℤ) else 0 := fun H => by
    have hbij : (H.inNbrs (eL (a, u))).card =
        (Finset.univ.filter fun p : Fin h × Fin N => H.adj (eL p) (eL (a, u)) = true).card :=
      Finset.card_bij (fun y _ => eL.symm y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ heq => eL.symm.injective heq)
        (fun p hp => ⟨eL p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, eL.symm_apply_apply p⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]; push_cast; rfl
  have hout_eqZ : ((G.outNbrs (eL (a, u))).card : ℤ) =
      ((B.outNbrs u).card : ℤ) + (k : ℤ) * ((N : ℤ) - 1) + if a = t1 ∧ u = v0 then 1 else 0 := by
    simp_rw [Finset.sum_sub_distrib] at hdiff_out
    rw [← hout_card G, ← hout_card F, hF_out, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_one] at hdiff_out
    linarith
  have hin_eqZ : ((G.inNbrs (eL (a, u))).card : ℤ) =
      ((B.inNbrs u).card : ℤ) + (k : ℤ) * ((N : ℤ) - 1) + if a = t1 ∧ u = v0 then 1 else 0 := by
    simp_rw [Finset.sum_sub_distrib] at hdiff_in
    rw [← hin_card G, ← hin_card F, hF_in, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_one] at hdiff_in
    linarith
  have hiff : (eL (a, u) = r) ↔ (a = t1 ∧ u = v0) := by
    simp [r, Prod.ext_iff]
  have hout_eqR : ((G.outNbrs (eL (a, u))).card : ℝ) =
      ((B.outNbrs u).card : ℝ) + (k : ℝ) * ((N : ℝ) - 1) + if eL (a, u) = r then 1 else 0 := by
    simp_rw [hiff]; exact_mod_cast hout_eqZ
  have hin_eqR : ((G.inNbrs (eL (a, u))).card : ℝ) =
      ((B.inNbrs u).card : ℝ) + (k : ℝ) * ((N : ℝ) - 1) + if eL (a, u) = r then 1 else 0 := by
    simp_rw [hiff]; exact_mod_cast hin_eqZ
  have hBu := hB_row u
  rw [eLambdaMat_mulVec_ones] at hBu
  rw [hout_eqR, hin_eqR, houtB, hinB]
  push_cast
  split_ifs <;> linarith

/-- **Unweighted Single-Vertex Balance Reduction for `CH(3)` (`Shot #2 §4`, RANK-FREE!):**
    If no unweighted `QFree(3)` oriented digraph `G` with vertex `r` satisfies
    `M(3/2) 1 = 2 e_r` (equivalently `5 d_i^+ - d_i^- - |B_2^+(i)| - |B_2^-(i)| = 4 · 1_{i = r}`),
    then unrestricted `LiteralCH3` holds! -/
theorem unweighted_single_vertex_CH3_reduction
    (hno : ¬∃ (m : ℕ) (G : OrientedDigraph m) (r : Fin m),
      ¬G.hasDirectedCycleLe 3 ∧
      (∀ i : Fin m, (G.eLambdaMat (3 / 2)).mulVec (fun _ => 1) i = if i = r then 2 else 0) ∧
      (∀ i : Fin m, 5 * ((G.outNbrs i).card : ℤ) - ((G.inNbrs i).card : ℤ) -
        ((G.kOutBall 2 i).card : ℤ) - ((G.kInBall 2 i).card : ℤ) = if i = r then 4 else 0)) :
    LiteralCH3 := by
  by_contra hnot
  have hex : ∃ (n : ℕ), 0 < n ∧ ∃ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 ∧
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
        ∀ i, 0 < ((D.eLambdaMat ((3 / 2 : ℚ) : ℝ)).mulVec x) i := by
    by_contra hall; push Not at hall
    apply hnot
    refine qfree3_mavg3_le_zero_implies_literalCH3 fun n hn D hfree x hx_nn hx_sum => ?_
    have heq : D.eLambdaMat ((3 / 2 : ℚ) : ℝ) = D.mAvg3Mat := by
      push_cast; rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_three_halves_zero_eq_mAvg3 D hfree]
    rw [← heq]; exact hall n hn D hfree x hx_nn hx_sum
  obtain ⟨n, D, k, mult, hn2, hk2, hmult_ge4, hfree, hsc, _, _, _, hM_mult⟩ :=
    minimal_rat_mC_blowup_setup (by norm_num : (1 : ℚ) ≤ 3 / 2) hex
  let B := indepBlowup D mult
  let eB : Fin (∑ i : Fin n, mult i) ≃ Σ i : Fin n, Fin (mult i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  have hmult_pos : ∀ i, 0 < mult i := fun i => by linarith [hmult_ge4 i]
  have hB_free : ¬B.hasDirectedCycleLe 3 := indepBlowup_not_hasDirectedCycleLe D mult hfree
  have hB_row : ∀ u, (B.eLambdaMat (3 / 2)).mulVec (fun _ => 1) u = 2 * (k : ℝ) := fun u => by
    have hsum_B : ∀ g : Fin n → ℝ, ∑ v, g (eB v).1 = ∑ j, (mult j : ℝ) * g j := fun g => by
      calc _ = ∑ s : Σ j : Fin n, Fin (mult j), g s.1 := Equiv.sum_comp eB _
        _ = ∑ j, ∑ _a : Fin (mult j), g j := Fintype.sum_sigma _
        _ = ∑ j, (mult j : ℝ) * g j := Finset.sum_congr rfl fun j _ => by simp [Finset.sum_const]
    have hent : ∀ v, B.eLambdaMat (3 / 2) u v = D.eLambdaMat (3 / 2) (eB u).1 (eB v).1 := fun v => by
      rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat,
        pencilMat2D_apply, pencilMat2D_apply]
      have hH1 : B.twoBallMat u v = D.twoBallMat (eB u).1 (eB v).1 := by
        rw [OrientedDigraph.twoBallMat, OrientedDigraph.twoBallMat, Matrix.of_apply, Matrix.of_apply,
          indepBlowup_cumBall_two_eq_pub D mult hmult_pos u v]
      have hH2 : B.twoBallMat v u = D.twoBallMat (eB v).1 (eB u).1 := by
        rw [OrientedDigraph.twoBallMat, OrientedDigraph.twoBallMat, Matrix.of_apply, Matrix.of_apply,
          indepBlowup_cumBall_two_eq_pub D mult hmult_pos v u]
      rw [hH1, hH2]; rfl
    simp only [Matrix.mulVec, dotProduct, mul_one, hent]
    rw [hsum_B (fun j => D.eLambdaMat (3 / 2) (eB u).1 j)]
    have := hM_mult (eB u).1
    push_cast at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  -- Every vertex in `B` has an internal out-neighbor in `B`.
  have hB_out : ∀ u, ∃ w, B.adj u w = true := fun u => by
    let i0 : Fin n := (eB u).1
    let i1 : Fin n := ⟨(i0.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hne : i0 ≠ i1 := fun h => by
      have hv := congrArg Fin.val h; dsimp [i1] at hv
      have := i0.isLt
      by_cases h1 : i0.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show i0.val + 1 = n by omega, Nat.mod_self] at hv; omega
    obtain ⟨t, ht1, hw⟩ := hsc i0 i1 hne
    cases t with
    | zero => omega
    | succ t' =>
        obtain ⟨j, hij, _⟩ := hw
        let w := eB.symm ⟨j, ⟨0, hmult_pos j⟩⟩
        have hw1 : (eB w).1 = j := congrArg Sigma.fst (eB.apply_symm_apply ⟨j, ⟨0, hmult_pos j⟩⟩)
        exact ⟨w, by change D.adj (eB u).1 (eB w).1 = true; rwa [hw1]⟩
  have hB_in : ∀ v, ∃ w, B.adj w v = true := fun v => by
    let i0 : Fin n := (eB v).1
    let i1 : Fin n := ⟨(i0.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hne : i1 ≠ i0 := fun h => by
      have hv := congrArg Fin.val h; dsimp [i1] at hv
      have := i0.isLt
      by_cases h1 : i0.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show i0.val + 1 = n by omega, Nat.mod_self] at hv; omega
    obtain ⟨t, ht1, hw⟩ := hsc i1 i0 hne
    have hprev : ∀ (s : ℕ) (a b : Fin n), D.hasWalk (s + 1) a b → ∃ j, D.adj j b = true := by
      intro s; induction s with
      | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst z; exact ⟨a, haz⟩
      | succ s ih => intro a b ⟨z, _, hzb⟩; exact ih z b hzb
    cases t with
    | zero => omega
    | succ t' =>
        obtain ⟨j, hji⟩ := hprev t' i1 i0 hw
        let w := eB.symm ⟨j, ⟨0, hmult_pos j⟩⟩
        have hw1 : (eB w).1 = j := congrArg Sigma.fst (eB.apply_symm_apply ⟨j, ⟨0, hmult_pos j⟩⟩)
        exact ⟨w, by change D.adj (eB w).1 (eB v).1 = true; rwa [hw1]⟩
  -- Pick `v0 ≠ v1` of the same type `0` in `B`, and `h = 3 * k + 1` cyclic layers!
  let i0 : Fin n := ⟨0, by omega⟩
  let v0 : Fin (∑ i, mult i) := eB.symm ⟨i0, ⟨0, by linarith [hmult_ge4 i0]⟩⟩
  let v1 : Fin (∑ i, mult i) := eB.symm ⟨i0, ⟨1, by linarith [hmult_ge4 i0]⟩⟩
  have hv01 : v0 ≠ v1 := fun h => by
    have := eB.symm.injective h; simp at this
  have hB_card_ge : 4 ≤ ∑ i, mult i := by
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (mult i)) (Finset.mem_univ i0)
    linarith [hmult_ge4 i0]
  let h : ℕ := 3 * k + 1
  have h2kh : 2 * k < h := by omega
  let eL := Fintype.equivFin (Fin h × Fin (∑ i, mult i))
  let t0 : Fin h := ⟨0, by omega⟩
  let t1 : Fin h := ⟨1, by omega⟩
  let t2 : Fin h := ⟨2, by omega⟩
  have ht01 : t0 ≠ t1 := fun heq => by have := congrArg Fin.val heq; simp [t0, t1] at this
  have ht12 : t1 ≠ t2 := fun heq => by have := congrArg Fin.val heq; simp [t1, t2] at this
  have ht02 : t0 ≠ t2 := fun heq => by have := congrArg Fin.val heq; simp [t0, t2] at this
  have hsh01 : crShift t0 t1 = 1 := by
    dsimp only [crShift, t0, t1]; rw [show 1 + h - 0 = 1 + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsh12 : crShift t1 t2 = 1 := by
    dsimp only [crShift, t1, t2]; rw [show 2 + h - 1 = 1 + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsh02 : crShift t0 t2 = 2 := by
    dsimp only [crShift, t0, t2]; rw [show 2 + h - 0 = 2 + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  -- Construct `G`: base matching-omitted graph, swap `(t0, v0/v1) → (t2, v0/v1)`,
  -- delete `(t0, v0) → (t2, v0)`, and add `(t0, v0) → (t1, v0)` & `(t1, v0) → (t2, v0)`!
  let G : OrientedDigraph (Fintype.card (Fin h × Fin (∑ i, mult i))) :=
    { adj := fun x y =>
        let (a, u) := eL.symm x
        let (b, w) := eL.symm y
        if a = b then B.adj u w
        else if a = t0 ∧ b = t1 ∧ u = v0 ∧ w = v0 then true
        else if a = t1 ∧ b = t2 ∧ u = v0 ∧ w = v0 then true
        else if a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v0 then false
        else if a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v1 then false
        else if a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v0 then false
        else if a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v1 then true
        else decide (1 ≤ crShift a b ∧ crShift a b ≤ k ∧ u ≠ w)
      irrefl := fun x => by simp [B.irrefl]
      antisymm := fun x y hxy => by
        rcases hx : eL.symm x with ⟨a, u⟩
        rcases hy : eL.symm y with ⟨b, w⟩
        simp only [hx, hy] at hxy ⊢
        by_cases hab : a = b
        · subst hab; simpa using B.antisymm u w (by simpa using hxy)
        · have hba : b ≠ a := Ne.symm hab
          have hfwd : 1 ≤ crShift a b ∧ crShift a b ≤ k := by
            simp only [hab, ↓reduceIte] at hxy
            by_cases c1 : a = t0 ∧ b = t1 ∧ u = v0 ∧ w = v0
            · rcases c1 with ⟨rfl, rfl, _, _⟩; rw [hsh01]; omega
            · simp only [c1, ↓reduceIte] at hxy
              by_cases c2 : a = t1 ∧ b = t2 ∧ u = v0 ∧ w = v0
              · rcases c2 with ⟨rfl, rfl, _, _⟩; rw [hsh12]; omega
              · simp only [c2, ↓reduceIte] at hxy
                by_cases c3 : a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v0
                · simp [c3] at hxy
                · simp only [c3, ↓reduceIte] at hxy
                  by_cases c4 : a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v1
                  · simp [c4] at hxy
                  · simp only [c4, ↓reduceIte] at hxy
                    by_cases c5 : a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v0
                    · simp [c5] at hxy
                    · simp only [c5, ↓reduceIte] at hxy
                      by_cases c6 : a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v1
                      · rcases c6 with ⟨rfl, rfl, _, _⟩; rw [hsh02]; omega
                      · simp only [c6, ↓reduceIte, decide_eq_true_eq] at hxy; exact ⟨hxy.1, hxy.2.1⟩
          have hbwd : ¬(1 ≤ crShift b a ∧ crShift b a ≤ k) := fun ⟨h1, h2⟩ => by
            have hs := crShift_add_mod a b a; rw [crShift_self] at hs
            have hlt : crShift a b + crShift b a < h := by omega
            rw [Nat.mod_eq_of_lt hlt] at hs; omega
          simp only [hba, ↓reduceIte]
          split_ifs with d1 d2
          · rcases d1 with ⟨rfl, rfl, _, _⟩; exfalso; exact hbwd (by rw [hsh01]; omega)
          · rcases d2 with ⟨rfl, rfl, _, _⟩; exfalso; exact hbwd (by rw [hsh12]; omega)
          · rfl
          · rfl
          · rfl
          · rename_i _ _ _ _ _ d6; rcases d6 with ⟨rfl, rfl, _, _⟩; exfalso; exact hbwd (by rw [hsh02]; omega)
          · exact decide_eq_false fun ⟨h1, h2, _⟩ => hbwd ⟨h1, h2⟩ }
  -- Helper: every arc of `G` has layer shift `∈ [0, k]`.
  have hG_shift_le : ∀ x y, G.adj x y = true →
      crShift (eL.symm x).1 (eL.symm y).1 ≤ k := fun x y hxy => by
    rcases hx : eL.symm x with ⟨a, u⟩; rcases hy : eL.symm y with ⟨b, w⟩
    dsimp only [G] at hxy; rw [hx, hy] at hxy; dsimp only at hxy ⊢
    by_cases hab : a = b
    · subst hab; rw [crShift_self]; omega
    · simp only [hab, ↓reduceIte] at hxy
      split_ifs at hxy with c1 c2 c3 c4 c5 c6
      · rcases c1 with ⟨rfl, rfl, _, _⟩; rw [hsh01]; omega
      · rcases c2 with ⟨rfl, rfl, _, _⟩; rw [hsh12]; omega
      · rcases c6 with ⟨rfl, rfl, _, _⟩; rw [hsh02]; omega
      · exact (of_decide_eq_true hxy).2.1
  -- `G` is `QFree(3)`!
  have hG_free : ¬G.hasDirectedCycleLe 3 := by
    have hsum : ∀ (s : ℕ) (x y : Fin (Fintype.card (Fin h × Fin (∑ i, mult i)))),
        G.hasWalk s x y →
        (∃ d : ℕ, d ≤ s * k ∧ crShift (eL.symm x).1 (eL.symm y).1 = d % h) ∧
        (crShift (eL.symm x).1 (eL.symm y).1 = 0 → s * k < h →
          B.hasWalk s (eL.symm x).2 (eL.symm y).2) := by
      intro s; induction s with
      | zero => intro x y hw; change x = y at hw; subst hw; exact ⟨⟨0, by omega, by simp [crShift_self]⟩, fun _ _ => rfl⟩
      | succ s ih =>
          intro x y ⟨z, hxz, hzy⟩
          have hs1 := hG_shift_le x z hxz
          obtain ⟨⟨d2, hd2, hsh2⟩, hsame2⟩ := ih z y hzy
          refine ⟨⟨crShift (eL.symm x).1 (eL.symm z).1 + d2, by nlinarith, ?_⟩, fun h0 hlt => ?_⟩
          · rw [← crShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1, hsh2,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          · have hlt2 : crShift (eL.symm x).1 (eL.symm z).1 + d2 < h := by nlinarith
            have hd0 : crShift (eL.symm x).1 (eL.symm z).1 + d2 = 0 := by
              have hmod : (crShift (eL.symm x).1 (eL.symm z).1 + d2) % h = 0 := by
                have hadd := crShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1
                rw [h0, hsh2, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl h), ← Nat.add_mod] at hadd
                exact hadd
              rwa [Nat.mod_eq_of_lt hlt2] at hmod
            have ha1 : (eL.symm x).1 = (eL.symm z).1 := (crShift_eq_zero_iff _ _).mp (by omega)
            have ha2 : crShift (eL.symm z).1 (eL.symm y).1 = 0 := by rw [hsh2]; simp [show d2 = 0 by omega]
            have hstepB : B.adj (eL.symm x).2 (eL.symm z).2 = true := by
              rcases hx : eL.symm x with ⟨ax, ux⟩; rcases hz : eL.symm z with ⟨az, uz⟩
              rw [hx, hz] at ha1; dsimp only at ha1; subst ha1
              dsimp only [G] at hxz; rw [hx, hz] at hxz; simpa using hxz
            exact ⟨(eL.symm z).2, hstepB, hsame2 ha2 (by nlinarith)⟩
    rintro ⟨s, hs1, hs3, x, hx⟩
    have hlt_sh : s * k < h := show s * k < 3 * k + 1 by nlinarith
    exact hB_free ⟨s, hs1, hs3, (eL.symm x).2, (hsum s x x hx).2 (crShift_self _) hlt_sh⟩
  -- Every cross-layer ball of length `≤ 2` is EXACTLY `1 ≤ shift ≤ 2 * k`!
  have hG_adj_e : ∀ a b u w, G.adj (eL (a, u)) (eL (b, w)) =
      if a = b then B.adj u w
      else if a = t0 ∧ b = t1 ∧ u = v0 ∧ w = v0 then true
      else if a = t1 ∧ b = t2 ∧ u = v0 ∧ w = v0 then true
      else if a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v0 then false
      else if a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v1 then false
      else if a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v0 then false
      else if a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v1 then true
      else decide (1 ≤ crShift a b ∧ crShift a b ≤ k ∧ u ≠ w) := fun a b u w => by
    dsimp only [G]; simp only [Equiv.symm_apply_apply]
  have hG_adj_gen : ∀ a b u w, a ≠ b → 1 ≤ crShift a b → crShift a b ≤ k →
      u ≠ w → ¬(u = v0 ∧ w = v1) → ¬(u = v1 ∧ w = v0) →
      G.adj (eL (a, u)) (eL (b, w)) = true := fun a b u w hab h1k h2k huw hn1 hn2 => by
    rw [hG_adj_e, ite_eq_right hab]
    by_cases c1 : a = t0 ∧ b = t1 ∧ u = v0 ∧ w = v0
    · simp [c1]
    simp only [c1, ↓reduceIte]
    by_cases c2 : a = t1 ∧ b = t2 ∧ u = v0 ∧ w = v0
    · simp [c2]
    simp only [c2, ↓reduceIte]
    have c3 : ¬(a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v0) := fun h => huw (h.2.2.1.trans h.2.2.2.symm)
    have c4 : ¬(a = t0 ∧ b = t2 ∧ u = v0 ∧ w = v1) := fun h => hn1 ⟨h.2.2.1, h.2.2.2⟩
    have c5 : ¬(a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v0) := fun h => hn2 ⟨h.2.2.1, h.2.2.2⟩
    simp only [c3, c4, c5, ↓reduceIte]
    by_cases c6 : a = t0 ∧ b = t2 ∧ u = v1 ∧ w = v1
    · simp [c6]
    simp only [c6, ↓reduceIte]
    exact decide_eq_true ⟨h1k, h2k, huw⟩
  have hG_ball2 : ∀ a b u w, G.cumBall 2 (eL (a, u)) (eL (b, w)) = true ↔
      if a = b then B.cumBall 2 u w = true
      else 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k := by
    intro a b u w
    have hshift_eq : ∀ (s : ℕ) (x y : Fin (Fintype.card (Fin h × Fin (∑ i, mult i)))),
        G.hasWalk s x y → ∃ d, d ≤ s * k ∧ crShift (eL.symm x).1 (eL.symm y).1 = d % h := by
      intro s; induction s with
      | zero => intro x y hw; change x = y at hw; subst hw; exact ⟨0, by omega, by simp [crShift_self]⟩
      | succ s ih =>
          intro x y ⟨z, hxz, hzy⟩
          have h1 := hG_shift_le x z hxz
          obtain ⟨d2, hd2, hsh2⟩ := ih z y hzy
          exact ⟨crShift (eL.symm x).1 (eL.symm z).1 + d2, by nlinarith, by
            rw [← crShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1, hsh2,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]⟩
    constructor
    · intro hb
      obtain ⟨s, hs1, hs2, hwk⟩ := (G.cumBall_eq_true_iff 2 _ _).mp hb
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        rw [B.cumBall_eq_true_iff]
        refine ⟨s, hs1, hs2, ?_⟩
        interval_cases s
        · rcases hwk with ⟨z, hxz, hzy⟩; change z = eL (a, w) at hzy; subst z
          rw [hG_adj_e] at hxz; exact ⟨w, by simpa using hxz, rfl⟩
        · rcases hwk with ⟨z, hxz, y, hzy, hyy⟩; change y = eL (a, w) at hyy; subst y
          rcases hz : eL.symm z with ⟨az, uz⟩
          have hz' : z = eL (az, uz) := by rw [← hz, eL.apply_symm_apply]
          rw [hz'] at hxz hzy
          have h1 := hG_shift_le (eL (a, u)) (eL (az, uz)) hxz
          have h2 := hG_shift_le (eL (az, uz)) (eL (a, w)) hzy
          simp only [Equiv.symm_apply_apply] at h1 h2
          have hs0 := crShift_add_mod a az a; rw [crShift_self] at hs0
          rw [Nat.mod_eq_of_lt (by omega)] at hs0
          have haz : a = az := (crShift_eq_zero_iff a az).mp (by omega)
          subst haz; rw [hG_adj_e] at hxz hzy
          exact ⟨uz, by simpa using hxz, w, by simpa using hzy, rfl⟩
      · simp only [hab, ↓reduceIte]
        obtain ⟨d, hd, hsh⟩ := hshift_eq s _ _ hwk
        simp only [Equiv.symm_apply_apply] at hsh
        rw [Nat.mod_eq_of_lt (by nlinarith)] at hsh
        have hpos : crShift a b ≠ 0 := fun hz => hab ((crShift_eq_zero_iff a b).mp hz)
        exact ⟨Nat.pos_of_ne_zero hpos, by nlinarith⟩
    · intro hr
      rw [G.cumBall_two_eq_true_iff]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte] at hr
        rcases (B.cumBall_two_eq_true_iff u w).mp hr with h1 | ⟨z, huz, y, hzw, hyw⟩
        · exact Or.inl (by rw [hG_adj_e]; simpa using h1)
        · change y = w at hyw; subst y
          exact Or.inr ⟨eL (a, z), by rw [hG_adj_e]; simpa using huz,
            eL (a, w), by rw [hG_adj_e]; simpa using hzw, rfl⟩
      · simp only [hab, ↓reduceIte] at hr
        set s := crShift a b
        have hsh_add : ∀ c : ℕ, c < h → crShift a ⟨(a.val + c) % h, Nat.mod_lt _ (by omega)⟩ = c :=
          fun c hc => by
            dsimp only [crShift]; have ha := a.isLt
            by_cases hlt : a.val + c < h
            · rw [Nat.mod_eq_of_lt hlt, show a.val + c + h - a.val = c + h by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hc]
            · rw [show a.val + c = (a.val + c - h) + h by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : a.val + c - h < h), show a.val + c - h + h - a.val = c by omega,
                Nat.mod_eq_of_lt hc]
        have hG_adj_ne02 : ∀ a' b' u' w', a' ≠ b' → ¬(a' = t0 ∧ b' = t2) →
            1 ≤ crShift a' b' → crShift a' b' ≤ k → u' ≠ w' →
            G.adj (eL (a', u')) (eL (b', w')) = true := fun a' b' u' w' hne hnot h1 h2 huw => by
          rw [hG_adj_e]; simp only [hne, ↓reduceIte]
          split_ifs with c1 c2 c3 c4 c5 c6
          · rfl
          · rfl
          · exact absurd ⟨c3.1, c3.2.1⟩ hnot
          · exact absurd ⟨c4.1, c4.2.1⟩ hnot
          · exact absurd ⟨c5.1, c5.2.1⟩ hnot
          · rfl
          · exact decide_eq_true ⟨h1, h2, huw⟩
        by_cases hsh_le : s ≤ k
        · by_cases hdir : G.adj (eL (a, u)) (eL (b, w)) = true
          · exact Or.inl hdir
          · by_cases h02 : a = t0 ∧ b = t2
            · rcases h02 with ⟨rfl, rfl⟩
              obtain ⟨z, hz⟩ : ∃ z : Fin (∑ i, mult i), z ∉ ({u, w} : Finset _) := by
                by_contra hall; push Not at hall
                have hle : (Finset.univ : Finset (Fin (∑ i, mult i))).card ≤ ({u, w} : Finset _).card :=
                  Finset.card_le_card fun p _ => hall p
                have hc2 : ({u, w} : Finset _).card ≤ 2 := Finset.card_le_two
                simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
              have hzu : u ≠ z := fun heq => hz (by simp [heq])
              have hzw : z ≠ w := fun heq => hz (by simp [heq])
              exact Or.inr ⟨eL (t1, z),
                hG_adj_ne02 t0 t1 u z ht01 (fun ⟨_, h2⟩ => ht12 h2) (by rw [hsh01]) (by rw [hsh01]; omega) hzu,
                eL (t2, w),
                hG_adj_ne02 t1 t2 z w ht12 (fun ⟨h1, _⟩ => ht01 h1.symm) (by rw [hsh12]) (by rw [hsh12]; omega) hzw,
                rfl⟩
            · have huw : u = w := by
                by_contra hne
                exact hdir (hG_adj_ne02 a b u w hab h02 hr.1 hsh_le hne)
              subst huw
              obtain ⟨z, huz⟩ := hB_out u
              have hzu : z ≠ u := fun heq => by subst heq; rw [B.irrefl] at huz; cases huz
              exact Or.inr ⟨eL (a, z), by rw [hG_adj_e]; simpa using huz,
                eL (b, u), hG_adj_ne02 a b z u hab h02 hr.1 hsh_le hzu, rfl⟩
        · let s2 : ℕ := s - k
          have hs2_1 : 1 ≤ s2 := by omega
          have hs2_k : s2 ≤ k := by omega
          let t' : Fin h := ⟨(a.val + k) % h, Nat.mod_lt _ (by omega)⟩
          have hsh1 : crShift a t' = k := hsh_add k (by omega)
          have hsh2 : crShift t' b = s2 := by
            have hadd := crShift_add_mod a t' b
            rw [hsh1] at hadd
            have hlt : k + crShift t' b < h := by
              by_contra hge; push Not at hge
              have ht'blt : crShift t' b < h := Nat.mod_lt _ (by omega)
              have hm : (k + crShift t' b) % h = k + crShift t' b - h := by
                calc (k + crShift t' b) % h = ((k + crShift t' b - h) + h) % h := by congr 1; omega
                  _ = (k + crShift t' b - h) % h := Nat.add_mod_right _ _
                  _ = k + crShift t' b - h := Nat.mod_eq_of_lt (by omega)
              rw [hm] at hadd; omega
            rw [Nat.mod_eq_of_lt hlt] at hadd; omega
          have hat' : a ≠ t' := fun heq => by have := (crShift_eq_zero_iff a t').mpr heq; omega
          have ht'b : t' ≠ b := fun heq => by have := (crShift_eq_zero_iff t' b).mpr heq; omega
          have h1_ok : ∀ p, p ≠ u → ¬(u = v0 ∧ p = v1) → ¬(u = v1 ∧ p = v0) →
              G.adj (eL (a, u)) (eL (t', p)) = true := fun p hpu hn1 hn2 =>
            hG_adj_gen a t' u p hat' (by omega) (by omega) hpu.symm hn1 hn2
          have h2_ok : ∀ p, p ≠ w → ¬(p = v0 ∧ w = v1) → ¬(p = v1 ∧ w = v0) →
              G.adj (eL (t', p)) (eL (b, w)) = true := fun p hpw hn1 hn2 =>
            hG_adj_gen t' b p w ht'b (by omega) (by omega) hpw hn1 hn2
          have hex_z : ∃ z, G.adj (eL (a, u)) (eL (t', z)) = true ∧
              G.adj (eL (t', z)) (eL (b, w)) = true := by
            by_cases ha0 : a = t0 ∧ t' = t2
            · let forb : Finset (Fin (∑ i, mult i)) := {u, w, if u = v0 then v1 else v0}
              obtain ⟨z, hz⟩ : ∃ z : Fin (∑ i, mult i), z ∉ forb := by
                by_contra hall; push Not at hall
                have hle : (Finset.univ : Finset (Fin (∑ i, mult i))).card ≤ forb.card :=
                  Finset.card_le_card fun p _ => hall p
                have hfc : forb.card ≤ 3 := Finset.card_le_three
                simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
              have hzu : z ≠ u := fun heq => hz (by simp [forb, heq])
              have hzw : z ≠ w := fun heq => hz (by simp [forb, heq])
              have hz_sp1 : ¬(u = v0 ∧ z = v1) := fun ⟨h1, h2⟩ => hz (by simp [forb, h1, h2])
              have hz_sp2 : ¬(u = v1 ∧ z = v0) := fun ⟨h1, h2⟩ => hz (by simp [forb, h1, h2, hv01.symm])
              have hnot02 : ¬(t' = t0 ∧ b = t2) := fun ⟨h1, _⟩ => ht02 (h1.symm.trans ha0.2)
              exact ⟨z, h1_ok z hzu hz_sp1 hz_sp2,
                hG_adj_ne02 t' b z w ht'b hnot02 (by omega) (by omega) hzw⟩
            · let forb2 : Finset (Fin (∑ i, mult i)) := {u, w, if w = v0 then v1 else v0}
              obtain ⟨z2, hz2⟩ : ∃ z2 : Fin (∑ i, mult i), z2 ∉ forb2 := by
                by_contra hall; push Not at hall
                have hle : (Finset.univ : Finset (Fin (∑ i, mult i))).card ≤ forb2.card :=
                  Finset.card_le_card fun p _ => hall p
                have hfc2 : forb2.card ≤ 3 := Finset.card_le_three
                simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
              have hz2u : u ≠ z2 := fun heq => hz2 (by simp [forb2, heq])
              have hz2w : z2 ≠ w := fun heq => hz2 (by simp [forb2, heq])
              have hz2_sp1 : ¬(z2 = v0 ∧ w = v1) := fun ⟨h1, h2⟩ => hz2 (by simp [forb2, h1, h2, hv01.symm])
              have hz2_sp2 : ¬(z2 = v1 ∧ w = v0) := fun ⟨h1, h2⟩ => hz2 (by simp [forb2, h1, h2])
              exact ⟨z2, hG_adj_ne02 a t' u z2 hat' ha0 (by omega) (by omega) hz2u,
                h2_ok z2 hz2w hz2_sp1 hz2_sp2⟩
          obtain ⟨z, h1, h2⟩ := hex_z
          exact Or.inr ⟨eL (t', z), h1, eL (b, w), h2, rfl⟩
  -- Compute `(G.eLambdaMat (3/2) 1)` at every vertex `eL (a, u)`!
  let r : Fin (Fintype.card (Fin h × Fin (∑ i, mult i))) := eL (t1, v0)
  have hG_row : ∀ x, (G.eLambdaMat (3 / 2)).mulVec (fun _ => 1) x = if x = r then 2 else 0 :=
    ch3_gadget_row_aux hk2 (by omega) (by omega) h2kh B G eL t0 t1 t2 v0 v1 ht01 ht12 ht02 hv01
      (by rw [hsh01]; omega) (by rw [hsh12]; omega) (by rw [hsh02]; omega)
      hG_adj_e hG_ball2 hB_row (layeredMatchDigraph B k h2kh)
      (fun a' b' u' w' => by dsimp only [layeredMatchDigraph]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  refine hno ⟨_, G, r, hG_free, hG_row, fun i => ?_⟩
  have h1 := hG_row i
  rw [eLambdaMat_mulVec_ones] at h1
  have hmul : 2 * ((G.eLambdaMat (3 / 2)).mulVec (fun _ => 1) i) =
      if i = r then 4 else 0 := by rw [hG_row i]; split_ifs <;> norm_num
  rw [eLambdaMat_mulVec_ones] at hmul
  have hZ : ((5 * ((G.outNbrs i).card : ℤ) - ((G.inNbrs i).card : ℤ) -
      ((G.kOutBall 2 i).card : ℤ) - ((G.kInBall 2 i).card : ℤ) : ℤ) : ℝ) =
      ((if i = r then (4 : ℤ) else 0) : ℝ) := by
    push_cast; split_ifs at hmul ⊢ <;> linarith
  exact_mod_cast hZ

private lemma det_one_add_rank1_field {K : Type*} [Field K] {n : ℕ}
    (g : K) (w v : Fin n → K) :
    (1 + Matrix.of fun i j => g * w i * v j).det = 1 + g * ∑ i : Fin n, v i * w i := by
  let M1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
    Matrix.fromBlocks 1 (Matrix.of fun _ j => -v j) (Matrix.of fun i _ => g * w i) 1
  let L1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
    Matrix.fromBlocks 1 0 (Matrix.of fun i _ => -(g * w i)) 1
  let L2 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
    Matrix.fromBlocks 1 (Matrix.of fun _ j => v j) 0 1
  have hp1 : L1 * M1 = Matrix.fromBlocks 1 (Matrix.of fun _ j => -v j) 0
      (1 + Matrix.of fun i j => g * w i * v j) := by
    dsimp only [L1, M1]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, add_zero, Matrix.zero_mul]
    refine congrArg₂ (fun C D => Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) (Matrix.of fun _ j => -v j) C D) ?_ ?_
    · ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply, neg_add_cancel]
    · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]; ring
  have hp2 : L2 * M1 = Matrix.fromBlocks (1 + Matrix.of fun _ _ => g * ∑ i, v i * w i) 0
      (Matrix.of fun i _ => g * w i) 1 := by
    dsimp only [L2, M1]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, zero_add]
    refine congrArg₂ (fun A B => Matrix.fromBlocks A B (Matrix.of fun i _ => g * w i) (1 : Matrix (Fin n) (Fin n) K)) ?_ ?_
    · ext a b; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    · ext a b; simp only [Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply, neg_add_cancel]
  have hd1 : M1.det = (1 + Matrix.of fun i j => g * w i * v j).det := by
    have := congrArg Matrix.det hp1
    rw [Matrix.det_mul, show L1.det = 1 by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one],
      one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at this
    exact this
  have hd2 : M1.det = 1 + g * ∑ i, v i * w i := by
    have := congrArg Matrix.det hp2
    rw [Matrix.det_mul, show L2.det = 1 by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one],
      one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at this
    simpa only [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply] using this
  exact hd1.symm.trans hd2

/-- Helper: Matrix Determinant Lemma `det(A + g • u vᵀ) = det(A) + g * (v ⬝ᵥ adj(A) *ᵥ u)`
    over any field (proved directly via the block identity!). -/
private lemma det_add_rank1_field {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝔽) (g : 𝔽) (u v : Fin n → 𝔽) :
    (A + Matrix.of fun i j => g * u i * v j).det =
      A.det + g * ∑ i : Fin n, ∑ j : Fin n, v i * A.adjugate i j * u j := by
  by_cases hA : IsUnit A.det
  · have hA_inv := Matrix.mul_nonsing_inv A hA
    -- Factor `A + g u vᵀ = A * (1 + g (A⁻¹ u) vᵀ)` and use `Matrix.det_one_add_mulVec` / rank-1 block trick!
    let w : Fin n → 𝔽 := A⁻¹.mulVec u
    have hfac : A + Matrix.of (fun i j => g * u i * v j) =
        A * (1 + Matrix.of fun i j => g * w i * v j) := by
      rw [Matrix.mul_add, Matrix.mul_one]
      congr 1; ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hAw : ∑ k, A i k * w k = u i := by
        have := congrFun (Matrix.mulVec_mulVec u A A⁻¹) i
        rw [hA_inv, Matrix.one_mulVec] at this
        simpa [w, Matrix.mulVec, dotProduct] using this
      calc g * u i * v j = g * (∑ k, A i k * w k) * v j := by rw [hAw]
        _ = ∑ k, A i k * (g * w k * v j) := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    have hrank1 : (1 + Matrix.of fun i j => g * w i * v j).det = 1 + g * ∑ i, v i * w i := by
      let M1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) 𝔽 :=
        Matrix.fromBlocks 1 (Matrix.of fun _ j => -v j) (Matrix.of fun i _ => g * w i) 1
      let L1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) 𝔽 :=
        Matrix.fromBlocks 1 0 (Matrix.of fun i _ => -(g * w i)) 1
      let L2 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) 𝔽 :=
        Matrix.fromBlocks 1 (Matrix.of fun _ j => v j) 0 1
      have hprod1 : L1 * M1 = Matrix.fromBlocks 1 (Matrix.of fun _ j => -v j) 0
          (1 + Matrix.of fun i j => g * w i * v j) := by
        simp only [L1, M1, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
          Matrix.zero_mul, add_zero]
        congr 1
        · ext i j; simp
        · ext i j; simp [Matrix.mul_apply]; ring
      have hLM : L2 * M1 = Matrix.fromBlocks (1 + Matrix.of fun _ _ => g * ∑ i, v i * w i) 0
          (Matrix.of fun i _ => g * w i) 1 := by
        simp only [L2, M1, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
          Matrix.zero_mul, zero_add]
        congr 1
        · ext a b; simp [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        · ext a b; simp
      have hdL1 : L1.det = 1 := by simp [L1]
      have hdL2 : L2.det = 1 := by simp [L2]
      have hd1 : M1.det = (1 + Matrix.of fun i j => g * w i * v j).det := by
        have := congrArg Matrix.det hprod1
        rw [Matrix.det_mul, hdL1, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at this
        exact this
      have hd2 : M1.det = 1 + g * ∑ i, v i * w i := by
        have := congrArg Matrix.det hLM
        rw [Matrix.det_mul, hdL2, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at this
        simpa [Matrix.det_fin_one] using this
      exact hd1.symm.trans hd2
    rw [hfac, Matrix.det_mul, hrank1, mul_add, mul_one]
    congr 1
    have hadj : A.det • A⁻¹ = A.adjugate := by
      have h1 := Matrix.mul_adjugate A
      have hcomm : A.det • A⁻¹ = A⁻¹ * (A.det • (1 : Matrix (Fin n) (Fin n) 𝔽)) := by
        ext i j; simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
      rw [hcomm, ← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
    rw [← hadj]
    simp only [w, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm A.det g, mul_assoc, Finset.mul_sum]
    refine congrArg (g * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · -- Singular `A`: use polynomial identity `det(A + t I + g u vᵀ)` at `t`? Even easier: direct `A.det = 0`!
    -- Apply `Polynomial` evaluation at `X`: `det(A_poly + X I)` has nonzero leading term `X^n`,
    -- or directly prove `det(A + g u vᵀ) = g * ∑ i j, v i * adjugate A i j * u j` via `FractionRing`!
    let P : Polynomial 𝔽 := (A.map (Polynomial.C : 𝔽 →+* Polynomial 𝔽) +
      (Polynomial.X : Polynomial 𝔽) • (1 : Matrix (Fin n) (Fin n) (Polynomial 𝔽)) +
      (Matrix.of fun i j => Polynomial.C g * Polynomial.C (u i) * Polynomial.C (v j) :
        Matrix (Fin n) (Fin n) (Polynomial 𝔽))).det
    let Q : Polynomial 𝔽 :=
      (A.map (Polynomial.C : 𝔽 →+* Polynomial 𝔽) +
        (Polynomial.X : Polynomial 𝔽) • (1 : Matrix (Fin n) (Fin n) (Polynomial 𝔽))).det +
      Polynomial.C g * ∑ i : Fin n, ∑ j : Fin n,
        Polynomial.C (v i) *
          (A.map (Polynomial.C : 𝔽 →+* Polynomial 𝔽) +
            (Polynomial.X : Polynomial 𝔽) • (1 : Matrix (Fin n) (Fin n) (Polynomial 𝔽))).adjugate i j *
          Polynomial.C (u j)
    -- In fact, both `P` and `Q` agree on all `t : 𝔽` where `det(A + t I) ≠ 0`, and by passing to `RatFunc 𝔽`:
    let K := FractionRing (Polynomial 𝔽)
    let ι : Polynomial 𝔽 →+* K := algebraMap (Polynomial 𝔽) K
    let AP : Matrix (Fin n) (Fin n) (Polynomial 𝔽) :=
      A.map (Polynomial.C : 𝔽 →+* Polynomial 𝔽) +
        (Polynomial.X : Polynomial 𝔽) • (1 : Matrix (Fin n) (Fin n) (Polynomial 𝔽))
    let AK : Matrix (Fin n) (Fin n) K := AP.map ι
    have hAK_det_ne : AK.det ≠ 0 := by
      change (ι.mapMatrix AP).det ≠ 0
      rw [← RingHom.map_det]
      intro hz
      have hpoly0 : AP.det = 0 :=
        IsFractionRing.injective (Polynomial 𝔽) K (by rw [map_zero]; exact hz)
      have hmonic : AP.det.coeff n = 1 := by
        rw [Matrix.det_apply]
        have hperm : ∀ σ : Equiv.Perm (Fin n),
            (∏ i : Fin n, AP (σ i) i).coeff n =
              if σ = 1 then 1 else 0 := by
          intro σ
          by_cases hσ : σ = 1
          · subst hσ; simp only [Equiv.Perm.coe_one, id_eq, ↓reduceIte]
            have hprod_eq : (∏ i : Fin n, AP i i) = ∏ i : Fin n, (Polynomial.X + Polynomial.C (A i i)) :=
              Finset.prod_congr rfl fun i _ => by simp [AP, add_comm]
            rw [hprod_eq]
            have hm : (∏ i : Fin n, (Polynomial.X + Polynomial.C (A i i))).Monic :=
              Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
            have hd : (∏ i : Fin n, (Polynomial.X + Polynomial.C (A i i))).natDegree = n := by
              rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]
              simp
            have hc := hm.coeff_natDegree
            rw [hd] at hc; exact hc
          · simp only [hσ, ↓reduceIte]
            obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, σ i0 ≠ i0 := by
              by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
            have hdeg_lt : (∏ i : Fin n, AP (σ i) i).natDegree < n := by
              calc _ ≤ ∑ i : Fin n, (AP (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
                _ < ∑ _i : Fin n, 1 := Finset.sum_lt_sum (fun i _ => by
                      by_cases hsi : σ i = i
                      · simp only [AP, hsi, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
                          Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
                        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
                      · simp [AP, hsi])
                      ⟨i0, Finset.mem_univ i0, by simp [AP, hi0]⟩
                _ = n := by simp
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, hperm]
        simp
      rw [hpoly0, Polynomial.coeff_zero] at hmonic
      exact zero_ne_one hmonic
    have hK_eq : ι P = ι Q := by
      have hAK_u : IsUnit AK.det := isUnit_iff_ne_zero.mpr hAK_det_ne
      have hP_map : ι P = (AK + Matrix.of fun i j => ι (Polynomial.C g) * ι (Polynomial.C (u i)) * ι (Polynomial.C (v j))).det := by
        change ι (AP + Matrix.of fun i j => Polynomial.C g * Polynomial.C (u i) * Polynomial.C (v j)).det = _
        rw [RingHom.map_det]; congr 1; ext i j; simp [AK, AP]
      have hQ_map : ι Q = AK.det + ι (Polynomial.C g) * ∑ i, ∑ j, ι (Polynomial.C (v i)) * AK.adjugate i j * ι (Polynomial.C (u j)) := by
        change ι (AP.det + Polynomial.C g * ∑ i, ∑ j, Polynomial.C (v i) * AP.adjugate i j * Polynomial.C (u j)) = _
        simp only [map_add, map_mul, map_sum]
        congr 1
        · rw [RingHom.map_det]; rfl
        · congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hadj_m : ι (AP.adjugate i j) = AK.adjugate i j := by
            have := congrFun (congrFun (RingHom.map_adjugate ι AP) i) j
            exact this
          rw [hadj_m]
      rw [hP_map, hQ_map]
      -- Reuse the invertible branch over `K`!
      let w : Fin n → K := AK⁻¹.mulVec (fun i => ι (Polynomial.C (u i)))
      have hfac : AK + Matrix.of (fun i j => ι (Polynomial.C g) * ι (Polynomial.C (u i)) * ι (Polynomial.C (v j))) =
          AK * (1 + Matrix.of fun i j => ι (Polynomial.C g) * w i * ι (Polynomial.C (v j))) := by
        rw [Matrix.mul_add, Matrix.mul_one]; congr 1; ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply]
        have hAw : ∑ k, AK i k * w k = ι (Polynomial.C (u i)) := by
          have := congrFun (Matrix.mulVec_mulVec (fun i => ι (Polynomial.C (u i))) AK AK⁻¹) i
          rw [Matrix.mul_nonsing_inv AK hAK_u, Matrix.one_mulVec] at this
          simpa [w, Matrix.mulVec, dotProduct] using this
        calc ι (Polynomial.C g) * ι (Polynomial.C (u i)) * ι (Polynomial.C (v j))
            = ι (Polynomial.C g) * (∑ k, AK i k * w k) * ι (Polynomial.C (v j)) := by rw [hAw]
          _ = ∑ k, AK i k * (ι (Polynomial.C g) * w k * ι (Polynomial.C (v j))) := by
                rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      have hrank1 : (1 + Matrix.of fun i j => ι (Polynomial.C g) * w i * ι (Polynomial.C (v j))).det =
          1 + ι (Polynomial.C g) * ∑ i, ι (Polynomial.C (v i)) * w i :=
        det_one_add_rank1_field (ι (Polynomial.C g)) w (fun i => ι (Polynomial.C (v i)))
      rw [hfac, Matrix.det_mul, hrank1, mul_add, mul_one]
      congr 1
      have hadj : AK.det • AK⁻¹ = AK.adjugate := by
        have hcomm : AK.det • AK⁻¹ = AK⁻¹ * (AK.det • (1 : Matrix (Fin n) (Fin n) K)) := by
          ext i j; simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
        rw [hcomm, ← Matrix.mul_adjugate AK, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul AK hAK_u, Matrix.one_mul]
      rw [← hadj]
      simp only [w, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_comm AK.det _, mul_assoc, Finset.mul_sum]
      refine congrArg (ι (Polynomial.C g) * ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hPQ : P = Q := IsFractionRing.injective (Polynomial 𝔽) K hK_eq
    have hev := congrArg (Polynomial.eval (0 : 𝔽)) hPQ
    have hA0 : AP.map (Polynomial.evalRingHom 0) = A := by
      ext i j; simp [AP, Matrix.one_apply]; split_ifs <;> simp
    have hP0 : P.eval 0 = (A + Matrix.of fun i j => g * u i * v j).det := by
      change (Polynomial.evalRingHom 0) P = _
      dsimp only [P]; rw [RingHom.map_det]; congr 1; ext i j
      simp [Matrix.one_apply]; split_ifs <;> simp
    have hQ0 : Q.eval 0 = A.det + g * ∑ i, ∑ j, v i * A.adjugate i j * u j := by
      change (Polynomial.evalRingHom 0) Q = _
      dsimp only [Q]; simp only [map_add, map_mul, map_sum, Polynomial.coe_evalRingHom]
      congr 1
      · change (Polynomial.evalRingHom 0) AP.det = _; rw [RingHom.map_det]; exact congrArg Matrix.det hA0
      · congr 1
        · exact Polynomial.eval_C
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have h1 : (Polynomial.evalRingHom 0) (AP.adjugate i j) = A.adjugate i j := by
            have := congrFun (congrFun (RingHom.map_adjugate (Polynomial.evalRingHom 0) AP) i) j
            have hmap_eq : (Polynomial.evalRingHom 0).mapMatrix AP = A := hA0
            rw [hmap_eq] at this; exact this
          change Polynomial.eval 0 (Polynomial.C (v i)) *
            (Polynomial.evalRingHom 0) (AP.adjugate i j) * Polynomial.eval 0 (Polynomial.C (u j)) = _
          rw [h1]; simp
    rw [hP0, hQ0] at hev; exact hev

private lemma ch4_detP_cyc_aux {n k h : ℕ} (hn2 : 2 ≤ n) (hk2 : 2 ≤ k)
    (hh_prime : Nat.Prime h) (hdeg_lt : (n + 3) * k < h - 1)
    (Cq : Matrix (Fin n) (Fin n) ℚ) (mult : Fin n → ℕ)
    (_hmult_pos : ∀ i, 0 < mult i) (hN_pos : 0 < ∑ i : Fin n, mult i)
    (hCq_row : ∀ i, ∑ j, Cq i j = 2 * (k : ℚ)) (hCq_det_ne : Cq.det ≠ 0)
    (z : ℂ) (hprim_z : IsPrimitiveRoot z h) :
    let SkP : Polynomial ℚ := ∑ s ∈ Finset.Icc 1 k, Polynomial.X ^ s
    let S2kP : Polynomial ℚ := ∑ s ∈ Finset.Icc 1 (2 * k), Polynomial.X ^ s
    let S2kRevP : Polynomial ℚ := ∑ s ∈ Finset.range (2 * k), Polynomial.X ^ s
    let gShiftP : Polynomial ℚ :=
      Polynomial.C (2 : ℚ) * Polynomial.X ^ (2 * k) * SkP -
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ (2 * k) * S2kP -
      Polynomial.C (1 / 2 : ℚ) * S2kRevP
    let A0P : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
      Cq.map Polynomial.C - (Polynomial.C (2 : ℚ) * SkP) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℚ))
    let detP : Polynomial ℚ :=
      Polynomial.X ^ (2 * k) * A0P.det +
      gShiftP * ∑ i : Fin n, ∑ j : Fin n, Polynomial.C (mult j : ℚ) * A0P.adjugate j i
    detP.eval₂ (algebraMap ℚ ℂ) z ≠ 0 := by
  intro SkP S2kP S2kRevP gShiftP A0P detP
  have hh_pos : 0 < h := hh_prime.pos
  have hSk0 : SkP.eval 0 = 0 := by
    simp only [SkP, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_eq_zero fun s hs => zero_pow (by have := (Finset.mem_Icc.mp hs).1; omega)
  have hdetP_0 : detP.eval 0 ≠ 0 := by
    have hA0_0 : A0P.map (Polynomial.evalRingHom 0) = Cq := by
      ext i j; by_cases hij : i = j <;> simp [A0P, hij, hSk0]
    have hg0 : gShiftP.eval 0 = -(1 / 2 : ℚ) := by
      have hrev0 : S2kRevP.eval 0 = 1 := by
        simp only [S2kRevP, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
        · simp
        · intro s _ hs; exact zero_pow hs
      have hxk0 : (0 : ℚ) ^ (2 * k) = 0 := zero_pow (by omega)
      simp [gShiftP, hxk0, hrev0]
    have hsum_adj : ∑ i : Fin n, ∑ j : Fin n, (mult j : ℚ) * Cq.adjugate j i =
        Cq.det * (∑ j : Fin n, (mult j : ℚ)) / (2 * (k : ℚ)) := by
      have hrow_adj : ∀ j : Fin n, ∑ i : Fin n, Cq.adjugate j i = Cq.det / (2 * (k : ℚ)) := fun j => by
        have hmul : (Cq.adjugate.mulVec (fun _ => 2 * (k : ℚ))) j = Cq.det := by
          have h1 : Cq.mulVec (fun _ => 1) = fun _ => 2 * (k : ℚ) := funext fun i => by
            simpa [Matrix.mulVec, dotProduct] using hCq_row i
          rw [← h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul Cq, Matrix.smul_mulVec, Matrix.one_mulVec]
          simp
        have hlin : (Cq.adjugate.mulVec (fun _ => 2 * (k : ℚ))) j =
            (2 * (k : ℚ)) * ∑ i : Fin n, Cq.adjugate j i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hne : (2 * (k : ℚ)) ≠ 0 := by positivity
        rw [hlin] at hmul; field_simp [hne]; linarith
      calc ∑ i, ∑ j, (mult j : ℚ) * Cq.adjugate j i
          = ∑ j, (mult j : ℚ) * ∑ i, Cq.adjugate j i := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ j, (mult j : ℚ) * (Cq.det / (2 * (k : ℚ))) := Finset.sum_congr rfl fun j _ => by rw [hrow_adj j]
        _ = Cq.det * (∑ j, (mult j : ℚ)) / (2 * (k : ℚ)) := by rw [← Finset.sum_mul]; ring
    have hval : detP.eval 0 = -(1 / 2 : ℚ) * (Cq.det * (∑ j, (mult j : ℚ)) / (2 * (k : ℚ))) := by
      change (Polynomial.evalRingHom 0) detP = _
      dsimp only [detP]
      simp only [map_add, map_mul, map_pow, map_sum, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, zero_pow (show 2 * k ≠ 0 by omega), zero_mul, zero_add]
      change gShiftP.eval 0 * _ = _; rw [hg0]; congr 1
      have h1 : ∀ i j, (Polynomial.evalRingHom 0) (A0P.adjugate j i) = Cq.adjugate j i := fun i j => by
        change (A0P.adjugate.map (Polynomial.evalRingHom 0)) j i = _
        rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hA0_0]
      rw [← hsum_adj]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change (Polynomial.evalRingHom 0) (Polynomial.C (mult j : ℚ)) *
        (Polynomial.evalRingHom 0) (A0P.adjugate j i) = _
      rw [h1 i j]; simp
    rw [hval]
    refine mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero hCq_det_ne ?_) (by positivity))
    exact_mod_cast hN_pos.ne'
  have hdetP_ne : detP ≠ 0 := fun hz => hdetP_0 (by rw [hz, Polynomial.eval_zero])
  have hdeg_SkP : SkP.natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun s hs => ?_⟩
    simpa using (Finset.mem_Icc.mp hs).2
  have hdeg_S2kP : S2kP.natDegree ≤ 2 * k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun s hs => ?_⟩
    simpa using (Finset.mem_Icc.mp hs).2
  have hdeg_S2kRevP : S2kRevP.natDegree ≤ 2 * k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun s hs => ?_⟩
    have := Finset.mem_range.mp hs; simpa using (show s ≤ 2 * k by omega)
  have hdeg_gShift : gShiftP.natDegree ≤ 4 * k := by
    have h1 : (Polynomial.C (2 : ℚ) * Polynomial.X ^ (2 * k) * SkP).natDegree ≤ 4 * k :=
      Polynomial.natDegree_mul_le.trans <|
        (Nat.add_le_add Polynomial.natDegree_mul_le hdeg_SkP).trans (by simp; omega)
    have h2 : (Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ (2 * k) * S2kP).natDegree ≤ 4 * k :=
      Polynomial.natDegree_mul_le.trans <|
        (Nat.add_le_add Polynomial.natDegree_mul_le hdeg_S2kP).trans (by simp; omega)
    have h3 : (Polynomial.C (1 / 2 : ℚ) * S2kRevP).natDegree ≤ 4 * k :=
      Polynomial.natDegree_mul_le.trans <|
        (Nat.add_le_add (by simp : (Polynomial.C (1 / 2 : ℚ)).natDegree ≤ 0) hdeg_S2kRevP).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) h3)
  have hdeg_A0P : ∀ i j, (A0P i j).natDegree ≤ k := fun i j => by
    have hent : A0P i j = Polynomial.C (Cq i j) - if i = j then Polynomial.C (2 : ℚ) * SkP else 0 := by
      by_cases hij : i = j <;> simp [A0P, hij]
    rw [hent]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (by simp : (Polynomial.C (2 : ℚ)).natDegree ≤ 0) hdeg_SkP).trans (by omega))
    · simp [hij]
  have hdeg_detA0 : A0P.det.natDegree ≤ n * k := by
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul]
    calc (↑↑(Equiv.Perm.sign σ) * ∏ i : Fin n, A0P (σ i) i).natDegree
        ≤ (∏ i : Fin n, A0P (σ i) i).natDegree :=
            Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_intCast])
      _ ≤ ∑ i : Fin n, (A0P (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ => hdeg_A0P (σ i) i
      _ = n * k := by simp
  have hdeg_adjA0 : ∀ j i, (A0P.adjugate j i).natDegree ≤ (n - 1) * k := fun j i => by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul]
    calc _ ≤ (∏ a : Fin n, A0P.updateRow i (Pi.single j 1) (σ a) a).natDegree :=
            Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_intCast])
      _ ≤ ∑ a : Fin n, (A0P.updateRow i (Pi.single j 1) (σ a) a).natDegree := Polynomial.natDegree_prod_le _ _
      _ = (A0P.updateRow i (Pi.single j 1) (σ (σ.symm i)) (σ.symm i)).natDegree +
          ∑ a ∈ Finset.univ.erase (σ.symm i), (A0P.updateRow i (Pi.single j 1) (σ a) a).natDegree :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
      _ ≤ 0 + ∑ _a ∈ Finset.univ.erase (σ.symm i), k := by
            refine Nat.add_le_add ?_ (Finset.sum_le_sum fun a ha => ?_)
            · rw [σ.apply_symm_apply, Matrix.updateRow_self]
              simp only [Pi.single_apply]; split_ifs <;> simp
            · have hne : σ a ≠ i := fun heq => (Finset.mem_erase.mp ha).1 (by
                rw [← heq, Equiv.symm_apply_apply])
              rw [Matrix.updateRow_ne hne]; exact hdeg_A0P (σ a) a
      _ = (n - 1) * k := by simp [Finset.card_erase_of_mem]
  have hdetP_deg : detP.natDegree ≤ (n + 3) * k := by
    have h1 : (Polynomial.X ^ (2 * k) * A0P.det).natDegree ≤ (n + 3) * k :=
      Polynomial.natDegree_mul_le.trans <|
        (Nat.add_le_add (by simp : (Polynomial.X ^ (2 * k) : Polynomial ℚ).natDegree ≤ 2 * k) hdeg_detA0).trans
          (by nlinarith)
    have h2 : (gShiftP * ∑ i : Fin n, ∑ j : Fin n, Polynomial.C (mult j : ℚ) * A0P.adjugate j i).natDegree ≤ (n + 3) * k := by
      calc _ ≤ gShiftP.natDegree + (∑ i, ∑ j, Polynomial.C (mult j : ℚ) * A0P.adjugate j i).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 4 * k + (n - 1) * k := Nat.add_le_add hdeg_gShift (by
              refine (Polynomial.natDegree_sum_le _ _).trans ?_
              rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun i _ => ?_⟩
              refine (Polynomial.natDegree_sum_le _ _).trans ?_
              rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun j _ => ?_⟩
              exact Polynomial.natDegree_mul_le.trans (by simpa using hdeg_adjA0 j i))
        _ = (n + 3) * k := by
              have : n - 1 + 4 = n + 3 := by omega
              calc 4 * k + (n - 1) * k = (n - 1 + 4) * k := by ring
                _ = (n + 3) * k := by rw [this]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  intro hzero
  have hcyc_irr : Irreducible (Polynomial.cyclotomic h ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hh_pos
  have hcyc_monic : (Polynomial.cyclotomic h ℚ).Monic := Polynomial.cyclotomic.monic h ℚ
  have hcyc_root : Polynomial.aeval z (Polynomial.cyclotomic h ℚ) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have := hprim_z.isRoot_cyclotomic hh_pos
    rw [Polynomial.IsRoot.def] at this
    simpa [Polynomial.map_cyclotomic] using this
  have hmin_eq : minpoly ℚ z = Polynomial.cyclotomic h ℚ :=
    (minpoly.eq_of_irreducible_of_monic hcyc_irr hcyc_root hcyc_monic).symm
  have hdvd : Polynomial.cyclotomic h ℚ ∣ detP := by
    rw [← hmin_eq]; exact minpoly.dvd ℚ z (by simpa [Polynomial.aeval_def] using hzero)
  have hle := Polynomial.natDegree_le_of_dvd hdvd hdetP_ne
  rw [Polynomial.natDegree_cyclotomic h ℚ, Nat.totient_prime hh_prime] at hle
  omega

private lemma ch4_zero_const_aux {n k : ℕ} (hn2 : 2 ≤ n) (hk2 : 2 ≤ k)
    (D : OrientedDigraph n) (mult : Fin n → ℕ) (hmult_pos : ∀ i, 0 < mult i)
    (hM_unit : IsUnit (D.eLambdaMat ((1 : ℚ) : ℝ)).det)
    (hM_mult : ∀ i, (D.eLambdaMat ((1 : ℚ) : ℝ)).mulVec (fun j => (mult j : ℝ)) i = 2 * (k : ℝ))
    (B : OrientedDigraph (∑ i : Fin n, mult i))
    (eB : Fin (∑ i : Fin n, mult i) ≃ Σ i : Fin n, Fin (mult i))
    (hB_ent : ∀ u v, B.eLambdaMat 1 u v = D.eLambdaMat 1 (eB u).1 (eB v).1)
    (Pst : Matrix (Fin n) (Fin n) ℝ)
    (hPst_eq : Pst = Matrix.of fun i j => 2 * (k : ℝ) / (mult i : ℝ) * (D.eLambdaMat 1)⁻¹ i j)
    (hPst_fix_const : ∀ w : Fin n → ℝ, (∀ i, Pst.mulVec w i = w i) → ∀ i j, w i = w j)
    (v0 : Fin (∑ i : Fin n, mult i) → ℂ)
    (hm0 : ∀ u, (∑ y, (B.eLambdaMat 1 u y : ℂ) * v0 y) = 2 * (k : ℂ) * v0 u) :
    ∃ α : ℂ, ∀ u, v0 u = α := by
  let T : Matrix (Fin n) (Fin n) ℝ := (D.eLambdaMat 1)⁻¹
  let w : Fin n → ℂ := fun i => (∑ a : Fin (mult i), v0 (eB.symm ⟨i, a⟩)) / (mult i : ℂ)
  have hclone_sum : ∀ f : Fin n → ℂ,
      ∑ u : Fin (∑ i : Fin n, mult i), f (eB u).1 * v0 u =
        ∑ j : Fin n, (mult j : ℂ) * f j * w j := fun f => by
    calc _ = ∑ s : Σ j : Fin n, Fin (mult j), f s.1 * v0 (eB.symm s) :=
              (Equiv.sum_comp eB.symm _).symm.trans (Finset.sum_congr rfl fun s _ => by rw [eB.apply_symm_apply])
      _ = ∑ j, ∑ a : Fin (mult j), f j * v0 (eB.symm ⟨j, a⟩) := Fintype.sum_sigma _
      _ = ∑ j, (mult j : ℂ) * f j * w j := Finset.sum_congr rfl fun j _ => by
            rw [← Finset.mul_sum]; dsimp only [w]
            have hne : (mult j : ℂ) ≠ 0 := by exact_mod_cast (hmult_pos j).ne'
            field_simp [hne]
  have hMw : ∀ i, ∑ j, (D.eLambdaMat 1 i j : ℂ) * ((mult j : ℂ) * w j) = 2 * (k : ℂ) * w i := fun i => by
    have hsum_i : ∑ a : Fin (mult i), (∑ y, (B.eLambdaMat 1 (eB.symm ⟨i, a⟩) y : ℂ) * v0 y) =
        ∑ a : Fin (mult i), 2 * (k : ℂ) * v0 (eB.symm ⟨i, a⟩) :=
      Finset.sum_congr rfl fun a _ => hm0 _
    have hL : ∀ a : Fin (mult i), ∑ y, (B.eLambdaMat 1 (eB.symm ⟨i, a⟩) y : ℂ) * v0 y =
        ∑ j, (D.eLambdaMat 1 i j : ℂ) * ((mult j : ℂ) * w j) := fun a => by
      simp_rw [hB_ent (eB.symm ⟨i, a⟩)]
      have ht : (eB (eB.symm ⟨i, a⟩)).1 = i := congrArg Sigma.fst (eB.apply_symm_apply ⟨i, a⟩)
      rw [ht, hclone_sum (fun j => (D.eLambdaMat 1 i j : ℂ))]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_i
    have hmi_ne : (mult i : ℂ) ≠ 0 := by exact_mod_cast (hmult_pos i).ne'
    have hwi : ∑ a : Fin (mult i), v0 (eB.symm ⟨i, a⟩) = (mult i : ℂ) * w i := by
      dsimp only [w]; field_simp [hmi_ne]
    rw [hwi] at hsum_i
    exact mul_left_cancel₀ hmi_ne (by linear_combination hsum_i)
  have hP_fix : ∀ (g : ℂ →+ ℝ), (∀ (r : ℝ) (c : ℂ), g ((r : ℂ) * c) = r * g c) →
      ∀ i, (Pst.mulVec (fun j => g (w j))) i = g (w i) := fun g hg i => by
    have hMg : ∀ a, ∑ j, D.eLambdaMat 1 a j * ((mult j : ℝ) * g (w j)) = 2 * (k : ℝ) * g (w a) := fun a => by
      have h1 := congrArg g (hMw a)
      rw [map_sum] at h1
      simp_rw [hg, show ∀ j, g ((mult j : ℂ) * w j) = (mult j : ℝ) * g (w j) from fun j => by
        exact_mod_cast hg (mult j : ℝ) (w j)] at h1
      have hR : g (2 * (k : ℂ) * w a) = 2 * (k : ℝ) * g (w a) := by
        simpa [show ((2 * (k : ℝ) : ℝ) : ℂ) = 2 * (k : ℂ) by push_cast; rfl] using hg (2 * (k : ℝ)) (w a)
      exact h1.trans hR
    have h1 : (2 * (k : ℝ)) * ∑ j, T i j * g (w j) = (mult i : ℝ) * g (w i) := by
      have := congrArg (fun f : Fin n → ℝ => (T.mulVec f) i) (funext hMg)
      change (T.mulVec ((D.eLambdaMat 1).mulVec (fun j => (mult j : ℝ) * g (w j)))) i =
        T.mulVec (fun x => 2 * (k : ℝ) * g (w x)) i at this
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rwa [Rat.cast_one] at hM_unit),
        Matrix.one_mulVec] at this
      rw [this, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hm_ne : (mult i : ℝ) ≠ 0 := by exact_mod_cast (hmult_pos i).ne'
    calc (Pst.mulVec (fun j => g (w j))) i
        = ((2 * (k : ℝ)) * ∑ j, T i j * g (w j)) / (mult i : ℝ) := by
            rw [hPst_eq]
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = g (w i) := by rw [h1]; field_simp [hm_ne]
  have hre : ∀ i, (Pst.mulVec (fun j => (w j).re)) i = (w i).re :=
    hP_fix Complex.reAddGroupHom (fun r c => by simp [Complex.mul_re])
  have him : ∀ i, (Pst.mulVec (fun j => (w j).im)) i = (w i).im :=
    hP_fix Complex.imAddGroupHom (fun r c => by simp [Complex.mul_im])
  let i0 : Fin n := ⟨0, by omega⟩
  have hw_const : ∀ j, w j = w i0 := fun j =>
    Complex.ext (hPst_fix_const _ hre j i0) (hPst_fix_const _ him j i0)
  refine ⟨w i0, fun u => ?_⟩
  have h1 := hm0 u
  have h2 : ∑ y, (B.eLambdaMat 1 u y : ℂ) * v0 y = 2 * (k : ℂ) * w i0 := by
    simp_rw [hB_ent u]; rw [hclone_sum (fun j => (D.eLambdaMat 1 (eB u).1 j : ℂ))]
    simp_rw [hw_const]
    calc _ = w i0 * ∑ j, (D.eLambdaMat 1 (eB u).1 j : ℂ) * (mult j : ℂ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = w i0 * (2 * (k : ℂ)) := by congr 1; exact_mod_cast hM_mult (eB u).1
      _ = 2 * (k : ℂ) * w i0 := by ring
  rw [h2] at h1
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))) h1.symm

private lemma ch4_fourier_inv_aux {h N : ℕ} (hh_pos : 0 < h) {ζ : ℂ} (hprim : IsPrimitiveRoot ζ h)
    (vC : Fin h → Fin N → ℂ) (α : ℂ)
    (hα : ∀ u : Fin N, ∑ s : Fin h, (ζ ^ (0 : ℕ))⁻¹ ^ s.val * vC s u = α)
    (hnon_zero : ∀ r : Fin h, r.val ≠ 0 → ∀ u : Fin N, ∑ s : Fin h, (ζ ^ r.val)⁻¹ ^ s.val * vC s u = 0)
    (t : Fin h) (u : Fin N) :
    (h : ℂ) * vC t u = α := by
  have hz_ne : ζ ≠ 0 := hprim.ne_zero hh_pos.ne'
  have horth : ∀ s : Fin h, ∑ r : Fin h, ζ ^ (r.val * t.val) * (ζ ^ r.val)⁻¹ ^ s.val =
      if s = t then (h : ℂ) else 0 := fun s => by
    by_cases hst : s = t
    · subst hst; simp only [↓reduceIte]
      have h1 : ∀ r : Fin h, ζ ^ (r.val * s.val) * (ζ ^ r.val)⁻¹ ^ s.val = 1 := fun r => by
        rw [inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ hz_ne)]
      have hsum1 : ∑ r : Fin h, ζ ^ (r.val * s.val) * (ζ ^ r.val)⁻¹ ^ s.val =
          ∑ _r : Fin h, (1 : ℂ) := Finset.sum_congr rfl fun r _ => h1 r
      rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · simp only [hst, ↓reduceIte]
      let ω : ℂ := ζ ^ ((t.val + h - s.val) % h)
      have hω_ne1 : ω ≠ 1 := fun heq => by
        have hdvd := hprim.dvd_of_pow_eq_one _ heq
        have hlt : (t.val + h - s.val) % h < h := Nat.mod_lt _ hh_pos
        have hz : (t.val + h - s.val) % h = 0 := by
          by_contra hnz; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdvd; omega
        exact hst (crShift_eq_zero_iff s t |>.mp hz)
      have hω_h : ω ^ h = 1 := by
        dsimp [ω]; rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      have h1_ω : ζ ^ t.val * (ζ ^ s.val)⁻¹ = ω := by
        dsimp [ω]
        have ht := t.isLt; have hs := s.isLt
        by_cases hle : s.val ≤ t.val
        · rw [show t.val + h - s.val = (t.val - s.val) + h by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          conv_lhs => rw [show t.val = (t.val - s.val) + s.val by omega, pow_add]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz_ne), mul_one]
        · rw [Nat.mod_eq_of_lt (by omega)]
          have heq : t.val + h - s.val + s.val = t.val + h := by omega
          calc ζ ^ t.val * (ζ ^ s.val)⁻¹
              = (ζ ^ t.val * ζ ^ h) * (ζ ^ s.val)⁻¹ := by rw [hprim.pow_eq_one, mul_one]
            _ = ζ ^ (t.val + h) * (ζ ^ s.val)⁻¹ := by rw [pow_add]
            _ = ζ ^ (t.val + h - s.val + s.val) * (ζ ^ s.val)⁻¹ := by rw [heq]
            _ = ζ ^ (t.val + h - s.val) := by rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz_ne), mul_one]
      have hpt : ∀ r : Fin h, ζ ^ (r.val * t.val) * (ζ ^ r.val)⁻¹ ^ s.val = ω ^ r.val := fun r => by
        rw [← h1_ω, mul_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm r.val t.val, mul_comm r.val s.val,
          inv_pow, ← pow_mul, mul_comm s.val r.val]
      simp_rw [hpt]
      have : ∑ r : Fin h, ω ^ r.val = ∑ m ∈ Finset.range h, ω ^ m :=
        Finset.sum_bij (fun r _ => r.val) (fun r _ => Finset.mem_range.mpr r.isLt)
          (fun _ _ _ _ heq => Fin.ext heq)
          (fun m hm => ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [this]
      exact mul_left_cancel₀ (sub_ne_zero.mpr hω_ne1) (by rw [mul_zero, mul_geom_sum, hω_h, sub_self])
  have hsum : ∑ r : Fin h, ζ ^ (r.val * t.val) * (∑ s : Fin h, (ζ ^ r.val)⁻¹ ^ s.val * vC s u) = (h : ℂ) * vC t u := by
    calc _ = ∑ s : Fin h, (∑ r : Fin h, ζ ^ (r.val * t.val) * (ζ ^ r.val)⁻¹ ^ s.val) * vC s u := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ s : Fin h, (if s = t then (h : ℂ) else 0) * vC s u := by simp_rw [horth]
      _ = (h : ℂ) * vC t u := by simp
  rw [← hsum, Finset.sum_eq_single_of_mem ⟨0, hh_pos⟩ (Finset.mem_univ _)]
  · simpa only [zero_mul, pow_zero, inv_one, one_pow, mul_one, one_mul] using hα u
  · intro r _ hr; rw [hnon_zero r (fun hz => hr (Fin.ext hz)) u, mul_zero]

private lemma ch4_restore_arc_qfree_and_ball2 {h N k : ℕ} (hk2 : 2 ≤ k) (h4kh : 4 * k < h)
    (_hh_pos : 0 < h) (_hN_pos : 0 < N)
    (B : OrientedDigraph N) (hB_free : ¬B.hasDirectedCycleLe 4)
    (F : OrientedDigraph (Fintype.card (Fin h × Fin N)))
    (eL : Fin h × Fin N ≃ Fin (Fintype.card (Fin h × Fin N)))
    (hF_adj_e : ∀ a b u w, F.adj (eL (a, u)) (eL (b, w)) =
      if a = b then B.adj u w else decide (1 ≤ crShift a b ∧ crShift a b ≤ k ∧ u ≠ w))
    (hF_shift_le : ∀ x y, F.adj x y = true → crShift (eL.symm x).1 (eL.symm y).1 ≤ k)
    (hF_ball2 : ∀ a b u w, F.cumBall 2 (eL (a, u)) (eL (b, w)) =
      if a = b then B.cumBall 2 u w else decide (1 ≤ crShift a b ∧ crShift a b ≤ 2 * k))
    (t0 t1 : Fin h) (ht01 : t0 ≠ t1) (hsh01 : crShift t0 t1 = 1) (v0 : Fin N)
    (G : OrientedDigraph (Fintype.card (Fin h × Fin N)))
    (hG_def : ∀ x y, G.adj x y = (F.adj x y || (decide (x = eL (t0, v0)) && decide (y = eL (t1, v0))))) :
    ¬G.hasDirectedCycleLe 4 ∧ (∀ x y, G.cumBall 2 x y = F.cumBall 2 x y) := by
  let r := eL (t0, v0); let t := eL (t1, v0)
  have hG_shift_le : ∀ x y, G.adj x y = true → crShift (eL.symm x).1 (eL.symm y).1 ≤ k := fun x y hxy => by
    rw [hG_def] at hxy; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
    rcases hxy with hF | ⟨rfl, rfl⟩
    · exact hF_shift_le x y hF
    · simp only [Equiv.symm_apply_apply, hsh01]; omega
  have hG_free : ¬G.hasDirectedCycleLe 4 := by
    have hsum : ∀ (s : ℕ) (x y : Fin (Fintype.card (Fin h × Fin N))), G.hasWalk s x y →
        (∃ d : ℕ, d ≤ s * k ∧ crShift (eL.symm x).1 (eL.symm y).1 = d % h) ∧
        (crShift (eL.symm x).1 (eL.symm y).1 = 0 → s * k < h →
          B.hasWalk s (eL.symm x).2 (eL.symm y).2) := by
      intro s; induction s with
      | zero => intro x y hw; change x = y at hw; subst hw; exact ⟨⟨0, by omega, by simp [crShift_self]⟩, fun _ _ => rfl⟩
      | succ s ih =>
          intro x y ⟨z, hxz, hzy⟩
          have hs1 := hG_shift_le x z hxz
          obtain ⟨⟨d2, hd2, hsh2⟩, hsame2⟩ := ih z y hzy
          refine ⟨⟨crShift (eL.symm x).1 (eL.symm z).1 + d2, by nlinarith, by
            rw [← crShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1, hsh2,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]⟩, fun h0 hlt => ?_⟩
          have hd0 : crShift (eL.symm x).1 (eL.symm z).1 + d2 = 0 := by
            have hm : (crShift (eL.symm x).1 (eL.symm z).1 + d2) % h = 0 := by
              have hadd := crShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1
              rw [h0, hsh2, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl h), ← Nat.add_mod] at hadd
              exact hadd
            rwa [Nat.mod_eq_of_lt (by nlinarith)] at hm
          have ha1 : (eL.symm x).1 = (eL.symm z).1 := (crShift_eq_zero_iff _ _).mp (by omega)
          have ha2 : crShift (eL.symm z).1 (eL.symm y).1 = 0 := by rw [hsh2]; simp [show d2 = 0 by omega]
          have hstepF : F.adj x z = true := by
            rw [hG_def] at hxz; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxz
            rcases hxz with hF | ⟨rfl, rfl⟩
            · exact hF
            · simp only [Equiv.symm_apply_apply] at ha1; exact absurd ha1 ht01
          have hstepB : B.adj (eL.symm x).2 (eL.symm z).2 = true := by
            rcases hx : eL.symm x with ⟨ax, ux⟩; rcases hz : eL.symm z with ⟨az, uz⟩
            have hx' : x = eL (ax, ux) := by rw [← hx, eL.apply_symm_apply]
            have hz' : z = eL (az, uz) := by rw [← hz, eL.apply_symm_apply]
            rw [hx, hz] at ha1; dsimp only at ha1; subst ha1
            rw [hx', hz', hF_adj_e] at hstepF; simpa using hstepF
          exact ⟨(eL.symm z).2, hstepB, hsame2 ha2 (by nlinarith)⟩
    rintro ⟨s, hs1, hs4, x, hx⟩
    exact hB_free ⟨s, hs1, hs4, (eL.symm x).2, (hsum s x x hx).2 (crShift_self _) (by nlinarith)⟩
  have hG_ball2 : ∀ x y, G.cumBall 2 x y = F.cumBall 2 x y := by
    intro x y; apply Bool.eq_iff_iff.mpr; constructor
    · intro hb
      obtain ⟨s, hs1, hs2, hw⟩ := (G.cumBall_eq_true_iff 2 x y).mp hb
      have hG_sub : ∀ a b, G.adj a b = true → F.cumBall 2 a b = true := fun a b hab => by
        rw [hG_def] at hab; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
        rcases hab with hF | ⟨rfl, rfl⟩
        · exact (F.cumBall_two_eq_true_iff a b).mpr (Or.inl hF)
        · rw [hF_ball2]; simp [ht01, hsh01, show 1 ≤ 2 * k by omega]
      interval_cases s
      · rcases hw with ⟨z, hxz, hzy⟩; change z = y at hzy; subst z; exact hG_sub x y hxz
      · rcases hw with ⟨z, hxz, w, hzw, hwy⟩; change w = y at hwy; subst w
        rcases hx : eL.symm x with ⟨ax, ux⟩; rcases hz : eL.symm z with ⟨az, uz⟩; rcases hy : eL.symm y with ⟨ay, uy⟩
        have hx' : x = eL (ax, ux) := by rw [← hx, eL.apply_symm_apply]
        have hz' : z = eL (az, uz) := by rw [← hz, eL.apply_symm_apply]
        have hy' : y = eL (ay, uy) := by rw [← hy, eL.apply_symm_apply]
        rw [hx', hy', hF_ball2]
        have h1 := hG_shift_le x z hxz; have h2 := hG_shift_le z y hzw
        rw [hx, hz] at h1; rw [hz, hy] at h2; dsimp only at h1 h2
        by_cases hxy : ax = ay
        · subst hxy
          have hs0 := crShift_add_mod ax az ax; rw [crShift_self, Nat.mod_eq_of_lt (by omega)] at hs0
          have haz : ax = az := (crShift_eq_zero_iff ax az).mp (by omega)
          subst haz
          have h1F : F.adj (eL (ax, ux)) (eL (ax, uz)) = true := by
            rw [hx', hz', hG_def] at hxz; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxz
            rcases hxz with hF | ⟨h1, h2⟩
            · exact hF
            · exfalso; exact ht01 ((congrArg Prod.fst (eL.injective h1)).symm.trans (congrArg Prod.fst (eL.injective h2)))
          have h2F : F.adj (eL (ax, uz)) (eL (ax, uy)) = true := by
            rw [hz', hy', hG_def] at hzw; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hzw
            rcases hzw with hF | ⟨h1, h2⟩
            · exact hF
            · exfalso; exact ht01 ((congrArg Prod.fst (eL.injective h1)).symm.trans (congrArg Prod.fst (eL.injective h2)))
          simp only [↓reduceIte]; rw [hF_adj_e] at h1F h2F
          exact (B.cumBall_two_eq_true_iff ux uy).mpr (Or.inr ⟨uz, by simpa using h1F, uy, by simpa using h2F, rfl⟩)
        · simp only [hxy, ↓reduceIte]
          have hpos : 1 ≤ crShift ax ay :=
            Nat.pos_of_ne_zero fun h => hxy ((crShift_eq_zero_iff ax ay).mp h)
          have hs0 := crShift_add_mod ax az ay; rw [Nat.mod_eq_of_lt (by omega)] at hs0
          exact decide_eq_true ⟨hpos, by omega⟩
    · intro hb
      obtain ⟨s, hs1, hs2, hw⟩ := (F.cumBall_eq_true_iff 2 x y).mp hb
      have hwk : ∀ (m : ℕ) a b, F.hasWalk m a b → G.hasWalk m a b := fun m => by
        induction m with
        | zero => intro a b h; exact h
        | succ m ih => intro a b ⟨z, haz, hzb⟩; exact ⟨z, by rw [hG_def]; simp [haz], ih z b hzb⟩
      exact (G.cumBall_eq_true_iff 2 x y).mpr ⟨s, hs1, hs2, hwk s x y hw⟩
  exact ⟨hG_free, hG_ball2⟩

private lemma ch4_ker_F_aux {n k h : ℕ} (hn2 : 2 ≤ n) (hk2 : 2 ≤ k)
    (hh_prime : Nat.Prime h) (hdeg_lt : (n + 3) * k < h - 1) (h2kh : 2 * k < h) (hh_pos : 0 < h)
    (D : OrientedDigraph n) (mult : Fin n → ℕ) (hmult_pos : ∀ i, 0 < mult i)
    (hN_pos : 0 < ∑ i : Fin n, mult i)
    (hM_unit : IsUnit (D.eLambdaMat (1 : ℚ)).det)
    (hM_mult : ∀ i, (D.eLambdaMat (1 : ℚ)).mulVec (fun j => (mult j : ℚ)) i = 2 * (k : ℚ))
    (B : OrientedDigraph (∑ i, mult i))
    (eB : Fin (∑ i, mult i) ≃ Σ i : Fin n, Fin (mult i))
    (hB_ent : ∀ u v, B.eLambdaMat 1 u v = D.eLambdaMat 1 (eB u).1 (eB v).1)
    (eL : Fin h × Fin (∑ i, mult i) ≃ Fin (Fintype.card (Fin h × Fin (∑ i, mult i))))
    (F : OrientedDigraph (Fintype.card (Fin h × Fin (∑ i, mult i))))
    (hF_mat : ∀ a b u w, F.eLambdaMat 1 (eL (a, u)) (eL (b, w)) =
      if a = b then B.eLambdaMat 1 u w
      else (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (2 : ℝ) - (if u = w then 2 else 0) else 0) -
           (1 / 2 : ℝ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then 1 else 0) -
           (1 / 2 : ℝ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then 1 else 0))
    (Pst : Matrix (Fin n) (Fin n) ℝ)
    (hPst_eq : Pst = Matrix.of fun i j => (2 * (k : ℝ) / (mult i : ℝ)) * (D.eLambdaMat 1)⁻¹ i j)
    (hPst_fix_const : ∀ w : Fin n → ℝ, (∀ i, (Pst.mulVec w) i = w i) → ∀ i j : Fin n, w i = w j)
    (v : Fin (Fintype.card (Fin h × Fin (∑ i, mult i))) → ℝ)
    (hv : (F.eLambdaMat 1).mulVec v = 0) : ∃ α : ℝ, v = fun _ => α := by
  let N : ℕ := ∑ i : Fin n, mult i
  let vC : Fin h → Fin N → ℂ := fun t u => (v (eL (t, u)) : ℂ)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / h)
  have hprim : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh_pos.ne'
  let vhat : Fin h → Fin N → ℂ := fun r u =>
    ∑ t : Fin h, (ζ ^ r.val)⁻¹ ^ t.val * vC t u
  let Sk : ℂ → ℂ := fun z => ∑ s ∈ Finset.Icc 1 k, z ^ s
  let S2k : ℂ → ℂ := fun z => ∑ s ∈ Finset.Icc 1 (2 * k), z ^ s
  let gz : ℂ → ℂ := fun z => 2 * Sk z - (1 / 2 : ℂ) * (S2k z + S2k z⁻¹)
  -- Mode equation: `M_B vhat(r) - 2 Sk(z) vhat(r) + gz(z) (∑ w, vhat(r, w)) 1 = 0`.
  have hmode : ∀ (r : Fin h) (u : Fin N),
      let z := ζ ^ r.val
      (∑ w : Fin N, (B.eLambdaMat 1 u w : ℂ) * vhat r w) -
        2 * Sk z * vhat r u + gz z * (∑ w : Fin N, vhat r w) = 0 := by
    intro r u z
    have hz_ne : z ≠ 0 := pow_ne_zero _ (hprim.ne_zero hh_pos.ne')
    have hz_h : z ^ h = 1 := by dsimp [z]; rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    have hmod_add_sub : ∀ (x s : ℕ), x < h → s < h → ((x + s) % h + h - s) % h = x := fun x s hx hs => by
      by_cases hlt : x + s < h
      · rw [Nat.mod_eq_of_lt hlt, show x + s + h - s = x + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · rw [show x + s = (x + s - h) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x + s - h < h), show x + s - h + h - s = x by omega, Nat.mod_eq_of_lt hx]
    have hmod_sub_add : ∀ (x s : ℕ), x < h → s < h → ((x + h - s) % h + s) % h = x := fun x s hx hs => by
      by_cases hle : s ≤ x
      · rw [show x + h - s = (x - s) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x - s < h), show x - s + s = x by omega, Nat.mod_eq_of_lt hx]
      · rw [Nat.mod_eq_of_lt (by omega : x + h - s < h), show x + h - s + s = x + h by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hshift_fwd : ∀ (s : ℕ) (w : Fin N), s < h →
        ∑ a : Fin h, z⁻¹ ^ a.val * vC ⟨(a.val + s) % h, Nat.mod_lt _ hh_pos⟩ w =
          z ^ s * vhat r w := by
      intro s w hs
      have hperm : ∑ a : Fin h, z⁻¹ ^ a.val * vC ⟨(a.val + s) % h, Nat.mod_lt _ hh_pos⟩ w =
          ∑ b : Fin h, z⁻¹ ^ ((b.val + h - s) % h) * vC b w :=
        Finset.sum_bij (fun a _ => ⟨(a.val + s) % h, Nat.mod_lt _ hh_pos⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a1 _ a2 _ heq => Fin.ext (by
            have hv := congrArg Fin.val heq; dsimp at hv
            calc a1.val = ((a1.val + s) % h + h - s) % h := (hmod_add_sub a1.val s a1.isLt hs).symm
              _ = ((a2.val + s) % h + h - s) % h := by rw [hv]
              _ = a2.val := hmod_add_sub a2.val s a2.isLt hs))
          (fun b _ => ⟨⟨(b.val + h - s) % h, Nat.mod_lt _ hh_pos⟩, Finset.mem_univ _,
            Fin.ext (hmod_sub_add b.val s b.isLt hs)⟩)
          (fun a _ => by congr 1; congr 1; exact (hmod_add_sub a.val s a.isLt hs).symm)
      rw [hperm]; dsimp only [vhat]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc]; congr 1
      have hzi_h : z⁻¹ ^ h = 1 := by rw [inv_pow, hz_h, inv_one]
      have hb := b.isLt
      by_cases hle : s ≤ b.val
      · rw [show b.val + h - s = (b.val - s) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : b.val - s < h)]
        have : z ^ s * z⁻¹ ^ b.val = z⁻¹ ^ (b.val - s) := by
          conv_lhs => rw [show b.val = (b.val - s) + s by omega, pow_add]
          rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
        exact this.symm
      · rw [Nat.mod_eq_of_lt (by omega : b.val + h - s < h)]
        have h1 : z⁻¹ ^ (b.val + h - s) * z⁻¹ ^ s = z⁻¹ ^ b.val := by
          rw [← pow_add, show b.val + h - s + s = b.val + h by omega, pow_add, hzi_h, mul_one]
        have h2 : z⁻¹ ^ s * z ^ s = 1 := by rw [← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
        calc z⁻¹ ^ (b.val + h - s) = z⁻¹ ^ (b.val + h - s) * (z⁻¹ ^ s * z ^ s) := by rw [h2, mul_one]
          _ = (z⁻¹ ^ (b.val + h - s) * z⁻¹ ^ s) * z ^ s := by ring
          _ = z⁻¹ ^ b.val * z ^ s := by rw [h1]
          _ = z ^ s * z⁻¹ ^ b.val := mul_comm _ _
    have hshift_bwd : ∀ (s : ℕ) (w : Fin N), s < h →
        ∑ a : Fin h, z⁻¹ ^ a.val * vC ⟨(a.val + h - s) % h, Nat.mod_lt _ hh_pos⟩ w =
          z⁻¹ ^ s * vhat r w := by
      intro s w hs
      have h1 : ∑ a : Fin h, z⁻¹ ^ a.val * vC ⟨(a.val + h - s) % h, Nat.mod_lt _ hh_pos⟩ w =
          ∑ b : Fin h, z⁻¹ ^ ((b.val + s) % h) * vC b w :=
        Finset.sum_bij (fun a _ => ⟨(a.val + h - s) % h, Nat.mod_lt _ hh_pos⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a1 _ a2 _ heq => Fin.ext (by
            have hv := congrArg Fin.val heq; dsimp at hv
            calc a1.val = ((a1.val + h - s) % h + s) % h := (hmod_sub_add a1.val s a1.isLt hs).symm
              _ = ((a2.val + h - s) % h + s) % h := by rw [hv]
              _ = a2.val := hmod_sub_add a2.val s a2.isLt hs))
          (fun b _ => ⟨⟨(b.val + s) % h, Nat.mod_lt _ hh_pos⟩, Finset.mem_univ _,
            Fin.ext (hmod_add_sub b.val s b.isLt hs)⟩)
          (fun a _ => by congr 1; congr 1; exact (hmod_sub_add a.val s a.isLt hs).symm)
      rw [h1]; dsimp only [vhat]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc]; congr 1
      have hzi_h : z⁻¹ ^ h = 1 := by rw [inv_pow, hz_h, inv_one]
      have hb := b.isLt
      by_cases hlt : b.val + s < h
      · rw [Nat.mod_eq_of_lt hlt, pow_add, mul_comm]
      · rw [show b.val + s = (b.val + s - h) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : b.val + s - h < h),
          show z⁻¹ ^ (b.val + s - h) = z⁻¹ ^ ((b.val + s - h) + h) by rw [pow_add, hzi_h, mul_one],
          show (b.val + s - h) + h = b.val + s by omega, pow_add, mul_comm]
    have hzero_sum : ∑ a : Fin h, z⁻¹ ^ a.val *
        (∑ b : Fin h, ∑ w : Fin N, (F.eLambdaMat 1 (eL (a, u)) (eL (b, w)) : ℂ) * vC b w) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have ha : ((F.eLambdaMat 1).mulVec v) (eL (a, u)) = 0 := congrFun hv (eL (a, u))
      have hC : (∑ b : Fin h, ∑ w : Fin N, (F.eLambdaMat 1 (eL (a, u)) (eL (b, w)) : ℂ) * vC b w) = 0 := by
        have : (∑ y, (F.eLambdaMat 1 (eL (a, u)) y : ℂ) * (v y : ℂ)) = 0 := by exact_mod_cast ha
        rw [← Equiv.sum_comp eL, Fintype.sum_prod_type] at this; exact this
      rw [hC, mul_zero]
    have hsum_shift_fwd : ∀ (bd : ℕ) (w : Fin N) (hbd : bd < h),
        ∑ a : Fin h, z⁻¹ ^ a.val *
          (∑ b : Fin h, (if 1 ≤ crShift a b ∧ crShift a b ≤ bd then (1 : ℂ) else 0) * vC b w) =
        (∑ s ∈ Finset.Icc 1 bd, z ^ s) * vhat r w := fun bd w hbd => by
      have hre : ∀ a : Fin h,
          (∑ b : Fin h, (if 1 ≤ crShift a b ∧ crShift a b ≤ bd then (1 : ℂ) else 0) * vC b w) =
          ∑ s ∈ Finset.Icc 1 bd, vC ⟨(a.val + s) % h, Nat.mod_lt _ hh_pos⟩ w := fun a => by
        have hstep : ∀ x : Fin h, (a.val + crShift a x) % h = x.val := fun x => by
          dsimp only [crShift]; have ha := a.isLt; have hx := x.isLt
          by_cases hle : a.val ≤ x.val
          · rw [show x.val + h - a.val = (x.val - a.val) + h by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x.val - a.val < h), show a.val + (x.val - a.val) = x.val by omega, Nat.mod_eq_of_lt hx]
          · rw [Nat.mod_eq_of_lt (by omega : x.val + h - a.val < h), show a.val + (x.val + h - a.val) = x.val + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        have hf_eq : ∑ b : Fin h, (if 1 ≤ crShift a b ∧ crShift a b ≤ bd then (1 : ℂ) else 0) * vC b w =
            ∑ b ∈ Finset.univ.filter (fun b : Fin h => 1 ≤ crShift a b ∧ crShift a b ≤ bd), vC b w := by
          simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_filter]
        rw [hf_eq]
        refine Finset.sum_bij (fun b _ => crShift a b)
          (fun b hb => Finset.mem_Icc.mpr (Finset.mem_filter.mp hb).2)
          (fun b1 _ b2 _ heq => Fin.ext (by rw [← hstep b1, heq, hstep b2]))
          (fun s hs => by
            have hs' := Finset.mem_Icc.mp hs
            have hsh : crShift a ⟨(a.val + s) % h, Nat.mod_lt _ hh_pos⟩ = s := by
              dsimp only [crShift]; have ha := a.isLt
              by_cases hlt : a.val + s < h
              · rw [Nat.mod_eq_of_lt hlt, show a.val + s + h - a.val = s + h by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [show a.val + s = (a.val + s - h) + h by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : a.val + s - h < h),
                  show a.val + s - h + h - a.val = s by omega, Nat.mod_eq_of_lt (by omega)]
            exact ⟨⟨(a.val + s) % h, Nat.mod_lt _ hh_pos⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsh]; exact hs'⟩, hsh⟩)
          (fun b _ => congrArg (fun x => vC x w) (Fin.ext (hstep b)).symm)
      simp_rw [hre, Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs =>
        hshift_fwd s w (lt_of_le_of_lt (Finset.mem_Icc.mp hs).2 hbd)
    have hsum_shift_bwd : ∀ (bd : ℕ) (w : Fin N) (hbd : bd < h),
        ∑ a : Fin h, z⁻¹ ^ a.val *
          (∑ b : Fin h, (if 1 ≤ crShift b a ∧ crShift b a ≤ bd then (1 : ℂ) else 0) * vC b w) =
        (∑ s ∈ Finset.Icc 1 bd, z⁻¹ ^ s) * vhat r w := fun bd w hbd => by
      have hre : ∀ a : Fin h,
          (∑ b : Fin h, (if 1 ≤ crShift b a ∧ crShift b a ≤ bd then (1 : ℂ) else 0) * vC b w) =
          ∑ s ∈ Finset.Icc 1 bd, vC ⟨(a.val + h - s) % h, Nat.mod_lt _ hh_pos⟩ w := fun a => by
        have hstep : ∀ x : Fin h, (a.val + h - crShift x a) % h = x.val := fun x => by
          dsimp only [crShift]; have ha := a.isLt; have hx := x.isLt
          by_cases hle : x.val ≤ a.val
          · rw [show a.val + h - x.val = (a.val - x.val) + h by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : a.val - x.val < h), show a.val + h - (a.val - x.val) = x.val + h by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          · rw [Nat.mod_eq_of_lt (by omega : a.val + h - x.val < h), show a.val + h - (a.val + h - x.val) = x.val by omega,
              Nat.mod_eq_of_lt hx]
        have hf_eq : ∑ b : Fin h, (if 1 ≤ crShift b a ∧ crShift b a ≤ bd then (1 : ℂ) else 0) * vC b w =
            ∑ b ∈ Finset.univ.filter (fun b : Fin h => 1 ≤ crShift b a ∧ crShift b a ≤ bd), vC b w := by
          simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_filter]
        rw [hf_eq]
        refine Finset.sum_bij (fun b _ => crShift b a)
          (fun b hb => Finset.mem_Icc.mpr (Finset.mem_filter.mp hb).2)
          (fun b1 _ b2 _ heq => Fin.ext (by rw [← hstep b1, heq, hstep b2]))
          (fun s hs => by
            have hs' := Finset.mem_Icc.mp hs
            have hsh : crShift ⟨(a.val + h - s) % h, Nat.mod_lt _ hh_pos⟩ a = s := by
              dsimp only [crShift]; have ha := a.isLt
              by_cases hle : s ≤ a.val
              · rw [show a.val + h - s = (a.val - s) + h by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : a.val - s < h),
                  show a.val + h - (a.val - s) = s + h by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [Nat.mod_eq_of_lt (by omega : a.val + h - s < h),
                  show a.val + h - (a.val + h - s) = s by omega, Nat.mod_eq_of_lt (by omega)]
            exact ⟨⟨(a.val + h - s) % h, Nat.mod_lt _ hh_pos⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsh]; exact hs'⟩, hsh⟩)
          (fun b _ => congrArg (fun x => vC x w) (Fin.ext (hstep b)).symm)
      simp_rw [hre, Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs =>
        hshift_bwd s w (lt_of_le_of_lt (Finset.mem_Icc.mp hs).2 hbd)
    have hterm_exp : ∀ a b w, (F.eLambdaMat 1 (eL (a, u)) (eL (b, w)) : ℂ) =
        (if a = b then (B.eLambdaMat 1 u w : ℂ) else 0) +
        (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) * (2 - if u = w then 2 else 0) -
        (1 / 2 : ℂ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (1 : ℂ) else 0) -
        (1 / 2 : ℂ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (1 : ℂ) else 0) := fun a b w => by
      rw [hF_mat a b u w]
      by_cases hab : a = b
      · subst hab; simp [crShift_self]
      · rw [ite_eq_right hab]; push_cast
        by_cases h1 : 1 ≤ crShift a b ∧ crShift a b ≤ k <;>
        by_cases h2 : 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k <;>
        by_cases h3 : 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k <;>
        by_cases huw : u = w <;>
        simp [hab, h1, h2, h3, huw] <;> split_ifs <;> simp
    have hp0 : ∑ a : Fin h, z⁻¹ ^ a.val *
        (∑ b : Fin h, ∑ w : Fin N, (if a = b then (B.eLambdaMat 1 u w : ℂ) else 0) * vC b w) =
        ∑ w : Fin N, (B.eLambdaMat 1 u w : ℂ) * vhat r w := by
      have : ∀ a, ∑ b : Fin h, ∑ w : Fin N, (if a = b then (B.eLambdaMat 1 u w : ℂ) else 0) * vC b w =
          ∑ w : Fin N, (B.eLambdaMat 1 u w : ℂ) * vC a w := fun a => by
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
      simp_rw [this, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => by
        dsimp only [vhat]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have hp1 : ∑ a : Fin h, z⁻¹ ^ a.val *
        (∑ b : Fin h, ∑ w : Fin N,
          (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) * (2 - if u = w then 2 else 0) * vC b w) =
        2 * Sk z * (∑ w : Fin N, vhat r w) - 2 * Sk z * vhat r u := by
      simp_rw [Finset.mul_sum]
      have hsw' : ∑ a : Fin h, ∑ b : Fin h, ∑ w : Fin N,
          z⁻¹ ^ a.val * ((if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) *
            (2 - if u = w then 2 else 0) * vC b w) =
          ∑ w : Fin N, (2 - if u = w then (2 : ℂ) else 0) * (Sk z * vhat r w) := by
        calc _ = ∑ a : Fin h, ∑ w : Fin N, ∑ b : Fin h,
                  z⁻¹ ^ a.val * ((if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) *
                    (2 - if u = w then 2 else 0) * vC b w) :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ w : Fin N, ∑ a : Fin h, ∑ b : Fin h,
                  z⁻¹ ^ a.val * ((if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) *
                    (2 - if u = w then 2 else 0) * vC b w) := Finset.sum_comm
          _ = ∑ w : Fin N, (2 - if u = w then (2 : ℂ) else 0) *
                (∑ a : Fin h, z⁻¹ ^ a.val *
                  (∑ b : Fin h, (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) * vC b w)) :=
                  Finset.sum_congr rfl fun w _ => by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = _ := Finset.sum_congr rfl fun w _ => by rw [hsum_shift_fwd k w (by omega)]
      rw [hsw']
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdiag : ∑ w : Fin N, (if u = w then (2 : ℂ) else 0) * (Sk z * vhat r w) = 2 * Sk z * vhat r u := by
        rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
        · simp; ring
        · intro w _ hw; simp [Ne.symm hw]
      rw [hdiag]; ring
    have hp2 : ∑ a : Fin h, z⁻¹ ^ a.val *
        (∑ b : Fin h, ∑ w : Fin N,
          (1 / 2 : ℂ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (1 : ℂ) else 0) * vC b w) =
        (1 / 2 : ℂ) * S2k z * ∑ w : Fin N, vhat r w := by
      calc _ = (1 / 2 : ℂ) * ∑ w : Fin N,
                (∑ a : Fin h, z⁻¹ ^ a.val *
                  (∑ b : Fin h, (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (1 : ℂ) else 0) * vC b w)) := by
                simp_rw [Finset.mul_sum]
                calc _ = ∑ a : Fin h, ∑ w : Fin N, ∑ b : Fin h, _ :=
                          Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ w : Fin N, ∑ a : Fin h, ∑ b : Fin h, _ := Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ =>
                          Finset.sum_congr rfl fun b _ => by ring
        _ = (1 / 2 : ℂ) * ∑ w : Fin N, S2k z * vhat r w := by
              congr 1; exact Finset.sum_congr rfl fun w _ => hsum_shift_fwd (2 * k) w h2kh
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hp3 : ∑ a : Fin h, z⁻¹ ^ a.val *
        (∑ b : Fin h, ∑ w : Fin N,
          (1 / 2 : ℂ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (1 : ℂ) else 0) * vC b w) =
        (1 / 2 : ℂ) * S2k z⁻¹ * ∑ w : Fin N, vhat r w := by
      calc _ = (1 / 2 : ℂ) * ∑ w : Fin N,
                (∑ a : Fin h, z⁻¹ ^ a.val *
                  (∑ b : Fin h, (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (1 : ℂ) else 0) * vC b w)) := by
                simp_rw [Finset.mul_sum]
                calc _ = ∑ a : Fin h, ∑ w : Fin N, ∑ b : Fin h, _ :=
                          Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ w : Fin N, ∑ a : Fin h, ∑ b : Fin h, _ := Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ =>
                          Finset.sum_congr rfl fun b _ => by ring
        _ = (1 / 2 : ℂ) * ∑ w : Fin N, S2k z⁻¹ * vhat r w := by
              congr 1; exact Finset.sum_congr rfl fun w _ => hsum_shift_bwd (2 * k) w h2kh
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hsub_eq : ∀ a : Fin h,
        z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N,
          ((if a = b then (B.eLambdaMat 1 u w : ℂ) else 0) * vC b w +
            (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) * (2 - if u = w then 2 else 0) * vC b w -
            (1 / 2 : ℂ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (1 : ℂ) else 0) * vC b w -
            (1 / 2 : ℂ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (1 : ℂ) else 0) * vC b w)) =
        z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (if a = b then (B.eLambdaMat 1 u w : ℂ) else 0) * vC b w) +
        z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) * (2 - if u = w then 2 else 0) * vC b w) -
        z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (1 / 2 : ℂ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (1 : ℂ) else 0) * vC b w) -
        z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (1 / 2 : ℂ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (1 : ℂ) else 0) * vC b w) :=
      fun a => by simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    have hre0 : (∑ a : Fin h, z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (if a = b then (B.eLambdaMat 1 u w : ℂ) else 0) * vC b w)) +
        (∑ a : Fin h, z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℂ) else 0) * (2 - if u = w then 2 else 0) * vC b w)) -
        (∑ a : Fin h, z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (1 / 2 : ℂ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (1 : ℂ) else 0) * vC b w)) -
        (∑ a : Fin h, z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (1 / 2 : ℂ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (1 : ℂ) else 0) * vC b w)) = 0 := by
      have h0' : ∑ a : Fin h, z⁻¹ ^ a.val * (∑ b : Fin h, ∑ w : Fin N, (F.eLambdaMat 1 (eL (a, u)) (eL (b, w)) : ℂ) * vC b w) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have ha : ((F.eLambdaMat 1).mulVec v) (eL (a, u)) = 0 := congrFun hv (eL (a, u))
          have hC : (∑ b : Fin h, ∑ w : Fin N, (F.eLambdaMat 1 (eL (a, u)) (eL (b, w)) : ℂ) * vC b w) = 0 := by
            have : (∑ y, (F.eLambdaMat 1 (eL (a, u)) y : ℂ) * (v y : ℂ)) = 0 := by exact_mod_cast ha
            rw [← Equiv.sum_comp eL, Fintype.sum_prod_type] at this; exact this
          rw [hC, mul_zero]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      convert h0' using 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hsub_eq a]; congr 1
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hterm_exp a b w]; ring
    rw [hp0, hp1, hp2, hp3] at hre0
    dsimp only [gz]; linear_combination hre0
  -- Rational matrix `C_q = M_q * diag(mult)` for the cyclotomic polynomial determinant argument.
  let Mq : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
    2 * (if D.adj i j = true then (1 : ℚ) else 0) -
    (1 / 2 : ℚ) * (if D.cumBall 2 i j = true then 1 else 0) -
    (1 / 2 : ℚ) * (if D.cumBall 2 j i = true then 1 else 0)
  let Cq : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => Mq i j * (mult j : ℚ)
  have hMq_cast : ∀ i j, ((Mq i j : ℚ) : ℝ) = D.eLambdaMat 1 i j := fun i j => by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
    simp only [Mq, Matrix.of_apply, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat]
    push_cast; split_ifs <;> ring
  have hCq_row : ∀ i, ∑ j, Cq i j = 2 * (k : ℚ) := fun i => by
    have hR : ((∑ j, Cq i j : ℚ) : ℝ) = 2 * (k : ℝ) := by
      push_cast; simpa [Cq, hMq_cast, Matrix.mulVec, dotProduct, mul_comm] using hM_mult i
    exact_mod_cast hR
  have hCq_det_ne : Cq.det ≠ 0 := by
    have hprod : Cq = Mq * Matrix.diagonal (fun j => (mult j : ℚ)) := by
      ext i j; simp [Cq, Matrix.mul_diagonal]
    rw [hprod, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (fun hz => hM_unit.ne_zero ?_) (Finset.prod_ne_zero_iff.mpr fun j _ =>
      by exact_mod_cast (hmult_pos j).ne')
    have hmap : Mq.map (algebraMap ℚ ℝ) = D.eLambdaMat 1 := by ext i j; simp [hMq_cast]
    rw [Rat.cast_one]
    change (D.eLambdaMat 1).det = 0
    rw [← hmap]
    change ((algebraMap ℚ ℝ).mapMatrix Mq).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  -- Show `vhat r = 0` for all `r ≠ 0`!
  have hnon_zero : ∀ r : Fin h, r.val ≠ 0 → ∀ u : Fin N, vhat r u = 0 := by
    intro r hr
    let z : ℂ := ζ ^ r.val
    have hprim_z : IsPrimitiveRoot z h := by
      have hcop : Nat.Coprime r.val h := ((Nat.Prime.coprime_iff_not_dvd hh_prime).mpr fun hdvd => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hdvd; have := r.isLt; omega).symm
      exact hprim.pow_of_coprime r.val hcop
    have hz_ne : z ≠ 0 := hprim_z.ne_zero hh_pos.ne'
    have hz_ne1 : z ≠ 1 := hprim_z.ne_one hh_prime.one_lt
    have hSk_ne : Sk z ≠ 0 := fun hz0 => by
      have hgeom : (z - 1) * Sk z = z * (z ^ k - 1) := by
        have h1 : (z - 1) * ∑ s ∈ Finset.range k, z ^ s = z ^ k - 1 := by
          linear_combination mul_geom_sum z k
        have h2 : Sk z = z * ∑ s ∈ Finset.range k, z ^ s := by
          dsimp only [Sk]; rw [Finset.mul_sum]
          refine Finset.sum_bij (fun s _ => s - 1)
            (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
            (fun s1 h1 s2 h2 heq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
            (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun s hs => by have := Finset.mem_Icc.mp hs; rw [← pow_succ', show s - 1 + 1 = s by omega])
        rw [h2, ← mul_assoc, mul_comm (z - 1) z, mul_assoc, h1]
      rw [hz0, mul_zero] at hgeom
      have hzk : z ^ k = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hgeom.symm).resolve_left hz_ne)
      have hdvd := hprim_z.dvd_of_pow_eq_one k hzk
      have := Nat.le_of_dvd (by omega) hdvd; omega
    -- Cyclotomic polynomial nonvanishing of `z^(2k) * det(Cq - 2 Sk(z) I + gz(z) 1 multᵀ)`!
    let SkP : Polynomial ℚ := ∑ s ∈ Finset.Icc 1 k, Polynomial.X ^ s
    let S2kP : Polynomial ℚ := ∑ s ∈ Finset.Icc 1 (2 * k), Polynomial.X ^ s
    let S2kRevP : Polynomial ℚ := ∑ s ∈ Finset.range (2 * k), Polynomial.X ^ s
    let gShiftP : Polynomial ℚ :=
      Polynomial.C (2 : ℚ) * Polynomial.X ^ (2 * k) * SkP -
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ (2 * k) * S2kP -
      Polynomial.C (1 / 2 : ℚ) * S2kRevP
    let A0P : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
      Cq.map Polynomial.C - (Polynomial.C (2 : ℚ) * SkP) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℚ))
    let detP : Polynomial ℚ :=
      Polynomial.X ^ (2 * k) * A0P.det +
      gShiftP * ∑ i : Fin n, ∑ j : Fin n, Polynomial.C (mult j : ℚ) * A0P.adjugate j i
    have hdetP_z_ne : detP.eval₂ (algebraMap ℚ ℂ) z ≠ 0 :=
      ch4_detP_cyc_aux hn2 hk2 hh_prime hdeg_lt Cq mult hmult_pos hN_pos hCq_row hCq_det_ne z hprim_z
    -- Relate `detP.eval₂ (algebraMap ℚ ℂ) z` to `z^(2k) * (Ftype z).det`!
    let Ftype : Matrix (Fin n) (Fin n) ℂ :=
      (Cq.map (algebraMap ℚ ℂ)) - (2 * Sk z) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      Matrix.of fun _ j => gz z * (mult j : ℂ)
    have hFtype_det_ne : Ftype.det ≠ 0 := fun hz0 => by
      have hA0_ev : A0P.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) =
          (Cq.map (algebraMap ℚ ℂ)) - (2 * Sk z) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j
        have hSk_ev : Polynomial.eval₂ (algebraMap ℚ ℂ) z SkP = Sk z := by
          simp [SkP, Sk, Polynomial.eval₂_finsetSum]
        by_cases hij : i = j
        · simp [A0P, hij, hSk_ev]
        · simp [A0P, hij]
      have hg_ev : Polynomial.eval₂ (algebraMap ℚ ℂ) z gShiftP = z ^ (2 * k) * gz z := by
        have hSk_ev : Polynomial.eval₂ (algebraMap ℚ ℂ) z SkP = Sk z := by
          simp [SkP, Sk, Polynomial.eval₂_finsetSum]
        have hS2k_ev : Polynomial.eval₂ (algebraMap ℚ ℂ) z S2kP = S2k z := by
          simp [S2kP, S2k, Polynomial.eval₂_finsetSum]
        have hrev_ev : Polynomial.eval₂ (algebraMap ℚ ℂ) z S2kRevP = z ^ (2 * k) * S2k z⁻¹ := by
          simp only [S2kRevP, S2k, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow,
            Polynomial.eval₂_X, Finset.mul_sum]
          refine Finset.sum_bij (fun s _ => 2 * k - s)
            (fun s hs => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hs; omega, by omega⟩)
            (fun s1 h1 s2 h2 heq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
            (fun t ht => ⟨2 * k - t, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega),
              by have := Finset.mem_Icc.mp ht; omega⟩)
            (fun s hs => by
              have hle : s ≤ 2 * k := by have := Finset.mem_range.mp hs; omega
              rw [inv_pow]
              have hpow_eq : z ^ (2 * k) = z ^ s * z ^ (2 * k - s) := by
                rw [← pow_add, show s + (2 * k - s) = 2 * k by omega]
              rw [hpow_eq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * k - s) hz_ne), mul_one])
        dsimp only [gShiftP, gz]
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, hSk_ev, hS2k_ev, hrev_ev]
        simp only [map_div₀, map_one, map_ofNat]; ring
      have hrel : detP.eval₂ (algebraMap ℚ ℂ) z = z ^ (2 * k) * Ftype.det := by
        have hmdl := det_add_rank1_field
          ((Cq.map (algebraMap ℚ ℂ)) - (2 * Sk z) • (1 : Matrix (Fin n) (Fin n) ℂ))
          (gz z) (fun _ => (1 : ℂ)) (fun j => (mult j : ℂ))
        have hFeq : Ftype = ((Cq.map (algebraMap ℚ ℂ)) - (2 * Sk z) • 1) +
            Matrix.of fun i j => gz z * (1 : ℂ) * (mult j : ℂ) := by
          ext i j; simp [Ftype]
        rw [hFeq, hmdl, mul_add]
        change (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) detP = _
        dsimp only [detP]
        simp only [map_add, map_mul, map_pow, map_sum, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X]
        congr 1
        · congr 1
          change (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) A0P.det = _
          rw [RingHom.map_det]; exact congrArg Matrix.det hA0_ev
        · change Polynomial.eval₂ (algebraMap ℚ ℂ) z gShiftP * _ = _
          rw [hg_ev, mul_assoc]; congr 1
          rw [Finset.sum_comm]
          refine congrArg (gz z * ·) (Finset.sum_congr rfl fun j _ => ?_)
          refine Finset.sum_congr rfl fun i _ => ?_
          have hadj_ev : (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) (A0P.adjugate j i) =
              ((Cq.map (algebraMap ℚ ℂ)) - (2 * Sk z) • 1).adjugate j i := by
            have := congrFun (congrFun (RingHom.map_adjugate (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) A0P) j) i
            change (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) (A0P.adjugate j i) =
              (A0P.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z)).adjugate j i at this
            rw [hA0_ev] at this; exact this
          change (Polynomial.eval₂ (algebraMap ℚ ℂ) z (Polynomial.C (mult j : ℚ))) *
            (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) (A0P.adjugate j i) = _
          rw [hadj_ev, Polynomial.eval₂_C]; push_cast; ring
      rw [hrel, hz0, mul_zero] at hdetP_z_ne; exact hdetP_z_ne rfl
    -- Take clone-class averages `w_i = (∑_{u ∈ clone(i)} vhat r u) / mult i`: `Ftype *ᵥ w = 0`!
    let w : Fin n → ℂ := fun i => (∑ a : Fin (mult i), vhat r (eB.symm ⟨i, a⟩)) / (mult i : ℂ)
    have hclone_sum : ∀ f : Fin n → ℂ,
        ∑ u : Fin N, f (eB u).1 * vhat r u = ∑ j : Fin n, (mult j : ℂ) * f j * w j := fun f => by
      calc _ = ∑ s : Σ j : Fin n, Fin (mult j), f s.1 * vhat r (eB.symm s) :=
                (Equiv.sum_comp eB.symm _).symm.trans (Finset.sum_congr rfl fun s _ => by rw [eB.apply_symm_apply])
        _ = ∑ j, ∑ a : Fin (mult j), f j * vhat r (eB.symm ⟨j, a⟩) := Fintype.sum_sigma _
        _ = ∑ j, (mult j : ℂ) * f j * w j := Finset.sum_congr rfl fun j _ => by
              rw [← Finset.mul_sum]; dsimp only [w]
              have hne : (mult j : ℂ) ≠ 0 := by exact_mod_cast (hmult_pos j).ne'
              field_simp [hne]
    have hBw_eq : ∀ u : Fin N, ∑ y : Fin N, (B.eLambdaMat 1 u y : ℂ) * vhat r y =
        ∑ j : Fin n, (Cq.map (algebraMap ℚ ℂ)) (eB u).1 j * w j := fun u => by
      simp_rw [hB_ent u]
      rw [hclone_sum (fun j => (D.eLambdaMat 1 (eB u).1 j : ℂ))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcast : (Cq.map (algebraMap ℚ ℂ)) (eB u).1 j = (D.eLambdaMat 1 (eB u).1 j : ℂ) * (mult j : ℂ) := by
        simp only [Matrix.map_apply, Cq, Matrix.of_apply, map_mul, map_natCast]
        congr 1
        calc (algebraMap ℚ ℂ) (Mq (eB u).1 j)
            = (((Mq (eB u).1 j : ℚ) : ℝ) : ℂ) := by simp [eq_ratCast]
          _ = (D.eLambdaMat 1 (eB u).1 j : ℂ) := by rw [hMq_cast]
      rw [hcast]; ring
    have hsum_vhat : ∑ y : Fin N, vhat r y = ∑ j : Fin n, (mult j : ℂ) * w j := by
      simpa using hclone_sum (fun _ => 1)
    have hFw : Ftype.mulVec w = 0 := by
      ext i
      have hsum_i : ∑ a : Fin (mult i),
          ((∑ y, (B.eLambdaMat 1 (eB.symm ⟨i, a⟩) y : ℂ) * vhat r y) -
            2 * Sk z * vhat r (eB.symm ⟨i, a⟩) + gz z * ∑ y, vhat r y) = 0 :=
        Finset.sum_eq_zero fun a _ => hmode r (eB.symm ⟨i, a⟩)
      have htyp : ∀ a : Fin (mult i), (eB (eB.symm ⟨i, a⟩)).1 = i := fun a =>
        congrArg Sigma.fst (eB.apply_symm_apply ⟨i, a⟩)
      have hsum_i' : ∑ a : Fin (mult i),
          ((∑ j : Fin n, (Cq.map (algebraMap ℚ ℂ)) i j * w j) -
            2 * Sk z * vhat r (eB.symm ⟨i, a⟩) + gz z * ∑ j : Fin n, (mult j : ℂ) * w j) = 0 := by
        convert hsum_i using 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hBw_eq, htyp, hsum_vhat]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_i'
      have hmi_ne : (mult i : ℂ) ≠ 0 := by exact_mod_cast (hmult_pos i).ne'
      have hwi : ∑ a : Fin (mult i), vhat r (eB.symm ⟨i, a⟩) = (mult i : ℂ) * w i := by
        dsimp only [w]; field_simp [hmi_ne]
      rw [hwi] at hsum_i'
      have hfac : (mult i : ℂ) * (Ftype.mulVec w) i = 0 := by
        have hFt : (Ftype.mulVec w) i =
            (∑ j, (Cq.map (algebraMap ℚ ℂ)) i j * w j) - 2 * Sk z * w i +
              gz z * ∑ j, (mult j : ℂ) * w j := by
          simp only [Ftype, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
            add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            mul_assoc, ← Finset.mul_sum]
        rw [hFt]; linear_combination hsum_i'
      exact (mul_eq_zero.mp hfac).resolve_left hmi_ne
    have hw0 : w = 0 := (Matrix.mulVec_injective_iff_isUnit).mpr
      ((Matrix.isUnit_iff_isUnit_det Ftype).mpr (isUnit_iff_ne_zero.mpr hFtype_det_ne))
      (by simpa using hFw)
    intro u
    have hm := hmode r u
    rw [hBw_eq u, hsum_vhat, hw0] at hm
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, add_zero] at hm
    have hmul0 : (2 * Sk z) * vhat r u = 0 := by linear_combination -hm
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero two_ne_zero hSk_ne)
  -- Show `vhat 0` is constant (`r = 0, z = 1`)!
  have hzero_const : ∃ α : ℂ, ∀ u : Fin N, vhat ⟨0, hh_pos⟩ u = α := by
    let r0 : Fin h := ⟨0, hh_pos⟩
    have hz1 : ζ ^ r0.val = 1 := by simp [r0]
    have hSk1 : Sk 1 = (k : ℂ) := by simp [Sk, Finset.sum_const, Nat.card_Icc]
    have hS2k1 : S2k 1 = 2 * (k : ℂ) := by simp [S2k, Finset.sum_const, Nat.card_Icc]
    have hg1 : gz 1 = 0 := by dsimp [gz]; rw [inv_one, hSk1, hS2k1]; ring
    have hm0 : ∀ u, (∑ y, (B.eLambdaMat 1 u y : ℂ) * vhat r0 y) = 2 * (k : ℂ) * vhat r0 u := by
      intro u; have hm := hmode r0 u; dsimp only [r0] at hm; simp only [pow_zero, hSk1, hg1] at hm
      linear_combination hm
    exact ch4_zero_const_aux hn2 hk2 D mult hmult_pos hM_unit hM_mult B eB hB_ent Pst hPst_eq
      hPst_fix_const (vhat r0) hm0
  obtain ⟨α, hα⟩ := hzero_const
  -- Fourier inversion: `∑ r, ζ^(r*t) * vhat r u = h * vC t u`!
  have hinv : ∀ t u, (h : ℂ) * vC t u = α := fun t u =>
    ch4_fourier_inv_aux hh_pos hprim vC α hα hnon_zero t u
  refine ⟨(α / (h : ℂ)).re, funext fun x => ?_⟩
  rcases hx : eL.symm x with ⟨t, u⟩
  have hx' : x = eL (t, u) := by rw [← hx, eL.apply_symm_apply]
  subst hx'
  have hC := hinv t u
  have hEq : vC t u = α / (h : ℂ) := by
    have hhne : (h : ℂ) ≠ 0 := by exact_mod_cast hh_pos.ne'
    field_simp [hhne]; linear_combination hC
  exact congrArg Complex.re hEq

/-- **Unweighted Single-Vertex Balance Reduction for `CH(4)` (`Shot #2 §4`, `c = 1`):**
    If no unweighted `QFree(4)` oriented digraph `G` with vertex `r` satisfies
    `det M(1) ≠ 0` and `M(1) 1 = 2 e_r` (equivalently `4 d_i^+ - |B_2^+(i)| - |B_2^-(i)| = 4 · 1_{i = r}`),
    then unrestricted `LiteralAllQCH 4` holds! -/
theorem unweighted_single_vertex_CH4_reduction
    (hno : ¬∃ (m : ℕ) (G : OrientedDigraph m) (r : Fin m),
      ¬G.hasDirectedCycleLe 4 ∧
      (G.eLambdaMat 1).det ≠ 0 ∧
      (∀ i : Fin m, (G.eLambdaMat 1).mulVec (fun _ => 1) i = if i = r then 2 else 0) ∧
      (∀ i : Fin m, 4 * ((G.outNbrs i).card : ℤ) -
        ((G.kOutBall 2 i).card : ℤ) - ((G.kInBall 2 i).card : ℤ) = if i = r then 4 else 0)) :
    LiteralAllQCH 4 := by
  by_contra hnot
  have hex : ∃ (n : ℕ), 0 < n ∧ ∃ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 ∧
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
        ∀ i, 0 < ((D.eLambdaMat ((1 : ℚ) : ℝ)).mulVec x) i := by
    by_contra hall; push Not at hall
    apply hnot
    refine qfree4_e1_le_zero_implies_literalCH4 fun n hn D hfree x hx_nn hx_sum => ?_
    simpa using hall n hn D hfree x hx_nn hx_sum
  obtain ⟨n, D, k, mult, hn2, hk2, hmult_ge4, hfree, hsc, hM_unit, hT_nn, hT_step, hM_mult⟩ :=
    minimal_rat_mC_blowup_setup (by norm_num : (1 : ℚ) ≤ 1) hex
  have hmult_pos : ∀ i, 0 < mult i := fun i => by linarith [hmult_ge4 i]
  let N : ℕ := ∑ i : Fin n, mult i
  have hN_pos : 0 < N := Finset.sum_pos (fun i _ => hmult_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let B := indepBlowup D mult
  let eB : Fin N ≃ Σ i : Fin n, Fin (mult i) :=
    (Fintype.equivFinOfCardEq (by simp [N, Fintype.card_sigma, Fintype.card_fin])).symm
  have hB_free : ¬B.hasDirectedCycleLe 4 := indepBlowup_not_hasDirectedCycleLe D mult hfree
  have hB_ent : ∀ u v, B.eLambdaMat 1 u v = D.eLambdaMat 1 (eB u).1 (eB v).1 := fun u v => by
    rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat,
      pencilMat2D_apply, pencilMat2D_apply]
    have h1 : B.twoBallMat u v = D.twoBallMat (eB u).1 (eB v).1 := by
      rw [OrientedDigraph.twoBallMat, OrientedDigraph.twoBallMat, Matrix.of_apply, Matrix.of_apply,
        indepBlowup_cumBall_two_eq_pub D mult hmult_pos u v]
    have h2 : B.twoBallMat v u = D.twoBallMat (eB v).1 (eB u).1 := by
      rw [OrientedDigraph.twoBallMat, OrientedDigraph.twoBallMat, Matrix.of_apply, Matrix.of_apply,
        indepBlowup_cumBall_two_eq_pub D mult hmult_pos v u]
    rw [h1, h2]; rfl
  have hB_out : ∀ u, ∃ w, B.adj u w = true := fun u => by
    let i0 : Fin n := (eB u).1
    let i1 : Fin n := ⟨(i0.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hne : i0 ≠ i1 := fun h => by
      have hv := congrArg Fin.val h; dsimp [i1] at hv; have := i0.isLt
      by_cases h1 : i0.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show i0.val + 1 = n by omega, Nat.mod_self] at hv; omega
    obtain ⟨t, ht1, hw⟩ := hsc i0 i1 hne
    cases t with
    | zero => omega
    | succ _ =>
        obtain ⟨j, hij, _⟩ := hw
        let w := eB.symm ⟨j, ⟨0, hmult_pos j⟩⟩
        have hw1 : (eB w).1 = j := congrArg Sigma.fst (eB.apply_symm_apply ⟨j, ⟨0, hmult_pos j⟩⟩)
        exact ⟨w, by change D.adj (eB u).1 (eB w).1 = true; rwa [hw1]⟩
  -- Pick a prime `h > max (4 * k) ((n + 3) * k + 1)`!
  obtain ⟨h, hh_ge, hh_prime⟩ := Nat.exists_infinite_primes (max (4 * k + 1) ((n + 3) * k + 2))
  have h4kh : 4 * k < h := by omega
  have h2kh : 2 * k < h := by omega
  have hdeg_lt : (n + 3) * k < h - 1 := by omega
  have hh_pos : 0 < h := by omega
  let eL := Fintype.equivFin (Fin h × Fin N)
  let F := layeredMatchDigraph B k h2kh
  have hF_adj_e : ∀ a b u w, F.adj (eL (a, u)) (eL (b, w)) =
      if a = b then B.adj u w
      else decide (1 ≤ crShift a b ∧ crShift a b ≤ k ∧ u ≠ w) := fun a b u w => by
    dsimp only [F, layeredMatchDigraph]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hF_shift_le : ∀ x y, F.adj x y = true → crShift (eL.symm x).1 (eL.symm y).1 ≤ k :=
    fun x y hxy => by
      rcases hx : eL.symm x with ⟨a, u⟩; rcases hy : eL.symm y with ⟨b, w⟩
      dsimp only [F, layeredMatchDigraph] at hxy; rw [hx, hy] at hxy; dsimp only at hxy ⊢
      by_cases hab : a = b
      · subst hab; rw [crShift_self]; omega
      · simp only [hab, ↓reduceIte, decide_eq_true_eq] at hxy; exact hxy.2.1
  have hF_ball2 : ∀ a b u w, F.cumBall 2 (eL (a, u)) (eL (b, w)) = true ↔
      if a = b then B.cumBall 2 u w = true
      else 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k := by
    intro a b u w
    constructor
    · intro hb
      obtain ⟨s, hs1, hs2, hwk⟩ := (F.cumBall_eq_true_iff 2 _ _).mp hb
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; rw [B.cumBall_eq_true_iff]; refine ⟨s, hs1, hs2, ?_⟩
        interval_cases s
        · rcases hwk with ⟨z, hxz, hzy⟩; change z = eL (a, w) at hzy; subst z
          rw [hF_adj_e] at hxz; exact ⟨w, by simpa using hxz, rfl⟩
        · rcases hwk with ⟨z, hxz, y, hzy, hyy⟩; change y = eL (a, w) at hyy; subst y
          rcases hz : eL.symm z with ⟨az, uz⟩
          have hz' : z = eL (az, uz) := by rw [← hz, eL.apply_symm_apply]
          rw [hz'] at hxz hzy
          have h1 := hF_shift_le (eL (a, u)) (eL (az, uz)) hxz
          have h2 := hF_shift_le (eL (az, uz)) (eL (a, w)) hzy
          simp only [Equiv.symm_apply_apply] at h1 h2
          have hs0 := crShift_add_mod a az a; rw [crShift_self, Nat.mod_eq_of_lt (by omega)] at hs0
          have haz : a = az := (crShift_eq_zero_iff a az).mp (by omega)
          subst haz; rw [hF_adj_e] at hxz hzy
          exact ⟨uz, by simpa using hxz, w, by simpa using hzy, rfl⟩
      · simp only [hab, ↓reduceIte]
        have hsh_pos : 1 ≤ crShift a b :=
          Nat.pos_of_ne_zero fun hz => hab ((crShift_eq_zero_iff a b).mp hz)
        interval_cases s
        · rcases hwk with ⟨z, hxz, hzy⟩; change z = eL (b, w) at hzy; subst z
          have h1 := hF_shift_le (eL (a, u)) (eL (b, w)) hxz
          simp only [Equiv.symm_apply_apply] at h1; omega
        · rcases hwk with ⟨z, hxz, y, hzy, hyy⟩; change y = eL (b, w) at hyy; subst y
          rcases hz : eL.symm z with ⟨az, uz⟩
          have hz' : z = eL (az, uz) := by rw [← hz, eL.apply_symm_apply]
          rw [hz'] at hxz hzy
          have h1 := hF_shift_le (eL (a, u)) (eL (az, uz)) hxz
          have h2 := hF_shift_le (eL (az, uz)) (eL (b, w)) hzy
          simp only [Equiv.symm_apply_apply] at h1 h2
          have hs0 := crShift_add_mod a az b; rw [Nat.mod_eq_of_lt (by omega)] at hs0
          omega
    · intro hr
      rw [F.cumBall_two_eq_true_iff]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte] at hr
        rcases (B.cumBall_two_eq_true_iff u w).mp hr with h1 | ⟨z, huz, y, hzw, hyw⟩
        · exact Or.inl (by rw [hF_adj_e]; simpa using h1)
        · change y = w at hyw; subst y
          exact Or.inr ⟨eL (a, z), by rw [hF_adj_e]; simpa using huz,
            eL (a, w), by rw [hF_adj_e]; simpa using hzw, rfl⟩
      · simp only [hab, ↓reduceIte] at hr
        set s := crShift a b
        by_cases hsh_le : s ≤ k
        by_cases huw : u ≠ w
        · exact Or.inl (by rw [hF_adj_e]; simp only [hab, ↓reduceIte, decide_eq_true_eq]; exact ⟨hr.1, hsh_le, huw⟩)
        · push Not at huw; subst huw
          obtain ⟨z, huz⟩ := hB_out u
          have hzu : z ≠ u := fun heq => by subst heq; rw [B.irrefl] at huz; cases huz
          exact Or.inr ⟨eL (a, z), by rw [hF_adj_e]; simp only [↓reduceIte, huz],
            eL (b, u), by rw [hF_adj_e]; simp only [hab, ↓reduceIte, decide_eq_true_eq]; exact ⟨hr.1, hsh_le, hzu⟩, rfl⟩
        · let t' : Fin h := ⟨(a.val + k) % h, Nat.mod_lt _ hh_pos⟩
          have hsh1 : crShift a t' = k := by
            dsimp only [crShift, t']; have ha := a.isLt
            by_cases hlt : a.val + k < h
            · rw [Nat.mod_eq_of_lt hlt, show a.val + k + h - a.val = k + h by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : k < h)]
            · rw [show a.val + k = (a.val + k - h) + h by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : a.val + k - h < h), show a.val + k - h + h - a.val = k by omega,
                Nat.mod_eq_of_lt (by omega : k < h)]
          have hsh2 : crShift t' b = s - k := by
            have hadd := crShift_add_mod a t' b; rw [hsh1] at hadd
            have hlt : k + crShift t' b < h := by
              by_contra hge; push Not at hge
              have ht'blt : crShift t' b < h := Nat.mod_lt _ hh_pos
              have hm : (k + crShift t' b) % h = k + crShift t' b - h := by
                calc (k + crShift t' b) % h = ((k + crShift t' b - h) + h) % h := by congr 1; omega
                  _ = (k + crShift t' b - h) % h := Nat.add_mod_right _ _
                  _ = k + crShift t' b - h := Nat.mod_eq_of_lt (by omega)
              rw [hm] at hadd; omega
            rw [Nat.mod_eq_of_lt hlt] at hadd; omega
          have hat' : a ≠ t' := fun heq => by have := (crShift_eq_zero_iff a t').mpr heq; omega
          have ht'b : t' ≠ b := fun heq => by have := (crShift_eq_zero_iff t' b).mpr heq; omega
          have hN4 : 4 ≤ N := by
            have hle := Finset.single_le_sum (f := mult) (fun i _ => Nat.zero_le (mult i)) (Finset.mem_univ ⟨0, by omega⟩)
            have hge := hmult_ge4 ⟨0, by omega⟩
            dsimp only [N]; omega
          obtain ⟨z, hz⟩ : ∃ z : Fin N, z ∉ ({u, w} : Finset _) := by
            by_contra hall; push Not at hall
            have hle : (Finset.univ : Finset (Fin N)).card ≤ ({u, w} : Finset _).card :=
              Finset.card_le_card fun p _ => hall p
            have hc2 : ({u, w} : Finset _).card ≤ 2 := Finset.card_le_two
            simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
          have hzu : z ≠ u := fun heq => hz (by simp [heq])
          have hzw : z ≠ w := fun heq => hz (by simp [heq])
          exact Or.inr ⟨eL (t', z), by rw [hF_adj_e]; simp [hat', hsh1, show 1 ≤ k by omega, hzu.symm],
            eL (b, w), by rw [hF_adj_e]; simp [ht'b, hsh2, show 1 ≤ s - k by omega, show s - k ≤ k by omega, hzw], rfl⟩
  -- Exact entry formula for `F.eLambdaMat 1`:
  have hF_mat : ∀ a b u w, F.eLambdaMat 1 (eL (a, u)) (eL (b, w)) =
      if a = b then B.eLambdaMat 1 u w
      else
        (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (2 : ℝ) - (if u = w then 2 else 0) else 0) -
        (1 / 2 : ℝ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then 1 else 0) -
        (1 / 2 : ℝ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then 1 else 0) := by
    intro a b u w
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, ← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
      have hA1 : F.adjMat (eL (a, u)) (eL (a, w)) = B.adjMat u w := by
        simp [OrientedDigraph.adjMat, hF_adj_e]
      have hA2 : F.adjMat (eL (a, w)) (eL (a, u)) = B.adjMat w u := by
        simp [OrientedDigraph.adjMat, hF_adj_e]
      have hH1 : F.twoBallMat (eL (a, u)) (eL (a, w)) = B.twoBallMat u w := by
        simp [OrientedDigraph.twoBallMat, hF_ball2]
      have hH2 : F.twoBallMat (eL (a, w)) (eL (a, u)) = B.twoBallMat w u := by
        simp [OrientedDigraph.twoBallMat, hF_ball2]
      rw [hA1, hA2, hH1, hH2]
    · simp only [hab, ↓reduceIte]
      have hA1 : F.adjMat (eL (a, u)) (eL (b, w)) =
          if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℝ) - (if u = w then 1 else 0) else 0 := by
        simp only [OrientedDigraph.adjMat, Matrix.of_apply, hF_adj_e, hab, ↓reduceIte, decide_eq_true_eq]
        by_cases h1 : 1 ≤ crShift a b ∧ crShift a b ≤ k <;> by_cases h2 : u = w <;> simp [h1, h2]
      have hH1 : F.twoBallMat (eL (a, u)) (eL (b, w)) =
          if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then 1 else 0 := by
        simp only [OrientedDigraph.twoBallMat, Matrix.of_apply, hF_ball2, hab, ↓reduceIte]
      have hH2 : F.twoBallMat (eL (b, w)) (eL (a, u)) =
          if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then 1 else 0 := by
        simp only [OrientedDigraph.twoBallMat, Matrix.of_apply, hF_ball2, Ne.symm hab, ↓reduceIte]
      rw [hA1, hH1, hH2]; split_ifs <;> ring
  -- `F` is `QFree(4)`!
  have hF_free : ¬F.hasDirectedCycleLe 4 := by
    have hsum : ∀ (s : ℕ) (x y : Fin (Fintype.card (Fin h × Fin N))), F.hasWalk s x y →
        (∃ d : ℕ, d ≤ s * k ∧ crShift (eL.symm x).1 (eL.symm y).1 = d % h) ∧
        (crShift (eL.symm x).1 (eL.symm y).1 = 0 → s * k < h →
          B.hasWalk s (eL.symm x).2 (eL.symm y).2) := by
      intro s; induction s with
      | zero => intro x y hw; change x = y at hw; subst hw; exact ⟨⟨0, by omega, by simp [crShift_self]⟩, fun _ _ => rfl⟩
      | succ s ih =>
          intro x y ⟨z, hxz, hzy⟩
          have hs1 := hF_shift_le x z hxz
          obtain ⟨⟨d2, hd2, hsh2⟩, hsame2⟩ := ih z y hzy
          refine ⟨⟨crShift (eL.symm x).1 (eL.symm z).1 + d2, by nlinarith, by
            rw [← crShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1, hsh2,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]⟩, fun h0 hlt => ?_⟩
          have hd0 : crShift (eL.symm x).1 (eL.symm z).1 + d2 = 0 := by
            have hm : (crShift (eL.symm x).1 (eL.symm z).1 + d2) % h = 0 := by
              have hadd := crShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1
              rw [h0, hsh2, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl h), ← Nat.add_mod] at hadd
              exact hadd
            rwa [Nat.mod_eq_of_lt (by nlinarith)] at hm
          have ha1 : (eL.symm x).1 = (eL.symm z).1 := (crShift_eq_zero_iff _ _).mp (by omega)
          have ha2 : crShift (eL.symm z).1 (eL.symm y).1 = 0 := by rw [hsh2]; simp [show d2 = 0 by omega]
          have hstepB : B.adj (eL.symm x).2 (eL.symm z).2 = true := by
            rcases hx : eL.symm x with ⟨ax, ux⟩; rcases hz : eL.symm z with ⟨az, uz⟩
            rw [hx, hz] at ha1; dsimp only at ha1; subst ha1
            dsimp only [F, layeredMatchDigraph] at hxz; rw [hx, hz] at hxz; simpa using hxz
          exact ⟨(eL.symm z).2, hstepB, hsame2 ha2 (by nlinarith)⟩
    rintro ⟨s, hs1, hs4, x, hx⟩
    exact hB_free ⟨s, hs1, hs4, (eL.symm x).2, (hsum s x x hx).2 (crShift_self _) (by nlinarith)⟩
  -- Row-stochastic irreducible matrix `Pst = (2k) diag(mult)⁻¹ T` on `Fin n`!
  let T : Matrix (Fin n) (Fin n) ℝ := (D.eLambdaMat 1)⁻¹
  let Pst : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (2 * (k : ℝ) / (mult i : ℝ)) * T i j
  have hPst_nn : ∀ i j, 0 ≤ Pst i j := fun i j =>
    mul_nonneg (div_nonneg (by positivity) (by positivity)) (by simpa [T] using hT_nn i j)
  have hPst_row : ∀ i, ∑ j, Pst i j = 1 := fun i => by
    have hm_pos : (0 : ℝ) < (mult i : ℝ) := by exact_mod_cast hmult_pos i
    have hT1 : (2 * (k : ℝ)) * ∑ j, T i j = (mult i : ℝ) := by
      have hvec : (fun j => (mult j : ℝ)) = (2 * (k : ℝ)) • T.mulVec (fun _ => 1) := by
        have hM : (D.eLambdaMat 1).mulVec (fun j => (mult j : ℝ)) = fun _ => 2 * (k : ℝ) := by
          ext a; simpa using hM_mult a
        have := congrArg T.mulVec hM
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by simpa using hM_unit),
          Matrix.one_mulVec] at this
        ext j; have hj := congrFun this j
        change (mult j : ℝ) = (2 * (k : ℝ)) * ∑ c, T j c * 1
        simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm] using hj
      have := congrFun hvec i
      simpa [T, Matrix.mulVec, dotProduct] using this.symm
    calc ∑ j, Pst i j = (2 * (k : ℝ) / (mult i : ℝ)) * ∑ j, T i j := by
            simp only [Pst, Matrix.of_apply, ← Finset.mul_sum]
      _ = ((2 * (k : ℝ)) * ∑ j, T i j) / (mult i : ℝ) := by ring
      _ = 1 := by rw [hT1, div_self (ne_of_gt hm_pos)]
  have hPst_irred : ∀ i j : Fin n, ∃ t : ℕ, 0 < (Pst ^ t) i j := fun i j => by
    obtain ⟨t, ht⟩ := hT_step i j
    refine ⟨t, ?_⟩
    have hpos_pow : ∀ (s : ℕ) (a b : Fin n), 0 < (T ^ s) a b → 0 < (Pst ^ s) a b := fun s => by
      induction s with
      | zero => intro a b h; simpa using h
      | succ s ih =>
          intro a b h; rw [pow_succ, Matrix.mul_apply] at h ⊢
          have hex_w : ∃ w, 0 < (T ^ s) a w * T w b := by
            by_contra hall; push Not at hall; linarith [Finset.sum_nonpos fun w (_ : w ∈ Finset.univ) => hall w]
          obtain ⟨w, hw⟩ := hex_w
          have hT_pow_nn : ∀ r x y, 0 ≤ (T ^ r) x y := fun r => by
            induction r with
            | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
            | succ r ihr => intro x y; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (ihr x z) (by simpa [T] using hT_nn z y)
          have hP_pow_nn : ∀ r x y, 0 ≤ (Pst ^ r) x y := fun r => by
            induction r with
            | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
            | succ r ihr => intro x y; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (ihr x z) (hPst_nn z y)
          have h1 : 0 < (T ^ s) a w := by
            by_contra hle; push Not at hle; rw [le_antisymm hle (hT_pow_nn s a w), zero_mul] at hw; linarith
          have h2 : 0 < T w b := by
            by_contra hle; push Not at hle; rw [le_antisymm hle (by simpa [T] using hT_nn w b), mul_zero] at hw; linarith
          have hP2 : 0 < Pst w b := mul_pos (div_pos (by positivity) (by exact_mod_cast hmult_pos w)) h2
          exact Finset.sum_pos' (fun z _ => mul_nonneg (hP_pow_nn s a z) (hPst_nn z b))
            ⟨w, Finset.mem_univ w, mul_pos (ih a w h1) hP2⟩
    exact hpos_pow t i j (by simpa [T] using ht)
  -- Max principle for `Pst`: any real fixed point `Pst w = w` is constant!
  have hPst_fix_const : ∀ w : Fin n → ℝ, (∀ i, (Pst.mulVec w) i = w i) →
      ∀ i j, w i = w j := by
    intro w hw i j
    obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ w ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hstep : ∀ a b, Pst a b > 0 → w a = w im → w b = w im := fun a b hab ha => by
      have heq : ∑ c, Pst a c * (w im - w c) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hPst_row a, one_mul]
        have : ∑ c, Pst a c * w c = w a := hw a
        linarith
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        mul_nonneg (hPst_nn a c) (sub_nonneg.mpr (him c (Finset.mem_univ c)))).mp heq b (Finset.mem_univ b)
      have := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hab); linarith
    have hall_pow : ∀ (t : ℕ) (a b : Fin n), 0 < (Pst ^ t) a b → w a = w im → w b = w im := fun t => by
      induction t with
      | zero =>
          intro a b h ha; rw [pow_zero, Matrix.one_apply] at h
          by_cases heq : a = b
          · exact heq ▸ ha
          · rw [ite_eq_right heq] at h; linarith
      | succ t ih =>
          intro a b h ha; rw [pow_succ, Matrix.mul_apply] at h
          have hP_pow_nn : ∀ r x y, 0 ≤ (Pst ^ r) x y := fun r => by
            induction r with
            | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
            | succ r ihr => intro x y; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (ihr x z) (hPst_nn z y)
          have hex_c : ∃ c, 0 < (Pst ^ t) a c * Pst c b := by
            by_contra hall; push Not at hall; linarith [Finset.sum_nonpos fun c (_ : c ∈ Finset.univ) => hall c]
          obtain ⟨c, hc⟩ := hex_c
          have hc1 : 0 < (Pst ^ t) a c := by
            by_contra hle; push Not at hle; rw [le_antisymm hle (hP_pow_nn t a c), zero_mul] at hc; linarith
          have hc2 : 0 < Pst c b := by
            by_contra hle; push Not at hle; rw [le_antisymm hle (hPst_nn c b), mul_zero] at hc; linarith
          exact hstep c b hc2 (ih a c hc1 ha)
    obtain ⟨ti, hti⟩ := hPst_irred im i
    obtain ⟨tj, htj⟩ := hPst_irred im j
    rw [hall_pow ti im i hti rfl, hall_pow tj im j htj rfl]
  -- Strictly positive left null vector `π` of `Pst - 1`, giving `l > 0` with `lᵀ F.eLambdaMat 1 = 0`!
  have hpi_ex : ∃ π : Fin n → ℝ, (∀ i, 0 < π i) ∧ ∀ j, ∑ i, π i * Pst i j = π j := by
    obtain ⟨π, hπ_nn, hπ_sum, hπ_st⟩ := exists_stationary_dist (by omega) Pst hPst_nn hPst_row
    have hπ_pow : ∀ (t : ℕ) (j : Fin n), ∑ i, π i * (Pst ^ t) i j = π j := fun t => by
      induction t with
      | zero => intro j; simp [pow_zero, Matrix.one_apply]
      | succ t ih =>
          intro j; rw [pow_succ]
          calc ∑ i, π i * ∑ c, (Pst ^ t) i c * Pst c j
              = ∑ c, (∑ i, π i * (Pst ^ t) i c) * Pst c j := by
                  simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
            _ = π j := by simp_rw [ih]; exact hπ_st j
    refine ⟨π, fun j => ?_, hπ_st⟩
    have hex0 : ∃ i0, 0 < π i0 := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hπ_nn i)]
    obtain ⟨i0, hi0⟩ := hex0
    obtain ⟨t, ht⟩ := hPst_irred i0 j
    rw [← hπ_pow t j]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hπ_nn i) (by
      have : ∀ r x y, 0 ≤ (Pst ^ r) x y := fun r => by
        induction r with
        | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
        | succ r ihr => intro x y; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (ihr x z) (hPst_nn z y)
      exact this t i j)) ⟨i0, Finset.mem_univ i0, mul_pos hi0 ht⟩
  obtain ⟨π, hπ_pos, hπ_stat⟩ := hpi_ex
  have hpi_M : ∀ j, ∑ i, π i * D.eLambdaMat 1 i j = 2 * (k : ℝ) * π j / (mult j : ℝ) := fun j => by
    have h1 : ∀ a, ∑ i, (2 * (k : ℝ) * π i / (mult i : ℝ)) * T i a = π a := fun a => by
      have ha := hπ_stat a
      calc ∑ i, (2 * (k : ℝ) * π i / (mult i : ℝ)) * T i a
          = ∑ i, π i * Pst i a := Finset.sum_congr rfl fun i _ => by simp only [Pst, Matrix.of_apply]; ring
        _ = π a := ha
    calc ∑ i, π i * D.eLambdaMat 1 i j
        = ∑ i, (∑ a, (2 * (k : ℝ) * π a / (mult a : ℝ)) * T a i) * D.eLambdaMat 1 i j := by
            simp_rw [h1]
      _ = ∑ a, (2 * (k : ℝ) * π a / (mult a : ℝ)) * (∑ i, T a i * D.eLambdaMat 1 i j) := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a, (2 * (k : ℝ) * π a / (mult a : ℝ)) * (1 : Matrix (Fin n) (Fin n) ℝ) a j := by
            have := Matrix.nonsing_inv_mul (D.eLambdaMat 1) (by simpa using hM_unit)
            refine Finset.sum_congr rfl fun a _ => by congr 1; exact congrFun (congrFun this a) j
      _ = 2 * (k : ℝ) * π j / (mult j : ℝ) := by simp [Matrix.one_apply]
  let lvec : Fin (Fintype.card (Fin h × Fin N)) → ℝ :=
    fun x => π (eB (eL.symm x).2).1 / (mult (eB (eL.symm x).2).1 : ℝ)
  have hl_pos : ∀ x, 0 < lvec x := fun x =>
    div_pos (hπ_pos _) (by exact_mod_cast hmult_pos _)
  have hl_F : ∀ y, ((F.eLambdaMat 1).transpose.mulVec lvec) y = 0 := fun y => by
    rcases hy : eL.symm y with ⟨b, w⟩
    have hy' : y = eL (b, w) := by rw [← hy, eL.apply_symm_apply]
    subst hy'
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Equiv.sum_comp eL, Fintype.sum_prod_type]
    have hlv : ∀ a u, lvec (eL (a, u)) = π (eB u).1 / (mult (eB u).1 : ℝ) := fun a u => by
      simp [lvec]
    simp_rw [hF_mat _ b _ w, hlv]
    -- Sum over `a` first: cross terms cancel identically (`2k - 2k = 0`)!
    rw [Finset.sum_comm]
    have hcol_u : ∀ u : Fin N, ∑ a : Fin h,
        (if a = b then B.eLambdaMat 1 u w
          else (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (2 : ℝ) - (if u = w then 2 else 0) else 0) -
               (1 / 2 : ℝ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then 1 else 0) -
               (1 / 2 : ℝ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then 1 else 0)) *
          (π (eB u).1 / (mult (eB u).1 : ℝ)) =
        (B.eLambdaMat 1 u w - if u = w then 2 * (k : ℝ) else 0) * (π (eB u).1 / (mult (eB u).1 : ℝ)) := by
      intro u; rw [← Finset.sum_mul]; congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      simp only [↓reduceIte]; congr 1
      have hrest : ∀ (P : Fin h → Prop) [DecidablePred P], ¬P b →
          ∑ a ∈ Finset.univ.erase b, (if P a then (1 : ℝ) else 0) =
            ((Finset.univ.filter P).card : ℝ) := fun P _ hPb => by
        rw [Finset.card_filter]; push_cast
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
        simp [hPb]
      have hs1 : ∑ a ∈ Finset.univ.erase b,
          (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (2 : ℝ) - (if u = w then 2 else 0) else 0) =
          (k : ℝ) * ((2 : ℝ) - (if u = w then 2 else 0)) := by
        have := hrest (fun a => 1 ≤ crShift a b ∧ crShift a b ≤ k) (by simp [crShift_self])
        rw [crShift_in_card hh_pos (by omega) b] at this
        calc _ = (∑ a ∈ Finset.univ.erase b, if 1 ≤ crShift a b ∧ crShift a b ≤ k then (1 : ℝ) else 0) *
                ((2 : ℝ) - (if u = w then 2 else 0)) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          _ = _ := by rw [this]
      have hs2 : ∑ a ∈ Finset.univ.erase b,
          (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (1 : ℝ) else 0) = 2 * (k : ℝ) := by
        have := hrest (fun a => 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k) (by simp [crShift_self])
        rw [crShift_in_card hh_pos h2kh b] at this; push_cast at this; exact this
      have hs3 : ∑ a ∈ Finset.univ.erase b,
          (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (1 : ℝ) else 0) = 2 * (k : ℝ) := by
        have := hrest (fun a => 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k) (by simp [crShift_self])
        rw [crShift_out_card hh_pos h2kh b] at this; push_cast at this; exact this
      have hcongr : ∑ a ∈ Finset.univ.erase b,
          (if a = b then B.eLambdaMat 1 u w
            else (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (2 : ℝ) - (if u = w then 2 else 0) else 0) -
                 (1 / 2 : ℝ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then 1 else 0) -
                 (1 / 2 : ℝ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then 1 else 0)) =
          (∑ a ∈ Finset.univ.erase b,
            (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (2 : ℝ) - (if u = w then 2 else 0) else 0)) -
          (1 / 2 : ℝ) * (∑ a ∈ Finset.univ.erase b,
            (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (1 : ℝ) else 0)) -
          (1 / 2 : ℝ) * (∑ a ∈ Finset.univ.erase b,
            (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (1 : ℝ) else 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
      rw [hcongr, hs1, hs2, hs3]; split_ifs <;> ring
    simp_rw [hcol_u, sub_mul, Finset.sum_sub_distrib, hB_ent _ w]
    have hsum_B : ∑ u : Fin N, D.eLambdaMat 1 (eB u).1 (eB w).1 * (π (eB u).1 / (mult (eB u).1 : ℝ)) =
        ∑ i : Fin n, π i * D.eLambdaMat 1 i (eB w).1 := by
      calc _ = ∑ s : Σ i : Fin n, Fin (mult i),
                D.eLambdaMat 1 s.1 (eB w).1 * (π s.1 / (mult s.1 : ℝ)) := Equiv.sum_comp eB _
        _ = ∑ i : Fin n, ∑ _a : Fin (mult i),
              D.eLambdaMat 1 i (eB w).1 * (π i / (mult i : ℝ)) := Fintype.sum_sigma _
        _ = ∑ i : Fin n, π i * D.eLambdaMat 1 i (eB w).1 := Finset.sum_congr rfl fun i _ => by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hne : (mult i : ℝ) ≠ 0 := by exact_mod_cast (hmult_pos i).ne'
              field_simp [hne]
    rw [hsum_B, hpi_M (eB w).1]; simp [mul_div_assoc]
  -- Right kernel of `F.eLambdaMat 1` is 1-dimensional spanned by `1` (Fourier + cyclotomic!).
  have hker_F : ∀ v : Fin (Fintype.card (Fin h × Fin N)) → ℝ,
      (F.eLambdaMat 1).mulVec v = 0 → ∃ α : ℝ, v = fun _ => α := fun v hv =>
    ch4_ker_F_aux hn2 hk2 hh_prime hdeg_lt h2kh hh_pos D mult hmult_pos hN_pos hM_unit hM_mult
      B eB hB_ent eL F hF_mat Pst rfl hPst_fix_const v hv
  -- Restore single omitted arc `r = eL (t0, v0) → t = eL (t1, v0)`!
  let v0 : Fin N := ⟨0, hN_pos⟩
  let t0 : Fin h := ⟨0, by omega⟩
  let t1 : Fin h := ⟨1, by omega⟩
  have ht01 : t0 ≠ t1 := fun heq => by have := congrArg Fin.val heq; simp [t0, t1] at this
  have hsh01 : crShift t0 t1 = 1 := by
    have h1h : 1 < h := by omega
    simp [crShift, t0, t1, Nat.mod_eq_of_lt h1h]
  let r : Fin (Fintype.card (Fin h × Fin N)) := eL (t0, v0)
  let t : Fin (Fintype.card (Fin h × Fin N)) := eL (t1, v0)
  have hrt : r ≠ t := fun heq => ht01 (congrArg Prod.fst (eL.injective heq))
  let G : OrientedDigraph (Fintype.card (Fin h × Fin N)) :=
    { adj := fun x y => F.adj x y || (decide (x = r) && decide (y = t))
      irrefl := fun x => by
        simp only [F.irrefl, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases hx : x = r
        · exact Or.inr fun hxt => hrt (hx.symm.trans hxt)
        · exact Or.inl hx
      antisymm := fun x y hxy => by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases hxy with hF | ⟨rfl, rfl⟩
        · refine ⟨F.antisymm x y hF, ?_⟩
          by_cases hxr : y = r
          · right; intro hxt; subst hxr; subst hxt
            have hs := hF_shift_le t r hF
            simp only [t, r, Equiv.symm_apply_apply] at hs
            have hadd := crShift_add_mod t0 t1 t0; rw [crShift_self, hsh01, Nat.mod_eq_of_lt (by omega)] at hadd
            omega
          · exact Or.inl hxr
        · refine ⟨?_, Or.inl hrt.symm⟩
          apply Bool.eq_false_iff.mpr; intro htr
          have hs := hF_shift_le t r htr
          simp only [t, r, Equiv.symm_apply_apply] at hs
          have hadd := crShift_add_mod t0 t1 t0; rw [crShift_self, hsh01, Nat.mod_eq_of_lt (by omega)] at hadd
          omega }
  obtain ⟨hG_free, hG_ball2⟩ := ch4_restore_arc_qfree_and_ball2 hk2 (by omega) hh_pos hN_pos
    B hB_free F eL hF_adj_e hF_shift_le
    (fun a b u w => by
      apply Bool.eq_iff_iff.mpr; rw [hF_ball2 a b u w]; by_cases h : a = b <;> simp [h])
    t0 t1 ht01 hsh01 v0 G (fun _ _ => rfl)
  -- `G.eLambdaMat 1 = F.eLambdaMat 1 + 2 e_r e_tᵀ`!
  have hG_mat : ∀ x y, G.eLambdaMat 1 x y = F.eLambdaMat 1 x y + if x = r ∧ y = t then 2 else 0 := fun x y => by
    rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat,
      pencilMat2D_apply, pencilMat2D_apply]
    have hH1 : G.twoBallMat x y = F.twoBallMat x y := by simp [OrientedDigraph.twoBallMat, hG_ball2]
    have hH2 : G.twoBallMat y x = F.twoBallMat y x := by simp [OrientedDigraph.twoBallMat, hG_ball2]
    have hrtF : F.adj r t = false := by
      rw [hF_adj_e]; simp [ht01]
    have hA1 : G.adjMat x y = F.adjMat x y + if x = r ∧ y = t then 1 else 0 := by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply, G, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hxy : x = r ∧ y = t
      · rcases hxy with ⟨rfl, rfl⟩; simp [hrtF]
      · simp [hxy]
    rw [hH1, hH2, hA1]; split_ifs <;> ring
  -- `F.eLambdaMat 1 *ᵥ 1 = 0`, hence `G.eLambdaMat 1 *ᵥ 1 = 2 e_r`!
  have hF_ones : (F.eLambdaMat 1).mulVec (fun _ => 1) = 0 := by
    ext x
    rcases hx : eL.symm x with ⟨a, u⟩
    have hx' : x = eL (a, u) := by rw [← hx, eL.apply_symm_apply]
    subst hx'
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    rw [← Equiv.sum_comp eL, Fintype.sum_prod_type]
    simp_rw [hF_mat a _ u]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]
    have hB_sum : ∑ w : Fin N, B.eLambdaMat 1 u w = 2 * (k : ℝ) := by
      simp_rw [hB_ent u]
      have : ∑ w : Fin N, D.eLambdaMat 1 (eB u).1 (eB w).1 =
          ∑ j : Fin n, (mult j : ℝ) * D.eLambdaMat 1 (eB u).1 j := by
        calc _ = ∑ s : Σ j : Fin n, Fin (mult j), D.eLambdaMat 1 (eB u).1 s.1 := Equiv.sum_comp eB _
          _ = ∑ j, ∑ _c : Fin (mult j), D.eLambdaMat 1 (eB u).1 j := Fintype.sum_sigma _
          _ = _ := Finset.sum_congr rfl fun j _ => by simp [Finset.sum_const]
      rw [this]; simpa [Matrix.mulVec, dotProduct, mul_comm] using hM_mult (eB u).1
    have hrow_b : ∀ b ∈ Finset.univ.erase a,
        ∑ w : Fin N,
          ((if 1 ≤ crShift a b ∧ crShift a b ≤ k then (2 : ℝ) - (if u = w then 2 else 0) else 0) -
           (1 / 2 : ℝ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then 1 else 0) -
           (1 / 2 : ℝ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then 1 else 0)) =
        (if 1 ≤ crShift a b ∧ crShift a b ≤ k then 2 * ((N : ℝ) - 1) else 0) -
        (1 / 2 : ℝ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (N : ℝ) else 0) -
        (1 / 2 : ℝ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (N : ℝ) else 0) := fun b _ => by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      · by_cases hs : 1 ≤ crShift a b ∧ crShift a b ≤ k
        · simp [hs, Finset.sum_sub_distrib, Finset.sum_const]; ring
        · simp [hs]
      · split_ifs <;> simp
      · split_ifs <;> simp
    have hrest : ∑ b ∈ Finset.univ.erase a, ∑ w : Fin N,
        (if a = b then B.eLambdaMat 1 u w
          else (if 1 ≤ crShift a b ∧ crShift a b ≤ k then (2 : ℝ) - (if u = w then 2 else 0) else 0) -
               (1 / 2 : ℝ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then 1 else 0) -
               (1 / 2 : ℝ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then 1 else 0)) = -2 * (k : ℝ) := by
      calc _ = ∑ b ∈ Finset.univ.erase a,
                ((if 1 ≤ crShift a b ∧ crShift a b ≤ k then 2 * ((N : ℝ) - 1) else 0) -
                 (1 / 2 : ℝ) * (if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (N : ℝ) else 0) -
                 (1 / 2 : ℝ) * (if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (N : ℝ) else 0)) :=
              Finset.sum_congr rfl fun b hb => by
                simp only [Ne.symm (Finset.mem_erase.mp hb).1, ↓reduceIte]; exact hrow_b b hb
        _ = (∑ b ∈ Finset.univ.erase a, if 1 ≤ crShift a b ∧ crShift a b ≤ k then 2 * ((N : ℝ) - 1) else 0) -
            (1 / 2 : ℝ) * (∑ b ∈ Finset.univ.erase a, if 1 ≤ crShift a b ∧ crShift a b ≤ 2 * k then (N : ℝ) else 0) -
            (1 / 2 : ℝ) * (∑ b ∈ Finset.univ.erase a, if 1 ≤ crShift b a ∧ crShift b a ≤ 2 * k then (N : ℝ) else 0) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        _ = (k : ℝ) * (2 * ((N : ℝ) - 1)) - (1 / 2 : ℝ) * (2 * (k : ℝ) * (N : ℝ)) - (1 / 2 : ℝ) * (2 * (k : ℝ) * (N : ℝ)) := by
              have hcard_er : ∀ (P : Fin h → Prop) [DecidablePred P] (c : ℝ), ¬P a →
                  ∑ b ∈ Finset.univ.erase a, (if P b then c else 0) = ((Finset.univ.filter P).card : ℝ) * c :=
                fun P _ c hPa => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  exact congrArg (fun S : Finset (Fin h) => (S.card : ℝ) * c) (by
                    ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
                    exact ⟨fun h => h.2, fun h => ⟨fun heq => hPa (heq ▸ h), h⟩⟩)
              rw [hcard_er _ _ (by simp [crShift_self]), hcard_er _ _ (by simp [crShift_self]),
                hcard_er _ _ (by simp [crShift_self]),
                crShift_out_card hh_pos (by omega) a, crShift_out_card hh_pos h2kh a, crShift_in_card hh_pos h2kh a]
              push_cast; rfl
        _ = -2 * (k : ℝ) := by ring
    rw [hB_sum, hrest]; ring
  have hG_row : ∀ x, (G.eLambdaMat 1).mulVec (fun _ => 1) x = if x = r then 2 else 0 := fun x => by
    have h1 := congrFun hF_ones x
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, hG_mat x, Finset.sum_add_distrib] at h1 ⊢
    rw [h1, zero_add]
    by_cases hxr : x = r <;> simp [hxr]
  -- `det (G.eLambdaMat 1) ≠ 0` (4 lines using `lvec > 0` and `ker(F.eLambdaMat 1) = span{1}`!)
  have hG_det_ne : (G.eLambdaMat 1).det ≠ 0 := fun hz => by
    have hnot_u : ¬IsUnit (G.eLambdaMat 1) := by
      rw [Matrix.isUnit_iff_isUnit_det, hz]; exact not_isUnit_zero
    have hnot_inj : ¬Function.Injective (G.eLambdaMat 1).mulVec := fun hi =>
      hnot_u (Matrix.mulVec_injective_iff_isUnit.mp hi)
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨v1, v2, heq, hne⟩ := hnot_inj
    let v := v1 - v2
    have hGv : (G.eLambdaMat 1).mulVec v = 0 := by
      show (G.eLambdaMat 1).mulVec (v1 - v2) = 0; rw [Matrix.mulVec_sub, heq, sub_self]
    have hdot : dotProduct lvec ((G.eLambdaMat 1).mulVec v) = 2 * lvec r * v t := by
      have : ∀ x, ((G.eLambdaMat 1).mulVec v) x =
          ((F.eLambdaMat 1).mulVec v) x + if x = r then 2 * v t else 0 := fun x => by
        simp only [Matrix.mulVec, dotProduct, hG_mat x, add_mul, Finset.sum_add_distrib]
        congr 1; by_cases hxr : x = r <;> simp [hxr]
      simp only [dotProduct, this, mul_add, Finset.sum_add_distrib]
      have h0 : ∑ x, lvec x * ((F.eLambdaMat 1).mulVec v) x = 0 := by
        change dotProduct lvec ((F.eLambdaMat 1).mulVec v) = 0
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        exact Finset.sum_eq_zero fun y _ => by rw [hl_F y, mul_zero]
      rw [h0, zero_add]; simp; ring
    rw [hGv, dotProduct_zero] at hdot
    have hvt0 : v t = 0 := by
      have hlr : 2 * lvec r ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (hl_pos r))
      exact (mul_eq_zero.mp hdot.symm).resolve_left hlr
    have hFv0 : (F.eLambdaMat 1).mulVec v = 0 := by
      ext x; have hx := congrFun hGv x
      simp only [Matrix.mulVec, dotProduct, hG_mat x, add_mul, Finset.sum_add_distrib, Pi.zero_apply] at hx ⊢
      have : ∑ y, (if x = r ∧ y = t then (2 : ℝ) else 0) * v y = 0 := by
        by_cases hxr : x = r <;> simp [hxr, hvt0]
      linarith
    obtain ⟨α, hα⟩ := hker_F v hFv0
    have hα0 : α = 0 := by simpa [hα] using hvt0
    exact hne (sub_eq_zero.mp (by rw [show v1 - v2 = v from rfl, hα, hα0]; rfl))
  refine hno ⟨_, G, r, hG_free, hG_det_ne, hG_row, fun i => ?_⟩
  have h1 := hG_row i
  rw [eLambdaMat_mulVec_ones] at h1
  have hmul : 2 * ((G.eLambdaMat 1).mulVec (fun _ => 1) i) = if i = r then 4 else 0 := by
    rw [hG_row i]; split_ifs <;> norm_num
  rw [eLambdaMat_mulVec_ones] at hmul
  have hZ : ((4 * ((G.outNbrs i).card : ℤ) - ((G.kOutBall 2 i).card : ℤ) -
      ((G.kInBall 2 i).card : ℤ) : ℤ) : ℝ) = ((if i = r then (4 : ℤ) else 0) : ℝ) := by
    push_cast; split_ifs at hmul ⊢ <;> linarith
  exact_mod_cast hZ

/-! ### Part 4 — Sylvester Jacobian Bridge & `C_DD` / Tournament Weighted `M-EQC2`
    (`Astra v11 Thms A, B`) -/

/-- Exact subspace of matrices supported on `A(D)`. -/
def arcSupportSubmodule {n : ℕ} (𝔽 : Type*) [Field 𝔽] (D : OrientedDigraph n) :
    Submodule 𝔽 (Matrix (Fin n) (Fin n) 𝔽) where
  carrier := {M | ∀ i j, D.adj i j = false → M i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
  smul_mem' := fun c _ ha i j h => by simp [ha i j h]

/-- Exact subspace of matrices supported on `H_2(D)`. -/
def twoBallSupportSubmodule {n : ℕ} (𝔽 : Type*) [Field 𝔽] (D : OrientedDigraph n) :
    Submodule 𝔽 (Matrix (Fin n) (Fin n) 𝔽) where
  carrier := {M | ∀ i j, D.cumBall 2 i j = false → M i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
  smul_mem' := fun c _ ha i j h => by simp [ha i j h]

/-- **`Astra v11 Thm B` (Sylvester Jacobian Dimension Bridge):**
    Over ANY field `𝔽`, if `X, Y ∈ M_n(𝔽)` are supported on `I ∪ A(D)` and the Sylvester map
    `(P, Q) ↦ P Y + X Q` from `arcSupport × arcSupport` into `twoBallSupport` is injective,
    then `2 * arcCount D ≤ D.twoBallCount`! -/
theorem sylvester_jacobian_injective_implies_two_arc_le_twoBall
    {𝔽 : Type*} [Field 𝔽] {n : ℕ} (D : OrientedDigraph n)
    (X Y : Matrix (Fin n) (Fin n) 𝔽)
    (hX : ∀ i j, i ≠ j → D.adj i j = false → X i j = 0)
    (hY : ∀ i j, i ≠ j → D.adj i j = false → Y i j = 0)
    (hinj : ∀ P Q : Matrix (Fin n) (Fin n) 𝔽,
      (∀ i j, D.adj i j = false → P i j = 0) →
      (∀ i j, D.adj i j = false → Q i j = 0) →
      P * Y + X * Q = 0 → P = 0 ∧ Q = 0) :
    2 * arcCount D ≤ D.twoBallCount := by
  let SA := arcSupportSubmodule 𝔽 D
  let SH := twoBallSupportSubmodule 𝔽 D
  have hmem : ∀ (P Q : SA), P.val * Y + X * Q.val ∈ SH := by
    intro P Q i j hij
    have h1 : (P.val * Y) i j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases ha : D.adj i k = false
      · simp [P.property i k ha]
      · have hik : D.adj i k = true := Bool.eq_true_of_not_eq_false ha
        by_cases hkj : k = j
        · subst hkj
          have := (D.cumBall_two_eq_true_iff i k).mpr (Or.inl hik)
          rw [hij] at this; cases this
        · have haf : D.adj k j = false := Bool.eq_false_iff.mpr fun hkt => by
            have := (D.cumBall_two_eq_true_iff i j).mpr (Or.inr ⟨k, hik, j, hkt, rfl⟩)
            rw [hij] at this; cases this
          simp [hY k j hkj haf]
    have h2 : (X * Q.val) i j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases ha : D.adj k j = false
      · simp [Q.property k j ha]
      · have hkj : D.adj k j = true := Bool.eq_true_of_not_eq_false ha
        by_cases hik : i = k
        · subst hik
          have := (D.cumBall_two_eq_true_iff i j).mpr (Or.inl hkj)
          rw [hij] at this; cases this
        · have haf : D.adj i k = false := Bool.eq_false_iff.mpr fun hit => by
            have := (D.cumBall_two_eq_true_iff i j).mpr (Or.inr ⟨k, hit, j, hkj, rfl⟩)
            rw [hij] at this; cases this
          simp [hX i k hik haf]
    simp [h1, h2]
  let Φ : (SA × SA) →ₗ[𝔽] SH :=
    { toFun := fun pq => ⟨pq.1.val * Y + X * pq.2.val, hmem pq.1 pq.2⟩
      map_add' := fun pq1 pq2 => Subtype.ext (by simp [add_mul, mul_add]; abel)
      map_smul' := fun c pq => Subtype.ext (by simp [smul_add]) }
  have hΦ_inj : Function.Injective Φ := fun pq1 pq2 heq => by
    have h0 : (pq1.1.val - pq2.1.val) * Y + X * (pq1.2.val - pq2.2.val) = 0 := by
      have hv := congrArg Subtype.val heq
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hv
      rw [sub_mul, mul_sub]
      calc pq1.1.val * Y - pq2.1.val * Y + (X * pq1.2.val - X * pq2.2.val)
          = (pq1.1.val * Y + X * pq1.2.val) - (pq2.1.val * Y + X * pq2.2.val) := by abel
        _ = 0 := sub_eq_zero.mpr hv
    have ⟨hp0, hq0⟩ := hinj _ _ (SA.sub_mem pq1.1.property pq2.1.property)
      (SA.sub_mem pq1.2.property pq2.2.property) h0
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hp0)) (Subtype.ext (sub_eq_zero.mp hq0))
  have hrank_le : Module.finrank 𝔽 (SA × SA) ≤ Module.finrank 𝔽 SH :=
    LinearMap.finrank_le_finrank_of_injective hΦ_inj
  -- Compute `finrank SA = arcCount D` and `finrank SH = D.twoBallCount`!
  have hfin_S : ∀ (R : Fin n → Fin n → Bool),
      let S : Submodule 𝔽 (Matrix (Fin n) (Fin n) 𝔽) :=
        { carrier := {M | ∀ i j, R i j = false → M i j = 0}
          zero_mem' := fun _ _ _ => rfl
          add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
          smul_mem' := fun c _ ha i j h => by simp [ha i j h] }
      Module.finrank 𝔽 S = ∑ i : Fin n, ∑ j : Fin n, if R i j = true then 1 else 0 := by
    intro R S
    let idx := {p : Fin n × Fin n // R p.1 p.2 = true}
    let e : S ≃ₗ[𝔽] (idx → 𝔽) :=
      { toFun := fun M p => M.val p.val.1 p.val.2
        invFun := fun f => ⟨Matrix.of fun i j => if h : R i j = true then f ⟨(i, j), h⟩ else 0,
          fun i j h => by simp [h]⟩
        left_inv := fun M => Subtype.ext <| Matrix.ext fun i j => by
          dsimp only [Matrix.of_apply]
          by_cases h : R i j = true
          · simp [h]
          · simp [h, M.property i j (Bool.eq_false_iff.mpr h)]
        right_inv := fun f => funext fun p => by simp [p.property]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have hSA : Module.finrank 𝔽 SA = arcCount D := by
    rw [arcCount_eq_sum_ite]; exact hfin_S D.adj
  have hSH : Module.finrank 𝔽 SH = D.twoBallCount := by
    exact hfin_S (D.cumBall 2)
  rw [Module.finrank_prod, hSA, hSH] at hrank_le; omega

/-- **Sylvester Jacobian Bridge to Weighted-Eulerian `CH(4)` (`Astra v11 Thm B`):**
    Injectivity of the Sylvester Jacobian `(P, Q) ↦ P Y + X Q` on every Eulerian `QFree(4)`
    digraph closes unconditional all-`n` Weighted-Eulerian & Regular `CH(4)`! -/
theorem sylvester_jacobian_injective_on_qfree4_implies_weightedEulerianCH4
    (hSylv : ∀ (m : ℕ) (E : OrientedDigraph m), ¬E.hasDirectedCycleLe 4 → E.IsEulerian →
      ∃ (𝔽 : Type) (_ : Field 𝔽) (X Y : Matrix (Fin m) (Fin m) 𝔽),
        (∀ i j, i ≠ j → E.adj i j = false → X i j = 0) ∧
        (∀ i j, i ≠ j → E.adj i j = false → Y i j = 0) ∧
        (∀ P Q : Matrix (Fin m) (Fin m) 𝔽,
          (∀ i j, E.adj i j = false → P i j = 0) →
          (∀ i j, E.adj i j = false → Q i j = 0) →
          P * Y + X * Q = 0 → P = 0 ∧ Q = 0))
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  refine unweighted_eulerian_eqc2_implies_weightedEulerianCH4 ?_ hn D hfree x hx_nn hx_sum heul
  intro m E hEfree hEeul
  obtain ⟨𝔽, hF, X, Y, hX, hY, hinj⟩ := hSylv m E hEfree hEeul
  exact @sylvester_jacobian_injective_implies_two_arc_le_twoBall 𝔽 hF m E X Y hX hY hinj

open scoped Classical in
/-- One-side maximal-element peeling step for `weighted_peeling_dom_poset` (reused on `D` and `D^{op}`). -/
private lemma dom_peel_step {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (S : Finset (Fin n)) (hw_ne : ∃ z ∈ S, 0 < w z)
    (f : Fin n → ℝ)
    (hf_iso : ∀ i j, i ∈ S → j ∈ S → (D.adj i j = true ∧ IsDoubleDomArc D i j) → f j ≤ f i)
    (hf_sum : 0 ≤ ∑ i ∈ S, w i * f i) :
    ∃ u ∈ S,
      (∀ j ∈ S, ¬(D.adj j u = true ∧ IsDoubleDomArc D j u)) ∧
      ∑ j ∈ S, (if D.adj u j = true ∧ IsDoubleDomArc D u j then w j else 0) ≤
        (∑ j ∈ S, (D.adjMat u j - D.adjMat j u) * w j) + f u := by
  classical
  let dom : Fin n → Fin n → Prop := fun i j => D.adj i j = true ∧ IsDoubleDomArc D i j
  have hdom_irrefl : ∀ i, ¬dom i i := fun i h => by
    have h1 := h.1; rw [D.irrefl] at h1; cases h1
  have hdom_trans : ∀ i j k, dom i j → dom j k → dom i k := fun i j k hij hjk =>
    ⟨(Finset.mem_filter.mp (hij.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hjk.1⟩))).2,
      hjk.2.1.trans hij.2.1, hij.2.2.trans hjk.2.2⟩
  let B : Finset (Fin n) := S.filter fun u => ∀ v ∈ S, ¬dom v u
  have hB_reach : ∀ z ∈ S, ∃ u ∈ B, u = z ∨ dom u z := fun z hz => by
    have hclim : ∀ (fuel : ℕ) (x : Fin n), x ∈ S →
        (S.filter fun v => dom v x).card ≤ fuel → ∃ u ∈ B, u = x ∨ dom u x := by
      intro fuel; induction fuel with
      | zero =>
          intro x hx h0
          have he : S.filter (fun v => dom v x) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h0)
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, fun v hv hdom => by
            have : v ∈ S.filter (fun v => dom v x) := Finset.mem_filter.mpr ⟨hv, hdom⟩
            simp [he] at this⟩, Or.inl rfl⟩
      | succ fuel ihc =>
          intro x hx hle
          by_cases hmax : ∀ v ∈ S, ¬dom v x
          · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hmax⟩, Or.inl rfl⟩
          · push Not at hmax; obtain ⟨v, hvS, hvx⟩ := hmax
            have hsub : S.filter (fun y => dom y v) ⊂ S.filter (fun y => dom y x) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
                  hdom_trans y v x (Finset.mem_filter.mp hy).2 hvx⟩,
                 fun heq => by
                   have hv_in : v ∈ S.filter (fun y => dom y x) := Finset.mem_filter.mpr ⟨hvS, hvx⟩
                   rw [← heq] at hv_in; exact hdom_irrefl v (Finset.mem_filter.mp hv_in).2⟩
            obtain ⟨u, huB, hur⟩ := ihc v hvS (by have := Finset.card_lt_card hsub; omega)
            exact ⟨u, huB, Or.inr (hur.elim (fun h => h ▸ hvx) fun h => hdom_trans u v x h hvx)⟩
    exact hclim (S.filter fun v => dom v z).card z hz le_rfl
  have hα : ∀ z ∈ S, ∃ α : Fin n → ℝ, (∀ u, 0 ≤ α u) ∧ (∑ u ∈ B, α u = 1) ∧
      (∀ u, 0 < α u → u = z ∨ dom u z) ∧
      (∀ u ∈ B, (u = z ∨ dom u z) → ∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * α v ≤ 0) := by
    intro z hz
    let Kz : Finset (Fin n) := B.filter fun u => u = z ∨ dom u z
    have hKz_ne : Kz.Nonempty := by
      obtain ⟨u, huB, hur⟩ := hB_reach z hz; exact ⟨u, Finset.mem_filter.mpr ⟨huB, hur⟩⟩
    let eK : Fin Kz.card ≃ Kz := (Fintype.equivFinOfCardEq (by simp)).symm
    let embK : Fin Kz.card → Fin n := fun a => (eK a).val
    let DKrev : OrientedDigraph Kz.card :=
      { adj := fun a b => D.adj (embK b) (embK a)
        irrefl := fun a => D.irrefl _
        antisymm := fun a b h => D.antisymm _ _ h }
    obtain ⟨pk, hpk_nn, hpk_sum, hpk_U⟩ := exists_skew_dual_local (Finset.card_pos.mpr hKz_ne) DKrev
    let α : Fin n → ℝ := fun u => if hu : u ∈ Kz then pk (eK.symm ⟨u, hu⟩) else 0
    refine ⟨α, fun u => by dsimp [α]; split_ifs <;> [exact hpk_nn _; norm_num], ?_,
      fun u hu => by
        by_contra hnot
        have hnotK : u ∉ Kz := fun hm => hnot (Finset.mem_filter.mp hm).2
        have : α u = 0 := by dsimp only [α]; rw [dite_eq_right hnotK]
        linarith,
      fun u huB hur => ?_⟩
    · calc ∑ u ∈ B, α u = ∑ u ∈ Kz, α u :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => by dsimp [α]; rw [dite_eq_right hu]).symm
        _ = ∑ p : Kz, α p.val := (Finset.sum_coe_sort Kz α).symm
        _ = ∑ a, α (embK a) := (Equiv.sum_comp eK _).symm
        _ = ∑ a, pk a := Finset.sum_congr rfl fun a _ => by
              simp only [α, embK, (eK a).property, ↓reduceDIte, Subtype.coe_eta, eK.symm_apply_apply]
        _ = 1 := hpk_sum
    · have huK : u ∈ Kz := Finset.mem_filter.mpr ⟨huB, hur⟩
      let a0 := eK.symm ⟨u, huK⟩
      have ha0 : embK a0 = u := congrArg Subtype.val (eK.apply_symm_apply ⟨u, huK⟩)
      calc ∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * α v
          = ∑ v ∈ Kz, (D.adjMat u v - D.adjMat v u) * α v :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => by dsimp [α]; rw [dite_eq_right hv, mul_zero]).symm
        _ = ∑ p : Kz, (D.adjMat u p.val - D.adjMat p.val u) * α p.val := (Finset.sum_coe_sort Kz _).symm
        _ = ∑ b, (D.adjMat (embK a0) (embK b) - D.adjMat (embK b) (embK a0)) * pk b := by
              rw [← Equiv.sum_comp eK]; refine Finset.sum_congr rfl fun b _ => ?_
              simp only [α, embK, (eK b).property, ↓reduceDIte, Subtype.coe_eta, eK.symm_apply_apply, ha0]
        _ = ((DKrev.adjMat.transpose - DKrev.adjMat).mulVec pk) a0 := by
              simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
                DKrev, OrientedDigraph.adjMat, Matrix.of_apply]
        _ ≤ 0 := hpk_U a0
  let αf : Fin n → Fin n → ℝ := fun z => if hz : z ∈ S then (hα z hz).choose else fun _ => 0
  have hαf_nn : ∀ z u, 0 ≤ αf z u := fun z u => by
    dsimp only [αf]; split_ifs with hz; exact (hα z hz).choose_spec.1 u; norm_num
  have hαf_sum : ∀ z ∈ S, ∑ u ∈ B, αf z u = 1 := fun z hz => by
    dsimp only [αf]; rw [dite_eq_left hz]; exact (hα z hz).choose_spec.2.1
  have hαf_supp : ∀ z ∈ S, ∀ u, 0 < αf z u → u = z ∨ dom u z := fun z hz u hu => by
    dsimp only [αf] at hu; rw [dite_eq_left hz] at hu; exact (hα z hz).choose_spec.2.2.1 u hu
  have hαf_U : ∀ z ∈ S, ∀ u ∈ B, (u = z ∨ dom u z) →
      ∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * αf z v ≤ 0 := fun z hz u hu hur => by
    dsimp only [αf]; rw [dite_eq_left hz]; exact (hα z hz).choose_spec.2.2.2 u hu hur
  have hkey : ∀ z ∈ S, ∀ u ∈ B,
      (if dom u z then (1 : ℝ) else 0) + ∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * αf z v ≤
        D.adjMat u z - D.adjMat z u := fun z hz u huB => by
    by_cases hur : u = z ∨ dom u z
    · have hU := hαf_U z hz u huB hur
      rcases hur with rfl | hdom
      · simp [hdom_irrefl u]; linarith
      · simp only [hdom, ↓reduceIte]
        have hA1 : D.adjMat u z = 1 := by simp [OrientedDigraph.adjMat, hdom.1]
        have hA2 : D.adjMat z u = 0 := by simp [OrientedDigraph.adjMat, D.antisymm u z hdom.1]
        rw [hA1, hA2]; linarith
    · push Not at hur; simp only [hur.2, ↓reduceIte, zero_add]
      calc ∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * αf z v
          ≤ ∑ v ∈ B, (D.adjMat u z - D.adjMat z u) * αf z v := Finset.sum_le_sum fun v _ => by
              by_cases hv : αf z v = 0
              · simp [hv]
              · have hv_pos : 0 < αf z v := lt_of_le_of_ne (hαf_nn z v) (Ne.symm hv)
                have hle : D.adjMat u v - D.adjMat v u ≤ D.adjMat u z - D.adjMat z u :=
                  (hαf_supp z hz v hv_pos).elim (fun h => by rw [h]) (fun h => by
                    have h1 : D.adjMat z u ≤ D.adjMat v u := by
                      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
                      by_cases hzu : D.adj z u = true
                      · rw [ite_eq_left hzu, ite_eq_left ((Finset.mem_filter.mp (h.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hzu⟩))).2)]
                      · rw [ite_eq_right hzu]; split_ifs <;> norm_num
                    have h2 : D.adjMat u v ≤ D.adjMat u z := by
                      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
                      by_cases huv : D.adj u v = true
                      · rw [ite_eq_left huv, ite_eq_left ((Finset.mem_filter.mp (h.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩))).2)]
                      · rw [ite_eq_right huv]; split_ifs <;> norm_num
                    linarith)
                exact mul_le_mul_of_nonneg_right hle (hαf_nn z v)
        _ = (D.adjMat u z - D.adjMat z u) * ∑ v ∈ B, αf z v := (Finset.mul_sum _ _ _).symm
        _ = D.adjMat u z - D.adjMat z u := by rw [hαf_sum z hz, mul_one]
  let mv : Fin n → ℝ := fun u => ∑ z ∈ S, w z * αf z u
  have hmv_nn : ∀ u, 0 ≤ mv u := fun u => Finset.sum_nonneg fun z _ => mul_nonneg (hw_nn z) (hαf_nn z u)
  have hsum_ineq : 0 ≤ ∑ u ∈ B, mv u *
      ((∑ z ∈ S, (D.adjMat u z - D.adjMat z u) * w z) + f u -
        ∑ z ∈ S, (if dom u z then w z else 0)) := by
    have h1 : ∀ u ∈ B, ∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * mv v ≤
        (∑ z ∈ S, (D.adjMat u z - D.adjMat z u) * w z) - ∑ z ∈ S, (if dom u z then w z else 0) :=
      fun u huB => by
        calc ∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * mv v
            = ∑ z ∈ S, w z * (∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * αf z v) := by
                simp_rw [mv, Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => ?_
                exact Finset.sum_congr rfl fun v _ => by ring
          _ ≤ ∑ z ∈ S, w z * ((D.adjMat u z - D.adjMat z u) - if dom u z then 1 else 0) :=
                Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (by linarith [hkey z hz u huB]) (hw_nn z)
          _ = (∑ z ∈ S, (D.adjMat u z - D.adjMat z u) * w z) - ∑ z ∈ S, (if dom u z then w z else 0) := by
                simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
                refine congrArg₂ (· - ·)
                  (congrArg₂ (· - ·)
                    (Finset.sum_congr rfl fun z _ => by ring)
                    (Finset.sum_congr rfl fun z _ => by ring))
                  (Finset.sum_congr rfl fun z _ => by split_ifs <;> ring)
    have hskew : ∑ u ∈ B, mv u * (∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * mv v) = 0 := by
      have hswap : ∑ u ∈ B, ∑ v ∈ B, mv u * D.adjMat v u * mv v =
          ∑ u ∈ B, ∑ v ∈ B, mv u * D.adjMat u v * mv v := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      calc _ = (∑ u ∈ B, ∑ v ∈ B, mv u * D.adjMat u v * mv v) -
               (∑ u ∈ B, ∑ v ∈ B, mv u * D.adjMat v u * mv v) := by
              simp_rw [Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
              exact congrArg₂ (· - ·)
                (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring)
                (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring)
        _ = 0 := by linarith [hswap]
    have hmf : ∑ z ∈ S, w z * f z ≤ ∑ u ∈ B, mv u * f u := by
      calc ∑ z ∈ S, w z * f z
          = ∑ z ∈ S, w z * (∑ u ∈ B, αf z u) * f z := Finset.sum_congr rfl fun z hz => by rw [hαf_sum z hz, mul_one]
        _ ≤ ∑ z ∈ S, ∑ u ∈ B, w z * αf z u * f u := Finset.sum_le_sum fun z hz => by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_le_sum fun u huB => ?_
              by_cases hu0 : αf z u = 0
              · simp [hu0]
              · have hu_pos : 0 < αf z u := lt_of_le_of_ne (hαf_nn z u) (Ne.symm hu0)
                have hf_le : f z ≤ f u := (hαf_supp z hz u hu_pos).elim (fun h => h ▸ le_rfl)
                  (fun h => hf_iso u z (Finset.mem_filter.mp huB).1 hz h)
                exact mul_le_mul_of_nonneg_left hf_le (mul_nonneg (hw_nn z) (hαf_nn z u))
        _ = ∑ u ∈ B, mv u * f u := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
    calc 0 ≤ ∑ u ∈ B, mv u * f u := le_trans hf_sum hmf
      _ = ∑ u ∈ B, mv u * (∑ v ∈ B, (D.adjMat u v - D.adjMat v u) * mv v) + ∑ u ∈ B, mv u * f u := by rw [hskew, zero_add]
      _ ≤ ∑ u ∈ B, mv u * ((∑ z ∈ S, (D.adjMat u z - D.adjMat z u) * w z) + f u -
            ∑ z ∈ S, (if dom u z then w z else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u huB => ?_
          have := mul_le_mul_of_nonneg_left (h1 u huB) (hmv_nn u)
          linarith
  have hmv_pos_ex : ∃ u0 ∈ B, 0 < mv u0 := by
    obtain ⟨z0, hz0S, hz0p⟩ := hw_ne
    have hsum_pos : 0 < ∑ u ∈ B, mv u := by
      calc 0 < w z0 := hz0p
        _ = w z0 * ∑ u ∈ B, αf z0 u := by rw [hαf_sum z0 hz0S, mul_one]
        _ = ∑ u ∈ B, w z0 * αf z0 u := Finset.mul_sum _ _ _
        _ ≤ ∑ u ∈ B, mv u := Finset.sum_le_sum fun u _ =>
              Finset.single_le_sum (fun z _ => mul_nonneg (hw_nn z) (hαf_nn z u)) hz0S
    by_contra hno; push Not at hno
    linarith [Finset.sum_eq_zero fun u hu => le_antisymm (hno u hu) (hmv_nn u)]
  by_contra hall; push Not at hall
  obtain ⟨u0, hu0B, hu0p⟩ := hmv_pos_ex
  have hlt : ∑ u ∈ B, mv u *
      ((∑ z ∈ S, (D.adjMat u z - D.adjMat z u) * w z) + f u -
        ∑ z ∈ S, (if dom u z then w z else 0)) < 0 :=
    Finset.sum_neg' (fun u huB => mul_nonpos_of_nonneg_of_nonpos (hmv_nn u)
        (le_of_lt (by linarith [hall u (Finset.mem_filter.mp huB).1 (fun j hj h1 h2 => (Finset.mem_filter.mp huB).2 j hj ⟨h1, h2⟩)])))
      ⟨u0, hu0B, mul_neg_of_pos_of_neg hu0p
        (by linarith [hall u0 (Finset.mem_filter.mp hu0B).1 (fun j hj h1 h2 => (Finset.mem_filter.mp hu0B).2 j hj ⟨h1, h2⟩)])⟩
  linarith

open scoped Classical in
/-- **`Astra v11 Thm A` (Weighted Domination-Poset Peeling with External Score):**
    For every `D : OrientedDigraph n`, every `w ≥ 0`, and every real constant `a`,
    `∑_{i ≻ j} w_i w_j ≤ ∑_i w_i |d_i - l_i - a|` where `i ≻ j` iff `i → j ∧ IsDoubleDomArc D i j`. -/
theorem weighted_peeling_dom_poset {n : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (a : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n,
        (if D.adj i j = true ∧ IsDoubleDomArc D i j then w i * w j else 0) ≤
      ∑ i : Fin n, w i * |(∑ j ∈ D.outNbrs i, w j) - (∑ j ∈ D.inNbrs i, w j) - a| := by
  classical
  let dom : Fin n → Fin n → Prop := fun i j => D.adj i j = true ∧ IsDoubleDomArc D i j
  have hdom_mono : ∀ i j z, dom i j →
      D.adjMat j z - D.adjMat z j ≤ D.adjMat i z - D.adjMat z i := fun i j z hij => by
    have h1 : D.adjMat j z ≤ D.adjMat i z := by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases h : D.adj j z = true
      · rw [ite_eq_left h, ite_eq_left ((Finset.mem_filter.mp (hij.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩))).2)]
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    have h2 : D.adjMat z i ≤ D.adjMat z j := by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases h : D.adj z i = true
      · rw [ite_eq_left h, ite_eq_left ((Finset.mem_filter.mp (hij.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩))).2)]
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    linarith
  have hpeel : ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∀ (f : Fin n → ℝ), (∀ i j, i ∈ S → j ∈ S → dom i j → f j ≤ f i) →
      ∑ i ∈ S, ∑ j ∈ S, (if dom i j then w i * w j else 0) ≤
        ∑ i ∈ S, w i * |(∑ j ∈ S, (D.adjMat i j - D.adjMat j i) * w j) + f i| := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro S hSc f hf_iso
      by_cases hw_ex : ∃ z ∈ S, 0 < w z
      · by_cases hpos_f : 0 ≤ ∑ i ∈ S, w i * f i
        · obtain ⟨u, huS, hmax, hpay⟩ := dom_peel_step D w hw_nn S hw_ex f hf_iso hpos_f
          let S' := S.erase u
          let f' : Fin n → ℝ := fun i => f i + (D.adjMat i u - D.adjMat u i) * w u
          have hih := ih S'.card (by
              have hc : S'.card = S.card - 1 := Finset.card_erase_of_mem huS
              have hp : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
              omega) S' rfl f'
            (fun i j hi hj hij => by
              have h1 := hf_iso i j (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hij
              have h2 := hdom_mono i j u hij
              dsimp only [f']; nlinarith [hw_nn u])
          have hsplitL : ∑ i ∈ S, ∑ j ∈ S, (if dom i j then w i * w j else 0) =
              w u * (∑ j ∈ S, if dom u j then w j else 0) +
              ∑ i ∈ S', ∑ j ∈ S', (if dom i j then w i * w j else 0) := by
            rw [← Finset.add_sum_erase S _ huS]; congr 1
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            · refine Finset.sum_congr rfl fun i hi => ?_
              rw [← Finset.add_sum_erase S _ huS, ite_eq_right (hmax i (Finset.mem_of_mem_erase hi)), zero_add]
          have hsplitR : ∑ i ∈ S, w i * |(∑ j ∈ S, (D.adjMat i j - D.adjMat j i) * w j) + f i| =
              w u * |(∑ j ∈ S, (D.adjMat u j - D.adjMat j u) * w j) + f u| +
              ∑ i ∈ S', w i * |(∑ j ∈ S', (D.adjMat i j - D.adjMat j i) * w j) + f' i| := by
            rw [← Finset.add_sum_erase S _ huS]; congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; congr 1; rw [← Finset.add_sum_erase S _ huS]; dsimp [f']; ring
          rw [hsplitL, hsplitR]
          have hpay_abs := mul_le_mul_of_nonneg_left (le_trans hpay (le_abs_self _)) (hw_nn u)
          linarith [hih, hpay_abs]
        · push Not at hpos_f
          let Drev : OrientedDigraph n :=
            { adj := fun x y => D.adj y x, irrefl := D.irrefl, antisymm := fun x y h => D.antisymm y x h }
          have hrev_dom : ∀ i j, (Drev.adj i j = true ∧ IsDoubleDomArc Drev i j) ↔ dom j i :=
            fun i j => by
              simp only [Drev, dom, IsDoubleDomArc, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
                Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
          have hrev_iso : ∀ i j, i ∈ S → j ∈ S → (Drev.adj i j = true ∧ IsDoubleDomArc Drev i j) → -f j ≤ -f i :=
            fun i j hi hj hij => by linarith [hf_iso j i hj hi ((hrev_dom i j).mp hij)]
          have hneg_sum : 0 ≤ ∑ i ∈ S, w i * (-f i) := by
            simp_rw [mul_neg, Finset.sum_neg_distrib]; linarith
          obtain ⟨u, huS, hmin_u, hpay⟩ := dom_peel_step Drev w hw_nn S hw_ex (fun i => -f i) hrev_iso hneg_sum
          let S' := S.erase u
          let f' : Fin n → ℝ := fun i => f i + (D.adjMat i u - D.adjMat u i) * w u
          have hih := ih S'.card (by
              have hc : S'.card = S.card - 1 := Finset.card_erase_of_mem huS
              have hp : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
              omega) S' rfl f'
            (fun i j hi hj hij => by
              have h1 := hf_iso i j (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) hij
              have h2 := hdom_mono i j u hij
              dsimp only [f']; nlinarith [hw_nn u])
          have hsplitL : ∑ i ∈ S, ∑ j ∈ S, (if dom i j then w i * w j else 0) =
              w u * (∑ j ∈ S, if Drev.adj u j = true ∧ IsDoubleDomArc Drev u j then w j else 0) +
              ∑ i ∈ S', ∑ j ∈ S', (if dom i j then w i * w j else 0) := by
            have hcol : ∀ j ∈ S, ¬dom u j := fun j hj => by
              have := hmin_u j hj; rwa [hrev_dom] at this
            rw [← Finset.add_sum_erase S _ huS]
            have hrow0 : ∑ j ∈ S, (if dom u j then w u * w j else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [hcol j hj]
            rw [hrow0, zero_add]
            have hsep : ∑ i ∈ S', ∑ j ∈ S, (if dom i j then w i * w j else 0) =
                ∑ i ∈ S', (if dom i u then w i * w u else 0) +
                ∑ i ∈ S', ∑ j ∈ S', (if dom i j then w i * w j else 0) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase S _ huS).symm
            rw [hsep]; congr 1
            have hcol_eq : ∑ i ∈ S', (if dom i u then w i * w u else 0) =
                w u * ∑ j ∈ S, if Drev.adj u j = true ∧ IsDoubleDomArc Drev u j then w j else 0 := by
              rw [← Finset.add_sum_erase S _ huS]
              have hd0 : ¬(Drev.adj u u = true ∧ IsDoubleDomArc Drev u u) := fun h => by
                have h1 := h.1; rw [Drev.irrefl] at h1; cases h1
              simp only [hd0, ↓reduceIte, zero_add, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hdi : dom i u
              · rw [ite_eq_left hdi, ite_eq_left ((hrev_dom u i).mpr hdi)]; ring
              · rw [ite_eq_right hdi, ite_eq_right (fun h => hdi ((hrev_dom u i).mp h))]; ring
            exact hcol_eq
          have hsplitR : ∑ i ∈ S, w i * |(∑ j ∈ S, (D.adjMat i j - D.adjMat j i) * w j) + f i| =
              w u * |(∑ j ∈ S, (D.adjMat u j - D.adjMat j u) * w j) + f u| +
              ∑ i ∈ S', w i * |(∑ j ∈ S', (D.adjMat i j - D.adjMat j i) * w j) + f' i| := by
            rw [← Finset.add_sum_erase S _ huS]; congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; congr 1; rw [← Finset.add_sum_erase S _ huS]; dsimp [f']; ring
          rw [hsplitL, hsplitR]
          have hrev_U : ∑ j ∈ S, (Drev.adjMat u j - Drev.adjMat j u) * w j =
              -∑ j ∈ S, (D.adjMat u j - D.adjMat j u) * w j := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ => by
              change (D.adjMat j u - D.adjMat u j) * w j = _; ring
          rw [hrev_U] at hpay
          have hpay_abs : w u * (∑ j ∈ S, if Drev.adj u j = true ∧ IsDoubleDomArc Drev u j then w j else 0) ≤
              w u * |(∑ j ∈ S, (D.adjMat u j - D.adjMat j u) * w j) + f u| :=
            mul_le_mul_of_nonneg_left (le_trans hpay (by rw [← abs_neg]; exact (by linarith : _ ≤ -((∑ j ∈ S, (D.adjMat u j - D.adjMat j u) * w j) + f u)).trans (le_abs_self _))) (hw_nn u)
          linarith
      · push Not at hw_ex
        have h0 : ∑ i ∈ S, ∑ j ∈ S, (if dom i j then w i * w j else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
            simp [le_antisymm (hw_ex i hi) (hw_nn i)]
        rw [h0]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (abs_nonneg _)
  have hmain := hpeel n Finset.univ (by simp) (fun _ => -a) (fun _ _ _ _ _ => le_rfl)
  refine hmain.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  congr 1; congr 1
  rw [← D.adjMat_mulVec_eq_sum_outNbrs w i, ← D.adjMat_transpose_mulVec_eq_sum_inNbrs w i]
  rw [← Finset.sum_sub_distrib]
  have : ∑ j, (D.adjMat i j * w j - D.adjMat j i * w j) =
      ∑ j, (D.adjMat i j - D.adjMat j i) * w j := Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- **`Astra v11 Thm A` (Weighted `M-EQC2` on the entire class `C_DD`!):** -/
theorem weighted_meqc2_cdd {n : ℕ} (D : OrientedDigraph n) (hcdd : IsDoubleDomClass D)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    2 * ∑ v : Fin n, w v * min (∑ j ∈ D.outNbrs v, w j) (∑ j ∈ D.inNbrs v, w j) ≤
      ∑ i : Fin n, ∑ j : Fin n, w i * D.twoBallMat i j * w j := by
  let P : Fin n → Fin n → Prop := fun i j =>
    D.adj i j = true ∧ ¬∃ z : Fin n, D.adj j z = true ∧ D.adj z i = true
  have hP_le : ∑ i, ∑ j, (if P i j then w i * w j else 0) ≤
      ∑ i, w i * |(∑ j ∈ D.outNbrs i, w j) - (∑ j ∈ D.inNbrs i, w j)| := by
    classical
    calc _ ≤ ∑ i, ∑ j, (if D.adj i j = true ∧ IsDoubleDomArc D i j then w i * w j else 0) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                by_cases hp : P i j
                · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, hcdd i j hp⟩]
                · rw [ite_eq_right hp]; split_ifs <;> [exact mul_nonneg (hw_nn i) (hw_nn j); norm_num]
      _ ≤ _ := by simpa using weighted_peeling_dom_poset D w hw_nn 0
  -- Exact identity: `wᵀ H_2 w - 2 ∑ w_i min(d_i, l_i) = ∑ w_i |d_i - l_i| - wᵀ P w + wᵀ N_2 w`!
  have hE_eq : ∀ i j : Fin n,
      (1 / 2 : ℝ) * (D.twoBallMat i j + D.twoBallMat j i) - (D.adjMat i j + D.adjMat j i) =
        (1 / 2 : ℝ) * (D.twoStepGapMat i j + D.twoStepGapMat j i) -
          (1 / 2 : ℝ) * ((if P i j then (1 : ℝ) else 0) + (if P j i then (1 : ℝ) else 0)) := by
    intro i j
    have hsplit : ∀ a b : Fin n, D.twoBallMat a b =
        D.adjMat a b + (D.adjMat b a - (if P b a then (1 : ℝ) else 0)) + D.twoStepGapMat a b := by
      intro a b
      simp only [OrientedDigraph.twoBallMat, OrientedDigraph.adjMat, OrientedDigraph.twoStepGapMat,
        Matrix.of_apply, P, OrientedDigraph.twoStepGap, OrientedDigraph.isGap_eq_true_iff,
        Bool.and_eq_true, D.hasWalkBool_eq_true_iff]
      by_cases hab : D.adj a b = true
      · have hba : D.adj b a = false := D.antisymm a b hab
        have hcb : D.cumBall 2 a b = true := (D.cumBall_two_eq_true_iff a b).mpr (Or.inl hab)
        simp [hab, hba, hcb]
      · have habf : D.adj a b = false := Bool.eq_false_iff.mpr hab
        by_cases hba : D.adj b a = true
        · by_cases htri : ∃ z, D.adj a z = true ∧ D.adj z b = true
          · obtain ⟨z, haz, hzb⟩ := htri
            have hcb : D.cumBall 2 a b = true :=
              (D.cumBall_two_eq_true_iff a b).mpr (Or.inr ⟨z, haz, b, hzb, rfl⟩)
            have hex : ∃ z, D.adj a z = true ∧ D.adj z b = true := ⟨z, haz, hzb⟩
            simp [habf, hba, hcb, hex]
          · have hcb : ¬(D.cumBall 2 a b = true) := by
              rw [D.cumBall_two_eq_true_iff]; rintro (h1 | ⟨z, haz, w, hzw, hwb⟩)
              · rw [habf] at h1; cases h1
              · change w = b at hwb; subst w; exact htri ⟨z, haz, hzw⟩
            simp [habf, hba, hcb, htri]
        · have hbaf : D.adj b a = false := Bool.eq_false_iff.mpr hba
          by_cases hw2 : D.hasWalk 2 a b
          · have hne : a ≠ b := fun heq => by
              subst heq; exact D.not_hasDirectedCycleLe_two ⟨2, by omega, by omega, a, hw2⟩
            have hcb : D.cumBall 2 a b = true := (D.cumBall_two_eq_true_iff a b).mpr (Or.inr hw2)
            have hwb : D.hasWalkBool 2 a b = true := (D.hasWalkBool_eq_true_iff 2 a b).mpr hw2
            simp [habf, hbaf, hcb, hne, hwb]
          · have hcb : ¬(D.cumBall 2 a b = true) := by
              rw [D.cumBall_two_eq_true_iff]; simp [habf, hw2]
            have hwb : D.hasWalkBool 2 a b = false := Bool.eq_false_iff.mpr fun h =>
              hw2 ((D.hasWalkBool_eq_true_iff 2 a b).mp h)
            simp [habf, hbaf, hcb, hwb]
    rw [hsplit i j, hsplit j i]; ring
  have hdiff : (∑ i, ∑ j, w i * D.twoBallMat i j * w j) -
      2 * (∑ i, w i * min (∑ j ∈ D.outNbrs i, w j) (∑ j ∈ D.inNbrs i, w j)) =
      (∑ i, w i * |(∑ j ∈ D.outNbrs i, w j) - (∑ j ∈ D.inNbrs i, w j)|) -
      (∑ i, ∑ j, if P i j then w i * w j else 0) +
      (∑ i, ∑ j, w i * D.twoStepGapMat i j * w j) := by
    have hmin_id : ∀ a b : ℝ, 2 * min a b = a + b - |a - b| := fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    have h1 : 2 * ∑ i, w i * min (∑ j ∈ D.outNbrs i, w j) (∑ j ∈ D.inNbrs i, w j) =
        (∑ i, ∑ j, w i * (D.adjMat i j + D.adjMat j i) * w j) -
        ∑ i, w i * |(∑ j ∈ D.outNbrs i, w j) - (∑ j ∈ D.inNbrs i, w j)| := by
      have hterm : ∀ i, 2 * (w i * min (∑ j ∈ D.outNbrs i, w j) (∑ j ∈ D.inNbrs i, w j)) =
          w i * ((∑ j ∈ D.outNbrs i, w j) + (∑ j ∈ D.inNbrs i, w j)) -
          w i * |(∑ j ∈ D.outNbrs i, w j) - (∑ j ∈ D.inNbrs i, w j)| := fun i => by
        linear_combination w i * hmin_id (∑ j ∈ D.outNbrs i, w j) (∑ j ∈ D.inNbrs i, w j)
      rw [Finset.mul_sum]; simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← D.adjMat_mulVec_eq_sum_outNbrs w i, ← D.adjMat_transpose_mulVec_eq_sum_inNbrs w i,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hswH : ∑ i, ∑ j, w i * D.twoBallMat j i * w j = ∑ i, ∑ j, w i * D.twoBallMat i j * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hswN : ∑ i, ∑ j, w i * D.twoStepGapMat j i * w j = ∑ i, ∑ j, w i * D.twoStepGapMat i j * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hswP : ∑ i, ∑ j, (if P j i then w i * w j else 0) = ∑ i, ∑ j, (if P i j then w i * w j else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        split_ifs <;> ring
    have hquad : ∑ i, ∑ j, w i * ((1 / 2 : ℝ) * (D.twoBallMat i j + D.twoBallMat j i) -
          (D.adjMat i j + D.adjMat j i)) * w j =
        (∑ i, ∑ j, w i * D.twoStepGapMat i j * w j) -
          ∑ i, ∑ j, (if P i j then w i * w j else 0) := by
      simp_rw [hE_eq]
      have hptL : ∀ i j, w i * ((1 / 2 : ℝ) * (D.twoStepGapMat i j + D.twoStepGapMat j i) -
            (1 / 2 : ℝ) * ((if P i j then (1 : ℝ) else 0) + (if P j i then (1 : ℝ) else 0))) * w j =
          (1 / 2 : ℝ) * (w i * D.twoStepGapMat i j * w j) +
          (1 / 2 : ℝ) * (w i * D.twoStepGapMat j i * w j) -
          (1 / 2 : ℝ) * (if P i j then w i * w j else 0) -
          (1 / 2 : ℝ) * (if P j i then w i * w j else 0) := fun i j => by split_ifs <;> ring
      simp_rw [hptL, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hswN, hswP]
    have hquadL : ∑ i, ∑ j, w i * ((1 / 2 : ℝ) * (D.twoBallMat i j + D.twoBallMat j i) -
          (D.adjMat i j + D.adjMat j i)) * w j =
        (∑ i, ∑ j, w i * D.twoBallMat i j * w j) -
          ∑ i, ∑ j, w i * (D.adjMat i j + D.adjMat j i) * w j := by
      have hpt : ∀ i j, w i * ((1 / 2 : ℝ) * (D.twoBallMat i j + D.twoBallMat j i) -
            (D.adjMat i j + D.adjMat j i)) * w j =
          (1 / 2 : ℝ) * (w i * D.twoBallMat i j * w j) +
          (1 / 2 : ℝ) * (w i * D.twoBallMat j i * w j) -
          w i * (D.adjMat i j + D.adjMat j i) * w j := fun _ _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hswH]
    linarith [h1, hquad, hquadL]
  have hN_nn : 0 ≤ ∑ i, ∑ j, w i * D.twoStepGapMat i j * w j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw_nn i) (by simp only [OrientedDigraph.twoStepGapMat, Matrix.of_apply]; split_ifs <;> norm_num)) (hw_nn j)
  linarith [hdiff, hP_le, hN_nn]

/-- **`Astra v11 Thm A` (Weighted `M-EQC2` on ALL Tournaments!):** -/
theorem weighted_meqc2_all_tournaments {n : ℕ} (D : OrientedDigraph n)
    (htourn : ∀ i j : Fin n, i ≠ j → D.adj i j = true ∨ D.adj j i = true)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    2 * ∑ v : Fin n, w v * min (∑ j ∈ D.outNbrs v, w j) (∑ j ∈ D.inNbrs v, w j) ≤
      ∑ i : Fin n, ∑ j : Fin n, w i * D.twoBallMat i j * w j := by
  refine weighted_meqc2_cdd D (fun i k ⟨hik, hno3⟩ => ?_) w hw_nn
  constructor
  · intro z hz
    have hkz : D.adj k z = true := (Finset.mem_filter.mp hz).2
    have hiz_ne : i ≠ z := fun heq => by subst heq; rw [D.antisymm i k hik] at hkz; cases hkz
    rcases htourn i z hiz_ne with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩
    · exact False.elim (hno3 ⟨z, hkz, h⟩)
  · intro z hz
    have hzi : D.adj z i = true := (Finset.mem_filter.mp hz).2
    have hzk_ne : z ≠ k := fun heq => by
      have ha := D.antisymm i k hik
      rw [← heq] at ha; rw [ha] at hzi; cases hzi
    rcases htourn z k hzk_ne with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩
    · exact False.elim (hno3 ⟨z, h, hzi⟩)

end DATG.Capstone
