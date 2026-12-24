/-
  LeanCH/DATG/ParabolicAndPKER.lean
  Stage `§5.18` (Cycle 1) Pure-`CH`-Closure Modular Leaf Module #2:
  - **Part 1 — `PKER(Q, c)` Unification (`G2-T1`) & Unconditional `PKER(c)` Closures (`C1-1`):**
    `PKER`, `WeightedPKER`, `eqc2_and_pker_implies_mC_nonpos`,
    `eqc2_and_pker_implies_literalCH3`, `eqc2_and_pker_implies_literalCH4`,
    `pker_tournaments`, `pker_dags`, `pker_dOutRegular_qfree_d`,
    `pker_3OutRegular_qfree3_ch3`, `pker_2OutRegular_qfree2_ch4`, `pker_maxDegOut2`.
  - **Part 2 — Parabolic Energy-Cut Envelope `PE` (`G2-T3`) & Height-3 DAG Closure (`C2-1`):**
    `ParabolicEnvelopeHolds`, `cut_minimization_identity` (`G3-6A`),
    `parabolicEnvelope_pointwise_iff_clipping`, `parabolicEnvelope_iff_twoLevel_clipping`,
    `parabolicEnvelope_implies_mC_nonpos`, `parabolicEnvelope_qfree3_implies_literalCH3`,
    `parabolicEnvelope_qfree4_implies_literalCH4`, `parabolicEnvelope_all_weighted_posets`,
    `parabolicEnvelope_all_weighted_height3_dags`.
  - **Part 3 — Gate 3 All-`k` `δ⁺ ≥ 2` Pointwise Ball Growth (`G3-1`):**
    `deltaOutGe2_pointwise_kBall_ge_two_k`, `deltaInGe2_pointwise_kInBall_ge_two_k`,
    `deltaOutGe2_ch_allK`, `maxDegOut2_unweighted_pbK_oaiK_gBar2k`, `twoInRegular_weighted_oaiK`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.ClosureReductions
import LeanCH.DATG.AllQComplementaryGames
import LeanCH.DATG.AllQPowerBall

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.18B. `PKER(c)` Unification, Parabolic Energy-Cut Envelope `PE`,
            Cut-Minimization (`G3-6A`), & All-`k` `δ⁺ ≥ 2` Ball Growth (`G3-1`)
    ========================================================================== -/

/-! ### Part 0 — Tiny Local Helper: Digraph Reversal (Keeps Leaf Independence) -/

private def revD {n : ℕ} (D : OrientedDigraph n) : OrientedDigraph n where
  adj u v := D.adj v u
  irrefl u := D.irrefl u
  antisymm u v h := D.antisymm v u h

private lemma revD_hasWalk_iff {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (u v : Fin n), (revD D).hasWalk t u v ↔ D.hasWalk t v u := by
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

private lemma revD_not_hasDirectedCycleLe {n q : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe q) : ¬(revD D).hasDirectedCycleLe q :=
  fun ⟨t, h1, h2, v, hw⟩ => hfree ⟨t, h1, h2, v, (revD_hasWalk_iff D t v v).mp hw⟩

private lemma revD_symCoreMat {n : ℕ} (D : OrientedDigraph n) :
    (revD D).symCoreMat = D.symCoreMat := by
  ext i j
  have hcb : ∀ a b, (revD D).cumBall 2 a b = D.cumBall 2 b a := fun a b => by
    apply Bool.eq_iff_iff.mpr
    rw [(revD D).cumBall_eq_true_iff, D.cumBall_eq_true_iff]
    exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (revD_hasWalk_iff D t a b).mp hw⟩,
           fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, (revD_hasWalk_iff D t a b).mpr hw⟩⟩
  have hcb' : ∀ a b, ({ adj := fun u v => D.adj v u, irrefl := D.irrefl, antisymm := fun u v h => D.antisymm v u h } : OrientedDigraph n).cumBall 2 a b = D.cumBall 2 b a := hcb
  simp only [OrientedDigraph.symCoreMat, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul, revD, hcb']
  by_cases h1 : D.adj i j = true <;> by_cases h2 : D.adj j i = true <;>
    by_cases h3 : D.cumBall 2 i j = true <;> by_cases h4 : D.cumBall 2 j i = true <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] <;> ring

private lemma revD_adj_skew_mulVec {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) (i : Fin n) :
    (((revD D).adjMat - (revD D).adjMat.transpose).mulVec w) i =
      -((D.adjMat - D.adjMat.transpose).mulVec w) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
    OrientedDigraph.adjMat, Matrix.of_apply, revD, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : D.adj i j = true <;> by_cases h2 : D.adj j i = true <;>
    simp only [h1, h2, ↓reduceIte] <;> ring

/-! ### Part 1 — `PKER(Q, c)` Unification (`G2-T1`) & Unconditional Closures (`C1-1`) -/

/-- Unweighted Positive-Kernel Eulerian Rigidity `PKER(Q, c)`:
    every `QFree(Q)` oriented digraph satisfying `M(c) 1 = 0` is Eulerian. -/
def PKER (Q : ℕ) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (D : OrientedDigraph n), ¬D.hasDirectedCycleLe Q →
    (D.eLambdaMat c).mulVec (fun _ => 1) = 0 → D.IsEulerian

/-- Weighted Positive-Kernel Eulerian Rigidity:
    every `QFree(Q)` digraph with `w > 0` and `M(c) w = 0` satisfies `(A - Aᵀ) w = 0`. -/
def WeightedPKER (Q : ℕ) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (D : OrientedDigraph n), ¬D.hasDirectedCycleLe Q →
    ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (D.eLambdaMat c).mulVec w = 0 →
      ∀ i, ((D.adjMat - D.adjMat.transpose).mulVec w) i = 0

lemma weightedPKER_implies_pker {Q : ℕ} {c : ℝ} (hW : WeightedPKER Q c) : PKER Q c := by
  intro n D hfree hM i
  have h0 := hW n D hfree (fun _ => 1) (fun _ => zero_lt_one) hM i
  have hsub : ((D.adjMat - D.adjMat.transpose).mulVec (fun _ => 1)) i =
      ((D.outNbrs i).card : ℝ) - ((D.inNbrs i).card : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
      OrientedDigraph.adjMat, Matrix.of_apply, mul_one, Finset.sum_sub_distrib,
      OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hsub, sub_eq_zero] at h0
  exact_mod_cast h0

/-- Cyclic shift helper on `Fin h`. -/
private def pkerShift {h : ℕ} (t1 t2 : Fin h) : ℕ := (t2.val + h - t1.val) % h

private lemma pkerShift_self {h : ℕ} (t : Fin h) : pkerShift t t = 0 := by
  dsimp only [pkerShift]; rw [show t.val + h - t.val = h by have := t.isLt; omega, Nat.mod_self]

private lemma pkerShift_eq_zero_iff {h : ℕ} (t1 t2 : Fin h) : pkerShift t1 t2 = 0 ↔ t1 = t2 := by
  constructor
  · intro hz; apply Fin.ext; dsimp only [pkerShift] at hz
    have := t1.isLt; have := t2.isLt
    by_cases hle : t1.val ≤ t2.val
    · rw [show t2.val + h - t1.val = (t2.val - t1.val) + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hz; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
  · rintro rfl; exact pkerShift_self t1

private lemma pkerShift_add_mod {h : ℕ} (t1 t2 t3 : Fin h) :
    (pkerShift t1 t2 + pkerShift t2 t3) % h = pkerShift t1 t3 := by
  have h1 := t1.isLt; have h2 := t2.isLt; have h3 := t3.isLt
  have hh : 0 < h := by omega
  have hstep : ∀ a b : Fin h, (a.val + pkerShift a b) % h = b.val := fun a b => by
    dsimp only [pkerShift]; have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · rw [show b.val + h - a.val = (b.val - a.val) + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : b.val - a.val < h),
        show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
    · rw [Nat.mod_eq_of_lt (by omega : b.val + h - a.val < h),
        show a.val + (b.val + h - a.val) = b.val + h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb]
  have hsum : (t1.val + (pkerShift t1 t2 + pkerShift t2 t3)) % h = t3.val := by
    calc (t1.val + (pkerShift t1 t2 + pkerShift t2 t3)) % h
        = ((t1.val + pkerShift t1 t2) + pkerShift t2 t3) % h := by rw [← add_assoc]
      _ = ((t1.val + pkerShift t1 t2) % h + pkerShift t2 t3) % h := (Nat.mod_add_mod _ _ _).symm
      _ = (t2.val + pkerShift t2 t3) % h := by rw [hstep t1 t2]
      _ = t3.val := hstep t2 t3
  set s := (pkerShift t1 t2 + pkerShift t2 t3) % h
  have hs : s < h := Nat.mod_lt _ hh
  have hm : (t1.val + s) % h = t3.val := by
    calc (t1.val + s) % h = (t1.val + (pkerShift t1 t2 + pkerShift t2 t3)) % h := by
            dsimp only [s]; rw [Nat.add_mod_mod]
      _ = t3.val := hsum
  dsimp only [pkerShift]; rw [← hm]
  by_cases hlt : t1.val + s < h
  · rw [Nat.mod_eq_of_lt hlt, show t1.val + s + h - t1.val = s + h by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · rw [show t1.val + s = (t1.val + s - h) + h by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : t1.val + s - h < h),
      show t1.val + s - h + h - t1.val = s by omega, Nat.mod_eq_of_lt hs]

private lemma pkerShift_add_val {h : ℕ} (hh : 0 < h) (t1 : Fin h) (s : ℕ) (hs : s < h) :
    pkerShift t1 ⟨(t1.val + s) % h, Nat.mod_lt _ hh⟩ = s := by
  dsimp only [pkerShift]; have ht1 := t1.isLt
  by_cases hlt : t1.val + s < h
  · rw [Nat.mod_eq_of_lt hlt, show t1.val + s + h - t1.val = s + h by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · rw [show t1.val + s = (t1.val + s - h) + h by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : t1.val + s - h < h),
      show t1.val + s - h + h - t1.val = s by omega, Nat.mod_eq_of_lt hs]

private lemma pkerShift_sub_val {h : ℕ} (hh : 0 < h) (t2 : Fin h) (s : ℕ) (hs : s < h) :
    pkerShift ⟨(t2.val + h - s) % h, Nat.mod_lt _ hh⟩ t2 = s := by
  dsimp only [pkerShift]; have ht2 := t2.isLt
  by_cases hle : s ≤ t2.val
  · rw [show t2.val + h - s = (t2.val - s) + h by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : t2.val - s < h),
      show t2.val + h - (t2.val - s) = s + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · rw [Nat.mod_eq_of_lt (by omega : t2.val + h - s < h),
      show t2.val + h - (t2.val + h - s) = s by omega, Nat.mod_eq_of_lt hs]

private lemma pkerShift_out_card {h bound : ℕ} (hh : 0 < h) (hb : bound < h) (t1 : Fin h) :
    (Finset.univ.filter fun t2 : Fin h => 1 ≤ pkerShift t1 t2 ∧ pkerShift t1 t2 ≤ bound).card =
      bound := by
  have hinj : ∀ a b : Fin h, pkerShift t1 a = pkerShift t1 b → a = b := fun a b hab => by
    have hstep : ∀ x : Fin h, (t1.val + pkerShift t1 x) % h = x.val := fun x => by
      dsimp only [pkerShift]; have ht1 := t1.isLt; have hx := x.isLt
      by_cases hle : t1.val ≤ x.val
      · rw [show x.val + h - t1.val = (x.val - t1.val) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x.val - t1.val < h),
          show t1.val + (x.val - t1.val) = x.val by omega, Nat.mod_eq_of_lt hx]
      · rw [Nat.mod_eq_of_lt (by omega : x.val + h - t1.val < h),
          show t1.val + (x.val + h - t1.val) = x.val + h by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    exact Fin.ext (by rw [← hstep a, hab, hstep b])
  exact (Finset.card_bij (fun t2 _ => pkerShift t1 t2 - 1)
    (fun t2 ht2 => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht2).2; omega))
    (fun a ha b hb' heq => hinj a b (by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb').2; omega))
    (fun s hs => by
      have hs' := Finset.mem_range.mp hs
      refine ⟨⟨(t1.val + (s + 1)) % h, Nat.mod_lt _ hh⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [pkerShift_add_val hh t1 (s + 1) (by omega)]; omega⟩,
        by rw [pkerShift_add_val hh t1 (s + 1) (by omega)]; omega⟩)).trans (Finset.card_range bound)

private lemma pkerShift_in_card {h bound : ℕ} (hh : 0 < h) (hb : bound < h) (t2 : Fin h) :
    (Finset.univ.filter fun t1 : Fin h => 1 ≤ pkerShift t1 t2 ∧ pkerShift t1 t2 ≤ bound).card =
      bound := by
  have hinj : ∀ a b : Fin h, pkerShift a t2 = pkerShift b t2 → a = b := fun a b hab => by
    have hstep : ∀ x : Fin h, (t2.val + h - pkerShift x t2) % h = x.val := fun x => by
      dsimp only [pkerShift]; have ht2 := t2.isLt; have hx := x.isLt
      by_cases hle : x.val ≤ t2.val
      · rw [show t2.val + h - x.val = (t2.val - x.val) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : t2.val - x.val < h),
          show t2.val + h - (t2.val - x.val) = x.val + h by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · rw [Nat.mod_eq_of_lt (by omega : t2.val + h - x.val < h),
          show t2.val + h - (t2.val + h - x.val) = x.val by omega, Nat.mod_eq_of_lt hx]
    exact Fin.ext (by rw [← hstep a, hab, hstep b])
  exact (Finset.card_bij (fun t1 _ => pkerShift t1 t2 - 1)
    (fun t1 ht1 => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht1).2; omega))
    (fun a ha b hb' heq => hinj a b (by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb').2; omega))
    (fun s hs => by
      have hs' := Finset.mem_range.mp hs
      refine ⟨⟨(t2.val + h - (s + 1)) % h, Nat.mod_lt _ hh⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [pkerShift_sub_val hh t2 (s + 1) (by omega)]; omega⟩,
        by rw [pkerShift_sub_val hh t2 (s + 1) (by omega)]; omega⟩)).trans (Finset.card_range bound)

/-- **Theorem `G2-T1(1A)` (3-Line Unification of Gate 1 `EQC(2)` & Gate 2 `CH(3)`/`CH(4)`):**
    For every `Q ≥ 2` and rational `c ≥ 1`, `UnweightedEulerianEQC2 Q + PKER Q c` implies
    universal `v(M(c)) ≤ 0` on `QFree(Q)` via the cyclic-layer matching-insertion lift! -/
theorem eqc2_and_pker_implies_mC_nonpos {Q : ℕ} (hQ : 2 ≤ Q) {cq : ℚ} (hcq : 1 ≤ cq)
    (hEQC : UnweightedEulerianEQC2 Q) (hPKER : PKER Q (cq : ℝ)) :
    ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe Q →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, ((D.eLambdaMat (cq : ℝ)).mulVec x) i ≤ 0 := by
  by_contra hnot; push Not at hnot
  have hcR : (1 : ℝ) ≤ (cq : ℝ) := by exact_mod_cast hcq
  obtain ⟨n, D, hn2, hfree, hsc, hM_unit, _, hT1_pos, _⟩ :=
    minimal_mC_ce_invertible_nonneg hcR hnot
  -- Clear denominators over `ℚ` to obtain integer multiplicities `mult i ≥ 2` and `k ≥ 1`.
  let Mq : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
    (cq + 1) * (if D.adj i j = true then 1 else 0) -
    (cq - 1) * (if D.adj j i = true then 1 else 0) -
    (1 / 2 : ℚ) * (if D.cumBall 2 i j = true then 1 else 0) -
    (1 / 2 : ℚ) * (if D.cumBall 2 j i = true then 1 else 0)
  have hcast_M : ∀ i j, ((Mq i j : ℚ) : ℝ) = D.eLambdaMat (cq : ℝ) i j := fun i j => by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
    simp only [Mq, Matrix.of_apply, OrientedDigraph.adjMat, OrientedDigraph.twoBallMat]
    push_cast; split_ifs <;> ring
  have hdet_cast : ((Mq.det : ℚ) : ℝ) = (D.eLambdaMat (cq : ℝ)).det := by
    have hmap : Mq.map (Rat.castHom ℝ) = D.eLambdaMat (cq : ℝ) := Matrix.ext hcast_M
    rw [← hmap]
    exact (RingHom.map_det (Rat.castHom ℝ) Mq)
  have hMq_unit : IsUnit Mq.det := isUnit_iff_ne_zero.mpr fun h0 => by
    have : (D.eLambdaMat (cq : ℝ)).det = 0 := by rw [← hdet_cast, h0]; simp
    exact hM_unit.ne_zero this
  let vq : Fin n → ℚ := Mq⁻¹.mulVec (fun _ => 1)
  have hvq_cast : ∀ i, ((vq i : ℚ) : ℝ) = ((D.eLambdaMat (cq : ℝ))⁻¹.mulVec (fun _ => 1)) i := by
    have hmul : (D.eLambdaMat (cq : ℝ)).mulVec (fun j => (vq j : ℝ)) = fun _ => 1 := by
      ext i
      have hq := congrFun (by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mq hMq_unit, Matrix.one_mulVec] :
        Mq.mulVec vq = fun _ => 1) i
      have hqR := congrArg (fun q : ℚ => (q : ℝ)) hq
      simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_one] at hqR ⊢
      simpa [hcast_M] using hqR
    have hinv := congrArg (D.eLambdaMat (cq : ℝ))⁻¹.mulVec hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mulVec] at hinv
    intro i; exact congrFun hinv i
  have hvq_pos : ∀ i, 0 < vq i := fun i => by
    have : (0 : ℝ) < ((vq i : ℚ) : ℝ) := by rw [hvq_cast i]; exact hT1_pos i
    exact_mod_cast this
  let Pden : ℕ := ∏ i : Fin n, (vq i).den
  have hPden_pos : 0 < Pden := Finset.prod_pos fun i _ => (vq i).pos
  let L : ℕ := 2 * Pden
  let mult : Fin n → ℕ := fun i => ((L : ℚ) * vq i).num.toNat
  have hmult_cast : ∀ i, (mult i : ℚ) = (L : ℚ) * vq i := fun i => by
    have hdvd : (vq i).den ∣ Pden := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := hdvd
    have hrat : (L : ℚ) * vq i = (((2 * q : ℕ) * (vq i).num : ℤ) : ℚ) := by
      have hden_ne : ((vq i).den : ℚ) ≠ 0 := by exact_mod_cast (vq i).pos.ne'
      have hvq_eq : vq i = ((vq i).num : ℚ) / ((vq i).den : ℚ) := (Rat.num_div_den (vq i)).symm
      conv_lhs => rw [hvq_eq]
      dsimp only [L]; rw [hq]; push_cast; field_simp [hden_ne]
    have hnum_eq : ((L : ℚ) * vq i).num = (2 * q : ℕ) * (vq i).num := by
      rw [hrat, Rat.num_intCast]
    have hden_eq : ((L : ℚ) * vq i).den = 1 := by rw [hrat, Rat.den_intCast]
    have hnn : 0 ≤ ((L : ℚ) * vq i).num := by
      have hpos : 0 < (L : ℚ) * vq i := mul_pos (by exact_mod_cast (show 0 < L by omega)) (hvq_pos i)
      exact le_of_lt (Rat.num_pos.mpr hpos)
    calc (mult i : ℚ) = ((((L : ℚ) * vq i).num.toNat : ℤ) : ℚ) := by push_cast; rfl
      _ = (((L : ℚ) * vq i).num : ℚ) := by rw [Int.toNat_of_nonneg hnn]
      _ = (L : ℚ) * vq i := by rw [← Rat.num_div_den ((L : ℚ) * vq i), hden_eq]; simp
  have hmult_ge2 : ∀ i, 2 ≤ mult i := fun i => by
    have hdvd : (vq i).den ∣ Pden := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
    have hnum_pos : 1 ≤ (vq i).num := Rat.num_pos.mpr (hvq_pos i)
    have hval : (mult i : ℚ) = ((2 * q : ℕ) : ℚ) * ((vq i).num : ℚ) := by
      have hdn : ((vq i).den : ℚ) * vq i = ((vq i).num : ℚ) := by
        have h := Rat.num_div_den (vq i)
        have hden_ne : ((vq i).den : ℚ) ≠ 0 := by exact_mod_cast (vq i).pos.ne'
        calc ((vq i).den : ℚ) * vq i
            = ((vq i).den : ℚ) * (((vq i).num : ℚ) / ((vq i).den : ℚ)) :=
                congrArg (((vq i).den : ℚ) * ·) h.symm
          _ = ((vq i).num : ℚ) := mul_div_cancel₀ _ hden_ne
      rw [hmult_cast i]; dsimp only [L]; rw [hq]; push_cast
      linear_combination (2 * (q : ℚ)) * hdn
    have : (2 : ℚ) ≤ (mult i : ℚ) := by
      rw [hval]
      have h1 : (2 : ℚ) ≤ (2 * q : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * q)
      have h2 : (1 : ℚ) ≤ ((vq i).num : ℚ) := by exact_mod_cast hnum_pos
      nlinarith
    exact_mod_cast this
  let k : ℕ := Pden
  have hk_pos : 1 ≤ k := hPden_pos
  have hM_mult : ∀ i, (D.eLambdaMat (cq : ℝ)).mulVec (fun j => (mult j : ℝ)) i = 2 * (k : ℝ) := by
    intro i
    have hq : (Mq.mulVec (fun j => (mult j : ℚ))) i = 2 * (k : ℚ) := by
      have hm_eq : (fun j => (mult j : ℚ)) = (L : ℚ) • vq := funext fun j => hmult_cast j
      rw [hm_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h1 : (Mq.mulVec vq) i = 1 := by
        have hmv : Mq.mulVec vq = fun _ => 1 := by
          dsimp only [vq]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mq hMq_unit, Matrix.one_mulVec]
        exact congrFun hmv i
      rw [h1, mul_one]; dsimp only [L, k]; push_cast; ring
    have hR := congrArg (fun q : ℚ => (q : ℝ)) hq
    simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_ofNat] at hR ⊢
    simpa [hcast_M] using hR
  -- Form `B = indepBlowup D mult` on `N ≥ 4` vertices with `M(cq)_B 1 = 2 k 1`.
  have hmult_pos : ∀ i, 0 < mult i := fun i => by have := hmult_ge2 i; omega
  let N : ℕ := ∑ i : Fin n, mult i
  have hN_ge4 : 4 ≤ N := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    calc 4 ≤ mult i0 + mult i1 := by linarith [hmult_ge2 i0, hmult_ge2 i1]
      _ = ∑ i ∈ ({i0, i1} : Finset (Fin n)), mult i := (Finset.sum_pair hne01).symm
      _ ≤ N := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  let B : OrientedDigraph N := indepBlowup D mult
  let eB : Fin N ≃ Σ i : Fin n, Fin (mult i) :=
    (Fintype.equivFinOfCardEq (by simp [N, Fintype.card_sigma, Fintype.card_fin])).symm
  have hB_free : ¬B.hasDirectedCycleLe Q := indepBlowup_not_hasDirectedCycleLe D mult hfree
  have hB_row : ∀ u : Fin N, (B.eLambdaMat (cq : ℝ)).mulVec (fun _ => 1) u = 2 * (k : ℝ) := fun u => by
    have hsum_B : ∀ g : Fin n → ℝ, ∑ v : Fin N, g (eB v).1 = ∑ j : Fin n, (mult j : ℝ) * g j := fun g => by
      calc ∑ v : Fin N, g (eB v).1 = ∑ s : Σ j : Fin n, Fin (mult j), g s.1 :=
              Equiv.sum_comp eB (fun s : Σ j : Fin n, Fin (mult j) => g s.1)
        _ = ∑ j : Fin n, ∑ _a : Fin (mult j), g j := Fintype.sum_sigma _
        _ = ∑ j : Fin n, (mult j : ℝ) * g j := Finset.sum_congr rfl fun j _ => by simp
    have hcb_B : ∀ u v : Fin N, B.cumBall 2 u v = D.cumBall 2 (eB u).1 (eB v).1 :=
      indepBlowup_cumBall_two_eq_pub D mult hmult_pos
    have hent : ∀ v : Fin N, B.eLambdaMat (cq : ℝ) u v = D.eLambdaMat (cq : ℝ) (eB u).1 (eB v).1 := fun v => by
      rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat,
        pencilMat2D_apply, pencilMat2D_apply]
      have h1 : B.twoBallMat u v = D.twoBallMat (eB u).1 (eB v).1 := by
        change (if B.cumBall 2 u v = true then (1 : ℝ) else 0) =
          (if D.cumBall 2 (eB u).1 (eB v).1 = true then (1 : ℝ) else 0)
        rw [hcb_B u v]
      have h2 : B.twoBallMat v u = D.twoBallMat (eB v).1 (eB u).1 := by
        change (if B.cumBall 2 v u = true then (1 : ℝ) else 0) =
          (if D.cumBall 2 (eB v).1 (eB u).1 = true then (1 : ℝ) else 0)
        rw [hcb_B v u]
      rw [h1, h2]; rfl
    change ∑ v : Fin N, B.eLambdaMat (cq : ℝ) u v * 1 = 2 * (k : ℝ)
    simp_rw [mul_one, hent]
    rw [hsum_B (fun j => D.eLambdaMat (cq : ℝ) (eB u).1 j)]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (hM_mult (eB u).1)
  have hB_out : ∀ u : Fin N, ∃ v : Fin N, B.adj u v = true := fun u => by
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
        let v := eB.symm ⟨j, ⟨0, hmult_pos j⟩⟩
        have hv1 : (eB v).1 = j := congrArg Sigma.fst (eB.apply_symm_apply ⟨j, ⟨0, hmult_pos j⟩⟩)
        exact ⟨v, by change D.adj (eB u).1 (eB v).1 = true; rwa [hv1]⟩
  -- Build `h = Q * k + 1` cyclic layers `F` (with `M(cq)_F 1 = 0`) and `F1 = F ∪ π`!
  let h : ℕ := Q * k + 1
  have hh_pos : 0 < h := by omega
  have h2kh : 2 * k < h := by
    have : 2 * k ≤ Q * k := Nat.mul_le_mul_right k hQ
    omega
  have hQkh : Q * k < h := by omega
  let eL := Fintype.equivFin (Fin h × Fin N)
  let M : ℕ := Fintype.card (Fin h × Fin N)
  let F : OrientedDigraph M :=
    { adj := fun x y =>
        let (a, u) := eL.symm x
        let (b, w) := eL.symm y
        if a = b then B.adj u w
        else decide (1 ≤ pkerShift a b ∧ pkerShift a b ≤ k ∧ u ≠ w)
      irrefl := fun x => by simp [B.irrefl]
      antisymm := fun x y hxy => by
        rcases hx : eL.symm x with ⟨a, u⟩; rcases hy : eL.symm y with ⟨b, w⟩
        simp only [hx, hy] at hxy ⊢
        by_cases hab : a = b
        · subst hab; simpa using B.antisymm u w (by simpa using hxy)
        · have hba : b ≠ a := Ne.symm hab
          simp only [hab, ↓reduceIte, decide_eq_true_eq] at hxy
          simp only [hba, ↓reduceIte, decide_eq_false_iff_not]
          intro ⟨h1, h2, _⟩
          have hs := pkerShift_add_mod a b a
          rw [pkerShift_self, Nat.mod_eq_of_lt (by omega)] at hs; omega }
  let F1 : OrientedDigraph M :=
    { adj := fun x y =>
        let (a, u) := eL.symm x
        let (b, w) := eL.symm y
        if a = b then B.adj u w
        else decide (1 ≤ pkerShift a b ∧ pkerShift a b ≤ k ∧ (u ≠ w ∨ pkerShift a b = 1))
      irrefl := fun x => by simp [B.irrefl]
      antisymm := fun x y hxy => by
        rcases hx : eL.symm x with ⟨a, u⟩; rcases hy : eL.symm y with ⟨b, w⟩
        simp only [hx, hy] at hxy ⊢
        by_cases hab : a = b
        · subst hab; simpa using B.antisymm u w (by simpa using hxy)
        · have hba : b ≠ a := Ne.symm hab
          simp only [hab, ↓reduceIte, decide_eq_true_eq] at hxy
          simp only [hba, ↓reduceIte, decide_eq_false_iff_not]
          intro ⟨h1, h2, _⟩
          have hs := pkerShift_add_mod a b a
          rw [pkerShift_self, Nat.mod_eq_of_lt (by omega)] at hs; omega }
  have hF_shift : ∀ x y, F1.adj x y = true → pkerShift (eL.symm x).1 (eL.symm y).1 ≤ k := fun x y hxy => by
    rcases hx : eL.symm x with ⟨a, u⟩; rcases hy : eL.symm y with ⟨b, w⟩
    dsimp only [F1] at hxy; rw [hx, hy] at hxy; dsimp only at hxy ⊢
    by_cases hab : a = b
    · subst hab; rw [pkerShift_self]; omega
    · simp only [hab, ↓reduceIte, decide_eq_true_eq] at hxy; exact hxy.2.1
  have hF_sub_F1 : ∀ x y, F.adj x y = true → F1.adj x y = true := fun x y hxy => by
    rcases hx : eL.symm x with ⟨a, u⟩; rcases hy : eL.symm y with ⟨b, w⟩
    dsimp only [F, F1] at hxy ⊢; rw [hx, hy] at hxy ⊢; dsimp only at hxy ⊢
    by_cases hab : a = b
    · simpa [hab] using hxy
    · simp only [hab, ↓reduceIte, decide_eq_true_eq] at hxy ⊢; exact ⟨hxy.1, hxy.2.1, Or.inl hxy.2.2⟩
  -- `F1` is `QFree(Q)` (hence `F` is too!).
  have hF1_free : ¬F1.hasDirectedCycleLe Q := by
    have hsum : ∀ (s : ℕ) (x y : Fin M), F1.hasWalk s x y →
        (∃ d : ℕ, d ≤ s * k ∧ pkerShift (eL.symm x).1 (eL.symm y).1 = d % h) ∧
        (pkerShift (eL.symm x).1 (eL.symm y).1 = 0 → s * k < h →
          B.hasWalk s (eL.symm x).2 (eL.symm y).2) := by
      intro s; induction s with
      | zero => intro x y hw; change x = y at hw; subst hw; exact ⟨⟨0, by omega, by simp [pkerShift_self]⟩, fun _ _ => rfl⟩
      | succ s ih =>
          intro x y ⟨z, hxz, hzy⟩
          have hs1 := hF_shift x z hxz
          obtain ⟨⟨d2, hd2, hsh2⟩, hsame2⟩ := ih z y hzy
          refine ⟨⟨pkerShift (eL.symm x).1 (eL.symm z).1 + d2, by nlinarith, by
            rw [← pkerShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1, hsh2,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]⟩, fun h0 hlt => ?_⟩
          have hlt2 : pkerShift (eL.symm x).1 (eL.symm z).1 + d2 < h := by nlinarith
          have hd0 : pkerShift (eL.symm x).1 (eL.symm z).1 + d2 = 0 := by
            have hadd := pkerShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1
            rw [h0, hsh2, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl h), ← Nat.add_mod] at hadd
            rwa [Nat.mod_eq_of_lt hlt2] at hadd
          have ha1 : (eL.symm x).1 = (eL.symm z).1 := (pkerShift_eq_zero_iff _ _).mp (by omega)
          have ha2 : pkerShift (eL.symm z).1 (eL.symm y).1 = 0 := by rw [hsh2]; simp [show d2 = 0 by omega]
          have hstepB : B.adj (eL.symm x).2 (eL.symm z).2 = true := by
            rcases hx : eL.symm x with ⟨ax, ux⟩; rcases hz : eL.symm z with ⟨az, uz⟩
            rw [hx, hz] at ha1; dsimp only at ha1; subst ha1
            dsimp only [F1] at hxz; rw [hx, hz] at hxz; simpa using hxz
          exact ⟨(eL.symm z).2, hstepB, hsame2 ha2 (by nlinarith)⟩
    rintro ⟨s, hs1, hsQ, x, hx⟩
    exact hB_free ⟨s, hs1, hsQ, (eL.symm x).2, (hsum s x x hx).2 (pkerShift_self _) (by nlinarith)⟩
  have hF_free : ¬F.hasDirectedCycleLe Q := fun ⟨s, h1, h2, x, hw⟩ =>
    hF1_free ⟨s, h1, h2, x, by
      have hl : ∀ t a b, F.hasWalk t a b → F1.hasWalk t a b := fun t => by
        induction t with
        | zero => intro a b h; exact h
        | succ t ih => intro a b ⟨z, haz, hzb⟩; exact ⟨z, hF_sub_F1 a z haz, ih z b hzb⟩
      exact hl s x x hw⟩
  -- Exact `cumBall 2` characterization of `F` and `F1`: they are IDENTICAL!
  have hF_ball2 : ∀ a b u w, F.cumBall 2 (eL (a, u)) (eL (b, w)) = true ↔
      if a = b then B.cumBall 2 u w = true else 1 ≤ pkerShift a b ∧ pkerShift a b ≤ 2 * k := by
    intro a b u w; constructor
    · intro hb
      obtain ⟨s, hs1, hs2, hw⟩ := (F.cumBall_eq_true_iff 2 _ _).mp hb
      have hsub : ∀ t x y, F.hasWalk t x y →
          ∃ d, d ≤ t * k ∧ pkerShift (eL.symm x).1 (eL.symm y).1 = d % h := fun t => by
        induction t with
        | zero => intro x y h; change x = y at h; subst h; exact ⟨0, by omega, by simp [pkerShift_self]⟩
        | succ t ih =>
            intro x y ⟨z, hxz, hzy⟩
            have h1 := hF_shift x z (hF_sub_F1 x z hxz)
            obtain ⟨d2, hd2, hsh2⟩ := ih z y hzy
            exact ⟨pkerShift (eL.symm x).1 (eL.symm z).1 + d2, by nlinarith, by
              rw [← pkerShift_add_mod (eL.symm x).1 (eL.symm z).1 (eL.symm y).1, hsh2,
                Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]⟩
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; rw [B.cumBall_eq_true_iff]
        refine ⟨s, hs1, hs2, ?_⟩
        interval_cases s
        · rcases hw with ⟨z, hxz, hzy⟩; change z = eL (a, w) at hzy; subst z
          exact ⟨w, by simpa [F] using hxz, rfl⟩
        · rcases hw with ⟨z, hxz, y, hzy, hyw⟩; change y = eL (a, w) at hyw; subst y
          rcases hz : eL.symm z with ⟨az, uz⟩
          have hz' : z = eL (az, uz) := by rw [← hz, eL.apply_symm_apply]
          have h1 := hF_shift _ _ (hF_sub_F1 _ _ hxz)
          have h2 := hF_shift _ _ (hF_sub_F1 _ _ hzy)
          simp only [Equiv.symm_apply_apply, hz] at h1 h2
          have hadd := pkerShift_add_mod a az a
          rw [pkerShift_self, Nat.mod_eq_of_lt (by omega)] at hadd
          have haz : a = az := (pkerShift_eq_zero_iff a az).mp (by omega)
          subst haz
          rw [hz'] at hxz hzy
          exact ⟨uz, by simpa [F] using hxz, w, by simpa [F] using hzy, rfl⟩
      · simp only [hab, ↓reduceIte]
        obtain ⟨d, hd, hsh⟩ := hsub s _ _ hw
        simp only [Equiv.symm_apply_apply] at hsh
        rw [Nat.mod_eq_of_lt (by nlinarith)] at hsh
        have hpos : 1 ≤ pkerShift a b := Nat.pos_of_ne_zero fun hz => hab ((pkerShift_eq_zero_iff a b).mp hz)
        exact ⟨hpos, by nlinarith⟩
    · intro hr
      rw [F.cumBall_eq_true_iff]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte] at hr
        obtain ⟨s, hs1, hs2, hw⟩ := (B.cumBall_eq_true_iff 2 u w).mp hr
        refine ⟨s, hs1, hs2, ?_⟩
        interval_cases s
        · rcases hw with ⟨z, huz, hzw⟩; change z = w at hzw; subst z
          exact ⟨eL (a, w), by simp [F, huz], rfl⟩
        · rcases hw with ⟨z, huz, y, hzy, hyw⟩; change y = w at hyw; subst y
          exact ⟨eL (a, z), by simp [F, huz], eL (a, w), by simp [F, hzy], rfl⟩
      · simp only [hab, ↓reduceIte] at hr
        set s := pkerShift a b
        have hs1 : 1 ≤ s := hr.1
        have hs2k : s ≤ 2 * k := hr.2
        by_cases hsk : s ≤ k ∧ u ≠ w
        · refine ⟨1, le_rfl, by omega, eL (b, w), by simp [F, hab, hsk.1, hsk.2, s, hs1], rfl⟩
        · by_cases h1u : s = 1 ∧ u = w
          · obtain ⟨v, huv⟩ := hB_out u
            have hvu : v ≠ u := fun heq => by subst heq; rw [B.irrefl] at huv; cases huv
            refine ⟨2, by omega, le_rfl, eL (a, v), ?_, eL (b, w), ?_, rfl⟩
            · dsimp only [F]; simp [huv]
            · dsimp only [F]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              simp only [hab, ↓reduceIte, decide_eq_true_eq]
              exact ⟨by omega, by omega, by rwa [← h1u.2]⟩
          · -- Either `2 ≤ s ≤ 2k ∧ u = w` or `k < s ≤ 2k ∧ u ≠ w`. Split `s = s1 + s2` with `1 ≤ s1, s2 ≤ k`!
            have hs2 : 2 ≤ s := by
              by_cases huw : u = w
              · by_contra hlt; exact h1u ⟨by omega, huw⟩
              · by_contra hlt; exact hsk ⟨by omega, huw⟩
            let s1 : ℕ := min (s - 1) k
            let s2 : ℕ := s - s1
            have hs1_b : 1 ≤ s1 ∧ s1 ≤ k := ⟨by dsimp [s1]; omega, by dsimp [s1]; omega⟩
            have hs2_b : 1 ≤ s2 ∧ s2 ≤ k := ⟨by dsimp [s1, s2]; omega, by dsimp [s1, s2]; omega⟩
            let c : Fin h := ⟨(a.val + s1) % h, Nat.mod_lt _ hh_pos⟩
            have hsh_ac : pkerShift a c = s1 := pkerShift_add_val hh_pos a s1 (by omega)
            have hsh_cb : pkerShift c b = s2 := by
              have hstep : ∀ x : Fin h, (x.val + pkerShift x b) % h = b.val := fun x => by
                dsimp only [pkerShift]; have hx := x.isLt; have hb' := b.isLt
                by_cases hle : x.val ≤ b.val
                · rw [show b.val + h - x.val = (b.val - x.val) + h by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : b.val - x.val < h),
                    show x.val + (b.val - x.val) = b.val by omega, Nat.mod_eq_of_lt hb']
                · rw [Nat.mod_eq_of_lt (by omega : b.val + h - x.val < h),
                    show x.val + (b.val + h - x.val) = b.val + h by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hb']
              have h1 : (a.val + (s1 + s2)) % h = b.val := by
                rw [show s1 + s2 = s by omega]; exact hstep a
              have h2 : (c.val + s2) % h = b.val := by
                calc (c.val + s2) % h = ((a.val + s1) % h + s2) % h := rfl
                  _ = (a.val + (s1 + s2)) % h := by rw [Nat.mod_add_mod, add_assoc]
                  _ = b.val := h1
              dsimp only [pkerShift]; rw [← h2]
              have hc' := c.isLt
              by_cases hlt' : c.val + s2 < h
              · rw [Nat.mod_eq_of_lt hlt', show c.val + s2 + h - c.val = s2 + h by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [show c.val + s2 = (c.val + s2 - h) + h by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : c.val + s2 - h < h),
                  show c.val + s2 - h + h - c.val = s2 by omega, Nat.mod_eq_of_lt (by omega)]
            have hac : a ≠ c := fun heq => by rw [heq, pkerShift_self] at hsh_ac; omega
            have hcb : c ≠ b := fun heq => by rw [heq, pkerShift_self] at hsh_cb; omega
            obtain ⟨v, hv⟩ : ∃ v : Fin N, v ≠ u ∧ v ≠ w := by
              have hc : ({u, w} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
                have := Finset.card_le_two (a := u) (b := w); rw [Finset.card_univ, Fintype.card_fin]; omega
              obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
              exact ⟨v, by simpa [not_or] using hv⟩
            refine ⟨2, by omega, le_rfl, eL (c, v), by simp [F, hac, hsh_ac, hs1_b.1, hs1_b.2, hv.1.symm],
              eL (b, w), by simp [F, hcb, hsh_cb, hs2_b.1, hs2_b.2, hv.2], rfl⟩
  have hF1_ball2_eq : ∀ x y : Fin M, F1.cumBall 2 x y = F.cumBall 2 x y := by
    intro x y; apply Bool.eq_iff_iff.mpr; constructor
    · intro hb
      obtain ⟨s, hs1, hs2, hw⟩ := (F1.cumBall_eq_true_iff 2 x y).mp hb
      rcases hx : eL.symm x with ⟨a, u⟩; rcases hy : eL.symm y with ⟨b, w⟩
      have hx' : x = eL (a, u) := by rw [← hx, eL.apply_symm_apply]
      have hy' : y = eL (b, w) := by rw [← hy, eL.apply_symm_apply]
      rw [hx', hy', hF_ball2]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; rw [B.cumBall_eq_true_iff]
        refine ⟨s, hs1, hs2, ?_⟩
        interval_cases s
        · rcases hw with ⟨z, hxz, hzy⟩; change z = y at hzy; subst z
          rw [hx', hy'] at hxz; exact ⟨w, by simpa [F1] using hxz, rfl⟩
        · rcases hw with ⟨z, hxz, y', hzy, hyw⟩; change y' = y at hyw; subst y'
          rcases hz : eL.symm z with ⟨az, uz⟩
          have hz' : z = eL (az, uz) := by rw [← hz, eL.apply_symm_apply]
          have h1 := hF_shift x z hxz; have h2 := hF_shift z y hzy
          rw [hx, hz] at h1; rw [hz, hy] at h2; dsimp only at h1 h2
          have hadd := pkerShift_add_mod a az a
          rw [pkerShift_self, Nat.mod_eq_of_lt (by omega)] at hadd
          have haz : a = az := (pkerShift_eq_zero_iff a az).mp (by omega)
          subst haz; rw [hx', hz'] at hxz; rw [hz', hy'] at hzy
          exact ⟨uz, by simpa [F1] using hxz, w, by simpa [F1] using hzy, rfl⟩
      · simp only [hab, ↓reduceIte]
        have hpos : 1 ≤ pkerShift a b := Nat.pos_of_ne_zero fun hz => hab ((pkerShift_eq_zero_iff a b).mp hz)
        refine ⟨hpos, ?_⟩
        interval_cases s
        · rcases hw with ⟨z, hxz, hzy⟩; change z = y at hzy; subst z
          have h1 := hF_shift x y hxz; rw [hx, hy] at h1; dsimp only at h1; omega
        · rcases hw with ⟨z, hxz, y', hzy, hyw⟩; change y' = y at hyw; subst y'
          rcases hz : eL.symm z with ⟨az, uz⟩
          have h1 := hF_shift x z hxz; have h2 := hF_shift z y hzy
          rw [hx, hz] at h1; rw [hz, hy] at h2; dsimp only at h1 h2
          have hadd := pkerShift_add_mod a az b
          rw [Nat.mod_eq_of_lt (by omega)] at hadd; omega
    · intro hb
      obtain ⟨s, hs1, hs2, hw⟩ := (F.cumBall_eq_true_iff 2 x y).mp hb
      refine (F1.cumBall_eq_true_iff 2 x y).mpr ⟨s, hs1, hs2, ?_⟩
      have hl : ∀ t a b, F.hasWalk t a b → F1.hasWalk t a b := fun t => by
        induction t with
        | zero => intro a b h; exact h
        | succ t ih => intro a b ⟨z, haz, hzb⟩; exact ⟨z, hF_sub_F1 a z haz, ih z b hzb⟩
      exact hl s x y hw
  -- Compute `(F.eLambdaMat cq 1) x = 0` for EVERY vertex `x : Fin M`!
  have hF_M_zero : (F.eLambdaMat (cq : ℝ)).mulVec (fun _ => 1) = 0 := by
    ext x
    rcases hx : eL.symm x with ⟨a, u⟩
    have hx' : x = eL (a, u) := by rw [← hx, eL.apply_symm_apply]
    rw [hx', Pi.zero_apply, eLambdaMat_mulVec_ones]
    have hcard_out : (F.outNbrs (eL (a, u))).card = (B.outNbrs u).card + k * (N - 1) := by
      have h1 : (F.outNbrs (eL (a, u))).card =
          ∑ p : Fin h × Fin N, if F.adj (eL (a, u)) (eL p) = true then 1 else 0 := by
        rw [OrientedDigraph.outNbrs, Finset.card_filter]; exact (Equiv.sum_comp eL _).symm
      rw [h1, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · rw [OrientedDigraph.outNbrs, Finset.card_filter]
        exact Finset.sum_congr rfl fun w _ => by simp [F]
      · have hpt : ∀ b ∈ Finset.univ.erase a,
            (∑ w : Fin N, if F.adj (eL (a, u)) (eL (b, w)) = true then 1 else 0) =
            if 1 ≤ pkerShift a b ∧ pkerShift a b ≤ k then N - 1 else 0 := fun b hb => by
          have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          by_cases hsh : 1 ≤ pkerShift a b ∧ pkerShift a b ≤ k
          · rw [ite_eq_left hsh]
            calc ∑ w : Fin N, (if F.adj (eL (a, u)) (eL (b, w)) = true then 1 else 0)
                = ∑ w : Fin N, (if u ≠ w then 1 else 0) :=
                    Finset.sum_congr rfl fun w _ => by simp [F, hab, hsh]
              _ = (Finset.univ.erase u).card := by
                    rw [← Finset.card_filter]; congr 1; ext w; simp [ne_comm]
              _ = N - 1 := by simp
          · rw [ite_eq_right hsh]
            exact Finset.sum_eq_zero fun w _ => by
              have hf : F.adj (eL (a, u)) (eL (b, w)) = false := by
                dsimp only [F]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                simp only [hab, ↓reduceIte, decide_eq_false_iff_not]
                exact fun ⟨h1, h2, _⟩ => hsh ⟨h1, h2⟩
              simp [hf]
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
        have heq : (Finset.univ.erase a).filter (fun b => 1 ≤ pkerShift a b ∧ pkerShift a b ≤ k) =
            Finset.univ.filter (fun b => 1 ≤ pkerShift a b ∧ pkerShift a b ≤ k) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; rw [pkerShift_self] at h; omega, h⟩⟩
        rw [Finset.sum_const, heq, pkerShift_out_card hh_pos (by omega) a, smul_eq_mul]
    have hcard_in : (F.inNbrs (eL (a, u))).card = (B.inNbrs u).card + k * (N - 1) := by
      have h1 : (F.inNbrs (eL (a, u))).card =
          ∑ p : Fin h × Fin N, if F.adj (eL p) (eL (a, u)) = true then 1 else 0 := by
        rw [OrientedDigraph.inNbrs, Finset.card_filter]; exact (Equiv.sum_comp eL _).symm
      rw [h1, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · rw [OrientedDigraph.inNbrs, Finset.card_filter]
        exact Finset.sum_congr rfl fun w _ => by simp [F]
      · have hpt : ∀ b ∈ Finset.univ.erase a,
            (∑ w : Fin N, if F.adj (eL (b, w)) (eL (a, u)) = true then 1 else 0) =
            if 1 ≤ pkerShift b a ∧ pkerShift b a ≤ k then N - 1 else 0 := fun b hb => by
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          by_cases hsh : 1 ≤ pkerShift b a ∧ pkerShift b a ≤ k
          · rw [ite_eq_left hsh]
            calc ∑ w : Fin N, (if F.adj (eL (b, w)) (eL (a, u)) = true then 1 else 0)
                = ∑ w : Fin N, (if w ≠ u then 1 else 0) :=
                    Finset.sum_congr rfl fun w _ => by simp [F, hba, hsh]
              _ = (Finset.univ.erase u).card := by
                    rw [← Finset.card_filter]; congr 1; ext w; simp
              _ = N - 1 := by simp
          · rw [ite_eq_right hsh]
            exact Finset.sum_eq_zero fun w _ => by
              have hf : F.adj (eL (b, w)) (eL (a, u)) = false := by
                dsimp only [F]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
                simp only [hba, ↓reduceIte, decide_eq_false_iff_not]
                exact fun ⟨h1, h2, _⟩ => hsh ⟨h1, h2⟩
              simp [hf]
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
        have heq : (Finset.univ.erase a).filter (fun b => 1 ≤ pkerShift b a ∧ pkerShift b a ≤ k) =
            Finset.univ.filter (fun b => 1 ≤ pkerShift b a ∧ pkerShift b a ≤ k) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; rw [pkerShift_self] at h; omega, h⟩⟩
        rw [Finset.sum_const, heq, pkerShift_in_card hh_pos (by omega) a, smul_eq_mul]
    have hcard_bO : (F.kOutBall 2 (eL (a, u))).card = (B.kOutBall 2 u).card + 2 * k * N := by
      have h1 : (F.kOutBall 2 (eL (a, u))).card =
          ∑ p : Fin h × Fin N, if F.cumBall 2 (eL (a, u)) (eL p) = true then 1 else 0 := by
        rw [OrientedDigraph.kOutBall, Finset.card_filter]; exact (Equiv.sum_comp eL _).symm
      rw [h1, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [OrientedDigraph.kOutBall, Finset.card_filter]
        exact Finset.sum_congr rfl fun w _ => by
          have h := hF_ball2 a a u w
          simp only [h, ↓reduceIte]
      · have hpt : ∀ b ∈ Finset.univ.erase a,
            (∑ w : Fin N, if F.cumBall 2 (eL (a, u)) (eL (b, w)) = true then 1 else 0) =
            if 1 ≤ pkerShift a b ∧ pkerShift a b ≤ 2 * k then N else 0 := fun b hb => by
          have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          calc ∑ w : Fin N, (if F.cumBall 2 (eL (a, u)) (eL (b, w)) = true then 1 else 0)
              = ∑ _w : Fin N, (if 1 ≤ pkerShift a b ∧ pkerShift a b ≤ 2 * k then 1 else 0) :=
                  Finset.sum_congr rfl fun w _ => by
                    have h := hF_ball2 a b u w
                    simp only [h, hab, ↓reduceIte]
            _ = if 1 ≤ pkerShift a b ∧ pkerShift a b ≤ 2 * k then N else 0 := by
                  split_ifs <;> simp
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
        have heq : (Finset.univ.erase a).filter (fun b => 1 ≤ pkerShift a b ∧ pkerShift a b ≤ 2 * k) =
            Finset.univ.filter (fun b => 1 ≤ pkerShift a b ∧ pkerShift a b ≤ 2 * k) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; rw [pkerShift_self] at h; omega, h⟩⟩
        rw [Finset.sum_const, heq, pkerShift_out_card hh_pos h2kh a, smul_eq_mul]
    have hcard_bI : (F.kInBall 2 (eL (a, u))).card = (B.kInBall 2 u).card + 2 * k * N := by
      have h1 : (F.kInBall 2 (eL (a, u))).card =
          ∑ p : Fin h × Fin N, if F.cumBall 2 (eL p) (eL (a, u)) = true then 1 else 0 := by
        rw [OrientedDigraph.kInBall, Finset.card_filter]; exact (Equiv.sum_comp eL _).symm
      rw [h1, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [OrientedDigraph.kInBall, Finset.card_filter]
        exact Finset.sum_congr rfl fun w _ => by
          have h := hF_ball2 a a w u
          simp only [h, ↓reduceIte]
      · have hpt : ∀ b ∈ Finset.univ.erase a,
            (∑ w : Fin N, if F.cumBall 2 (eL (b, w)) (eL (a, u)) = true then 1 else 0) =
            if 1 ≤ pkerShift b a ∧ pkerShift b a ≤ 2 * k then N else 0 := fun b hb => by
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          calc ∑ w : Fin N, (if F.cumBall 2 (eL (b, w)) (eL (a, u)) = true then 1 else 0)
              = ∑ _w : Fin N, (if 1 ≤ pkerShift b a ∧ pkerShift b a ≤ 2 * k then 1 else 0) :=
                  Finset.sum_congr rfl fun w _ => by
                    have h := hF_ball2 b a w u
                    simp only [h, hba, ↓reduceIte]
            _ = if 1 ≤ pkerShift b a ∧ pkerShift b a ≤ 2 * k then N else 0 := by
                  split_ifs <;> simp
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
        have heq : (Finset.univ.erase a).filter (fun b => 1 ≤ pkerShift b a ∧ pkerShift b a ≤ 2 * k) =
            Finset.univ.filter (fun b => 1 ≤ pkerShift b a ∧ pkerShift b a ≤ 2 * k) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; rw [pkerShift_self] at h; omega, h⟩⟩
        rw [Finset.sum_const, heq, pkerShift_in_card hh_pos h2kh a, smul_eq_mul]
    rw [hcard_out, hcard_in, hcard_bO, hcard_bI]
    have hBu := hB_row u; rw [eLambdaMat_mulVec_ones] at hBu
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have : 1 ≤ N := by omega
      simpa using Nat.cast_sub (R := ℝ) this
    push_cast; rw [hN1]; linarith
  -- Apply `PKER Q cq` to `F`!
  have hF_eul : F.IsEulerian := hPKER M F hF_free hF_M_zero
  -- Check `F1` is Eulerian (`d⁺` and `d⁻` each increase by exact `+1` everywhere)!
  have hF1_out : ∀ x : Fin M, (F1.outNbrs x).card = (F.outNbrs x).card + 1 := fun x => by
    rcases hx : eL.symm x with ⟨a, u⟩
    have hx' : x = eL (a, u) := by rw [← hx, eL.apply_symm_apply]
    let y0 : Fin M := eL (⟨(a.val + 1) % h, Nat.mod_lt _ hh_pos⟩, u)
    have hsh1 : pkerShift a ⟨(a.val + 1) % h, Nat.mod_lt _ hh_pos⟩ = 1 :=
      pkerShift_add_val hh_pos a 1 (by omega)
    have hne_a : a ≠ ⟨(a.val + 1) % h, Nat.mod_lt _ hh_pos⟩ := fun heq => by
      have h0 : pkerShift a ⟨(a.val + 1) % h, Nat.mod_lt _ hh_pos⟩ = 0 :=
        (pkerShift_eq_zero_iff _ _).mpr heq
      omega
    have hnot : y0 ∉ F.outNbrs x := by
      rw [hx']
      simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [F, y0]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [hne_a]
    have heq_set : F1.outNbrs x = insert y0 (F.outNbrs x) := by
      ext y; rcases hy : eL.symm y with ⟨b, w⟩
      have hy' : y = eL (b, w) := by rw [← hy, eL.apply_symm_apply]
      rw [hx', hy']
      simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, F, F1, y0, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
      by_cases hab : a = b
      · subst hab; simp [hne_a]
      · simp only [hab, ↓reduceIte, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, huw | hshb⟩
          · exact Or.inr ⟨h1, h2, huw⟩
          · by_cases hwu : u = w
            · left; refine ⟨?_, hwu.symm⟩
              have hb1 : (a.val + pkerShift a b) % h = b.val := by
                dsimp only [pkerShift]; have ha' := a.isLt; have hb' := b.isLt
                by_cases hle : a.val ≤ b.val
                · rw [show b.val + h - a.val = (b.val - a.val) + h by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : b.val - a.val < h),
                    show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb']
                · rw [Nat.mod_eq_of_lt (by omega : b.val + h - a.val < h),
                    show a.val + (b.val + h - a.val) = b.val + h by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hb']
              exact Fin.ext (by dsimp; rw [← hb1, hshb])
            · exact Or.inr ⟨h1, h2, hwu⟩
        · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, huw⟩)
          · exact ⟨by rw [hsh1], by rw [hsh1]; omega, Or.inr hsh1⟩
          · exact ⟨h1, h2, Or.inl huw⟩
    rw [heq_set, Finset.card_insert_of_notMem hnot]
  have hF1_in : ∀ x : Fin M, (F1.inNbrs x).card = (F.inNbrs x).card + 1 := fun x => by
    rcases hx : eL.symm x with ⟨b, w⟩
    have hx' : x = eL (b, w) := by rw [← hx, eL.apply_symm_apply]
    let y0 : Fin M := eL (⟨(b.val + h - 1) % h, Nat.mod_lt _ hh_pos⟩, w)
    have hsh1 : pkerShift ⟨(b.val + h - 1) % h, Nat.mod_lt _ hh_pos⟩ b = 1 :=
      pkerShift_sub_val hh_pos b 1 (by omega)
    have hne_b : ⟨(b.val + h - 1) % h, Nat.mod_lt _ hh_pos⟩ ≠ b := fun heq => by
      have h0 : pkerShift ⟨(b.val + h - 1) % h, Nat.mod_lt _ hh_pos⟩ b = 0 :=
        (pkerShift_eq_zero_iff _ _).mpr heq
      omega
    have hnot : y0 ∉ F.inNbrs x := by
      rw [hx']
      simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [F, y0]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [hne_b]
    have heq_set : F1.inNbrs x = insert y0 (F.inNbrs x) := by
      ext y; rcases hy : eL.symm y with ⟨a, u⟩
      have hy' : y = eL (a, u) := by rw [← hy, eL.apply_symm_apply]
      rw [hx', hy']
      simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, F, F1, y0, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
      by_cases hab : a = b
      · subst hab; simp [hne_b.symm]
      · simp only [hab, ↓reduceIte, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, huw | hsha⟩
          · exact Or.inr ⟨h1, h2, huw⟩
          · by_cases hwu : u = w
            · left; refine ⟨?_, hwu⟩
              have ha1 : (b.val + h - pkerShift a b) % h = a.val := by
                dsimp only [pkerShift]; have ha' := a.isLt; have hb' := b.isLt
                by_cases hle : a.val ≤ b.val
                · rw [show b.val + h - a.val = (b.val - a.val) + h by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : b.val - a.val < h),
                    show b.val + h - (b.val - a.val) = a.val + h by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt ha']
                · rw [Nat.mod_eq_of_lt (by omega : b.val + h - a.val < h),
                    show b.val + h - (b.val + h - a.val) = a.val by omega, Nat.mod_eq_of_lt ha']
              exact Fin.ext (by dsimp; rw [← ha1, hsha])
            · exact Or.inr ⟨h1, h2, hwu⟩
        · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, huw⟩)
          · exact ⟨by rw [hsh1], by rw [hsh1]; omega, Or.inr hsh1⟩
          · exact ⟨h1, h2, Or.inl huw⟩
    rw [heq_set, Finset.card_insert_of_notMem hnot]
  have hF1_eul : F1.IsEulerian := fun x => by rw [hF1_out x, hF1_in x, hF_eul x]
  -- Sum `0 = ∑ x, (F.eLambdaMat cq 1) x` to get `2 * arcCount F = F.twoBallCount`!
  have hsum_out_F : ∑ x : Fin M, (F.outNbrs x).card = arcCount F := by
    rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
  have hsum_in_F : ∑ x : Fin M, (F.inNbrs x).card = arcCount F := by
    rw [arcCount_eq_sum_ite, Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
  have hsum_bO_F : ∑ x : Fin M, (F.kOutBall 2 x).card = F.twoBallCount := by
    simp only [OrientedDigraph.twoBallCount, OrientedDigraph.kOutBall, Finset.card_filter]
  have hsum_bI_F : ∑ x : Fin M, (F.kInBall 2 x).card = F.twoBallCount := by
    simp only [OrientedDigraph.twoBallCount, OrientedDigraph.kInBall, Finset.card_filter]
    exact Finset.sum_comm
  have hbal_F : 2 * arcCount F = F.twoBallCount := by
    have h0 : ∑ x : Fin M, (F.eLambdaMat (cq : ℝ)).mulVec (fun _ => 1) x = 0 :=
      Finset.sum_eq_zero fun x _ => congrFun hF_M_zero x
    have h0' : ∑ x : Fin M,
        (((cq : ℝ) + 1) * ((F.outNbrs x).card : ℝ) - ((cq : ℝ) - 1) * ((F.inNbrs x).card : ℝ) -
          (1 / 2 : ℝ) * (((F.kOutBall 2 x).card : ℝ) + ((F.kInBall 2 x).card : ℝ))) = 0 :=
      (Finset.sum_congr rfl fun x _ => (eLambdaMat_mulVec_ones F (cq : ℝ) x).symm).trans h0
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h0'
    have ho : ∑ x : Fin M, ((F.outNbrs x).card : ℝ) = (arcCount F : ℝ) := by exact_mod_cast hsum_out_F
    have hi : ∑ x : Fin M, ((F.inNbrs x).card : ℝ) = (arcCount F : ℝ) := by exact_mod_cast hsum_in_F
    have hbO : ∑ x : Fin M, ((F.kOutBall 2 x).card : ℝ) = (F.twoBallCount : ℝ) := by exact_mod_cast hsum_bO_F
    have hbI : ∑ x : Fin M, ((F.kInBall 2 x).card : ℝ) = (F.twoBallCount : ℝ) := by exact_mod_cast hsum_bI_F
    rw [ho, hi, hbO, hbI] at h0'
    have hR : 2 * (arcCount F : ℝ) = (F.twoBallCount : ℝ) := by linarith
    exact_mod_cast hR
  have harc_F1 : arcCount F1 = arcCount F + M := by
    have h1 : arcCount F1 = ∑ x : Fin M, (F1.outNbrs x).card := by
      rw [arcCount_eq_sum_ite]; exact (Finset.sum_congr rfl fun x _ => Finset.card_filter _ _).symm
    rw [h1, Finset.sum_congr rfl fun x _ => hF1_out x, Finset.sum_add_distrib, hsum_out_F,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hball_F1 : F1.twoBallCount = F.twoBallCount := by
    simp only [OrientedDigraph.twoBallCount, hF1_ball2_eq]
  have hM_pos : 0 < M := Fintype.card_pos_iff.mpr ⟨(⟨0, hh_pos⟩, ⟨0, by omega⟩)⟩
  have hle := hEQC M F1 hF1_free hF1_eul
  omega

/-- Immediate `G2-T1` corollary: `EQC(2) + PKER(3, 3/2) ⇒ LiteralCH3`. -/
theorem eqc2_and_pker_implies_literalCH3
    (hEQC : UnweightedEulerianEQC2 3) (hPKER : PKER 3 (3 / 2)) : LiteralCH3 := by
  refine qfree3_mavg3_le_zero_implies_literalCH3 fun n hn D hfree x hx_nn hx_sum => ?_
  have heq : D.eLambdaMat ((3 / 2 : ℚ) : ℝ) = D.mAvg3Mat := by
    push_cast; rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_three_halves_zero_eq_mAvg3 D hfree]
  rw [← heq]
  exact eqc2_and_pker_implies_mC_nonpos (by omega) (by norm_num : (1 : ℚ) ≤ 3 / 2) hEQC
    (by push_cast; exact hPKER) n hn D hfree x hx_nn hx_sum

/-- Immediate `G2-T1` corollary: `EQC(2) + PKER(4, 1) ⇒ LiteralAllQCH 4`. -/
theorem eqc2_and_pker_implies_literalCH4
    (hEQC : UnweightedEulerianEQC2 4) (hPKER : PKER 4 1) : LiteralAllQCH 4 := by
  refine qfree4_e1_le_zero_implies_literalCH4 fun n hn D hfree x hx_nn hx_sum => ?_
  simpa using eqc2_and_pker_implies_mC_nonpos (by omega) (by norm_num : (1 : ℚ) ≤ 1) hEQC
    (by push_cast; exact hPKER) n hn D hfree x hx_nn hx_sum

/-- **Theorem `G2-T1(1B)` (Unconditional Weighted `PKER(c)` on ALL Tournaments, `∀ c ≠ 0`):** -/
theorem pker_tournaments {_Q : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ∀ (n : ℕ) (D : OrientedDigraph n),
      (∀ i j : Fin n, i ≠ j → D.adj i j = true ∨ D.adj j i = true) →
      ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (D.eLambdaMat c).mulVec w = 0 →
        ∀ i, ((D.adjMat - D.adjMat.transpose).mulVec w) i = 0 := by
  intro n D htourn w hw_pos hM
  have hE_nn : ∀ i j : Fin n, 0 ≤ D.symCoreMat i j := fun i j => by
    simp only [OrientedDigraph.symCoreMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hA : D.adjMat i i = 0 := by simp [OrientedDigraph.adjMat, D.irrefl]
      have hH : D.twoBallMat i i = 0 := by
        simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
        have hf : D.cumBall 2 i i = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp h
          exact D.not_hasDirectedCycleLe_two ⟨t, h1, h2, i, hw⟩
        simp [hf]
      simp [hA, hH]
    · have h1 := D.twoBallMat_le_one i j
      have h2 := D.twoBallMat_le_one j i
      rcases htourn i j hij with h | h
      · have ha1 : D.adjMat i j = 1 := by simp [OrientedDigraph.adjMat, h]
        have ha2 : D.adjMat j i = 0 := by simp [OrientedDigraph.adjMat, D.antisymm i j h]
        rw [ha1, ha2]; linarith
      · have ha1 : D.adjMat i j = 0 := by simp [OrientedDigraph.adjMat, D.antisymm j i h]
        have ha2 : D.adjMat j i = 1 := by simp [OrientedDigraph.adjMat, h]
        rw [ha1, ha2]; linarith
  have hquad0 : ∑ i : Fin n, ∑ j : Fin n, w i * D.symCoreMat i j * w j = 0 := by
    have h1 : ∑ i : Fin n, w i * (D.symCoreMat.mulVec w) i = 0 := by
      rw [← eLambdaMat_quad_eq_symCore D c w, hM]; simp
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hE_zero : ∀ i j : Fin n, D.symCoreMat i j = 0 := fun i j => by
    have hall := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hw_pos a).le (hE_nn a b)) (hw_pos b).le)
      |>.mp hquad0
    have hrow := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun b _ => mul_nonneg (mul_nonneg (hw_pos i).le (hE_nn i b)) (hw_pos b).le)
      |>.mp (hall i (Finset.mem_univ i))
    have hij : w i * D.symCoreMat i j * w j = 0 := hrow j (Finset.mem_univ j)
    have hmul : w i * w j * D.symCoreMat i j = 0 := by linarith
    have hpos_ij : 0 < w i * w j := mul_pos (hw_pos i) (hw_pos j)
    exact (mul_eq_zero.mp hmul).resolve_left hpos_ij.ne'
  intro i
  have hi := congrFun hM i
  simp only [OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  have hEw0 : (D.symCoreMat.mulVec w) i = 0 := by
    simp [Matrix.mulVec, dotProduct, hE_zero]
  rw [hEw0, zero_add] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc

/-- **Theorem `G2-T1(1B)` (Unconditional Weighted `PKER(c)` on ALL Finite DAGs, `∀ c ≥ 1`):** -/
theorem pker_dags {c : ℝ} (hc : 1 ≤ c) :
    ∀ (n : ℕ) (D : OrientedDigraph n), D.IsAcyclic →
      ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (D.eLambdaMat c).mulVec w = 0 →
        ∀ i, ((D.adjMat - D.adjMat.transpose).mulVec w) i = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D hacyc w hw_pos hM
    by_cases hn0 : n = 0
    · intro i; exact False.elim (by have := i.isLt; omega)
    have hsink_ex : ∃ s : Fin n, ∀ j : Fin n, D.adj s j = false := by
      by_contra hall; push Not at hall
      have hdeg : ∀ v ∈ (Finset.univ : Finset (Fin n)), ∃ u ∈ Finset.univ, D.adj v u = true :=
        fun v _ => by
          obtain ⟨u, hu⟩ := hall v
          exact ⟨u, Finset.mem_univ _, Bool.eq_true_of_not_eq_false hu⟩
      obtain ⟨t, ht1, _, v, hcyc⟩ :=
        exists_cycle_of_min_outdeg_pos D Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hdeg
      exact hacyc t ht1 v hcyc
    obtain ⟨s, hs⟩ := hsink_ex
    -- Row `s` of `M(c) w = 0` forces `d_s^- = 0`, so `s` is completely isolated!
    have hs_in : ∀ j : Fin n, D.adj j s = false := by
      have hMs : (D.eLambdaMat c).mulVec w s = 0 := congrFun hM s
      have hent : ∀ j : Fin n, D.eLambdaMat c s j =
          -(c - 1) * D.adjMat j s - (1 / 2 : ℝ) * D.twoBallMat j s := fun j => by
        rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
        have hAs : D.adjMat s j = 0 := by simp [OrientedDigraph.adjMat, hs j]
        have hHs : D.twoBallMat s j = 0 := by
          simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
          have hf : D.cumBall 2 s j = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨t, h1, _, hw⟩ := (D.cumBall_eq_true_iff 2 s j).mp h
            cases t with
            | zero => omega
            | succ _ => obtain ⟨z, hsz, _⟩ := hw; rw [hs z] at hsz; cases hsz
          simp [hf]
        rw [hAs, hHs]; ring
      have hle : ∀ j : Fin n, D.eLambdaMat c s j * w j ≤ 0 := fun j => by
        rw [hent j]
        have ha : 0 ≤ D.adjMat j s := by simp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
        have hb : 0 ≤ D.twoBallMat j s := by simp [OrientedDigraph.twoBallMat]; split_ifs <;> norm_num
        have h1 : -(c - 1) * D.adjMat j s - 1 / 2 * D.twoBallMat j s ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg h1 (hw_pos j).le
      have hall0 := Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) (fun j _ => hle j) |>.mp hMs
      intro j
      by_contra hne
      have hjs : D.adj j s = true := Bool.eq_true_of_not_eq_false hne
      have hAj : D.adjMat j s = 1 := by simp [OrientedDigraph.adjMat, hjs]
      have hHj : D.twoBallMat j s = 1 := by
        simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
        have ht : D.cumBall 2 j s = true := (D.cumBall_eq_true_iff 2 j s).mpr ⟨1, le_rfl, by omega, ⟨s, hjs, rfl⟩⟩
        simp [ht]
      have hzero := hall0 j (Finset.mem_univ j)
      rw [hent j, hAj, hHj] at hzero
      nlinarith [hw_pos j]
    -- Delete isolated vertex `s` and apply IH to `D \ {s}`!
    let S : Finset (Fin n) := Finset.univ.erase s
    have hSc : S.card = n - 1 := by simp [S]
    let eS : Fin (n - 1) ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hSc])).symm
    let emb : Fin (n - 1) → Fin n := fun a => (eS a).val
    let D' : OrientedDigraph (n - 1) := inducedDigraph D emb
    have hD'_acyc : D'.IsAcyclic := fun t ht1 a hw =>
      hacyc t ht1 (emb a) (inducedDigraph_hasWalk D emb t a a hw)
    have hball_eq : ∀ a b : Fin (n - 1), D'.cumBall 2 a b = D.cumBall 2 (emb a) (emb b) := fun a b => by
      apply Bool.eq_iff_iff.mpr; rw [D'.cumBall_two_eq_true_iff, D.cumBall_two_eq_true_iff]
      constructor
      · rintro (h1 | ⟨z, haz, y, hzy, hyb⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨emb z, haz, emb y, hzy, congrArg emb hyb⟩
      · rintro (h1 | ⟨z, haz, y, hzy, hyb⟩)
        · exact Or.inl h1
        · change y = emb b at hyb; subst y
          have hz_ne : z ≠ s := fun heq => by subst heq; rw [hs_in (emb a)] at haz; cases haz
          let z' : Fin (n - 1) := eS.symm ⟨z, Finset.mem_erase.mpr ⟨hz_ne, Finset.mem_univ z⟩⟩
          have hz' : emb z' = z := congrArg Subtype.val (eS.apply_symm_apply _)
          exact Or.inr ⟨z', by simpa [D', inducedDigraph, hz'] using haz,
            b, by simpa [D', inducedDigraph, hz'] using hzy, rfl⟩
    have hM' : (D'.eLambdaMat c).mulVec (fun a => w (emb a)) = 0 := by
      ext a
      have ha_eq := congrFun hM (emb a)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at ha_eq ⊢
      have hent_eq : ∀ b : Fin (n - 1), D'.eLambdaMat c a b = D.eLambdaMat c (emb a) (emb b) := fun b => by
        rw [← pencilMat2D_zero_eq_eLambdaMat, ← pencilMat2D_zero_eq_eLambdaMat,
          pencilMat2D_apply, pencilMat2D_apply]
        have h1 : D'.twoBallMat a b = D.twoBallMat (emb a) (emb b) := by
          simp only [OrientedDigraph.twoBallMat, Matrix.of_apply, hball_eq a b]
        have h2 : D'.twoBallMat b a = D.twoBallMat (emb b) (emb a) := by
          simp only [OrientedDigraph.twoBallMat, Matrix.of_apply, hball_eq b a]
        rw [h1, h2]; rfl
      simp_rw [hent_eq]
      rw [← ha_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      have hs0 : D.eLambdaMat c (emb a) s = 0 := by
        rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]
        have hA1 : D.adjMat (emb a) s = 0 := by simp [OrientedDigraph.adjMat, hs_in]
        have hA2 : D.adjMat s (emb a) = 0 := by simp [OrientedDigraph.adjMat, hs]
        have hH1 : D.twoBallMat (emb a) s = 0 := by
          simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
          have hf : D.cumBall 2 (emb a) s = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 (emb a) s).mp h
            interval_cases t
            · rcases hw with ⟨z, hz1, hz2⟩; change z = s at hz2; subst z; rw [hs_in] at hz1; cases hz1
            · rcases hw with ⟨z, _, y, hy1, hy2⟩; change y = s at hy2; subst y; rw [hs_in] at hy1; cases hy1
          simp [hf]
        have hH2 : D.twoBallMat s (emb a) = 0 := by
          simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
          have hf : D.cumBall 2 s (emb a) = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨t, h1, _, hw⟩ := (D.cumBall_eq_true_iff 2 s (emb a)).mp h
            cases t with
            | zero => omega
            | succ _ => obtain ⟨z, hz1, _⟩ := hw; rw [hs] at hz1; cases hz1
          simp [hf]
        rw [hA1, hA2, hH1, hH2]; ring
      rw [hs0, zero_mul, zero_add]
      exact (Equiv.sum_comp eS (fun p : ↥S => D.eLambdaMat c (emb a) p.val * w p.val)).trans
        (Finset.sum_coe_sort S (fun x => D.eLambdaMat c (emb a) x * w x))
    have hIH := ih (n - 1) (by omega) D' hD'_acyc (fun a => w (emb a)) (fun a => hw_pos (emb a)) hM'
    intro i
    by_cases his : i = s
    · subst his; simp [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, hs, hs_in]
    · let a : Fin (n - 1) := eS.symm ⟨i, Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩⟩
      have ha : emb a = i := congrArg Subtype.val (eS.apply_symm_apply _)
      have h0 := hIH a
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
        OrientedDigraph.adjMat, Matrix.of_apply, D', inducedDigraph] at h0 ⊢
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      simp only [hs i, hs_in i, Bool.false_eq_true, ↓reduceIte, sub_self, zero_mul, zero_add]
      rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
      simpa [emb, ha] using h0

/-- **Theorem `C1-1(b)` (Unconditional `PKER(c)` on ALL `d`-Out-Regular `QFree(d)` Digraphs,
    `∀ d ≥ 2, ∀ c ≥ d / 2`):**
    Includes **3-out-regular `QFree(3)` at `CH(3)` (`c = 3/2`)** and **2-out-regular `QFree(2)`
    at `CH(4)` (`c = 1`)**! -/
theorem pker_dOutRegular_qfree_d {n d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : (d : ℝ) / 2 ≤ c)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe d)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  have hc1 : 1 ≤ c := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  -- Step 1: Every vertex has `|B_2^+(v)| ≥ 2 * d` (sink in acyclic `D[O(v)]`).
  have hbO_ge : ∀ v : Fin n, 2 * d ≤ (D.kOutBall 2 v).card := fun v => by
    have hsink : ∃ u ∈ D.outNbrs v, ∀ w ∈ D.outNbrs v, D.adj u w = false := by
      by_contra hall; push Not at hall
      have hdeg : ∀ u ∈ D.outNbrs v, ∃ w ∈ D.outNbrs v, D.adj u w = true := fun u hu => by
        obtain ⟨w, hw, huw⟩ := hall u hu; exact ⟨w, hw, Bool.eq_true_of_not_eq_false huw⟩
      have hne : (D.outNbrs v).Nonempty := Finset.card_pos.mp (by rw [hreg v]; omega)
      obtain ⟨t, ht1, htd, x, hcyc⟩ := exists_cycle_of_min_outdeg_pos D (D.outNbrs v) hne hdeg
      exact hfree ⟨t, ht1, htd.trans (by rw [hreg v]), x, hcyc⟩
    obtain ⟨u, huO, hsink_u⟩ := hsink
    have hdisj : Disjoint (D.outNbrs v) (D.outNbrs u) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have h := hsink_u w hw1; rw [(Finset.mem_filter.mp hw2).2] at h; cases h
    have hsub : D.outNbrs v ∪ D.outNbrs u ⊆ D.kOutBall 2 v := fun w hw => by
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 v w).mpr
          ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp h1).2, rfl⟩⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 v w).mpr
          ⟨2, by omega, le_rfl, ⟨u, (Finset.mem_filter.mp huO).2, w, (Finset.mem_filter.mp h2).2, rfl⟩⟩⟩
    have hc_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hreg v, hreg u] at hc_le; omega
  -- Step 2: Row identity `h⁺(v) + h⁻(v) = 2(c + 1) d - 2(c - 1) d⁻(v)` forces `h⁺(v) = 2d` everywhere!
  have hrow : ∀ v : Fin n, ((D.kOutBall 2 v).card : ℝ) + ((D.kInBall 2 v).card : ℝ) =
      2 * (c + 1) * (d : ℝ) - 2 * (c - 1) * ((D.inNbrs v).card : ℝ) := fun v => by
    have h := congrFun hM v
    rw [eLambdaMat_mulVec_ones, hreg v, Pi.zero_apply] at h; linarith
  have hsum_d : ∑ v : Fin n, (D.inNbrs v).card = d * n := by
    have h1 : ∑ v : Fin n, (D.inNbrs v).card = ∑ v : Fin n, (D.outNbrs v).card := by
      simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
    rw [h1]; simp [hreg, mul_comm]
  have hsum_h : ∑ v : Fin n, (D.kInBall 2 v).card = ∑ v : Fin n, (D.kOutBall 2 v).card := by
    simp only [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, Finset.card_filter]; exact Finset.sum_comm
  have hbO_sum : ∑ v : Fin n, (D.kOutBall 2 v).card = 2 * d * n := by
    have htot := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hrow v
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    have hsd : ∑ v : Fin n, ((D.inNbrs v).card : ℝ) = (d : ℝ) * (n : ℝ) := by exact_mod_cast hsum_d
    have hsh : ∑ v : Fin n, ((D.kInBall 2 v).card : ℝ) = ∑ v : Fin n, ((D.kOutBall 2 v).card : ℝ) := by
      exact_mod_cast hsum_h
    rw [← Finset.mul_sum, hsh, hsd] at htot
    have hR : ∑ v : Fin n, ((D.kOutBall 2 v).card : ℝ) = 2 * (d : ℝ) * (n : ℝ) := by linarith
    exact_mod_cast hR
  have hbO_eq : ∀ v : Fin n, (D.kOutBall 2 v).card = 2 * d := fun v => by
    have heq : ∑ u : Fin n, 2 * d = ∑ u : Fin n, (D.kOutBall 2 u).card := by
      rw [hbO_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    exact ((Finset.sum_eq_sum_iff_of_le (fun u _ => hbO_ge u)).mp heq v (Finset.mem_univ v)).symm
  have hbI_eq : ∀ v : Fin n, ((D.kInBall 2 v).card : ℝ) =
      2 * c * (d : ℝ) - 2 * (c - 1) * ((D.inNbrs v).card : ℝ) := fun v => by
    have h := hrow v; rw [hbO_eq v] at h; push_cast at h; linarith
  -- Step 3: If non-Eulerian, pick `v` maximizing `k = d⁻(v) ≥ d + 1`; strict 2-in-shell `|Y| ≤ 1` contradicts!
  by_contra hnot_eul
  have hex_gt : ∃ v : Fin n, d + 1 ≤ (D.inNbrs v).card := by
    by_contra hall; push Not at hall
    have hle : ∀ u : Fin n, (D.inNbrs u).card ≤ d := fun u => by have := hall u; omega
    have heq : ∑ u : Fin n, (D.inNbrs u).card = ∑ _u : Fin n, d := by
      rw [hsum_d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hall_eq := (Finset.sum_eq_sum_iff_of_le (fun u _ => hle u)).mp heq
    exact hnot_eul fun u => by rw [hreg u, hall_eq u (Finset.mem_univ u)]
  obtain ⟨v0, hv0⟩ := hex_gt
  obtain ⟨v, _, hmax⟩ := (Finset.univ : Finset (Fin n)).exists_max_image
    (fun u => (D.inNbrs u).card) ⟨v0, Finset.mem_univ _⟩
  set k : ℕ := (D.inNbrs v).card
  have hk_ge : d + 1 ≤ k := hv0.trans (hmax v0 (Finset.mem_univ _))
  let Y : Finset (Fin n) := D.kInBall 2 v \ D.inNbrs v
  have hI_sub : D.inNbrs v ⊆ D.kInBall 2 v := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 w v).mpr
      ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
  have hY_le1 : Y.card ≤ 1 := by
    have h1 := hbI_eq v
    have hkR : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hcard : ((D.kInBall 2 v).card : ℝ) = (k : ℝ) + (Y.card : ℝ) := by
      have hsub_eq := Finset.card_sdiff_add_card_eq_card hI_sub
      exact_mod_cast (by change Y.card + k = (D.kInBall 2 v).card at hsub_eq; omega : (D.kInBall 2 v).card = k + Y.card)
    have hY_R : (Y.card : ℝ) ≤ 1 := by nlinarith
    have : (Y.card : ℝ) < 2 := by linarith
    have : Y.card < 2 := by exact_mod_cast this
    omega
  -- Pick `x ∈ I(v)` with no in-neighbor in `Y`.
  have hx_ex : ∃ x ∈ D.inNbrs v, ∀ y ∈ Y, D.adj y x = false := by
    by_cases hY0 : Y.card = 0
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (D.inNbrs v).card)
      exact ⟨x, hx, fun y hy => False.elim (Finset.notMem_empty y (Finset.card_eq_zero.mp hY0 ▸ hy))⟩
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : Y.card = 1)
      have hcard_lt : (D.outNbrs y).card < (D.inNbrs v).card := by rw [hreg y]; omega
      obtain ⟨x, hxI, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      refine ⟨x, hxI, fun y' hy' => ?_⟩
      rw [hy, Finset.mem_singleton] at hy'; subst hy'
      exact Bool.eq_false_iff.mpr fun h => hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨x, hxI, hno_Yx⟩ := hx_ex
  have hxv : D.adj x v = true := (Finset.mem_filter.mp hxI).2
  have hIx_sub : D.inNbrs x ⊆ (D.inNbrs v).erase x := fun z hz => by
    have hzx : D.adj z x = true := (Finset.mem_filter.mp hz).2
    have hzx_ne : z ≠ x := fun heq => by subst heq; rw [D.irrefl] at hzx; cases hzx
    have hz_ball : z ∈ D.kInBall 2 v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 z v).mpr ⟨2, by omega, le_rfl, ⟨x, hzx, v, hxv, rfl⟩⟩⟩
    have hz_notY : z ∉ Y := fun hzY => by rw [hno_Yx z hzY] at hzx; cases hzx
    have hzI : z ∈ D.inNbrs v := by
      by_contra hni; exact hz_notY (Finset.mem_sdiff.mpr ⟨hz_ball, hni⟩)
    exact Finset.mem_erase.mpr ⟨hzx_ne, hzI⟩
  have hdx_lt : (D.inNbrs x).card < k := by
    have hc_le := Finset.card_le_card hIx_sub
    have he := Finset.card_erase_add_one hxI
    omega
  have hBx_sub : D.kInBall 2 x ⊆ (D.kInBall 2 v).erase x := fun w hw => by
    obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 2 w x).mp (Finset.mem_filter.mp hw).2
    have hwx_ne : w ≠ x := fun heq => by
      subst heq; exact D.not_hasDirectedCycleLe_two ⟨t, h1, h2, w, hwk⟩
    refine Finset.mem_erase.mpr ⟨hwx_ne, ?_⟩
    interval_cases t
    · rcases hwk with ⟨z, hwz, hzx⟩; change z = x at hzx; subst z
      exact hI_sub (Finset.mem_erase.mp (hIx_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩))).2
    · rcases hwk with ⟨z, hwz, y, hzy, hyx⟩; change y = x at hyx; subst y
      have hzv : D.adj z v = true := (Finset.mem_filter.mp
        (Finset.mem_erase.mp (hIx_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy⟩))).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 w v).mpr ⟨2, by omega, le_rfl, ⟨z, hwz, v, hzv, rfl⟩⟩⟩
  have hBx_lt : (D.kInBall 2 x).card < (D.kInBall 2 v).card := by
    have hc_le := Finset.card_le_card hBx_sub
    have he := Finset.card_erase_add_one (hI_sub hxI)
    omega
  have hge_R : ((D.kInBall 2 v).card : ℝ) ≤ ((D.kInBall 2 x).card : ℝ) := by
    rw [hbI_eq v, hbI_eq x]
    have : ((D.inNbrs x).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdx_lt.le
    nlinarith
  have hlt_R : ((D.kInBall 2 x).card : ℝ) < ((D.kInBall 2 v).card : ℝ) := by exact_mod_cast hBx_lt
  linarith

/-- Specialization of `C1-1(b)` to **3-out-regular `QFree(3)` at `CH(3)` (`c = 3/2`)**. -/
theorem pker_3OutRegular_qfree3_ch3 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (hreg : ∀ v : Fin n, (D.outNbrs v).card = 3)
    (hM : (D.eLambdaMat (3 / 2)).mulVec (fun _ => 1) = 0) : D.IsEulerian :=
  pker_dOutRegular_qfree_d (by omega) (by norm_num) D hfree hreg hM

/-- Specialization of `C1-1(b)` to **2-out-regular `QFree(2)` at `CH(4)` (`c = 1`)**. -/
theorem pker_2OutRegular_qfree2_ch4 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 2) (hreg : ∀ v : Fin n, (D.outNbrs v).card = 2)
    (hM : (D.eLambdaMat 1).mulVec (fun _ => 1) = 0) : D.IsEulerian :=
  pker_dOutRegular_qfree_d (by omega) (by norm_num) D hfree hreg hM

/-- **Theorem `C1-1(a)` (Unconditional `PKER(c)` on ALL `Δ⁺ ≤ 2` `QFree(2)` Digraphs, `∀ c ≥ 1`):** -/
theorem pker_maxDegOut2 {n : ℕ} {c : ℝ} (hc : 1 ≤ c) (D : OrientedDigraph n)
    (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ 2)
    (hM : (D.eLambdaMat c).mulVec (fun _ => 1) = 0) :
    D.IsEulerian := by
  have hrow : ∀ v : Fin n, ((D.kOutBall 2 v).card : ℝ) + ((D.kInBall 2 v).card : ℝ) =
      2 * (c + 1) * ((D.outNbrs v).card : ℝ) - 2 * (c - 1) * ((D.inNbrs v).card : ℝ) := fun v => by
    have h := congrFun hM v; rw [eLambdaMat_mulVec_ones, Pi.zero_apply] at h; linarith
  have hI_le_bI : ∀ v : Fin n, (D.inNbrs v).card ≤ (D.kInBall 2 v).card := fun v =>
    Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 w v).mpr ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
  have hO_le_bO : ∀ v : Fin n, (D.outNbrs v).card ≤ (D.kOutBall 2 v).card := fun v =>
    Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 v w).mpr ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
  have hbO_le_3d : ∀ v : Fin n, (D.kOutBall 2 v).card ≤ 3 * (D.outNbrs v).card := fun v => by
    have hsub : D.kOutBall 2 v ⊆ D.outNbrs v ∪ (D.outNbrs v).biUnion D.outNbrs := fun w hw => by
      obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff 2 v w).mp (Finset.mem_filter.mp hw).2
      interval_cases t
      · rcases hwk with ⟨z, hvz, hzw⟩; change z = w at hzw; subst z
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩)
      · rcases hwk with ⟨z, hvz, y, hzy, hyw⟩; change y = w at hyw; subst y
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy⟩⟩)
    calc (D.kOutBall 2 v).card
        ≤ (D.outNbrs v).card + ((D.outNbrs v).biUnion D.outNbrs).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ (D.outNbrs v).card + ∑ z ∈ D.outNbrs v, (D.outNbrs z).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (D.outNbrs v).card + ∑ _z ∈ D.outNbrs v, 2 :=
            Nat.add_le_add_left (Finset.sum_le_sum fun z _ => hmax z) _
      _ = 3 * (D.outNbrs v).card := by simp; ring
  -- Step 1: `d⁺(v) = 0 ⇒ d⁻(v) = 0`, and `d⁺(v) ≥ 1 ⇒ d⁻(v) ≥ 1`.
  have hd0_iff : ∀ v : Fin n, (D.outNbrs v).card = 0 ↔ (D.inNbrs v).card = 0 := fun v => by
    constructor
    · intro hd0
      have hr := hrow v; rw [hd0] at hr; push_cast at hr
      have hbO0 : (D.kOutBall 2 v).card = 0 := Nat.le_zero.mp (by have := hbO_le_3d v; omega)
      have hbI : ((D.inNbrs v).card : ℝ) ≤ ((D.kInBall 2 v).card : ℝ) := by exact_mod_cast hI_le_bI v
      rw [hbO0] at hr; push_cast at hr
      have h0 : ((D.inNbrs v).card : ℝ) = 0 := by nlinarith
      exact_mod_cast h0
    · intro hl0
      by_contra hne
      have hd1 : 1 ≤ (D.outNbrs v).card := Nat.pos_of_ne_zero hne
      have hr := hrow v; rw [hl0] at hr; push_cast at hr
      have hbO : ((D.kOutBall 2 v).card : ℝ) ≤ 3 * ((D.outNbrs v).card : ℝ) := by exact_mod_cast hbO_le_3d v
      have hbI0 : (D.kInBall 2 v).card = 0 := by
        rw [Finset.card_eq_zero]; ext w
        simp only [OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
          OrientedDigraph.cumBall_eq_true_iff, Finset.notMem_empty, iff_false]
        rintro ⟨t, h1, h2, hwk⟩
        have hbad : ∀ z, D.adj z v = false := fun z =>
          Bool.eq_false_iff.mpr fun hzv => by
            have hmem : z ∈ D.inNbrs v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv⟩
            have hpos := Finset.card_pos.mpr ⟨z, hmem⟩
            omega
        interval_cases t
        · rcases hwk with ⟨z, hwz, hzv⟩; change z = v at hzv; subst z; rw [hbad] at hwz; cases hwz
        · rcases hwk with ⟨_, _, y, hyv, hy⟩; change y = v at hy; subst y; rw [hbad] at hyv; cases hyv
      rw [hbI0] at hr; push_cast at hr
      have hdR : (1 : ℝ) ≤ ((D.outNbrs v).card : ℝ) := by exact_mod_cast hd1
      nlinarith
  -- Step 2: Every vertex with `d⁺(u) = 1` has `d⁻(u) = 1` and its unique out-neighbor has `d⁺ = 1`!
  have hd1_in1 : ∀ u : Fin n, (D.outNbrs u).card = 1 →
      (D.inNbrs u).card = 1 ∧ (D.kOutBall 2 u).card = 2 ∧
      ∀ v ∈ D.outNbrs u, (D.outNbrs v).card = 1 := fun u hu1 => by
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hu1
    have hv_mem : v ∈ D.outNbrs u := hv_eq.symm ▸ Finset.mem_singleton_self v
    have huv : D.adj u v = true := (Finset.mem_filter.mp hv_mem).2
    have hdv_pos : 1 ≤ (D.outNbrs v).card := by
      by_contra h0; push Not at h0
      have hl0 := (hd0_iff v).mp (by omega)
      have : 1 ≤ (D.inNbrs v).card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
      omega
    obtain ⟨w, hwO⟩ := Finset.card_pos.mp hdv_pos
    have hvw : D.adj v w = true := (Finset.mem_filter.mp hwO).2
    have hwu : w ≠ u := fun heq => by rw [heq] at hvw; have := D.antisymm u v huv; rw [this] at hvw; cases hvw
    have hvw_ne_v : w ≠ v := fun heq => by subst heq; rw [D.irrefl] at hvw; cases hvw
    have hvu_ne : v ≠ u := fun heq => by subst heq; rw [D.irrefl] at huv; cases huv
    have hbO_ge2 : 2 ≤ (D.kOutBall 2 u).card := by
      have hsub : ({v, w} : Finset (Fin n)) ⊆ D.kOutBall 2 u := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u z).mpr
            ⟨1, le_rfl, by omega, ⟨z, huv, rfl⟩⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u z).mpr
            ⟨2, by omega, le_rfl, ⟨v, huv, z, hvw, rfl⟩⟩⟩
      simpa [Finset.card_pair hvw_ne_v.symm] using Finset.card_le_card hsub
    have hlu_pos : 1 ≤ (D.inNbrs u).card := by
      by_contra h0; push Not at h0; have := (hd0_iff u).mpr (by omega); omega
    have hlu_eq1 : (D.inNbrs u).card = 1 := by
      have hr := hrow u; rw [hu1] at hr; push_cast at hr
      have hbO_R : (2 : ℝ) ≤ ((D.kOutBall 2 u).card : ℝ) := by exact_mod_cast hbO_ge2
      have hbI_R : ((D.inNbrs u).card : ℝ) ≤ ((D.kInBall 2 u).card : ℝ) := by exact_mod_cast hI_le_bI u
      by_cases hc1 : c = 1
      · subst hc1
        have hsum4 : (D.kOutBall 2 u).card + (D.kInBall 2 u).card = 4 := by
          have : ((D.kOutBall 2 u).card : ℝ) + ((D.kInBall 2 u).card : ℝ) = 4 := by linarith
          exact_mod_cast this
        have hle2 : (D.inNbrs u).card ≤ 2 := by have := hI_le_bI u; omega
        by_contra hne1
        have hlu2 : (D.inNbrs u).card = 2 := by omega
        have hbI2 : (D.kInBall 2 u).card = 2 := by have := hI_le_bI u; omega
        have hBeq : D.kInBall 2 u = D.inNbrs u := (Finset.eq_of_subset_of_card_le
          (fun z hz => by
            have hzu : D.adj z u = true := (Finset.mem_filter.mp hz).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 z u).mpr
              ⟨1, le_rfl, by omega, ⟨u, hzu, rfl⟩⟩⟩) (by omega)).symm
        obtain ⟨x1, x2, hx12, hset⟩ := Finset.card_eq_two.mp hlu2
        have hx1_pos : 1 ≤ (D.inNbrs x1).card := by
          by_contra h0; push Not at h0
          have := (hd0_iff x1).mpr (by omega)
          have h1 : x1 ∈ D.inNbrs u := by rw [hset]; simp
          have : 1 ≤ (D.outNbrs x1).card := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩⟩
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hx1_pos
        have hyx1 : D.adj y x1 = true := (Finset.mem_filter.mp hy).2
        have hx1u : D.adj x1 u = true := (Finset.mem_filter.mp (by rw [hset]; simp : x1 ∈ D.inNbrs u)).2
        have hyB : y ∈ D.inNbrs u := by
          rw [← hBeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff 2 y u).mpr ⟨2, by omega, le_rfl, ⟨x1, hyx1, u, hx1u, rfl⟩⟩⟩
        rw [hset] at hyB
        rcases Finset.mem_insert.mp hyB with hy1 | hy2
        · rw [hy1, D.irrefl] at hyx1; cases hyx1
        · rw [Finset.mem_singleton.mp hy2] at hyx1
          have hx2_pos : 1 ≤ (D.inNbrs x2).card := by
            by_contra h0; push Not at h0
            have := (hd0_iff x2).mpr (by omega)
            have h1 : x2 ∈ D.inNbrs u := by rw [hset]; simp
            have : 1 ≤ (D.outNbrs x2).card := Finset.card_pos.mpr
              ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩⟩
            omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hx2_pos
          have hzx2 : D.adj z x2 = true := (Finset.mem_filter.mp hz).2
          have hx2u : D.adj x2 u = true := (Finset.mem_filter.mp (by rw [hset]; simp : x2 ∈ D.inNbrs u)).2
          have hzB : z ∈ D.inNbrs u := by
            rw [← hBeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff 2 z u).mpr ⟨2, by omega, le_rfl, ⟨x2, hzx2, u, hx2u, rfl⟩⟩⟩
          rw [hset] at hzB
          rcases Finset.mem_insert.mp hzB with hz1 | hz2
          · rw [hz1] at hzx2; have := D.antisymm x2 x1 hyx1; rw [this] at hzx2; cases hzx2
          · rw [Finset.mem_singleton.mp hz2, D.irrefl] at hzx2; cases hzx2
      · have hc_gt : 1 < c := lt_of_le_of_ne hc (Ne.symm hc1)
        by_contra hne1
        have hlu2 : (2 : ℝ) ≤ ((D.inNbrs u).card : ℝ) := by exact_mod_cast (by omega : 2 ≤ (D.inNbrs u).card)
        nlinarith
    have hbO_eq2 : (D.kOutBall 2 u).card = 2 := by
      have hr := hrow u; rw [hu1, hlu_eq1] at hr; push_cast at hr
      have hbI1 : (1 : ℝ) ≤ ((D.kInBall 2 u).card : ℝ) := by
        exact_mod_cast (by have := hI_le_bI u; omega : 1 ≤ (D.kInBall 2 u).card)
      have hle3 : ((D.kOutBall 2 u).card : ℝ) ≤ 3 := by linarith
      have : (D.kOutBall 2 u).card < 3 := by
        -- Wait: from `hrow u`, `h^+ + h^- = 4`! And `h^- ≥ 1` gives `h^+ ≤ 3`; we need `h^- ≥ 2`!
        -- Prove `h^- ≥ 2` directly from `d⁻(u) = 1` and `δ⁻ ≥ 1` + no digons!
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hlu_eq1
        have hx_mem : x ∈ D.inNbrs u := hx_eq.symm ▸ Finset.mem_singleton_self x
        have hxu : D.adj x u = true := (Finset.mem_filter.mp hx_mem).2
        have hlx_pos : 1 ≤ (D.inNbrs x).card := by
          by_contra h0; push Not at h0
          have := (hd0_iff x).mpr (by omega)
          have : 1 ≤ (D.outNbrs x).card := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hlx_pos
        have hzx : D.adj z x = true := (Finset.mem_filter.mp hz).2
        have hzx_ne : z ≠ x := fun heq => by subst heq; rw [D.irrefl] at hzx; cases hzx
        have hsub : ({x, z} : Finset (Fin n)) ⊆ D.kInBall 2 u := fun y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 y u).mpr
              ⟨1, le_rfl, by omega, ⟨u, hxu, rfl⟩⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 y u).mpr
              ⟨2, by omega, le_rfl, ⟨x, hzx, u, hxu, rfl⟩⟩⟩
        have hbI2 : 2 ≤ (D.kInBall 2 u).card := by
          simpa [Finset.card_pair hzx_ne.symm] using Finset.card_le_card hsub
        have hbI2R : (2 : ℝ) ≤ ((D.kInBall 2 u).card : ℝ) := by exact_mod_cast hbI2
        have : ((D.kOutBall 2 u).card : ℝ) ≤ 2 := by linarith
        exact_mod_cast (show ((D.kOutBall 2 u).card : ℝ) < 3 by linarith)
      omega
    refine ⟨hlu_eq1, hbO_eq2, fun v' hv' => ?_⟩
    rw [hv_eq, Finset.mem_singleton] at hv'; rw [hv']
    have hsub : insert v (D.outNbrs v) ⊆ D.kOutBall 2 u := fun z hz => by
      rcases Finset.mem_insert.mp hz with hzv | hzO
      · rw [hzv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u v).mpr
          ⟨1, le_rfl, by omega, ⟨v, huv, rfl⟩⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u z).mpr
          ⟨2, by omega, le_rfl, ⟨v, huv, z, (Finset.mem_filter.mp hzO).2, rfl⟩⟩⟩
    have hv_not : v ∉ D.outNbrs v := fun hm => by
      have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this
    have hc_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not, hbO_eq2] at hc_le
    omega
  -- Step 3: Restrict to `S = {v : d⁺(v) = 2}` — it is a disconnected 2-out-regular `QFree(2)` digraph!
  let S : Finset (Fin n) := Finset.univ.filter fun v => (D.outNbrs v).card = 2
  -- Clean exact proof that `S1 = {v : d⁺(v) = 1}` is completely disconnected from `S`!
  let S1 : Finset (Fin n) := Finset.univ.filter fun v => (D.outNbrs v).card = 1
  have he_S1_out : ∀ v ∈ S1, ∀ w : Fin n, D.adj v w = true → w ∈ S1 := fun v hv w hvw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd1_in1 v (Finset.mem_filter.mp hv).2).2.2 w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)⟩
  have hS1_cut : ∑ v ∈ S1, ∑ w ∈ S1ᶜ, (if D.adj v w = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w hw => by
      simp [Bool.eq_false_iff.mpr fun hvw => (Finset.mem_compl.mp hw) (he_S1_out v hv w hvw)]
  have hS1_in_deg : ∑ v ∈ S1, (D.inNbrs v).card = ∑ v ∈ S1, (D.outNbrs v).card :=
    Finset.sum_congr rfl fun v hv => by
      rw [(Finset.mem_filter.mp hv).2, (hd1_in1 v (Finset.mem_filter.mp hv).2).1]
  have hS1_in_cut : ∑ w ∈ S1ᶜ, ∑ v ∈ S1, (if D.adj w v = true then 1 else 0) = 0 := by
    have ho : ∑ v ∈ S1, (D.outNbrs v).card =
        (∑ v ∈ S1, ∑ w ∈ S1, if D.adj v w = true then 1 else 0) +
        ∑ v ∈ S1, ∑ w ∈ S1ᶜ, if D.adj v w = true then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        rw [OrientedDigraph.outNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl S1]
    have hi : ∑ v ∈ S1, (D.inNbrs v).card =
        (∑ v ∈ S1, ∑ w ∈ S1, if D.adj w v = true then 1 else 0) +
        ∑ v ∈ S1, ∑ w ∈ S1ᶜ, if D.adj w v = true then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        rw [OrientedDigraph.inNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl S1]
    have hSS : ∑ v ∈ S1, ∑ w ∈ S1, (if D.adj v w = true then 1 else 0) =
        ∑ v ∈ S1, ∑ w ∈ S1, (if D.adj w v = true then 1 else 0) := Finset.sum_comm
    have hSC : ∑ v ∈ S1, ∑ w ∈ S1ᶜ, (if D.adj w v = true then 1 else 0) =
        ∑ w ∈ S1ᶜ, ∑ v ∈ S1, (if D.adj w v = true then 1 else 0) := Finset.sum_comm
    omega
  have hno_cross : ∀ u ∈ S, ∀ v : Fin n, D.adj u v = true → v ∈ S := fun u hu v huv => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle := hmax v
    by_cases hv0 : (D.outNbrs v).card = 0
    · have hl0 := (hd0_iff v).mp hv0
      have : 1 ≤ (D.inNbrs v).card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
      omega
    · by_cases hv1 : (D.outNbrs v).card = 1
      · have hvS1 : v ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩
        have huNot : u ∈ S1ᶜ := Finset.mem_compl.mpr fun hm => by
          have := (Finset.mem_filter.mp hm).2; have := (Finset.mem_filter.mp hu).2; omega
        have hle1 : 1 ≤ ∑ w ∈ S1ᶜ, ∑ x ∈ S1, (if D.adj w x = true then 1 else 0) :=
          le_trans (by simp [huv]) <|
            (Finset.single_le_sum (f := fun x => if D.adj u x = true then 1 else 0)
              (fun _ _ => Nat.zero_le _) hvS1).trans
            (Finset.single_le_sum (f := fun w => ∑ x ∈ S1, if D.adj w x = true then 1 else 0)
              (fun _ _ => Nat.zero_le _) huNot)
        omega
      · omega
  have hno_cross_in : ∀ u ∈ S, ∀ v : Fin n, D.adj v u = true → v ∈ S := fun u hu v hvu => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle := hmax v
    by_cases hv0 : (D.outNbrs v).card = 0
    · have : 1 ≤ (D.outNbrs v).card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩⟩
      omega
    · by_cases hv1 : (D.outNbrs v).card = 1
      · have huS1 : u ∈ S1 := he_S1_out v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩) u hvu
        have := (Finset.mem_filter.mp huS1).2; have := (Finset.mem_filter.mp hu).2; omega
      · omega
  -- Apply `C1-1(b)` at `d = 2` to `D[S]`!
  let eS : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let emb : Fin S.card → Fin n := fun a => (eS a).val
  let DS : OrientedDigraph S.card := inducedDigraph D emb
  have hDS_out : ∀ a : Fin S.card, (DS.outNbrs a).card = 2 := fun a => by
    rw [← (Finset.mem_filter.mp (eS a).property).2]
    refine Finset.card_bij (fun b _ => emb b)
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun b1 _ b2 _ heq => eS.injective (Subtype.ext heq))
      (fun v hv => by
        have hvS := hno_cross (emb a) (eS a).property v (Finset.mem_filter.mp hv).2
        refine ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          congrArg Subtype.val (eS.apply_symm_apply _)⟩
        change D.adj (emb a) (emb (eS.symm ⟨v, hvS⟩)) = true
        simpa [emb] using (Finset.mem_filter.mp hv).2)
  have hDS_in : ∀ a : Fin S.card, (DS.inNbrs a).card = (D.inNbrs (emb a)).card := fun a =>
    Finset.card_bij (fun b _ => emb b)
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun b1 _ b2 _ heq => eS.injective (Subtype.ext heq))
      (fun v hv => by
        have hvS := hno_cross_in (emb a) (eS a).property v (Finset.mem_filter.mp hv).2
        refine ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          congrArg Subtype.val (eS.apply_symm_apply _)⟩
        change D.adj (emb (eS.symm ⟨v, hvS⟩)) (emb a) = true
        simpa [emb] using (Finset.mem_filter.mp hv).2)
  have hDS_ballO : ∀ a : Fin S.card, (DS.kOutBall 2 a).card = (D.kOutBall 2 (emb a)).card := fun a =>
    Finset.card_bij (fun b _ => emb b)
      (fun b hb => by
        obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff 2 a b).mp (Finset.mem_filter.mp hb).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 (emb a) (emb b)).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D emb t a b hw⟩⟩)
      (fun b1 _ b2 _ heq => eS.injective (Subtype.ext heq))
      (fun v hv => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 (emb a) v).mp (Finset.mem_filter.mp hv).2
        interval_cases t
        · rcases hw with ⟨z, haz, hzv⟩; change z = v at hzv; subst z
          have hvS := hno_cross (emb a) (eS a).property v haz
          refine ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (DS.cumBall_eq_true_iff 2 a _).mpr ⟨1, le_rfl, by omega, ⟨_, by simpa [DS, inducedDigraph, emb] using haz, rfl⟩⟩⟩,
            congrArg Subtype.val (eS.apply_symm_apply _)⟩
        · rcases hw with ⟨z, haz, y, hzy, hyv⟩; change y = v at hyv; subst y
          have hzS := hno_cross (emb a) (eS a).property z haz
          have hvS := hno_cross z hzS v hzy
          refine ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (DS.cumBall_eq_true_iff 2 a _).mpr ⟨2, by omega, le_rfl,
              ⟨eS.symm ⟨z, hzS⟩, by simpa [DS, inducedDigraph, emb] using haz,
               eS.symm ⟨v, hvS⟩, by simpa [DS, inducedDigraph, emb] using hzy, rfl⟩⟩⟩,
            congrArg Subtype.val (eS.apply_symm_apply _)⟩)
  have hDS_ballI : ∀ a : Fin S.card, (DS.kInBall 2 a).card = (D.kInBall 2 (emb a)).card := fun a =>
    Finset.card_bij (fun b _ => emb b)
      (fun b hb => by
        obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff 2 b a).mp (Finset.mem_filter.mp hb).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 (emb b) (emb a)).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D emb t b a hw⟩⟩)
      (fun b1 _ b2 _ heq => eS.injective (Subtype.ext heq))
      (fun v hv => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 v (emb a)).mp (Finset.mem_filter.mp hv).2
        interval_cases t
        · rcases hw with ⟨z, hva, hza⟩; change z = emb a at hza; subst z
          have hvS := hno_cross_in (emb a) (eS a).property v hva
          refine ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (DS.cumBall_eq_true_iff 2 _ a).mpr ⟨1, le_rfl, by omega, ⟨a, by simpa [DS, inducedDigraph, emb] using hva, rfl⟩⟩⟩,
            congrArg Subtype.val (eS.apply_symm_apply _)⟩
        · rcases hw with ⟨z, hvz, y, hza, hya⟩; change y = emb a at hya; subst y
          have hzS := hno_cross_in (emb a) (eS a).property z hza
          have hvS := hno_cross_in z hzS v hvz
          refine ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (DS.cumBall_eq_true_iff 2 _ a).mpr ⟨2, by omega, le_rfl,
              ⟨eS.symm ⟨z, hzS⟩, by simpa [DS, inducedDigraph, emb] using hvz,
               a, by simpa [DS, inducedDigraph, emb] using hza, rfl⟩⟩⟩,
            congrArg Subtype.val (eS.apply_symm_apply _)⟩)
  have hDS_M : (DS.eLambdaMat c).mulVec (fun _ => 1) = 0 := by
    ext a; rw [eLambdaMat_mulVec_ones, Pi.zero_apply, hDS_out a, hDS_in a, hDS_ballO a, hDS_ballI a]
    have := congrFun hM (emb a)
    rw [eLambdaMat_mulVec_ones, Pi.zero_apply, (Finset.mem_filter.mp (eS a).property).2] at this
    exact this
  have hDS_eul := pker_dOutRegular_qfree_d (by omega : 2 ≤ 2) (by push_cast; linarith)
    DS DS.not_hasDirectedCycleLe_two hDS_out hDS_M
  intro v
  have hle := hmax v
  by_cases hv0 : (D.outNbrs v).card = 0
  · rw [hv0, (hd0_iff v).mp hv0]
  · by_cases hv1 : (D.outNbrs v).card = 1
    · rw [hv1, (hd1_in1 v hv1).1]
    · have hv2 : (D.outNbrs v).card = 2 := by omega
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩
      let a := eS.symm ⟨v, hvS⟩
      have ha : emb a = v := congrArg Subtype.val (eS.apply_symm_apply _)
      have he := hDS_eul a
      rw [hDS_out a, hDS_in a, ha] at he
      omega

/-! ### Part 2 — Cut-Minimization (`G3-6A`), Parabolic Envelope `PE` (`G2-T3`),
    & Weighted Height-3 DAG Closure (`C2-1`) -/

/-- **Theorem `G3-6A` (2-Line Exact Cut-Minimization Identity for `s²` Clipping):**
    For any matrix `M`, real `s ≥ 1`, and `w ≥ 0`, `yᵀ (M w) = min_{S ⊆ V} (y^S)ᵀ (M w)`,
    where `y^S_i = w_i * (1_{i ∈ S} + s² 1_{i ∉ S})`. -/
theorem cut_minimization_identity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {s : ℝ} (hs : 1 ≤ s) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    let r : Fin n → ℝ := M.mulVec w
    let y : Fin n → ℝ := fun i => w i * if 0 < r i then 1 else s ^ 2
    let yS : Finset (Fin n) → Fin n → ℝ := fun S i => w i * if i ∈ S then 1 else s ^ 2
    (∀ S : Finset (Fin n), dotProduct y r ≤ dotProduct (yS S) r) ∧
    (dotProduct y r = dotProduct (yS (Finset.univ.filter fun i => 0 < r i)) r) ∧
    ((∑ i : Fin n, w i * max (r i) 0 ≤ s ^ 2 * ∑ i : Fin n, w i * max (-r i) 0) ↔
      ∃ S : Finset (Fin n), dotProduct (yS S) r ≤ 0) := by
  intro r y yS
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hmin : ∀ S : Finset (Fin n), dotProduct y r ≤ dotProduct (yS S) r := fun S =>
    Finset.sum_le_sum fun i _ => by
      dsimp only [y, yS]
      by_cases hpos : 0 < r i
      · by_cases hi : i ∈ S
        · simp [hpos, hi]
        · simp only [hpos, hi, ↓reduceIte]; nlinarith [mul_nonneg (hw_nn i) hpos.le]
      · push Not at hpos
        by_cases hi : i ∈ S
        · simp only [not_lt.mpr hpos, hi, ↓reduceIte]
          nlinarith [mul_nonneg (hw_nn i) (show 0 ≤ -r i by linarith)]
        · simp [not_lt.mpr hpos, hi]
  have heq : dotProduct y r = dotProduct (yS (Finset.univ.filter fun i => 0 < r i)) r :=
    Finset.sum_congr rfl fun i _ => by simp [y, yS]
  have hclip_eq : dotProduct y r =
      (∑ i : Fin n, w i * max (r i) 0) - s ^ 2 * ∑ i : Fin n, w i * max (-r i) 0 := by
    change ∑ i : Fin n, y i * r i = _
    have hpt : ∀ i : Fin n, y i * r i =
        w i * max (r i) 0 - s ^ 2 * (w i * max (-r i) 0) := fun i => by
      dsimp only [y]
      by_cases hpos : 0 < r i
      · rw [ite_eq_left hpos, max_eq_left hpos.le, max_eq_right (by linarith)]; ring
      · push Not at hpos
        rw [ite_eq_right (not_lt.mpr hpos), max_eq_right hpos, max_eq_left (by linarith)]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine ⟨hmin, heq, ?_⟩
  constructor
  · intro hle; exact ⟨Finset.univ.filter fun i => 0 < r i, by rw [← heq, hclip_eq]; linarith⟩
  · rintro ⟨S, hS⟩; linarith [hmin S, hclip_eq]

/-- **Parabolic Energy-Cut Envelope `PE` (`G2-T3`):**
    `∀ θ ∈ [-2, 2], (1 + θ² / 4) * h ≤ ∑ |a_i + θ b_i|`,
    where `a_i = w_i ((A - Aᵀ) w)_i`, `b_i = w_i (E w)_i`, `h = ∑ b_i = wᵀ E w`. -/
def ParabolicEnvelopeHolds {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ) : Prop :=
  ∀ θ : ℝ, -2 ≤ θ → θ ≤ 2 →
    (1 + θ ^ 2 / 4) * (∑ i : Fin n, w i * (D.symCoreMat.mulVec w) i) ≤
      ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
        θ * (w i * (D.symCoreMat.mulVec w) i)|

/-- Pointwise algebraic equivalence of `PE` at `θ = 1 / c` (`c > 1 / 2`) with 2-level clipping
    `∑ w_i r_i^+ ≤ s² ∑ w_i r_i^-` (`s = (2 c + 1) / (2 c - 1)`), valid for ALL `h ∈ ℝ`. -/
theorem parabolicEnvelope_pointwise_iff_clipping {n : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {c : ℝ} (hc : 1 / 2 < c) :
    let s : ℝ := (2 * c + 1) / (2 * c - 1)
    let r : Fin n → ℝ := (D.eLambdaMat c).mulVec w
    let h : ℝ := ∑ i : Fin n, w i * (D.symCoreMat.mulVec w) i
    ((1 + (1 / c) ^ 2 / 4) * h ≤
      ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
        (1 / c) * (w i * (D.symCoreMat.mulVec w) i)|) ↔
    (∑ i : Fin n, w i * max (r i) 0 ≤ s ^ 2 * ∑ i : Fin n, w i * max (-r i) 0) := by
  intro s r h
  have hc_pos : 0 < c := by linarith
  have hden_pos : 0 < 2 * c - 1 := by linarith
  set Sp : ℝ := ∑ i : Fin n, w i * max (r i) 0
  set Sm : ℝ := ∑ i : Fin n, w i * max (-r i) 0
  have hdiff : Sp - Sm = h := by
    dsimp only [Sp, Sm, h]
    rw [← Finset.sum_sub_distrib, ← eLambdaMat_quad_eq_symCore D c w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (r i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
  have hsum : Sp + Sm = c * ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
      (1 / c) * (w i * (D.symCoreMat.mulVec w) i)| := by
    dsimp only [Sp, Sm]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hri : r i = c * (((D.adjMat - D.adjMat.transpose).mulVec w) i +
        (1 / c) * (D.symCoreMat.mulVec w) i) := by
      simp only [r, OrientedDigraph.eLambdaMat, Matrix.add_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hc_pos.ne']; ring
    have hwabs : w i * |r i| = c * |w i * (((D.adjMat - D.adjMat.transpose).mulVec w) i +
        (1 / c) * (D.symCoreMat.mulVec w) i)| := by
      rw [hri, abs_mul, abs_of_pos hc_pos, abs_mul, abs_of_nonneg (hw_nn i)]; ring
    have hwabs' : w i * |r i| = c * |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
        (1 / c) * (w i * (D.symCoreMat.mulVec w) i)| := by
      rw [hwabs]; congr 2; ring
    rw [← hwabs']
    rcases le_total 0 (r i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (by linarith), abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, max_eq_left (by linarith), abs_of_nonpos hi]; ring
  have hident : Sp - s ^ 2 * Sm =
      (4 * c ^ 2 / (2 * c - 1) ^ 2) *
        ((1 + (1 / c) ^ 2 / 4) * h - (Sp + Sm) / c) := by
    set S : ℝ := Sp + Sm
    have h1 : Sp = (h + S) / 2 := by linarith
    have h2 : Sm = (S - h) / 2 := by linarith
    rw [h1, h2]; dsimp only [s]; field_simp [hc_pos.ne', hden_pos.ne']; ring
  have hcoef_pos : 0 < 4 * c ^ 2 / (2 * c - 1) ^ 2 := by positivity
  have hdiv : (Sp + Sm) / c = ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
      (1 / c) * (w i * (D.symCoreMat.mulVec w) i)| := by
    rw [hsum]; field_simp [hc_pos.ne']
  rw [hdiv] at hident
  constructor
  · intro hle
    have : Sp - s ^ 2 * Sm ≤ 0 := by rw [hident]; exact mul_nonpos_of_nonneg_of_nonpos hcoef_pos.le (by linarith)
    linarith
  · intro hle
    have : (4 * c ^ 2 / (2 * c - 1) ^ 2) * ((1 + (1 / c) ^ 2 / 4) * h -
        ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
          (1 / c) * (w i * (D.symCoreMat.mulVec w) i)|) ≤ 0 := by linarith
    have hnp : (1 + (1 / c) ^ 2 / 4) * h -
        ∑ i : Fin n, |w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i +
          (1 / c) * (w i * (D.symCoreMat.mulVec w) i)| ≤ 0 := by
      rcases mul_nonpos_iff.mp this with ⟨_, h0⟩ | ⟨h0, _⟩
      · exact h0
      · linarith
    linarith

/-- **Theorem `G2-T3(1)` (Exact Equivalence: Parabolic Envelope `PE` `⇔` Two-Level Clipping on `D` & `D^{rev}`):** -/
theorem parabolicEnvelope_iff_twoLevel_clipping {n : ℕ} (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds D w ↔
      ∀ c : ℝ, 1 / 2 < c →
        let s : ℝ := (2 * c + 1) / (2 * c - 1)
        (∑ i : Fin n, w i * max ((D.eLambdaMat c).mulVec w i) 0 ≤
          s ^ 2 * ∑ i : Fin n, w i * max (-((D.eLambdaMat c).mulVec w i)) 0) ∧
        (∑ i : Fin n, w i * max (((revD D).eLambdaMat c).mulVec w i) 0 ≤
          s ^ 2 * ∑ i : Fin n, w i * max (-(((revD D).eLambdaMat c).mulVec w i)) 0) := by
  let a : Fin n → ℝ := fun i => w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i
  let b : Fin n → ℝ := fun i => w i * (D.symCoreMat.mulVec w) i
  let h : ℝ := ∑ i : Fin n, b i
  have hrev_abs : ∀ θ : ℝ,
      ∑ i : Fin n, |w i * (((revD D).adjMat - (revD D).adjMat.transpose).mulVec w) i +
        θ * (w i * ((revD D).symCoreMat.mulVec w) i)| =
      ∑ i : Fin n, |a i + (-θ) * b i| := fun θ =>
    Finset.sum_congr rfl fun i _ => by
      rw [revD_adj_skew_mulVec, revD_symCoreMat, ← abs_neg]; congr 1; dsimp only [a, b]; ring
  constructor
  · intro hPE c hc
    have hc_pos : 0 < c := by linarith
    have hθ_lt : 1 / c < 2 := by rw [div_lt_iff₀ hc_pos]; linarith
    have hθ_pos : 0 < 1 / c := by positivity
    refine ⟨(parabolicEnvelope_pointwise_iff_clipping D w hw_nn hc).mp
        (hPE (1 / c) (by linarith) hθ_lt.le),
      (parabolicEnvelope_pointwise_iff_clipping (revD D) w hw_nn hc).mp ?_⟩
    rw [hrev_abs (1 / c)]
    simp_rw [revD_symCoreMat]
    have h1 := hPE (-(1 / c)) (by linarith) (by linarith)
    simpa [a, b, neg_sq] using h1
  · intro hclip
    have hopen : ∀ θ : ℝ, -2 < θ → θ < 2 → θ ≠ 0 →
        (1 + θ ^ 2 / 4) * h ≤ ∑ i : Fin n, |a i + θ * b i| := fun θ hlo hhi hne => by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hc : 1 / 2 < -(1 / θ) := by
          have : 0 < -θ := by linarith
          rw [show -(1 / θ) = 1 / (-θ) by ring, div_lt_div_iff₀ (by norm_num) this]; linarith
        have h1 := (parabolicEnvelope_pointwise_iff_clipping (revD D) w hw_nn hc).mpr (hclip _ hc).2
        rw [hrev_abs (1 / (-(1 / θ)))] at h1
        simp_rw [revD_symCoreMat] at h1
        have hθ_eq : 1 / (-(1 / θ)) = -θ := by field_simp [hne]
        rw [hθ_eq, neg_neg, neg_sq] at h1; exact h1
      · have hc : 1 / 2 < 1 / θ := by rw [div_lt_div_iff₀ (by norm_num) hpos]; linarith
        have h1 := (parabolicEnvelope_pointwise_iff_clipping D w hw_nn hc).mpr (hclip _ hc).1
        have hθ_eq : 1 / (1 / θ) = θ := by field_simp [hne]
        rw [hθ_eq] at h1; exact h1
    have hcontL : Continuous fun θ : ℝ => (1 + θ ^ 2 / 4) * h := by fun_prop
    have hcontR : Continuous fun θ : ℝ => ∑ i : Fin n, |a i + θ * b i| := by fun_prop
    intro θ hlo hhi
    by_cases h0 : θ = 0
    · subst h0
      have hseq : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
        (hcontR.continuousAt.tendsto.comp hseq)
        (Filter.Eventually.of_forall fun m => hopen (1 / ((m : ℝ) + 1))
          (by have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
              linarith)
          (by have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
              have : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              linarith)
          (by positivity))
    · by_cases h2 : θ = 2
      · subst h2
        have hseq : Filter.Tendsto (fun m : ℕ => (2 : ℝ) - 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 2) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
        exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
          (hcontR.continuousAt.tendsto.comp hseq)
          (Filter.Eventually.of_forall fun m =>
            have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
            have hp : 0 < 1 / ((m : ℝ) + 1) := by positivity
            hopen _ (by linarith) (by linarith) (by linarith))
      · by_cases hm2 : θ = -2
        · subst hm2
          have hseq : Filter.Tendsto (fun m : ℕ => (-2 : ℝ) + 1 / ((m : ℝ) + 1)) Filter.atTop (nhds (-2)) := by
            simpa using (tendsto_const_nhds (x := (-2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
          exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
            (hcontR.continuousAt.tendsto.comp hseq)
            (Filter.Eventually.of_forall fun m =>
              have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
              have hp : 0 < 1 / ((m : ℝ) + 1) := by positivity
              hopen _ (by linarith) (by linarith) (by linarith))
        · exact hopen θ (lt_of_le_of_ne hlo (Ne.symm hm2)) (lt_of_le_of_ne hhi h2) h0

/-- **Theorem `G2-T3(2)`:** `PE` directly implies `v(M(c)) ≤ 0` for every `c > 1 / 2`! -/
theorem parabolicEnvelope_implies_mC_nonpos {n : ℕ} (D : OrientedDigraph n) {c : ℝ}
    (hc : 1 / 2 < c) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hPE : ParabolicEnvelopeHolds D w) :
    ∃ i : Fin n, ((D.eLambdaMat c).mulVec w) i ≤ 0 := by
  have hclip := ((parabolicEnvelope_iff_twoLevel_clipping D w hw_nn).mp hPE c hc).1
  let s : ℝ := (2 * c + 1) / (2 * c - 1)
  have hs : 1 ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ (by linarith)]; linarith
  have ⟨_, _, hiff⟩ := cut_minimization_identity (D.eLambdaMat c) hs w hw_nn
  obtain ⟨S, hS⟩ := hiff.mp hclip
  by_contra hall; push Not at hall
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, 0 < w i0 := by
    by_contra h0; push Not at h0
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hw_nn i)]
  have hpos : 0 < dotProduct (fun i => w i * if i ∈ S then 1 else s ^ 2) ((D.eLambdaMat c).mulVec w) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (mul_nonneg (hw_nn i) (by split_ifs <;> positivity)) (hall i).le)
      ⟨i0, Finset.mem_univ i0, mul_pos (mul_pos hi0 (by split_ifs <;> positivity)) (hall i0)⟩
  linarith

/-- **Direct Unrestricted `CH(3)` Closure from `PE` (`θ = 2/3, s² = 4`, zero cyclic lift!).** -/
theorem parabolicEnvelope_qfree3_implies_literalCH3
    (hPE : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ParabolicEnvelopeHolds D w) :
    LiteralCH3 := by
  refine qfree3_mavg3_le_zero_implies_literalCH3 fun n hn D hfree w hw_nn hw_sum => ?_
  have heq : D.eLambdaMat (3 / 2) = D.mAvg3Mat := by
    rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_three_halves_zero_eq_mAvg3 D hfree]
  rw [← heq]
  exact parabolicEnvelope_implies_mC_nonpos D (by norm_num) w hw_nn hw_sum (hPE n hn D hfree w hw_nn hw_sum)

/-- **Direct Unrestricted `CH(4)` Closure from `PE` (`θ = 1, s² = 9`, zero `det M(1) ≠ 0`!).** -/
theorem parabolicEnvelope_qfree4_implies_literalCH4
    (hPE : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ParabolicEnvelopeHolds D w) :
    LiteralAllQCH 4 :=
  qfree4_e1_le_zero_implies_literalCH4 fun n hn D hfree w hw_nn hw_sum =>
    parabolicEnvelope_implies_mC_nonpos D (by norm_num) w hw_nn hw_sum (hPE n hn D hfree w hw_nn hw_sum)

/-- **Theorem `G2-T3(3)` (Unconditional Full `PE` on ALL Weighted Posets, `∀ θ ∈ [-2, 2]`):** -/
theorem parabolicEnvelope_all_weighted_posets {n : ℕ} (P : OrientedDigraph n)
    (htr : P.IsTransitive) (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds P w := by
  have hposet_clip : ∀ (Q : OrientedDigraph n), Q.IsTransitive → ∀ c : ℝ, 1 / 2 < c →
      let s : ℝ := (2 * c + 1) / (2 * c - 1)
      ∑ i : Fin n, w i * max ((Q.eLambdaMat c).mulVec w i) 0 ≤
        s ^ 2 * ∑ i : Fin n, w i * max (-((Q.eLambdaMat c).mulVec w i)) 0 := by
    intro Q hQtr c hc s
    have hden_pos : 0 < 2 * c - 1 := by linarith
    have hs1 : 1 ≤ s := by dsimp only [s]; rw [le_div_iff₀ hden_pos]; linarith
    have hcb : ∀ i j : Fin n, Q.twoBallMat i j = Q.adjMat i j := fun i j => by
      simp only [OrientedDigraph.twoBallMat, OrientedDigraph.adjMat, Matrix.of_apply]
      have hiff : Q.cumBall 2 i j = true ↔ Q.adj i j = true := by
        rw [Q.cumBall_two_eq_true_iff]
        constructor
        · rintro (h | ⟨z, hiz, y, hzy, hyj⟩)
          · exact h
          · change y = j at hyj; subst y; exact hQtr i z j hiz hzy
        · exact Or.inl
      by_cases h : Q.adj i j = true
      · simp [h, hiff.mpr h]
      · simp [h, show ¬Q.cumBall 2 i j = true from fun ht => h (hiff.mp ht)]
    have hr_eq : ∀ i : Fin n, (Q.eLambdaMat c).mulVec w i =
        ((2 * c - 1) / 2) * (s * (∑ j ∈ Q.outNbrs i, w j) - ∑ j ∈ Q.inNbrs i, w j) := fun i => by
      have h1 : ∀ j : Fin n, Q.eLambdaMat c i j =
          ((2 * c - 1) / 2) * (s * Q.adjMat i j - Q.adjMat j i) := fun j => by
        simp only [OrientedDigraph.eLambdaMat, OrientedDigraph.symCoreMat,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
          smul_eq_mul, hcb i j, hcb j i]
        dsimp only [s]; field_simp [hden_pos.ne']; ring
      simp only [Matrix.mulVec, dotProduct, h1]
      rw [← Q.adjMat_mulVec_eq_sum_outNbrs w i, ← Q.adjMat_transpose_mulVec_eq_sum_inNbrs w i]
      change ∑ j : Fin n, (2 * c - 1) / 2 * (s * Q.adjMat i j - Q.adjMat j i) * w j =
        (2 * c - 1) / 2 * (s * ∑ j : Fin n, Q.adjMat i j * w j - ∑ j : Fin n, Q.adjMat j i * w j)
      rw [show s * ∑ j : Fin n, Q.adjMat i j * w j = ∑ j : Fin n, s * (Q.adjMat i j * w j)
        from Finset.mul_sum _ _ _, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hcl := allQ_weighted_poset_clipping Q hQtr s hs1 w hw_nn
    dsimp only at hcl
    have hfactor : ∀ (r : Fin n → ℝ) (k : ℝ), 0 ≤ k →
        ∑ i : Fin n, w i * max (k * r i) 0 = k * ∑ i : Fin n, w i * max (r i) 0 := fun r k hk => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [show max (k * r i) 0 = k * max (r i) 0 by
        rcases le_total 0 (r i) with h | h
        · rw [max_eq_left h, max_eq_left (mul_nonneg hk h)]
        · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hk h), mul_zero]]
      ring
    have hfactor_neg : ∀ (r : Fin n → ℝ) (k : ℝ), 0 ≤ k →
        ∑ i : Fin n, w i * max (-(k * r i)) 0 = k * ∑ i : Fin n, w i * max (-r i) 0 := fun r k hk => by
      simp_rw [show ∀ i, -(k * r i) = k * (-r i) from fun i => by ring]
      exact hfactor (fun i => -r i) k hk
    simp_rw [hr_eq]
    rw [hfactor _ ((2 * c - 1) / 2) (by linarith),
        hfactor_neg _ ((2 * c - 1) / 2) (by linarith)]
    nlinarith
  have hrev_tr : (revD P).IsTransitive := fun u v z huv hvz => htr z v u hvz huv
  exact (parabolicEnvelope_iff_twoLevel_clipping P w hw_nn).mpr fun c hc =>
    ⟨hposet_clip P htr c hc, hposet_clip (revD P) hrev_tr c hc⟩

/-- **Theorem `C2-1` (6-Line Unconditional Full `PE` on ALL Weighted Height-3 DAGs,
    Transitive OR Non-Transitive, `∀ θ ∈ [-2, 2]`):** -/
theorem parabolicEnvelope_all_weighted_height3_dags {n : ℕ} (D : OrientedDigraph n)
    (layer : Fin n → Fin 3)
    (hlayer : ∀ u v : Fin n, D.adj u v = true → layer u < layer v)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds D w := by
  have hclip_gen : ∀ (G : OrientedDigraph n) (lay : Fin n → Fin 3),
      (∀ u v : Fin n, G.adj u v = true → lay u < lay v) →
      ∀ c : ℝ, 1 / 2 < c →
        let s : ℝ := (2 * c + 1) / (2 * c - 1)
        ∑ i : Fin n, w i * max ((G.eLambdaMat c).mulVec w i) 0 ≤
          s ^ 2 * ∑ i : Fin n, w i * max (-((G.eLambdaMat c).mulVec w i)) 0 := by
    intro G lay hlay c hc s
    have hden_pos : 0 < 2 * c - 1 := by linarith
    have hs_gt : 1 < s := by dsimp only [s]; rw [lt_div_iff₀ hden_pos]; linarith
    have hs_nn : 0 ≤ s := by linarith
    have hK_supp : ∀ i j : Fin n, G.twoBallMat i j - G.adjMat i j ≠ 0 →
        lay i = 0 ∧ lay j = 2 := fun i j hne => by
      simp only [OrientedDigraph.twoBallMat, OrientedDigraph.adjMat, Matrix.of_apply] at hne
      by_cases ha : G.adj i j = true
      · have hcb := (G.cumBall_two_eq_true_iff i j).mpr (Or.inl ha)
        simp [ha, hcb] at hne
      · have hcb : G.cumBall 2 i j = true := by
          by_contra hf; simp [ha, hf] at hne
        rcases (G.cumBall_two_eq_true_iff i j).mp hcb with h1 | ⟨z, hiz, y, hzy, hyj⟩
        · exact absurd h1 ha
        · change y = j at hyj; subst y
          have h1 := hlay i z hiz; have h2 := hlay z j hzy
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    have hK_nn : ∀ i j : Fin n, 0 ≤ G.twoBallMat i j - G.adjMat i j := fun i j =>
      sub_nonneg.mpr (G.adjMat_le_twoBallMat i j)
    let S : Finset (Fin n) := Finset.univ.filter fun i =>
      lay i = 0 ∨ (lay i = 1 ∧ 0 < (G.eLambdaMat c).mulVec w i)
    let yS : Fin n → ℝ := fun i => w i * if i ∈ S then 1 else s ^ 2
    -- Prove `2 * (yS)ᵀ (G.eLambdaMat c *ᵥ w) ≤ 0` directly by expanding the 6 layer blocks!
    have hcoeff_id : 2 * c + 1 = s * (2 * c - 1) := by dsimp only [s]; field_simp [hden_pos.ne']
    have hcoeff_diff : (2 * c + 1) - s ^ 2 * (2 * c - 1) = -2 * s := by
      dsimp only [s]; field_simp [hden_pos.ne']; ring
    have hcoeff_neg : (2 * c + 1) - s ^ 2 * (2 * c - 1) ≤ 0 := by linarith
    have hdot_le : dotProduct yS ((G.eLambdaMat c).mulVec w) ≤ 0 := by
      -- Write `2 * ySᵀ M w = ∑_{i, j} w_i w_j [y_i/w_i * (2 M_{ij})]`, group ordered pairs `(i, j)` with `lay i < lay j`!
      have hM2 : ∀ i j : Fin n, 2 * G.eLambdaMat c i j =
          (2 * c + 1) * G.adjMat i j - (2 * c - 1) * G.adjMat j i -
            (G.twoBallMat i j - G.adjMat i j) - (G.twoBallMat j i - G.adjMat j i) := fun i j => by
        rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply]; ring
      let α : Fin n → ℝ := fun i => if i ∈ S then 1 else s ^ 2
      have hα_pos : ∀ i, 0 ≤ α i := fun i => by dsimp only [α]; split_ifs <;> positivity
      have h2sum : 2 * dotProduct yS ((G.eLambdaMat c).mulVec w) =
          ∑ i : Fin n, ∑ j : Fin n, (if lay i < lay j then
            w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) := by
        have hL : 2 * dotProduct yS ((G.eLambdaMat c).mulVec w) =
            ∑ i : Fin n, ∑ j : Fin n, w i * w j * (α i * (2 * G.eLambdaMat c i j)) := by
          simp only [dotProduct, Matrix.mulVec, yS, α, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hzero_eq : ∀ i j : Fin n, lay i = lay j → G.eLambdaMat c i j = 0 := fun i j heq => by
          have hA1 : G.adjMat i j = 0 := by
            simp only [OrientedDigraph.adjMat, Matrix.of_apply]
            have hf : G.adj i j = false := Bool.eq_false_iff.mpr fun h => by have := hlay i j h; omega
            simp [hf]
          have hA2 : G.adjMat j i = 0 := by
            simp only [OrientedDigraph.adjMat, Matrix.of_apply]
            have hf : G.adj j i = false := Bool.eq_false_iff.mpr fun h => by have := hlay j i h; omega
            simp [hf]
          have hH1 : G.twoBallMat i j = 0 := by
            by_contra hne
            have hK : G.twoBallMat i j - G.adjMat i j ≠ 0 := by rw [hA1, sub_zero]; exact hne
            have := hK_supp i j hK; omega
          have hH2 : G.twoBallMat j i = 0 := by
            by_contra hne
            have hK : G.twoBallMat j i - G.adjMat j i ≠ 0 := by rw [hA2, sub_zero]; exact hne
            have := hK_supp j i hK; omega
          rw [← pencilMat2D_zero_eq_eLambdaMat, pencilMat2D_apply, hA1, hA2, hH1, hH2]; ring
        have hsplit : ∑ i : Fin n, ∑ j : Fin n, w i * w j * (α i * (2 * G.eLambdaMat c i j)) =
            (∑ i : Fin n, ∑ j : Fin n, if lay i < lay j then
              w i * w j * (α i * (2 * G.eLambdaMat c i j)) else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if lay j < lay i then
              w i * w j * (α i * (2 * G.eLambdaMat c i j)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases lt_trichotomy (lay i) (lay j) with h1 | h2 | h3
          · simp [h1, not_lt.mpr h1.le]
          · simp [h2, hzero_eq i j h2]
          · simp [h3, not_lt.mpr h3.le]
        have hswap : (∑ i : Fin n, ∑ j : Fin n, if lay j < lay i then
              w i * w j * (α i * (2 * G.eLambdaMat c i j)) else 0) =
            ∑ i : Fin n, ∑ j : Fin n, if lay i < lay j then
              w i * w j * (α j * (2 * G.eLambdaMat c j i)) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hL, hsplit, hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      -- Split `lay i < lay j` into `(0, 1)`, `(1, 2)`, and `(0, 2)`!
      let L0 : Finset (Fin n) := Finset.univ.filter fun i => lay i = 0
      let L1p : Finset (Fin n) := Finset.univ.filter fun i => lay i = 1 ∧ 0 < (G.eLambdaMat c).mulVec w i
      let L1m : Finset (Fin n) := Finset.univ.filter fun i => lay i = 1 ∧ (G.eLambdaMat c).mulVec w i ≤ 0
      let L2 : Finset (Fin n) := Finset.univ.filter fun i => lay i = 2
      have hterm02 : ∀ i j : Fin n, lay i = 0 → lay j = 2 →
          w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) ≤ 0 := by
        intro i j hi hj
        have hαi : α i = 1 := by simp [α, S, hi]
        have hαj : α j = s ^ 2 := by simp [α, S, hj]
        have hAji : G.adjMat j i = 0 := by
          simp only [OrientedDigraph.adjMat, Matrix.of_apply]
          have hf : G.adj j i = false := Bool.eq_false_iff.mpr fun h => by have := hlay j i h; omega
          simp [hf]
        have hKji : G.twoBallMat j i - G.adjMat j i = 0 := by
          by_contra hne; have := (hK_supp j i hne).1; omega
        rw [hαi, hαj, hM2 i j, hM2 j i, hKji, hAji]
        have hAij := G.adjMat_nonneg i j
        have hKij := hK_nn i j
        have hval : 1 * ((2 * c + 1) * G.adjMat i j - (2 * c - 1) * 0 - (G.twoBallMat i j - G.adjMat i j) - 0) +
            s ^ 2 * ((2 * c + 1) * 0 - (2 * c - 1) * G.adjMat i j - 0 - (G.twoBallMat i j - G.adjMat i j)) =
            -2 * s * G.adjMat i j - (1 + s ^ 2) * (G.twoBallMat i j - G.adjMat i j) := by
          linear_combination hcoeff_diff * G.adjMat i j
        rw [hval]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw_nn i) (hw_nn j)) (by nlinarith)
      have hmid_eq : ∀ j : Fin n, lay j = 1 →
          2 * (G.eLambdaMat c).mulVec w j =
            (2 * c + 1) * (∑ k : Fin n, G.adjMat j k * w k) -
            (2 * c - 1) * (∑ i : Fin n, G.adjMat i j * w i) := fun j hj => by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hK1 : G.twoBallMat j k - G.adjMat j k = 0 := by
          by_contra hne; have := (hK_supp j k hne).1; omega
        have hK2 : G.twoBallMat k j - G.adjMat k j = 0 := by
          by_contra hne; have := (hK_supp k j hne).2; omega
        rw [← mul_assoc, hM2 j k, hK1, hK2]; ring
      -- Bound `(0, 1) + (1, 2)` by regrouping at each `j ∈ L1p ∪ L1m`!
      have hsum_mid :
          (∑ i ∈ L0, ∑ j ∈ L1p ∪ L1m,
            w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i))) +
          (∑ j ∈ L1p ∪ L1m, ∑ k ∈ L2,
            w j * w k * (α j * (2 * G.eLambdaMat c j k) + α k * (2 * G.eLambdaMat c k j))) ≤ 0 := by
        rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_nonpos fun j hj => ?_
        have hj1 : lay j = 1 := by
          rcases Finset.mem_union.mp hj with h | h <;> exact (Finset.mem_filter.mp h).2.1
        have hsum_l : ∑ i ∈ L0, G.adjMat i j * w i = ∑ i : Fin n, G.adjMat i j * w i := by
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hni0 : lay i ≠ 0 := by simpa [L0] using hi
          have hf : G.adj i j = false := Bool.eq_false_iff.mpr fun h => by
            have := hlay i j h; omega
          simp [OrientedDigraph.adjMat, hf]
        have hsum_d : ∑ k ∈ L2, G.adjMat j k * w k = ∑ k : Fin n, G.adjMat j k * w k := by
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          have hnk2 : lay k ≠ 2 := by simpa [L2] using hk
          have hf : G.adj j k = false := Bool.eq_false_iff.mpr fun h => by
            have := hlay j k h; omega
          simp [OrientedDigraph.adjMat, hf]
        have hpair01 : ∀ i ∈ L0, α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i) =
            ((2 * c + 1) - α j * (2 * c - 1)) * G.adjMat i j := fun i hi => by
          have hi0 : lay i = 0 := (Finset.mem_filter.mp hi).2
          have hαi : α i = 1 := by simp [α, S, hi0]
          have hAji : G.adjMat j i = 0 := by
            simp only [OrientedDigraph.adjMat, Matrix.of_apply]
            have hf : G.adj j i = false := Bool.eq_false_iff.mpr fun h => by have := hlay j i h; omega
            simp [hf]
          have hK1 : G.twoBallMat i j - G.adjMat i j = 0 := by
            by_contra hne; have := (hK_supp i j hne).2; omega
          have hK2 : G.twoBallMat j i - G.adjMat j i = 0 := by
            by_contra hne; have := (hK_supp j i hne).1; omega
          rw [hαi, hM2 i j, hM2 j i, hK1, hK2, hAji]; ring
        have hpair12 : ∀ k ∈ L2, α j * (2 * G.eLambdaMat c j k) + α k * (2 * G.eLambdaMat c k j) =
            (α j * (2 * c + 1) - s ^ 2 * (2 * c - 1)) * G.adjMat j k := fun k hk => by
          have hk2 : lay k = 2 := (Finset.mem_filter.mp hk).2
          have hαk : α k = s ^ 2 := by simp [α, S, hk2]
          have hAkj : G.adjMat k j = 0 := by
            simp only [OrientedDigraph.adjMat, Matrix.of_apply]
            have hf : G.adj k j = false := Bool.eq_false_iff.mpr fun h => by have := hlay k j h; omega
            simp [hf]
          have hK1 : G.twoBallMat j k - G.adjMat j k = 0 := by
            by_contra hne; have := (hK_supp j k hne).1; omega
          have hK2 : G.twoBallMat k j - G.adjMat k j = 0 := by
            by_contra hne; have := (hK_supp k j hne).2; omega
          rw [hαk, hM2 j k, hM2 k j, hK1, hK2, hAkj]; ring
        have hL0_eq : ∑ i ∈ L0, w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) =
            w j * ((2 * c + 1) - α j * (2 * c - 1)) * ∑ i : Fin n, G.adjMat i j * w i := by
          rw [← hsum_l, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [hpair01 i hi]; ring
        have hL2_eq : ∑ k ∈ L2, w j * w k * (α j * (2 * G.eLambdaMat c j k) + α k * (2 * G.eLambdaMat c k j)) =
            w j * (α j * (2 * c + 1) - s ^ 2 * (2 * c - 1)) * ∑ k : Fin n, G.adjMat j k * w k := by
          rw [← hsum_d, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k hk => by rw [hpair12 k hk]; ring
        rw [hL0_eq, hL2_eq]
        set d_j := ∑ k : Fin n, G.adjMat j k * w k
        set l_j := ∑ i : Fin n, G.adjMat i j * w i
        have hm := hmid_eq j hj1
        rcases Finset.mem_union.mp hj with hjp | hjm
        · have hrpos : 0 < (G.eLambdaMat c).mulVec w j := (Finset.mem_filter.mp hjp).2.2
          have hαj : α j = 1 := by simp [α, S, hj1, hrpos]
          rw [hαj]
          have hval : w j * ((2 * c + 1) - 1 * (2 * c - 1)) * l_j +
              w j * (1 * (2 * c + 1) - s ^ 2 * (2 * c - 1)) * d_j =
              -2 * w j * (s * d_j - l_j) := by
            linear_combination w j * d_j * hcoeff_diff
          rw [hval]
          have hsd : 0 ≤ s * d_j - l_j := by
            have : 0 < (2 * c - 1) * (s * d_j - l_j) := by
              have h1 : (2 * c - 1) * (s * d_j - l_j) = (2 * c + 1) * d_j - (2 * c - 1) * l_j := by
                linear_combination d_j * hcoeff_id.symm
              linarith
            nlinarith
          have hsd_nonneg : 0 ≤ w j * (s * d_j - l_j) := mul_nonneg (hw_nn j) hsd
          linarith
        · have hrnp : (G.eLambdaMat c).mulVec w j ≤ 0 := (Finset.mem_filter.mp hjm).2.2
          have hαj : α j = s ^ 2 := by simp [α, S, hj1, not_lt.mpr hrnp]
          rw [hαj]
          have hval : w j * ((2 * c + 1) - s ^ 2 * (2 * c - 1)) * l_j +
              w j * (s ^ 2 * (2 * c + 1) - s ^ 2 * (2 * c - 1)) * d_j =
              -2 * s * w j * (l_j - s * d_j) := by
            linear_combination w j * l_j * hcoeff_diff
          rw [hval]
          have hls : 0 ≤ l_j - s * d_j := by
            have : (2 * c - 1) * (s * d_j - l_j) ≤ 0 := by
              have h1 : (2 * c - 1) * (s * d_j - l_j) = (2 * c + 1) * d_j - (2 * c - 1) * l_j := by
                linear_combination d_j * hcoeff_id.symm
              linarith
            nlinarith
          have hls_nonneg : 0 ≤ s * w j * (l_j - s * d_j) :=
            mul_nonneg (mul_nonneg (by linarith) (hw_nn j)) hls
          linarith
      -- Reassemble the 3 blocks `(0, 1)`, `(0, 2)`, `(1, 2)`!
      let L1 : Finset (Fin n) := L1p ∪ L1m
      have hd01 : Disjoint L0 L1 := Finset.disjoint_left.mpr fun i h0 h1 => by
        have := (Finset.mem_filter.mp h0).2
        rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2.1; omega)
      have hd02 : Disjoint L0 L2 := Finset.disjoint_left.mpr fun i h0 h2 => by
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd12 : Disjoint L1 L2 := Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2.1; omega)
      have huniv : L0 ∪ (L1 ∪ L2) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true, L0, L1, L1p, L1m, L2,
          Finset.mem_filter, true_and]
        have hi := (lay i).isLt
        by_cases h0 : lay i = 0
        · exact Or.inl h0
        · by_cases h1 : lay i = 1
          · exact Or.inr (Or.inl ((lt_or_ge 0 ((G.eLambdaMat c).mulVec w i)).elim
              (fun hp => Or.inl ⟨h1, hp⟩) (fun hn => Or.inr ⟨h1, hn⟩)))
          · exact Or.inr (Or.inr (Fin.ext (by omega)))
      have htot : ∑ i : Fin n, ∑ j : Fin n, (if lay i < lay j then
            w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) =
          ((∑ i ∈ L0, ∑ j ∈ L1, w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i))) +
           (∑ j ∈ L1, ∑ k ∈ L2, w j * w k * (α j * (2 * G.eLambdaMat c j k) + α k * (2 * G.eLambdaMat c k j)))) +
          (∑ i ∈ L0, ∑ k ∈ L2, w i * w k * (α i * (2 * G.eLambdaMat c i k) + α k * (2 * G.eLambdaMat c k i))) := by
        rw [← huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
            Finset.sum_union hd12]
        have hA : ∑ i ∈ L0, ∑ j ∈ L0 ∪ (L1 ∪ L2), (if lay i < lay j then
              w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) =
            (∑ i ∈ L0, ∑ j ∈ L1, w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i))) +
            (∑ i ∈ L0, ∑ j ∈ L2, w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi0 : lay i = 0 := (Finset.mem_filter.mp hi).2
          rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
              Finset.sum_union hd12]
          have h00 : ∑ j ∈ L0, (if lay i < lay j then
              w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hi0, (Finset.mem_filter.mp hj).2]; simp
          have h01 : ∑ j ∈ L1, (if lay i < lay j then
              w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) =
              ∑ j ∈ L1, w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) :=
            Finset.sum_congr rfl fun j hj => by
              have hj1 : lay j = 1 := by
                rcases Finset.mem_union.mp hj with h | h <;> exact (Finset.mem_filter.mp h).2.1
              rw [hi0, hj1]; simp
          have h02 : ∑ j ∈ L2, (if lay i < lay j then
              w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) =
              ∑ j ∈ L2, w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) :=
            Finset.sum_congr rfl fun j hj => by rw [hi0, (Finset.mem_filter.mp hj).2]; simp
          rw [h00, h01, h02, zero_add]
        have hB : ∑ i ∈ L1, ∑ j ∈ L0 ∪ (L1 ∪ L2), (if lay i < lay j then
              w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) =
            ∑ i ∈ L1, ∑ j ∈ L2, w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) :=
          Finset.sum_congr rfl fun i hi => by
            have hi1 : lay i = 1 := by
              rcases Finset.mem_union.mp hi with h | h <;> exact (Finset.mem_filter.mp h).2.1
            rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
                Finset.sum_union hd12]
            have h10 : ∑ j ∈ L0, (if lay i < lay j then
                w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by rw [hi1, (Finset.mem_filter.mp hj).2]; simp
            have h11 : ∑ j ∈ L1, (if lay i < lay j then
                w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hj1 : lay j = 1 := by
                  rcases Finset.mem_union.mp hj with h | h <;> exact (Finset.mem_filter.mp h).2.1
                rw [hi1, hj1]; simp
            have h12 : ∑ j ∈ L2, (if lay i < lay j then
                w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) =
                ∑ j ∈ L2, w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) :=
              Finset.sum_congr rfl fun j hj => by rw [hi1, (Finset.mem_filter.mp hj).2]; simp
            rw [h10, h11, h12, zero_add, zero_add]
        have hC : ∑ i ∈ L2, ∑ j ∈ L0 ∪ (L1 ∪ L2), (if lay i < lay j then
              w i * w j * (α i * (2 * G.eLambdaMat c i j) + α j * (2 * G.eLambdaMat c j i)) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
            have hi2 : lay i = 2 := (Finset.mem_filter.mp hi).2
            exact ite_eq_right (not_lt.mpr (by rw [hi2]; exact Fin.le_last _))
        rw [hA, hB, hC, add_zero]; ring
      have h02_le : ∑ i ∈ L0, ∑ k ∈ L2,
          w i * w k * (α i * (2 * G.eLambdaMat c i k) + α k * (2 * G.eLambdaMat c k i)) ≤ 0 :=
        Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun k hk =>
          hterm02 i k (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
      linarith
    exact ((cut_minimization_identity (G.eLambdaMat c) hs_gt.le w hw_nn).2.2).mpr ⟨S, hdot_le⟩
  exact (parabolicEnvelope_iff_twoLevel_clipping D w hw_nn).mpr fun c hc =>
    ⟨hclip_gen D layer hlayer c hc,
     hclip_gen (revD D) (fun i => ⟨2 - (layer i).val, by omega⟩) (fun u v hvu => by
       have := hlayer v u hvu; change 2 - (layer u).val < 2 - (layer v).val; omega) c hc⟩

/-! ### Part 3 — Gate 3 All-`k` `δ⁺ ≥ 2` Pointwise Ball Growth (`G3-1`) -/

/-- **Sublemma A (Self-Contained Caccetta–Häggkvist for `δ⁺ ≥ 2`):**
    If `P(r)` holds for all `1 ≤ r ≤ k - 1`, then every nonempty `G ∈ QFree(r)` (`2 ≤ r ≤ k`)
    with `δ⁺(G) ≥ 2` has `2 * r + 1 ≤ |V(G)|`. -/
private lemma deltaOutGe2_ch_from_ih {n r : ℕ} (hn : 0 < n) (hr : 2 ≤ r)
    (G : OrientedDigraph n) (hfree : ¬G.hasDirectedCycleLe r)
    (hmin : ∀ v : Fin n, 2 ≤ (G.outNbrs v).card)
    (hIH : ∀ (m : ℕ) (H : OrientedDigraph m), ¬H.hasDirectedCycleLe (r - 1) →
      (∀ v : Fin m, 2 ≤ (H.outNbrs v).card) → ∀ u : Fin m, 2 * (r - 1) ≤ (H.kOutBall (r - 1) u).card) :
    2 * r + 1 ≤ n := by
  have hex_in : ∃ w : Fin n, 2 ≤ (G.inNbrs w).card := by
    by_contra hall; push Not at hall
    have hsum1 : ∑ w : Fin n, (G.inNbrs w).card < 2 * n := by
      calc ∑ w : Fin n, (G.inNbrs w).card ≤ ∑ _w : Fin n, 1 :=
              Finset.sum_le_sum fun w _ => by have := hall w; omega
        _ = n := by simp
        _ < 2 * n := by omega
    have hsum2 : 2 * n ≤ ∑ w : Fin n, (G.inNbrs w).card := by
      have heq : ∑ w : Fin n, (G.inNbrs w).card = ∑ v : Fin n, (G.outNbrs v).card := by
        simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
      rw [heq]
      calc 2 * n = ∑ _v : Fin n, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v _ => hmin v
    omega
  obtain ⟨w, hw⟩ := hex_in
  have hball := hIH n G (G.not_hasDirectedCycleLe_of_le (by omega) hfree) hmin w
  have hdisj : Disjoint (G.inNbrs w) (G.kOutBall (r - 1) w) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨t, h1, h2, hwk⟩ := (G.cumBall_eq_true_iff (r - 1) w x).mp (Finset.mem_filter.mp hx2).2
      exact hfree ⟨t + 1, by omega, by omega, w, G.hasWalk_trans hwk ⟨w, (Finset.mem_filter.mp hx1).2, rfl⟩⟩
  have hw_not : w ∉ G.inNbrs w ∪ G.kOutBall (r - 1) w := fun hm => by
    rcases Finset.mem_union.mp hm with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; rw [G.irrefl] at this; cases this
    · exact G.self_not_mem_kOutBall (G.not_hasDirectedCycleLe_of_le (by omega) hfree) w h2
  have hc := Finset.card_le_univ (insert w (G.inNbrs w ∪ G.kOutBall (r - 1) w))
  rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
  omega

/-- **Theorem `G3-1` (`neon_closure_gate3_allq_pb_gbar`, All-`k` `δ⁺ ≥ 2` Pointwise Ball Growth):**
    For every `k ≥ 1`, every finite `QFree(k)` digraph `D` with `δ⁺(D) ≥ 2` (ZERO assumption on
    `Δ⁺` or `d⁻`!), and every vertex `u : Fin n`: `2 * k ≤ |B_k^+(u) \ {u}|`! -/
theorem deltaOutGe2_pointwise_kBall_ge_two_k :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe k →
        (∀ v : Fin n, 2 ≤ (D.outNbrs v).card) →
        ∀ u : Fin n, 2 * k ≤ (D.kOutBall k u).card := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 n D hfree hmin u
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hsub : D.outNbrs u ⊆ D.kOutBall 1 u := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 1 u v).mpr
          ⟨1, le_rfl, le_rfl, ⟨v, (Finset.mem_filter.mp hv).2, rfl⟩⟩⟩
      simpa using (hmin u).trans (Finset.card_le_card hsub)
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      let S1 := D.outNbrs u
      have hS1_ge : 2 ≤ S1.card := hmin u
      by_cases h4 : 4 ≤ S1.card
      · have hsub : S1 ⊆ D.kOutBall 2 u := fun v hv =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u v).mpr
            ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp hv).2, rfl⟩⟩⟩
        exact h4.trans (Finset.card_le_card hsub)
      · have hS2_ex : ∃ a ∈ S1, (4 - S1.card) ≤ (D.outNbrs a \ S1).card := by
          by_cases h3 : S1.card = 3
          · have hdeg_sum_le : ∑ a ∈ S1, (D.outNbrs a ∩ S1).card ≤ S1.card := by
              have hswap : ∑ a ∈ S1, (D.outNbrs a ∩ S1).card = ∑ a ∈ S1, (D.inNbrs a ∩ S1).card := by
                have ho : ∀ a ∈ S1, (D.outNbrs a ∩ S1).card =
                    ∑ w ∈ S1, if D.adj a w = true then 1 else 0 := fun a _ => by
                  rw [← Finset.card_filter]; congr 1; ext w
                  simp [OrientedDigraph.outNbrs, and_comm]
                have hi : ∀ a ∈ S1, (D.inNbrs a ∩ S1).card =
                    ∑ w ∈ S1, if D.adj w a = true then 1 else 0 := fun a _ => by
                  rw [← Finset.card_filter]; congr 1; ext w
                  simp [OrientedDigraph.inNbrs, and_comm]
                rw [Finset.sum_congr rfl ho, Finset.sum_congr rfl hi, Finset.sum_comm]
              have hpair : ∀ a ∈ S1, (D.outNbrs a ∩ S1).card + (D.inNbrs a ∩ S1).card ≤ 2 := fun a ha => by
                have hdisj : Disjoint (D.outNbrs a ∩ S1) (D.inNbrs a ∩ S1) :=
                  Finset.disjoint_left.mpr fun w hw1 hw2 => by
                    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).1).2
                    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).1).2
                    rw [D.antisymm a w h1] at h2; cases h2
                have hsub : (D.outNbrs a ∩ S1) ∪ (D.inNbrs a ∩ S1) ⊆ S1.erase a := fun w hw => by
                  refine Finset.mem_erase.mpr ⟨(fun heq => by
                    subst heq
                    rcases Finset.mem_union.mp hw with h1 | h2
                    · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2; rw [D.irrefl] at this; cases this
                    · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2; rw [D.irrefl] at this; cases this),
                    ?_⟩
                  rcases Finset.mem_union.mp hw with h1 | h2
                  · exact (Finset.mem_inter.mp h1).2
                  · exact (Finset.mem_inter.mp h2).2
                have hc := Finset.card_le_card hsub
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem ha] at hc
                omega
              have htot : ∑ a ∈ S1, ((D.outNbrs a ∩ S1).card + (D.inNbrs a ∩ S1).card) ≤ ∑ _a ∈ S1, 2 :=
                Finset.sum_le_sum hpair
              rw [Finset.sum_add_distrib, ← hswap] at htot
              simp only [Finset.sum_const, smul_eq_mul] at htot
              omega
            obtain ⟨a, ha, hle1⟩ : ∃ a ∈ S1, (D.outNbrs a ∩ S1).card ≤ 1 := by
              by_contra hall; push Not at hall
              have hge : ∑ _a ∈ S1, 2 ≤ ∑ a ∈ S1, (D.outNbrs a ∩ S1).card :=
                Finset.sum_le_sum fun a ha => by have := hall a ha; omega
              simp only [Finset.sum_const, smul_eq_mul] at hge
              omega
            refine ⟨a, ha, ?_⟩
            have := Finset.card_sdiff_add_card_inter (D.outNbrs a) S1
            have := hmin a; omega
          · -- `|S1| = 2`: no digon ⇒ sink `a ∈ S1` has `d⁺_{S1}(a) = 0`!
            have h2 : S1.card = 2 := by omega
            obtain ⟨a1, a2, _, hset⟩ := Finset.card_eq_two.mp h2
            obtain ⟨a, ha, hsink⟩ : ∃ a ∈ S1, ∀ w ∈ S1, D.adj a w = false := by
              by_cases h12 : D.adj a1 a2 = true
              · exact ⟨a2, by rw [hset]; simp, fun w hw => by
                  rw [hset] at hw; rcases Finset.mem_insert.mp hw with hwa | h
                  · rw [hwa]; exact D.antisymm a1 a2 h12
                  · rw [Finset.mem_singleton.mp h, D.irrefl]⟩
              · exact ⟨a1, by rw [hset]; simp, fun w hw => by
                  rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
                  · exact D.irrefl _
                  · rw [Finset.mem_singleton.mp h]; exact Bool.eq_false_iff.mpr h12⟩
            refine ⟨a, ha, ?_⟩
            have hdisj : D.outNbrs a \ S1 = D.outNbrs a := Finset.sdiff_eq_self_of_disjoint
              (Finset.disjoint_left.mpr fun w hw1 hw2 => by
                have := (Finset.mem_filter.mp hw1).2; rw [hsink w hw2] at this; cases this)
            rw [hdisj]; have := hmin a; omega
        obtain ⟨a, ha, hdiff⟩ := hS2_ex
        have hsub : S1 ∪ (D.outNbrs a \ S1) ⊆ D.kOutBall 2 u := fun v hv => by
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u v).mpr
              ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp h1).2, rfl⟩⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u v).mpr
              ⟨2, by omega, le_rfl, ⟨a, (Finset.mem_filter.mp ha).2,
                v, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2, rfl⟩⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff] at hc; omega
    -- Wait: fix the `|S1| = 3` case cleanly (if `D[S1]` has a `C_3`, every vertex has `d⁺_{S1} = 1`, else sink has `d⁺_{S1} = 0`!)
    -- Actually, for `|S1| = 3` and `¬QFree(2)`: if `∃ a ∈ S1` with `d⁺_{S1}(a) ≤ 1`, done!
    -- Otherwise every `a ∈ S1` has `d⁺_{S1}(a) = 2`, impossible since `3 * 2 = 6 > 3 = C(3, 2)`!!
    have hk3 : 3 ≤ k := by omega
    -- Sublemma A for any `2 ≤ r ≤ k` using IH!
    have hSubA : ∀ (r : ℕ), 2 ≤ r → r ≤ k → ∀ {m : ℕ}, 0 < m →
        ∀ (G : OrientedDigraph m), ¬G.hasDirectedCycleLe r →
          (∀ v : Fin m, 2 ≤ (G.outNbrs v).card) → 2 * r + 1 ≤ m :=
      fun r hr2 hrk _ hm G hGf hGm =>
        deltaOutGe2_ch_from_ih hm hr2 G hGf hGm (fun _ H hHf hHm v =>
          ih (r - 1) (by omega) (by omega) H hHf hHm v)
    -- Sublemma B (Punctured CH for `δ⁺ ≥ 2`, `1 ≤ r ≤ k - 1`)!
    have hSubB : ∀ (r : ℕ), 1 ≤ r → r ≤ k - 1 → ∀ {m : ℕ} (H : OrientedDigraph m) (z : Fin m),
        (∀ v : Fin m, 2 ≤ (H.outNbrs v).card) →
        ¬H.hasDirectedCycleLe r →
        (∀ (t : ℕ) (a : Fin m), 1 ≤ t → t ≤ r + 1 →
          ¬∃ f : Fin (t + 1) → Fin m, f ⟨0, by omega⟩ = a ∧ f ⟨t, by omega⟩ = a ∧
            (∀ i : Fin (t + 1), f i ≠ z) ∧
            ∀ i : Fin t, H.adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = true) →
        2 * r + 2 ≤ m := by
      intro r hr1 hrk m H z hHmin hHf hH'free
      have hm_pos : 0 < m := Fin.pos z
      by_cases hr_eq1 : r = 1
      · subst hr_eq1
        have hm3 : 3 ≤ m := by
          have hz_not : z ∉ H.outNbrs z := fun hm => by
            have := (Finset.mem_filter.mp hm).2; rw [H.irrefl] at this; cases this
          have := Finset.card_le_univ (insert z (H.outNbrs z))
          rw [Finset.card_insert_of_notMem hz_not, Fintype.card_fin] at this
          have := hHmin z; omega
        by_contra hlt; push Not at hlt
        have hm_eq3 : m = 3 := by omega
        obtain ⟨a, b, haz, hbz, hab⟩ : ∃ a b : Fin m, a ≠ z ∧ b ≠ z ∧ a ≠ b := by
          have hc : (Finset.univ.erase z).card = 2 := by simp [hm_eq3]
          obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hc
          have ha : a ∈ Finset.univ.erase z := by rw [hset]; simp
          have hb : b ∈ Finset.univ.erase z := by rw [hset]; simp
          exact ⟨a, b, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1, hab⟩
        have hOa_sub : H.outNbrs a ⊆ {z, b} := fun w hw => by
          have hw_ne : w ≠ a := fun heq => by subst heq; have := (Finset.mem_filter.mp hw).2; rw [H.irrefl] at this; cases this
          have hc : ({z, a, b} : Finset (Fin m)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [haz.symm, hbz.symm]), Finset.card_pair hab]
          have huniv : ({z, a, b} : Finset (Fin m)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [hc, Fintype.card_fin, hm_eq3])
          have : w ∈ ({z, a, b} : Finset (Fin m)) := by rw [huniv]; exact Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        have hOb_sub : H.outNbrs b ⊆ {z, a} := fun w hw => by
          have hw_ne : w ≠ b := fun heq => by subst heq; have := (Finset.mem_filter.mp hw).2; rw [H.irrefl] at this; cases this
          have hc : ({z, a, b} : Finset (Fin m)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [haz.symm, hbz.symm]), Finset.card_pair hab]
          have huniv : ({z, a, b} : Finset (Fin m)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [hc, Fintype.card_fin, hm_eq3])
          have : w ∈ ({z, a, b} : Finset (Fin m)) := by rw [huniv]; exact Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        have hOa_eq : H.outNbrs a = {z, b} := Finset.eq_of_subset_of_card_le hOa_sub (by rw [Finset.card_pair hbz.symm]; exact hHmin a)
        have hOb_eq : H.outNbrs b = {z, a} := Finset.eq_of_subset_of_card_le hOb_sub (by rw [Finset.card_pair haz.symm]; exact hHmin b)
        have h1 : H.adj a b = true := (Finset.mem_filter.mp (by rw [hOa_eq]; simp : b ∈ H.outNbrs a)).2
        have h2 : H.adj b a = true := (Finset.mem_filter.mp (by rw [hOb_eq]; simp : a ∈ H.outNbrs b)).2
        have := H.antisymm a b h1; rw [this] at h2; cases h2
      have hr2 : 2 ≤ r := by omega
      by_contra hlt; push Not at hlt
      have hm_eq : m = 2 * r + 1 := le_antisymm (by omega) (hSubA r hr2 (by omega) hm_pos H hHf hHmin)
      -- Show `H` must be 2-regular (else `∃ w, d⁻(w) ≥ 3` gives `m ≥ 1 + 3 + 2(r - 1) = 2r + 2`).
      have hH_in_le2 : ∀ w : Fin m, (H.inNbrs w).card ≤ 2 := fun w => by
        by_contra hgt; push Not at hgt
        have hball := ih (r - 1) (by omega) (by omega) H (H.not_hasDirectedCycleLe_of_le (by omega) hHf) hHmin w
        have hdisj : Disjoint (H.inNbrs w) (H.kOutBall (r - 1) w) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 => by
            obtain ⟨t, h1, h2, hwk⟩ := (H.cumBall_eq_true_iff (r - 1) w x).mp (Finset.mem_filter.mp hx2).2
            exact hHf ⟨t + 1, by omega, by omega, w, H.hasWalk_trans hwk ⟨w, (Finset.mem_filter.mp hx1).2, rfl⟩⟩
        have hw_not : w ∉ H.inNbrs w ∪ H.kOutBall (r - 1) w := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · have := (Finset.mem_filter.mp h1).2; rw [H.irrefl] at this; cases this
          · exact H.self_not_mem_kOutBall (H.not_hasDirectedCycleLe_of_le (by omega) hHf) w h2
        have hc := Finset.card_le_univ (insert w (H.inNbrs w ∪ H.kOutBall (r - 1) w))
        rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
        omega
      have hsum_eq : ∑ v : Fin m, (H.inNbrs v).card = ∑ v : Fin m, (H.outNbrs v).card := by
        simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
      have hH_in2 : ∀ v : Fin m, (H.inNbrs v).card = 2 := fun v => by
        have hle_tot : ∑ u : Fin m, (H.inNbrs u).card ≤ 2 * m := by
          calc _ ≤ ∑ _u : Fin m, 2 := Finset.sum_le_sum fun u _ => hH_in_le2 u
            _ = 2 * m := by simp [mul_comm]
        have hge_tot : 2 * m ≤ ∑ u : Fin m, (H.outNbrs u).card := by
          calc 2 * m = ∑ _u : Fin m, 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun u _ => hHmin u
        exact (Finset.sum_eq_sum_iff_of_le (f := fun u => (H.inNbrs u).card) (g := fun _ => 2)
          (fun u _ => hH_in_le2 u)).mp
          (by rw [show ∑ _u : Fin m, 2 = 2 * m by simp [mul_comm]]; omega) v (Finset.mem_univ v)
      have hH_out2 : ∀ v : Fin m, (H.outNbrs v).card = 2 := fun v => by
        have hle_tot : ∑ u : Fin m, (H.inNbrs u).card = 2 * m := by simp [hH_in2, mul_comm]
        exact ((Finset.sum_eq_sum_iff_of_le (f := fun _ => 2) (g := fun u => (H.outNbrs u).card)
          (fun u _ => hHmin u)).mp
          (by rw [show ∑ _u : Fin m, 2 = 2 * m by simp [mul_comm]]; omega) v (Finset.mem_univ v)).symm
      -- Delete `z` to obtain `H'` on `2r` vertices with `e(H') = 4r - 2`, `Δ± ≤ 2`, `δ± ≥ 1`, `QFree(r + 1)`!
      let S : Finset (Fin m) := Finset.univ.erase z
      have hS_card : S.card = 2 * r := by simp [S, hm_eq]
      let eS : Fin (2 * r) ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
      let emb : Fin (2 * r) → Fin m := fun a => (eS a).val
      let H' : OrientedDigraph (2 * r) := inducedDigraph H emb
      have hH'_free : ¬H'.hasDirectedCycleLe (r + 1) := by
        rintro ⟨t, ht1, htr, a, hw⟩
        have hwf : ∀ (s : ℕ) (x y : Fin (2 * r)), H'.hasWalk s x y →
            ∃ f : Fin (s + 1) → Fin m, f ⟨0, by omega⟩ = emb x ∧ f ⟨s, by omega⟩ = emb y ∧
              (∀ i : Fin (s + 1), f i ≠ z) ∧
              ∀ i : Fin s, H.adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = true := by
          intro s; induction s with
          | zero => intro x y h; change x = y at h; subst h
                    exact ⟨fun _ => emb x, rfl, rfl, fun _ => (Finset.mem_erase.mp (eS x).property).1, fun i => Fin.elim0 i⟩
          | succ s ihs =>
              intro x y ⟨w, hxw, hwy⟩
              obtain ⟨g, hg0, hgs, hgz, hga⟩ := ihs w y hwy
              refine ⟨fun i => if hi : i.val = 0 then emb x else g ⟨i.val - 1, by omega⟩,
                by simp, by simp [hgs], fun i => by
                  dsimp only; split_ifs
                  · exact (Finset.mem_erase.mp (eS x).property).1
                  · exact hgz _,
                fun i => ?_⟩
              by_cases hi : i.val = 0
              · simp only [hi, ↓reduceDIte, zero_add, show ¬(1 = 0) by omega]
                change H.adj (emb x) (g ⟨0, by omega⟩) = true; rw [hg0]; exact hxw
              · simp only [hi, ↓reduceDIte, show i.val + 1 ≠ 0 by omega]
                have := hga ⟨i.val - 1, by omega⟩
                simpa [show i.val - 1 + 1 = i.val by omega] using this
        exact hH'free t (emb a) ht1 htr (hwf t a a hw)
      have hH'_do_le : ∀ a : Fin (2 * r), (H'.outNbrs a).card ≤ 2 := fun a =>
        (Finset.card_le_card_of_injOn emb
          (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ heq => eS.injective (Subtype.ext heq))).trans_eq (hH_out2 (emb a))
      have hH'_di_le : ∀ a : Fin (2 * r), (H'.inNbrs a).card ≤ 2 := fun a =>
        (Finset.card_le_card_of_injOn emb
          (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ heq => eS.injective (Subtype.ext heq))).trans_eq (hH_in2 (emb a))
      have hH'_do_ge1 : ∀ a : Fin (2 * r), 1 ≤ (H'.outNbrs a).card := fun a => by
        have hdrop : (H.outNbrs (emb a) \ {z}).card ≤ (H'.outNbrs a).card :=
          Finset.card_le_card_of_injOn (fun w => if hw : w ≠ z then eS.symm ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩ else a)
            (fun w hw => by
              have hne : w ≠ z := by simpa using (Finset.mem_sdiff.mp hw).2
              simp only [dite_eq_left hne]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change H.adj (emb a) (emb (eS.symm ⟨w, _⟩)) = true
              simpa [emb] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2)
            (fun w1 hw1 w2 hw2 heq => by
              have hne1 : w1 ≠ z := by simpa using (Finset.mem_sdiff.mp hw1).2
              have hne2 : w2 ≠ z := by simpa using (Finset.mem_sdiff.mp hw2).2
              simp only [dite_eq_left hne1, dite_eq_left hne2] at heq
              exact congrArg Subtype.val (eS.symm.injective heq))
        have hsdiff := Finset.card_sdiff_add_card_inter (H.outNbrs (emb a)) {z}
        have hinter : (H.outNbrs (emb a) ∩ {z}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans_eq (by simp)
        have := hH_out2 (emb a); omega
      have heH' : ∑ a : Fin (2 * r), ∑ b : Fin (2 * r), (if H'.adj a b = true then 1 else 0) = 4 * r - 2 := by
        have h1 : ∑ a : Fin (2 * r), ∑ b : Fin (2 * r), (if H'.adj a b = true then 1 else 0) =
            ∑ x ∈ S, ∑ y ∈ S, (if H.adj x y = true then 1 else 0) := by
          calc _ = ∑ a : Fin (2 * r), ∑ p : ↥S, if H.adj (emb a) p.val = true then 1 else 0 :=
                  Finset.sum_congr rfl fun a _ => Equiv.sum_comp eS _
            _ = ∑ p : ↥S, ∑ q : ↥S, if H.adj p.val q.val = true then 1 else 0 :=
                  Equiv.sum_comp eS (fun p : ↥S => ∑ q : ↥S, if H.adj p.val q.val = true then 1 else 0)
            _ = _ := by
                  calc ∑ p : ↥S, ∑ q : ↥S, (if H.adj p.val q.val = true then 1 else 0)
                      = ∑ p : ↥S, ∑ y ∈ S, (if H.adj p.val y = true then 1 else 0) :=
                          Finset.sum_congr rfl fun p _ => Finset.sum_coe_sort S (fun y => if H.adj p.val y = true then 1 else 0)
                    _ = ∑ x ∈ S, ∑ y ∈ S, (if H.adj x y = true then 1 else 0) :=
                          Finset.sum_coe_sort S (fun x => ∑ y ∈ S, if H.adj x y = true then 1 else 0)
        rw [h1]
        have hrow_S : ∀ x ∈ S, (∑ y ∈ S, if H.adj x y = true then 1 else 0) +
            (if H.adj x z = true then 1 else 0) = 2 := fun x _ => by
          have := hH_out2 x; rw [OrientedDigraph.outNbrs, Finset.card_filter,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)] at this
          dsimp only [S]; omega
        have htot := Finset.sum_congr rfl hrow_S
        rw [Finset.sum_add_distrib, Finset.sum_const, hS_card, smul_eq_mul] at htot
        have hin_z : ∑ x ∈ S, (if H.adj x z = true then 1 else 0) = 2 := by
          have := hH_in2 z; rw [OrientedDigraph.inNbrs, Finset.card_filter,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z), H.irrefl] at this
          simpa [S] using this
        omega
      -- Extract a shortest cycle `cyc` of length `L ≥ r + 2 ≥ 4` in `H'` and apply `key_arc_count_lemma`!
      have hex_cyc : ∃ L : ℕ, 1 ≤ L ∧ ∃ a : Fin (2 * r), H'.hasWalk L a a := by
        obtain ⟨L, hL1, _, a, ha⟩ := exists_cycle_of_min_outdeg_pos H' Finset.univ
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun a _ => by obtain ⟨b, hb⟩ := Finset.card_pos.mp (hH'_do_ge1 a)
                         exact ⟨b, Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩)
        exact ⟨L, hL1, a, ha⟩
      let L : ℕ := Nat.find hex_cyc
      obtain ⟨hL1, a0, hLcyc⟩ := Nat.find_spec hex_cyc
      have hL_ge : r + 2 ≤ L := by
        by_contra hlt; push Not at hlt; exact hH'_free ⟨L, hL1, by omega, a0, hLcyc⟩
      have hH'_free_L : ¬H'.hasDirectedCycleLe (L - 1) := fun ⟨t, h1, h2, a, ha⟩ =>
        Nat.find_min hex_cyc (by omega : t < L) ⟨h1, a, ha⟩
      have : NeZero L := ⟨by omega⟩
      have hwalk_path : ∀ (s : ℕ) (a b : Fin (2 * r)), H'.hasWalk s a b →
          ∃ f : Fin (s + 1) → Fin (2 * r), f ⟨0, by omega⟩ = a ∧ f ⟨s, by omega⟩ = b ∧
            ∀ i : Fin s, H'.adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = true := by
        intro s; induction s with
        | zero => intro a b h; change a = b at h; subst h; exact ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
        | succ s ihs =>
            intro a b ⟨w, haw, hwb⟩
            obtain ⟨g, hg0, hgs, hga⟩ := ihs w b hwb
            refine ⟨fun i => if hi : i.val = 0 then a else g ⟨i.val - 1, by omega⟩,
              by simp, by simp [hgs], fun i => ?_⟩
            by_cases hi : i.val = 0
            · simp only [hi, ↓reduceDIte, zero_add, show ¬(1 = 0) by omega]
              change H'.adj a (g ⟨0, Nat.succ_pos s⟩) = true
              rw [hg0]; exact haw
            · simp only [hi, ↓reduceDIte, show i.val + 1 ≠ 0 by omega]
              simpa [show i.val - 1 + 1 = i.val by omega] using hga ⟨i.val - 1, by omega⟩
      have hpath_sub : ∀ (f : Fin (L + 1) → Fin (2 * r)),
          (∀ i : Fin L, H'.adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = true) →
          ∀ (p q : ℕ) (hpq : p ≤ q) (hqL : q ≤ L), H'.hasWalk (q - p) (f ⟨p, by omega⟩) (f ⟨q, by omega⟩) := by
        intro f hfa p q hpq hqL
        have hg : ∀ d x (hx : x + d ≤ L), H'.hasWalk d (f ⟨x, by omega⟩) (f ⟨x + d, by omega⟩) := by
          intro d; induction d with
          | zero => intro _ _; exact rfl
          | succ d ihd =>
              intro x hx
              refine ⟨f ⟨x + 1, by omega⟩, hfa ⟨x, by omega⟩, ?_⟩
              exact (congrArg f (Fin.ext (by dsimp; omega) : (⟨x + 1 + d, by omega⟩ : Fin (L + 1)) = ⟨x + (d + 1), by omega⟩)) ▸ ihd (x + 1) (by omega)
        exact (congrArg f (Fin.ext (by dsimp; omega) : (⟨p + (q - p), by omega⟩ : Fin (L + 1)) = ⟨q, by omega⟩)) ▸ hg (q - p) p (by omega)
      obtain ⟨f, hf0, hfL, hfa⟩ := hwalk_path L a0 a0 hLcyc
      let cyc : ZMod L → Fin (2 * r) := fun x => f ⟨x.val, lt_trans (ZMod.val_lt x) (Nat.lt_succ_self L)⟩
      have hcyc_arc : ∀ x : ZMod L, H'.adj (cyc x) (cyc (x + 1)) = true := fun x => by
        have hstep := hfa ⟨x.val, ZMod.val_lt x⟩
        by_cases hlast : x.val + 1 < L
        · have hv : (x + 1).val = x.val + 1 := by
            rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt hlast]
          simpa [cyc, hv] using hstep
        · have hxL : x.val + 1 = L := by have := ZMod.val_lt x; omega
          have hv : (x + 1).val = 0 := by
            rw [ZMod.val_add, ZMod.val_one'' (by omega), hxL, Nat.mod_self]
          have hfeq : f ⟨x.val + 1, by omega⟩ = f ⟨0, by omega⟩ := by simp only [hxL, hfL, hf0]
          simpa [cyc, hv, hfeq] using hstep
      have hcyc_inj : Function.Injective cyc := fun x y heq => by
        by_contra hne
        have hxL := ZMod.val_lt x; have hyL := ZMod.val_lt y
        have hne' : x.val ≠ y.val := fun h => hne (by rw [← ZMod.natCast_zmod_val x, h, ZMod.natCast_zmod_val y])
        rcases lt_or_gt_of_ne hne' with hlt' | hgt'
        · have hw := hpath_sub f hfa x.val y.val (by omega) (by omega)
          dsimp only [cyc] at heq; rw [← heq] at hw
          exact Nat.find_min hex_cyc (by omega : y.val - x.val < L) ⟨by omega, _, hw⟩
        · have hw := hpath_sub f hfa y.val x.val (by omega) (by omega)
          dsimp only [cyc] at heq; rw [heq] at hw
          exact Nat.find_min hex_cyc (by omega : x.val - y.val < L) ⟨by omega, _, hw⟩
      let C : Finset (Fin (2 * r)) := Finset.univ.image cyc
      let R : Finset (Fin (2 * r)) := Finset.univ \ C
      have hC_card : C.card = L := by rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, ZMod.card]
      have hR_card : R.card + L = 2 * r := by
        rw [← hC_card]; simpa [R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
      have hkey := key_arc_count_lemma (by omega : 4 ≤ L) H' hH'_free_L hH'_do_le hH'_di_le
        cyc hcyc_inj hcyc_arc R Finset.disjoint_sdiff (by omega)
      have heCC : ∑ a ∈ C, ∑ b ∈ C, (if H'.adj a b = true then 1 else 0) = L := by
        have hno_chord : ∀ x y : ZMod L, H'.adj (cyc x) (cyc y) = true → y = x + 1 := fun x y hxy => by
          by_contra hne
          have hcyc_wk : ∀ (d : ℕ) (a : ZMod L), H'.hasWalk d (cyc a) (cyc (a + (d : ZMod L))) := fun d => by
            induction d with
            | zero => intro a; simp; rfl
            | succ d ihd =>
                intro a; refine ⟨cyc (a + 1), hcyc_arc a, ?_⟩
                simpa [show a + 1 + (d : ZMod L) = a + ((d + 1 : ℕ) : ZMod L) by push_cast; ring] using ihd (a + 1)
          have hcw := hcyc_wk (x - y).val y; rw [ZMod.natCast_zmod_val, add_sub_cancel] at hcw
          have hlen_lt : (x - y).val + 1 < L := by
            have := ZMod.val_lt (x - y)
            by_contra hge; push Not at hge
            have hval : (x - y).val = L - 1 := by omega
            have heq : x - y = -1 := by
              calc x - y = ((L - 1 : ℕ) : ZMod L) := by rw [← hval, ZMod.natCast_zmod_val]
                _ = -1 := by rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
            exact hne (by linear_combination -heq)
          exact Nat.find_min hex_cyc hlen_lt ⟨by omega, cyc x, ⟨cyc y, hxy, hcw⟩⟩
        rw [Finset.sum_image (fun _ _ _ _ h => hcyc_inj h)]
        calc ∑ x : ZMod L, ∑ b ∈ C, (if H'.adj (cyc x) b = true then 1 else 0)
            = ∑ x : ZMod L, 1 := Finset.sum_congr rfl fun x _ => by
                rw [Finset.sum_image (fun _ _ _ _ h => hcyc_inj h),
                  Finset.sum_eq_single_of_mem (x + 1) (Finset.mem_univ _)]
                · simp [hcyc_arc x]
                · intro y _ hy; simp [Bool.eq_false_iff.mpr fun h => hy (hno_chord x y h)]
          _ = L := by simp
      have heH'_split : (∑ a ∈ C, ∑ b ∈ C, if H'.adj a b = true then 1 else 0) +
          (∑ a ∈ C, ∑ b ∈ R, if H'.adj a b = true then 1 else 0) +
          (∑ a ∈ R, ∑ b ∈ C, if H'.adj a b = true then 1 else 0) +
          (∑ a ∈ R, ∑ b ∈ R, if H'.adj a b = true then 1 else 0) = 4 * r - 2 := by
        rw [← heH']
        have hu : C ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
        rw [← hu, Finset.sum_union Finset.disjoint_sdiff]
        have h1 : ∑ a ∈ C, ∑ b ∈ C ∪ R, (if H'.adj a b = true then 1 else 0) =
            (∑ a ∈ C, ∑ b ∈ C, if H'.adj a b = true then 1 else 0) +
            ∑ a ∈ C, ∑ b ∈ R, if H'.adj a b = true then 1 else 0 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => Finset.sum_union Finset.disjoint_sdiff
        have h2 : ∑ a ∈ R, ∑ b ∈ C ∪ R, (if H'.adj a b = true then 1 else 0) =
            (∑ a ∈ R, ∑ b ∈ C, if H'.adj a b = true then 1 else 0) +
            ∑ a ∈ R, ∑ b ∈ R, if H'.adj a b = true then 1 else 0 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => Finset.sum_union Finset.disjoint_sdiff
        rw [h1, h2]; ring
      dsimp only at hkey; dsimp only [C] at heCC heH'_split; omega
    -- Main inductive step (`k ≥ 3`): shells `S_j = X_j \ X_{j-1}` around `u`!
    let X : ℕ → Finset (Fin n) := fun j => D.kOutBall j u
    let S : ℕ → Finset (Fin n) := fun j => X (j + 1) \ X j
    have hX_mono : ∀ j, X j ⊆ X (j + 1) := fun j v hv => by
      obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff j u v).mp (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff (j + 1) u v).mpr ⟨t, h1, by omega, hwk⟩⟩
    have hX1_eq : X 1 = D.outNbrs u := by
      ext v; simp only [X, OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
        Finset.mem_univ, true_and, D.cumBall_eq_true_iff]
      exact ⟨fun ⟨t, h1, h2, hw⟩ => by
          have ht : t = 1 := by omega
          subst ht; rcases hw with ⟨z, huz, hzv⟩; change z = v at hzv; subst hzv; exact huz,
        fun h => ⟨1, le_rfl, le_rfl, ⟨v, h, rfl⟩⟩⟩
    have hno_xu : ∀ j, j ≤ k - 1 → ∀ x ∈ X j, D.adj x u = false := fun j hj x hx =>
      Bool.eq_false_iff.mpr fun hxu => by
        obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff j u x).mp (Finset.mem_filter.mp hx).2
        exact hfree ⟨t + 1, by omega, by omega, u, D.hasWalk_trans hwk ⟨u, hxu, rfl⟩⟩
    have hteles : ∀ m, 1 ≤ m → (X m).card = (D.outNbrs u).card + ∑ j ∈ Finset.Ico 1 m, (S j).card := fun m hm => by
      induction m with
      | zero => omega
      | succ m ihm =>
          by_cases hm0 : m = 0
          · subst hm0; simp [hX1_eq]
          · have := ihm (by omega)
            rw [Finset.sum_Ico_succ_top (by omega)]
            have hu : (X (m + 1)).card = (X m).card + (S m).card := by
              have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := X m) (t := X (m + 1)))
              rwa [Finset.union_sdiff_of_subset (hX_mono m)] at h
            omega
    by_contra hlt; push Not at hlt
    -- Case 1: some shell `S j` (`1 ≤ j ≤ k - 1`) is empty ⇒ `D[X j]` has `δ⁺ ≥ 2`, so `|X j| ≥ 2k + 1`.
    have hS_ne : ∀ j, 1 ≤ j → j ≤ k - 1 → 1 ≤ (S j).card := fun j hj1 hjk => by
      by_contra h0; push Not at h0
      have hSe : S j = ∅ := Finset.card_eq_zero.mp (by omega)
      have hclosed : ∀ x ∈ X j, ∀ y : Fin n, D.adj x y = true → y ∈ X j := fun x hx y hxy => by
        obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff j u x).mp (Finset.mem_filter.mp hx).2
        have hy_next : y ∈ X (j + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff (j + 1) u y).mpr ⟨t + 1, by omega, by omega, D.hasWalk_trans hwk ⟨y, hxy, rfl⟩⟩⟩
        by_contra hnot
        have : y ∈ S j := Finset.mem_sdiff.mpr ⟨hy_next, hnot⟩
        simp [hSe] at this
      have hXj_pos : 0 < (X j).card := by
        have hsub : D.outNbrs u ⊆ X j := fun v hv =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff j u v).mpr
            ⟨1, le_rfl, hj1, ⟨v, (Finset.mem_filter.mp hv).2, rfl⟩⟩⟩
        have := Finset.card_le_card hsub; have := hmin u; omega
      let eX : Fin (X j).card ≃ ↥(X j) := (Fintype.equivFinOfCardEq (by simp)).symm
      let embX : Fin (X j).card → Fin n := fun a => (eX a).val
      let DX : OrientedDigraph (X j).card := inducedDigraph D embX
      have hDX_min : ∀ a : Fin (X j).card, 2 ≤ (DX.outNbrs a).card := fun a =>
        (hmin (embX a)).trans <|
        Finset.card_le_card_of_injOn
          (fun y => if hy : y ∈ X j then eX.symm ⟨y, hy⟩ else a)
          (fun y hy => by
            have hyX := hclosed (embX a) (eX a).property y (Finset.mem_filter.mp hy).2
            simp only [dite_eq_left hyX]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change D.adj (embX a) (embX (eX.symm ⟨y, hyX⟩)) = true
            simpa [embX] using (Finset.mem_filter.mp hy).2)
          (fun y1 hy1 y2 hy2 heq => by
            have h1 := hclosed (embX a) (eX a).property y1 (Finset.mem_filter.mp hy1).2
            have h2 := hclosed (embX a) (eX a).property y2 (Finset.mem_filter.mp hy2).2
            simp only [dite_eq_left h1, dite_eq_left h2] at heq
            exact congrArg Subtype.val (eX.symm.injective heq))
      have h2k1 := hSubA k (by omega) le_rfl hXj_pos DX
        (inducedDigraph_not_hasDirectedCycleLe D embX hfree) hDX_min
      have hXj_le : (X j).card ≤ (X k).card := Finset.card_le_card fun v hv => by
        obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff j u v).mp (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff k u v).mpr ⟨t, h1, by omega, hwk⟩⟩
      change (X k).card < 2 * k at hlt; omega
    -- Case 2: if all `S j` (`1 ≤ j ≤ k - 1`) have size `≥ 2`, then `|X k| ≥ 2 + 2(k - 1) = 2k`.
    let ones : Finset ℕ := (Finset.Ico 1 k).filter fun j => (S j).card = 1
    have hones_ne : ones.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hge2 : ∑ j ∈ Finset.Ico 1 k, 2 ≤ ∑ j ∈ Finset.Ico 1 k, (S j).card :=
        Finset.sum_le_sum fun j hj => by
          have hj1 := (Finset.mem_Ico.mp hj).1; have hjk := (Finset.mem_Ico.mp hj).2
          have hpos := hS_ne j hj1 (by omega)
          have hne1 : (S j).card ≠ 1 := fun h1 => by
            have : j ∈ ones := Finset.mem_filter.mpr ⟨hj, h1⟩; simp [he] at this
          omega
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hge2
      have ht := hteles k (by omega); have := hmin u
      change (X k).card < 2 * k at hlt; omega
    -- Case 3: Pick largest `r ∈ ones` (`S r = {z}`), so `|S j| ≥ 2` for `r < j < k`!
    obtain ⟨r, hr_mem, hr_max⟩ := ones.exists_max_image id hones_ne
    have hr_ico := Finset.mem_filter.mp hr_mem
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr_ico.1).1
    have hrk : r ≤ k - 1 := by have := (Finset.mem_Ico.mp hr_ico.1).2; omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hr_ico.2
    have hz_not_Xr : z ∉ X r := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2
    have hz_in_next : z ∈ X (r + 1) := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
    have hXr_ge : 2 * r + 1 ≤ (X r).card := by
      by_cases hr_eq1 : r = 1
      · subst hr_eq1
        have hpos : ∀ x ∈ X 1, ∃ y ∈ X 1, D.adj x y = true := fun x hx => by
          have hsub : D.outNbrs x ⊆ insert z (X 1) := fun y hy => by
            have hxy := (Finset.mem_filter.mp hy).2
            have hx_wk := (D.cumBall_eq_true_iff 1 u x).mp (Finset.mem_filter.mp hx).2
            obtain ⟨t, h1, h2, hwk⟩ := hx_wk
            have hy_next : y ∈ X 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff 2 u y).mpr ⟨t + 1, by omega, by omega, D.hasWalk_trans hwk ⟨y, hxy, rfl⟩⟩⟩
            by_cases hyX : y ∈ X 1
            · exact Finset.mem_insert_of_mem hyX
            · have hyS : y ∈ S 1 := Finset.mem_sdiff.mpr ⟨hy_next, hyX⟩
              rw [hz_eq, Finset.mem_singleton] at hyS; subst hyS; exact Finset.mem_insert_self _ _
          have hsdiff := Finset.card_sdiff_add_card_inter (D.outNbrs x) {z}
          have hinter : (D.outNbrs x ∩ {z}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans_eq (by simp)
          have hminx := hmin x
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (D.outNbrs x \ {z}).card)
          have hy_in := hsub (Finset.mem_sdiff.mp hy).1
          have hy_ne : y ≠ z := by simpa using (Finset.mem_sdiff.mp hy).2
          exact ⟨y, (Finset.mem_insert.mp hy_in).resolve_left hy_ne, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2⟩
        have hX1_ne : (X 1).Nonempty := Finset.card_pos.mp (by rw [hX1_eq]; have := hmin u; omega)
        obtain ⟨t, ht1, ht_le, v, hcyc⟩ := exists_cycle_of_min_outdeg_pos D (X 1) hX1_ne hpos
        by_contra hlt'; push Not at hlt'
        exact hfree ⟨t, ht1, by omega, v, hcyc⟩
      · have hr2 : 2 ≤ r := by omega
        -- Build `H*` on `X r ∪ {z}` (with arcs `z → s` for `s ∈ S1 = outNbrs u`).
        let Vstar : Finset (Fin n) := insert z (X r)
        have hVstar_card : Vstar.card = (X r).card + 1 := Finset.card_insert_of_notMem hz_not_Xr
        let eH : Fin Vstar.card ≃ ↥Vstar := (Fintype.equivFinOfCardEq (by simp)).symm
        let zH : Fin Vstar.card := eH.symm ⟨z, Finset.mem_insert_self z (X r)⟩
        have hzH_val : (eH zH).val = z := congrArg Subtype.val (eH.apply_symm_apply _)
        let Hstar : OrientedDigraph Vstar.card :=
          { adj := fun a b =>
              if a = zH then D.adj u (eH b).val
              else D.adj (eH a).val (eH b).val
            irrefl := fun a => by
              by_cases ha : a = zH
              · subst ha; rw [ite_eq_left rfl, hzH_val]
                exact Bool.eq_false_iff.mpr fun huz => by
                  have hu_mem : z ∈ X 1 := by rw [hX1_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
                  have hsub : X 1 ⊆ X r := fun v hv => by
                    obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 1 u v).mp (Finset.mem_filter.mp hv).2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff r u v).mpr ⟨t, h1, by omega, hw⟩⟩
                  exact hz_not_Xr (hsub hu_mem)
              · rw [ite_eq_right ha]; exact D.irrefl _
            antisymm := fun a b hab => by
              by_cases ha : a = zH
              · subst ha; rw [ite_eq_left rfl] at hab
                have hba : b ≠ zH := fun heq => by
                  subst heq; rw [hzH_val] at hab
                  have : z ∈ X 1 := by rw [hX1_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
                  have hsub : X 1 ⊆ X r := fun v hv => by
                    obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 1 u v).mp (Finset.mem_filter.mp hv).2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff r u v).mpr ⟨t, h1, by omega, hw⟩⟩
                  exact hz_not_Xr (hsub this)
                rw [ite_eq_right hba, hzH_val]
                exact Bool.eq_false_iff.mpr fun hbz =>
                  hz_not_Xr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (D.cumBall_eq_true_iff r u z).mpr ⟨2, by omega, hr2,
                      ⟨(eH b).val, hab, z, hbz, rfl⟩⟩⟩)
              · by_cases hb : b = zH
                · subst hb; rw [ite_eq_right ha, hzH_val] at hab; rw [ite_eq_left rfl]
                  exact Bool.eq_false_iff.mpr fun hua =>
                    hz_not_Xr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (D.cumBall_eq_true_iff r u z).mpr ⟨2, by omega, hr2,
                        ⟨(eH a).val, hua, z, hab, rfl⟩⟩⟩)
                · rw [ite_eq_right ha] at hab; rw [ite_eq_right hb]; exact D.antisymm _ _ hab }
        -- Check all 3 hypotheses of `hSubB` on `(Hstar, zH)`.
        have hH_min : ∀ a : Fin Vstar.card, 2 ≤ (Hstar.outNbrs a).card := fun a => by
          by_cases ha : a = zH
          · subst ha
            exact (hmin u).trans <|
            Finset.card_le_card_of_injOn
              (fun y => if hy : y ∈ Vstar then eH.symm ⟨y, hy⟩ else zH)
              (fun y hy => by
                have hyX : y ∈ X r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (D.cumBall_eq_true_iff r u y).mpr ⟨1, le_rfl, hr1, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
                have hyV : y ∈ Vstar := Finset.mem_insert_of_mem hyX
                simp only [dite_eq_left hyV]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [show Hstar.adj zH (eH.symm ⟨y, hyV⟩) = D.adj u (eH (eH.symm ⟨y, hyV⟩)).val from ite_eq_left rfl]
                simpa using (Finset.mem_filter.mp hy).2)
              (fun y1 hy1 y2 hy2 heq => by
                have h1 : y1 ∈ Vstar := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (D.cumBall_eq_true_iff r u y1).mpr ⟨1, le_rfl, hr1, ⟨y1, (Finset.mem_filter.mp hy1).2, rfl⟩⟩⟩)
                have h2 : y2 ∈ Vstar := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (D.cumBall_eq_true_iff r u y2).mpr ⟨1, le_rfl, hr1, ⟨y2, (Finset.mem_filter.mp hy2).2, rfl⟩⟩⟩)
                simp only [dite_eq_left h1, dite_eq_left h2] at heq
                exact congrArg Subtype.val (eH.symm.injective heq))
          · have haX : (eH a).val ∈ X r := (Finset.mem_insert.mp (eH a).property).resolve_left
              (fun heq => ha (eH.injective (Subtype.ext (heq.trans hzH_val.symm))))
            exact (hmin (eH a).val).trans <|
            Finset.card_le_card_of_injOn
              (fun y => if hy : y ∈ Vstar then eH.symm ⟨y, hy⟩ else zH)
              (fun y hy => by
                have hay := (Finset.mem_filter.mp hy).2
                obtain ⟨t, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff r u (eH a).val).mp (Finset.mem_filter.mp haX).2
                have hy_next : y ∈ X (r + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (D.cumBall_eq_true_iff (r + 1) u y).mpr ⟨t + 1, by omega, by omega, D.hasWalk_trans hwk ⟨y, hay, rfl⟩⟩⟩
                have hyV : y ∈ Vstar := by
                  by_cases hyX : y ∈ X r
                  · exact Finset.mem_insert_of_mem hyX
                  · have : y ∈ S r := Finset.mem_sdiff.mpr ⟨hy_next, hyX⟩
                    rw [hz_eq, Finset.mem_singleton] at this; subst this; exact Finset.mem_insert_self _ _
                simp only [dite_eq_left hyV]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                change (if a = zH then D.adj u (eH (eH.symm ⟨y, hyV⟩)).val else D.adj (eH a).val (eH (eH.symm ⟨y, hyV⟩)).val) = true
                simpa [ha] using hay)
              (fun y1 hy1 y2 hy2 heq => by
                have h1 : y1 ∈ Vstar := by
                  obtain ⟨t, h1', h2', hwk⟩ := (D.cumBall_eq_true_iff r u (eH a).val).mp (Finset.mem_filter.mp haX).2
                  have hn : y1 ∈ X (r + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (D.cumBall_eq_true_iff (r + 1) u y1).mpr ⟨t + 1, by omega, by omega, D.hasWalk_trans hwk ⟨y1, (Finset.mem_filter.mp hy1).2, rfl⟩⟩⟩
                  by_cases hx : y1 ∈ X r
                  · exact Finset.mem_insert_of_mem hx
                  · have : y1 ∈ S r := Finset.mem_sdiff.mpr ⟨hn, hx⟩
                    rw [hz_eq, Finset.mem_singleton] at this; subst this; exact Finset.mem_insert_self _ _
                have h2 : y2 ∈ Vstar := by
                  obtain ⟨t, h1', h2', hwk⟩ := (D.cumBall_eq_true_iff r u (eH a).val).mp (Finset.mem_filter.mp haX).2
                  have hn : y2 ∈ X (r + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (D.cumBall_eq_true_iff (r + 1) u y2).mpr ⟨t + 1, by omega, by omega, D.hasWalk_trans hwk ⟨y2, (Finset.mem_filter.mp hy2).2, rfl⟩⟩⟩
                  by_cases hx : y2 ∈ X r
                  · exact Finset.mem_insert_of_mem hx
                  · have : y2 ∈ S r := Finset.mem_sdiff.mpr ⟨hn, hx⟩
                    rw [hz_eq, Finset.mem_singleton] at this; subst this; exact Finset.mem_insert_self _ _
                simp only [dite_eq_left h1, dite_eq_left h2] at heq
                exact congrArg Subtype.val (eH.symm.injective heq))
        have hH_free : ¬Hstar.hasDirectedCycleLe r := by
          intro hcyc
          have hex : ∃ t : ℕ, 1 ≤ t ∧ ∃ a : Fin Vstar.card, Hstar.hasWalk t a a := by
            obtain ⟨t, ht1, _, a, hw⟩ := hcyc; exact ⟨t, ht1, a, hw⟩
          let t0 := Nat.find hex
          obtain ⟨ht0_pos, a0, hwa0⟩ := Nat.find_spec hex
          have ht0_le : t0 ≤ r := by
            obtain ⟨t, ht1, htr, a, hw⟩ := hcyc
            exact (Nat.find_min' hex ⟨ht1, a, hw⟩).trans htr
          have ht0_ge2 : 2 ≤ t0 := by
            by_contra h; have h1 : t0 = 1 := by omega
            have hwa1 : Hstar.hasWalk 1 a0 a0 := h1 ▸ hwa0
            rcases hwa1 with ⟨w, hw, hw2⟩; change w = a0 at hw2; subst hw2
            rw [Hstar.irrefl] at hw; cases hw
          have hex_fn : ∀ (s : ℕ) (a b : Fin Vstar.card), Hstar.hasWalk s a b →
              ∃ f : Fin (s + 1) → Fin Vstar.card, f ⟨0, Nat.succ_pos s⟩ = a ∧ f ⟨s, Nat.lt_succ_self s⟩ = b ∧
                ∀ i : Fin s, Hstar.adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = true := fun s => by
            induction s with
            | zero =>
                intro a b h; change a = b at h; subst h
                exact ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
            | succ s ihs =>
                intro a b ⟨w, haw, hwb⟩
                obtain ⟨g, hg0, hgs, hga⟩ := ihs w b hwb
                refine ⟨fun i => if hi : i.val = 0 then a else g ⟨i.val - 1, by omega⟩,
                  by simp, by simp [hgs], fun i => ?_⟩
                by_cases h0 : i.val = 0
                · simp only [h0, ↓reduceDIte, zero_add]
                  have : (if h : (1 : ℕ) = 0 then a else g ⟨1 - 1, by omega⟩) = g ⟨0, Nat.succ_pos s⟩ := by simp
                  rw [this, hg0]; exact haw
                · simp only [h0, ↓reduceDIte, show i.val + 1 ≠ 0 by omega]
                  have := hga ⟨i.val - 1, by omega⟩
                  simpa [show i.val - 1 + 1 = i.val by omega] using this
          obtain ⟨f, hf0, hft, hfa⟩ := hex_fn t0 a0 a0 hwa0
          have hwalk_avoid : ∀ (g : Fin (t0 + 1) → Fin Vstar.card),
              (∀ i : Fin t0, Hstar.adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) = true) →
              ∀ (s x : ℕ) (hx : x + s ≤ t0),
                (∀ (j : ℕ) (hj1 : x ≤ j) (hj2 : j < x + s), g ⟨j, by omega⟩ ≠ zH) →
                D.hasWalk s (eH (g ⟨x, by omega⟩)).val (eH (g ⟨x + s, by omega⟩)).val :=
            fun g hga s => by
              induction s with
              | zero => intro _ _ _; exact rfl
              | succ s ihs =>
                  intro x hx hnz
                  have hne := hnz x le_rfl (by omega)
                  have hstep := hga ⟨x, by omega⟩
                  have heq_adj : Hstar.adj (g ⟨x, by omega⟩) (g ⟨x + 1, by omega⟩) =
                      D.adj (eH (g ⟨x, by omega⟩)).val (eH (g ⟨x + 1, by omega⟩)).val := ite_eq_right hne
                  rw [heq_adj] at hstep
                  refine ⟨(eH (g ⟨x + 1, by omega⟩)).val, hstep, ?_⟩
                  have hw := ihs (x + 1) (by omega) (fun j hj1 hj2 => hnz j (by omega) (by omega))
                  exact (congrArg (fun i => (eH (g i)).val)
                    (Fin.ext (by dsimp; omega) : (⟨x + 1 + s, by omega⟩ : Fin (t0 + 1)) = ⟨x + (s + 1), by omega⟩)) ▸ hw
          by_cases hhit : ∃ i : Fin t0, f ⟨i.val, by omega⟩ = zH
          · obtain ⟨i0, hi0⟩ := hhit
            let g : Fin (t0 + 1) → Fin Vstar.card :=
              fun j => f ⟨(i0.val + j.val) % t0, lt_trans (Nat.mod_lt _ ht0_pos) (Nat.lt_succ_self t0)⟩
            have hg0 : g ⟨0, by omega⟩ = zH := by
              change f ⟨(i0.val + 0) % t0, _⟩ = zH
              have : (i0.val + 0) % t0 = i0.val := by rw [add_zero]; exact Nat.mod_eq_of_lt i0.isLt
              exact (congrArg f (Fin.ext this : (⟨(i0.val + 0) % t0, lt_trans (Nat.mod_lt _ ht0_pos) (Nat.lt_succ_self t0)⟩ : Fin (t0 + 1)) = ⟨i0.val, lt_trans i0.isLt (Nat.lt_succ_self t0)⟩)).trans hi0
            have hgt : g ⟨t0, by omega⟩ = zH := by
              change f ⟨(i0.val + t0) % t0, _⟩ = zH
              have : (i0.val + t0) % t0 = i0.val := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt i0.isLt
              exact (congrArg f (Fin.ext this : (⟨(i0.val + t0) % t0, lt_trans (Nat.mod_lt _ ht0_pos) (Nat.lt_succ_self t0)⟩ : Fin (t0 + 1)) = ⟨i0.val, lt_trans i0.isLt (Nat.lt_succ_self t0)⟩)).trans hi0
            have hga : ∀ j : Fin t0, Hstar.adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩) = true := fun j => by
              let m := (i0.val + j.val) % t0
              have hm_lt : m < t0 := Nat.mod_lt _ ht0_pos
              have hm1_eq : (i0.val + (j.val + 1)) % t0 = if m + 1 < t0 then m + 1 else 0 := by
                have hadd : i0.val + (j.val + 1) = (i0.val + j.val) + 1 := by omega
                rw [hadd]
                by_cases hlt' : m + 1 < t0
                · rw [ite_eq_left hlt']
                  have := Nat.add_mod (i0.val + j.val) 1 t0
                  rw [Nat.mod_eq_of_lt (by omega : 1 < t0)] at this
                  change (i0.val + j.val + 1) % t0 = m + 1
                  have hmlt' : (i0.val + j.val) % t0 + 1 < t0 := hlt'
                  rw [this, Nat.mod_eq_of_lt hmlt']
                · rw [ite_eq_right hlt']
                  have hm_eq : m + 1 = t0 := by omega
                  have := Nat.add_mod (i0.val + j.val) 1 t0
                  rw [Nat.mod_eq_of_lt (by omega : 1 < t0)] at this
                  change (i0.val + j.val + 1) % t0 = 0
                  rw [this, show (i0.val + j.val) % t0 + 1 = t0 from hm_eq, Nat.mod_self]
              have hstep := hfa ⟨m, hm_lt⟩
              by_cases hlt' : m + 1 < t0
              · rw [ite_eq_left hlt'] at hm1_eq
                change Hstar.adj (f ⟨m, _⟩) (f ⟨(i0.val + (j.val + 1)) % t0, _⟩) = true
                have : (⟨(i0.val + (j.val + 1)) % t0, lt_trans (Nat.mod_lt _ ht0_pos) (Nat.lt_succ_self t0)⟩ : Fin (t0 + 1)) = ⟨m + 1, by omega⟩ :=
                  Fin.ext hm1_eq
                rwa [this]
              · rw [ite_eq_right hlt'] at hm1_eq
                have hm_eq : m + 1 = t0 := by omega
                change Hstar.adj (f ⟨m, _⟩) (f ⟨(i0.val + (j.val + 1)) % t0, _⟩) = true
                have h1 : (⟨(i0.val + (j.val + 1)) % t0, lt_trans (Nat.mod_lt _ ht0_pos) (Nat.lt_succ_self t0)⟩ : Fin (t0 + 1)) = ⟨0, by omega⟩ :=
                  Fin.ext hm1_eq
                have h2 : (⟨m + 1, by omega⟩ : Fin (t0 + 1)) = ⟨t0, by omega⟩ := Fin.ext hm_eq
                rw [h1, hf0, ← hft, ← h2]; exact hstep
            have hgnz : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjt : j < t0), g ⟨j, by omega⟩ ≠ zH := fun j hj1 hjt hgz => by
              have hsubw : ∀ s x (hx : x + s ≤ t0),
                  Hstar.hasWalk s (g ⟨x, by omega⟩) (g ⟨x + s, by omega⟩) := fun s => by
                induction s with
                | zero => intro _ _; exact rfl
                | succ s ihs =>
                    intro x hx
                    refine ⟨g ⟨x + 1, by omega⟩, hga ⟨x, by omega⟩, ?_⟩
                    exact (congrArg g (Fin.ext (by dsimp; omega) : (⟨x + 1 + s, by omega⟩ : Fin (t0 + 1)) = ⟨x + (s + 1), by omega⟩)) ▸ ihs (x + 1) (by omega)
              have hwj : Hstar.hasWalk j zH zH := by
                have h := hsubw j 0 (by omega)
                simp only [zero_add] at h
                rwa [hg0, hgz] at h
              exact Nat.find_min hex hjt (show 1 ≤ j ∧ ∃ a, Hstar.hasWalk j a a from ⟨hj1, zH, hwj⟩)
            have hstep0 : D.adj u (eH (g ⟨1, by omega⟩)).val = true := by
              have := hga ⟨0, ht0_pos⟩
              have h0 : g ⟨0, by omega⟩ = zH := hg0
              change Hstar.adj (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) = true at this
              rw [h0] at this; simpa [Hstar] using this
            have hrest : D.hasWalk (t0 - 1) (eH (g ⟨1, by omega⟩)).val (eH (g ⟨t0, by omega⟩)).val := by
              have h := hwalk_avoid g hga (t0 - 1) 1 (by omega)
                (fun j hj1 hj2 => hgnz j hj1 (by omega))
              have heq_t : (⟨1 + (t0 - 1), by omega⟩ : Fin (t0 + 1)) = ⟨t0, by omega⟩ := Fin.ext (by dsimp; omega)
              exact (congrArg (fun i => (eH (g i)).val) heq_t) ▸ h
            have hwk_uz : D.hasWalk t0 u z := by
              have h1 : D.hasWalk (t0 - 1 + 1) u (eH (g ⟨t0, by omega⟩)).val := ⟨(eH (g ⟨1, by omega⟩)).val, hstep0, hrest⟩
              have h2 : (eH (g ⟨t0, by omega⟩)).val = z := by rw [hgt, hzH_val]
              rw [h2, show t0 - 1 + 1 = t0 by omega] at h1; exact h1
            exact hz_not_Xr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff r u z).mpr ⟨t0, ht0_pos, ht0_le, hwk_uz⟩⟩)
          · push Not at hhit
            have hw := hwalk_avoid f hfa t0 0 (by omega) (fun j _ hj => hhit ⟨j, by omega⟩)
            simp only [zero_add] at hw
            rw [hf0, hft] at hw
            exact hfree ⟨t0, ht0_pos, by omega, (eH a0).val, hw⟩
        have hH'_free : ∀ (t : ℕ) (a : Fin Vstar.card), 1 ≤ t → t ≤ r + 1 →
            ¬∃ f : Fin (t + 1) → Fin Vstar.card, f ⟨0, by omega⟩ = a ∧ f ⟨t, by omega⟩ = a ∧
              (∀ i : Fin (t + 1), f i ≠ zH) ∧
              ∀ i : Fin t, Hstar.adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = true := by
          intro t a ht1 htr ⟨f, hf0, hft, hfnz, hfa⟩
          have hwk : ∀ s (x : ℕ) (hx : x + s ≤ t),
              D.hasWalk s (eH (f ⟨x, by omega⟩)).val (eH (f ⟨x + s, by omega⟩)).val := fun s => by
            induction s with
            | zero => intro _ _; exact rfl
            | succ s ihs =>
                intro x hx
                have hstep := hfa ⟨x, by omega⟩
                have hne := hfnz ⟨x, by omega⟩
                have heq_adj : Hstar.adj (f ⟨x, by omega⟩) (f ⟨x + 1, by omega⟩) =
                    D.adj (eH (f ⟨x, by omega⟩)).val (eH (f ⟨x + 1, by omega⟩)).val := ite_eq_right hne
                rw [heq_adj] at hstep
                have heq_t : (⟨x + 1 + s, by omega⟩ : Fin (t + 1)) = ⟨x + (s + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                exact ⟨(eH (f ⟨x + 1, by omega⟩)).val, hstep,
                  (congrArg (fun i => (eH (f i)).val) heq_t) ▸ ihs (x + 1) (by omega)⟩
          have hc : D.hasWalk t (eH a).val (eH a).val := by
            have h := hwk t 0 (by omega)
            have h0 : f ⟨0, by omega⟩ = a := hf0
            have ht' : f ⟨0 + t, by omega⟩ = a := by simpa using hft
            rwa [h0, ht'] at h
          exact hfree ⟨t, ht1, by omega, (eH a).val, hc⟩
        have h := hSubB r hr1 hrk Hstar zH hH_min hH_free hH'_free
        omega
    -- Combine: `|X k| = |X r| + ∑_{j=r}^{k-1} |S j| ≥ (2r + 1) + 1 + 2(k - r - 1) = 2k`!
    have hsplit : ∑ j ∈ Finset.Ico 1 k, (S j).card =
        (∑ j ∈ Finset.Ico 1 r, (S j).card) + (S r).card + ∑ j ∈ Finset.Ico (r + 1) k, (S j).card := by
      have h1 := (Finset.sum_Ico_consecutive (fun j => (S j).card) hr1 (by omega : r ≤ k)).symm
      rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega : r < k)]; ring
    have htail_ge : 2 * (k - (r + 1)) ≤ ∑ j ∈ Finset.Ico (r + 1) k, (S j).card := by
      calc 2 * (k - (r + 1)) = ∑ _j ∈ Finset.Ico (r + 1) k, 2 := by simp [Nat.card_Ico, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j hj => by
              have hj1 := (Finset.mem_Ico.mp hj).1; have hjk := (Finset.mem_Ico.mp hj).2
              have hpos := hS_ne j (by omega) (by omega)
              have hne1 : (S j).card ≠ 1 := fun h1 => by
                have hm : j ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjk⟩, h1⟩
                have := hr_max j hm; dsimp only [id] at this; omega
              omega
    have ht_k : (X k).card = (D.outNbrs u).card + ∑ j ∈ Finset.Ico 1 k, (S j).card := hteles k (by omega)
    have ht_r : (X r).card = (D.outNbrs u).card + ∑ j ∈ Finset.Ico 1 r, (S j).card := hteles r hr1
    change (X k).card < 2 * k at hlt
    omega

/-- Dual of `G3-1`: on every finite `QFree(k)` digraph (`k ≥ 1`) with `δ⁻(D) ≥ 2`,
    every vertex `u` satisfies `2 * k ≤ |B_k⁻(u) \ {u}|`. -/
theorem deltaInGe2_pointwise_kInBall_ge_two_k (k : ℕ) (hk : 1 ≤ k) {n : ℕ}
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hmin : ∀ v : Fin n, 2 ≤ (D.inNbrs v).card) (u : Fin n) :
    2 * k ≤ (D.kInBall k u).card := by
  have hrev_min : ∀ v : Fin n, 2 ≤ ((revD D).outNbrs v).card := fun v => by
    have : (revD D).outNbrs v = D.inNbrs v := by
      ext w
      unfold OrientedDigraph.outNbrs OrientedDigraph.inNbrs
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [revD]
    rw [this]; exact hmin v
  have h := deltaOutGe2_pointwise_kBall_ge_two_k k hk (revD D) (revD_not_hasDirectedCycleLe hfree) hrev_min u
  have hball : (revD D).kOutBall k u = D.kInBall k u := by
    ext w
    simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
      OrientedDigraph.cumBall_eq_true_iff]
    exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => revD_hasWalk_iff D t u w
  rwa [hball] at h

/-- Self-contained Caccetta–Häggkvist for `δ⁺ ≥ 2` (all `k ≥ 1`):
    every nonempty finite `QFree(k)` digraph with `δ⁺ ≥ 2` has `2 * k + 1 ≤ n`. -/
theorem deltaOutGe2_ch_allK {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hmin : ∀ v : Fin n, 2 ≤ (D.outNbrs v).card) :
    2 * k + 1 ≤ n := by
  by_cases hk1 : k = 1
  · subst hk1
    have h0 : Fin n := ⟨0, hn⟩
    have hnot : h0 ∉ D.outNbrs h0 := fun hm => by
      have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this
    have hc := Finset.card_le_univ (insert h0 (D.outNbrs h0))
    rw [Finset.card_insert_of_notMem hnot, Fintype.card_fin] at hc
    have := hmin h0; omega
  · exact deltaOutGe2_ch_from_ih hn (by omega) D hfree hmin
      (fun m H hHf hHm => deltaOutGe2_pointwise_kBall_ge_two_k (k - 1) (by omega) H hHf hHm)

/-- **Corollary `G3-1a` (All-`k` Unweighted `OAI(k)`, `PB(k)`, & Half-Girth `Gbar_{2k}` on `Δ⁺ ≤ 2`):**
    On every nonempty finite `QFree(k)` digraph (`k ≥ 2`) with `Δ⁺(D) ≤ 2` (ZERO assumption on `d⁻`!),
    there exist vertices certifying unweighted `OAI(k)`, `PB(k)`, and Half-Girth `Gbar_{2k}`! -/
theorem maxDegOut2_unweighted_pbK_oaiK_gBar2k {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ 2) :
    (∃ u1 : Fin n, k * (D.outNbrs u1).card ≤ (D.kOutBall k u1).card) ∧
    (∃ u2 : Fin n, k * (D.outNbrs u2).card ≤ (D.kInBall k u2).card) ∧
    (∃ u3 : Fin n, 2 * k * (D.outNbrs u3).card ≤
      (D.kOutBall k u3).card + (D.kInBall k u3).card) := by
  let outClosed : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S => S.Nonempty ∧ ∀ u ∈ S, ∀ v : Fin n, D.adj u v = true → v ∈ S
  have hne : outClosed.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := outClosed.exists_min_image Finset.card hne
  obtain ⟨hS_ne, hS_cl⟩ := (Finset.mem_filter.mp hS_mem).2
  by_cases hd0 : ∃ u ∈ S, (D.outNbrs u).card = 0
  · obtain ⟨u, _, hu0⟩ := hd0
    exact ⟨⟨u, by simp [hu0]⟩, ⟨u, by simp [hu0]⟩, ⟨u, by simp [hu0]⟩⟩
  · push Not at hd0
    by_cases hd1 : ∃ u ∈ S, (D.outNbrs u).card = 1
    · obtain ⟨u, huS, hu1⟩ := hd1
      -- Since `S` is minimal out-closed and `δ⁺(D[S]) ≥ 1`, `|S| ≥ k + 1` and every `u ∈ S`
      -- has `|B_k^+(u)| ≥ k` and `|B_k^-(u)| ≥ k`!
      have hS_pos : ∀ x ∈ S, ∃ y ∈ S, D.adj x y = true := fun x hx => by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hd0 x hx))
        have hxy := (Finset.mem_filter.mp hy).2
        exact ⟨y, hS_cl x hx y hxy, hxy⟩
      obtain ⟨t, ht1, ht_le, v, hv⟩ := exists_cycle_of_min_outdeg_pos D S hS_ne hS_pos
      have hS_ge : k + 1 ≤ S.card := by
        by_contra hlt; push Not at hlt
        exact hfree ⟨t, ht1, by omega, v, hv⟩
      have hOut_ge : k ≤ (D.kOutBall k u).card := by
        by_contra hlt; push Not at hlt
        let X : ℕ → Finset (Fin n) := fun r => insert u (D.kOutBall r u)
        have hX_sub : ∀ r, X r ⊆ S := fun r v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hB
          · exact huS
          · obtain ⟨s, _, _, hwk⟩ := (D.cumBall_eq_true_iff r u v).mp (Finset.mem_filter.mp hB).2
            have hreach : ∀ s a b, a ∈ S → D.hasWalk s a b → b ∈ S := fun s => by
              induction s with
              | zero => intro a b ha h; change a = b at h; subst h; exact ha
              | succ s ih => intro a b ha ⟨w, haw, hwb⟩; exact ih w b (hS_cl a ha w haw) hwb
            exact hreach s u v huS hwk
        have hX_mono : ∀ r, X r ⊆ X (r + 1) := fun r v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hB
          · exact Finset.mem_insert_self _ _
          · obtain ⟨s, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff r u v).mp (Finset.mem_filter.mp hB).2
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff (r + 1) u v).mpr ⟨s, h1, by omega, hwk⟩⟩)
        have hX0 : (X 0).card = 1 := by
          have : D.kOutBall 0 u = ∅ := by
            ext v; simp only [OrientedDigraph.kOutBall, Finset.mem_filter, Finset.mem_univ, true_and,
              OrientedDigraph.cumBall_eq_true_iff, Finset.notMem_empty, iff_false]
            rintro ⟨s, h1, h2, _⟩; omega
          simp [X, this]
        have hXk : (X k).card ≤ k := by
          change (insert u (D.kOutBall k u)).card ≤ k
          have := Finset.card_insert_le u (D.kOutBall k u); omega
        have hex_eq : ∃ r ∈ Finset.range k, X r = X (r + 1) := by
          by_contra hall; push Not at hall
          have hgrow : ∀ r ≤ k, r + 1 ≤ (X r).card := fun r => by
            induction r with
            | zero => intro _; omega
            | succ r ih =>
                intro hr
                have hss : X r ⊂ X (r + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hX_mono r, hall r (Finset.mem_range.mpr hr)⟩
                have := Finset.card_lt_card hss; have := ih (by omega); omega
          have := hgrow k le_rfl; omega
        obtain ⟨r, hr, hreq⟩ := hex_eq
        have hr_lt : r < k := Finset.mem_range.mp hr
        have hcl : ∀ x ∈ X r, ∀ y : Fin n, D.adj x y = true → y ∈ X r := fun x hx y hxy => by
          rw [hreq]
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rcases Finset.mem_insert.mp hx with hxu | hB
          · subst hxu; exact (D.cumBall_eq_true_iff (r + 1) x y).mpr ⟨1, le_rfl, by omega, ⟨y, hxy, rfl⟩⟩
          · obtain ⟨s, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff r u x).mp (Finset.mem_filter.mp hB).2
            exact (D.cumBall_eq_true_iff (r + 1) u y).mpr ⟨s + 1, by omega, by omega, D.hasWalk_trans hwk ⟨y, hxy, rfl⟩⟩
        have hmem : X r ∈ outClosed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, Finset.mem_insert_self _ _⟩, hcl⟩
        have hle := hS_min (X r) hmem
        have hXr_le : (X r).card ≤ (X k).card := Finset.card_le_card (by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hB
          · exact Finset.mem_insert_self _ _
          · obtain ⟨s, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff r u v).mp (Finset.mem_filter.mp hB).2
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff k u v).mpr ⟨s, h1, by omega, hwk⟩⟩))
        omega
      have hIn_ge : k ≤ (D.kInBall k u).card := by
        by_contra hlt; push Not at hlt
        let Y : ℕ → Finset (Fin n) := fun r => insert u (D.kInBall r u)
        have hY_mono : ∀ r, Y r ⊆ Y (r + 1) := fun r v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hB
          · exact Finset.mem_insert_self _ _
          · obtain ⟨s, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff r v u).mp (Finset.mem_filter.mp hB).2
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff (r + 1) v u).mpr ⟨s, h1, by omega, hwk⟩⟩)
        have hY0 : (Y 0).card = 1 := by
          have : D.kInBall 0 u = ∅ := by
            ext v; simp only [OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
              OrientedDigraph.cumBall_eq_true_iff, Finset.notMem_empty, iff_false]
            rintro ⟨s, h1, h2, _⟩; omega
          simp [Y, this]
        have hYk : (Y k).card ≤ k := by
          change (insert u (D.kInBall k u)).card ≤ k
          have := Finset.card_insert_le u (D.kInBall k u); omega
        have hex_eq : ∃ r ∈ Finset.range k, Y r = Y (r + 1) := by
          by_contra hall; push Not at hall
          have hgrow : ∀ r ≤ k, r + 1 ≤ (Y r).card := fun r => by
            induction r with
            | zero => intro _; omega
            | succ r ih =>
                intro hr
                have hss : Y r ⊂ Y (r + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hY_mono r, hall r (Finset.mem_range.mpr hr)⟩
                have := Finset.card_lt_card hss; have := ih (by omega); omega
          have := hgrow k le_rfl; omega
        obtain ⟨r, hr, hreq⟩ := hex_eq
        have hr_lt : r < k := Finset.mem_range.mp hr
        have hYr_le : (Y r).card ≤ (Y k).card := Finset.card_le_card (by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hB
          · exact Finset.mem_insert_self _ _
          · obtain ⟨s, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff r v u).mp (Finset.mem_filter.mp hB).2
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff k v u).mpr ⟨s, h1, by omega, hwk⟩⟩))
        have hT_ne : (S \ Y r).Nonempty := by
          refine Finset.card_pos.mp ?_
          have h1 := Finset.card_sdiff_add_card_inter S (Y r)
          have h2 : (S ∩ Y r).card ≤ (Y r).card := Finset.card_le_card Finset.inter_subset_right
          omega
        have hT_cl : ∀ x ∈ S \ Y r, ∀ y : Fin n, D.adj x y = true → y ∈ S \ Y r := fun x hx y hxy => by
          refine Finset.mem_sdiff.mpr ⟨hS_cl x (Finset.mem_sdiff.mp hx).1 y hxy, fun hyY => ?_⟩
          apply (Finset.mem_sdiff.mp hx).2
          rw [hreq]
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rcases Finset.mem_insert.mp hyY with rfl | hB
          · exact (D.cumBall_eq_true_iff (r + 1) x y).mpr ⟨1, le_rfl, by omega, ⟨y, hxy, rfl⟩⟩
          · obtain ⟨s, h1, h2, hwk⟩ := (D.cumBall_eq_true_iff r y u).mp (Finset.mem_filter.mp hB).2
            exact (D.cumBall_eq_true_iff (r + 1) x u).mpr ⟨s + 1, by omega, by omega, ⟨y, hxy, hwk⟩⟩
        have hmem : S \ Y r ∈ outClosed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ne, hT_cl⟩
        have hle := hS_min (S \ Y r) hmem
        have hu_in : u ∈ S ∩ Y r := Finset.mem_inter.mpr ⟨huS, Finset.mem_insert_self _ _⟩
        have hpos_int : 1 ≤ (S ∩ Y r).card := Finset.card_pos.mpr ⟨u, hu_in⟩
        have hpart := Finset.card_sdiff_add_card_inter S (Y r)
        omega
      exact ⟨⟨u, by rw [hu1]; omega⟩, ⟨u, by rw [hu1]; omega⟩, ⟨u, by rw [hu1]; omega⟩⟩
    · -- Every vertex in `S` has `d⁺(v) = 2`!
      push Not at hd1
      have hS_reg : ∀ u ∈ S, (D.outNbrs u).card = 2 := fun u hu => by
        have h0 := hd0 u hu; have h1 := hd1 u hu; have := hmax u; omega
      let eS : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
      let embS : Fin S.card → Fin n := fun a => (eS a).val
      let DS : OrientedDigraph S.card := inducedDigraph D embS
      have hDS_min : ∀ a : Fin S.card, 2 ≤ (DS.outNbrs a).card := fun a => by
        rw [← hS_reg (embS a) (eS a).property]
        refine Finset.card_le_card_of_injOn
          (fun y => if hy : y ∈ S then eS.symm ⟨y, hy⟩ else a)
          (fun y hy => by
            have hyS := hS_cl (embS a) (eS a).property y (Finset.mem_filter.mp hy).2
            simp only [dite_eq_left hyS]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change D.adj (embS a) (embS (eS.symm ⟨y, hyS⟩)) = true
            simpa [embS] using (Finset.mem_filter.mp hy).2)
          (fun y1 hy1 y2 hy2 heq => by
            have h1 := hS_cl (embS a) (eS a).property y1 (Finset.mem_filter.mp hy1).2
            have h2 := hS_cl (embS a) (eS a).property y2 (Finset.mem_filter.mp hy2).2
            simp only [dite_eq_left h1, dite_eq_left h2] at heq
            exact congrArg Subtype.val (eS.symm.injective heq))
      have hball_ge : ∀ a : Fin S.card, 2 * k ≤ (DS.kOutBall k a).card :=
        deltaOutGe2_pointwise_kBall_ge_two_k k (by omega) DS
          (inducedDigraph_not_hasDirectedCycleLe D embS hfree) hDS_min
      have hS_card_pos : 0 < S.card := hS_ne.card_pos
      have havg_out : 2 * k * S.card ≤ ∑ a : Fin S.card, (DS.kOutBall k a).card := by
        calc 2 * k * S.card = ∑ _a : Fin S.card, 2 * k := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun a _ => hball_ge a
      have hswap : ∑ a : Fin S.card, (DS.kInBall k a).card = ∑ a : Fin S.card, (DS.kOutBall k a).card := by
        simp only [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, Finset.card_filter]
        exact Finset.sum_comm
      have hex_in : ∃ a : Fin S.card, 2 * k ≤ (DS.kInBall k a).card := by
        by_contra hall; push Not at hall
        have hlt : ∑ a : Fin S.card, (DS.kInBall k a).card < 2 * k * S.card := by
          calc ∑ a : Fin S.card, (DS.kInBall k a).card
              < ∑ _a : Fin S.card, 2 * k := Finset.sum_lt_sum_of_nonempty
                  ⟨⟨0, hS_card_pos⟩, Finset.mem_univ _⟩ (fun a _ => hall a)
            _ = 2 * k * S.card := by simp [mul_comm]
        omega
      obtain ⟨a2, ha2⟩ := hex_in
      have hle_out : ∀ a : Fin S.card, (DS.kOutBall k a).card ≤ (D.kOutBall k (embS a)).card := fun a =>
        Finset.card_le_card_of_injOn embS
          (fun b hb => by
            obtain ⟨s, h1, h2, hwk⟩ := (DS.cumBall_eq_true_iff k a b).mp (Finset.mem_filter.mp hb).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff k (embS a) (embS b)).mpr ⟨s, h1, h2, inducedDigraph_hasWalk D embS s a b hwk⟩⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
      have hle_in : ∀ a : Fin S.card, (DS.kInBall k a).card ≤ (D.kInBall k (embS a)).card := fun a =>
        Finset.card_le_card_of_injOn embS
          (fun b hb => by
            obtain ⟨s, h1, h2, hwk⟩ := (DS.cumBall_eq_true_iff k b a).mp (Finset.mem_filter.mp hb).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff k (embS b) (embS a)).mpr ⟨s, h1, h2, inducedDigraph_hasWalk D embS s b a hwk⟩⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
      refine ⟨⟨embS a2, ?_⟩, ⟨embS a2, ?_⟩, ⟨embS a2, ?_⟩⟩
      · rw [hS_reg _ (eS a2).property]; linarith [hball_ge a2, hle_out a2]
      · rw [hS_reg _ (eS a2).property]; linarith [ha2, hle_in a2]
      · rw [hS_reg _ (eS a2).property]; linarith [hball_ge a2, ha2, hle_out a2, hle_in a2]

/-- **Corollary `G3-1b` (All-`k` Weighted `OAI(k)` on ALL 2-In-Regular `QFree(k)` Digraphs):**
    On every nonempty finite `QFree(k)` digraph (`k ≥ 1`) with `d⁻(v) = 2` everywhere
    (arbitrary non-regular out-degrees `d⁺(v)`!), the uniform dual `p₀ = (1/n) · 1` certifies
    `((k • A - H_k)ᵀ *ᵥ p₀) u ≤ 0` for all `u`, hence weighted `OAI(k)`! -/
theorem twoInRegular_weighted_oaiK {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hin2 : ∀ v : Fin n, (D.inNbrs v).card = 2) :
    let p0 : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    (∀ i, 0 ≤ p0 i) ∧ (∑ i, p0 i = 1) ∧
      ∀ u : Fin n, (((k : ℝ) • D.adjMat - kBallMat k D).transpose.mulVec p0) u ≤ 0 := by
  intro p0
  refine ⟨fun _ => by positivity, by simp [p0, hn.ne'], fun u => ?_⟩
  have h1 : ∑ i : Fin n, D.adjMat i u = ((D.inNbrs u).card : ℝ) := by
    rw [OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> simp
  have h2 : ∑ i : Fin n, kBallMat k D i u = ((D.kInBall k u).card : ℝ) := by
    rw [OrientedDigraph.kInBall, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [kBallMat, Matrix.of_apply]; split_ifs <;> simp
  have hball : 2 * k ≤ (D.kInBall k u).card :=
    deltaInGe2_pointwise_kInBall_ge_two_k k hk D hfree (fun v => by rw [hin2 v]) u
  have hval : (((k : ℝ) • D.adjMat - kBallMat k D).transpose.mulVec p0) u =
      ((1 : ℝ) / (n : ℝ)) * ((k : ℝ) * ((D.inNbrs u).card : ℝ) - ((D.kInBall k u).card : ℝ)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, p0]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]; ring
  rw [hval, hin2 u]
  have hR : (k : ℝ) * 2 ≤ ((D.kInBall k u).card : ℝ) := by exact_mod_cast (show k * 2 ≤ (D.kInBall k u).card by omega)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by push_cast; linarith)

end DATG.Capstone
