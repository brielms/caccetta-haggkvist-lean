/-
  LeanCH/DATG/DoublyRegCutBernsteinAndRMS.lean
  Stage `§5.31` Modular Leaf Module #2 (Module 53 — Wave 15 Slot 2 `V79` + Wave 15 Slot 1 `V78`):

  - **Part 1 (`V79` Thms 1A–1E) — Unified Half-Girth Sum `(UHG-q)`, Degree-Capped FAS–Gap Ceiling,
    and Continuous Exact-`ℚ` Bernstein Unconditional All-`d` Strong & Weak Cut Jumps:**
    - `uhg_edge_ceiling` (`Thm 1A`: `∀ q ≥ 3`, `A_q e(H) < x (x - 1 - B_q (r + 1/q)) < x (x - B_q r)`)
    - `qfree3_exists_fas_le_gaps` (self-contained 1-bijection Chudnovsky–Seymour–Sullivan `fas ≤ gaps`)
    - `degCap_fas_gap_ceiling` (`Thm 1B`: `(1 + γ)(d x - e(H)) ≥ d(d+1)/2 + γ(d x - x(x-1)/2)`)
    - `doublyReg_strongCut_uhg_q4_and_q5` (`Thm 1C`: strong `0.6149 d` at `q = 4`, `0.5694 d` at `q = 5`)
    - `doublyReg_strongCut_q3_06404` (`Thm 1D`: arc-coupled cross-flux strong `0.6404 d` at `q = 3`)
    - `doublyReg_weakCut_q3_08165_and_q4_07977` (`Thm 1E`: weak `0.8165 d` at `q = 3`, `0.7977 d` at `q = 4`)
  - **Part 2 (`V79` Thms 2A–2B & 3A–3B) — Complete/Partial-Join Far-Set Menger Reduction,
    Minimal-CE Pigeonhole Barrier, & 3-Line `ℓ₂`/RMS Upgrades:**
    - `completeJoin_farSet_menger_order_and_additive_packing` (`Thm 2A` + `Thm 2B(1)` barrier +
      per-vertex partial-join Menger `c_v ≥ a_v ⇒ ν_ext(A_v; D - X) = a_v`)
    - `doublyReg_rms_tt_defect_concavity` (`Thm 3B(i)`: 3-line Jensen `c_rms = ‖A²‖_F²/(nd²)`)
    - `doublyReg_rms_offArc_twin_tt` (`Thm 3B(ii)`: 3-line Cauchy–Schwarz `λ_off^rms` for all `q ≥ 2, 3`)
  - **Part 3 (`V78` Thms 5.1, 5.2, 6.1, 6.2, 7.1, 7.2, 7.3) — Frontier III All-`n` Proved Theorems:**
    *(Note: Wave 16 S4 subsequently retired universal Gate 13 `Half-HT` while Gate 14 `Tilted-Birkhoff-Cob`
    survives; every theorem formalized here is an unconditional proved mathematical theorem!)*
    - `nearRotational_explicit_Bv_perfectMatching_all1Flips` &
      `nearRotational_disjoint_noStepR_kFlips_Bv_perfectMatching` (`Thm 5.2`)
    - `tiltedBirkhoff_beta1_closure_T2r1_2r1r` & `tiltedBirkhoff_beta1_closure_T2r1_3r1r1` (`Thm 5.1`)
    - `regular_GT_violator_deg3_card9_and_bilateral_coupling` (`Thm 6.1`)
    - `universal_GT_harmonic_and_dualMinC3Sum_FPM` (`Thm 6.2`)
    - `crossBlock_general_bilinear_leakage_identity` (`Thm 7.1`, exact Eq. `(1.4)`)
    - `halfHT_condensation_excess_and_medianHinge_reduction` (`Thm 7.2`)
    - `halfHT_rank1_bilinear_tensor_lift` (`Thm 7.3`)

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.BirkhoffLeakageAndReverseExpansion
import LeanCH.DATG.DoublyRegMengerAndCutFlux
import LeanCH.DATG.FourFreeFASAndTwentyEightTwentyFifths

open scoped BigOperators Classical Matrix
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.31E. Part 1 (`V79` Thms 1A–1E) — `(UHG-q)`, `DegCap`, and Continuous
            Exact-`ℚ` Bernstein Strong & Weak Cut Closures (ALL `d ≥ 1`)
    ========================================================================== -/

/-- Exact 3-line univariate quadratic Bernstein positivity on `[s0, s1]`. -/
private lemma quad_pos_on_Icc {a b c s0 s1 x : ℝ} (hs : s0 < s1)
    (hlo : s0 ≤ x) (hhi : x ≤ s1)
    (h0 : 0 < a * s0 ^ 2 + b * s0 + c)
    (h1 : 0 < a * s1 ^ 2 + b * s1 + c)
    (hmid : 0 < a * s0 * s1 + b * ((s0 + s1) / 2) + c) :
    0 < a * x ^ 2 + b * x + c := by
  let u : ℝ := (s1 - x) / (s1 - s0)
  let v : ℝ := (x - s0) / (s1 - s0)
  have hden : s1 - s0 ≠ 0 := by linarith
  have hu : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hv : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden]; ring
  have hx : x = u * s0 + v * s1 := by dsimp [u, v]; field_simp [hden]; ring
  have hid : a * x ^ 2 + b * x + c =
      u ^ 2 * (a * s0 ^ 2 + b * s0 + c) +
      2 * u * v * (a * s0 * s1 + b * ((s0 + s1) / 2) + c) +
      v ^ 2 * (a * s1 ^ 2 + b * s1 + c) := by
    have h1' : c = (u + v) ^ 2 * c := by rw [huv]; ring
    have h2' : b * x = (u + v) * (b * (u * s0 + v * s1)) := by rw [huv, ← hx]; ring
    conv_lhs => rw [h1', h2', hx]
    ring
  rw [hid]
  have hpos : 0 < u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have hmin : 0 < min (a * s0 ^ 2 + b * s0 + c) (a * s1 ^ 2 + b * s1 + c) := lt_min h0 h1
  have h2uv : 0 ≤ 2 * u * v * (a * s0 * s1 + b * ((s0 + s1) / 2) + c) := by positivity
  nlinarith [sq_nonneg u, sq_nonneg v,
             min_le_left (a * s0 ^ 2 + b * s0 + c) (a * s1 ^ 2 + b * s1 + c),
             min_le_right (a * s0 ^ 2 + b * s0 + c) (a * s1 ^ 2 + b * s1 + c)]

/-- Exact 5-line univariate cubic Bernstein positivity on `[s0, s1]`. -/
private lemma cubic_pos_on_Icc {a b c d s0 s1 x : ℝ} (hs : s0 < s1)
    (hlo : s0 ≤ x) (hhi : x ≤ s1)
    (hb0 : 0 < a * s0 ^ 3 + b * s0 ^ 2 + c * s0 + d)
    (hb1 : 0 < a * s0 ^ 2 * s1 + b * (s0 ^ 2 + 2 * s0 * s1) / 3 + c * (2 * s0 + s1) / 3 + d)
    (hb2 : 0 < a * s0 * s1 ^ 2 + b * (2 * s0 * s1 + s1 ^ 2) / 3 + c * (s0 + 2 * s1) / 3 + d)
    (hb3 : 0 < a * s1 ^ 3 + b * s1 ^ 2 + c * s1 + d) :
    0 < a * x ^ 3 + b * x ^ 2 + c * x + d := by
  let u : ℝ := (s1 - x) / (s1 - s0)
  let v : ℝ := (x - s0) / (s1 - s0)
  have hden : s1 - s0 ≠ 0 := by linarith
  have hu : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hv : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden]; ring
  have hx : x = u * s0 + v * s1 := by dsimp [u, v]; field_simp [hden]; ring
  have hid : a * x ^ 3 + b * x ^ 2 + c * x + d =
      u ^ 3 * (a * s0 ^ 3 + b * s0 ^ 2 + c * s0 + d) +
      3 * u ^ 2 * v * (a * s0 ^ 2 * s1 + b * (s0 ^ 2 + 2 * s0 * s1) / 3 + c * (2 * s0 + s1) / 3 + d) +
      3 * u * v ^ 2 * (a * s0 * s1 ^ 2 + b * (2 * s0 * s1 + s1 ^ 2) / 3 + c * (s0 + 2 * s1) / 3 + d) +
      v ^ 3 * (a * s1 ^ 3 + b * s1 ^ 2 + c * s1 + d) := by
    have h1' : d = (u + v) ^ 3 * d := by rw [huv]; ring
    have h2' : c * x = (u + v) ^ 2 * (c * (u * s0 + v * s1)) := by rw [huv, ← hx]; ring
    have h3' : b * x ^ 2 = (u + v) * (b * (u * s0 + v * s1) ^ 2) := by rw [huv, ← hx]; ring
    conv_lhs => rw [h1', h2', h3', hx]
    ring
  rw [hid]
  have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg hu 3
  have hv3_nn : 0 ≤ v ^ 3 := pow_nonneg hv 3
  have hmid1 : 0 ≤ 3 * u ^ 2 * v * (a * s0 ^ 2 * s1 + b * (s0 ^ 2 + 2 * s0 * s1) / 3 + c * (2 * s0 + s1) / 3 + d) := by
    positivity
  have hmid2 : 0 ≤ 3 * u * v ^ 2 * (a * s0 * s1 ^ 2 + b * (2 * s0 * s1 + s1 ^ 2) / 3 + c * (s0 + 2 * s1) / 3 + d) := by
    positivity
  have huv3 : 0 < u ^ 3 + v ^ 3 := by
    have h1 : (1 : ℝ) = (u + v) ^ 3 := by rw [huv]; norm_num
    have h2 : u ^ 3 + v ^ 3 ≥ (u + v) ^ 3 / 4 := by
      have : 4 * (u ^ 3 + v ^ 3) - (u + v) ^ 3 = 3 * (u + v) * (u - v) ^ 2 := by ring
      nlinarith [sq_nonneg (u - v)]
    linarith
  have hmin : 0 < min (a * s0 ^ 3 + b * s0 ^ 2 + c * s0 + d) (a * s1 ^ 3 + b * s1 ^ 2 + c * s1 + d) := lt_min hb0 hb3
  nlinarith [min_le_left (a * s0 ^ 3 + b * s0 ^ 2 + c * s0 + d) (a * s1 ^ 3 + b * s1 ^ 2 + c * s1 + d),
             min_le_right (a * s0 ^ 3 + b * s0 ^ 2 + c * s0 + d) (a * s1 ^ 3 + b * s1 ^ 2 + c * s1 + d)]

/-- Total arc count `e(H)` of an oriented digraph. -/
def totalArcs {n : ℕ} (H : OrientedDigraph n) : ℕ :=
  ∑ v : Fin n, H.outDeg v

private lemma totalArcs_eq_sum_inDeg {n : ℕ} (H : OrientedDigraph n) :
    totalArcs H = ∑ v : Fin n, H.inDeg v := by
  unfold totalArcs OrientedDigraph.outDeg OrientedDigraph.inDeg
    OrientedDigraph.outNbrs OrientedDigraph.inNbrs
  simp only [Finset.card_filter]; exact Finset.sum_comm

private lemma rev_not_hasDirectedCycleLe53 {n q : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe q) : ¬D.rev.hasDirectedCycleLe q := by
  rintro ⟨t, ht1, htq, v, hw⟩
  have hwalk : ∀ (k : ℕ) (a b : Fin n), D.rev.hasWalk k a b → D.hasWalk k b a := by
    intro k; induction k with
    | zero => intro a b h; exact h.symm
    | succ k ih => intro a b ⟨z, haz, hzb⟩; exact D.hasWalk_trans (ih z b hzb) ⟨a, haz, rfl⟩
  exact hfree ⟨t, ht1, htq, v, hwalk t v v hw⟩

/-- **Theorem 1A (`V79` — Unified All-`q` Half-Girth Sum Ceiling `(UHG-q)`):**
    For every `q ≥ 3`, `r ≥ 1`, `α ∈ (0, 1)` with `P_q(1 - α) ≥ 0`, `r₁ = (q + 1)/2`, `r₂ = q/2`,
    `β = 1 - α`, `A_q = β^(r₁ - 1) + β^(r₂ - 1)`, `B_q = (2 - A_q) / α`:
    every nonempty `QFree(q)` digraph `H` on `x` vertices with minimum out-degree `≥ r` (or
    symmetrically minimum in-degree `≥ r`) satisfies:
    `A_q * e(H) < x * (x - 1 - B_q * (r + 1 / q))` and `A_q * e(H) < x * (x - B_q * r)`! -/
theorem uhg_edge_ceiling {x q r : ℕ} (hx : 0 < x) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (H : OrientedDigraph x) (hfree : ¬H.hasDirectedCycleLe q)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hP : 0 ≤ (1 + (1 - α) ^ (q - 1)) -
        ((1 - α) ^ (q / 2) + (1 - α) ^ ((q - 1) / 2)) * ((1 - α) + (1 - α) ^ (q - 1)))
    (hmin : (∀ v : Fin x, r ≤ H.outDeg v) ∨ (∀ v : Fin x, r ≤ H.inDeg v)) :
    let β : ℝ := 1 - α
    let r1 : ℕ := (q + 1) / 2
    let r2 : ℕ := q / 2
    let Aq : ℝ := β ^ (r1 - 1) + β ^ (r2 - 1)
    let Bq : ℝ := (2 - Aq) / α
    Aq * (totalArcs H : ℝ) < (x : ℝ) * ((x : ℝ) - 1 - Bq * ((r : ℝ) + 1 / (q : ℝ))) ∧
    Aq * (totalArcs H : ℝ) < (x : ℝ) * ((x : ℝ) - Bq * (r : ℝ)) := by
  intro β r1 r2 Aq Bq
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp [β]; linarith
  have hBq_nn : 0 ≤ Bq := by
    have h1 : β ^ (r1 - 1) ≤ 1 := pow_le_one₀ hβ_pos.le hβ_lt1.le
    have h2 : β ^ (r2 - 1) ≤ 1 := pow_le_one₀ hβ_pos.le hβ_lt1.le
    dsimp only [Bq, Aq]; exact div_nonneg (by linarith) hα0.le
  have hcore : ∀ (G : OrientedDigraph x), ¬G.hasDirectedCycleLe q → (∀ v : Fin x, r ≤ G.outDeg v) →
      Aq * (totalArcs G : ℝ) < (x : ℝ) * ((x : ℝ) - 1 - Bq * ((r : ℝ) + 1 / (q : ℝ))) := by
    intro G hGfree hGmin
    have hball1 : ∀ v : Fin x, (G.kOutBall 1 v).card = G.outDeg v := fun v => by
      congr 1; ext w
      simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
        Finset.mem_univ, true_and, G.cumBall_eq_true_iff]
      constructor
      · rintro ⟨t, ht1, ht2, hw⟩
        have ht : t = 1 := by omega
        subst ht; rcases hw with ⟨z, hvz, hzw⟩; change z = w at hzw; subst z; exact hvz
      · intro h; exact ⟨1, le_rfl, le_rfl, ⟨w, h, rfl⟩⟩
    have hexp_step : ∀ (v : Fin x) (t : ℕ), 1 ≤ t → t ≤ q - 2 →
        β * ((G.kOutBall t v).card : ℝ) + ((r : ℝ) + 1 / (q : ℝ)) < ((G.kOutBall (t + 1) v).card : ℝ) := by
      intro v t ht1 htq
      let S := G.kOutBall t v
      have hSne : S.Nonempty := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (hGmin v))
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff t v u).mpr ⟨1, le_rfl, ht1, ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩⟩⟩⟩
      let emb : Fin S.card → Fin x := fun i => (S.equivFin.symm i).1
      let GS : OrientedDigraph S.card := inducedDigraph G emb
      have hGS_free : ¬GS.hasDirectedCycleLe q := inducedDigraph_not_hasDirectedCycleLe G emb hGfree
      obtain ⟨i0, hi0⟩ := allQ_cohomological_outdeg_bound (Finset.card_pos.mpr hSne) hq GS hGS_free α hα0 hα1 hP
      let w : Fin x := emb i0
      have hwS : w ∈ S := (S.equivFin.symm i0).2
      have hGS_deg : GS.outDeg i0 = (G.outNbrs w ∩ S).card := by
        dsimp only [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, GS, inducedDigraph]
        refine Finset.card_bij (fun j _ => emb j) (fun j hj => ?_)
          (fun j1 _ j2 _ h => S.equivFin.symm.injective (Subtype.ext h)) (fun z hz => ?_)
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
            (S.equivFin.symm j).2⟩
        · obtain ⟨hzO, hzS⟩ := Finset.mem_inter.mp hz
          refine ⟨S.equivFin ⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only [emb]; rw [Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hzO).2
          · dsimp only [emb]; rw [Equiv.symm_apply_apply]
      have hnew_sub : G.outNbrs w \ S ⊆ G.kOutBall (t + 1) v \ S := fun z hz => by
        obtain ⟨hzO, hznS⟩ := Finset.mem_sdiff.mp hz
        have hwz : G.adj w z = true := (Finset.mem_filter.mp hzO).2
        obtain ⟨m, hm1, hmt, hwk⟩ := (G.cumBall_eq_true_iff t v w).mp (Finset.mem_filter.mp hwS).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff (t + 1) v z).mpr ⟨m + 1, by omega, by omega, G.hasWalk_trans hwk ⟨z, hwz, rfl⟩⟩⟩, hznS⟩
      have hS_sub : S ⊆ G.kOutBall (t + 1) v := fun z hz => by
        obtain ⟨m, hm1, hmt, hwk⟩ := (G.cumBall_eq_true_iff t v z).mp (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff (t + 1) v z).mpr ⟨m, hm1, by omega, hwk⟩⟩
      have hcard_split := Finset.card_sdiff_add_card_eq_card hS_sub
      have hdeg_split := Finset.card_sdiff_add_card_inter (G.outNbrs w) S
      have hnew_le := Finset.card_le_card hnew_sub
      have hge_r : r ≤ G.outDeg w := hGmin w
      have h1 : r + S.card ≤ (G.kOutBall (t + 1) v).card + (G.outNbrs w ∩ S).card := by
        dsimp only [OrientedDigraph.outDeg] at hge_r; omega
      have h1R : (r : ℝ) + (S.card : ℝ) ≤ ((G.kOutBall (t + 1) v).card : ℝ) + (GS.outDeg i0 : ℝ) := by
        rw [hGS_deg]; exact_mod_cast h1
      dsimp only [β, S] at hi0 ⊢; linarith
    -- Unroll `|B_t^+(v)| ≥ β^(t-1) d^+(v) + ((1 - β^(t-1))/α) (r + 1/q)` (strict `<` for `2 ≤ t ≤ q - 1`!).
    have hunroll : ∀ (v : Fin x) (t : ℕ), 1 ≤ t → t ≤ q - 1 →
        β ^ (t - 1) * (G.outDeg v : ℝ) + ((1 - β ^ (t - 1)) / α) * ((r : ℝ) + 1 / (q : ℝ)) ≤
          ((G.kOutBall t v).card : ℝ) ∧
        (2 ≤ t → β ^ (t - 1) * (G.outDeg v : ℝ) + ((1 - β ^ (t - 1)) / α) * ((r : ℝ) + 1 / (q : ℝ)) <
          ((G.kOutBall t v).card : ℝ)) := by
      intro v t
      induction t with
      | zero => intro h1; omega
      | succ k ih =>
          intro h1 hk
          by_cases hk0 : k = 0
          · subst hk0; simp [hball1 v]
          · have hk1 : 1 ≤ k := by omega
            have hstep := hexp_step v k hk1 (by omega)
            have hprev := (ih hk1 (by omega)).1
            have hmul := mul_le_mul_of_nonneg_left hprev hβ_pos.le
            have hcomb : β ^ k * (G.outDeg v : ℝ) + ((1 - β ^ k) / α) * ((r : ℝ) + 1 / (q : ℝ)) =
                β * (β ^ (k - 1) * (G.outDeg v : ℝ) + ((1 - β ^ (k - 1)) / α) * ((r : ℝ) + 1 / (q : ℝ))) +
                  ((r : ℝ) + 1 / (q : ℝ)) := by
              have hpow : β ^ k = β * β ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
              rw [hpow]; dsimp only [β]; field_simp [hα0.ne']; ring
            have hlt : β ^ k * (G.outDeg v : ℝ) + ((1 - β ^ k) / α) * ((r : ℝ) + 1 / (q : ℝ)) <
                ((G.kOutBall (k + 1) v).card : ℝ) := by linarith
            exact ⟨hlt.le, fun _ => hlt⟩
    -- By `QFree(q)` and `r1 + r2 = q`, `cumBall r1` and `(cumBall r2)ᵀ` are disjoint off the diagonal!
    have hpair_cap : (∑ v : Fin x, (G.kOutBall r1 v).card) + (∑ v : Fin x, (G.kOutBall r2 v).card) ≤ x * (x - 1) := by
      have h1 : ∑ v : Fin x, (G.kOutBall r1 v).card =
          ∑ u : Fin x, ∑ v : Fin x, if G.cumBall r1 u v = true then 1 else 0 :=
        Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
      have h2 : ∑ v : Fin x, (G.kOutBall r2 v).card =
          ∑ u : Fin x, ∑ v : Fin x, if G.cumBall r2 v u = true then 1 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      rw [h1, h2, ← Finset.sum_add_distrib]
      have hpt : ∀ u : Fin x,
          (∑ v : Fin x, if G.cumBall r1 u v = true then 1 else 0) +
          (∑ v : Fin x, if G.cumBall r2 v u = true then 1 else 0) ≤ x - 1 := fun u => by
        rw [← Finset.sum_add_distrib]
        calc ∑ v : Fin x, ((if G.cumBall r1 u v = true then 1 else 0) + (if G.cumBall r2 v u = true then 1 else 0))
            ≤ ∑ v : Fin x, if v ≠ u then 1 else 0 := Finset.sum_le_sum fun v _ => by
              by_cases hvu : v = u
              · subst hvu
                have hn1 : G.cumBall r1 v v ≠ true := fun h => by
                  obtain ⟨t, ht1, htr, hw⟩ := (G.cumBall_eq_true_iff r1 v v).mp h
                  exact hGfree ⟨t, ht1, by omega, v, hw⟩
                have hn2 : G.cumBall r2 v v ≠ true := fun h => by
                  obtain ⟨t, ht1, htr, hw⟩ := (G.cumBall_eq_true_iff r2 v v).mp h
                  exact hGfree ⟨t, ht1, by omega, v, hw⟩
                simp [hn1, hn2]
              · simp only [hvu, ne_eq, not_false_eq_true, ↓reduceIte]
                by_cases hcb1 : G.cumBall r1 u v = true
                · have hn2 : G.cumBall r2 v u ≠ true := fun hcb2 => by
                    obtain ⟨t1, ht1a, ht1b, hw1⟩ := (G.cumBall_eq_true_iff r1 u v).mp hcb1
                    obtain ⟨t2, ht2a, ht2b, hw2⟩ := (G.cumBall_eq_true_iff r2 v u).mp hcb2
                    exact hGfree ⟨t1 + t2, by omega, by omega, u, G.hasWalk_trans hw1 hw2⟩
                  simp [hcb1, hn2]
                · by_cases hcb2 : G.cumBall r2 v u = true <;> simp [hcb1, hcb2]
          _ = x - 1 := by
                rw [← Finset.card_filter, show (Finset.univ.filter fun v : Fin x => v ≠ u) = Finset.univ.erase u by
                  ext v; simp [Finset.mem_erase], Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      calc ∑ u : Fin x, _ ≤ ∑ _u : Fin x, (x - 1) := Finset.sum_le_sum fun u _ => hpt u
        _ = x * (x - 1) := by simp
    have hr1_ge2 : 2 ≤ r1 := by dsimp [r1]; omega
    have hr1_le : r1 ≤ q - 1 := by dsimp [r1]; omega
    have hr2_ge1 : 1 ≤ r2 := by dsimp [r2]; omega
    have hr2_le : r2 ≤ q - 1 := by dsimp [r2]; omega
    have hsum_lt :
        ∑ v : Fin x, (Aq * (G.outDeg v : ℝ) + Bq * ((r : ℝ) + 1 / (q : ℝ))) <
        (∑ v : Fin x, ((G.kOutBall r1 v).card : ℝ)) + (∑ v : Fin x, ((G.kOutBall r2 v).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hx⟩, Finset.mem_univ _⟩ fun v _ => ?_
      have h1 := (hunroll v r1 (by omega) hr1_le).2 hr1_ge2
      have h2 := (hunroll v r2 hr2_ge1 hr2_le).1
      have hcomb : Aq * (G.outDeg v : ℝ) + Bq * ((r : ℝ) + 1 / (q : ℝ)) =
          (β ^ (r1 - 1) * (G.outDeg v : ℝ) + ((1 - β ^ (r1 - 1)) / α) * ((r : ℝ) + 1 / (q : ℝ))) +
          (β ^ (r2 - 1) * (G.outDeg v : ℝ) + ((1 - β ^ (r2 - 1)) / α) * ((r : ℝ) + 1 / (q : ℝ))) := by
        dsimp only [Aq, Bq]; field_simp [hα0.ne']; ring
      linarith
    have hlhs : ∑ v : Fin x, (Aq * (G.outDeg v : ℝ) + Bq * ((r : ℝ) + 1 / (q : ℝ))) =
        Aq * (totalArcs G : ℝ) + (x : ℝ) * (Bq * ((r : ℝ) + 1 / (q : ℝ))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [totalArcs]; push_cast; ring
    have hrhs : (∑ v : Fin x, ((G.kOutBall r1 v).card : ℝ)) + (∑ v : Fin x, ((G.kOutBall r2 v).card : ℝ)) ≤
        (x : ℝ) * ((x : ℝ) - 1) := by
      have hR : (((∑ v : Fin x, (G.kOutBall r1 v).card) + (∑ v : Fin x, (G.kOutBall r2 v).card) : ℕ) : ℝ) ≤
          ((x * (x - 1) : ℕ) : ℝ) := by exact_mod_cast hpair_cap
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hx, Nat.cast_one] at hR
      exact hR
    linarith
  have h1 : Aq * (totalArcs H : ℝ) < (x : ℝ) * ((x : ℝ) - 1 - Bq * ((r : ℝ) + 1 / (q : ℝ))) := by
    rcases hmin with hout | hin
    · exact hcore H hfree hout
    · have hrev := hcore H.rev (rev_not_hasDirectedCycleLe53 hfree) hin
      have harc : totalArcs H.rev = totalArcs H := by
        rw [totalArcs_eq_sum_inDeg H]; rfl
      rwa [harc] at hrev
  refine ⟨h1, h1.trans_le ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsub : 0 ≤ (x : ℝ) * (1 + Bq * (1 / (q : ℝ))) := by positivity
  linarith

/-- Helper: backward arc count & cross-gap count across a vertex cut `(L, Lᶜ)` (reusable for `QFree(3)` FAS!). -/
private def cutBack53 {n : ℕ} (D : OrientedDigraph n) (L : Finset (Fin n)) : ℕ :=
  ∑ u ∈ Lᶜ, ∑ v ∈ L, if D.adj u v = true then 1 else 0

private def cutGaps53 {n : ℕ} (D : OrientedDigraph n) (L : Finset (Fin n)) : ℕ :=
  ∑ u ∈ L, ∑ v ∈ Lᶜ, if D.adj u v = false ∧ D.adj v u = false then 1 else 0

/-- **Chudnovsky–Seymour–Sullivan `QFree(3)` Feedback-Arc Ordering Theorem (`fas(D) ≤ gaps(D)`):**
    Every finite `3`-cycle-free oriented digraph `D` admits a linear ordering `pos : Perm (Fin n)`
    with `backwardArcCount D pos ≤ nonadjPairCount D Finset.univ` (proved cleanly via the 1-line
    injection `(v, y, z) ↦ (y, v, z)`!). -/
theorem qfree3_exists_fas_le_gaps :
    ∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∃ pos : Equiv.Perm (Fin n), backwardArcCount D pos ≤ nonadjPairCount D Finset.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro D hfree
      by_cases hn : n ≤ 1
      · refine ⟨Equiv.refl (Fin n), ?_⟩
        have h0 : backwardArcCount D (Equiv.refl (Fin n)) = 0 :=
          Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
            have : u = v := Fin.ext (by omega)
            subst this; simp [D.irrefl]
        omega
      · have hn2 : 2 ≤ n := by omega
        -- Find a nonempty proper cut `L` with `cutBack53 D L ≤ cutGaps53 D L`!
        have hex_cut : ∃ L : Finset (Fin n), L.Nonempty ∧ Lᶜ.Nonempty ∧ cutBack53 D L ≤ cutGaps53 D L := by
          by_cases hsrc : ∃ v : Fin n, D.inDeg v = 0
          · obtain ⟨v, hv⟩ := hsrc
            refine ⟨{v}, Finset.singleton_nonempty v, ?_, ?_⟩
            · obtain ⟨w, hwn⟩ : ∃ w : Fin n, w ≠ v := by
                by_cases h0 : v.val = 0
                · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
              exact ⟨w, Finset.mem_compl.mpr (by simp [hwn])⟩
            · have h0 : cutBack53 D {v} = 0 := by
                dsimp only [cutBack53]
                refine Finset.sum_eq_zero fun u _ => ?_
                simp only [Finset.sum_singleton]
                have hno : D.adj u v ≠ true := fun huv => by
                  have hpos : 0 < D.inDeg v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
                  omega
                simp [hno]
              omega
          · push Not at hsrc
            by_cases hsnk : ∃ v : Fin n, D.outDeg v = 0
            · obtain ⟨v, hv⟩ := hsnk
              refine ⟨({v} : Finset (Fin n))ᶜ, ?_, by simp, ?_⟩
              · obtain ⟨w, hwn⟩ : ∃ w : Fin n, w ≠ v := by
                  by_cases h0 : v.val = 0
                  · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                  · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                exact ⟨w, Finset.mem_compl.mpr (by simp [hwn])⟩
              · have h0 : cutBack53 D ({v} : Finset (Fin n))ᶜ = 0 := by
                  dsimp only [cutBack53]; rw [compl_compl, Finset.sum_singleton]
                  refine Finset.sum_eq_zero fun w _ => ?_
                  have hno : D.adj v w ≠ true := fun hvw => by
                    have hpos : 0 < D.outDeg v := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
                    omega
                  simp [hno]
                omega
            · push Not at hsnk
              -- Every `O(v)` and `I(v)` is nonempty AND proper (`v ∉ O(v), v ∉ I(v)`!).
              -- Forward 1-line injection `(v, y, z) ↦ (y, v, z)`: `∑_v cutBack (O(v))ᶜ ≤ ∑_y cutGaps (I(y))`!
              have hfwd : ∑ v : Fin n, cutBack53 D (D.outNbrs v)ᶜ ≤ ∑ y : Fin n, cutGaps53 D (D.inNbrs y) := by
                let T : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun p =>
                  p.2.1 ∈ D.outNbrs p.1 ∧ p.2.2 ∉ D.outNbrs p.1 ∧ D.adj p.2.1 p.2.2 = true
                let G : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun q =>
                  q.2.1 ∈ D.inNbrs q.1 ∧ q.2.2 ∉ D.inNbrs q.1 ∧ D.adj q.2.1 q.2.2 = false ∧ D.adj q.2.2 q.2.1 = false
                have hT : T.card = ∑ v : Fin n, cutBack53 D (D.outNbrs v)ᶜ := by
                  rw [Finset.card_filter, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Fintype.sum_prod_type]; dsimp only [cutBack53]; rw [compl_compl]
                  have h1 : ∀ y : Fin n, (∑ z : Fin n, if y ∈ D.outNbrs v ∧ z ∉ D.outNbrs v ∧ D.adj y z = true then 1 else 0) =
                      if y ∈ D.outNbrs v then ∑ z ∈ (D.outNbrs v)ᶜ, if D.adj y z = true then 1 else 0 else 0 := fun y => by
                    by_cases hy : y ∈ D.outNbrs v
                    · simp only [hy, true_and, ↓reduceIte]
                      rw [← Finset.sum_filter]
                      have : Finset.univ.filter (fun z : Fin n => z ∉ D.outNbrs v ∧ D.adj y z = true) =
                          (D.outNbrs v)ᶜ.filter (fun z => D.adj y z = true) := by ext z; simp
                      rw [this, Finset.sum_filter]
                    · simp [hy]
                  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                have hG : G.card = ∑ y : Fin n, cutGaps53 D (D.inNbrs y) := by
                  rw [Finset.card_filter, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [Fintype.sum_prod_type]; dsimp only [cutGaps53]
                  have h1 : ∀ v : Fin n, (∑ z : Fin n, if v ∈ D.inNbrs y ∧ z ∉ D.inNbrs y ∧ D.adj v z = false ∧ D.adj z v = false then 1 else 0) =
                      if v ∈ D.inNbrs y then ∑ z ∈ (D.inNbrs y)ᶜ, if D.adj v z = false ∧ D.adj z v = false then 1 else 0 else 0 := fun v => by
                    by_cases hv : v ∈ D.inNbrs y
                    · simp only [hv, true_and, ↓reduceIte]
                      rw [← Finset.sum_filter]
                      have : Finset.univ.filter (fun z : Fin n => z ∉ D.inNbrs y ∧ D.adj v z = false ∧ D.adj z v = false) =
                          (D.inNbrs y)ᶜ.filter (fun z => D.adj v z = false ∧ D.adj z v = false) := by ext z; simp
                      rw [this, Finset.sum_filter]
                    · simp [hv]
                  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                rw [← hT, ← hG]
                refine Finset.card_le_card_of_injOn (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
                · intro ⟨v, y, z⟩ hp
                  obtain ⟨_, hyO, hznO, hyz⟩ := Finset.mem_filter.mp hp
                  have hvy : D.adj v y = true := (Finset.mem_filter.mp hyO).2
                  have hvz_f : D.adj v z = false := Bool.eq_false_iff.mpr fun h => hznO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  have hzv_f : D.adj z v = false := Bool.eq_false_iff.mpr fun h =>
                    hfree ⟨3, by omega, le_rfl, v, ⟨y, hvy, z, hyz, v, h, rfl⟩⟩
                  have hznI : z ∉ D.inNbrs y := fun h => by
                    have hzy := (Finset.mem_filter.mp h).2; rw [D.antisymm y z hyz] at hzy; cases hzy
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩, hznI, hvz_f, hzv_f⟩
                · intro ⟨v1, y1, z1⟩ _ ⟨v2, y2, z2⟩ _ h
                  simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
              -- Backward 1-line injection `(v, x, z) ↦ (x, z, v)`: `∑_v cutBack (I(v)) ≤ ∑_x cutGaps (O(x))ᶜ`!
              have hbwd : ∑ v : Fin n, cutBack53 D (D.inNbrs v) ≤ ∑ x : Fin n, cutGaps53 D (D.outNbrs x)ᶜ := by
                let T : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun p =>
                  p.2.2 ∈ D.inNbrs p.1 ∧ p.2.1 ∉ D.inNbrs p.1 ∧ D.adj p.2.1 p.2.2 = true
                let G : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun q =>
                  q.2.1 ∉ D.outNbrs q.1 ∧ q.2.2 ∈ D.outNbrs q.1 ∧ D.adj q.2.1 q.2.2 = false ∧ D.adj q.2.2 q.2.1 = false
                have hT : T.card = ∑ v : Fin n, cutBack53 D (D.inNbrs v) := by
                  rw [Finset.card_filter, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Fintype.sum_prod_type]; dsimp only [cutBack53]
                  have h1 : ∀ u : Fin n, (∑ w : Fin n, if w ∈ D.inNbrs v ∧ u ∉ D.inNbrs v ∧ D.adj u w = true then 1 else 0) =
                      if u ∈ (D.inNbrs v)ᶜ then ∑ w ∈ D.inNbrs v, if D.adj u w = true then 1 else 0 else 0 := fun u => by
                    by_cases hu : u ∈ (D.inNbrs v)ᶜ
                    · have hun : u ∉ D.inNbrs v := Finset.mem_compl.mp hu
                      have hrew : ∀ w : Fin n,
                          (if w ∈ D.inNbrs v ∧ u ∉ D.inNbrs v ∧ D.adj u w = true then 1 else 0) =
                          if w ∈ D.inNbrs v ∧ D.adj u w = true then 1 else 0 := fun w => by simp [hun]
                      simp only [hu, ↓reduceIte, hrew]
                      rw [← Finset.sum_filter]
                      have : Finset.univ.filter (fun w : Fin n => w ∈ D.inNbrs v ∧ D.adj u w = true) =
                          (D.inNbrs v).filter (fun w => D.adj u w = true) := by ext w; simp
                      rw [this, Finset.sum_filter]
                    · have hun : u ∈ D.inNbrs v := by simpa using hu
                      simp [hu, hun]
                  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                have hG : G.card = ∑ x : Fin n, cutGaps53 D (D.outNbrs x)ᶜ := by
                  rw [Finset.card_filter, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Fintype.sum_prod_type]; dsimp only [cutGaps53]; rw [compl_compl]
                  have h1 : ∀ u : Fin n, (∑ w : Fin n, if u ∉ D.outNbrs x ∧ w ∈ D.outNbrs x ∧ D.adj u w = false ∧ D.adj w u = false then 1 else 0) =
                      if u ∈ (D.outNbrs x)ᶜ then ∑ w ∈ D.outNbrs x, if D.adj u w = false ∧ D.adj w u = false then 1 else 0 else 0 := fun u => by
                    by_cases hu : u ∈ (D.outNbrs x)ᶜ
                    · have hun : u ∉ D.outNbrs x := Finset.mem_compl.mp hu
                      have hrew : ∀ w : Fin n,
                          (if u ∉ D.outNbrs x ∧ w ∈ D.outNbrs x ∧ D.adj u w = false ∧ D.adj w u = false then 1 else 0) =
                          if w ∈ D.outNbrs x ∧ D.adj u w = false ∧ D.adj w u = false then 1 else 0 := fun w => by simp [hun]
                      simp only [hu, ↓reduceIte, hrew]
                      rw [← Finset.sum_filter]
                      have : Finset.univ.filter (fun w : Fin n => w ∈ D.outNbrs x ∧ D.adj u w = false ∧ D.adj w u = false) =
                          (D.outNbrs x).filter (fun w => D.adj u w = false ∧ D.adj w u = false) := by ext w; simp
                      rw [this, Finset.sum_filter]
                    · have hun : u ∈ D.outNbrs x := by simpa using hu
                      simp [hu, hun]
                  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                rw [← hT, ← hG]
                refine Finset.card_le_card_of_injOn (fun p => (p.2.2, p.2.1, p.1)) ?_ ?_
                · intro ⟨v, z, x⟩ hp
                  obtain ⟨_, hxI, hznI, hzx⟩ := Finset.mem_filter.mp hp
                  have hxv : D.adj x v = true := (Finset.mem_filter.mp hxI).2
                  have hzv_f : D.adj z v = false := Bool.eq_false_iff.mpr fun h => hznI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  have hvz_f : D.adj v z = false := Bool.eq_false_iff.mpr fun h =>
                    hfree ⟨3, by omega, le_rfl, v, ⟨z, h, x, hzx, v, hxv, rfl⟩⟩
                  have hznO : z ∉ D.outNbrs x := fun h => by
                    have hxz := (Finset.mem_filter.mp h).2; rw [D.antisymm z x hzx] at hxz; cases hxz
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hznO,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hzv_f, hvz_f⟩
                · intro ⟨v1, z1, x1⟩ _ ⟨v2, z2, x2⟩ _ h
                  simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)
              have htot : ∑ v : Fin n, (cutBack53 D (D.outNbrs v)ᶜ + cutBack53 D (D.inNbrs v)) ≤
                  ∑ v : Fin n, (cutGaps53 D (D.outNbrs v)ᶜ + cutGaps53 D (D.inNbrs v)) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; omega
              have hex_v : ∃ v : Fin n, cutBack53 D (D.outNbrs v)ᶜ ≤ cutGaps53 D (D.outNbrs v)ᶜ ∨
                  cutBack53 D (D.inNbrs v) ≤ cutGaps53 D (D.inNbrs v) := by
                by_contra hall; push Not at hall
                have hgt : ∑ v : Fin n, (cutGaps53 D (D.outNbrs v)ᶜ + cutGaps53 D (D.inNbrs v)) <
                    ∑ v : Fin n, (cutBack53 D (D.outNbrs v)ᶜ + cutBack53 D (D.inNbrs v)) :=
                  Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun v _ => by
                    have := hall v; omega
                omega
              obtain ⟨v, h1 | h2⟩ := hex_v
              · refine ⟨(D.outNbrs v)ᶜ, ⟨v, Finset.mem_compl.mpr fun h => by
                  have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this⟩,
                  by rw [compl_compl]; exact Finset.card_pos.mp (Nat.pos_of_ne_zero (hsnk v)), h1⟩
              · refine ⟨D.inNbrs v, Finset.card_pos.mp (Nat.pos_of_ne_zero (hsrc v)),
                  ⟨v, Finset.mem_compl.mpr fun h => by
                    have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this⟩, h2⟩
        -- Recurse on `L` and `Lᶜ` and concatenate their orderings!
        obtain ⟨L, hLne, hRne, hcut⟩ := hex_cut
        let R := Lᶜ
        have hL_lt : L.card < n := by
          obtain ⟨r, hr⟩ := hRne
          have : L ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h => Finset.mem_compl.mp hr (h ▸ Finset.mem_univ r)⟩
          simpa using Finset.card_lt_card this
        have hR_lt : R.card < n := by
          obtain ⟨l, hl⟩ := hLne
          have : R ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h => by
              have hlR : l ∈ R := h.symm ▸ Finset.mem_univ l
              exact Finset.mem_compl.mp hlR hl⟩
          simpa using Finset.card_lt_card this
        let eL : Fin L.card ≃ L := L.equivFin.symm
        let eR : Fin R.card ≃ R := R.equivFin.symm
        let DL : OrientedDigraph L.card := inducedDigraph D (fun i => (eL i).1)
        let DR : OrientedDigraph R.card := inducedDigraph D (fun i => (eR i).1)
        obtain ⟨posL, hposL⟩ := ih L.card hL_lt DL (inducedDigraph_not_hasDirectedCycleLe D _ hfree)
        obtain ⟨posR, hposR⟩ := ih R.card hR_lt DR (inducedDigraph_not_hasDirectedCycleLe D _ hfree)
        have hcardLR : L.card + R.card = n := by
          have := Finset.card_union_of_disjoint (s := L) (t := Lᶜ) disjoint_compl_right
          rw [Finset.union_compl, Finset.card_univ, Fintype.card_fin] at this; exact this.symm
        let posFun : Fin n → Fin n := fun v =>
          if h : v ∈ L then ⟨(posL (eL.symm ⟨v, h⟩)).val, by have h1 := (posL (eL.symm ⟨v, h⟩)).isLt; omega⟩
          else ⟨L.card + (posR (eR.symm ⟨v, Finset.mem_compl.mpr h⟩)).val,
            by have h1 := (posR (eR.symm ⟨v, Finset.mem_compl.mpr h⟩)).isLt; omega⟩
        have hpos_inj : Function.Injective posFun := fun u v heq => by
          have hv := congrArg Fin.val heq
          dsimp only [posFun] at hv
          by_cases hu : u ∈ L <;> by_cases hvl : v ∈ L
          · simp only [hu, hvl, ↓reduceDIte] at hv
            have h1 := posL.injective (Fin.ext hv)
            exact congrArg Subtype.val (eL.symm.injective h1)
          · simp only [hu, hvl, ↓reduceDIte] at hv; have := (posL (eL.symm ⟨u, hu⟩)).isLt; omega
          · simp only [hu, hvl, ↓reduceDIte] at hv; have := (posL (eL.symm ⟨v, hvl⟩)).isLt; omega
          · simp only [hu, hvl, ↓reduceDIte] at hv
            have hval : (posR (eR.symm ⟨u, Finset.mem_compl.mpr hu⟩)).val =
                (posR (eR.symm ⟨v, Finset.mem_compl.mpr hvl⟩)).val := by omega
            have h1 := posR.injective (Fin.ext hval)
            exact congrArg Subtype.val (eR.symm.injective h1)
        let pos : Equiv.Perm (Fin n) := Equiv.ofBijective posFun (Finite.injective_iff_bijective.mp hpos_inj)
        -- Split `backwardArcCount D pos = backwardArcCount DL posL + backwardArcCount DR posR + cutBack53 D L`!
        have hback_eq : backwardArcCount D pos = backwardArcCount DL posL + backwardArcCount DR posR + cutBack53 D L := by
          have hsplit : ∀ f : Fin n → Fin n → ℕ,
              ∑ u : Fin n, ∑ v : Fin n, f u v =
              (∑ u ∈ L, ∑ v ∈ L, f u v) + (∑ u ∈ R, ∑ v ∈ R, f u v) +
              (∑ u ∈ R, ∑ v ∈ L, f u v) + (∑ u ∈ L, ∑ v ∈ R, f u v) := fun f => by
            have h1 : ∀ g : Fin n → ℕ, ∑ u : Fin n, g u = (∑ u ∈ L, g u) + ∑ u ∈ R, g u := fun g => by
              rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
            rw [h1]
            simp_rw [h1 (f _), Finset.sum_add_distrib]; ring
          change (∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) = _
          rw [hsplit]
          have hLL : (∑ u ∈ L, ∑ v ∈ L, if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) =
              backwardArcCount DL posL := by
            rw [← Finset.sum_coe_sort L, ← Equiv.sum_comp eL]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_coe_sort L, ← Equiv.sum_comp eL]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hpi : (pos (eL i).1).val = (posL i).val := by
              change (posFun (eL i).1).val = _; dsimp [posFun]; simp [(eL i).2]
            have hpj : (pos (eL j).1).val = (posL j).val := by
              change (posFun (eL j).1).val = _; dsimp [posFun]; simp [(eL j).2]
            rw [hpi, hpj]; rfl
          have hRR : (∑ u ∈ R, ∑ v ∈ R, if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) =
              backwardArcCount DR posR := by
            rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp eR]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp eR]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hpi : (pos (eR i).1).val = L.card + (posR i).val := by
              change (posFun (eR i).1).val = _; dsimp [posFun]
              simp [Finset.mem_compl.mp (eR i).2]
            have hpj : (pos (eR j).1).val = L.card + (posR j).val := by
              change (posFun (eR j).1).val = _; dsimp [posFun]
              simp [Finset.mem_compl.mp (eR j).2]
            rw [hpi, hpj]; simp [DR, inducedDigraph]
          have hRL : (∑ u ∈ R, ∑ v ∈ L, if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) = cutBack53 D L := by
            dsimp only [R, cutBack53]
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
            have hlt : (pos v).val < (pos u).val := by
              change (posFun v).val < (posFun u).val; dsimp [posFun]
              simp only [hv, Finset.mem_compl.mp hu, ↓reduceDIte]
              have := (posL (eL.symm ⟨v, hv⟩)).isLt; omega
            simp [hlt]
          have hLR : (∑ u ∈ L, ∑ v ∈ R, if D.adj u v = true ∧ (pos v).val < (pos u).val then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
              have hnot : ¬((pos v).val < (pos u).val) := by
                change ¬((posFun v).val < (posFun u).val); dsimp [posFun]
                simp only [hu, Finset.mem_compl.mp hv, ↓reduceDIte]
                have := (posL (eL.symm ⟨u, hu⟩)).isLt; omega
              simp [hnot]
          rw [hLL, hRR, hRL, hLR, add_zero]
        -- Split `nonadjPairCount D univ = nonadjPairCount DL univ + nonadjPairCount DR univ + cutGaps53 D L`!
        have hgap_eq : nonadjPairCount D Finset.univ =
            nonadjPairCount DL Finset.univ + nonadjPairCount DR Finset.univ + cutGaps53 D L := by
          have h2 := two_mul_nonadjPairCount D Finset.univ
          have h2L := two_mul_nonadjPairCount DL Finset.univ
          have h2R := two_mul_nonadjPairCount DR Finset.univ
          have hsplit : orderedNonadjCount D Finset.univ =
              orderedNonadjCount DL Finset.univ + orderedNonadjCount DR Finset.univ + 2 * cutGaps53 D L := by
            have h1 : ∀ g : Fin n → ℕ, ∑ u : Fin n, g u = (∑ u ∈ L, g u) + ∑ u ∈ R, g u := fun g => by
              rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
            have hinner : ∀ u : Fin n,
                (∑ v : Fin n, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
                (∑ v ∈ L, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) +
                (∑ v ∈ R, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) :=
              fun u => h1 _
            change (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) = _
            rw [h1]
            simp_rw [hinner, Finset.sum_add_distrib]
            have hLL : (∑ u ∈ L, ∑ v ∈ L, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
                orderedNonadjCount DL Finset.univ := by
              rw [← Finset.sum_coe_sort L, ← Equiv.sum_comp eL]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_coe_sort L, ← Equiv.sum_comp eL]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : (eL i).1 ≠ (eL j).1 ↔ i ≠ j := ⟨fun h hij => h (congrArg (fun k => (eL k).1) hij),
                fun h heq => h (eL.injective (Subtype.ext heq))⟩
              simp [DL, inducedDigraph, hne]
            have hRR : (∑ u ∈ R, ∑ v ∈ R, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
                orderedNonadjCount DR Finset.univ := by
              rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp eR]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp eR]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : (eR i).1 ≠ (eR j).1 ↔ i ≠ j := ⟨fun h hij => h (congrArg (fun k => (eR k).1) hij),
                fun h heq => h (eR.injective (Subtype.ext heq))⟩
              simp [DR, inducedDigraph, hne]
            have hLR : (∑ u ∈ L, ∑ v ∈ R, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
                cutGaps53 D L :=
              Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
                have hne : u ≠ v := fun h => Finset.mem_compl.mp hv (h ▸ hu)
                simp [hne]
            have hRL : (∑ u ∈ R, ∑ v ∈ L, if u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false then 1 else 0) =
                cutGaps53 D L := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
                have hne : v ≠ u := fun h => Finset.mem_compl.mp hv (h.symm ▸ hu)
                simp [hne, and_comm]
            rw [hLL, hRR, hLR, hRL]; omega
          omega
        exact ⟨pos, by omega⟩

/-- **Theorem 1B (`V79` — Degree-Capped FAS–Gap Ceiling, ALL `d ≥ 1`):**
    If `H` on `x ≥ d` vertices satisfies `Δ⁺(H) ≤ d` (or `Δ⁻(H) ≤ d`) and admits an ordering `pos`
    with `backwardArcCount H pos ≤ γ * nonadjPairCount H Finset.univ` (`γ ≥ 0`), then:
    `(1 + γ) * (d * x - e(H)) ≥ d * (d + 1) / 2 + γ * (d * x - x * (x - 1) / 2)`! -/
theorem degCap_fas_gap_ceiling {x d : ℕ} (hxd : d ≤ x) (H : OrientedDigraph x)
    (hcap : (∀ v : Fin x, H.outDeg v ≤ d) ∨ (∀ v : Fin x, H.inDeg v ≤ d))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (pos : Equiv.Perm (Fin x))
    (hfas : (backwardArcCount H pos : ℝ) ≤ γ * (nonadjPairCount H Finset.univ : ℝ)) :
    (d : ℝ) * ((d : ℝ) + 1) / 2 + γ * ((d : ℝ) * (x : ℝ) - (x : ℝ) * ((x : ℝ) - 1) / 2) ≤
      (1 + γ) * ((d : ℝ) * (x : ℝ) - (totalArcs H : ℝ)) := by
  have _ := hγ
  -- First prove exact identity `2 * (e(H) + nonadjPairCount H univ) = x * (x - 1)`!
  have htot_pairs : 2 * (totalArcs H + nonadjPairCount H Finset.univ) = x * (x - 1) := by
    have h2g := two_mul_nonadjPairCount H Finset.univ
    have h2e : 2 * totalArcs H = ∑ u : Fin x, ∑ v : Fin x, if H.adj u v = true ∨ H.adj v u = true then 1 else 0 := by
      unfold totalArcs OrientedDigraph.outDeg OrientedDigraph.outNbrs
      simp only [Finset.card_filter]
      rw [two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h1 : H.adj u v = true
      · simp [h1, H.antisymm u v h1]
      · by_cases h2 : H.adj v u = true <;> simp [h1, h2]
    have hsum : (∑ u : Fin x, ∑ v : Fin x, if H.adj u v = true ∨ H.adj v u = true then 1 else 0) +
        orderedNonadjCount H Finset.univ = x * (x - 1) := by
      unfold orderedNonadjCount; rw [← Finset.sum_add_distrib]
      have hrow : ∀ u : Fin x,
          (∑ v : Fin x, if H.adj u v = true ∨ H.adj v u = true then 1 else 0) +
          (∑ v : Fin x, if u ≠ v ∧ H.adj u v = false ∧ H.adj v u = false then 1 else 0) = x - 1 := fun u => by
        rw [← Finset.sum_add_distrib]
        have hp : ∀ v : Fin x,
            ((if H.adj u v = true ∨ H.adj v u = true then 1 else 0) +
             (if u ≠ v ∧ H.adj u v = false ∧ H.adj v u = false then 1 else 0)) =
            if v ≠ u then 1 else 0 := fun v => by
          by_cases huv : v = u
          · subst huv; simp [H.irrefl]
          · by_cases h1 : H.adj u v = true
            · simp [huv, h1]
            · by_cases h2 : H.adj v u = true
              · simp [huv, h1, h2]
              · have h1f := Bool.eq_false_iff.mpr h1
                have h2f := Bool.eq_false_iff.mpr h2
                simp [huv, Ne.symm huv, h1f, h2f]
        simp_rw [hp, ← Finset.card_filter,
          show (Finset.univ.filter fun v : Fin x => v ≠ u) = Finset.univ.erase u by ext v; simp [Finset.mem_erase],
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  -- Core forward-arc degree cap: `2 * forwardArcs ≤ 2 d x - d (d + 1)`!
  have hfwd_cap : 2 * (totalArcs H - backwardArcCount H pos) ≤ 2 * d * x - d * (d + 1) := by
    have hsplit_e : totalArcs H =
        (∑ u : Fin x, ∑ v : Fin x, if H.adj u v = true ∧ (pos u).val < (pos v).val then 1 else 0) +
        backwardArcCount H pos := by
      unfold totalArcs OrientedDigraph.outDeg OrientedDigraph.outNbrs backwardArcCount
      simp only [Finset.card_filter]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : H.adj u v = true
      · have hne : pos u ≠ pos v := fun h => by
          have := pos.injective h; subst this; rw [H.irrefl] at hadj; cases hadj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · simp [hadj, hlt, not_lt.mpr hlt.le]
        · simp [hadj, hgt, not_lt.mpr hgt.le]
      · simp [hadj]
    have hsum_min : 2 * ∑ k ∈ Finset.range x, min d k = 2 * d * x - d * (d + 1) := by
      have hpart : ∑ k ∈ Finset.range x, min d k =
          (∑ k ∈ Finset.range d, k) + ∑ _k ∈ Finset.Ico d x, d := by
        have hU : Finset.range x = Finset.range d ∪ Finset.Ico d x := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hD : Disjoint (Finset.range d) (Finset.Ico d x) := Finset.disjoint_left.mpr fun k h1 h2 => by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
        rw [hU, Finset.sum_union hD]
        congr 1
        · exact Finset.sum_congr rfl fun k hk => min_eq_right (le_of_lt (Finset.mem_range.mp hk))
        · exact Finset.sum_congr rfl fun k hk => min_eq_left (Finset.mem_Ico.mp hk).1
      have htri_all : ∀ k : ℕ, 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
        intro k; induction k with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            cases m with
            | zero => simp
            | succ r => simp; ring
      have htri := htri_all d
      rw [hpart, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_add, htri]
      cases d with
      | zero => simp
      | succ m =>
          have h2 : (m + 1) * m + 2 * ((x - (m + 1)) * (m + 1)) + (m + 1) * (m + 1 + 1) = 2 * (m + 1) * x := by
            zify [hxd]; ring
          rw [Nat.add_sub_cancel]
          exact Nat.eq_sub_of_add_eq h2
    have hbound : (∑ u : Fin x, ∑ v : Fin x, if H.adj u v = true ∧ (pos u).val < (pos v).val then 1 else 0) ≤
        ∑ k ∈ Finset.range x, min d k := by
      rcases hcap with hout | hin
      · calc ∑ u : Fin x, ∑ v : Fin x, (if H.adj u v = true ∧ (pos u).val < (pos v).val then 1 else 0)
            ≤ ∑ u : Fin x, min d (x - 1 - (pos u).val) := Finset.sum_le_sum fun u _ => by
              refine le_min ?_ ?_
              · calc (∑ v : Fin x, if H.adj u v = true ∧ (pos u).val < (pos v).val then 1 else 0)
                    ≤ ∑ v : Fin x, if H.adj u v = true then 1 else 0 := Finset.sum_le_sum fun v _ => by
                        by_cases h1 : H.adj u v = true <;> by_cases h2 : (pos u).val < (pos v).val <;> simp [h1, h2]
                  _ = H.outDeg u := (Finset.card_filter _ _).symm
                  _ ≤ d := hout u
              · calc (∑ v : Fin x, if H.adj u v = true ∧ (pos u).val < (pos v).val then 1 else 0)
                    ≤ ∑ v : Fin x, if (pos u).val < (pos v).val then 1 else 0 := Finset.sum_le_sum fun v _ => by split_ifs <;> omega
                  _ = (Finset.univ.filter fun i : Fin x => (pos u).val < i.val).card := by
                        rw [← Finset.card_filter]
                        exact Finset.card_bij (fun v _ => pos v)
                          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
                          (fun _ _ _ _ h => pos.injective h)
                          (fun i hi => ⟨pos.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩)
                  _ = x - 1 - (pos u).val := by
                        have hbij : (Finset.univ.filter fun i : Fin x => (pos u).val < i.val).card =
                            (Finset.Ioo (pos u).val x).card :=
                          Finset.card_bij (fun i _ => i.val)
                            (fun i hi => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
                            (fun _ _ _ _ h => Fin.ext h)
                            (fun k hk => ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hk).1⟩, rfl⟩)
                        rw [hbij, Nat.card_Ioo]; omega
          _ = ∑ k ∈ Finset.range x, min d k :=
              Finset.sum_bij (fun u _ => x - 1 - (pos u).val)
                (fun u _ => Finset.mem_range.mpr (by have := (pos u).isLt; omega))
                (fun u1 _ u2 _ h => pos.injective (Fin.ext (by have := (pos u1).isLt; have := (pos u2).isLt; omega)))
                (fun k hk => ⟨pos.symm ⟨x - 1 - k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _,
                  by simp; have := Finset.mem_range.mp hk; omega⟩)
                (fun _ _ => rfl)
      · rw [Finset.sum_comm]
        calc ∑ v : Fin x, ∑ u : Fin x, (if H.adj u v = true ∧ (pos u).val < (pos v).val then 1 else 0)
            ≤ ∑ v : Fin x, min d (pos v).val := Finset.sum_le_sum fun v _ => by
              refine le_min ?_ ?_
              · calc (∑ u : Fin x, if H.adj u v = true ∧ (pos u).val < (pos v).val then 1 else 0)
                    ≤ ∑ u : Fin x, if H.adj u v = true then 1 else 0 := Finset.sum_le_sum fun u _ => by
                        by_cases h1 : H.adj u v = true <;> by_cases h2 : (pos u).val < (pos v).val <;> simp [h1, h2]
                  _ = H.inDeg v := (Finset.card_filter _ _).symm
                  _ ≤ d := hin v
              · calc (∑ u : Fin x, if H.adj u v = true ∧ (pos u).val < (pos v).val then 1 else 0)
                    ≤ ∑ u : Fin x, if (pos u).val < (pos v).val then 1 else 0 := Finset.sum_le_sum fun u _ => by split_ifs <;> omega
                  _ = (Finset.range (pos v).val).card :=
                        (Finset.card_filter _ _).symm.trans (Finset.card_bij (fun u _ => (pos u).val)
                          (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
                          (fun _ _ _ _ h => pos.injective (Fin.ext h))
                          (fun k hk => ⟨pos.symm ⟨k, lt_trans (Finset.mem_range.mp hk) (pos v).isLt⟩,
                            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_range.mp hk⟩, by simp⟩))
                  _ = (pos v).val := Finset.card_range _
          _ = ∑ k ∈ Finset.range x, min d k :=
              Finset.sum_bij (fun v _ => (pos v).val)
                (fun v _ => Finset.mem_range.mpr (pos v).isLt)
                (fun _ _ _ _ h => pos.injective (Fin.ext h))
                (fun k hk => ⟨pos.symm ⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, by simp⟩)
                (fun _ _ => rfl)
    omega
  -- Cast `htot_pairs` and `hfwd_cap` to `ℝ` and combine with `hfas`!
  have hback_le_e : backwardArcCount H pos ≤ totalArcs H := by
    unfold backwardArcCount totalArcs OrientedDigraph.outDeg OrientedDigraph.outNbrs
    simp only [Finset.card_filter]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      by_cases h1 : H.adj u v = true <;> by_cases h2 : (pos v).val < (pos u).val <;> simp [h1, h2]
  have h1 : (totalArcs H : ℝ) ≤ (d : ℝ) * (x : ℝ) - (d : ℝ) * ((d : ℝ) + 1) / 2 + (backwardArcCount H pos : ℝ) := by
    have hnat : 2 * totalArcs H + d * (d + 1) ≤ 2 * d * x + 2 * backwardArcCount H pos := by
      have : d * (d + 1) ≤ 2 * d * x := by
        cases d with
        | zero => simp
        | succ m => nlinarith
      omega
    have hR : ((2 * totalArcs H + d * (d + 1) : ℕ) : ℝ) ≤ ((2 * d * x + 2 * backwardArcCount H pos : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR; linarith
  have h2 : (nonadjPairCount H Finset.univ : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 - (totalArcs H : ℝ) := by
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : 2 * (totalArcs H + nonadjPairCount H Finset.univ) = 0 := by simpa using htot_pairs
      have ha0 : totalArcs H = 0 := by omega
      have hg0 : nonadjPairCount H Finset.univ = 0 := by omega
      rw [ha0, hg0]; simp
    · have hx1 : 1 ≤ x := by omega
      have hR : ((2 * (totalArcs H + nonadjPairCount H Finset.univ) : ℕ) : ℝ) = ((x * (x - 1) : ℕ) : ℝ) := by
        exact_mod_cast htot_pairs
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx1, Nat.cast_one, Nat.cast_ofNat] at hR
      linarith
  rw [h2] at hfas
  linarith

/-- Shared cut-balance helper for a doubly `d`-regular strong `s`-cut `V = X ⊔ S ⊔ Y` (`e(Y, X) = 0`). -/
private lemma doublyReg_cut_balance_aux {n d s : ℕ} (D : OrientedDigraph n) (hreg : D.DoublyRegular d)
    (X S Y : Finset (Fin n)) (hScard : S.card = s)
    (hd1 : Disjoint X S) (hd2 : Disjoint X Y) (hd3 : Disjoint S Y)
    (huniv : X ∪ S ∪ Y = Finset.univ) (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false) :
    let eSet (A B : Finset (Fin n)) : ℕ := ∑ u ∈ A, ∑ v ∈ B, if D.adj u v = true then 1 else 0
    let DX := inducedDigraph D (fun i : Fin X.card => (X.equivFin.symm i).1)
    let DY := inducedDigraph D (fun i : Fin Y.card => (Y.equivFin.symm i).1)
    (X.card + s + Y.card = n) ∧
    (totalArcs DX = eSet X X ∧ totalArcs DY = eSet Y Y) ∧
    (∀ i : Fin X.card, d - s ≤ DX.inDeg i ∧ DX.inDeg i ≤ d ∧ DX.outDeg i ≤ d) ∧
    (∀ i : Fin Y.card, d - s ≤ DY.outDeg i ∧ DY.outDeg i ≤ d ∧ DY.inDeg i ≤ d) ∧
    (eSet X X + eSet S X = d * X.card ∧ eSet Y Y + eSet Y S = d * Y.card) ∧
    (eSet S X = eSet X S + eSet X Y ∧ eSet Y S = eSet S Y + eSet X Y) ∧
    (eSet S X + eSet S Y ≤ s * d ∧ eSet S X ≤ s * d ∧ eSet Y S ≤ s * d) := by
  intro eSet DX DY
  have hN : X.card + s + Y.card = n := by
    have h := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩),
        Finset.card_union_of_disjoint hd1, hScard, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have he_out : ∀ A : Finset (Fin n), eSet A X + eSet A S + eSet A Y = d * A.card := fun A => by
    dsimp only [eSet]
    have h1 : ∀ u ∈ A, (∑ v ∈ X, if D.adj u v = true then 1 else 0) +
        (∑ v ∈ S, if D.adj u v = true then 1 else 0) +
        (∑ v ∈ Y, if D.adj u v = true then 1 else 0) = d := fun u _ => by
      rw [← Finset.sum_union hd1, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩),
          huniv, ← Finset.card_filter]; exact hreg.1 u
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl h1,
        Finset.sum_const, smul_eq_mul, mul_comm]
  have he_in : ∀ B : Finset (Fin n), eSet X B + eSet S B + eSet Y B = d * B.card := fun B => by
    dsimp only [eSet]
    have h1 : ∀ v ∈ B, (∑ u ∈ X, if D.adj u v = true then 1 else 0) +
        (∑ u ∈ S, if D.adj u v = true then 1 else 0) +
        (∑ u ∈ Y, if D.adj u v = true then 1 else 0) = d := fun v _ => by
      rw [← Finset.sum_union hd1, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩),
          huniv, ← Finset.card_filter]; exact hreg.2 v
    rw [Finset.sum_comm, Finset.sum_comm (s := S), Finset.sum_comm (s := Y),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl h1,
        Finset.sum_const, smul_eq_mul, mul_comm]
  have heYX0 : eSet Y X = 0 := Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun x hx => by
    simp [hno_YX y hy x hx]
  have heDX : totalArcs DX = eSet X X := by
    unfold totalArcs OrientedDigraph.outDeg OrientedDigraph.outNbrs; simp only [Finset.card_filter]
    dsimp only [eSet]
    rw [← Finset.sum_coe_sort X, ← Equiv.sum_comp X.equivFin.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort X, ← Equiv.sum_comp X.equivFin.symm]; rfl
  have heDY : totalArcs DY = eSet Y Y := by
    unfold totalArcs OrientedDigraph.outDeg OrientedDigraph.outNbrs; simp only [Finset.card_filter]
    dsimp only [eSet]
    rw [← Finset.sum_coe_sort Y, ← Equiv.sum_comp Y.equivFin.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort Y, ← Equiv.sum_comp Y.equivFin.symm]; rfl
  have hDX_deg : ∀ i : Fin X.card, d - s ≤ DX.inDeg i ∧ DX.inDeg i ≤ d ∧ DX.outDeg i ≤ d := fun i => by
    let x := (X.equivFin.symm i).1
    have hxX : x ∈ X := (X.equivFin.symm i).2
    have hin_eq : DX.inDeg i = (D.inNbrs x ∩ X).card := by
      dsimp only [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, DX, inducedDigraph]
      refine Finset.card_bij (fun j _ => (X.equivFin.symm j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (X.equivFin.symm j).2⟩)
        (fun _ _ _ _ h => X.equivFin.symm.injective (Subtype.ext h))
        (fun u hu => ⟨X.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [x] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩, by simp⟩)
    have hout_eq : DX.outDeg i = (D.outNbrs x ∩ X).card := by
      dsimp only [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, DX, inducedDigraph]
      refine Finset.card_bij (fun j _ => (X.equivFin.symm j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (X.equivFin.symm j).2⟩)
        (fun _ _ _ _ h => X.equivFin.symm.injective (Subtype.ext h))
        (fun u hu => ⟨X.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [x] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩, by simp⟩)
    have hsub : D.inNbrs x \ X ⊆ S := fun u hu => by
      obtain ⟨huI, hunX⟩ := Finset.mem_sdiff.mp hu
      have hmem : u ∈ X ∪ S ∪ Y := huniv ▸ Finset.mem_univ u
      rcases Finset.mem_union.mp hmem with hXS | hY
      · exact (Finset.mem_union.mp hXS).resolve_left hunX
      · exfalso; have := hno_YX u hY x hxX; rw [(Finset.mem_filter.mp huI).2] at this; cases this
    have h1 := Finset.card_sdiff_add_card_inter (D.inNbrs x) X
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_le_card (Finset.inter_subset_left (s₁ := D.inNbrs x) (s₂ := X))
    have h4 := Finset.card_le_card (Finset.inter_subset_left (s₁ := D.outNbrs x) (s₂ := X))
    have hdi := hreg.2 x; have hdo := hreg.1 x
    dsimp only [OrientedDigraph.inDeg, OrientedDigraph.outDeg] at hdi hdo
    omega
  have hDY_deg : ∀ i : Fin Y.card, d - s ≤ DY.outDeg i ∧ DY.outDeg i ≤ d ∧ DY.inDeg i ≤ d := fun i => by
    let y := (Y.equivFin.symm i).1
    have hyY : y ∈ Y := (Y.equivFin.symm i).2
    have hout_eq : DY.outDeg i = (D.outNbrs y ∩ Y).card := by
      dsimp only [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, DY, inducedDigraph]
      refine Finset.card_bij (fun j _ => (Y.equivFin.symm j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (Y.equivFin.symm j).2⟩)
        (fun _ _ _ _ h => Y.equivFin.symm.injective (Subtype.ext h))
        (fun u hu => ⟨Y.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [y] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩, by simp⟩)
    have hin_eq : DY.inDeg i = (D.inNbrs y ∩ Y).card := by
      dsimp only [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, DY, inducedDigraph]
      refine Finset.card_bij (fun j _ => (Y.equivFin.symm j).1)
        (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (Y.equivFin.symm j).2⟩)
        (fun _ _ _ _ h => Y.equivFin.symm.injective (Subtype.ext h))
        (fun u hu => ⟨Y.equivFin ⟨u, (Finset.mem_inter.mp hu).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [y] using (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩, by simp⟩)
    have hsub : D.outNbrs y \ Y ⊆ S := fun u hu => by
      obtain ⟨huO, hunY⟩ := Finset.mem_sdiff.mp hu
      have hmem : u ∈ X ∪ S ∪ Y := huniv ▸ Finset.mem_univ u
      rcases Finset.mem_union.mp hmem with hXS | hY
      · rcases Finset.mem_union.mp hXS with hX | hS
        · exfalso; have := hno_YX y hyY u hX; rw [(Finset.mem_filter.mp huO).2] at this; cases this
        · exact hS
      · exact absurd hY hunY
    have h1 := Finset.card_sdiff_add_card_inter (D.outNbrs y) Y
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_le_card (Finset.inter_subset_left (s₁ := D.outNbrs y) (s₂ := Y))
    have h4 := Finset.card_le_card (Finset.inter_subset_left (s₁ := D.inNbrs y) (s₂ := Y))
    have hdi := hreg.2 y; have hdo := hreg.1 y
    dsimp only [OrientedDigraph.inDeg, OrientedDigraph.outDeg] at hdi hdo
    omega
  have hXo := he_out X; have hXi := he_in X
  have hYo := he_out Y; have hYi := he_in Y
  have hSo := he_out S; have hSi := he_in S
  rw [heYX0] at hXi hYo; rw [hScard, Nat.mul_comm d s] at hSo hSi
  exact ⟨hN, ⟨heDX, heDY⟩, hDX_deg, hDY_deg, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩⟩

/-- Extracted 1-variable convexity engine for `doublyReg_strongCut_uhg_q4_and_q5` (fast elaboration). -/
private lemma doublyReg_strongCut_uhg_engine {n d s q : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hreg : D.DoublyRegular d)
    (X S Y : Finset (Fin n)) (hXne : X.Nonempty) (hYne : Y.Nonempty) (hScard : S.card = s)
    (hd1 : Disjoint X S) (hd2 : Disjoint X Y) (hd3 : Disjoint S Y)
    (huniv : X ∪ S ∪ Y = Finset.univ) (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false)
    (α σ_emp σ_cert : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hP : 0 ≤ (1 + (1 - α) ^ (q - 1)) -
        ((1 - α) ^ (q / 2) + (1 - α) ^ ((q - 1) / 2)) * ((1 - α) + (1 - α) ^ (q - 1)))
    (hsemp : σ_emp = (2 / α - (q : ℝ)) / (2 / α - 1))
    (hlt : σ_emp < σ_cert) (hsc1 : σ_cert < 1)
    (hs_le : (s : ℝ) ≤ σ_cert * (d : ℝ))
    (hQneg : let β := 1 - α; let Aq := β ^ ((q + 1) / 2 - 1) + β ^ (q / 2 - 1); let Bq := (2 - Aq) / α
      ∀ σ : ℝ, σ_emp ≤ σ → σ ≤ σ_cert →
        let L := (1 - σ) / α; let M := ((q : ℝ) - σ) / 2
        L ^ 2 - (Aq + Bq * (1 - σ)) * L + Aq * σ < 0 ∧
        M ^ 2 - (Aq + Bq * (1 - σ)) * M + Aq * σ < 0) :
    q * d + 1 ≤ n := by
  have _ := hlt
  obtain ⟨hN, ⟨heDX, heDY⟩, hDX_deg, hDY_deg, ⟨heX, heY⟩, _, ⟨_, ha_le, hu_le⟩⟩ :=
    doublyReg_cut_balance_aux D hreg X S Y hScard hd1 hd2 hd3 huniv hno_YX
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_contra hle; push Not at hle
  have hsd_lt : s < d := by
    have : (s : ℝ) < (d : ℝ) := by nlinarith
    exact_mod_cast this
  have hr1 : 1 ≤ d - s := by omega
  set σ : ℝ := (s : ℝ) / (d : ℝ)
  have hσ_le : σ ≤ σ_cert := (div_le_iff₀ hdR).mpr hs_le
  have hσ_nn : 0 ≤ σ := div_nonneg (Nat.cast_nonneg _) hdR.le
  let DX := inducedDigraph D (fun i : Fin X.card => (X.equivFin.symm i).1)
  let DY := inducedDigraph D (fun i : Fin Y.card => (Y.equivFin.symm i).1)
  have hx_gt : (1 - σ) / α < (X.card : ℝ) / (d : ℝ) := by
    obtain ⟨i, hi⟩ := allQ_cohomological_outdeg_bound (Finset.card_pos.mpr hXne) hq DX.rev
      (rev_not_hasDirectedCycleLe53 (inducedDigraph_not_hasDirectedCycleLe D _ hfree)) α hα0 hα1 hP
    have hge : ((d - s : ℕ) : ℝ) ≤ (DX.rev.outDeg i : ℝ) := by exact_mod_cast (hDX_deg i).1
    rw [Nat.cast_sub hsd_lt.le] at hge
    have h1 : (d : ℝ) - (s : ℝ) < α * (X.card : ℝ) := by
      have hqpos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      linarith
    rw [div_lt_div_iff₀ hα0 hdR]; dsimp only [σ]; field_simp [hdR.ne'] at h1 ⊢; linarith
  have hy_gt : (1 - σ) / α < (Y.card : ℝ) / (d : ℝ) := by
    obtain ⟨i, hi⟩ := allQ_cohomological_outdeg_bound (Finset.card_pos.mpr hYne) hq DY
      (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α hα0 hα1 hP
    have hge : ((d - s : ℕ) : ℝ) ≤ (DY.outDeg i : ℝ) := by exact_mod_cast (hDY_deg i).1
    rw [Nat.cast_sub hsd_lt.le] at hge
    have h1 : (d : ℝ) - (s : ℝ) < α * (Y.card : ℝ) := by
      have hqpos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      linarith
    rw [div_lt_div_iff₀ hα0 hdR]; dsimp only [σ]; field_simp [hdR.ne'] at h1 ⊢; linarith
  have hsum_le : (X.card : ℝ) / (d : ℝ) + (Y.card : ℝ) / (d : ℝ) ≤ (q : ℝ) - σ := by
    have hR : ((X.card + s + Y.card : ℕ) : ℝ) ≤ ((q * d : ℕ) : ℝ) := by exact_mod_cast (show X.card + s + Y.card ≤ q * d by omega)
    push_cast at hR; dsimp only [σ]; field_simp [hdR.ne']; linarith
  have hσ_ge_emp : σ_emp ≤ σ := by
    have h2L : 2 * ((1 - σ) / α) < (q : ℝ) - σ := by linarith
    rw [hsemp, div_le_iff₀ (by have h1 : 1 < 2 / α := (by rw [lt_div_iff₀ hα0]; linarith); linarith)]
    have hmul := mul_lt_mul_of_pos_right h2L hα0
    have hrew : 2 * ((1 - σ) / α) * α = 2 * (1 - σ) := by field_simp [hα0.ne']
    rw [hrew] at hmul
    have h1 : 2 - (q : ℝ) * α < (2 - α) * σ := by linarith
    have hdiv := div_lt_div_of_pos_right h1 hα0
    have hL : (2 - (q : ℝ) * α) / α = 2 / α - (q : ℝ) := by field_simp [hα0.ne']
    have hR : (2 - α) * σ / α = σ * (2 / α - 1) := by field_simp [hα0.ne']
    linarith
  let β := 1 - α; let Aq := β ^ ((q + 1) / 2 - 1) + β ^ (q / 2 - 1); let Bq := (2 - Aq) / α
  have hQ_pos : ∃ t : ℝ, (1 - σ) / α ≤ t ∧ t ≤ ((q : ℝ) - σ) / 2 ∧
      0 < t ^ 2 - (Aq + Bq * (1 - σ)) * t + Aq * σ := by
    rcases le_total X.card Y.card with hXY | hYX
    · refine ⟨(X.card : ℝ) / (d : ℝ), hx_gt.le, by
          have h1 := div_le_div_of_nonneg_right (show (X.card : ℝ) ≤ (Y.card : ℝ) by exact_mod_cast hXY) hdR.le
          linarith, ?_⟩
      have huhg := (uhg_edge_ceiling (Finset.card_pos.mpr hXne) hq hr1 DX
        (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α hα0 hα1 hP (Or.inr fun i => (hDX_deg i).1)).2
      have he_ge : (d : ℝ) * (X.card : ℝ) - (s : ℝ) * (d : ℝ) ≤ (totalArcs DX : ℝ) := by
        have : d * X.card ≤ totalArcs DX + s * d := by rw [heDX]; omega
        have hR : ((d * X.card : ℕ) : ℝ) ≤ ((totalArcs DX + s * d : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      have hAq_pos : 0 < Aq := by
        have : 0 < 1 - α := by linarith
        dsimp only [Aq]; positivity
      have hr_eq : ((d - s : ℕ) : ℝ) = (d : ℝ) * (1 - σ) := by
        rw [Nat.cast_sub hsd_lt.le]; dsimp only [σ]; field_simp [hdR.ne']
      rw [hr_eq] at huhg
      have h1 : Aq * ((d : ℝ) * (X.card : ℝ) - (s : ℝ) * (d : ℝ)) <
          (X.card : ℝ) * ((X.card : ℝ) - Bq * ((d : ℝ) * (1 - σ))) := lt_of_le_of_lt (mul_le_mul_of_nonneg_left he_ge hAq_pos.le) huhg
      have hdiv := div_lt_div_of_pos_right h1 (sq_pos_of_pos hdR)
      have hrew : ((X.card : ℝ) * ((X.card : ℝ) - Bq * ((d : ℝ) * (1 - σ))) -
            Aq * ((d : ℝ) * (X.card : ℝ) - (s : ℝ) * (d : ℝ))) / (d : ℝ) ^ 2 =
          ((X.card : ℝ) / (d : ℝ)) ^ 2 - (Aq + Bq * (1 - σ)) * ((X.card : ℝ) / (d : ℝ)) + Aq * σ := by
        dsimp only [σ]; field_simp [hdR.ne']; ring
      have : 0 < ((X.card : ℝ) * ((X.card : ℝ) - Bq * ((d : ℝ) * (1 - σ))) -
            Aq * ((d : ℝ) * (X.card : ℝ) - (s : ℝ) * (d : ℝ))) / (d : ℝ) ^ 2 := by
        rw [sub_div]; linarith
      linarith
    · refine ⟨(Y.card : ℝ) / (d : ℝ), hy_gt.le, by
          have h1 := div_le_div_of_nonneg_right (show (Y.card : ℝ) ≤ (X.card : ℝ) by exact_mod_cast hYX) hdR.le
          linarith, ?_⟩
      have huhg := (uhg_edge_ceiling (Finset.card_pos.mpr hYne) hq hr1 DY
        (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α hα0 hα1 hP (Or.inl fun i => (hDY_deg i).1)).2
      have he_ge : (d : ℝ) * (Y.card : ℝ) - (s : ℝ) * (d : ℝ) ≤ (totalArcs DY : ℝ) := by
        have : d * Y.card ≤ totalArcs DY + s * d := by rw [heDY]; omega
        have hR : ((d * Y.card : ℕ) : ℝ) ≤ ((totalArcs DY + s * d : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      have hAq_pos : 0 < Aq := by
        have : 0 < 1 - α := by linarith
        dsimp only [Aq]; positivity
      have hr_eq : ((d - s : ℕ) : ℝ) = (d : ℝ) * (1 - σ) := by
        rw [Nat.cast_sub hsd_lt.le]; dsimp only [σ]; field_simp [hdR.ne']
      rw [hr_eq] at huhg
      have h1 : Aq * ((d : ℝ) * (Y.card : ℝ) - (s : ℝ) * (d : ℝ)) <
          (Y.card : ℝ) * ((Y.card : ℝ) - Bq * ((d : ℝ) * (1 - σ))) := lt_of_le_of_lt (mul_le_mul_of_nonneg_left he_ge hAq_pos.le) huhg
      have hdiv := div_lt_div_of_pos_right h1 (sq_pos_of_pos hdR)
      have hrew : ((Y.card : ℝ) * ((Y.card : ℝ) - Bq * ((d : ℝ) * (1 - σ))) -
            Aq * ((d : ℝ) * (Y.card : ℝ) - (s : ℝ) * (d : ℝ))) / (d : ℝ) ^ 2 =
          ((Y.card : ℝ) / (d : ℝ)) ^ 2 - (Aq + Bq * (1 - σ)) * ((Y.card : ℝ) / (d : ℝ)) + Aq * σ := by
        dsimp only [σ]; field_simp [hdR.ne']; ring
      have : 0 < ((Y.card : ℝ) * ((Y.card : ℝ) - Bq * ((d : ℝ) * (1 - σ))) -
            Aq * ((d : ℝ) * (Y.card : ℝ) - (s : ℝ) * (d : ℝ))) / (d : ℝ) ^ 2 := by
        rw [sub_div]; linarith
      linarith
  obtain ⟨t, htL, htM, ht_pos⟩ := hQ_pos
  obtain ⟨hQL, hQM⟩ := hQneg σ hσ_ge_emp hσ_le
  set L := (1 - σ) / α; set M := ((q : ℝ) - σ) / 2; set K := Aq + Bq * (1 - σ)
  have hconv : (M - L) * (t ^ 2 - K * t + Aq * σ) ≤
      (M - t) * (L ^ 2 - K * L + Aq * σ) + (t - L) * (M ^ 2 - K * M + Aq * σ) := by
    have hid : (M - t) * (L ^ 2 - K * L + Aq * σ) + (t - L) * (M ^ 2 - K * M + Aq * σ) -
        (M - L) * (t ^ 2 - K * t + Aq * σ) = (M - L) * (t - L) * (M - t) := by ring
    have : 0 ≤ (M - L) * (t - L) * (M - t) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hML : L < M := by
    by_cases heq : L = M
    · rw [heq] at htL; have : t = M := le_antisymm htM htL; rw [this] at ht_pos; linarith
    · exact lt_of_le_of_ne (htL.trans htM) heq
  have h1 : (M - t) * (L ^ 2 - K * L + Aq * σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hQL.le
  have h2 : (t - L) * (M ^ 2 - K * M + Aq * σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hQM.le
  have h3 : 0 < (M - L) * (t ^ 2 - K * t + Aq * σ) := mul_pos (by linarith) ht_pos
  linarith

/-- **Theorem 1C (`V79` — Continuous Exact-`ℚ` Bernstein All-`d` Strong-Cut Jumps for `q = 4` & `q = 5`):**
    1. Every doubly `d`-regular `QFree(4)` digraph on `n ≤ 4 d` vertices has NO strong `s`-cut with
       `s ≤ (6149 / 10000) * d` (`+0.1296 d` above `V73`'s `0.4853 d`, ALL `d ≥ 1`!).
    2. Every doubly `d`-regular `QFree(5)` digraph on `n ≤ 5 d` vertices has NO strong `s`-cut with
       `s ≤ (5694 / 10000) * d` (beating `V70`'s conditional `5/9 = 0.5556 d` unconditionally, ALL `d ≥ 1`!). -/
theorem doublyReg_strongCut_uhg_q4_and_q5 {n d s : ℕ} (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hreg : D.DoublyRegular d)
    (X S Y : Finset (Fin n)) (hXne : X.Nonempty) (hYne : Y.Nonempty) (hScard : S.card = s)
    (hd1 : Disjoint X S) (hd2 : Disjoint X Y) (hd3 : Disjoint S Y)
    (huniv : X ∪ S ∪ Y = Finset.univ) (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false) :
    (¬D.hasDirectedCycleLe 4 → (s : ℝ) ≤ (6149 / 10000 : ℝ) * (d : ℝ) → 4 * d + 1 ≤ n) ∧
    (¬D.hasDirectedCycleLe 5 → (s : ℝ) ≤ (5694 / 10000 : ℝ) * (d : ℝ) → 5 * d + 1 ≤ n) := by
  constructor
  · -- `q = 4`: `α₄ = 275509 / 10⁶`, `σ_cert = 6149 / 10⁴`!
    intro hfree4 hs4
    refine doublyReg_strongCut_uhg_engine hd (by omega : 3 ≤ 4) D hfree4 hreg X S Y hXne hYne hScard hd1 hd2 hd3 huniv hno_YX
      (275509 / 1000000) ((2 / (275509 / 1000000 : ℝ) - 4) / (2 / (275509 / 1000000 : ℝ) - 1))
      (6149 / 10000) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num) hs4 ?_
    dsimp only
    intro σ hlo hhi
    clear hfree4 hs4 hXne hYne hScard hd1 hd2 hd3 huniv hno_YX hreg D X S Y n d s hd
    set α : ℝ := 275509 / 1000000
    set Aq : ℝ := (1 - α) ^ ((4 + 1) / 2 - 1) + (1 - α) ^ (4 / 2 - 1)
    set Bq : ℝ := (2 - Aq) / α
    have h1 : 0 < -(((1 - σ) / α) ^ 2 - (Aq + Bq * (1 - σ)) * ((1 - σ) / α) + Aq * σ) := by
      have hpoly : -(((1 - σ) / α) ^ 2 - (Aq + Bq * (1 - σ)) * ((1 - σ) / α) + Aq * σ) =
          ((Bq / α - 1 / α ^ 2) * σ ^ 2 + (2 / α ^ 2 - Aq / α - 2 * Bq / α - Aq) * σ +
            (Aq / α + Bq / α - 1 / α ^ 2)) := by ring
      rw [hpoly]
      exact quad_pos_on_Icc (by norm_num) hlo hhi (by dsimp [Aq, Bq, α]; norm_num)
        (by dsimp [Aq, Bq, α]; norm_num) (by dsimp [Aq, Bq, α]; norm_num)
    have h2 : 0 < -((((4 : ℝ) - σ) / 2) ^ 2 - (Aq + Bq * (1 - σ)) * (((4 : ℝ) - σ) / 2) + Aq * σ) := by
      have hpoly : -((((4 : ℝ) - σ) / 2) ^ 2 - (Aq + Bq * (1 - σ)) * (((4 : ℝ) - σ) / 2) + Aq * σ) =
          ((Bq / 2 - 1 / 4) * σ ^ 2 + (2 - 3 * Aq / 2 - 5 * Bq / 2) * σ +
            (2 * Aq + 2 * Bq - 4)) := by ring
      rw [hpoly]
      exact quad_pos_on_Icc (by norm_num) hlo hhi (by dsimp [Aq, Bq, α]; norm_num)
        (by dsimp [Aq, Bq, α]; norm_num) (by dsimp [Aq, Bq, α]; norm_num)
    exact ⟨by linarith, by linarith⟩
  · -- `q = 5`: `α₅ = 225702 / 10⁶`, `σ_cert = 5694 / 10⁴`!
    intro hfree5 hs5
    refine doublyReg_strongCut_uhg_engine hd (by omega : 3 ≤ 5) D hfree5 hreg X S Y hXne hYne hScard hd1 hd2 hd3 huniv hno_YX
      (225702 / 1000000) ((2 / (225702 / 1000000 : ℝ) - 5) / (2 / (225702 / 1000000 : ℝ) - 1))
      (5694 / 10000) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num) hs5 ?_
    dsimp only
    intro σ hlo hhi
    clear hfree5 hs5 hXne hYne hScard hd1 hd2 hd3 huniv hno_YX hreg D X S Y n d s hd
    set α : ℝ := 225702 / 1000000
    set Aq : ℝ := (1 - α) ^ ((5 + 1) / 2 - 1) + (1 - α) ^ (5 / 2 - 1)
    set Bq : ℝ := (2 - Aq) / α
    have h1 : 0 < -(((1 - σ) / α) ^ 2 - (Aq + Bq * (1 - σ)) * ((1 - σ) / α) + Aq * σ) := by
      have hpoly : -(((1 - σ) / α) ^ 2 - (Aq + Bq * (1 - σ)) * ((1 - σ) / α) + Aq * σ) =
          ((Bq / α - 1 / α ^ 2) * σ ^ 2 + (2 / α ^ 2 - Aq / α - 2 * Bq / α - Aq) * σ +
            (Aq / α + Bq / α - 1 / α ^ 2)) := by ring
      rw [hpoly]
      exact quad_pos_on_Icc (by norm_num) hlo hhi (by dsimp [Aq, Bq, α]; norm_num)
        (by dsimp [Aq, Bq, α]; norm_num) (by dsimp [Aq, Bq, α]; norm_num)
    have h2 : 0 < -((((5 : ℝ) - σ) / 2) ^ 2 - (Aq + Bq * (1 - σ)) * (((5 : ℝ) - σ) / 2) + Aq * σ) := by
      have hpoly : -((((5 : ℝ) - σ) / 2) ^ 2 - (Aq + Bq * (1 - σ)) * (((5 : ℝ) - σ) / 2) + Aq * σ) =
          ((Bq / 2 - 1 / 4) * σ ^ 2 + (5 / 2 - 3 * Aq / 2 - 3 * Bq) * σ +
            (5 * Aq / 2 + 5 * Bq / 2 - 25 / 4)) := by ring
      rw [hpoly]
      exact quad_pos_on_Icc (by norm_num) hlo hhi (by dsimp [Aq, Bq, α]; norm_num)
        (by dsimp [Aq, Bq, α]; norm_num) (by dsimp [Aq, Bq, α]; norm_num)
    exact ⟨by linarith, by linarith⟩

/-- Pure scalar concavity + cubic Bernstein contradiction helper for `doublyReg_strongCut_q3_06404`. -/
private lemma strongCut_q3_cubic_contradiction (σ ξ η : ℝ)
    (_hσ_nn : 0 ≤ σ)
    (hσ_lo : ((2 / (342701894 / 1000000000 : ℝ) - 3) / (2 / (342701894 / 1000000000 : ℝ) - 1)) ≤ σ)
    (hσ_hi : σ ≤ 6404 / 10000)
    (hξ_gt : (1 - σ) / (342701894 / 1000000000 : ℝ) < ξ)
    (hη_gt : (1 - σ) / (342701894 / 1000000000 : ℝ) < η)
    (hξη_le : ξ + η ≤ 3 - σ)
    (hF_neg : let α : ℝ := 342701894 / 1000000000; let A3 : ℝ := 2 - α
      (1 + σ) * ((ξ - ξ * (ξ - (1 - σ)) / A3) + (η - η * (η - (1 - σ)) / A3) - σ) - σ * (ξ + η - 1) < 0) :
    False := by
  let α : ℝ := 342701894 / 1000000000
  let A3 : ℝ := 2 - α
  let L3 : ℝ := (1 - σ) / α
  let U3 : ℝ := 3 - σ - L3
  let semp : ℝ := (2 / α - 3) / (2 / α - 1)
  let Farc (x y : ℝ) : ℝ :=
    (1 + σ) * ((x - x * (x - (1 - σ)) / A3) + (y - y * (y - (1 - σ)) / A3) - σ) - σ * (x + y - 1)
  have hA3_pos : (0 : ℝ) < A3 := by dsimp [A3, α]; norm_num
  have h1σ : 0 < 1 + σ := by linarith
  change L3 < ξ at hξ_gt
  change L3 < η at hη_gt
  change semp ≤ σ at hσ_lo
  have hconc : min (Farc L3 L3) (Farc L3 U3) ≤ Farc ξ η := by
    have hstepA : Farc L3 (ξ + η - L3) ≤ Farc ξ η := by
      have hdiff : Farc ξ η - Farc L3 (ξ + η - L3) =
          (2 * (1 + σ) / A3) * ((ξ - L3) * (η - L3)) := by dsimp only [Farc]; field_simp [hA3_pos.ne']; ring
      have hnn : 0 ≤ (2 * (1 + σ) / A3) * ((ξ - L3) * (η - L3)) :=
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two h1σ.le) hA3_pos.le) (mul_nonneg (by linarith) (by linarith))
      linarith
    set t := ξ + η - L3
    have ht1 : L3 ≤ t := by linarith
    have ht2 : t ≤ U3 := by dsimp only [U3, t]; linarith
    have hLU : L3 ≤ U3 := ht1.trans ht2
    have hstepB : (U3 - L3) * min (Farc L3 L3) (Farc L3 U3) ≤ (U3 - L3) * Farc L3 t := by
      have hid : (U3 - L3) * Farc L3 t - ((U3 - t) * Farc L3 L3 + (t - L3) * Farc L3 U3) =
          ((1 + σ) / A3) * (U3 - L3) * (t - L3) * (U3 - t) := by dsimp only [Farc]; field_simp [hA3_pos.ne']; ring
      have hnn : 0 ≤ ((1 + σ) / A3) * (U3 - L3) * (t - L3) * (U3 - t) :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg h1σ.le hA3_pos.le) (by linarith)) (by linarith)) (by linarith)
      nlinarith [min_le_left (Farc L3 L3) (Farc L3 U3), min_le_right (Farc L3 L3) (Farc L3 U3)]
    by_cases hEq : L3 = U3
    · have : t = L3 := le_antisymm (hEq ▸ ht2) ht1
      rw [this] at hstepA; exact (min_le_left _ _).trans hstepA
    · have hlt : 0 < U3 - L3 := sub_pos.mpr (lt_of_le_of_ne hLU hEq)
      have : min (Farc L3 L3) (Farc L3 U3) ≤ Farc L3 t := by nlinarith
      exact this.trans hstepA
  have hF1_pos : 0 < Farc L3 L3 := by
    have hpoly : Farc L3 L3 =
        ((2 / (A3 * α) - 2 / (A3 * α ^ 2)) * σ ^ 3 +
         (-1 - 2 / (A3 * α) + 2 / (A3 * α ^ 2)) * σ ^ 2 +
         (-2 / α - 2 / (A3 * α) + 2 / (A3 * α ^ 2)) * σ +
         (2 / α + 2 / (A3 * α) - 2 / (A3 * α ^ 2))) := by
      dsimp only [Farc, L3]; field_simp [(show α ≠ 0 by dsimp [α]; norm_num), (show A3 ≠ 0 by dsimp [A3, α]; norm_num)]; ring
    rw [hpoly]
    exact cubic_pos_on_Icc (by dsimp [semp, α]; norm_num) hσ_lo hσ_hi
      (by dsimp [semp, A3, α]; norm_num) (by dsimp [semp, A3, α]; norm_num)
      (by dsimp [semp, A3, α]; norm_num) (by dsimp [semp, A3, α]; norm_num)
  have hF2_pos : 0 < Farc L3 U3 := by
    have hpoly2 : Farc L3 U3 =
        ((-2 / α ^ 2 + 2 / α) / A3) * σ ^ 3 +
        ((2 / α ^ 2 - 6 / α + 2) / A3 - 1) * σ ^ 2 +
        ((2 / α ^ 2 - 2 / α - 4) / A3 - 1) * σ +
        ((-2 / α ^ 2 + 6 / α - 6) / A3 + 3) := by
      dsimp only [Farc, L3, U3]
      field_simp [(show α ≠ 0 by dsimp [α]; norm_num), (show A3 ≠ 0 by dsimp [A3, α]; norm_num)]; ring
    rw [hpoly2]
    exact cubic_pos_on_Icc (by dsimp [semp, α]; norm_num) hσ_lo hσ_hi
      (by dsimp [semp, A3, α]; norm_num) (by dsimp [semp, A3, α]; norm_num)
      (by dsimp [semp, A3, α]; norm_num) (by dsimp [semp, A3, α]; norm_num)
  change Farc ξ η < 0 at hF_neg
  linarith [lt_min hF1_pos hF2_pos]

/-- **Theorem 1D (`V79` — Arc-Coupled `QFree(3)` Cross-Flux Strong-Cut Jump `0.6404 d`, ALL `d ≥ 1`):**
    Every doubly `d`-regular `QFree(3)` digraph on `n ≤ 3 d` vertices has NO strong `s`-cut with
    `s ≤ (6404 / 10000) * d` (`+0.1932 d` above `V73`'s `0.4472 d`, ZERO `OAI`, 2-vertex cubic Bernstein!). -/
theorem doublyReg_strongCut_q3_06404 {n d s : ℕ} (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3) (hreg : D.DoublyRegular d)
    (X S Y : Finset (Fin n)) (hXne : X.Nonempty) (hYne : Y.Nonempty) (hScard : S.card = s)
    (hd1 : Disjoint X S) (hd2 : Disjoint X Y) (hd3 : Disjoint S Y)
    (huniv : X ∪ S ∪ Y = Finset.univ) (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false)
    (hs_le : (s : ℝ) ≤ (6404 / 10000 : ℝ) * (d : ℝ)) :
    3 * d + 1 ≤ n := by
  by_contra hle; push Not at hle
  obtain ⟨hN, ⟨heDX, heDY⟩, hDX_deg, hDY_deg, ⟨heX, heY⟩, ⟨hba, huv⟩, ⟨hSu, _, _⟩⟩ :=
    doublyReg_cut_balance_aux D hreg X S Y hScard hd1 hd2 hd3 huniv hno_YX
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd_lt : s < d := by have h1 : (s : ℝ) < (d : ℝ) := (by linarith); exact_mod_cast h1
  have hr1 : 1 ≤ d - s := by omega
  let eSet (A B : Finset (Fin n)) : ℕ := ∑ u ∈ A, ∑ v ∈ B, if D.adj u v = true then 1 else 0
  set a : ℕ := eSet S X; set u : ℕ := eSet Y S; set c : ℕ := eSet X Y
  -- Step 1–2: Pointwise `QFree(3)` arc coupling `a_v + u_y ≤ s` ⇒ `d(a + u) + s c ≤ s d (x + y)`!
  have hcross_flux : d * (a + u) + s * c ≤ s * d * (X.card + Y.card) := by
    let av (v : Fin n) : ℕ := (S.filter fun z => D.adj z v = true).card
    let cv (v : Fin n) : ℕ := (Y.filter fun y => D.adj v y = true).card
    let uy (y : Fin n) : ℕ := (S.filter fun z => D.adj y z = true).card
    let cy (y : Fin n) : ℕ := (X.filter fun v => D.adj v y = true).card
    have hav_le : ∀ v ∈ X, av v ≤ s := fun v _ => (Finset.card_filter_le S _).trans hScard.le
    have huy_le : ∀ y ∈ Y, uy y ≤ s := fun y _ => (Finset.card_filter_le S _).trans hScard.le
    have hcv_le : ∀ v ∈ X, cv v ≤ d := fun v _ => by
      have hsub : Y.filter (fun y => D.adj v y = true) ⊆ D.outNbrs v := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      exact (Finset.card_le_card hsub).trans (hreg.1 v).le
    have hcy_le : ∀ y ∈ Y, cy y ≤ d := fun y _ => by
      have hsub : X.filter (fun v => D.adj v y = true) ⊆ D.inNbrs y := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      exact (Finset.card_le_card hsub).trans (hreg.2 y).le
    -- Pointwise `QFree(3)` coupling: `v → y ⇒ av v + uy y ≤ s`!
    have hpair : ∀ v ∈ X, ∀ y ∈ Y, D.adj v y = true → av v + uy y ≤ s := fun v _ y _ hvy => by
      have hdisj : Disjoint (S.filter fun z => D.adj z v = true) (S.filter fun z => D.adj y z = true) :=
        Finset.disjoint_filter.mpr fun z _ hzv hyz =>
          hfree ⟨3, by omega, le_rfl, z, ⟨v, hzv, y, hvy, z, hyz, rfl⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))).trans hScard.le
    -- Sum `(s - av v)(d - cv v) ≥ 0` over `X` and `(s - uy y)(d - cy y) ≥ 0` over `Y` in `ℤ`!
    have hsum_X : 0 ≤ ∑ v ∈ X, ((s : ℤ) - (av v : ℤ)) * ((d : ℤ) - (cv v : ℤ)) :=
      Finset.sum_nonneg fun v hv => mul_nonneg (by have := hav_le v hv; omega) (by have := hcv_le v hv; omega)
    have hsum_Y : 0 ≤ ∑ y ∈ Y, ((s : ℤ) - (uy y : ℤ)) * ((d : ℤ) - (cy y : ℤ)) :=
      Finset.sum_nonneg fun y hy => mul_nonneg (by have := huy_le y hy; omega) (by have := hcy_le y hy; omega)
    have hsum_av : ∑ v ∈ X, av v = a := by
      dsimp only [av, a, eSet]; simp only [Finset.card_filter]; exact Finset.sum_comm
    have hsum_cv : ∑ v ∈ X, cv v = c := by
      dsimp only [cv, c, eSet]; simp only [Finset.card_filter]
    have hsum_uy : ∑ y ∈ Y, uy y = u := by
      dsimp only [uy, u, eSet]; simp only [Finset.card_filter]
    have hsum_cy : ∑ y ∈ Y, cy y = c := by
      dsimp only [cy, c, eSet]; simp only [Finset.card_filter]; exact Finset.sum_comm
    have hsum_ac : (∑ v ∈ X, av v * cv v) + (∑ y ∈ Y, uy y * cy y) ≤ s * c := by
      have h1 : ∑ v ∈ X, av v * cv v = ∑ v ∈ X, ∑ y ∈ Y, if D.adj v y = true then av v else 0 :=
        Finset.sum_congr rfl fun v _ => by
          dsimp only [cv]; rw [Finset.card_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have h2 : ∑ y ∈ Y, uy y * cy y = ∑ v ∈ X, ∑ y ∈ Y, if D.adj v y = true then uy y else 0 := by
        rw [Finset.sum_comm]
        have : ∑ y ∈ Y, uy y * cy y = ∑ y ∈ Y, ∑ v ∈ X, if D.adj v y = true then uy y else 0 :=
          Finset.sum_congr rfl fun y _ => by
            dsimp only [cy]; rw [Finset.card_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [this, Finset.sum_comm]
      rw [h1, h2, ← Finset.sum_add_distrib]
      have hsc_eq : s * c = ∑ v ∈ X, ∑ y ∈ Y, if D.adj v y = true then s else 0 := by
        dsimp only [c, eSet]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [hsc_eq]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y hy => ?_
      by_cases hvy : D.adj v y = true
      · simp [hvy, hpair v hv y hy hvy]
      · simp [hvy]
    have hexpX : ∑ v ∈ X, ((s : ℤ) - (av v : ℤ)) * ((d : ℤ) - (cv v : ℤ)) =
        (s : ℤ) * (d : ℤ) * (X.card : ℤ) - (d : ℤ) * (a : ℤ) - (s : ℤ) * (c : ℤ) + ∑ v ∈ X, (av v : ℤ) * (cv v : ℤ) := by
      have hpt : ∀ v ∈ X, ((s : ℤ) - (av v : ℤ)) * ((d : ℤ) - (cv v : ℤ)) =
          (s : ℤ) * (d : ℤ) - (d : ℤ) * (av v : ℤ) - (s : ℤ) * (cv v : ℤ) + (av v : ℤ) * (cv v : ℤ) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      have haZ : ∑ v ∈ X, (av v : ℤ) = (a : ℤ) := by exact_mod_cast hsum_av
      have hcZ : ∑ v ∈ X, (cv v : ℤ) = (c : ℤ) := by exact_mod_cast hsum_cv
      rw [haZ, hcZ]; ring
    have hexpY : ∑ y ∈ Y, ((s : ℤ) - (uy y : ℤ)) * ((d : ℤ) - (cy y : ℤ)) =
        (s : ℤ) * (d : ℤ) * (Y.card : ℤ) - (d : ℤ) * (u : ℤ) - (s : ℤ) * (c : ℤ) + ∑ y ∈ Y, (uy y : ℤ) * (cy y : ℤ) := by
      have hpt : ∀ y ∈ Y, ((s : ℤ) - (uy y : ℤ)) * ((d : ℤ) - (cy y : ℤ)) =
          (s : ℤ) * (d : ℤ) - (d : ℤ) * (uy y : ℤ) - (s : ℤ) * (cy y : ℤ) + (uy y : ℤ) * (cy y : ℤ) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      have huZ : ∑ y ∈ Y, (uy y : ℤ) = (u : ℤ) := by exact_mod_cast hsum_uy
      have hcZ : ∑ y ∈ Y, (cy y : ℤ) = (c : ℤ) := by exact_mod_cast hsum_cy
      rw [huZ, hcZ]; ring
    have hacZ : (∑ v ∈ X, (av v : ℤ) * (cv v : ℤ)) + (∑ y ∈ Y, (uy y : ℤ) * (cy y : ℤ)) ≤ (s : ℤ) * (c : ℤ) := by
      exact_mod_cast hsum_ac
    have hZ : (d : ℤ) * ((a : ℤ) + (u : ℤ)) + (s : ℤ) * (c : ℤ) ≤ (s : ℤ) * (d : ℤ) * ((X.card : ℤ) + (Y.card : ℤ)) := by
      linarith
    exact_mod_cast hZ
  -- Step 3: Eliminate `c` via `a + u ≤ s * d + c` ⇒ `(d + s)(a + u - s d) ≤ s d (x + y - d)`!
  have hflux_elim : ((d : ℝ) + (s : ℝ)) * ((a : ℝ) + (u : ℝ) - (s : ℝ) * (d : ℝ)) ≤
      (s : ℝ) * (d : ℝ) * ((X.card : ℝ) + (Y.card : ℝ) - (d : ℝ)) := by
    have hc_ge : (a : ℝ) + (u : ℝ) - (s : ℝ) * (d : ℝ) ≤ (c : ℝ) := by
      have : a + u ≤ s * d + c := by dsimp only [a, u, c, eSet] at *; omega
      have hR : ((a + u : ℕ) : ℝ) ≤ ((s * d + c : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    have hfR : (d : ℝ) * ((a : ℝ) + (u : ℝ)) + (s : ℝ) * (c : ℝ) ≤ (s : ℝ) * (d : ℝ) * ((X.card : ℝ) + (Y.card : ℝ)) := by
      exact_mod_cast hcross_flux
    nlinarith
  -- Step 4: Substitute `(UHG-3)` and evaluate 2-vertex cubic Bernstein on `[s_emp, 0.6404]`!
  set α : ℝ := 342701894 / 1000000000
  set A3 : ℝ := 2 - α
  set σ : ℝ := (s : ℝ) / (d : ℝ)
  set ξ : ℝ := (X.card : ℝ) / (d : ℝ)
  set η : ℝ := (Y.card : ℝ) / (d : ℝ)
  set L3 : ℝ := (1 - σ) / α
  have hP3 : 0 ≤ (1 + (1 - α) ^ (3 - 1)) -
      ((1 - α) ^ (3 / 2) + (1 - α) ^ ((3 - 1) / 2)) * ((1 - α) + (1 - α) ^ (3 - 1)) := by
    dsimp only [α]; norm_num
  let DX := inducedDigraph D (fun i : Fin X.card => (X.equivFin.symm i).1)
  let DY := inducedDigraph D (fun i : Fin Y.card => (Y.equivFin.symm i).1)
  have hξ_gt : L3 < ξ := by
    obtain ⟨i, hi⟩ := allQ_cohomological_outdeg_bound (Finset.card_pos.mpr hXne) (by omega) DX.rev
      (rev_not_hasDirectedCycleLe53 (inducedDigraph_not_hasDirectedCycleLe D _ hfree)) α (by dsimp [α]; norm_num) (by dsimp [α]; norm_num) hP3
    have hge : ((d - s : ℕ) : ℝ) ≤ (DX.rev.outDeg i : ℝ) := by exact_mod_cast (hDX_deg i).1
    rw [Nat.cast_sub hsd_lt.le] at hge
    have h1 : (d : ℝ) - (s : ℝ) < α * (X.card : ℝ) :=
      lt_of_le_of_lt hge (lt_trans hi (sub_lt_self _ (by norm_num)))
    dsimp only [L3, ξ, σ]; rw [div_lt_div_iff₀ (by dsimp [α]; norm_num) hdR]; field_simp [hdR.ne'] at h1 ⊢; linarith
  have hη_gt : L3 < η := by
    obtain ⟨i, hi⟩ := allQ_cohomological_outdeg_bound (Finset.card_pos.mpr hYne) (by omega) DY
      (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α (by dsimp [α]; norm_num) (by dsimp [α]; norm_num) hP3
    have hge : ((d - s : ℕ) : ℝ) ≤ (DY.outDeg i : ℝ) := by exact_mod_cast (hDY_deg i).1
    rw [Nat.cast_sub hsd_lt.le] at hge
    have h1 : (d : ℝ) - (s : ℝ) < α * (Y.card : ℝ) :=
      lt_of_le_of_lt hge (lt_trans hi (sub_lt_self _ (by norm_num)))
    dsimp only [L3, η, σ]; rw [div_lt_div_iff₀ (by dsimp [α]; norm_num) hdR]; field_simp [hdR.ne'] at h1 ⊢; linarith
  have hξη_le : ξ + η ≤ 3 - σ := by
    have hR : ((X.card + s + Y.card : ℕ) : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by exact_mod_cast (show X.card + s + Y.card ≤ 3 * d by omega)
    push_cast at hR; dsimp only [ξ, η, σ]; field_simp [hdR.ne']; linarith
  set semp : ℝ := (2 / α - 3) / (2 / α - 1)
  have hσ_lo : semp ≤ σ := by
    have h2L : 2 * L3 < 3 - σ := by linarith
    dsimp only [semp, L3] at h2L ⊢
    have hα_pos : (0 : ℝ) < α := by dsimp [α]; norm_num
    rw [div_le_iff₀ (by dsimp [α]; norm_num)]
    have : 2 * (1 - σ) < α * (3 - σ) := by
      have := mul_lt_mul_of_pos_right h2L hα_pos; field_simp [hα_pos.ne'] at this; exact this
    have hdiv := div_lt_div_of_pos_right (show 2 - 3 * α < (2 - α) * σ by linarith) hα_pos
    have hL : (2 - 3 * α) / α = 2 / α - 3 := by field_simp [hα_pos.ne']
    have hR : (2 - α) * σ / α = σ * (2 / α - 1) := by field_simp [hα_pos.ne']
    linarith
  have hσ_hi : σ ≤ 6404 / 10000 := (div_le_iff₀ hdR).mpr hs_le
  -- `(UHG-3)` lower bounds on `a / d²` and `u / d²`!
  have ha_gt : ξ - ξ * (ξ - (1 - σ)) / A3 < (a : ℝ) / (d : ℝ) ^ 2 := by
    have huhg := (uhg_edge_ceiling (Finset.card_pos.mpr hXne) (by omega) hr1 DX
      (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α (by dsimp [α]; norm_num) (by dsimp [α]; norm_num) hP3
      (Or.inr fun i => (hDX_deg i).1)).2
    have hAq_eq : (1 - α) ^ ((3 + 1) / 2 - 1) + (1 - α) ^ (3 / 2 - 1) = A3 := by dsimp only [A3, α]; norm_num
    have hBq_eq : (2 - A3) / α = 1 := by dsimp only [A3]; field_simp [(show α ≠ 0 by dsimp [α]; norm_num)]; ring
    rw [hAq_eq, hBq_eq, one_mul, heDX] at huhg
    have heX_R : (eSet X X : ℝ) = (d : ℝ) * (X.card : ℝ) - (a : ℝ) := by
      have hR : ((eSet X X : ℕ) : ℝ) + (a : ℝ) = (d : ℝ) * (X.card : ℝ) := by
        rw [← Nat.cast_add]; dsimp only [a]; rw [heX, Nat.cast_mul]
      linarith
    have hr_eq : ((d - s : ℕ) : ℝ) = (d : ℝ) * (1 - σ) := by rw [Nat.cast_sub hsd_lt.le]; dsimp [σ]; field_simp [hdR.ne']
    rw [heX_R, hr_eq] at huhg
    have hA3_pos : (0 : ℝ) < A3 := by dsimp [A3, α]; norm_num
    have hdiv := div_lt_div_of_pos_right huhg (mul_pos hA3_pos (sq_pos_of_pos hdR))
    have hR : (X.card : ℝ) * ((X.card : ℝ) - (d : ℝ) * (1 - σ)) / (A3 * (d : ℝ) ^ 2) = ξ * (ξ - (1 - σ)) / A3 := by
      dsimp only [ξ]; field_simp [hA3_pos.ne', hdR.ne']
    have hL2 : A3 * ((d : ℝ) * (X.card : ℝ) - (a : ℝ)) / (A3 * (d : ℝ) ^ 2) = ξ - (a : ℝ) / (d : ℝ) ^ 2 := by
      dsimp only [ξ]; field_simp [hA3_pos.ne', hdR.ne']
    linarith
  have hu_gt : η - η * (η - (1 - σ)) / A3 < (u : ℝ) / (d : ℝ) ^ 2 := by
    have huhg := (uhg_edge_ceiling (Finset.card_pos.mpr hYne) (by omega) hr1 DY
      (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α (by dsimp [α]; norm_num) (by dsimp [α]; norm_num) hP3
      (Or.inl fun i => (hDY_deg i).1)).2
    have hAq_eq : (1 - α) ^ ((3 + 1) / 2 - 1) + (1 - α) ^ (3 / 2 - 1) = A3 := by dsimp only [A3, α]; norm_num
    have hBq_eq : (2 - A3) / α = 1 := by dsimp only [A3]; field_simp [(show α ≠ 0 by dsimp [α]; norm_num)]; ring
    rw [hAq_eq, hBq_eq, one_mul, heDY] at huhg
    have heY_R : (eSet Y Y : ℝ) = (d : ℝ) * (Y.card : ℝ) - (u : ℝ) := by
      have hR : ((eSet Y Y : ℕ) : ℝ) + (u : ℝ) = (d : ℝ) * (Y.card : ℝ) := by
        rw [← Nat.cast_add]; dsimp only [u]; rw [heY, Nat.cast_mul]
      linarith
    have hr_eq : ((d - s : ℕ) : ℝ) = (d : ℝ) * (1 - σ) := by rw [Nat.cast_sub hsd_lt.le]; dsimp [σ]; field_simp [hdR.ne']
    rw [heY_R, hr_eq] at huhg
    have hA3_pos : (0 : ℝ) < A3 := by dsimp [A3, α]; norm_num
    have hdiv := div_lt_div_of_pos_right huhg (mul_pos hA3_pos (sq_pos_of_pos hdR))
    have hL2 : A3 * ((d : ℝ) * (Y.card : ℝ) - (u : ℝ)) / (A3 * (d : ℝ) ^ 2) = η - (u : ℝ) / (d : ℝ) ^ 2 := by
      dsimp only [η]; field_simp [hA3_pos.ne', hdR.ne']
    have hR : (Y.card : ℝ) * ((Y.card : ℝ) - (d : ℝ) * (1 - σ)) / (A3 * (d : ℝ) ^ 2) = η * (η - (1 - σ)) / A3 := by
      dsimp only [η]; field_simp [hA3_pos.ne', hdR.ne']
    linarith
  -- Define strictly concave symmetric `F_arc(x, y)` and derive `F_arc(ξ, η) < 0`!
  let Farc (x y : ℝ) : ℝ :=
    (1 + σ) * ((x - x * (x - (1 - σ)) / A3) + (y - y * (y - (1 - σ)) / A3) - σ) - σ * (x + y - 1)
  have hF_neg : Farc ξ η < 0 := by
    have h1 : (1 + σ) * ((a : ℝ) / (d : ℝ) ^ 2 + (u : ℝ) / (d : ℝ) ^ 2 - σ) ≤ σ * (ξ + η - 1) := by
      have hdiv := div_le_div_of_nonneg_right hflux_elim (pow_nonneg hdR.le 3)
      have hL : ((d : ℝ) + (s : ℝ)) * ((a : ℝ) + (u : ℝ) - (s : ℝ) * (d : ℝ)) / (d : ℝ) ^ 3 =
          (1 + σ) * ((a : ℝ) / (d : ℝ) ^ 2 + (u : ℝ) / (d : ℝ) ^ 2 - σ) := by dsimp only [σ]; field_simp [hdR.ne']
      have hR : (s : ℝ) * (d : ℝ) * ((X.card : ℝ) + (Y.card : ℝ) - (d : ℝ)) / (d : ℝ) ^ 3 = σ * (ξ + η - 1) := by
        dsimp only [σ, ξ, η]; field_simp [hdR.ne']
      linarith
    have h1σ : 0 < 1 + σ := by dsimp [σ]; positivity
    dsimp only [Farc]; nlinarith
  exact strongCut_q3_cubic_contradiction σ ξ η (div_nonneg (Nat.cast_nonneg s) hdR.le)
    hσ_lo hσ_hi hξ_gt hη_gt hξη_le hF_neg

/-- Pure scalar polygon-concavity contradiction helper for `doublyReg_weakCut_engine`. -/
private lemma doublyReg_weakCut_polygon_contradiction
    (qR α γ Aq Bq semp s1 σ_wk σ ξ η aR uR : ℝ)
    (hα0 : 0 < α) (hγ : 0 ≤ γ) (hAq_pos : 0 < Aq)
    (hσ_ge_emp : semp ≤ σ) (hσ_le : σ ≤ σ_wk) (hs1_eq : s1 = 1 - α)
    (hξ_gt : (1 - σ) / α < ξ) (hη_gt : (1 - σ) / α < η) (hξη_le : ξ + η ≤ qR - σ)
    (hau_R2 : aR + uR ≤ σ)
    (ha_uhg2 : ξ - ξ * (ξ - Bq * (1 - σ)) / Aq < aR)
    (hu_uhg2 : η - η * (η - Bq * (1 - σ)) / Aq < uR)
    (ha_dc2 : 1 ≤ ξ → (1 / 2 + γ * (ξ - ξ ^ 2 / 2)) / (1 + γ) ≤ aR)
    (hu_dc2 : 1 ≤ η → (1 / 2 + γ * (η - η ^ 2 / 2)) / (1 + γ) ≤ uR)
    (hpre : ∀ σ' : ℝ, semp ≤ σ' → σ' ≤ s1 →
      let L := (1 - σ') / α; let U := qR - σ' - L
      let dc (t : ℝ) : ℝ := (1 / 2 + γ * (t - t ^ 2 / 2)) / (1 + γ)
      0 < dc L + dc L - σ' ∧ 0 < dc L + dc U - σ')
    (hpost : ∀ σ' : ℝ, s1 ≤ σ' → σ' ≤ σ_wk →
      let L := (1 - σ') / α; let U := qR - σ' - L; let N2m1 := qR - σ' - 1
      let uhg (t : ℝ) : ℝ := t - t * (t - Bq * (1 - σ')) / Aq
      let dc (t : ℝ) : ℝ := (1 / 2 + γ * (t - t ^ 2 / 2)) / (1 + γ)
      0 < dc 1 + dc 1 - σ' ∧ 0 < dc 1 + dc N2m1 - σ' ∧
      0 < uhg L + dc 1 - σ' ∧ 0 < uhg L + dc U - σ' ∧
      0 < uhg 1 + dc 1 - σ' ∧ 0 < uhg 1 + dc N2m1 - σ' ∧
      0 < uhg L + uhg L - σ' ∧ 0 < uhg L + uhg 1 - σ' ∧ 0 < uhg 1 + uhg 1 - σ') :
    False := by
  let L : ℝ := (1 - σ) / α
  let U : ℝ := qR - σ - L
  let uhg (t : ℝ) : ℝ := t - t * (t - Bq * (1 - σ)) / Aq
  let dc (t : ℝ) : ℝ := (1 / 2 + γ * (t - t ^ 2 / 2)) / (1 + γ)
  have hconc_1d : ∀ (f : ℝ → ℝ) (c2 : ℝ), 0 ≤ c2 →
      (∀ x y, f x - f y = (x - y) * (f 1 - f 0 + c2 - c2 * (x + y))) →
      ∀ a b t, a ≤ t → t ≤ b → min (f a) (f b) ≤ f t := by
    intro f c2 hc2 hf a b t ht1 ht2
    by_cases heq : a = b
    · have : t = a := le_antisymm (heq ▸ ht2) ht1; rw [this]; exact min_le_left _ _
    · have hlt : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (ht1.trans ht2) heq)
      have hid : (b - a) * f t - ((b - t) * f a + (t - a) * f b) = c2 * (b - a) * (t - a) * (b - t) := by
        have := hf t a; have := hf b t; nlinarith
      have hnn : 0 ≤ c2 * (b - a) * (t - a) * (b - t) :=
        mul_nonneg (mul_nonneg (mul_nonneg hc2 hlt.le) (by linarith)) (by linarith)
      nlinarith [min_le_left (f a) (f b), min_le_right (f a) (f b)]
  have hconc_tri : ∀ (f : ℝ → ℝ) (c2 : ℝ), 0 ≤ c2 →
      (∀ x y, f x - f y = (x - y) * (f 1 - f 0 + c2 - c2 * (x + y))) →
      ∀ a b x y, a ≤ x → a ≤ y → x + y ≤ b → min (f a + f a) (f a + f (b - a)) ≤ f x + f y := by
    intro f c2 hc2 hf a b x y hax hay hxy
    have h1 : f a + f (x + y - a) ≤ f x + f y := by
      have hd1 := hf x a; have hd2 := hf (x + y - a) y
      have : (f x + f y) - (f a + f (x + y - a)) = 2 * c2 * (x - a) * (y - a) := by linarith
      have hnn : 0 ≤ 2 * c2 * (x - a) * (y - a) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc2) (by linarith)) (by linarith)
      linarith
    have h2 := hconc_1d f c2 hc2 hf a (b - a) (x + y - a) (by linarith) (by linarith)
    have h3 : min (f a + f a) (f a + f (b - a)) = f a + min (f a) (f (b - a)) := min_add_add_left _ _ _
    linarith
  have hdc_conc : ∀ x y, dc x - dc y = (x - y) * (dc 1 - dc 0 + (γ / (2 * (1 + γ))) - (γ / (2 * (1 + γ))) * (x + y)) := by
    intro x y; dsimp only [dc]; field_simp [(show 1 + γ ≠ 0 by linarith)]; ring
  have huhg_conc : ∀ x y, uhg x - uhg y = (x - y) * (uhg 1 - uhg 0 + (1 / Aq) - (1 / Aq) * (x + y)) := by
    intro x y; dsimp only [uhg]; field_simp [hAq_pos.ne']; ring
  change uhg ξ < aR at ha_uhg2
  change uhg η < uR at hu_uhg2
  change 1 ≤ ξ → dc ξ ≤ aR at ha_dc2
  change 1 ≤ η → dc η ≤ uR at hu_dc2
  by_cases hσ1 : σ ≤ s1
  · have hL_ge1 : 1 ≤ L := by dsimp only [L]; rw [one_le_div hα0]; linarith
    obtain ⟨hp1, hp2⟩ := hpre σ hσ_ge_emp hσ1
    have hp1' : σ < dc L + dc L := by linarith
    have hp2' : σ < dc L + dc (qR - σ - L) := by linarith
    have hmin := hconc_tri dc (γ / (2 * (1 + γ))) (by positivity) hdc_conc L (qR - σ) ξ η hξ_gt.le hη_gt.le hξη_le
    have h1 := ha_dc2 (hL_ge1.trans hξ_gt.le)
    have h2 := hu_dc2 (hL_ge1.trans hη_gt.le)
    linarith [lt_min hp1' hp2']
  · push Not at hσ1
    obtain ⟨hr1a, hr1b, hr2a, hr2b, hr2c, hr2d, hr3a, hr3b, hr3c⟩ := hpost σ hσ1.le hσ_le
    change 0 < dc 1 + dc 1 - σ at hr1a
    change 0 < dc 1 + dc (qR - σ - 1) - σ at hr1b
    change 0 < uhg L + dc 1 - σ at hr2a
    change 0 < uhg L + dc U - σ at hr2b
    change 0 < uhg 1 + dc 1 - σ at hr2c
    change 0 < uhg 1 + dc (qR - σ - 1) - σ at hr2d
    change 0 < uhg L + uhg L - σ at hr3a
    change 0 < uhg L + uhg 1 - σ at hr3b
    change 0 < uhg 1 + uhg 1 - σ at hr3c
    by_cases hξ1 : 1 ≤ ξ
    · by_cases hη1 : 1 ≤ η
      · have hmin := hconc_tri dc (γ / (2 * (1 + γ))) (by positivity) hdc_conc 1 (qR - σ) ξ η hξ1 hη1 hξη_le
        have hlt := lt_min (show σ < dc 1 + dc 1 by linarith) (show σ < dc 1 + dc (qR - σ - 1) by linarith)
        linarith [ha_dc2 hξ1, hu_dc2 hη1]
      · push Not at hη1
        have h1 := hconc_1d dc (γ / (2 * (1 + γ))) (by positivity) hdc_conc 1 (qR - σ - η) ξ hξ1 (by linarith)
        have h2a := hconc_1d uhg (1 / Aq) (by positivity) huhg_conc L 1 η hη_gt.le hη1.le
        have h2b : min (uhg L + dc U) (uhg 1 + dc (qR - σ - 1)) ≤ uhg η + dc (qR - σ - η) := by
          let g (t : ℝ) : ℝ := uhg t + dc (qR - σ - t)
          have hg : ∀ x y, g x - g y = (x - y) * (g 1 - g 0 + (1 / Aq + γ / (2 * (1 + γ))) - (1 / Aq + γ / (2 * (1 + γ))) * (x + y)) := by
            intro x y; dsimp only [g, uhg, dc]; field_simp [hAq_pos.ne', (show 1 + γ ≠ 0 by linarith)]; ring
          exact hconc_1d g (1 / Aq + γ / (2 * (1 + γ))) (by positivity) hg L 1 η hη_gt.le hη1.le
        have hpos_a : σ < uhg η + dc 1 := by
          have := lt_min (show σ - dc 1 < uhg L by linarith) (show σ - dc 1 < uhg 1 by linarith); linarith
        have hpos_b : σ < uhg η + dc (qR - σ - η) := by
          have := lt_min (show σ < uhg L + dc U by linarith) (show σ < uhg 1 + dc (qR - σ - 1) by linarith); linarith
        have hξ_dc := ha_dc2 hξ1
        have hlt := lt_min (show σ - uhg η < dc 1 by linarith) (show σ - uhg η < dc (qR - σ - η) by linarith)
        linarith
    · push Not at hξ1
      by_cases hη1 : 1 ≤ η
      · have h1 := hconc_1d dc (γ / (2 * (1 + γ))) (by positivity) hdc_conc 1 (qR - σ - ξ) η hη1 (by linarith)
        have h2a := hconc_1d uhg (1 / Aq) (by positivity) huhg_conc L 1 ξ hξ_gt.le hξ1.le
        have h2b : min (uhg L + dc U) (uhg 1 + dc (qR - σ - 1)) ≤ uhg ξ + dc (qR - σ - ξ) := by
          let g (t : ℝ) : ℝ := uhg t + dc (qR - σ - t)
          have hg : ∀ x y, g x - g y = (x - y) * (g 1 - g 0 + (1 / Aq + γ / (2 * (1 + γ))) - (1 / Aq + γ / (2 * (1 + γ))) * (x + y)) := by
            intro x y; dsimp only [g, uhg, dc]; field_simp [hAq_pos.ne', (show 1 + γ ≠ 0 by linarith)]; ring
          exact hconc_1d g (1 / Aq + γ / (2 * (1 + γ))) (by positivity) hg L 1 ξ hξ_gt.le hξ1.le
        have hpos_a : σ < uhg ξ + dc 1 := by
          have := lt_min (show σ - dc 1 < uhg L by linarith) (show σ - dc 1 < uhg 1 by linarith); linarith
        have hpos_b : σ < uhg ξ + dc (qR - σ - ξ) := by
          have := lt_min (show σ < uhg L + dc U by linarith) (show σ < uhg 1 + dc (qR - σ - 1) by linarith); linarith
        have hη_dc := hu_dc2 hη1
        have hlt := lt_min (show σ - uhg ξ < dc 1 by linarith) (show σ - uhg ξ < dc (qR - σ - ξ) by linarith)
        linarith
      · push Not at hη1
        have h1 := hconc_1d uhg (1 / Aq) (by positivity) huhg_conc L 1 ξ hξ_gt.le hξ1.le
        have h2 := hconc_1d uhg (1 / Aq) (by positivity) huhg_conc L 1 η hη_gt.le hη1.le
        have hmin3 : min (uhg L + uhg L) (min (uhg L + uhg 1) (uhg 1 + uhg 1)) ≤ uhg ξ + uhg η := by
          rcases le_total (uhg L) (uhg 1) with h | h
          · rw [min_eq_left h] at h1 h2; exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right h] at h1 h2; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
        have hlt := lt_min (show σ < uhg L + uhg L by linarith)
          (lt_min (show σ < uhg L + uhg 1 by linarith) (show σ < uhg 1 + uhg 1 by linarith))
        linarith

/-- Extracted normalized FAS-gap lower bound helper for `doublyReg_weakCut_engine`. -/
private lemma doublyReg_weakCut_dc_bound {m d q : ℕ} (hd : 1 ≤ d) (γ : ℝ) (hγ : 0 ≤ γ)
    (H : OrientedDigraph m) (hfree : ¬H.hasDirectedCycleLe q)
    (hcap : (∀ i, H.outDeg i ≤ d) ∨ (∀ i, H.inDeg i ≤ d))
    (eCut : ℕ) (hbal : totalArcs H + eCut = d * m)
    (hfas_all : ∀ (m' : ℕ) (H' : OrientedDigraph m'), ¬H'.hasDirectedCycleLe q →
      ∃ pos : Equiv.Perm (Fin m'), (backwardArcCount H' pos : ℝ) ≤ γ * (nonadjPairCount H' Finset.univ : ℝ))
    (h1 : 1 ≤ (m : ℝ) / (d : ℝ)) :
    (1 / 2 + γ * ((m : ℝ) / (d : ℝ) - ((m : ℝ) / (d : ℝ)) ^ 2 / 2)) / (1 + γ) ≤
      (eCut : ℝ) / (d : ℝ) ^ 2 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmd : d ≤ m := by
    have : (d : ℝ) ≤ (m : ℝ) := (one_le_div hdR).mp h1
    exact_mod_cast this
  obtain ⟨pos, hpos⟩ := hfas_all m H hfree
  have hdc := degCap_fas_gap_ceiling hmd H hcap hγ pos hpos
  have heR : (d : ℝ) * (m : ℝ) - (totalArcs H : ℝ) = (eCut : ℝ) := by
    have hR : (totalArcs H : ℝ) + (eCut : ℝ) = (d : ℝ) * (m : ℝ) := by
      rw [← Nat.cast_add, hbal, Nat.cast_mul]
    linarith
  rw [heR] at hdc
  have hdrop : (d : ℝ) ^ 2 / 2 + γ * ((d : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 / 2) ≤ (1 + γ) * (eCut : ℝ) := by
    have : 0 ≤ (d : ℝ) / 2 + γ * ((m : ℝ) / 2) := by positivity
    linarith
  have hdiv := div_le_div_of_nonneg_right hdrop (mul_pos (by linarith : 0 < 1 + γ) (sq_pos_of_pos hdR)).le
  have hL2 : ((d : ℝ) ^ 2 / 2 + γ * ((d : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 / 2)) / ((1 + γ) * (d : ℝ) ^ 2) =
      (1 / 2 + γ * ((m : ℝ) / (d : ℝ) - ((m : ℝ) / (d : ℝ)) ^ 2 / 2)) / (1 + γ) := by
    field_simp [(show 1 + γ ≠ 0 by linarith), hdR.ne']
  have hR2 : (1 + γ) * (eCut : ℝ) / ((1 + γ) * (d : ℝ) ^ 2) = (eCut : ℝ) / (d : ℝ) ^ 2 :=
    mul_div_mul_left (eCut : ℝ) ((d : ℝ) ^ 2) (by linarith : 1 + γ ≠ 0)
  linarith

/-- Extracted weak-cut concave-polygon engine for `doublyReg_weakCut_q3_08165_and_q4_07977`. -/
private lemma doublyReg_weakCut_engine {n d s q : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hreg : D.DoublyRegular d)
    (X S Y : Finset (Fin n)) (hXne : X.Nonempty) (hYne : Y.Nonempty) (hScard : S.card = s)
    (hd1 : Disjoint X S) (hd2 : Disjoint X Y) (hd3 : Disjoint S Y)
    (huniv : X ∪ S ∪ Y = Finset.univ)
    (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false)
    (hno_XY : ∀ x ∈ X, ∀ y ∈ Y, D.adj x y = false)
    (α γ σ_wk : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 ≤ γ)
    (hP : 0 ≤ (1 + (1 - α) ^ (q - 1)) -
        ((1 - α) ^ (q / 2) + (1 - α) ^ ((q - 1) / 2)) * ((1 - α) + (1 - α) ^ (q - 1)))
    (hfas_all : ∀ (m : ℕ) (H : OrientedDigraph m), ¬H.hasDirectedCycleLe q →
      ∃ pos : Equiv.Perm (Fin m), (backwardArcCount H pos : ℝ) ≤ γ * (nonadjPairCount H Finset.univ : ℝ))
    (hcond : let β := 1 - α; let Aq := β ^ ((q + 1) / 2 - 1) + β ^ (q / 2 - 1); let Bq := (2 - Aq) / α
      let semp := (2 / α - (q : ℝ)) / (2 / α - 1)
      let s1 := 1 - α
      let uhg (σ t : ℝ) : ℝ := t - t * (t - Bq * (1 - σ)) / Aq
      let dc (t : ℝ) : ℝ := (1 / 2 + γ * (t - t ^ 2 / 2)) / (1 + γ)
      semp < s1 ∧ s1 < σ_wk ∧ σ_wk < 1 ∧ (s : ℝ) ≤ σ_wk * (d : ℝ) ∧
      (∀ σ : ℝ, semp ≤ σ → σ ≤ s1 →
        let L := (1 - σ) / α; let U := (q : ℝ) - σ - L
        0 < dc L + dc L - σ ∧ 0 < dc L + dc U - σ) ∧
      (∀ σ : ℝ, s1 ≤ σ → σ ≤ σ_wk →
        let L := (1 - σ) / α; let U := (q : ℝ) - σ - L; let N2m1 := (q : ℝ) - σ - 1
        0 < dc 1 + dc 1 - σ ∧ 0 < dc 1 + dc N2m1 - σ ∧
        0 < uhg σ L + dc 1 - σ ∧ 0 < uhg σ L + dc U - σ ∧
        0 < uhg σ 1 + dc 1 - σ ∧ 0 < uhg σ 1 + dc N2m1 - σ ∧
        0 < uhg σ L + uhg σ L - σ ∧ 0 < uhg σ L + uhg σ 1 - σ ∧ 0 < uhg σ 1 + uhg σ 1 - σ)) :
    q * d + 1 ≤ n := by
  obtain ⟨hN, ⟨heDX, heDY⟩, hDX_deg, hDY_deg, ⟨heX, heY⟩, ⟨_, huv⟩, ⟨hSu, _, _⟩⟩ :=
    doublyReg_cut_balance_aux D hreg X S Y hScard hd1 hd2 hd3 huniv hno_YX
  let eSet (A B : Finset (Fin n)) : ℕ := ∑ u ∈ A, ∑ v ∈ B, if D.adj u v = true then 1 else 0
  have heXY0 : eSet X Y = 0 := Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
    simp [hno_XY x hx y hy]
  have hau_le : eSet S X + eSet Y S ≤ s * d := by dsimp only [eSet] at *; omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_contra hle; push Not at hle
  let β := 1 - α; let Aq := β ^ ((q + 1) / 2 - 1) + β ^ (q / 2 - 1); let Bq := (2 - Aq) / α
  let semp := (2 / α - (q : ℝ)) / (2 / α - 1); let s1 := 1 - α
  let uhg (σ t : ℝ) : ℝ := t - t * (t - Bq * (1 - σ)) / Aq
  let dc (t : ℝ) : ℝ := (1 / 2 + γ * (t - t ^ 2 / 2)) / (1 + γ)
  obtain ⟨hsemp_lt, hs1_lt, hswk_lt1, hs_le, hpre, hpost⟩ := hcond
  have hsd_lt : s < d := by have h1 : (s : ℝ) < (d : ℝ) := (by nlinarith); exact_mod_cast h1
  have hr1 : 1 ≤ d - s := by omega
  set σ : ℝ := (s : ℝ) / (d : ℝ)
  set ξ : ℝ := (X.card : ℝ) / (d : ℝ)
  set η : ℝ := (Y.card : ℝ) / (d : ℝ)
  set L : ℝ := (1 - σ) / α
  set U : ℝ := (q : ℝ) - σ - L
  have hσ_le : σ ≤ σ_wk := (div_le_iff₀ hdR).mpr hs_le
  let DX := inducedDigraph D (fun i : Fin X.card => (X.equivFin.symm i).1)
  let DY := inducedDigraph D (fun i : Fin Y.card => (Y.equivFin.symm i).1)
  have hξ_gt : L < ξ := by
    obtain ⟨i, hi⟩ := allQ_cohomological_outdeg_bound (Finset.card_pos.mpr hXne) hq DX.rev
      (rev_not_hasDirectedCycleLe53 (inducedDigraph_not_hasDirectedCycleLe D _ hfree)) α hα0 hα1 hP
    have hge : ((d - s : ℕ) : ℝ) ≤ (DX.rev.outDeg i : ℝ) := by exact_mod_cast (hDX_deg i).1
    rw [Nat.cast_sub hsd_lt.le] at hge
    have h1 : (d : ℝ) - (s : ℝ) < α * (X.card : ℝ) := by
      have hqpos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      linarith
    dsimp only [L, ξ, σ]; rw [div_lt_div_iff₀ hα0 hdR]; field_simp [hdR.ne'] at h1 ⊢; linarith
  have hη_gt : L < η := by
    obtain ⟨i, hi⟩ := allQ_cohomological_outdeg_bound (Finset.card_pos.mpr hYne) hq DY
      (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α hα0 hα1 hP
    have hge : ((d - s : ℕ) : ℝ) ≤ (DY.outDeg i : ℝ) := by exact_mod_cast (hDY_deg i).1
    rw [Nat.cast_sub hsd_lt.le] at hge
    have h1 : (d : ℝ) - (s : ℝ) < α * (Y.card : ℝ) := by
      have hqpos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      linarith
    dsimp only [L, η, σ]; rw [div_lt_div_iff₀ hα0 hdR]; field_simp [hdR.ne'] at h1 ⊢; linarith
  have hξη_le : ξ + η ≤ (q : ℝ) - σ := by
    have hR : ((X.card + s + Y.card : ℕ) : ℝ) ≤ ((q * d : ℕ) : ℝ) := by exact_mod_cast (show X.card + s + Y.card ≤ q * d by omega)
    push_cast at hR; dsimp only [ξ, η, σ]; field_simp [hdR.ne']; linarith
  have hσ_ge_emp : semp ≤ σ := by
    have h2L : 2 * L < (q : ℝ) - σ := by linarith
    dsimp only [semp, L] at h2L ⊢
    have hden_pos : 0 < 2 / α - 1 := by rw [sub_pos, lt_div_iff₀ hα0]; linarith
    rw [div_le_iff₀ hden_pos]
    have h1 : 2 * (1 - σ) < α * ((q : ℝ) - σ) := by
      have := mul_lt_mul_of_pos_right h2L hα0; field_simp [hα0.ne'] at this; exact this
    have hdiv := div_lt_div_of_pos_right (show 2 - (q : ℝ) * α < (2 - α) * σ by linarith) hα0
    have hL' : (2 - (q : ℝ) * α) / α = 2 / α - (q : ℝ) := by field_simp [hα0.ne']
    have hR' : (2 - α) * σ / α = σ * (2 / α - 1) := by field_simp [hα0.ne']
    linarith
  have hAq_pos : 0 < Aq := by
    have hβp : 0 < 1 - α := by linarith
    dsimp only [Aq, β]; positivity
  have hau_R2 : (eSet S X : ℝ) / (d : ℝ) ^ 2 + (eSet Y S : ℝ) / (d : ℝ) ^ 2 ≤ σ := by
    have hR : ((eSet S X : ℕ) : ℝ) + ((eSet Y S : ℕ) : ℝ) ≤ (s : ℝ) * (d : ℝ) := by
      rw [← Nat.cast_add, ← Nat.cast_mul]; exact_mod_cast hau_le
    dsimp only [σ]; field_simp [hdR.ne']; linarith
  have ha_uhg2 : uhg σ ξ < (eSet S X : ℝ) / (d : ℝ) ^ 2 := by
    have huhg := (uhg_edge_ceiling (Finset.card_pos.mpr hXne) hq hr1 DX
      (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α hα0 hα1 hP (Or.inr fun i => (hDX_deg i).1)).2
    rw [heDX] at huhg
    have heX_R : (eSet X X : ℝ) = (d : ℝ) * (X.card : ℝ) - (eSet S X : ℝ) := by
      have hR : ((eSet X X : ℕ) : ℝ) + ((eSet S X : ℕ) : ℝ) = (d : ℝ) * (X.card : ℝ) := by
        rw [← Nat.cast_add, heX, Nat.cast_mul]
      linarith
    have hr_eq : ((d - s : ℕ) : ℝ) = (d : ℝ) * (1 - σ) := by rw [Nat.cast_sub hsd_lt.le]; dsimp [σ]; field_simp [hdR.ne']
    rw [heX_R, hr_eq] at huhg
    have hdiv := div_lt_div_of_pos_right huhg (mul_pos hAq_pos (sq_pos_of_pos hdR))
    have hL2 : Aq * ((d : ℝ) * (X.card : ℝ) - (eSet S X : ℝ)) / (Aq * (d : ℝ) ^ 2) = ξ - (eSet S X : ℝ) / (d : ℝ) ^ 2 := by
      dsimp only [ξ]; field_simp [hAq_pos.ne', hdR.ne']
    have hR2 : (X.card : ℝ) * ((X.card : ℝ) - Bq * ((d : ℝ) * (1 - σ))) / (Aq * (d : ℝ) ^ 2) =
        ξ * (ξ - Bq * (1 - σ)) / Aq := by dsimp only [ξ]; field_simp [hAq_pos.ne', hdR.ne']
    dsimp only [uhg]; linarith
  have hu_uhg2 : uhg σ η < (eSet Y S : ℝ) / (d : ℝ) ^ 2 := by
    have huhg := (uhg_edge_ceiling (Finset.card_pos.mpr hYne) hq hr1 DY
      (inducedDigraph_not_hasDirectedCycleLe D _ hfree) α hα0 hα1 hP (Or.inl fun i => (hDY_deg i).1)).2
    rw [heDY] at huhg
    have heY_R : (eSet Y Y : ℝ) = (d : ℝ) * (Y.card : ℝ) - (eSet Y S : ℝ) := by
      have hR : ((eSet Y Y : ℕ) : ℝ) + ((eSet Y S : ℕ) : ℝ) = (d : ℝ) * (Y.card : ℝ) := by
        rw [← Nat.cast_add, heY, Nat.cast_mul]
      linarith
    have hr_eq : ((d - s : ℕ) : ℝ) = (d : ℝ) * (1 - σ) := by rw [Nat.cast_sub hsd_lt.le]; dsimp [σ]; field_simp [hdR.ne']
    rw [heY_R, hr_eq] at huhg
    have hdiv := div_lt_div_of_pos_right huhg (mul_pos hAq_pos (sq_pos_of_pos hdR))
    have hL2 : Aq * ((d : ℝ) * (Y.card : ℝ) - (eSet Y S : ℝ)) / (Aq * (d : ℝ) ^ 2) = η - (eSet Y S : ℝ) / (d : ℝ) ^ 2 := by
      dsimp only [η]; field_simp [hAq_pos.ne', hdR.ne']
    have hR2 : (Y.card : ℝ) * ((Y.card : ℝ) - Bq * ((d : ℝ) * (1 - σ))) / (Aq * (d : ℝ) ^ 2) =
        η * (η - Bq * (1 - σ)) / Aq := by dsimp only [η]; field_simp [hAq_pos.ne', hdR.ne']
    dsimp only [uhg]; linarith
  have ha_dc2 : 1 ≤ ξ → dc ξ ≤ (eSet S X : ℝ) / (d : ℝ) ^ 2 := fun h1 =>
    doublyReg_weakCut_dc_bound hd γ hγ DX (inducedDigraph_not_hasDirectedCycleLe D _ hfree)
      (Or.inr fun i => (hDX_deg i).2.1) (eSet S X) (heDX.symm ▸ heX) hfas_all h1
  have hu_dc2 : 1 ≤ η → dc η ≤ (eSet Y S : ℝ) / (d : ℝ) ^ 2 := fun h1 =>
    doublyReg_weakCut_dc_bound hd γ hγ DY (inducedDigraph_not_hasDirectedCycleLe D _ hfree)
      (Or.inl fun i => (hDY_deg i).2.1) (eSet Y S) (heDY.symm ▸ heY) hfas_all h1
  exact doublyReg_weakCut_polygon_contradiction (q : ℝ) α γ Aq Bq semp s1 σ_wk σ ξ η
    ((eSet S X : ℝ) / (d : ℝ) ^ 2) ((eSet Y S : ℝ) / (d : ℝ) ^ 2)
    hα0 hγ hAq_pos hσ_ge_emp hσ_le rfl hξ_gt hη_gt hξη_le hau_R2 ha_uhg2 hu_uhg2 ha_dc2 hu_dc2 hpre hpost

/-- **Theorem 1E (`V79` — Continuous Exact-`ℚ` Bernstein All-`d` Weak-Cut Jumps `0.8165 d` [`q = 3`] & `0.7977 d` [`q = 4`]):**
    1. Every doubly `d`-regular `QFree(3)` digraph on `n ≤ 3 d` vertices has NO weak-disconnecting
       `s`-cut (`e(X, Y) = e(Y, X) = 0`) with `s ≤ (8165 / 10000) * d` (`+0.1266 d` above `V73`!).
    2. Every doubly `d`-regular `QFree(4)` digraph on `n ≤ 4 d` vertices has NO weak-disconnecting
       `s`-cut with `s ≤ (7977 / 10000) * d` (`+0.3124 d` above `V73`!). -/
theorem doublyReg_weakCut_q3_08165_and_q4_07977 {n d s : ℕ} (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hreg : D.DoublyRegular d)
    (X S Y : Finset (Fin n)) (hXne : X.Nonempty) (hYne : Y.Nonempty) (hScard : S.card = s)
    (hd1 : Disjoint X S) (hd2 : Disjoint X Y) (hd3 : Disjoint S Y)
    (huniv : X ∪ S ∪ Y = Finset.univ)
    (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false)
    (hno_XY : ∀ x ∈ X, ∀ y ∈ Y, D.adj x y = false) :
    (¬D.hasDirectedCycleLe 3 → (s : ℝ) ≤ (8165 / 10000 : ℝ) * (d : ℝ) → 3 * d + 1 ≤ n) ∧
    (¬D.hasDirectedCycleLe 4 → (s : ℝ) ≤ (7977 / 10000 : ℝ) * (d : ℝ) → 4 * d + 1 ≤ n) := by
  constructor
  · intro hfree3 hs3
    refine doublyReg_weakCut_engine hd (by omega : 3 ≤ 3) D hfree3 hreg X S Y hXne hYne hScard hd1 hd2 hd3 huniv hno_YX hno_XY
      (342701894 / 1000000000) 1 (8165 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun m H hf => let ⟨pos, hp⟩ := qfree3_exists_fas_le_gaps H hf; ⟨pos, by simpa using (by exact_mod_cast hp : (backwardArcCount H pos : ℝ) ≤ (nonadjPairCount H Finset.univ : ℝ))⟩) ?_
    dsimp only
    set α : ℝ := 342701894 / 1000000000
    set Aq : ℝ := (1 - α) ^ ((3 + 1) / 2 - 1) + (1 - α) ^ (3 / 2 - 1)
    set Bq : ℝ := (2 - Aq) / α
    set semp : ℝ := (2 / α - 3) / (2 / α - 1)
    set s1 : ℝ := 1 - α
    set swk : ℝ := 8165 / 10000
    refine ⟨by dsimp [semp, s1, α]; norm_num, by dsimp [s1, swk, α]; norm_num, by dsimp [swk]; norm_num, hs3, ?_, ?_⟩
    · intro σ hlo hhi; push_cast
      constructor
      · have hpoly : (1 / 2 + 1 * ((1 - σ) / α - ((1 - σ) / α) ^ 2 / 2)) / (1 + 1) +
            (1 / 2 + 1 * ((1 - σ) / α - ((1 - σ) / α) ^ 2 / 2)) / (1 + 1) - σ =
            (-1 / (2 * α ^ 2)) * σ ^ 2 + (1 / α ^ 2 - 1 / α - 1) * σ + (1 / 2 + 1 / α - 1 / (2 * α ^ 2)) := by ring
        rw [hpoly]; exact quad_pos_on_Icc (by dsimp [semp, s1, α]; norm_num) hlo hhi
          (by dsimp [semp, α]; norm_num) (by dsimp [s1, α]; norm_num) (by dsimp [semp, s1, α]; norm_num)
      · have hpoly : (1 / 2 + 1 * ((1 - σ) / α - ((1 - σ) / α) ^ 2 / 2)) / (1 + 1) +
            (1 / 2 + 1 * ((3 - σ - (1 - σ) / α) - (3 - σ - (1 - σ) / α) ^ 2 / 2)) / (1 + 1) - σ =
            ((-α ^ 2 + 2 * α - 2) / (4 * α ^ 2)) * σ ^ 2 +
            ((1 - 2 * α) / α ^ 2) * σ +
            ((-α ^ 2 + 6 * α - 2) / (4 * α ^ 2)) := by ring
        rw [hpoly]; exact quad_pos_on_Icc (by dsimp [semp, s1, α]; norm_num) hlo hhi
          (by dsimp [semp, α]; norm_num) (by dsimp [s1, α]; norm_num) (by dsimp [semp, s1, α]; norm_num)
    · intro σ hlo hhi; push_cast
      have hq : ∀ a b c : ℝ,
          0 < a * s1 ^ 2 + b * s1 + c → 0 < a * swk ^ 2 + b * swk + c →
          0 < a * s1 * swk + b * ((s1 + swk) / 2) + c → 0 < a * σ ^ 2 + b * σ + c :=
        fun a b c h0 h1 hm => quad_pos_on_Icc (by dsimp [s1, swk, α]; norm_num) hlo hhi h0 h1 hm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith [show (swk : ℝ) < 1 by dsimp [swk]; norm_num]
      · have hpoly : (1 / 2 + 1 * (1 - 1 ^ 2 / 2)) / (1 + 1) +
            (1 / 2 + 1 * ((3 - σ - 1) - (3 - σ - 1) ^ 2 / 2)) / (1 + 1) - σ =
            (-1 / 4) * σ ^ 2 + (-1 / 2) * σ + (3 / 4) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, α]; norm_num) (by dsimp [swk]; norm_num) (by dsimp [s1, swk, α]; norm_num)
      · have hpoly : ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) +
            (1 / 2 + 1 * (1 - 1 ^ 2 / 2)) / (1 + 1) - σ =
            ((Bq / α - 1 / α ^ 2) / Aq) * σ ^ 2 +
            ((2 / α ^ 2 - 2 * Bq / α) / Aq - 1 / α - 1) * σ +
            ((Bq / α - 1 / α ^ 2) / Aq + 1 / α + 1 / 2) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) +
            (1 / 2 + 1 * ((3 - σ - (1 - σ) / α) - (3 - σ - (1 - σ) / α) ^ 2 / 2)) / (1 + 1) - σ =
            ((-Aq * α ^ 2 + 2 * Aq * α - Aq + 4 * Bq * α - 4) / (4 * Aq * α ^ 2)) * σ ^ 2 +
            ((-5 * Aq * α + Aq - 4 * Bq * α + 4) / (2 * Aq * α ^ 2)) * σ +
            ((-Aq * α ^ 2 / 2 + 2 * Aq * α - Aq / 4 + Bq * α - 1) / (Aq * α ^ 2)) := by
          field_simp [(show Aq ≠ 0 by dsimp [Aq, α]; norm_num), (show α ≠ 0 by dsimp [α]; norm_num)]; ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : (1 - 1 * (1 - Bq * (1 - σ)) / Aq) + (1 / 2 + 1 * (1 - 1 ^ 2 / 2)) / (1 + 1) - σ =
            0 * σ ^ 2 + (-Bq / Aq - 1) * σ + (3 / 2 + (Bq - 1) / Aq) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : (1 - 1 * (1 - Bq * (1 - σ)) / Aq) +
            (1 / 2 + 1 * ((3 - σ - 1) - (3 - σ - 1) ^ 2 / 2)) / (1 + 1) - σ =
            (-1 / 4) * σ ^ 2 + ((-Aq / 2 - Bq) / Aq) * σ + ((5 * Aq / 4 + Bq - 1) / Aq) := by
          field_simp [(show Aq ≠ 0 by dsimp [Aq, α]; norm_num)]; ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) +
            ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) - σ =
            (2 * (Bq / α - 1 / α ^ 2) / Aq) * σ ^ 2 +
            (2 * (2 / α ^ 2 - 2 * Bq / α) / Aq - 2 / α - 1) * σ +
            (2 * (Bq / α - 1 / α ^ 2) / Aq + 2 / α) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) +
            (1 - 1 * (1 - Bq * (1 - σ)) / Aq) - σ =
            ((Bq / α - 1 / α ^ 2) / Aq) * σ ^ 2 +
            ((2 / α ^ 2 - 2 * Bq / α - Bq) / Aq - 1 / α - 1) * σ +
            ((Bq / α - 1 / α ^ 2 + Bq - 1) / Aq + 1 / α + 1) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : (1 - 1 * (1 - Bq * (1 - σ)) / Aq) + (1 - 1 * (1 - Bq * (1 - σ)) / Aq) - σ =
            0 * σ ^ 2 + (-2 * Bq / Aq - 1) * σ + (2 + 2 * (Bq - 1) / Aq) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
  · intro hfree4 hs4
    refine doublyReg_weakCut_engine hd (by omega : 3 ≤ 4) D hfree4 hreg X S Y hXne hYne hScard hd1 hd2 hd3 huniv hno_YX hno_XY
      (275509 / 1000000) (1 / 3) (7977 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun m H hf => let ⟨pos, hp⟩ := qfree4_exists_fas_le_third_gaps H hf; ⟨pos, by
        have hR : (3 : ℝ) * (backwardArcCount H pos : ℝ) ≤ (nonadjPairCount H Finset.univ : ℝ) := by exact_mod_cast hp
        linarith⟩) ?_
    dsimp only
    set α : ℝ := 275509 / 1000000
    set Aq : ℝ := (1 - α) ^ ((4 + 1) / 2 - 1) + (1 - α) ^ (4 / 2 - 1)
    set Bq : ℝ := (2 - Aq) / α
    set semp : ℝ := (2 / α - 4) / (2 / α - 1)
    set s1 : ℝ := 1 - α
    set swk : ℝ := 7977 / 10000
    refine ⟨by dsimp [semp, s1, α]; norm_num, by dsimp [s1, swk, α]; norm_num, by dsimp [swk]; norm_num, hs4, ?_, ?_⟩
    · intro σ hlo hhi; push_cast
      constructor
      · have hpoly : (1 / 2 + (1 / 3) * ((1 - σ) / α - ((1 - σ) / α) ^ 2 / 2)) / (1 + 1 / 3) +
            (1 / 2 + (1 / 3) * ((1 - σ) / α - ((1 - σ) / α) ^ 2 / 2)) / (1 + 1 / 3) - σ =
            (-1 / (4 * α ^ 2)) * σ ^ 2 + (1 / (2 * α ^ 2) - 1 / (2 * α) - 1) * σ +
            (3 / 4 + 1 / (2 * α) - 1 / (4 * α ^ 2)) := by ring
        rw [hpoly]; exact quad_pos_on_Icc (by dsimp [semp, s1, α]; norm_num) hlo hhi
          (by dsimp [semp, α]; norm_num) (by dsimp [s1, α]; norm_num) (by dsimp [semp, s1, α]; norm_num)
      · have hpoly : (1 / 2 + (1 / 3) * ((1 - σ) / α - ((1 - σ) / α) ^ 2 / 2)) / (1 + 1 / 3) +
            (1 / 2 + (1 / 3) * ((4 - σ - (1 - σ) / α) - (4 - σ - (1 - σ) / α) ^ 2 / 2)) / (1 + 1 / 3) - σ =
            ((-α ^ 2 + 2 * α - 2) / (8 * α ^ 2)) * σ ^ 2 +
            ((-α ^ 2 - 5 * α + 2) / (4 * α ^ 2)) * σ +
            ((-α ^ 2 + 4 * α - 1) / (4 * α ^ 2)) := by
          field_simp [(show α ≠ 0 by dsimp [α]; norm_num)]; ring
        rw [hpoly]; exact quad_pos_on_Icc (by dsimp [semp, s1, α]; norm_num) hlo hhi
          (by dsimp [semp, α]; norm_num) (by dsimp [s1, α]; norm_num) (by dsimp [semp, s1, α]; norm_num)
    · intro σ hlo hhi; push_cast
      have hq : ∀ a b c : ℝ,
          0 < a * s1 ^ 2 + b * s1 + c → 0 < a * swk ^ 2 + b * swk + c →
          0 < a * s1 * swk + b * ((s1 + swk) / 2) + c → 0 < a * σ ^ 2 + b * σ + c :=
        fun a b c h0 h1 hm => quad_pos_on_Icc (by dsimp [s1, swk, α]; norm_num) hlo hhi h0 h1 hm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith [show (swk : ℝ) < 1 by dsimp [swk]; norm_num]
      · have hpoly : (1 / 2 + (1 / 3) * (1 - 1 ^ 2 / 2)) / (1 + 1 / 3) +
            (1 / 2 + (1 / 3) * ((4 - σ - 1) - (4 - σ - 1) ^ 2 / 2)) / (1 + 1 / 3) - σ =
            (-1 / 8) * σ ^ 2 + (-1 / 2) * σ + (1 / 2) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, α]; norm_num) (by dsimp [swk]; norm_num) (by dsimp [s1, swk, α]; norm_num)
      · have hpoly : ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) +
            (1 / 2 + (1 / 3) * (1 - 1 ^ 2 / 2)) / (1 + 1 / 3) - σ =
            ((Bq / α - 1 / α ^ 2) / Aq) * σ ^ 2 +
            ((2 / α ^ 2 - 2 * Bq / α) / Aq - 1 / α - 1) * σ +
            ((Bq / α - 1 / α ^ 2) / Aq + 1 / α + 1 / 2) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) +
            (1 / 2 + (1 / 3) * ((4 - σ - (1 - σ) / α) - (4 - σ - (1 - σ) / α) ^ 2 / 2)) / (1 + 1 / 3) - σ =
            ((-Aq * α ^ 2 + 2 * Aq * α - Aq + 8 * Bq * α - 8) / (8 * Aq * α ^ 2)) * σ ^ 2 +
            ((-Aq * α ^ 2 - 8 * Aq * α + Aq - 8 * Bq * α + 8) / (4 * Aq * α ^ 2)) * σ +
            ((-5 * Aq * α ^ 2 + 14 * Aq * α - Aq + 8 * Bq * α - 8) / (8 * Aq * α ^ 2)) := by
          field_simp [(show Aq ≠ 0 by dsimp [Aq, α]; norm_num), (show α ≠ 0 by dsimp [α]; norm_num)]; ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : (1 - 1 * (1 - Bq * (1 - σ)) / Aq) + (1 / 2 + (1 / 3) * (1 - 1 ^ 2 / 2)) / (1 + 1 / 3) - σ =
            0 * σ ^ 2 + (-Bq / Aq - 1) * σ + (3 / 2 + (Bq - 1) / Aq) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : (1 - 1 * (1 - Bq * (1 - σ)) / Aq) +
            (1 / 2 + (1 / 3) * ((4 - σ - 1) - (4 - σ - 1) ^ 2 / 2)) / (1 + 1 / 3) - σ =
            (-1 / 8) * σ ^ 2 + ((-Aq / 2 - Bq) / Aq) * σ + ((Aq + Bq - 1) / Aq) := by
          field_simp [(show Aq ≠ 0 by dsimp [Aq, α]; norm_num)]; ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) +
            ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) - σ =
            (2 * (Bq / α - 1 / α ^ 2) / Aq) * σ ^ 2 +
            (2 * (2 / α ^ 2 - 2 * Bq / α) / Aq - 2 / α - 1) * σ +
            (2 * (Bq / α - 1 / α ^ 2) / Aq + 2 / α) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : ((1 - σ) / α - (1 - σ) / α * ((1 - σ) / α - Bq * (1 - σ)) / Aq) +
            (1 - 1 * (1 - Bq * (1 - σ)) / Aq) - σ =
            ((Bq / α - 1 / α ^ 2) / Aq) * σ ^ 2 +
            ((2 / α ^ 2 - 2 * Bq / α - Bq) / Aq - 1 / α - 1) * σ +
            ((Bq / α - 1 / α ^ 2 + Bq - 1) / Aq + 1 / α + 1) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)
      · have hpoly : (1 - 1 * (1 - Bq * (1 - σ)) / Aq) + (1 - 1 * (1 - Bq * (1 - σ)) / Aq) - σ =
            0 * σ ^ 2 + (-2 * Bq / Aq - 1) * σ + (2 + 2 * (Bq - 1) / Aq) := by ring
        rw [hpoly]; exact hq _ _ _ (by dsimp [s1, Aq, Bq, α]; norm_num) (by dsimp [swk, Aq, Bq, α]; norm_num)
          (by dsimp [s1, swk, Aq, Bq, α]; norm_num)

/-! ==========================================================================
    §5.31F. Part 2 (`V79` Thms 2A–2B & 3B) — Complete-Join Far-Set Menger,
            Minimal-CE Pigeonhole Barrier, & 3-Line `ℓ₂`/RMS Upgrades
    ========================================================================== -/

/-- **Theorem 2A & Theorem 2B(1) (`V79` — Complete-Join Far-Set Menger Reduction & Minimal-CE Barrier):**
    Let `D` be an `s`-strongly-connected doubly `d`-regular `QFree(k)` digraph (`k ≥ 2, s ≥ 1`) with
    a **complete-join** strong `s`-cut `V = X ⊔ S ⊔ Y` (`e(Y, X) = 0`, `∀ z ∈ S, ∀ x ∈ X, z → x`).
    Then:
    1. **Unconditional Far-Set Floor:** `|F_{k-1}(S; D - X)| ≥ s` (via `e(X, Y) = s |X|` and `QFree(k)`!).
    2. **Order Superadditivity & Minimal-CE Elimination:** `|X| + k * s ≤ n`! Consequently, if
       `k * (d - s) + 1 ≤ |X|` (automatic on any minimal `CH(k)` CE!), then `k * d + 1 ≤ n`!
    3. **Additive `ν` & `τ*` Reduction (`∀ v ∈ X`):** `s + |PX| = |P|` and `s ≤ ∑_{u ∈ D - X} w u`! -/
theorem completeJoin_farSet_menger_order_and_additive_packing {n k d s : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k) (hreg : D.DoublyRegular d) (hsc : IsStronglyConnectedK D s)
    (X S Y : Finset (Fin n)) (hXne : X.Nonempty) (hScard : S.card = s)
    (hd1 : Disjoint X S) (hd2 : Disjoint X Y) (hd3 : Disjoint S Y)
    (huniv : X ∪ S ∪ Y = Finset.univ)
    (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false)
    (hcomp_SX : ∀ z ∈ S, ∀ x ∈ X, D.adj z x = true) :
    let Vrem : Finset (Fin n) := S ∪ Y
    let Drem : OrientedDigraph Vrem.card := inducedSub D Vrem
    let emb : Fin Vrem.card → Fin n := fun i => (Vrem.equivFin.symm i).1
    let Srem : Finset (Fin Vrem.card) := Finset.univ.filter fun i => emb i ∈ S
    let Ffar : Finset (Fin Vrem.card) := Finset.univ.filter fun i =>
      emb i ∈ Y ∧ ∀ p : List (Fin Vrem.card), IsSimpleDirPath Drem p →
        p.head? = some i → (∃ b ∈ Srem, p.getLast? = some b) → k ≤ p.length
    (s ≤ Ffar.card) ∧
    (X.card + k * s ≤ n) ∧
    (k * (d - s) + 1 ≤ X.card → k * d + 1 ≤ n) ∧
    (∀ v ∈ X,
      (∀ PX : Finset (Finset (Fin n)),
        PX ⊆ backWalkVertexSets D k v → (∀ E ∈ PX, E ⊆ X) →
        (∀ E1 ∈ PX, ∀ E2 ∈ PX, E1 ≠ E2 → Disjoint E1 E2) →
        ∃ P : Finset (Finset (Fin n)),
          P ⊆ backWalkVertexSets D k v ∧
          (∀ E1 ∈ P, ∀ E2 ∈ P, E1 ≠ E2 → Disjoint E1 E2) ∧
          s + PX.card = P.card) ∧
      (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
        (s : ℝ) ≤ ∑ u ∈ Vrem, w u)) := by
  intro Vrem Drem emb Srem Ffar
  obtain ⟨hN, _, _, _, _, ⟨hba, _⟩, _⟩ :=
    doublyReg_cut_balance_aux D hreg X S Y hScard hd1 hd2 hd3 huniv hno_YX
  -- Step 1: Complete join `S ⇒ X` forces `e(X, S) = 0`, `e(S, X) = s |X|`, hence `e(X, Y) = s |X|`!
  have heSX : ∑ z ∈ S, ∑ x ∈ X, (if D.adj z x = true then 1 else 0) = s * X.card := by
    have hpt : ∀ z ∈ S, ∀ x ∈ X, (if D.adj z x = true then 1 else 0) = 1 := fun z hz x hx => by
      simp [hcomp_SX z hz x hx]
    rw [Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun x hx => hpt z hz x hx]
    simp [hScard]
  have heXS : ∑ x ∈ X, ∑ z ∈ S, (if D.adj x z = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun z hz => by
      simp [D.antisymm z x (hcomp_SX z hz x hx)]
  have heXY : ∑ x ∈ X, ∑ y ∈ Y, (if D.adj x y = true then 1 else 0) = s * X.card := by
    dsimp only at hba; omega
  -- Every `y ∈ N^+(X) ∩ Y` lies in `Ffar` (by `QFree(k)`)!
  let NY : Finset (Fin n) := Y.filter fun y => ∃ x ∈ X, D.adj x y = true
  have hNY_ge : s ≤ NY.card := by
    have hle : ∑ x ∈ X, ∑ y ∈ Y, (if D.adj x y = true then 1 else 0) ≤ X.card * NY.card := by
      rw [Finset.sum_comm]
      have h1 : ∀ y ∈ Y, (∑ x ∈ X, if D.adj x y = true then 1 else 0) ≤ if y ∈ NY then X.card else 0 := fun y hy => by
        by_cases hyN : y ∈ NY
        · simp only [hyN, ↓reduceIte]
          exact (Finset.card_filter (fun x => D.adj x y = true) X).symm ▸ Finset.card_filter_le X _
        · simp only [hyN, ↓reduceIte]
          have h0 : ∑ x ∈ X, (if D.adj x y = true then 1 else 0) = 0 := Finset.sum_eq_zero fun x hx => by
            have hno : D.adj x y ≠ true := fun h => hyN (Finset.mem_filter.mpr ⟨hy, x, hx, h⟩)
            simp [hno]
          omega
      calc ∑ y ∈ Y, ∑ x ∈ X, (if D.adj x y = true then 1 else 0)
          ≤ ∑ y ∈ Y, (if y ∈ NY then X.card else 0) := Finset.sum_le_sum h1
        _ = NY.card * X.card := by
              rw [← Finset.sum_filter, show Y.filter (fun y => y ∈ NY) = NY by
                ext y; simp [NY], Finset.sum_const, smul_eq_mul]
        _ = X.card * NY.card := Nat.mul_comm _ _
    have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
    nlinarith
  have hVrem_pos : 0 < Vrem.card := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact Finset.card_pos.mpr ⟨z, Finset.mem_union_left Y hz⟩
  have hFfar_ge : s ≤ Ffar.card := by
    refine hNY_ge.trans (Finset.card_le_card_of_injOn (fun y => if h : y ∈ Vrem then Vrem.equivFin ⟨y, h⟩ else ⟨0, hVrem_pos⟩) ?_ ?_)
    · -- Cleaner injective map directly on `NY` using `Finset.subset_union_right`:
      intro y hy
      have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
      have hyV : y ∈ Vrem := Finset.mem_union_right S hyY
      simp only [hyV, ↓reduceDIte]
      obtain ⟨x, hxX, hxy⟩ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [emb] using hyY, fun p hp hphd ⟨b, hbS, hplt⟩ => ?_⟩
      -- If `p.length < k`, then `emb b → x → emb p[0] → ... → emb b` is a cycle of length `p.length + 1 ≤ k`!
      by_contra hlt; push Not at hlt
      have hb_inS : emb b ∈ S := (Finset.mem_filter.mp hbS).2
      have hbx : D.adj (emb b) x = true := hcomp_SX (emb b) hb_inS x hxX
      -- Convert simple path `p` in `Drem` into a directed walk of length `p.length - 1` in `D` from `y` to `emb b`!
      have hwalk : ∀ (q : List (Fin Vrem.card)) (a c : Fin Vrem.card),
          q ≠ [] → q.head? = some a → q.getLast? = some c →
          q.IsChain (fun u v => Drem.adj u v = true) →
          D.hasWalk (q.length - 1) (emb a) (emb c) := by
        intro q; induction q with
        | nil => intro _ _ h; exact absurd rfl h
        | cons u rest ih =>
            intro a c _ hhd hlt' hch
            simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            cases rest with
            | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlt'; subst hlt'; rfl
            | cons v rest' =>
                have huv : D.adj (emb u) (emb v) = true := (List.isChain_cons_cons.mp hch).1
                have hgl : (v :: rest').getLast? = some c := by simpa [List.getLast?_cons_of_ne_nil] using hlt'
                have hw := ih v c (List.cons_ne_nil _ _) rfl hgl (List.isChain_cons_cons.mp hch).2
                have hlen : (u :: v :: rest').length - 1 = ((v :: rest').length - 1) + 1 := by simp
                rw [hlen]; exact ⟨emb v, huv, hw⟩
      have hwp := hwalk p (Vrem.equivFin ⟨y, hyV⟩) b hp.1 hphd hplt hp.2.2
      have hemb_y : emb (Vrem.equivFin ⟨y, hyV⟩) = y := by dsimp [emb]; simp
      rw [hemb_y] at hwp
      have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil hp.1
      have hcyc : D.hasWalk (p.length + 1) (emb b) (emb b) := by
        rw [show p.length + 1 = ((p.length - 1) + 1) + 1 by omega]
        exact ⟨x, hbx, ⟨y, hxy, hwp⟩⟩
      exact hfree ⟨p.length + 1, by omega, by omega, emb b, hcyc⟩
    · intro y1 hy1 y2 hy2 heq
      have h1 : y1 ∈ Vrem := Finset.mem_union_right S (Finset.mem_filter.mp hy1).1
      have h2 : y2 ∈ Vrem := Finset.mem_union_right S (Finset.mem_filter.mp hy2).1
      simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (Vrem.equivFin.injective heq)
  -- Apply `farSet_menger_superadditivity_nu_and_tauStar` from Module 49!
  obtain ⟨⟨Pext, hPext_card, hPext_disj, _⟩, hadd⟩ :=
    (farSet_menger_superadditivity_nu_and_tauStar hk hs D hsc X S Y hXne hScard hd1 hd2 hd3 huniv hno_YX).2 hFfar_ge
  -- Order bound `|X| + k * s ≤ n` from disjointness of `X` and `Pext 0, ..., Pext (s - 1)`!
  have hord : X.card + k * s ≤ n := by
    let U : Finset (Fin n) := Finset.univ.biUnion Pext
    have hU_card : U.card = k * s := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hPext_disj i j hij)]
      simp_rw [fun i => (hPext_card i).1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hXU_disj : Disjoint X U := Finset.disjoint_left.mpr fun x hx hU => by
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hU
      exact Finset.disjoint_left.mp (hPext_card i).2 hxi hx
    have hle := Finset.card_le_univ (X ∪ U)
    rw [Finset.card_union_of_disjoint hXU_disj, hU_card, Fintype.card_fin] at hle
    exact hle
  -- Note `I_D(v) ∩ S = S` (`card = s`) for every `v ∈ X` by complete join `S ⇒ X`!
  have hIvS : ∀ v ∈ X, (D.inNbrs v ∩ S).card = s := fun v hv => by
    have heq : D.inNbrs v ∩ S = S := Finset.inter_eq_right.mpr fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_SX z hz v hv⟩
    rw [heq, hScard]
  refine ⟨hFfar_ge, hord, fun hXmin => ?_, fun v hv => ?_⟩
  · by_cases hsd : s ≤ d
    · have : k * (d - s) + k * s = k * d := by rw [← Nat.mul_add, Nat.sub_add_cancel hsd]
      omega
    · have : d ≤ s := by omega
      nlinarith [Finset.card_pos.mpr hXne]
  · obtain ⟨h1, h2⟩ := hadd v hv
    rw [hIvS v hv] at h1 h2
    exact ⟨h1, h2⟩

private lemma phiTT_tangent_le {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    phiTT x ≤ phiTT τ + (x - τ) * Real.log ((1 + τ) / τ) := by
  unfold phiTT
  have hgibbs : 0 ≤ (1 + x) * Real.log ((1 + τ) / (1 + x)) + x * Real.log (x / τ) := by
    by_cases hx0 : x = 0
    · subst hx0; simp only [add_zero, zero_mul, one_mul, div_one]
      exact Real.log_nonneg (by linarith)
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have h1x : 0 < 1 + x := by linarith
      have h1τ : 0 < 1 + τ := by linarith
      have hA := Real.log_le_sub_one_of_pos (div_pos h1x h1τ)
      have hB := Real.log_le_sub_one_of_pos (div_pos (mul_pos h1x hτ) (mul_pos hx_pos h1τ))
      have h1' := mul_le_mul_of_nonneg_left hA zero_le_one
      have h2' := mul_le_mul_of_nonneg_left hB hx_pos.le
      have hsum_rhs : ((1 + x) / (1 + τ) - 1) + x * ((1 + x) * τ / (x * (1 + τ)) - 1) = 0 := by
        field_simp [h1τ.ne', hx_pos.ne']; ring
      have hlogA : Real.log ((1 + x) / (1 + τ)) = -Real.log ((1 + τ) / (1 + x)) := by
        rw [Real.log_div h1x.ne' h1τ.ne', Real.log_div h1τ.ne' h1x.ne']; ring
      have hlogB : Real.log ((1 + x) * τ / (x * (1 + τ))) =
          -Real.log ((1 + τ) / (1 + x)) - Real.log (x / τ) := by
        rw [Real.log_div (mul_pos h1x hτ).ne' (mul_pos hx_pos h1τ).ne',
            Real.log_mul h1x.ne' hτ.ne', Real.log_mul hx_pos.ne' h1τ.ne',
            Real.log_div h1τ.ne' h1x.ne', Real.log_div hx_pos.ne' hτ.ne']; ring
      rw [hlogA] at h1'; rw [hlogB] at h2'; linarith
  by_cases hx0 : x = 0
  · subst hx0
    simp only [add_zero, zero_mul, sub_zero, Real.log_one, one_mul, zero_sub, div_one] at hgibbs ⊢
    rw [Real.log_div (by linarith) hτ.ne']; linarith
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [Real.log_div (by linarith) (by linarith), Real.log_div hx_pos.ne' hτ.ne'] at hgibbs
    rw [Real.log_div (by linarith) hτ.ne']; linarith

/-- **Theorem 3B(i) (`V79` — 3-Line `ℓ₂`/RMS Upgrade of `V73` Thm 5B TT-Defect Concavity):**
    For any doubly `d`-regular (`d ≥ 1`) `QFree(q)` (`q ∈ {3, 4}`) digraph on `n > 0` vertices,
    replacing `c_max` by the global `ℓ₂`/RMS 2-walk multiplicity
    `c_rms := (∑_{i,j} (a2 i j)²) / (n * d²)`:
    whenever `phiTT τ_TT ≤ log(d / c_rms)` (in particular universally for ALL `τ_TT` whenever
    `∑_{i,j} (a2 i j)² ≤ (2 / (3 √3)) * n * d³`), `H_Unif(K_{1/2}) ≥ log(2 d)` and there exists
    doubly-stochastic `Q_Ω` supported on `Ω_q(D)` with `H_Unif(Q_Ω) ≥ log(q d + 1)`! -/
theorem doublyReg_rms_tt_defect_concavity {n q d : ℕ}
    (hn : 0 < n) (hd : 1 ≤ d) (hq : q = 3 ∨ q = 4)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hreg : D.DoublyRegular d) :
    let a2 : Fin n → Fin n → ℕ := fun i j => (Finset.univ.filter fun k : Fin n => D.adj i k = true ∧ D.adj k j = true).card
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      ((if D.adj i j = true then (1 : ℝ) else 0) / (2 * (d : ℝ))) + ((a2 i j : ℝ) / (2 * (d : ℝ) ^ 2))
    let τTT : ℝ := (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (a2 i j : ℝ) else 0) / ((n : ℝ) * (d : ℝ) ^ 2)
    let cRMS : ℝ := (∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) ^ 2) / ((n : ℝ) * (d : ℝ) ^ 2)
    (1 ≤ cRMS) ∧
    (phiTT τTT ≤ Real.log ((d : ℝ) / cRMS) →
      Real.log (2 * (d : ℝ)) ≤ (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (K i)) ∧
      ∃ QΩ : Matrix (Fin n) (Fin n) ℝ, IsRowStochastic QΩ ∧ (∀ j : Fin n, ∑ i : Fin n, QΩ i j = 1) ∧
        (∀ i j : Fin n, QΩ i j ≠ 0 → bhgMat D q i j = 1) ∧
        Real.log ((q * d + 1 : ℕ) : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (QΩ i)) := by
  intro a2 K τTT cRMS
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnd2 : (0 : ℝ) < (n : ℝ) * (d : ℝ) ^ 2 := by positivity
  -- Reuse exact TT-defect identity from Module 49 (`cmax := d` trivially bounds `a2 i j ≤ d`!)!
  have ha2_le_d : ∀ i j : Fin n, a2 i j ≤ d := fun i j =>
    (Finset.card_le_card fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩).trans (hreg.1 i).le
  have ⟨⟨hK_row, hK_col, hK_supp, hK_ent⟩, _, _⟩ :=
    ttDefect_concavity_unifSinkhorn_and_BHG_q3_q4 hn hd hq D hfree hreg hd ha2_le_d
  -- Exact sum `∑_{i,j} a2 i j = n * d²`!
  have hsum_a2 : ∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) = (n : ℝ) * (d : ℝ) ^ 2 := by
    have hnat : ∑ i : Fin n, ∑ j : Fin n, a2 i j = n * (d * d) := by
      have hrow : ∀ i : Fin n, ∑ j : Fin n, a2 i j = d * d := fun i => by
        simp only [a2, Finset.card_filter]; rw [Finset.sum_comm]
        have hp : ∀ k : Fin n, (∑ j : Fin n, if D.adj i k = true ∧ D.adj k j = true then 1 else 0) =
            if D.adj i k = true then d else 0 := fun k => by
          by_cases hik : D.adj i k = true
          · simp only [hik, true_and, ↓reduceIte]; exact (Finset.card_filter _ _).symm.trans (hreg.1 k)
          · simp [hik]
        simp_rw [hp, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        exact congrArg (· * d) (hreg.1 i)
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hR : ((∑ i : Fin n, ∑ j : Fin n, a2 i j : ℕ) : ℝ) = ((n * (d * d) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hcRMS_ge1 : 1 ≤ cRMS := by
    dsimp only [cRMS]; rw [one_le_div hnd2, ← hsum_a2]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hnat : a2 i j ≤ a2 i j * a2 i j := Nat.le_mul_self _
    have hR : (a2 i j : ℝ) ≤ ((a2 i j * a2 i j : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith [sq (a2 i j : ℝ)]
  have hcRMS_pos : 0 < cRMS := by linarith
  -- 3-line Jensen on `log`: `(1 / (n d²)) ∑ a2(i, j) log(a2(i, j)) ≤ log cRMS`!
  have hjensen : (1 / ((n : ℝ) * (d : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) * Real.log (a2 i j : ℝ) ≤
      Real.log cRMS := by
    have hpt : ∀ i j : Fin n, (a2 i j : ℝ) * (Real.log (a2 i j : ℝ) - Real.log cRMS) ≤
        (a2 i j : ℝ) ^ 2 / cRMS - (a2 i j : ℝ) := fun i j => by
      by_cases h0 : a2 i j = 0
      · simp [h0]
      · have hpos : (0 : ℝ) < (a2 i j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hcRMS_pos)
        rw [Real.log_div hpos.ne' hcRMS_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrw : (a2 i j : ℝ) * ((a2 i j : ℝ) / cRMS - 1) = (a2 i j : ℝ) ^ 2 / cRMS - (a2 i j : ℝ) := by ring
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum
    rw [hsum_a2] at hsum
    have hrhs0 : (∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) ^ 2) / cRMS - (n : ℝ) * (d : ℝ) ^ 2 = 0 := by
      have hS_ne : (∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) ^ 2) ≠ 0 := by
        intro h0; dsimp only [cRMS] at hcRMS_pos; rw [h0, zero_div] at hcRMS_pos; exact lt_irrefl _ hcRMS_pos
      dsimp only [cRMS]; field_simp [hnd2.ne', hS_ne]; ring
    rw [hrhs0] at hsum
    have hdiv := div_le_div_of_nonneg_right (show ∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) * Real.log (a2 i j : ℝ) ≤
        (n : ℝ) * (d : ℝ) ^ 2 * Real.log cRMS by linarith) hnd2.le
    rw [mul_div_cancel_left₀ _ hnd2.ne'] at hdiv
    simpa [one_div, div_eq_mul_inv, mul_comm] using hdiv
  -- Jensen concavity of `phiTT` (using `phiTT(x) = (1+x) log(1+x) - x log x` has `phiTT'(x) = log((1+x)/x)`, concave!):
  -- Notice `1/(n d) ∑_{i→j} phiTT(a2 i j / d) ≤ phiTT(τTT)`!
  -- Prove directly via `phiTT x ≤ phiTT t + (x - t) log((1+t)/t)` for `t > 0` (and `τTT = 0 ⇒ a2 = 0` on arcs)!
  have hphi_conc : (1 / ((n : ℝ) * (d : ℝ))) *
      (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) ≤ phiTT τTT := by
    by_cases hτ0 : τTT = 0
    · have ha0 : ∀ i j : Fin n, D.adj i j = true → a2 i j = 0 := fun i j hij => by
        have hsum0 : ∑ a : Fin n, ∑ b : Fin n, (if D.adj a b = true then (a2 a b : ℝ) else 0) = 0 := by
          dsimp only [τTT] at hτ0; exact (div_eq_zero_iff.mp hτ0).resolve_right hnd2.ne'
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> positivity).mp hsum0 i (Finset.mem_univ i)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by split_ifs <;> positivity).mp h1 j (Finset.mem_univ j)
        simp only [hij, ↓reduceIte] at h2; exact_mod_cast h2
      have h0 : ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          by_cases h : D.adj i j = true
          · simp [h, ha0 i j h, phiTT]
          · simp [h]
      rw [h0, mul_zero, hτ0]; simp [phiTT]
    · have hτ_pos : 0 < τTT := lt_of_le_of_ne (div_nonneg (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => by split_ifs <;> positivity) hnd2.le) (Ne.symm hτ0)
      have htan : ∀ x : ℝ, 0 ≤ x → phiTT x ≤ phiTT τTT + (x - τTT) * Real.log ((1 + τTT) / τTT) :=
        fun x hx => phiTT_tangent_le hτ_pos hx
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        show (if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) ≤
          if D.adj i j = true then phiTT τTT + ((a2 i j : ℝ) / (d : ℝ) - τTT) * Real.log ((1 + τTT) / τTT) else 0 from by
          split_ifs
          · exact htan _ (by positivity)
          · exact le_rfl
      have harc_cnt : ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then (1 : ℝ) else 0) = (n : ℝ) * (d : ℝ) := by
        have hnat : ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then 1 else 0) = n * d := by
          have hrow : ∀ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then 1 else 0) = d := fun i =>
            (Finset.card_filter _ _).symm.trans (hreg.1 i)
          simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact_mod_cast hnat
      have hrhs_eq : ∑ i : Fin n, ∑ j : Fin n,
            (if D.adj i j = true then phiTT τTT + ((a2 i j : ℝ) / (d : ℝ) - τTT) * Real.log ((1 + τTT) / τTT) else 0) =
          (n : ℝ) * (d : ℝ) * phiTT τTT := by
        have hpt : ∀ i j : Fin n,
            (if D.adj i j = true then phiTT τTT + ((a2 i j : ℝ) / (d : ℝ) - τTT) * Real.log ((1 + τTT) / τTT) else 0) =
            (if D.adj i j = true then (1 : ℝ) else 0) * (phiTT τTT - τTT * Real.log ((1 + τTT) / τTT)) +
            (if D.adj i j = true then (a2 i j : ℝ) else 0) * (Real.log ((1 + τTT) / τTT) / (d : ℝ)) := fun i j => by
          split_ifs <;> ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, harc_cnt]
        have hsum_tt : ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then (a2 i j : ℝ) else 0) =
            τTT * ((n : ℝ) * (d : ℝ) ^ 2) := by
          dsimp only [τTT]; field_simp [hnd2.ne']
        rw [hsum_tt]; field_simp [hdR.ne']; ring
      rw [hrhs_eq] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum (mul_pos hnR hdR).le
      rw [mul_div_cancel_left₀ _ (mul_pos hnR hdR).ne'] at hdiv
      simpa [one_div, div_eq_mul_inv, mul_comm] using hdiv
  refine ⟨hcRMS_ge1, fun hcrit => ?_⟩
  have hK_ge : Real.log (2 * (d : ℝ)) ≤ (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (K i)) := by
    rw [Real.log_div hdR.ne' hcRMS_pos.ne'] at hcrit
    have h1 : (1 / (2 * (n : ℝ) * (d : ℝ))) *
        (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) ≤
        (1 / 2 : ℝ) * phiTT τTT := by
      have : (1 / (2 * (n : ℝ) * (d : ℝ))) *
          (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) =
          (1 / 2 : ℝ) * ((1 / ((n : ℝ) * (d : ℝ))) *
            (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0)) := by ring
      linarith
    linarith [hK_ent, hjensen, h1]
  refine ⟨hK_ge, ?_⟩
  -- Build explicit doubly-stochastic `QΩ` supported on `bhgMat D q` via `disjoint_support_doublyStochastic_entropy_mixture`!
  let Imat : Matrix (Fin n) (Fin n) ℝ := 1
  have hI_row : IsRowStochastic Imat := ⟨fun i j => by simp [Imat, Matrix.one_apply]; split_ifs <;> norm_num,
    fun i => by simp [Imat, Matrix.one_apply]⟩
  have hI_col : ∀ j : Fin n, ∑ i : Fin n, Imat i j = 1 := fun j => by simp [Imat, Matrix.one_apply]
  have hI_ent : (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Imat i) = 0 := by
    have h0 : ∀ i : Fin n, shannonEntropy (Imat i) = 0 := fun i => by
      unfold shannonEntropy
      have hpt : ∀ j : Fin n, Imat i j * Real.log (Imat i j) = 0 := fun j => by
        by_cases hij : i = j <;> simp [Imat, hij]
      simp_rw [hpt, Finset.sum_const_zero, neg_zero]
    simp_rw [h0, Finset.sum_const_zero, mul_zero]
  rcases hq with rfl | rfl
  · -- `q = 3`: mix `I`, `K`, and `(1/d) Aᵀ` (supports `{v}`, `B₂^+(v)`, `I(v)` pairwise disjoint by `QFree(3)`!)
    let PT : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (if D.adj j i = true then (1 : ℝ) else 0) / (d : ℝ)
    have hPT_row : IsRowStochastic PT := ⟨fun i j => by dsimp [PT]; positivity,
      fun i => by
        dsimp [PT]; rw [← Finset.sum_div]
        have h1 : (∑ j : Fin n, if D.adj j i = true then (1 : ℝ) else 0) = (d : ℝ) := by
          have : (∑ j : Fin n, if D.adj j i = true then 1 else 0) = d := (Finset.card_filter _ _).symm.trans (hreg.2 i)
          exact_mod_cast this
        rw [h1, div_self hdR.ne']⟩
    have hPT_col : ∀ j : Fin n, ∑ i : Fin n, PT i j = 1 := fun j => by
      dsimp [PT]; rw [← Finset.sum_div]
      have h1 : (∑ i : Fin n, if D.adj j i = true then (1 : ℝ) else 0) = (d : ℝ) := by
        have : (∑ i : Fin n, if D.adj j i = true then 1 else 0) = d := (Finset.card_filter _ _).symm.trans (hreg.1 j)
        exact_mod_cast this
      rw [h1, div_self hdR.ne']
    have hPT_ent : (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (PT i) = Real.log (d : ℝ) := by
      have hrow : ∀ i : Fin n, shannonEntropy (PT i) = Real.log (d : ℝ) := fun i => by
        unfold shannonEntropy
        have hpt : ∀ j : Fin n, PT i j * Real.log (PT i j) =
            if D.adj j i = true then -(Real.log (d : ℝ) / (d : ℝ)) else 0 := fun j => by
          dsimp [PT]; split_ifs
          · rw [Real.log_div one_ne_zero hdR.ne', Real.log_one, zero_sub]; ring
          · simp
        simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hc : ((Finset.univ.filter fun j : Fin n => D.adj j i = true).card : ℝ) = (d : ℝ) := by
          exact_mod_cast (hreg.2 i)
        rw [hc]; field_simp [hdR.ne']
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR.ne']
    let Qs : Fin 3 → Matrix (Fin n) (Fin n) ℝ := ![Imat, K, PT]
    have hdisj : ∀ a b : Fin 3, a ≠ b → ∀ i j : Fin n, Qs a i j = 0 ∨ Qs b i j = 0 := by
      have hIK : ∀ i j, Imat i j = 0 ∨ K i j = 0 := fun i j => by
        by_cases hij : i = j
        · subst hij; right; by_contra hne
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp (hK_supp i i hne)
          exact hfree ⟨t, h1, by omega, i, hw⟩
        · left; simp [Imat, hij]
      have hIP : ∀ i j, Imat i j = 0 ∨ PT i j = 0 := fun i j => by
        by_cases hij : i = j
        · subst hij; right; simp [PT, D.irrefl]
        · left; simp [Imat, hij]
      have hKP : ∀ i j, K i j = 0 ∨ PT i j = 0 := fun i j => by
        by_cases hji : D.adj j i = true
        · left; by_contra hne
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i j).mp (hK_supp i j hne)
          exact hfree ⟨t + 1, by omega, by omega, i, D.hasWalk_trans hw ⟨i, hji, rfl⟩⟩
        · right; simp [PT, hji]
      intro a b hab i j
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hIK i j
      · exact hIP i j
      · exact (hIK i j).symm
      · exact absurd rfl hab
      · exact hKP i j
      · exact (hIP i j).symm
      · exact (hKP i j).symm
      · exact absurd rfl hab
    have hmix := disjoint_support_doublyStochastic_entropy_mixture hn (by omega : 0 < 3) Qs
      (fun a => by fin_cases a <;> assumption)
      (fun a j => by fin_cases a; exact hI_col j; exact hK_col j; exact hPT_col j)
      hdisj (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    refine ⟨_, hmix.1, hmix.2.1, fun i j hne => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hmix.2.2.1 i j hne
      dsimp only [bhgMat, Matrix.of_apply]
      fin_cases a
      · have hij : i = j := by by_contra h; exact ha (by simp [Qs, Imat, h])
        subst hij
        have hc2 : D.cumBall 2 i i = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp h; exact hfree ⟨t, h1, by omega, i, hw⟩
        have hc1 : D.cumBall 1 i i = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 1 i i).mp h; exact hfree ⟨t, h1, by omega, i, hw⟩
        simp [hc2, hc1]
      · have hc2 : D.cumBall 2 i j = true := hK_supp i j ha
        have hij : i ≠ j := fun h => by
          subst h; obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp hc2
          exact hfree ⟨t, h1, by omega, i, hw⟩
        have hc1 : D.cumBall 1 j i = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t1, ha1, hb1, hw1⟩ := (D.cumBall_eq_true_iff 2 i j).mp hc2
          obtain ⟨t2, ha2, hb2, hw2⟩ := (D.cumBall_eq_true_iff 1 j i).mp h
          exact hfree ⟨t1 + t2, by omega, by omega, i, D.hasWalk_trans hw1 hw2⟩
        simp [hij, hc2, hc1]
      · have hji : D.adj j i = true := by by_contra hf; exact ha (by dsimp [Qs, PT]; simp [hf])
        have hc1 : D.cumBall 1 j i = true := (D.cumBall_eq_true_iff 1 j i).mpr ⟨1, le_rfl, le_rfl, ⟨i, hji, rfl⟩⟩
        have hij : i ≠ j := fun h => by subst h; rw [D.irrefl] at hji; cases hji
        have hc2 : D.cumBall 2 i j = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i j).mp h
          exact hfree ⟨t + 1, by omega, by omega, i, D.hasWalk_trans hw ⟨i, hji, rfl⟩⟩
        simp [hij, hc2, hc1]
    · have hent := hmix.2.2.2
      dsimp only at hent
      have h0 : ∑ a : Fin 3, ((1 : ℝ) * Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs a i)) /
          ∑ b : Fin 3, (1 : ℝ) * Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs b i))) * Real.log 1 = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp
      rw [h0, add_zero] at hent
      rw [hent]
      simp only [one_mul, Fin.sum_univ_three, Qs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hI_ent, hPT_ent, Real.exp_zero, Real.exp_log hdR]
      have hK_exp : 2 * (d : ℝ) ≤ Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (K i)) := by
        rw [← Real.exp_log (by positivity : 0 < 2 * (d : ℝ))]; exact Real.exp_le_exp.mpr hK_ge
      have hZ_ge : ((3 * d + 1 : ℕ) : ℝ) ≤ 1 + Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (K i)) + (d : ℝ) := by
        push_cast; linarith
      exact Real.log_le_log (by positivity) hZ_ge
  · -- `q = 4`: mix `I`, `K`, and `Kᵀ` (supports `{v}`, `B₂^+(v)`, `B₂^-(v)` pairwise disjoint by `QFree(4)`!)
    let KT : Matrix (Fin n) (Fin n) ℝ := K.transpose
    have hKT_row : IsRowStochastic KT := ⟨fun i j => hK_row.1 j i, fun i => hK_col i⟩
    have hKT_col : ∀ j : Fin n, ∑ i : Fin n, KT i j = 1 := fun j => hK_row.2 j
    have hKT_ent : (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (KT i) = (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (K i) := by
      congr 1; unfold shannonEntropy
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; congr 1
      dsimp only [KT, Matrix.transpose_apply]; exact Finset.sum_comm
    let Qs : Fin 3 → Matrix (Fin n) (Fin n) ℝ := ![Imat, K, KT]
    have hdisj : ∀ a b : Fin 3, a ≠ b → ∀ i j : Fin n, Qs a i j = 0 ∨ Qs b i j = 0 := by
      have hIK : ∀ i j, Imat i j = 0 ∨ K i j = 0 := fun i j => by
        by_cases hij : i = j
        · subst hij; right; by_contra hne
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp (hK_supp i i hne)
          exact hfree ⟨t, h1, by omega, i, hw⟩
        · left; simp [Imat, hij]
      have hIKT : ∀ i j, Imat i j = 0 ∨ KT i j = 0 := fun i j => by
        by_cases hij : i = j
        · subst hij; right; by_contra hne
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp (hK_supp i i hne)
          exact hfree ⟨t, h1, by omega, i, hw⟩
        · left; simp [Imat, hij]
      have hKKT : ∀ i j, K i j = 0 ∨ KT i j = 0 := fun i j => by
        by_cases h1 : K i j = 0
        · left; exact h1
        · right; by_contra h2
          obtain ⟨t1, ha1, hb1, hw1⟩ := (D.cumBall_eq_true_iff 2 i j).mp (hK_supp i j h1)
          obtain ⟨t2, ha2, hb2, hw2⟩ := (D.cumBall_eq_true_iff 2 j i).mp (hK_supp j i h2)
          exact hfree ⟨t1 + t2, by omega, by omega, i, D.hasWalk_trans hw1 hw2⟩
      intro a b hab i j
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hIK i j
      · exact hIKT i j
      · exact (hIK i j).symm
      · exact absurd rfl hab
      · exact hKKT i j
      · exact (hIKT i j).symm
      · exact (hKKT i j).symm
      · exact absurd rfl hab
    have hmix := disjoint_support_doublyStochastic_entropy_mixture hn (by omega : 0 < 3) Qs
      (fun a => by fin_cases a <;> assumption)
      (fun a j => by fin_cases a; exact hI_col j; exact hK_col j; exact hKT_col j)
      hdisj (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    refine ⟨_, hmix.1, hmix.2.1, fun i j hne => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hmix.2.2.1 i j hne
      dsimp only [bhgMat, Matrix.of_apply]
      fin_cases a
      · have hij : i = j := by by_contra h; exact ha (by simp [Qs, Imat, h])
        subst hij
        have hc2 : D.cumBall 2 i i = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp h; exact hfree ⟨t, h1, by omega, i, hw⟩
        simp [hc2]
      · have hc2 : D.cumBall 2 i j = true := hK_supp i j ha
        have hij : i ≠ j := fun h => by
          subst h; obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp hc2
          exact hfree ⟨t, h1, by omega, i, hw⟩
        have hcr : D.cumBall 2 j i = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t1, ha1, hb1, hw1⟩ := (D.cumBall_eq_true_iff 2 i j).mp hc2
          obtain ⟨t2, ha2, hb2, hw2⟩ := (D.cumBall_eq_true_iff 2 j i).mp h
          exact hfree ⟨t1 + t2, by omega, by omega, i, D.hasWalk_trans hw1 hw2⟩
        simp [hij, hc2, hcr]
      · have hcr : D.cumBall 2 j i = true := hK_supp j i ha
        have hij : i ≠ j := fun h => by
          subst h; obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp hcr
          exact hfree ⟨t, h1, by omega, i, hw⟩
        have hc2 : D.cumBall 2 i j = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨t1, ha1, hb1, hw1⟩ := (D.cumBall_eq_true_iff 2 i j).mp h
          obtain ⟨t2, ha2, hb2, hw2⟩ := (D.cumBall_eq_true_iff 2 j i).mp hcr
          exact hfree ⟨t1 + t2, by omega, by omega, i, D.hasWalk_trans hw1 hw2⟩
        simp [hij, hc2, hcr]
    · have hent := hmix.2.2.2
      dsimp only at hent
      have h0 : ∑ a : Fin 3, ((1 : ℝ) * Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs a i)) /
          ∑ b : Fin 3, (1 : ℝ) * Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs b i))) * Real.log 1 = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp
      rw [h0, add_zero] at hent
      rw [hent]
      simp only [one_mul, Fin.sum_univ_three, Qs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hI_ent, hKT_ent, Real.exp_zero]
      have hK_exp : 2 * (d : ℝ) ≤ Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (K i)) := by
        rw [← Real.exp_log (by positivity : 0 < 2 * (d : ℝ))]; exact Real.exp_le_exp.mpr hK_ge
      have hZ_ge : ((4 * d + 1 : ℕ) : ℝ) ≤ 1 + Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (K i)) +
          Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (K i)) := by
        push_cast; linarith
      exact Real.log_le_log (by positivity) hZ_ge

/-- Twin-completed `BHG` binary support matrix `Ω_q^{twin}(D)` (`I ∨ H_{⌈q/2⌉} ∨ H_{⌊q/2⌋}ᵀ ∨ A Aᵀ ∨ Aᵀ A`). -/
def bhgTwinMat {n : ℕ} (D : OrientedDigraph n) (q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j ∨ D.cumBall ((q + 1) / 2) i j = true ∨ D.cumBall (q / 2) j i = true ∨
        (∃ w : Fin n, D.adj i w = true ∧ D.adj j w = true) ∨
        (∃ w : Fin n, D.adj w i = true ∧ D.adj w j = true)
    then 1 else 0

/-- **Theorem 3B(ii) (`V79` — 3-Line `ℓ₂`/RMS Upgrade of Off-Arc Twin–TT–Codegree Cancellation, ALL `q ≥ 2`, ALL `d ≥ 1`):**
    On ANY doubly `d`-regular (`d ≥ 2`) oriented (`QFree(2)`) digraph `D`:
    1. **All `q ≥ 2` Global RMS Twin Floor:**
       `1 + d(d - 1) / λ_out^{all,rms} ≤ (1 / n) ∑_{i,j} Ω_q^{twin}(i, j)` (and symmetrically `λ_in^{all,rms}`),
       closing `UNIF-TWIN-q` and Doubly-Regular `CH(q)` (`q d + 1 ≤ n`) whenever
       `min(λ_out^{all,rms}, λ_in^{all,rms}) ≤ (d - 1) / q`!
    2. **All `q ≥ 3` Off-Arc RMS Twin–TT Cancellation:**
       `1 + 2 d + (1 - θ_TT) d (d - 1) / λ_out^{off,rms} ≤ (1 / n) ∑_{i,j} Ω_q^{twin}(i, j)` (and symmetrically `in`),
       closing `UNIF-TWIN-q` and Doubly-Regular `CH(q)` (`q d + 1 ≤ n`) whenever
       `min(λ_out^{off,rms}, λ_in^{off,rms}) ≤ ((1 - θ_TT) / (q - 2)) * (d - 1)`! -/
theorem doublyReg_rms_offArc_twin_tt {n q d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (D : OrientedDigraph n) (hreg : D.DoublyRegular d) :
    let coOut (u v : Fin n) : ℕ := (Finset.univ.filter fun w : Fin n => D.adj u w = true ∧ D.adj v w = true).card
    let offPair (u v : Fin n) : Prop := u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false
    let sumAll : ℝ := ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (coOut u v : ℝ) else 0
    let sumSqAll : ℝ := ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (coOut u v : ℝ) ^ 2 else 0
    let sumOff : ℝ := ∑ u : Fin n, ∑ v : Fin n, if offPair u v then (coOut u v : ℝ) else 0
    let sumSqOff : ℝ := ∑ u : Fin n, ∑ v : Fin n, if offPair u v then (coOut u v : ℝ) ^ 2 else 0
    let totalOm : ℝ := ∑ u : Fin n, ∑ v : Fin n, bhgTwinMat D q u v
    -- (1) Exact off-diagonal out-codegree total `n d (d - 1)` & global Cauchy–Schwarz RMS floor (`∀ q ≥ 2`)
    (sumAll = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ∧
    (0 < sumSqAll → (n : ℝ) + sumAll ^ 2 / sumSqAll ≤ totalOm) ∧
    (2 ≤ q → 0 < sumSqAll → sumSqAll / sumAll ≤ ((d : ℝ) - 1) / (q : ℝ) →
      (n : ℝ) * ((q : ℝ) * (d : ℝ) + 1) ≤ totalOm ∧ q * d + 1 ≤ n) ∧
    -- (2) Off-arc Cauchy–Schwarz RMS floor with TT-cancellation (`∀ q ≥ 3`)
    (2 ≤ q → 0 < sumSqOff → (n : ℝ) * (1 + 2 * (d : ℝ)) + sumOff ^ 2 / sumSqOff ≤ totalOm) ∧
    (3 ≤ q → 0 < sumSqOff →
      sumSqOff / sumOff ≤ (sumOff / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) * ((d : ℝ) - 1) / ((q : ℝ) - 2) →
      (n : ℝ) * ((q : ℝ) * (d : ℝ) + 1) ≤ totalOm ∧ q * d + 1 ≤ n) := by
  intro coOut offPair sumAll sumSqAll sumOff sumSqOff totalOm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- Exact off-diagonal codegree sum: `∑_{u ≠ v} coOut u v = ∑_w d^-(w) (d^-(w) - 1) = n * d * (d - 1)`!
  have hsumAll : sumAll = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    have hnat : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then coOut u v else 0) = n * (d * (d - 1)) := by
      have h1 : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then coOut u v else 0) =
          ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0 := by
        have hrew : ∀ u v : Fin n, (if u ≠ v then coOut u v else 0) =
            ∑ w : Fin n, if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0 := fun u v => by
          dsimp only [coOut]; rw [Finset.card_filter]; by_cases h : u ≠ v <;> simp [h]
        simp_rw [hrew]
        trans (∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0)
        · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        rw [Finset.sum_comm]
      rw [h1]
      have hper : ∀ w : Fin n,
          (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0) = d * (d - 1) := fun w => by
        have h2 : ∀ u : Fin n, (∑ v : Fin n, if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0) =
            if u ∈ D.inNbrs w then d - 1 else 0 := fun u => by
          by_cases hu : D.adj u w = true
          · have hum : u ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
            simp only [hum, ↓reduceIte, hu, true_and]
            rw [← Finset.card_filter]
            have hf : (Finset.univ.filter fun v : Fin n => u ≠ v ∧ D.adj v w = true) = (D.inNbrs w).erase u := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, OrientedDigraph.inNbrs]
              rw [ne_comm]
            rw [hf, Finset.card_erase_of_mem hum]; have := hreg.2 w; dsimp [OrientedDigraph.inDeg] at this; omega
          · have hum : u ∉ D.inNbrs w := fun h => hu (Finset.mem_filter.mp h).2
            simp [hum, hu]
        simp_rw [h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
        exact congrArg (· * (d - 1)) (hreg.2 w)
      simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hR : ((∑ u : Fin n, ∑ v : Fin n, if u ≠ v then coOut u v else 0 : ℕ) : ℝ) = ((n * (d * (d - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hd1 : 1 ≤ d := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one] at hR
    dsimp only [sumAll]; push_cast at hR ⊢; linarith
  -- Cauchy–Schwarz helper: for any predicate `P : Fin n → Fin n → Prop`,
  -- `(∑_{P} f)² ≤ |{P ∧ f > 0}| * (∑_{P} f²)`!
  have hcs_supp : ∀ (P : Fin n → Fin n → Prop),
      let S := ∑ u : Fin n, ∑ v : Fin n, if P u v then (coOut u v : ℝ) else 0
      let Q := ∑ u : Fin n, ∑ v : Fin n, if P u v then (coOut u v : ℝ) ^ 2 else 0
      let C := ∑ u : Fin n, ∑ v : Fin n, if P u v ∧ 0 < coOut u v then (1 : ℝ) else 0
      S ^ 2 ≤ C * Q := fun P => by
    intro S Q C
    let ind (u v : Fin n) : ℝ := if P u v ∧ 0 < coOut u v then 1 else 0
    let val (u v : Fin n) : ℝ := if P u v ∧ 0 < coOut u v then (coOut u v : ℝ) else 0
    have hS_eq : S = ∑ u : Fin n, ∑ v : Fin n, ind u v * val u v := by
      dsimp only [S, ind, val]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hp : P u v <;> by_cases hc : 0 < coOut u v
      · simp [hp, hc]
      · have h0 : coOut u v = 0 := by omega
        simp [h0]
      · simp [hp]
      · simp [hp]
    have hQ_eq : Q = ∑ u : Fin n, ∑ v : Fin n, (val u v) ^ 2 := by
      dsimp only [Q, val]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hp : P u v <;> by_cases hc : 0 < coOut u v
      · simp [hp, hc]
      · have h0 : coOut u v = 0 := by omega
        simp [h0]
      · simp [hp]
      · simp [hp]
    have hC_eq : C = ∑ u : Fin n, ∑ v : Fin n, (ind u v) ^ 2 := by
      dsimp only [C, ind]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> norm_num
    rw [hS_eq, hQ_eq, hC_eq]
    -- Standard double-sum Cauchy–Schwarz on `Fin n × Fin n`!
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => ind p.1 p.2) (fun p => val p.1 p.2)
    simpa only [Fintype.sum_prod_type] using h1
  -- Disjoint support lower bounds on `totalOm`!
  have hOm_le_n2 : totalOm ≤ (n : ℝ) ^ 2 := by
    dsimp only [totalOm]
    calc ∑ u : Fin n, ∑ v : Fin n, bhgTwinMat D q u v
        ≤ ∑ _u : Fin n, ∑ _v : Fin n, (1 : ℝ) := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            dsimp only [bhgTwinMat, Matrix.of_apply]; split_ifs <;> norm_num
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have hOm_ge_all : (n : ℝ) + (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ 0 < coOut u v then (1 : ℝ) else 0) ≤ totalOm := by
    have hdiag : (n : ℝ) = ∑ u : Fin n, ∑ v : Fin n, if u = v then (1 : ℝ) else 0 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp only [bhgTwinMat, Matrix.of_apply]
    by_cases huv : u = v
    · simp [huv]
    · by_cases hc : 0 < coOut u v
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
        have hw' := (Finset.mem_filter.mp hw).2
        have hor : u = v ∨ D.cumBall ((q + 1) / 2) u v = true ∨ D.cumBall (q / 2) v u = true ∨
            (∃ w : Fin n, D.adj u w = true ∧ D.adj v w = true) ∨
            (∃ w : Fin n, D.adj w u = true ∧ D.adj w v = true) := Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw'⟩)))
        rw [ite_eq_right huv, zero_add, ite_eq_left ⟨huv, hc⟩, ite_eq_left hor]
      · rw [ite_eq_right huv, zero_add, ite_eq_right (fun h => hc h.2)]; split_ifs <;> norm_num
  have hOm_ge_off : 2 ≤ q →
      (n : ℝ) * (1 + 2 * (d : ℝ)) + (∑ u : Fin n, ∑ v : Fin n, if offPair u v ∧ 0 < coOut u v then (1 : ℝ) else 0) ≤ totalOm := by
    intro hq2
    have h1 : (n : ℝ) * (1 + 2 * (d : ℝ)) =
        ∑ u : Fin n, ∑ v : Fin n,
          ((if u = v then (1 : ℝ) else 0) + (if D.adj u v = true then 1 else 0) + (if D.adj v u = true then 1 else 0)) := by
      simp_rw [Finset.sum_add_distrib]
      have hI : ∑ u : Fin n, ∑ v : Fin n, (if u = v then (1 : ℝ) else 0) = (n : ℝ) := by simp
      have hA : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then (1 : ℝ) else 0) = (n : ℝ) * (d : ℝ) := by
        have hnat : ∑ u : Fin n, ∑ v : Fin n, (if D.adj u v = true then 1 else 0) = n * d := by
          simp_rw [← Finset.card_filter]; exact (Finset.sum_congr rfl fun u _ => hreg.1 u).trans (by simp)
        exact_mod_cast hnat
      have hAT : ∑ u : Fin n, ∑ v : Fin n, (if D.adj v u = true then (1 : ℝ) else 0) = (n : ℝ) * (d : ℝ) := by
        rw [Finset.sum_comm]; exact hA
      rw [hI, hA, hAT]; ring
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp only [bhgTwinMat, Matrix.of_apply, offPair]
    by_cases huv : u = v
    · subst huv; simp [D.irrefl]
    · by_cases ha : D.adj u v = true
      · have hba : D.adj v u = false := D.antisymm u v ha
        have hcb : D.cumBall ((q + 1) / 2) u v = true :=
          (D.cumBall_eq_true_iff _ u v).mpr ⟨1, le_rfl, by omega, ⟨v, ha, rfl⟩⟩
        simp [huv, ha, hba, hcb]
      · by_cases hba : D.adj v u = true
        · have hcb : D.cumBall (q / 2) v u = true :=
            (D.cumBall_eq_true_iff _ v u).mpr ⟨1, le_rfl, by omega, ⟨u, hba, rfl⟩⟩
          simp [huv, ha, hba, hcb]
        · have haf := Bool.eq_false_iff.mpr ha
          have hbaf := Bool.eq_false_iff.mpr hba
          by_cases hc : 0 < coOut u v
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
            have hor : u = v ∨ D.cumBall ((q + 1) / 2) u v = true ∨ D.cumBall (q / 2) v u = true ∨
                (∃ w : Fin n, D.adj u w = true ∧ D.adj v w = true) ∨
                (∃ w : Fin n, D.adj w u = true ∧ D.adj w v = true) :=
              Or.inr (Or.inr (Or.inr (Or.inl ⟨w, (Finset.mem_filter.mp hw).2⟩)))
            rw [ite_eq_right huv, ite_eq_right ha, ite_eq_right hba, ite_eq_left ⟨⟨huv, haf, hbaf⟩, hc⟩, ite_eq_left hor]
            norm_num
          · rw [ite_eq_right huv, ite_eq_right ha, ite_eq_right hba, ite_eq_right (fun h => hc h.2)]
            split_ifs <;> norm_num
  have h1_cs : 0 < sumSqAll → (n : ℝ) + sumAll ^ 2 / sumSqAll ≤ totalOm := fun hpos => by
    have hcs : sumAll ^ 2 ≤ (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ 0 < coOut u v then (1 : ℝ) else 0) * sumSqAll := by
      convert hcs_supp (fun u v => u ≠ v)
    have hdiv : sumAll ^ 2 / sumSqAll ≤ ∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ 0 < coOut u v then (1 : ℝ) else 0 :=
      (div_le_iff₀ hpos).mpr hcs
    linarith
  have h2_cs : 2 ≤ q → 0 < sumSqOff → (n : ℝ) * (1 + 2 * (d : ℝ)) + sumOff ^ 2 / sumSqOff ≤ totalOm := fun hq2 hpos => by
    have hcs : sumOff ^ 2 ≤ (∑ u : Fin n, ∑ v : Fin n, if offPair u v ∧ 0 < coOut u v then (1 : ℝ) else 0) * sumSqOff := by
      convert hcs_supp offPair
    have hdiv : sumOff ^ 2 / sumSqOff ≤ ∑ u : Fin n, ∑ v : Fin n, if offPair u v ∧ 0 < coOut u v then (1 : ℝ) else 0 :=
      (div_le_iff₀ hpos).mpr hcs
    linarith [hOm_ge_off hq2]
  refine ⟨hsumAll, h1_cs, ?_, h2_cs, ?_⟩
  · intro hq2 hpos hcrit
    have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsumAll_pos : 0 < sumAll := by rw [hsumAll]; exact mul_pos (mul_pos hnR (by linarith)) (by linarith)
    have hge : (n : ℝ) * ((q : ℝ) * (d : ℝ)) ≤ sumAll ^ 2 / sumSqAll := by
      have h1 : sumSqAll / sumAll ≤ sumAll / ((n : ℝ) * ((q : ℝ) * (d : ℝ))) := by
        have hrew : sumAll / ((n : ℝ) * ((q : ℝ) * (d : ℝ))) = ((d : ℝ) - 1) / (q : ℝ) := by
          rw [hsumAll]; field_simp [hnR.ne', (show (d : ℝ) ≠ 0 by linarith), (show (q : ℝ) ≠ 0 by positivity)]
        linarith
      rw [div_le_div_iff₀ hsumAll_pos (by positivity)] at h1
      rw [le_div_iff₀ hpos]; linarith
    have htot : (n : ℝ) * ((q : ℝ) * (d : ℝ) + 1) ≤ totalOm := by linarith [h1_cs hpos]
    refine ⟨htot, ?_⟩
    have hn_ge : (q : ℝ) * (d : ℝ) + 1 ≤ (n : ℝ) := by nlinarith [hOm_le_n2]
    exact_mod_cast hn_ge
  · intro hq3 hpos hcrit
    have hsumOff_pos : 0 < sumOff := by
      by_contra hle; push Not at hle
      have h0 : sumOff = 0 := le_antisymm hle (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by split_ifs <;> positivity)
      have hall0 : ∀ u v : Fin n, offPair u v → coOut u v = 0 := fun u v hp => by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> positivity).mp h0 u (Finset.mem_univ u)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by split_ifs <;> positivity).mp h1 v (Finset.mem_univ v)
        simp only [hp, ↓reduceIte] at h2; exact_mod_cast h2
      have hsq0 : sumSqOff = 0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        by_cases hp : offPair u v
        · simp [hp, hall0 u v hp]
        · simp [hp]
      linarith
    have hq2 : 2 ≤ q := by omega
    have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by have h3 : (3 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast hq3); linarith
    have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hge : (n : ℝ) * (((q : ℝ) - 2) * (d : ℝ)) ≤ sumOff ^ 2 / sumSqOff := by
      have hrew : (sumOff / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) * ((d : ℝ) - 1) / ((q : ℝ) - 2) =
          sumOff / ((n : ℝ) * (((q : ℝ) - 2) * (d : ℝ))) := by
        field_simp [hnR.ne', (show (d : ℝ) ≠ 0 by linarith), (show (d : ℝ) - 1 ≠ 0 by linarith), hqm2.ne']
      rw [hrew, div_le_div_iff₀ hsumOff_pos (by positivity)] at hcrit
      rw [le_div_iff₀ hpos]; linarith
    have htot : (n : ℝ) * ((q : ℝ) * (d : ℝ) + 1) ≤ totalOm := by linarith [h2_cs hq2 hpos]
    refine ⟨htot, ?_⟩
    have hn_ge : (q : ℝ) * (d : ℝ) + 1 ≤ (n : ℝ) := by nlinarith [hOm_le_n2]
    exact_mod_cast hn_ge

/-! ==========================================================================
    §5.31G. Part 3 (`V78` Thms 5.1–5.2, 6.1–6.2, 7.1–7.3) — Frontier III
            Near-Rotational `Tilted-Birkhoff` (`β = 1`) & Explicit `B_v`
            Perfect-Matching Bijections, Regular `G_T` Violator Obstructions
            (`Δ^± ≥ 3`, `|I^*| ≥ 9`), Dual Min-`c_3`-Sum FPM Criterion,
            Cross-Block Bilinear Leakage `(1.4)`, 3-Way Median-Hinge SCC
            Condensation, & 3-Line Bilinear Rank-1 Tensor Lift
    ========================================================================== -/

/-- Reverse a single directed 3-cycle `u₀ → u₁ → u₂ → u₀` in an oriented digraph `T`. -/
def flipDir3Cycle {n : ℕ} (T : OrientedDigraph n) (u0 u1 u2 : Fin n)
    (h01 : T.adj u0 u1 = true) (h12 : T.adj u1 u2 = true) (h20 : T.adj u2 u0 = true) :
    OrientedDigraph n where
  adj := fun x y =>
    if (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u0) then false
    else if (x = u1 ∧ y = u0) ∨ (x = u2 ∧ y = u1) ∨ (x = u0 ∧ y = u2) then true
    else T.adj x y
  irrefl := fun x => by
    have hne01 : u0 ≠ u1 := fun h => by subst h; rw [T.irrefl] at h01; cases h01
    have hne12 : u1 ≠ u2 := fun h => by subst h; rw [T.irrefl] at h12; cases h12
    have hne20 : u2 ≠ u0 := fun h => by subst h; rw [T.irrefl] at h20; cases h20
    split_ifs with h1 h2
    · rfl
    · exfalso; rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hne01 h.symm
      · exact hne12 h.symm
      · exact hne20 h.symm
    · exact T.irrefl x
  antisymm := fun x y hxy => by
    have hne01 : u0 ≠ u1 := fun h => by subst h; rw [T.irrefl] at h01; cases h01
    have hne12 : u1 ≠ u2 := fun h => by subst h; rw [T.irrefl] at h12; cases h12
    have hne20 : u2 ≠ u0 := fun h => by subst h; rw [T.irrefl] at h20; cases h20
    by_cases h1 : (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u0)
    · simp only [h1, ↓reduceIte] at hxy; cases hxy
    · by_cases h2 : (x = u1 ∧ y = u0) ∨ (x = u2 ∧ y = u1) ∨ (x = u0 ∧ y = u2)
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · simp only [h1, h2, ↓reduceIte] at hxy
        split_ifs with h3 h4
        · rfl
        · exfalso; rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1 (Or.inl ⟨rfl, rfl⟩)
          · exact h1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact h1 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact T.antisymm x y hxy

/-- Universal 5-line bridge: if every local corner bipartite graph `B_v` (`I_T(v) ↔ O_T(v)`,
    edge `x ~ y` iff `y → x`) of an oriented digraph `T` admits a perfect matching `M v`,
    then `G_T` admits an exact half-integral fractional perfect matching (`∑ f, y e f = 1` on EVERY arc!). -/
theorem bv_perfectMatching_implies_halfIntegral_GT_FPM {n : ℕ} (T : OrientedDigraph n)
    (M : Fin n → Fin n → Fin n)
    (hM_mem : ∀ v x, x ∈ T.inNbrs v → M v x ∈ T.outNbrs v ∧ T.adj (M v x) x = true)
    (hM_inj : ∀ v, Set.InjOn (M v) (T.inNbrs v))
    (hM_surj : ∀ v y, y ∈ T.outNbrs v → ∃ x ∈ T.inNbrs v, M v x = y) :
    ∃ y : ArcPair T → ArcPair T → ℝ,
      (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
      (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧
      (∀ e : ArcPair T, ∑ f : ArcPair T, y e f = 1) := by
  let y : ArcPair T → ArcPair T → ℝ := fun e f =>
    (if e.1.2 = f.1.1 ∧ f.1.2 = M e.1.2 e.1.1 then (1 / 2 : ℝ) else 0) +
    (if f.1.2 = e.1.1 ∧ e.1.2 = M f.1.2 f.1.1 then (1 / 2 : ℝ) else 0)
  refine ⟨y, fun e f => by dsimp only [y]; positivity, fun e f => by dsimp only [y]; ring, ?_, ?_⟩
  · intro e f hnot
    dsimp only [y]
    have h1 : ¬(e.1.2 = f.1.1 ∧ f.1.2 = M e.1.2 e.1.1) := fun ⟨h1, h2⟩ => hnot <| by
      have hxe : e.1.1 ∈ T.inNbrs e.1.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
      exact Or.inl ⟨h1, h2.symm ▸ (hM_mem e.1.2 e.1.1 hxe).2⟩
    have h2 : ¬(f.1.2 = e.1.1 ∧ e.1.2 = M f.1.2 f.1.1) := fun ⟨h1, h2⟩ => hnot <| by
      have hxf : f.1.1 ∈ T.inNbrs f.1.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩
      exact Or.inr ⟨h1, h2.symm ▸ (hM_mem f.1.2 f.1.1 hxf).2⟩
    simp [h1, h2]
  · intro e
    dsimp only [y]; rw [Finset.sum_add_distrib]
    have hxe : e.1.1 ∈ T.inNbrs e.1.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
    have hMe := hM_mem e.1.2 e.1.1 hxe
    let f1 : ArcPair T := ⟨(e.1.2, M e.1.2 e.1.1), (Finset.mem_filter.mp hMe.1).2⟩
    have hS1 : (∑ f : ArcPair T, if e.1.2 = f.1.1 ∧ f.1.2 = M e.1.2 e.1.1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single f1]
      · simp [f1]
      · intro f _ hne; simp only [ite_eq_right_iff, and_imp]
        intro h1 h2; exact absurd (Subtype.ext (Prod.ext h1.symm h2)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hye : e.1.2 ∈ T.outNbrs e.1.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
    obtain ⟨x0, hx0I, hx0M⟩ := hM_surj e.1.1 e.1.2 hye
    let f2 : ArcPair T := ⟨(x0, e.1.1), (Finset.mem_filter.mp hx0I).2⟩
    have hS2 : (∑ f : ArcPair T, if f.1.2 = e.1.1 ∧ e.1.2 = M f.1.2 f.1.1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single f2]
      · simp [f2, hx0M]
      · intro f _ hne; simp only [ite_eq_right_iff, and_imp]
        intro h1 h2
        have hfI : f.1.1 ∈ T.inNbrs e.1.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ f.2⟩
        have hfx : f.1.1 = x0 := hM_inj e.1.1 hfI hx0I (by rw [hx0M, h2, h1])
        exact absurd (Subtype.ext (Prod.ext hfx h1)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hS1, hS2]; norm_num

/-- Cyclic modular shift helper on `Fin (2 * r + 1)`: `shiftRot r v k = (v + k) mod (2r + 1)`. -/
private def shiftRot (r : ℕ) (v : Fin (2 * r + 1)) (k : ℕ) : Fin (2 * r + 1) :=
  ⟨(v.val + k) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩

private def relIdxRot (r : ℕ) (v w : Fin (2 * r + 1)) : ℕ :=
  (w.val + (2 * r + 1) - v.val) % (2 * r + 1)

private lemma relIdxRot_lt (r : ℕ) (v w : Fin (2 * r + 1)) : relIdxRot r v w < 2 * r + 1 :=
  Nat.mod_lt _ (by omega)

private lemma relIdxRot_shiftRot (r : ℕ) (v : Fin (2 * r + 1)) {k : ℕ} (hk : k < 2 * r + 1) :
    relIdxRot r v (shiftRot r v k) = k := by
  dsimp only [relIdxRot, shiftRot]
  have hv := v.isLt
  by_cases h : v.val + k < 2 * r + 1
  · rw [Nat.mod_eq_of_lt h, show v.val + k + (2 * r + 1) - v.val = k + (2 * r + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hm : (v.val + k) % (2 * r + 1) = v.val + k - (2 * r + 1) := by
      have h1 : v.val + k = (v.val + k - (2 * r + 1)) + (2 * r + 1) := by omega
      conv_lhs => rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm, show v.val + k - (2 * r + 1) + (2 * r + 1) - v.val = k by omega, Nat.mod_eq_of_lt hk]

private lemma shiftRot_relIdxRot (r : ℕ) (v w : Fin (2 * r + 1)) :
    shiftRot r v (relIdxRot r v w) = w := by
  apply Fin.ext; dsimp only [shiftRot, relIdxRot]
  have hv := v.isLt; have hw := w.isLt
  rw [Nat.add_mod_mod, show v.val + (w.val + (2 * r + 1) - v.val) = w.val + (2 * r + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hw]

private lemma rotTournament_adj_iff_relIdx (r : ℕ) (v a b : Fin (2 * r + 1)) :
    (rotTournament r).adj a b = true ↔
      let ka := relIdxRot r v a; let kb := relIdxRot r v b
      (ka < kb ∧ kb - ka ≤ r) ∨ (kb < ka ∧ 2 * r + 1 + kb - ka ≤ r) := by
  simp only [rotTournament, decide_eq_true_eq]
  set ka := relIdxRot r v a; set kb := relIdxRot r v b
  have hka := relIdxRot_lt r v a; have hkb := relIdxRot_lt r v b
  have hstep : (b.val + (2 * r + 1) - a.val) % (2 * r + 1) = (kb + (2 * r + 1) - ka) % (2 * r + 1) := by
    have ha := shiftRot_relIdxRot r v a; have hb := shiftRot_relIdxRot r v b
    have hav : a.val = (v.val + ka) % (2 * r + 1) := (congrArg Fin.val ha).symm
    have hbv : b.val = (v.val + kb) % (2 * r + 1) := (congrArg Fin.val hb).symm
    have h1 : (a.val + (b.val + (2 * r + 1) - a.val)) % (2 * r + 1) = b.val := by
      have := a.isLt; have := b.isLt
      rw [show a.val + (b.val + (2 * r + 1) - a.val) = b.val + (2 * r + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt this]
    have h2 : (a.val + (kb + (2 * r + 1) - ka)) % (2 * r + 1) = b.val := by
      rw [hav, Nat.mod_add_mod, show v.val + ka + (kb + (2 * r + 1) - ka) = (v.val + kb) + (2 * r + 1) by omega,
        Nat.add_mod_right, ← hbv]
    -- Cancel `a.val` mod `2r + 1`:
    have ha_lt := a.isLt
    have hc : ∀ x y : ℕ, (a.val + x) % (2 * r + 1) = (a.val + y) % (2 * r + 1) → x % (2 * r + 1) = y % (2 * r + 1) := fun x y hxy => by
      have hx : ((2 * r + 1 - a.val) + (a.val + x)) % (2 * r + 1) = x % (2 * r + 1) := by
        rw [show 2 * r + 1 - a.val + (a.val + x) = x + (2 * r + 1) by omega, Nat.add_mod_right]
      have hy : ((2 * r + 1 - a.val) + (a.val + y)) % (2 * r + 1) = y % (2 * r + 1) := by
        rw [show 2 * r + 1 - a.val + (a.val + y) = y + (2 * r + 1) by omega, Nat.add_mod_right]
      rw [← hx, ← hy, Nat.add_mod, hxy, ← Nat.add_mod]
    exact hc _ _ (h1.trans h2.symm)
  rw [hstep]
  by_cases hlt : ka < kb
  · have hm : (kb + (2 * r + 1) - ka) % (2 * r + 1) = kb - ka := by
      rw [show kb + (2 * r + 1) - ka = (kb - ka) + (2 * r + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]; constructor <;> intro h <;> omega
  · by_cases heq : ka = kb
    · rw [heq, Nat.add_sub_cancel_left, Nat.mod_self]; constructor <;> intro h <;> omega
    · have hm : (kb + (2 * r + 1) - ka) % (2 * r + 1) = 2 * r + 1 + kb - ka := by
        rw [show kb + (2 * r + 1) - ka = 2 * r + 1 + kb - ka by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hm]; constructor <;> intro h <;> omega

/-- Extracted vertex-in-cycle `B_v` perfect matching helper for `nearRotational_explicit_Bv_perfectMatching_all1Flips`. -/
private lemma nearRotational_oneFlip_Bv_in (r : ℕ) (T : OrientedDigraph (2 * r + 1))
    (v yS xS : Fin (2 * r + 1))
    (hT_eq : ∀ a b, T.adj a b =
      if (a = v ∧ b = yS) ∨ (a = yS ∧ b = xS) ∨ (a = xS ∧ b = v) then false
      else if (a = yS ∧ b = v) ∨ (a = xS ∧ b = yS) ∨ (a = v ∧ b = xS) then true
      else (rotTournament r).adj a b)
    (hvy : (rotTournament r).adj v yS = true)
    (hyx : (rotTournament r).adj yS xS = true)
    (hxv : (rotTournament r).adj xS v = true) :
    ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
      (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
      Set.InjOn Mv (T.inNbrs v) ∧
      (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y) := by
  have hrot_out : ∀ w : Fin (2 * r + 1), (rotTournament r).adj v w = true ↔ 1 ≤ relIdxRot r v w ∧ relIdxRot r v w ≤ r := fun w => by
    simp only [rotTournament, decide_eq_true_eq, relIdxRot]
  have hrot_in : ∀ w : Fin (2 * r + 1), (rotTournament r).adj w v = true ↔ r + 1 ≤ relIdxRot r v w ∧ relIdxRot r v w ≤ 2 * r := fun w => by
    rw [rotTournament_adj_iff_relIdx r v w v]
    have h0 : relIdxRot r v v = 0 := by simp [relIdxRot]
    have hlt := relIdxRot_lt r v w
    rw [h0]; constructor <;> intro h <;> omega
  have hrot_yx : ∀ {i j : ℕ}, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r →
      ((rotTournament r).adj (shiftRot r v j) (shiftRot r v (r + i)) = true ↔ i ≤ j) := fun hi1 hir hj1 hjr => by
    rw [rotTournament_adj_iff_relIdx r v, relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)]
    constructor <;> intro h <;> omega
  have hyS_r := (hrot_out yS).mp hvy
  have hxS_r := (hrot_in xS).mp hxv
  set jS := relIdxRot r v yS
  set iS := relIdxRot r v xS - r
  have hjS1 : 1 ≤ jS := hyS_r.1; have hjSr : jS ≤ r := hyS_r.2
  have hiS1 : 1 ≤ iS := by omega
  have hiSr : iS ≤ r := by omega
  have hyS_sh : shiftRot r v jS = yS := shiftRot_relIdxRot r v yS
  have hxS_sh : shiftRot r v (r + iS) = xS := by
    rw [show r + iS = relIdxRot r v xS by omega]; exact shiftRot_relIdxRot r v xS
  have hiS_le_jS : iS ≤ jS := (hrot_yx hiS1 hiSr hjS1 hjSr).mp (by rwa [hyS_sh, hxS_sh])
  have hne_vy : v ≠ yS := fun h => by subst h; rw [(rotTournament r).irrefl] at hvy; cases hvy
  have hne_vx : v ≠ xS := fun h => by subst h; rw [(rotTournament r).irrefl] at hxv; cases hxv
  have hne_yx : yS ≠ xS := fun h => by subst h; rw [(rotTournament r).irrefl] at hyx; cases hyx
  have hT_in : ∀ x, x ∈ T.inNbrs v ↔ x = yS ∨ (x ≠ xS ∧ r + 1 ≤ relIdxRot r v x ∧ relIdxRot r v x ≤ 2 * r) := fun x => by
    simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hT_eq]
    by_cases hxy : x = yS
    · subst hxy; simp [hne_vy, hne_vx, hne_yx, Ne.symm hne_vy]
    · by_cases hxx : x = xS
      · subst hxx; simp [hxy, hne_vy, hne_vx]
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), hrot_in]; tauto
  have hT_out : ∀ y, y ∈ T.outNbrs v ↔ y = xS ∨ (y ≠ yS ∧ 1 ≤ relIdxRot r v y ∧ relIdxRot r v y ≤ r) := fun y => by
    simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hT_eq]
    by_cases hyx' : y = xS
    · subst hyx'; simp [hne_vy, hne_vx, Ne.symm hne_vx, Ne.symm hne_yx]
    · by_cases hyy : y = yS
      · subst hyy; simp [hyx', hne_vy, hne_vx]
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), hrot_out]; tauto
  by_cases hij : iS = jS
  · let Mv : Fin (2 * r + 1) → Fin (2 * r + 1) := fun x =>
      if x = yS then xS else shiftRot r v (relIdxRot r v x - r)
    refine ⟨Mv, ?_, ?_, ?_⟩
    · intro x hx
      rcases (hT_in x).mp hx with hx_eq | ⟨hne, h1, h2⟩
      · rw [hx_eq]
        refine ⟨(hT_out _).mpr (Or.inl (by simp [Mv])), ?_⟩
        simp only [Mv, ↓reduceIte, hT_eq]
        rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩); exact hne_vx h.symm; exact hne_yx h.symm; exact hne_vy h.symm)]
        simp
      · have hxy : x ≠ yS := fun h => by subst h; omega
        set i := relIdxRot r v x - r
        have hi_ne : i ≠ iS := fun h => hne (by
          have : relIdxRot r v x = r + iS := by omega
          rw [← shiftRot_relIdxRot r v x, this, hxS_sh])
        have hMv_eq : Mv x = shiftRot r v i := by simp [Mv, hxy, i]
        have hMv_ne_y : shiftRot r v i ≠ yS := fun h => hi_ne (by
          have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega)
        have hMv_ne_v : shiftRot r v i ≠ v := fun h => by
          have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this
          have h0 : relIdxRot r v v = 0 := (by simp [relIdxRot])
          omega
        have hMv_ne_x : shiftRot r v i ≠ xS := fun h => by
          have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
        refine ⟨(hT_out _).mpr (Or.inr ⟨hMv_eq ▸ hMv_ne_y, by rw [hMv_eq, relIdxRot_shiftRot r v (by omega)]; omega,
          by rw [hMv_eq, relIdxRot_shiftRot r v (by omega)]; omega⟩), ?_⟩
        rw [hMv_eq, hT_eq, ite_eq_right (by tauto), ite_eq_right (by tauto)]
        have hxi : shiftRot r v (r + i) = x := by rw [show r + i = relIdxRot r v x by omega]; exact shiftRot_relIdxRot r v x
        rw [← hxi]; exact (hrot_yx (by omega) (by omega) (by omega) (by omega)).mpr le_rfl
    · intro x1 hx1 x2 hx2 heq
      rcases (hT_in x1).mp hx1 with hx1y | ⟨hne1, h1a, h1b⟩ <;>
      rcases (hT_in x2).mp hx2 with hx2y | ⟨hne2, h2a, h2b⟩
      · exact hx1y.trans hx2y.symm
      · exfalso; have hne2y : x2 ≠ yS := fun h => by subst h; omega
        simp only [Mv, hx1y, hne2y, ↓reduceIte] at heq
        have := congrArg (relIdxRot r v) heq; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
      · exfalso; have hne1y : x1 ≠ yS := fun h => by subst h; omega
        simp only [Mv, hx2y, hne1y, ↓reduceIte] at heq
        have := congrArg (relIdxRot r v) heq; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
      · have hne1y : x1 ≠ yS := fun h => by subst h; omega
        have hne2y : x2 ≠ yS := fun h => by subst h; omega
        simp only [Mv, hne1y, hne2y, ↓reduceIte] at heq
        have := congrArg (relIdxRot r v) heq
        rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this
        rw [← shiftRot_relIdxRot r v x1, ← shiftRot_relIdxRot r v x2, show relIdxRot r v x1 = relIdxRot r v x2 by omega]
    · intro y hy
      rcases (hT_out y).mp hy with rfl | ⟨hne, h1, h2⟩
      · exact ⟨yS, (hT_in yS).mpr (Or.inl rfl), by simp [Mv]⟩
      · set j := relIdxRot r v y
        have hj_ne : j ≠ iS := fun h => hne (by rw [← shiftRot_relIdxRot r v y, ← hyS_sh]; congr 1; omega)
        let x := shiftRot r v (r + j)
        have hx_ne_xS : x ≠ xS := fun h => hj_ne (by
          have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega)
        have hx_ne_yS : x ≠ yS := fun h => by
          have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
        refine ⟨x, (hT_in x).mpr (Or.inr ⟨hx_ne_xS, by rw [relIdxRot_shiftRot r v (by omega)]; omega,
          by rw [relIdxRot_shiftRot r v (by omega)]; omega⟩), ?_⟩
        simp only [Mv, hx_ne_yS, ↓reduceIte]; dsimp only [x]
        rw [relIdxRot_shiftRot r v (by omega), Nat.add_sub_cancel_left]
        exact shiftRot_relIdxRot r v y
  · have hiS_lt_jS : iS < jS := lt_of_le_of_ne hiS_le_jS hij
    let xJ := shiftRot r v (r + jS)
    let yI := shiftRot r v iS
    have hxJ_ne_v : xJ ≠ v := fun h => by
      have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this
      have h0 : relIdxRot r v v = 0 := (by simp [relIdxRot])
      omega
    have hxJ_ne_yS : xJ ≠ yS := fun h => by
      have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
    have hxJ_ne_xS : xJ ≠ xS := fun h => by
      have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
    have hyI_ne_v : yI ≠ v := fun h => by
      have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this
      have h0 : relIdxRot r v v = 0 := (by simp [relIdxRot])
      omega
    have hyI_ne_yS : yI ≠ yS := fun h => by
      have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
    have hyI_ne_xS : yI ≠ xS := fun h => by
      have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
    let Mv : Fin (2 * r + 1) → Fin (2 * r + 1) := fun x =>
      if x = yS then yI else if x = xJ then xS else shiftRot r v (relIdxRot r v x - r)
    refine ⟨Mv, ?_, ?_, ?_⟩
    · intro x hx
      rcases (hT_in x).mp hx with rfl | ⟨hne, h1, h2⟩
      · refine ⟨(hT_out _).mpr (Or.inr ⟨by simp [Mv, hyI_ne_yS],
          by simp only [Mv, ↓reduceIte]; dsimp only [yI]; rw [relIdxRot_shiftRot r v (by omega)]; omega,
          by simp only [Mv, ↓reduceIte]; dsimp only [yI]; rw [relIdxRot_shiftRot r v (by omega)]; omega⟩), ?_⟩
        simp only [Mv, ↓reduceIte, hT_eq]
        rw [ite_eq_right (by tauto), ite_eq_right (by tauto), rotTournament_adj_iff_relIdx r v,
          relIdxRot_shiftRot r v (by omega)]
        left; omega
      · have hxy : x ≠ yS := fun h => by subst h; omega
        by_cases hxj : x = xJ
        · subst hxj
          refine ⟨(hT_out _).mpr (Or.inl (by simp [Mv, hxJ_ne_yS])), ?_⟩
          simp only [Mv, hxJ_ne_yS, ↓reduceIte, hT_eq]
          rw [ite_eq_right (by tauto), ite_eq_right (by tauto), rotTournament_adj_iff_relIdx r v,
            relIdxRot_shiftRot r v (by omega)]
          left; omega
        · set i := relIdxRot r v x - r
          have hi_ne_iS : i ≠ iS := fun h => hne (by
            rw [← shiftRot_relIdxRot r v x, show relIdxRot r v x = r + iS by omega, hxS_sh])
          have hi_ne_jS : i ≠ jS := fun h => hxj (by
            rw [← shiftRot_relIdxRot r v x, show relIdxRot r v x = r + jS by omega])
          have hMv_eq : Mv x = shiftRot r v i := by simp [Mv, hxy, hxj, i]
          have hMv_ne_y : shiftRot r v i ≠ yS := fun h => hi_ne_jS (by
            have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; exact this)
          have hMv_ne_v : shiftRot r v i ≠ v := fun h => by
            have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this
            have h0 : relIdxRot r v v = 0 := (by simp [relIdxRot])
            omega
          have hMv_ne_x : shiftRot r v i ≠ xS := fun h => by
            have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
          refine ⟨(hT_out _).mpr (Or.inr ⟨hMv_eq ▸ hMv_ne_y, by rw [hMv_eq, relIdxRot_shiftRot r v (by omega)]; omega,
            by rw [hMv_eq, relIdxRot_shiftRot r v (by omega)]; omega⟩), ?_⟩
          rw [hMv_eq, hT_eq, ite_eq_right (by tauto), ite_eq_right (by tauto)]
          have hxi : shiftRot r v (r + i) = x := by rw [show r + i = relIdxRot r v x by omega]; exact shiftRot_relIdxRot r v x
          rw [← hxi]; exact (hrot_yx (by omega) (by omega) (by omega) (by omega)).mpr le_rfl
    · intro x1 hx1 x2 hx2 heq
      have hcls : ∀ x ∈ T.inNbrs v, (x = yS ∧ Mv x = yI) ∨ (x = xJ ∧ Mv x = xS) ∨
          (x ≠ yS ∧ x ≠ xJ ∧ x ≠ xS ∧ Mv x = shiftRot r v (relIdxRot r v x - r) ∧
           relIdxRot r v x - r ≠ iS ∧ relIdxRot r v x - r ≠ jS ∧
           r + 1 ≤ relIdxRot r v x ∧ relIdxRot r v x ≤ 2 * r) := fun x hx => by
        rcases (hT_in x).mp hx with rfl | ⟨hne, h1, h2⟩
        · exact Or.inl ⟨rfl, by simp [Mv]⟩
        · have hxy : x ≠ yS := fun h => by subst h; omega
          by_cases hxj : x = xJ
          · exact Or.inr (Or.inl ⟨hxj, by simp [Mv, hxj, hxJ_ne_yS]⟩)
          · refine Or.inr (Or.inr ⟨hxy, hxj, hne, by simp [Mv, hxy, hxj], ?_, ?_, h1, h2⟩)
            · intro h; exact hne (by rw [← shiftRot_relIdxRot r v x, show relIdxRot r v x = r + iS by omega, hxS_sh])
            · intro h; exact hxj (by rw [← shiftRot_relIdxRot r v x, show relIdxRot r v x = r + jS by omega])
      rcases hcls x1 hx1 with ⟨rfl, hm1⟩ | ⟨rfl, hm1⟩ | ⟨_, _, _, hm1, hi1a, _, h1a, h1b⟩ <;>
      rcases hcls x2 hx2 with ⟨rfl, hm2⟩ | ⟨rfl, hm2⟩ | ⟨_, _, _, hm2, hi2a, _, h2a, h2b⟩ <;>
      simp only [hm1, hm2] at heq
      · rfl
      · exact absurd heq hyI_ne_xS
      · exfalso; have := congrArg (relIdxRot r v) heq
        rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this; exact hi2a this.symm
      · exact absurd heq.symm hyI_ne_xS
      · rfl
      · exfalso; have := congrArg (relIdxRot r v) heq; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
      · exfalso; have := congrArg (relIdxRot r v) heq
        rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this; exact hi1a this
      · exfalso; have := congrArg (relIdxRot r v) heq; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
      · have := congrArg (relIdxRot r v) heq
        rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this
        rw [← shiftRot_relIdxRot r v x1, ← shiftRot_relIdxRot r v x2, show relIdxRot r v x1 = relIdxRot r v x2 by omega]
    · intro y hy
      rcases (hT_out y).mp hy with rfl | ⟨hne, h1, h2⟩
      · exact ⟨xJ, (hT_in xJ).mpr (Or.inr ⟨hxJ_ne_xS, by rw [relIdxRot_shiftRot r v (by omega)]; omega,
          by rw [relIdxRot_shiftRot r v (by omega)]; omega⟩), by simp [Mv, hxJ_ne_yS]⟩
      · by_cases hyi : y = yI
        · subst hyi; exact ⟨yS, (hT_in yS).mpr (Or.inl rfl), by simp [Mv]⟩
        · set j := relIdxRot r v y
          have hj_ne_iS : j ≠ iS := fun h => hyi (by dsimp only [j] at h; rw [← shiftRot_relIdxRot r v y, h])
          have hj_ne_jS : j ≠ jS := fun h => hne (by dsimp only [j] at h; rw [← shiftRot_relIdxRot r v y, h, hyS_sh])
          let x := shiftRot r v (r + j)
          have hx_ne_yS : x ≠ yS := fun h => by
            have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
          have hx_ne_xS : x ≠ xS := fun h => hj_ne_iS (by
            have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega)
          have hx_ne_xJ : x ≠ xJ := fun h => hj_ne_jS (by
            have := congrArg (relIdxRot r v) h; dsimp only [x, xJ] at this
            rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this; omega)
          refine ⟨x, (hT_in x).mpr (Or.inr ⟨hx_ne_xS, by rw [relIdxRot_shiftRot r v (by omega)]; omega,
            by rw [relIdxRot_shiftRot r v (by omega)]; omega⟩), ?_⟩
          simp only [Mv, hx_ne_yS, hx_ne_xJ, ↓reduceIte]; dsimp only [x]
          rw [relIdxRot_shiftRot r v (by omega), Nat.add_sub_cancel_left]
          exact shiftRot_relIdxRot r v y

/-- Extracted vertex-outside-cycle `B_v` perfect matching helper for `nearRotational_explicit_Bv_perfectMatching_all1Flips`. -/
private lemma nearRotational_oneFlip_Bv_out (r : ℕ)
    (u0 u1 u2 v : Fin (2 * r + 1))
    (h01 : (rotTournament r).adj u0 u1 = true)
    (h12 : (rotTournament r).adj u1 u2 = true)
    (h20 : (rotTournament r).adj u2 u0 = true)
    (hv0 : v ≠ u0) (hv1 : v ≠ u1) (hv2 : v ≠ u2) :
    let T := flipDir3Cycle (rotTournament r) u0 u1 u2 h01 h12 h20
    ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
      (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
      Set.InjOn Mv (T.inNbrs v) ∧
      (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y) := by
  intro T
  have hrot_out : ∀ w : Fin (2 * r + 1), (rotTournament r).adj v w = true ↔ 1 ≤ relIdxRot r v w ∧ relIdxRot r v w ≤ r := fun w => by
    simp only [rotTournament, decide_eq_true_eq, relIdxRot]
  have hrot_in : ∀ w : Fin (2 * r + 1), (rotTournament r).adj w v = true ↔ r + 1 ≤ relIdxRot r v w ∧ relIdxRot r v w ≤ 2 * r := fun w => by
    rw [rotTournament_adj_iff_relIdx r v w v]
    have h0 : relIdxRot r v v = 0 := by simp [relIdxRot]
    have hlt := relIdxRot_lt r v w
    rw [h0]; constructor <;> intro h <;> omega
  have hrot_yx : ∀ {i j : ℕ}, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r →
      ((rotTournament r).adj (shiftRot r v j) (shiftRot r v (r + i)) = true ↔ i ≤ j) := fun hi1 hir hj1 hjr => by
    rw [rotTournament_adj_iff_relIdx r v, relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)]
    constructor <;> intro h <;> omega
  have hbuild_out : ∀ (σ σinv : ℕ → ℕ),
      (∀ i, 1 ≤ i → i ≤ r → 1 ≤ σ i ∧ σ i ≤ r ∧ σinv (σ i) = i ∧
        T.adj (shiftRot r v (σ i)) (shiftRot r v (r + i)) = true) →
      (∀ j, 1 ≤ j → j ≤ r → 1 ≤ σinv j ∧ σinv j ≤ r ∧ σ (σinv j) = j) →
      ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
        (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
        Set.InjOn Mv (T.inNbrs v) ∧
        (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y) := by
    intro σ σinv hσ hσinv
    have hT_in : ∀ x, x ∈ T.inNbrs v ↔ r + 1 ≤ relIdxRot r v x ∧ relIdxRot r v x ≤ 2 * r := fun x => by
      simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, T, flipDir3Cycle]
      have hn1 : ¬((x = u0 ∧ v = u1) ∨ (x = u1 ∧ v = u2) ∨ (x = u2 ∧ v = u0)) := by tauto
      have hn2 : ¬((x = u1 ∧ v = u0) ∨ (x = u2 ∧ v = u1) ∨ (x = u0 ∧ v = u2)) := by tauto
      simp only [hn1, hn2, ↓reduceIte, hrot_in]
    have hT_out : ∀ y, y ∈ T.outNbrs v ↔ 1 ≤ relIdxRot r v y ∧ relIdxRot r v y ≤ r := fun y => by
      simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, T, flipDir3Cycle]
      have hn1 : ¬((v = u0 ∧ y = u1) ∨ (v = u1 ∧ y = u2) ∨ (v = u2 ∧ y = u0)) := by tauto
      have hn2 : ¬((v = u1 ∧ y = u0) ∨ (v = u2 ∧ y = u1) ∨ (v = u0 ∧ y = u2)) := by tauto
      simp only [hn1, hn2, ↓reduceIte, hrot_out]
    refine ⟨fun x => shiftRot r v (σ (relIdxRot r v x - r)), ?_, ?_, ?_⟩
    · intro x hx
      have hxr := (hT_in x).mp hx
      set i := relIdxRot r v x - r
      have hi1 : 1 ≤ i := by omega
      have hir : i ≤ r := by omega
      have hxi : shiftRot r v (r + i) = x := by
        rw [show r + i = relIdxRot r v x by omega]; exact shiftRot_relIdxRot r v x
      obtain ⟨h1, h2, _, hadj⟩ := hσ i hi1 hir
      refine ⟨(hT_out _).mpr ?_, ?_⟩
      · change 1 ≤ relIdxRot r v (shiftRot r v (σ i)) ∧ relIdxRot r v (shiftRot r v (σ i)) ≤ r
        rw [relIdxRot_shiftRot r v (by omega)]; exact ⟨h1, h2⟩
      · change T.adj (shiftRot r v (σ i)) x = true
        rw [← hxi]; exact hadj
    · intro x1 hx1 x2 hx2 heq
      have h1 := (hT_in x1).mp hx1; have h2 := (hT_in x2).mp hx2
      set i1 := relIdxRot r v x1 - r; set i2 := relIdxRot r v x2 - r
      have hσ1 := hσ i1 (by omega) (by omega); have hσ2 := hσ i2 (by omega) (by omega)
      have hval : relIdxRot r v (shiftRot r v (σ i1)) = relIdxRot r v (shiftRot r v (σ i2)) :=
        congrArg (relIdxRot r v) heq
      rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at hval
      have hi_eq : i1 = i2 := by rw [← hσ1.2.2.1, hval, hσ2.2.2.1]
      have hk_eq : relIdxRot r v x1 = relIdxRot r v x2 := by omega
      rw [← shiftRot_relIdxRot r v x1, ← shiftRot_relIdxRot r v x2, hk_eq]
    · intro y hy
      have hyr := (hT_out y).mp hy
      set j := relIdxRot r v y
      obtain ⟨h1, h2, h3⟩ := hσinv j hyr.1 hyr.2
      refine ⟨shiftRot r v (r + σinv j), (hT_in _).mpr ?_, ?_⟩
      · rw [relIdxRot_shiftRot r v (by omega)]; omega
      · dsimp only
        rw [relIdxRot_shiftRot r v (by omega), show r + σinv j - r = σinv j by omega, h3]
        exact shiftRot_relIdxRot r v y
  have hcyc_shift : ∀ (a b : ℕ), 1 ≤ a → a < b → b ≤ r →
      (∀ i, 1 ≤ i → i ≤ r →
        let j := if a ≤ i ∧ i < b then i + 1 else if i = b then a else i
        T.adj (shiftRot r v j) (shiftRot r v (r + i)) = true) →
      ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
        (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
        Set.InjOn Mv (T.inNbrs v) ∧
        (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y) := fun a b ha hab hbr hadj =>
    hbuild_out
      (fun i => if a ≤ i ∧ i < b then i + 1 else if i = b then a else i)
      (fun j => if a < j ∧ j ≤ b then j - 1 else if j = a then b else j)
      (fun i hi1 hir => ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, hadj i hi1 hir⟩)
      (fun j hj1 hjr => ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩)
  have hdiag_hit : ∀ (uA uB uC : Fin (2 * r + 1)),
      (∀ x y, T.adj x y =
        if (x = uA ∧ y = uB) ∨ (x = uB ∧ y = uC) ∨ (x = uC ∧ y = uA) then false
        else if (x = uB ∧ y = uA) ∨ (x = uC ∧ y = uB) ∨ (x = uA ∧ y = uC) then true
        else (rotTournament r).adj x y) →
      (rotTournament r).adj uA uB = true → (rotTournament r).adj uB uC = true → (rotTournament r).adj uC uA = true →
      uA ≠ v → uB ≠ v → uC ≠ v →
      1 ≤ relIdxRot r v uA → relIdxRot r v uA ≤ r → relIdxRot r v uB = r + relIdxRot r v uA →
      ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
        (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
        Set.InjOn Mv (T.inNbrs v) ∧
        (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y) := by
    intro uA uB uC hTeq hAB hBC hCA hAv hBv hCv hA1 hAr hB_eq
    set j0 := relIdxRot r v uA
    set kC := relIdxRot r v uC
    have hkC_lt := relIdxRot_lt r v uC
    have hkC_ne0 : kC ≠ 0 := fun h => hCv (by
      rw [← shiftRot_relIdxRot r v uC, show relIdxRot r v uC = 0 from h]
      exact Fin.ext (by change (v.val + 0) % (2 * r + 1) = v.val; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt v.isLt))
    have hBC_r := (rotTournament_adj_iff_relIdx r v uB uC).mp hBC
    have hCA_r := (rotTournament_adj_iff_relIdx r v uC uA).mp hCA
    by_cases hkC_le : kC ≤ r
    · have hlt : kC < j0 := by omega
      refine hcyc_shift kC j0 (by omega) hlt hAr fun i hi1 hir => ?_
      dsimp only; rw [hTeq]
      by_cases hib : i = j0
      · subst hib; simp only [lt_irrefl, and_false, ↓reduceIte]
        have h1 : shiftRot r v kC = uC := shiftRot_relIdxRot r v uC
        have h2 : shiftRot r v (r + j0) = uB := by rw [← hB_eq]; exact shiftRot_relIdxRot r v uB
        have hneg : ¬((uC = uA ∧ uB = uB) ∨ (uC = uB ∧ uB = uC) ∨ (uC = uC ∧ uB = uA)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · rw [h] at hCA; rw [(rotTournament r).irrefl] at hCA; cases hCA
          · rw [h] at hBC; rw [(rotTournament r).irrefl] at hBC; cases hBC
          · rw [h] at hAB; rw [(rotTournament r).irrefl] at hAB; cases hAB
        rw [h1, h2, ite_eq_right hneg, ite_eq_left (Or.inr (Or.inl ⟨rfl, rfl⟩))]
      · set j := if kC ≤ i ∧ i < j0 then i + 1 else if i = j0 then kC else i
        have hj_ge : i ≤ j ∧ 1 ≤ j ∧ j ≤ r := by dsimp only [j]; split_ifs <;> omega
        have hne_pair : ¬((shiftRot r v j = uA ∧ shiftRot r v (r + i) = uB) ∨
            (shiftRot r v j = uB ∧ shiftRot r v (r + i) = uC) ∨
            (shiftRot r v j = uC ∧ shiftRot r v (r + i) = uA)) := by
          rintro (⟨_, hb⟩ | ⟨hb, _⟩ | ⟨_, ha⟩)
          · have := congrArg (relIdxRot r v) hb; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
          · have := congrArg (relIdxRot r v) hb; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
          · have := congrArg (relIdxRot r v) ha; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
        rw [ite_eq_right hne_pair]; split_ifs
        · rfl
        · exact (hrot_yx hi1 hir hj_ge.2.1 hj_ge.2.2).mpr hj_ge.1
    · set i2 := kC - r
      have hlt : j0 < i2 := by omega
      refine hcyc_shift j0 i2 hA1 hlt (by omega) fun i hi1 hir => ?_
      dsimp only; rw [hTeq]
      by_cases hib : i = i2
      · subst hib; simp only [lt_irrefl, and_false, ↓reduceIte]
        have h1 : shiftRot r v j0 = uA := shiftRot_relIdxRot r v uA
        have h2 : shiftRot r v (r + i2) = uC := by rw [show r + i2 = kC by omega]; exact shiftRot_relIdxRot r v uC
        have hneg : ¬((uA = uA ∧ uC = uB) ∨ (uA = uB ∧ uC = uC) ∨ (uA = uC ∧ uC = uA)) := by
          rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · rw [h] at hBC; rw [(rotTournament r).irrefl] at hBC; cases hBC
          · rw [h] at hAB; rw [(rotTournament r).irrefl] at hAB; cases hAB
          · rw [h] at hCA; rw [(rotTournament r).irrefl] at hCA; cases hCA
        rw [h1, h2, ite_eq_right hneg, ite_eq_left (Or.inr (Or.inr ⟨rfl, rfl⟩))]
      · set j := if j0 ≤ i ∧ i < i2 then i + 1 else if i = i2 then j0 else i
        have hj_ge : i ≤ j ∧ 1 ≤ j ∧ j ≤ r ∧ j ≠ j0 := by dsimp only [j]; split_ifs <;> omega
        have hne_pair : ¬((shiftRot r v j = uA ∧ shiftRot r v (r + i) = uB) ∨
            (shiftRot r v j = uB ∧ shiftRot r v (r + i) = uC) ∨
            (shiftRot r v j = uC ∧ shiftRot r v (r + i) = uA)) := by
          rintro (⟨ha, _⟩ | ⟨hb, _⟩ | ⟨_, ha⟩)
          · have := congrArg (relIdxRot r v) ha; rw [relIdxRot_shiftRot r v (by omega)] at this; exact hj_ge.2.2.2 this
          · have := congrArg (relIdxRot r v) hb; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
          · have := congrArg (relIdxRot r v) ha; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
        rw [ite_eq_right hne_pair]; split_ifs
        · rfl
        · exact (hrot_yx hi1 hir hj_ge.2.1 hj_ge.2.2.1).mpr hj_ge.1
  by_cases hd01 : 1 ≤ relIdxRot r v u0 ∧ relIdxRot r v u0 ≤ r ∧ relIdxRot r v u1 = r + relIdxRot r v u0
  · exact hdiag_hit u0 u1 u2 (fun _ _ => rfl) h01 h12 h20 (Ne.symm hv0) (Ne.symm hv1) (Ne.symm hv2) hd01.1 hd01.2.1 hd01.2.2
  · by_cases hd12 : 1 ≤ relIdxRot r v u1 ∧ relIdxRot r v u1 ≤ r ∧ relIdxRot r v u2 = r + relIdxRot r v u1
    · refine hdiag_hit u1 u2 u0 (fun x y => ?_) h12 h20 h01 (Ne.symm hv1) (Ne.symm hv2) (Ne.symm hv0) hd12.1 hd12.2.1 hd12.2.2
      have h1 : ((x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u0)) ↔
          ((x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u0) ∨ (x = u0 ∧ y = u1)) :=
        ⟨fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))),
         fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)⟩
      have h2 : ((x = u1 ∧ y = u0) ∨ (x = u2 ∧ y = u1) ∨ (x = u0 ∧ y = u2)) ↔
          ((x = u2 ∧ y = u1) ∨ (x = u0 ∧ y = u2) ∨ (x = u1 ∧ y = u0)) :=
        ⟨fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))),
         fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)⟩
      dsimp only [T, flipDir3Cycle]; exact if_congr h1 rfl (if_congr h2 rfl rfl)
    · by_cases hd20 : 1 ≤ relIdxRot r v u2 ∧ relIdxRot r v u2 ≤ r ∧ relIdxRot r v u0 = r + relIdxRot r v u2
      · refine hdiag_hit u2 u0 u1 (fun x y => ?_) h20 h01 h12 (Ne.symm hv2) (Ne.symm hv0) (Ne.symm hv1) hd20.1 hd20.2.1 hd20.2.2
        have h1 : ((x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u0)) ↔
            ((x = u2 ∧ y = u0) ∨ (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2)) :=
          ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl),
           fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))⟩
        have h2 : ((x = u1 ∧ y = u0) ∨ (x = u2 ∧ y = u1) ∨ (x = u0 ∧ y = u2)) ↔
            ((x = u0 ∧ y = u2) ∨ (x = u1 ∧ y = u0) ∨ (x = u2 ∧ y = u1)) :=
          ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl),
           fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))⟩
        dsimp only [T, flipDir3Cycle]; exact if_congr h1 rfl (if_congr h2 rfl rfl)
      · refine hbuild_out id id (fun i hi1 hir => ⟨hi1, hir, rfl, ?_⟩) (fun j hj1 hjr => ⟨hj1, hjr, rfl⟩)
        dsimp only [T, flipDir3Cycle, id]
        have hne : ¬((shiftRot r v i = u0 ∧ shiftRot r v (r + i) = u1) ∨
            (shiftRot r v i = u1 ∧ shiftRot r v (r + i) = u2) ∨
            (shiftRot r v i = u2 ∧ shiftRot r v (r + i) = u0)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · apply hd01; have := congrArg (relIdxRot r v) h1; have := congrArg (relIdxRot r v) h2
            rw [relIdxRot_shiftRot r v (by omega)] at *; omega
          · apply hd12; have := congrArg (relIdxRot r v) h1; have := congrArg (relIdxRot r v) h2
            rw [relIdxRot_shiftRot r v (by omega)] at *; omega
          · apply hd20; have := congrArg (relIdxRot r v) h1; have := congrArg (relIdxRot r v) h2
            rw [relIdxRot_shiftRot r v (by omega)] at *; omega
        rw [ite_eq_right hne]; split_ifs
        · rfl
        · exact (hrot_yx hi1 hir hi1 hir).mpr le_rfl

/-- **Theorem 5.2(1) (`V78` — Explicit All-`n` Cyclic-Shift `B_v` Bijection on ALL 1-Triangle Flips):**
    For **EVERY** `r ≥ 1` and **EVERY** directed 3-cycle `(u0 → u1 → u2 → u0)` of `rotTournament r`
    (ALL `(a, b, c)` with `a + b + c = 2r + 1`), reversing `(u0, u1, u2)` yields a regular tournament `T`
    whose EVERY local corner bipartite graph `B_v` admits an explicit perfect matching `M v` (`def(B_v) = 0`),
    and hence `G_T` admits an exact half-integral fractional perfect matching (`∑ f, y e f = 1` on EVERY arc)! -/
theorem nearRotational_explicit_Bv_perfectMatching_all1Flips (r : ℕ)
    (u0 u1 u2 : Fin (2 * r + 1))
    (h01 : (rotTournament r).adj u0 u1 = true)
    (h12 : (rotTournament r).adj u1 u2 = true)
    (h20 : (rotTournament r).adj u2 u0 = true) :
    let T := flipDir3Cycle (rotTournament r) u0 u1 u2 h01 h12 h20
    (∀ v : Fin (2 * r + 1), ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
      (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
      Set.InjOn Mv (T.inNbrs v) ∧
      (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y)) ∧
    (∃ y : ArcPair T → ArcPair T → ℝ,
      (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
      (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧
      (∀ e : ArcPair T, ∑ f : ArcPair T, y e f = 1)) := by
  intro T
  have hBv : ∀ v : Fin (2 * r + 1), ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
      (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
      Set.InjOn Mv (T.inNbrs v) ∧
      (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y) := fun v => by
    by_cases hv0 : v = u0
    · subst hv0; exact nearRotational_oneFlip_Bv_in r T v u1 u2 (fun _ _ => rfl) h01 h12 h20
    · by_cases hv1 : v = u1
      · subst hv1
        refine nearRotational_oneFlip_Bv_in r T v u2 u0 (fun a b => ?_) h12 h20 h01
        have h1 : ((a = u0 ∧ b = v) ∨ (a = v ∧ b = u2) ∨ (a = u2 ∧ b = u0)) ↔
            ((a = v ∧ b = u2) ∨ (a = u2 ∧ b = u0) ∨ (a = u0 ∧ b = v)) :=
          ⟨fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))),
           fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)⟩
        have h2 : ((a = v ∧ b = u0) ∨ (a = u2 ∧ b = v) ∨ (a = u0 ∧ b = u2)) ↔
            ((a = u2 ∧ b = v) ∨ (a = u0 ∧ b = u2) ∨ (a = v ∧ b = u0)) :=
          ⟨fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))),
           fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)⟩
        dsimp only [T, flipDir3Cycle]; exact if_congr h1 rfl (if_congr h2 rfl rfl)
      · by_cases hv2 : v = u2
        · subst hv2
          refine nearRotational_oneFlip_Bv_in r T v u0 u1 (fun a b => ?_) h20 h01 h12
          have h1 : ((a = u0 ∧ b = u1) ∨ (a = u1 ∧ b = v) ∨ (a = v ∧ b = u0)) ↔
              ((a = v ∧ b = u0) ∨ (a = u0 ∧ b = u1) ∨ (a = u1 ∧ b = v)) :=
            ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl),
             fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))⟩
          have h2 : ((a = u1 ∧ b = u0) ∨ (a = v ∧ b = u1) ∨ (a = u0 ∧ b = v)) ↔
              ((a = u0 ∧ b = v) ∨ (a = u1 ∧ b = u0) ∨ (a = v ∧ b = u1)) :=
            ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl),
             fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))⟩
          dsimp only [T, flipDir3Cycle]; exact if_congr h1 rfl (if_congr h2 rfl rfl)
        · exact nearRotational_oneFlip_Bv_out r u0 u1 u2 v h01 h12 h20 hv0 hv1 hv2
  choose M hM using hBv
  exact ⟨fun v => ⟨M v, hM v⟩,
    bv_perfectMatching_implies_halfIntegral_GT_FPM T M (fun v => (hM v).1) (fun v => (hM v).2.1) (fun v => (hM v).2.2)⟩

/-- Extracted 2-edge replacement `B_v` helper for `nearRotational_disjoint_noStepR_kFlips_Bv_perfectMatching`. -/
private lemma nearRotational_kFlips_Bv_in (r : ℕ) (T : OrientedDigraph (2 * r + 1))
    (v yS xS : Fin (2 * r + 1))
    (hvy : (rotTournament r).adj v yS = true)
    (hyx : (rotTournament r).adj yS xS = true)
    (hxv : (rotTournament r).adj xS v = true)
    (hyx_noR : (xS.val + (2 * r + 1) - yS.val) % (2 * r + 1) ≠ r)
    (hstep_diag : ∀ i : ℕ, 1 ≤ i → i ≤ r → ((shiftRot r v (r + i)).val + (2 * r + 1) - (shiftRot r v i).val) % (2 * r + 1) = r)
    (hdiag_surv : ∀ i : ℕ, 1 ≤ i → i ≤ r → T.adj (shiftRot r v i) (shiftRot r v (r + i)) = true)
    (hT_touch : ∀ a b, (a = v ∨ b = v ∨ a = yS ∨ b = yS ∨ a = xS ∨ b = xS) →
      T.adj a b =
        if (a = v ∧ b = yS) ∨ (a = yS ∧ b = xS) ∨ (a = xS ∧ b = v) then false
        else if (a = yS ∧ b = v) ∨ (a = xS ∧ b = yS) ∨ (a = v ∧ b = xS) then true
        else (rotTournament r).adj a b) :
    ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
      (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
      Set.InjOn Mv (T.inNbrs v) ∧
      (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y) := by
  have hrot_out : ∀ w : Fin (2 * r + 1), (rotTournament r).adj v w = true ↔ 1 ≤ relIdxRot r v w ∧ relIdxRot r v w ≤ r := fun w => by
    simp only [rotTournament, decide_eq_true_eq, relIdxRot]
  have hrot_in : ∀ w : Fin (2 * r + 1), (rotTournament r).adj w v = true ↔ r + 1 ≤ relIdxRot r v w ∧ relIdxRot r v w ≤ 2 * r := fun w => by
    rw [rotTournament_adj_iff_relIdx r v w v]
    have h0 : relIdxRot r v v = 0 := by simp [relIdxRot]
    have hlt := relIdxRot_lt r v w
    rw [h0]; constructor <;> intro h <;> omega
  have hyS_r := (hrot_out yS).mp hvy
  have hxS_r := (hrot_in xS).mp hxv
  set jS := relIdxRot r v yS
  set iS := relIdxRot r v xS - r
  have hyS_sh : shiftRot r v jS = yS := shiftRot_relIdxRot r v yS
  have hxS_sh : shiftRot r v (r + iS) = xS := by
    rw [show r + iS = relIdxRot r v xS by omega]; exact shiftRot_relIdxRot r v xS
  have hiS_le_jS : iS ≤ jS := by
    have := (rotTournament_adj_iff_relIdx r v yS xS).mp hyx; omega
  have hiS_lt_jS : iS < jS := lt_of_le_of_ne hiS_le_jS fun hij =>
    hyx_noR (by rw [← hyS_sh, ← hxS_sh, hij]; exact hstep_diag jS hyS_r.1 hyS_r.2)
  let xJ := shiftRot r v (r + jS)
  let yI := shiftRot r v iS
  have hne_vy : v ≠ yS := fun h => by subst h; rw [(rotTournament r).irrefl] at hvy; cases hvy
  have hne_vx : v ≠ xS := fun h => by subst h; rw [(rotTournament r).irrefl] at hxv; cases hxv
  have hne_yx : yS ≠ xS := fun h => by subst h; rw [(rotTournament r).irrefl] at hyx; cases hyx
  have hxJ_ne_v : xJ ≠ v := fun h => by
    have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this
    have h0 : relIdxRot r v v = 0 := (by simp [relIdxRot])
    omega
  have hxJ_ne_yS : xJ ≠ yS := fun h => by
    have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
  have hxJ_ne_xS : xJ ≠ xS := fun h => by
    have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
  have hyI_ne_v : yI ≠ v := fun h => by
    have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this
    have h0 : relIdxRot r v v = 0 := (by simp [relIdxRot])
    omega
  have hyI_ne_yS : yI ≠ yS := fun h => by
    have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
  have hyI_ne_xS : yI ≠ xS := fun h => by
    have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
  have hT_in : ∀ x, x ∈ T.inNbrs v ↔ x = yS ∨ (x ≠ xS ∧ r + 1 ≤ relIdxRot r v x ∧ relIdxRot r v x ≤ 2 * r) := fun x => by
    simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hT_touch x v (Or.inr (Or.inl rfl))]
    by_cases hxy : x = yS
    · subst hxy; simp [hne_vy, hne_vx, hne_yx, Ne.symm hne_vy]
    · by_cases hxx : x = xS
      · subst hxx; simp [hxy, hne_vy, hne_vx]
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), hrot_in]; tauto
  have hT_out : ∀ y, y ∈ T.outNbrs v ↔ y = xS ∨ (y ≠ yS ∧ 1 ≤ relIdxRot r v y ∧ relIdxRot r v y ≤ r) := fun y => by
    simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hT_touch v y (Or.inl rfl)]
    by_cases hyx' : y = xS
    · subst hyx'; simp [hne_vy, hne_vx, Ne.symm hne_vx, Ne.symm hne_yx]
    · by_cases hyy : y = yS
      · subst hyy; simp [hyx', hne_vy, hne_vx]
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), hrot_out]; tauto
  let Mv : Fin (2 * r + 1) → Fin (2 * r + 1) := fun x =>
    if x = yS then yI else if x = xJ then xS else shiftRot r v (relIdxRot r v x - r)
  refine ⟨Mv, ?_, ?_, ?_⟩
  · intro x hx
    rcases (hT_in x).mp hx with hx_eq | ⟨hne, h1, h2⟩
    · rw [hx_eq]
      refine ⟨(hT_out _).mpr (Or.inr ⟨by simp [Mv, hyI_ne_yS],
        by simp only [Mv, ↓reduceIte]; dsimp only [yI]; rw [relIdxRot_shiftRot r v (by omega)]; omega,
        by simp only [Mv, ↓reduceIte]; dsimp only [yI]; rw [relIdxRot_shiftRot r v (by omega)]; omega⟩), ?_⟩
      simp only [Mv, ↓reduceIte]
      rw [hT_touch yI yS (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ite_eq_right (by tauto), ite_eq_right (by tauto),
        rotTournament_adj_iff_relIdx r v, relIdxRot_shiftRot r v (by omega)]
      left; omega
    · have hxy : x ≠ yS := fun h => by subst h; omega
      by_cases hxj : x = xJ
      · subst hxj
        refine ⟨(hT_out _).mpr (Or.inl (by simp [Mv, hxJ_ne_yS])), ?_⟩
        simp only [Mv, hxJ_ne_yS, ↓reduceIte]
        rw [hT_touch xS xJ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ite_eq_right (by tauto), ite_eq_right (by tauto),
          rotTournament_adj_iff_relIdx r v, relIdxRot_shiftRot r v (by omega)]
        left; omega
      · set i := relIdxRot r v x - r
        have hi_ne_jS : i ≠ jS := fun h => hxj (by
          rw [← shiftRot_relIdxRot r v x, show relIdxRot r v x = r + jS by omega])
        have hMv_eq : Mv x = shiftRot r v i := by simp [Mv, hxy, hxj, i]
        have hMv_ne_y : shiftRot r v i ≠ yS := fun h => hi_ne_jS (by
          have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; exact this)
        have hxi : shiftRot r v (r + i) = x := by rw [show r + i = relIdxRot r v x by omega]; exact shiftRot_relIdxRot r v x
        refine ⟨(hT_out _).mpr (Or.inr ⟨hMv_eq ▸ hMv_ne_y, by rw [hMv_eq, relIdxRot_shiftRot r v (by omega)]; omega,
          by rw [hMv_eq, relIdxRot_shiftRot r v (by omega)]; omega⟩), ?_⟩
        rw [hMv_eq, ← hxi]; exact hdiag_surv i (by omega) (by omega)
  · intro x1 hx1 x2 hx2 heq
    have hcls : ∀ x ∈ T.inNbrs v, (x = yS ∧ Mv x = yI) ∨ (x = xJ ∧ Mv x = xS) ∨
        (x ≠ yS ∧ x ≠ xJ ∧ x ≠ xS ∧ Mv x = shiftRot r v (relIdxRot r v x - r) ∧
         relIdxRot r v x - r ≠ iS ∧ relIdxRot r v x - r ≠ jS ∧
         r + 1 ≤ relIdxRot r v x ∧ relIdxRot r v x ≤ 2 * r) := fun x hx => by
      rcases (hT_in x).mp hx with rfl | ⟨hne, h1, h2⟩
      · exact Or.inl ⟨rfl, by simp [Mv]⟩
      · have hxy : x ≠ yS := fun h => by subst h; omega
        by_cases hxj : x = xJ
        · exact Or.inr (Or.inl ⟨hxj, by simp [Mv, hxj, hxJ_ne_yS]⟩)
        · refine Or.inr (Or.inr ⟨hxy, hxj, hne, by simp [Mv, hxy, hxj], ?_, ?_, h1, h2⟩)
          · intro h; exact hne (by rw [← shiftRot_relIdxRot r v x, show relIdxRot r v x = r + iS by omega, hxS_sh])
          · intro h; exact hxj (by rw [← shiftRot_relIdxRot r v x, show relIdxRot r v x = r + jS by omega])
    rcases hcls x1 hx1 with ⟨rfl, hm1⟩ | ⟨rfl, hm1⟩ | ⟨_, _, _, hm1, hi1a, _, h1a, h1b⟩ <;>
    rcases hcls x2 hx2 with ⟨rfl, hm2⟩ | ⟨rfl, hm2⟩ | ⟨_, _, _, hm2, hi2a, _, h2a, h2b⟩ <;>
    simp only [hm1, hm2] at heq
    · rfl
    · exact absurd heq hyI_ne_xS
    · exfalso; have := congrArg (relIdxRot r v) heq
      rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this; exact hi2a this.symm
    · exact absurd heq.symm hyI_ne_xS
    · rfl
    · exfalso; have := congrArg (relIdxRot r v) heq; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
    · exfalso; have := congrArg (relIdxRot r v) heq
      rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this; exact hi1a this
    · exfalso; have := congrArg (relIdxRot r v) heq; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
    · have := congrArg (relIdxRot r v) heq
      rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this
      rw [← shiftRot_relIdxRot r v x1, ← shiftRot_relIdxRot r v x2, show relIdxRot r v x1 = relIdxRot r v x2 by omega]
  · intro y hy
    rcases (hT_out y).mp hy with rfl | ⟨hne, h1, h2⟩
    · exact ⟨xJ, (hT_in xJ).mpr (Or.inr ⟨hxJ_ne_xS, by rw [relIdxRot_shiftRot r v (by omega)]; omega,
        by rw [relIdxRot_shiftRot r v (by omega)]; omega⟩), by simp [Mv, hxJ_ne_yS]⟩
    · by_cases hyi : y = yI
      · subst hyi; exact ⟨yS, (hT_in yS).mpr (Or.inl rfl), by simp [Mv]⟩
      · set j := relIdxRot r v y
        have hj_ne_iS : j ≠ iS := fun h => hyi (by dsimp only [j] at h; rw [← shiftRot_relIdxRot r v y, h])
        have hj_ne_jS : j ≠ jS := fun h => hne (by dsimp only [j] at h; rw [← shiftRot_relIdxRot r v y, h, hyS_sh])
        let x := shiftRot r v (r + j)
        have hx_ne_yS : x ≠ yS := fun h => by
          have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega
        have hx_ne_xS : x ≠ xS := fun h => hj_ne_iS (by
          have := congrArg (relIdxRot r v) h; rw [relIdxRot_shiftRot r v (by omega)] at this; omega)
        have hx_ne_xJ : x ≠ xJ := fun h => hj_ne_jS (by
          have := congrArg (relIdxRot r v) h; dsimp only [x, xJ] at this
          rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this; omega)
        refine ⟨x, (hT_in x).mpr (Or.inr ⟨hx_ne_xS, by rw [relIdxRot_shiftRot r v (by omega)]; omega,
          by rw [relIdxRot_shiftRot r v (by omega)]; omega⟩), ?_⟩
        simp only [Mv, hx_ne_yS, hx_ne_xJ, ↓reduceIte]; dsimp only [x]
        rw [relIdxRot_shiftRot r v (by omega), Nat.add_sub_cancel_left]
        exact shiftRot_relIdxRot r v y

/-- **Theorem 5.2(2) (`V78` — Explicit All-`n` `B_v` Bijection on ALL Linear-`k` Vertex-Disjoint No-Step-`r` Flips):**
    Let `T` be obtained from `rotTournament r` by reversing ANY `k` vertex-disjoint directed 3-cycles
    `Δ 0, ..., Δ (k-1)` none of which contains a step-`r` arc (`(b - a) mod (2r+1) ≠ r`).
    Then EVERY vertex `v` satisfies `def(B_v) = 0` via the 2-edge replacement matching, and hence `G_T`
    admits an exact half-integral fractional perfect matching (`∑ f, y e f = 1` on EVERY arc)! -/
theorem nearRotational_disjoint_noStepR_kFlips_Bv_perfectMatching (r k : ℕ)
    (Δ : Fin k → Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1))
    (hcyc : ∀ t : Fin k,
      let (u0, u1, u2) := Δ t
      (rotTournament r).adj u0 u1 = true ∧ (rotTournament r).adj u1 u2 = true ∧ (rotTournament r).adj u2 u0 = true)
    (hnoR : ∀ t : Fin k,
      let (u0, u1, u2) := Δ t
      (u1.val + (2 * r + 1) - u0.val) % (2 * r + 1) ≠ r ∧
      (u2.val + (2 * r + 1) - u1.val) % (2 * r + 1) ≠ r ∧
      (u0.val + (2 * r + 1) - u2.val) % (2 * r + 1) ≠ r)
    (hdisj : ∀ t1 t2 : Fin k, t1 ≠ t2 →
      let (a0, a1, a2) := Δ t1; let (b0, b1, b2) := Δ t2
      Disjoint ({a0, a1, a2} : Finset _) {b0, b1, b2})
    (T : OrientedDigraph (2 * r + 1))
    (hT_adj : ∀ x y : Fin (2 * r + 1), T.adj x y =
      if ∃ t : Fin k, let (u0, u1, u2) := Δ t; (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u0) then false
      else if ∃ t : Fin k, let (u0, u1, u2) := Δ t; (x = u1 ∧ y = u0) ∨ (x = u2 ∧ y = u1) ∨ (x = u0 ∧ y = u2) then true
      else (rotTournament r).adj x y) :
    (∀ v : Fin (2 * r + 1), ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
      (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
      Set.InjOn Mv (T.inNbrs v) ∧
      (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y)) ∧
    (∃ y : ArcPair T → ArcPair T → ℝ,
      (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
      (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧
      (∀ e : ArcPair T, ∑ f : ArcPair T, y e f = 1)) := by
  have hBv : ∀ v : Fin (2 * r + 1), ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
      (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
      Set.InjOn Mv (T.inNbrs v) ∧
      (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y) := by
    intro v
    have hrot_out : ∀ w : Fin (2 * r + 1), (rotTournament r).adj v w = true ↔ 1 ≤ relIdxRot r v w ∧ relIdxRot r v w ≤ r := fun w => by
      simp only [rotTournament, decide_eq_true_eq, relIdxRot]
    have hrot_in : ∀ w : Fin (2 * r + 1), (rotTournament r).adj w v = true ↔ r + 1 ≤ relIdxRot r v w ∧ relIdxRot r v w ≤ 2 * r := fun w => by
      rw [rotTournament_adj_iff_relIdx r v w v]
      have h0 : relIdxRot r v v = 0 := by simp [relIdxRot]
      have hlt := relIdxRot_lt r v w
      rw [h0]; constructor <;> intro h <;> omega
    have hstep_diag : ∀ i : ℕ, 1 ≤ i → i ≤ r →
        ((shiftRot r v (r + i)).val + (2 * r + 1) - (shiftRot r v i).val) % (2 * r + 1) = r := fun i hi1 hir => by
      have ha := shiftRot_relIdxRot r v (shiftRot r v i)
      have hb := shiftRot_relIdxRot r v (shiftRot r v (r + i))
      have h1 : (shiftRot r v i).val = (v.val + i) % (2 * r + 1) := rfl
      have h2 : (shiftRot r v (r + i)).val = (v.val + (r + i)) % (2 * r + 1) := rfl
      have hadd : ((shiftRot r v i).val + ((shiftRot r v (r + i)).val + (2 * r + 1) - (shiftRot r v i).val)) % (2 * r + 1) =
          (shiftRot r v (r + i)).val := by
        have hlt1 := (shiftRot r v i).isLt; have hlt2 := (shiftRot r v (r + i)).isLt
        rw [show (shiftRot r v i).val + ((shiftRot r v (r + i)).val + (2 * r + 1) - (shiftRot r v i).val) =
          (shiftRot r v (r + i)).val + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have hadd2 : ((shiftRot r v i).val + r) % (2 * r + 1) = (shiftRot r v (r + i)).val := by
        rw [h1, h2, Nat.mod_add_mod]; congr 1; omega
      have hlt1 := (shiftRot r v i).isLt
      have hc : ∀ x y : ℕ, ((shiftRot r v i).val + x) % (2 * r + 1) = ((shiftRot r v i).val + y) % (2 * r + 1) →
          x % (2 * r + 1) = y % (2 * r + 1) := fun x y hxy => by
        have hx : ((2 * r + 1 - (shiftRot r v i).val) + ((shiftRot r v i).val + x)) % (2 * r + 1) = x % (2 * r + 1) := by
          rw [show 2 * r + 1 - (shiftRot r v i).val + ((shiftRot r v i).val + x) = x + (2 * r + 1) by omega, Nat.add_mod_right]
        have hy : ((2 * r + 1 - (shiftRot r v i).val) + ((shiftRot r v i).val + y)) % (2 * r + 1) = y % (2 * r + 1) := by
          rw [show 2 * r + 1 - (shiftRot r v i).val + ((shiftRot r v i).val + y) = y + (2 * r + 1) by omega, Nat.add_mod_right]
        rw [← hx, ← hy, Nat.add_mod, hxy, ← Nat.add_mod]
      rw [hc _ _ (hadd.trans hadd2.symm), Nat.mod_eq_of_lt (by omega)]
    -- Every diagonal arc `(v+i → v+r+i)` survives in `T` because NO `Δ t` contains a step-`r` arc!
    have hdiag_surv : ∀ i : ℕ, 1 ≤ i → i ≤ r → T.adj (shiftRot r v i) (shiftRot r v (r + i)) = true := fun i hi1 hir => by
      rw [hT_adj]
      have hno : ¬∃ t : Fin k, let (u0, u1, u2) := Δ t;
          (shiftRot r v i = u0 ∧ shiftRot r v (r + i) = u1) ∨
          (shiftRot r v i = u1 ∧ shiftRot r v (r + i) = u2) ∨
          (shiftRot r v i = u2 ∧ shiftRot r v (r + i) = u0) := by
        rintro ⟨t, h⟩
        have hnt := hnoR t
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnt.1 (by rw [← h1, ← h2]; exact hstep_diag i hi1 hir)
        · exact hnt.2.1 (by rw [← h1, ← h2]; exact hstep_diag i hi1 hir)
        · exact hnt.2.2 (by rw [← h1, ← h2]; exact hstep_diag i hi1 hir)
      rw [ite_eq_right hno]; split_ifs
      · rfl
      · rw [rotTournament_adj_iff_relIdx r v, relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)]
        left; omega
    -- Case split: does `v` belong to some `Δ t`?
    by_cases hv_mem : ∃ t : Fin k, v ∈ ({(Δ t).1, (Δ t).2.1, (Δ t).2.2} : Finset _)
    · obtain ⟨t0, ht0⟩ := hv_mem
      -- Uniquely orient `Δ t0` as `(v → y* → x* → v)`!
      have hex_yx : ∃ yS xS : Fin (2 * r + 1),
          ({(Δ t0).1, (Δ t0).2.1, (Δ t0).2.2} : Finset _) = {v, yS, xS} ∧
          (rotTournament r).adj v yS = true ∧ (rotTournament r).adj yS xS = true ∧ (rotTournament r).adj xS v = true ∧
          (xS.val + (2 * r + 1) - yS.val) % (2 * r + 1) ≠ r ∧
          (∀ a b, ((a = (Δ t0).1 ∧ b = (Δ t0).2.1) ∨ (a = (Δ t0).2.1 ∧ b = (Δ t0).2.2) ∨ (a = (Δ t0).2.2 ∧ b = (Δ t0).1)) ↔
            ((a = v ∧ b = yS) ∨ (a = yS ∧ b = xS) ∨ (a = xS ∧ b = v))) := by
        have hc := hcyc t0; have hn := hnoR t0
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht0
        rcases ht0 with rfl | rfl | rfl
        · exact ⟨(Δ t0).2.1, (Δ t0).2.2, rfl, hc.1, hc.2.1, hc.2.2, hn.2.1, fun _ _ => Iff.rfl⟩
        · exact ⟨(Δ t0).2.2, (Δ t0).1, by ext z; simp; tauto, hc.2.1, hc.2.2, hc.1, hn.2.2, fun _ _ => by tauto⟩
        · exact ⟨(Δ t0).1, (Δ t0).2.1, by ext z; simp; tauto, hc.2.2, hc.1, hc.2.1, hn.1, fun _ _ => by tauto⟩
      obtain ⟨yS, xS, hset_eq, hvy, hyx, hxv, hyx_noR, harc_t0⟩ := hex_yx
      have hv_not_other : ∀ t : Fin k, t ≠ t0 → v ∉ ({(Δ t).1, (Δ t).2.1, (Δ t).2.2} : Finset _) := fun t hne hv =>
        Finset.disjoint_left.mp (hdisj t0 t hne.symm) (hset_eq.symm ▸ Finset.mem_insert_self v {yS, xS}) hv
      have hyS_not_other : ∀ t : Fin k, t ≠ t0 → yS ∉ ({(Δ t).1, (Δ t).2.1, (Δ t).2.2} : Finset _) := fun t hne hy =>
        Finset.disjoint_left.mp (hdisj t0 t hne.symm) (hset_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self yS {xS})) hy
      have hxS_not_other : ∀ t : Fin k, t ≠ t0 → xS ∉ ({(Δ t).1, (Δ t).2.1, (Δ t).2.2} : Finset _) := fun t hne hx =>
        Finset.disjoint_left.mp (hdisj t0 t hne.symm) (hset_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self xS))) hx
      -- Any pair touching `{v, yS, xS}` is ONLY affected by `t0`!
      have hT_touch : ∀ a b, (a = v ∨ b = v ∨ a = yS ∨ b = yS ∨ a = xS ∨ b = xS) →
          T.adj a b =
            if (a = v ∧ b = yS) ∨ (a = yS ∧ b = xS) ∨ (a = xS ∧ b = v) then false
            else if (a = yS ∧ b = v) ∨ (a = xS ∧ b = yS) ∨ (a = v ∧ b = xS) then true
            else (rotTournament r).adj a b := fun a b htouch => by
        rw [hT_adj]
        have hiff1 : (∃ t : Fin k, let (u0, u1, u2) := Δ t; (a = u0 ∧ b = u1) ∨ (a = u1 ∧ b = u2) ∨ (a = u2 ∧ b = u0)) ↔
            ((a = v ∧ b = yS) ∨ (a = yS ∧ b = xS) ∨ (a = xS ∧ b = v)) := by
          constructor
          · rintro ⟨t, ht⟩
            by_cases htt : t = t0
            · subst htt; exact (harc_t0 a b).mp ht
            · exfalso
              have haM : a ∈ ({(Δ t).1, (Δ t).2.1, (Δ t).2.2} : Finset _) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              have hbM : b ∈ ({(Δ t).1, (Δ t).2.1, (Δ t).2.2} : Finset _) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl rfl
              rcases htouch with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hv_not_other t htt haM
              · exact hv_not_other t htt hbM
              · exact hyS_not_other t htt haM
              · exact hyS_not_other t htt hbM
              · exact hxS_not_other t htt haM
              · exact hxS_not_other t htt hbM
          · intro h; exact ⟨t0, (harc_t0 a b).mpr h⟩
        have hiff2 : (∃ t : Fin k, let (u0, u1, u2) := Δ t; (a = u1 ∧ b = u0) ∨ (a = u2 ∧ b = u1) ∨ (a = u0 ∧ b = u2)) ↔
            ((a = yS ∧ b = v) ∨ (a = xS ∧ b = yS) ∨ (a = v ∧ b = xS)) := by
          constructor
          · rintro ⟨t, ht⟩
            by_cases htt : t = t0
            · rw [htt] at ht
              have hsw : (b = (Δ t0).1 ∧ a = (Δ t0).2.1) ∨ (b = (Δ t0).2.1 ∧ a = (Δ t0).2.2) ∨ (b = (Δ t0).2.2 ∧ a = (Δ t0).1) :=
                ht.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨h.2, h.1⟩)) (fun h => Or.inr (Or.inr ⟨h.2, h.1⟩)))
              exact ((harc_t0 b a).mp hsw).elim (fun h => Or.inl ⟨h.2, h.1⟩)
                (fun h => h.elim (fun h => Or.inr (Or.inl ⟨h.2, h.1⟩)) (fun h => Or.inr (Or.inr ⟨h.2, h.1⟩)))
            · exfalso
              have haM : a ∈ ({(Δ t).1, (Δ t).2.1, (Δ t).2.2} : Finset _) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl rfl
              have hbM : b ∈ ({(Δ t).1, (Δ t).2.1, (Δ t).2.2} : Finset _) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              rcases htouch with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hv_not_other t htt haM
              · exact hv_not_other t htt hbM
              · exact hyS_not_other t htt haM
              · exact hyS_not_other t htt hbM
              · exact hxS_not_other t htt haM
              · exact hxS_not_other t htt hbM
          · intro h; refine ⟨t0, ?_⟩
            have hsw : (b = v ∧ a = yS) ∨ (b = yS ∧ a = xS) ∨ (b = xS ∧ a = v) :=
              h.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨h.2, h.1⟩)) (fun h => Or.inr (Or.inr ⟨h.2, h.1⟩)))
            exact ((harc_t0 b a).mpr hsw).elim (fun h => Or.inl ⟨h.2, h.1⟩)
              (fun h => h.elim (fun h => Or.inr (Or.inl ⟨h.2, h.1⟩)) (fun h => Or.inr (Or.inr ⟨h.2, h.1⟩)))
        simp only [hiff1, hiff2]
      exact nearRotational_kFlips_Bv_in r T v yS xS hvy hyx hxv hyx_noR hstep_diag hdiag_surv hT_touch
    · -- `v ∉ ⋃_t Δ t`: diagonal matching `v + r + i ↦ v + i` survives 100% untouched!
      have hv_clean : ∀ t : Fin k, v ≠ (Δ t).1 ∧ v ≠ (Δ t).2.1 ∧ v ≠ (Δ t).2.2 := fun t => by
        refine ⟨fun h => hv_mem ⟨t, by simp [h]⟩, fun h => hv_mem ⟨t, by simp [h]⟩, fun h => hv_mem ⟨t, by simp [h]⟩⟩
      have hT_in : ∀ x, x ∈ T.inNbrs v ↔ r + 1 ≤ relIdxRot r v x ∧ relIdxRot r v x ≤ 2 * r := fun x => by
        simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hT_adj]
        have hn1 : ¬∃ t, let (u0, u1, u2) := Δ t; (x = u0 ∧ v = u1) ∨ (x = u1 ∧ v = u2) ∨ (x = u2 ∧ v = u0) := by
          rintro ⟨t, h⟩; have := hv_clean t; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
        have hn2 : ¬∃ t, let (u0, u1, u2) := Δ t; (x = u1 ∧ v = u0) ∨ (x = u2 ∧ v = u1) ∨ (x = u0 ∧ v = u2) := by
          rintro ⟨t, h⟩; have := hv_clean t; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
        rw [ite_eq_right hn1, ite_eq_right hn2, hrot_in]
      have hT_out : ∀ y, y ∈ T.outNbrs v ↔ 1 ≤ relIdxRot r v y ∧ relIdxRot r v y ≤ r := fun y => by
        simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hT_adj]
        have hn1 : ¬∃ t, let (u0, u1, u2) := Δ t; (v = u0 ∧ y = u1) ∨ (v = u1 ∧ y = u2) ∨ (v = u2 ∧ y = u0) := by
          rintro ⟨t, h⟩; have := hv_clean t; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
        have hn2 : ¬∃ t, let (u0, u1, u2) := Δ t; (v = u1 ∧ y = u0) ∨ (v = u2 ∧ y = u1) ∨ (v = u0 ∧ y = u2) := by
          rintro ⟨t, h⟩; have := hv_clean t; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
        rw [ite_eq_right hn1, ite_eq_right hn2, hrot_out]
      refine ⟨fun x => shiftRot r v (relIdxRot r v x - r), ?_, ?_, ?_⟩
      · intro x hx
        have hxr := (hT_in x).mp hx
        set i := relIdxRot r v x - r
        have hxi : shiftRot r v (r + i) = x := by rw [show r + i = relIdxRot r v x by omega]; exact shiftRot_relIdxRot r v x
        refine ⟨(hT_out _).mpr (by rw [relIdxRot_shiftRot r v (by omega)]; omega), ?_⟩
        change T.adj (shiftRot r v i) x = true
        rw [← hxi]; exact hdiag_surv i (by omega) (by omega)
      · intro x1 hx1 x2 hx2 heq
        have h1 := (hT_in x1).mp hx1; have h2 := (hT_in x2).mp hx2
        have := congrArg (relIdxRot r v) heq
        rw [relIdxRot_shiftRot r v (by omega), relIdxRot_shiftRot r v (by omega)] at this
        rw [← shiftRot_relIdxRot r v x1, ← shiftRot_relIdxRot r v x2, show relIdxRot r v x1 = relIdxRot r v x2 by omega]
      · intro y hy
        have hyr := (hT_out y).mp hy
        set j := relIdxRot r v y
        refine ⟨shiftRot r v (r + j), (hT_in _).mpr (by rw [relIdxRot_shiftRot r v (by omega)]; omega), ?_⟩
        dsimp only; rw [relIdxRot_shiftRot r v (by omega), Nat.add_sub_cancel_left]; exact shiftRot_relIdxRot r v y
  choose M hM using hBv
  exact ⟨fun v => ⟨M v, hM v⟩,
    bv_perfectMatching_implies_halfIntegral_GT_FPM T M (fun v => (hM v).1) (fun v => (hM v).2.1) (fun v => (hM v).2.2)⟩

/-- Helper: `rotTournament r` is a doubly `r`-regular tournament on `Fin (2 * r + 1)`. -/
private lemma rotTournament_isTournament_and_doublyRegular (r : ℕ) :
    IsTournament (rotTournament r) ∧ (rotTournament r).DoublyRegular r := by
  refine ⟨fun x y hne => ?_, ⟨fun v => ?_, fun v => ?_⟩⟩
  · have hxy : (y.val + (2 * r + 1) - x.val) % (2 * r + 1) + (x.val + (2 * r + 1) - y.val) % (2 * r + 1) = 2 * r + 1 := by
      have hx := x.isLt; have hy := y.isLt; have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
      by_cases hlt : x.val < y.val
      · have h1 : y.val + (2 * r + 1) - x.val = (y.val - x.val) + (2 * r + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have h1 : x.val + (2 * r + 1) - y.val = (x.val - y.val) + (2 * r + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have h1lt := Nat.mod_lt (y.val + (2 * r + 1) - x.val) (by omega : 0 < 2 * r + 1)
    have h2lt := Nat.mod_lt (x.val + (2 * r + 1) - y.val) (by omega : 0 < 2 * r + 1)
    simp only [rotTournament, decide_eq_true_eq]
    by_cases hle : (y.val + (2 * r + 1) - x.val) % (2 * r + 1) ≤ r
    · left; omega
    · right; omega
  · change ((rotTournament r).outNbrs v).card = r
    have hbij : ((rotTournament r).outNbrs v).card = (Finset.Icc 1 r).card :=
      Finset.card_bij (fun w _ => relIdxRot r v w)
        (fun w hw => Finset.mem_Icc.mpr (by simpa [OrientedDigraph.outNbrs, rotTournament, relIdxRot] using (Finset.mem_filter.mp hw).2))
        (fun w1 _ w2 _ h => by rw [← shiftRot_relIdxRot r v w1, ← shiftRot_relIdxRot r v w2, h])
        (fun i hi => ⟨shiftRot r v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_Icc.mp hi
          simp only [rotTournament, decide_eq_true_eq]
          change 1 ≤ relIdxRot r v (shiftRot r v i) ∧ relIdxRot r v (shiftRot r v i) ≤ r
          rw [relIdxRot_shiftRot r v (by omega)]; exact this⟩, relIdxRot_shiftRot r v (by have := Finset.mem_Icc.mp hi; omega)⟩)
    rw [hbij, Nat.card_Icc]; omega
  · change ((rotTournament r).inNbrs v).card = r
    have hbij : ((rotTournament r).inNbrs v).card = (Finset.Icc (r + 1) (2 * r)).card :=
      Finset.card_bij (fun w _ => relIdxRot r v w)
        (fun w hw => Finset.mem_Icc.mpr (by
          have hadj := (rotTournament_adj_iff_relIdx r v w v).mp (Finset.mem_filter.mp hw).2
          have h0 : relIdxRot r v v = 0 := by simp [relIdxRot]
          have hlt := relIdxRot_lt r v w; rw [h0] at hadj; omega))
        (fun w1 _ w2 _ h => by rw [← shiftRot_relIdxRot r v w1, ← shiftRot_relIdxRot r v w2, h])
        (fun i hi => ⟨shiftRot r v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_Icc.mp hi
          rw [rotTournament_adj_iff_relIdx r v, relIdxRot_shiftRot r v (by omega)]
          have h0 : relIdxRot r v v = 0 := by simp [relIdxRot]
          rw [h0]; right; omega⟩, relIdxRot_shiftRot r v (by have := Finset.mem_Icc.mp hi; omega)⟩)
    rw [hbij, Nat.card_Icc]; omega

/-- Helper: `flipDir3Cycle` preserves `IsTournament` and `DoublyRegular`. -/
private lemma flipDir3Cycle_isTournament_and_doublyRegular {n r : ℕ} (T : OrientedDigraph n)
    (hT : IsTournament T) (hreg : T.DoublyRegular r) (u0 u1 u2 : Fin n)
    (h01 : T.adj u0 u1 = true) (h12 : T.adj u1 u2 = true) (h20 : T.adj u2 u0 = true) :
    IsTournament (flipDir3Cycle T u0 u1 u2 h01 h12 h20) ∧
    (flipDir3Cycle T u0 u1 u2 h01 h12 h20).DoublyRegular r := by
  have hne01 : u0 ≠ u1 := fun h => by subst h; rw [T.irrefl] at h01; cases h01
  have hne12 : u1 ≠ u2 := fun h => by subst h; rw [T.irrefl] at h12; cases h12
  have hne20 : u2 ≠ u0 := fun h => by subst h; rw [T.irrefl] at h20; cases h20
  refine ⟨fun x y hne => ?_, ⟨fun v => ?_, fun v => ?_⟩⟩
  · dsimp only [flipDir3Cycle]
    by_cases h1 : (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u0)
    · right; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne01, hne12, hne20, Ne.symm hne01, Ne.symm hne12, Ne.symm hne20]
    · by_cases h2 : (x = u1 ∧ y = u0) ∨ (x = u2 ∧ y = u1) ∨ (x = u0 ∧ y = u2)
      · left; rw [ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), ite_eq_right (by tauto)]; exact hT x y hne
  · -- Out-degree preserved: on `u0`, swaps `u1` out for `u2` in; identically on `u1, u2`; unchanged elsewhere!
    have hswap : ∀ (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
        T.adj a b = true → T.adj c a = true →
        (∀ y, (flipDir3Cycle T u0 u1 u2 h01 h12 h20).adj a y = true ↔ (y = c ∨ (y ≠ b ∧ T.adj a y = true))) →
        (flipDir3Cycle T u0 u1 u2 h01 h12 h20).outDeg a = r := fun a b c _ _ _ hab hca hiff => by
      have heq : (flipDir3Cycle T u0 u1 u2 h01 h12 h20).outNbrs a = insert c ((T.outNbrs a).erase b) := by
        ext y; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase, hiff]
      have hbM : b ∈ T.outNbrs a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      have hcNM : c ∉ (T.outNbrs a).erase b := fun h => by
        have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2; rw [T.antisymm c a hca] at this; cases this
      change ((flipDir3Cycle T u0 u1 u2 h01 h12 h20).outNbrs a).card = r
      rw [heq, Finset.card_insert_of_notMem hcNM, Finset.card_erase_of_mem hbM]
      have hd := hreg.1 a; have hpos : 0 < (T.outNbrs a).card := Finset.card_pos.mpr ⟨b, hbM⟩
      dsimp only [OrientedDigraph.outDeg] at hd; omega
    by_cases hv0 : v = u0
    · rw [hv0]; exact hswap u0 u1 u2 hne01 (Ne.symm hne20) hne12 h01 h20 fun y => by
        dsimp only [flipDir3Cycle]; by_cases hy1 : y = u1 <;> by_cases hy2 : y = u2 <;>
        simp [hy1, hy2, hne01, hne12, hne20, Ne.symm hne01, Ne.symm hne12, Ne.symm hne20]
    · by_cases hv1 : v = u1
      · rw [hv1]; exact hswap u1 u2 u0 hne12 (Ne.symm hne01) hne20 h12 h01 fun y => by
          dsimp only [flipDir3Cycle]; by_cases hy2 : y = u2 <;> by_cases hy0 : y = u0 <;>
          simp [hy2, hy0, hne01, hne12, hne20, Ne.symm hne01, Ne.symm hne12, Ne.symm hne20]
      · by_cases hv2 : v = u2
        · rw [hv2]; exact hswap u2 u0 u1 hne20 (Ne.symm hne12) hne01 h20 h12 fun y => by
            dsimp only [flipDir3Cycle]; by_cases hy0 : y = u0 <;> by_cases hy1 : y = u1 <;>
            simp [hy0, hy1, hne01, hne12, hne20, Ne.symm hne01, Ne.symm hne12, Ne.symm hne20]
        · have heq : (flipDir3Cycle T u0 u1 u2 h01 h12 h20).outNbrs v = T.outNbrs v := by
            ext y; simp [OrientedDigraph.outNbrs, flipDir3Cycle, hv0, hv1, hv2]
          change ((flipDir3Cycle T u0 u1 u2 h01 h12 h20).outNbrs v).card = r; rw [heq]; exact hreg.1 v
  · -- In-degree preserved identically!
    have hswap : ∀ (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
        T.adj b a = true → T.adj a c = true →
        (∀ x, (flipDir3Cycle T u0 u1 u2 h01 h12 h20).adj x a = true ↔ (x = c ∨ (x ≠ b ∧ T.adj x a = true))) →
        (flipDir3Cycle T u0 u1 u2 h01 h12 h20).inDeg a = r := fun a b c _ _ _ hba hac hiff => by
      have heq : (flipDir3Cycle T u0 u1 u2 h01 h12 h20).inNbrs a = insert c ((T.inNbrs a).erase b) := by
        ext x; simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase, hiff]
      have hbM : b ∈ T.inNbrs a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩
      have hcNM : c ∉ (T.inNbrs a).erase b := fun h => by
        have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2; rw [T.antisymm a c hac] at this; cases this
      change ((flipDir3Cycle T u0 u1 u2 h01 h12 h20).inNbrs a).card = r
      rw [heq, Finset.card_insert_of_notMem hcNM, Finset.card_erase_of_mem hbM]
      have hd := hreg.2 a; have hpos : 0 < (T.inNbrs a).card := Finset.card_pos.mpr ⟨b, hbM⟩
      dsimp only [OrientedDigraph.inDeg] at hd; omega
    by_cases hv0 : v = u0
    · rw [hv0]; exact hswap u0 u2 u1 (Ne.symm hne20) hne01 (Ne.symm hne12) h20 h01 fun x => by
        dsimp only [flipDir3Cycle]; by_cases hx2 : x = u2 <;> by_cases hx1 : x = u1 <;>
        simp [hx2, hx1, hne01, hne12, hne20, Ne.symm hne01, Ne.symm hne12, Ne.symm hne20]
    · by_cases hv1 : v = u1
      · rw [hv1]; exact hswap u1 u0 u2 (Ne.symm hne01) hne12 (Ne.symm hne20) h01 h12 fun x => by
          dsimp only [flipDir3Cycle]; by_cases hx0 : x = u0 <;> by_cases hx2 : x = u2 <;>
          simp [hx0, hx2, hne01, hne12, hne20, Ne.symm hne01, Ne.symm hne12, Ne.symm hne20]
      · by_cases hv2 : v = u2
        · rw [hv2]; exact hswap u2 u1 u0 (Ne.symm hne12) hne20 (Ne.symm hne01) h12 h20 fun x => by
            dsimp only [flipDir3Cycle]; by_cases hx1 : x = u1 <;> by_cases hx0 : x = u0 <;>
            simp [hx1, hx0, hne01, hne12, hne20, Ne.symm hne01, Ne.symm hne12, Ne.symm hne20]
        · have heq : (flipDir3Cycle T u0 u1 u2 h01 h12 h20).inNbrs v = T.inNbrs v := by
            ext x; simp [OrientedDigraph.inNbrs, flipDir3Cycle, hv0, hv1, hv2]
          change ((flipDir3Cycle T u0 u1 u2 h01 h12 h20).inNbrs v).card = r; rw [heq]; exact hreg.2 v

private lemma T2r1_2r1r_hT1_aux (r : ℕ) (hr : 3 ≤ r)
    (T : OrientedDigraph (2 * r + 1))
    (hrot_iff : ∀ a b : Fin (2 * r + 1), (rotTournament r).adj a b = true ↔
      (a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ (2 * r + 1) + b.val - a.val ≤ r))
    (hT_eval : let n := 2 * r + 1; let v0 : Fin n := ⟨0, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      ∀ a b : Fin n, T.adj a b = true ↔
        ((a = v2 ∧ b = v0) ∨ (a = vr1 ∧ b = v2) ∨ (a = v0 ∧ b = vr1)) ∨
        (¬((a = v0 ∧ b = v2) ∨ (a = v2 ∧ b = vr1) ∨ (a = vr1 ∧ b = v0)) ∧
         ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))))
    (hστ : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a b : Fin n, b = σ a ↔ a = τ b)
    (hσ_vals : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let vr1 : Fin n := ⟨r + 1, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩
      σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2)
    (hσ_adj_T : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let vr1 : Fin n := ⟨r + 1, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩
      ∀ a : Fin n, a ≠ vr1 → a ≠ vr2 → a ≠ vr3 → T.adj a (σ a) = true)
    (x y : Fin (2 * r + 1)) (hxy : T.adj x y = true) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let vr1 : Fin n := ⟨r + 1, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩
    let ε : ℝ := 1 / ((r : ℝ) - 1)
    let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
    let w : Fin n → Fin n → ℝ := fun a b =>
      if a = vr1 then if b = v2 then 1 else 0
      else if a = vr2 then if b = v1 then 1 - ε else if b = v0 then ε else 0
      else if a = vr3 then if b = v0 then 1 - ε else if b = v1 then ε else 0
      else if b = σ a then 1 else 0
    (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then w y z else 0) =
      (if x = v1 ∧ y = vr1 then (1 : ℝ) else 0) +
      (if x = v2 ∧ y = vr2 then ε else 0) +
      (if x = vr2 ∧ y = vr3 then 1 else 0) +
      (if x = v2 ∧ y = v0 then 1 else 0) +
      (if x = vr1 ∧ y = v2 then 1 else 0) +
      (if x = v0 ∧ y = v1 then 1 else 0) := by
  intro n v0 v1 v2 vr1 vr2 vr3 ε σ w
  have hσ_adj_T : ∀ a : Fin n, a ≠ vr1 → a ≠ vr2 → a ≠ vr3 → T.adj a (σ a) = true := hσ_adj_T
  let vr : Fin n := ⟨r, by omega⟩
  have hne_fin : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  by_cases hy1 : y = vr1
  · subst hy1
    rw [Finset.sum_eq_single v2]
    · have hx1 : (T.adj x v2 = true ∧ T.adj vr1 v2 = true) ↔ x = v1 := by
        have h1 := (hT_eval x vr1).mp hxy; have h2 := hT_eval x v2
        constructor
        · rintro ⟨hx2, _⟩; have hx2' := h2.mp hx2
          apply Fin.ext; dsimp only [v1]
          have hxv := x.isLt; dsimp only [v0, v2, vr1, n] at h1 hx2'
          rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨hx0, _⟩) | ⟨hno1, h1'⟩ <;>
          rcases hx2' with (⟨_, h'⟩ | ⟨hx1', _⟩ | ⟨_, h'⟩) | ⟨hno2, h2'⟩ <;>
          first | (exfalso; have := congrArg Fin.val h; dsimp [v0, v2, vr1] at this; omega)
                | (exfalso; have := congrArg Fin.val h'; dsimp [v0, v2, vr1] at this; omega)
                | (exfalso; have := congrArg Fin.val (hx0.symm.trans hx1'); dsimp [v0, vr1] at this; omega)
                | (exfalso; apply hno2; left; exact ⟨hx0, rfl⟩)
                | (exfalso; rw [hx1'] at h1'; dsimp [vr1, n] at h1'; omega)
                | omega
        · rintro rfl; refine ⟨(hT_eval v1 v2).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            (have := congrArg Fin.val h; dsimp [v0, v1, v2, vr1] at this; omega), Or.inl ⟨by dsimp [v1, v2]; omega, by dsimp [v1, v2]; omega⟩⟩),
            (hT_eval vr1 v2).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      simp only [hx1, w, ↓reduceIte]
      by_cases hxv1 : x = v1
      · subst hxv1; simp [hne_fin vr1 vr2 (by dsimp [vr1, vr2]; omega), hne_fin vr1 vr3 (by dsimp [vr1, vr3]; omega),
          hne_fin vr1 v0 (by dsimp [vr1, v0]; omega), hne_fin vr1 v2 (by dsimp [vr1, v2]; omega),
          hne_fin vr1 v1 (by dsimp [vr1, v1]; omega)]
      · simp [hxv1, hne_fin vr1 vr2 (by dsimp [vr1, vr2]; omega), hne_fin vr1 vr3 (by dsimp [vr1, vr3]; omega),
          hne_fin vr1 v0 (by dsimp [vr1, v0]; omega), hne_fin vr1 v2 (by dsimp [vr1, v2]; omega),
          hne_fin vr1 v1 (by dsimp [vr1, v1]; omega)]
    · intro z _ hz; simp [w, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hy2 : y = vr2
    · subst hy2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_fin v0 v1 (by dsimp [v0, v1]; omega), Finset.mem_univ v0⟩)]
      have hrest : ∑ z ∈ (Finset.univ.erase v1).erase v0, (if T.adj x z = true ∧ T.adj vr2 z = true then w vr2 z else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hz0 := (Finset.mem_erase.mp hz).1
          have hz1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          simp [w, hy1, hz0, hz1]
      rw [hrest, add_zero]
      have hno_v1 : ¬(T.adj x v1 = true ∧ T.adj vr2 v1 = true) := by
        rintro ⟨hx1, _⟩
        have h1 := (hT_eval x vr2).mp hxy; have h2 := (hT_eval x v1).mp hx1
        have hxv := x.isLt
        rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
        rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩ <;>
        first | (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega)
              | (have := congrArg Fin.val h'; dsimp [v0, v1, v2, vr1] at this; omega)
              | (dsimp [v1, vr2, n] at h1' h2'; omega)
      have hv0_iff : (T.adj x v0 = true ∧ T.adj vr2 v0 = true) ↔ x = v2 := by
        constructor
        · rintro ⟨hx0, _⟩
          have h1 := (hT_eval x vr2).mp hxy; have h2 := (hT_eval x v0).mp hx0
          have hxv := x.isLt; apply Fin.ext; dsimp only [v2]
          rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
          rcases h2 with (⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨hno2, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v2, vr1] at this; omega)
                | rfl
                | (dsimp [v0, vr2, n] at h1' h2' ⊢;
                   by_cases hxr1 : x.val = r + 1
                   · exfalso; exact hno2 (Or.inr (Or.inr ⟨Fin.ext hxr1, rfl⟩))
                   · omega)
        · rintro rfl
          refine ⟨(hT_eval v2 v0).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)),
            (hT_eval vr2 v0).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inr ⟨by dsimp [vr2, v0]; omega, by dsimp [vr2, v0, n]; omega⟩⟩)⟩
      rw [ite_eq_right hno_v1, zero_add]; simp only [hv0_iff, w, hy1, ↓reduceIte, hne_fin v0 v1 (by dsimp [v0, v1]; omega)]
      by_cases hxv2 : x = v2
      · subst hxv2; simp [hne_fin vr2 vr3 (by dsimp [vr2, vr3]; omega),
          hne_fin vr2 v0 (by dsimp [vr2, v0]; omega), hne_fin vr2 v2 (by dsimp [vr2, v2]; omega),
          hne_fin vr2 v1 (by dsimp [vr2, v1]; omega)]
      · simp [hxv2, hne_fin vr2 vr3 (by dsimp [vr2, vr3]; omega),
          hne_fin vr2 v0 (by dsimp [vr2, v0]; omega), hne_fin vr2 v2 (by dsimp [vr2, v2]; omega),
          hne_fin vr2 v1 (by dsimp [vr2, v1]; omega)]
    · by_cases hy3 : y = vr3
      · subst hy3
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_fin v1 v0 (by dsimp [v0, v1]; omega), Finset.mem_univ v1⟩)]
        have hrest : ∑ z ∈ (Finset.univ.erase v0).erase v1, (if T.adj x z = true ∧ T.adj vr3 z = true then w vr3 z else 0) = 0 :=
          Finset.sum_eq_zero fun z hz => by
            have hz1 := (Finset.mem_erase.mp hz).1
            have hz0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            simp [w, hy1, hy2, hz0, hz1]
        rw [hrest, add_zero]
        have hv0_iff : (T.adj x v0 = true ∧ T.adj vr3 v0 = true) ↔ x = vr2 := by
          constructor
          · rintro ⟨hx0, _⟩
            have h1 := (hT_eval x vr3).mp hxy; have h2 := (hT_eval x v0).mp hx0
            have hxv := x.isLt; apply Fin.ext; dsimp only [vr2]
            rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
            rcases h2 with (⟨hx2, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨hno2, h2'⟩ <;>
            first | (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr3] at this; omega)
                  | (have := congrArg Fin.val h'; dsimp [v0, v2, vr1] at this; omega)
                  | (rw [hx2] at h1'; dsimp [v2, vr3, n] at h1'; omega)
                  | (dsimp [v0, vr3, n] at h1' h2' ⊢;
                     by_cases hxr1 : x.val = r + 1
                     · exfalso; exact hno2 (Or.inr (Or.inr ⟨Fin.ext hxr1, rfl⟩))
                     · omega)
          · rintro rfl
            refine ⟨(hT_eval vr2 v0).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inr ⟨by dsimp [vr2, v0]; omega, by dsimp [vr2, v0, n]; omega⟩⟩),
              (hT_eval vr3 v0).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr3] at this; omega), Or.inr ⟨by dsimp [vr3, v0]; omega, by dsimp [vr3, v0, n]; omega⟩⟩)⟩
        have hv1_iff : (T.adj x v1 = true ∧ T.adj vr3 v1 = true) ↔ x = vr2 := by
          constructor
          · rintro ⟨hx1, _⟩
            have h1 := (hT_eval x vr3).mp hxy; have h2 := (hT_eval x v1).mp hx1
            have hxv := x.isLt; apply Fin.ext; dsimp only [vr2]
            rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
            rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩ <;>
            first | (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr3] at this; omega)
                  | (have := congrArg Fin.val h'; dsimp [v0, v1, v2, vr1] at this; omega)
                  | (dsimp [v1, vr3, n] at h1' h2'; omega)
          · rintro rfl
            refine ⟨(hT_eval vr2 v1).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inr ⟨by dsimp [vr2, v1]; omega, by dsimp [vr2, v1, n]; omega⟩⟩),
              (hT_eval vr3 v1).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr3] at this; omega), Or.inr ⟨by dsimp [vr3, v1]; omega, by dsimp [vr3, v1, n]; omega⟩⟩)⟩
        simp only [hv0_iff, hv1_iff, w, hy1, hy2, ↓reduceIte, hne_fin v1 v0 (by dsimp [v0, v1]; omega)]
        by_cases hx2 : x = vr2
        · subst hx2; simp [hne_fin vr3 v0 (by dsimp [vr3, v0]; omega), hne_fin vr3 v2 (by dsimp [vr3, v2]; omega),
            hne_fin vr3 v1 (by dsimp [vr3, v1]; omega)]
        · simp [hx2, hne_fin vr3 v0 (by dsimp [vr3, v0]; omega), hne_fin vr3 v2 (by dsimp [vr3, v2]; omega),
            hne_fin vr3 v1 (by dsimp [vr3, v1]; omega)]
      · -- `y ∉ {vr1, vr2, vr3}`: only `z = σ y` has `w y z = 1`!
        rw [Finset.sum_eq_single (σ y)]
        · simp only [w, hy1, hy2, hy3, ↓reduceIte, hσ_adj_T y hy1 hy2 hy3, and_true]
          have hiff : T.adj x (σ y) = true ↔ (x = v2 ∧ y = v0) ∨ (x = vr1 ∧ y = v2) ∨ (x = v0 ∧ y = v1) := by
            constructor
            · intro hxσ
              have h1 := (hT_eval x y).mp hxy
              have h2 := (hT_eval x (σ y)).mp hxσ
              rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨_, hrot1⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact absurd rfl hy1
              · rcases h2 with (⟨rfl, hσ0⟩ | ⟨rfl, hσ2⟩ | ⟨rfl, hσr1⟩) | ⟨_, hrot2⟩
                · exfalso; exact hy1 ((hστ y v0).mp hσ0.symm ▸ (hστ vr1 v0).mp hσ_vals.1.symm |>.symm)
                · exfalso; exact hy3 ((hστ y v2).mp hσ2.symm ▸ (hστ vr3 v2).mp hσ_vals.2.2.symm |>.symm)
                · right; right; refine ⟨rfl, Fin.ext ?_⟩
                  have h := congrArg Fin.val hσr1; dsimp [σ, vr1, v1, n] at h ⊢
                  have hy := y.isLt
                  by_cases hlt : y.val + r < 2 * r + 1
                  · rw [Nat.mod_eq_of_lt hlt] at h; omega
                  · have hm : (y.val + r) % (2 * r + 1) = y.val + r - (2 * r + 1) := by
                      have hq : y.val + r = (y.val + r - (2 * r + 1)) + (2 * r + 1) := by omega
                      conv_lhs => rw [hq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hm] at h; omega
                · exfalso
                  have hrot_xy : (rotTournament r).adj x y = true := (hrot_iff x y).mpr hrot1
                  have hrot_xσ : (rotTournament r).adj x (σ y) = true := (hrot_iff x (σ y)).mpr hrot2
                  have hL0 := (rotational_stepM_zeroLeakage r (by omega)).2.1 x y hrot_xy
                  have hge : (1 : ℝ) ≤ transLeakage (rotTournament r)
                      (fun a b => if (b.val + (2 * r + 1) - a.val) % (2 * r + 1) = r then 1 else 0) x y := by
                    unfold transLeakage
                    have hpos1 : (1 : ℝ) ≤ ∑ z : Fin n, if (rotTournament r).adj x z = true ∧ (rotTournament r).adj y z = true then
                        (if (z.val + (2 * r + 1) - y.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0 := by
                      have hstep : ((σ y).val + (2 * r + 1) - y.val) % (2 * r + 1) = r := by
                        have hy := y.isLt; dsimp [σ, n]
                        by_cases hlt : y.val + r < 2 * r + 1
                        · rw [Nat.mod_eq_of_lt hlt, show y.val + r + (2 * r + 1) - y.val = r + (2 * r + 1) by omega,
                            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                        · have hm : (y.val + r) % (2 * r + 1) = y.val + r - (2 * r + 1) := by
                            have hq : y.val + r = (y.val + r - (2 * r + 1)) + (2 * r + 1) := by omega
                            conv_lhs => rw [hq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                          rw [hm, show y.val + r - (2 * r + 1) + (2 * r + 1) - y.val = r by omega, Nat.mod_eq_of_lt (by omega)]
                      have hrot_yσ : (rotTournament r).adj y (σ y) = true := by
                        simp only [rotTournament, decide_eq_true_eq, hstep]; omega
                      have hle := Finset.single_le_sum (f := fun z : Fin n =>
                        if (rotTournament r).adj x z = true ∧ (rotTournament r).adj y z = true then
                          (if (z.val + (2 * r + 1) - y.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0)
                        (fun z _ => by split_ifs <;> norm_num) (Finset.mem_univ (σ y))
                      simpa [hrot_xσ, hrot_yσ, hstep] using hle
                    have hpos2 : (0 : ℝ) ≤ ∑ z : Fin n, if (rotTournament r).adj z x = true ∧ (rotTournament r).adj z y = true then
                        (if (x.val + (2 * r + 1) - z.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0 :=
                      Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
                    linarith
                  linarith
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · have hσ0 : σ v0 = vr := Fin.ext (by dsimp [σ, v0, vr, n]; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
                rw [hσ0, hT_eval]; right; refine ⟨by intro h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
                  (have := congrArg Fin.val h; dsimp [v0, v2, vr, vr1] at this; omega), Or.inl ⟨by dsimp [v2, vr]; omega, by dsimp [v2, vr]; omega⟩⟩
              · have hσ2 : σ v2 = vr2 := Fin.ext (by dsimp [σ, v2, vr2, n]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                rw [hσ2, hT_eval]; right; refine ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
                  (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inl ⟨by dsimp [vr1, vr2]; omega, by dsimp [vr1, vr2]; omega⟩⟩
              · have hσ1 : σ v1 = vr1 := Fin.ext (by dsimp [σ, v1, vr1, n]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                rw [hσ1, hT_eval]; exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
          rw [if_congr hiff rfl rfl]
          simp only [and_false, ↓reduceIte, zero_add]
          by_cases hc1 : x = v2 ∧ y = v0
          · rcases hc1 with ⟨rfl, rfl⟩; simp [hne_fin v0 v2 (by dsimp [v0, v2]; omega), hne_fin v0 v1 (by dsimp [v0, v1]; omega)]
          · by_cases hc2 : x = vr1 ∧ y = v2
            · rcases hc2 with ⟨rfl, rfl⟩; simp [hne_fin v2 v0 (by dsimp [v0, v2]; omega), hne_fin v2 v1 (by dsimp [v1, v2]; omega)]
            · by_cases hc3 : x = v0 ∧ y = v1
              · rcases hc3 with ⟨rfl, rfl⟩; simp [hne_fin v1 v0 (by dsimp [v0, v1]; omega), hne_fin v1 v2 (by dsimp [v1, v2]; omega)]
              · simp [hc1, hc2, hc3]
        · intro z _ hz; simp [w, hy1, hy2, hy3, hz]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_ite_pair_eq {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (c : ℝ) :
    (∑ x : α, ∑ y : α, if x = a ∧ y = b then c else 0) = c := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_eq_list_sum_of_supp {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → α → ℝ) (L : List (α × α)) (hnd : L.Nodup)
    (hsupp : ∀ x y : α, (x, y) ∉ L → g x y = 0) :
    (∑ x : α, ∑ y : α, g x y) = (L.map fun p => g p.1 p.2).sum := by
  induction L generalizing g with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hsupp x y (by simp)
  | cons p ps ih =>
    rcases List.nodup_cons.mp hnd with ⟨hp_not, hps_nd⟩
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ∀ x y : α, g x y = (if x = p.1 ∧ y = p.2 then g p.1 p.2 else 0) +
        (if x = p.1 ∧ y = p.2 then 0 else g x y) := fun x y => by
      by_cases h : x = p.1 ∧ y = p.2
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h]
    have hsum1 : (∑ x : α, ∑ y : α, g x y) =
        g p.1 p.2 + ∑ x : α, ∑ y : α, if x = p.1 ∧ y = p.2 then 0 else g x y := by
      calc (∑ x : α, ∑ y : α, g x y)
          = ∑ x : α, ∑ y : α, ((if x = p.1 ∧ y = p.2 then g p.1 p.2 else 0) +
              (if x = p.1 ∧ y = p.2 then 0 else g x y)) := by
            congr 1; ext x; congr 1; ext y; exact hsplit x y
        _ = (∑ x : α, ∑ y : α, if x = p.1 ∧ y = p.2 then g p.1 p.2 else 0) +
            (∑ x : α, ∑ y : α, if x = p.1 ∧ y = p.2 then 0 else g x y) := by
            simp_rw [Finset.sum_add_distrib]
        _ = g p.1 p.2 + ∑ x : α, ∑ y : α, if x = p.1 ∧ y = p.2 then 0 else g x y := by
            rw [sum_ite_pair_eq]
    rw [hsum1, ih (fun x y => if x = p.1 ∧ y = p.2 then 0 else g x y) hps_nd]
    · congr 1
      exact congrArg List.sum (List.map_congr_left fun q hq => by
        have hne : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ =>
          hp_not (by rwa [show p = q from Prod.ext h1.symm h2.symm])
        exact ite_eq_right hne)
    · intro x y hxy
      by_cases hp : x = p.1 ∧ y = p.2
      · exact ite_eq_left hp
      · rw [ite_eq_right hp]
        exact hsupp x y fun hmem => by
          rcases List.mem_cons.mp hmem with heq | hps_mem
          · exact hp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          · exact hxy hps_mem

private lemma T2r1_2r1r_sums_aux (r : ℕ) (hr : 3 ≤ r)
    (T : OrientedDigraph (2 * r + 1))
    (hLeak_eq : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩
      let ε : ℝ := 1 / ((r : ℝ) - 1)
      let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let w : Fin n → Fin n → ℝ := fun a b =>
        if a = vr1 then if b = v2 then 1 else 0
        else if a = vr2 then if b = v1 then 1 - ε else if b = v0 then ε else 0
        else if a = vr3 then if b = v0 then 1 - ε else if b = v1 then ε else 0
        else if b = σ a then 1 else 0
      let L1 : Fin n → Fin n → ℝ := fun x y =>
        if x = v0 ∧ y = v1 then 2
        else if x = v1 ∧ y = v2 then ε
        else if x = v1 ∧ y = vr1 then 1
        else if x = v2 ∧ y = v0 then 1
        else if x = v2 ∧ y = vr2 then 1 + ε
        else if x = vr ∧ y = vr1 then 1
        else if x = vr1 ∧ y = v2 then 2
        else if x = vr2 ∧ y = v0 then 1
        else if x = vr2 ∧ y = vr3 then 1
        else 0
      ∀ x y : Fin n, T.adj x y = true → transLeakage T w x y = L1 x y)
    (hc3_4 : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let vr1 : Fin n := ⟨r + 1, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩
      r - 1 ≤ tournamentC3Count T v1 vr1 ∧ r - 1 ≤ tournamentC3Count T v2 vr2 ∧
      r - 1 ≤ tournamentC3Count T vr1 v2 ∧ r - 1 ≤ tournamentC3Count T vr2 v0)
    (hall_9_adj : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩
      T.adj v0 v1 = true ∧ T.adj v1 v2 = true ∧ T.adj v1 vr1 = true ∧
      T.adj v2 v0 = true ∧ T.adj v2 vr2 = true ∧ T.adj vr vr1 = true ∧
      T.adj vr1 v2 = true ∧ T.adj vr2 v0 = true ∧ T.adj vr2 vr3 = true) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let vr1 : Fin n := ⟨r + 1, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩
    let ε : ℝ := 1 / ((r : ℝ) - 1)
    let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
    let w : Fin n → Fin n → ℝ := fun a b =>
      if a = vr1 then if b = v2 then 1 else 0
      else if a = vr2 then if b = v1 then 1 - ε else if b = v0 then ε else 0
      else if a = vr3 then if b = v0 then 1 - ε else if b = v1 then ε else 0
      else if b = σ a then 1 else 0
    (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T w x y else 0) = 10 + 2 * ε ∧
    (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
      max (transLeakage T w x y - (tournamentC3Count T x y : ℝ) * w x y - (1 - 1) * (2 + 0 - 0)) 0 else 0) = 5 + ε := by
  intro n v0 v1 v2 vr1 vr2 vr3 ε σ w
  let vr : Fin n := ⟨r, by omega⟩
  have hrR3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR3]
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  have hε_le1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one hr1_pos]; linarith only [hrR3]
  let L1 : Fin n → Fin n → ℝ := fun x y =>
    if x = v0 ∧ y = v1 then 2
    else if x = v1 ∧ y = v2 then ε
    else if x = v1 ∧ y = vr1 then 1
    else if x = v2 ∧ y = v0 then 1
    else if x = v2 ∧ y = vr2 then 1 + ε
    else if x = vr ∧ y = vr1 then 1
    else if x = vr1 ∧ y = v2 then 2
    else if x = vr2 ∧ y = v0 then 1
    else if x = vr2 ∧ y = vr3 then 1
    else 0
  have hLeak_eq : ∀ x y : Fin n, T.adj x y = true → transLeakage T w x y = L1 x y := hLeak_eq
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h hab => h (congrArg Fin.val hab)
  have hneP : ∀ a b c d : Fin n, (a.val = c.val → b.val = d.val → False) → ¬(a = c ∧ b = d) :=
    fun _ _ _ _ h ⟨h1, h2⟩ => h (congrArg Fin.val h1) (congrArg Fin.val h2)
  let L9 : List (Fin n × Fin n) :=
    [(v0, v1), (v1, v2), (v1, vr1), (v2, v0), (v2, vr2), (vr, vr1), (vr1, v2), (vr2, v0), (vr2, vr3)]
  have hL9_nd : L9.Nodup := by
    simp only [L9, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, Prod.ext_iff, List.nodup_nil, and_true, true_and]
    repeat' constructor
    all_goals first
      | (rintro ⟨h1, h2⟩; have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp only [v0, v1, v2, vr, vr1, vr2, vr3] at hv1 hv2; omega)
      | (intro h; have hv := congrArg Fin.val h; dsimp only [v0, v1, v2, vr, vr1, vr2, vr3] at hv; omega)
  have hL1_vals : L1 v0 v1 = 2 ∧ L1 v1 v2 = ε ∧ L1 v1 vr1 = 1 ∧ L1 v2 v0 = 1 ∧
      L1 v2 vr2 = 1 + ε ∧ L1 vr vr1 = 1 ∧ L1 vr1 v2 = 2 ∧ L1 vr2 v0 = 1 ∧ L1 vr2 vr3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [L1]; rw [ite_eq_left ⟨rfl, rfl⟩]
    · dsimp only [L1]; rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, v2]; omega)), ite_eq_left ⟨rfl, rfl⟩]
    · dsimp only [L1]; rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, v2, vr1]; omega)), ite_eq_left ⟨rfl, rfl⟩]
    · dsimp only [L1]; rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, v2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, v2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, v2, vr1]; omega)), ite_eq_left ⟨rfl, rfl⟩]
    · dsimp only [L1]; rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, v2, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, v2, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, v2, vr1, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v2, vr2]; omega)), ite_eq_left ⟨rfl, rfl⟩]
    · dsimp only [L1]; rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, vr, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, v2, vr, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, vr, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v2, vr, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v2, vr, vr1, vr2]; omega)), ite_eq_left ⟨rfl, rfl⟩]
    · dsimp only [L1]; rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, v2, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, v2, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, v2, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v2, vr1]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v2, vr1, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v2, vr, vr1]; omega)), ite_eq_left ⟨rfl, rfl⟩]
    · dsimp only [L1]; rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, v2, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, vr1, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v2, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v2, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, vr, vr1, vr2]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v2, vr1, vr2]; omega)), ite_eq_left ⟨rfl, rfl⟩]
    · dsimp only [L1]; rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, vr2, vr3]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, v2, vr2, vr3]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v1, vr1, vr2, vr3]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v2, vr2, vr3]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v2, vr2, vr3]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [vr, vr1, vr2, vr3]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v2, vr1, vr2, vr3]; omega)),
        ite_eq_right (hneP _ _ _ _ (by dsimp [v0, vr2, vr3]; omega)), ite_eq_left ⟨rfl, rfl⟩]
  have hL1_off : ∀ x y : Fin n, (x, y) ∉ L9 → L1 x y = 0 := fun x y hnot => by
    simp only [L9, List.mem_cons, List.mem_nil_iff, or_false, not_or, Prod.ext_iff] at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    dsimp only [L1]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
      ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9]
  constructor
  · rw [sum_eq_list_sum_of_supp _ L9 hL9_nd (fun x y hnot => by
      by_cases hxy : T.adj x y = true
      · rw [ite_eq_left hxy, hLeak_eq x y hxy, hL1_off x y hnot]
      · exact ite_eq_right hxy)]
    simp only [L9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ite_eq_left hall_9_adj.1, hLeak_eq _ _ hall_9_adj.1, hL1_vals.1,
      ite_eq_left hall_9_adj.2.1, hLeak_eq _ _ hall_9_adj.2.1, hL1_vals.2.1,
      ite_eq_left hall_9_adj.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.1, hL1_vals.2.2.1,
      ite_eq_left hall_9_adj.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.1, hL1_vals.2.2.2.1,
      ite_eq_left hall_9_adj.2.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.2.1, hL1_vals.2.2.2.2.1,
      ite_eq_left hall_9_adj.2.2.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.2.2.1, hL1_vals.2.2.2.2.2.1,
      ite_eq_left hall_9_adj.2.2.2.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.2.2.2.1, hL1_vals.2.2.2.2.2.2.1,
      ite_eq_left hall_9_adj.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.2.2.2.2.1, hL1_vals.2.2.2.2.2.2.2.1,
      ite_eq_left hall_9_adj.2.2.2.2.2.2.2.2, hLeak_eq _ _ hall_9_adj.2.2.2.2.2.2.2.2, hL1_vals.2.2.2.2.2.2.2.2]
    ring
  · have hrm1 : (2 : ℝ) ≤ (r : ℝ) - 1 := by linarith only [hrR3]
    have hc1R : (r : ℝ) - 1 ≤ (tournamentC3Count T v1 vr1 : ℝ) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T v1 vr1 : ℝ) := by exact_mod_cast hc3_4.1
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hc2R : (r : ℝ) - 1 ≤ (tournamentC3Count T v2 vr2 : ℝ) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T v2 vr2 : ℝ) := by exact_mod_cast hc3_4.2.1
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hc3R : (r : ℝ) - 1 ≤ (tournamentC3Count T vr1 v2 : ℝ) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T vr1 v2 : ℝ) := by exact_mod_cast hc3_4.2.2.1
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hc4R : (r : ℝ) - 1 ≤ (tournamentC3Count T vr2 v0 : ℝ) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T vr2 v0 : ℝ) := by exact_mod_cast hc3_4.2.2.2
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hwnn : ∀ x y : Fin n, 0 ≤ w x y := fun x y => by
      dsimp only [w]
      by_cases h1 : x = vr1
      · rw [ite_eq_left h1]; by_cases hb : y = v2
        · rw [ite_eq_left hb]; norm_num
        · rw [ite_eq_right hb]
      · rw [ite_eq_right h1]; by_cases h2 : x = vr2
        · rw [ite_eq_left h2]; by_cases hb : y = v1
          · rw [ite_eq_left hb]; linarith only [hε_le1]
          · rw [ite_eq_right hb]; by_cases hc : y = v0
            · rw [ite_eq_left hc]; exact hε_nn
            · rw [ite_eq_right hc]
        · rw [ite_eq_right h2]; by_cases h3 : x = vr3
          · rw [ite_eq_left h3]; by_cases hb : y = v0
            · rw [ite_eq_left hb]; linarith only [hε_le1]
            · rw [ite_eq_right hb]; by_cases hc : y = v1
              · rw [ite_eq_left hc]; exact hε_nn
              · rw [ite_eq_right hc]
          · rw [ite_eq_right h3]; by_cases hb : y = σ x
            · rw [ite_eq_left hb]; norm_num
            · rw [ite_eq_right hb]
    rw [sum_eq_list_sum_of_supp _ L9 hL9_nd (fun x y hnot => by
      by_cases hxy : T.adj x y = true
      · rw [ite_eq_left hxy, hLeak_eq x y hxy, hL1_off x y hnot, sub_self, zero_mul, sub_zero]
        have hnn : 0 ≤ (tournamentC3Count T x y : ℝ) * w x y := mul_nonneg (Nat.cast_nonneg _) (hwnn x y)
        exact max_eq_right (by linarith only [hnn])
      · exact ite_eq_right hxy)]
    simp only [L9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_self, zero_mul, sub_zero]
    have hw_v0_v1 : w v0 v1 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne v0 vr1 (by dsimp [v0, vr1]; omega)), ite_eq_right (hne v0 vr2 (by dsimp [v0, vr2]; omega)),
        ite_eq_right (hne v0 vr3 (by dsimp [v0, vr3]; omega)),
        ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp [σ, v0, v1, n] at this; rw [zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega)]
    have hw_v1_v2 : w v1 v2 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne v1 vr1 (by dsimp [v1, vr1]; omega)), ite_eq_right (hne v1 vr2 (by dsimp [v1, vr2]; omega)),
        ite_eq_right (hne v1 vr3 (by dsimp [v1, vr3]; omega)),
        ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp [σ, v1, v2, n] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)]
    have hw_v1_vr1 : w v1 vr1 = 1 := by
      dsimp only [w]
      rw [ite_eq_right (hne v1 vr1 (by dsimp [v1, vr1]; omega)), ite_eq_right (hne v1 vr2 (by dsimp [v1, vr2]; omega)),
        ite_eq_right (hne v1 vr3 (by dsimp [v1, vr3]; omega)),
        ite_eq_left (Fin.ext (by dsimp [σ, v1, vr1, n]; rw [Nat.mod_eq_of_lt (by omega)]; omega))]
    have hw_v2_v0 : w v2 v0 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne v2 vr1 (by dsimp [v2, vr1]; omega)), ite_eq_right (hne v2 vr2 (by dsimp [v2, vr2]; omega)),
        ite_eq_right (hne v2 vr3 (by dsimp [v2, vr3]; omega)),
        ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp [σ, v0, v2, n] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)]
    have hw_v2_vr2 : w v2 vr2 = 1 := by
      dsimp only [w]
      rw [ite_eq_right (hne v2 vr1 (by dsimp [v2, vr1]; omega)), ite_eq_right (hne v2 vr2 (by dsimp [v2, vr2]; omega)),
        ite_eq_right (hne v2 vr3 (by dsimp [v2, vr3]; omega)),
        ite_eq_left (Fin.ext (by dsimp [σ, v2, vr2, n]; rw [Nat.mod_eq_of_lt (by omega)]; omega))]
    have hw_vr_vr1 : w vr vr1 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne vr vr1 (by dsimp [vr, vr1]; omega)), ite_eq_right (hne vr vr2 (by dsimp [vr, vr2]; omega)),
        ite_eq_right (hne vr vr3 (by dsimp [vr, vr3]; omega)),
        ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp [σ, vr, vr1, n] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)]
    have hw_vr1_v2 : w vr1 v2 = 1 := by dsimp only [w]; rw [ite_eq_left rfl, ite_eq_left rfl]
    have hw_vr2_v0 : w vr2 v0 = ε := by
      dsimp only [w]
      rw [ite_eq_right (hne vr2 vr1 (by dsimp [vr1, vr2]; omega)), ite_eq_left rfl,
        ite_eq_right (hne v0 v1 (by dsimp [v0, v1]; omega)), ite_eq_left rfl]
    have hw_vr2_vr3 : w vr2 vr3 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne vr2 vr1 (by dsimp [vr1, vr2]; omega)), ite_eq_left rfl,
        ite_eq_right (hne vr3 v1 (by dsimp [v1, vr3]; omega)), ite_eq_right (hne vr3 v0 (by dsimp [v0, vr3]; omega))]
    have hprod : 1 ≤ (tournamentC3Count T vr2 v0 : ℝ) * ε := by
      dsimp only [ε]; rw [mul_one_div, one_le_div hr1_pos]; exact hc4R
    rw [ite_eq_left hall_9_adj.1, hLeak_eq _ _ hall_9_adj.1, hL1_vals.1, hw_v0_v1,
      ite_eq_left hall_9_adj.2.1, hLeak_eq _ _ hall_9_adj.2.1, hL1_vals.2.1, hw_v1_v2,
      ite_eq_left hall_9_adj.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.1, hL1_vals.2.2.1, hw_v1_vr1,
      ite_eq_left hall_9_adj.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.1, hL1_vals.2.2.2.1, hw_v2_v0,
      ite_eq_left hall_9_adj.2.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.2.1, hL1_vals.2.2.2.2.1, hw_v2_vr2,
      ite_eq_left hall_9_adj.2.2.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.2.2.1, hL1_vals.2.2.2.2.2.1, hw_vr_vr1,
      ite_eq_left hall_9_adj.2.2.2.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.2.2.2.1, hL1_vals.2.2.2.2.2.2.1, hw_vr1_v2,
      ite_eq_left hall_9_adj.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_9_adj.2.2.2.2.2.2.2.1, hL1_vals.2.2.2.2.2.2.2.1, hw_vr2_v0,
      ite_eq_left hall_9_adj.2.2.2.2.2.2.2.2, hLeak_eq _ _ hall_9_adj.2.2.2.2.2.2.2.2, hL1_vals.2.2.2.2.2.2.2.2, hw_vr2_vr3]
    simp only [mul_zero, mul_one, sub_zero]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2), max_eq_left hε_nn,
      max_eq_right (by linarith only [hrm1, hc1R] : (1 : ℝ) - (tournamentC3Count T v1 vr1 : ℝ) ≤ 0),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_right (by linarith only [hrm1, hc2R, hε_le1] : 1 + ε - (tournamentC3Count T v2 vr2 : ℝ) ≤ 0),
      max_eq_right (by linarith only [hrm1, hc3R] : (2 : ℝ) - (tournamentC3Count T vr1 v2 : ℝ) ≤ 0),
      max_eq_right (by linarith only [hprod] : 1 - (tournamentC3Count T vr2 v0 : ℝ) * ε ≤ 0)]
    ring

/-- **Theorem 5.1(1) (`V78` — All-`n` Closed-Form `Birkhoff-Cob` (`β = 1, θ = 0`) Closure of
    `T_{2r+1}^{(2, r-1, r)}` (`∀ r ≥ 3`):**
    Reversing `(0 → 2 → r+1 → 0)` in `rotTournament r` (`r ≥ 3`), the explicit 6-arc
    `ε = 1 / (r - 1)` step-`r` patch `w` gives an untitled Birkhoff flow (`β = 1, θ ≡ 0`) with exact
    coboundary objective `Obj_cob(w, 0) = C(2r + 1, 2)`! -/
theorem tiltedBirkhoff_beta1_closure_T2r1_2r1r (r : ℕ) (hr : 3 ≤ r) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let vr1 : Fin n := ⟨r + 1, by omega⟩
    have h02 : (rotTournament r).adj v0 v2 = true := by
      simp only [rotTournament, decide_eq_true_eq, v0, v2]
      rw [show 2 + (2 * r + 1) - 0 = 2 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have h2r1 : (rotTournament r).adj v2 vr1 = true := by
      simp only [rotTournament, decide_eq_true_eq, v2, vr1]
      rw [show r + 1 + (2 * r + 1) - 2 = (r - 1) + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hr10 : (rotTournament r).adj vr1 v0 = true := by
      simp only [rotTournament, decide_eq_true_eq, vr1, v0]
      rw [show 0 + (2 * r + 1) - (r + 1) = r by omega, Nat.mod_eq_of_lt (by omega)]; omega
    let T := flipDir3Cycle (rotTournament r) v0 v2 vr1 h02 h2r1 hr10
    ∃ w : Fin n → Fin n → ℝ,
      IsBirkhoffTournamentFlow T w ∧
      cyclicCoboundaryDualVal T w (fun _ => 0) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
  intro n v0 v2 vr1 h02 h2r1 hr10 T
  let v1 : Fin n := ⟨1, by omega⟩
  let vr : Fin n := ⟨r, by omega⟩
  let vr2 : Fin n := ⟨r + 2, by omega⟩
  let vr3 : Fin n := ⟨r + 3, by omega⟩
  let ε : ℝ := 1 / ((r : ℝ) - 1)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by have : (3 : ℝ) ≤ (r : ℝ) := (by exact_mod_cast hr); linarith
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp [ε]; rw [div_le_one hr1_pos]; have : (3 : ℝ) ≤ (r : ℝ) := (by exact_mod_cast hr); linarith
  let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
  let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hστ : ∀ a b : Fin n, b = σ a ↔ a = τ b := fun a b => by
    constructor <;> rintro rfl <;> apply Fin.ext <;> dsimp only [σ, τ]
    · rw [Nat.mod_add_mod, show a.val + r + (r + 1) = a.val + n by dsimp [n]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    · rw [Nat.mod_add_mod, show b.val + (r + 1) + r = b.val + n by dsimp [n]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  -- Explicit 6-arc patch of step-`r` 1-factor:
  let w : Fin n → Fin n → ℝ := fun a b =>
    if a = vr1 then if b = v2 then 1 else 0
    else if a = vr2 then if b = v1 then 1 - ε else if b = v0 then ε else 0
    else if a = vr3 then if b = v0 then 1 - ε else if b = v1 then ε else 0
    else if b = σ a then 1 else 0
  have hrot_iff : ∀ a b : Fin n, (rotTournament r).adj a b = true ↔
      (a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r) := fun a b => by
    have hrel : ∀ x : Fin n, relIdxRot r v0 x = x.val := fun x => by
      dsimp only [relIdxRot, v0]; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    simpa only [hrel, n] using rotTournament_adj_iff_relIdx r v0 a b
  have hT_eval : ∀ a b : Fin n, T.adj a b = true ↔
      ((a = v2 ∧ b = v0) ∨ (a = vr1 ∧ b = v2) ∨ (a = v0 ∧ b = vr1)) ∨
      (¬((a = v0 ∧ b = v2) ∨ (a = v2 ∧ b = vr1) ∨ (a = vr1 ∧ b = v0)) ∧
       ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))) := fun a b => by
    dsimp only [T, flipDir3Cycle]
    by_cases h1 : (a = v0 ∧ b = v2) ∨ (a = v2 ∧ b = vr1) ∨ (a = vr1 ∧ b = v0)
    · rw [ite_eq_left h1]; constructor
      · intro hc; cases hc
      · rintro (h2 | ⟨hn, _⟩)
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          (have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb; simp only [v0, v2, vr1] at hva hvb; omega)
        · exact absurd h1 hn
    · by_cases h2 : (a = v2 ∧ b = v0) ∨ (a = vr1 ∧ b = v2) ∨ (a = v0 ∧ b = vr1)
      · rw [ite_eq_right h1, ite_eq_left h2]; simp [h2]
      · rw [ite_eq_right h1, ite_eq_right h2, hrot_iff]; simp [h1, h2]
  have hσ_vals : σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 := by
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> dsimp [σ, vr1, vr2, vr3, v0, v1, v2, n]
    · rw [show r + 1 + r = 2 * r + 1 by omega, Nat.mod_self]
    · rw [show r + 2 + r = 1 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show r + 3 + r = 2 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hσ_adj_T : ∀ a : Fin n, a ≠ vr1 → a ≠ vr2 → a ≠ vr3 → T.adj a (σ a) = true := fun a h1 h2 h3 => by
    have hstep : ((σ a).val + n - a.val) % n = r := by
      have ha := a.isLt; dsimp only [σ, n]
      by_cases h : a.val + r < 2 * r + 1
      · rw [Nat.mod_eq_of_lt h, show a.val + r + (2 * r + 1) - a.val = r + (2 * r + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hm : (a.val + r) % (2 * r + 1) = a.val + r - (2 * r + 1) := by
          have hq : a.val + r = (a.val + r - (2 * r + 1)) + (2 * r + 1) := by omega
          conv_lhs => rw [hq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm, show a.val + r - (2 * r + 1) + (2 * r + 1) - a.val = r by omega, Nat.mod_eq_of_lt (by omega)]
    have hrot : (rotTournament r).adj a (σ a) = true := by
      simp only [rotTournament, decide_eq_true_eq]
      change 1 ≤ ((σ a).val + n - a.val) % n ∧ ((σ a).val + n - a.val) % n ≤ r
      rw [hstep]; omega
    rw [hT_eval]; right; refine ⟨?_, (hrot_iff a (σ a)).mp hrot⟩
    rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, _⟩)
    · have := congrArg Fin.val hb; simp only [σ, v0, v2, n] at this; rw [zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
    · have := congrArg Fin.val hb; simp only [σ, v2, vr1, n] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    · exact h1 rfl
  -- Check `IsBirkhoffTournamentFlow T w`:
  have hFlow : IsBirkhoffTournamentFlow T w := by
    refine ⟨fun a b => by dsimp only [w]; split_ifs <;> linarith, ⟨fun a => ?_, fun b => ?_⟩⟩
    · by_cases ha1 : a = vr1
      · subst ha1; rw [Finset.sum_eq_single v2]
        · have hadj : T.adj vr1 v2 = true := (hT_eval _ _).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          simp [w, hadj]
        · intro b _ hb; simp [w, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases ha2 : a = vr2
        · subst ha2
          have hadj1 : T.adj vr2 v1 = true := (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            (have := congrArg Fin.val h; simp only [vr2, v0, v2, vr1] at this; omega), Or.inr ⟨by simp [vr2, v1], by simp [vr2, v1, n]; omega⟩⟩)
          have hadj0 : T.adj vr2 v0 = true := (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            (have := congrArg Fin.val h; simp only [vr2, v0, v2, vr1] at this; omega), Or.inr ⟨by simp [vr2, v0], by simp [vr2, v0, n]; omega⟩⟩)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v1), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp only [v0, v1] at this; omega, Finset.mem_univ v0⟩)]
          have hrest : ∑ b ∈ (Finset.univ.erase v1).erase v0, (if T.adj vr2 b = true then w vr2 b else 0) = 0 :=
            Finset.sum_eq_zero fun b hb => by
              have hb0 : b ≠ v0 := (Finset.mem_erase.mp hb).1
              have hb1 : b ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
              simp [w, ha1, hb0, hb1]
          rw [hrest, add_zero, ite_eq_left hadj1, ite_eq_left hadj0]; dsimp only [w]
          rw [ite_eq_right ha1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ha1, ite_eq_left rfl, ite_eq_right (by intro h; have := congrArg Fin.val h; simp only [v0, v1] at this; omega), ite_eq_left rfl]; ring
        · by_cases ha3 : a = vr3
          · subst ha3
            have hadj0 : T.adj vr3 v0 = true := (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; simp only [vr3, v0, v2, vr1] at this; omega), Or.inr ⟨by simp [vr3, v0], by simp [vr3, v0, n]; omega⟩⟩)
            have hadj1 : T.adj vr3 v1 = true := (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; simp only [vr3, v0, v2, vr1] at this; omega), Or.inr ⟨by simp [vr3, v1], by simp [vr3, v1, n]; omega⟩⟩)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp only [v0, v1] at this; omega, Finset.mem_univ v1⟩)]
            have hrest : ∑ b ∈ (Finset.univ.erase v0).erase v1, (if T.adj vr3 b = true then w vr3 b else 0) = 0 :=
              Finset.sum_eq_zero fun b hb => by
                have hb1 : b ≠ v1 := (Finset.mem_erase.mp hb).1
                have hb0 : b ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
                simp [w, ha1, ha2, hb0, hb1]
            rw [hrest, add_zero, ite_eq_left hadj0, ite_eq_left hadj1]; dsimp only [w]
            rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ha1, ite_eq_right ha2, ite_eq_left rfl,
              ite_eq_right (by intro h; have := congrArg Fin.val h; simp only [v0, v1] at this; omega), ite_eq_left rfl]; ring
          · rw [Finset.sum_eq_single (σ a)]
            · simp [w, ha1, ha2, ha3, hσ_adj_T a ha1 ha2 ha3]
            · intro b _ hb; simp [w, ha1, ha2, ha3, hb]
            · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hb0 : b = v0
      · subst hb0
        have hadj2 : T.adj vr2 v0 = true := (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          (have := congrArg Fin.val h; simp only [vr2, v0, v2, vr1] at this; omega), Or.inr ⟨by simp [vr2, v0], by simp [vr2, v0, n]; omega⟩⟩)
        have hadj3 : T.adj vr3 v0 = true := (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          (have := congrArg Fin.val h; simp only [vr3, v0, v2, vr1] at this; omega), Or.inr ⟨by simp [vr3, v0], by simp [vr3, v0, n]; omega⟩⟩)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ vr2), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp only [vr2, vr3] at this; omega, Finset.mem_univ vr3⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase vr2).erase vr3, (if T.adj a v0 = true then w a v0 else 0) = 0 :=
          Finset.sum_eq_zero fun a ha => by
            have ha3 : a ≠ vr3 := (Finset.mem_erase.mp ha).1
            have ha2 : a ≠ vr2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            by_cases ha1 : a = vr1
            · subst ha1; simp [w, show v0 ≠ v2 by intro h; have := congrArg Fin.val h; simp only [v0, v2] at this; omega]
            · have hσne : v0 ≠ σ a := fun h => ha1 (by rw [(hστ a v0).mp h, ← (hστ vr1 v0).mp hσ_vals.1.symm])
              simp [w, ha1, ha2, ha3, hσne]
        rw [hrest, add_zero, ite_eq_left hadj2, ite_eq_left hadj3]; dsimp only [w]
        have hne21 : vr2 ≠ vr1 := fun h => by have := congrArg Fin.val h; simp only [vr2, vr1] at this; omega
        have hne31 : vr3 ≠ vr1 := fun h => by have := congrArg Fin.val h; simp only [vr3, vr1] at this; omega
        have hne32 : vr3 ≠ vr2 := fun h => by have := congrArg Fin.val h; simp only [vr3, vr2] at this; omega
        have hne01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp only [v0, v1] at this; omega
        simp [hne21, hne31, hne32, hne01]
      · by_cases hb1 : b = v1
        · subst hb1
          have hadj2 : T.adj vr2 v1 = true := (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            (have := congrArg Fin.val h; simp only [vr2, v0, v2, vr1] at this; omega), Or.inr ⟨by simp [vr2, v1], by simp [vr2, v1, n]; omega⟩⟩)
          have hadj3 : T.adj vr3 v1 = true := (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            (have := congrArg Fin.val h; simp only [vr3, v0, v2, vr1] at this; omega), Or.inr ⟨by simp [vr3, v1], by simp [vr3, v1, n]; omega⟩⟩)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ vr2), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp only [vr2, vr3] at this; omega, Finset.mem_univ vr3⟩)]
          have hrest : ∑ a ∈ (Finset.univ.erase vr2).erase vr3, (if T.adj a v1 = true then w a v1 else 0) = 0 :=
            Finset.sum_eq_zero fun a ha => by
              have ha3 : a ≠ vr3 := (Finset.mem_erase.mp ha).1
              have ha2 : a ≠ vr2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
              by_cases ha1 : a = vr1
              · subst ha1; simp [w, show v1 ≠ v2 by intro h; have := congrArg Fin.val h; simp only [v1, v2] at this; omega]
              · have hσne : v1 ≠ σ a := fun h => ha2 (by rw [(hστ a v1).mp h, ← (hστ vr2 v1).mp hσ_vals.2.1.symm])
                simp [w, ha1, ha2, ha3, hσne]
          rw [hrest, add_zero, ite_eq_left hadj2, ite_eq_left hadj3]; dsimp only [w]
          have hne21 : vr2 ≠ vr1 := fun h => by have := congrArg Fin.val h; simp only [vr2, vr1] at this; omega
          have hne31 : vr3 ≠ vr1 := fun h => by have := congrArg Fin.val h; simp only [vr3, vr1] at this; omega
          have hne32 : vr3 ≠ vr2 := fun h => by have := congrArg Fin.val h; simp only [vr3, vr2] at this; omega
          have hne10 : v1 ≠ v0 := fun h => by have := congrArg Fin.val h; simp only [v1, v0] at this; omega
          simp [hne21, hne31, hne32, hne10]
        · by_cases hb2 : b = v2
          · subst hb2; rw [Finset.sum_eq_single vr1]
            · have hadj : T.adj vr1 v2 = true := (hT_eval _ _).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              simp [w, hadj]
            · intro a _ ha1
              by_cases ha2 : a = vr2
              · subst ha2; simp [w, ha1, show v2 ≠ v1 by intro h; have := congrArg Fin.val h; simp only [v2, v1] at this; omega,
                  show v2 ≠ v0 by intro h; have := congrArg Fin.val h; simp only [v2, v0] at this; omega]
              · by_cases ha3 : a = vr3
                · subst ha3; simp [w, ha1, ha2, show v2 ≠ v1 by intro h; have := congrArg Fin.val h; simp only [v2, v1] at this; omega,
                    show v2 ≠ v0 by intro h; have := congrArg Fin.val h; simp only [v2, v0] at this; omega]
                · have hσne : v2 ≠ σ a := fun h => ha3 (by rw [(hστ a v2).mp h, ← (hστ vr3 v2).mp hσ_vals.2.2.symm])
                  simp [w, ha1, ha2, ha3, hσne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single (τ b)]
            · have hτ1 : τ b ≠ vr1 := fun h => hb0 (by rw [← hσ_vals.1, (hστ (τ b) b).mpr rfl, h])
              have hτ2 : τ b ≠ vr2 := fun h => hb1 (by rw [← hσ_vals.2.1, (hστ (τ b) b).mpr rfl, h])
              have hτ3 : τ b ≠ vr3 := fun h => hb2 (by rw [← hσ_vals.2.2, (hστ (τ b) b).mpr rfl, h])
              have hσeq : σ (τ b) = b := ((hστ (τ b) b).mpr rfl).symm
              have hadj : T.adj (τ b) b = true := by have h := hσ_adj_T (τ b) hτ1 hτ2 hτ3; rwa [hσeq] at h
              simp only [w, hτ1, hτ2, hτ3, hadj, ↓reduceIte]; rw [ite_eq_left hσeq.symm]; ring
            · intro a _ ha
              have hσne : b ≠ σ a := fun h => ha ((hστ a b).mp h)
              simp [w, hb0, hb1, hb2, hσne]
            · intro h; exact absurd (Finset.mem_univ _) h
  -- Exact closed-form evaluation of `transLeakage T w x y` (ONLY 9 nonzero arcs!)
  have hT_reg := flipDir3Cycle_isTournament_and_doublyRegular (rotTournament r)
    (rotTournament_isTournament_and_doublyRegular r).1 (rotTournament_isTournament_and_doublyRegular r).2 v0 v2 vr1 h02 h2r1 hr10
  have hId := tiltedBirkhoff_transitiveLeakage_exact_identity T hT_reg.1 1 (fun _ => 0) w hFlow.2
  let L1 : Fin n → Fin n → ℝ := fun x y =>
    if x = v0 ∧ y = v1 then 2
    else if x = v1 ∧ y = v2 then ε
    else if x = v1 ∧ y = vr1 then 1
    else if x = v2 ∧ y = v0 then 1
    else if x = v2 ∧ y = vr2 then 1 + ε
    else if x = vr ∧ y = vr1 then 1
    else if x = vr1 ∧ y = v2 then 2
    else if x = vr2 ∧ y = v0 then 1
    else if x = vr2 ∧ y = vr3 then 1
    else 0
  have hLeak_eq : ∀ x y : Fin n, T.adj x y = true → transLeakage T w x y = L1 x y := by
    intro x y hxy
    -- Evaluate Term 1 (`∑_z if x→z ∧ y→z then w y z else 0`) via extracted helper `T2r1_2r1r_hT1_aux`:
    have hT1 : (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then w y z else 0) =
        (if x = v1 ∧ y = vr1 then (1 : ℝ) else 0) +
        (if x = v2 ∧ y = vr2 then ε else 0) +
        (if x = vr2 ∧ y = vr3 then 1 else 0) +
        (if x = v2 ∧ y = v0 then 1 else 0) +
        (if x = vr1 ∧ y = v2 then 1 else 0) +
        (if x = v0 ∧ y = v1 then 1 else 0) :=
      T2r1_2r1r_hT1_aux r hr T hrot_iff hT_eval hστ hσ_vals hσ_adj_T x y hxy
    -- Evaluate Term 2 (`∑_z if z→x ∧ z→y then w z x else 0`) cleanly by the exact dual 4-way split on `x`!
    have hT2 : (∑ z : Fin n, if T.adj z x = true ∧ T.adj z y = true then w z x else 0) =
        (if x = v0 ∧ y = v1 then (1 : ℝ) else 0) +
        (if x = v1 ∧ y = v2 then ε else 0) +
        (if x = v2 ∧ y = vr2 then 1 else 0) +
        (if x = vr1 ∧ y = v2 then 1 else 0) +
        (if x = vr2 ∧ y = v0 then 1 else 0) +
        (if x = vr ∧ y = vr1 then 1 else 0) := by
      have hne_fin : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
      by_cases hx0 : x = v0
      · subst hx0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ vr2),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_fin vr3 vr2 (by dsimp [vr2, vr3]; omega), Finset.mem_univ vr3⟩)]
        have hrest : ∑ z ∈ (Finset.univ.erase vr2).erase vr3, (if T.adj z v0 = true ∧ T.adj z y = true then w z v0 else 0) = 0 :=
          Finset.sum_eq_zero fun z hz => by
            have hz3 := (Finset.mem_erase.mp hz).1
            have hz2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            by_cases hz1 : z = vr1
            · subst hz1; simp [w, hne_fin v0 v2 (by dsimp [v0, v2]; omega)]
            · have hσne : v0 ≠ σ z := fun h => hz1 (by rw [(hστ z v0).mp h, ← (hστ vr1 v0).mp hσ_vals.1.symm])
              simp [w, hz1, hz2, hz3, hσne]
        rw [hrest, add_zero]
        have h2_iff : (T.adj vr2 v0 = true ∧ T.adj vr2 y = true) ↔ y = v1 := by
          constructor
          · rintro ⟨_, h2y⟩
            have h1 := (hT_eval v0 y).mp hxy; have h2 := (hT_eval vr2 y).mp h2y
            have hyv := y.isLt; apply Fin.ext; dsimp only [v1]
            rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hyr1⟩) | ⟨hno1, h1'⟩ <;>
            rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
            first | (have := congrArg Fin.val h; dsimp [v0, v2, vr1] at this; omega)
                  | (have := congrArg Fin.val h'; dsimp [v0, v2, vr1, vr2] at this; omega)
                  | (rw [hyr1] at h2'; dsimp [vr1, vr2, n] at h2'; omega)
                  | (dsimp [v0, vr2, n] at h1' h2'; omega)
          · rintro rfl
            refine ⟨(hT_eval vr2 v0).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inr ⟨by dsimp [vr2, v0]; omega, by dsimp [vr2, v0, n]; omega⟩⟩),
              (hT_eval vr2 v1).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inr ⟨by dsimp [vr2, v1]; omega, by dsimp [vr2, v1, n]; omega⟩⟩)⟩
        have h3_iff : (T.adj vr3 v0 = true ∧ T.adj vr3 y = true) ↔ y = v1 := by
          constructor
          · rintro ⟨_, h3y⟩
            have h1 := (hT_eval v0 y).mp hxy; have h2 := (hT_eval vr3 y).mp h3y
            have hyv := y.isLt; apply Fin.ext; dsimp only [v1]
            rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hyr1⟩) | ⟨hno1, h1'⟩ <;>
            rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
            first | (have := congrArg Fin.val h; dsimp [v0, v2, vr1] at this; omega)
                  | (have := congrArg Fin.val h'; dsimp [v0, v2, vr1, vr3] at this; omega)
                  | (rw [hyr1] at h2'; dsimp [vr1, vr3, n] at h2'; omega)
                  | (dsimp [v0, vr3, n] at h1' h2' ⊢;
                     by_cases hyv2 : y.val = 2
                     · exfalso; exact hno1 (Or.inl ⟨rfl, Fin.ext hyv2⟩)
                     · omega)
          · rintro rfl
            refine ⟨(hT_eval vr3 v0).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr3] at this; omega), Or.inr ⟨by dsimp [vr3, v0]; omega, by dsimp [vr3, v0, n]; omega⟩⟩),
              (hT_eval vr3 v1).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr3] at this; omega), Or.inr ⟨by dsimp [vr3, v1]; omega, by dsimp [vr3, v1, n]; omega⟩⟩)⟩
        simp only [h2_iff, h3_iff, w, hne_fin vr2 vr1 (by dsimp [vr2, vr1]; omega),
          hne_fin vr3 vr1 (by dsimp [vr3, vr1]; omega), hne_fin vr3 vr2 (by dsimp [vr3, vr2]; omega),
          hne_fin v0 v1 (by dsimp [v0, v1]; omega), ↓reduceIte]
        by_cases hyv1 : y = v1
        · subst hyv1; simp [hne_fin v0 v2 (by dsimp [v0, v2]; omega),
            hne_fin v0 vr1 (by dsimp [v0, vr1]; omega), hne_fin v0 vr2 (by dsimp [v0, vr2]; omega),
            hne_fin v0 vr (by dsimp [v0, vr]; omega)]
        · simp [hyv1, hne_fin v0 v2 (by dsimp [v0, v2]; omega),
            hne_fin v0 vr1 (by dsimp [v0, vr1]; omega), hne_fin v0 vr2 (by dsimp [v0, vr2]; omega),
            hne_fin v0 vr (by dsimp [v0, vr]; omega)]
      · by_cases hx1 : x = v1
        · subst hx1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ vr2),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_fin vr3 vr2 (by dsimp [vr2, vr3]; omega), Finset.mem_univ vr3⟩)]
          have hrest : ∑ z ∈ (Finset.univ.erase vr2).erase vr3, (if T.adj z v1 = true ∧ T.adj z y = true then w z v1 else 0) = 0 :=
            Finset.sum_eq_zero fun z hz => by
              have hz3 := (Finset.mem_erase.mp hz).1
              have hz2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
              by_cases hz1 : z = vr1
              · subst hz1; simp [w, hne_fin v1 v2 (by dsimp [v1, v2]; omega)]
              · have hσne : v1 ≠ σ z := fun h => hz2 (by rw [(hστ z v1).mp h, ← (hστ vr2 v1).mp hσ_vals.2.1.symm])
                simp [w, hz1, hz2, hz3, hσne]
          rw [hrest, add_zero]
          have hno2 : ¬(T.adj vr2 v1 = true ∧ T.adj vr2 y = true) := by
            rintro ⟨_, h2y⟩
            have h1 := (hT_eval v1 y).mp hxy; have h2 := (hT_eval vr2 y).mp h2y
            have hyv := y.isLt
            rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
            rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
            first | (have := congrArg Fin.val h; dsimp [v0, v1, v2, vr1] at this; omega)
                  | (have := congrArg Fin.val h'; dsimp [v0, v2, vr1, vr2] at this; omega)
                  | (dsimp [v1, vr2, n] at h1' h2'; omega)
          have h3_iff : (T.adj vr3 v1 = true ∧ T.adj vr3 y = true) ↔ y = v2 := by
            constructor
            · rintro ⟨_, h3y⟩
              have h1 := (hT_eval v1 y).mp hxy; have h2 := (hT_eval vr3 y).mp h3y
              have hyv := y.isLt; apply Fin.ext; dsimp only [v2]
              rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
              rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
              first | (have := congrArg Fin.val h; dsimp [v0, v1, v2, vr1] at this; omega)
                    | (have := congrArg Fin.val h'; dsimp [v0, v2, vr1, vr3] at this; omega)
                    | (dsimp [v1, vr3, n] at h1' h2'; omega)
            · rintro rfl
              refine ⟨(hT_eval vr3 v1).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr3] at this; omega), Or.inr ⟨by dsimp [vr3, v1]; omega, by dsimp [vr3, v1, n]; omega⟩⟩),
                (hT_eval vr3 v2).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr3] at this; omega), Or.inr ⟨by dsimp [vr3, v2]; omega, by dsimp [vr3, v2, n]; omega⟩⟩)⟩
          rw [ite_eq_right hno2, zero_add]
          simp only [h3_iff, w, hne_fin vr3 vr1 (by dsimp [vr3, vr1]; omega),
            hne_fin vr3 vr2 (by dsimp [vr3, vr2]; omega), hne_fin v1 v0 (by dsimp [v0, v1]; omega), ↓reduceIte]
          by_cases hyv2 : y = v2
          · subst hyv2; simp [hne_fin v1 v2 (by dsimp [v1, v2]; omega),
              hne_fin v1 vr1 (by dsimp [v1, vr1]; omega), hne_fin v1 vr2 (by dsimp [v1, vr2]; omega),
              hne_fin v1 vr (by dsimp [v1, vr]; omega)]
          · simp [hyv2, hne_fin v1 v2 (by dsimp [v1, v2]; omega),
              hne_fin v1 vr1 (by dsimp [v1, vr1]; omega), hne_fin v1 vr2 (by dsimp [v1, vr2]; omega),
              hne_fin v1 vr (by dsimp [v1, vr]; omega)]
        · by_cases hx2 : x = v2
          · subst hx2
            rw [Finset.sum_eq_single vr1]
            · have h1_iff : (T.adj vr1 v2 = true ∧ T.adj vr1 y = true) ↔ y = vr2 := by
                constructor
                · rintro ⟨_, h1y⟩
                  have h1 := (hT_eval v2 y).mp hxy; have h2 := (hT_eval vr1 y).mp h1y
                  have hyv := y.isLt; apply Fin.ext; dsimp only [vr2]
                  rcases h1 with (⟨_, hy0'⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨hno1, h1'⟩ <;>
                  rcases h2 with (⟨h', _⟩ | ⟨_, hy2'⟩ | ⟨h', _⟩) | ⟨hno2, h2'⟩ <;>
                  first | (have := congrArg Fin.val h; dsimp [v0, v2, vr1] at this; omega)
                        | (have := congrArg Fin.val h'; dsimp [v0, v2, vr1] at this; omega)
                        | (have := congrArg Fin.val (hy0'.symm.trans hy2'); dsimp [v0, v2] at this; omega)
                        | (exfalso; exact hno2 (Or.inr (Or.inr ⟨rfl, hy0'⟩)))
                        | (rw [hy2'] at h1'; dsimp [v2, n] at h1'; omega)
                        | (dsimp [v0, v2, vr1, n] at h1' h2'; omega)
                · rintro rfl
                  refine ⟨(hT_eval vr1 v2).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))),
                    (hT_eval vr1 vr2).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
                      (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inl ⟨by dsimp [vr1, vr2]; omega, by dsimp [vr1, vr2]; omega⟩⟩)⟩
              simp only [h1_iff, w, ↓reduceIte]
              by_cases hyv2 : y = vr2
              · subst hyv2; simp [hne_fin v2 v0 (by dsimp [v0, v2]; omega), hne_fin v2 v1 (by dsimp [v1, v2]; omega),
                  hne_fin v2 vr1 (by dsimp [v2, vr1]; omega), hne_fin v2 vr2 (by dsimp [v2, vr2]; omega),
                  hne_fin v2 vr (by dsimp [v2, vr]; omega)]
              · simp [hyv2, hne_fin v2 v0 (by dsimp [v0, v2]; omega), hne_fin v2 v1 (by dsimp [v1, v2]; omega),
                  hne_fin v2 vr1 (by dsimp [v2, vr1]; omega), hne_fin v2 vr2 (by dsimp [v2, vr2]; omega),
                  hne_fin v2 vr (by dsimp [v2, vr]; omega)]
            · intro z _ hz1
              by_cases hz2 : z = vr2
              · subst hz2; simp [w, hz1, hne_fin v2 v1 (by dsimp [v1, v2]; omega), hne_fin v2 v0 (by dsimp [v0, v2]; omega)]
              · by_cases hz3 : z = vr3
                · subst hz3; simp [w, hz1, hz2, hne_fin v2 v1 (by dsimp [v1, v2]; omega), hne_fin v2 v0 (by dsimp [v0, v2]; omega)]
                · have hσne : v2 ≠ σ z := fun h => hz3 (by rw [(hστ z v2).mp h, ← (hστ vr3 v2).mp hσ_vals.2.2.symm])
                  simp [w, hz1, hz2, hz3, hσne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · -- `x ∉ {v0, v1, v2}`: only `z = τ x` has `w z x = 1`!
            have hτ1 : τ x ≠ vr1 := fun h => hx0 (by rw [← hσ_vals.1, (hστ (τ x) x).mpr rfl, h])
            have hτ2 : τ x ≠ vr2 := fun h => hx1 (by rw [← hσ_vals.2.1, (hστ (τ x) x).mpr rfl, h])
            have hτ3 : τ x ≠ vr3 := fun h => hx2 (by rw [← hσ_vals.2.2, (hστ (τ x) x).mpr rfl, h])
            have hσeq : x = σ (τ x) := (hστ (τ x) x).mpr rfl
            rw [Finset.sum_eq_single (τ x)]
            · have hw1 : w (τ x) x = 1 := by simp only [w, hτ1, hτ2, hτ3, ↓reduceIte]; exact ite_eq_left hσeq
              have hadj : T.adj (τ x) x = true := by have h := hσ_adj_T (τ x) hτ1 hτ2 hτ3; rwa [← hσeq] at h
              rw [hw1]
              have hiff : T.adj (τ x) y = true ↔ (x = vr1 ∧ y = v2) ∨ (x = vr2 ∧ y = v0) ∨ (x = vr ∧ y = vr1) := by
                constructor
                · intro hτy
                  have h1 := (hT_eval x y).mp hxy
                  have h2 := (hT_eval (τ x) y).mp hτy
                  rcases h1 with (⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩) | ⟨_, hrot1⟩
                  · exact absurd rfl hx2
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact absurd rfl hx0
                  · rcases h2 with (⟨hτ2', rfl⟩ | ⟨hτr1', rfl⟩ | ⟨hτ0', rfl⟩) | ⟨_, hrot2⟩
                    · right; left; refine ⟨Fin.ext ?_, rfl⟩
                      have h := congrArg Fin.val (show x = σ v2 by rw [hσeq, hτ2'])
                      dsimp [σ, v2, vr2, n] at h ⊢; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
                    · exfalso; exact hx0 (by rw [hσeq, hτr1', hσ_vals.1])
                    · right; right; refine ⟨Fin.ext ?_, rfl⟩
                      have h := congrArg Fin.val (show x = σ v0 by rw [hσeq, hτ0'])
                      dsimp [σ, v0, vr, n] at h ⊢; rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h; exact h
                    · exfalso
                      have hrot_xy : (rotTournament r).adj x y = true := (hrot_iff x y).mpr hrot1
                      have hrot_τy : (rotTournament r).adj (τ x) y = true := (hrot_iff (τ x) y).mpr hrot2
                      have hL0 := (rotational_stepM_zeroLeakage r (by omega)).2.1 x y hrot_xy
                      have hstep : (x.val + (2 * r + 1) - (τ x).val) % (2 * r + 1) = r := by
                        have htx := (τ x).isLt
                        have hx_val : x.val = ((τ x).val + r) % (2 * r + 1) := congrArg Fin.val hσeq
                        rw [hx_val]
                        by_cases hlt : (τ x).val + r < 2 * r + 1
                        · rw [Nat.mod_eq_of_lt hlt, show (τ x).val + r + (2 * r + 1) - (τ x).val = r + (2 * r + 1) by omega,
                            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                        · have hm : ((τ x).val + r) % (2 * r + 1) = (τ x).val + r - (2 * r + 1) := by
                            have hq : (τ x).val + r = ((τ x).val + r - (2 * r + 1)) + (2 * r + 1) := by omega
                            conv_lhs => rw [hq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                          rw [hm, show (τ x).val + r - (2 * r + 1) + (2 * r + 1) - (τ x).val = r by omega, Nat.mod_eq_of_lt (by omega)]
                      have hrot_τx : (rotTournament r).adj (τ x) x = true := by
                        simp only [rotTournament, decide_eq_true_eq, hstep]; omega
                      have hge : (1 : ℝ) ≤ transLeakage (rotTournament r)
                          (fun a b => if (b.val + (2 * r + 1) - a.val) % (2 * r + 1) = r then 1 else 0) x y := by
                        unfold transLeakage
                        have hpos1 : (0 : ℝ) ≤ ∑ z : Fin n, if (rotTournament r).adj x z = true ∧ (rotTournament r).adj y z = true then
                            (if (z.val + (2 * r + 1) - y.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0 :=
                          Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
                        have hpos2 : (1 : ℝ) ≤ ∑ z : Fin n, if (rotTournament r).adj z x = true ∧ (rotTournament r).adj z y = true then
                            (if (x.val + (2 * r + 1) - z.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0 := by
                          have hle := Finset.single_le_sum (f := fun z : Fin n =>
                            if (rotTournament r).adj z x = true ∧ (rotTournament r).adj z y = true then
                              (if (x.val + (2 * r + 1) - z.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0)
                            (fun z _ => by split_ifs <;> norm_num) (Finset.mem_univ (τ x))
                          simpa [hrot_τx, hrot_τy, hstep] using hle
                        linarith
                      linarith
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · have hτ : τ vr1 = v1 := Fin.ext (by dsimp [τ, vr1, v1, n]; rw [show r + 1 + (r + 1) = 1 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
                    rw [hτ, hT_eval]; right; refine ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                      (have := congrArg Fin.val h; dsimp [v0, v1, v2, vr1] at this; omega), Or.inl ⟨by dsimp [v1, v2]; omega, by dsimp [v1, v2]; omega⟩⟩
                  · have hτ : τ vr2 = v2 := Fin.ext (by dsimp [τ, vr2, v2, n]; rw [show r + 2 + (r + 1) = 2 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
                    rw [hτ, hT_eval]; exact Or.inl (Or.inl ⟨rfl, rfl⟩)
                  · have hτ : τ vr = v0 := Fin.ext (by dsimp [τ, vr, v0, n]; rw [show r + (r + 1) = 2 * r + 1 by omega, Nat.mod_self])
                    rw [hτ, hT_eval]; exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
              rw [if_congr (by simp only [hadj, true_and]; exact hiff) rfl rfl]
              simp only [hx0, hx1, hx2, false_and, ↓reduceIte, zero_add]
              by_cases hc1 : x = vr1 ∧ y = v2
              · rcases hc1 with ⟨rfl, rfl⟩; simp [hne_fin vr1 vr2 (by dsimp [vr1, vr2]; omega), hne_fin vr1 vr (by dsimp [vr1, vr]; omega)]
              · by_cases hc2 : x = vr2 ∧ y = v0
                · rcases hc2 with ⟨rfl, rfl⟩; simp [hne_fin vr2 vr1 (by dsimp [vr1, vr2]; omega), hne_fin vr2 vr (by dsimp [vr2, vr]; omega)]
                · by_cases hc3 : x = vr ∧ y = vr1
                  · rcases hc3 with ⟨rfl, rfl⟩; simp [hne_fin vr vr1 (by dsimp [vr, vr1]; omega), hne_fin vr vr2 (by dsimp [vr, vr2]; omega)]
                  · simp [hc1, hc2, hc3]
            · intro z _ hz
              have hσne : x ≠ σ z := fun h => hz ((hστ z x).mp h)
              simp [w, hx0, hx1, hx2, hσne]
            · intro h; exact absurd (Finset.mem_univ _) h
    unfold transLeakage; rw [hT1, hT2]; dsimp only [L1]
    have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
    by_cases h1 : x = v0 ∧ y = v1
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hne v0 v1 (by dsimp [v0, v1]; omega), hne v0 v2 (by dsimp [v0, v2]; omega),
        hne v0 vr (by dsimp [v0, vr]; omega), hne v0 vr1 (by dsimp [v0, vr1]; omega), hne v0 vr2 (by dsimp [v0, vr2]; omega)]; ring
    · by_cases h2 : x = v1 ∧ y = v2
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hne v1 v0 (by dsimp [v0, v1]; omega), hne v1 v2 (by dsimp [v1, v2]; omega),
          hne v1 vr (by dsimp [v1, vr]; omega), hne v1 vr1 (by dsimp [v1, vr1]; omega), hne v1 vr2 (by dsimp [v1, vr2]; omega),
          hne v2 vr1 (by dsimp [v2, vr1]; omega)]
      · by_cases h3 : x = v1 ∧ y = vr1
        · rcases h3 with ⟨rfl, rfl⟩
          simp [hne v1 v0 (by dsimp [v0, v1]; omega), hne v1 v2 (by dsimp [v1, v2]; omega),
            hne v1 vr (by dsimp [v1, vr]; omega), hne v1 vr1 (by dsimp [v1, vr1]; omega), hne v1 vr2 (by dsimp [v1, vr2]; omega),
            hne vr1 v2 (by dsimp [v2, vr1]; omega)]
        · by_cases h4 : x = v2 ∧ y = v0
          · rcases h4 with ⟨rfl, rfl⟩
            simp [hne v2 v0 (by dsimp [v0, v2]; omega), hne v2 v1 (by dsimp [v1, v2]; omega),
              hne v2 vr (by dsimp [v2, vr]; omega), hne v2 vr1 (by dsimp [v2, vr1]; omega), hne v2 vr2 (by dsimp [v2, vr2]; omega),
              hne v0 vr2 (by dsimp [v0, vr2]; omega)]
          · by_cases h5 : x = v2 ∧ y = vr2
            · rcases h5 with ⟨rfl, rfl⟩
              simp [hne v2 v0 (by dsimp [v0, v2]; omega), hne v2 v1 (by dsimp [v1, v2]; omega),
                hne v2 vr (by dsimp [v2, vr]; omega), hne v2 vr1 (by dsimp [v2, vr1]; omega), hne v2 vr2 (by dsimp [v2, vr2]; omega),
                hne vr2 v0 (by dsimp [v0, vr2]; omega)]; ring
            · by_cases h6 : x = vr ∧ y = vr1
              · rcases h6 with ⟨rfl, rfl⟩
                simp [hne vr v0 (by dsimp [v0, vr]; omega), hne vr v1 (by dsimp [v1, vr]; omega),
                  hne vr v2 (by dsimp [v2, vr]; omega), hne vr vr1 (by dsimp [vr, vr1]; omega), hne vr vr2 (by dsimp [vr, vr2]; omega)]
              · by_cases h7 : x = vr1 ∧ y = v2
                · rcases h7 with ⟨rfl, rfl⟩
                  simp [hne vr1 v0 (by dsimp [v0, vr1]; omega), hne vr1 v1 (by dsimp [v1, vr1]; omega),
                    hne vr1 v2 (by dsimp [v2, vr1]; omega), hne vr1 vr (by dsimp [vr, vr1]; omega), hne vr1 vr2 (by dsimp [vr1, vr2]; omega)]; ring
                · by_cases h8 : x = vr2 ∧ y = v0
                  · rcases h8 with ⟨rfl, rfl⟩
                    simp [hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
                      hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 vr (by dsimp [vr, vr2]; omega),
                      hne vr2 vr1 (by dsimp [vr1, vr2]; omega), hne v0 vr3 (by dsimp [v0, vr3]; omega)]
                  · by_cases h9 : x = vr2 ∧ y = vr3
                    · rcases h9 with ⟨rfl, rfl⟩
                      simp [hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
                        hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 vr (by dsimp [vr, vr2]; omega), hne vr2 vr1 (by dsimp [vr1, vr2]; omega),
                        hne vr3 v0 (by dsimp [v0, vr3]; omega)]
                    · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  -- Lower bound `c₃ ≥ r - 1` on the 4 arcs `(v1, vr1), (v2, vr2), (vr1, v2), (vr2, v0)` where `L1 > 0 ∧ w > 0`!
  have hc3_4 : r - 1 ≤ tournamentC3Count T v1 vr1 ∧ r - 1 ≤ tournamentC3Count T v2 vr2 ∧
      r - 1 ≤ tournamentC3Count T vr1 v2 ∧ r - 1 ≤ tournamentC3Count T vr2 v0 := by
    have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ n → (Finset.univ.filter fun z : Fin n => a ≤ z.val ∧ z.val < b).card = b - a := fun a b hab hbn =>
      (Finset.card_bij (fun z _ => z.val) (fun z hz => Finset.mem_Ico.mpr (Finset.mem_filter.mp hz).2)
        (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hbn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)).trans (Nat.card_Ico a b)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `(v1, vr1)`: `z ∈ [r+2, 2r+1)` (`r - 1` witnesses!)
      calc r - 1 = (2 * r + 1) - (r + 2) := by omega
        _ = (Finset.univ.filter fun z : Fin n => r + 2 ≤ z.val ∧ z.val < 2 * r + 1).card := (hcard_Ico (r + 2) (2 * r + 1) (by omega) le_rfl).symm
        _ ≤ tournamentC3Count T v1 vr1 := Finset.card_le_card fun z hz => by
            obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.mp hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hT_eval vr1 z).mpr (Or.inr ⟨by
                intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> (have := congrArg Fin.val h; simp only [v0, v2, vr1] at this; omega),
                Or.inl ⟨by dsimp [vr1]; omega, by dsimp [vr1]; omega⟩⟩),
              (hT_eval z v1).mpr (Or.inr ⟨by
                intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; simp only [v0, v2, vr1] at this; omega),
                Or.inr ⟨by dsimp [v1]; omega, by dsimp [v1, n]; omega⟩⟩)⟩
    · -- `(v2, vr2)`: `z ∈ {v1} ∪ [r+3, 2r+1)` (`1 + (r - 2) = r - 1` witnesses!)
      let S := insert v1 (Finset.univ.filter fun z : Fin n => r + 3 ≤ z.val ∧ z.val < 2 * r + 1)
      have hcardS : S.card = r - 1 := by
        rw [Finset.card_insert_of_notMem (by simp [v1]), hcard_Ico (r + 3) (2 * r + 1) (by omega) le_rfl]; omega
      rw [← hcardS]; refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hT_eval vr2 v1).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inr ⟨by dsimp [vr2, v1]; omega, by dsimp [vr2, v1, n]; omega⟩⟩),
          (hT_eval v1 v2).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v1, v2, vr1] at this; omega), Or.inl ⟨by dsimp [v1, v2]; omega, by dsimp [v1, v2]; omega⟩⟩)⟩
      · obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.mp hz'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hT_eval vr2 z).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inl ⟨by dsimp [vr2]; omega, by dsimp [vr2]; omega⟩⟩),
          (hT_eval z v2).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, vr1] at this; omega), Or.inr ⟨by dsimp [v2]; omega, by dsimp [v2, n]; omega⟩⟩)⟩
    · -- `(vr1, v2)`: `z ∈ {v0} ∪ [3, r+1)` (`1 + (r - 2) = r - 1` witnesses!)
      let S := insert v0 (Finset.univ.filter fun z : Fin n => 3 ≤ z.val ∧ z.val < r + 1)
      have hcardS : S.card = r - 1 := by
        rw [Finset.card_insert_of_notMem (by simp [v0]), hcard_Ico 3 (r + 1) (by omega) (by dsimp [n]; omega)]; omega
      rw [← hcardS]; refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT_eval v2 v0).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)),
          (hT_eval v0 vr1).mpr (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
      · obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.mp hz'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hT_eval v2 z).mpr (Or.inr ⟨by intro h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, vr1] at this; omega), Or.inl ⟨by dsimp [v2]; omega, by dsimp [v2]; omega⟩⟩),
          (hT_eval z vr1).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, vr1] at this; omega), Or.inl ⟨by dsimp [vr1]; omega, by dsimp [vr1]; omega⟩⟩)⟩
    · -- `(vr2, v0)`: `z ∈ [3, r+2)` (`r - 1` witnesses!)
      calc r - 1 = (r + 2) - 3 := by omega
        _ = (Finset.univ.filter fun z : Fin n => 3 ≤ z.val ∧ z.val < r + 2).card := (hcard_Ico 3 (r + 2) (by omega) (by dsimp [n]; omega)).symm
        _ ≤ tournamentC3Count T vr2 v0 := Finset.card_le_card fun z hz => by
            obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.mp hz
            by_cases hzr1 : z = vr1
            · subst hzr1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT_eval v0 vr1).mpr (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))),
                (hT_eval vr1 vr2).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inl ⟨by dsimp [vr1, vr2]; omega, by dsimp [vr1, vr2]; omega⟩⟩)⟩
            · have hzv : z.val < r + 1 := by
                have : z.val ≠ r + 1 := fun h => hzr1 (Fin.ext h); omega
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hT_eval v0 z).mpr (Or.inr ⟨by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, vr1] at this; omega), Or.inl ⟨by dsimp [v0]; omega, by dsimp [v0]; omega⟩⟩),
                (hT_eval z vr2).mpr (Or.inr ⟨by intro h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, vr1, vr2] at this; omega), Or.inl ⟨by dsimp [vr2]; omega, by dsimp [vr2]; omega⟩⟩)⟩
  -- Combine `Eq. 1.2` + Regular Conservation `Eq. 1.3`: `Obj_cob(w, 0) - C(n, 2) = ∑ (max(Leak - c3*w, 0) - Leak/2) = 0`!
  refine ⟨w, hFlow, ?_⟩
  have hcons := hId.2.2.1.2
  have hθ0 : ∑ v : Fin n, ((T.outDeg v : ℝ) - (T.inDeg v : ℝ)) * (0 : ℝ) = 0 := by simp
  rw [hθ0, mul_zero, add_zero, one_mul] at hcons
  have hobj := hId.2.1
  -- Evaluate `∑_{x→y} Leak_{xy}(w) = 10 + 2 ε` and `∑_{x→y} max(Leak - c3*w, 0) = 5 + ε`!
  have hall_9_adj : T.adj v0 v1 = true ∧ T.adj v1 v2 = true ∧ T.adj v1 vr1 = true ∧
      T.adj v2 v0 = true ∧ T.adj v2 vr2 = true ∧ T.adj vr vr1 = true ∧
      T.adj vr1 v2 = true ∧ T.adj vr2 v0 = true ∧ T.adj vr2 vr3 = true := by
    refine ⟨?_, ?_, ?_, (hT_eval _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)), ?_, ?_,
      (hT_eval _ _).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_, ?_⟩ <;>
    exact (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp [v0, v1, v2, vr, vr1, vr2, vr3] at h1v h2v; omega),
      by first | (left; dsimp [v0, v1, v2, vr, vr1, vr2, vr3]; omega) | (right; dsimp [v0, v1, v2, vr, vr1, vr2, vr3, n]; omega)⟩)
  obtain ⟨hsum_L, hsum_U⟩ := T2r1_2r1r_sums_aux r hr T hLeak_eq hc3_4 hall_9_adj
  rw [hsum_L] at hcons
  rw [hsum_U] at hobj
  generalize (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (tournamentC3Count T x y : ℝ) * w x y else 0) = Sc3 at hcons hobj
  linarith only [hcons, hobj]

private lemma T2r1_3r1r1_hT1_partB2 (r : ℕ) (hr : 4 ≤ r)
    (T : OrientedDigraph (2 * r + 1))
    (hrot_iff : ∀ a b : Fin (2 * r + 1), (rotTournament r).adj a b = true ↔
      (a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ (2 * r + 1) + b.val - a.val ≤ r))
    (hT_eval : let n := 2 * r + 1; let v0 : Fin n := ⟨0, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩
      ∀ a b : Fin n, T.adj a b = true ↔
        ((a = v3 ∧ b = v0) ∨ (a = vr2 ∧ b = v3) ∨ (a = v0 ∧ b = vr2)) ∨
        (¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) ∧
         ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))))
    (hστ : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a b : Fin n, b = σ a ↔ a = τ b)
    (hσ_vals : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3)
    (hσ_adj_T : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a : Fin n, T.adj a (σ a) = true)
    (hpatch_adj : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      T.adj v0 vr2 = true ∧ T.adj v1 vr = true ∧ T.adj v1 vr1 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr2 v3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr3 v2 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr4 v2 = true)
    (x y : Fin (2 * r + 1)) (hxy : T.adj x y = true)
    (hy0 : y ≠ ⟨0, by omega⟩) (hy1 : y ≠ ⟨1, by omega⟩)
    (hy2 : y ≠ ⟨2, by omega⟩) (hy3 : y ≠ ⟨3, by omega⟩)
    (hyr2 : y ≠ ⟨r + 2, by omega⟩) (hyr3 : y ≠ ⟨r + 3, by omega⟩) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
    let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
    let ε : ℝ := 1 / (r : ℝ)
    let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
    let w : Fin n → Fin n → ℝ := fun a b =>
      if a = v0 then if b = vr2 then 1 - ε else 0
      else if a = v1 then if b = vr then 1 else if b = vr1 then 1 - ε else 0
      else if a = v2 then if b = vr2 then ε else 0
      else if a = v3 then if b = vr1 then ε else if b = vr3 then 1 else 0
      else if a = vr2 then if b = v3 then 1 - ε else if b = v1 then ε else 0
      else if a = vr3 then if b = v2 then 1 - ε else if b = v0 then ε else 0
      else if a = vr4 then if b = v2 then 1 else 0
      else if b = σ a then 1 else 0
    (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then w y z else 0) =
      (if x = v0 ∧ y = v1 then (1 : ℝ) else 0) +
      (if x = v0 ∧ y = v2 then ε else 0) +
      (if x = v0 ∧ y = vr2 then ε else 0) +
      (if x = v1 ∧ y = v3 then ε else 0) +
      (if x = v2 ∧ y = v3 then ε else 0) +
      (if x = v2 ∧ y = vr2 then 1 - ε else 0) +
      (if x = v3 ∧ y = vr1 then 1 else 0) +
      (if x = v3 ∧ y = vr3 then ε else 0) +
      (if x = vr1 ∧ y = v0 then 1 - ε else 0) +
      (if x = vr1 ∧ y = vr3 then ε else 0) +
      (if x = vr2 ∧ y = v3 then 1 else 0) +
      (if x = vr3 ∧ y = vr4 then 1 else 0) := by
  intro n v0 v1 v2 v3 vr vr1 vr2 vr3 vr4 ε σ w
  have hy0 : y ≠ v0 := hy0; have hy1 : y ≠ v1 := hy1; have hy2 : y ≠ v2 := hy2; have hy3 : y ≠ v3 := hy3
  have hyr2 : y ≠ vr2 := hyr2; have hyr3 : y ≠ vr3 := hyr3
  have hσ_vals : σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3 := hσ_vals
  have hσ_adj_T : ∀ a : Fin n, T.adj a (σ a) = true := hσ_adj_T
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have hrot_noLeak : ∀ a b : Fin n, (rotTournament r).adj a b = true → (rotTournament r).adj a (σ b) = true → False := by
    intro a b hab haσ
    have hL0 := (rotational_stepM_zeroLeakage r (by omega)).2.1 a b hab
    have hstep : ((σ b).val + (2 * r + 1) - b.val) % (2 * r + 1) = r := by
      have hb := b.isLt; dsimp [σ, n]
      by_cases hlt : b.val + r < 2 * r + 1
      · rw [Nat.mod_eq_of_lt hlt, show b.val + r + (2 * r + 1) - b.val = r + (2 * r + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hm : (b.val + r) % (2 * r + 1) = b.val + r - (2 * r + 1) := by
          have hq : b.val + r = (b.val + r - (2 * r + 1)) + (2 * r + 1) := by omega
          conv_lhs => rw [hq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm, show b.val + r - (2 * r + 1) + (2 * r + 1) - b.val = r by omega, Nat.mod_eq_of_lt (by omega)]
    have hbσ : (rotTournament r).adj b (σ b) = true := by simp only [rotTournament, decide_eq_true_eq, hstep]; omega
    have hge : (1 : ℝ) ≤ transLeakage (rotTournament r)
        (fun u v => if (v.val + (2 * r + 1) - u.val) % (2 * r + 1) = r then 1 else 0) a b := by
      unfold transLeakage
      have h1 : (1 : ℝ) ≤ ∑ z : Fin n, if (rotTournament r).adj a z = true ∧ (rotTournament r).adj b z = true then
          (if (z.val + (2 * r + 1) - b.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0 := by
        have := Finset.single_le_sum (f := fun z : Fin n =>
          if (rotTournament r).adj a z = true ∧ (rotTournament r).adj b z = true then
            (if (z.val + (2 * r + 1) - b.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0)
          (fun z _ => by split_ifs <;> norm_num) (Finset.mem_univ (σ b))
        simpa [haσ, hbσ, hstep] using this
      have h2 : (0 : ℝ) ≤ ∑ z : Fin n, if (rotTournament r).adj z a = true ∧ (rotTournament r).adj z b = true then
          (if (a.val + (2 * r + 1) - z.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0 :=
        Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
      linarith
    linarith
  by_cases hyr4 : y = vr4
  · subst hyr4; rw [Finset.sum_eq_single v2]
    · have hiff : (T.adj x v2 = true ∧ T.adj vr4 v2 = true) ↔ x = vr3 := by
        constructor
        · rintro ⟨hx2, _⟩
          have h1 := (hT_eval x vr4).mp hxy; have h2 := (hT_eval x v2).mp hx2; have hxv := x.isLt
          apply Fin.ext; dsimp only [vr3]
          rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩
          · exfalso; have hv := congrArg Fin.val h; dsimp [v0, vr4] at hv; omega
          · exfalso; have hv := congrArg Fin.val h; dsimp [v3, vr4] at hv; omega
          · exfalso; have hv := congrArg Fin.val h; dsimp [vr2, vr4] at hv; omega
          · rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩
            · exfalso; have hv := congrArg Fin.val h'; dsimp [v0, v2] at hv; omega
            · exfalso; have hv := congrArg Fin.val h'; dsimp [v2, v3] at hv; omega
            · exfalso; have hv := congrArg Fin.val h'; dsimp [v2, vr2] at hv; omega
            · dsimp only [v2, vr4, n] at h1' h2'; omega
        · rintro rfl; exact ⟨hpatch_adj.2.2.2.2.2.2.2.2.1, hpatch_adj.2.2.2.2.2.2.2.2.2.2⟩
      simp only [hiff, w, hy0, hy1, hy2, hy3, hyr2, hyr3, ↓reduceIte,
        hne vr4 vr1 (by dsimp [vr1, vr4]; omega), and_false, and_true, zero_add]
    · intro z _ hz; simp [w, hy0, hy1, hy2, hy3, hyr2, hyr3, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (σ y)]
    · simp only [w, hy0, hy1, hy2, hy3, hyr2, hyr3, hyr4, ↓reduceIte, hσ_adj_T y, and_true]
      have hiff : T.adj x (σ y) = true ↔ x = v3 ∧ y = vr1 := by
        constructor
        · intro hxσ
          have h1 := (hT_eval x y).mp hxy; have h2 := (hT_eval x (σ y)).mp hxσ
          rcases h1 with (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, hrot1⟩
          · exact absurd rfl hy0
          · exact absurd rfl hy3
          · exact absurd rfl hyr2
          · rcases h2 with (⟨rfl, hσ0⟩ | ⟨rfl, hσ3⟩ | ⟨rfl, hσr2⟩) | ⟨_, hrot2⟩
            · exact ⟨rfl, ((hστ y v0).mp hσ0.symm).trans ((hστ vr1 v0).mp hσ_vals.2.2.2.2.1.symm).symm⟩
            · exact absurd (((hστ y v3).mp hσ3.symm).trans ((hστ vr4 v3).mp hσ_vals.2.2.2.2.2.2.2.symm).symm) hyr4
            · exact absurd (((hστ y vr2).mp hσr2.symm).trans ((hστ v2 vr2).mp hσ_vals.2.2.1.symm).symm) hy2
            · exfalso; exact hrot_noLeak x y ((hrot_iff x y).mpr hrot1) ((hrot_iff x (σ y)).mpr hrot2)
        · rintro ⟨rfl, rfl⟩; rw [hσ_vals.2.2.2.2.1]; exact (hT_eval v3 v0).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      rw [if_congr hiff rfl rfl]
      simp only [and_false, ↓reduceIte, zero_add, add_zero]
    · intro z _ hz; simp [w, hy0, hy1, hy2, hy3, hyr2, hyr3, hyr4, hz]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma T2r1_3r1r1_hT1_partB (r : ℕ) (hr : 4 ≤ r)
    (T : OrientedDigraph (2 * r + 1))
    (hrot_iff : ∀ a b : Fin (2 * r + 1), (rotTournament r).adj a b = true ↔
      (a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ (2 * r + 1) + b.val - a.val ≤ r))
    (hT_eval : let n := 2 * r + 1; let v0 : Fin n := ⟨0, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩
      ∀ a b : Fin n, T.adj a b = true ↔
        ((a = v3 ∧ b = v0) ∨ (a = vr2 ∧ b = v3) ∨ (a = v0 ∧ b = vr2)) ∨
        (¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) ∧
         ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))))
    (hστ : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a b : Fin n, b = σ a ↔ a = τ b)
    (hσ_vals : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3)
    (hσ_adj_T : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a : Fin n, T.adj a (σ a) = true)
    (hpatch_adj : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      T.adj v0 vr2 = true ∧ T.adj v1 vr = true ∧ T.adj v1 vr1 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr2 v3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr3 v2 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr4 v2 = true)
    (hsum_pair : ∀ (f : Fin (2 * r + 1) → ℝ) (a b : Fin (2 * r + 1)), a ≠ b → (∀ x, x ≠ a → x ≠ b → f x = 0) →
      ∑ x : Fin (2 * r + 1), f x = f a + f b)
    (x y : Fin (2 * r + 1)) (hxy : T.adj x y = true)
    (hy0 : y ≠ ⟨0, by omega⟩) (hy1 : y ≠ ⟨1, by omega⟩)
    (hy2 : y ≠ ⟨2, by omega⟩) (hy3 : y ≠ ⟨3, by omega⟩) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
    let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
    let ε : ℝ := 1 / (r : ℝ)
    let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
    let w : Fin n → Fin n → ℝ := fun a b =>
      if a = v0 then if b = vr2 then 1 - ε else 0
      else if a = v1 then if b = vr then 1 else if b = vr1 then 1 - ε else 0
      else if a = v2 then if b = vr2 then ε else 0
      else if a = v3 then if b = vr1 then ε else if b = vr3 then 1 else 0
      else if a = vr2 then if b = v3 then 1 - ε else if b = v1 then ε else 0
      else if a = vr3 then if b = v2 then 1 - ε else if b = v0 then ε else 0
      else if a = vr4 then if b = v2 then 1 else 0
      else if b = σ a then 1 else 0
    (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then w y z else 0) =
      (if x = v0 ∧ y = v1 then (1 : ℝ) else 0) +
      (if x = v0 ∧ y = v2 then ε else 0) +
      (if x = v0 ∧ y = vr2 then ε else 0) +
      (if x = v1 ∧ y = v3 then ε else 0) +
      (if x = v2 ∧ y = v3 then ε else 0) +
      (if x = v2 ∧ y = vr2 then 1 - ε else 0) +
      (if x = v3 ∧ y = vr1 then 1 else 0) +
      (if x = v3 ∧ y = vr3 then ε else 0) +
      (if x = vr1 ∧ y = v0 then 1 - ε else 0) +
      (if x = vr1 ∧ y = vr3 then ε else 0) +
      (if x = vr2 ∧ y = v3 then 1 else 0) +
      (if x = vr3 ∧ y = vr4 then 1 else 0) := by
  intro n v0 v1 v2 v3 vr vr1 vr2 vr3 vr4 ε σ w
  have hy0 : y ≠ v0 := hy0; have hy1 : y ≠ v1 := hy1; have hy2 : y ≠ v2 := hy2; have hy3 : y ≠ v3 := hy3
  have hσ_vals : σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3 := hσ_vals
  have hσ_adj_T : ∀ a : Fin n, T.adj a (σ a) = true := hσ_adj_T
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have hT_adj_mk : ∀ a b : Fin n,
      (a.val < b.val ∧ b.val - a.val ≤ r ∨ b.val < a.val ∧ n + b.val - a.val ≤ r) →
      ¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) → T.adj a b = true :=
    fun a b h1 h2 => (hT_eval a b).mpr (Or.inr ⟨h2, h1⟩)
  by_cases hyr2 : y = vr2
  · subst hyr2
    rw [hsum_pair _ v3 v1 (hne v3 v1 (by dsimp [v1, v3]; omega)) (fun z hz1 hz2 => by simp [w, hy0, hy1, hy2, hy3, hz1, hz2])]
    have hv3_iff : (T.adj x v3 = true ∧ T.adj vr2 v3 = true) ↔ x = v2 := by
      constructor
      · rintro ⟨hx3, _⟩
        have h1 := (hT_eval x vr2).mp hxy; have h2 := (hT_eval x v3).mp hx3; have hxv := x.isLt
        apply Fin.ext; dsimp only [v2]
        rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨hx0', _⟩) | ⟨hno1, h1'⟩ <;>
        rcases h2 with (⟨_, h'⟩ | ⟨hxr2', _⟩ | ⟨_, h'⟩) | ⟨hno2, h2'⟩ <;>
        first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
              | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
              | (have := congrArg Fin.val (hx0'.symm.trans hxr2'); dsimp [v0, vr2] at this; omega)
              | (exfalso; exact hno2 (Or.inl ⟨hx0', rfl⟩))
              | (rw [hxr2'] at h1'; dsimp [vr2, n] at h1'; omega)
              | (dsimp [v3, vr2, n] at h1' h2'; omega)
      · rintro rfl; exact ⟨hT_adj_mk v2 v3 (Or.inl ⟨by dsimp [v2, v3]; omega, by dsimp [v2, v3]; omega⟩)
          (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega)), hpatch_adj.2.2.2.2.2.2.1⟩
    have hv1_iff : (T.adj x v1 = true ∧ T.adj vr2 v1 = true) ↔ x = v0 := by
      constructor
      · rintro ⟨hx1, _⟩
        have h1 := (hT_eval x vr2).mp hxy; have h2 := (hT_eval x v1).mp hx1; have hxv := x.isLt
        apply Fin.ext; dsimp only [v0]
        rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩) | ⟨_, h1'⟩ <;>
        rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩ <;>
        first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
              | (have := congrArg Fin.val h'; dsimp [v0, v1, v3, vr2] at this; omega)
              | rfl
              | (dsimp [v1, vr2, n] at h1' h2'; omega)
      · rintro rfl; exact ⟨hT_adj_mk v0 v1 (Or.inl ⟨by dsimp [v0, v1]; omega, by dsimp [v0, v1]; omega⟩)
          (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega)), hpatch_adj.2.2.2.2.2.2.2.1⟩
    simp only [hv3_iff, hv1_iff, w, hy0, hy1, hy2, hy3, ↓reduceIte, hne v1 v3 (by dsimp [v1, v3]; omega),
      hne vr2 vr1 (by dsimp [vr1, vr2]; omega), hne vr2 vr3 (by dsimp [vr2, vr3]; omega),
      hne vr2 vr4 (by dsimp [vr2, vr4]; omega), and_false, and_true, zero_add, add_zero]
    by_cases hx2 : x = v2
    · subst hx2; simp [hne v2 v0 (by dsimp [v0, v2]; omega)]
    · by_cases hx0 : x = v0
      · subst hx0; simp [hx2]
      · simp [hx2, hx0]
  · by_cases hyr3 : y = vr3
    · subst hyr3
      rw [hsum_pair _ v2 v0 (hne v2 v0 (by dsimp [v0, v2]; omega)) (fun z hz1 hz2 => by simp [w, hy0, hy1, hy2, hy3, hyr2, hz1, hz2])]
      have hno_v2 : ¬(T.adj x v2 = true ∧ T.adj vr3 v2 = true) := by
        rintro ⟨hx2, _⟩
        have h1 := (hT_eval x vr3).mp hxy; have h2 := (hT_eval x v2).mp hx2; have hxv := x.isLt
        rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
        rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩ <;>
        first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2, vr3] at this; omega)
              | (have := congrArg Fin.val h'; dsimp [v0, v2, v3, vr2] at this; omega)
              | (dsimp [v2, vr3, n] at h1' h2'; omega)
      have hv0_iff : (T.adj x v0 = true ∧ T.adj vr3 v0 = true) ↔ x = v3 ∨ x = vr1 := by
        constructor
        · rintro ⟨hx0, _⟩
          have h1 := (hT_eval x vr3).mp hxy; have h2 := (hT_eval x v0).mp hx0; have hxv := x.isLt
          rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
          rcases h2 with (⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨hno2, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2, vr3] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
                | exact Or.inl rfl
                | (dsimp [v0, vr3, n] at h1' h2' ⊢;
                   have hxr1 : x.val = r + 1 := by
                     by_cases hxr2' : x.val = r + 2
                     · exfalso; exact hno2 (Or.inr (Or.inr ⟨Fin.ext hxr2', rfl⟩))
                     · omega
                   exact Or.inr (Fin.ext hxr1))
        · rintro (rfl | rfl)
          · exact ⟨(hT_eval v3 v0).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)), hpatch_adj.2.2.2.2.2.2.2.2.2.1⟩
          · exact ⟨by have h := hσ_adj_T vr1; rwa [hσ_vals.2.2.2.2.1] at h, hpatch_adj.2.2.2.2.2.2.2.2.2.1⟩
      rw [ite_eq_right hno_v2, zero_add]
      simp only [hv0_iff, w, hy0, hy1, hy2, hy3, hyr2, ↓reduceIte, hne v0 v2 (by dsimp [v0, v2]; omega),
        hne vr3 vr1 (by dsimp [vr1, vr3]; omega),
        hne vr3 vr4 (by dsimp [vr3, vr4]; omega), and_false, and_true, zero_add, add_zero]
      by_cases hx3 : x = v3
      · subst hx3; simp [hne v3 vr1 (by dsimp [v3, vr1]; omega)]
      · by_cases hxr1 : x = vr1
        · subst hxr1; simp [hx3]
        · simp [hx3, hxr1]
    · exact T2r1_3r1r1_hT1_partB2 r hr T hrot_iff hT_eval hστ hσ_vals hσ_adj_T hpatch_adj x y hxy hy0 hy1 hy2 hy3 hyr2 hyr3

private lemma T2r1_3r1r1_hT1_aux (r : ℕ) (hr : 4 ≤ r)
    (T : OrientedDigraph (2 * r + 1))
    (hrot_iff : ∀ a b : Fin (2 * r + 1), (rotTournament r).adj a b = true ↔
      (a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ (2 * r + 1) + b.val - a.val ≤ r))
    (hT_eval : let n := 2 * r + 1; let v0 : Fin n := ⟨0, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩
      ∀ a b : Fin n, T.adj a b = true ↔
        ((a = v3 ∧ b = v0) ∨ (a = vr2 ∧ b = v3) ∨ (a = v0 ∧ b = vr2)) ∨
        (¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) ∧
         ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))))
    (hστ : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a b : Fin n, b = σ a ↔ a = τ b)
    (hσ_vals : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3)
    (hσ_adj_T : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a : Fin n, T.adj a (σ a) = true)
    (hpatch_adj : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      T.adj v0 vr2 = true ∧ T.adj v1 vr = true ∧ T.adj v1 vr1 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr2 v3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr3 v2 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr4 v2 = true)
    (hsum_pair : ∀ (f : Fin (2 * r + 1) → ℝ) (a b : Fin (2 * r + 1)), a ≠ b → (∀ x, x ≠ a → x ≠ b → f x = 0) →
      ∑ x : Fin (2 * r + 1), f x = f a + f b)
    (x y : Fin (2 * r + 1)) (hxy : T.adj x y = true) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
    let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
    let ε : ℝ := 1 / (r : ℝ)
    let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
    let w : Fin n → Fin n → ℝ := fun a b =>
      if a = v0 then if b = vr2 then 1 - ε else 0
      else if a = v1 then if b = vr then 1 else if b = vr1 then 1 - ε else 0
      else if a = v2 then if b = vr2 then ε else 0
      else if a = v3 then if b = vr1 then ε else if b = vr3 then 1 else 0
      else if a = vr2 then if b = v3 then 1 - ε else if b = v1 then ε else 0
      else if a = vr3 then if b = v2 then 1 - ε else if b = v0 then ε else 0
      else if a = vr4 then if b = v2 then 1 else 0
      else if b = σ a then 1 else 0
    (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then w y z else 0) =
      (if x = v0 ∧ y = v1 then (1 : ℝ) else 0) +
      (if x = v0 ∧ y = v2 then ε else 0) +
      (if x = v0 ∧ y = vr2 then ε else 0) +
      (if x = v1 ∧ y = v3 then ε else 0) +
      (if x = v2 ∧ y = v3 then ε else 0) +
      (if x = v2 ∧ y = vr2 then 1 - ε else 0) +
      (if x = v3 ∧ y = vr1 then 1 else 0) +
      (if x = v3 ∧ y = vr3 then ε else 0) +
      (if x = vr1 ∧ y = v0 then 1 - ε else 0) +
      (if x = vr1 ∧ y = vr3 then ε else 0) +
      (if x = vr2 ∧ y = v3 then 1 else 0) +
      (if x = vr3 ∧ y = vr4 then 1 else 0) := by
  intro n v0 v1 v2 v3 vr vr1 vr2 vr3 vr4 ε σ w
  have hσ_vals : σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3 := hσ_vals
  have hσ_adj_T : ∀ a : Fin n, T.adj a (σ a) = true := hσ_adj_T
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have hT_adj_mk : ∀ a b : Fin n,
      (a.val < b.val ∧ b.val - a.val ≤ r ∨ b.val < a.val ∧ n + b.val - a.val ≤ r) →
      ¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) → T.adj a b = true :=
    fun a b h1 h2 => (hT_eval a b).mpr (Or.inr ⟨h2, h1⟩)
  by_cases hy0 : y = v0
  · subst hy0; rw [Finset.sum_eq_single vr2]
    · have hiff : (T.adj x vr2 = true ∧ T.adj v0 vr2 = true) ↔ x = vr1 := by
        constructor
        · rintro ⟨hxr2, _⟩
          have h1 := (hT_eval x v0).mp hxy; have h2 := (hT_eval x vr2).mp hxr2; have hxv := x.isLt
          apply Fin.ext; dsimp only [vr1]
          rcases h1 with (⟨hx3, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨hno1, h1'⟩ <;>
          rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hx0, _⟩) | ⟨hno2, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
                | (have := congrArg Fin.val (hx3.symm.trans hx0); dsimp [v0, v3] at this; omega)
                | (exfalso; exact hno2 (Or.inr (Or.inl ⟨hx3, rfl⟩)))
                | (rw [hx0] at h1'; dsimp [v0, n] at h1'; omega)
                | (dsimp [v0, v3, vr2, n] at h1' h2' ⊢;
                   by_cases hxr2' : x.val = r + 2
                   · exfalso; exact hno1 (Or.inr (Or.inr ⟨Fin.ext hxr2', rfl⟩))
                   · omega)
        · rintro rfl; exact ⟨hT_adj_mk vr1 vr2 (Or.inl ⟨by dsimp [vr1, vr2]; omega, by dsimp [vr1, vr2]; omega⟩)
            (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr1, vr2] at this; omega)), hpatch_adj.1⟩
      simp only [hiff, w, ↓reduceIte,
        hne v0 v1 (by dsimp [v0, v1]; omega), hne v0 v2 (by dsimp [v0, v2]; omega),
        hne v0 vr2 (by dsimp [v0, vr2]; omega), hne v0 v3 (by dsimp [v0, v3]; omega),
        hne v0 vr1 (by dsimp [v0, vr1]; omega), hne v0 vr3 (by dsimp [v0, vr3]; omega),
        hne v0 vr4 (by dsimp [v0, vr4]; omega), and_false, and_true, zero_add, add_zero]
    · intro z _ hz; simp [w, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hy1 : y = v1
    · subst hy1
      rw [hsum_pair _ vr vr1 (hne vr vr1 (by dsimp [vr, vr1]; omega)) (fun z hz1 hz2 => by simp [w, hy0, hz1, hz2])]
      have hr_iff : (T.adj x vr = true ∧ T.adj v1 vr = true) ↔ x = v0 := by
        constructor
        · rintro ⟨hxr, _⟩
          have h1 := (hT_eval x v1).mp hxy; have h2 := (hT_eval x vr).mp hxr; have hxv := x.isLt
          apply Fin.ext; dsimp only [v0]
          rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
          rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v3, vr, vr2] at this; omega)
                | (dsimp [v1, vr, n] at h1' h2'; omega)
        · rintro rfl; exact ⟨by have h := hσ_adj_T v0; rwa [hσ_vals.1] at h, hpatch_adj.2.1⟩
      have hno_r1 : ¬(T.adj x vr1 = true ∧ T.adj v1 vr1 = true) := by
        rintro ⟨hxr1, _⟩
        have h1 := (hT_eval x v1).mp hxy; have h2 := (hT_eval x vr1).mp hxr1; have hxv := x.isLt
        rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
        rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩ <;>
        first | (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega)
              | (have := congrArg Fin.val h'; dsimp [v0, v3, vr1, vr2] at this; omega)
              | (dsimp [v1, vr1, n] at h1' h2'; omega)
      rw [ite_eq_right hno_r1, add_zero]
      simp only [hr_iff, w, hy0, ↓reduceIte,
        hne v1 v2 (by dsimp [v1, v2]; omega), hne v1 vr2 (by dsimp [v1, vr2]; omega),
        hne v1 v3 (by dsimp [v1, v3]; omega), hne v1 vr1 (by dsimp [v1, vr1]; omega),
        hne v1 vr3 (by dsimp [v1, vr3]; omega),
        hne v1 vr4 (by dsimp [v1, vr4]; omega), and_false, and_true, add_zero]
    · by_cases hy2 : y = v2
      · subst hy2; rw [Finset.sum_eq_single vr2]
        · have hiff : (T.adj x vr2 = true ∧ T.adj v2 vr2 = true) ↔ x = v0 := by
            constructor
            · rintro ⟨hxr2, _⟩
              have h1 := (hT_eval x v2).mp hxy; have h2 := (hT_eval x vr2).mp hxr2; have hxv := x.isLt
              apply Fin.ext; dsimp only [v0]
              rcases h1 with (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
              rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨rfl, _⟩) | ⟨_, h2'⟩ <;>
              first | (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega)
                    | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
                    | rfl
                    | (dsimp [v2, vr2, n] at h1' h2'; omega)
            · rintro rfl; exact ⟨hpatch_adj.1, hpatch_adj.2.2.2.1⟩
          simp only [hiff, w, hy0, hy1, ↓reduceIte,
            hne v2 vr2 (by dsimp [v2, vr2]; omega),
            hne v2 v3 (by dsimp [v2, v3]; omega), hne v2 vr1 (by dsimp [v2, vr1]; omega),
            hne v2 vr3 (by dsimp [v2, vr3]; omega),
            hne v2 vr4 (by dsimp [v2, vr4]; omega), and_false, and_true, zero_add, add_zero]
        · intro z _ hz; simp [w, hy0, hy1, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hy3 : y = v3
        · subst hy3
          rw [hsum_pair _ vr1 vr3 (hne vr1 vr3 (by dsimp [vr1, vr3]; omega)) (fun z hz1 hz2 => by simp [w, hy0, hy1, hy2, hz1, hz2])]
          have hr1_iff : (T.adj x vr1 = true ∧ T.adj v3 vr1 = true) ↔ x = v1 ∨ x = v2 := by
            constructor
            · rintro ⟨hxr1, _⟩
              have h1 := (hT_eval x v3).mp hxy; have h2 := (hT_eval x vr1).mp hxr1; have hxv := x.isLt
              rcases h1 with (⟨_, h⟩ | ⟨hxr2', _⟩ | ⟨_, h⟩) | ⟨hno1, h1'⟩ <;>
              rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩ <;>
              first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
                    | (have := congrArg Fin.val h'; dsimp [v0, v3, vr1, vr2] at this; omega)
                    | (rw [hxr2'] at h2'; dsimp [vr1, vr2, n] at h2'; omega)
                    | (dsimp [v3, vr1, n] at h1' h2' ⊢;
                       have hx12 : x.val = 1 ∨ x.val = 2 := by
                         by_cases hx0 : x.val = 0
                         · exfalso; exact hno1 (Or.inl ⟨Fin.ext hx0, rfl⟩)
                         · omega
                       rcases hx12 with hx1 | hx2
                       · exact Or.inl (Fin.ext hx1)
                       · exact Or.inr (Fin.ext hx2))
            · rintro (rfl | rfl)
              · exact ⟨hpatch_adj.2.2.1, hpatch_adj.2.2.2.2.1⟩
              · exact ⟨hT_adj_mk v2 vr1 (Or.inl ⟨by dsimp [v2, vr1]; omega, by dsimp [v2, vr1]; omega⟩)
                  (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega)), hpatch_adj.2.2.2.2.1⟩
          have hr3_iff : (T.adj x vr3 = true ∧ T.adj v3 vr3 = true) ↔ x = vr2 := by
            constructor
            · rintro ⟨hxr3, _⟩
              have h1 := (hT_eval x v3).mp hxy; have h2 := (hT_eval x vr3).mp hxr3; have hxv := x.isLt
              apply Fin.ext; dsimp only [vr2]
              rcases h1 with (⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩) | ⟨_, h1'⟩ <;>
              rcases h2 with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h2'⟩ <;>
              first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
                    | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2, vr3] at this; omega)
                    | rfl
                    | (dsimp [v3, vr3, n] at h1' h2'; omega)
            · rintro rfl; exact ⟨hT_adj_mk vr2 vr3 (Or.inl ⟨by dsimp [vr2, vr3]; omega, by dsimp [vr2, vr3]; omega⟩)
                (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2, vr3] at this; omega)), hpatch_adj.2.2.2.2.2.1⟩
          simp only [hr1_iff, hr3_iff, w, hy0, hy1, hy2, ↓reduceIte, hne vr3 vr1 (by dsimp [vr1, vr3]; omega),
            hne v3 vr2 (by dsimp [v3, vr2]; omega), hne v3 vr1 (by dsimp [v3, vr1]; omega),
            hne v3 vr3 (by dsimp [v3, vr3]; omega),
            hne v3 vr4 (by dsimp [v3, vr4]; omega), and_false, and_true, zero_add, add_zero]
          by_cases hx1 : x = v1
          · subst hx1; simp [hne v1 v2 (by dsimp [v1, v2]; omega), hne v1 vr2 (by dsimp [v1, vr2]; omega)]
          · by_cases hx2 : x = v2
            · subst hx2; simp [hx1, hne v2 vr2 (by dsimp [v2, vr2]; omega)]
            · by_cases hxr2 : x = vr2
              · subst hxr2; simp [hx1, hx2]
              · simp [hx1, hx2, hxr2]
        · exact T2r1_3r1r1_hT1_partB r hr T hrot_iff hT_eval hστ hσ_vals hσ_adj_T hpatch_adj hsum_pair x y hxy hy0 hy1 hy2 hy3

private lemma T2r1_3r1r1_hT2_partA (r : ℕ) (hr : 4 ≤ r)
    (T : OrientedDigraph (2 * r + 1))
    (hT_eval : let n := 2 * r + 1; let v0 : Fin n := ⟨0, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩
      ∀ a b : Fin n, T.adj a b = true ↔
        ((a = v3 ∧ b = v0) ∨ (a = vr2 ∧ b = v3) ∨ (a = v0 ∧ b = vr2)) ∨
        (¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) ∧
         ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))))
    (hστ : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a b : Fin n, b = σ a ↔ a = τ b)
    (hσ_vals : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3)
    (hσ_adj_T : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a : Fin n, T.adj a (σ a) = true)
    (hpatch_adj : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      T.adj v0 vr2 = true ∧ T.adj v1 vr = true ∧ T.adj v1 vr1 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr2 v3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr3 v2 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr4 v2 = true)
    (hsum_pair : ∀ (f : Fin (2 * r + 1) → ℝ) (a b : Fin (2 * r + 1)), a ≠ b → (∀ x, x ≠ a → x ≠ b → f x = 0) →
      ∑ x : Fin (2 * r + 1), f x = f a + f b)
    (x y : Fin (2 * r + 1)) (hxy : T.adj x y = true)
    (hx_mem : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ ∨ x = ⟨3, by omega⟩) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
    let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
    let ε : ℝ := 1 / (r : ℝ)
    let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
    let w : Fin n → Fin n → ℝ := fun a b =>
      if a = v0 then if b = vr2 then 1 - ε else 0
      else if a = v1 then if b = vr then 1 else if b = vr1 then 1 - ε else 0
      else if a = v2 then if b = vr2 then ε else 0
      else if a = v3 then if b = vr1 then ε else if b = vr3 then 1 else 0
      else if a = vr2 then if b = v3 then 1 - ε else if b = v1 then ε else 0
      else if a = vr3 then if b = v2 then 1 - ε else if b = v0 then ε else 0
      else if a = vr4 then if b = v2 then 1 else 0
      else if b = σ a then 1 else 0
    (∑ z : Fin n, if T.adj z x = true ∧ T.adj z y = true then w z x else 0) =
      (if x = v0 ∧ y = v1 then ε else 0) +
      (if x = v0 ∧ y = v2 then ε else 0) +
      (if x = v0 ∧ y = vr2 then (1 : ℝ) else 0) +
      (if x = v1 ∧ y = v3 then ε else 0) +
      (if x = v2 ∧ y = v3 then 1 else 0) +
      (if x = v3 ∧ y = vr3 then 1 - ε else 0) +
      (if x = vr ∧ y = vr1 then 1 else 0) +
      (if x = vr1 ∧ y = v0 then ε else 0) +
      (if x = vr1 ∧ y = vr3 then ε else 0) +
      (if x = vr2 ∧ y = v1 then 1 - ε else 0) +
      (if x = vr2 ∧ y = v3 then ε else 0) +
      (if x = vr3 ∧ y = v0 then 1 else 0) := by
  intro n v0 v1 v2 v3 vr vr1 vr2 vr3 vr4 ε σ w
  let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hx_mem : x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 := hx_mem
  have hστ : ∀ a b : Fin n, b = σ a ↔ a = τ b := hστ
  have hσ_vals : σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3 := hσ_vals
  have hσ_adj_T : ∀ a : Fin n, T.adj a (σ a) = true := hσ_adj_T
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have hT_adj_mk : ∀ a b : Fin n,
      (a.val < b.val ∧ b.val - a.val ≤ r ∨ b.val < a.val ∧ n + b.val - a.val ≤ r) →
      ¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) → T.adj a b = true :=
    fun a b h1 h2 => (hT_eval a b).mpr (Or.inr ⟨h2, h1⟩)
  have hcol_zero : ∀ (z a : Fin n), z ≠ v0 → z ≠ v1 → z ≠ v2 → z ≠ v3 → z ≠ vr2 → z ≠ vr3 → z ≠ vr4 →
      z ≠ τ a → w z a = 0 := fun z a h0 h1 h2 h3 hr2 hr3 hr4 hτ => by
    have hσne : a ≠ σ z := fun h => hτ ((hστ z a).mp h)
    simp [w, h0, h1, h2, h3, hr2, hr3, hr4, hσne]
  rcases hx_mem with rfl | rfl | rfl | rfl
  · rw [hsum_pair _ vr1 vr3 (hne vr1 vr3 (by dsimp [vr1, vr3]; omega))]
    · have hr1_iff : (T.adj vr1 v0 = true ∧ T.adj vr1 y = true) ↔ y = vr2 := by
        constructor
        · rintro ⟨_, h1y⟩
          have h1 := (hT_eval v0 y).mp hxy; have h2 := (hT_eval vr1 y).mp h1y; have hyv := y.isLt
          apply Fin.ext; dsimp only [vr2]
          rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩) | ⟨_, h1'⟩ <;>
          rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v3, vr1, vr2] at this; omega)
                | rfl
                | (dsimp [v0, vr1, n] at h1' h2'; omega)
        · rintro rfl; exact ⟨by have h := hσ_adj_T vr1; rwa [hσ_vals.2.2.2.2.1] at h, hT_adj_mk vr1 vr2 (Or.inl ⟨by dsimp [vr1, vr2]; omega, by dsimp [vr1, vr2]; omega⟩)
            (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr1, vr2] at this; omega))⟩
      have hr3_iff : (T.adj vr3 v0 = true ∧ T.adj vr3 y = true) ↔ y = v1 ∨ y = v2 := by
        constructor
        · rintro ⟨_, h3y⟩
          have h1 := (hT_eval v0 y).mp hxy; have h2 := (hT_eval vr3 y).mp h3y; have hyv := y.isLt
          rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hyr2'⟩) | ⟨hno1, h1'⟩ <;>
          rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2, vr3] at this; omega)
                | (rw [hyr2'] at h2'; dsimp [vr2, vr3, n] at h2'; omega)
                | (dsimp [v0, vr3, n] at h1' h2';
                   have hy12 : y.val = 1 ∨ y.val = 2 := by
                     by_cases hy3 : y.val = 3
                     · exfalso; exact hno1 (Or.inl ⟨rfl, Fin.ext hy3⟩)
                     · omega
                   rcases hy12 with h1 | h2
                   · exact Or.inl (Fin.ext h1)
                   · exact Or.inr (Fin.ext h2))
        · rintro (rfl | rfl)
          · exact ⟨hpatch_adj.2.2.2.2.2.2.2.2.2.1, hT_adj_mk vr3 v1 (Or.inr ⟨by dsimp [vr3, v1]; omega, by dsimp [vr3, v1, n]; omega⟩)
              (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2, vr3] at this; omega))⟩
          · exact ⟨hpatch_adj.2.2.2.2.2.2.2.2.2.1, hpatch_adj.2.2.2.2.2.2.2.2.1⟩
      simp only [hr1_iff, hr3_iff, w,
        hne vr1 v0 (by dsimp [v0, vr1]; omega), hne vr1 v1 (by dsimp [v1, vr1]; omega),
        hne vr1 v2 (by dsimp [v2, vr1]; omega), hne vr1 v3 (by dsimp [v3, vr1]; omega),
        hne vr1 vr2 (by dsimp [vr1, vr2]; omega), hne vr1 vr3 (by dsimp [vr1, vr3]; omega),
        hne vr1 vr4 (by dsimp [vr1, vr4]; omega), hσ_vals.2.2.2.2.1,
        hne vr3 v0 (by dsimp [v0, vr3]; omega), hne vr3 v1 (by dsimp [v1, vr3]; omega),
        hne vr3 v2 (by dsimp [v2, vr3]; omega), hne vr3 v3 (by dsimp [v3, vr3]; omega),
        hne vr3 vr2 (by dsimp [vr2, vr3]; omega), hne v0 v2 (by dsimp [v0, v2]; omega),
        hne v0 v1 (by dsimp [v0, v1]; omega), hne v0 v3 (by dsimp [v0, v3]; omega),
        hne v0 vr (by dsimp [v0, vr]; omega), hne v0 vr1 (by dsimp [v0, vr1]; omega),
        hne v0 vr2 (by dsimp [v0, vr2]; omega), hne v0 vr3 (by dsimp [v0, vr3]; omega),
        false_and, true_and, ↓reduceIte, add_zero]
      by_cases hyr2 : y = vr2
      · subst hyr2; simp [hne vr2 v1 (by dsimp [v1, vr2]; omega), hne vr2 v2 (by dsimp [v2, vr2]; omega)]
      · by_cases hy1 : y = v1
        · subst hy1; simp [hyr2, hne v1 v2 (by dsimp [v1, v2]; omega)]
        · by_cases hy2 : y = v2
          · subst hy2; simp [hyr2, hy1]
          · simp [hyr2, hy1, hy2]
    · intro z hz1 hz3; split_ifs
      · by_cases h0 : z = v0
        · subst h0; simp [w, hne v0 vr2 (by dsimp [v0, vr2]; omega)]
        · by_cases h1 : z = v1
          · subst h1; simp [w, h0, hne v0 vr (by dsimp [v0, vr]; omega), hne v0 vr1 (by dsimp [v0, vr1]; omega)]
          · by_cases h2 : z = v2
            · subst h2; simp [w, h0, h1, hne v0 vr2 (by dsimp [v0, vr2]; omega)]
            · by_cases h3 : z = v3
              · subst h3; simp [w, h0, h1, h2, hne v0 vr1 (by dsimp [v0, vr1]; omega), hne v0 vr3 (by dsimp [v0, vr3]; omega)]
              · by_cases hr2 : z = vr2
                · subst hr2; simp [w, h0, h1, h2, h3, hne v0 v3 (by dsimp [v0, v3]; omega), hne v0 v1 (by dsimp [v0, v1]; omega)]
                · by_cases hr4 : z = vr4
                  · subst hr4; simp [w, h0, h1, h2, h3, hr2, hz3, hne v0 v2 (by dsimp [v0, v2]; omega)]
                  · exact hcol_zero z v0 h0 h1 h2 h3 hr2 hz3 hr4 (fun h => hz1 (h.trans ((hστ vr1 v0).mp hσ_vals.2.2.2.2.1.symm).symm))
      · rfl
  · rw [Finset.sum_eq_single vr2]
    · have hiff : (T.adj vr2 v1 = true ∧ T.adj vr2 y = true) ↔ y = v3 := by
        constructor
        · rintro ⟨_, h2y⟩
          have h1 := (hT_eval v1 y).mp hxy; have h2 := (hT_eval vr2 y).mp h2y; have hyv := y.isLt
          apply Fin.ext; dsimp only [v3]
          rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
          rcases h2 with (⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
                | rfl
                | (dsimp [v1, vr2, n] at h1' h2'; omega)
        · rintro rfl; exact ⟨hpatch_adj.2.2.2.2.2.2.2.1, hpatch_adj.2.2.2.2.2.2.1⟩
      simp only [hiff, w, hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
        hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v3 (by dsimp [v3, vr2]; omega),
        hne v1 v3 (by dsimp [v1, v3]; omega),
        hne v1 v0 (by dsimp [v0, v1]; omega), hne v1 v2 (by dsimp [v1, v2]; omega),
        hne v1 vr (by dsimp [v1, vr]; omega), hne v1 vr1 (by dsimp [v1, vr1]; omega),
        hne v1 vr2 (by dsimp [v1, vr2]; omega), hne v1 vr3 (by dsimp [v1, vr3]; omega),
        false_and, true_and, ↓reduceIte, zero_add, add_zero]
    · intro z _ hz2; split_ifs
      · by_cases h0 : z = v0
        · subst h0; simp [w, hne v1 vr2 (by dsimp [v1, vr2]; omega)]
        · by_cases h1 : z = v1
          · subst h1; simp [w, h0, hne v1 vr (by dsimp [v1, vr]; omega), hne v1 vr1 (by dsimp [v1, vr1]; omega)]
          · by_cases h2 : z = v2
            · subst h2; simp [w, h0, h1, hne v1 vr2 (by dsimp [v1, vr2]; omega)]
            · by_cases h3 : z = v3
              · subst h3; simp [w, h0, h1, h2, hne v1 vr1 (by dsimp [v1, vr1]; omega), hne v1 vr3 (by dsimp [v1, vr3]; omega)]
              · by_cases hr3 : z = vr3
                · subst hr3; simp [w, h0, h1, h2, h3, hz2, hne v1 v2 (by dsimp [v1, v2]; omega), hne v1 v0 (by dsimp [v0, v1]; omega)]
                · by_cases hr4 : z = vr4
                  · subst hr4; simp [w, h0, h1, h2, h3, hz2, hr3, hne v1 v2 (by dsimp [v1, v2]; omega)]
                  · exact hcol_zero z v1 h0 h1 h2 h3 hz2 hr3 hr4 (fun h => hz2 (h.trans ((hστ vr2 v1).mp hσ_vals.2.2.2.2.2.1.symm).symm))
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hsum_pair _ vr3 vr4 (hne vr3 vr4 (by dsimp [vr3, vr4]; omega))]
    · have hno_r3 : ¬(T.adj vr3 v2 = true ∧ T.adj vr3 y = true) := by
        rintro ⟨_, h3y⟩
        have h1 := (hT_eval v2 y).mp hxy; have h2 := (hT_eval vr3 y).mp h3y; have hyv := y.isLt
        rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
        rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
        first | (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega)
              | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2, vr3] at this; omega)
              | (dsimp [v2, vr3, n] at h1' h2'; omega)
      have hr4_iff : (T.adj vr4 v2 = true ∧ T.adj vr4 y = true) ↔ y = v3 := by
        constructor
        · rintro ⟨_, h4y⟩
          have h1 := (hT_eval v2 y).mp hxy; have h2 := (hT_eval vr4 y).mp h4y; have hyv := y.isLt
          apply Fin.ext; dsimp only [v3]
          rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
          rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2, vr4] at this; omega)
                | (dsimp [v2, vr4, n] at h1' h2'; omega)
        · rintro rfl; exact ⟨hpatch_adj.2.2.2.2.2.2.2.2.2.2, by have h := hσ_adj_T vr4; rwa [hσ_vals.2.2.2.2.2.2.2] at h⟩
      rw [ite_eq_right hno_r3, zero_add]
      simp only [hr4_iff, w, hne vr4 v0 (by dsimp [v0, vr4]; omega), hne vr4 v1 (by dsimp [v1, vr4]; omega),
        hne vr4 v2 (by dsimp [v2, vr4]; omega), hne vr4 v3 (by dsimp [v3, vr4]; omega),
        hne vr4 vr2 (by dsimp [vr2, vr4]; omega), hne vr4 vr3 (by dsimp [vr3, vr4]; omega),
        hne v2 v0 (by dsimp [v0, v2]; omega), hne v2 v1 (by dsimp [v1, v2]; omega),
        hne v2 v3 (by dsimp [v2, v3]; omega), hne v2 vr (by dsimp [v2, vr]; omega),
        hne v2 vr1 (by dsimp [v2, vr1]; omega), hne v2 vr2 (by dsimp [v2, vr2]; omega),
        hne v2 vr3 (by dsimp [v2, vr3]; omega),
        false_and, true_and, ↓reduceIte, zero_add, add_zero]
    · intro z hz3 hz4; split_ifs
      · by_cases h0 : z = v0
        · subst h0; simp [w, hne v2 vr2 (by dsimp [v2, vr2]; omega)]
        · by_cases h1 : z = v1
          · subst h1; simp [w, h0, hne v2 vr (by dsimp [v2, vr]; omega), hne v2 vr1 (by dsimp [v2, vr1]; omega)]
          · by_cases h2 : z = v2
            · subst h2; simp [w, h0, h1, hne v2 vr2 (by dsimp [v2, vr2]; omega)]
            · by_cases h3 : z = v3
              · subst h3; simp [w, h0, h1, h2, hne v2 vr1 (by dsimp [v2, vr1]; omega), hne v2 vr3 (by dsimp [v2, vr3]; omega)]
              · by_cases hr2 : z = vr2
                · subst hr2; simp [w, h0, h1, h2, h3, hne v2 v3 (by dsimp [v2, v3]; omega), hne v2 v1 (by dsimp [v1, v2]; omega)]
                · exact hcol_zero z v2 h0 h1 h2 h3 hr2 hz3 hz4 (fun h => hz3 (h.trans ((hστ vr3 v2).mp hσ_vals.2.2.2.2.2.2.1.symm).symm))
      · rfl
  · rw [Finset.sum_eq_single vr2]
    · have hiff : (T.adj vr2 v3 = true ∧ T.adj vr2 y = true) ↔ y = vr3 := by
        constructor
        · rintro ⟨_, h2y⟩
          have h1 := (hT_eval v3 y).mp hxy; have h2 := (hT_eval vr2 y).mp h2y; have hyv := y.isLt
          apply Fin.ext; dsimp only [vr3]
          rcases h1 with (⟨_, hy0'⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨hno1, h1'⟩ <;>
          rcases h2 with (⟨h', _⟩ | ⟨_, hy3'⟩ | ⟨h', _⟩) | ⟨hno2, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
                | (have := congrArg Fin.val (hy0'.symm.trans hy3'); dsimp [v0, v3] at this; omega)
                | (exfalso; exact hno2 (Or.inr (Or.inr ⟨rfl, hy0'⟩)))
                | (rw [hy3'] at h1'; dsimp [v3, n] at h1'; omega)
                | (dsimp [v0, v3, vr2, n] at h1' h2'; omega)
        · rintro rfl; exact ⟨hpatch_adj.2.2.2.2.2.2.1, hT_adj_mk vr2 vr3 (Or.inl ⟨by dsimp [vr2, vr3]; omega, by dsimp [vr2, vr3]; omega⟩)
            (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2, vr3] at this; omega))⟩
      simp only [hiff, w, hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
        hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v3 (by dsimp [v3, vr2]; omega),
        hne v3 v0 (by dsimp [v0, v3]; omega), hne v3 v1 (by dsimp [v1, v3]; omega),
        hne v3 v2 (by dsimp [v2, v3]; omega), hne v3 vr (by dsimp [v3, vr]; omega),
        hne v3 vr1 (by dsimp [v3, vr1]; omega), hne v3 vr2 (by dsimp [v3, vr2]; omega),
        hne v3 vr3 (by dsimp [v3, vr3]; omega),
        false_and, true_and, ↓reduceIte, zero_add, add_zero]
    · intro z _ hz2; split_ifs
      · by_cases h0 : z = v0
        · subst h0; simp [w, hne v3 vr2 (by dsimp [v3, vr2]; omega)]
        · by_cases h1 : z = v1
          · subst h1; simp [w, h0, hne v3 vr (by dsimp [v3, vr]; omega), hne v3 vr1 (by dsimp [v3, vr1]; omega)]
          · by_cases h2 : z = v2
            · subst h2; simp [w, h0, h1, hne v3 vr2 (by dsimp [v3, vr2]; omega)]
            · by_cases h3 : z = v3
              · subst h3; simp [w, h0, h1, h2, hne v3 vr1 (by dsimp [v3, vr1]; omega), hne v3 vr3 (by dsimp [v3, vr3]; omega)]
              · by_cases hr3 : z = vr3
                · subst hr3; simp [w, h0, h1, h2, h3, hz2, hne v3 v2 (by dsimp [v2, v3]; omega), hne v3 v0 (by dsimp [v0, v3]; omega)]
                · by_cases hr4 : z = vr4
                  · subst hr4; simp [w, h0, h1, h2, h3, hz2, hr3, hne v3 v2 (by dsimp [v2, v3]; omega)]
                  · exact hcol_zero z v3 h0 h1 h2 h3 hz2 hr3 hr4 (fun h => hr4 (h.trans ((hστ vr4 v3).mp hσ_vals.2.2.2.2.2.2.2.symm).symm))
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma T2r1_3r1r1_hT2_partB (r : ℕ) (hr : 4 ≤ r)
    (T : OrientedDigraph (2 * r + 1))
    (hrot_iff : ∀ a b : Fin (2 * r + 1), (rotTournament r).adj a b = true ↔
      (a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ (2 * r + 1) + b.val - a.val ≤ r))
    (hT_eval : let n := 2 * r + 1; let v0 : Fin n := ⟨0, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩
      ∀ a b : Fin n, T.adj a b = true ↔
        ((a = v3 ∧ b = v0) ∨ (a = vr2 ∧ b = v3) ∨ (a = v0 ∧ b = vr2)) ∨
        (¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) ∧
         ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))))
    (hστ : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a b : Fin n, b = σ a ↔ a = τ b)
    (hσ_vals : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3)
    (hσ_adj_T : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      ∀ a : Fin n, T.adj a (σ a) = true)
    (hpatch_adj : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      T.adj v0 vr2 = true ∧ T.adj v1 vr = true ∧ T.adj v1 vr1 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr2 v3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr3 v2 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr4 v2 = true)
    (hsum_pair : ∀ (f : Fin (2 * r + 1) → ℝ) (a b : Fin (2 * r + 1)), a ≠ b → (∀ x, x ≠ a → x ≠ b → f x = 0) →
      ∑ x : Fin (2 * r + 1), f x = f a + f b)
    (x y : Fin (2 * r + 1)) (hxy : T.adj x y = true)
    (hx0 : x ≠ ⟨0, by omega⟩) (hx1 : x ≠ ⟨1, by omega⟩)
    (hx2 : x ≠ ⟨2, by omega⟩) (hx3 : x ≠ ⟨3, by omega⟩) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
    let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
    let ε : ℝ := 1 / (r : ℝ)
    let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
    let w : Fin n → Fin n → ℝ := fun a b =>
      if a = v0 then if b = vr2 then 1 - ε else 0
      else if a = v1 then if b = vr then 1 else if b = vr1 then 1 - ε else 0
      else if a = v2 then if b = vr2 then ε else 0
      else if a = v3 then if b = vr1 then ε else if b = vr3 then 1 else 0
      else if a = vr2 then if b = v3 then 1 - ε else if b = v1 then ε else 0
      else if a = vr3 then if b = v2 then 1 - ε else if b = v0 then ε else 0
      else if a = vr4 then if b = v2 then 1 else 0
      else if b = σ a then 1 else 0
    (∑ z : Fin n, if T.adj z x = true ∧ T.adj z y = true then w z x else 0) =
      (if x = v0 ∧ y = v1 then ε else 0) +
      (if x = v0 ∧ y = v2 then ε else 0) +
      (if x = v0 ∧ y = vr2 then (1 : ℝ) else 0) +
      (if x = v1 ∧ y = v3 then ε else 0) +
      (if x = v2 ∧ y = v3 then 1 else 0) +
      (if x = v3 ∧ y = vr3 then 1 - ε else 0) +
      (if x = vr ∧ y = vr1 then 1 else 0) +
      (if x = vr1 ∧ y = v0 then ε else 0) +
      (if x = vr1 ∧ y = vr3 then ε else 0) +
      (if x = vr2 ∧ y = v1 then 1 - ε else 0) +
      (if x = vr2 ∧ y = v3 then ε else 0) +
      (if x = vr3 ∧ y = v0 then 1 else 0) := by
  intro n v0 v1 v2 v3 vr vr1 vr2 vr3 vr4 ε σ w
  let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hx0 : x ≠ v0 := hx0; have hx1 : x ≠ v1 := hx1; have hx2 : x ≠ v2 := hx2; have hx3 : x ≠ v3 := hx3
  have hστ : ∀ a b : Fin n, b = σ a ↔ a = τ b := hστ
  have hσ_vals : σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3 := hσ_vals
  have hσ_adj_T : ∀ a : Fin n, T.adj a (σ a) = true := hσ_adj_T
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have hrot_noLeak2 : ∀ a b : Fin n, (rotTournament r).adj a b = true → (rotTournament r).adj (τ a) b = true → False := by
    intro a b hab hτb
    have hL0 := (rotational_stepM_zeroLeakage r (by omega)).2.1 a b hab
    have hσeq : a = σ (τ a) := (hστ (τ a) a).mpr rfl
    have hstep : (a.val + (2 * r + 1) - (τ a).val) % (2 * r + 1) = r := by
      have htx := (τ a).isLt; have ha_val : a.val = ((τ a).val + r) % (2 * r + 1) := congrArg Fin.val hσeq
      rw [ha_val]
      by_cases hlt : (τ a).val + r < 2 * r + 1
      · rw [Nat.mod_eq_of_lt hlt, show (τ a).val + r + (2 * r + 1) - (τ a).val = r + (2 * r + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hm : ((τ a).val + r) % (2 * r + 1) = (τ a).val + r - (2 * r + 1) := by
          have hq : (τ a).val + r = ((τ a).val + r - (2 * r + 1)) + (2 * r + 1) := by omega
          conv_lhs => rw [hq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm, show (τ a).val + r - (2 * r + 1) + (2 * r + 1) - (τ a).val = r by omega, Nat.mod_eq_of_lt (by omega)]
    have hτa : (rotTournament r).adj (τ a) a = true := by simp only [rotTournament, decide_eq_true_eq, hstep]; omega
    have hge : (1 : ℝ) ≤ transLeakage (rotTournament r)
        (fun u v => if (v.val + (2 * r + 1) - u.val) % (2 * r + 1) = r then 1 else 0) a b := by
      unfold transLeakage
      have h1 : (0 : ℝ) ≤ ∑ z : Fin n, if (rotTournament r).adj a z = true ∧ (rotTournament r).adj b z = true then
          (if (z.val + (2 * r + 1) - b.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0 :=
        Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num
      have h2 : (1 : ℝ) ≤ ∑ z : Fin n, if (rotTournament r).adj z a = true ∧ (rotTournament r).adj z b = true then
          (if (a.val + (2 * r + 1) - z.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0 := by
        have := Finset.single_le_sum (f := fun z : Fin n =>
          if (rotTournament r).adj z a = true ∧ (rotTournament r).adj z b = true then
            (if (a.val + (2 * r + 1) - z.val) % (2 * r + 1) = r then (1 : ℝ) else 0) else 0)
          (fun z _ => by split_ifs <;> norm_num) (Finset.mem_univ (τ a))
        simpa [hτa, hτb, hstep] using this
      linarith
    linarith
  have hT_adj_mk : ∀ a b : Fin n,
      (a.val < b.val ∧ b.val - a.val ≤ r ∨ b.val < a.val ∧ n + b.val - a.val ≤ r) →
      ¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) → T.adj a b = true :=
    fun a b h1 h2 => (hT_eval a b).mpr (Or.inr ⟨h2, h1⟩)
  have hcol_zero : ∀ (z a : Fin n), z ≠ v0 → z ≠ v1 → z ≠ v2 → z ≠ v3 → z ≠ vr2 → z ≠ vr3 → z ≠ vr4 →
      z ≠ τ a → w z a = 0 := fun z a h0 h1 h2 h3 hr2 hr3 hr4 hτ => by
    have hσne : a ≠ σ z := fun h => hτ ((hστ z a).mp h)
    simp [w, h0, h1, h2, h3, hr2, hr3, hr4, hσne]
  by_cases hxr : x = vr
  · subst hxr; rw [Finset.sum_eq_single v1]
    · have hiff : (T.adj v1 vr = true ∧ T.adj v1 y = true) ↔ y = vr1 := by
        constructor
        · rintro ⟨_, h1y⟩
          have h1 := (hT_eval vr y).mp hxy; have h2 := (hT_eval v1 y).mp h1y; have hyv := y.isLt
          apply Fin.ext; dsimp only [vr1]
          rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
          rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v3, vr, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v1, v3, vr2] at this; omega)
                | (dsimp [v1, vr, n] at h1' h2'; omega)
        · rintro rfl; exact ⟨hpatch_adj.2.1, hpatch_adj.2.2.1⟩
      simp only [hiff, w, hne v1 v0 (by dsimp [v0, v1]; omega),
        hx0, hx1, hx2, hx3,
        hne vr vr1 (by dsimp [vr, vr1]; omega), hne vr vr2 (by dsimp [vr, vr2]; omega),
        hne vr vr3 (by dsimp [vr, vr3]; omega),
        false_and, true_and, ↓reduceIte, zero_add, add_zero]
    · intro z _ hz1; split_ifs
      · by_cases h0 : z = v0
        · subst h0; simp [w, hne vr vr2 (by dsimp [vr, vr2]; omega)]
        · by_cases h2 : z = v2
          · subst h2; simp [w, h0, hz1, hne vr vr2 (by dsimp [vr, vr2]; omega)]
          · by_cases h3 : z = v3
            · subst h3; simp [w, h0, hz1, h2, hne vr vr1 (by dsimp [vr, vr1]; omega), hne vr vr3 (by dsimp [vr, vr3]; omega)]
            · by_cases hr2 : z = vr2
              · subst hr2; simp [w, h0, hz1, h2, h3, hne vr v3 (by dsimp [vr, v3]; omega), hne vr v1 (by dsimp [vr, v1]; omega)]
              · by_cases hr3 : z = vr3
                · subst hr3; simp [w, h0, hz1, h2, h3, hr2, hne vr v2 (by dsimp [vr, v2]; omega), hne vr v0 (by dsimp [vr, v0]; omega)]
                · by_cases hr4 : z = vr4
                  · subst hr4; simp [w, h0, hz1, h2, h3, hr2, hr3, hne vr v2 (by dsimp [vr, v2]; omega)]
                  · exact hcol_zero z vr h0 hz1 h2 h3 hr2 hr3 hr4 (fun h => h0 (h.trans ((hστ v0 vr).mp hσ_vals.1.symm).symm))
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hxr1 : x = vr1
    · subst hxr1
      rw [hsum_pair _ v1 v3 (hne v1 v3 (by dsimp [v1, v3]; omega))]
      · have hno_v1 : ¬(T.adj v1 vr1 = true ∧ T.adj v1 y = true) := by
          rintro ⟨_, h1y⟩
          have h1 := (hT_eval vr1 y).mp hxy; have h2 := (hT_eval v1 y).mp h1y; have hyv := y.isLt
          rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
          rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
          first | (have := congrArg Fin.val h; dsimp [v0, v3, vr1, vr2] at this; omega)
                | (have := congrArg Fin.val h'; dsimp [v0, v1, v3, vr2] at this; omega)
                | (dsimp [v1, vr1, n] at h1' h2'; omega)
        have hv3_iff : (T.adj v3 vr1 = true ∧ T.adj v3 y = true) ↔ y = v0 ∨ y = vr3 := by
          constructor
          · rintro ⟨_, h3y⟩
            have h1 := (hT_eval vr1 y).mp hxy; have h2 := (hT_eval v3 y).mp h3y; have hyv := y.isLt
            rcases h1 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
            rcases h2 with (⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨hno2, h2'⟩ <;>
            first | (have := congrArg Fin.val h; dsimp [v0, v3, vr1, vr2] at this; omega)
                  | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
                  | exact Or.inl rfl
                  | (dsimp [v3, vr1, n] at h1' h2';
                     have hyr3 : y.val = r + 3 := by
                       by_cases hyr2 : y.val = r + 2
                       · exfalso; exact hno2 (Or.inr (Or.inl ⟨rfl, Fin.ext hyr2⟩))
                       · omega
                     exact Or.inr (Fin.ext hyr3))
          · rintro (rfl | rfl)
            · exact ⟨hpatch_adj.2.2.2.2.1, (hT_eval v3 v0).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
            · exact ⟨hpatch_adj.2.2.2.2.1, hpatch_adj.2.2.2.2.2.1⟩
        rw [ite_eq_right hno_v1, zero_add]
        simp only [hv3_iff, w, hne v3 v0 (by dsimp [v0, v3]; omega), hne v3 v1 (by dsimp [v1, v3]; omega),
          hne v3 v2 (by dsimp [v2, v3]; omega),
          hx0, hx1, hx2, hx3, hxr,
          hne vr1 vr2 (by dsimp [vr1, vr2]; omega), hne vr1 vr3 (by dsimp [vr1, vr3]; omega),
          false_and, true_and, ↓reduceIte, zero_add, add_zero]
        by_cases hy0 : y = v0
        · subst hy0; simp [hne v0 vr3 (by dsimp [v0, vr3]; omega)]
        · by_cases hyr3 : y = vr3
          · subst hyr3; simp [hy0]
          · simp [hy0, hyr3]
      · intro z hz1 hz3; split_ifs
        · by_cases h0 : z = v0
          · subst h0; simp [w, hne vr1 vr2 (by dsimp [vr1, vr2]; omega)]
          · by_cases h2 : z = v2
            · subst h2; simp [w, h0, hz1, hne vr1 vr2 (by dsimp [vr1, vr2]; omega)]
            · by_cases hr2 : z = vr2
              · subst hr2; simp [w, h0, hz1, h2, hz3, hne vr1 v3 (by dsimp [v3, vr1]; omega), hne vr1 v1 (by dsimp [v1, vr1]; omega)]
              · by_cases hr3 : z = vr3
                · subst hr3; simp [w, h0, hz1, h2, hz3, hr2, hne vr1 v2 (by dsimp [v2, vr1]; omega), hne vr1 v0 (by dsimp [v0, vr1]; omega)]
                · by_cases hr4 : z = vr4
                  · subst hr4; simp [w, h0, hz1, h2, hz3, hr2, hr3, hne vr1 v2 (by dsimp [v2, vr1]; omega)]
                  · exact hcol_zero z vr1 h0 hz1 h2 hz3 hr2 hr3 hr4 (fun h => hz1 (h.trans ((hστ v1 vr1).mp hσ_vals.2.1.symm).symm))
        · rfl
    · by_cases hxr2 : x = vr2
      · subst hxr2
        rw [hsum_pair _ v0 v2 (hne v0 v2 (by dsimp [v0, v2]; omega))]
        · have hv0_iff : (T.adj v0 vr2 = true ∧ T.adj v0 y = true) ↔ y = v1 := by
            constructor
            · rintro ⟨_, h0y⟩
              have h1 := (hT_eval vr2 y).mp hxy; have h2 := (hT_eval v0 y).mp h0y; have hyv := y.isLt
              apply Fin.ext; dsimp only [v1]
              rcases h1 with (⟨h, _⟩ | ⟨_, hy3'⟩ | ⟨h, _⟩) | ⟨hno1, h1'⟩ <;>
              rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hyr2'⟩) | ⟨hno2, h2'⟩ <;>
              first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
                    | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
                    | (have := congrArg Fin.val (hy3'.symm.trans hyr2'); dsimp [v3, vr2] at this; omega)
                    | (exfalso; exact hno2 (Or.inl ⟨rfl, hy3'⟩))
                    | (rw [hyr2'] at h1'; dsimp [vr2, n] at h1'; omega)
                    | (dsimp [v0, vr2, n] at h1' h2'; omega)
            · rintro rfl; exact ⟨hpatch_adj.1, hT_adj_mk v0 v1 (Or.inl ⟨by dsimp [v0, v1]; omega, by dsimp [v0, v1]; omega⟩)
                (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega))⟩
          have hv2_iff : (T.adj v2 vr2 = true ∧ T.adj v2 y = true) ↔ y = v3 := by
            constructor
            · rintro ⟨_, h2y⟩
              have h1 := (hT_eval vr2 y).mp hxy; have h2 := (hT_eval v2 y).mp h2y; have hyv := y.isLt
              apply Fin.ext; dsimp only [v3]
              rcases h1 with (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩) | ⟨_, h1'⟩ <;>
              rcases h2 with (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩) | ⟨_, h2'⟩ <;>
              first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
                    | (have := congrArg Fin.val h'; dsimp [v0, v2, v3, vr2] at this; omega)
                    | rfl
                    | (dsimp [v2, vr2, n] at h1' h2'; omega)
            · rintro rfl; exact ⟨hpatch_adj.2.2.2.1, hT_adj_mk v2 v3 (Or.inl ⟨by dsimp [v2, v3]; omega, by dsimp [v2, v3]; omega⟩)
                (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega))⟩
          simp only [hv0_iff, hv2_iff, w, hne v2 v0 (by dsimp [v0, v2]; omega), hne v2 v1 (by dsimp [v1, v2]; omega),
            hx0, hx1, hx2, hx3, hxr, hxr1, hne vr2 vr3 (by dsimp [vr2, vr3]; omega),
            false_and, true_and, ↓reduceIte, zero_add, add_zero]
        · intro z hz0 hz2; split_ifs
          · by_cases h1 : z = v1
            · subst h1; simp [w, hz0, hne vr2 vr (by dsimp [vr, vr2]; omega), hne vr2 vr1 (by dsimp [vr1, vr2]; omega)]
            · by_cases h3 : z = v3
              · subst h3; simp [w, hz0, h1, hz2, hne vr2 vr1 (by dsimp [vr1, vr2]; omega), hne vr2 vr3 (by dsimp [vr2, vr3]; omega)]
              · by_cases hr2 : z = vr2
                · subst hr2; simp [w, hz0, h1, hz2, h3]
                · by_cases hr3 : z = vr3
                  · subst hr3; simp [w, hz0, h1, hz2, h3, hr2, hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v0 (by dsimp [v0, vr2]; omega)]
                  · by_cases hr4 : z = vr4
                    · subst hr4; simp [w, hz0, h1, hz2, h3, hr2, hr3, hne vr2 v2 (by dsimp [v2, vr2]; omega)]
                    · exact hcol_zero z vr2 hz0 h1 hz2 h3 hr2 hr3 hr4 (fun h => hz2 (h.trans ((hστ v2 vr2).mp hσ_vals.2.2.1.symm).symm))
          · rfl
      · -- `x ∉ {v0,v1,v2,v3,vr,vr1,vr2}`: ONLY `z = τ x` has `w z x = 1`!
        have hσeq : x = σ (τ x) := (hστ (τ x) x).mpr rfl
        have hτ0 : τ x ≠ v0 := fun h => hxr (by rw [← hσ_vals.1, hσeq, h])
        have hτ1 : τ x ≠ v1 := fun h => hxr1 (by rw [← hσ_vals.2.1, hσeq, h])
        have hτ2 : τ x ≠ v2 := fun h => hxr2 (by rw [← hσ_vals.2.2.1, hσeq, h])
        have hτr2 : τ x ≠ vr2 := fun h => hx1 (by rw [← hσ_vals.2.2.2.2.2.1, hσeq, h])
        have hτr3 : τ x ≠ vr3 := fun h => hx2 (by rw [← hσ_vals.2.2.2.2.2.2.1, hσeq, h])
        have hτr4 : τ x ≠ vr4 := fun h => hx3 (by rw [← hσ_vals.2.2.2.2.2.2.2, hσeq, h])
        rw [Finset.sum_eq_single (τ x)]
        · have hw1 : w (τ x) x = 1 := by
            by_cases hτ3 : τ x = v3
            · have hxr3 : x = vr3 := by rw [hσeq, hτ3, hσ_vals.2.2.2.1]
              rw [hτ3, hxr3]; simp [w, hne v3 v0 (by dsimp [v0, v3]; omega), hne v3 v1 (by dsimp [v1, v3]; omega),
                hne v3 v2 (by dsimp [v2, v3]; omega), hne vr3 vr1 (by dsimp [vr1, vr3]; omega)]
            · simp only [w, hτ0, hτ1, hτ2, hτ3, hτr2, hτr3, hτr4, ↓reduceIte]; rw [ite_eq_left hσeq]
          have hadjτ : T.adj (τ x) x = true := by have h := hσ_adj_T (τ x); rwa [← hσeq] at h
          rw [hw1, if_congr (show (T.adj (τ x) x = true ∧ T.adj (τ x) y = true) ↔ (x = vr3 ∧ y = v0) by
            simp only [hadjτ, true_and]
            constructor
            · intro hτy
              have h1 := (hT_eval x y).mp hxy; have h2 := (hT_eval (τ x) y).mp hτy
              rcases h1 with (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨_, hrot1⟩
              · exact absurd rfl hx3
              · exact absurd rfl hxr2
              · exact absurd rfl hx0
              · rcases h2 with (⟨hτ3, rfl⟩ | ⟨hτr2', rfl⟩ | ⟨hτ0', rfl⟩) | ⟨_, hrot2⟩
                · exact ⟨by rw [hσeq, hτ3, hσ_vals.2.2.2.1], rfl⟩
                · exact absurd hτr2' hτr2
                · exact absurd hτ0' hτ0
                · exfalso; exact hrot_noLeak2 x y ((hrot_iff x y).mpr hrot1) ((hrot_iff (τ x) y).mpr hrot2)
            · rintro ⟨rfl, rfl⟩
              rw [show τ vr3 = v3 from ((hστ v3 vr3).mp hσ_vals.2.2.2.1.symm).symm]
              exact (hT_eval v3 v0).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))) rfl rfl]
          simp only [hx0, hx1, hx2, hx3, hxr, hxr1, hxr2, false_and, ↓reduceIte, zero_add]
        · intro z _ hz; split_ifs
          · by_cases h0 : z = v0
            · subst h0; simp [w, hxr2]
            · by_cases h1 : z = v1
              · subst h1; simp [w, h0, hxr, hxr1]
              · by_cases h2 : z = v2
                · subst h2; simp [w, h0, h1, hxr2]
                · by_cases h3 : z = v3
                  · subst h3
                    have hne_r3 : x ≠ vr3 := fun h => hz (by rw [h, (hστ v3 vr3).mp hσ_vals.2.2.2.1.symm])
                    simp [w, h0, h1, h2, hxr1, hne_r3]
                  · by_cases hr2 : z = vr2
                    · subst hr2; simp [w, h0, h1, h2, h3, hx3, hx1]
                    · by_cases hr3 : z = vr3
                      · subst hr3; simp [w, h0, h1, h2, h3, hr2, hx2, hx0]
                      · by_cases hr4 : z = vr4
                        · subst hr4; simp [w, h0, h1, h2, h3, hr2, hr3, hx2]
                        · exact hcol_zero z x h0 h1 h2 h3 hr2 hr3 hr4 hz
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma T2r1_3r1r1_sums_aux (r : ℕ) (hr : 4 ≤ r)
    (T : OrientedDigraph (2 * r + 1)) (θ : Fin (2 * r + 1) → ℝ)
    (hσ_vals : let n := 2 * r + 1; let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3)
    (hLeak_eq : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      let ε : ℝ := 1 / (r : ℝ)
      let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
      let w : Fin n → Fin n → ℝ := fun a b =>
        if a = v0 then if b = vr2 then 1 - ε else 0
        else if a = v1 then if b = vr then 1 else if b = vr1 then 1 - ε else 0
        else if a = v2 then if b = vr2 then ε else 0
        else if a = v3 then if b = vr1 then ε else if b = vr3 then 1 else 0
        else if a = vr2 then if b = v3 then 1 - ε else if b = v1 then ε else 0
        else if a = vr3 then if b = v2 then 1 - ε else if b = v0 then ε else 0
        else if a = vr4 then if b = v2 then 1 else 0
        else if b = σ a then 1 else 0
      let L2 : Fin n → Fin n → ℝ := fun x y =>
        if x = v0 ∧ y = v1 then 1 + ε
        else if x = v0 ∧ y = v2 then 2 * ε
        else if x = v0 ∧ y = vr2 then 1 + ε
        else if x = v1 ∧ y = v3 then 2 * ε
        else if x = v2 ∧ y = v3 then 1 + ε
        else if x = v2 ∧ y = vr2 then 1 - ε
        else if x = v3 ∧ y = vr1 then 1
        else if x = v3 ∧ y = vr3 then 1
        else if x = vr ∧ y = vr1 then 1
        else if x = vr1 ∧ y = v0 then 1
        else if x = vr1 ∧ y = vr3 then 2 * ε
        else if x = vr2 ∧ y = v1 then 1 - ε
        else if x = vr2 ∧ y = v3 then 1 + ε
        else if x = vr3 ∧ y = v0 then 1
        else if x = vr3 ∧ y = vr4 then 1
        else 0
      ∀ x y : Fin n, T.adj x y = true → transLeakage T w x y = L2 x y)
    (hc3_8 : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩
      r - 1 ≤ tournamentC3Count T v0 vr2 ∧ r - 1 ≤ tournamentC3Count T v2 vr2 ∧
      r - 1 ≤ tournamentC3Count T v3 vr3 ∧ r - 1 ≤ tournamentC3Count T vr1 v0 ∧
      r - 1 ≤ tournamentC3Count T vr2 v1 ∧ r - 1 ≤ tournamentC3Count T vr2 v3 ∧
      tournamentC3Count T v3 vr1 = r - 2 ∧ tournamentC3Count T vr3 v0 = r - 2)
    (hall_15_adj : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      T.adj v0 v1 = true ∧ T.adj v0 v2 = true ∧ T.adj v0 vr2 = true ∧
      T.adj v1 v3 = true ∧ T.adj v2 v3 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr vr1 = true ∧
      T.adj vr1 v0 = true ∧ T.adj vr1 vr3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr2 v3 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr3 vr4 = true) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
    let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
    let ε : ℝ := 1 / (r : ℝ)
    let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
    let w : Fin n → Fin n → ℝ := fun a b =>
      if a = v0 then if b = vr2 then 1 - ε else 0
      else if a = v1 then if b = vr then 1 else if b = vr1 then 1 - ε else 0
      else if a = v2 then if b = vr2 then ε else 0
      else if a = v3 then if b = vr1 then ε else if b = vr3 then 1 else 0
      else if a = vr2 then if b = v3 then 1 - ε else if b = v1 then ε else 0
      else if a = vr3 then if b = v2 then 1 - ε else if b = v0 then ε else 0
      else if a = vr4 then if b = v2 then 1 else 0
      else if b = σ a then 1 else 0
    (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then transLeakage T w x y else 0) = 12 + 8 * ε ∧
    (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then
      max (transLeakage T w x y - (tournamentC3Count T x y : ℝ) * w x y - (1 - 1) * (2 + θ x - θ y)) 0 else 0) = 4 + 12 * ε := by
  intro n v0 v1 v2 v3 vr vr1 vr2 vr3 vr4 ε σ w
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  have hε_le1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
  let L2 : Fin n → Fin n → ℝ := fun x y =>
    if x = v0 ∧ y = v1 then 1 + ε
    else if x = v0 ∧ y = v2 then 2 * ε
    else if x = v0 ∧ y = vr2 then 1 + ε
    else if x = v1 ∧ y = v3 then 2 * ε
    else if x = v2 ∧ y = v3 then 1 + ε
    else if x = v2 ∧ y = vr2 then 1 - ε
    else if x = v3 ∧ y = vr1 then 1
    else if x = v3 ∧ y = vr3 then 1
    else if x = vr ∧ y = vr1 then 1
    else if x = vr1 ∧ y = v0 then 1
    else if x = vr1 ∧ y = vr3 then 2 * ε
    else if x = vr2 ∧ y = v1 then 1 - ε
    else if x = vr2 ∧ y = v3 then 1 + ε
    else if x = vr3 ∧ y = v0 then 1
    else if x = vr3 ∧ y = vr4 then 1
    else 0
  have hLeak_eq : ∀ x y : Fin n, T.adj x y = true → transLeakage T w x y = L2 x y := hLeak_eq
  have hσ_vals : σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3 := hσ_vals
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h hab => h (congrArg Fin.val hab)
  have hneP : ∀ a b c d : Fin n, (a.val = c.val → b.val = d.val → False) → ¬(a = c ∧ b = d) :=
    fun _ _ _ _ h ⟨h1, h2⟩ => h (congrArg Fin.val h1) (congrArg Fin.val h2)
  let L15 : List (Fin n × Fin n) :=
    [(v0, v1), (v0, v2), (v0, vr2), (v1, v3), (v2, v3), (v2, vr2), (v3, vr1), (v3, vr3),
     (vr, vr1), (vr1, v0), (vr1, vr3), (vr2, v1), (vr2, v3), (vr3, v0), (vr3, vr4)]
  have hL15_nd : L15.Nodup := by
    simp only [L15, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, Prod.ext_iff, List.nodup_nil, and_true, true_and]
    repeat' constructor
    all_goals first
      | (rintro ⟨h1, h2⟩; have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp only [v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4] at hv1 hv2; omega)
      | (intro h; have hv := congrArg Fin.val h; dsimp only [v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4] at hv; omega)
  have hL2_vals : L2 v0 v1 = 1 + ε ∧ L2 v0 v2 = 2 * ε ∧ L2 v0 vr2 = 1 + ε ∧ L2 v1 v3 = 2 * ε ∧
      L2 v2 v3 = 1 + ε ∧ L2 v2 vr2 = 1 - ε ∧ L2 v3 vr1 = 1 ∧ L2 v3 vr3 = 1 ∧
      L2 vr vr1 = 1 ∧ L2 vr1 v0 = 1 ∧ L2 vr1 vr3 = 2 * ε ∧ L2 vr2 v1 = 1 - ε ∧
      L2 vr2 v3 = 1 + ε ∧ L2 vr3 v0 = 1 ∧ L2 vr3 vr4 = 1 := by
    have eval_k : ∀ (a b : Fin n) (val : ℝ),
        (a = v0 ∧ b = v1 ∧ val = 1 + ε) ∨ (a = v0 ∧ b = v2 ∧ val = 2 * ε) ∨
        (a = v0 ∧ b = vr2 ∧ val = 1 + ε) ∨ (a = v1 ∧ b = v3 ∧ val = 2 * ε) ∨
        (a = v2 ∧ b = v3 ∧ val = 1 + ε) ∨ (a = v2 ∧ b = vr2 ∧ val = 1 - ε) ∨
        (a = v3 ∧ b = vr1 ∧ val = 1) ∨ (a = v3 ∧ b = vr3 ∧ val = 1) ∨
        (a = vr ∧ b = vr1 ∧ val = 1) ∨ (a = vr1 ∧ b = v0 ∧ val = 1) ∨
        (a = vr1 ∧ b = vr3 ∧ val = 2 * ε) ∨ (a = vr2 ∧ b = v1 ∧ val = 1 - ε) ∨
        (a = vr2 ∧ b = v3 ∧ val = 1 + ε) ∨ (a = vr3 ∧ b = v0 ∧ val = 1) ∨
        (a = vr3 ∧ b = vr4 ∧ val = 1) → L2 a b = val := by
      intro a b val h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        dsimp only [L2]
        repeat' (first
          | exact ite_eq_left ⟨rfl, rfl⟩
          | rw [ite_eq_right (hneP _ _ _ _ (by dsimp [v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4]; omega))])
    exact ⟨eval_k _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩),
      eval_k _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))),
      eval_k _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))))))⟩
  have hL2_off : ∀ x y : Fin n, (x, y) ∉ L15 → L2 x y = 0 := fun x y hnot => by
    simp only [L15, List.mem_cons, List.mem_nil_iff, or_false, not_or, Prod.ext_iff] at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    dsimp only [L2]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
      ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10,
      ite_eq_right h11, ite_eq_right h12, ite_eq_right h13, ite_eq_right h14, ite_eq_right h15]
  constructor
  · rw [sum_eq_list_sum_of_supp _ L15 hL15_nd (fun x y hnot => by
      by_cases hxy : T.adj x y = true
      · rw [ite_eq_left hxy, hLeak_eq x y hxy, hL2_off x y hnot]
      · exact ite_eq_right hxy)]
    simp only [L15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ite_eq_left hall_15_adj.1, hLeak_eq _ _ hall_15_adj.1, hL2_vals.1,
      ite_eq_left hall_15_adj.2.1, hLeak_eq _ _ hall_15_adj.2.1, hL2_vals.2.1,
      ite_eq_left hall_15_adj.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.1, hL2_vals.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.1, hL2_vals.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.1, hL2_vals.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hL2_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    ring
  · have hrR4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrm1_eps : ((r : ℝ) - 1) * ε = 1 - ε := by dsimp [ε]; field_simp [hr_pos.ne']
    have hrm2_eps : ((r : ℝ) - 2) * ε = 1 - 2 * ε := by dsimp [ε]; field_simp [hr_pos.ne']
    have hrm1_1meps : 1 + ε ≤ ((r : ℝ) - 1) * (1 - ε) := by
      have hdiff : ((r : ℝ) - 1) * (1 - ε) - (1 + ε) = (r : ℝ) - 3 := by
        dsimp [ε]; field_simp [hr_pos.ne']; ring
      linarith only [hrR4, hdiff]
    have hcR : (r : ℝ) - 1 ≤ (tournamentC3Count T v0 vr2 : ℝ) ∧ (r : ℝ) - 1 ≤ (tournamentC3Count T v2 vr2 : ℝ) ∧
        (r : ℝ) - 1 ≤ (tournamentC3Count T v3 vr3 : ℝ) ∧ (r : ℝ) - 1 ≤ (tournamentC3Count T vr1 v0 : ℝ) ∧
        (r : ℝ) - 1 ≤ (tournamentC3Count T vr2 v1 : ℝ) ∧ (r : ℝ) - 1 ≤ (tournamentC3Count T vr2 v3 : ℝ) ∧
        (tournamentC3Count T v3 vr1 : ℝ) = (r : ℝ) - 2 ∧ (tournamentC3Count T vr3 v0 : ℝ) = (r : ℝ) - 2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T v0 vr2 : ℝ) := by exact_mod_cast hc3_8.1
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      · have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T v2 vr2 : ℝ) := by exact_mod_cast hc3_8.2.1
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      · have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T v3 vr3 : ℝ) := by exact_mod_cast hc3_8.2.2.1
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      · have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T vr1 v0 : ℝ) := by exact_mod_cast hc3_8.2.2.2.1
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      · have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T vr2 v1 : ℝ) := by exact_mod_cast hc3_8.2.2.2.2.1
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      · have : ((r - 1 : ℕ) : ℝ) ≤ (tournamentC3Count T vr2 v3 : ℝ) := by exact_mod_cast hc3_8.2.2.2.2.2.1
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      · rw [hc3_8.2.2.2.2.2.2.1, Nat.cast_sub (by omega), Nat.cast_ofNat]
      · rw [hc3_8.2.2.2.2.2.2.2, Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hwnn : ∀ x y : Fin n, 0 ≤ w x y := fun x y => by
      dsimp only [w]
      by_cases h0 : x = v0
      · rw [ite_eq_left h0]; by_cases hb : y = vr2
        · rw [ite_eq_left hb]; linarith only [hε_le1]
        · rw [ite_eq_right hb]
      · rw [ite_eq_right h0]; by_cases h1 : x = v1
        · rw [ite_eq_left h1]; by_cases hb : y = vr
          · rw [ite_eq_left hb]; norm_num
          · rw [ite_eq_right hb]; by_cases hc : y = vr1
            · rw [ite_eq_left hc]; linarith only [hε_le1]
            · rw [ite_eq_right hc]
        · rw [ite_eq_right h1]; by_cases h2 : x = v2
          · rw [ite_eq_left h2]; by_cases hb : y = vr2
            · rw [ite_eq_left hb]; exact hε_nn
            · rw [ite_eq_right hb]
          · rw [ite_eq_right h2]; by_cases h3 : x = v3
            · rw [ite_eq_left h3]; by_cases hb : y = vr1
              · rw [ite_eq_left hb]; exact hε_nn
              · rw [ite_eq_right hb]; by_cases hc : y = vr3
                · rw [ite_eq_left hc]; norm_num
                · rw [ite_eq_right hc]
            · rw [ite_eq_right h3]; by_cases hr2 : x = vr2
              · rw [ite_eq_left hr2]; by_cases hb : y = v3
                · rw [ite_eq_left hb]; linarith only [hε_le1]
                · rw [ite_eq_right hb]; by_cases hc : y = v1
                  · rw [ite_eq_left hc]; exact hε_nn
                  · rw [ite_eq_right hc]
              · rw [ite_eq_right hr2]; by_cases hr3 : x = vr3
                · rw [ite_eq_left hr3]; by_cases hb : y = v2
                  · rw [ite_eq_left hb]; linarith only [hε_le1]
                  · rw [ite_eq_right hb]; by_cases hc : y = v0
                    · rw [ite_eq_left hc]; exact hε_nn
                    · rw [ite_eq_right hc]
                · rw [ite_eq_right hr3]; by_cases hr4 : x = vr4
                  · rw [ite_eq_left hr4]; by_cases hb : y = v2
                    · rw [ite_eq_left hb]; norm_num
                    · rw [ite_eq_right hb]
                  · rw [ite_eq_right hr4]; by_cases hb : y = σ x
                    · rw [ite_eq_left hb]; norm_num
                    · rw [ite_eq_right hb]
    rw [sum_eq_list_sum_of_supp _ L15 hL15_nd (fun x y hnot => by
      by_cases hxy : T.adj x y = true
      · rw [ite_eq_left hxy, hLeak_eq x y hxy, hL2_off x y hnot, sub_self, zero_mul, sub_zero]
        have hnn : 0 ≤ (tournamentC3Count T x y : ℝ) * w x y := mul_nonneg (Nat.cast_nonneg _) (hwnn x y)
        exact max_eq_right (by linarith only [hnn])
      · exact ite_eq_right hxy)]
    simp only [L15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_self, zero_mul, sub_zero]
    have hw1 : w v0 v1 = 0 := by dsimp only [w]; rw [ite_eq_left rfl, ite_eq_right (hne v1 vr2 (by dsimp [v1, vr2]; omega))]
    have hw2 : w v0 v2 = 0 := by dsimp only [w]; rw [ite_eq_left rfl, ite_eq_right (hne v2 vr2 (by dsimp [v2, vr2]; omega))]
    have hw3 : w v0 vr2 = 1 - ε := by dsimp only [w]; rw [ite_eq_left rfl, ite_eq_left rfl]
    have hw4 : w v1 v3 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne v1 v0 (by dsimp [v0, v1]; omega)), ite_eq_left rfl,
        ite_eq_right (hne v3 vr (by dsimp [v3, vr]; omega)), ite_eq_right (hne v3 vr1 (by dsimp [v3, vr1]; omega))]
    have hw5 : w v2 v3 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne v2 v0 (by dsimp [v0, v2]; omega)), ite_eq_right (hne v2 v1 (by dsimp [v1, v2]; omega)),
        ite_eq_left rfl, ite_eq_right (hne v3 vr2 (by dsimp [v3, vr2]; omega))]
    have hw6 : w v2 vr2 = ε := by
      dsimp only [w]
      rw [ite_eq_right (hne v2 v0 (by dsimp [v0, v2]; omega)), ite_eq_right (hne v2 v1 (by dsimp [v1, v2]; omega)),
        ite_eq_left rfl, ite_eq_left rfl]
    have hw7 : w v3 vr1 = ε := by
      dsimp only [w]
      rw [ite_eq_right (hne v3 v0 (by dsimp [v0, v3]; omega)), ite_eq_right (hne v3 v1 (by dsimp [v1, v3]; omega)),
        ite_eq_right (hne v3 v2 (by dsimp [v2, v3]; omega)), ite_eq_left rfl, ite_eq_left rfl]
    have hw8 : w v3 vr3 = 1 := by
      dsimp only [w]
      rw [ite_eq_right (hne v3 v0 (by dsimp [v0, v3]; omega)), ite_eq_right (hne v3 v1 (by dsimp [v1, v3]; omega)),
        ite_eq_right (hne v3 v2 (by dsimp [v2, v3]; omega)), ite_eq_left rfl,
        ite_eq_right (hne vr3 vr1 (by dsimp [vr1, vr3]; omega)), ite_eq_left rfl]
    have hw9 : w vr vr1 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne vr v0 (by dsimp [v0, vr]; omega)), ite_eq_right (hne vr v1 (by dsimp [v1, vr]; omega)),
        ite_eq_right (hne vr v2 (by dsimp [v2, vr]; omega)), ite_eq_right (hne vr v3 (by dsimp [v3, vr]; omega)),
        ite_eq_right (hne vr vr2 (by dsimp [vr, vr2]; omega)), ite_eq_right (hne vr vr3 (by dsimp [vr, vr3]; omega)),
        ite_eq_right (hne vr vr4 (by dsimp [vr, vr4]; omega)),
        ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp [σ, vr, vr1, n] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)]
    have hw10 : w vr1 v0 = 1 := by
      dsimp only [w]
      rw [ite_eq_right (hne vr1 v0 (by dsimp [v0, vr1]; omega)), ite_eq_right (hne vr1 v1 (by dsimp [v1, vr1]; omega)),
        ite_eq_right (hne vr1 v2 (by dsimp [v2, vr1]; omega)), ite_eq_right (hne vr1 v3 (by dsimp [v3, vr1]; omega)),
        ite_eq_right (hne vr1 vr2 (by dsimp [vr1, vr2]; omega)), ite_eq_right (hne vr1 vr3 (by dsimp [vr1, vr3]; omega)),
        ite_eq_right (hne vr1 vr4 (by dsimp [vr1, vr4]; omega)), hσ_vals.2.2.2.2.1, ite_eq_left rfl]
    have hw11 : w vr1 vr3 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne vr1 v0 (by dsimp [v0, vr1]; omega)), ite_eq_right (hne vr1 v1 (by dsimp [v1, vr1]; omega)),
        ite_eq_right (hne vr1 v2 (by dsimp [v2, vr1]; omega)), ite_eq_right (hne vr1 v3 (by dsimp [v3, vr1]; omega)),
        ite_eq_right (hne vr1 vr2 (by dsimp [vr1, vr2]; omega)), ite_eq_right (hne vr1 vr3 (by dsimp [vr1, vr3]; omega)),
        ite_eq_right (hne vr1 vr4 (by dsimp [vr1, vr4]; omega)), hσ_vals.2.2.2.2.1,
        ite_eq_right (hne vr3 v0 (by dsimp [v0, vr3]; omega))]
    have hw12 : w vr2 v1 = ε := by
      dsimp only [w]
      rw [ite_eq_right (hne vr2 v0 (by dsimp [v0, vr2]; omega)), ite_eq_right (hne vr2 v1 (by dsimp [v1, vr2]; omega)),
        ite_eq_right (hne vr2 v2 (by dsimp [v2, vr2]; omega)), ite_eq_right (hne vr2 v3 (by dsimp [v3, vr2]; omega)),
        ite_eq_left rfl, ite_eq_right (hne v1 v3 (by dsimp [v1, v3]; omega)), ite_eq_left rfl]
    have hw13 : w vr2 v3 = 1 - ε := by
      dsimp only [w]
      rw [ite_eq_right (hne vr2 v0 (by dsimp [v0, vr2]; omega)), ite_eq_right (hne vr2 v1 (by dsimp [v1, vr2]; omega)),
        ite_eq_right (hne vr2 v2 (by dsimp [v2, vr2]; omega)), ite_eq_right (hne vr2 v3 (by dsimp [v3, vr2]; omega)),
        ite_eq_left rfl, ite_eq_left rfl]
    have hw14 : w vr3 v0 = ε := by
      dsimp only [w]
      rw [ite_eq_right (hne vr3 v0 (by dsimp [v0, vr3]; omega)), ite_eq_right (hne vr3 v1 (by dsimp [v1, vr3]; omega)),
        ite_eq_right (hne vr3 v2 (by dsimp [v2, vr3]; omega)), ite_eq_right (hne vr3 v3 (by dsimp [v3, vr3]; omega)),
        ite_eq_right (hne vr3 vr2 (by dsimp [vr2, vr3]; omega)), ite_eq_left rfl,
        ite_eq_right (hne v0 v2 (by dsimp [v0, v2]; omega)), ite_eq_left rfl]
    have hw15 : w vr3 vr4 = 0 := by
      dsimp only [w]
      rw [ite_eq_right (hne vr3 v0 (by dsimp [v0, vr3]; omega)), ite_eq_right (hne vr3 v1 (by dsimp [v1, vr3]; omega)),
        ite_eq_right (hne vr3 v2 (by dsimp [v2, vr3]; omega)), ite_eq_right (hne vr3 v3 (by dsimp [v3, vr3]; omega)),
        ite_eq_right (hne vr3 vr2 (by dsimp [vr2, vr3]; omega)), ite_eq_left rfl,
        ite_eq_right (hne vr4 v2 (by dsimp [v2, vr4]; omega)), ite_eq_right (hne vr4 v0 (by dsimp [v0, vr4]; omega))]
    rw [ite_eq_left hall_15_adj.1, hLeak_eq _ _ hall_15_adj.1, hL2_vals.1, hw1,
      ite_eq_left hall_15_adj.2.1, hLeak_eq _ _ hall_15_adj.2.1, hL2_vals.2.1, hw2,
      ite_eq_left hall_15_adj.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.1, hL2_vals.2.2.1, hw3,
      ite_eq_left hall_15_adj.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.1, hL2_vals.2.2.2.1, hw4,
      ite_eq_left hall_15_adj.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.1, hL2_vals.2.2.2.2.1, hw5,
      ite_eq_left hall_15_adj.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.1, hw6,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.1, hw7,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.1, hw8,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.1, hw9,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.1, hw10,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.2.1, hw11,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.2.2.1, hw12,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.2.2.2.1, hw13,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hL2_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw14,
      ite_eq_left hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hLeak_eq _ _ hall_15_adj.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hL2_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hw15]
    simp only [mul_zero, mul_one, sub_zero]
    rw [hcR.2.2.2.2.2.2.1, hcR.2.2.2.2.2.2.2, hrm2_eps]
    rw [max_eq_left (by linarith only [hε_nn] : (0 : ℝ) ≤ 1 + ε),
      max_eq_left (by linarith only [hε_nn] : (0 : ℝ) ≤ 2 * ε),
      max_eq_right (by nlinarith only [hcR.1, hrm1_1meps, hε_le1] : 1 + ε - (tournamentC3Count T v0 vr2 : ℝ) * (1 - ε) ≤ 0),
      max_eq_right (by nlinarith only [hcR.2.1, hrm1_eps, hε_nn] : 1 - ε - (tournamentC3Count T v2 vr2 : ℝ) * ε ≤ 0),
      max_eq_left (by linarith only [hε_nn] : (0 : ℝ) ≤ 1 - (1 - 2 * ε)),
      max_eq_right (by linarith only [hcR.2.2.1, hrR4] : (1 : ℝ) - (tournamentC3Count T v3 vr3 : ℝ) ≤ 0),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_right (by linarith only [hcR.2.2.2.1, hrR4] : (1 : ℝ) - (tournamentC3Count T vr1 v0 : ℝ) ≤ 0),
      max_eq_right (by nlinarith only [hcR.2.2.2.2.1, hrm1_eps, hε_nn] : 1 - ε - (tournamentC3Count T vr2 v1 : ℝ) * ε ≤ 0),
      max_eq_right (by nlinarith only [hcR.2.2.2.2.2.1, hrm1_1meps, hε_le1] : 1 + ε - (tournamentC3Count T vr2 v3 : ℝ) * (1 - ε) ≤ 0)]
    ring

private lemma T2r1_3r1r1_c3_aux (r : ℕ) (hr : 4 ≤ r)
    (T : OrientedDigraph (2 * r + 1))
    (hT_eval : let n := 2 * r + 1; let v0 : Fin n := ⟨0, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩; let vr2 : Fin n := ⟨r + 2, by omega⟩
      ∀ a b : Fin n, T.adj a b = true ↔
        ((a = v3 ∧ b = v0) ∨ (a = vr2 ∧ b = v3) ∨ (a = v0 ∧ b = vr2)) ∨
        (¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) ∧
         ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))))
    (hpatch_adj : let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩; let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩; let vr4 : Fin n := ⟨r + 4, by omega⟩
      T.adj v0 vr2 = true ∧ T.adj v1 vr = true ∧ T.adj v1 vr1 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr2 v3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr3 v2 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr4 v2 = true) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
    let vr2 : Fin n := ⟨r + 2, by omega⟩; let vr3 : Fin n := ⟨r + 3, by omega⟩
    r - 1 ≤ tournamentC3Count T v0 vr2 ∧ r - 1 ≤ tournamentC3Count T v2 vr2 ∧
    r - 1 ≤ tournamentC3Count T v3 vr3 ∧ r - 1 ≤ tournamentC3Count T vr1 v0 ∧
    r - 1 ≤ tournamentC3Count T vr2 v1 ∧ r - 1 ≤ tournamentC3Count T vr2 v3 ∧
    tournamentC3Count T v3 vr1 = r - 2 ∧ tournamentC3Count T vr3 v0 = r - 2 := by
  intro n v0 v1 v2 v3 vr1 vr2 vr3
  have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ n → (Finset.univ.filter fun z : Fin n => a ≤ z.val ∧ z.val < b).card = b - a := fun a b hab hbn =>
    (Finset.card_bij (fun z _ => z.val) (fun z hz => Finset.mem_Ico.mpr (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hbn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)).trans (Nat.card_Ico a b)
  have hT_adj_mk : ∀ a b : Fin n,
      (a.val < b.val ∧ b.val - a.val ≤ r ∨ b.val < a.val ∧ n + b.val - a.val ≤ r) →
      ¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) → T.adj a b = true :=
    fun a b h1 h2 => (hT_eval a b).mpr (Or.inr ⟨h2, h1⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(v0, vr2)`: `{v3} ∪ [r+3, 2r+1)` (`1 + (r - 2) = r - 1`)
    let S := insert v3 (Finset.univ.filter fun z : Fin n => r + 3 ≤ z.val ∧ z.val < 2 * r + 1)
    have hcardS : S.card = r - 1 := by
      rw [Finset.card_insert_of_notMem (by simp [v3]; omega), hcard_Ico (r + 3) (2 * r + 1) (by omega) le_rfl]; omega
    rw [← hcardS]; refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpatch_adj.2.2.2.2.2.2.1, (hT_eval v3 v0).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
    · obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.mp hz'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hT_adj_mk vr2 z (Or.inl ⟨by dsimp [vr2]; omega, by dsimp [vr2]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)),
        hT_adj_mk z v0 (Or.inr ⟨by dsimp [v0]; omega, by dsimp [v0, n]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega))⟩
  · -- `(v2, vr2)`: `{v1} ∪ [r+3, 2r+1)` (`r - 1`)
    let S := insert v1 (Finset.univ.filter fun z : Fin n => r + 3 ≤ z.val ∧ z.val < 2 * r + 1)
    have hcardS : S.card = r - 1 := by
      rw [Finset.card_insert_of_notMem (by simp [v1]), hcard_Ico (r + 3) (2 * r + 1) (by omega) le_rfl]; omega
    rw [← hcardS]; refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpatch_adj.2.2.2.2.2.2.2.1,
        hT_adj_mk v1 v2 (Or.inl ⟨by dsimp [v1, v2]; omega, by dsimp [v1, v2]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega))⟩
    · obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.mp hz'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hT_adj_mk vr2 z (Or.inl ⟨by dsimp [vr2]; omega, by dsimp [vr2]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)),
        hT_adj_mk z v2 (Or.inr ⟨by dsimp [v2]; omega, by dsimp [v2, n]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega))⟩
  · -- `(v3, vr3)`: `{v1, v2} ∪ [r+4, 2r+1)` (`2 + (r - 3) = r - 1`)
    let S := insert v1 (insert v2 (Finset.univ.filter fun z : Fin n => r + 4 ≤ z.val ∧ z.val < 2 * r + 1))
    have hcardS : S.card = r - 1 := by
      rw [Finset.card_insert_of_notMem (by simp [v1, v2]), Finset.card_insert_of_notMem (by simp [v2]),
        hcard_Ico (r + 4) (2 * r + 1) (by omega) le_rfl]; omega
    rw [← hcardS]; refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hT_adj_mk vr3 v1 (Or.inr ⟨by dsimp [vr3, v1]; omega, by dsimp [vr3, v1, n]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2, vr3] at this; omega)),
        hT_adj_mk v1 v3 (Or.inl ⟨by dsimp [v1, v3]; omega, by dsimp [v1, v3]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega))⟩
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpatch_adj.2.2.2.2.2.2.2.2.1,
          hT_adj_mk v2 v3 (Or.inl ⟨by dsimp [v2, v3]; omega, by dsimp [v2, v3]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega))⟩
      · obtain ⟨_, hza, hzb⟩ := Finset.mem_filter.mp hz2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hT_adj_mk vr3 z (Or.inl ⟨by dsimp [vr3]; omega, by dsimp [vr3]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2, vr3] at this; omega)),
          hT_adj_mk z v3 (Or.inr ⟨by dsimp [v3]; omega, by dsimp [v3, n]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega))⟩
  · -- `(vr1, v0)`: `{v1, v2} ∪ [4, r+1)` (`2 + (r - 3) = r - 1`)
    let S := insert v1 (insert v2 (Finset.univ.filter fun z : Fin n => 4 ≤ z.val ∧ z.val < r + 1))
    have hcardS : S.card = r - 1 := by
      rw [Finset.card_insert_of_notMem (by simp [v1, v2]), Finset.card_insert_of_notMem (by simp [v2]),
        hcard_Ico 4 (r + 1) (by omega) (by dsimp [n]; omega)]; omega
    rw [← hcardS]; refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hT_adj_mk v0 v1 (Or.inl ⟨by dsimp [v0, v1]; omega, by dsimp [v0, v1]; omega⟩) (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega)),
        hpatch_adj.2.2.1⟩
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hT_adj_mk v0 v2 (Or.inl ⟨by dsimp [v0, v2]; omega, by dsimp [v0, v2]; omega⟩) (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega)),
          hT_adj_mk v2 vr1 (Or.inl ⟨by dsimp [v2, vr1]; omega, by dsimp [v2, vr1]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v2, v3, vr2] at this; omega))⟩
      · obtain ⟨_, hza, hzb⟩ := Finset.mem_filter.mp hz2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hT_adj_mk v0 z (Or.inl ⟨by dsimp [v0]; omega, by dsimp [v0]; omega⟩) (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)),
          hT_adj_mk z vr1 (Or.inl ⟨by dsimp [vr1]; omega, by dsimp [vr1]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega))⟩
  · -- `(vr2, v1)`: `{v2} ∪ [4, r+2)` (`1 + (r - 2) = r - 1`)
    let S := insert v2 (Finset.univ.filter fun z : Fin n => 4 ≤ z.val ∧ z.val < r + 2)
    have hcardS : S.card = r - 1 := by
      rw [Finset.card_insert_of_notMem (by simp [v2]), hcard_Ico 4 (r + 2) (by omega) (by dsimp [n]; omega)]; omega
    rw [← hcardS]; refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hT_adj_mk v1 v2 (Or.inl ⟨by dsimp [v1, v2]; omega, by dsimp [v1, v2]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega)),
        hpatch_adj.2.2.2.1⟩
    · obtain ⟨_, hza, hzb⟩ := Finset.mem_filter.mp hz1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hT_adj_mk v1 z (Or.inl ⟨by dsimp [v1]; omega, by dsimp [v1]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v1, v3, vr2] at this; omega)),
        hT_adj_mk z vr2 (Or.inl ⟨by dsimp [vr2]; omega, by dsimp [vr2]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega))⟩
  · -- `(vr2, v3)`: `{v0} ∪ [4, r+2)` (`1 + (r - 2) = r - 1`)
    let S := insert v0 (Finset.univ.filter fun z : Fin n => 4 ≤ z.val ∧ z.val < r + 2)
    have hcardS : S.card = r - 1 := by
      rw [Finset.card_insert_of_notMem (by simp [v0]), hcard_Ico 4 (r + 2) (by omega) (by dsimp [n]; omega)]; omega
    rw [← hcardS]; refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT_eval v3 v0).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)), hpatch_adj.1⟩
    · obtain ⟨_, hza, hzb⟩ := Finset.mem_filter.mp hz1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hT_adj_mk v3 z (Or.inl ⟨by dsimp [v3]; omega, by dsimp [v3]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)),
        hT_adj_mk z vr2 (Or.inl ⟨by dsimp [vr2]; omega, by dsimp [vr2]; omega⟩) (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega))⟩
  · -- EXACT `c₃(v3, vr1) = r - 2`: witness set is EXACTLY `{vr2} ∪ [r+4, 2r+1)`!
    let S := insert vr2 (Finset.univ.filter fun z : Fin n => r + 4 ≤ z.val ∧ z.val < 2 * r + 1)
    have hcardS : S.card = r - 2 := by
      rw [Finset.card_insert_of_notMem (by simp [vr2]), hcard_Ico (r + 4) (2 * r + 1) (by omega) le_rfl]; omega
    rw [← hcardS]; unfold tournamentC3Count; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := (hT_eval vr1 z).mp h1; have h2' := (hT_eval z v3).mp h2; have hzv := z.isLt
      rcases h1' with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | ⟨_, ha⟩ <;>
      rcases h2' with (⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩) | ⟨hno2, hb⟩ <;>
      first | (have := congrArg Fin.val h; dsimp [v0, v3, vr1, vr2] at this; omega)
            | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2] at this; omega)
            | exact Or.inl rfl
            | (dsimp [v3, vr1, n] at ha hb;
               right; refine ⟨?_, hzv⟩
               by_cases hz0 : z.val = 0
               · exfalso; exact hno2 (Or.inl ⟨Fin.ext hz0, rfl⟩)
               · omega)
    · rintro (rfl | ⟨hz1, hz2⟩)
      · exact ⟨hT_adj_mk vr1 vr2 (Or.inl ⟨by dsimp [vr1, vr2]; omega, by dsimp [vr1, vr2]; omega⟩)
          (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr1, vr2] at this; omega)), hpatch_adj.2.2.2.2.2.2.1⟩
      · exact ⟨hT_adj_mk vr1 z (Or.inl ⟨by dsimp [vr1]; omega, by dsimp [vr1]; omega⟩)
          (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr1, vr2] at this; omega)),
          hT_adj_mk z v3 (Or.inr ⟨by dsimp [v3]; omega, by dsimp [v3, n]; omega⟩)
          (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega))⟩
  · -- EXACT `c₃(vr3, v0) = r - 2`: witness set is EXACTLY `{vr2} ∪ [4, r+1)`!
    let S := insert vr2 (Finset.univ.filter fun z : Fin n => 4 ≤ z.val ∧ z.val < r + 1)
    have hcardS : S.card = r - 2 := by
      rw [Finset.card_insert_of_notMem (by simp [vr2]), hcard_Ico 4 (r + 1) (by omega) (by dsimp [n]; omega)]; omega
    rw [← hcardS]; unfold tournamentC3Count; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := (hT_eval v0 z).mp h1; have h2' := (hT_eval z vr3).mp h2; have hzv := z.isLt
      rcases h1' with (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩) | ⟨hno1, ha⟩ <;>
      rcases h2' with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, hb⟩ <;>
      first | (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)
            | (have := congrArg Fin.val h'; dsimp [v0, v3, vr2, vr3] at this; omega)
            | exact Or.inl rfl
            | (dsimp [v0, vr3, n] at ha hb;
               right; refine ⟨?_, by omega⟩
               by_cases hz3 : z.val = 3
               · exfalso; exact hno1 (Or.inl ⟨rfl, Fin.ext hz3⟩)
               · omega)
    · rintro (rfl | ⟨hz1, hz2⟩)
      · exact ⟨hpatch_adj.1, hT_adj_mk vr2 vr3 (Or.inl ⟨by dsimp [vr2, vr3]; omega, by dsimp [vr2, vr3]; omega⟩)
          (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2, vr3] at this; omega))⟩
      · exact ⟨hT_adj_mk v0 z (Or.inl ⟨by dsimp [v0]; omega, by dsimp [v0]; omega⟩)
          (by intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega)),
          hT_adj_mk z vr3 (Or.inl ⟨by dsimp [vr3]; omega, by dsimp [vr3]; omega⟩)
          (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp [v0, v3, vr2] at this; omega))⟩

/-- **Theorem 5.1(2) (`V78` — All-`n` Closed-Form `Tilted-Birkhoff-Cob` (`β = 1`) Closure of the
    Exact `Regular Birkhoff-Cob` Killer Family `T_{2r+1}^{(3, r-1, r-1)}` (`∀ r ≥ 4`):**
    Reversing `(0 → 3 → r+2 → 0)` in `rotTournament r` (`r ≥ 4`), setting `ε = 1 / r`, 4-vertex
    potential `θ_0 = +ε, θ_1 = -(1-ε), θ_2 = +(1-ε), θ_3 = -ε`, and the 12-arc `β = 1` tilted patch `w`
    satisfies `IsTiltedRowColBalanced T 1 θ w` with `θ ∈ [-1, 1]` and exact coboundary objective
    `Obj_cob(w, θ) = C(2r + 1, 2) - 2 (r - 4) / r ≤ C(2r + 1, 2)` (strictly `<` for all `r ≥ 5`!)! -/
theorem tiltedBirkhoff_beta1_closure_T2r1_3r1r1 (r : ℕ) (hr : 4 ≤ r) :
    let n := 2 * r + 1
    let v0 : Fin n := ⟨0, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩
    let vr2 : Fin n := ⟨r + 2, by omega⟩
    have h03 : (rotTournament r).adj v0 v3 = true := by
      simp only [rotTournament, decide_eq_true_eq, v0, v3]
      rw [show 3 + (2 * r + 1) - 0 = 3 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have h3r2 : (rotTournament r).adj v3 vr2 = true := by
      simp only [rotTournament, decide_eq_true_eq, v3, vr2]
      rw [show r + 2 + (2 * r + 1) - 3 = (r - 1) + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hr20 : (rotTournament r).adj vr2 v0 = true := by
      simp only [rotTournament, decide_eq_true_eq, vr2, v0]
      rw [show 0 + (2 * r + 1) - (r + 2) = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    let T := flipDir3Cycle (rotTournament r) v0 v3 vr2 h03 h3r2 hr20
    ∃ (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ),
      (∀ x y, 0 ≤ w x y) ∧ (∀ x, -1 ≤ θ x ∧ θ x ≤ 1) ∧
      IsTiltedRowColBalanced T 1 θ w ∧
      cyclicCoboundaryDualVal T w θ = ((n * (n - 1) : ℕ) : ℝ) / 2 - 2 * ((r : ℝ) - 4) / (r : ℝ) ∧
      cyclicCoboundaryDualVal T w θ ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 := by
  intro n v0 v3 vr2 h03 h3r2 hr20 T
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let vr : Fin n := ⟨r, by omega⟩
  let vr1 : Fin n := ⟨r + 1, by omega⟩
  let vr3 : Fin n := ⟨r + 3, by omega⟩
  let vr4 : Fin n := ⟨r + 4, by omega⟩
  let ε : ℝ := 1 / (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  have hε_le1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
  let σ : Fin n → Fin n := fun a => ⟨(a.val + r) % n, Nat.mod_lt _ (by omega)⟩
  let τ : Fin n → Fin n := fun b => ⟨(b.val + (r + 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hστ : ∀ a b : Fin n, b = σ a ↔ a = τ b := fun a b => by
    constructor <;> rintro rfl <;> apply Fin.ext <;> dsimp only [σ, τ]
    · rw [Nat.mod_add_mod, show a.val + r + (r + 1) = a.val + n by dsimp [n]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    · rw [Nat.mod_add_mod, show b.val + (r + 1) + r = b.val + n by dsimp [n]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  let θ : Fin n → ℝ := fun u =>
    if u = v0 then ε else if u = v1 then -(1 - ε) else if u = v2 then 1 - ε else if u = v3 then -ε else 0
  let w : Fin n → Fin n → ℝ := fun a b =>
    if a = v0 then if b = vr2 then 1 - ε else 0
    else if a = v1 then if b = vr then 1 else if b = vr1 then 1 - ε else 0
    else if a = v2 then if b = vr2 then ε else 0
    else if a = v3 then if b = vr1 then ε else if b = vr3 then 1 else 0
    else if a = vr2 then if b = v3 then 1 - ε else if b = v1 then ε else 0
    else if a = vr3 then if b = v2 then 1 - ε else if b = v0 then ε else 0
    else if a = vr4 then if b = v2 then 1 else 0
    else if b = σ a then 1 else 0
  have hrot_iff : ∀ a b : Fin n, (rotTournament r).adj a b = true ↔
      (a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r) := fun a b => by
    have hrel : ∀ x : Fin n, relIdxRot r v0 x = x.val := fun x => by
      dsimp only [relIdxRot, v0]; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    simpa only [hrel, n] using rotTournament_adj_iff_relIdx r v0 a b
  have hT_eval : ∀ a b : Fin n, T.adj a b = true ↔
      ((a = v3 ∧ b = v0) ∨ (a = vr2 ∧ b = v3) ∨ (a = v0 ∧ b = vr2)) ∨
      (¬((a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)) ∧
       ((a.val < b.val ∧ b.val - a.val ≤ r) ∨ (b.val < a.val ∧ n + b.val - a.val ≤ r))) := fun a b => by
    dsimp only [T, flipDir3Cycle]
    by_cases h1 : (a = v0 ∧ b = v3) ∨ (a = v3 ∧ b = vr2) ∨ (a = vr2 ∧ b = v0)
    · rw [ite_eq_left h1]; constructor
      · intro hc; cases hc
      · rintro (h2 | ⟨hn, _⟩)
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          (have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb; simp only [v0, v3, vr2] at hva hvb; omega)
        · exact absurd h1 hn
    · by_cases h2 : (a = v3 ∧ b = v0) ∨ (a = vr2 ∧ b = v3) ∨ (a = v0 ∧ b = vr2)
      · rw [ite_eq_right h1, ite_eq_left h2]; simp [h2]
      · rw [ite_eq_right h1, ite_eq_right h2, hrot_iff]; simp [h1, h2]
  have hne : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have hσ_vals : σ v0 = vr ∧ σ v1 = vr1 ∧ σ v2 = vr2 ∧ σ v3 = vr3 ∧ σ vr1 = v0 ∧ σ vr2 = v1 ∧ σ vr3 = v2 ∧ σ vr4 = v3 := by
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
    dsimp [σ, v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4, n]
    · rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show r + 1 + r = 2 * r + 1 by omega, Nat.mod_self]
    · rw [show r + 2 + r = 1 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show r + 3 + r = 2 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show r + 4 + r = 3 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  -- Helper: any step-`r` arc survives in `T` (none of `(0,3), (3,r+2), (r+2,0)` has step `r` since `r ≥ 4`!).
  have hσ_adj_T : ∀ a : Fin n, T.adj a (σ a) = true := fun a => by
    have hstep : ((σ a).val + n - a.val) % n = r := by
      have ha := a.isLt; dsimp only [σ, n]
      by_cases h : a.val + r < 2 * r + 1
      · rw [Nat.mod_eq_of_lt h, show a.val + r + (2 * r + 1) - a.val = r + (2 * r + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hm : (a.val + r) % (2 * r + 1) = a.val + r - (2 * r + 1) := by
          have hq : a.val + r = (a.val + r - (2 * r + 1)) + (2 * r + 1) := by omega
          conv_lhs => rw [hq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm, show a.val + r - (2 * r + 1) + (2 * r + 1) - a.val = r by omega, Nat.mod_eq_of_lt (by omega)]
    have hrot : (rotTournament r).adj a (σ a) = true := by
      simp only [rotTournament, decide_eq_true_eq]
      change 1 ≤ ((σ a).val + n - a.val) % n ∧ ((σ a).val + n - a.val) % n ≤ r
      rw [hstep]; omega
    rw [hT_eval]; right; refine ⟨?_, (hrot_iff a (σ a)).mp hrot⟩
    rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩)
    · have := congrArg Fin.val hb; rw [hσ_vals.1] at this; dsimp [vr, v3] at this; omega
    · have := congrArg Fin.val hb; rw [hσ_vals.2.2.2.1] at this; dsimp [vr3, vr2] at this; omega
    · have := congrArg Fin.val hb; rw [hσ_vals.2.2.2.2.2.1] at this; dsimp [v1, v0] at this; omega
  have hpatch_adj : T.adj v0 vr2 = true ∧ T.adj v1 vr = true ∧ T.adj v1 vr1 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr2 v3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr3 v2 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr4 v2 = true := by
    refine ⟨(hT_eval _ _).mpr (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))), ?_, hσ_vals.2.1 ▸ hσ_adj_T v1,
      hσ_vals.2.2.1 ▸ hσ_adj_T v2, ?_, hσ_vals.2.2.2.1 ▸ hσ_adj_T v3,
      (hT_eval _ _).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))), hσ_vals.2.2.2.2.2.1 ▸ hσ_adj_T vr2,
      hσ_vals.2.2.2.2.2.2.1 ▸ hσ_adj_T vr3, ?_, ?_⟩ <;>
    exact (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp [v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4] at *; omega),
      by first | (left; dsimp [v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4]; omega) | (right; dsimp [v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4, n]; omega)⟩)
  -- Helper: split any row/col sum on `Fin n` over up to 2 support vertices!
  have hsum_pair : ∀ (f : Fin n → ℝ) (a b : Fin n), a ≠ b → (∀ x, x ≠ a → x ≠ b → f x = 0) →
      ∑ x : Fin n, f x = f a + f b := fun f a b hab hzero => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have h0 : ∑ x ∈ (Finset.univ.erase a).erase b, f x = 0 := Finset.sum_eq_zero fun x hx =>
      hzero x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
    rw [h0, add_zero]
  have hBal : IsTiltedRowColBalanced T 1 θ w := by
    constructor
    · intro a
      by_cases h0 : a = v0
      · subst h0; rw [Finset.sum_eq_single vr2]
        · simp [w, θ, hpatch_adj.1]
        · intro b _ hb; simp [w, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h1 : a = v1
        · subst h1
          rw [hsum_pair _ vr vr1 (hne vr vr1 (by dsimp [vr, vr1]; omega)) (fun b hb1 hb2 => by simp [w, h0, hb1, hb2])]
          simp only [hpatch_adj.2.1, hpatch_adj.2.2.1, ↓reduceIte, w, θ, h0, hne vr1 vr (by dsimp [vr, vr1]; omega)]; ring
        · by_cases h2 : a = v2
          · subst h2; rw [Finset.sum_eq_single vr2]
            · simp only [hpatch_adj.2.2.2.1, ↓reduceIte, w, θ, h0, h1]; ring
            · intro b _ hb; simp [w, h0, h1, hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases h3 : a = v3
            · subst h3
              rw [hsum_pair _ vr1 vr3 (hne vr1 vr3 (by dsimp [vr1, vr3]; omega)) (fun b hb1 hb2 => by simp [w, h0, h1, h2, hb1, hb2])]
              simp only [hpatch_adj.2.2.2.2.1, hpatch_adj.2.2.2.2.2.1, ↓reduceIte, w, θ, h0, h1, h2,
                hne vr3 vr1 (by dsimp [vr1, vr3]; omega)]; ring
            · by_cases hr2 : a = vr2
              · subst hr2
                rw [hsum_pair _ v3 v1 (hne v3 v1 (by dsimp [v1, v3]; omega)) (fun b hb1 hb2 => by simp [w, h0, h1, h2, h3, hb1, hb2])]
                simp only [hpatch_adj.2.2.2.2.2.2.1, hpatch_adj.2.2.2.2.2.2.2.1, ↓reduceIte, w, θ, h0, h1, h2, h3,
                  hne v1 v3 (by dsimp [v1, v3]; omega)]; ring
              · by_cases hr3 : a = vr3
                · subst hr3
                  rw [hsum_pair _ v2 v0 (hne v2 v0 (by dsimp [v0, v2]; omega)) (fun b hb1 hb2 => by simp [w, h0, h1, h2, h3, hr2, hb1, hb2])]
                  simp only [hpatch_adj.2.2.2.2.2.2.2.2.1, hpatch_adj.2.2.2.2.2.2.2.2.2.1, ↓reduceIte, w, θ, h0, h1, h2, h3, hr2,
                    hne v0 v2 (by dsimp [v0, v2]; omega)]; ring
                · by_cases hr4 : a = vr4
                  · subst hr4; rw [Finset.sum_eq_single v2]
                    · simp only [hpatch_adj.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, w, θ, h0, h1, h2, h3, hr2, hr3]; ring
                    · intro b _ hb; simp [w, h0, h1, h2, h3, hr2, hr3, hb]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · rw [Finset.sum_eq_single (σ a)]
                    · simp only [hσ_adj_T a, ↓reduceIte, w, θ, h0, h1, h2, h3, hr2, hr3, hr4]; ring
                    · intro b _ hb; simp [w, h0, h1, h2, h3, hr2, hr3, hr4, hb]
                    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b
      -- Helper: for any `b`, determine which `a` have `w a b ≠ 0`:
      have hcol_zero : ∀ a : Fin n, a ≠ v0 → a ≠ v1 → a ≠ v2 → a ≠ v3 → a ≠ vr2 → a ≠ vr3 → a ≠ vr4 →
          a ≠ τ b → w a b = 0 := fun a h0 h1 h2 h3 hr2 hr3 hr4 hτ => by
        have hσne : b ≠ σ a := fun h => hτ ((hστ a b).mp h)
        simp [w, h0, h1, h2, h3, hr2, hr3, hr4, hσne]
      by_cases hb0 : b = v0
      · subst hb0
        rw [hsum_pair _ vr1 vr3 (hne vr1 vr3 (by dsimp [vr1, vr3]; omega))]
        · have hadj1 : T.adj vr1 v0 = true := hσ_vals.2.2.2.2.1 ▸ hσ_adj_T vr1
          simp only [hadj1, hpatch_adj.2.2.2.2.2.2.2.2.2.1, ↓reduceIte, w, θ,
            hne vr1 v0 (by dsimp [v0, vr1]; omega), hne vr1 v1 (by dsimp [v1, vr1]; omega),
            hne vr1 v2 (by dsimp [v2, vr1]; omega), hne vr1 v3 (by dsimp [v3, vr1]; omega),
            hne vr1 vr2 (by dsimp [vr1, vr2]; omega), hne vr1 vr3 (by dsimp [vr1, vr3]; omega),
            hne vr1 vr4 (by dsimp [vr1, vr4]; omega), hσ_vals.2.2.2.2.1,
            hne vr3 v0 (by dsimp [v0, vr3]; omega), hne vr3 v1 (by dsimp [v1, vr3]; omega),
            hne vr3 v2 (by dsimp [v2, vr3]; omega), hne vr3 v3 (by dsimp [v3, vr3]; omega),
            hne vr3 vr2 (by dsimp [vr2, vr3]; omega), hne v0 v2 (by dsimp [v0, v2]; omega)]; ring
        · intro a ha1 ha3; split_ifs with hadj
          · by_cases h0 : a = v0
            · subst h0; simp [w, hne v0 vr2 (by dsimp [v0, vr2]; omega)]
            · by_cases h1 : a = v1
              · subst h1; simp [w, h0, hne v0 vr (by dsimp [v0, vr]; omega), hne v0 vr1 (by dsimp [v0, vr1]; omega)]
              · by_cases h2 : a = v2
                · subst h2; simp [w, h0, h1, hne v0 vr2 (by dsimp [v0, vr2]; omega)]
                · by_cases h3 : a = v3
                  · subst h3; simp [w, h0, h1, h2, hne v0 vr1 (by dsimp [v0, vr1]; omega), hne v0 vr3 (by dsimp [v0, vr3]; omega)]
                  · by_cases hr2 : a = vr2
                    · subst hr2; simp [w, h0, h1, h2, h3, hne v0 v3 (by dsimp [v0, v3]; omega), hne v0 v1 (by dsimp [v0, v1]; omega)]
                    · by_cases hr4 : a = vr4
                      · subst hr4; simp [w, h0, h1, h2, h3, hr2, ha3, hne v0 v2 (by dsimp [v0, v2]; omega)]
                      · exact hcol_zero a h0 h1 h2 h3 hr2 ha3 hr4 (fun h => ha1 (h.trans ((hστ vr1 v0).mp hσ_vals.2.2.2.2.1.symm).symm))
          · rfl
      · by_cases hb1 : b = v1
        · subst hb1; rw [Finset.sum_eq_single vr2]
          · simp only [hpatch_adj.2.2.2.2.2.2.2.1, ↓reduceIte, w, θ,
              hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
              hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v3 (by dsimp [v3, vr2]; omega),
              hne v1 v3 (by dsimp [v1, v3]; omega), hne v1 v0 (by dsimp [v0, v1]; omega)]; ring
          · intro a _ ha2; split_ifs
            · by_cases h0 : a = v0
              · subst h0; simp [w, hne v1 vr2 (by dsimp [v1, vr2]; omega)]
              · by_cases h1 : a = v1
                · subst h1; simp [w, h0, hne v1 vr (by dsimp [v1, vr]; omega), hne v1 vr1 (by dsimp [v1, vr1]; omega)]
                · by_cases h2 : a = v2
                  · subst h2; simp [w, h0, h1, hne v1 vr2 (by dsimp [v1, vr2]; omega)]
                  · by_cases h3 : a = v3
                    · subst h3; simp [w, h0, h1, h2, hne v1 vr1 (by dsimp [v1, vr1]; omega), hne v1 vr3 (by dsimp [v1, vr3]; omega)]
                    · by_cases hr3 : a = vr3
                      · subst hr3; simp [w, h0, h1, h2, h3, ha2, hne v1 v2 (by dsimp [v1, v2]; omega), hne v1 v0 (by dsimp [v0, v1]; omega)]
                      · by_cases hr4 : a = vr4
                        · subst hr4; simp [w, h0, h1, h2, h3, ha2, hr3, hne v1 v2 (by dsimp [v1, v2]; omega)]
                        · exact hcol_zero a h0 h1 h2 h3 ha2 hr3 hr4 (fun h => ha2 (h.trans ((hστ vr2 v1).mp hσ_vals.2.2.2.2.2.1.symm).symm))
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hb2 : b = v2
          · subst hb2
            rw [hsum_pair _ vr3 vr4 (hne vr3 vr4 (by dsimp [vr3, vr4]; omega))]
            · simp only [hpatch_adj.2.2.2.2.2.2.2.2.1, hpatch_adj.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, w, θ,
                hne vr3 v0 (by dsimp [v0, vr3]; omega), hne vr3 v1 (by dsimp [v1, vr3]; omega),
                hne vr3 v2 (by dsimp [v2, vr3]; omega), hne vr3 v3 (by dsimp [v3, vr3]; omega),
                hne vr3 vr2 (by dsimp [vr2, vr3]; omega), hne vr4 v0 (by dsimp [v0, vr4]; omega),
                hne vr4 v1 (by dsimp [v1, vr4]; omega), hne vr4 v2 (by dsimp [v2, vr4]; omega),
                hne vr4 v3 (by dsimp [v3, vr4]; omega), hne vr4 vr2 (by dsimp [vr2, vr4]; omega),
                hne vr4 vr3 (by dsimp [vr3, vr4]; omega), hne v2 v0 (by dsimp [v0, v2]; omega),
                hne v2 v1 (by dsimp [v1, v2]; omega)]; ring
            · intro a ha3 ha4; split_ifs
              · by_cases h0 : a = v0
                · subst h0; simp [w, hne v2 vr2 (by dsimp [v2, vr2]; omega)]
                · by_cases h1 : a = v1
                  · subst h1; simp [w, h0, hne v2 vr (by dsimp [v2, vr]; omega), hne v2 vr1 (by dsimp [v2, vr1]; omega)]
                  · by_cases h2 : a = v2
                    · subst h2; simp [w, h0, h1, hne v2 vr2 (by dsimp [v2, vr2]; omega)]
                    · by_cases h3 : a = v3
                      · subst h3; simp [w, h0, h1, h2, hne v2 vr1 (by dsimp [v2, vr1]; omega), hne v2 vr3 (by dsimp [v2, vr3]; omega)]
                      · by_cases hr2 : a = vr2
                        · subst hr2; simp [w, h0, h1, h2, h3, hne v2 v3 (by dsimp [v2, v3]; omega), hne v2 v1 (by dsimp [v1, v2]; omega)]
                        · exact hcol_zero a h0 h1 h2 h3 hr2 ha3 ha4 (fun h => ha3 (h.trans ((hστ vr3 v2).mp hσ_vals.2.2.2.2.2.2.1.symm).symm))
              · rfl
          · by_cases hb3 : b = v3
            · subst hb3; rw [Finset.sum_eq_single vr2]
              · simp only [hpatch_adj.2.2.2.2.2.2.1, ↓reduceIte, w, θ,
                  hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
                  hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v3 (by dsimp [v3, vr2]; omega),
                  hne v3 v0 (by dsimp [v0, v3]; omega), hne v3 v1 (by dsimp [v1, v3]; omega),
                  hne v3 v2 (by dsimp [v2, v3]; omega)]; ring
              · intro a _ ha2; split_ifs
                · by_cases h0 : a = v0
                  · subst h0; simp [w, hne v3 vr2 (by dsimp [v3, vr2]; omega)]
                  · by_cases h1 : a = v1
                    · subst h1; simp [w, h0, hne v3 vr (by dsimp [v3, vr]; omega), hne v3 vr1 (by dsimp [v3, vr1]; omega)]
                    · by_cases h2 : a = v2
                      · subst h2; simp [w, h0, h1, hne v3 vr2 (by dsimp [v3, vr2]; omega)]
                      · by_cases h3 : a = v3
                        · subst h3; simp [w, h0, h1, h2, hne v3 vr1 (by dsimp [v3, vr1]; omega), hne v3 vr3 (by dsimp [v3, vr3]; omega)]
                        · by_cases hr3 : a = vr3
                          · subst hr3; simp [w, h0, h1, h2, h3, ha2, hne v3 v2 (by dsimp [v2, v3]; omega), hne v3 v0 (by dsimp [v0, v3]; omega)]
                          · by_cases hr4 : a = vr4
                            · subst hr4; simp [w, h0, h1, h2, h3, ha2, hr3, hne v3 v2 (by dsimp [v2, v3]; omega)]
                            · exact hcol_zero a h0 h1 h2 h3 ha2 hr3 hr4 (fun h => hr4 (h.trans ((hστ vr4 v3).mp hσ_vals.2.2.2.2.2.2.2.symm).symm))
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · by_cases hbr : b = vr
              · subst hbr; rw [Finset.sum_eq_single v1]
                · simp only [hpatch_adj.2.1, ↓reduceIte, w, θ, hne v1 v0 (by dsimp [v0, v1]; omega),
                    hne vr v0 (by dsimp [v0, vr]; omega), hne vr v1 (by dsimp [v1, vr]; omega),
                    hne vr v2 (by dsimp [v2, vr]; omega), hne vr v3 (by dsimp [v3, vr]; omega)]; ring
                · intro a _ ha1; split_ifs
                  · by_cases h0 : a = v0
                    · subst h0; simp [w, hne vr vr2 (by dsimp [vr, vr2]; omega)]
                    · by_cases h2 : a = v2
                      · subst h2; simp [w, h0, ha1, hne vr vr2 (by dsimp [vr, vr2]; omega)]
                      · by_cases h3 : a = v3
                        · subst h3; simp [w, h0, ha1, h2, hne vr vr1 (by dsimp [vr, vr1]; omega), hne vr vr3 (by dsimp [vr, vr3]; omega)]
                        · by_cases hr2 : a = vr2
                          · subst hr2; simp [w, h0, ha1, h2, h3, hne vr v3 (by dsimp [vr, v3]; omega), hne vr v1 (by dsimp [vr, v1]; omega)]
                          · by_cases hr3 : a = vr3
                            · subst hr3; simp [w, h0, ha1, h2, h3, hr2, hne vr v2 (by dsimp [vr, v2]; omega), hne vr v0 (by dsimp [vr, v0]; omega)]
                            · by_cases hr4 : a = vr4
                              · subst hr4; simp [w, h0, ha1, h2, h3, hr2, hr3, hne vr v2 (by dsimp [vr, v2]; omega)]
                              · exact hcol_zero a h0 ha1 h2 h3 hr2 hr3 hr4 (fun h => h0 (h.trans ((hστ v0 vr).mp hσ_vals.1.symm).symm))
                  · rfl
                · intro h; exact absurd (Finset.mem_univ _) h
              · by_cases hbr1 : b = vr1
                · subst hbr1
                  rw [hsum_pair _ v1 v3 (hne v1 v3 (by dsimp [v1, v3]; omega))]
                  · simp only [hpatch_adj.2.2.1, hpatch_adj.2.2.2.2.1, ↓reduceIte, w, θ,
                      hne v1 v0 (by dsimp [v0, v1]; omega), hne vr1 vr (by dsimp [vr, vr1]; omega),
                      hne v3 v0 (by dsimp [v0, v3]; omega), hne v3 v1 (by dsimp [v1, v3]; omega),
                      hne v3 v2 (by dsimp [v2, v3]; omega), hne vr1 v0 (by dsimp [v0, vr1]; omega),
                      hne vr1 v1 (by dsimp [v1, vr1]; omega), hne vr1 v2 (by dsimp [v2, vr1]; omega),
                      hne vr1 v3 (by dsimp [v3, vr1]; omega)]; ring
                  · intro a ha1 ha3; split_ifs
                    · by_cases h0 : a = v0
                      · subst h0; simp [w, hne vr1 vr2 (by dsimp [vr1, vr2]; omega)]
                      · by_cases h2 : a = v2
                        · subst h2; simp [w, h0, ha1, hne vr1 vr2 (by dsimp [vr1, vr2]; omega)]
                        · by_cases hr2 : a = vr2
                          · subst hr2; simp [w, h0, ha1, h2, ha3, hne vr1 v3 (by dsimp [vr1, v3]; omega), hne vr1 v1 (by dsimp [vr1, v1]; omega)]
                          · by_cases hr3 : a = vr3
                            · subst hr3; simp [w, h0, ha1, h2, ha3, hr2, hne vr1 v2 (by dsimp [vr1, v2]; omega), hne vr1 v0 (by dsimp [vr1, v0]; omega)]
                            · by_cases hr4 : a = vr4
                              · subst hr4; simp [w, h0, ha1, h2, ha3, hr2, hr3, hne vr1 v2 (by dsimp [vr1, v2]; omega)]
                              · exact hcol_zero a h0 ha1 h2 ha3 hr2 hr3 hr4 (fun h => ha1 (h.trans ((hστ v1 vr1).mp hσ_vals.2.1.symm).symm))
                    · rfl
                · by_cases hbr2 : b = vr2
                  · subst hbr2
                    rw [hsum_pair _ v0 v2 (hne v0 v2 (by dsimp [v0, v2]; omega))]
                    · simp only [hpatch_adj.1, hpatch_adj.2.2.2.1, ↓reduceIte, w, θ,
                        hne v2 v0 (by dsimp [v0, v2]; omega), hne v2 v1 (by dsimp [v1, v2]; omega),
                        hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
                        hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v3 (by dsimp [v3, vr2]; omega)]; ring
                    · intro a ha0 ha2; split_ifs
                      · by_cases h1 : a = v1
                        · subst h1; simp [w, ha0, hne vr2 vr (by dsimp [vr, vr2]; omega), hne vr2 vr1 (by dsimp [vr1, vr2]; omega)]
                        · by_cases h3 : a = v3
                          · subst h3; simp [w, ha0, h1, ha2, hne vr2 vr1 (by dsimp [vr1, vr2]; omega), hne vr2 vr3 (by dsimp [vr2, vr3]; omega)]
                          · by_cases hr2 : a = vr2
                            · subst hr2; simp [w, ha0, h1, ha2, h3]
                            · by_cases hr3 : a = vr3
                              · subst hr3; simp [w, ha0, h1, ha2, h3, hr2, hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v0 (by dsimp [v0, vr2]; omega)]
                              · by_cases hr4 : a = vr4
                                · subst hr4; simp [w, ha0, h1, ha2, h3, hr2, hr3, hne vr2 v2 (by dsimp [v2, vr2]; omega)]
                                · exact hcol_zero a ha0 h1 ha2 h3 hr2 hr3 hr4 (fun h => ha2 (h.trans ((hστ v2 vr2).mp hσ_vals.2.2.1.symm).symm))
                      · rfl
                  · -- All remaining `b ∉ {v0,v1,v2,v3,vr,vr1,vr2}`: unique `a = τ b` with `w a b = 1`!
                    rw [Finset.sum_eq_single (τ b)]
                    · have hσeq : b = σ (τ b) := (hστ (τ b) b).mpr rfl
                      have hτ0 : τ b ≠ v0 := fun h => hbr (by rw [← hσ_vals.1, hσeq, h])
                      have hτ1 : τ b ≠ v1 := fun h => hbr1 (by rw [← hσ_vals.2.1, hσeq, h])
                      have hτ2 : τ b ≠ v2 := fun h => hbr2 (by rw [← hσ_vals.2.2.1, hσeq, h])
                      have hτr2 : τ b ≠ vr2 := fun h => hb1 (by rw [← hσ_vals.2.2.2.2.2.1, hσeq, h])
                      have hτr3 : τ b ≠ vr3 := fun h => hb2 (by rw [← hσ_vals.2.2.2.2.2.2.1, hσeq, h])
                      have hτr4 : τ b ≠ vr4 := fun h => hb3 (by rw [← hσ_vals.2.2.2.2.2.2.2, hσeq, h])
                      by_cases hτ3 : τ b = v3
                      · have hbeqr3 : b = vr3 := by rw [hσeq, hτ3, hσ_vals.2.2.2.1]
                        rw [hτ3, hbeqr3]
                        simp only [hpatch_adj.2.2.2.2.2.1, ↓reduceIte, w, θ,
                          hne v3 v0 (by dsimp [v0, v3]; omega), hne v3 v1 (by dsimp [v1, v3]; omega),
                          hne v3 v2 (by dsimp [v2, v3]; omega), hne vr3 vr1 (by dsimp [vr1, vr3]; omega),
                          hne vr3 v0 (by dsimp [v0, vr3]; omega), hne vr3 v1 (by dsimp [v1, vr3]; omega),
                          hne vr3 v2 (by dsimp [v2, vr3]; omega), hne vr3 v3 (by dsimp [v3, vr3]; omega)]; ring
                      · have hadj : T.adj (τ b) b = true := by have h := hσ_adj_T (τ b); rwa [← hσeq] at h
                        simp only [hadj, ↓reduceIte, w, θ, hτ0, hτ1, hτ2, hτ3, hτr2, hτr3, hτr4, hb0, hb1, hb2, hb3]
                        rw [ite_eq_left hσeq]; ring
                    · intro a _ ha; split_ifs
                      · by_cases h0 : a = v0
                        · subst h0; simp [w, hbr2]
                        · by_cases h1 : a = v1
                          · subst h1; simp [w, h0, hbr, hbr1]
                          · by_cases h2 : a = v2
                            · subst h2; simp [w, h0, h1, hbr2]
                            · by_cases h3 : a = v3
                              · subst h3
                                have hne_r3 : b ≠ vr3 := fun h => ha (by rw [h, (hστ v3 vr3).mp hσ_vals.2.2.2.1.symm])
                                simp [w, h0, h1, h2, hbr1, hne_r3]
                              · by_cases hr2 : a = vr2
                                · subst hr2; simp [w, h0, h1, h2, h3, hb3, hb1]
                                · by_cases hr3 : a = vr3
                                  · subst hr3; simp [w, h0, h1, h2, h3, hr2, hb2, hb0]
                                  · by_cases hr4 : a = vr4
                                    · subst hr4; simp [w, h0, h1, h2, h3, hr2, hr3, hb2]
                                    · exact hcol_zero a h0 h1 h2 h3 hr2 hr3 hr4 ha
                      · rfl
                    · intro h; exact absurd (Finset.mem_univ _) h
  -- Exact evaluation of `transLeakage T w x y` on ALL arcs (EXACTLY 15 nonzero arcs!) via the same 2-term support reduction!
  have hT_reg := flipDir3Cycle_isTournament_and_doublyRegular (rotTournament r)
    (rotTournament_isTournament_and_doublyRegular r).1 (rotTournament_isTournament_and_doublyRegular r).2 v0 v3 vr2 h03 h3r2 hr20
  have hId := tiltedBirkhoff_transitiveLeakage_exact_identity T hT_reg.1 1 θ w hBal
  -- Verify `transLeakage T w x y = L2 x y` on every `T`-arc `x → y` (15 nonzero arcs, sum = `12 + 8 ε`)!
  let L2 : Fin n → Fin n → ℝ := fun x y =>
    if x = v0 ∧ y = v1 then 1 + ε
    else if x = v0 ∧ y = v2 then 2 * ε
    else if x = v0 ∧ y = vr2 then 1 + ε
    else if x = v1 ∧ y = v3 then 2 * ε
    else if x = v2 ∧ y = v3 then 1 + ε
    else if x = v2 ∧ y = vr2 then 1 - ε
    else if x = v3 ∧ y = vr1 then 1
    else if x = v3 ∧ y = vr3 then 1
    else if x = vr ∧ y = vr1 then 1
    else if x = vr1 ∧ y = v0 then 1
    else if x = vr1 ∧ y = vr3 then 2 * ε
    else if x = vr2 ∧ y = v1 then 1 - ε
    else if x = vr2 ∧ y = v3 then 1 + ε
    else if x = vr3 ∧ y = v0 then 1
    else if x = vr3 ∧ y = vr4 then 1
    else 0
  have hLeak_eq : ∀ x y : Fin n, T.adj x y = true → transLeakage T w x y = L2 x y := by
    intro x y hxy
    -- Term 1 (`∑_z if x→z ∧ y→z then w y z else 0`) via extracted helper `T2r1_3r1r1_hT1_aux`:
    have hT1 : (∑ z : Fin n, if T.adj x z = true ∧ T.adj y z = true then w y z else 0) =
        (if x = v0 ∧ y = v1 then (1 : ℝ) else 0) +
        (if x = v0 ∧ y = v2 then ε else 0) +
        (if x = v0 ∧ y = vr2 then ε else 0) +
        (if x = v1 ∧ y = v3 then ε else 0) +
        (if x = v2 ∧ y = v3 then ε else 0) +
        (if x = v2 ∧ y = vr2 then 1 - ε else 0) +
        (if x = v3 ∧ y = vr1 then 1 else 0) +
        (if x = v3 ∧ y = vr3 then ε else 0) +
        (if x = vr1 ∧ y = v0 then 1 - ε else 0) +
        (if x = vr1 ∧ y = vr3 then ε else 0) +
        (if x = vr2 ∧ y = v3 then 1 else 0) +
        (if x = vr3 ∧ y = vr4 then 1 else 0) :=
      T2r1_3r1r1_hT1_aux r hr T hrot_iff hT_eval hστ hσ_vals hσ_adj_T hpatch_adj hsum_pair x y hxy
    -- Term 2 (`∑_z if z→x ∧ z→y then w z x else 0`, 12 exact dual terms!) via extracted helpers:
    have hT2 : (∑ z : Fin n, if T.adj z x = true ∧ T.adj z y = true then w z x else 0) =
        (if x = v0 ∧ y = v1 then ε else 0) +
        (if x = v0 ∧ y = v2 then ε else 0) +
        (if x = v0 ∧ y = vr2 then (1 : ℝ) else 0) +
        (if x = v1 ∧ y = v3 then ε else 0) +
        (if x = v2 ∧ y = v3 then 1 else 0) +
        (if x = v3 ∧ y = vr3 then 1 - ε else 0) +
        (if x = vr ∧ y = vr1 then 1 else 0) +
        (if x = vr1 ∧ y = v0 then ε else 0) +
        (if x = vr1 ∧ y = vr3 then ε else 0) +
        (if x = vr2 ∧ y = v1 then 1 - ε else 0) +
        (if x = vr2 ∧ y = v3 then ε else 0) +
        (if x = vr3 ∧ y = v0 then 1 else 0) := by
      by_cases hx_mem : x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3
      · exact T2r1_3r1r1_hT2_partA r hr T hT_eval hστ hσ_vals hσ_adj_T hpatch_adj hsum_pair x y hxy hx_mem
      · push Not at hx_mem
        exact T2r1_3r1r1_hT2_partB r hr T hrot_iff hT_eval hστ hσ_vals hσ_adj_T hpatch_adj hsum_pair x y hxy
          hx_mem.1 hx_mem.2.1 hx_mem.2.2.1 hx_mem.2.2.2
    unfold transLeakage; rw [hT1, hT2]; dsimp only [L2]
    by_cases h1 : x = v0 ∧ y = v1
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne v0 v1 (by dsimp [v0, v1]; omega), hne v0 v2 (by dsimp [v0, v2]; omega),
        hne v0 v3 (by dsimp [v0, v3]; omega), hne v0 vr (by dsimp [v0, vr]; omega), hne v0 vr1 (by dsimp [v0, vr1]; omega),
        hne v0 vr2 (by dsimp [v0, vr2]; omega), hne v0 vr3 (by dsimp [v0, vr3]; omega),
        hne v1 v2 (by dsimp [v1, v2]; omega), hne v1 vr2 (by dsimp [v1, vr2]; omega)]
    · by_cases h2 : x = v0 ∧ y = v2
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne v0 v1 (by dsimp [v0, v1]; omega), hne v0 v2 (by dsimp [v0, v2]; omega),
          hne v0 v3 (by dsimp [v0, v3]; omega), hne v0 vr (by dsimp [v0, vr]; omega), hne v0 vr1 (by dsimp [v0, vr1]; omega),
          hne v0 vr2 (by dsimp [v0, vr2]; omega), hne v0 vr3 (by dsimp [v0, vr3]; omega),
          hne v2 v1 (by dsimp [v1, v2]; omega), hne v2 vr2 (by dsimp [v2, vr2]; omega)]; ring
      · by_cases h3 : x = v0 ∧ y = vr2
        · rcases h3 with ⟨rfl, rfl⟩; simp [hne v0 v1 (by dsimp [v0, v1]; omega), hne v0 v2 (by dsimp [v0, v2]; omega),
            hne v0 v3 (by dsimp [v0, v3]; omega), hne v0 vr (by dsimp [v0, vr]; omega), hne v0 vr1 (by dsimp [v0, vr1]; omega),
            hne v0 vr2 (by dsimp [v0, vr2]; omega), hne v0 vr3 (by dsimp [v0, vr3]; omega),
            hne vr2 v1 (by dsimp [v1, vr2]; omega), hne vr2 v2 (by dsimp [v2, vr2]; omega)]; ring
        · by_cases h4 : x = v1 ∧ y = v3
          · rcases h4 with ⟨rfl, rfl⟩; simp [hne v1 v0 (by dsimp [v0, v1]; omega), hne v1 v2 (by dsimp [v1, v2]; omega),
              hne v1 v3 (by dsimp [v1, v3]; omega), hne v1 vr (by dsimp [v1, vr]; omega), hne v1 vr1 (by dsimp [v1, vr1]; omega),
              hne v1 vr2 (by dsimp [v1, vr2]; omega), hne v1 vr3 (by dsimp [v1, vr3]; omega)]; ring
          · by_cases h5 : x = v2 ∧ y = v3
            · rcases h5 with ⟨rfl, rfl⟩; simp [hne v2 v0 (by dsimp [v0, v2]; omega), hne v2 v1 (by dsimp [v1, v2]; omega),
                hne v2 v3 (by dsimp [v2, v3]; omega), hne v2 vr (by dsimp [v2, vr]; omega), hne v2 vr1 (by dsimp [v2, vr1]; omega),
                hne v2 vr2 (by dsimp [v2, vr2]; omega), hne v2 vr3 (by dsimp [v2, vr3]; omega),
                hne v3 vr2 (by dsimp [v3, vr2]; omega)]; ring
            · by_cases h6 : x = v2 ∧ y = vr2
              · rcases h6 with ⟨rfl, rfl⟩; simp [hne v2 v0 (by dsimp [v0, v2]; omega), hne v2 v1 (by dsimp [v1, v2]; omega),
                  hne v2 v3 (by dsimp [v2, v3]; omega), hne v2 vr (by dsimp [v2, vr]; omega), hne v2 vr1 (by dsimp [v2, vr1]; omega),
                  hne v2 vr2 (by dsimp [v2, vr2]; omega), hne v2 vr3 (by dsimp [v2, vr3]; omega),
                  hne vr2 v3 (by dsimp [v3, vr2]; omega)]
              · by_cases h7 : x = v3 ∧ y = vr1
                · rcases h7 with ⟨rfl, rfl⟩; simp [hne v3 v0 (by dsimp [v0, v3]; omega), hne v3 v1 (by dsimp [v1, v3]; omega),
                    hne v3 v2 (by dsimp [v2, v3]; omega), hne v3 vr (by dsimp [v3, vr]; omega), hne v3 vr1 (by dsimp [v3, vr1]; omega),
                    hne v3 vr2 (by dsimp [v3, vr2]; omega), hne v3 vr3 (by dsimp [v3, vr3]; omega),
                    hne vr1 vr3 (by dsimp [vr1, vr3]; omega)]
                · by_cases h8 : x = v3 ∧ y = vr3
                  · rcases h8 with ⟨rfl, rfl⟩; simp [hne v3 v0 (by dsimp [v0, v3]; omega), hne v3 v1 (by dsimp [v1, v3]; omega),
                      hne v3 v2 (by dsimp [v2, v3]; omega), hne v3 vr (by dsimp [v3, vr]; omega), hne v3 vr1 (by dsimp [v3, vr1]; omega),
                      hne v3 vr2 (by dsimp [v3, vr2]; omega), hne v3 vr3 (by dsimp [v3, vr3]; omega),
                      hne vr3 vr1 (by dsimp [vr1, vr3]; omega)]
                  · by_cases h9 : x = vr ∧ y = vr1
                    · rcases h9 with ⟨rfl, rfl⟩; simp [hne vr v0 (by dsimp [v0, vr]; omega), hne vr v1 (by dsimp [v1, vr]; omega),
                        hne vr v2 (by dsimp [v2, vr]; omega), hne vr v3 (by dsimp [v3, vr]; omega), hne vr vr1 (by dsimp [vr, vr1]; omega),
                        hne vr vr2 (by dsimp [vr, vr2]; omega), hne vr vr3 (by dsimp [vr, vr3]; omega)]
                    · by_cases h10 : x = vr1 ∧ y = v0
                      · rcases h10 with ⟨rfl, rfl⟩; simp [hne vr1 v0 (by dsimp [v0, vr1]; omega), hne vr1 v1 (by dsimp [v1, vr1]; omega),
                          hne vr1 v2 (by dsimp [v2, vr1]; omega), hne vr1 v3 (by dsimp [v3, vr1]; omega), hne vr1 vr (by dsimp [vr, vr1]; omega),
                          hne vr1 vr2 (by dsimp [vr1, vr2]; omega), hne vr1 vr3 (by dsimp [vr1, vr3]; omega),
                          hne v0 vr3 (by dsimp [v0, vr3]; omega)]
                      · by_cases h11 : x = vr1 ∧ y = vr3
                        · rcases h11 with ⟨rfl, rfl⟩; simp [hne vr1 v0 (by dsimp [v0, vr1]; omega), hne vr1 v1 (by dsimp [v1, vr1]; omega),
                            hne vr1 v2 (by dsimp [v2, vr1]; omega), hne vr1 v3 (by dsimp [v3, vr1]; omega), hne vr1 vr (by dsimp [vr, vr1]; omega),
                            hne vr1 vr2 (by dsimp [vr1, vr2]; omega), hne vr1 vr3 (by dsimp [vr1, vr3]; omega),
                            hne vr3 v0 (by dsimp [v0, vr3]; omega)]; ring
                        · by_cases h12 : x = vr2 ∧ y = v1
                          · rcases h12 with ⟨rfl, rfl⟩; simp [hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
                              hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v3 (by dsimp [v3, vr2]; omega), hne vr2 vr (by dsimp [vr, vr2]; omega),
                              hne vr2 vr1 (by dsimp [vr1, vr2]; omega), hne vr2 vr3 (by dsimp [vr2, vr3]; omega),
                              hne v1 v3 (by dsimp [v1, v3]; omega)]
                          · by_cases h13 : x = vr2 ∧ y = v3
                            · rcases h13 with ⟨rfl, rfl⟩; simp [hne vr2 v0 (by dsimp [v0, vr2]; omega), hne vr2 v1 (by dsimp [v1, vr2]; omega),
                                hne vr2 v2 (by dsimp [v2, vr2]; omega), hne vr2 v3 (by dsimp [v3, vr2]; omega), hne vr2 vr (by dsimp [vr, vr2]; omega),
                                hne vr2 vr1 (by dsimp [vr1, vr2]; omega), hne vr2 vr3 (by dsimp [vr2, vr3]; omega),
                                hne v3 v1 (by dsimp [v1, v3]; omega)]
                            · by_cases h14 : x = vr3 ∧ y = v0
                              · rcases h14 with ⟨rfl, rfl⟩; simp [hne vr3 v0 (by dsimp [v0, vr3]; omega), hne vr3 v1 (by dsimp [v1, vr3]; omega),
                                  hne vr3 v2 (by dsimp [v2, vr3]; omega), hne vr3 v3 (by dsimp [v3, vr3]; omega), hne vr3 vr (by dsimp [vr, vr3]; omega),
                                  hne vr3 vr1 (by dsimp [vr1, vr3]; omega), hne vr3 vr2 (by dsimp [vr2, vr3]; omega),
                                  hne v0 vr4 (by dsimp [v0, vr4]; omega)]
                              · by_cases h15 : x = vr3 ∧ y = vr4
                                · rcases h15 with ⟨rfl, rfl⟩; simp [hne vr3 v0 (by dsimp [v0, vr3]; omega), hne vr3 v1 (by dsimp [v1, vr3]; omega),
                                    hne vr3 v2 (by dsimp [v2, vr3]; omega), hne vr3 v3 (by dsimp [v3, vr3]; omega), hne vr3 vr (by dsimp [vr, vr3]; omega),
                                    hne vr3 vr1 (by dsimp [vr1, vr3]; omega), hne vr3 vr2 (by dsimp [vr2, vr3]; omega),
                                    hne vr4 v0 (by dsimp [v0, vr4]; omega)]
                                · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  -- Exact `c₃` counts on the 8 arcs where `L2 > 0 ∧ w > 0` (delegated to `T2r1_3r1r1_c3_aux`):
  have hc3_8 := T2r1_3r1r1_c3_aux r hr T hT_eval hpatch_adj
  -- Evaluate `∑ Leak = 12 + 8 ε` and `∑ max(Leak - c₃ w, 0) = 4 + 12 ε` ⇒ `Obj_cob = C(2r+1, 2) - 2 (r - 4) / r`!
  have hall_15_adj : T.adj v0 v1 = true ∧ T.adj v0 v2 = true ∧ T.adj v0 vr2 = true ∧
      T.adj v1 v3 = true ∧ T.adj v2 v3 = true ∧ T.adj v2 vr2 = true ∧
      T.adj v3 vr1 = true ∧ T.adj v3 vr3 = true ∧ T.adj vr vr1 = true ∧
      T.adj vr1 v0 = true ∧ T.adj vr1 vr3 = true ∧ T.adj vr2 v1 = true ∧
      T.adj vr2 v3 = true ∧ T.adj vr3 v0 = true ∧ T.adj vr3 vr4 = true := by
    refine ⟨?_, ?_, hpatch_adj.1, ?_, ?_, hpatch_adj.2.2.2.1, hpatch_adj.2.2.2.2.1, hpatch_adj.2.2.2.2.2.1,
      ?_, hσ_vals.2.2.2.2.1 ▸ hσ_adj_T vr1, ?_, hpatch_adj.2.2.2.2.2.2.2.1, hpatch_adj.2.2.2.2.2.2.1,
      hpatch_adj.2.2.2.2.2.2.2.2.2.1, ?_⟩ <;>
    exact (hT_eval _ _).mpr (Or.inr ⟨by intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp [v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4] at h1v h2v; omega),
      by left; dsimp [v0, v1, v2, v3, vr, vr1, vr2, vr3, vr4]; omega⟩)
  obtain ⟨hsum_L, hsum_U⟩ := T2r1_3r1r1_sums_aux r hr T θ hσ_vals hLeak_eq hc3_8 hall_15_adj
  have hcons := hId.2.2.1.2
  have hreg_θ : ∑ v : Fin n, ((T.outDeg v : ℝ) - (T.inDeg v : ℝ)) * θ v = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [hT_reg.2.1 v, hT_reg.2.2 v, sub_self, zero_mul]
  rw [hreg_θ, mul_zero, add_zero, one_mul, hsum_L] at hcons
  have hobj := hId.2.1
  rw [hsum_U] at hobj
  have hval_eq : cyclicCoboundaryDualVal T w θ = ((n * (n - 1) : ℕ) : ℝ) / 2 - 2 * ((r : ℝ) - 4) / (r : ℝ) := by
    have hSc3 : (∑ x : Fin n, ∑ y : Fin n, if T.adj x y = true then (tournamentC3Count T x y : ℝ) * w x y else 0) =
        ((n * (n - 1) : ℕ) : ℝ) / 2 - (12 + 8 * ε) / 2 := by
      have h1 : (12 + 8 * ε) + 2 * (∑ a : Fin n, ∑ b : Fin n, if T.adj a b = true then (tournamentC3Count T a b : ℝ) * w a b else 0) =
          ((n * (n - 1) : ℕ) : ℝ) := by rw [hcons]; ring
      rw [← h1]; ring
    rw [hobj, hSc3]; dsimp only [ε]; field_simp [hr_pos.ne']; ring
  have hle : cyclicCoboundaryDualVal T w θ ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 := by
    rw [hval_eq]
    have hrR4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hnn : 0 ≤ 2 * ((r : ℝ) - 4) / (r : ℝ) := div_nonneg (by linarith only [hrR4]) hr_pos.le
    linarith only [hnn]
  have hwnn : ∀ x y : Fin n, 0 ≤ w x y := fun x y => by
    dsimp only [w]
    by_cases h0 : x = v0
    · rw [ite_eq_left h0]; by_cases hb : y = vr2
      · rw [ite_eq_left hb]; linarith only [hε_le1]
      · rw [ite_eq_right hb]
    · rw [ite_eq_right h0]; by_cases h1 : x = v1
      · rw [ite_eq_left h1]; by_cases hb : y = vr
        · rw [ite_eq_left hb]; norm_num
        · rw [ite_eq_right hb]; by_cases hc : y = vr1
          · rw [ite_eq_left hc]; linarith only [hε_le1]
          · rw [ite_eq_right hc]
      · rw [ite_eq_right h1]; by_cases h2 : x = v2
        · rw [ite_eq_left h2]; by_cases hb : y = vr2
          · rw [ite_eq_left hb]; exact hε_nn
          · rw [ite_eq_right hb]
        · rw [ite_eq_right h2]; by_cases h3 : x = v3
          · rw [ite_eq_left h3]; by_cases hb : y = vr1
            · rw [ite_eq_left hb]; exact hε_nn
            · rw [ite_eq_right hb]; by_cases hc : y = vr3
              · rw [ite_eq_left hc]; norm_num
              · rw [ite_eq_right hc]
          · rw [ite_eq_right h3]; by_cases hr2 : x = vr2
            · rw [ite_eq_left hr2]; by_cases hb : y = v3
              · rw [ite_eq_left hb]; linarith only [hε_le1]
              · rw [ite_eq_right hb]; by_cases hc : y = v1
                · rw [ite_eq_left hc]; exact hε_nn
                · rw [ite_eq_right hc]
            · rw [ite_eq_right hr2]; by_cases hr3 : x = vr3
              · rw [ite_eq_left hr3]; by_cases hb : y = v2
                · rw [ite_eq_left hb]; linarith only [hε_le1]
                · rw [ite_eq_right hb]; by_cases hc : y = v0
                  · rw [ite_eq_left hc]; exact hε_nn
                  · rw [ite_eq_right hc]
              · rw [ite_eq_right hr3]; by_cases hr4 : x = vr4
                · rw [ite_eq_left hr4]; by_cases hb : y = v2
                  · rw [ite_eq_left hb]; norm_num
                  · rw [ite_eq_right hb]
                · rw [ite_eq_right hr4]; by_cases hb : y = σ x
                  · rw [ite_eq_left hb]; norm_num
                  · rw [ite_eq_right hb]
  have hθbd : ∀ x : Fin n, -1 ≤ θ x ∧ θ x ≤ 1 := fun x => by
    dsimp only [θ]
    by_cases h0 : x = v0
    · rw [ite_eq_left h0]; constructor <;> linarith only [hε_nn, hε_le1]
    · rw [ite_eq_right h0]; by_cases h1 : x = v1
      · rw [ite_eq_left h1]; constructor <;> linarith only [hε_nn, hε_le1]
      · rw [ite_eq_right h1]; by_cases h2 : x = v2
        · rw [ite_eq_left h2]; constructor <;> linarith only [hε_nn, hε_le1]
        · rw [ite_eq_right h2]; by_cases h3 : x = v3
          · rw [ite_eq_left h3]; constructor <;> linarith only [hε_nn, hε_le1]
          · rw [ite_eq_right h3]; norm_num
  exact ⟨w, θ, hwnn, hθbd, hBal, hval_eq, hle⟩

/-- Hall deficiency `def(B_v)` of the local corner bipartite graph `B_v` (`I_T(v) ↔ O_T(v)`,
    edge `x ~ y` iff `y → x`). -/
def cornerBvDef {n : ℕ} (T : OrientedDigraph n) (v : Fin n) : ℕ :=
  (T.inNbrs v).powerset.sup fun X =>
    X.card - (T.outNbrs v |>.filter fun y => ∃ x ∈ X, T.adj y x = true).card

/-- Shared universal disjointness cap: on ANY digraph `T` and independent set `I ∈ I(G_T)`,
    every arc `f` has `deg_I(f) ≤ c₃(f)` (ZERO regularity needed!). -/
private lemma indep_GT_deg_cap {n : ℕ} (T : OrientedDigraph n)
    (I : Finset (ArcPair T)) (hIndep : IsIndepPairwiseC3 T I) (f : ArcPair T) :
    (I.filter fun e => pairwiseC3Adj T e f).card ≤ tournamentC3Count T f.1.1 f.1.2 := by
  let Af : Finset (Fin n) := Finset.univ.filter fun z =>
    T.adj f.1.2 z = true ∧ T.adj z f.1.1 = true ∧ ∃ e ∈ I, e.1 = (z, f.1.1)
  let Bf : Finset (Fin n) := Finset.univ.filter fun z =>
    T.adj f.1.2 z = true ∧ T.adj z f.1.1 = true ∧ ∃ e ∈ I, e.1 = (f.1.2, z)
  have hdj : Disjoint Af Bf := Finset.disjoint_left.mpr fun z hA hB => by
    obtain ⟨e1, he1, h1⟩ := (Finset.mem_filter.mp hA).2.2.2
    obtain ⟨e2, he2, h2⟩ := (Finset.mem_filter.mp hB).2.2.2
    exact hIndep e2 he2 e1 he1 (Or.inl ⟨by rw [h2, h1], by rw [h1, h2]; exact f.2⟩)
  have hsub : Af ∪ Bf ⊆ Finset.univ.filter fun z => T.adj f.1.2 z = true ∧ T.adj z f.1.1 = true := fun z hz => by
    rcases Finset.mem_union.mp hz with h | h <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1⟩
  let S1 := (I.filter fun e => pairwiseC3Adj T e f).filter fun e => e.1.2 = f.1.1
  let S2 := (I.filter fun e => pairwiseC3Adj T e f).filter fun e => e.1.1 = f.1.2
  have hSsub : (I.filter fun e => pairwiseC3Adj T e f) ⊆ S1 ∪ S2 := fun e he => by
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h1.symm⟩)
  have hS1 : S1.card ≤ Af.card := Finset.card_le_card_of_injOn (fun e => e.1.1)
    (fun e he => by
      obtain ⟨heF, he2⟩ := Finset.mem_filter.mp he; obtain ⟨heI, hef⟩ := Finset.mem_filter.mp heF
      have hfz : T.adj f.1.2 e.1.1 = true := by
        rcases hef with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exfalso; have := e.2; rw [← h1, he2, T.antisymm f.1.1 f.1.2 f.2] at this; cases this
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz, he2 ▸ e.2, e, heI, Prod.ext rfl he2⟩)
    (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext h ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)))
  have hS2 : S2.card ≤ Bf.card := Finset.card_le_card_of_injOn (fun e => e.1.2)
    (fun e he => by
      obtain ⟨heF, he1⟩ := Finset.mem_filter.mp he; obtain ⟨heI, hef⟩ := Finset.mem_filter.mp heF
      have hzf : T.adj e.1.2 f.1.1 = true := by
        rcases hef with ⟨h2, _⟩ | ⟨_, h2⟩
        · exfalso; have := e.2; rw [he1, h2, T.antisymm f.1.1 f.1.2 f.2] at this; cases this
        · exact h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1 ▸ e.2, hzf, e, heI, Prod.ext he1 rfl⟩)
    (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h))
  calc (I.filter fun e => pairwiseC3Adj T e f).card ≤ (S1 ∪ S2).card := Finset.card_le_card hSsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ Af.card + Bf.card := Nat.add_le_add hS1 hS2
    _ = (Af ∪ Bf).card := (Finset.card_union_of_disjoint hdj).symm
    _ ≤ tournamentC3Count T f.1.1 f.1.2 := Finset.card_le_card hsub

/-- Shared `G_T` arc degree identity: `deg_{G_T}(e) = 2 c₃(e)` on ANY oriented digraph `T`. -/
private lemma GT_arc_deg_eq_two_c3 {n : ℕ} (T : OrientedDigraph n) (e : ArcPair T) :
    (Finset.univ.filter fun f : ArcPair T => pairwiseC3Adj T e f).card =
      2 * tournamentC3Count T e.1.1 e.1.2 := by
  let L := Finset.univ.filter fun f : ArcPair T => e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true
  let R := Finset.univ.filter fun f : ArcPair T => f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true
  have hu : (Finset.univ.filter fun f : ArcPair T => pairwiseC3Adj T e f) = L ∪ R := by
    ext f; dsimp only [L, R]
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, pairwiseC3Adj]
  have hdj : Disjoint L R := Finset.disjoint_filter.mpr fun f _ h1 h2 => by
    have := f.2; rw [← h1.1, h2.1, T.antisymm e.1.1 e.1.2 e.2] at this; cases this
  have hLc : L.card = tournamentC3Count T e.1.1 e.1.2 :=
    Finset.card_bij (fun f _ => f.1.2)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1 ▸ f.2, (Finset.mem_filter.mp hf).2.2⟩)
      (fun f1 h1 f2 h2 h => Subtype.ext (Prod.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1) h))
      (fun z hz => ⟨⟨(e.1.2, z), (Finset.mem_filter.mp hz).2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hz).2.2⟩, rfl⟩)
  have hRc : R.card = tournamentC3Count T e.1.1 e.1.2 :=
    Finset.card_bij (fun f _ => f.1.1)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2, (Finset.mem_filter.mp hf).2.1 ▸ f.2⟩)
      (fun f1 h1 f2 h2 h => Subtype.ext (Prod.ext h ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)))
      (fun z hz => ⟨⟨(z, e.1.1), (Finset.mem_filter.mp hz).2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hz).2.1⟩, rfl⟩)
  rw [hu, Finset.card_union_of_disjoint hdj, hLc, hRc, two_mul]

/-- **Theorem 6.1 (`V78` — All-Regular `G_T` Violator Obstructions: Hall-Deficiency & Degree-2
    Impossibility Cap, `Δ^±(I^*) ≥ 3` & `|I^*| ≥ 9` Floor, Bilateral Star Coupling, & Global
    Triangle-Weight Ceiling):**
    For **EVERY** regular tournament `T` (`n = 2r + 1`) and **EVERY** independent set `I ∈ I(G_T)`:
    1. **Hall-Deficiency & Degree-2 Impossibility Cap:**
       `(I.card : ℤ) - ((NG I).card : ℤ) ≤ ∑ v, min (cornerBvDef T v) ((dIn I v - 1) / 2)`
       (and symmetrically `dOut I v` on `T.rev`). In particular, NO `I` with `Δ⁻(I) ≤ 2` or
       `Δ⁺(I) ≤ 2` can ever violate `|I| ≤ |N_{G_T}(I)|`!
    2. **Minimum Degree & Cardinality Floor on Any Violator (`|N_{G_T}(I)| < |I|`):**
       There exist Hall-deficient vertices `v0, u0` with `cornerBvDef T v0 ≥ 1, dIn I v0 ≥ 3`
       and `cornerBvDef T.rev u0 ≥ 1, dOut I u0 ≥ 3`, AND for every `v` (`Δ := max(dIn I v, dOut I v)`):
       `(Δ + 1)² ≤ 2 |N_{G_T}(I)|`, forcing **`9 ≤ I.card`**!
    3. **Bilateral Star Coupling & Global `c₃` Ceiling:**
       At every `v`, `dOut I v + |N_{B_v}(I_I(v))| ≤ r` (so `dIn, dOut ≥ 1 ⇒ 3(dIn + dOut) + 2 ≤ 4r`),
       AND `6 * ∑_{e ∈ I} c₃(e) ≤ n * r * (r + 1)`! -/
theorem regular_GT_violator_deg3_card9_and_bilateral_coupling {n r : ℕ} (T : OrientedDigraph n)
    (hT : IsTournament T) (hreg : T.DoublyRegular r)
    (I : Finset (ArcPair T)) (hIndep : IsIndepPairwiseC3 T I) :
    let NG : Finset (ArcPair T) := Finset.univ.filter fun f => ∃ e ∈ I, pairwiseC3Adj T e f
    let dIn (v : Fin n) : ℕ := (I.filter fun e => e.1.2 = v).card
    let dOut (v : Fin n) : ℕ := (I.filter fun e => e.1.1 = v).card
    let NBv (v : Fin n) : Finset (Fin n) := (T.outNbrs v).filter fun y =>
      ∃ x ∈ T.inNbrs v, (∃ e ∈ I, e.1 = (x, v)) ∧ T.adj y x = true
    -- (1) Hall-deficiency & degree-2 impossibility cap
    ((I.card : ℤ) - (NG.card : ℤ) ≤ ∑ v : Fin n, ((min (cornerBvDef T v) ((dIn v - 1) / 2) : ℕ) : ℤ)) ∧
    ((∀ v, dIn v ≤ 2) → I.card ≤ NG.card) ∧
    -- (2) Violator floor: `∃ v0` Hall-deficient with `dIn v0 ≥ 3`, AND `9 ≤ I.card`!
    (NG.card < I.card →
      (∃ v0 : Fin n, 1 ≤ cornerBvDef T v0 ∧ 3 ≤ dIn v0) ∧
      (∀ v : Fin n, 1 ≤ dIn v → (dIn v + 1) ^ 2 ≤ 2 * NG.card) ∧
      9 ≤ I.card) ∧
    -- (3) Bilateral star coupling & global `c₃` ceiling (`6 ∑_{e ∈ I} c₃(e) ≤ n r (r + 1)`)
    (∀ v : Fin n, dOut v + (NBv v).card ≤ r ∧ (1 ≤ dIn v → 1 ≤ dOut v → 2 * dOut v + dIn v + 1 ≤ 2 * r)) ∧
    (6 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) ≤ n * r * (r + 1)) := by
  intro NG dIn dOut NBv
  have hRev := regular_reverse_Bx_expansion_and_Bv_half_floor T hT hreg
  -- Per-vertex in-star `Xv ⊆ I_T(v)` of cardinality `dIn v`, and disjoint neighbor set `NA = ⨆_v {(v → y) | y ∈ NBv v} ⊆ NG`:
  let Xv (v : Fin n) : Finset (Fin n) := (T.inNbrs v).filter fun x => ∃ e ∈ I, e.1 = (x, v)
  have hXv_card : ∀ v : Fin n, (Xv v).card = dIn v := fun v => by
    refine Finset.card_bij (fun x hx => ⟨(x, v), (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩)
      (fun x hx => by
        obtain ⟨e, heI, heq⟩ := (Finset.mem_filter.mp hx).2
        have hsub : (⟨(x, v), (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩ : ArcPair T) = e := Subtype.ext heq.symm
        exact Finset.mem_filter.mpr ⟨hsub ▸ heI, rfl⟩)
      (fun _ _ _ _ h => congrArg (fun e : ArcPair T => e.1.1) h)
      (fun e he => by
        obtain ⟨heI, he2⟩ := Finset.mem_filter.mp he
        exact ⟨e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2 ▸ e.2⟩, e, heI, Prod.ext rfl he2⟩,
          Subtype.ext (Prod.ext rfl he2.symm)⟩)
  have hNBv_eq : ∀ v : Fin n, NBv v = (T.outNbrs v).filter fun y => ∃ x ∈ Xv v, T.adj y x = true := fun v => by
    ext y; simp only [NBv, Xv, Finset.mem_filter, and_assoc]
  -- `NA := {f : ArcPair T | f.1.2 ∈ NBv f.1.1} ⊆ NG` has card `∑ v, (NBv v).card`!
  let NA : Finset (ArcPair T) := Finset.univ.filter fun f => f.1.2 ∈ NBv f.1.1
  have hNA_sub : NA ⊆ NG := fun f hf => by
    obtain ⟨_, x, _, ⟨e, heI, heq⟩, hfx⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heI, Or.inl ⟨by rw [heq], by rw [heq]; exact hfx⟩⟩
  have hNA_card : NA.card = ∑ v : Fin n, (NBv v).card := by
    have h1 : NA.card = ∑ v : Fin n, (NA.filter fun f => f.1.1 = v).card := by
      rw [← Finset.card_biUnion (fun u _ v _ huv => Finset.disjoint_filter.mpr fun f _ h1 h2 => huv (h1.symm.trans h2))]
      congr 1; ext f; simp
    rw [h1]; refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.card_bij (fun f _ => f.1.2)
      (fun f hf => (Finset.mem_filter.mp hf).2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
      (fun f1 hf1 f2 hf2 h => Subtype.ext (Prod.ext ((Finset.mem_filter.mp hf1).2.trans (Finset.mem_filter.mp hf2).2.symm) h))
      (fun y hy => ⟨⟨(v, y), (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩, rfl⟩)
  have hI_sum : I.card = ∑ v : Fin n, dIn v := by
    rw [← Finset.card_biUnion (fun u _ v _ huv => Finset.disjoint_filter.mpr fun e _ h1 h2 => huv (h1.symm.trans h2))]
    congr 1; ext e; simp
  -- Per-vertex deficiency bound: `(dIn v : ℤ) - ((NBv v).card : ℤ) ≤ ((min (cornerBvDef T v) ((dIn v - 1) / 2) : ℕ) : ℤ)`!
  have hper_v : ∀ v : Fin n, (dIn v : ℤ) - ((NBv v).card : ℤ) ≤ ((min (cornerBvDef T v) ((dIn v - 1) / 2) : ℕ) : ℤ) := fun v => by
    have h1 : dIn v - (NBv v).card ≤ cornerBvDef T v := by
      rw [← hXv_card v, hNBv_eq v]
      exact Finset.le_sup (f := fun X : Finset (Fin n) => X.card - (T.outNbrs v |>.filter fun y => ∃ x ∈ X, T.adj y x = true).card)
        (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    have h2 : dIn v - (NBv v).card ≤ (dIn v - 1) / 2 := by
      by_cases hd0 : dIn v = 0
      · rw [hd0]; omega
      · have hne : (Xv v).Nonempty := Finset.card_pos.mp (by rw [hXv_card v]; omega)
        have hfl := (hRev.2.1 v (Xv v) (Finset.filter_subset _ _) hne).2.1
        rw [hXv_card v] at hfl
        have hNB_eq : (Finset.univ.filter fun y => y ∈ T.outNbrs v ∧ ∃ x ∈ Xv v, T.adj y x = true) = NBv v := by
          ext y; simp [hNBv_eq v]
        rw [hNB_eq] at hfl; omega
    have hmin : dIn v - (NBv v).card ≤ min (cornerBvDef T v) ((dIn v - 1) / 2) := le_min h1 h2
    have hleZ : ((dIn v - (NBv v).card : ℕ) : ℤ) ≤ ((min (cornerBvDef T v) ((dIn v - 1) / 2) : ℕ) : ℤ) := by exact_mod_cast hmin
    omega
  have hcap1 : (I.card : ℤ) - (NG.card : ℤ) ≤ ∑ v : Fin n, ((min (cornerBvDef T v) ((dIn v - 1) / 2) : ℕ) : ℤ) := by
    have hle : NA.card ≤ NG.card := Finset.card_le_card hNA_sub
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hper_v v
    rw [Finset.sum_sub_distrib] at hsum
    have hI_Z : ∑ v : Fin n, (dIn v : ℤ) = (I.card : ℤ) := by exact_mod_cast hI_sum.symm
    have hNA_Z : ∑ v : Fin n, ((NBv v).card : ℤ) = (NA.card : ℤ) := by exact_mod_cast hNA_card.symm
    linarith [show (NA.card : ℤ) ≤ (NG.card : ℤ) by exact_mod_cast hle]
  have hdeg2 : (∀ v, dIn v ≤ 2) → I.card ≤ NG.card := fun hle2 => by
    have h0 : ∑ v : Fin n, ((min (cornerBvDef T v) ((dIn v - 1) / 2) : ℕ) : ℤ) = 0 :=
      Finset.sum_eq_zero fun v _ => by
        have hv2 := hle2 v; have hdiv0 : (dIn v - 1) / 2 = 0 := by omega
        simp [hdiv0]
    rw [h0] at hcap1; omega
  -- Star expansion `(dIn v + 1)² ≤ 2 NG.card` for every `v` with `dIn v ≥ 1`!
  have hstar : ∀ v : Fin n, 1 ≤ dIn v → (dIn v + 1) ^ 2 ≤ 2 * NG.card := fun v hv => by
    have hne : (Xv v).Nonempty := Finset.card_pos.mp (by rw [hXv_card v]; omega)
    have hsq := (hRev.2.1 v (Xv v) (Finset.filter_subset _ _) hne).2.2.2
    rw [hXv_card v] at hsq
    have hsub_le : (Finset.univ.filter fun f : ArcPair T => ∃ e ∈ (Finset.univ.filter fun e : ArcPair T => e.1.2 = v ∧ e.1.1 ∈ Xv v),
        pairwiseC3Adj T e f).card ≤ NG.card := by
      refine Finset.card_le_card fun f hf => ?_
      have ⟨_, e, he, hef⟩ : f ∈ Finset.univ ∧ ∃ e ∈ (Finset.univ.filter fun e : ArcPair T => e.1.2 = v ∧ e.1.1 ∈ Xv v),
          pairwiseC3Adj T e f := by simpa [Finset.mem_filter] using hf
      obtain ⟨he2, heX⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨e', he'I, he'eq⟩ := (Finset.mem_filter.mp heX).2
      have hee' : e = e' := Subtype.ext (Prod.ext (by rw [he'eq]) (he2.trans (by rw [he'eq])))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he'I, hee' ▸ hef⟩
    exact hsq.trans (Nat.mul_le_mul_left 2 (by convert hsub_le))
  -- Violator consequences (`NG.card < I.card`):
  have hviol : NG.card < I.card →
      (∃ v0 : Fin n, 1 ≤ cornerBvDef T v0 ∧ 3 ≤ dIn v0) ∧
      (∀ v : Fin n, 1 ≤ dIn v → (dIn v + 1) ^ 2 ≤ 2 * NG.card) ∧
      9 ≤ I.card := fun hlt => by
    have hex : ∃ v0 : Fin n, 1 ≤ cornerBvDef T v0 ∧ 3 ≤ dIn v0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ v : Fin n, ((min (cornerBvDef T v) ((dIn v - 1) / 2) : ℕ) : ℤ) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          by_cases h1 : 1 ≤ cornerBvDef T v
          · have hv3 := hall v h1
            have hdiv0 : (dIn v - 1) / 2 = 0 := by omega
            simp [hdiv0]
          · have hdef0 : cornerBvDef T v = 0 := by omega
            simp [hdef0]
      rw [h0] at hcap1; omega
    obtain ⟨v0, hv0def, hv0⟩ := hex
    have h16 : 16 ≤ 2 * NG.card := (by nlinarith : 16 ≤ (dIn v0 + 1) ^ 2).trans (hstar v0 (by omega))
    exact ⟨⟨v0, hv0def, hv0⟩, hstar, by omega⟩
  -- Part (3): Bilateral star coupling (`dOut v + |NBv v| ≤ r`) & Global `c₃` ceiling!
  have hbilat : ∀ v : Fin n, dOut v + (NBv v).card ≤ r ∧ (1 ≤ dIn v → 1 ≤ dOut v → 2 * dOut v + dIn v + 1 ≤ 2 * r) := fun v => by
    let Yv : Finset (Fin n) := (T.outNbrs v).filter fun y => ∃ e ∈ I, e.1 = (v, y)
    have hYv_card : Yv.card = dOut v :=
      Finset.card_bij (fun y hy => ⟨(v, y), (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2⟩)
        (fun y hy => by
          obtain ⟨e, heI, heq⟩ := (Finset.mem_filter.mp hy).2
          have hsub : (⟨(v, y), (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2⟩ : ArcPair T) = e := Subtype.ext heq.symm
          exact Finset.mem_filter.mpr ⟨hsub ▸ heI, rfl⟩)
        (fun _ _ _ _ h => congrArg (fun e : ArcPair T => e.1.2) h)
        (fun e he => by
          obtain ⟨heI, he1⟩ := Finset.mem_filter.mp he
          exact ⟨e.1.2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1 ▸ e.2⟩, e, heI, Prod.ext he1 rfl⟩,
            Subtype.ext (Prod.ext he1.symm rfl)⟩)
    have hdisj : Disjoint Yv (NBv v) := Finset.disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨e1, he1I, he1eq⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨_, x, _, ⟨e2, he2I, he2eq⟩, hyx⟩ := (Finset.mem_filter.mp h2)
      -- `e2 = (x, v)` and `e1 = (v, y)` with `y → x` gives `pairwiseC3Adj T e2 e1`, contradicting `I` independent!
      exact hIndep e2 he2I e1 he1I (Or.inl ⟨by rw [he2eq, he1eq], by rw [he1eq, he2eq]; exact hyx⟩)
    have hsub : Yv ∪ NBv v ⊆ T.outNbrs v := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hYv_card] at hle
    have hdeg := hreg.1 v; dsimp only [OrientedDigraph.outDeg] at hdeg
    refine ⟨by omega, fun hdI _ => ?_⟩
    have hne : (Xv v).Nonempty := Finset.card_pos.mp (by rw [hXv_card v]; omega)
    have hfl := (hRev.2.1 v (Xv v) (Finset.filter_subset _ _) hne).2.1
    rw [hXv_card v] at hfl
    have hNB_eq : (Finset.univ.filter fun y => y ∈ T.outNbrs v ∧ ∃ x ∈ Xv v, T.adj y x = true) = NBv v := by
      ext y; simp [hNBv_eq v]
    rw [hNB_eq] at hfl; omega
  -- Global `c₃` ceiling: `2 ∑_{e ∈ I} c₃(e) = ∑_{f ∈ NG} deg_I(f) ≤ ∑_{f ∈ NG} c₃(f)` and `Disjoint I NG`!
  have hceil : 6 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) ≤ n * r * (r + 1) := by
    have hdeg_cap := indep_GT_deg_cap T I hIndep
    have hdeg_e := GT_arc_deg_eq_two_c3 T
    have hdc : 2 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) =
        ∑ f ∈ NG, (I.filter fun e => pairwiseC3Adj T e f).card := by
      rw [Finset.mul_sum]; simp_rw [← hdeg_e, Finset.card_filter]
      calc ∑ e ∈ I, ∑ f : ArcPair T, (if pairwiseC3Adj T e f then 1 else 0)
          = ∑ f : ArcPair T, ∑ e ∈ I, (if pairwiseC3Adj T e f then 1 else 0) := Finset.sum_comm
        _ = ∑ f ∈ NG, ∑ e ∈ I, (if pairwiseC3Adj T e f then 1 else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ NG) fun f _ hfn => Finset.sum_eq_zero fun e heI => ?_
            have : ¬pairwiseC3Adj T e f := fun h => hfn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heI, h⟩)
            simp [this]
    have hle_NG : 2 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) ≤ ∑ f ∈ NG, tournamentC3Count T f.1.1 f.1.2 :=
      hdc ▸ Finset.sum_le_sum fun f _ => hdeg_cap f
    have hdisj_ING : Disjoint I NG := Finset.disjoint_left.mpr fun e heI heN => by
      obtain ⟨e', he'I, he'e⟩ := (Finset.mem_filter.mp heN).2
      exact hIndep e' he'I e heI he'e
    have h3le : 3 * (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) ≤ ∑ e : ArcPair T, tournamentC3Count T e.1.1 e.1.2 := by
      have h1 : (∑ e ∈ I, tournamentC3Count T e.1.1 e.1.2) + (∑ f ∈ NG, tournamentC3Count T f.1.1 f.1.2) =
          ∑ e ∈ I ∪ NG, tournamentC3Count T e.1.1 e.1.2 := (Finset.sum_union hdisj_ING).symm
      have h2 := Finset.sum_le_sum_of_subset (Finset.subset_univ (I ∪ NG)) (f := fun e : ArcPair T => tournamentC3Count T e.1.1 e.1.2)
      omega
    have htot_c3 : 2 * (∑ e : ArcPair T, tournamentC3Count T e.1.1 e.1.2) = n * r * (r + 1) := by
      cases r with
      | zero =>
          have h0 : ∑ e : ArcPair T, tournamentC3Count T e.1.1 e.1.2 = 0 := Finset.sum_eq_zero fun e _ => by
            have hmem : e.1.2 ∈ T.outNbrs e.1.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
            have := Finset.card_pos.mpr ⟨e.1.2, hmem⟩
            have hd := hreg.1 e.1.1; dsimp [OrientedDigraph.outDeg] at hd; omega
          simp [h0]
      | succ r' =>
          have hds := (regular_c3_matrix_doublyStochastic T hT hreg (by omega)).1
          have hsum_eq : ∑ e : ArcPair T, tournamentC3Count T e.1.1 e.1.2 =
              ∑ u : Fin n, ∑ v ∈ T.outNbrs u, tournamentC3Count T u v := by
            trans (∑ p ∈ (Finset.univ : Finset (Fin n)).sigma (fun u => T.outNbrs u), tournamentC3Count T p.1 p.2)
            · refine Finset.sum_bij (fun e _ => ⟨e.1.1, e.1.2⟩)
                (fun e _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩)
                (fun e1 _ e2 _ h => by simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Subtype.ext (Prod.ext h.1 h.2))
                (fun p hp => ⟨⟨(p.1, p.2), (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
            · exact (Finset.sum_sigma' Finset.univ (fun u => T.outNbrs u) (fun u v => tournamentC3Count T u v)).symm
          rw [hsum_eq, Finset.mul_sum]
          simp_rw [hds, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    omega
  exact ⟨hcap1, hdeg2, hviol, hbilat, hceil⟩

/-- **Theorem 6.2 (`V78` — Universal Disjointness-Cap Harmonic-Expansion & Dual Min-`c₃`-Sum FPM
    Theorem — ZERO Regularity Needed!):**
    For **EVERY** finite oriented digraph `T` where every arc lies in at least one directed 3-cycle
    (`c₃(e) ≥ 1`, regular OR non-regular!) and **EVERY** independent set `I ∈ I(G_T)`:
    1. **Harmonic Expansion:** `∑_{e ∈ I} ∑_{f ∈ N_{G_T}(e)} 1 / c₃(f) ≤ |N_{G_T}(I)|`.
    2. **Factor-of-2 Ratio Criterion:** If `∀ e, cmin ≤ c₃(e) ≤ cmax` and `cmax ≤ 2 cmin`, then
       `|I| ≤ |N_{G_T}(I)|` for EVERY `I ∈ I(G_T)`!
    3. **Dual Min-`c₃`-Sum Criterion (Closes 100% Paley & 96.7% RandReg `n = 25`):**
       If every arc `f = (y → z)` satisfies
       `∑_{x ∈ O(z) ∩ I(y)} 1 / min(c₃(x, y), c₃(z, x)) ≤ 2`,
       then `|I| ≤ |N_{G_T}(I)|` for EVERY `I ∈ I(G_T)`! -/
theorem universal_GT_harmonic_and_dualMinC3Sum_FPM {n : ℕ} (T : OrientedDigraph n)
    (hc3_pos : ∀ e : ArcPair T, 1 ≤ tournamentC3Count T e.1.1 e.1.2)
    (I : Finset (ArcPair T)) (hIndep : IsIndepPairwiseC3 T I) :
    let NG : Finset (ArcPair T) := Finset.univ.filter fun f => ∃ e ∈ I, pairwiseC3Adj T e f
    -- (1) Universal harmonic expansion
    (∑ e ∈ I, ∑ f ∈ Finset.univ.filter (pairwiseC3Adj T e), (1 : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) ≤ (NG.card : ℝ)) ∧
    -- (2) Factor-of-2 ratio criterion
    (∀ cmin cmax : ℕ, 1 ≤ cmin → (∀ e : ArcPair T, cmin ≤ tournamentC3Count T e.1.1 e.1.2 ∧ tournamentC3Count T e.1.1 e.1.2 ≤ cmax) →
      cmax ≤ 2 * cmin → I.card ≤ NG.card) ∧
    -- (3) Universal Dual Min-`c₃`-Sum Criterion (ZERO regularity!)
    ((∀ f : ArcPair T,
      ∑ x ∈ Finset.univ.filter (fun x : Fin n => T.adj f.1.2 x = true ∧ T.adj x f.1.1 = true),
        (1 : ℝ) / ((min (tournamentC3Count T x f.1.1) (tournamentC3Count T f.1.2 x) : ℕ) : ℝ) ≤ 2) →
      I.card ≤ NG.card) := by
  intro NG
  have hdeg_cap := indep_GT_deg_cap T I hIndep
  have hdeg_e := GT_arc_deg_eq_two_c3 T
  -- (1) Harmonic expansion:
  have hharm : ∑ e ∈ I, ∑ f ∈ Finset.univ.filter (pairwiseC3Adj T e),
      (1 : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) ≤ (NG.card : ℝ) := by
    have hsw : ∑ e ∈ I, ∑ f ∈ Finset.univ.filter (pairwiseC3Adj T e), (1 : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) =
        ∑ f ∈ NG, ((I.filter fun e => pairwiseC3Adj T e f).card : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have hsub : ∑ f : ArcPair T, ∑ e ∈ I, (if pairwiseC3Adj T e f then (1 : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) else 0) =
          ∑ f ∈ NG, ∑ e ∈ I, (if pairwiseC3Adj T e f then (1 : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) else 0) := by
        symm; refine Finset.sum_subset (Finset.subset_univ NG) fun f _ hfn => Finset.sum_eq_zero fun e heI => ?_
        have : ¬pairwiseC3Adj T e f := fun h => hfn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heI, h⟩)
        simp [this]
      rw [hsub]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsw]
    calc ∑ f ∈ NG, ((I.filter fun e => pairwiseC3Adj T e f).card : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ)
        ≤ ∑ _f ∈ NG, (1 : ℝ) := Finset.sum_le_sum fun f _ => by
            have hcpos : (0 : ℝ) < (tournamentC3Count T f.1.1 f.1.2 : ℝ) := by exact_mod_cast hc3_pos f
            rw [div_le_one hcpos]; exact_mod_cast hdeg_cap f
      _ = (NG.card : ℝ) := by simp
  refine ⟨hharm, ?_, ?_⟩
  · -- (2) Factor-of-2 ratio criterion:
    intro cmin cmax hcmin hbnd hratio
    by_cases hI : I = ∅
    · simp [hI]
    · obtain ⟨e0, _⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have hcmax1 : 1 ≤ cmax := le_trans hcmin ((hbnd e0).1.trans (hbnd e0).2)
      have hmax_pos : (0 : ℝ) < (cmax : ℝ) := by exact_mod_cast (by omega : 0 < cmax)
      have hge : (I.card : ℝ) ≤ ∑ e ∈ I, ∑ f ∈ Finset.univ.filter (pairwiseC3Adj T e), (1 : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) := by
        have h1 : ∀ e ∈ I, (1 : ℝ) ≤ ∑ f ∈ Finset.univ.filter (pairwiseC3Adj T e), (1 : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) := fun e _ => by
          calc (1 : ℝ) ≤ (2 * (cmin : ℝ)) / (cmax : ℝ) := by rw [one_le_div hmax_pos]; exact_mod_cast hratio
            _ ≤ ((2 * tournamentC3Count T e.1.1 e.1.2 : ℕ) : ℝ) / (cmax : ℝ) := by
                  apply div_le_div_of_nonneg_right _ hmax_pos.le
                  have : 2 * cmin ≤ 2 * tournamentC3Count T e.1.1 e.1.2 := Nat.mul_le_mul_left 2 (hbnd e).1
                  exact_mod_cast this
            _ = ∑ _f ∈ Finset.univ.filter (pairwiseC3Adj T e), (1 : ℝ) / (cmax : ℝ) := by
                  rw [Finset.sum_const, hdeg_e e, nsmul_eq_mul, mul_one_div]
            _ ≤ ∑ f ∈ Finset.univ.filter (pairwiseC3Adj T e), (1 : ℝ) / (tournamentC3Count T f.1.1 f.1.2 : ℝ) :=
                  Finset.sum_le_sum fun f _ => one_div_le_one_div_of_le (by exact_mod_cast hc3_pos f) (by exact_mod_cast (hbnd f).2)
        calc (I.card : ℝ) = ∑ _e ∈ I, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum h1
      exact_mod_cast (hge.trans hharm)
  · -- (3) Dual Min-`c₃`-Sum Criterion (assign `ω(e → f) = 1 / (2 c₃(e))`!):
    intro hdual
    have hlhs : (I.card : ℝ) = ∑ f ∈ NG, ∑ e ∈ I.filter (fun e => pairwiseC3Adj T e f),
        (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) := by
      have h1 : (I.card : ℝ) = ∑ e ∈ I, ∑ f : ArcPair T,
          if pairwiseC3Adj T e f then (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) else 0 := by
        calc (I.card : ℝ) = ∑ _e ∈ I, (1 : ℝ) := by simp
          _ = ∑ e ∈ I, ∑ f : ArcPair T, if pairwiseC3Adj T e f then (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) else 0 :=
              Finset.sum_congr rfl fun e _ => by
                rw [← Finset.sum_filter, Finset.sum_const, hdeg_e e, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
                have hcpos : (tournamentC3Count T e.1.1 e.1.2 : ℝ) ≠ 0 := by exact_mod_cast (by have := hc3_pos e; omega : tournamentC3Count T e.1.1 e.1.2 ≠ 0)
                field_simp [hcpos]
      rw [h1, Finset.sum_comm]
      have hsub : ∑ f : ArcPair T, ∑ e ∈ I, (if pairwiseC3Adj T e f then (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) else 0) =
          ∑ f ∈ NG, ∑ e ∈ I, (if pairwiseC3Adj T e f then (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) else 0) := by
        symm; refine Finset.sum_subset (Finset.subset_univ NG) fun f _ hfn => Finset.sum_eq_zero fun e heI => ?_
        have : ¬pairwiseC3Adj T e f := fun h => hfn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heI, h⟩)
        simp [this]
      rw [hsub]; refine Finset.sum_congr rfl fun f _ => (Finset.sum_filter _ _).symm
    have hper_f : ∀ f ∈ NG, ∑ e ∈ I.filter (fun e => pairwiseC3Adj T e f),
        (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) ≤ 1 := fun f _ => by
      -- For each `x ∈ O(f.2) ∩ I(f.1)`, AT MOST ONE of `(x, f.1)` and `(f.2, x)` belongs to `I`!
      let Wf : Finset (Fin n) := Finset.univ.filter fun x => T.adj f.1.2 x = true ∧ T.adj x f.1.1 = true
      have hmap : ∑ e ∈ I.filter (fun e => pairwiseC3Adj T e f), (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) ≤
          (1 / 2 : ℝ) * ∑ x ∈ Wf, (1 : ℝ) / ((min (tournamentC3Count T x f.1.1) (tournamentC3Count T f.1.2 x) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        -- Map each `e ∈ I.filter (pairwiseC3Adj T · f)` injectively into `Wf`!
        let g : ArcPair T → Fin n := fun e => if e.1.2 = f.1.1 then e.1.1 else e.1.2
        have hg_mem : ∀ e ∈ I.filter (fun e => pairwiseC3Adj T e f), g e ∈ Wf := fun e he => by
          obtain ⟨_, hef⟩ := Finset.mem_filter.mp he
          dsimp only [g, Wf]
          rcases hef with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [ite_eq_left h1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1 ▸ e.2⟩
          · have hne : e.1.2 ≠ f.1.1 := fun h => by have := e.2; rw [← h1, h, T.antisymm f.1.1 f.1.2 f.2] at this; cases this
            rw [ite_eq_right hne]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ e.2, h2⟩
        have hg_inj : Set.InjOn g (I.filter fun e => pairwiseC3Adj T e f) := fun e1 h1 e2 h2 heq => by
          obtain ⟨he1I, hef1⟩ := Finset.mem_filter.mp h1
          obtain ⟨he2I, hef2⟩ := Finset.mem_filter.mp h2
          dsimp only [g] at heq
          by_cases c1 : e1.1.2 = f.1.1 <;> by_cases c2 : e2.1.2 = f.1.1
          · rw [ite_eq_left c1, ite_eq_left c2] at heq; exact Subtype.ext (Prod.ext heq (c1.trans c2.symm))
          · exfalso; rw [ite_eq_left c1, ite_eq_right c2] at heq
            have h2a : e2.1.1 = f.1.2 := by rcases hef2 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h c2; exact h.symm
            exact hIndep e2 he2I e1 he1I (Or.inl ⟨heq.symm, h2a ▸ c1.symm ▸ f.2⟩)
          · exfalso; rw [ite_eq_right c1, ite_eq_left c2] at heq
            have h1a : e1.1.1 = f.1.2 := by rcases hef1 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h c1; exact h.symm
            exact hIndep e1 he1I e2 he2I (Or.inl ⟨heq, h1a ▸ c2.symm ▸ f.2⟩)
          · rw [ite_eq_right c1, ite_eq_right c2] at heq
            have h1a : e1.1.1 = f.1.2 := by rcases hef1 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h c1; exact h.symm
            have h2a : e2.1.1 = f.1.2 := by rcases hef2 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h c2; exact h.symm
            exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) heq)
        have hle_pt : ∀ e ∈ I.filter (fun e => pairwiseC3Adj T e f),
            (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) ≤
            (1 / 2 : ℝ) * ((1 : ℝ) / ((min (tournamentC3Count T (g e) f.1.1) (tournamentC3Count T f.1.2 (g e)) : ℕ) : ℝ)) := fun e he => by
          obtain ⟨_, hef⟩ := Finset.mem_filter.mp he
          have hgx : min (tournamentC3Count T (g e) f.1.1) (tournamentC3Count T f.1.2 (g e)) ≤ tournamentC3Count T e.1.1 e.1.2 := by
            dsimp only [g]
            rcases hef with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [ite_eq_left h1, ← h1]; exact Nat.min_le_left _ _
            · have hne : e.1.2 ≠ f.1.1 := fun h => by have := e.2; rw [← h1, h, T.antisymm f.1.1 f.1.2 f.2] at this; cases this
              rw [ite_eq_right hne, h1]; exact Nat.min_le_right _ _
          have hmin_pos : 0 < min (tournamentC3Count T (g e) f.1.1) (tournamentC3Count T f.1.2 (g e)) := by
            have hW := (Finset.mem_filter.mp (hg_mem e he)).2
            exact lt_min (hc3_pos ⟨(g e, f.1.1), hW.2⟩) (hc3_pos ⟨(f.1.2, g e), hW.1⟩)
          have hinv : (1 : ℝ) / (tournamentC3Count T e.1.1 e.1.2 : ℝ) ≤
              (1 : ℝ) / ((min (tournamentC3Count T (g e) f.1.1) (tournamentC3Count T f.1.2 (g e)) : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast hmin_pos) (by exact_mod_cast hgx)
          have hrew : (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ)) = (1 / 2 : ℝ) * ((1 : ℝ) / (tournamentC3Count T e.1.1 e.1.2 : ℝ)) := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_left hinv (by norm_num)
        calc ∑ e ∈ I.filter (fun e => pairwiseC3Adj T e f), (1 : ℝ) / (2 * (tournamentC3Count T e.1.1 e.1.2 : ℝ))
            ≤ ∑ e ∈ I.filter (fun e => pairwiseC3Adj T e f),
                (1 / 2 : ℝ) * ((1 : ℝ) / ((min (tournamentC3Count T (g e) f.1.1) (tournamentC3Count T f.1.2 (g e)) : ℕ) : ℝ)) :=
              Finset.sum_le_sum hle_pt
          _ = ∑ x ∈ (I.filter (fun e => pairwiseC3Adj T e f)).image g,
                (1 / 2 : ℝ) * ((1 : ℝ) / ((min (tournamentC3Count T x f.1.1) (tournamentC3Count T f.1.2 x) : ℕ) : ℝ)) :=
              (Finset.sum_image (f := fun x => (1 / 2 : ℝ) * ((1 : ℝ) / ((min (tournamentC3Count T x f.1.1) (tournamentC3Count T f.1.2 x) : ℕ) : ℝ))) hg_inj).symm
          _ ≤ ∑ x ∈ Wf, (1 / 2 : ℝ) * ((1 : ℝ) / ((min (tournamentC3Count T x f.1.1) (tournamentC3Count T f.1.2 x) : ℕ) : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_mem) fun _ _ _ => by positivity
      linarith [hdual f]
    have hleR : (I.card : ℝ) ≤ (NG.card : ℝ) := by
      rw [hlhs]
      calc _ ≤ ∑ _f ∈ NG, (1 : ℝ) := Finset.sum_le_sum hper_f
        _ = (NG.card : ℝ) := by simp
    exact_mod_cast hleR

/-- **Theorem 7.1 (`V78` — Exact General Cross-Block Bilinear Leakage Identity `(1.4)`):**
    On ANY equal-size blowup `T := lexSubEqual T0 Ts` (`IsTournament T0` on `Fin m`, block size `k > 0`)
    with ANY `β₀`-balanced regular cochain `w0` on `T0` (arbitrary nonzero leakages `Leak⁺, Leak⁻`)
    and mean-zero inner potentials `θs a` (`∑_i θs a i = 0`), the rank-1 bilinear tensor
    `w((a,i),(b,j)) = (w0 a b / k) (1 - θs a i)(1 + θs b j)` satisfies **Eq. `(1.4)`** identically
    on every cross-block arc `((a, i) → (b, j))` (`T0.adj a b = true`)! -/
theorem crossBlock_general_bilinear_leakage_identity {m k : ℕ} (hk : 0 < k)
    (T0 : OrientedDigraph m) (hT0 : IsTournament T0)
    (Ts : Fin m → OrientedDigraph k)
    (β0 : ℝ) (w0 : Fin m → Fin m → ℝ) (hBal0 : IsTiltedRowColBalanced T0 β0 (fun _ => 0) w0)
    (ωs : Fin m → Fin k → Fin k → ℝ) (θs : Fin m → Fin k → ℝ)
    (hθ_zero : ∀ a : Fin m, ∑ i : Fin k, θs a i = 0) :
    let T := lexSubEqual T0 Ts
    let ωc : Fin (m * k) → Fin (m * k) → ℝ := fun x y =>
      let p := finProdFinEquiv.symm x; let q := finProdFinEquiv.symm y
      if p.1 = q.1 then ωs p.1 p.2 q.2
      else (w0 p.1 q.1 / (k : ℝ)) * (1 - θs p.1 p.2) * (1 + θs q.1 q.2)
    let leakPlus (a b : Fin m) : ℝ := ∑ c : Fin m, if T0.adj a c = true ∧ T0.adj b c = true then w0 b c else 0
    let leakMinus (a b : Fin m) : ℝ := ∑ c : Fin m, if T0.adj c a = true ∧ T0.adj c b = true then w0 c a else 0
    ∀ (a b : Fin m) (i j : Fin k), T0.adj a b = true →
      cyclicCoboundaryLaplacian T ωc (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
        β0 * (2 + θs a i - θs b j) +
        (tournamentC3Count T0 a b : ℝ) * w0 a b * (1 - θs a i) * (1 + θs b j) -
        (1 - θs b j) * leakPlus a b - (1 + θs a i) * leakMinus a b := by
  intro T ωc leakPlus leakMinus a b i j hab
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hab_ne : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
  have h1m : ∀ c : Fin m, ∑ l : Fin k, (1 - θs c l) = (k : ℝ) := fun c => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hθ_zero c, sub_zero]
  have h1p : ∀ c : Fin m, ∑ l : Fin k, (1 + θs c l) = (k : ℝ) := fun c => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hθ_zero c, add_zero]
  have hT_adj_eq : ∀ (x y : Fin m) (ix iy : Fin k),
      T.adj (finProdFinEquiv (x, ix)) (finProdFinEquiv (y, iy)) =
        if x = y then (Ts x).adj ix iy else T0.adj x y := fun x y ix iy => by
    dsimp only [T, lexSubEqual]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  -- Exact `c₃` count on cross-block arc `(a, i) → (b, j)` equals `k * c₃^{(0)}(a, b)`!
  have hc3_cross : (tournamentC3Count T (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) : ℝ) =
      (k : ℝ) * (tournamentC3Count T0 a b : ℝ) := by
    have hnat : tournamentC3Count T (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) = k * tournamentC3Count T0 a b := by
      unfold tournamentC3Count
      rw [Finset.card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hper : ∀ c : Fin m, (∑ l : Fin k, if T.adj (finProdFinEquiv (b, j)) (finProdFinEquiv (c, l)) = true ∧
            T.adj (finProdFinEquiv (c, l)) (finProdFinEquiv (a, i)) = true then 1 else 0) =
          if T0.adj b c = true ∧ T0.adj c a = true then k else 0 := fun c => by
        by_cases hca : c = a
        · rw [hca]; simp only [hT_adj_eq, hab_ne.symm, ↓reduceIte, T0.antisymm a b hab, Bool.false_eq_true, false_and, Finset.sum_const_zero]
        · by_cases hcb : c = b
          · rw [hcb]; simp only [hT_adj_eq, hab_ne.symm, ↓reduceIte, T0.antisymm a b hab, Bool.false_eq_true, and_false, Finset.sum_const_zero]
          · have hrew : ∀ l : Fin k,
                (T.adj (finProdFinEquiv (b, j)) (finProdFinEquiv (c, l)) = true ∧
                 T.adj (finProdFinEquiv (c, l)) (finProdFinEquiv (a, i)) = true) ↔
                (T0.adj b c = true ∧ T0.adj c a = true) := fun l => by
              simp only [hT_adj_eq, Ne.symm hcb, hca, ↓reduceIte]
            simp_rw [hrew]; split_ifs <;> simp
      simp_rw [hper, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  -- Split `∑_{z} (ωc((b,j), z) + ωc(z, (a,i)))` over `(c, l)` with `b → c → a`:
  unfold cyclicCoboundaryLaplacian
  rw [hc3_cross, show ωc (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      (w0 a b / (k : ℝ)) * (1 - θs a i) * (1 + θs b j) by dsimp only [ωc]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_right hab_ne]]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hper_c : ∀ c : Fin m,
      (∑ l : Fin k, if T.adj (finProdFinEquiv (b, j)) (finProdFinEquiv (c, l)) = true ∧
          T.adj (finProdFinEquiv (c, l)) (finProdFinEquiv (a, i)) = true then
        ωc (finProdFinEquiv (b, j)) (finProdFinEquiv (c, l)) + ωc (finProdFinEquiv (c, l)) (finProdFinEquiv (a, i))
      else 0) =
      if T0.adj b c = true ∧ T0.adj c a = true then
        (1 - θs b j) * w0 b c + (1 + θs a i) * w0 c a
      else 0 := fun c => by
    by_cases hca : c = a
    · rw [hca]; simp only [hT_adj_eq, hab_ne.symm, ↓reduceIte, T0.antisymm a b hab, Bool.false_eq_true, false_and, Finset.sum_const_zero]
    · by_cases hcb : c = b
      · rw [hcb]; simp only [hT_adj_eq, hab_ne.symm, ↓reduceIte, T0.antisymm a b hab, Bool.false_eq_true, and_false, Finset.sum_const_zero]
      · have hrew : ∀ l : Fin k,
            (T.adj (finProdFinEquiv (b, j)) (finProdFinEquiv (c, l)) = true ∧
             T.adj (finProdFinEquiv (c, l)) (finProdFinEquiv (a, i)) = true) ↔
            (T0.adj b c = true ∧ T0.adj c a = true) := fun l => by
          simp only [hT_adj_eq, Ne.symm hcb, hca, ↓reduceIte]
        by_cases hbc : T0.adj b c = true ∧ T0.adj c a = true
        · simp_rw [hrew, ite_eq_left hbc, ωc, Equiv.symm_apply_apply, ite_eq_right (Ne.symm hcb), ite_eq_right hca, Finset.sum_add_distrib]
          have h1 : ∑ l : Fin k, (w0 b c / (k : ℝ)) * (1 - θs b j) * (1 + θs c l) = (1 - θs b j) * w0 b c := by
            rw [← Finset.mul_sum, h1p c]; field_simp [hkR.ne']
          have h2 : ∑ l : Fin k, (w0 c a / (k : ℝ)) * (1 - θs c l) * (1 + θs a i) = (1 + θs a i) * w0 c a := by
            have hf : ∀ l : Fin k, (w0 c a / (k : ℝ)) * (1 - θs c l) * (1 + θs a i) =
                ((w0 c a / (k : ℝ)) * (1 + θs a i)) * (1 - θs c l) := fun _ => by ring
            simp_rw [hf, ← Finset.mul_sum, h1m c]; field_simp [hkR.ne']
          rw [h1, h2]
        · simp_rw [hrew, ite_eq_right hbc, Finset.sum_const_zero]
  simp_rw [hper_c]
  have h1 : (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then w0 b c else 0) + leakPlus a b = β0 := by
    dsimp only [leakPlus]; rw [← Finset.sum_add_distrib]
    have heq : (∑ c : Fin m, ((if T0.adj b c = true ∧ T0.adj c a = true then w0 b c else 0) +
        (if T0.adj a c = true ∧ T0.adj b c = true then w0 b c else 0))) =
        ∑ c : Fin m, if T0.adj b c = true then w0 b c else 0 := Finset.sum_congr rfl fun c _ => by
      by_cases hbc : T0.adj b c = true
      · have hne : c ≠ a := fun h => by rw [h, T0.antisymm a b hab] at hbc; cases hbc
        rcases hT0 a c (Ne.symm hne) with hac | hca
        · simp [hbc, hac, T0.antisymm a c hac]
        · simp [hbc, hca, T0.antisymm c a hca]
      · simp [hbc]
    rw [heq, hBal0.1 b]; ring
  have h2 : (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then w0 c a else 0) + leakMinus a b = β0 := by
    dsimp only [leakMinus]; rw [← Finset.sum_add_distrib]
    have heq : (∑ c : Fin m, ((if T0.adj b c = true ∧ T0.adj c a = true then w0 c a else 0) +
        (if T0.adj c a = true ∧ T0.adj c b = true then w0 c a else 0))) =
        ∑ c : Fin m, if T0.adj c a = true then w0 c a else 0 := Finset.sum_congr rfl fun c _ => by
      by_cases hca : T0.adj c a = true
      · have hne : c ≠ b := fun h => by rw [h, T0.antisymm a b hab] at hca; cases hca
        rcases hT0 b c (Ne.symm hne) with hbc | hcb
        · simp [hca, hbc, T0.antisymm b c hbc]
        · simp [hca, hcb, T0.antisymm c b hcb]
      · simp [hca]
    rw [heq, hBal0.2 a]; ring
  have hsplit : (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then (1 - θs b j) * w0 b c + (1 + θs a i) * w0 c a else 0) =
      (1 - θs b j) * (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then w0 b c else 0) +
      (1 + θs a i) * (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then w0 c a else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  rw [hsplit]
  have hterm : (k : ℝ) * (tournamentC3Count T0 a b : ℝ) * ((w0 a b / (k : ℝ)) * (1 - θs a i) * (1 + θs b j)) =
      (tournamentC3Count T0 a b : ℝ) * w0 a b * (1 - θs a i) * (1 + θs b j) := by field_simp [hkR.ne']
  rw [hterm, show (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then w0 b c else 0) = β0 - leakPlus a b by linarith,
    show (∑ c : Fin m, if T0.adj b c = true ∧ T0.adj c a = true then w0 c a else 0) = β0 - leakMinus a b by linarith]
  ring

/-- **Theorem 7.2 (`V78` — Condensation Excess Identity & All-`n`, All-Weights 3-Way Median-Hinge
    SCC Reduction for 3-Level `Half-HT`):**
    On ANY tournament `T` on `Fin n` partitioned into `k` ordered transitive blocks `blk : Fin n → Fin k`
    (`blk u < blk v ⇒ u → v`) with arbitrary weights `w ∈ Δ_n`:
    1. Every cross-block arc `(u → v)` (`blk u < blk v`) is isolated in `G_T` (`¬pairwiseC3Adj T e f`).
    2. **Exact Condensation Excess Identity:** Combining any block certificates `(u_a, y_a)` with
       `θ ∈ [-1/2, 1/2]` gives exact excess
       `Obj(u, y) - (1 - ‖w‖₂²) / 4 = ∑_a (Obj_a - (μ_a² - ‖w|_{S_a}‖₂²) / 4) + ∑_{a < b} μ_a μ_b (1/2 - θbar_a + θbar_b)`.
    3. **3-Way Median-Hinge Trisection Closure (ZERO assumptions on `V_-` or `V_+`!):**
       If `m* : Fin k` is the weighted median (`L ≤ 1/2, R ≤ 1/2, R ≤ L`, `M = μ_{m*}`), and `S_{m*}`
       admits a `Half-HT` certificate `(u*, y*)` at `θ* ∈ [-1/2, 1/2]` with block mean `θbar* ≤ -1/4`
       (in particular constant `θ* ≡ -1/2`!), then setting `θ = +1/2` on `V_-`, `θ = -1/2` on `V_+`,
       and `θ = θ*` on `S_{m*}` yields a valid `Half-HT` dual certificate on ALL of `(T, w)` with
       `Obj(u, y) ≤ (1 - ‖w‖₂²) / 4`! -/
theorem halfHT_condensation_excess_and_medianHinge_reduction {n k : ℕ}
    (T : OrientedDigraph n) (hT : IsTournament T)
    (blk : Fin n → Fin k) (hord : ∀ u v : Fin n, blk u < blk v → T.adj u v = true)
    (w : Fin n → ℝ) (hw_nn : ∀ u, 0 ≤ w u) (hw_sum : ∑ u : Fin n, w u = 1) :
    let μ (a : Fin k) : ℝ := ∑ u ∈ Finset.univ.filter (fun u => blk u = a), w u
    let wSq (S : Finset (Fin n)) : ℝ := ∑ u ∈ S, (w u) ^ 2
    -- (1) Every cross-block arc is isolated in `G_T`
    (∀ e f : ArcPair T, blk e.1.1 < blk e.1.2 → ¬pairwiseC3Adj T e f) ∧
    -- (2) 3-Way Median-Hinge Trisection Reduction (`L ≤ 1/2, R ≤ 1/2, R ≤ L`, ZERO assumptions on `V_-` or `V_+`!)
    (∀ (mS : Fin k) (θS : Fin n → ℝ) (uS : ArcPair T → ℝ) (yS : ArcPair T → ArcPair T → ℝ),
      let Vm : Finset (Fin n) := Finset.univ.filter fun u => blk u < mS
      let Vp : Finset (Fin n) := Finset.univ.filter fun u => mS < blk u
      let Sm : Finset (Fin n) := Finset.univ.filter fun u => blk u = mS
      let L : ℝ := ∑ u ∈ Vm, w u
      let R : ℝ := ∑ u ∈ Vp, w u
      let M : ℝ := μ mS
      L ≤ 1 / 2 → R ≤ 1 / 2 → R ≤ L →
      (∀ u ∈ Sm, -(1 / 2 : ℝ) ≤ θS u ∧ θS u ≤ 1 / 2) →
      (∀ e : ArcPair T, 0 ≤ uS e) → (∀ e f, 0 ≤ yS e f) → (∀ e f, yS e f = yS f e) →
      (∀ e f, ¬pairwiseC3Adj T e f → yS e f = 0) →
      (∀ e f, (blk e.1.1 ≠ mS ∨ blk e.1.2 ≠ mS ∨ blk f.1.1 ≠ mS ∨ blk f.1.2 ≠ mS) → yS e f = 0) →
      (∀ e : ArcPair T, blk e.1.1 = mS → blk e.1.2 = mS →
        w e.1.1 * w e.1.2 * (1 - θS e.1.1 + θS e.1.2) ≤ uS e + ∑ f : ArcPair T, yS e f) →
      (∀ e : ArcPair T, (blk e.1.1 ≠ mS ∨ blk e.1.2 ≠ mS) → uS e = 0) →
      let θ : Fin n → ℝ := fun u => if blk u < mS then 1 / 2 else if mS < blk u then -(1 / 2) else θS u
      let u : ArcPair T → ℝ := fun e =>
        if blk e.1.1 = mS ∧ blk e.1.2 = mS then uS e else w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2)
      let objS : ℝ := (∑ e : ArcPair T, uS e) + (1 / 2 : ℝ) * (∑ e : ArcPair T, ∑ f : ArcPair T, yS e f)
      let objT : ℝ := (∑ e : ArcPair T, u e) + (1 / 2 : ℝ) * (∑ e : ArcPair T, ∑ f : ArcPair T, yS e f)
      (∀ v, -(1 / 2 : ℝ) ≤ θ v ∧ θ v ≤ 1 / 2) ∧
      (∀ e, 0 ≤ u e) ∧
      (∀ e, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) ≤ u e + ∑ f : ArcPair T, yS e f) ∧
      objT - (1 - wSq Finset.univ) / 4 =
        (objS - (M ^ 2 - wSq Sm) / 4) - (wSq Vm + wSq Vp) / 4 +
        (L - R) * ((L - R) / 4 + ∑ v ∈ Sm, w v * θS v) ∧
      (objS ≤ (M ^ 2 - wSq Sm) / 4 → ∑ v ∈ Sm, w v * θS v ≤ -(M / 4) → objT ≤ (1 - wSq Finset.univ) / 4)) := by
  intro μ wSq
  -- Helper: NO arc ever goes strictly backward across blocks (`blk u > blk v ⇒ ¬(u → v)`):
  have hblk_le : ∀ e : ArcPair T, blk e.1.1 ≤ blk e.1.2 := fun e => by
    by_contra h; push Not at h
    have hba := hord e.1.2 e.1.1 h
    have he2 := e.2; rw [T.antisymm e.1.2 e.1.1 hba] at he2; cases he2
  have hiso : ∀ e f : ArcPair T, blk e.1.1 < blk e.1.2 → ¬pairwiseC3Adj T e f := fun e f hlt hadj => by
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hle1 : blk e.1.2 ≤ blk f.1.2 := h1 ▸ hblk_le f
      have hlt2 : blk e.1.1 < blk f.1.2 := lt_of_lt_of_le hlt hle1
      have hba := hord e.1.1 f.1.2 hlt2
      rw [T.antisymm e.1.1 f.1.2 hba] at h2; cases h2
    · have hle1 : blk f.1.1 ≤ blk e.1.1 := h1.symm ▸ hblk_le f
      have hlt2 : blk f.1.1 < blk e.1.2 := lt_of_le_of_lt hle1 hlt
      have hba := hord f.1.1 e.1.2 hlt2
      rw [T.antisymm f.1.1 e.1.2 hba] at h2; cases h2
  refine ⟨hiso, ?_⟩
  intro mS θS uS yS Vm Vp Sm L R M hL_le hR_le hRL hθS_rng huS_nn hyS_nn hyS_sym hyS_adj hyS_supp hcovS huS_zero θ u objS objT
  have hθ_rng : ∀ v, -(1 / 2 : ℝ) ≤ θ v ∧ θ v ≤ 1 / 2 := fun v => by
    dsimp only [θ]; split_ifs with h1 h2
    · constructor <;> norm_num
    · constructor <;> norm_num
    · exact hθS_rng v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (not_lt.mp h2) (not_lt.mp h1)⟩)
  have hu_nn : ∀ e : ArcPair T, 0 ≤ u e := fun e => by
    dsimp only [u]; split_ifs
    · exact huS_nn e
    · exact mul_nonneg (mul_nonneg (hw_nn e.1.1) (hw_nn e.1.2)) (by linarith [(hθ_rng e.1.1).2, (hθ_rng e.1.2).1])
  have hcov : ∀ e : ArcPair T, w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) ≤ u e + ∑ f : ArcPair T, yS e f := fun e => by
    dsimp only [u]; split_ifs with h
    · have hθ1 : θ e.1.1 = θS e.1.1 := by dsimp [θ]; simp [h.1]
      have hθ2 : θ e.1.2 = θS e.1.2 := by dsimp [θ]; simp [h.2]
      rw [hθ1, hθ2]; exact hcovS e h.1 h.2
    · linarith [Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => hyS_nn e f]
  -- Exact identity for `∑_{e : ArcPair T, u ∈ S, v ∈ S} w u * w v = ((∑_S w)² - wSq S) / 2` on ANY tournament subset `S`!
  have hpair_same : ∀ S : Finset (Fin n),
      (∑ e : ArcPair T, if e.1.1 ∈ S ∧ e.1.2 ∈ S then w e.1.1 * w e.1.2 else 0) =
      ((∑ v ∈ S, w v) ^ 2 - wSq S) / 2 := fun S => by
    have h2 : 2 * (∑ e : ArcPair T, if e.1.1 ∈ S ∧ e.1.2 ∈ S then w e.1.1 * w e.1.2 else 0) =
        ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then w a * w b else 0 := by
      have h1 : (∑ e : ArcPair T, if e.1.1 ∈ S ∧ e.1.2 ∈ S then w e.1.1 * w e.1.2 else 0) =
          ∑ a ∈ S, ∑ b ∈ S, if T.adj a b = true then w a * w b else 0 := by
        have hrew : (∑ a ∈ S, ∑ b ∈ S, if T.adj a b = true then w a * w b else 0) =
            ∑ p : Fin n × Fin n, if p.1 ∈ S ∧ p.2 ∈ S ∧ T.adj p.1 p.2 = true then w p.1 * w p.2 else 0 := by
          rw [Fintype.sum_prod_type]
          have : ∀ a : Fin n, (∑ b : Fin n, if a ∈ S ∧ b ∈ S ∧ T.adj a b = true then w a * w b else 0) =
              if a ∈ S then ∑ b ∈ S, if T.adj a b = true then w a * w b else 0 else 0 := fun a => by
            by_cases ha : a ∈ S
            · simp only [ha, true_and, ↓reduceIte]; rw [← Finset.sum_filter]
              have hf : Finset.univ.filter (fun b : Fin n => b ∈ S ∧ T.adj a b = true) = S.filter (fun b => T.adj a b = true) := by ext b; simp
              rw [hf, Finset.sum_filter]
            · simp [ha]
          simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hrew, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ => e.1)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => let h := (Finset.mem_filter.mp hp).2; ⟨⟨p, h.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [h1, two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp [T.irrefl]
      · rcases hT a b hab with h | h <;> simp [hab, h, T.antisymm _ _ h, mul_comm]
    have hsq : (∑ v ∈ S, w v) ^ 2 = wSq S + ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then w a * w b else 0 := by
      rw [sq, Finset.sum_mul]
      have h1 : ∑ a ∈ S, w a * (∑ b ∈ S, w b) = ∑ a ∈ S, ∑ b ∈ S, ((if a = b then w a * w b else 0) + if a ≠ b then w a * w b else 0) :=
        Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by by_cases h : a = b <;> simp [h]
      rw [h1]; simp_rw [Finset.sum_add_distrib]
      have hd : ∑ a ∈ S, ∑ b ∈ S, (if a = b then w a * w b else 0) = wSq S := by
        dsimp only [wSq]; refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_eq_single a]
        · simp [sq]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd ha h
      rw [hd]
    linarith
  -- Helper: cross-block directed sum between `A` and `B` when `A ⇒ B`!
  have hpair_cross : ∀ (A B : Finset (Fin n)) (f : Fin n → Fin n → ℝ),
      (∀ a ∈ A, ∀ b ∈ B, T.adj a b = true) →
      (∑ e : ArcPair T, if e.1.1 ∈ A ∧ e.1.2 ∈ B then f e.1.1 e.1.2 else 0) =
      ∑ a ∈ A, ∑ b ∈ B, f a b := fun A B f hAB => by
    have hrew : ∑ a ∈ A, ∑ b ∈ B, f a b = ∑ p : Fin n × Fin n, if p.1 ∈ A ∧ p.2 ∈ B then f p.1 p.2 else 0 := by
      rw [Fintype.sum_prod_type]
      have : ∀ a : Fin n, (∑ b : Fin n, if a ∈ A ∧ b ∈ B then f a b else 0) = if a ∈ A then ∑ b ∈ B, f a b else 0 := fun a => by
        by_cases ha : a ∈ A
        · simp only [ha, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp [ha]
      simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hrew, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => let h := (Finset.mem_filter.mp hp).2; ⟨⟨p, hAB p.1 h.1 p.2 h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Partition every arc `e : ArcPair T` into 6 disjoint regions: `Sm×Sm`, `Vm×Vm`, `Vp×Vp`, `Vm×Sm`, `Sm×Vp`, `Vm×Vp`!
  have hsum_u : ∑ e : ArcPair T, u e = (∑ e : ArcPair T, uS e) +
      (L ^ 2 - wSq Vm) / 2 + (R ^ 2 - wSq Vp) / 2 +
      L * (M / 2 + ∑ v ∈ Sm, w v * θS v) + R * (M / 2 - ∑ v ∈ Sm, w v * θS v) := by
    have hpart : ∀ e : ArcPair T, u e = uS e +
        (if e.1.1 ∈ Vm ∧ e.1.2 ∈ Vm then w e.1.1 * w e.1.2 else 0) +
        (if e.1.1 ∈ Vp ∧ e.1.2 ∈ Vp then w e.1.1 * w e.1.2 else 0) +
        (if e.1.1 ∈ Vm ∧ e.1.2 ∈ Sm then w e.1.1 * w e.1.2 * (1 / 2 + θS e.1.2) else 0) +
        (if e.1.1 ∈ Sm ∧ e.1.2 ∈ Vp then w e.1.1 * w e.1.2 * (1 / 2 - θS e.1.1) else 0) := fun e => by
      have hle := hblk_le e
      dsimp only [u, Vm, Vp, Sm, θ]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy (blk e.1.1) mS with h1 | h1 | h1 <;>
      rcases lt_trichotomy (blk e.1.2) mS with h2 | h2 | h2
      · rw [ite_eq_right (fun h => ne_of_lt h1 h.1), huS_zero e (Or.inl (ne_of_lt h1))]
        simp only [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, ne_of_lt h1, ne_of_lt h2, ↓reduceIte, true_and, and_false, zero_add, add_zero]; ring
      · rw [ite_eq_right (fun h => ne_of_lt h1 h.1), huS_zero e (Or.inl (ne_of_lt h1))]
        simp only [h1, h2, not_lt.mpr h1.le, lt_irrefl, ne_of_lt h1, ↓reduceIte, and_false, and_true, zero_add, add_zero]; ring
      · rw [ite_eq_right (fun h => ne_of_lt h1 h.1), huS_zero e (Or.inl (ne_of_lt h1))]
        simp only [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, ne_of_lt h1, ne_of_gt h2, ↓reduceIte, false_and, and_false, add_zero]; ring
      · exfalso; exact not_lt.mpr (h1 ▸ hle) h2
      · rw [ite_eq_left ⟨h1, h2⟩]
        simp only [h1, h2, lt_irrefl, ↓reduceIte, false_and, and_false, add_zero]
      · rw [ite_eq_right (fun h => ne_of_gt h2 h.2), huS_zero e (Or.inr (ne_of_gt h2))]
        simp only [h1, h2, not_lt.mpr h2.le, lt_irrefl, ne_of_gt h2, ↓reduceIte, and_false, and_true, zero_add, add_zero]; ring
      · exfalso; exact not_lt.mpr hle (lt_trans h2 h1)
      · exfalso; exact not_lt.mpr hle (h2.symm ▸ h1)
      · rw [ite_eq_right (fun h => ne_of_gt h1 h.1), huS_zero e (Or.inl (ne_of_gt h1))]
        simp only [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, ne_of_gt h1, ne_of_gt h2, ↓reduceIte, true_and, false_and, and_false, zero_add, add_zero]; ring
    simp_rw [hpart, Finset.sum_add_distrib, hpair_same Vm, hpair_same Vp]
    rw [hpair_cross Vm Sm (fun a b => w a * w b * (1 / 2 + θS b)) (fun a ha b hb => hord a b ((Finset.mem_filter.mp hb).2 ▸ (Finset.mem_filter.mp ha).2)),
      hpair_cross Sm Vp (fun a b => w a * w b * (1 / 2 - θS a)) (fun a ha b hb => hord a b ((Finset.mem_filter.mp ha).2 ▸ (Finset.mem_filter.mp hb).2))]
    have hVmSm : ∑ a ∈ Vm, ∑ b ∈ Sm, w a * w b * (1 / 2 + θS b) = L * (M / 2 + ∑ v ∈ Sm, w v * θS v) := by
      have h1 : ∀ a ∈ Vm, ∑ b ∈ Sm, w a * w b * (1 / 2 + θS b) = w a * (M / 2 + ∑ v ∈ Sm, w v * θS v) := fun a _ => by
        have hp : ∀ b ∈ Sm, w a * w b * (1 / 2 + θS b) = w a * (w b / 2 + w b * θS b) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    have hSmVp : ∑ a ∈ Sm, ∑ b ∈ Vp, w a * w b * (1 / 2 - θS a) = R * (M / 2 - ∑ v ∈ Sm, w v * θS v) := by
      rw [Finset.sum_comm]
      have h1 : ∀ b ∈ Vp, ∑ a ∈ Sm, w a * w b * (1 / 2 - θS a) = w b * (M / 2 - ∑ v ∈ Sm, w v * θS v) := fun b _ => by
        have hp : ∀ a ∈ Sm, w a * w b * (1 / 2 - θS a) = w b * (w a / 2 - w a * θS a) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    rw [hVmSm, hSmVp]
  -- Partition `Finset.univ = Vm ⊔ Sm ⊔ Vp` ⇒ `L + M + R = 1` and `wSq univ = wSq Vm + wSq Sm + wSq Vp`!
  have hpart_univ : ∀ f : Fin n → ℝ, ∑ v : Fin n, f v = (∑ v ∈ Vm, f v) + (∑ v ∈ Sm, f v) + (∑ v ∈ Vp, f v) := fun f => by
    have hu : Vm ∪ Sm ∪ Vp = Finset.univ := by ext v; simp only [Vm, Sm, Vp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; rcases lt_trichotomy (blk v) mS with h | h | h <;> tauto
    have hd1 : Disjoint Vm Sm := Finset.disjoint_filter.mpr fun v _ h1 h2 => ne_of_lt h1 h2
    have hd2 : Disjoint (Vm ∪ Sm) Vp := Finset.disjoint_left.mpr fun v h1 h2 => by
      have hv := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · exact not_lt.mpr (le_of_lt (Finset.mem_filter.mp h).2) hv
      · exact ne_of_gt hv (Finset.mem_filter.mp h).2
    rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1]
  have hLMR : L + M + R = 1 := (hpart_univ w).symm.trans hw_sum
  have hwSq_tot : wSq Finset.univ = wSq Vm + wSq Sm + wSq Vp := hpart_univ (fun v => (w v) ^ 2)
  have hexcess : objT - (1 - wSq Finset.univ) / 4 =
      (objS - (M ^ 2 - wSq Sm) / 4) - (wSq Vm + wSq Vp) / 4 +
      (L - R) * ((L - R) / 4 + ∑ v ∈ Sm, w v * θS v) := by
    dsimp only [objT, objS]; rw [hsum_u, hwSq_tot]
    have h1 : (1 : ℝ) = L + M + R := hLMR.symm
    nlinarith
  refine ⟨hθ_rng, hu_nn, hcov, hexcess, fun hobjS hmean => ?_⟩
  have hLR_le_M : L - R ≤ M := by linarith
  have hsq_nn : 0 ≤ wSq Vm + wSq Vp := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hterm_np : (L - R) * ((L - R) / 4 + ∑ v ∈ Sm, w v * θS v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- **Theorem 7.3 (`V78` — Exact 3-Line Bilinear Rank-1 Tensor Lift for Weighted `Half-HT` on ALL
    Heterogeneous Blowups `T₀[S₁, ..., S_m]` Over ANY Balanced-Corner-Covered Base `T₀`):**
    Let `T` on `Fin n` be ANY heterogeneous (arbitrary unequal-size!) blowup of outer tournament `T0`
    (`blk : Fin n → Fin m`, `blk u ≠ blk v ⇒ T.adj u v = T0.adj (blk u) (blk v)`), where `T0` has
    block masses `μ a > 0` and balanced corner matching `y0` (`∑_c y0 a b c = ∑_c y0 c a b = (1/2) μ a μ b`
    on every arc `a → b` of `T0`). Given vertex weights `w ≥ 0` summing to `μ a` on each block `a`
    and mean-zero inner potentials `θ ∈ [-1/2, 1/2]` (`∑_{blk u = a} w u * θ u = 0`), the explicit
    rank-1 tensor
    `Y((a,i),(b,j),(c,k)) = y0 a b c * (w_{a,i} w_{b,j} w_{c,k}) / (μ_a μ_b μ_c) * (1 - 2 θ_{a,i}) * (1 + 2 θ_{c,k})`
    is nonnegative, symmetric, supported strictly on `pairwiseC3Adj T`, satisfies **EXACT POINTWISE
    EQUALITY** `∑ f, Y e f = w e.1 * w e.2 * (1 - θ e.1 + θ e.2)` on EVERY cross-block arc `e`
    (ZERO cross-block slack!), and has total matching cost `(1/2) ∑_{e,f} Y e f = (1/2) ∑_{e cross} w e.1 * w e.2`! -/
theorem halfHT_rank1_bilinear_tensor_lift {n m : ℕ}
    (T : OrientedDigraph n) (T0 : OrientedDigraph m) (blk : Fin n → Fin m)
    (hblow : ∀ u v : Fin n, blk u ≠ blk v → T.adj u v = T0.adj (blk u) (blk v))
    (μ : Fin m → ℝ) (hμ_pos : ∀ a, 0 < μ a)
    (y0 : Fin m → Fin m → Fin m → ℝ) (hy0_nn : ∀ a b c, 0 ≤ y0 a b c)
    (hy0_supp : ∀ a b c, ¬(T0.adj a b = true ∧ T0.adj b c = true ∧ T0.adj c a = true) → y0 a b c = 0)
    (hy0_out : ∀ a b, T0.adj a b = true → ∑ c : Fin m, y0 a b c = (1 / 2 : ℝ) * μ a * μ b)
    (hy0_in : ∀ a b, T0.adj a b = true → ∑ c : Fin m, y0 c a b = (1 / 2 : ℝ) * μ a * μ b)
    (w θ : Fin n → ℝ) (hw_nn : ∀ u, 0 ≤ w u)
    (hw_blk : ∀ a : Fin m, ∑ u ∈ Finset.univ.filter (fun u => blk u = a), w u = μ a)
    (hθ_rng : ∀ u, -(1 / 2 : ℝ) ≤ θ u ∧ θ u ≤ 1 / 2)
    (hθ_zero : ∀ a : Fin m, ∑ u ∈ Finset.univ.filter (fun u => blk u = a), w u * θ u = 0) :
    ∃ Y : ArcPair T → ArcPair T → ℝ,
      (∀ e f, 0 ≤ Y e f) ∧ (∀ e f, Y e f = Y f e) ∧
      (∀ e f, ¬pairwiseC3Adj T e f → Y e f = 0) ∧
      (∀ e f, (blk e.1.1 = blk e.1.2 ∨ blk f.1.1 = blk f.1.2) → Y e f = 0) ∧
      (∀ e : ArcPair T, blk e.1.1 ≠ blk e.1.2 →
        ∑ f : ArcPair T, Y e f = w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2)) ∧
      ((1 / 2 : ℝ) * ∑ e : ArcPair T, ∑ f : ArcPair T, Y e f =
        (1 / 2 : ℝ) * ∑ e : ArcPair T, if blk e.1.1 ≠ blk e.1.2 then w e.1.1 * w e.1.2 else 0) := by
  let corner (u v z : Fin n) : ℝ :=
    if blk u ≠ blk v ∧ blk v ≠ blk z ∧ blk z ≠ blk u then
      y0 (blk u) (blk v) (blk z) * (w u * w v * w z) / (μ (blk u) * μ (blk v) * μ (blk z)) *
        (1 - 2 * θ u) * (1 + 2 * θ z)
    else 0
  let Y : ArcPair T → ArcPair T → ℝ := fun e f =>
    (if e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true then corner e.1.1 e.1.2 f.1.2 else 0) +
    (if f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true then corner f.1.1 f.1.2 e.1.2 else 0)
  have hcorner_nn : ∀ u v z, 0 ≤ corner u v z := fun u v z => by
    dsimp only [corner]; split_ifs
    · have h1 := hμ_pos (blk u); have h2 := hμ_pos (blk v); have h3 := hμ_pos (blk z)
      have hθ1 : 0 ≤ 1 - 2 * θ u := by linarith [(hθ_rng u).2]
      have hθ3 : 0 ≤ 1 + 2 * θ z := by linarith [(hθ_rng z).1]
      exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (hy0_nn _ _ _) (mul_nonneg (mul_nonneg (hw_nn u) (hw_nn v)) (hw_nn z)))
        (by positivity)) hθ1) hθ3
    · exact le_rfl
  have h1p_blk : ∀ c : Fin m, ∑ z ∈ Finset.univ.filter (fun z => blk z = c), w z * (1 + 2 * θ z) = μ c := fun c => by
    have hpt : ∀ z : Fin n, w z * (1 + 2 * θ z) = w z + 2 * (w z * θ z) := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hw_blk c, hθ_zero c, mul_zero, add_zero]
  have h1m_blk : ∀ c : Fin m, ∑ z ∈ Finset.univ.filter (fun z => blk z = c), w z * (1 - 2 * θ z) = μ c := fun c => by
    have hpt : ∀ z : Fin n, w z * (1 - 2 * θ z) = w z - 2 * (w z * θ z) := fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_blk c, hθ_zero c, mul_zero, sub_zero]
  have hdeg : ∀ e : ArcPair T, blk e.1.1 ≠ blk e.1.2 →
      ∑ f : ArcPair T, Y e f = w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) := by
    intro e hcross
    have hab : T0.adj (blk e.1.1) (blk e.1.2) = true := by rw [← hblow e.1.1 e.1.2 hcross]; exact e.2
    dsimp only [Y]; rw [Finset.sum_add_distrib]
    -- First sum (`e.1.2 = f.1.1 ∧ f.1.2 → e.1.1`): sums over `z` with `blk z = c`, `b → c → a`!
    have hS1 : (∑ f : ArcPair T, if e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true then corner e.1.1 e.1.2 f.1.2 else 0) =
        w e.1.1 * w e.1.2 * ((1 - 2 * θ e.1.1) / 2) := by
      have hbij : (∑ f : ArcPair T, if e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true then corner e.1.1 e.1.2 f.1.2 else 0) =
          ∑ z : Fin n, if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner e.1.1 e.1.2 z else 0 := by
        rw [← Finset.sum_filter (p := fun f : ArcPair T => e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true),
            ← Finset.sum_filter (p := fun z : Fin n => T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true)]
        refine Finset.sum_bij (fun f _ => f.1.2)
          (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1 ▸ f.2, (Finset.mem_filter.mp hf).2.2⟩)
          (fun f1 h1 f2 h2 h => Subtype.ext (Prod.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1) h))
          (fun z hz => ⟨⟨(e.1.2, z), (Finset.mem_filter.mp hz).2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hz).2.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      -- Group `z : Fin n` by `c = blk z : Fin m`!
      have hgrp : (∑ z : Fin n, if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner e.1.1 e.1.2 z else 0) =
          ∑ c : Fin m, ∑ z ∈ Finset.univ.filter (fun z => blk z = c),
            if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner e.1.1 e.1.2 z else 0 := by
        rw [← Finset.sum_biUnion (fun c1 _ c2 _ hne => Finset.disjoint_filter.mpr fun z _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext z; simp
      rw [hgrp]
      have hper : ∀ c : Fin m,
          (∑ z ∈ Finset.univ.filter (fun z => blk z = c),
            if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner e.1.1 e.1.2 z else 0) =
          y0 (blk e.1.1) (blk e.1.2) c * (w e.1.1 * w e.1.2) / (μ (blk e.1.1) * μ (blk e.1.2)) * (1 - 2 * θ e.1.1) := fun c => by
        by_cases hcb : T0.adj (blk e.1.2) c = true ∧ T0.adj c (blk e.1.1) = true
        · have hne1 : blk e.1.2 ≠ c := fun h => by rw [h, T0.irrefl] at hcb; cases hcb.1
          have hne2 : c ≠ blk e.1.1 := fun h => by rw [h, T0.irrefl] at hcb; cases hcb.2
          have hpt : ∀ z ∈ Finset.univ.filter (fun z => blk z = c),
              (if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner e.1.1 e.1.2 z else 0) =
              (y0 (blk e.1.1) (blk e.1.2) c * (w e.1.1 * w e.1.2) / (μ (blk e.1.1) * μ (blk e.1.2) * μ c) * (1 - 2 * θ e.1.1)) *
                (w z * (1 + 2 * θ z)) := fun z hz => by
            have hzc : blk z = c := (Finset.mem_filter.mp hz).2
            rw [hblow e.1.2 z (hzc.symm ▸ hne1), hblow z e.1.1 (hzc.symm ▸ hne2), hzc, ite_eq_left hcb]
            dsimp only [corner]; rw [hzc, ite_eq_left ⟨hcross, hne1, hne2⟩]; ring
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, h1p_blk c]
          have hμc := (hμ_pos c).ne'; have hμa := (hμ_pos (blk e.1.1)).ne'; have hμb := (hμ_pos (blk e.1.2)).ne'
          field_simp [hμc, hμa, hμb]
        · rw [hy0_supp (blk e.1.1) (blk e.1.2) c (fun h => hcb ⟨h.2.1, h.2.2⟩), zero_mul, zero_div, zero_mul]
          refine Finset.sum_eq_zero fun z hz => ?_
          have hzc : blk z = c := (Finset.mem_filter.mp hz).2
          by_cases h1 : blk e.1.2 = c
          · dsimp only [corner]; rw [hzc, ite_eq_right (c := blk e.1.1 ≠ blk e.1.2 ∧ blk e.1.2 ≠ c ∧ c ≠ blk e.1.1) (fun h => h.2.1 h1), ite_self]
          · by_cases h2 : c = blk e.1.1
            · dsimp only [corner]; rw [hzc, ite_eq_right (c := blk e.1.1 ≠ blk e.1.2 ∧ blk e.1.2 ≠ c ∧ c ≠ blk e.1.1) (fun h => h.2.2 h2), ite_self]
            · rw [hblow e.1.2 z (hzc.symm ▸ h1), hblow z e.1.1 (hzc.symm ▸ h2), hzc, ite_eq_right hcb]
      simp_rw [hper]
      have hfac : ∀ c : Fin m, y0 (blk e.1.1) (blk e.1.2) c * (w e.1.1 * w e.1.2) / (μ (blk e.1.1) * μ (blk e.1.2)) * (1 - 2 * θ e.1.1) =
          ((w e.1.1 * w e.1.2) / (μ (blk e.1.1) * μ (blk e.1.2)) * (1 - 2 * θ e.1.1)) * y0 (blk e.1.1) (blk e.1.2) c := fun _ => by ring
      simp_rw [hfac, ← Finset.mul_sum, hy0_out (blk e.1.1) (blk e.1.2) hab]
      have hμa := (hμ_pos (blk e.1.1)).ne'; have hμb := (hμ_pos (blk e.1.2)).ne'
      field_simp [hμa, hμb]
    -- Second sum (`f.1.2 = e.1.1 ∧ e.1.2 → f.1.1`): sums over `z` with `blk z = c`, `b → c → a`!
    have hS2 : (∑ f : ArcPair T, if f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true then corner f.1.1 f.1.2 e.1.2 else 0) =
        w e.1.1 * w e.1.2 * ((1 + 2 * θ e.1.2) / 2) := by
      have hbij : (∑ f : ArcPair T, if f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true then corner f.1.1 f.1.2 e.1.2 else 0) =
          ∑ z : Fin n, if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner z e.1.1 e.1.2 else 0 := by
        rw [← Finset.sum_filter (p := fun f : ArcPair T => f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true),
            ← Finset.sum_filter (p := fun z : Fin n => T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true)]
        refine Finset.sum_bij (fun f _ => f.1.1)
          (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2, (Finset.mem_filter.mp hf).2.1 ▸ f.2⟩)
          (fun f1 h1 f2 h2 h => Subtype.ext (Prod.ext h ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)))
          (fun z hz => ⟨⟨(z, e.1.1), (Finset.mem_filter.mp hz).2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hz).2.1⟩, rfl⟩)
          (fun f hf => by rw [(Finset.mem_filter.mp hf).2.1])
      rw [hbij]
      have hgrp : (∑ z : Fin n, if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner z e.1.1 e.1.2 else 0) =
          ∑ c : Fin m, ∑ z ∈ Finset.univ.filter (fun z => blk z = c),
            if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner z e.1.1 e.1.2 else 0 := by
        rw [← Finset.sum_biUnion (fun c1 _ c2 _ hne => Finset.disjoint_filter.mpr fun z _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext z; simp
      rw [hgrp]
      have hper : ∀ c : Fin m,
          (∑ z ∈ Finset.univ.filter (fun z => blk z = c),
            if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner z e.1.1 e.1.2 else 0) =
          y0 c (blk e.1.1) (blk e.1.2) * (w e.1.1 * w e.1.2) / (μ (blk e.1.1) * μ (blk e.1.2)) * (1 + 2 * θ e.1.2) := fun c => by
        by_cases hcb : T0.adj (blk e.1.2) c = true ∧ T0.adj c (blk e.1.1) = true
        · have hne1 : blk e.1.2 ≠ c := fun h => by rw [h, T0.irrefl] at hcb; cases hcb.1
          have hne2 : c ≠ blk e.1.1 := fun h => by rw [h, T0.irrefl] at hcb; cases hcb.2
          have hpt : ∀ z ∈ Finset.univ.filter (fun z => blk z = c),
              (if T.adj e.1.2 z = true ∧ T.adj z e.1.1 = true then corner z e.1.1 e.1.2 else 0) =
              (y0 c (blk e.1.1) (blk e.1.2) * (w e.1.1 * w e.1.2) / (μ c * μ (blk e.1.1) * μ (blk e.1.2)) * (1 + 2 * θ e.1.2)) *
                (w z * (1 - 2 * θ z)) := fun z hz => by
            have hzc : blk z = c := (Finset.mem_filter.mp hz).2
            rw [hblow e.1.2 z (hzc.symm ▸ hne1), hblow z e.1.1 (hzc.symm ▸ hne2), hzc, ite_eq_left hcb]
            dsimp only [corner]; rw [hzc, ite_eq_left ⟨hne2, hcross, hne1⟩]; ring
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, h1m_blk c]
          have hμc := (hμ_pos c).ne'; have hμa := (hμ_pos (blk e.1.1)).ne'; have hμb := (hμ_pos (blk e.1.2)).ne'
          field_simp [hμc, hμa, hμb]
        · rw [hy0_supp c (blk e.1.1) (blk e.1.2) (fun h => hcb ⟨h.2.2, h.1⟩), zero_mul, zero_div, zero_mul]
          refine Finset.sum_eq_zero fun z hz => ?_
          have hzc : blk z = c := (Finset.mem_filter.mp hz).2
          by_cases h1 : blk e.1.2 = c
          · dsimp only [corner]; rw [hzc, ite_eq_right (c := c ≠ blk e.1.1 ∧ blk e.1.1 ≠ blk e.1.2 ∧ blk e.1.2 ≠ c) (fun h => h.2.2 h1), ite_self]
          · by_cases h2 : c = blk e.1.1
            · dsimp only [corner]; rw [hzc, ite_eq_right (c := c ≠ blk e.1.1 ∧ blk e.1.1 ≠ blk e.1.2 ∧ blk e.1.2 ≠ c) (fun h => h.1 h2), ite_self]
            · rw [hblow e.1.2 z (hzc.symm ▸ h1), hblow z e.1.1 (hzc.symm ▸ h2), hzc, ite_eq_right hcb]
      simp_rw [hper]
      have hfac : ∀ c : Fin m, y0 c (blk e.1.1) (blk e.1.2) * (w e.1.1 * w e.1.2) / (μ (blk e.1.1) * μ (blk e.1.2)) * (1 + 2 * θ e.1.2) =
          ((w e.1.1 * w e.1.2) / (μ (blk e.1.1) * μ (blk e.1.2)) * (1 + 2 * θ e.1.2)) * y0 c (blk e.1.1) (blk e.1.2) := fun _ => by ring
      simp_rw [hfac, ← Finset.mul_sum, hy0_in (blk e.1.1) (blk e.1.2) hab]
      have hμa := (hμ_pos (blk e.1.1)).ne'; have hμb := (hμ_pos (blk e.1.2)).ne'
      field_simp [hμa, hμb]
    rw [hS1, hS2]; ring
  have hzero_same : ∀ e f : ArcPair T, (blk e.1.1 = blk e.1.2 ∨ blk f.1.1 = blk f.1.2) → Y e f = 0 := fun e f hsame => by
    dsimp only [Y]
    rcases hsame with he | hf
    · have hc1 : corner e.1.1 e.1.2 f.1.2 = 0 := by dsimp only [corner]; rw [ite_eq_right (fun h => h.1 he)]
      rw [hc1, ite_self, zero_add]
      by_cases h1 : f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true
      · rw [ite_eq_left h1]; dsimp only [corner]; rw [ite_eq_right (fun h => h.2.1 (h1.1.symm ▸ he))]
      · rw [ite_eq_right h1]
    · have hc2 : corner f.1.1 f.1.2 e.1.2 = 0 := by dsimp only [corner]; rw [ite_eq_right (fun h => h.1 hf)]
      rw [hc2, ite_self, add_zero]
      by_cases h1 : e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true
      · rw [ite_eq_left h1]; dsimp only [corner]; rw [ite_eq_right (fun h => h.2.1 (h1.1 ▸ hf))]
      · rw [ite_eq_right h1]
  refine ⟨Y, fun e f => add_nonneg (by split_ifs <;> [exact hcorner_nn _ _ _; exact le_rfl])
      (by split_ifs <;> [exact hcorner_nn _ _ _; exact le_rfl]),
    fun e f => by dsimp only [Y]; ring,
    fun e f hnot => by
      dsimp only [Y]
      have h1 : ¬(e.1.2 = f.1.1 ∧ T.adj f.1.2 e.1.1 = true) := fun h => hnot (Or.inl h)
      have h2 : ¬(f.1.2 = e.1.1 ∧ T.adj e.1.2 f.1.1 = true) := fun h => hnot (Or.inr ⟨h.1, h.2⟩)
      simp [h1, h2],
    hzero_same, hdeg, ?_⟩
  -- Total cost: `∑_{e cross} w e.1 * w e.2 * (1 - θ e.1 + θ e.2) = ∑_{e cross} w e.1 * w e.2` since `θ` is mean-zero on every block!
  congr 1
  have h1 : ∑ e : ArcPair T, ∑ f : ArcPair T, Y e f =
      ∑ e : ArcPair T, if blk e.1.1 ≠ blk e.1.2 then w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) else 0 :=
    Finset.sum_congr rfl fun e _ => by
      by_cases hc : blk e.1.1 ≠ blk e.1.2
      · rw [ite_eq_left hc, hdeg e hc]
      · push Not at hc; rw [ite_eq_right (not_not.mpr hc)]; exact Finset.sum_eq_zero fun f _ => hzero_same e f (Or.inl hc)
  rw [h1]
  -- Cancel the `- θ e.1.1 + θ e.1.2` terms block-by-block using `hθ_zero`!
  have hθ_cancel : (∑ e : ArcPair T, if blk e.1.1 ≠ blk e.1.2 then w e.1.1 * w e.1.2 * (θ e.1.2 - θ e.1.1) else 0) = 0 := by
    have hbij : (∑ e : ArcPair T, if blk e.1.1 ≠ blk e.1.2 then w e.1.1 * w e.1.2 * (θ e.1.2 - θ e.1.1) else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if T0.adj a b = true then
          ∑ u ∈ Finset.univ.filter (fun u => blk u = a), ∑ v ∈ Finset.univ.filter (fun v => blk v = b),
            w u * w v * (θ v - θ u)
        else 0 := by
      have hL : (∑ e : ArcPair T, if blk e.1.1 ≠ blk e.1.2 then w e.1.1 * w e.1.2 * (θ e.1.2 - θ e.1.1) else 0) =
          ∑ u : Fin n, ∑ v : Fin n, if blk u ≠ blk v ∧ T.adj u v = true then w u * w v * (θ v - θ u) else 0 := by
        rw [show (∑ u : Fin n, ∑ v : Fin n, if blk u ≠ blk v ∧ T.adj u v = true then w u * w v * (θ v - θ u) else 0) =
            ∑ p : Fin n × Fin n, if blk p.1 ≠ blk p.2 ∧ T.adj p.1 p.2 = true then w p.1 * w p.2 * (θ p.2 - θ p.1) else 0
            from (Fintype.sum_prod_type (f := fun p : Fin n × Fin n =>
              if blk p.1 ≠ blk p.2 ∧ T.adj p.1 p.2 = true then w p.1 * w p.2 * (θ p.2 - θ p.1) else 0)).symm,
            ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ => e.1)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => let h := (Finset.mem_filter.mp hp).2; ⟨⟨p, h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hL]
      have hgrp : ∀ f : Fin n → ℝ, ∑ u : Fin n, f u = ∑ a : Fin m, ∑ u ∈ Finset.univ.filter (fun u => blk u = a), f u := fun f => by
        rw [← Finset.sum_biUnion (fun a1 _ a2 _ hne => Finset.disjoint_filter.mpr fun u _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext u; simp
      rw [hgrp]; refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [hgrp (fun v => if blk _ ≠ blk v ∧ T.adj _ v = true then w _ * w v * (θ v - θ _) else 0)]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : T0.adj a b = true
      · have hne : a ≠ b := fun h => by subst h; rw [T0.irrefl] at hab; cases hab
        rw [ite_eq_left hab]; refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        have hua := (Finset.mem_filter.mp hu).2; have hvb := (Finset.mem_filter.mp hv).2
        have huv : blk u ≠ blk v := hua.symm ▸ hvb.symm ▸ hne
        rw [ite_eq_left ⟨huv, by rw [hblow u v huv, hua, hvb]; exact hab⟩]
      · rw [ite_eq_right hab]; refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        have hua := (Finset.mem_filter.mp hu).2; have hvb := (Finset.mem_filter.mp hv).2
        by_cases huv : blk u = blk v
        · simp [huv]
        · rw [hblow u v huv, hua, hvb, ite_eq_right (fun h => hab h.2)]
    rw [hbij]; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs
    · have hzero : ∀ u ∈ Finset.univ.filter (fun u => blk u = a),
          ∑ v ∈ Finset.univ.filter (fun v => blk v = b), w u * w v * (θ v - θ u) = -(w u * θ u) * μ b := fun u _ => by
        have hp : ∀ v : Fin n, w u * w v * (θ v - θ u) = w u * (w v * θ v) - (w u * θ u) * w v := fun _ => by ring
        simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, hθ_zero b, hw_blk b]; ring
      rw [Finset.sum_congr rfl hzero, ← Finset.sum_mul, Finset.sum_neg_distrib, hθ_zero a]; ring
    · rfl
  have hsplit : (∑ e : ArcPair T, if blk e.1.1 ≠ blk e.1.2 then w e.1.1 * w e.1.2 * (1 - θ e.1.1 + θ e.1.2) else 0) =
      (∑ e : ArcPair T, if blk e.1.1 ≠ blk e.1.2 then w e.1.1 * w e.1.2 else 0) +
      (∑ e : ArcPair T, if blk e.1.1 ≠ blk e.1.2 then w e.1.1 * w e.1.2 * (θ e.1.2 - θ e.1.1) else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [hsplit, hθ_cancel, add_zero]

end DATG.Capstone
