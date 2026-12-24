/-
  LeanCH/DATG/AllQPowerBall.lean
  Stage `§5.17` Pure-`CH`-Closure Modular Leaf Module #3 (`Shot #4`, `neon_ch_closure_allq_l02_pb`):
  - **Part 1 — Exact Weighted `⇔` Unweighted Blowup Equivalence & Rigidity for All-`k` `PB(k)` (`Thm 4A`):**
    `indepBlowup_cumBall_eq`, `unweighted_pbK_implies_weighted_pbK`,
    `unweighted_pbK_implies_literalAllQCH_k_and_succ`,
    `pbK_double_dom_row_elim`, `pbK_minimal_ce_no_double_dom`,
    and `pbK_strongly_connected_delta_out_ge_two`.
  - **Part 2 — All-`k` 2-Regular Pointwise Ball Growth Theorem & Weighted `PB(k)` / `CH(k)` / `CH(k+1)` (`Thm 2`):**
    `tree_leaf_contraction_lemma`, `key_arc_count_lemma`,
    `twoRegular_pointwise_kBall_ge_two_k` (`|B_k^-(u)| ≥ 2k ∧ |B_k^+(u)| ≥ 2k` for ALL `k ≥ 2`),
    `twoRegular_weighted_pbK_and_CH_allK`, and `eulerian_maxDeg2_unweighted_pbK_allK`.
  - **Part 3 — All-`k` `k`-Unambiguous / `k$-Partite Cyclic Master Closure & `C_DD` `GM-PB(2)` (`Thm 3`):**
    `kUnambiguous_master_closure`, `kPartite_cyclic_is_kUnambiguous`, and `cdd_weighted_gmpb2`.
  - **Part 4 — Sharpened Prefix-Tail Theorem `N+` & High-Girth Weighted `L02(q)` Closure (`Thm 5`):**
    `sharpened_prefix_tail_Nplus`, `high_girth_bounded_outDeg_weighted_l02`, and
    `qfree6_maxDegOut2_weighted_l02_3`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.AllQOAIAndL02
import LeanCH.DATG.CayleyPBAndL03
import LeanCH.DATG.HalfRadius
import LeanCH.DATG.SkewPencilAndDeletion
import LeanCH.DATG.AutoReversalL02

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-- Local induced subdigraph helper (keeps `AllQPowerBall` a strict leaf module). -/
private def inducedDigraph {n m : ℕ} (D : OrientedDigraph n) (emb : Fin m → Fin n) :
    OrientedDigraph m where
  adj a b := D.adj (emb a) (emb b)
  irrefl a := D.irrefl (emb a)
  antisymm a b h := D.antisymm (emb a) (emb b) h

private lemma inducedDigraph_hasWalk {n m : ℕ} (D : OrientedDigraph n) (emb : Fin m → Fin n) :
    ∀ (t : ℕ) (a b : Fin m), (inducedDigraph D emb).hasWalk t a b → D.hasWalk t (emb a) (emb b)
  | 0, _, _, h => by change _ = _ at h; subst h; rfl
  | t + 1, _, _, ⟨c, hac, hcb⟩ => ⟨emb c, hac, inducedDigraph_hasWalk D emb t c _ hcb⟩

private lemma walk_to_path {n : ℕ} (D : OrientedDigraph n) :
    ∀ (r : ℕ) (a b : Fin n), D.hasWalk r a b →
      ∃ f : Fin (r + 1) → Fin n, f ⟨0, Nat.succ_pos r⟩ = a ∧ f ⟨r, Nat.lt_succ_self r⟩ = b ∧
        ∀ i : Fin r, D.adj (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self r)⟩)
          (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true
  | 0, a, b, h => by
      change a = b at h; subst h
      exact ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
  | r + 1, a, b, ⟨w, haw, hwb⟩ => by
      obtain ⟨g, hg0, hgr, hga⟩ := walk_to_path D r w b hwb
      refine ⟨fun i => if h0 : i.val = 0 then a else g ⟨i.val - 1, by omega⟩,
        by simp, by simp [hgr], fun i => ?_⟩
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceDIte, zero_add]
        have hstep : (if h : 1 = 0 then a else g ⟨1 - 1, by omega⟩) = g ⟨0, Nat.succ_pos r⟩ := by
          simp
        rw [hstep, hg0]; exact haw
      · simp only [h0, ↓reduceDIte, show i.val + 1 ≠ 0 by omega]
        have := hga ⟨i.val - 1, by omega⟩
        simpa [show i.val - 1 + 1 = i.val by omega] using this

private lemma path_sub_walk {n r : ℕ} (D : OrientedDigraph n) (f : Fin (r + 1) → Fin n)
    (hfa : ∀ i : Fin r, D.adj (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self r)⟩)
      (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true)
    (a b : ℕ) (hab : a ≤ b) (hbr : b ≤ r) :
    D.hasWalk (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := by
  have hgen : ∀ (d x : ℕ) (hx : x + d ≤ r),
      D.hasWalk d (f ⟨x, by omega⟩) (f ⟨x + d, by omega⟩) := by
    intro d; induction d with
    | zero => intro _ _; exact rfl
    | succ d ih =>
        intro x hx
        refine ⟨f ⟨x + 1, by omega⟩, hfa ⟨x, by omega⟩, ?_⟩
        have hw := ih (x + 1) (by omega)
        exact (show f ⟨x + 1 + d, by omega⟩ = f ⟨x + (d + 1), by omega⟩ from
          congrArg f (Fin.ext (by dsimp; omega))) ▸ hw
  have hw := hgen (b - a) a (by omega)
  have heq : (⟨a + (b - a), by omega⟩ : Fin (r + 1)) = ⟨b, by omega⟩ := Fin.ext (by dsimp; omega)
  rwa [heq] at hw

/-! ==========================================================================
    §5.17C. All-`k` `PB(k)` Blowup Equivalence, 2-Regular Pointwise Ball Growth,
            `k`-Unambiguous Master Closure, `C_DD` `GM-PB(2)`, & Theorem `N+`
    ========================================================================== -/

/-! ### Part 1 — All-`k` `PB(k)` Blowup Equivalence & Rigidity (`Thm 4A`) -/

/-- For every radius `k` and positive clone counts `m i > 0`, `cumBall k` in `indepBlowup D m`
    equals `cumBall k` in `D` on the projected types. -/
lemma indepBlowup_cumBall_eq {s k : ℕ} (D : OrientedDigraph s) (m : Fin s → ℕ)
    (hm : ∀ i : Fin s, 0 < m i) (u v : Fin (∑ i : Fin s, m i)) :
    let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
    (indepBlowup D m).cumBall k u v = D.cumBall k (e u).1 (e v).1 := by
  intro e
  have hproj : ∀ (t : ℕ) (a b : Fin (∑ i : Fin s, m i)),
      (indepBlowup D m).hasWalk t a b → D.hasWalk t (e a).1 (e b).1 := by
    intro t; induction t with
    | zero => intro a b h; subst h; rfl
    | succ t ih =>
        intro a b ⟨w, haw, hwb⟩
        exact ⟨(e w).1, by simpa [indepBlowup, e] using haw, ih w b hwb⟩
  have hlift : ∀ (t : ℕ) (a b : Fin (∑ i : Fin s, m i)), 1 ≤ t →
      D.hasWalk t (e a).1 (e b).1 → (indepBlowup D m).hasWalk t a b := by
    intro t; induction t with
    | zero => intro _ _ ht; omega
    | succ t ih =>
        intro a b _ ⟨w, haw, hwb⟩
        cases t with
        | zero =>
            change w = (e b).1 at hwb; subst w
            exact ⟨b, by change D.adj (e a).1 (e b).1 = true; exact haw, rfl⟩
        | succ t' =>
            let wm : Fin (∑ i : Fin s, m i) := e.symm ⟨w, ⟨0, hm w⟩⟩
            have hwm : (e wm).1 = w := congrArg Sigma.fst (e.apply_symm_apply ⟨w, ⟨0, hm w⟩⟩)
            exact ⟨wm, by change D.adj (e a).1 (e wm).1 = true; rwa [hwm],
              ih wm b (by omega) (by rwa [hwm])⟩
  apply Bool.eq_iff_iff.mpr
  rw [(indepBlowup D m).cumBall_eq_true_iff, D.cumBall_eq_true_iff]
  exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, hproj t u v hw⟩,
    fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, hlift t u v h1 hw⟩⟩

/-- **`Thm 4A(2)` (Exact Weighted `⇔` Unweighted Blowup Equivalence for All-`k` `PB(k)`):**
    If every unweighted `QFree(k)` digraph has a vertex `v` with `k * d⁺(v) ≤ |B_k^-(v)|`,
    then every weighted `QFree(k)` digraph satisfies `∀ x ∈ Δ_n, ∃ v, (P_k x)_v ≤ 0`! -/
theorem unweighted_pbK_implies_weighted_pbK {k : ℕ}
    (hU : ∀ (m : ℕ), 0 < m → ∀ (E : OrientedDigraph m), ¬E.hasDirectedCycleLe k →
      ∃ v : Fin m, k * (E.outNbrs v).card ≤ (E.kInBall k v).card)
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (_hx_sum : ∑ i, x i = 1) :
    ∃ v : Fin n, (pbkMat k D).mulVec x v ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨im, _, him⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n => (pbkMat k D).mulVec x i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set δ : ℝ := (pbkMat k D).mulVec x im
  have hδ_pos : 0 < δ := hpos im
  let Mb : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |pbkMat k D i j|
  have hMb_pos : 0 < Mb := by positivity
  set η : ℝ := δ / (2 * Mb)
  have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
  have hex_q : ∀ i : Fin n, ∃ qi : ℚ, 0 < qi ∧ x i < (qi : ℝ) ∧ (qi : ℝ) < x i + η := fun i => by
    obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (show x i < x i + η by linarith)
    exact ⟨qi, by exact_mod_cast (lt_of_le_of_lt (hx_nn i) h1), h1, h2⟩
  choose qw hqw_pos hqw_gt hqw_lt using hex_q
  let w : Fin n → ℝ := fun i => (qw i : ℝ)
  have hrw_pos : ∀ i : Fin n, 0 < (pbkMat k D).mulVec w i := fun i => by
    have hdiff : |(pbkMat k D).mulVec w i - (pbkMat k D).mulVec x i| ≤ η * Mb := by
      calc |(pbkMat k D).mulVec w i - (pbkMat k D).mulVec x i|
          = |∑ j, pbkMat k D i j * (w j - x j)| := by
              simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
        _ ≤ ∑ j, |pbkMat k D i j| * |w j - x j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact le_rfl)
        _ ≤ ∑ j, |pbkMat k D i j| * η := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hqw_gt j], by linarith [hqw_lt j]⟩)
                (abs_nonneg _)
        _ = η * ∑ j, |pbkMat k D i j| := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ η * Mb := mul_le_mul_of_nonneg_left (by
              dsimp only [Mb]
              have hle : ∑ j : Fin n, |pbkMat k D i j| ≤ ∑ a : Fin n, ∑ j : Fin n, |pbkMat k D a j| :=
                Finset.single_le_sum (f := fun a => ∑ j : Fin n, |pbkMat k D a j|)
                  (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
              linarith) (le_of_lt hη_pos)
    have hηM : η * Mb = δ / 2 := by dsimp only [η]; field_simp [ne_of_gt hMb_pos]
    linarith [(abs_le.mp hdiff).1, him i (Finset.mem_univ i), hηM]
  let K : ℕ := ∏ i : Fin n, (qw i).den
  have hK_pos : 0 < K := Finset.prod_pos fun i _ => (qw i).den_pos
  let mult : Fin n → ℕ := fun i => (qw i * (K : ℚ)).num.toNat
  have hmult_eq : ∀ i, (mult i : ℚ) = qw i * (K : ℚ) := fun i => by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j : Fin n => (qw j).den) (Finset.mem_univ i)
    have hqK : qw i * (K : ℚ) = ((qw i).num * (t : ℤ) : ℚ) := by
      have hdne : ((qw i).den : ℚ) ≠ 0 := by exact_mod_cast (qw i).den_pos.ne'
      calc qw i * (K : ℚ) = (((qw i).num : ℚ) / ((qw i).den : ℚ)) * (((qw i).den : ℚ) * (t : ℚ)) := by
            rw [Rat.num_div_den]; congr 1
            rw [show K = (qw i).den * t from ht, Nat.cast_mul]
        _ = ((qw i).num * (t : ℤ) : ℚ) := by field_simp [hdne]; push_cast; rfl
    have hnn : 0 ≤ (qw i).num * (t : ℤ) := by
      have : 0 ≤ qw i * (K : ℚ) := mul_nonneg (le_of_lt (hqw_pos i)) (by positivity)
      rw [hqK] at this; exact_mod_cast this
    rw [show mult i = ((qw i).num * (t : ℤ)).toNat by dsimp [mult]; rw [hqK]; norm_cast, hqK]
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hmult_pos : ∀ i, 0 < mult i := fun i => by
    have : (0 : ℚ) < (mult i : ℚ) := by rw [hmult_eq i]; exact mul_pos (hqw_pos i) (by exact_mod_cast hK_pos)
    exact_mod_cast this
  let B := indepBlowup D mult
  let e : Fin (∑ i : Fin n, mult i) ≃ Σ i : Fin n, Fin (mult i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  have hN_pos : 0 < ∑ i : Fin n, mult i :=
    Finset.sum_pos (fun i _ => hmult_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨u, hu⟩ := hU _ hN_pos B (indepBlowup_not_hasDirectedCycleLe D mult hfree)
  have hsum_B : ∀ f : Fin n → ℕ, ∑ v : Fin (∑ i, mult i), f (e v).1 = ∑ j : Fin n, f j * mult j :=
    fun f => by
      calc _ = ∑ s : Σ j : Fin n, Fin (mult j), f s.1 := Equiv.sum_comp e _
        _ = ∑ j, ∑ _a : Fin (mult j), f j := Fintype.sum_sigma _
        _ = ∑ j, f j * mult j := Finset.sum_congr rfl fun j _ => by simp [Finset.sum_const, mul_comm]
  have hout : (B.outNbrs u).card = ∑ j : Fin n, (if D.adj (e u).1 j = true then 1 else 0) * mult j := by
    rw [OrientedDigraph.outNbrs, Finset.card_filter]
    exact hsum_B (fun j => if D.adj (e u).1 j = true then 1 else 0)
  have hinB : (B.kInBall k u).card = ∑ j : Fin n, (if D.cumBall k j (e u).1 = true then 1 else 0) * mult j := by
    rw [OrientedDigraph.kInBall, Finset.card_filter]
    have hcb : ∀ v, B.cumBall k v u = D.cumBall k (e v).1 (e u).1 := fun v =>
      indepBlowup_cumBall_eq D mult hmult_pos v u
    simp_rw [hcb]; exact hsum_B (fun j => if D.cumBall k j (e u).1 = true then 1 else 0)
  rw [hout, hinB] at hu
  have hR : (k : ℝ) * ∑ j, (if D.adj (e u).1 j = true then (1 : ℝ) else 0) * (mult j : ℝ) ≤
      ∑ j, (if D.cumBall k j (e u).1 = true then (1 : ℝ) else 0) * (mult j : ℝ) := by
    exact_mod_cast hu
  have hm_real : ∀ j, (mult j : ℝ) = w j * (K : ℝ) := fun j => by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hmult_eq j)
    simpa [w] using h
  have hpb_eq : (pbkMat k D).mulVec w (e u).1 * (K : ℝ) =
      (k : ℝ) * ∑ j, (if D.adj (e u).1 j = true then (1 : ℝ) else 0) * (mult j : ℝ) -
      ∑ j, (if D.cumBall k j (e u).1 = true then (1 : ℝ) else 0) * (mult j : ℝ) := by
    simp only [pbkMat, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, OrientedDigraph.adjMat, kBallMat, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, hm_real]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  nlinarith [hrw_pos (e u).1, hpb_eq, hR]

/-- **`Thm 4A(2)` (Capstone Bridge — Pure Unweighted `PB(k)` Closes `CH(k)` AND `CH(k + 1)`):**
    If every unweighted `QFree(k)` digraph (`k ≥ 2`) has a vertex `v` with
    `k * d⁺(v) ≤ |B_k^-(v)|`, then unrestricted `LiteralAllQCH k ∧ LiteralAllQCH (k + 1)` hold! -/
theorem unweighted_pbK_implies_literalAllQCH_k_and_succ {k : ℕ}
    (hU : ∀ (m : ℕ), 0 < m → ∀ (E : OrientedDigraph m), ¬E.hasDirectedCycleLe k →
      ∃ v : Fin m, k * (E.outNbrs v).card ≤ (E.kInBall k v).card) :
    LiteralAllQCH k ∧ LiteralAllQCH (k + 1) := by
  constructor
  · intro n hn D hdeg
    by_contra hfree
    obtain ⟨v, hv⟩ := hU n hn D hfree
    have hnot : v ∉ D.kInBall k v := D.self_not_mem_kInBall hfree v
    have hle : (D.kInBall k v).card + 1 ≤ n := by
      have := Finset.card_le_univ (insert v (D.kInBall k v))
      rw [Finset.card_insert_of_notMem hnot, Fintype.card_fin] at this; exact this
    have hd := hdeg v
    change k * (D.outNbrs v).card ≥ n at hd; omega
  · intro n hn D hdeg
    by_contra hfree1
    have hfree : ¬D.hasDirectedCycleLe k := D.not_hasDirectedCycleLe_of_le (Nat.le_succ k) hfree1
    obtain ⟨v, hv⟩ := hU n hn D hfree
    have hdisj : Disjoint (D.outNbrs v) (D.kInBall k v) := D.outNbrs_disjoint_kInBall hfree1 v
    have hnot : v ∉ D.outNbrs v ∪ D.kInBall k v := fun hm =>
      (Finset.mem_union.mp hm).elim
        (fun hO => by have := (Finset.mem_filter.mp hO).2; rw [D.irrefl] at this; cases this)
        (D.self_not_mem_kInBall hfree v)
    have hle : (D.outNbrs v).card + (D.kInBall k v).card + 1 ≤ n := by
      have := Finset.card_le_univ (insert v (D.outNbrs v ∪ D.kInBall k v))
      rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
        Fintype.card_fin] at this; exact this
    have hd := hdeg v
    change (k + 1) * (D.outNbrs v).card ≥ n at hd
    rw [add_mul, one_mul] at hd; omega

/-- **`Thm 4A(1)` / `AG-4E(3)` (All-`k` `PB(k)` Double-Domination Row Elimination):**
    For ALL `k ≥ 1`, on any `QFree(k)` digraph, every double-dominating arc `u → v` satisfies
    `P_k[v, j] ≤ P_k[u, j] - k δ_{j, v} - δ_{j, u}` entrywise! -/
theorem pbK_double_dom_row_elim {n k : ℕ} (hk : 1 ≤ k) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k) (u v : Fin n)
    (huv : D.adj u v = true) (hdd : IsDoubleDomArc D u v) (j : Fin n) :
    pbkMat k D v j ≤ pbkMat k D u j -
      (if j = v then (k : ℝ) else 0) - (if j = u then (1 : ℝ) else 0) := by
  have huv_ne : u ≠ v := fun h => by subst h; rw [D.irrefl] at huv; cases huv
  have hA : D.adjMat v j ≤ D.adjMat u j - (if j = v then 1 else 0) := by
    simp only [OrientedDigraph.adjMat, Matrix.of_apply]
    by_cases hjv : j = v
    · subst hjv; simp [D.irrefl, huv]
    · simp only [hjv, ↓reduceIte, sub_zero]
      by_cases hvj : D.adj v j = true
      · rw [ite_eq_left hvj, ite_eq_left ((Finset.mem_filter.mp (hdd.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩))).2)]
      · rw [ite_eq_right hvj]; split_ifs <;> norm_num
  have hlast : ∀ (t : ℕ) (a b : Fin n), D.hasWalk (t + 1) a b →
      ∃ w : Fin n, D.hasWalk t a w ∧ D.adj w b = true := fun t => by
    induction t with
    | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst z; exact ⟨a, rfl, haz⟩
    | succ t ih =>
        intro a b ⟨z, haz, hzb⟩
        obtain ⟨w, hzw, hwb⟩ := ih z b hzb
        exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
  have hH : kBallMat k D j u ≤ kBallMat k D j v - (if j = u then 1 else 0) := by
    simp only [kBallMat, Matrix.of_apply]
    by_cases hju : j = u
    · subst hju
      have hf : D.cumBall k j j = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k j j).mp h
        exact hfree ⟨t, h1, h2, j, hw⟩
      have ht : D.cumBall k j v = true := (D.cumBall_eq_true_iff k j v).mpr ⟨1, le_rfl, hk, ⟨v, huv, rfl⟩⟩
      simp [hf, ht]
    · simp only [hju, ↓reduceIte, sub_zero]
      by_cases hcu : D.cumBall k j u = true
      · obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k j u).mp hcu
        have hcv : D.cumBall k j v = true := (D.cumBall_eq_true_iff k j v).mpr <| by
          by_cases hlt : t < k
          · exact ⟨t + 1, by omega, by omega, D.hasWalk_trans hw ⟨v, huv, rfl⟩⟩
          · have htk : t = k := by omega
            subst htk
            cases t with
            | zero => omega
            | succ t' =>
                obtain ⟨w, hjw, hwu⟩ := hlast t' j u hw
                have hwv : D.adj w v = true :=
                  (Finset.mem_filter.mp (hdd.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu⟩))).2
                exact ⟨t' + 1, by omega, le_rfl, D.hasWalk_trans hjw ⟨v, hwv, rfl⟩⟩
        simp [hcu, hcv]
      · simp [hcu]; split_ifs <;> norm_num
  have hpb : ∀ a, pbkMat k D a j = (k : ℝ) * D.adjMat a j - kBallMat k D j a := fun a => by
    simp [pbkMat]
  rw [hpb v, hpb u]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  by_cases hjv : j = v
  · subst hjv; simp only [↓reduceIte, huv_ne.symm] at hA hH ⊢; nlinarith
  · by_cases hju : j = u
    · subst hju; simp only [↓reduceIte, hjv] at hA hH ⊢; nlinarith
    · simp only [hjv, hju, ↓reduceIte] at hA hH ⊢; nlinarith

/-- Any `QFree(k)` digraph admitting a strictly positive vector `x > 0` with constant positive
    `PB(k)` row sum `(P_k x)_i = δ > 0` (such as a vertex-minimal `PB(k)` CE) has NO double-dominating arcs! -/
theorem pbK_minimal_ce_no_double_dom {n k : ℕ} (hk : 1 ≤ k) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k) (x : Fin n → ℝ) (hx_pos : ∀ i, 0 < x i) (δ : ℝ)
    (heq : ∀ i, (pbkMat k D).mulVec x i = δ) (u v : Fin n)
    (huv : D.adj u v = true) (hdd : IsDoubleDomArc D u v) : False := by
  have hle : (pbkMat k D).mulVec x v ≤ (pbkMat k D).mulVec x u - (k : ℝ) * x v - x u := by
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ j, pbkMat k D v j * x j
        ≤ ∑ j, (pbkMat k D u j - (if j = v then (k : ℝ) else 0) - (if j = u then (1 : ℝ) else 0)) * x j :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (pbK_double_dom_row_elim hk D hfree u v huv hdd j) (le_of_lt (hx_pos j))
      _ = _ := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [heq v, heq u] at hle
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  nlinarith [hx_pos u, hx_pos v]

/-- **`Thm 4A(2)` (`δ⁺ ≥ 2` Floor for Strongly Connected Unweighted `PB(k)` CEs):**
    In every strongly connected `QFree(k)` digraph of order `n ≥ 2`, `|B_k^-(u)| ≥ k` at every vertex `u`,
    so any vertex violating unweighted `PB(k)` (`|B_k^-(u)| < k d⁺(u)`) has `d⁺(u) ≥ 2`! -/
theorem pbK_strongly_connected_delta_out_ge_two {n k : ℕ} (hk : 1 ≤ k) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k)
    (hsc : ∀ a b : Fin n, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t a b)
    (hce : ∀ u : Fin n, (D.kInBall k u).card < k * (D.outNbrs u).card) (u : Fin n) :
    2 ≤ (D.outNbrs u).card := by
  classical
  have hge_k : k ≤ (D.kInBall k u).card := by
    have hex_cyc : ∃ L : ℕ, 1 ≤ L ∧ D.hasWalk L u u := by
      have hne_out : (D.outNbrs u).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have := hce u; simp [he] at this
      obtain ⟨w, hw⟩ := hne_out
      have huw : D.adj u w = true := (Finset.mem_filter.mp hw).2
      have hne : w ≠ u := fun h => by subst h; rw [D.irrefl] at huw; cases huw
      obtain ⟨t, ht1, hwt⟩ := hsc w u hne
      exact ⟨t + 1, by omega, ⟨w, huw, hwt⟩⟩
    let L : ℕ := Nat.find hex_cyc
    obtain ⟨hL1, hLcyc⟩ := Nat.find_spec hex_cyc
    have hL_gt : k < L := by
      by_contra hle; push Not at hle; exact hfree ⟨L, hL1, hle, u, hLcyc⟩
    obtain ⟨f, hf0, hfL, hfa⟩ := walk_to_path D L u u hLcyc
    let emb : Fin k → Fin n := fun s => f ⟨L - (s.val + 1), by omega⟩
    have hemb_inj : Function.Injective emb := fun s1 s2 heq => by
      by_contra hne
      have hne' : s1.val ≠ s2.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hw := path_sub_walk D f hfa (L - (s2.val + 1)) (L - (s1.val + 1)) (by omega) (by omega)
        dsimp only [emb] at heq; rw [heq] at hw
        exact hfree ⟨_, by omega, by omega, _, hw⟩
      · have hw := path_sub_walk D f hfa (L - (s1.val + 1)) (L - (s2.val + 1)) (by omega) (by omega)
        dsimp only [emb] at heq; rw [heq] at hw
        exact hfree ⟨_, by omega, by omega, _, hw⟩
    have hemb_mem : ∀ s : Fin k, emb s ∈ D.kInBall k u := fun s => by
      have hw := path_sub_walk D f hfa (L - (s.val + 1)) L (by omega) le_rfl
      rw [hfL] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff k _ u).mpr ⟨L - (L - (s.val + 1)), by omega, by omega, hw⟩⟩
    calc k = (Finset.univ.image emb).card := by
            rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (D.kInBall k u).card := Finset.card_le_card fun x hx => by
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact hemb_mem s
  have hlt := hce u; nlinarith

/-! ### Part 2 — All-`k` 2-Regular Pointwise Ball Growth Theorem (`Thm 2`) -/

/-- Simple undirected connectivity on a finite subset `T` with respect to an oriented `adj`. -/
private def UndirConn {V : Type*} (adj : V → V → Bool) (T : Finset V) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ (adj x y = true ∨ adj y x = true)) a b

/-- Directed walk inside a subset `T` of exact length `p`. -/
private def walkIn {V : Type*} (adj : V → V → Bool) (T : Finset V) : ℕ → V → V → Prop
  | 0, a, b => a = b ∧ a ∈ T
  | p + 1, a, b => a ∈ T ∧ ∃ w ∈ T, adj a w = true ∧ walkIn adj T p w b

/-- Deleting a degree-1 leaf `w1` from an undirected tree `T` keeps `T.erase w1` connected
    and drops the arc count by `1`. -/
private lemma tree_erase_leaf_conn {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (_irrefl : ∀ x, adj x x = false) (_antisymm : ∀ x y, adj x y = true → adj y x = false)
    (T : Finset V) (hconn : UndirConn adj T)
    (w1 u : V) (hw1 : w1 ∈ T) (hu : u ∈ T) (hwu : w1 ≠ u)
    (huniq : ∀ z ∈ T, (adj w1 z = true ∨ adj z w1 = true) → z = u) :
    UndirConn adj (T.erase w1) := by
  let R := fun x y => x ∈ T ∧ y ∈ T ∧ (adj x y = true ∨ adj y x = true)
  let R' := fun x y => x ∈ T.erase w1 ∧ y ∈ T.erase w1 ∧ (adj x y = true ∨ adj y x = true)
  -- First show any `R`-chain from `a` to `b` (`a, b ≠ w1`) can be replaced by an `R'`-chain!
  have hremove : ∀ a b, Relation.ReflTransGen R a b → a ∈ T.erase w1 → b ∈ T.erase w1 →
      Relation.ReflTransGen R' a b := by
    intro a b hpath
    -- Strengthen induction: `a ∈ T.erase w1 → (b = w1 → R'^* a u) ∧ (b ≠ w1 → R'^* a b)`!
    have hstr : ∀ x y, Relation.ReflTransGen R x y → x ∈ T.erase w1 →
        (y = w1 → Relation.ReflTransGen R' x u) ∧ (y ≠ w1 → Relation.ReflTransGen R' x y) := by
      intro x y hxy hx
      induction hxy with
      | refl => exact ⟨fun h => absurd h (Finset.mem_erase.mp hx).1, fun _ => Relation.ReflTransGen.refl⟩
      | @tail b c _ hbc ih =>
          refine ⟨fun hc => ?_, fun hc => ?_⟩
          · subst hc
            have hbu : b = u := huniq b hbc.1 (hbc.2.2.elim Or.inr Or.inl)
            exact ih.2 (hbu ▸ hwu.symm) |> fun h => hbu ▸ h
          · by_cases hbw : b = w1
            · subst hbw
              have hcu : c = u := huniq c hbc.2.1 hbc.2.2
              subst hcu; exact ih.1 rfl
            · exact (ih.2 hbw).tail ⟨Finset.mem_erase.mpr ⟨hbw, hbc.1⟩,
                Finset.mem_erase.mpr ⟨hc, hbc.2.1⟩, hbc.2.2⟩
    intro ha hb; exact (hstr a b hpath ha).2 (Finset.mem_erase.mp hb).1
  intro a ha b hb
  exact hremove a b (hconn a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)) ha hb

/-- **Tree-Leaf-Contraction Lemma (`Shot #4 Thm 2` Step 3 — Self-Contained!):**
    For any `L ≥ 4`, NO finite oriented tree `T` (`1 ≤ |T| ≤ L - 4`, `UndirConn`, `e(T) = |T| - 1`,
    `d⁺_T, d⁻_T ≤ 2`) admits pairwise disjoint `IC, OC : V → Finset (ZMod L)` with
    `|IC w| = 2 - d⁻_T(w)`, `|OC w| = 2 - d⁺_T(w)`, and the Single-Bounce Interval Invariant `(⋆)`. -/
theorem tree_leaf_contraction_lemma {V : Type*} [DecidableEq V] {L : ℕ} (hL : 4 ≤ L) :
    ∀ (t : ℕ), 1 ≤ t → t ≤ L - 4 →
    ∀ (T : Finset V) (adj : V → V → Bool),
      T.card = t →
      (∀ x, adj x x = false) →
      (∀ x y, adj x y = true → adj y x = false) →
      UndirConn adj T →
      (∑ x ∈ T, (T.filter fun y => adj x y = true).card) + 1 = t →
      (∀ x ∈ T, (T.filter fun y => adj x y = true).card ≤ 2) →
      (∀ x ∈ T, (T.filter fun y => adj y x = true).card ≤ 2) →
      ∀ (IC OC : V → Finset (ZMod L)),
        (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (IC a) (IC b)) →
        (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (OC a) (OC b)) →
        (∀ w ∈ T, (IC w).card = 2 - (T.filter fun y => adj y w = true).card) →
        (∀ w ∈ T, (OC w).card = 2 - (T.filter fun y => adj w y = true).card) →
        (∀ (p : ℕ), p < t → ∀ wa ∈ T, ∀ wb ∈ T, walkIn adj T p wa wb →
          ∀ x ∈ IC wa, ∀ y ∈ OC wb, 1 ≤ (y - x).val ∧ (y - x).val ≤ p + 2) →
        False := by
  have : NeZero L := ⟨by omega⟩
  have hsub_val_ne : ∀ (a : ZMod L), a - 1 ≠ a - 2 := fun a heq => by
    have h1 : (1 : ZMod L) = 2 := by linear_combination -heq
    have h2 : (1 : ZMod L) = 0 := by linear_combination -h1
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  have hval_eq_iff_mem : ∀ (x y : ZMod L),
      (1 ≤ (y - x).val ∧ (y - x).val ≤ 2) → x = y - 1 ∨ x = y - 2 := fun x y ⟨h1, h2⟩ => by
    have hv : (y - x).val = 1 ∨ (y - x).val = 2 := by omega
    rcases hv with hv1 | hv2
    · left
      have heq : y - x = 1 := by
        calc y - x = ((y - x).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
          _ = 1 := by rw [hv1]; norm_num
      linear_combination -heq
    · right
      have heq : y - x = 2 := by
        calc y - x = ((y - x).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
          _ = 2 := by rw [hv2]; norm_num
      linear_combination -heq
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht1 htL T adj hTc hirr hanti hconn he_eq hdo_le hdi_le IC OC hdI hdO hcI hcO hstar
    -- Helper: any walk in a tree of length `p ≥ 1` has no repeated vertex? Even simpler:
    -- `hstar` is stated for ALL `p < t`, and we only ever need `walkIn adj T' p u wb` with `p < t - 1`!
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hTc
      have hdo0 : (({w} : Finset V).filter fun y => adj w y = true).card = 0 := by
        simp [hirr w]
      have hdi0 : (({w} : Finset V).filter fun y => adj y w = true).card = 0 := by
        simp [hirr w]
      have hIC2 : (IC w).card = 2 := by rw [hcI w (Finset.mem_singleton_self w), hdi0]
      have hOC2 : (OC w).card = 2 := by rw [hcO w (Finset.mem_singleton_self w), hdo0]
      obtain ⟨y1, y2, hy12, hOC_eq⟩ := Finset.card_eq_two.mp hOC2
      have hsub1 : IC w ⊆ ({y1 - 1, y1 - 2} : Finset (ZMod L)) := fun x hx => by
        have := hstar 0 (by omega) w (by simp) w (by simp) ⟨rfl, by simp⟩ x hx y1 (by rw [hOC_eq]; simp)
        rcases hval_eq_iff_mem x y1 this with rfl | rfl <;> simp
      have hsub2 : IC w ⊆ ({y2 - 1, y2 - 2} : Finset (ZMod L)) := fun x hx => by
        have := hstar 0 (by omega) w (by simp) w (by simp) ⟨rfl, by simp⟩ x hx y2 (by rw [hOC_eq]; simp)
        rcases hval_eq_iff_mem x y2 this with rfl | rfl <;> simp
      have heq1 : IC w = {y1 - 1, y1 - 2} :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [hIC2, Finset.card_pair (hsub_val_ne y1)])
      have heq2 : IC w = {y2 - 1, y2 - 2} :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [hIC2, Finset.card_pair (hsub_val_ne y2)])
      have hset : ({y1 - 1, y1 - 2} : Finset (ZMod L)) = {y2 - 1, y2 - 2} := heq1.symm.trans heq2
      have hm1 : y1 - 1 ∈ ({y2 - 1, y2 - 2} : Finset (ZMod L)) := hset ▸ by simp
      have hm2 : y1 - 2 ∈ ({y2 - 1, y2 - 2} : Finset (ZMod L)) := hset ▸ by simp
      rcases Finset.mem_insert.mp hm1 with h1 | h1
      · exact hy12 (by linear_combination h1)
      · have h1' : y1 - 1 = y2 - 2 := Finset.mem_singleton.mp h1
        rcases Finset.mem_insert.mp hm2 with h2 | h2
        · have h2' : y1 - 2 = y2 - 1 := h2
          have htwo0 : (2 : ZMod L) = 0 := by linear_combination h1' - h2'
          have hv := congrArg ZMod.val htwo0
          rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (show 2 < L by omega),
            ZMod.val_zero] at hv
          omega
        · exact hsub_val_ne y1 (h1'.trans (Finset.mem_singleton.mp h2).symm)
    · -- `t ≥ 2`: find a leaf `w1 ∈ T` with `d⁺_T(w1) + d⁻_T(w1) = 1`!
      have ht2 : 2 ≤ t := by omega
      have hsum_in : ∑ x ∈ T, (T.filter fun y => adj y x = true).card =
          ∑ x ∈ T, (T.filter fun y => adj x y = true).card := by
        calc _ = ∑ x ∈ T, ∑ y ∈ T, if adj y x = true then 1 else 0 :=
                Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
          _ = ∑ y ∈ T, ∑ x ∈ T, if adj y x = true then 1 else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm
      have hsum_deg : ∑ x ∈ T, ((T.filter fun y => adj x y = true).card +
          (T.filter fun y => adj y x = true).card) = 2 * (t - 1) := by
        rw [Finset.sum_add_distrib, hsum_in]; omega
      have hex_leaf : ∃ w1 ∈ T, (T.filter fun y => adj w1 y = true).card +
          (T.filter fun y => adj y w1 = true).card = 1 := by
        have hpos_deg : ∀ x ∈ T, 1 ≤ (T.filter fun y => adj x y = true).card +
            (T.filter fun y => adj y x = true).card := fun x hx => by
          obtain ⟨b, hb, hxb⟩ : ∃ b ∈ T, b ≠ x := by
            by_contra hall; push Not at hall
            have : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => (hall a ha).trans (hall b hb).symm
            omega
          have hp := hconn x hx b hb
          cases hp with
          | refl => exact absurd rfl hxb
          | @tail c _ _ hcb =>
              -- Take first step from `x`!
              have hfirst : ∀ y, Relation.ReflTransGen (fun p q => p ∈ T ∧ q ∈ T ∧ (adj p q = true ∨ adj q p = true)) x y →
                  y ≠ x → ∃ z ∈ T, adj x z = true ∨ adj z x = true := by
                intro y hy; induction hy using Relation.ReflTransGen.head_induction_on with
                | refl => intro h; exact absurd rfl h
                | @head p q hpq _ ihq =>
                    intro _; exact ⟨q, hpq.2.1, hpq.2.2⟩
              obtain ⟨z, hzT, hxz⟩ := hfirst b (hconn x hx b hb) hxb
              rcases hxz with h1 | h2
              · have hc : 0 < (T.filter fun y => adj x y = true).card :=
                  Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzT, h1⟩⟩
                omega
              · have hc : 0 < (T.filter fun y => adj y x = true).card :=
                  Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzT, h2⟩⟩
                omega
        by_contra hall; push Not at hall
        have hge2 : ∑ x ∈ T, 2 ≤ ∑ x ∈ T, ((T.filter fun y => adj x y = true).card +
            (T.filter fun y => adj y x = true).card) :=
          Finset.sum_le_sum fun x hx => by have := hpos_deg x hx; have := hall x hx; omega
        rw [Finset.sum_const, smul_eq_mul, hTc, hsum_deg] at hge2; omega
      obtain ⟨w1, hw1, hdeg1⟩ := hex_leaf
      let T' := T.erase w1
      have hT'c : T'.card = t - 1 := by rw [Finset.card_erase_of_mem hw1, hTc]
      -- Type A vs Type B leaf!
      by_cases htypeA : (T.filter fun y => adj w1 y = true).card = 1
      · have hdi0 : (T.filter fun y => adj y w1 = true).card = 0 := by omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp htypeA
        have hu_mem : u ∈ T.filter fun y => adj w1 y = true := hu_eq ▸ Finset.mem_singleton_self u
        have huT : u ∈ T := (Finset.mem_filter.mp hu_mem).1
        have hw1u : adj w1 u = true := (Finset.mem_filter.mp hu_mem).2
        have hne_wu : w1 ≠ u := fun h => by subst h; rw [hirr] at hw1u; cases hw1u
        have huniq : ∀ z ∈ T, (adj w1 z = true ∨ adj z w1 = true) → z = u := fun z hz h => by
          rcases h with h1 | h2
          · have : z ∈ ({u} : Finset V) := hu_eq ▸ Finset.mem_filter.mpr ⟨hz, h1⟩
            exact Finset.mem_singleton.mp this
          · have : z ∈ T.filter fun y => adj y w1 = true := Finset.mem_filter.mpr ⟨hz, h2⟩
            rw [Finset.card_eq_zero.mp hdi0] at this; cases this
        have hconn' : UndirConn adj T' := tree_erase_leaf_conn adj hirr hanti T hconn w1 u hw1 huT hne_wu huniq
        have hOC1 : (OC w1).card = 1 := by rw [hcO w1 hw1, htypeA]
        have hIC2 : (IC w1).card = 2 := by rw [hcI w1 hw1, hdi0]
        obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hOC1
        have hsub : IC w1 ⊆ ({y0 - 1, y0 - 2} : Finset (ZMod L)) := fun x hx => by
          have := hstar 0 (by omega) w1 hw1 w1 hw1 ⟨rfl, hw1⟩ x hx y0 (by rw [hy0_eq]; simp)
          rcases hval_eq_iff_mem x y0 this with rfl | rfl <;> simp
        have hICw1_eq : IC w1 = {y0 - 1, y0 - 2} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hIC2, Finset.card_pair (hsub_val_ne y0)])
        have hy1_mem : y0 - 1 ∈ IC w1 := by rw [hICw1_eq]; simp
        have hy2_mem : y0 - 2 ∈ IC w1 := by rw [hICw1_eq]; simp
        let IC' : V → Finset (ZMod L) := fun w => if w = u then insert (y0 - 1) (IC u) else IC w
        have hy1_not_IC : ∀ w ∈ T', y0 - 1 ∉ IC w := fun w hw hm =>
          Finset.disjoint_left.mp (hdI w (Finset.mem_of_mem_erase hw) w1 hw1 (Finset.mem_erase.mp hw).1) hm hy1_mem
        have he' : (∑ x ∈ T', (T'.filter fun y => adj x y = true).card) + 1 = t - 1 := by
          have hsep : ∑ x ∈ T, (T.filter fun y => adj x y = true).card =
              (T.filter fun y => adj w1 y = true).card + ∑ x ∈ T', (T.filter fun y => adj x y = true).card :=
            (Finset.add_sum_erase T _ hw1).symm
          have hrest : ∑ x ∈ T', (T.filter fun y => adj x y = true).card =
              ∑ x ∈ T', (T'.filter fun y => adj x y = true).card :=
            Finset.sum_congr rfl fun x hx => by
              congr 1; ext z; simp only [T', Finset.mem_filter, Finset.mem_erase]
              refine ⟨fun ⟨hzT, hxz⟩ => ⟨⟨(fun hzw => by
                rw [hzw] at hxz
                have hm : x ∈ T.filter fun y => adj y w1 = true :=
                  Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx, hxz⟩
                rw [Finset.card_eq_zero.mp hdi0] at hm; cases hm), hzT⟩, hxz⟩,
                fun ⟨⟨_, hzT⟩, hxz⟩ => ⟨hzT, hxz⟩⟩
          rw [hsep, htypeA, hrest] at he_eq; omega
        have hout_eq' : ∀ x ∈ T', (T'.filter fun y => adj x y = true).card = (T.filter fun y => adj x y = true).card :=
          fun x hx => by
            congr 1; ext z; simp only [T', Finset.mem_filter, Finset.mem_erase]
            refine ⟨fun ⟨⟨_, hzT⟩, hxz⟩ => ⟨hzT, hxz⟩, fun ⟨hzT, hxz⟩ => ⟨⟨(fun hzw => by
              rw [hzw] at hxz
              have hm : x ∈ T.filter fun y => adj y w1 = true :=
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx, hxz⟩
              rw [Finset.card_eq_zero.mp hdi0] at hm; cases hm), hzT⟩, hxz⟩⟩
        have hin_eq' : ∀ x ∈ T', (T'.filter fun y => adj y x = true).card =
            if x = u then (T.filter fun y => adj y x = true).card - 1
            else (T.filter fun y => adj y x = true).card := fun x hx => by
          by_cases hxu : x = u
          · subst hxu; simp only [↓reduceIte]
            have hf : (T'.filter fun y => adj y x = true) = (T.filter fun y => adj y x = true).erase w1 := by
              ext z; simp [T', Finset.mem_filter, Finset.mem_erase, and_assoc]
            rw [hf, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw1, hw1u⟩)]
          · simp only [hxu, ↓reduceIte]; congr 1; ext z
            simp only [T', Finset.mem_filter, Finset.mem_erase]
            refine ⟨fun ⟨⟨_, hzT⟩, hzx⟩ => ⟨hzT, hzx⟩, fun ⟨hzT, hzx⟩ => ⟨⟨fun hzw => by
              subst hzw; exact hxu (huniq x (Finset.mem_of_mem_erase hx) (Or.inl hzx)), hzT⟩, hzx⟩⟩
        refine ih (t - 1) (by omega) (by omega) (by omega) T' adj hT'c hirr hanti hconn' he'
          (fun x hx => by rw [hout_eq' x hx]; exact hdo_le x (Finset.mem_of_mem_erase hx))
          (fun x hx => by rw [hin_eq' x hx]; split_ifs <;> [exact (Nat.sub_le _ _).trans (hdi_le x (Finset.mem_of_mem_erase hx)); exact hdi_le x (Finset.mem_of_mem_erase hx)])
          IC' OC
          (fun a ha b hb hab => by
            dsimp only [IC']
            have hdb := hdI a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
            by_cases hau : a = u
            · subst hau; simp only [↓reduceIte, hab.symm]
              exact Finset.disjoint_insert_left.mpr ⟨hy1_not_IC b hb, hdb⟩
            · by_cases hbu : b = u
              · subst hbu; simp only [hau, ↓reduceIte]
                exact Finset.disjoint_insert_right.mpr ⟨hy1_not_IC a ha, hdb⟩
              · simp only [hau, hbu, ↓reduceIte]; exact hdb)
          (fun a ha b hb hab => hdO a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
          (fun w hw => by
            dsimp only [IC']; rw [hin_eq' w hw]
            by_cases hwu : w = u
            · subst hwu; simp only [↓reduceIte]
              rw [Finset.card_insert_of_notMem (hy1_not_IC w hw), hcI w huT]
              have hp : 1 ≤ (T.filter fun y => adj y w = true).card :=
                Finset.card_pos.mpr ⟨w1, Finset.mem_filter.mpr ⟨hw1, hw1u⟩⟩
              have hle := hdi_le w huT; omega
            · simp only [hwu, ↓reduceIte]; exact hcI w (Finset.mem_of_mem_erase hw))
          (fun w hw => by rw [hout_eq' w hw]; exact hcO w (Finset.mem_of_mem_erase hw))
          (fun p hp wa hwa wb hwb hwk x hx y hy => by
            have hwkT : walkIn adj T p wa wb := by
              have hl : ∀ m a b, walkIn adj T' m a b → walkIn adj T m a b := fun m => by
                induction m with
                | zero => intro a b ⟨h1, h2⟩; exact ⟨h1, Finset.mem_of_mem_erase h2⟩
                | succ m ihm => intro a b ⟨ha, z, hz, haz, hzb⟩; exact ⟨Finset.mem_of_mem_erase ha, z, Finset.mem_of_mem_erase hz, haz, ihm z b hzb⟩
              exact hl p wa wb hwk
            dsimp only [IC'] at hx
            by_cases h1 : wa = u ∧ x = y0 - 1
            · rcases h1 with ⟨rfl, rfl⟩
              have hwk1 : walkIn adj T (p + 1) w1 wb := ⟨hw1, wa, huT, hw1u, hwkT⟩
              have hs1 := hstar (p + 1) (by omega) w1 hw1 wb (Finset.mem_of_mem_erase hwb) hwk1
                (y0 - 2) hy2_mem y hy
              have hs2 := hstar (p + 1) (by omega) w1 hw1 wb (Finset.mem_of_mem_erase hwb) hwk1
                (y0 - 1) hy1_mem y hy
              have hne1 : (y - (y0 - 2)).val ≠ 1 := fun hv => by
                have hdiff : y - (y0 - 2) = 1 := by
                  calc y - (y0 - 2) = ((y - (y0 - 2)).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
                    _ = 1 := by rw [hv]; norm_num
                have hzero : y - (y0 - 1) = 0 := by linear_combination hdiff
                rw [hzero, ZMod.val_zero] at hs2; omega
              have hshift : (y - (y0 - 1)).val = (y - (y0 - 2)).val - 1 := by
                have heq : y - (y0 - 1) = (y - (y0 - 2)) - 1 := by ring
                rw [heq]
                have hpos : 2 ≤ (y - (y0 - 2)).val := by omega
                have hlt : (y - (y0 - 2)).val - 1 < L := by have := ZMod.val_lt (y - (y0 - 2)); omega
                have hcast : ((y - (y0 - 2)).val - 1 : ℕ) = ((y - (y0 - 2)) - 1 : ZMod L).val := by
                  have hz : (((y - (y0 - 2)).val - 1 : ℕ) : ZMod L) = (y - (y0 - 2)) - 1 := by
                    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
                  rw [← hz, ZMod.val_natCast_of_lt hlt]
                exact hcast.symm
              omega
            · have hx_old : x ∈ IC wa := by
                by_cases hau : wa = u
                · subst hau; simp only [↓reduceIte, Finset.mem_insert] at hx
                  exact hx.resolve_left (fun h => h1 ⟨rfl, h⟩)
                · simp only [hau, ↓reduceIte] at hx; exact hx
              exact hstar p (by omega) wa (Finset.mem_of_mem_erase hwa) wb (Finset.mem_of_mem_erase hwb) hwkT x hx_old y hy)
      · -- Type B: `d⁺_T(w1) = 0, d⁻_T(w1) = 1` — exact dual via reversing arcs and negating `ZMod L`!
        have hdo0 : (T.filter fun y => adj w1 y = true).card = 0 := by omega
        have hdi1 : (T.filter fun y => adj y w1 = true).card = 1 := by omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdi1
        have hu_mem : u ∈ T.filter fun y => adj y w1 = true := hu_eq ▸ Finset.mem_singleton_self u
        have huT : u ∈ T := (Finset.mem_filter.mp hu_mem).1
        have huw1 : adj u w1 = true := (Finset.mem_filter.mp hu_mem).2
        have hne_wu : w1 ≠ u := fun h => by subst h; rw [hirr] at huw1; cases huw1
        have huniq : ∀ z ∈ T, (adj w1 z = true ∨ adj z w1 = true) → z = u := fun z hz h => by
          rcases h with h1 | h2
          · have : z ∈ T.filter fun y => adj w1 y = true := Finset.mem_filter.mpr ⟨hz, h1⟩
            rw [Finset.card_eq_zero.mp hdo0] at this; cases this
          · have : z ∈ ({u} : Finset V) := hu_eq ▸ Finset.mem_filter.mpr ⟨hz, h2⟩
            exact Finset.mem_singleton.mp this
        have hconn' : UndirConn adj T' := tree_erase_leaf_conn adj hirr hanti T hconn w1 u hw1 huT hne_wu huniq
        have hIC1 : (IC w1).card = 1 := by rw [hcI w1 hw1, hdi1]
        have hOC2 : (OC w1).card = 2 := by rw [hcO w1 hw1, hdo0]
        obtain ⟨x0, hx0_eq⟩ := Finset.card_eq_one.mp hIC1
        have hsub : OC w1 ⊆ ({x0 + 1, x0 + 2} : Finset (ZMod L)) := fun y hy => by
          have ⟨h1, h2⟩ := hstar 0 (by omega) w1 hw1 w1 hw1 ⟨rfl, hw1⟩ x0 (by rw [hx0_eq]; simp) y hy
          have hv : (y - x0).val = 1 ∨ (y - x0).val = 2 := by omega
          rcases hv with hv1 | hv2
          · have hsub1 : y - x0 = 1 := by
              calc y - x0 = ((y - x0).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
                _ = 1 := by rw [hv1]; norm_num
            exact Finset.mem_insert.mpr (Or.inl (by linear_combination hsub1))
          · have hsub2 : y - x0 = 2 := by
              calc y - x0 = ((y - x0).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
                _ = 2 := by rw [hv2]; norm_num
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination hsub2)))
        have hne_x : x0 + 1 ≠ x0 + 2 := fun heq => by
          have h1 : (1 : ZMod L) = 0 := by linear_combination -heq
          have hv := congrArg ZMod.val h1; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
        have hOCw1_eq : OC w1 = {x0 + 1, x0 + 2} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hOC2, Finset.card_pair hne_x])
        have hx1_mem : x0 + 1 ∈ OC w1 := by rw [hOCw1_eq]; simp
        have hx2_mem : x0 + 2 ∈ OC w1 := by rw [hOCw1_eq]; simp
        let OC' : V → Finset (ZMod L) := fun w => if w = u then insert (x0 + 1) (OC u) else OC w
        have hx1_not_OC : ∀ w ∈ T', x0 + 1 ∉ OC w := fun w hw hm =>
          Finset.disjoint_left.mp (hdO w (Finset.mem_of_mem_erase hw) w1 hw1 (Finset.mem_erase.mp hw).1) hm hx1_mem
        have he' : (∑ x ∈ T', (T'.filter fun y => adj x y = true).card) + 1 = t - 1 := by
          have hsep : ∑ x ∈ T, (T.filter fun y => adj x y = true).card =
              (T.filter fun y => adj w1 y = true).card + ∑ x ∈ T', (T.filter fun y => adj x y = true).card :=
            (Finset.add_sum_erase T _ hw1).symm
          have hrest : ∑ x ∈ T', (T.filter fun y => adj x y = true).card =
              (∑ x ∈ T', (T'.filter fun y => adj x y = true).card) + 1 := by
            have hpt : ∀ x ∈ T', (T.filter fun y => adj x y = true).card =
                (T'.filter fun y => adj x y = true).card + if x = u then 1 else 0 := fun x hx => by
              by_cases hxu : x = u
              · subst hxu; simp only [↓reduceIte]
                have hf : (T'.filter fun y => adj x y = true) = (T.filter fun y => adj x y = true).erase w1 := by
                  ext z; simp [T', Finset.mem_filter, Finset.mem_erase, and_assoc]
                rw [hf, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw1, huw1⟩)]
                have hc : 0 < (T.filter fun y => adj x y = true).card :=
                  Finset.card_pos.mpr ⟨w1, Finset.mem_filter.mpr ⟨hw1, huw1⟩⟩
                omega
              · simp only [hxu, ↓reduceIte, add_zero]; congr 1; ext z
                simp only [T', Finset.mem_filter, Finset.mem_erase]
                refine ⟨fun ⟨hzT, hxz⟩ => ⟨⟨fun hzw => by
                  subst hzw; exact hxu (huniq x (Finset.mem_of_mem_erase hx) (Or.inr hxz)), hzT⟩, hxz⟩,
                  fun ⟨⟨_, hzT⟩, hxz⟩ => ⟨hzT, hxz⟩⟩
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            simp [Finset.mem_erase.mpr ⟨hne_wu.symm, huT⟩, T']
          rw [hsep, hdo0, hrest] at he_eq; omega
        have hout_eq' : ∀ x ∈ T', (T'.filter fun y => adj x y = true).card =
            if x = u then (T.filter fun y => adj x y = true).card - 1
            else (T.filter fun y => adj x y = true).card := fun x hx => by
          by_cases hxu : x = u
          · subst hxu; simp only [↓reduceIte]
            have hf : (T'.filter fun y => adj x y = true) = (T.filter fun y => adj x y = true).erase w1 := by
              ext z; simp [T', Finset.mem_filter, Finset.mem_erase, and_assoc]
            rw [hf, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw1, huw1⟩)]
          · simp only [hxu, ↓reduceIte]; congr 1; ext z
            simp only [T', Finset.mem_filter, Finset.mem_erase]
            refine ⟨fun ⟨⟨_, hzT⟩, hxz⟩ => ⟨hzT, hxz⟩, fun ⟨hzT, hxz⟩ => ⟨⟨fun hzw => by
              subst hzw; exact hxu (huniq x (Finset.mem_of_mem_erase hx) (Or.inr hxz)), hzT⟩, hxz⟩⟩
        have hin_eq' : ∀ x ∈ T', (T'.filter fun y => adj y x = true).card = (T.filter fun y => adj y x = true).card :=
          fun x hx => by
            congr 1; ext z; simp only [T', Finset.mem_filter, Finset.mem_erase]
            refine ⟨fun ⟨⟨_, hzT⟩, hzx⟩ => ⟨hzT, hzx⟩, fun ⟨hzT, hzx⟩ => ⟨⟨(fun hzw => by
              rw [hzw] at hzx
              have hm : x ∈ T.filter fun y => adj w1 y = true :=
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx, hzx⟩
              rw [Finset.card_eq_zero.mp hdo0] at hm; cases hm), hzT⟩, hzx⟩⟩
        refine ih (t - 1) (by omega) (by omega) (by omega) T' adj hT'c hirr hanti hconn' he'
          (fun x hx => by rw [hout_eq' x hx]; split_ifs <;> [exact (Nat.sub_le _ _).trans (hdo_le x (Finset.mem_of_mem_erase hx)); exact hdo_le x (Finset.mem_of_mem_erase hx)])
          (fun x hx => by rw [hin_eq' x hx]; exact hdi_le x (Finset.mem_of_mem_erase hx))
          IC OC'
          (fun a ha b hb hab => hdI a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
          (fun a ha b hb hab => by
            dsimp only [OC']
            have hdb := hdO a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
            by_cases hau : a = u
            · subst hau; simp only [↓reduceIte, hab.symm]
              exact Finset.disjoint_insert_left.mpr ⟨hx1_not_OC b hb, hdb⟩
            · by_cases hbu : b = u
              · subst hbu; simp only [hau, ↓reduceIte]
                exact Finset.disjoint_insert_right.mpr ⟨hx1_not_OC a ha, hdb⟩
              · simp only [hau, hbu, ↓reduceIte]; exact hdb)
          (fun w hw => by rw [hin_eq' w hw]; exact hcI w (Finset.mem_of_mem_erase hw))
          (fun w hw => by
            dsimp only [OC']; rw [hout_eq' w hw]
            by_cases hwu : w = u
            · subst hwu; simp only [↓reduceIte]
              rw [Finset.card_insert_of_notMem (hx1_not_OC w hw), hcO w huT]
              have hp : 1 ≤ (T.filter fun y => adj w y = true).card :=
                Finset.card_pos.mpr ⟨w1, Finset.mem_filter.mpr ⟨hw1, huw1⟩⟩
              have hle := hdo_le w huT; omega
            · simp only [hwu, ↓reduceIte]; exact hcO w (Finset.mem_of_mem_erase hw))
          (fun p hp wa hwa wb hwb hwk x hx y hy => by
            have hwkT : walkIn adj T p wa wb := by
              have hl : ∀ m a b, walkIn adj T' m a b → walkIn adj T m a b := fun m => by
                induction m with
                | zero => intro a b ⟨h1, h2⟩; exact ⟨h1, Finset.mem_of_mem_erase h2⟩
                | succ m ihm => intro a b ⟨ha, z, hz, haz, hzb⟩; exact ⟨Finset.mem_of_mem_erase ha, z, Finset.mem_of_mem_erase hz, haz, ihm z b hzb⟩
              exact hl p wa wb hwk
            dsimp only [OC'] at hy
            by_cases h1 : wb = u ∧ y = x0 + 1
            · rcases h1 with ⟨rfl, rfl⟩
              have hwk1 : walkIn adj T (p + 1) wa w1 := by
                have happ : ∀ m a, walkIn adj T m a wb → walkIn adj T (m + 1) a w1 := fun m => by
                  induction m with
                  | zero => intro a ⟨h1, h2⟩; subst h1; exact ⟨h2, w1, hw1, huw1, rfl, hw1⟩
                  | succ m ihm => intro a ⟨ha, z, hz, haz, hzu⟩; exact ⟨ha, z, hz, haz, ihm z hzu⟩
                exact happ p wa hwkT
              have hs1 := hstar (p + 1) (by omega) wa (Finset.mem_of_mem_erase hwa) w1 hw1 hwk1
                x hx (x0 + 2) hx2_mem
              have hs2 := hstar (p + 1) (by omega) wa (Finset.mem_of_mem_erase hwa) w1 hw1 hwk1
                x hx (x0 + 1) hx1_mem
              have hne1 : ((x0 + 2) - x).val ≠ 1 := fun hv => by
                have hdiff : (x0 + 2) - x = 1 := by
                  calc (x0 + 2) - x = (((x0 + 2) - x).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
                    _ = 1 := by rw [hv]; norm_num
                have hzero : (x0 + 1) - x = 0 := by linear_combination hdiff
                rw [hzero, ZMod.val_zero] at hs2; omega
              have hshift : ((x0 + 1) - x).val = ((x0 + 2) - x).val - 1 := by
                have heq : (x0 + 1) - x = ((x0 + 2) - x) - 1 := by ring
                rw [heq]
                have hpos : 2 ≤ ((x0 + 2) - x).val := by omega
                have hlt : ((x0 + 2) - x).val - 1 < L := by have := ZMod.val_lt ((x0 + 2) - x); omega
                have hcast : (((x0 + 2) - x).val - 1 : ℕ) = (((x0 + 2) - x) - 1 : ZMod L).val := by
                  have hz : ((((x0 + 2) - x).val - 1 : ℕ) : ZMod L) = ((x0 + 2) - x) - 1 := by
                    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
                  rw [← hz, ZMod.val_natCast_of_lt hlt]
                exact hcast.symm
              omega
            · have hy_old : y ∈ OC wb := by
                by_cases hbu : wb = u
                · subst hbu; simp only [↓reduceIte, Finset.mem_insert] at hy
                  exact hy.resolve_left (fun h => h1 ⟨rfl, h⟩)
                · simp only [hbu, ↓reduceIte] at hy; exact hy
              exact hstar p (by omega) wa (Finset.mem_of_mem_erase hwa) wb (Finset.mem_of_mem_erase hwb) hwkT x hx y hy_old)

/-- **Key Arc-Count Lemma (`Shot #4 Thm 2` Step 5):**
    If `H` is `QFree(L - 1)` (`L ≥ 4`) with `Δ^±(H) ≤ 2`, containing a chordless directed `L`-cycle `C`
    and a disjoint vertex set `R` with `R.card ≤ L - 4`, then
    `e(C, R) + e(R, C) + e(R, R) ≤ 3 * R.card`. -/
theorem key_arc_count_lemma {m L : ℕ} [NeZero L] (hL : 4 ≤ L) (H : OrientedDigraph m)
    (hfree : ¬H.hasDirectedCycleLe (L - 1))
    (hdo : ∀ v : Fin m, (H.outNbrs v).card ≤ 2)
    (hdi : ∀ v : Fin m, (H.inNbrs v).card ≤ 2)
    (cyc : ZMod L → Fin m) (hcyc_inj : Function.Injective cyc)
    (hcyc_arc : ∀ x : ZMod L, H.adj (cyc x) (cyc (x + 1)) = true)
    (R : Finset (Fin m)) (hdisj : Disjoint (Finset.univ.image cyc) R)
    (hR_le : R.card ≤ L - 4) :
    let C := Finset.univ.image cyc
    let e := fun (A B : Finset (Fin m)) => ∑ a ∈ A, ∑ b ∈ B, if H.adj a b = true then 1 else 0
    e C R + e R C + e R R ≤ 3 * R.card := by
  classical
  intro C e
  have hmain : ∀ (r : ℕ) (S : Finset (Fin m)), S.card = r → Disjoint C S → S.card ≤ L - 4 →
      e C S + e S C + e S S ≤ 3 * S.card := by
    intro r; induction r using Nat.strongRecOn with
    | ind r ih =>
      intro S hSc hSd hSL
      by_cases hSe : S = ∅
      · subst hSe; simp [e]
      · -- Work inside `U := C ∪ S`.
        let U := C ∪ S
        -- Step 1: if some `w ∈ S` has `d⁺_U(w) + d⁻_U(w) ≤ 3`, delete `w` and induct!
        by_cases hlow : ∃ w ∈ S,
            (U.filter fun y => H.adj w y = true).card + (U.filter fun y => H.adj y w = true).card ≤ 3
        · obtain ⟨w, hwS, hw3⟩ := hlow
          let S' := S.erase w
          have hpos_S : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
          have hih := ih S'.card (by rw [Finset.card_erase_of_mem hwS]; omega) S' rfl
            (hSd.mono_right (Finset.erase_subset _ _)) (by rw [Finset.card_erase_of_mem hwS]; omega)
          have heCS : e C S = e C S' + ∑ a ∈ C, if H.adj a w = true then 1 else 0 := by
            dsimp [e]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by
              rw [← Finset.add_sum_erase S _ hwS, add_comm]
          have heSC : e S C = e S' C + ∑ b ∈ C, if H.adj w b = true then 1 else 0 := by
            dsimp [e]; rw [← Finset.add_sum_erase S _ hwS, add_comm]
          have heSS : e S S = e S' S' + (∑ a ∈ S', if H.adj a w = true then 1 else 0) +
              (∑ b ∈ S', if H.adj w b = true then 1 else 0) := by
            dsimp [e]; rw [← Finset.add_sum_erase S _ hwS]
            have h1 : ∑ b ∈ S, (if H.adj w b = true then 1 else 0) =
                ∑ b ∈ S', (if H.adj w b = true then 1 else 0) := by
              rw [← Finset.add_sum_erase S _ hwS, H.irrefl]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; rfl
            have h2 : ∑ a ∈ S', ∑ b ∈ S, (if H.adj a b = true then 1 else 0) =
                (∑ a ∈ S', if H.adj a w = true then 1 else 0) + e S' S' := by
              dsimp [e]; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ => (Finset.add_sum_erase S _ hwS).symm
            rw [h1, h2]; ring
          have hd_out : (∑ b ∈ C, if H.adj w b = true then 1 else 0) +
              (∑ b ∈ S', if H.adj w b = true then 1 else 0) = (U.filter fun y => H.adj w y = true).card := by
            rw [Finset.card_filter, Finset.sum_union hSd, ← Finset.add_sum_erase S _ hwS, H.irrefl]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; rfl
          have hd_in : (∑ a ∈ C, if H.adj a w = true then 1 else 0) +
              (∑ a ∈ S', if H.adj a w = true then 1 else 0) = (U.filter fun y => H.adj y w = true).card := by
            rw [Finset.card_filter, Finset.sum_union hSd, ← Finset.add_sum_erase S _ hwS, H.irrefl]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; rfl
          have hcardS' : S'.card + 1 = S.card := by rw [Finset.card_erase_of_mem hwS]; exact Nat.sub_add_cancel (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSe))
          omega
        · -- Step 2: every `w ∈ S` has `d⁺_U(w) = d⁻_U(w) = 2`! Pick a weakly connected component `K ⊆ S`.
          push Not at hlow
          have hdeg2 : ∀ w ∈ S,
              (U.filter fun y => H.adj w y = true).card = 2 ∧
              (U.filter fun y => H.adj y w = true).card = 2 := fun w hw => by
            have h1 := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))).trans (hdo w)
            have h2 := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))).trans (hdi w)
            have h3 := hlow w hw
            change (U.filter fun y => H.adj w y = true).card ≤ 2 at h1
            change (U.filter fun y => H.adj y w = true).card ≤ 2 at h2
            omega
          obtain ⟨s0, hs0⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
          let stepS := fun x y => x ∈ S ∧ y ∈ S ∧ (H.adj x y = true ∨ H.adj y x = true)
          let K : Finset (Fin m) := S.filter fun w => Relation.ReflTransGen stepS s0 w
          have hKs0 : s0 ∈ K := Finset.mem_filter.mpr ⟨hs0, Relation.ReflTransGen.refl⟩
          have hK_sub : K ⊆ S := Finset.filter_subset _ _
          have hK_no_edge : ∀ x ∈ K, ∀ y ∈ S \ K, H.adj x y = false ∧ H.adj y x = false := by
            intro x hx y hy
            have hyS := (Finset.mem_sdiff.mp hy).1
            have hyK := (Finset.mem_sdiff.mp hy).2
            have hx_r := (Finset.mem_filter.mp hx).2
            exact ⟨Bool.eq_false_iff.mpr fun h1 => hyK (Finset.mem_filter.mpr ⟨hyS, hx_r.tail ⟨Finset.mem_of_subset hK_sub hx, hyS, Or.inl h1⟩⟩),
              Bool.eq_false_iff.mpr fun h2 => hyK (Finset.mem_filter.mpr ⟨hyS, hx_r.tail ⟨Finset.mem_of_subset hK_sub hx, hyS, Or.inr h2⟩⟩)⟩
          have hK_conn : UndirConn H.adj K := fun a ha b hb => by
            have htoK : ∀ y, Relation.ReflTransGen stepS s0 y →
                Relation.ReflTransGen (fun p q => p ∈ K ∧ q ∈ K ∧ (H.adj p q = true ∨ H.adj q p = true)) s0 y := by
              intro y hy; induction hy with
              | refl => exact Relation.ReflTransGen.refl
              | @tail p q hsp hpq ih =>
                  exact ih.tail ⟨Finset.mem_filter.mpr ⟨hpq.1, hsp⟩, Finset.mem_filter.mpr ⟨hpq.2.1, hsp.tail hpq⟩, hpq.2.2⟩
            have hsymK : ∀ x y,
                Relation.ReflTransGen (fun p q => p ∈ K ∧ q ∈ K ∧ (H.adj p q = true ∨ H.adj q p = true)) x y →
                Relation.ReflTransGen (fun p q => p ∈ K ∧ q ∈ K ∧ (H.adj p q = true ∨ H.adj q p = true)) y x :=
              fun x y h => by
                induction h with
                | refl => exact Relation.ReflTransGen.refl
                | @tail p q _ hpq ih => exact Relation.ReflTransGen.head ⟨hpq.2.1, hpq.1, hpq.2.2.symm⟩ ih
            exact (hsymK s0 a (htoK a (Finset.mem_filter.mp ha).2)).trans (htoK b (Finset.mem_filter.mp hb).2)
          -- Split `S = K ⊔ (S \ K)`.
          let Srest := S \ K
          have hdisj_KS : Disjoint K Srest := Finset.disjoint_sdiff
          have hunion_KS : K ∪ Srest = S := Finset.union_sdiff_of_subset hK_sub
          have hcard_split : K.card + Srest.card = S.card := by
            rw [← Finset.card_union_of_disjoint hdisj_KS, hunion_KS]
          have hrest_ih := ih Srest.card (by have := Finset.card_pos.mpr ⟨s0, hKs0⟩; omega) Srest rfl
            (hSd.mono_right Finset.sdiff_subset) (by omega)
          have hsplit_e : e C S + e S C + e S S =
              (e C K + e K C + e K K) + (e C Srest + e Srest C + e Srest Srest) := by
            have h1 : e C S = e C K + e C Srest := by
              dsimp [e]; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ => by rw [← hunion_KS, Finset.sum_union hdisj_KS]
            have h2 : e S C = e K C + e Srest C := by
              dsimp [e]; rw [← hunion_KS, Finset.sum_union hdisj_KS]
            have h3 : e S S = e K K + e Srest Srest := by
              dsimp [e]; rw [← hunion_KS, Finset.sum_union hdisj_KS]
              have hKR : ∑ a ∈ K, ∑ b ∈ K ∪ Srest, (if H.adj a b = true then 1 else 0) =
                  ∑ a ∈ K, ∑ b ∈ K, (if H.adj a b = true then 1 else 0) :=
                Finset.sum_congr rfl fun a ha => by
                  rw [Finset.sum_union hdisj_KS]
                  have : ∑ b ∈ Srest, (if H.adj a b = true then 1 else 0) = 0 :=
                    Finset.sum_eq_zero fun b hb => by simp [(hK_no_edge a ha b hb).1]
                  omega
              have hRK : ∑ a ∈ Srest, ∑ b ∈ K ∪ Srest, (if H.adj a b = true then 1 else 0) =
                  ∑ a ∈ Srest, ∑ b ∈ Srest, (if H.adj a b = true then 1 else 0) :=
                Finset.sum_congr rfl fun a ha => by
                  rw [Finset.sum_union hdisj_KS]
                  have : ∑ b ∈ K, (if H.adj a b = true then 1 else 0) = 0 :=
                    Finset.sum_eq_zero fun b hb => by simp [(hK_no_edge b hb a ha).2]
                  omega
              rw [hKR, hRK]
            omega
          -- Count `e C K + e K C + e K K = 4 * K.card - e K K`!
          have heK_eq : e C K + e K C + e K K = 4 * K.card - e K K := by
            have hsum_out : ∀ w ∈ K, (C.filter fun y => H.adj w y = true).card +
                (K.filter fun y => H.adj w y = true).card = 2 := fun w hw => by
              have hwS := hK_sub hw
              have hU_eq : (U.filter fun y => H.adj w y = true) =
                  (C.filter fun y => H.adj w y = true) ∪ (K.filter fun y => H.adj w y = true) := by
                ext y; simp only [U, Finset.mem_filter, Finset.mem_union]
                refine ⟨fun ⟨hyU, hwy⟩ => hyU.elim (fun h => Or.inl ⟨h, hwy⟩) (fun hyS => by
                  by_cases hyK : y ∈ K
                  · exact Or.inr ⟨hyK, hwy⟩
                  · have := (hK_no_edge w hw y (Finset.mem_sdiff.mpr ⟨hyS, hyK⟩)).1; rw [this] at hwy; cases hwy),
                  fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr (hK_sub h1), h2⟩)⟩
              have hd : Disjoint (C.filter fun y => H.adj w y = true) (K.filter fun y => H.adj w y = true) :=
                (hSd.mono_right hK_sub).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              rw [← Finset.card_union_of_disjoint hd, ← hU_eq, (hdeg2 w hwS).1]
            have hsum_in : ∀ w ∈ K, (C.filter fun y => H.adj y w = true).card +
                (K.filter fun y => H.adj y w = true).card = 2 := fun w hw => by
              have hwS := hK_sub hw
              have hU_eq : (U.filter fun y => H.adj y w = true) =
                  (C.filter fun y => H.adj y w = true) ∪ (K.filter fun y => H.adj y w = true) := by
                ext y; simp only [U, Finset.mem_filter, Finset.mem_union]
                refine ⟨fun ⟨hyU, hyw⟩ => hyU.elim (fun h => Or.inl ⟨h, hyw⟩) (fun hyS => by
                  by_cases hyK : y ∈ K
                  · exact Or.inr ⟨hyK, hyw⟩
                  · have h := (hK_no_edge w hw y (Finset.mem_sdiff.mpr ⟨hyS, hyK⟩)).2; rw [h] at hyw; cases hyw),
                  fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr (hK_sub h1), h2⟩)⟩
              have hd : Disjoint (C.filter fun y => H.adj y w = true) (K.filter fun y => H.adj y w = true) :=
                (hSd.mono_right hK_sub).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              rw [← Finset.card_union_of_disjoint hd, ← hU_eq, (hdeg2 w hwS).2]
            have hKC_sum : e K C + e K K = 2 * K.card := by
              have h1 : e K C = ∑ w ∈ K, (C.filter fun y => H.adj w y = true).card :=
                Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
              have h2 : e K K = ∑ w ∈ K, (K.filter fun y => H.adj w y = true).card :=
                Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
              rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl hsum_out, Finset.sum_const, smul_eq_mul]; ring
            have hCK_sum : e C K + e K K = 2 * K.card := by
              have h1 : e C K = ∑ w ∈ K, (C.filter fun y => H.adj y w = true).card := by
                dsimp [e]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
              have h2 : e K K = ∑ w ∈ K, (K.filter fun y => H.adj y w = true).card := by
                dsimp [e]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
              rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl hsum_in, Finset.sum_const, smul_eq_mul]; ring
            omega
          by_cases he_ge : K.card ≤ e K K
          · omega
          · -- `K` is a tree (`e(K, K) = |K| - 1`)! Apply `tree_leaf_contraction_lemma`!
            have he_tree : e K K + 1 = K.card := by
              -- Every connected undirected graph on `k` vertices has at least `k - 1` edges!
              have hconn_lb : ∀ (T0 : Finset (Fin m)), UndirConn H.adj T0 → T0.Nonempty →
                  T0.card ≤ (∑ a ∈ T0, ∑ b ∈ T0, if H.adj a b = true then 1 else 0) + 1 := by
                intro T0 hT0 hne0
                obtain ⟨v0, hv0⟩ := hne0
                -- BFS / greedy growth starting at `{v0}`, adding 1 vertex connected to the current set!
                have hgrow : ∀ (A : Finset (Fin m)), A ⊆ T0 → A.Nonempty →
                    (A.card ≤ (∑ a ∈ A, ∑ b ∈ A, if H.adj a b = true then 1 else 0) + 1) →
                    T0.card ≤ (∑ a ∈ T0, ∑ b ∈ T0, if H.adj a b = true then 1 else 0) + 1 := by
                  intro A
                  induction hdiff : (T0 \ A).card generalizing A with
                  | zero =>
                      intro hAT _ hA
                      have heq : A = T0 := Finset.Subset.antisymm hAT (by
                        intro x hx; by_contra hxA
                        have : 0 < (T0 \ A).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxA⟩⟩
                        omega)
                      exact heq ▸ hA
                  | succ d ihg =>
                      intro hAT hAne hA
                      obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < (T0 \ A).card)
                      obtain ⟨a0, ha0⟩ := hAne
                      have hpath := hT0 a0 (hAT ha0) t0 (Finset.mem_sdiff.mp ht0).1
                      have hex_edge : ∃ a ∈ A, ∃ b ∈ T0 \ A, H.adj a b = true ∨ H.adj b a = true := by
                        have hstep : ∀ y, Relation.ReflTransGen (fun x z => x ∈ T0 ∧ z ∈ T0 ∧ (H.adj x z = true ∨ H.adj z x = true)) a0 y →
                            y ∈ T0 \ A → ∃ a ∈ A, ∃ b ∈ T0 \ A, H.adj a b = true ∨ H.adj b a = true := by
                          intro y hy; induction hy with
                          | refl => intro h; exact absurd ha0 (Finset.mem_sdiff.mp h).2
                          | @tail p q _ hpq ihp =>
                              intro hq
                              by_cases hpA : p ∈ A
                              · exact ⟨p, hpA, q, hq, hpq.2.2⟩
                              · exact ihp (Finset.mem_sdiff.mpr ⟨hpq.1, hpA⟩)
                        exact hstep t0 hpath ht0
                      obtain ⟨a, haA, b, hbSA, hab⟩ := hex_edge
                      have hbA : b ∉ A := (Finset.mem_sdiff.mp hbSA).2
                      have hbT : b ∈ T0 := (Finset.mem_sdiff.mp hbSA).1
                      let A' := insert b A
                      have hinc : (∑ x ∈ A, ∑ y ∈ A, if H.adj x y = true then 1 else 0) + 1 ≤
                          ∑ x ∈ A', ∑ y ∈ A', if H.adj x y = true then 1 else 0 := by
                        dsimp [A']
                        rw [Finset.sum_insert hbA]
                        have h1 : ∀ x ∈ A, ∑ y ∈ insert b A, (if H.adj x y = true then 1 else 0) =
                            (if H.adj x b = true then 1 else 0) + ∑ y ∈ A, (if H.adj x y = true then 1 else 0) :=
                          fun x _ => Finset.sum_insert hbA
                        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_insert hbA, H.irrefl]
                        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                        rcases hab with h1 | h2
                        · have := Finset.single_le_sum (f := fun x => if H.adj x b = true then 1 else 0) (fun _ _ => Nat.zero_le _) haA
                          simp only [h1, ↓reduceIte] at this; omega
                        · have := Finset.single_le_sum (f := fun y => if H.adj b y = true then 1 else 0) (fun _ _ => Nat.zero_le _) haA
                          simp only [h2, ↓reduceIte] at this; omega
                      exact ihg A' (by rw [show T0 \ insert b A = (T0 \ A).erase b by ext x; simp [and_left_comm],
                        Finset.card_erase_of_mem hbSA]; omega)
                        (Finset.insert_subset hbT hAT) (Finset.insert_nonempty _ _)
                        (by rw [Finset.card_insert_of_notMem hbA]; omega)
                exact hgrow {v0} (Finset.singleton_subset_iff.mpr hv0) (Finset.singleton_nonempty v0) (by simp)
              have hlb := hconn_lb K hK_conn ⟨s0, hKs0⟩
              dsimp [e] at he_ge ⊢; omega
            exfalso
            let IC : Fin m → Finset (ZMod L) := fun w => Finset.univ.filter fun x => H.adj (cyc x) w = true
            let OC : Fin m → Finset (ZMod L) := fun w => Finset.univ.filter fun y => H.adj w (cyc y) = true
            refine tree_leaf_contraction_lemma hL K.card (Finset.card_pos.mpr ⟨s0, hKs0⟩) (by omega)
              K H.adj rfl H.irrefl H.antisymm hK_conn
              (by
                dsimp only [e] at he_tree
                rw [← he_tree]; congr 1
                exact Finset.sum_congr rfl fun x _ => Finset.card_filter (fun y => H.adj x y = true) K)
              (fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ K))).trans (hdo x))
              (fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ K))).trans (hdi x))
              IC OC
              (fun a ha b hb hab => Finset.disjoint_left.mpr fun x hxa hxb => by
                have h1 := (Finset.mem_filter.mp hxa).2
                have h2 := (Finset.mem_filter.mp hxb).2
                have h3 := hcyc_arc x
                have hc1 : cyc (x + 1) ≠ a := fun h => Finset.disjoint_left.mp (hSd.mono_right hK_sub) (Finset.mem_image.mpr ⟨x + 1, Finset.mem_univ _, h⟩) ha
                have hc2 : cyc (x + 1) ≠ b := fun h => Finset.disjoint_left.mp (hSd.mono_right hK_sub) (Finset.mem_image.mpr ⟨x + 1, Finset.mem_univ _, h⟩) hb
                have hsub : ({cyc (x + 1), a, b} : Finset (Fin m)) ⊆ H.outNbrs (cyc x) := fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hz with rfl | rfl | rfl <;> assumption⟩
                have hc := Finset.card_le_card hsub
                have h3c : ({cyc (x + 1), a, b} : Finset (Fin m)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hc1, hc2]), Finset.card_pair hab]
                linarith [hdo (cyc x)])
              (fun a ha b hb hab => Finset.disjoint_left.mpr fun y hya hyb => by
                have h1 := (Finset.mem_filter.mp hya).2
                have h2 := (Finset.mem_filter.mp hyb).2
                have h3 : H.adj (cyc (y - 1)) (cyc y) = true := by simpa using hcyc_arc (y - 1)
                have hc1 : cyc (y - 1) ≠ a := fun h => Finset.disjoint_left.mp (hSd.mono_right hK_sub) (Finset.mem_image.mpr ⟨y - 1, Finset.mem_univ _, h⟩) ha
                have hc2 : cyc (y - 1) ≠ b := fun h => Finset.disjoint_left.mp (hSd.mono_right hK_sub) (Finset.mem_image.mpr ⟨y - 1, Finset.mem_univ _, h⟩) hb
                have hsub : ({cyc (y - 1), a, b} : Finset (Fin m)) ⊆ H.inNbrs (cyc y) := fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hz with rfl | rfl | rfl <;> assumption⟩
                have hc := Finset.card_le_card hsub
                have h3c : ({cyc (y - 1), a, b} : Finset (Fin m)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hc1, hc2]), Finset.card_pair hab]
                linarith [hdi (cyc y)])
              (fun w hw => by
                have hbij : (IC w).card = (C.filter fun z => H.adj z w = true).card :=
                  Finset.card_bij (fun x _ => cyc x)
                    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hx).2⟩)
                    (fun _ _ _ _ heq => hcyc_inj heq)
                    (fun z hz => by
                      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
                      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
                have hU_eq : (U.filter fun z => H.adj z w = true) =
                    (C.filter fun z => H.adj z w = true) ∪ (K.filter fun z => H.adj z w = true) := by
                  ext z; simp only [U, Finset.mem_filter, Finset.mem_union]
                  refine ⟨fun ⟨hzU, hzw⟩ => hzU.elim (fun h => Or.inl ⟨h, hzw⟩) (fun hzS => by
                    by_cases hzK : z ∈ K
                    · exact Or.inr ⟨hzK, hzw⟩
                    · have := (hK_no_edge w hw z (Finset.mem_sdiff.mpr ⟨hzS, hzK⟩)).2; rw [this] at hzw; cases hzw),
                    fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr (hK_sub h1), h2⟩)⟩
                have hd : Disjoint (C.filter fun z => H.adj z w = true) (K.filter fun z => H.adj z w = true) :=
                  (hSd.mono_right hK_sub).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                have hc2 : (C.filter fun z => H.adj z w = true).card + (K.filter fun z => H.adj z w = true).card = 2 := by
                  rw [← Finset.card_union_of_disjoint hd, ← hU_eq, (hdeg2 w (hK_sub hw)).2]
                rw [hbij]; omega)
              (fun w hw => by
                have hbij : (OC w).card = (C.filter fun z => H.adj w z = true).card :=
                  Finset.card_bij (fun y _ => cyc y)
                    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hy).2⟩)
                    (fun _ _ _ _ heq => hcyc_inj heq)
                    (fun z hz => by
                      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
                      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
                have hU_eq : (U.filter fun z => H.adj w z = true) =
                    (C.filter fun z => H.adj w z = true) ∪ (K.filter fun z => H.adj w z = true) := by
                  ext z; simp only [U, Finset.mem_filter, Finset.mem_union]
                  refine ⟨fun ⟨hzU, hwz⟩ => hzU.elim (fun h => Or.inl ⟨h, hwz⟩) (fun hzS => by
                    by_cases hzK : z ∈ K
                    · exact Or.inr ⟨hzK, hwz⟩
                    · have := (hK_no_edge w hw z (Finset.mem_sdiff.mpr ⟨hzS, hzK⟩)).1; rw [this] at hwz; cases hwz),
                    fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr (hK_sub h1), h2⟩)⟩
                have hd : Disjoint (C.filter fun z => H.adj w z = true) (K.filter fun z => H.adj w z = true) :=
                  (hSd.mono_right hK_sub).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                have hc2 : (C.filter fun z => H.adj w z = true).card + (K.filter fun z => H.adj w z = true).card = 2 := by
                  rw [← Finset.card_union_of_disjoint hd, ← hU_eq, (hdeg2 w (hK_sub hw)).1]
                rw [hbij]; omega)
              (fun p hp wa _ wb _ hwk x hx y hy => by
                have hwkH : H.hasWalk p wa wb := by
                  have hl : ∀ q a b, walkIn H.adj K q a b → H.hasWalk q a b := fun q => by
                    induction q with
                    | zero => intro a b ⟨h1, _⟩; exact h1
                    | succ q ihq => intro a b ⟨_, z, _, haz, hzb⟩; exact ⟨z, haz, ihq z b hzb⟩
                  exact hl p wa wb hwk
                have hcyc_wk : ∀ (d : ℕ) (a : ZMod L), H.hasWalk d (cyc a) (cyc (a + (d : ZMod L))) := fun d => by
                  induction d with
                  | zero => intro a; simp; rfl
                  | succ d ihd =>
                      intro a; refine ⟨cyc (a + 1), hcyc_arc a, ?_⟩
                      have := ihd (a + 1)
                      rwa [show a + 1 + (d : ZMod L) = a + ((d + 1 : ℕ) : ZMod L) by push_cast; ring] at this
                have hcw := hcyc_wk (x - y).val y
                rw [ZMod.natCast_zmod_val, add_sub_cancel] at hcw
                have hfull : H.hasWalk (p + 2 + (x - y).val) (cyc x) (cyc x) := by
                  have h1 : H.hasWalk 1 (cyc x) wa := ⟨wa, (Finset.mem_filter.mp hx).2, rfl⟩
                  have h2 : H.hasWalk 1 wb (cyc y) := ⟨cyc y, (Finset.mem_filter.mp hy).2, rfl⟩
                  have htot := H.hasWalk_trans h1 (H.hasWalk_trans hwkH (H.hasWalk_trans h2 hcw))
                  rwa [show 1 + (p + (1 + (x - y).val)) = p + 2 + (x - y).val by omega] at htot
                have hge : L ≤ p + 2 + (x - y).val := by
                  by_contra hlt; push Not at hlt
                  exact hfree ⟨p + 2 + (x - y).val, by omega, by omega, cyc x, hfull⟩
                have hne_xy : x ≠ y := fun heq => by subst heq; simp at hge; omega
                have hpos : 1 ≤ (y - x).val := Nat.pos_of_ne_zero fun hv =>
                  hne_xy (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (y - x), hv, Nat.cast_zero])).symm
                have hsumL : (x - y).val + (y - x).val = L := by
                  have hz : (x - y) + (y - x) = 0 := by ring
                  have hlt1 := ZMod.val_lt (x - y); have hlt2 := ZMod.val_lt (y - x)
                  have hm := congrArg ZMod.val hz; rw [ZMod.val_add, ZMod.val_zero] at hm
                  have hpos1 : 1 ≤ (x - y).val := Nat.pos_of_ne_zero fun hv =>
                    hne_xy (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (x - y), hv, Nat.cast_zero]))
                  by_cases hlt : (x - y).val + (y - x).val < L
                  · rw [Nat.mod_eq_of_lt hlt] at hm; omega
                  · rw [show (x - y).val + (y - x).val = ((x - y).val + (y - x).val - L) + L by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
                omega)
  exact hmain R.card R rfl hdisj hR_le

/-- **`Shot #4 Thm 2` (CROWN JEWEL — All-`k` 2-Regular Pointwise Ball Growth Theorem!):**
    For EVERY integer `k ≥ 2`, EVERY finite 2-regular `QFree(k)` digraph `D`, and EVERY `u : Fin n`:
    `2 * k ≤ |B_k^-(u)| ∧ 2 * k ≤ |B_k^+(u)|`! -/
theorem twoRegular_pointwise_kBall_ge_two_k {n k : ℕ} (hk : 2 ≤ k) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k) (hreg : D.DoublyRegular 2) (u : Fin n) :
    2 * k ≤ (D.kInBall k u).card ∧ 2 * k ≤ (D.kOutBall k u).card := by
  have hmain : ∀ (E : OrientedDigraph n), ¬E.hasDirectedCycleLe k → E.DoublyRegular 2 →
      2 * k ≤ (E.kInBall k u).card := by
    intro E hEf hEr
    by_cases hk2 : k = 2
    · subst hk2
      have hI2 : (E.inNbrs u).card = 2 := hEr.2 u
      obtain ⟨a1, a2, _, hset⟩ := Finset.card_eq_two.mp hI2
      obtain ⟨s, hsI, hsrc⟩ : ∃ s ∈ E.inNbrs u, ∀ w ∈ E.inNbrs u, E.adj w s = false := by
        by_cases h12 : E.adj a1 a2 = true
        · exact ⟨a1, by rw [hset]; simp, fun w hw => by
            rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
            · exact E.irrefl _
            · rw [Finset.mem_singleton.mp h]; exact E.antisymm a1 a2 h12⟩
        · exact ⟨a2, by rw [hset]; simp, fun w hw => by
            rw [hset] at hw; rcases Finset.mem_insert.mp hw with rfl | h
            · exact Bool.eq_false_iff.mpr h12
            · rw [Finset.mem_singleton.mp h, E.irrefl]⟩
      have hdisj : Disjoint (E.inNbrs u) (E.inNbrs s) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
        have := hsrc w hw1; rw [(Finset.mem_filter.mp hw2).2] at this; cases this
      have hsub : E.inNbrs u ∪ E.inNbrs s ⊆ E.kInBall 2 u := fun w hw => by
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E.cumBall_eq_true_iff 2 w u).mpr
            ⟨1, le_rfl, by omega, ⟨u, (Finset.mem_filter.mp h1).2, rfl⟩⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E.cumBall_eq_true_iff 2 w u).mpr
            ⟨2, by omega, le_rfl, ⟨s, (Finset.mem_filter.mp h2).2, u, (Finset.mem_filter.mp hsI).2, rfl⟩⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have h1 : (E.inNbrs u).card = 2 := hEr.2 u
      have h2 : (E.inNbrs s).card = 2 := hEr.2 s
      omega
    · have hk3 : 3 ≤ k := by omega
      let X : ℕ → Finset (Fin n) := fun r => E.kInBall r u
      let S : ℕ → Finset (Fin n) := fun r => X (r + 1) \ X r
      have hX_mono : ∀ r, X r ⊆ X (r + 1) := fun r w hw => by
        obtain ⟨t, h1, h2, hwk⟩ := (E.cumBall_eq_true_iff r w u).mp (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E.cumBall_eq_true_iff (r + 1) w u).mpr ⟨t, h1, by omega, hwk⟩⟩
      have hu_not_X : ∀ r, r ≤ k → u ∉ X r := fun r hr => E.self_not_mem_kInBall
        (E.not_hasDirectedCycleLe_of_le hr hEf) u
      have hX1_eq : X 1 = E.inNbrs u := by
        ext w; simp only [X, OrientedDigraph.kInBall, OrientedDigraph.inNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, E.cumBall_eq_true_iff]
        constructor
        · rintro ⟨t, h1, h2, hw⟩; have : t = 1 := by omega
          subst this; rcases hw with ⟨z, hwz, hzu⟩; change z = u at hzu; rwa [← hzu]
        · intro h; exact ⟨1, le_rfl, le_rfl, ⟨u, h, rfl⟩⟩
      -- (1) No arc `u → x` for `x ∈ X r` (`r ≤ k - 1`), and (2) every shell `S r` (`1 ≤ r ≤ k - 1`) is nonempty!
      have hno_ux : ∀ r, r ≤ k - 1 → ∀ x ∈ X r, E.adj u x = false := fun r hr x hx =>
        Bool.eq_false_iff.mpr fun hux => by
          obtain ⟨t, h1, h2, hwk⟩ := (E.cumBall_eq_true_iff r x u).mp (Finset.mem_filter.mp hx).2
          exact hEf ⟨t + 1, by omega, by omega, u, ⟨x, hux, hwk⟩⟩
      have hcut_eq : ∀ (A : Finset (Fin n)),
          ∑ a ∈ A, ∑ b ∈ Aᶜ, (if E.adj a b = true then 1 else 0) =
          ∑ b ∈ Aᶜ, ∑ a ∈ A, (if E.adj b a = true then 1 else 0) := fun A => by
        have h1 : ∑ a ∈ A, (E.outNbrs a).card = 2 * A.card := by
          simp_rw [show ∀ a, (E.outNbrs a).card = 2 from hEr.1]; simp [mul_comm]
        have h2 : ∑ a ∈ A, (E.inNbrs a).card = 2 * A.card := by
          simp_rw [show ∀ a, (E.inNbrs a).card = 2 from hEr.2]; simp [mul_comm]
        have ho : ∑ a ∈ A, (E.outNbrs a).card =
            (∑ a ∈ A, ∑ b ∈ A, if E.adj a b = true then 1 else 0) +
            ∑ a ∈ A, ∑ b ∈ Aᶜ, if E.adj a b = true then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by
            rw [OrientedDigraph.outNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl A]
        have hi : ∑ a ∈ A, (E.inNbrs a).card =
            (∑ a ∈ A, ∑ b ∈ A, if E.adj b a = true then 1 else 0) +
            ∑ a ∈ A, ∑ b ∈ Aᶜ, if E.adj b a = true then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by
            rw [OrientedDigraph.inNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl A]
        have hAA : ∑ a ∈ A, ∑ b ∈ A, (if E.adj a b = true then 1 else 0) =
            ∑ a ∈ A, ∑ b ∈ A, (if E.adj b a = true then 1 else 0) := Finset.sum_comm
        have hAC : ∑ a ∈ A, ∑ b ∈ Aᶜ, (if E.adj b a = true then 1 else 0) =
            ∑ b ∈ Aᶜ, ∑ a ∈ A, (if E.adj b a = true then 1 else 0) := Finset.sum_comm
        omega
      have hS_pos : ∀ r, 1 ≤ r → r ≤ k - 1 → 1 ≤ (S r).card := fun r hr1 hrk => by
        have hcut := hcut_eq (X r)
        have hout_ge : 2 ≤ ∑ a ∈ X r, ∑ b ∈ (X r)ᶜ, (if E.adj a b = true then 1 else 0) := by
          calc 2 = (E.inNbrs u).card := (hEr.2 u).symm
            _ = ∑ a ∈ X r, (if E.adj a u = true then 1 else 0) := by
                rw [OrientedDigraph.inNbrs, Finset.card_filter]
                refine (Finset.sum_subset (Finset.subset_univ (X r)) fun a _ ha => by
                  simp [show E.adj a u = false from Bool.eq_false_iff.mpr fun h =>
                    ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E.cumBall_eq_true_iff r a u).mpr
                      ⟨1, le_rfl, hr1, ⟨u, h, rfl⟩⟩⟩)]).symm
            _ ≤ ∑ a ∈ X r, ∑ b ∈ (X r)ᶜ, (if E.adj a b = true then 1 else 0) :=
                Finset.sum_le_sum fun a _ =>
                  Finset.single_le_sum (f := fun b => if E.adj a b = true then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr (hu_not_X r (by omega)))
        have hin_supp : ∀ b ∈ (X r)ᶜ, ∀ a ∈ X r, E.adj b a = true → b ∈ S r := fun b hb a ha hba => by
          obtain ⟨t, h1, h2, hwk⟩ := (E.cumBall_eq_true_iff r a u).mp (Finset.mem_filter.mp ha).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (E.cumBall_eq_true_iff (r + 1) b u).mpr ⟨t + 1, by omega, by omega, ⟨a, hba, hwk⟩⟩⟩,
            Finset.mem_compl.mp hb⟩
        by_contra h0; push Not at h0
        have hSe : S r = ∅ := Finset.card_eq_zero.mp (by omega)
        have hzero : ∑ b ∈ (X r)ᶜ, ∑ a ∈ X r, (if E.adj b a = true then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => by
            simp [show E.adj b a = false from Bool.eq_false_iff.mpr fun h => by
              have := hin_supp b hb a ha h; simp [hSe] at this]
        omega
      -- (3) Telescoping sum: `|X k| = 2 + ∑_{r=1}^{k-1} |S r|`!
      have hteles : ∀ m, 1 ≤ m → (X m).card = 2 + ∑ r ∈ Finset.Ico 1 m, (S r).card := fun m hm => by
        induction m with
        | zero => omega
        | succ m ih =>
            by_cases hm1 : m = 0
            · subst hm1
              have h1 : (E.inNbrs u).card = 2 := hEr.2 u
              simp [hX1_eq, h1]
            · have := ih (by omega)
              rw [Finset.sum_Ico_succ_top (by omega)]
              have hcard_u : (X (m + 1)).card = (X m).card + (S m).card := by
                have hd : Disjoint (X m) (S m) := Finset.disjoint_sdiff
                have hu : X m ∪ S m = X (m + 1) := Finset.union_sdiff_of_subset (hX_mono m)
                rw [← hu, Finset.card_union_of_disjoint hd]
              omega
      by_contra hlt; push Not at hlt
      have hsum_S : ∑ r ∈ Finset.Ico 1 k, (S r).card ≤ 2 * k - 3 := by
        have h1 : (X k).card = 2 + ∑ r ∈ Finset.Ico 1 k, (S r).card := hteles k (by omega)
        change (E.kInBall k u).card = 2 + ∑ r ∈ Finset.Ico 1 k, (S r).card at h1
        omega
      have hex_one : ∃ r ∈ Finset.Ico 1 k, (S r).card = 1 := by
        by_contra hall; push Not at hall
        have hge2 : ∑ r ∈ Finset.Ico 1 k, 2 ≤ ∑ r ∈ Finset.Ico 1 k, (S r).card :=
          Finset.sum_le_sum fun r hr => by
            have := hS_pos r (Finset.mem_Ico.mp hr).1 (by have := (Finset.mem_Ico.mp hr).2; omega)
            have := hall r hr; omega
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hge2; omega
      obtain ⟨r, hr_mem, hSr1⟩ := hex_one
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr_mem).1
      have hrk : r ≤ k - 1 := by have := (Finset.mem_Ico.mp hr_mem).2; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hSr1
      have hXr_le : (X r).card ≤ 2 * k - 2 := by
        have hsub_ge : ∑ j ∈ Finset.Ico r k, 1 ≤ ∑ j ∈ Finset.Ico r k, (S j).card :=
          Finset.sum_le_sum fun j hj => hS_pos j (by have := (Finset.mem_Ico.mp hj).1; omega)
            (by have := (Finset.mem_Ico.mp hj).2; omega)
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsub_ge
        have hsplit : ∑ j ∈ Finset.Ico 1 k, (S j).card =
            ∑ j ∈ Finset.Ico 1 r, (S j).card + ∑ j ∈ Finset.Ico r k, (S j).card :=
          (Finset.sum_Ico_consecutive _ hr1 (by omega)).symm
        have := hteles r hr1; omega
      -- Show `H = E[X r]` has `e(X r, X r) = 2 * |X r| - 2` and `δ⁺_H ≥ 1`!
      let eX := ∑ a ∈ X r, ∑ b ∈ X r, if E.adj a b = true then 1 else 0
      have hin_le2 : ∑ b ∈ (X r)ᶜ, ∑ a ∈ X r, (if E.adj b a = true then 1 else 0) ≤ 2 := by
        have hsupp : ∀ b ∈ (X r)ᶜ, ∀ a ∈ X r, E.adj b a = true → b = z := fun b hb a ha hba => by
          obtain ⟨t, h1, h2, hwk⟩ := (E.cumBall_eq_true_iff r a u).mp (Finset.mem_filter.mp ha).2
          have hm : b ∈ S r := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (E.cumBall_eq_true_iff (r + 1) b u).mpr ⟨t + 1, by omega, by omega, ⟨a, hba, hwk⟩⟩⟩,
            Finset.mem_compl.mp hb⟩
          rw [hz_eq] at hm; exact Finset.mem_singleton.mp hm
        calc _ ≤ ∑ a ∈ X r, (if E.adj z a = true then 1 else 0) := by
                by_cases hzC : z ∈ (X r)ᶜ
                · rw [Finset.sum_eq_single_of_mem z hzC]
                  intro b hb hbz; exact Finset.sum_eq_zero fun a ha => by
                    simp [Bool.eq_false_iff.mpr fun h => hbz (hsupp b hb a ha h)]
                · rw [Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => by
                    simp [Bool.eq_false_iff.mpr fun h => hzC (hsupp b hb a ha h ▸ hb)]]; exact Nat.zero_le _
          _ ≤ (E.outNbrs z).card := by
              rw [OrientedDigraph.outNbrs, Finset.card_filter]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 := hEr.1 z
      have hout_ge2 : 2 ≤ ∑ a ∈ X r, ∑ b ∈ (X r)ᶜ, (if E.adj a b = true then 1 else 0) := by
        calc 2 = (E.inNbrs u).card := (hEr.2 u).symm
          _ = ∑ a ∈ X r, (if E.adj a u = true then 1 else 0) := by
              rw [OrientedDigraph.inNbrs, Finset.card_filter]
              refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
                simp [Bool.eq_false_iff.mpr fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (E.cumBall_eq_true_iff r a u).mpr ⟨1, le_rfl, hr1, ⟨u, h, rfl⟩⟩⟩)]).symm
          _ ≤ _ := Finset.sum_le_sum fun a _ =>
                Finset.single_le_sum (f := fun b => if E.adj a b = true then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr (hu_not_X r (by omega)))
      have heX_eq : eX + 2 = 2 * (X r).card := by
        have hcut := hcut_eq (X r)
        have htot : eX + ∑ a ∈ X r, ∑ b ∈ (X r)ᶜ, (if E.adj a b = true then 1 else 0) = 2 * (X r).card := by
          dsimp [eX]; rw [← Finset.sum_add_distrib]
          calc _ = ∑ a ∈ X r, (E.outNbrs a).card := Finset.sum_congr rfl fun a _ => by
                  rw [OrientedDigraph.outNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl (X r)]
            _ = 2 * (X r).card := by simp_rw [show ∀ a, (E.outNbrs a).card = 2 from hEr.1]; simp [mul_comm]
        omega
      have hdH_pos : ∀ a ∈ X r, 1 ≤ ((X r).filter fun b => E.adj a b = true).card := fun a ha => by
        have hcut : ∑ b ∈ (X r)ᶜ, (if E.adj a b = true then 1 else 0) ≤ 1 := by
          have hout_eq2 : ∑ x ∈ X r, ∑ b ∈ (X r)ᶜ, (if E.adj x b = true then 1 else 0) =
              ∑ x ∈ X r, (if E.adj x u = true then 1 else 0) := by
            have hcut0 := hcut_eq (X r)
            have hge := Finset.sum_le_sum (s := X r) fun x _ =>
              Finset.single_le_sum (f := fun b => if E.adj x b = true then 1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr (hu_not_X r (by omega)))
            have heq2 : ∑ x ∈ X r, (if E.adj x u = true then 1 else 0) = 2 := by
              rw [← hEr.2 u]
              change ∑ x ∈ X r, (if E.adj x u = true then 1 else 0) = (Finset.univ.filter fun x => E.adj x u = true).card
              rw [Finset.card_filter]
              exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
                simp [Bool.eq_false_iff.mpr fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (E.cumBall_eq_true_iff r x u).mpr ⟨1, le_rfl, hr1, ⟨u, h, rfl⟩⟩⟩)]
            omega
          have hle_pt := Finset.sum_eq_sum_iff_of_le (s := X r) (fun x _ =>
            Finset.single_le_sum (f := fun b => if E.adj x b = true then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr (hu_not_X r (by omega)))) |>.mp hout_eq2.symm
          rw [← hle_pt a ha]; split_ifs <;> omega
        have htot : ((X r).filter fun b => E.adj a b = true).card +
            ∑ b ∈ (X r)ᶜ, (if E.adj a b = true then 1 else 0) = 2 := by
          have ha_out : (E.outNbrs a).card = 2 := hEr.1 a
          rw [OrientedDigraph.outNbrs, Finset.card_filter, ← Finset.sum_add_sum_compl (X r)] at ha_out
          rw [Finset.card_filter]; exact ha_out
        omega
      -- (4) Extract a shortest directed cycle `C` in `E[X r]` of length `L ≥ k + 1 ≥ 4`!
      let eX_eq : Fin (X r).card ≃ X r := (Fintype.equivFinOfCardEq (by simp)).symm
      let embX : Fin (X r).card → Fin n := fun a => (eX_eq a).val
      let H := inducedDigraph E embX
      have hH_pos : ∀ a : Fin (X r).card, 1 ≤ (H.outNbrs a).card := fun a => by
        have hp := hdH_pos (embX a) (eX_eq a).property
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hp
        have hbX := (Finset.mem_filter.mp hb).1
        have hab := (Finset.mem_filter.mp hb).2
        refine Finset.card_pos.mpr ⟨eX_eq.symm ⟨b, hbX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        change E.adj (embX a) (embX (eX_eq.symm ⟨b, hbX⟩)) = true
        simpa [embX] using hab
      have hH_free : ¬H.hasDirectedCycleLe k := fun ⟨t, h1, h2, a, ha⟩ =>
        hEf ⟨t, h1, h2, embX a, inducedDigraph_hasWalk E embX t a a ha⟩
      have hex_cyc : ∃ L : ℕ, 1 ≤ L ∧ ∃ a : Fin (X r).card, H.hasWalk L a a := by
        have hXr_ne : (Finset.univ : Finset (Fin (X r).card)).Nonempty := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
            have hu2 : (E.inNbrs u).card = 2 := hEr.2 u; omega : 0 < (E.inNbrs u).card)
          have hwX : w ∈ X r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E.cumBall_eq_true_iff r w u).mpr
            ⟨1, le_rfl, hr1, ⟨u, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
          exact ⟨eX_eq.symm ⟨w, hwX⟩, Finset.mem_univ _⟩
        have hH_ex : ∀ a ∈ (Finset.univ : Finset (Fin (X r).card)), ∃ b ∈ Finset.univ, H.adj a b = true :=
          fun a _ => by
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (hH_pos a)
            exact ⟨b, Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩
        obtain ⟨L, hL1, _, a, ha⟩ := exists_cycle_of_min_outdeg_pos H Finset.univ hXr_ne hH_ex
        exact ⟨L, hL1, a, ha⟩
      classical
      let L : ℕ := Nat.find hex_cyc
      obtain ⟨hL1, a0, hLcyc⟩ := Nat.find_spec hex_cyc
      have hL_gt : k < L := by
        by_contra hle; push Not at hle; exact hH_free ⟨L, hL1, hle, a0, hLcyc⟩
      have hH_free_L : ¬H.hasDirectedCycleLe (L - 1) := fun ⟨t, h1, h2, a, ha⟩ =>
        Nat.find_min hex_cyc (by omega : t < L) ⟨h1, a, ha⟩
      -- Parameterize the shortest cycle `cyc : ZMod L → Fin (X r).card`!
      have : NeZero L := ⟨by omega⟩
      obtain ⟨f, hf0, hfL, hfa⟩ := walk_to_path H L a0 a0 hLcyc
      let cyc : ZMod L → Fin (X r).card := fun x => f ⟨x.val, lt_trans (ZMod.val_lt x) (Nat.lt_succ_self L)⟩
      have hcyc_arc : ∀ x : ZMod L, H.adj (cyc x) (cyc (x + 1)) = true := fun x => by
        have hstep := hfa ⟨x.val, ZMod.val_lt x⟩
        by_cases hlast : x.val + 1 < L
        · have hv : (x + 1).val = x.val + 1 := by
            rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt hlast]
          simpa [cyc, hv] using hstep
        · have hxL : x.val + 1 = L := by have := ZMod.val_lt x; omega
          have hv : (x + 1).val = 0 := by
            rw [ZMod.val_add, ZMod.val_one'' (by omega), hxL, Nat.mod_self]
          have hfeq : f ⟨x.val + 1, by omega⟩ = f ⟨0, by omega⟩ := by
            simp only [hxL, hfL, hf0]
          simpa [cyc, hv, hfeq] using hstep
      have hcyc_inj : Function.Injective cyc := fun x y heq => by
        by_contra hne
        have hxL := ZMod.val_lt x; have hyL := ZMod.val_lt y
        have hne' : x.val ≠ y.val := fun h => hne (by rw [← ZMod.natCast_zmod_val x, h, ZMod.natCast_zmod_val y])
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hw := path_sub_walk H f hfa x.val y.val (by omega) (by omega)
          dsimp only [cyc] at heq; rw [← heq] at hw
          have hpos : 1 ≤ y.val - x.val := by omega
          exact Nat.find_min hex_cyc (by omega : y.val - x.val < L)
            ⟨hpos, f ⟨x.val, by omega⟩, hw⟩
        · have hw := path_sub_walk H f hfa y.val x.val (by omega) (by omega)
          dsimp only [cyc] at heq; rw [heq] at hw
          have hpos : 1 ≤ x.val - y.val := by omega
          exact Nat.find_min hex_cyc (by omega : x.val - y.val < L)
            ⟨hpos, f ⟨y.val, by omega⟩, hw⟩
      -- (5) Apply `key_arc_count_lemma` to `H = C ⊔ R`!
      let C : Finset (Fin (X r).card) := Finset.univ.image cyc
      let R : Finset (Fin (X r).card) := Finset.univ \ C
      have hC_card : C.card = L := by rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, ZMod.card]
      have hR_card : R.card + L = (X r).card := by
        rw [← hC_card]; have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
        simpa [R] using this
      have hdoH : ∀ v, (H.outNbrs v).card ≤ 2 := fun v => by
        rw [← hEr.1 (embX v)]
        exact Finset.card_le_card_of_injOn embX
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
          (fun a _ b _ h => eX_eq.injective (Subtype.ext h))
      have hdiH : ∀ v, (H.inNbrs v).card ≤ 2 := fun v => by
        rw [← hEr.2 (embX v)]
        exact Finset.card_le_card_of_injOn embX
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
          (fun a _ b _ h => eX_eq.injective (Subtype.ext h))
      have hkey := key_arc_count_lemma (by omega : 4 ≤ L) H hH_free_L hdoH hdiH cyc hcyc_inj hcyc_arc
        R Finset.disjoint_sdiff (by omega)
      -- Count `e(C, C) = L` and `e(H) = 2 * |X r| - 2`!
      have heCC : ∑ a ∈ C, ∑ b ∈ C, (if H.adj a b = true then 1 else 0) = L := by
        have hno_chord : ∀ x y : ZMod L, H.adj (cyc x) (cyc y) = true → y = x + 1 := fun x y hxy => by
          by_contra hne
          have hcyc_wk : ∀ (d : ℕ) (a : ZMod L), H.hasWalk d (cyc a) (cyc (a + (d : ZMod L))) := fun d => by
            induction d with
            | zero => intro a; simp; rfl
            | succ d ihd =>
                intro a; refine ⟨cyc (a + 1), hcyc_arc a, ?_⟩
                simpa [show a + 1 + (d : ZMod L) = a + ((d + 1 : ℕ) : ZMod L) by push_cast; ring] using ihd (a + 1)
          have hcw := hcyc_wk (x - y).val y
          rw [ZMod.natCast_zmod_val, add_sub_cancel] at hcw
          have hlen_lt : (x - y).val + 1 < L := by
            have hlt := ZMod.val_lt (x - y)
            by_contra hge; push Not at hge
            have hval : (x - y).val = L - 1 := by omega
            have heq : x - y = -1 := by
              calc x - y = ((L - 1 : ℕ) : ZMod L) := by rw [← hval, ZMod.natCast_zmod_val]
                _ = -1 := by rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
            exact hne (by linear_combination -heq)
          exact Nat.find_min hex_cyc hlen_lt ⟨by omega, cyc x, ⟨cyc y, hxy, hcw⟩⟩
        rw [Finset.sum_image (fun _ _ _ _ h => hcyc_inj h)]
        calc ∑ x : ZMod L, ∑ b ∈ C, (if H.adj (cyc x) b = true then 1 else 0)
            = ∑ x : ZMod L, 1 := Finset.sum_congr rfl fun x _ => by
                rw [Finset.sum_image (fun _ _ _ _ h => hcyc_inj h),
                  Finset.sum_eq_single_of_mem (x + 1) (Finset.mem_univ _)]
                · simp [hcyc_arc x]
                · intro y _ hy; simp [Bool.eq_false_iff.mpr fun h => hy (hno_chord x y h)]
          _ = L := by simp
      have heH_eq : (∑ a ∈ C, ∑ b ∈ C, if H.adj a b = true then 1 else 0) +
          (∑ a ∈ C, ∑ b ∈ R, if H.adj a b = true then 1 else 0) +
          (∑ a ∈ R, ∑ b ∈ C, if H.adj a b = true then 1 else 0) +
          (∑ a ∈ R, ∑ b ∈ R, if H.adj a b = true then 1 else 0) = eX := by
        have htot : (∑ a : Fin (X r).card, ∑ b : Fin (X r).card, if H.adj a b = true then 1 else 0) = eX := by
          dsimp [eX]
          calc _ = ∑ a : Fin (X r).card, ∑ p : X r, if E.adj (embX a) p.val = true then 1 else 0 :=
                  Finset.sum_congr rfl fun a _ => Equiv.sum_comp eX_eq _
            _ = ∑ p : X r, ∑ q : X r, if E.adj p.val q.val = true then 1 else 0 :=
                  Equiv.sum_comp eX_eq (fun p : X r => ∑ q : X r, if E.adj p.val q.val = true then 1 else 0)
            _ = _ := by
                rw [Finset.sum_coe_sort (X r) (fun p => ∑ q : X r, if E.adj p q.val = true then 1 else 0)]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort (X r) (fun q => if E.adj a q = true then 1 else 0)
        rw [← htot]
        have hu : C ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
        rw [← hu, Finset.sum_union Finset.disjoint_sdiff]
        have h1 : ∑ a ∈ C, ∑ b ∈ C ∪ R, (if H.adj a b = true then 1 else 0) =
            (∑ a ∈ C, ∑ b ∈ C, if H.adj a b = true then 1 else 0) +
            ∑ a ∈ C, ∑ b ∈ R, if H.adj a b = true then 1 else 0 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => Finset.sum_union Finset.disjoint_sdiff
        have h2 : ∑ a ∈ R, ∑ b ∈ C ∪ R, (if H.adj a b = true then 1 else 0) =
            (∑ a ∈ R, ∑ b ∈ C, if H.adj a b = true then 1 else 0) +
            ∑ a ∈ R, ∑ b ∈ R, if H.adj a b = true then 1 else 0 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => Finset.sum_union Finset.disjoint_sdiff
        rw [h1, h2]; ring
      -- Final contradiction: `2m - 2 ≤ L + 3(m - L) = 3m - 2L ⇒ 2L ≤ m + 2 ≤ 2k ⇒ L ≤ k`!
      dsimp only at hkey
      dsimp only [C] at heCC heH_eq
      omega
  refine ⟨hmain D hfree hreg, ?_⟩
  let Drev : OrientedDigraph n :=
    { adj := fun a b => D.adj b a, irrefl := D.irrefl, antisymm := fun a b h => D.antisymm b a h }
  have hrev_free : ¬Drev.hasDirectedCycleLe k := fun ⟨t, h1, h2, v, hw⟩ => by
    have hrev_wk : ∀ (s : ℕ) (a b : Fin n), Drev.hasWalk s a b → D.hasWalk s b a := fun s => by
      induction s with
      | zero => intro a b h; change a = b at h; exact h.symm
      | succ s ih => intro a b ⟨w, haw, hwb⟩; exact D.hasWalk_trans (ih w b hwb) ⟨a, haw, rfl⟩
    exact hfree ⟨t, h1, h2, v, hrev_wk t v v hw⟩
  have hrev_reg : Drev.DoublyRegular 2 := ⟨hreg.2, hreg.1⟩
  have hball_eq : Drev.kInBall k u = D.kOutBall k u := by
    ext w; simp only [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, Finset.mem_filter,
      Finset.mem_univ, true_and, Drev.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
    have hrev_wk : ∀ (s : ℕ) (a b : Fin n), Drev.hasWalk s a b → D.hasWalk s b a := fun s => by
      induction s with
      | zero => intro a b h; change a = b at h; exact h.symm
      | succ s ih => intro a b ⟨z, haz, hzb⟩; exact D.hasWalk_trans (ih z b hzb) ⟨a, haz, rfl⟩
    have hfwd_wk : ∀ (s : ℕ) (a b : Fin n), D.hasWalk s a b → Drev.hasWalk s b a := fun s => by
      induction s with
      | zero => intro a b h; change a = b at h; exact h.symm
      | succ s ih => intro a b ⟨z, haz, hzb⟩; exact Drev.hasWalk_trans (ih z b hzb) ⟨a, haz, rfl⟩
    exact ⟨fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, hrev_wk t w u hw⟩,
      fun ⟨t, h1, h2, hw⟩ => ⟨t, h1, h2, hfwd_wk t u w hw⟩⟩
  rw [← hball_eq]; exact hmain Drev hrev_free hrev_reg

/-- **`Shot #4 Thm 2` (Weighted `PB(k)`, `CH(k)`, & `CH(k + 1)` Closure for ALL 2-Regular `QFree(k)` Digraphs!):** -/
theorem twoRegular_weighted_pbK_and_CH_allK {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (hreg : D.DoublyRegular 2) :
    let p0 : Fin n → ℝ := fun _ => (1 : ℝ) / n
    (∀ j : Fin n, ((pbkMat k D).transpose.mulVec p0) j ≤ 0) ∧
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      (∃ i : Fin n, (pbkMat k D).mulVec x i ≤ 0) ∧
      (∃ i : Fin n, x i + (k : ℝ) * ∑ j ∈ D.outNbrs i, x j ≤ 1) ∧
      (¬D.hasDirectedCycleLe (k + 1) →
        ∃ i : Fin n, x i + ((k : ℝ) + 1) * ∑ j ∈ D.outNbrs i, x j ≤ 1)) := by
  intro p0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdual : ∀ j : Fin n, ((pbkMat k D).transpose.mulVec p0) j ≤ 0 := fun j => by
    have hval : ((pbkMat k D).transpose.mulVec p0) j =
        ((k : ℝ) * ((D.inNbrs j).card : ℝ) - ((D.kOutBall k j).card : ℝ)) / n := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pbkMat, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, p0, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ i, (k : ℝ) * D.adjMat i j * ((1 : ℝ) / n) =
          (k : ℝ) * ((D.inNbrs j).card : ℝ) / n := by
        rw [OrientedDigraph.inNbrs, Finset.card_filter]; push_cast
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [OrientedDigraph.adjMat, Matrix.of_apply]
        by_cases h : D.adj i j = true <;> simp [h]; ring
      have h2 : ∑ i, kBallMat k D j i * ((1 : ℝ) / n) = ((D.kOutBall k j).card : ℝ) / n := by
        rw [OrientedDigraph.kOutBall, Finset.card_filter]; push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [kBallMat, Matrix.of_apply]
        by_cases h : D.cumBall k j i = true <;> simp [h]
      rw [h1, h2]; ring
    rw [hval]
    have hb := (twoRegular_pointwise_kBall_ge_two_k hk D hfree hreg j).2
    have hbd : (k : ℝ) * ((D.inNbrs j).card : ℝ) ≤ ((D.kOutBall k j).card : ℝ) := by
      have : (D.inNbrs j).card = 2 := hreg.2 j; rw [this]; exact_mod_cast (by linarith : k * 2 ≤ (D.kOutBall k j).card)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hnR)
  refine ⟨hdual, fun x hx_nn hx_sum => ?_⟩
  have hpb : ∃ i : Fin n, (pbkMat k D).mulVec x i ≤ 0 := by
    by_contra hall; push Not at hall
    have hpos : 0 < dotProduct p0 ((pbkMat k D).mulVec x) :=
      Finset.sum_pos (fun i _ => mul_pos (div_pos zero_lt_one hnR) (hall i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hle : dotProduct p0 ((pbkMat k D).mulVec x) ≤ 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hx_nn j) (hdual j)
    linarith
  have hch := pbK_implies_CH_k_and_succ D x hx_nn hx_sum hpb
  exact ⟨hpb, hch.1 hfree, hch.2⟩

/-- **`Shot #4 Thm 2` Corollary (Unweighted Eulerian `Δ ≤ 2` `PB(k)` Closure for ALL `k ≥ 2`):** -/
theorem eulerian_maxDeg2_unweighted_pbK_allK {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (heul : D.IsEulerian)
    (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ 2) :
    ∃ u : Fin n, k * (D.outNbrs u).card ≤ (D.kInBall k u).card := by
  classical
  -- Pass to a terminal SCC `S`: if `|S| = 1` sink; if `∃ u ∈ S, d⁺(u) = 1`, walk `k` steps backward;
  -- else `∀ u ∈ S, d⁺_S(u) = 2`, hence by Eulerian sum `d⁻_S(u) = 2` ⇒ `twoRegular_pointwise_kBall_ge_two_k`!
  let Closed : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S => S.Nonempty ∧ ∀ u ∈ S, ∀ v, D.adj u v = true → v ∈ S
  have hCne : Closed.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  obtain ⟨S, hSC, hSmin⟩ := Finset.exists_min_image Closed (fun S => S.card) hCne
  obtain ⟨hSne, hScl⟩ := (Finset.mem_filter.mp hSC).2
  by_cases h1 : S.card = 1
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hd0 : (D.outNbrs u).card = 0 := Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      have hvS := hScl u (by rw [hu]; simp) v (Finset.mem_filter.mp hv).2
      rw [hu, Finset.mem_singleton] at hvS; subst hvS
      have := (Finset.mem_filter.mp hv).2; rw [D.irrefl] at this; cases this
    exact ⟨u, by simp [hd0]⟩
  · have hsc : ∀ u ∈ S, ∀ v ∈ S, ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v := fun u hu v hv => by
      let R : Finset (Fin n) := Finset.univ.filter fun w => ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u w
      have hRu : ∀ w ∈ R, ∀ z, D.adj w z = true → z ∈ R := fun w hw z hwz => by
        obtain ⟨t, _, hwt⟩ := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, by omega, D.hasWalk_trans hwt ⟨z, hwz, rfl⟩⟩
      have hRsub : R ⊆ S := fun w hw => by
        obtain ⟨t, _, hwt⟩ := (Finset.mem_filter.mp hw).2
        have hstep : ∀ s a b, a ∈ S → D.hasWalk s a b → b ∈ S := fun s => by
          induction s with
          | zero => intro a b ha h; change a = b at h; exact h ▸ ha
          | succ s ih => intro a b ha ⟨z, haz, hzb⟩; exact ih z b (hScl a ha z haz) hzb
        exact hstep t u w hu hwt
      have hRne : R.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have hsing : ({u} : Finset (Fin n)) ∈ Closed := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.singleton_nonempty u, fun a ha z haz => by
            rw [Finset.mem_singleton.mp ha] at haz
            have : z ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, ⟨z, haz, rfl⟩⟩
            simp [he] at this⟩
        have hle := hSmin {u} hsing
        change S.card ≤ ({u} : Finset (Fin n)).card at hle
        rw [Finset.card_singleton] at hle
        exact h1 (le_antisymm hle (Finset.card_pos.mpr hSne))
      have hReq : R = S := Finset.eq_of_subset_of_card_le hRsub (hSmin R (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRne, hRu⟩))
      rw [← hReq] at hv; exact (Finset.mem_filter.mp hv).2
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    let emb : Fin S.card → Fin n := fun a => (eS a).val
    let DS := inducedDigraph D emb
    have hDS_free : ¬DS.hasDirectedCycleLe k := fun ⟨t, ht1, htk, a, ha⟩ =>
      hfree ⟨t, ht1, htk, emb a, inducedDigraph_hasWalk D emb t a a ha⟩
    have hDS_out_eq : ∀ a, (DS.outNbrs a).card = (D.outNbrs (emb a)).card := fun a =>
      Finset.card_bij (fun b _ => emb b)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => eS.injective (Subtype.ext h))
        (fun v hv => by
          have hvS := hScl (emb a) (eS a).property v (Finset.mem_filter.mp hv).2
          exact ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change D.adj (emb a) (emb (eS.symm ⟨v, hvS⟩)) = true
            simpa [emb] using (Finset.mem_filter.mp hv).2⟩, by simp [emb]⟩)
    have hDS_sc : ∀ a b : Fin S.card, a ≠ b → ∃ t, 1 ≤ t ∧ DS.hasWalk t a b := fun a b _ => by
      obtain ⟨t, ht1, hw⟩ := hsc (emb a) (eS a).property (emb b) (eS b).property
      have hlift : ∀ s x y (hx : x ∈ S) (hy : y ∈ S), D.hasWalk s x y →
          DS.hasWalk s (eS.symm ⟨x, hx⟩) (eS.symm ⟨y, hy⟩) := fun s => by
        induction s with
        | zero => intro x y hx hy h; change x = y at h; subst h; rfl
        | succ s ih =>
            intro x y hx hy ⟨z, hxz, hzy⟩
            have hzS := hScl x hx z hxz
            exact ⟨eS.symm ⟨z, hzS⟩, by change D.adj (emb _) (emb _) = true; simpa [emb] using hxz,
              ih z y hzS hy hzy⟩
      refine ⟨t, ht1, ?_⟩
      simpa [emb] using hlift t (emb a) (emb b) (eS a).property (eS b).property hw
    by_cases hex1 : ∃ a : Fin S.card, (DS.outNbrs a).card < 2
    · obtain ⟨a, ha⟩ := hex1
      by_contra hno; push Not at hno
      have hce_S : ∀ b : Fin S.card, (DS.kInBall k b).card < k * (DS.outNbrs b).card := fun b => by
        have hle : (DS.kInBall k b).card ≤ (D.kInBall k (emb b)).card :=
          Finset.card_le_card_of_injOn emb
            (fun c hc => by
              obtain ⟨t, ht1, htk, hw⟩ := (DS.cumBall_eq_true_iff k c b).mp (Finset.mem_filter.mp hc).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_eq_true_iff k (emb c) (emb b)).mpr ⟨t, ht1, htk, inducedDigraph_hasWalk D emb t c b hw⟩⟩)
            (fun _ _ _ _ h => eS.injective (Subtype.ext h))
        have := hno (emb b); rw [hDS_out_eq b]; omega
      have hge2 := pbK_strongly_connected_delta_out_ge_two (by omega) DS hDS_free hDS_sc hce_S a
      omega
    · push Not at hex1
      have hdo2 : ∀ a, DS.outDeg a = 2 := fun a => by
        change (DS.outNbrs a).card = 2
        have h1 := hex1 a; have h2 := hmax (emb a); rw [hDS_out_eq a] at *; omega
      have hdi_le2 : ∀ a, (DS.inNbrs a).card ≤ 2 := fun a => by
        calc (DS.inNbrs a).card ≤ (D.inNbrs (emb a)).card :=
              Finset.card_le_card_of_injOn emb
                (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
                (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          _ = (D.outNbrs (emb a)).card := (heul (emb a)).symm
          _ = 2 := by rw [← hDS_out_eq a]; exact hdo2 a
      have hsum_eq : ∑ a : Fin S.card, (DS.inNbrs a).card = ∑ a : Fin S.card, 2 := by
        calc _ = ∑ a, ∑ b, if DS.adj b a = true then 1 else 0 := Finset.sum_congr rfl fun a _ => Finset.card_filter _ _
          _ = ∑ b, ∑ a, if DS.adj b a = true then 1 else 0 := Finset.sum_comm
          _ = ∑ b, (DS.outNbrs b).card := Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
          _ = ∑ _b, 2 := Finset.sum_congr rfl fun b _ => hdo2 b
      have hdi2 : ∀ a, DS.inDeg a = 2 := fun a =>
        ((Finset.sum_eq_sum_iff_of_le (fun b _ => hdi_le2 b)).mp hsum_eq) a (Finset.mem_univ a)
      let a0 : Fin S.card := ⟨0, Finset.card_pos.mpr hSne⟩
      have hb := (twoRegular_pointwise_kBall_ge_two_k hk DS hDS_free ⟨hdo2, hdi2⟩ a0).1
      have hle : (DS.kInBall k a0).card ≤ (D.kInBall k (emb a0)).card :=
        Finset.card_le_card_of_injOn emb
          (fun c hc => by
            obtain ⟨t, ht1, htk, hw⟩ := (DS.cumBall_eq_true_iff k c a0).mp (Finset.mem_filter.mp hc).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff k (emb c) (emb a0)).mpr ⟨t, ht1, htk, inducedDigraph_hasWalk D emb t c a0 hw⟩⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
      refine ⟨emb a0, ?_⟩
      rw [← hDS_out_eq a0, show (DS.outNbrs a0).card = 2 from hdo2 a0]; omega

/-! ### Part 3 — All-`k` `k`-Unambiguous / `k`-Partite Cyclic Master Closure & `C_DD` `GM-PB(2)` (`Thm 3`) -/

/-- Helper: homomorphism to `ZMod m` (`m ≥ k`) advancing by `+1` on every arc implies `k`-unambiguity! -/
theorem kPartite_cyclic_is_kUnambiguous {n k m : ℕ} (hm : k ≤ m)
    (D : OrientedDigraph n) (φ : Fin n → ZMod m)
    (hstep : ∀ u v : Fin n, D.adj u v = true → φ v = φ u + 1) :
    ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ k → ∀ u v : Fin n, D.hasWalk a u v → ¬D.hasWalk b u v := by
  have hwalk_phi : ∀ (t : ℕ) (u v : Fin n), D.hasWalk t u v → φ v = φ u + (t : ZMod m) := fun t => by
    induction t with
    | zero => intro u v h; change u = v at h; subst h; simp
    | succ t ih =>
        intro u v ⟨w, huw, hwv⟩
        rw [ih w v hwv, hstep u w huw]; push_cast; ring
  intro a b _ hab hbk u v hwa hwb
  have h1 := hwalk_phi a u v hwa
  have h2 := hwalk_phi b u v hwb
  have heq : ((b - a : ℕ) : ZMod m) = 0 := by
    have : (b : ZMod m) = (a : ZMod m) := by linear_combination h1 - h2
    rw [Nat.cast_sub (le_of_lt hab), this, sub_self]
  have : NeZero m := ⟨by omega⟩
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega

/-- **`Shot #4 Thm 3A` (All-`k` `k`-Unambiguous Master Closure):**
    Every `k`-unambiguous `QFree(k)` digraph (`k ≥ 2`) unconditionally satisfies:
    1. Weighted `PB(k)` (`∃ v, (P_k x)_v ≤ 0`), hence weighted `CH(k)` and (if `QFree(k+1)`) weighted `CH(k+1)`;
    2. When `QFree(k+1)`: weighted `L16-sym(k + 1)` (`∃ v, (k + 1) d_v ≤ x(B_k^+(v)) + x(B_k^-(v))`)! -/
theorem kUnambiguous_master_closure {n k : ℕ} (_hn : 0 < n) (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hnsf : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ k → ∀ u v : Fin n, D.hasWalk a u v → ¬D.hasWalk b u v)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    (∃ v : Fin n, (pbkMat k D).mulVec x v ≤ 0) ∧
    (∃ v : Fin n, x v + (k : ℝ) * (∑ j ∈ D.outNbrs v, x j) ≤ 1) ∧
    (¬D.hasDirectedCycleLe (k + 1) →
      (∃ v : Fin n, x v + ((k : ℝ) + 1) * (∑ j ∈ D.outNbrs v, x j) ≤ 1) ∧
      (∃ v : Fin n, ((k : ℝ) + 1) * (∑ j ∈ D.outNbrs v, x j) ≤
        (∑ j ∈ D.kOutBall k v, x j) + (∑ j ∈ D.kInBall k v, x j))) := by
  -- Restrict to a terminal SCC `S` inside `supp(x)`.
  let Supp : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i
  have hSupp_ne : Supp.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) =>
      le_antisymm (not_lt.mp (by
        have hi : i ∉ Supp := by rw [he]; exact Finset.notMem_empty i
        simpa [Supp] using hi)) (hx_nn i)]
  let Closed : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S => S.Nonempty ∧ S ⊆ Supp ∧ ∀ u ∈ S, ∀ v ∈ Supp, D.adj u v = true → v ∈ S
  have hCne : Closed.Nonempty := ⟨Supp, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hSupp_ne, Subset.rfl, fun _ _ _ hv _ => hv⟩⟩
  obtain ⟨S, hSC, hSmin⟩ := Finset.exists_min_image Closed (fun S => S.card) hCne
  obtain ⟨hSne, hSsub, hScl⟩ := (Finset.mem_filter.mp hSC).2
  have hx_pos_S : ∀ u ∈ S, 0 < x u := fun u hu => (Finset.mem_filter.mp (hSsub hu)).2
  have hO_out_zero : ∀ u ∈ S, ∀ v, D.adj u v = true → v ∉ S → x v = 0 := fun u hu v huv hvS => by
    by_contra hne
    exact hvS (hScl u hu v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hx_nn v) (Ne.symm hne)⟩) huv)
  -- Sink case: `∃ u ∈ S, ∀ v ∈ S, D.adj u v = false` ⇒ `d_u = 0`!
  by_cases hsink : ∃ u ∈ S, ∑ v ∈ D.outNbrs u, x v = 0
  · obtain ⟨u, huS, hdu0⟩ := hsink
    have hpb : (pbkMat k D).mulVec x u ≤ 0 := by
      have h1 : (D.adjMat.mulVec x) u = 0 := by
        simp only [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply]
        have : ∑ j : Fin n, (if D.adj u j = true then (1 : ℝ) else 0) * x j = ∑ j ∈ D.outNbrs u, x j := by
          rw [OrientedDigraph.outNbrs, Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [this, hdu0]
      have h2 : 0 ≤ ((kBallMat k D).transpose.mulVec x) u := by
        change 0 ≤ ∑ j : Fin n, (kBallMat k D j u) * x j
        exact Finset.sum_nonneg fun j _ => mul_nonneg
          (by change 0 ≤ if D.cumBall k j u = true then (1 : ℝ) else 0; split_ifs <;> norm_num) (hx_nn j)
      have hsub : (pbkMat k D).mulVec x u = (k : ℝ) * (D.adjMat.mulVec x) u - ((kBallMat k D).transpose.mulVec x) u := by
        simp [pbkMat, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [hsub, h1]; linarith
    have hch := pbK_implies_CH_k_and_succ D x hx_nn hx_sum ⟨u, hpb⟩
    exact ⟨⟨u, hpb⟩, hch.1 hfree, fun hfree1 => ⟨hch.2 hfree1, ⟨u, by
      rw [hdu0, mul_zero]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => hx_nn _) (Finset.sum_nonneg fun _ _ => hx_nn _)⟩⟩⟩
  · -- Non-sink case: `S` is strongly connected with `d_S > 0` and `l_S > 0` everywhere!
    push Not at hsink
    have hdu_pos : ∀ u ∈ S, 0 < ∑ v ∈ D.outNbrs u, x v := fun u hu =>
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => hx_nn _) (Ne.symm (hsink u hu))
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    let emb : Fin S.card → Fin n := fun a => (eS a).val
    let DS := inducedDigraph D emb
    have hDS_free : ¬DS.hasDirectedCycleLe k := fun ⟨t, h1, h2, a, ha⟩ =>
      hfree ⟨t, h1, h2, emb a, inducedDigraph_hasWalk D emb t a a ha⟩
    have hDS_nsf : ∀ a b, 1 ≤ a → a < b → b ≤ k → ∀ u v, DS.hasWalk a u v → ¬DS.hasWalk b u v :=
      fun a b h1 h2 h3 u v ha hb =>
        hnsf a b h1 h2 h3 (emb u) (emb v) (inducedDigraph_hasWalk D emb a u v ha)
          (inducedDigraph_hasWalk D emb b u v hb)
    let xS : Fin S.card → ℝ := fun a => x (emb a)
    have hxS_pos : ∀ a, 0 < xS a := fun a => hx_pos_S (emb a) (eS a).property
    have hdS_eq : ∀ a, ∑ b ∈ DS.outNbrs a, xS b = ∑ v ∈ D.outNbrs (emb a), x v := fun a => by
      rw [OrientedDigraph.outNbrs, OrientedDigraph.outNbrs, Finset.sum_filter, Finset.sum_filter]
      calc ∑ b : Fin S.card, (if DS.adj a b = true then xS b else 0)
          = ∑ p : S, if D.adj (emb a) p.val = true then x p.val else 0 :=
              Equiv.sum_comp eS (fun p : S => if D.adj (emb a) p.val = true then x p.val else 0)
        _ = ∑ v ∈ S, if D.adj (emb a) v = true then x v else 0 :=
              Finset.sum_coe_sort S (fun v => if D.adj (emb a) v = true then x v else 0)
        _ = ∑ v : Fin n, if D.adj (emb a) v = true then x v else 0 :=
              Finset.sum_subset (Finset.subset_univ S) fun v _ hv => by
                split_ifs with ha; exact hO_out_zero (emb a) (eS a).property v ha hv; rfl
    have hdS_pos : ∀ a, 0 < ∑ b ∈ DS.outNbrs a, xS b := fun a => by
      rw [hdS_eq]; exact hdu_pos (emb a) (eS a).property
    have hDS_sc : ∀ a b : Fin S.card, ∃ t : ℕ, 1 ≤ t ∧ DS.hasWalk t a b := fun a b => by
      classical
      let RS : Finset (Fin S.card) := Finset.univ.filter fun c => ∃ t : ℕ, 1 ≤ t ∧ DS.hasWalk t a c
      have hRS_ne : RS.Nonempty := by
        have hneO : (DS.outNbrs a).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; have := hdS_pos a; simp [he] at this
        obtain ⟨c, hc⟩ := hneO
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, ⟨c, (Finset.mem_filter.mp hc).2, rfl⟩⟩⟩
      let RSimg := RS.image emb
      have hRS_cl : ∀ u ∈ RSimg, ∀ v ∈ Supp, D.adj u v = true → v ∈ RSimg := fun u hu v hv huv => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
        have hvS := hScl (emb c) (eS c).property v hv huv
        obtain ⟨t, _, hwt⟩ := (Finset.mem_filter.mp hc).2
        refine Finset.mem_image.mpr ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, t + 1, by omega, DS.hasWalk_trans hwt ⟨eS.symm ⟨v, hvS⟩, by
            change D.adj (emb c) (emb _) = true; simpa [emb] using huv, rfl⟩⟩, by simp [emb]⟩
      have hRS_eq : RSimg = S := Finset.eq_of_subset_of_card_le
        (fun u hu => by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu; exact (eS c).property)
        (hSmin RSimg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRS_ne.image emb,
          fun u hu => hSsub (by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu; exact (eS c).property), hRS_cl⟩))
      have hbRS : emb b ∈ RSimg := hRS_eq ▸ (eS b).property
      obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp hbRS
      have : c = b := eS.injective (Subtype.ext hcb)
      subst this; exact (Finset.mem_filter.mp hc).2
    have hlS_pos : ∀ a : Fin S.card, 0 < ∑ b ∈ DS.inNbrs a, xS b := fun a => by
      obtain ⟨t, ht1, hw⟩ := hDS_sc a a
      have hlast : ∀ s p q, DS.hasWalk (s + 1) p q → ∃ c, DS.adj c q = true := fun s => by
        induction s with
        | zero => intro p q ⟨z, hpz, hzq⟩; change z = q at hzq; subst z; exact ⟨p, hpz⟩
        | succ s ih => intro p q ⟨z, _, hzq⟩; exact ih z q hzq
      cases t with
      | zero => omega
      | succ t' =>
          obtain ⟨c, hca⟩ := hlast t' a a hw
          exact Finset.sum_pos' (fun b _ => le_of_lt (hxS_pos b))
            ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩, hxS_pos c⟩
    -- Build transition matrix `P_{ij} = A_{ij} xS_j / dS_i` and stationary law `π > 0`!
    let dS : Fin S.card → ℝ := fun a => ∑ b ∈ DS.outNbrs a, xS b
    let lS : Fin S.card → ℝ := fun a => ∑ b ∈ DS.inNbrs a, xS b
    let P : Matrix (Fin S.card) (Fin S.card) ℝ :=
      Matrix.of fun a b => if DS.adj a b = true then xS b / dS a else 0
    have hP_nn : ∀ a b, 0 ≤ P a b := fun a b => by
      dsimp [P]; split_ifs; exact div_nonneg (le_of_lt (hxS_pos b)) (le_of_lt (hdS_pos a)); norm_num
    have hP_row : ∀ a, ∑ b, P a b = 1 := fun a => by
      simp only [P, Matrix.of_apply, ← Finset.sum_filter]
      change (∑ b ∈ DS.outNbrs a, xS b / dS a) = 1
      rw [← Finset.sum_div, div_self (ne_of_gt (hdS_pos a))]
    obtain ⟨π, hπ_nn, hπ_sum, hπ_stat⟩ := exists_stationary_dist (Finset.card_pos.mpr hSne) P hP_nn hP_row
    have hπ_pos : ∀ a, 0 < π a := fun a => by
      have hP_pow : ∀ s p q, DS.hasWalk s p q → 0 < (P ^ s) p q := fun s => by
        induction s with
        | zero => intro p q h; change p = q at h; subst h; simp
        | succ s ih =>
            intro p q ⟨w, hpw, hwq⟩; rw [pow_succ', Matrix.mul_apply]
            have hP_nn_pow : ∀ r x y, 0 ≤ (P ^ r) x y := fun r => by
              induction r with
              | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
              | succ r ihr => intro x y; rw [pow_succ', Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (hP_nn x z) (ihr z y)
            exact Finset.sum_pos' (fun z _ => mul_nonneg (hP_nn p z) (hP_nn_pow s z q))
              ⟨w, Finset.mem_univ w, mul_pos (by simp [P, hpw]; exact div_pos (hxS_pos w) (hdS_pos p)) (ih w q hwq)⟩
      have hπ_pow : ∀ s b, ∑ c, π c * (P ^ s) c b = π b := fun s => by
        induction s with
        | zero => intro b; simp [pow_zero, Matrix.one_apply]
        | succ s ih =>
            intro b; rw [pow_succ]
            calc _ = ∑ w, (∑ c, π c * (P ^ s) c w) * P w b := by
                      simp_rw [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]
              _ = π b := by simp_rw [ih]; exact hπ_stat b
      obtain ⟨a0, ha0⟩ : ∃ a0, 0 < π a0 := by
        by_contra h0; push Not at h0
        linarith [Finset.sum_eq_zero fun c (_ : c ∈ Finset.univ) => le_antisymm (h0 c) (hπ_nn c)]
      obtain ⟨t, _, hw⟩ := hDS_sc a0 a
      rw [← hπ_pow t a]
      exact Finset.sum_pos' (fun c _ => mul_nonneg (hπ_nn c) (by
        have hP_nn_pow : ∀ r x y, 0 ≤ (P ^ r) x y := fun r => by
          induction r with
          | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
          | succ r ihr => intro x y; rw [pow_succ', Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (hP_nn x z) (ihr z y)
        exact hP_nn_pow t c a)) ⟨a0, Finset.mem_univ a0, mul_pos ha0 (hP_pow t a0 a hw)⟩
    have hstat_DS : ∀ b, ∑ a ∈ DS.inNbrs b, π a * (xS b / dS a) = π b := fun b => by
      have : ∑ a, π a * P a b = ∑ a ∈ DS.inNbrs b, π a * (xS b / dS a) := by
        simp only [P, Matrix.of_apply, mul_ite, mul_zero, ← Finset.sum_filter]; rfl
      rw [← this]; exact hπ_stat b
    -- Invoke `allQ_shortcutFree_kl_shell_product` at `(t = 1, α = 1/2)`!
    have hkl := allQ_shortcutFree_kl_shell_product hk DS hDS_free hDS_nsf xS hxS_pos hdS_pos hlS_pos
      π hπ_pos hπ_sum hstat_DS 1 (1 / 2) zero_le_one (by norm_num) (by norm_num)
    obtain ⟨a_pb, ha_pb⟩ := hkl.2.2.2
    -- `lS a_pb + ∑_{r ∈ Icc 2 k} sRev r a_pb ≤ x(B_k^-(emb a_pb))`!
    have hball_in_le : lS a_pb + ∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_pb, xS b ≤
        ∑ v ∈ D.kInBall k (emb a_pb), x v := by
      have hdisj_shells : ∀ r1 ∈ insert 1 (Finset.Icc 2 k), ∀ r2 ∈ insert 1 (Finset.Icc 2 k),
          r1 ≠ r2 → Disjoint (DS.distInShell r1 a_pb) (DS.distInShell r2 a_pb) := fun r1 hr1 r2 hr2 hne =>
        Finset.disjoint_left.mpr fun b hb1 hb2 => by
          have hw1 : DS.hasWalk r1 b a_pb := by
            have := (Finset.mem_filter.mp hb1).2; exact (DS.distStratum_eq_true_iff r1 b a_pb).mp this |>.1
          have hw2 : DS.hasWalk r2 b a_pb := by
            have := (Finset.mem_filter.mp hb2).2; exact (DS.distStratum_eq_true_iff r2 b a_pb).mp this |>.1
          have hb1' : 1 ≤ r1 ∧ r1 ≤ k := by
            rcases Finset.mem_insert.mp hr1 with rfl | hm; omega; have := Finset.mem_Icc.mp hm; omega
          have hb2' : 1 ≤ r2 ∧ r2 ≤ k := by
            rcases Finset.mem_insert.mp hr2 with rfl | hm; omega; have := Finset.mem_Icc.mp hm; omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hDS_nsf r1 r2 hb1'.1 hlt hb2'.2 b a_pb hw1 hw2
          · exact hDS_nsf r2 r1 hb2'.1 hgt hb1'.2 b a_pb hw2 hw1
      have hsh1 : DS.distInShell 1 a_pb = DS.inNbrs a_pb := by
        ext b; simp [OrientedDigraph.distInShell, OrientedDigraph.distStratum_one_eq_adj, OrientedDigraph.inNbrs]
      have hsub_in : (insert 1 (Finset.Icc 2 k)).biUnion (fun r => DS.distInShell r a_pb) ⊆ DS.kInBall k a_pb := by
        intro b hb; obtain ⟨r, hr, hbr⟩ := Finset.mem_biUnion.mp hb
        have hrk : 1 ≤ r ∧ r ≤ k := by
          rcases Finset.mem_insert.mp hr with rfl | hm; omega; have := Finset.mem_Icc.mp hm; omega
        have hw := (DS.distStratum_eq_true_iff r b a_pb).mp (Finset.mem_filter.mp hbr).2 |>.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (DS.cumBall_eq_true_iff k b a_pb).mpr ⟨r, hrk.1, hrk.2, hw⟩⟩
      have hsum_shells : lS a_pb + ∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_pb, xS b ≤
          ∑ b ∈ DS.kInBall k a_pb, xS b := by
        have hbi : ∑ b ∈ (insert 1 (Finset.Icc 2 k)).biUnion (fun r => DS.distInShell r a_pb), xS b =
            ∑ r ∈ insert 1 (Finset.Icc 2 k), ∑ b ∈ DS.distInShell r a_pb, xS b :=
          Finset.sum_biUnion hdisj_shells
        rw [Finset.sum_insert (by simp), hsh1] at hbi
        exact hbi.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun _ _ _ => le_of_lt (hxS_pos _))
      refine hsum_shells.trans ?_
      calc ∑ b ∈ DS.kInBall k a_pb, xS b
          = ∑ v ∈ (DS.kInBall k a_pb).image emb, x v :=
              (Finset.sum_image fun _ _ _ _ h => eS.injective (Subtype.ext h)).symm
        _ ≤ ∑ v ∈ D.kInBall k (emb a_pb), x v :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
                obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff k b a_pb).mp (Finset.mem_filter.mp hb).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (D.cumBall_eq_true_iff k (emb b) (emb a_pb)).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D emb t b a_pb hw⟩⟩)
                fun _ _ _ => hx_nn _
    have hpb_row : (pbkMat k D).mulVec x (emb a_pb) ≤ 0 := by
      have heval : (pbkMat k D).mulVec x (emb a_pb) =
          (k : ℝ) * (∑ v ∈ D.outNbrs (emb a_pb), x v) - ∑ v ∈ D.kInBall k (emb a_pb), x v := by
        have hsub : (pbkMat k D).mulVec x (emb a_pb) =
            (k : ℝ) * (D.adjMat.mulVec x) (emb a_pb) - ((kBallMat k D).transpose.mulVec x) (emb a_pb) := by
          simp [pbkMat, Matrix.sub_mulVec, Matrix.smul_mulVec]
        rw [hsub]
        congr 1
        · simp only [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply,
            OrientedDigraph.outNbrs, Finset.sum_filter]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by
            by_cases h : D.adj (emb a_pb) v = true <;> simp [h]
        · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kBallMat,
            Matrix.of_apply, OrientedDigraph.kInBall, Finset.sum_filter]
          exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [heval, ← hdS_eq a_pb]; linarith [ha_pb, hball_in_le]
    have hch := pbK_implies_CH_k_and_succ D x hx_nn hx_sum ⟨emb a_pb, hpb_row⟩
    refine ⟨⟨emb a_pb, hpb_row⟩, hch.1 hfree, fun hfree1 => ⟨hch.2 hfree1, ?_⟩⟩
    -- `L16-sym(k + 1)`: invoke `allQ_shortcutFree_kl_shell_product` at `(t = 1, α = 1/2)`!
    obtain ⟨a_sym, ha_sym⟩ := hkl.1
    have hpos_l : 0 < lS a_sym / dS a_sym := div_pos (hlS_pos a_sym) (hdS_pos a_sym)
    have hs_pos : ∀ r ∈ Finset.Icc 2 k, 0 < ∑ b ∈ DS.distOutShell r a_sym, xS b := fun r hr => by
      by_contra hle; push Not at hle
      have h0 : ∑ b ∈ DS.distOutShell r a_sym, xS b = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ => le_of_lt (hxS_pos _))
      have hpr0 : ∏ s ∈ Finset.Icc 2 k,
          (((∑ b ∈ DS.distOutShell s a_sym, xS b) / dS a_sym) ^ (1 / 2 : ℝ) *
           ((∑ b ∈ DS.distInShell s a_sym, xS b) / dS a_sym) ^ (1 - 1 / 2 : ℝ)) = 0 :=
        Finset.prod_eq_zero hr (by rw [h0, zero_div, Real.zero_rpow (by norm_num), zero_mul])
      rw [hpr0, mul_zero] at ha_sym; linarith
    have hsr_pos : ∀ r ∈ Finset.Icc 2 k, 0 < ∑ b ∈ DS.distInShell r a_sym, xS b := fun r hr => by
      by_contra hle; push Not at hle
      have h0 : ∑ b ∈ DS.distInShell r a_sym, xS b = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ => le_of_lt (hxS_pos _))
      have hpr0 : ∏ s ∈ Finset.Icc 2 k,
          (((∑ b ∈ DS.distOutShell s a_sym, xS b) / dS a_sym) ^ (1 / 2 : ℝ) *
           ((∑ b ∈ DS.distInShell s a_sym, xS b) / dS a_sym) ^ (1 - 1 / 2 : ℝ)) = 0 :=
        Finset.prod_eq_zero hr (by rw [h0, zero_div, Real.zero_rpow (by norm_num), mul_zero])
      rw [hpr0, mul_zero] at ha_sym; linarith
    have hlog_ge : 0 ≤ Real.log (lS a_sym / dS a_sym) +
        ∑ r ∈ Finset.Icc 2 k, ((1 / 2 : ℝ) * Real.log ((∑ b ∈ DS.distOutShell r a_sym, xS b) / dS a_sym) +
          (1 / 2 : ℝ) * Real.log ((∑ b ∈ DS.distInShell r a_sym, xS b) / dS a_sym)) := by
      have hlg := Real.log_le_log zero_lt_one ha_sym
      rw [Real.log_one, Real.rpow_one, Real.log_mul (ne_of_gt hpos_l) (ne_of_gt (Finset.prod_pos fun r hr =>
        mul_pos (Real.rpow_pos_of_pos (div_pos (hs_pos r hr) (hdS_pos a_sym)) _)
          (Real.rpow_pos_of_pos (div_pos (hsr_pos r hr) (hdS_pos a_sym)) _))),
        Real.log_prod (fun r hr => ne_of_gt (mul_pos (Real.rpow_pos_of_pos (div_pos (hs_pos r hr) (hdS_pos a_sym)) _)
          (Real.rpow_pos_of_pos (div_pos (hsr_pos r hr) (hdS_pos a_sym)) _)))] at hlg
      refine hlg.trans_eq (congrArg (Real.log (lS a_sym / dS a_sym) + ·) (Finset.sum_congr rfl fun r hr => ?_))
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (div_pos (hs_pos r hr) (hdS_pos a_sym)) _))
          (ne_of_gt (Real.rpow_pos_of_pos (div_pos (hsr_pos r hr) (hdS_pos a_sym)) _)),
        Real.log_rpow (div_pos (hs_pos r hr) (hdS_pos a_sym)),
        Real.log_rpow (div_pos (hsr_pos r hr) (hdS_pos a_sym))]
      ring
    -- Apply `log t ≤ t - 1` to every term in `hlog_ge`!
    have hsum_ge : (k : ℝ) * dS a_sym ≤ lS a_sym +
        (1 / 2 : ℝ) * (∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distOutShell r a_sym, xS b) +
        (1 / 2 : ℝ) * (∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_sym, xS b) := by
      have h1 : Real.log (lS a_sym / dS a_sym) ≤ lS a_sym / dS a_sym - 1 :=
        Real.log_le_sub_one_of_pos hpos_l
      have h2 : ∑ r ∈ Finset.Icc 2 k,
          ((1 / 2 : ℝ) * Real.log ((∑ b ∈ DS.distOutShell r a_sym, xS b) / dS a_sym) +
           (1 / 2 : ℝ) * Real.log ((∑ b ∈ DS.distInShell r a_sym, xS b) / dS a_sym)) ≤
          ∑ r ∈ Finset.Icc 2 k,
            ((1 / 2 : ℝ) * ((∑ b ∈ DS.distOutShell r a_sym, xS b) / dS a_sym - 1) +
             (1 / 2 : ℝ) * ((∑ b ∈ DS.distInShell r a_sym, xS b) / dS a_sym - 1)) :=
        Finset.sum_le_sum fun r hr => add_le_add
          (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hs_pos r hr) (hdS_pos a_sym))) (by norm_num))
          (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hsr_pos r hr) (hdS_pos a_sym))) (by norm_num))
      have hcard_Icc : ((Finset.Icc 2 k).card : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.card_Icc]; rw [show k + 1 - 2 = k - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      have htot : (k : ℝ) ≤ lS a_sym / dS a_sym +
          (1 / 2 : ℝ) * ((∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distOutShell r a_sym, xS b) / dS a_sym) +
          (1 / 2 : ℝ) * ((∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_sym, xS b) / dS a_sym) := by
        have hstep := hlog_ge.trans (add_le_add h1 h2)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_div, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_Icc] at hstep
        linarith
      have hmul := mul_le_mul_of_nonneg_right htot (le_of_lt (hdS_pos a_sym))
      have hne := ne_of_gt (hdS_pos a_sym)
      have hmul' : (k : ℝ) * dS a_sym ≤
          lS a_sym + (1 / 2 : ℝ) * (∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distOutShell r a_sym, xS b) +
          (1 / 2 : ℝ) * (∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_sym, xS b) := by
        calc (k : ℝ) * dS a_sym
            ≤ (lS a_sym / dS a_sym +
                (1 / 2 : ℝ) * ((∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distOutShell r a_sym, xS b) / dS a_sym) +
                (1 / 2 : ℝ) * ((∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_sym, xS b) / dS a_sym)) * dS a_sym := hmul
          _ = _ := by field_simp [hne]; exact mul_div_cancel_left₀ _ hne
      exact hmul'
    -- Actually, use `α = 1` gives `OAI(k)` and `α = 0` gives `PB(k)`, so `(1/2)(OAI(k) + PB(k))`!
    -- Wait: for `L16-sym(k + 1)`, we need `(k + 1) d ≤ x(B_k^+) + x(B_k^-)`, i.e., `k d ≤ l + ∑_{r=2}^k (s_r + sRev_r)`!
    -- Check! `s_r, sRev_r ≥ 0` ⇒ `l + (1/2) ∑ (s_r + sRev_r) ≤ l + ∑ (s_r + sRev_r) ≤ x(B_k^+ \ O) + x(B_k^-)`!
    have hdisj_in : lS a_sym + ∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_sym, xS b ≤
        ∑ v ∈ D.kInBall k (emb a_sym), x v := by
      have hdisj_s : ∀ r1 ∈ insert 1 (Finset.Icc 2 k), ∀ r2 ∈ insert 1 (Finset.Icc 2 k),
          r1 ≠ r2 → Disjoint (DS.distInShell r1 a_sym) (DS.distInShell r2 a_sym) := fun r1 hr1 r2 hr2 hne =>
        Finset.disjoint_left.mpr fun b hb1 hb2 => by
          have hw1 := (DS.distStratum_eq_true_iff r1 b a_sym).mp (Finset.mem_filter.mp hb1).2 |>.1
          have hw2 := (DS.distStratum_eq_true_iff r2 b a_sym).mp (Finset.mem_filter.mp hb2).2 |>.1
          have b1 : 1 ≤ r1 ∧ r1 ≤ k := by rcases Finset.mem_insert.mp hr1 with rfl | h; omega; have := Finset.mem_Icc.mp h; omega
          have b2 : 1 ≤ r2 ∧ r2 ≤ k := by rcases Finset.mem_insert.mp hr2 with rfl | h; omega; have := Finset.mem_Icc.mp h; omega
          rcases lt_or_gt_of_ne hne with h | h
          · exact hDS_nsf r1 r2 b1.1 h b2.2 b a_sym hw1 hw2
          · exact hDS_nsf r2 r1 b2.1 h b1.2 b a_sym hw2 hw1
      have hsh1 : DS.distInShell 1 a_sym = DS.inNbrs a_sym := by
        ext b; simp [OrientedDigraph.distInShell, OrientedDigraph.distStratum_one_eq_adj, OrientedDigraph.inNbrs]
      have hsub : (insert 1 (Finset.Icc 2 k)).biUnion (fun r => DS.distInShell r a_sym) ⊆ DS.kInBall k a_sym := by
        intro b hb; obtain ⟨r, hr, hbr⟩ := Finset.mem_biUnion.mp hb
        have rk : 1 ≤ r ∧ r ≤ k := by rcases Finset.mem_insert.mp hr with rfl | h; omega; have := Finset.mem_Icc.mp h; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (DS.cumBall_eq_true_iff k b a_sym).mpr
          ⟨r, rk.1, rk.2, (DS.distStratum_eq_true_iff r b a_sym).mp (Finset.mem_filter.mp hbr).2 |>.1⟩⟩
      have hbi : ∑ b ∈ (insert 1 (Finset.Icc 2 k)).biUnion (fun r => DS.distInShell r a_sym), xS b =
          lS a_sym + ∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_sym, xS b := by
        rw [Finset.sum_biUnion hdisj_s, Finset.sum_insert (by simp), hsh1]
      calc _ ≤ ∑ b ∈ DS.kInBall k a_sym, xS b := hbi.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (hxS_pos _))
        _ = ∑ v ∈ (DS.kInBall k a_sym).image emb, x v := (Finset.sum_image fun _ _ _ _ h => eS.injective (Subtype.ext h)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff k b a_sym).mp (Finset.mem_filter.mp hb).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_eq_true_iff k (emb b) (emb a_sym)).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D emb t b a_sym hw⟩⟩)
              fun _ _ _ => hx_nn _
    have hdisj_out : dS a_sym + ∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distOutShell r a_sym, xS b ≤
        ∑ v ∈ D.kOutBall k (emb a_sym), x v := by
      have hdisj_s : ∀ r1 ∈ insert 1 (Finset.Icc 2 k), ∀ r2 ∈ insert 1 (Finset.Icc 2 k),
          r1 ≠ r2 → Disjoint (DS.distOutShell r1 a_sym) (DS.distOutShell r2 a_sym) := fun r1 hr1 r2 hr2 hne =>
        Finset.disjoint_left.mpr fun b hb1 hb2 => by
          have hw1 := (DS.distStratum_eq_true_iff r1 a_sym b).mp (Finset.mem_filter.mp hb1).2 |>.1
          have hw2 := (DS.distStratum_eq_true_iff r2 a_sym b).mp (Finset.mem_filter.mp hb2).2 |>.1
          have b1 : 1 ≤ r1 ∧ r1 ≤ k := by rcases Finset.mem_insert.mp hr1 with rfl | h; omega; have := Finset.mem_Icc.mp h; omega
          have b2 : 1 ≤ r2 ∧ r2 ≤ k := by rcases Finset.mem_insert.mp hr2 with rfl | h; omega; have := Finset.mem_Icc.mp h; omega
          rcases lt_or_gt_of_ne hne with h | h
          · exact hDS_nsf r1 r2 b1.1 h b2.2 a_sym b hw1 hw2
          · exact hDS_nsf r2 r1 b2.1 h b1.2 a_sym b hw2 hw1
      have hsh1 : DS.distOutShell 1 a_sym = DS.outNbrs a_sym := by
        ext b; simp [OrientedDigraph.distOutShell, OrientedDigraph.distStratum_one_eq_adj, OrientedDigraph.outNbrs]
      have hsub : (insert 1 (Finset.Icc 2 k)).biUnion (fun r => DS.distOutShell r a_sym) ⊆ DS.kOutBall k a_sym := by
        intro b hb; obtain ⟨r, hr, hbr⟩ := Finset.mem_biUnion.mp hb
        have rk : 1 ≤ r ∧ r ≤ k := by rcases Finset.mem_insert.mp hr with rfl | h; omega; have := Finset.mem_Icc.mp h; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (DS.cumBall_eq_true_iff k a_sym b).mpr
          ⟨r, rk.1, rk.2, (DS.distStratum_eq_true_iff r a_sym b).mp (Finset.mem_filter.mp hbr).2 |>.1⟩⟩
      have hbi : ∑ b ∈ (insert 1 (Finset.Icc 2 k)).biUnion (fun r => DS.distOutShell r a_sym), xS b =
          dS a_sym + ∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distOutShell r a_sym, xS b := by
        rw [Finset.sum_biUnion hdisj_s, Finset.sum_insert (by simp), hsh1]
      calc _ ≤ ∑ b ∈ DS.kOutBall k a_sym, xS b := hbi.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (hxS_pos _))
        _ = ∑ v ∈ (DS.kOutBall k a_sym).image emb, x v := (Finset.sum_image fun _ _ _ _ h => eS.injective (Subtype.ext h)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨t, h1, h2, hw⟩ := (DS.cumBall_eq_true_iff k a_sym b).mp (Finset.mem_filter.mp hb).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_eq_true_iff k (emb a_sym) (emb b)).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D emb t a_sym b hw⟩⟩)
              fun _ _ _ => hx_nn _
    have hnn1 : 0 ≤ ∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distOutShell r a_sym, xS b :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_lt (hxS_pos _)
    have hnn2 : 0 ≤ ∑ r ∈ Finset.Icc 2 k, ∑ b ∈ DS.distInShell r a_sym, xS b :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_lt (hxS_pos _)
    refine ⟨emb a_sym, ?_⟩
    rw [← hdS_eq a_sym]; linarith

/-- **`Shot #4 Thm 3B` (3-Line `C_DD` Closure of Weighted `GM-PB(2)`):**
    On every `D ∈ C_DD`, for every `p ∈ Δ_n`, there exists `i` with
    `d_i(p)^2 ≤ l_i(p) * ((H_2 - A)^T p)_i`! -/
theorem cdd_weighted_gmpb2 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hcdd : IsDoubleDomClass D) (p : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (_hp_sum : ∑ i, p i = 1) :
    ∃ i : Fin n, (∑ j ∈ D.outNbrs i, p j) ^ 2 ≤
      (∑ j ∈ D.inNbrs i, p j) * (((kBallMat 2 D - D.adjMat).transpose.mulVec p) i) := by
  obtain ⟨q, hq_nn, hq_sum, hq_U, hdomT, _, _⟩ := cdd_fisher_strip_master_theorem hn D hcdd
  -- Pick `i ∈ supp(q)` with `d_i(p) ≤ l_i(p)` (since `qᵀ U p ≤ 0`)!
  have hsum_le : ∑ i : Fin n, q i * ((∑ j ∈ D.outNbrs i, p j) - (∑ j ∈ D.inNbrs i, p j)) ≤ 0 := by
    have h1 : ∑ i, q i * ((∑ j ∈ D.outNbrs i, p j) - (∑ j ∈ D.inNbrs i, p j)) =
        ∑ j, ((D.adjMat.transpose - D.adjMat).mulVec q) j * p j := by
      simp_rw [← D.adjMat_mulVec_eq_sum_outNbrs p, ← D.adjMat_transpose_mulVec_eq_sum_inNbrs p,
        mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => q i * (D.adjMat i j * p j)),
        Finset.sum_comm (f := fun i j => q i * (D.adjMat j i * p j)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
        sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun i _ => by ring) (Finset.sum_congr rfl fun i _ => by ring)
    rw [h1]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hq_U j) (hp_nn j)
  have hex_i : ∃ i : Fin n, 0 < q i ∧ ∑ j ∈ D.outNbrs i, p j ≤ ∑ j ∈ D.inNbrs i, p j := by
    by_contra hno; push Not at hno
    have hex0 : ∃ i0, 0 < q i0 := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hq_nn i)]
    obtain ⟨i0, hi0⟩ := hex0
    have hpos : 0 < ∑ i, q i * ((∑ j ∈ D.outNbrs i, p j) - (∑ j ∈ D.inNbrs i, p j)) :=
      Finset.sum_pos' (fun i _ => by
        by_cases hqi : q i = 0
        · simp [hqi]
        · exact mul_nonneg (hq_nn i) (by linarith [hno i (lt_of_le_of_ne (hq_nn i) (Ne.symm hqi))]))
        ⟨i0, Finset.mem_univ i0, mul_pos hi0 (by linarith [hno i0 hi0])⟩
    linarith
  obtain ⟨i, hqi_pos, hdi_le_li⟩ := hex_i
  -- Since `q_i > 0` and `A_domᵀ q = 0`, row `i` of `A_dom` is `0`, so `((H_2 - A)ᵀ p)_i ≥ d_i(p)`!
  have hdom_row0 : ∀ j : Fin n, domAdjMat D i j = 0 := fun j => by
    have hnn : ∀ a : Fin n, 0 ≤ domAdjMat D a j * q a := fun a =>
      mul_nonneg (by unfold domAdjMat; simp only [Matrix.of_apply]; split_ifs <;> norm_num) (hq_nn a)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hnn a).mp
      (by simpa [Matrix.mulVec, dotProduct] using hdomT j) i (Finset.mem_univ i)
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hqi_pos)
  have hH2_ge_d : ∑ j ∈ D.outNbrs i, p j ≤ ((kBallMat 2 D - D.adjMat).transpose.mulVec p) i := by
    have hpb := (pb2_adom_decomposition_and_adomFree_closure D).1
    rw [← D.adjMat_mulVec_eq_sum_outNbrs p i]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hp_nn j)
    have h := congrFun (congrFun hpb i) j
    simp only [sull1Mat, Matrix.sub_apply, Matrix.transpose_apply, hdom_row0 j, zero_sub] at h
    have hN_nn : 0 ≤ strictN2Mat D j i := by unfold strictN2Mat; simp only [Matrix.of_apply]; split_ifs <;> norm_num
    rw [Matrix.sub_apply]; linarith
  refine ⟨i, ?_⟩
  have hd_nn : 0 ≤ ∑ j ∈ D.outNbrs i, p j := Finset.sum_nonneg fun _ _ => hp_nn _
  nlinarith

/-! ### Part 4 — Sharpened Prefix-Tail Theorem `N+` & High-Girth Weighted `L02(q)` (`Thm 5`) -/

/-- Helper: concave-endpoint inequality for `N+`:
    for `c ≥ 1`, `M ≥ c + 1`, `a ≥ 1`, `b ≥ c`, `a + b ≥ M`,
    we have `c ^ c * (M - c) ≤ a * b ^ c`. -/
private lemma concave_endpoint_floor {c : ℕ} (hc : 1 ≤ c) {M a b : ℝ}
    (hM : (c : ℝ) + 1 ≤ M) (ha : 1 ≤ a) (hb : (c : ℝ) ≤ b) (hab : M ≤ a + b) :
    (c : ℝ) ^ c * (M - (c : ℝ)) ≤ a * b ^ c := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hright : (c : ℝ) ^ c * (M - (c : ℝ)) ≤ (M - 1) ^ c := by
    set x : ℝ := M - (c : ℝ)
    have hx : 1 ≤ x := by linarith
    have hbern : 1 + (c : ℝ) * ((x - 1) / (c : ℝ)) ≤ (1 + (x - 1) / (c : ℝ)) ^ c :=
      one_add_mul_le_pow (by have : 0 ≤ (x - 1) / (c : ℝ) := div_nonneg (by linarith) hc_pos.le; linarith) c
    have hsimp : 1 + (c : ℝ) * ((x - 1) / (c : ℝ)) = x := by
      field_simp [ne_of_gt hc_pos]; ring
    rw [hsimp] at hbern
    have hmul := mul_le_mul_of_nonneg_left hbern (pow_nonneg (le_of_lt hc_pos) c)
    rw [← mul_pow] at hmul
    have hbase : (c : ℝ) * (1 + (x - 1) / (c : ℝ)) = M - 1 := by
      field_simp [ne_of_gt hc_pos]; ring
    rwa [hbase] at hmul
  by_cases hbig : M - 1 ≤ b
  · calc (c : ℝ) ^ c * (M - (c : ℝ)) ≤ (M - 1) ^ c := hright
      _ = 1 * (M - 1) ^ c := (one_mul _).symm
      _ ≤ a * b ^ c := mul_le_mul ha (pow_le_pow_left₀ (by linarith) hbig c)
            (pow_nonneg (by linarith) c) (by linarith)
  · push Not at hbig
    have ha_ge : M - b ≤ a := by linarith
    have hcb : (c : ℝ) ≤ M - 1 := by linarith
    by_cases hlen : M - 1 = (c : ℝ)
    · have hbc : b = (c : ℝ) := by linarith
      subst hbc
      calc (c : ℝ) ^ c * (M - (c : ℝ)) = (M - (c : ℝ)) * (c : ℝ) ^ c := mul_comm _ _
        _ ≤ a * (c : ℝ) ^ c := mul_le_mul_of_nonneg_right ha_ge (pow_nonneg (le_of_lt hc_pos) c)
    · have hlt_ep : (c : ℝ) < M - 1 := lt_of_le_of_ne hcb (Ne.symm hlen)
      set lam : ℝ := (b - (c : ℝ)) / (M - 1 - (c : ℝ))
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
      have hlam1 : 0 ≤ 1 - lam := by
        dsimp only [lam]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hb_comb : (1 - lam) * (c : ℝ) + lam * (M - 1) = b := by
        dsimp only [lam]; have hne : M - 1 - (c : ℝ) ≠ 0 := by linarith
        field_simp [hne]; ring
      have hMb_comb : (1 - lam) * (M - (c : ℝ)) + lam * 1 = M - b := by
        linarith [hb_comb]
      have hlog1 : (1 - lam) * Real.log (M - (c : ℝ)) + lam * Real.log 1 ≤ Real.log (M - b) := by
        rw [← hMb_comb]
        exact strictConcaveOn_log_Ioi.concaveOn.2 (by simp; linarith) (by simp) hlam1 hlam0 (by ring)
      have hlog2 : (1 - lam) * Real.log (c : ℝ) + lam * Real.log (M - 1) ≤ Real.log b := by
        rw [← hb_comb]
        exact strictConcaveOn_log_Ioi.concaveOn.2 (by simp [hc_pos]) (by simp; linarith) hlam1 hlam0 (by ring)
      have hf_left_pos : 0 < (c : ℝ) ^ c * (M - (c : ℝ)) := mul_pos (pow_pos hc_pos c) (by linarith)
      have hlog_left : Real.log ((c : ℝ) ^ c * (M - (c : ℝ))) =
          Real.log (M - (c : ℝ)) + (c : ℝ) * Real.log (c : ℝ) := by
        rw [Real.log_mul (ne_of_gt (pow_pos hc_pos c)) (by linarith), Real.log_pow]; ring
      have hlog_right : Real.log ((M - 1) ^ c) = Real.log 1 + (c : ℝ) * Real.log (M - 1) := by
        rw [Real.log_one, zero_add, Real.log_pow]
      have hlog_cmp : Real.log ((c : ℝ) ^ c * (M - (c : ℝ))) ≤ Real.log ((M - 1) ^ c) :=
        Real.log_le_log hf_left_pos hright
      have hlog_b : Real.log ((c : ℝ) ^ c * (M - (c : ℝ))) ≤ Real.log ((M - b) * b ^ c) := by
        rw [Real.log_mul (by linarith) (ne_of_gt (pow_pos (by linarith) c)), Real.log_pow]
        have hcomb : (1 - lam) * Real.log ((c : ℝ) ^ c * (M - (c : ℝ))) +
            lam * Real.log ((M - 1) ^ c) ≤ Real.log (M - b) + (c : ℝ) * Real.log b := by
          rw [hlog_left, hlog_right]
          nlinarith [hlog1, hlog2, hc_pos]
        nlinarith [hlog_cmp, hlam0, hcomb]
      have hres : (c : ℝ) ^ c * (M - (c : ℝ)) ≤ (M - b) * b ^ c :=
        (Real.log_le_log_iff hf_left_pos (mul_pos (by linarith) (pow_pos (by linarith) c))).mp hlog_b
      exact hres.trans (mul_le_mul_of_nonneg_right ha_ge (pow_nonneg (by linarith) c))

/-- Strengthened version of `sharpened_prefix_tail_Nplus` also exporting `Lmin ≤ k`. -/
private lemma sharpened_prefix_tail_Nplus_aux {n q Lmin : ℕ} (hn : 0 < n) (hq : 3 ≤ q)
    (hLmin : q + 1 ≤ Lmin)
    (D : OrientedDigraph n) (hfreeL : ¬D.hasDirectedCycleLe (Lmin - 1))
    (hnosink : ∀ v : Fin n, 1 ≤ (D.outNbrs v).card)
    (p : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (σ : Fin n ≃ Fin n)
    (hmono : ∀ i j : Fin n, i.val ≤ j.val → p (σ j) ≤ p (σ i)) :
    ∃ (k : ℕ) (hk_ge : Lmin ≤ k) (hk_le : k ≤ n) (y : Fin n),
      let pk := p (σ ⟨k - 1, by omega⟩)
      let pk1 := p (σ ⟨k - 2, by omega⟩)
      let T := ∑ j ∈ Finset.univ.filter (fun j : Fin n => k - 1 ≤ j.val), p (σ j)
      let Mpre := 1 - T - p y
      let dy := ∑ j ∈ D.outNbrs y, p j
      let ly := ∑ j ∈ D.inNbrs y, p j
      let gy := ∑ j ∈ D.gapNbrs y, p j
      dy ≤ T ∧ dy ≤ (D.outNbrs y).card * pk ∧
      pk1 ≤ ly ∧ ((q : ℝ) - 2) * pk1 ≤ gy ∧
      Mpre ≤ ly + gy ∧ ((k : ℝ) - 2) * pk1 ≤ Mpre ∧
      ((q : ℝ) - 2) ^ (q - 2) * (Mpre - ((q : ℝ) - 2) * pk1) * pk1 ^ (q - 2) ≤ ly * gy ^ (q - 2) ∧
      ((q : ℝ) - 2) ^ (q - 2) * ((k : ℝ) - q) * pk1 ^ (q - 1) ≤ ly * gy ^ (q - 2) := by
  classical
  have hfree : ¬D.hasDirectedCycleLe q := D.not_hasDirectedCycleLe_of_le (by omega) hfreeL
  let HasTerm (m : ℕ) : Prop :=
    ∃ S : Finset (Fin n), S.Nonempty ∧
      (∀ u ∈ S, (σ.symm u).val < m) ∧
      (∀ u ∈ S, ∃ v ∈ S, D.adj u v = true) ∧
      (∀ u ∈ S, ∀ v : Fin n, (σ.symm v).val < m → D.adj u v = true → v ∈ S)
  have hex_term : ∃ m : ℕ, m ≤ n ∧ HasTerm m := by
    refine ⟨n, le_rfl, Finset.univ, ⟨⟨0, hn⟩, Finset.mem_univ _⟩,
      fun u _ => (σ.symm u).isLt,
      fun u _ => by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (hnosink u)
        exact ⟨v, Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩,
      fun _ _ _ _ _ => Finset.mem_univ _⟩
  let k : ℕ := Nat.find hex_term
  obtain ⟨hk_le, hk_has⟩ := Nat.find_spec hex_term
  have hno_prev : ¬HasTerm (k - 1) := fun h => by
    have hk_pos : 0 < k := by
      obtain ⟨S0, ⟨u0, hu0⟩, hpre, _, _⟩ := hk_has
      have := hpre u0 hu0; omega
    exact Nat.find_min hex_term (by omega : k - 1 < k) ⟨by omega, h⟩
  let Pm : Finset (Fin n) := Finset.univ.filter fun u => (σ.symm u).val < k
  let Cand := Finset.univ.filter fun S : Finset (Fin n) =>
    S.Nonempty ∧ S ⊆ Pm ∧
    (∀ u ∈ S, ∃ v ∈ S, D.adj u v = true) ∧
    (∀ u ∈ S, ∀ v ∈ Pm, D.adj u v = true → v ∈ S)
  have hCand_ne : Cand.Nonempty := by
    obtain ⟨S0, hne0, hpre0, hns0, hcl0⟩ := hk_has
    exact ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0,
      fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre0 u hu⟩,
      hns0, fun u hu v hv huv => hcl0 u hu v (Finset.mem_filter.mp hv).2 huv⟩⟩
  obtain ⟨S, hSC, hSmin⟩ := Finset.exists_min_image Cand (fun S => S.card) hCand_ne
  obtain ⟨hSne, hSsub, hSns, hScl⟩ := (Finset.mem_filter.mp hSC).2
  -- Claim 1: `S` is strongly connected inside `S`!
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let emb : Fin S.card → Fin n := fun a => (eS a).val
  let DS := inducedDigraph D emb
  have hDS_ns : ∀ a : Fin S.card, 1 ≤ (DS.outNbrs a).card := fun a => by
    obtain ⟨v, hvS, huv⟩ := hSns (emb a) (eS a).property
    exact Finset.card_pos.mpr ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change D.adj (emb a) (emb (eS.symm ⟨v, hvS⟩)) = true
      simpa [emb] using huv⟩⟩
  have hDS_sc : ∀ a b : Fin S.card, ∃ t : ℕ, 1 ≤ t ∧ DS.hasWalk t a b := fun a b => by
    let RS : Finset (Fin S.card) := Finset.univ.filter fun c => ∃ t : ℕ, 1 ≤ t ∧ DS.hasWalk t a c
    have hRS_ne : RS.Nonempty := by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (hDS_ns a)
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, le_rfl, ⟨c, (Finset.mem_filter.mp hc).2, rfl⟩⟩⟩
    let RSimg := RS.image emb
    have hRS_sub : RSimg ⊆ S := fun u hu => by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu; exact (eS c).property
    have hRS_cl : ∀ u ∈ RSimg, ∀ v ∈ Pm, D.adj u v = true → v ∈ RSimg := fun u hu v hv huv => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      have hvS := hScl (emb c) (eS c).property v hv huv
      obtain ⟨t, _, hwt⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_image.mpr ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, t + 1, by omega, DS.hasWalk_trans hwt
          ⟨eS.symm ⟨v, hvS⟩, by change D.adj (emb c) (emb _) = true; simpa [emb] using huv, rfl⟩⟩,
        by simp [emb]⟩
    have hRS_ns : ∀ u ∈ RSimg, ∃ v ∈ RSimg, D.adj u v = true := fun u hu => by
      obtain ⟨v, hvS, huv⟩ := hSns u (hRS_sub hu)
      exact ⟨v, hRS_cl u hu v (hSsub hvS) huv, huv⟩
    have hRS_eq : RSimg = S := Finset.eq_of_subset_of_card_le hRS_sub
      (hSmin RSimg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRS_ne.image emb,
        hRS_sub.trans hSsub, hRS_ns, hRS_cl⟩))
    have hbRS : emb b ∈ RSimg := hRS_eq ▸ (eS b).property
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp hbRS
    have : c = b := eS.injective (Subtype.ext hcb)
    subst this; exact (Finset.mem_filter.mp hc).2
  -- Claim 2: `Lmin ≤ S.card ≤ Pm.card = k`!
  have hPm_card : Pm.card = k := by
    refine (Finset.card_bij (fun u _ => (σ.symm u).val)
      (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun u1 _ u2 _ heq => σ.symm.injective (Fin.ext heq))
      (fun i hi => by
        have hik : i < k := Finset.mem_range.mp hi
        exact ⟨σ ⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hik]⟩, by simp⟩)).trans
      (Finset.card_range k)
  have hLmin_le_S : Lmin ≤ S.card := by
    have hex_c : ∃ L : ℕ, 1 ≤ L ∧ ∃ a : Fin S.card, DS.hasWalk L a a := by
      have hDS_ex : ∀ a ∈ (Finset.univ : Finset (Fin S.card)), ∃ b ∈ Finset.univ, DS.adj a b = true :=
        fun a _ => by
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (hDS_ns a)
          exact ⟨b, Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩
      obtain ⟨L, hL1, _, a, ha⟩ := exists_cycle_of_min_outdeg_pos DS Finset.univ
        ⟨eS.symm ⟨hSne.choose, hSne.choose_spec⟩, Finset.mem_univ _⟩ hDS_ex
      exact ⟨L, hL1, a, ha⟩
    let L : ℕ := Nat.find hex_c
    obtain ⟨hL1, a0, hLcyc⟩ := Nat.find_spec hex_c
    have hL_ge : Lmin ≤ L := by
      by_contra hlt; push Not at hlt
      exact hfreeL ⟨L, hL1, by omega, emb a0, inducedDigraph_hasWalk D emb L a0 a0 hLcyc⟩
    obtain ⟨f, hf0, hfL, hfa⟩ := walk_to_path DS L a0 a0 hLcyc
    have hinj : Function.Injective (fun i : Fin L => f ⟨i.val, by omega⟩) := fun i j heq => by
      by_contra hne
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hw := path_sub_walk DS f hfa i.val j.val (by omega) (by have := j.isLt; omega)
        change f ⟨i.val, _⟩ = f ⟨j.val, _⟩ at heq
        rw [show f ⟨j.val, _⟩ = f ⟨i.val, _⟩ from heq.symm] at hw
        exact Nat.find_min hex_c (by have := j.isLt; omega : j.val - i.val < L) ⟨by omega, _, hw⟩
      · have hw := path_sub_walk DS f hfa j.val i.val (by omega) (by have := i.isLt; omega)
        change f ⟨i.val, _⟩ = f ⟨j.val, _⟩ at heq
        rw [show f ⟨i.val, _⟩ = f ⟨j.val, _⟩ from heq] at hw
        exact Nat.find_min hex_c (by have := i.isLt; omega : i.val - j.val < L) ⟨by omega, _, hw⟩
    have hle := Finset.card_le_univ (Finset.univ.image fun i : Fin L => f ⟨i.val, by omega⟩)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
    simp only [Fintype.card_fin] at hle
    omega
  have hk_ge : Lmin ≤ k := hLmin_le_S.trans ((Finset.card_le_card hSsub).trans_eq hPm_card)
  -- Claim 3: `wk = σ(k - 1) ∈ S`!
  let wk : Fin n := σ ⟨k - 1, by omega⟩
  have hwk_mem : wk ∈ S := by
    by_contra hnot
    apply hno_prev
    refine ⟨S, hSne, fun u hu => ?_, hSns, fun u hu v hv huv =>
      hScl u hu v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) huv⟩
    have hlt := (Finset.mem_filter.mp (hSsub hu)).2
    have hne : (σ.symm u).val ≠ k - 1 := fun heq =>
      hnot (by
        have huwk : u = wk := by
          dsimp only [wk]; rw [← σ.apply_symm_apply u]; congr 1; exact Fin.ext heq
        exact huwk ▸ hu)
    omega
  -- Claim 4: `S' = S.erase wk` has a sink `y` (else `S'` witnesses `HasTerm (k - 1)`)!
  let S' := S.erase wk
  have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hwk_mem]; omega)
  have hex_y : ∃ y ∈ S', ∀ v ∈ S', D.adj y v = false := by
    by_contra hall; push Not at hall
    apply hno_prev
    refine ⟨S', hS'_ne, fun u hu => ?_, fun u hu => ?_, fun u hu v hv huv => ?_⟩
    · have hne : u ≠ wk := (Finset.mem_erase.mp hu).1
      have hlt := (Finset.mem_filter.mp (hSsub (Finset.mem_of_mem_erase hu))).2
      have hne' : (σ.symm u).val ≠ k - 1 := fun heq =>
        hne (by
          dsimp only [wk]
          have h1 : σ (σ.symm u) = σ ⟨k - 1, by omega⟩ := congrArg σ (Fin.ext heq)
          simpa using h1)
      omega
    · obtain ⟨v, hv, hne⟩ := hall u hu
      exact ⟨v, hv, Bool.eq_true_of_not_eq_false hne⟩
    · have hvS := hScl u (Finset.mem_of_mem_erase hu) v
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) huv
      have hvw : v ≠ wk := fun heq => by
        subst heq; simp [wk] at hv
      exact Finset.mem_erase.mpr ⟨hvw, hvS⟩
  obtain ⟨y, hyS', hy_sink⟩ := hex_y
  have hyS : y ∈ S := Finset.mem_of_mem_erase hyS'
  have hy_ne_wk : y ≠ wk := (Finset.mem_erase.mp hyS').1
  -- Claim 5: `y → wk`, and no out-neighbor of `y` lies in `P_{k-1}`!
  have hy_out_tail : ∀ v ∈ D.outNbrs y, k - 1 ≤ (σ.symm v).val := fun v hv => by
    by_contra hlt; push Not at hlt
    have hvS := hScl y hyS v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) (Finset.mem_filter.mp hv).2
    have hvw : v ≠ wk := fun heq => by subst heq; simp [wk] at hlt
    have h := hy_sink v (Finset.mem_erase.mpr ⟨hvw, hvS⟩)
    rw [(Finset.mem_filter.mp hv).2] at h; cases h
  have hy_wk : D.adj y wk = true := by
    obtain ⟨v, hvS, hyv⟩ := hSns y hyS
    by_cases hvw : v = wk
    · exact hvw ▸ hyv
    · have h := hy_sink v (Finset.mem_erase.mpr ⟨hvw, hvS⟩); rw [hyv] at h; cases h
  -- Exact bounds on `dy`, `T`, `Mpre`, `ly`, `gy`!
  let pk := p (σ ⟨k - 1, by omega⟩)
  let pk1 := p (σ ⟨k - 2, by omega⟩)
  let TailIdx : Finset (Fin n) := Finset.univ.filter fun j : Fin n => k - 1 ≤ j.val
  let T := ∑ j ∈ TailIdx, p (σ j)
  let Mpre := 1 - T - p y
  let dy := ∑ j ∈ D.outNbrs y, p j
  let ly := ∑ j ∈ D.inNbrs y, p j
  let gy := ∑ j ∈ D.gapNbrs y, p j
  have hdy_T : dy ≤ T := by
    have hT_eq : T = ∑ v ∈ Finset.univ.filter (fun v : Fin n => k - 1 ≤ (σ.symm v).val), p v :=
      Finset.sum_bij (fun j _ => σ j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq => σ.injective heq)
        (fun v hv => ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, by simp⟩)
        (fun _ _ => rfl)
    rw [hT_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_out_tail v hv⟩)
      fun _ _ _ => le_of_lt (hp_pos _)
  have hdy_deg : dy ≤ ((D.outNbrs y).card : ℝ) * pk := by
    calc dy = ∑ v ∈ D.outNbrs y, p v := rfl
      _ ≤ ∑ _v ∈ D.outNbrs y, pk := Finset.sum_le_sum fun v hv => by
            have := hmono ⟨k - 1, by omega⟩ (σ.symm v) (hy_out_tail v hv)
            simpa [pk] using this
      _ = ((D.outNbrs y).card : ℝ) * pk := by simp [Finset.sum_const]
  -- Shortest walk from `wk` to `y` in `DS` has length `r ≥ Lmin - 1 ≥ q`!
  let aWk : Fin S.card := eS.symm ⟨wk, hwk_mem⟩
  let aY : Fin S.card := eS.symm ⟨y, hyS⟩
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ DS.hasWalk r aWk aY := hDS_sc aWk aY
  let r : ℕ := Nat.find hex_r
  obtain ⟨hr1, hwk_to_y⟩ := Nat.find_spec hex_r
  have hr_ge_q : q ≤ r := by
    have hcyc_wk : D.hasWalk (r + 1) y y :=
      ⟨wk, hy_wk, inducedDigraph_hasWalk D emb r aWk aY hwk_to_y |> fun h => by
        simpa [emb, aWk, aY] using h⟩
    by_contra hlt; push Not at hlt
    exact hfreeL ⟨r + 1, by omega, by omega, y, hcyc_wk⟩
  obtain ⟨f, hf0, hfr, hfa⟩ := walk_to_path DS r aWk aY hwk_to_y
  have hsub_wk := path_sub_walk DS f hfa
  -- For `s ∈ {1, ..., q - 1}`, let `v s := emb (f (r - s))`. All are pairwise distinct and in `S' \ {y}`!
  have hv_mem_P : ∀ s : ℕ, 1 ≤ s → s ≤ q - 1 →
      (σ.symm (emb (f ⟨r - s, by omega⟩))).val ≤ k - 2 := fun s hs1 hsq => by
    have hlt : (σ.symm (emb (f ⟨r - s, by omega⟩))).val < k :=
      (Finset.mem_filter.mp (hSsub (eS (f ⟨r - s, by omega⟩)).property)).2
    have hne : emb (f ⟨r - s, by omega⟩) ≠ wk := fun heq => by
      have hfeq : f ⟨r - s, by omega⟩ = aWk := eS.injective (Subtype.ext (by simpa [emb, aWk] using heq))
      have hw := hsub_wk (r - s) r (by omega) le_rfl
      rw [hfeq, hfr] at hw
      have hlt_r : r - (r - s) < r := by omega
      exact Nat.find_min hex_r hlt_r ⟨by omega, hw⟩
    have hne' : (σ.symm (emb (f ⟨r - s, by omega⟩))).val ≠ k - 1 := fun heq =>
      hne (by
        dsimp only [wk]
        have h1 : σ (σ.symm (emb (f ⟨r - s, by omega⟩))) = σ ⟨k - 1, by omega⟩ :=
          congrArg σ (Fin.ext heq)
        simpa using h1)
    omega
  have hv_pk1 : ∀ s : ℕ, 1 ≤ s → s ≤ q - 1 → pk1 ≤ p (emb (f ⟨r - s, by omega⟩)) := fun s hs1 hsq => by
    have := hmono (σ.symm (emb (f ⟨r - s, by omega⟩))) ⟨k - 2, by omega⟩ (hv_mem_P s hs1 hsq)
    simpa [pk1] using this
  -- `pk1 ≤ ly` from `s = 1`!
  have hly_ge : pk1 ≤ ly := by
    have h1 : DS.adj (f ⟨r - 1, by omega⟩) aY = true := by
      have := hfa ⟨r - 1, by omega⟩
      rwa [show (⟨(r - 1) + 1, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩ by ext; dsimp; omega, hfr] at this
    have h1D : D.adj (emb (f ⟨r - 1, by omega⟩)) y = true := by
      change D.adj (emb (f ⟨r - 1, by omega⟩)) (emb aY) = true at h1
      simpa [emb, aY] using h1
    exact (hv_pk1 1 le_rfl (by omega)).trans (Finset.single_le_sum (f := p) (fun _ _ => le_of_lt (hp_pos _))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1D⟩))
  -- `(q - 2) * pk1 ≤ gy` from `s ∈ {2, ..., q - 1}`!
  have hgy_ge : ((q : ℝ) - 2) * pk1 ≤ gy := by
    let Gset : Finset (Fin n) := (Finset.Icc 2 (q - 1)).image fun s =>
      if hs : s ≤ r then emb (f ⟨r - s, by omega⟩) else y
    have hinj : Set.InjOn (fun s : ℕ => if hs : s ≤ r then emb (f ⟨r - s, by omega⟩) else y) (Finset.Icc 2 (q - 1)) := by
      intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_Icc.mp hs1; have h2 := Finset.mem_Icc.mp hs2
      have l1 : s1 ≤ r := by omega
      have l2 : s2 ≤ r := by omega
      simp only [l1, l2, ↓reduceDIte] at heq
      have hfeq : f ⟨r - s1, by omega⟩ = f ⟨r - s2, by omega⟩ := eS.injective (Subtype.ext heq)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hw1 := hsub_wk 0 (r - s2) (by omega) (by omega)
        have hw2 := hsub_wk (r - s1) r (by omega) le_rfl
        rw [hf0] at hw1; rw [hfr, hfeq] at hw2
        exact Nat.find_min hex_r (by omega : (r - s2 - 0) + (r - (r - s1)) < r)
          ⟨by omega, DS.hasWalk_trans hw1 hw2⟩
      · have hw1 := hsub_wk 0 (r - s1) (by omega) (by omega)
        have hw2 := hsub_wk (r - s2) r (by omega) le_rfl
        rw [hf0] at hw1; rw [hfr, ← hfeq] at hw2
        exact Nat.find_min hex_r (by omega : (r - s1 - 0) + (r - (r - s2)) < r)
          ⟨by omega, DS.hasWalk_trans hw1 hw2⟩
    have hsubG : Gset ⊆ D.gapNbrs y := fun v hv => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
      have hsI := Finset.mem_Icc.mp hs
      have hsr : s ≤ r := by omega
      simp only [hsr, ↓reduceDIte]
      have hne_y : emb (f ⟨r - s, by omega⟩) ≠ y := fun heq => by
        have hfeq : f ⟨r - s, by omega⟩ = aY := eS.injective (Subtype.ext (by simpa [emb, aY] using heq))
        have hw := hsub_wk 0 (r - s) (by omega) (by omega)
        rw [hf0, hfeq] at hw
        exact Nat.find_min hex_r (by omega : r - s - 0 < r) ⟨by omega, hw⟩
      have hno_out : D.adj y (emb (f ⟨r - s, by omega⟩)) = false := by
        have hlt_p := hv_mem_P s (by omega) (by omega)
        exact Bool.eq_false_iff.mpr fun h => by
          have := hy_out_tail _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); omega
      have hno_in : D.adj (emb (f ⟨r - s, by omega⟩)) y = false := Bool.eq_false_iff.mpr fun h => by
        have hw1 := hsub_wk 0 (r - s) (by omega) (by omega)
        rw [hf0] at hw1
        have hw2 : DS.hasWalk 1 (f ⟨r - s, by omega⟩) aY :=
          ⟨aY, by change D.adj (emb (f ⟨r - s, by omega⟩)) (emb aY) = true; simpa [emb, aY] using h, rfl⟩
        exact Nat.find_min hex_r (by omega : (r - s - 0) + 1 < r)
          ⟨by omega, DS.hasWalk_trans hw1 hw2⟩
      exact (D.isGap_iff_mem_gapNbrs y _).mp ((D.isGap_eq_true_iff y _).mpr ⟨hne_y.symm, hno_out, hno_in⟩)
    calc ((q : ℝ) - 2) * pk1
        = ((Finset.Icc 2 (q - 1)).card : ℝ) * pk1 := by
            rw [Nat.card_Icc, show q - 1 + 1 - 2 = q - 2 by omega, Nat.cast_sub (by omega), Nat.cast_ofNat]
      _ = (Gset.card : ℝ) * pk1 := by rw [Finset.card_image_of_injOn hinj]
      _ = ∑ _v ∈ Gset, pk1 := by simp [Finset.sum_const]
      _ ≤ ∑ v ∈ Gset, p v := Finset.sum_le_sum fun v hv => by
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
            have hsI := Finset.mem_Icc.mp hs
            have hsr : s ≤ r := by omega
            simp only [hsr, ↓reduceDIte]
            exact hv_pk1 s (by omega) (by omega)
      _ ≤ gy := Finset.sum_le_sum_of_subset_of_nonneg hsubG fun _ _ _ => le_of_lt (hp_pos _)
  -- `Mpre ≤ ly + gy` and `(k - 2) * pk1 ≤ Mpre`!
  let PreSet : Finset (Fin n) := (Finset.univ.filter fun v : Fin n => (σ.symm v).val < k - 1).erase y
  have hMpre_eq : Mpre = ∑ v ∈ PreSet, p v := by
    have hT_eq : T = ∑ v ∈ Finset.univ.filter (fun v : Fin n => k - 1 ≤ (σ.symm v).val), p v :=
      Finset.sum_bij (fun j _ => σ j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq => σ.injective heq)
        (fun v hv => ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, by simp⟩)
        (fun _ _ => rfl)
    have hcompl : (Finset.univ.filter fun v : Fin n => k - 1 ≤ (σ.symm v).val)ᶜ =
        Finset.univ.filter fun v : Fin n => (σ.symm v).val < k - 1 := by
      ext v; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have htot := Finset.sum_add_sum_compl (Finset.univ.filter fun v : Fin n => k - 1 ≤ (σ.symm v).val) p
    rw [hcompl, hp_sum, ← hT_eq] at htot
    have hy_in : y ∈ Finset.univ.filter fun v : Fin n => (σ.symm v).val < k - 1 := by
      have hlt := (Finset.mem_filter.mp (hSsub hyS)).2
      have hne' : (σ.symm y).val ≠ k - 1 := fun heq =>
        hy_ne_wk (by dsimp [wk]; rw [← σ.apply_symm_apply y]; congr 1; exact Fin.ext heq)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hsp := Finset.add_sum_erase _ p hy_in
    dsimp only [Mpre, PreSet]; linarith
  have hMpre_le : Mpre ≤ ly + gy := by
    rw [hMpre_eq]
    have hsub : PreSet ⊆ D.inNbrs y ∪ D.gapNbrs y := fun v hv => by
      have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
      have hlt := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      by_cases hvy_adj : D.adj v y = true
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy_adj⟩)
      · have hy_no : D.adj y v = false := Bool.eq_false_iff.mpr fun h => by
          have := hy_out_tail v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); omega
        exact Finset.mem_union_right _ ((D.isGap_iff_mem_gapNbrs y v).mp
          ((D.isGap_eq_true_iff y v).mpr ⟨hvy.symm, hy_no, Bool.eq_false_iff.mpr hvy_adj⟩))
    have hdisj : Disjoint (D.inNbrs y) (D.gapNbrs y) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have ha := (Finset.mem_filter.mp h1).2
      have hg := ((D.isGap_eq_true_iff y v).mp ((D.isGap_iff_mem_gapNbrs y v).mpr h2)).2.2
      rw [ha] at hg; cases hg
    calc ∑ v ∈ PreSet, p v ≤ ∑ v ∈ D.inNbrs y ∪ D.gapNbrs y, p v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (hp_pos _)
      _ = ly + gy := Finset.sum_union hdisj
  have hMpre_ge : ((k : ℝ) - 2) * pk1 ≤ Mpre := by
    rw [hMpre_eq]
    have hcard : PreSet.card = k - 2 := by
      have hy_in : y ∈ Finset.univ.filter fun v : Fin n => (σ.symm v).val < k - 1 := by
        have hlt := (Finset.mem_filter.mp (hSsub hyS)).2
        have hne' : (σ.symm y).val ≠ k - 1 := fun heq =>
          hy_ne_wk (by dsimp [wk]; rw [← σ.apply_symm_apply y]; congr 1; exact Fin.ext heq)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hpc : (Finset.univ.filter fun v : Fin n => (σ.symm v).val < k - 1).card = k - 1 :=
        (Finset.card_bij (fun u _ => (σ.symm u).val)
          (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ heq => σ.symm.injective (Fin.ext heq))
          (fun i hi => by
            have hik : i < k - 1 := Finset.mem_range.mp hi
            exact ⟨σ ⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hik]⟩, by simp⟩)).trans
          (Finset.card_range (k - 1))
      rw [Finset.card_erase_of_mem hy_in, hpc]; omega
    calc ((k : ℝ) - 2) * pk1 = (PreSet.card : ℝ) * pk1 := by rw [hcard, Nat.cast_sub (by omega), Nat.cast_ofNat]
      _ = ∑ _v ∈ PreSet, pk1 := by simp [Finset.sum_const]
      _ ≤ ∑ v ∈ PreSet, p v := Finset.sum_le_sum fun v hv => by
            have hlt := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
            have := hmono (σ.symm v) ⟨k - 2, by omega⟩ (show (σ.symm v).val ≤ k - 2 by omega)
            simpa [pk1] using this
  -- Concave-endpoint floor via `concave_endpoint_floor`!
  have hpk1_pos : 0 < pk1 := hp_pos _
  have hfloor1 : ((q : ℝ) - 2) ^ (q - 2) * (Mpre - ((q : ℝ) - 2) * pk1) * pk1 ^ (q - 2) ≤
      ly * gy ^ (q - 2) := by
    have hce := concave_endpoint_floor (c := q - 2) (by omega)
      (M := Mpre / pk1) (a := ly / pk1) (b := gy / pk1)
      (by
        rw [le_div_iff₀ hpk1_pos]
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        have : (q : ℝ) - 1 ≤ (k : ℝ) - 2 := by
          have : q + 1 ≤ k := by omega
          have : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        nlinarith [hMpre_ge, hpk1_pos])
      (by rw [le_div_iff₀ hpk1_pos]; linarith)
      (by rw [le_div_iff₀ hpk1_pos, Nat.cast_sub (by omega), Nat.cast_ofNat]; linarith)
      (by rw [← add_div, div_le_div_iff_of_pos_right hpk1_pos]; linarith)
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hce
    have hmul := mul_le_mul_of_nonneg_right hce (pow_nonneg (le_of_lt hpk1_pos) (q - 1))
    have hL : ((q : ℝ) - 2) ^ (q - 2) * (Mpre / pk1 - ((q : ℝ) - 2)) * pk1 ^ (q - 1) =
        ((q : ℝ) - 2) ^ (q - 2) * (Mpre - ((q : ℝ) - 2) * pk1) * pk1 ^ (q - 2) := by
      have hne := ne_of_gt hpk1_pos
      have hpow : pk1 ^ (q - 1) = pk1 * pk1 ^ (q - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]; field_simp [hne]
    have hR : ly / pk1 * (gy / pk1) ^ (q - 2) * pk1 ^ (q - 1) = ly * gy ^ (q - 2) := by
      have hne := ne_of_gt hpk1_pos
      have hpow : pk1 ^ (q - 1) = pk1 * pk1 ^ (q - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow, div_pow]; field_simp [hne]
    rwa [hL, hR] at hmul
  have hfloor2 : ((q : ℝ) - 2) ^ (q - 2) * ((k : ℝ) - q) * pk1 ^ (q - 1) ≤ ly * gy ^ (q - 2) := by
    refine le_trans ?_ hfloor1
    have hsub_le : ((k : ℝ) - q) * pk1 ≤ Mpre - ((q : ℝ) - 2) * pk1 := by linarith [hMpre_ge]
    have hpow : pk1 ^ (q - 1) = pk1 * pk1 ^ (q - 2) := by rw [← pow_succ']; congr 1; omega
    rw [hpow]
    have hnn1 : 0 ≤ ((q : ℝ) - 2) ^ (q - 2) :=
      pow_nonneg (by linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]) _
    have hnn2 : 0 ≤ pk1 ^ (q - 2) := pow_nonneg (le_of_lt hpk1_pos) _
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub_le hnn2) hnn1]
  exact ⟨k, hk_ge, hk_le, y, hdy_T, hdy_deg, hly_ge, hgy_ge, hMpre_le, hMpre_ge, hfloor1, hfloor2⟩

/-- **`Shot #4 Thm 5` (Sharpened Prefix-Tail Theorem `N+`):**
    For `q ≥ 3`, any `QFree(q)` digraph `D` with no sink, any positive probability distribution
    `p ∈ Δ_n^\circ` ordered `p(σ 0) ≥ p(σ 1) ≥ ... ≥ p(σ (n-1)) > 0`, letting `k` be the minimal
    prefix containing a nontrivial terminal SCC `S` and `y` a sink of `D[S \ {σ(k-1)}]`:
    1. `d_y ≤ min(T, d⁺(y) * p(σ(k-1)))`, `l_y ≥ p(σ(k-2))`, `g_y ≥ (q-2) * p(σ(k-2))`,
       `l_y + g_y ≥ M_pre ≥ (k - 2) * p(σ(k-2))`;
    2. **Sharp Concave-Endpoint Floor:**
       `(q - 2)^(q - 2) * (M_pre - (q - 2) * p_{k-1}) * p_{k-1}^(q - 2) ≤ l_y * g_y^(q - 2)`
       and `(q - 2)^(q - 2) * (k - q) * p_{k-1}^(q - 1) ≤ l_y * g_y^(q - 2)`! -/
theorem sharpened_prefix_tail_Nplus {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hnosink : ∀ v : Fin n, 1 ≤ (D.outNbrs v).card)
    (p : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (σ : Fin n ≃ Fin n)
    (hmono : ∀ i j : Fin n, i.val ≤ j.val → p (σ j) ≤ p (σ i)) :
    ∃ (k : ℕ) (hk_gt : q < k) (hk_le : k ≤ n) (y : Fin n),
      let pk := p (σ ⟨k - 1, by omega⟩)
      let pk1 := p (σ ⟨k - 2, by omega⟩)
      let T := ∑ j ∈ Finset.univ.filter (fun j : Fin n => k - 1 ≤ j.val), p (σ j)
      let Mpre := 1 - T - p y
      let dy := ∑ j ∈ D.outNbrs y, p j
      let ly := ∑ j ∈ D.inNbrs y, p j
      let gy := ∑ j ∈ D.gapNbrs y, p j
      dy ≤ T ∧ dy ≤ (D.outNbrs y).card * pk ∧
      pk1 ≤ ly ∧ ((q : ℝ) - 2) * pk1 ≤ gy ∧
      Mpre ≤ ly + gy ∧ ((k : ℝ) - 2) * pk1 ≤ Mpre ∧
      ((q : ℝ) - 2) ^ (q - 2) * (Mpre - ((q : ℝ) - 2) * pk1) * pk1 ^ (q - 2) ≤ ly * gy ^ (q - 2) ∧
      ((q : ℝ) - 2) ^ (q - 2) * ((k : ℝ) - q) * pk1 ^ (q - 1) ≤ ly * gy ^ (q - 2) := by
  obtain ⟨k, hk_ge, hk_le, y, hrest⟩ :=
    sharpened_prefix_tail_Nplus_aux hn hq le_rfl D (by simpa using hfree) hnosink p hp_pos hp_sum σ hmono
  exact ⟨k, by omega, hk_le, y, hrest⟩

/-- **`Shot #4 Thm 5` Corollary (High-Girth Bounded-Out-Degree Weighted `L02(q)` Closure):**
    If `D` has no directed cycle of length `≤ Lmin - 1` (`Lmin ≥ q + Δ^(q - 1)`) and `Δ⁺(D) ≤ Δ`,
    then weighted `L02(q)` holds unconditionally for ALL positive weights `p ∈ Δ_n^\circ`! -/
theorem high_girth_bounded_outDeg_weighted_l02 {n q Δ Lmin : ℕ} (hn : 0 < n) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe (Lmin - 1))
    (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ Δ)
    (hgirth : q + Δ ^ (q - 1) ≤ Lmin)
    (p : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) :
    ∃ y : Fin n,
      ((q : ℝ) - 2) ^ (q - 2) * (∑ j ∈ D.outNbrs y, p j) ^ (q - 1) ≤
        (∑ j ∈ D.inNbrs y, p j) * (∑ j ∈ D.gapNbrs y, p j) ^ (q - 2) := by
  by_cases hsink : ∃ y : Fin n, (D.outNbrs y).card = 0
  · obtain ⟨y, hy⟩ := hsink
    have h0 : ∑ j ∈ D.outNbrs y, p j = 0 := by rw [Finset.card_eq_zero.mp hy]; simp
    refine ⟨y, ?_⟩
    rw [h0, zero_pow (by omega), mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (hp_pos _))
      (pow_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (hp_pos _)) _)
  · push Not at hsink
    have hnosink : ∀ v, 1 ≤ (D.outNbrs v).card := fun v => Nat.pos_of_ne_zero (hsink v)
    have hΔ1 : 1 ≤ Δ := by
      have := hnosink ⟨0, hn⟩; have := hmax ⟨0, hn⟩; omega
    have hLmin_ge : q + 1 ≤ Lmin := by
      have : 1 ≤ Δ ^ (q - 1) := Nat.one_le_pow _ _ hΔ1; omega
    let σ : Fin n ≃ Fin n := Tuple.sort (fun i => -p i)
    have hmono : ∀ i j : Fin n, i.val ≤ j.val → p (σ j) ≤ p (σ i) := fun i j hij => by
      have h := Tuple.monotone_sort (fun x : Fin n => -p x) hij
      change -p (σ i) ≤ -p (σ j) at h; linarith
    obtain ⟨k, hk_ge, hk_le, y, _, hdy_deg, _, _, _, _, _, hfloor⟩ :=
      sharpened_prefix_tail_Nplus_aux hn hq hLmin_ge D hfree hnosink p hp_pos hp_sum σ hmono
    refine ⟨y, ?_⟩
    let pk := p (σ ⟨k - 1, by omega⟩)
    let pk1 := p (σ ⟨k - 2, by omega⟩)
    have hpk_le : pk ≤ pk1 := hmono ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by show k - 2 ≤ k - 1; omega)
    have hpk1_pos : 0 < pk1 := hp_pos _
    have hdy_le : ∑ j ∈ D.outNbrs y, p j ≤ (Δ : ℝ) * pk1 := by
      calc _ ≤ ((D.outNbrs y).card : ℝ) * pk := hdy_deg
        _ ≤ (Δ : ℝ) * pk1 := mul_le_mul (by exact_mod_cast hmax y) hpk_le (le_of_lt (hp_pos _)) (by positivity)
    have hΔ_pow : (Δ : ℝ) ^ (q - 1) ≤ (k : ℝ) - q := by
      have hnat : q + Δ ^ (q - 1) ≤ k := hgirth.trans hk_ge
      have hR : (q : ℝ) + (Δ : ℝ) ^ (q - 1) ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow : (∑ j ∈ D.outNbrs y, p j) ^ (q - 1) ≤ ((k : ℝ) - q) * pk1 ^ (q - 1) := by
      calc _ ≤ ((Δ : ℝ) * pk1) ^ (q - 1) :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => le_of_lt (hp_pos _)) hdy_le _
        _ = (Δ : ℝ) ^ (q - 1) * pk1 ^ (q - 1) := mul_pow _ _ _
        _ ≤ ((k : ℝ) - q) * pk1 ^ (q - 1) :=
              mul_le_mul_of_nonneg_right hΔ_pow (pow_nonneg (le_of_lt hpk1_pos) _)
    calc ((q : ℝ) - 2) ^ (q - 2) * (∑ j ∈ D.outNbrs y, p j) ^ (q - 1)
        ≤ ((q : ℝ) - 2) ^ (q - 2) * (((k : ℝ) - q) * pk1 ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left hpow
              (pow_nonneg (by linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]) _)
      _ = ((q : ℝ) - 2) ^ (q - 2) * ((k : ℝ) - q) * pk1 ^ (q - 1) := by ring
      _ ≤ _ := hfloor

/-- **`Shot #4 Thm 5` Headline Example:** Every finite `QFree(6)` digraph with `Δ⁺(D) ≤ 2`
    satisfies weighted `L02(3)` unconditionally for ALL positive weights `p ∈ Δ_n^\circ`! -/
theorem qfree6_maxDegOut2_weighted_l02_3 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 6) (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ 2)
    (p : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) :
    ∃ y : Fin n, (∑ j ∈ D.outNbrs y, p j) ^ 2 ≤
      (∑ j ∈ D.inNbrs y, p j) * (∑ j ∈ D.gapNbrs y, p j) := by
  have h := high_girth_bounded_outDeg_weighted_l02 (q := 3) (Δ := 2) (Lmin := 7) hn le_rfl D
    (by simpa using hfree) hmax (by norm_num) p hp_pos hp_sum
  norm_num at h; exact h

end DATG.Capstone
