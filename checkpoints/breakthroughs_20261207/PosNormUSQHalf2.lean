import Mathlib.Tactic
import checkpoints.breakthroughs_20261207.PosNormUSQInduction

/-! # All-`q` Half-2 Structural Obstructions (Theorems P3–P5) for `POS-NORM-USQ(q)`

Extends `PosNormUSQInduction.lean` with three exact all-`q` (`q ≥ 2`) algebraic laws governing
any minimal counterexample `(D, w*)` to `PosNormUSQ q m`:

1. **Theorem P3 (`kkt_half2_single_vertex_deletion` — Exact Single-Vertex Deletion Law, ALL `q ≥ 2`):**
   At any Half-2 interior minimizer (`w* > 0`, `p = 1 - q A w* > 0`, `Δ = ‖w*‖² - ‖p‖²`) whose
   proper induced subgraphs `D - v` satisfy `PosNormUSQ q (m - 1)`, substituting
   `w^{(v)} = w*|_{V \ {v}} / (1 - w*_v)` and applying KKT `w*_v + q (Aᵀ p)_v = Δ + S_p`
   cancels `S_p` identically and yields for EVERY vertex `v : Fin m`:
     `∑_{u ∉ N⁻(v), u ≠ v, p u < w* v} (w* v - p u)²`
       `≤ (w* v)² * (q (q - 2) d⁻(v) + m - 1) - Δ (1 - 2 w* v) - (p v - w* v)²`.

2. **Theorem P4 (`kkt_half2_dual_variance_bound` — Exact Dual Variance Inequality, ALL `q ≥ 2`):**
   At any worst order-`m` Half-2 counterexample (so `D^rev` has defect `≥ -Δ`), combining Theorem P2
   (`kkt_half2_dual_gap_identity`) with `S_p² = m ‖p‖² - m Var(p)` cancels `m Δ` identically:
     `∑_u (p u - S_p / m)² + (1 / (m * Δ)) * ∑_{w* v ≤ Δ} (Δ - w* v)² ≤ ∑_v (w* v - 1 / m)²`.

3. **Theorem P5 (`pos_norm_usq_of_partition_contraction` — Exact Partition Contraction, ALL `q ≥ 2`):**
   Zero-KKT, both-halves block-contraction lemma: if `V` partitions into blocks `P i` (`W_i = w(P i) > 0`),
   each induced `D[P i]` satisfies `PosNormUSQ q |P i|`, and cross-block weight satisfies
   `q * ∑_{v ∉ P i} A u v * w v ≤ 1 - W_i` for every `u ∈ P i`, then `0 ≤ posNormDefect adj q w`!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.PosNormUSQHalf2

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd (inN mem_inN)
open LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure (matVec)
open LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure (IsQFree)
open LeanCH.Breakthroughs20261207.AllQRkSeymour (isQFree_subtype)
open LeanCH.Breakthroughs20261207.SubSPNTowerClosure (adjMat)
open LeanCH.Breakthroughs20261207.PosNormUSQInduction
  (simplex posNormDefect PosNormUSQ posNormUSQ_of_fintype kkt_primal_dual_eq
   kkt_half2_dual_gap_identity)

noncomputable section

private lemma max_zero_div_sq {x c : ℝ} (hc : 0 < c) :
    (max (0 : ℝ) (x / c)) ^ 2 = (max (0 : ℝ) x) ^ 2 / c ^ 2 := by
  by_cases hx : x ≤ 0
  · have hxc : x / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hc.le
    rw [max_eq_left hxc, max_eq_left hx]; ring
  · push Not at hx
    have hxc : 0 ≤ x / c := div_nonneg hx.le hc.le
    rw [max_eq_right hxc, max_eq_right hx.le, div_pow]

/-! ### Part 1: Theorem P3 — Exact Single-Vertex Deletion Law for Half 2 (ALL `q ≥ 2`) -/

/-- **Theorem P3 (Exact Single-Vertex Deletion Law for Half 2, ALL `q ≥ 2`):**
At ANY Half-2 interior minimizer (`w* > 0`, `p = 1 - q A w* > 0`) on a `q`-free digraph of
order `m ≥ 2` where `PosNormUSQ q (m - 1)` holds, `S_p` cancels identically and EVERY vertex `v`
satisfies the exact deletion law! -/
theorem kkt_half2_single_vertex_deletion {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (hfree : IsQFree adj q)
    (hIH : PosNormUSQ q (m - 1))
    {w : Fin m → ℝ} (hw : w ∈ simplex m) (hpos : ∀ u, 0 < w u)
    (hp_pos : ∀ u, 0 < 1 - (q : ℝ) * matVec (adjMat adj) w u)
    (hmin : ∀ w' ∈ simplex m, posNormDefect adj q w ≤ posNormDefect adj q w')
    (v : Fin m) :
    let p : Fin m → ℝ := fun u => 1 - (q : ℝ) * matVec (adjMat adj) w u
    let Δ : ℝ := (∑ u : Fin m, (w u) ^ 2) - (∑ u : Fin m, (p u) ^ 2)
    ∑ u ∈ (Finset.univ.erase v).filter (fun u => ¬ adj u v ∧ p u < w v), (w v - p u) ^ 2 ≤
      (w v) ^ 2 * ((q : ℝ) * ((q : ℝ) - 2) * ((inN adj v).card : ℝ) + ((m : ℝ) - 1)) -
      Δ * (1 - 2 * w v) - (p v - w v) ^ 2 := by
  intro p Δ
  -- Step 1: Restrict to `S := univ.erase v` (`|S| = m - 1`) with `W := 1 - w v > 0`.
  let S : Finset (Fin m) := Finset.univ.erase v
  have hS_card : Fintype.card {u : Fin m // u ∈ S} = m - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hS_ne : S.Nonempty := by
    have hcard : 0 < S.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
    exact Finset.card_pos.mp hcard
  have hsum_S : ∑ u ∈ S, w u = 1 - w v := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
    linarith [hw.2]
  set W : ℝ := 1 - w v
  have hW_pos : 0 < W := by
    have hpos_S : 0 < ∑ u ∈ S, w u := Finset.sum_pos (fun u _ => hpos u) hS_ne
    linarith
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  -- Step 2: Apply `hIH` to `adjS` on `S` at `wS u := w u.1 / W` and multiply by `W^2`!
  let adjS : {u : Fin m // u ∈ S} → {u : Fin m // u ∈ S} → Prop := fun a b => adj a.1 b.1
  let wS : {u : Fin m // u ∈ S} → ℝ := fun a => w a.1 / W
  have hwS0 : ∀ a, 0 ≤ wS a := fun a => div_nonneg (hpos a.1).le hW_pos.le
  have hwS1 : ∑ a : {u : Fin m // u ∈ S}, wS a = 1 := by
    dsimp [wS]
    rw [← Finset.sum_div, Finset.sum_attach S w, hsum_S]
    exact div_self hW_ne
  have hIH_val := posNormUSQ_of_fintype hIH hS_card adjS (isQFree_subtype hfree S) hwS0 hwS1
  -- Rewrite `1 - q * (adjS wS)_a = (p a.1 + (q * adjMat adj a.1 v - 1) * w v) / W`!
  have hresS : ∀ a : {u : Fin m // u ∈ S},
      1 - (q : ℝ) * matVec (adjMat adjS) wS a =
        (p a.1 + ((q : ℝ) * adjMat adj a.1 v - 1) * w v) / W := by
    intro a
    have hmv : matVec (adjMat adjS) wS a =
        (matVec (adjMat adj) w a.1 - adjMat adj a.1 v * w v) / W := by
      dsimp [matVec, adjMat, adjS, wS]
      have hterm : ∀ b : {u : Fin m // u ∈ S},
          (if adj a.1 b.1 then (1 : ℝ) else 0) * (w b.1 / W) =
          ((if adj a.1 b.1 then (1 : ℝ) else 0) * w b.1) / W := fun b => by ring
      simp_rw [hterm, ← Finset.sum_div]
      rw [Finset.sum_attach S (fun x => (if adj a.1 x then (1 : ℝ) else 0) * w x)]
      congr 1
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun x : Fin m => (if adj a.1 x then (1 : ℝ) else 0) * w x) (Finset.mem_univ v)
      linarith
    rw [hmv]
    dsimp [p]
    field_simp [hW_ne]
    dsimp [W]
    ring
  have hW2_pos : 0 < W ^ 2 := sq_pos_of_pos hW_pos
  have hmul_IH : 0 ≤ W ^ 2 * posNormDefect adjS q wS := mul_nonneg hW2_pos.le hIH_val
  have hscaled : W ^ 2 * posNormDefect adjS q wS =
      (∑ u ∈ S, (max (0 : ℝ) (p u + ((q : ℝ) * adjMat adj u v - 1) * w v)) ^ 2) -
      (∑ u ∈ S, (w u) ^ 2) := by
    dsimp [posNormDefect]
    simp_rw [hresS]
    have hmax_div : ∀ a : {u : Fin m // u ∈ S},
        (max (0 : ℝ) ((p a.1 + ((q : ℝ) * adjMat adj a.1 v - 1) * w v) / W)) ^ 2 =
        (max (0 : ℝ) (p a.1 + ((q : ℝ) * adjMat adj a.1 v - 1) * w v)) ^ 2 / W ^ 2 :=
      fun a => max_zero_div_sq hW_pos
    have hw_div : ∀ a : {u : Fin m // u ∈ S}, (wS a) ^ 2 = (w a.1) ^ 2 / W ^ 2 :=
      fun a => div_pow _ _ 2
    simp_rw [hmax_div, hw_div, ← Finset.sum_div]
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hW2_pos), mul_div_cancel₀ _ (ne_of_gt hW2_pos)]
    rw [Finset.sum_attach S (fun u => (max (0 : ℝ) (p u + ((q : ℝ) * adjMat adj u v - 1) * w v)) ^ 2),
      Finset.sum_attach S (fun u => (w u) ^ 2)]
  -- Step 3: Split `(max 0 (p u + (q A_{uv} - 1) w v))^2 = (p u + (q A_{uv} - 1) w v)^2 - neg_part`!
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmax_split : ∀ u ∈ S,
      (max (0 : ℝ) (p u + ((q : ℝ) * adjMat adj u v - 1) * w v)) ^ 2 =
        (p u + ((q : ℝ) * adjMat adj u v - 1) * w v) ^ 2 -
        (if ¬ adj u v ∧ p u < w v then (w v - p u) ^ 2 else 0) := by
    intro u _
    by_cases huv : adj u v
    · simp only [huv, not_true_eq_false, false_and, ite_false, sub_zero, adjMat, ite_true, mul_one]
      have hnn : 0 ≤ p u + ((q : ℝ) - 1) * w v := by nlinarith [hp_pos u, hpos v]
      rw [max_eq_right hnn]
    · simp only [huv, not_false_eq_true, true_and, adjMat, ite_false, mul_zero, zero_sub, neg_one_mul]
      by_cases hlt : p u < w v
      · simp only [hlt, ite_true, max_eq_left (by linarith : p u + -(w v) ≤ 0)]; ring
      · simp only [hlt, ite_false, sub_zero, max_eq_right (by linarith : 0 ≤ p u + -(w v))]
  have hsum_max : ∑ u ∈ S, (max (0 : ℝ) (p u + ((q : ℝ) * adjMat adj u v - 1) * w v)) ^ 2 =
      (∑ u ∈ S, (p u + ((q : ℝ) * adjMat adj u v - 1) * w v) ^ 2) -
      ∑ u ∈ S.filter (fun u => ¬ adj u v ∧ p u < w v), (w v - p u) ^ 2 := by
    rw [Finset.sum_congr rfl hmax_split, Finset.sum_sub_distrib, Finset.sum_filter]
  -- Step 4: Restore `u = v` (where `adj v v = False`) and expand over `univ` using KKT!
  have hloop : ¬ adj v v := fun h => hfree 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  have hfull_sq : ∑ u ∈ S, (p u + ((q : ℝ) * adjMat adj u v - 1) * w v) ^ 2 =
      (∑ u : Fin m, (p u + ((q : ℝ) * adjMat adj u v - 1) * w v) ^ 2) - (p v - w v) ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u : Fin m => (p u + ((q : ℝ) * adjMat adj u v - 1) * w v) ^ 2) (Finset.mem_univ v)
    have hv_term : (p v + ((q : ℝ) * adjMat adj v v - 1) * w v) ^ 2 = (p v - w v) ^ 2 := by
      simp [adjMat, hloop]; ring
    linarith
  have hfull_w : ∑ u ∈ S, (w u) ^ 2 = (∑ u : Fin m, (w u) ^ 2) - (w v) ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun u : Fin m => (w u) ^ 2) (Finset.mem_univ v)
    linarith
  -- KKT gives `q * (Aᵀ p)_v - S_p = Δ - w v` (`S_p` cancels identically!)
  have hp_eq : ∀ u : Fin m, max (0 : ℝ) (1 - (q : ℝ) * matVec (adjMat adj) w u) = p u :=
    fun u => max_eq_right (hp_pos u).le
  have hkkt := kkt_primal_dual_eq adj q hw hpos hmin v
  dsimp only at hkkt
  simp_rw [hp_eq] at hkkt
  have hcross : ∑ u : Fin m, p u * ((q : ℝ) * adjMat adj u v - 1) = Δ - w v := by
    have hterm : ∀ u : Fin m, p u * ((q : ℝ) * adjMat adj u v - 1) =
        (q : ℝ) * (adjMat adj u v * p u) - p u := fun u => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [Δ] at hkkt ⊢
    linarith
  have hdeg_sq : ∑ u : Fin m, ((q : ℝ) * adjMat adj u v - 1) ^ 2 =
      (q : ℝ) * ((q : ℝ) - 2) * ((inN adj v).card : ℝ) + (m : ℝ) := by
    have hterm : ∀ u : Fin m, ((q : ℝ) * adjMat adj u v - 1) ^ 2 =
        (q : ℝ) * ((q : ℝ) - 2) * adjMat adj u v + 1 := by
      intro u; dsimp [adjMat]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hin_sum : ∑ u : Fin m, adjMat adj u v = ((inN adj v).card : ℝ) := by
      dsimp [adjMat]; rw [Finset.sum_boole]
      have hset : Finset.univ.filter (fun u : Fin m => adj u v) = inN adj v := by ext u; simp [mem_inN]
      rw [hset]
    rw [hin_sum]
  have hexpand : ∑ u : Fin m, (p u + ((q : ℝ) * adjMat adj u v - 1) * w v) ^ 2 =
      (∑ u : Fin m, (p u) ^ 2) + 2 * w v * (Δ - w v) +
      (w v) ^ 2 * ((q : ℝ) * ((q : ℝ) - 2) * ((inN adj v).card : ℝ) + (m : ℝ)) := by
    have h1 : ∀ u : Fin m, (p u + ((q : ℝ) * adjMat adj u v - 1) * w v) ^ 2 =
        (p u) ^ 2 + (2 * w v) * (p u * ((q : ℝ) * adjMat adj u v - 1)) +
        (w v) ^ 2 * ((q : ℝ) * adjMat adj u v - 1) ^ 2 := fun u => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, hdeg_sq]
  rw [hscaled, hsum_max, hfull_sq, hfull_w, hexpand] at hmul_IH
  dsimp [Δ] at hmul_IH ⊢
  linarith

/-! ### Part 2: Theorem P4 — Exact Dual Variance Inequality at Worst Order-`m` Counterexample -/

/-- **Theorem P4 (Exact Dual Variance Inequality, ALL `q ≥ 2`):**
At any Half-2 interior minimizer `(D, w*)` with `Δ = ‖w*‖² - ‖p‖² > 0` such that `D^rev` has
defect `≥ -Δ` (which holds automatically at any worst order-`m` counterexample), `m * Δ` cancels
identically and forces `Var(w*) ≥ Var(p) + (1 / (m * Δ)) * ∑_{w* v ≤ Δ} (Δ - w* v)²`! -/
theorem kkt_half2_dual_variance_bound {m : ℕ} (hm : 0 < m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] (q : ℕ)
    {w : Fin m → ℝ} (hw : w ∈ simplex m) (hpos : ∀ u, 0 < w u)
    (hp_pos : ∀ u, 0 < 1 - (q : ℝ) * matVec (adjMat adj) w u)
    (hmin : ∀ w' ∈ simplex m, posNormDefect adj q w ≤ posNormDefect adj q w')
    (hΔ_pos : 0 < (∑ u : Fin m, (w u) ^ 2) -
      (∑ u : Fin m, (1 - (q : ℝ) * matVec (adjMat adj) w u) ^ 2))
    (hrev_ge :
      -((∑ u : Fin m, (w u) ^ 2) - (∑ u : Fin m, (1 - (q : ℝ) * matVec (adjMat adj) w u) ^ 2)) ≤
        posNormDefect (fun u v => adj v u) q
          (fun u => (1 - (q : ℝ) * matVec (adjMat adj) w u) /
            (∑ x : Fin m, (1 - (q : ℝ) * matVec (adjMat adj) w x)))) :
    let p : Fin m → ℝ := fun u => 1 - (q : ℝ) * matVec (adjMat adj) w u
    let Sp : ℝ := ∑ u : Fin m, p u
    let Δ : ℝ := (∑ u : Fin m, (w u) ^ 2) - (∑ u : Fin m, (p u) ^ 2)
    (∑ u : Fin m, (p u - Sp / (m : ℝ)) ^ 2) +
      (1 / ((m : ℝ) * Δ)) * ∑ v ∈ Finset.univ.filter (fun v : Fin m => w v ≤ Δ), (Δ - w v) ^ 2 ≤
      ∑ v : Fin m, (w v - 1 / (m : ℝ)) ^ 2 := by
  intro p Sp Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  have hmΔ_pos : 0 < (m : ℝ) * Δ := mul_pos hm_pos hΔ_pos
  have hP2 := kkt_half2_dual_gap_identity hm adj q hw hpos hp_pos hmin
  dsimp only at hP2 hrev_ge
  have hSp2_nn : 0 ≤ Sp ^ 2 := sq_nonneg Sp
  have hmul : -Δ * Sp ^ 2 ≤ Δ * ((m : ℝ) * Δ - 1) -
      ∑ v ∈ Finset.univ.filter (fun v : Fin m => w v ≤ Δ), (Δ - w v) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hrev_ge hSp2_nn
    linarith
  have hvar_w : ∑ v : Fin m, (w v - 1 / (m : ℝ)) ^ 2 = (∑ v : Fin m, (w v) ^ 2) - 1 / (m : ℝ) := by
    have h1 : ∀ v : Fin m, (w v - 1 / (m : ℝ)) ^ 2 =
        (w v) ^ 2 - (2 / (m : ℝ)) * w v + (1 / (m : ℝ)) ^ 2 := fun v => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hw.2]
    field_simp [hm_ne]; ring
  have hvar_p : ∑ u : Fin m, (p u - Sp / (m : ℝ)) ^ 2 = (∑ u : Fin m, (p u) ^ 2) - Sp ^ 2 / (m : ℝ) := by
    have h1 : ∀ u : Fin m, (p u - Sp / (m : ℝ)) ^ 2 =
        (p u) ^ 2 - (2 * Sp / (m : ℝ)) * p u + (Sp / (m : ℝ)) ^ 2 := fun u => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [Sp]
    field_simp [hm_ne]; ring
  rw [hvar_w, hvar_p]
  -- Multiply desired inequality by `m * Δ > 0` and verify exact identity!
  have hgoal_mul :
      ((m : ℝ) * Δ) * ((∑ u : Fin m, (p u) ^ 2) - Sp ^ 2 / (m : ℝ) +
        (1 / ((m : ℝ) * Δ)) * ∑ v ∈ Finset.univ.filter (fun v : Fin m => w v ≤ Δ), (Δ - w v) ^ 2) ≤
      ((m : ℝ) * Δ) * ((∑ v : Fin m, (w v) ^ 2) - 1 / (m : ℝ)) := by
    have hcancel1 : ((m : ℝ) * Δ) * (1 / ((m : ℝ) * Δ)) = 1 := by field_simp [hm_ne, hΔ_ne]
    have hcancel2 : ((m : ℝ) * Δ) * (Sp ^ 2 / (m : ℝ)) = Δ * Sp ^ 2 := by field_simp [hm_ne]
    have hcancel3 : ((m : ℝ) * Δ) * (1 / (m : ℝ)) = Δ := by field_simp [hm_ne]
    have hlhs : ((m : ℝ) * Δ) * ((∑ u : Fin m, (p u) ^ 2) - Sp ^ 2 / (m : ℝ) +
          (1 / ((m : ℝ) * Δ)) * ∑ v ∈ Finset.univ.filter (fun v : Fin m => w v ≤ Δ), (Δ - w v) ^ 2) =
        ((m : ℝ) * Δ) * (∑ u : Fin m, (p u) ^ 2) - Δ * Sp ^ 2 +
        ∑ v ∈ Finset.univ.filter (fun v : Fin m => w v ≤ Δ), (Δ - w v) ^ 2 := by
      rw [mul_add, mul_sub, ← mul_assoc, hcancel1, one_mul, hcancel2]
    have hrhs : ((m : ℝ) * Δ) * ((∑ v : Fin m, (w v) ^ 2) - 1 / (m : ℝ)) =
        ((m : ℝ) * Δ) * (∑ v : Fin m, (w v) ^ 2) - Δ := by
      rw [mul_sub, hcancel3]
    rw [hlhs, hrhs]
    have hΔ_def : (∑ v : Fin m, (w v) ^ 2) - (∑ u : Fin m, (p u) ^ 2) = Δ := rfl
    nlinarith [hmul, hΔ_def]
  exact le_of_mul_le_mul_left hgoal_mul hmΔ_pos

/-! ### Part 3: Theorem P5 — Exact Partition Contraction Lemma (Zero KKT, Both Halves, ALL `q ≥ 2`) -/

/-- **Theorem P5 (Exact Partition Contraction Lemma, ALL `q ≥ 2`):**
For ANY digraph `adj` on `V`, ANY probability vector `w` (`w ≥ 0, ∑ w = 1`), and ANY partition
`P : ι → Finset V` covering `Finset.univ` with disjoint blocks of positive total weight
`W i = ∑ v ∈ P i, w v > 0`: if each induced block `D[P i]` satisfies `PosNormUSQ q (P i).card`
and cross-block out-weight satisfies `q * ∑_{v ∉ P i} A u v * w v ≤ 1 - W i` for all `i, u ∈ P i`,
then `0 ≤ posNormDefect adj q w`! -/
theorem pos_norm_usq_of_partition_contraction {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    (adj : V → V → Prop) [DecidableRel adj] (q : ℕ)
    {w : V → ℝ} (hw0 : ∀ u, 0 ≤ w u)
    (P : ι → Finset V)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (hW_pos : ∀ i : ι, 0 < ∑ v ∈ P i, w v)
    (hblock_IH : ∀ i : ι, PosNormUSQ q (P i).card)
    (hfree : IsQFree adj q)
    (hcross : ∀ i : ι, ∀ u ∈ P i,
      (q : ℝ) * (∑ v ∈ Finset.univ \ P i, adjMat adj u v * w v) ≤ 1 - ∑ v ∈ P i, w v) :
    0 ≤ posNormDefect adj q w := by
  -- Prove for each block `i` that `∑_{u ∈ P i} (w u)^2 ≤ ∑_{u ∈ P i} (max 0 (1 - q (A w)_u))^2`!
  have hblock : ∀ i : ι,
      ∑ u ∈ P i, (w u) ^ 2 ≤
        ∑ u ∈ P i, (max (0 : ℝ) (1 - (q : ℝ) * matVec (adjMat adj) w u)) ^ 2 := by
    intro i
    set W : ℝ := ∑ v ∈ P i, w v
    have hWi_pos : 0 < W := hW_pos i
    have hWi_ne : W ≠ 0 := ne_of_gt hWi_pos
    have hcard : Fintype.card {u : V // u ∈ P i} = (P i).card := Fintype.card_coe (P i)
    let adjI : {u : V // u ∈ P i} → {u : V // u ∈ P i} → Prop := fun a b => adj a.1 b.1
    let wI : {u : V // u ∈ P i} → ℝ := fun a => w a.1 / W
    have hwI0 : ∀ a, 0 ≤ wI a := fun a => div_nonneg (hw0 a.1) hWi_pos.le
    have hwI1 : ∑ a : {u : V // u ∈ P i}, wI a = 1 := by
      dsimp [wI]
      rw [← Finset.sum_div, Finset.sum_attach (P i) w]
      exact div_self hWi_ne
    have hIH_i := posNormUSQ_of_fintype (hblock_IH i) hcard adjI (isQFree_subtype hfree (P i)) hwI0 hwI1
    have hscaled : 0 ≤ W ^ 2 * posNormDefect adjI q wI := mul_nonneg (sq_nonneg W) hIH_i
    have hresI : ∀ a : {u : V // u ∈ P i},
        1 - (q : ℝ) * matVec (adjMat adjI) wI a =
          (W - (q : ℝ) * ∑ v ∈ P i, adjMat adj a.1 v * w v) / W := by
      intro a
      have hmv : matVec (adjMat adjI) wI a = (∑ v ∈ P i, adjMat adj a.1 v * w v) / W := by
        dsimp [matVec, adjMat, adjI, wI]
        have hterm : ∀ b : {u : V // u ∈ P i},
            (if adj a.1 b.1 then (1 : ℝ) else 0) * (w b.1 / W) =
            ((if adj a.1 b.1 then (1 : ℝ) else 0) * w b.1) / W := fun b => by ring
        simp_rw [hterm, ← Finset.sum_div]
        rw [Finset.sum_attach (P i) (fun v => (if adj a.1 v then (1 : ℝ) else 0) * w v)]
      rw [hmv]; field_simp [hWi_ne]
    have hW2_ne : W ^ 2 ≠ 0 := pow_ne_zero 2 hWi_ne
    have hblock_raw : ∑ u ∈ P i, (w u) ^ 2 ≤
        ∑ u ∈ P i, (max (0 : ℝ) (W - (q : ℝ) * ∑ v ∈ P i, adjMat adj u v * w v)) ^ 2 := by
      dsimp [posNormDefect] at hscaled
      simp_rw [hresI] at hscaled
      have hmax_div : ∀ a : {u : V // u ∈ P i},
          (max (0 : ℝ) ((W - (q : ℝ) * ∑ v ∈ P i, adjMat adj a.1 v * w v) / W)) ^ 2 =
          (max (0 : ℝ) (W - (q : ℝ) * ∑ v ∈ P i, adjMat adj a.1 v * w v)) ^ 2 / W ^ 2 :=
        fun a => max_zero_div_sq hWi_pos
      have hw_div : ∀ a : {u : V // u ∈ P i}, (wI a) ^ 2 = (w a.1) ^ 2 / W ^ 2 :=
        fun a => div_pow _ _ 2
      simp_rw [hmax_div, hw_div, ← Finset.sum_div] at hscaled
      rw [mul_sub, mul_div_cancel₀ _ hW2_ne, mul_div_cancel₀ _ hW2_ne,
        Finset.sum_attach (P i) (fun u => (max (0 : ℝ) (W - (q : ℝ) * ∑ v ∈ P i, adjMat adj u v * w v)) ^ 2),
        Finset.sum_attach (P i) (fun u => (w u) ^ 2)] at hscaled
      linarith
    refine hblock_raw.trans (Finset.sum_le_sum fun u hu => ?_)
    have hsplit_mv : matVec (adjMat adj) w u =
        (∑ v ∈ P i, adjMat adj u v * w v) + (∑ v ∈ Finset.univ \ P i, adjMat adj u v * w v) := by
      dsimp [matVec]
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext v; simp
    have hle_arg : W - (q : ℝ) * ∑ v ∈ P i, adjMat adj u v * w v ≤
        1 - (q : ℝ) * matVec (adjMat adj) w u := by
      rw [hsplit_mv]; linarith [hcross i u hu]
    have hmax_le : max (0 : ℝ) (W - (q : ℝ) * ∑ v ∈ P i, adjMat adj u v * w v) ≤
        max (0 : ℝ) (1 - (q : ℝ) * matVec (adjMat adj) w u) :=
      max_le_max le_rfl hle_arg
    exact pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
  -- Sum `hblock` over all partition blocks `i : ι`!
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hblock i)
  have hpart_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) P :=
    fun i _ j _ hij => hdisj hij
  have hsum_w : ∑ i : ι, ∑ u ∈ P i, (w u) ^ 2 = ∑ u : V, (w u) ^ 2 := by
    rw [← Finset.sum_biUnion hpart_disj, hcov]
  have hsum_p : ∑ i : ι, ∑ u ∈ P i, (max (0 : ℝ) (1 - (q : ℝ) * matVec (adjMat adj) w u)) ^ 2 =
      ∑ u : V, (max (0 : ℝ) (1 - (q : ℝ) * matVec (adjMat adj) w u)) ^ 2 := by
    rw [← Finset.sum_biUnion hpart_disj, hcov]
  rw [hsum_w, hsum_p] at hsum_all
  dsimp [posNormDefect]
  linarith

end

end LeanCH.Breakthroughs20261207.PosNormUSQHalf2

/-! ### Axiom Verification (`#guard_msgs`) -/

/--
info: 'LeanCH.Breakthroughs20261207.PosNormUSQHalf2.kkt_half2_single_vertex_deletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.PosNormUSQHalf2.kkt_half2_single_vertex_deletion

/--
info: 'LeanCH.Breakthroughs20261207.PosNormUSQHalf2.kkt_half2_dual_variance_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.PosNormUSQHalf2.kkt_half2_dual_variance_bound

/--
info: 'LeanCH.Breakthroughs20261207.PosNormUSQHalf2.pos_norm_usq_of_partition_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.PosNormUSQHalf2.pos_norm_usq_of_partition_contraction
