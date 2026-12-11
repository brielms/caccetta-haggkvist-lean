import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.Obstructions
import checkpoints.direct_capstone.DirectCH.StructuredClasses

/-! # Direct Capstone §5.1–§5.4: Shifted Quadratic Functional `Φ_q`, Rigidity, & Truncated `Φ_q^+`

The shifted quadratic functional `Φ_q` (`normUsqShift`), modular substitution,
complete `Φ₂ ≥ 0` on all oriented graphs and all shifts, strong-connectivity
reduction, exact extremal rigidity on `n = qr + 1`, directed cycles, unification
with `mSubMatForm` and source-padding bridge, sink/DAG closure, truncated
arc-monotone `Φ_q^+` (`normUsqShiftPos`), and reverse-PSD symmetry.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! #### Section 14B: `QBQ` / `normUsqShift` / `POS-NORM-USQ(q)` Unification & All-`q` Literal `CH` Bridges -/

/-- Shifted quadratic `QBQ` / `NORM-USQ(q)` functional:
    `∑_u (t - q (A w)_u)² - t² + (∑ w)² - ∑ w²`. -/
def normUsqShift {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- **Direct 3-Line All-`q` Literal `CH` Bridge from `normUsqShift` (Zero `max(·, 0)`, Zero Source Clone):**
    For EVERY `q ≥ 3, r ≥ 1`, if `0 ≤ normUsqShift q O.adjTrim 1 (q * r)` then `False`. -/
theorem LeastLiteralCHCounterexample.false_of_normUsqShift {q r n : ℕ}
    (O : LeastLiteralCHCounterexample q r n)
    (h : 0 ≤ normUsqShift q O.adjTrim (fun _ => 1) ((q * r : ℕ) : ℝ)) :
    False := by
  unfold normUsqShift at h
  dsimp only at h
  have hout : ∀ u : Fin n, (∑ _v ∈ outN O.adjTrim u, (1 : ℝ)) = (r : ℝ) := fun u => by
    simp [O.hreg_trim u]
  have hzero : (∑ u : Fin n, (((q * r : ℕ) : ℝ) - (q : ℝ) * ∑ v ∈ outN O.adjTrim u, (1 : ℝ)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hout u, Nat.cast_mul, sub_self, zero_pow (by decide)]
  rw [hzero] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_pow] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast O.hn
  have hnq : (n : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast O.hnq
  nlinarith

/-- **Direct 3-Line All-`q` Literal `CH` Bridge from `POS-NORM-USQ(q)`:**
    If `∑_u max(W - q (A w)_u, 0)² ≥ ∑_u w_u²` on `O.adj` at `w = 1`, then `False`. -/
theorem LeastLiteralCHCounterexample.false_of_posNormUsq {q r n : ℕ}
    (O : LeastLiteralCHCounterexample q r n)
    (h : (∑ _u : Fin n, ((1 : ℝ) ^ 2)) ≤
      ∑ u : Fin n, (max ((∑ _v : Fin n, (1 : ℝ)) - (q : ℝ) * ∑ _v ∈ outN O.adj u, (1 : ℝ)) 0) ^ 2) :
    False := by
  have hzero : (∑ u : Fin n,
      (max ((∑ v : Fin n, (1 : ℝ)) - (q : ℝ) * ∑ v ∈ outN O.adj u, (1 : ℝ)) 0) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hdeg : (r : ℝ) ≤ ((outN O.adj u).card : ℝ) := by exact_mod_cast O.hdeg u
    have hnq : (n : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast O.hnq
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hle : (n : ℝ) - (q : ℝ) * ((outN O.adj u).card : ℝ) ≤ 0 := by nlinarith
    have hsum1 : (∑ _v : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
    have hsum2 : (∑ _v ∈ outN O.adj u, (1 : ℝ)) = ((outN O.adj u).card : ℝ) := by simp
    rw [hsum1, hsum2, max_eq_right hle, zero_pow (by decide)]
  rw [hzero] at h
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast O.hn
  linarith

/-- **Exact Modular Substitution Identity for `normUsqShift` (All `q`, All Loopless Bases):**
    `normUsqShift q (D₀[x₀ ← H]) w t = normUsqShift q D₀ w₀ t + normUsqShift q H wH (t - q (A₀ w₀)_{x₀})`. -/
theorem normUsqShift_subst_eq {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] (q : ℕ)
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (t : ℝ) :
    normUsqShift q (substAdj D₀ x₀ H) w t =
      normUsqShift q D₀ (substWeight x₀ w) t +
      normUsqShift q H (fun a => w (Sum.inr a))
        (t - (q : ℝ) * ∑ y ∈ outN D₀ x₀, substWeight x₀ w y) := by
  classical
  let D := substAdj D₀ x₀ H
  let w₀ := substWeight x₀ w
  let wH : U → ℝ := fun a => w (Sum.inr a)
  let WH : ℝ := ∑ a : U, wH a
  have hw₀_x : w₀ x₀ = WH := by simp [w₀, substWeight, WH, wH]
  have hw₀_ne : ∀ u : {u : V₀ // u ≠ x₀}, w₀ u.1 = w (Sum.inl u) := fun u => by
    simp [w₀, substWeight, u.2]
  have hout_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ y ∈ outN D (Sum.inl u), w y) = ∑ y ∈ outN D₀ u.1, w₀ y := by
    intro u
    rw [sum_outN_eq D, sum_outN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ u.1 v then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases hux : D₀ u.1 x₀
      · simp [hux, hw₀_x, WH, wH]
      · simp [hux]
  have hout_inr : ∀ a : U,
      (∑ y ∈ outN D (Sum.inr a), w y) =
        (∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b := by
    intro a
    rw [sum_outN_eq D, sum_outN_eq D₀, sum_outN_eq H, Fintype.sum_sum_type]
    dsimp only [D, substAdj]
    congr 1
    rw [← sum_ne_add_at x₀ (fun v => if D₀ x₀ v then w₀ v else 0)]
    simp only [hirr_x₀, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  have hW_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, w u) = ∑ v : V₀, w₀ v := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ w₀, hw₀_x]
    congr 1
    refine Finset.sum_congr rfl fun u _ => (hw₀_ne u).symm
  have hW2_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (w u) ^ 2) =
      (∑ v : V₀, (w₀ v) ^ 2) - WH ^ 2 + ∑ a : U, (wH a) ^ 2 := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ (fun v => (w₀ v) ^ 2), hw₀_x]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (w (Sum.inl u)) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (w₀ u.1) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hw₀_ne u]
    rw [h1]; dsimp only [wH]; ring
  have hsq_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
      (∑ v : V₀, (t - (q : ℝ) * ∑ y ∈ outN D₀ v, w₀ y) ^ 2) -
      (t - (q : ℝ) * ∑ y ∈ outN D₀ x₀, w₀ y) ^ 2 +
      ∑ a : U, ((t - (q : ℝ) * ∑ y ∈ outN D₀ x₀, w₀ y) - (q : ℝ) * ∑ b ∈ outN H a, wH b) ^ 2 := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ (fun v => (t - (q : ℝ) * ∑ y ∈ outN D₀ v, w₀ y) ^ 2)]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (t - (q : ℝ) * ∑ v ∈ outN D (Sum.inl u), w v) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (t - (q : ℝ) * ∑ y ∈ outN D₀ u.1, w₀ y) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hout_inl u]
    have h2 : (∑ a : U, (t - (q : ℝ) * ∑ v ∈ outN D (Sum.inr a), w v) ^ 2) =
        ∑ a : U, ((t - (q : ℝ) * ∑ y ∈ outN D₀ x₀, w₀ y) - (q : ℝ) * ∑ b ∈ outN H a, wH b) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [hout_inr a]; ring
    rw [h1, h2]; ring
  unfold normUsqShift
  change (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
      (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, w u) ^ 2 - (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (w u) ^ 2) = _
  rw [hsq_eq, hW_eq, hW2_eq]
  dsimp only [w₀, wH, WH]
  ring

/-- **Unconditional All-`q` Tight Cycle Theorem for `normUsqShift`:**
    On the directed `(q + 1)`-cycle `C_{q+1}` (for EVERY `q ≥ 1`), `0 ≤ normUsqShift q C_{q+1} w t`
    for ALL signed `w : Fin (q + 1) → ℝ` and ALL `t : ℝ`. -/
theorem normUsqShift_cycle_q_plus_one {q : ℕ} (hq : 1 ≤ q) (w : Fin (q + 1) → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q (fun i j : Fin (q + 1) => j = ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩) w t := by
  let succF : Fin (q + 1) → Fin (q + 1) :=
    fun i => ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
  let C : Fin (q + 1) → Fin (q + 1) → Prop := fun i j => j = succF i
  have hbij : Function.Bijective succF := by
    refine (Fintype.bijective_iff_injective_and_card succF).mpr ⟨?_, rfl⟩
    intro i j hij
    have hv : (i.val + 1) % (q + 1) = (j.val + 1) % (q + 1) := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val + 1 < q + 1 <;> by_cases hj : j.val + 1 < q + 1
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
    · have hj' : j.val + 1 = q + 1 := by omega
      rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
    · have hi' : i.val + 1 = q + 1 := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
    · omega
  have hout : ∀ i : Fin (q + 1), (∑ v ∈ outN C i, w v) = w (succF i) := fun i => by
    have hset : outN C i = {succF i} := by
      ext j; simp [outN, C]
    rw [hset, Finset.sum_singleton]
  have hsum_w : (∑ i : Fin (q + 1), w (succF i)) = ∑ i : Fin (q + 1), w i :=
    Fintype.sum_bijective succF hbij _ _ (fun _ => rfl)
  have hsum_w2 : (∑ i : Fin (q + 1), (w (succF i)) ^ 2) = ∑ i : Fin (q + 1), (w i) ^ 2 :=
    Fintype.sum_bijective succF hbij _ _ (fun _ => rfl)
  let W : ℝ := ∑ i : Fin (q + 1), w i
  let S2 : ℝ := ∑ i : Fin (q + 1), (w i) ^ 2
  have hexpand : normUsqShift q C w t =
      (q : ℝ) * (t - W) ^ 2 + ((q : ℝ) - 1) * (((q : ℝ) + 1) * S2 - W ^ 2) := by
    unfold normUsqShift
    simp_rw [hout]
    have hsq : (∑ i : Fin (q + 1), (t - (q : ℝ) * w (succF i)) ^ 2) =
        ((q : ℝ) + 1) * t ^ 2 - 2 * (q : ℝ) * t * W + (q : ℝ) ^ 2 * S2 := by
      have hterm : ∀ i : Fin (q + 1),
          (t - (q : ℝ) * w (succF i)) ^ 2 =
            t ^ 2 - (2 * (q : ℝ) * t) * w (succF i) + (q : ℝ) ^ 2 * (w (succF i)) ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_w, hsum_w2]
      push_cast
      dsimp only [W, S2]
    rw [hsq]
    dsimp only [W, S2]
    ring
  rw [hexpand]
  have hcs : W ^ 2 ≤ ((q : ℝ) + 1) * S2 := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1), (w i - w j) ^ 2) =
        2 * (((q : ℝ) + 1) * S2 - W ^ 2) := by
      have hexp : ∀ i j : Fin (q + 1), (w i - w j) ^ 2 = (w i) ^ 2 - (2 * w i) * w j + (w j) ^ 2 :=
        fun i j => by ring
      have hcross : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1), (2 * w i) * w j) = 2 * W ^ 2 := by
        simp_rw [← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [W]
        ring
      have h1 : (∑ i : Fin (q + 1), ∑ _j : Fin (q + 1), (w i) ^ 2) = ((q : ℝ) + 1) * S2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
        rfl
      have h2 : (∑ _i : Fin (q + 1), ∑ j : Fin (q + 1), (w j) ^ 2) = ((q : ℝ) + 1) * S2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        rfl
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h1, h2, hcross]
      ring
    linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith [sq_nonneg (t - W)]

/-- **Exact `q = 3` Unification Identity (`QBQ` / `NORM-USQ(3)` ↔ `mquad`):**
    On EVERY 3-free digraph `D` and EVERY `w : V → ℝ` (with `W = ∑ w_v` and `R(u,v)` the
    distance-`≥ 3` non-edges),
    `normUsqShift 3 D w W = 2 wᵀ (N₂ - A) w + 2 wᵀ R w + ∑_u ((N₂ - 2A + Aᵀ + R) w)_u²`. -/
theorem normUsq_q3_eq_mquad_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3) (w : V → ℝ) :
    let W : ℝ := ∑ v : V, w v
    let R : V → V → Prop := fun u v => u ≠ v ∧ ¬ D u v ∧ ¬ D v u ∧ v ∉ exactSecondN D u
    normUsqShift 3 D w W =
      2 * (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
      2 * (∑ u : V, ∑ v ∈ outN D u, w u * w v) +
      2 * (∑ u : V, ∑ v : V, haveI := Classical.propDecidable (R u v); if R u v then w u * w v else 0) +
      ∑ u : V, ((∑ v ∈ exactSecondN D u, w v) - 2 * (∑ v ∈ outN D u, w v) +
        (∑ v ∈ inN D u, w v) +
        (∑ v : V, haveI := Classical.propDecidable (R u v); if R u v then w v else 0)) ^ 2 := by
  classical
  intro W R
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨v, h1, u, h2, rfl⟩
  have hno3 : ∀ u v z : V, D u z → D z v → ¬ D v u := fun u v z h1 h2 h3 =>
    hf 3 (by decide) (by decide) u ⟨z, h1, v, h2, u, h3, rfl⟩
  -- Pointwise partition of `J = I + A + Aᵀ + N₂ + R` on any 3-free digraph
  have hpart : ∀ u : V,
      W - 3 * (∑ v ∈ outN D u, w v) =
        w u + ((∑ v ∈ exactSecondN D u, w v) - 2 * (∑ v ∈ outN D u, w v) +
          (∑ v ∈ inN D u, w v) + (∑ v : V, if R u v then w v else 0)) := by
    intro u
    have hW : W = w u + (∑ v ∈ outN D u, w v) + (∑ v ∈ inN D u, w v) +
        (∑ v ∈ exactSecondN D u, w v) + (∑ v : V, if R u v then w v else 0) := by
      have h1 : (∑ v ∈ outN D u, w v) = ∑ v : V, if D u v then w v else 0 := sum_outN_eq D u w
      have h2 : (∑ v ∈ inN D u, w v) = ∑ v : V, if D v u then w v else 0 := sum_inN_eq D u w
      have h3 : (∑ v ∈ exactSecondN D u, w v) = ∑ v : V, if v ∈ exactSecondN D u then w v else 0 := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
      have h0 : w u = ∑ v : V, if u = v then w v else 0 := by simp
      rw [h0, h1, h2, h3]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · subst huv
        have hnot2 : u ∉ exactSecondN D u := fun h => (mem_exactSecondN.mp h).1 rfl
        simp [hirr u, hnot2, R]
      · by_cases hduv : D u v
        · have hnot2 : v ∉ exactSecondN D u := fun h => (mem_exactSecondN.mp h).2.1 hduv
          simp [huv, hduv, hasym u v hduv, hnot2, R]
        · by_cases hdvu : D v u
          · have hnot2 : v ∉ exactSecondN D u := fun h => by
              obtain ⟨_, _, z, huz, hzv⟩ := mem_exactSecondN.mp h
              exact hno3 u v z huz hzv hdvu
            simp [huv, hduv, hdvu, hnot2, R]
          · by_cases hn2 : v ∈ exactSecondN D u
            · simp [huv, hduv, hdvu, hn2, R]
            · simp [huv, hduv, hdvu, hn2, R]
    linarith
  let g : V → ℝ := fun u =>
    (∑ v ∈ exactSecondN D u, w v) - 2 * (∑ v ∈ outN D u, w v) +
      (∑ v ∈ inN D u, w v) + (∑ v : V, if R u v then w v else 0)
  have hnorm : normUsqShift 3 D w W =
      2 * (∑ u : V, w u * g u) + ∑ u : V, (g u) ^ 2 := by
    unfold normUsqShift
    have hsq : ∀ u : V, (W - (3 : ℕ) * ∑ v ∈ outN D u, w v) ^ 2 =
        (w u) ^ 2 + 2 * (w u * g u) + (g u) ^ 2 := fun u => by
      have hp := hpart u
      push_cast
      rw [hp]
      dsimp only [g]
      ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hnorm]
  have hwg : (∑ u : V, w u * g u) =
      (∑ u : V, ∑ v ∈ exactSecondN D u, w u * w v) -
      (∑ u : V, ∑ v ∈ outN D u, w u * w v) +
      (∑ u : V, ∑ v : V, if R u v then w u * w v else 0) := by
    have hskew : (∑ u : V, w u * ((∑ v ∈ outN D u, w v) - ∑ v ∈ inN D u, w v)) = 0 :=
      sum_weight_mul_score_eq_zero D w
    have hmul_out : ∀ u : V, w u * ∑ v ∈ outN D u, w v = ∑ v ∈ outN D u, w u * w v :=
      fun u => Finset.mul_sum _ _ _
    have hmul_n2 : ∀ u : V, w u * ∑ v ∈ exactSecondN D u, w v = ∑ v ∈ exactSecondN D u, w u * w v :=
      fun u => Finset.mul_sum _ _ _
    have hmul_R : ∀ u : V, w u * (∑ v : V, if R u v then w v else 0) =
        ∑ v : V, if R u v then w u * w v else 0 := fun u => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hterm : ∀ u : V, w u * g u =
        (∑ v ∈ exactSecondN D u, w u * w v) -
        (∑ v ∈ outN D u, w u * w v) -
        w u * ((∑ v ∈ outN D u, w v) - ∑ v ∈ inN D u, w v) +
        (∑ v : V, if R u v then w u * w v else 0) := fun u => by
      dsimp only [g]
      rw [← hmul_n2 u, ← hmul_out u, ← hmul_R u]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  rw [hwg]
  dsimp only [g]
  ring

/-! ### Part 15: Complete `Φ₂ ≥ 0` (All Oriented Graphs, All Shifts), Out-Closed / Strong-Connectivity Reduction, Extremal Rigidity, and All-Cycle Closure

Formalizes:
1. `normUsqShift_q2_nonneg`: unconditional `Φ₂(D, w, t) ≥ 0` for EVERY oriented graph `D`,
   EVERY `w ≥ 0`, and EVERY `t ∈ ℝ` (3-case elementary proof: `t ≤ 0`, `t ≥ W` via non-edge
   skew identity, and `0 < t < W` via Cauchy–Schwarz).
2. `normUsqShift_support_monotone` & `normUsqShift_outClosed_ge`: support monotonicity and
   out-closed reduction (hence any minimum-order counterexample is strongly connected and
   strictly supported).
3. `normUsqShift_extremal_diregular`, `posNormUsq_extremal_diregular`,
   `normUsqShift_extremal_spectral_gap`, `posNormUsq_extremal_spectral_gap`: extremal rigidity
   on `n = qr + 1` vertices (`Φ_q ≥ 0` — and even clipped `POS-NORM-USQ(q)` — forces every
   out-regular extremal `q`-free digraph to be `r`-diregular and satisfy `‖Ax‖₂ ≥ ‖x‖₂/q`
   for all `x ⊥ 1`).
4. `normUsqShift_cycle_ge`, `normUsqShift_arc2`, `normUsqShift_empty`: all directed `m`-cycles
   with `m ≥ q + 1`, plus modular-substitution base cases. -/


/-- **Universal All-`q` Density-Window Theorem for `normUsqShift`:**
    For EVERY `q`, EVERY nonempty digraph `D`, EVERY `w ≥ 0`, and EVERY `t ∈ ℝ`,
    if `q * wᵀ A w ≤ W² - ∑ w_u²`, then `0 ≤ normUsqShift q D w t`.
    At `q = 2`, this holds unconditionally for every oriented graph (`Φ₂ ≥ 0`);
    at `q = 3` on a 3-free digraph, the hypothesis is literally weighted Conjecture E
    with distance-`≥ 3` pairs included (`wᵀ A w ≤ wᵀ (N₂ + R) w`). -/
theorem normUsqShift_of_weighted_arc_le {V : Type*} [Fintype V] [Nonempty V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ)
    (harc : (q : ℝ) * (∑ u : V, w u * ∑ v ∈ outN D u, w v) ≤
      (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) :
    0 ≤ normUsqShift q D w t := by
  let W : ℝ := ∑ u : V, w u
  let S2 : ℝ := ∑ u : V, (w u) ^ 2
  have hS2_le : S2 ≤ W ^ 2 := sum_sq_le_sq_sum_of_nonneg w hw
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun u _ => hw u
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun u _ => sq_nonneg (w u)
  -- Case 1: `t ≤ 0`
  by_cases ht0 : t ≤ 0
  · have hterm : ∀ u : V, t ^ 2 ≤ (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := fun u => by
      have hout_nn : 0 ≤ ∑ v ∈ outN D u, w v := Finset.sum_nonneg fun v _ => hw v
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
      have hqa : 0 ≤ (q : ℝ) * ∑ v ∈ outN D u, w v := mul_nonneg hq_nn hout_nn
      nlinarith only [ht0, hqa]
    let v0 : V := Classical.arbitrary V
    have hsum : t ^ 2 ≤ ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 :=
      le_trans (hterm v0)
        (Finset.single_le_sum (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)
          (fun u _ => sq_nonneg _) (Finset.mem_univ v0))
    unfold normUsqShift
    change 0 ≤ (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 + W ^ 2 - S2
    linarith
  push Not at ht0
  -- Case 2: `W ≤ t`
  by_cases htW : W ≤ t
  · let c : ℝ := t - W
    have hc : 0 ≤ c := by dsimp only [c]; linarith
    let g : V → ℝ := fun u => W - w u - (q : ℝ) * ∑ v ∈ outN D u, w v
    have hrew : ∀ u : V, t - (q : ℝ) * ∑ v ∈ outN D u, w v = w u + (g u + c) := fun u => by
      dsimp only [c, g]; ring
    have hwg : (∑ u : V, w u * g u) = W ^ 2 - S2 - (q : ℝ) * ∑ u : V, w u * ∑ v ∈ outN D u, w v := by
      have hterm : ∀ u : V, w u * g u = W * w u - (w u) ^ 2 - (q : ℝ) * (w u * ∑ v ∈ outN D u, w v) :=
        fun u => by dsimp only [g]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change W * W - S2 - _ = _
      ring
    have hwg_nn : 0 ≤ ∑ u : V, w u * g u := by rw [hwg]; linarith
    have hid : normUsqShift q D w t =
        2 * (∑ u : V, w u * g u) + (∑ u : V, (g u + c) ^ 2) - c ^ 2 := by
      unfold normUsqShift
      have hsq : ∀ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 =
          (w u) ^ 2 + 2 * (w u * g u) + 2 * c * w u + (g u + c) ^ 2 := fun u => by
        rw [hrew u]; ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (S2 + 2 * ∑ u : V, w u * g u + 2 * c * W + ∑ u : V, (g u + c) ^ 2) -
          t ^ 2 + W ^ 2 - S2 = _
      have ht_eq : t = W + c := by dsimp only [c]; ring
      rw [ht_eq]
      ring
    have hex : ∃ j : V, c ^ 2 ≤ (g j + c) ^ 2 := by
      by_contra hno
      push Not at hno
      have hneg : ∀ u : V, g u < 0 := by
        intro u
        by_contra hu
        push Not at hu
        have : c ^ 2 ≤ (g u + c) ^ 2 := by nlinarith only [hc, hu]
        exact (hno u).not_ge this
      have hw0 : ∀ u : V, w u = 0 := by
        intro u
        by_contra hu
        have hwp : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hu)
        have hlt : (∑ v : V, w v * g v) < 0 := by
          refine (Finset.sum_lt_sum (s := Finset.univ)
            (f := fun v => w v * g v) (g := fun _ => (0 : ℝ))
            (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hw v) (hneg v).le)
            ⟨u, Finset.mem_univ u, mul_neg_of_pos_of_neg hwp (hneg u)⟩).trans_eq (by simp)
        linarith
      let v0 : V := Classical.arbitrary V
      have hg0 : g v0 = 0 := by
        dsimp only [g, W]
        simp [hw0]
      linarith [hneg v0]
    obtain ⟨j, hj⟩ := hex
    have hsum_gc : c ^ 2 ≤ ∑ u : V, (g u + c) ^ 2 :=
      le_trans hj (Finset.single_le_sum (fun u _ => sq_nonneg (g u + c)) (Finset.mem_univ j))
    rw [hid]
    linarith
  -- Case 3: `0 < t < W`
  push Not at htW
  by_cases hgap : S2 ≤ W ^ 2 - t ^ 2
  · unfold normUsqShift
    have hsq_nn : 0 ≤ ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    change 0 ≤ (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 + W ^ 2 - S2
    linarith
  push Not at hgap
  have hW2t2_pos : 0 < W ^ 2 - t ^ 2 := by nlinarith only [ht0, htW]
  have hS2_pos : 0 < S2 := by linarith
  have hdot : S2 - W * (W - t) ≤ ∑ u : V, w u * (t - (q : ℝ) * ∑ v ∈ outN D u, w v) := by
    have hterm : ∀ u : V, w u * (t - (q : ℝ) * ∑ v ∈ outN D u, w v) =
        t * w u - (q : ℝ) * (w u * ∑ v ∈ outN D u, w v) := fun u => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change S2 - W * (W - t) ≤ t * W - (q : ℝ) * ∑ u : V, w u * ∑ v ∈ outN D u, w v
    linarith
  have hlhs_pos : 0 < S2 - W * (W - t) := by nlinarith only [ht0, htW, hgap]
  have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq w (fun u => t - (q : ℝ) * ∑ v ∈ outN D u, w v)
  have hsq_le : (S2 - W * (W - t)) ^ 2 ≤
      (∑ u : V, w u * (t - (q : ℝ) * ∑ v ∈ outN D u, w v)) ^ 2 := by
    nlinarith only [hlhs_pos, hdot]
  have halg : (S2 - W * (W - t)) ^ 2 =
      S2 * (S2 - (W ^ 2 - t ^ 2)) + (W - t) ^ 2 * (W ^ 2 - S2) := by ring
  have hextra : 0 ≤ (W - t) ^ 2 * (W ^ 2 - S2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hprod_le : S2 * (S2 - (W ^ 2 - t ^ 2)) ≤
      S2 * (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) := by
    linarith
  have hfinal : S2 - (W ^ 2 - t ^ 2) ≤ ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
    nlinarith only [hS2_pos, hprod_le]
  unfold normUsqShift
  change 0 ≤ (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 + W ^ 2 - S2
  linarith

/-- **Complete Unconditional `Φ₂ ≥ 0` (All Oriented Graphs, All `w ≥ 0`, All `t ∈ ℝ`):**
    Immediate corollary of `normUsqShift_of_weighted_arc_le` since every oriented graph satisfies
    `2 wᵀ A w ≤ W² - ∑ w_u²`. -/
theorem normUsqShift_q2_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    0 ≤ normUsqShift 2 D w t := by
  classical
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨v, h1, u, h2, rfl⟩
  refine normUsqShift_of_weighted_arc_le 2 D w hw t ?_
  have hskew := sum_weight_mul_score_eq_zero D w
  have hin_eq : (∑ u : V, w u * ∑ v ∈ inN D u, w v) = ∑ u : V, w u * ∑ v ∈ outN D u, w v := by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hskew
    linarith
  have hpart : ∀ u : V, w u + (∑ v ∈ outN D u, w v) + (∑ v ∈ inN D u, w v) ≤ ∑ v : V, w v := by
    intro u
    have h1 : (∑ v ∈ outN D u, w v) = ∑ v : V, if D u v then w v else 0 := sum_outN_eq D u w
    have h2 : (∑ v ∈ inN D u, w v) = ∑ v : V, if D v u then w v else 0 := sum_inN_eq D u w
    have h0 : w u = ∑ v : V, if u = v then w v else 0 := by simp
    rw [h0, h1, h2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp [hirr u]
    · by_cases hduv : D u v
      · simp [huv, hduv, hasym u v hduv]
      · by_cases hdvu : D v u
        · simp [huv, hduv, hdvu]
        · simp [huv, hduv, hdvu, hw v]
  have hmul : (∑ u : V, (w u) ^ 2) + (∑ u : V, w u * ∑ v ∈ outN D u, w v) +
      (∑ u : V, w u * ∑ v ∈ inN D u, w v) ≤ (∑ u : V, w u) ^ 2 := by
    have hW2 : (∑ u : V, w u) ^ 2 = ∑ u : V, w u * (∑ v : V, w v) := by
      rw [← Finset.sum_mul, sq]
    rw [hW2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hle := mul_le_mul_of_nonneg_left (hpart u) (hw u)
    linarith [sq (w u)]
  push_cast
  linarith

/-- **Exact `q = 3` Conjecture-E Corridor for `Φ₃`:**
    On ANY 3-free digraph `D`, whenever weighted Conjecture E `wᵀ A w ≤ wᵀ N₂ w` holds,
    `0 ≤ normUsqShift 3 D w t` for EVERY `t ∈ ℝ`. -/
theorem normUsqShift_q3_of_weighted_conjE {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ)
    (hE : (∑ u : V, w u * ∑ v ∈ outN D u, w v) ≤ ∑ u : V, w u * ∑ v ∈ exactSecondN D u, w v) :
    0 ≤ normUsqShift 3 D w t := by
  classical
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨v, h1, u, h2, rfl⟩
  have hno3 : ∀ u v z : V, D u z → D z v → ¬ D v u := fun u v z h1 h2 h3 =>
    hf 3 (by decide) (by decide) u ⟨z, h1, v, h2, u, h3, rfl⟩
  refine normUsqShift_of_weighted_arc_le 3 D w hw t ?_
  have hskew := sum_weight_mul_score_eq_zero D w
  have hin_eq : (∑ u : V, w u * ∑ v ∈ inN D u, w v) = ∑ u : V, w u * ∑ v ∈ outN D u, w v := by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hskew
    linarith
  have hpart : ∀ u : V, w u + (∑ v ∈ outN D u, w v) + (∑ v ∈ inN D u, w v) +
      (∑ v ∈ exactSecondN D u, w v) ≤ ∑ v : V, w v := by
    intro u
    have h1 : (∑ v ∈ outN D u, w v) = ∑ v : V, if D u v then w v else 0 := sum_outN_eq D u w
    have h2 : (∑ v ∈ inN D u, w v) = ∑ v : V, if D v u then w v else 0 := sum_inN_eq D u w
    have h3 : (∑ v ∈ exactSecondN D u, w v) = ∑ v : V, if v ∈ exactSecondN D u then w v else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext v; simp
    have h0 : w u = ∑ v : V, if u = v then w v else 0 := by simp
    rw [h0, h1, h2, h3]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      have hnot2 : u ∉ exactSecondN D u := fun h => (mem_exactSecondN.mp h).1 rfl
      simp [hirr u, hnot2]
    · by_cases hduv : D u v
      · have hnot2 : v ∉ exactSecondN D u := fun h => (mem_exactSecondN.mp h).2.1 hduv
        simp [huv, hduv, hasym u v hduv, hnot2]
      · by_cases hdvu : D v u
        · have hnot2 : v ∉ exactSecondN D u := fun h => by
            obtain ⟨_, _, z, huz, hzv⟩ := mem_exactSecondN.mp h
            exact hno3 u v z huz hzv hdvu
          simp [huv, hduv, hdvu, hnot2]
        · by_cases hn2 : v ∈ exactSecondN D u
          · simp [huv, hduv, hdvu, hn2]
          · simp [huv, hduv, hdvu, hn2, hw v]
  have hmul : (∑ u : V, (w u) ^ 2) + (∑ u : V, w u * ∑ v ∈ outN D u, w v) +
      (∑ u : V, w u * ∑ v ∈ inN D u, w v) + (∑ u : V, w u * ∑ v ∈ exactSecondN D u, w v) ≤
      (∑ u : V, w u) ^ 2 := by
    have hW2 : (∑ u : V, w u) ^ 2 = ∑ u : V, w u * (∑ v : V, w v) := by
      rw [← Finset.sum_mul, sq]
    rw [hW2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hle := mul_le_mul_of_nonneg_left (hpart u) (hw u)
    linarith [sq (w u)]
  push_cast
  linarith

/-- **Support Monotonicity of `normUsqShift`:**
    If `w` vanishes outside `S`, then `normUsqShift q D[S] (w|_S) t ≤ normUsqShift q D w t`.
    Hence any minimum-order counterexample to `Φ_q ≥ 0` has strictly positive weights everywhere. -/
theorem normUsqShift_support_monotone {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (w : V → ℝ) (hsupp : ∀ v, v ∉ S → w v = 0) (t : ℝ) :
    normUsqShift q (fun u v : {x // x ∈ S} => D u.1 v.1) (fun u => w u.1) t ≤
      normUsqShift q D w t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u v => D u.1 v.1
  let ws : {x // x ∈ S} → ℝ := fun u => w u.1
  have hsum_sub : ∀ f : V → ℝ, (∀ v, v ∉ S → f v = 0) →
      (∑ u : {x // x ∈ S}, f u.1) = ∑ v : V, f v := by
    intro f hf
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := f)]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hvS
    exact hf v hvS
  have hW_eq : (∑ u : {x // x ∈ S}, ws u) = ∑ v : V, w v := hsum_sub w hsupp
  have hW2_eq : (∑ u : {x // x ∈ S}, (ws u) ^ 2) = ∑ v : V, (w v) ^ 2 :=
    hsum_sub (fun v => (w v) ^ 2) (fun v hv => by simp [hsupp v hv])
  have hout_eq : ∀ u : {x // x ∈ S}, (∑ v ∈ outN Ds u, ws v) = ∑ v ∈ outN D u.1, w v := fun u => by
    rw [sum_outN_eq Ds, sum_outN_eq D]
    exact hsum_sub (fun v => if D u.1 v then w v else 0) (fun v hv => by simp [hsupp v hv])
  have hsq_le : (∑ u : {x // x ∈ S}, (t - (q : ℝ) * ∑ v ∈ outN Ds u, ws v) ^ 2) ≤
      ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  unfold normUsqShift
  change (∑ u : {x // x ∈ S}, (t - (q : ℝ) * ∑ v ∈ outN Ds u, ws v) ^ 2) - t ^ 2 +
      (∑ u : {x // x ∈ S}, ws u) ^ 2 - (∑ u : {x // x ∈ S}, (ws u) ^ 2) ≤ _
  rw [hW_eq, hW2_eq]
  linarith

/-- **Out-Closed Reduction for `normUsqShift` (Lemma A2 ⇒ Strong Connectivity):**
    If `S ⊆ V` has no outgoing arcs (`u ∈ S → D u v → v ∈ S`), then for every `w ≥ 0` and `t ∈ ℝ`,
    `normUsqShift q D[S] (w|_S) t ≤ normUsqShift q D w t`.
    Thus any minimum-order counterexample to `Φ_q ≥ 0` is strongly connected. -/
theorem normUsqShift_outClosed_ge {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v, D u v → v ∈ S)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    normUsqShift q (fun u v : {x // x ∈ S} => D u.1 v.1) (fun u => w u.1) t ≤
      normUsqShift q D w t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u v => D u.1 v.1
  let ws : {x // x ∈ S} → ℝ := fun u => w u.1
  have hout_eq : ∀ u : {x // x ∈ S}, (∑ v ∈ outN Ds u, ws v) = ∑ v ∈ outN D u.1, w v := fun u => by
    rw [sum_outN_eq Ds, sum_outN_eq D]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun v => if D u.1 v then w v else 0)]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hvS
    have hnot : ¬ D u.1 v := fun huv => hvS (hclosed u.1 u.2 v huv)
    simp [hnot]
  have hsq_le : (∑ u : {x // x ∈ S}, (t - (q : ℝ) * ∑ v ∈ outN Ds u, ws v) ^ 2) ≤
      ∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  let WS : ℝ := ∑ u ∈ S, w u
  let WT : ℝ := ∑ u ∈ Finset.univ \ S, w u
  have hWS_eq : (∑ u : {x // x ∈ S}, ws u) = WS := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := w)]
  have hWS2_eq : (∑ u : {x // x ∈ S}, (ws u) ^ 2) = ∑ u ∈ S, (w u) ^ 2 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := fun u => (w u) ^ 2)]
  have hW_split : (∑ u : V, w u) = WS + WT := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]; dsimp only [WS, WT]; ring
  have hW2_split : (∑ u : V, (w u) ^ 2) = (∑ u ∈ S, (w u) ^ 2) + ∑ u ∈ Finset.univ \ S, (w u) ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]; ring
  have hWT_sq : (∑ u ∈ Finset.univ \ S, (w u) ^ 2) ≤ WT ^ 2 := by
    have hsq : WT ^ 2 = ∑ u ∈ Finset.univ \ S, ∑ v ∈ Finset.univ \ S, w u * w v := by
      dsimp only [WT]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    rw [hsq]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [sq]
    exact Finset.single_le_sum (fun v _ => mul_nonneg (hw u) (hw v)) hu
  have hWS_nn : 0 ≤ WS := Finset.sum_nonneg fun u _ => hw u
  have hWT_nn : 0 ≤ WT := Finset.sum_nonneg fun u _ => hw u
  unfold normUsqShift
  change (∑ u : {x // x ∈ S}, (t - (q : ℝ) * ∑ v ∈ outN Ds u, ws v) ^ 2) - t ^ 2 +
      (∑ u : {x // x ∈ S}, ws u) ^ 2 - (∑ u : {x // x ∈ S}, (ws u) ^ 2) ≤ _
  rw [hWS_eq, hWS2_eq, hW_split, hW2_split]
  have hprod : 0 ≤ 2 * WS * WT := mul_nonneg (mul_nonneg (by norm_num) hWS_nn) hWT_nn
  linarith [hsq_le, hWT_sq, hprod]

/-- Helper: double-sum identity `∑_u ∑_{v ∈ outN D u} f v = ∑_v d⁻(v) * f v`. -/
lemma sum_outN_eq_sum_inDeg_mul {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (f : V → ℝ) :
    (∑ u : V, ∑ v ∈ outN D u, f v) = ∑ v : V, ((inN D v).card : ℝ) * f v := by
  have h1 : ∀ u : V, (∑ v ∈ outN D u, f v) = ∑ v : V, if D u v then f v else 0 :=
    fun u => sum_outN_eq D u f
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h2 : (∑ u : V, if D u v then f v else 0) = ∑ _u ∈ inN D v, f v :=
    (sum_inN_eq D v (fun _ => f v)).symm
  rw [h2, Finset.sum_const, nsmul_eq_mul]

/-- **Extremal Rigidity Part 1 (for Clipped `POS-NORM-USQ(q)`):**
    If `D` is `r`-out-regular on `n = qr + 1` vertices (`q, r ≥ 1`) and satisfies clipped
    `POS-NORM-USQ(q)` for all `w ≥ 0`, then `D` MUST be strictly `r`-in-regular (`d⁻(v) = r` for all `v`).
    Equivalently, ANY non-in-regular `r`-out-regular `q`-free digraph on `qr + 1` vertices refutes
    BOTH clipped `POS-NORM-USQ(q)` AND unclipped `Φ_q ≥ 0` simultaneously. -/
theorem posNormUsq_extremal_diregular {q r : ℕ} (hq : 1 ≤ q)
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hout : ∀ u, (outN D u).card = r)
    (hpos : ∀ w : Fin (q * r + 1) → ℝ, (∀ v, 0 ≤ w v) →
      (∑ u, (w u) ^ 2) ≤
        ∑ u, (max ((∑ v, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2) :
    ∀ v, (inN D v).card = r := by
  let n : ℕ := q * r + 1
  let h : Fin (q * r + 1) → ℝ := fun v => ((inN D v).card : ℝ) - (r : ℝ)
  have hsum_in : (∑ v : Fin (q * r + 1), ((inN D v).card : ℝ)) = (n : ℝ) * (r : ℝ) := by
    have h1 := sum_outN_eq_sum_inDeg_mul D (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    simp_rw [hout] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1.symm
  have hsum_h : (∑ v : Fin (q * r + 1), h v) = 0 := by
    dsimp only [h]
    rw [Finset.sum_sub_distrib, hsum_in, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  let S : ℝ := ∑ v : Fin (q * r + 1), (h v) ^ 2
  have hS_zero : S = 0 := by
    by_contra hSne
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hSne)
    let Ah : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, h v
    have hsum_Ah : (∑ u : Fin (q * r + 1), Ah u) = S := by
      dsimp only [Ah]
      rw [sum_outN_eq_sum_inDeg_mul D h]
      have hterm : ∀ v : Fin (q * r + 1), ((inN D v).card : ℝ) * h v = (h v) ^ 2 + (r : ℝ) * h v := fun v => by
        dsimp only [h]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero]
      rfl
    let B : ℝ := 1 + (∑ v : Fin (q * r + 1), |h v|) + (q : ℝ) * (∑ u : Fin (q * r + 1), |Ah u|) +
      (q : ℝ) ^ 2 * (∑ u : Fin (q * r + 1), (Ah u) ^ 2)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hB_ge : 1 ≤ B := by
      have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ah u| :=
        mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [B]; linarith
    have hB_pos : 0 < B := by linarith
    let num : ℝ := min 1 ((q : ℝ) * S)
    have hnum_pos : 0 < num := lt_min zero_lt_one (mul_pos hq_pos hS_pos)
    let eps : ℝ := num / B
    have heps_pos : 0 < eps := div_pos hnum_pos hB_pos
    let w : Fin (q * r + 1) → ℝ := fun v => 1 + eps * h v
    have hw_nn : ∀ v : Fin (q * r + 1), 0 ≤ w v := fun v => by
      have hle1 : |h v| ≤ ∑ u : Fin (q * r + 1), |h u| :=
        Finset.single_le_sum (fun u _ => abs_nonneg (h u)) (Finset.mem_univ v)
      have hle2 : |h v| ≤ B := by
        have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ah u| :=
          mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        dsimp only [B]; linarith
      have hnum1 : num ≤ 1 := min_le_left _ _
      have habs : eps * |h v| ≤ 1 := by
        dsimp only [eps]
        rw [div_mul_eq_mul_div, div_le_one hB_pos]
        nlinarith only [hnum1, hle2, abs_nonneg (h v)]
      have hneg : -|h v| ≤ h v := neg_abs_le (h v)
      dsimp only [w]
      nlinarith only [heps_pos, habs, hneg]
    have hW : (∑ v : Fin (q * r + 1), w v) = (n : ℝ) := by
      dsimp only [w]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hAw : ∀ u : Fin (q * r + 1), (∑ v ∈ outN D u, w v) = (r : ℝ) + eps * Ah u := fun u => by
      dsimp only [w, Ah]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hout u]
    have hgap_nn : ∀ u : Fin (q * r + 1), 0 ≤ 1 - (q : ℝ) * eps * Ah u := fun u => by
      have hle1 : |Ah u| ≤ ∑ v : Fin (q * r + 1), |Ah v| :=
        Finset.single_le_sum (fun v _ => abs_nonneg (Ah v)) (Finset.mem_univ u)
      have hle2 : (q : ℝ) * |Ah u| ≤ B := by
        have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h2 : (q : ℝ) * |Ah u| ≤ (q : ℝ) * ∑ v : Fin (q * r + 1), |Ah v| :=
          mul_le_mul_of_nonneg_left hle1 hq_pos.le
        have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ v : Fin (q * r + 1), (Ah v) ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        dsimp only [B]; linarith
      have hnum1 : num ≤ 1 := min_le_left _ _
      have habs : (q : ℝ) * eps * |Ah u| ≤ 1 := by
        have hrew : (q : ℝ) * eps * |Ah u| = num * ((q : ℝ) * |Ah u|) / B := by
          dsimp only [eps]; ring
        rw [hrew, div_le_one hB_pos]
        have hqa_nn : 0 ≤ (q : ℝ) * |Ah u| := mul_nonneg hq_pos.le (abs_nonneg _)
        nlinarith only [hnum1, hle2, hqa_nn]
      have hle_abs : Ah u ≤ |Ah u| := le_abs_self (Ah u)
      have hqeps_nn : 0 ≤ (q : ℝ) * eps := mul_nonneg hq_pos.le heps_pos.le
      nlinarith only [hqeps_nn, habs, hle_abs]
    have hbound := hpos w hw_nn
    have hmax_eq : ∀ u : Fin (q * r + 1),
        max ((∑ v : Fin (q * r + 1), w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0 =
          1 - (q : ℝ) * eps * Ah u := fun u => by
      rw [hW, hAw u]
      have hn_cast : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by
        dsimp only [n]; push_cast; ring
      have heq : (n : ℝ) - (q : ℝ) * ((r : ℝ) + eps * Ah u) = 1 - (q : ℝ) * eps * Ah u := by
        rw [hn_cast]; ring
      rw [heq, max_eq_left (hgap_nn u)]
    simp_rw [hmax_eq] at hbound
    have hL : (∑ u : Fin (q * r + 1), (w u) ^ 2) = (n : ℝ) + eps ^ 2 * S := by
      have hterm : ∀ u : Fin (q * r + 1), (w u) ^ 2 = 1 + (2 * eps) * h u + eps ^ 2 * (h u) ^ 2 := fun u => by
        dsimp only [w]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rfl
    have hR : (∑ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ah u) ^ 2) =
        (n : ℝ) - 2 * (q : ℝ) * eps * S + eps ^ 2 * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2) := by
      have hterm : ∀ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ah u) ^ 2 =
          1 - (2 * (q : ℝ) * eps) * Ah u + (eps ^ 2 * (q : ℝ) ^ 2) * (Ah u) ^ 2 := fun u => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ah,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hL, hR] at hbound
    have hnum_qS : num ≤ (q : ℝ) * S := min_le_right _ _
    have hq2_le : (q : ℝ) ^ 2 * (∑ u : Fin (q * r + 1), (Ah u) ^ 2) ≤ B := by
      have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ah u| :=
        mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      dsimp only [B]; linarith
    have heps_q2 : eps * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2) ≤ (q : ℝ) * S := by
      dsimp only [eps]
      rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
      have hAh2_nn : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact mul_le_mul hnum_qS hq2_le hAh2_nn (mul_pos hq_pos hS_pos).le
    have hqS_pos : 0 < (q : ℝ) * S := mul_pos hq_pos hS_pos
    nlinarith only [hbound, heps_q2, heps_pos, hqS_pos, hS_pos]
  intro v
  have hv0 : (h v) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (h u))).mp hS_zero v (Finset.mem_univ v)
  have hv : h v = 0 := sq_eq_zero_iff.mp hv0
  have hcast : ((inN D v).card : ℝ) = (r : ℝ) := by dsimp only [h] at hv; linarith
  exact Nat.cast_injective hcast

/-- **Extremal Rigidity Part 1 (for `normUsqShift` / `Φ_q ≥ 0`):**
    If `0 ≤ normUsqShift q D w (∑ v, w v)` for all `w ≥ 0` on an `r`-out-regular digraph on
    `qr + 1` vertices (`q ≥ 1`), then `D` MUST be strictly `r`-in-regular. -/
theorem normUsqShift_extremal_diregular {q r : ℕ} (hq : 1 ≤ q)
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hout : ∀ u, (outN D u).card = r)
    (hphi : ∀ w : Fin (q * r + 1) → ℝ, (∀ v, 0 ≤ w v) →
      0 ≤ normUsqShift q D w (∑ v, w v)) :
    ∀ v, (inN D v).card = r := by
  let n : ℕ := q * r + 1
  let h : Fin (q * r + 1) → ℝ := fun v => ((inN D v).card : ℝ) - (r : ℝ)
  have hsum_in : (∑ v : Fin (q * r + 1), ((inN D v).card : ℝ)) = (n : ℝ) * (r : ℝ) := by
    have h1 := sum_outN_eq_sum_inDeg_mul D (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    simp_rw [hout] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1.symm
  have hsum_h : (∑ v : Fin (q * r + 1), h v) = 0 := by
    dsimp only [h]
    rw [Finset.sum_sub_distrib, hsum_in, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  let S : ℝ := ∑ v : Fin (q * r + 1), (h v) ^ 2
  have hS_zero : S = 0 := by
    by_contra hSne
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hSne)
    let Ah : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, h v
    have hsum_Ah : (∑ u : Fin (q * r + 1), Ah u) = S := by
      dsimp only [Ah]
      rw [sum_outN_eq_sum_inDeg_mul D h]
      have hterm : ∀ v : Fin (q * r + 1), ((inN D v).card : ℝ) * h v = (h v) ^ 2 + (r : ℝ) * h v := fun v => by
        dsimp only [h]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero]
      rfl
    let B : ℝ := 1 + (∑ v : Fin (q * r + 1), |h v|) + (q : ℝ) ^ 2 * (∑ u : Fin (q * r + 1), (Ah u) ^ 2)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hB_ge : 1 ≤ B := by
      have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [B]; linarith
    have hB_pos : 0 < B := by linarith
    let num : ℝ := min 1 ((q : ℝ) * S)
    have hnum_pos : 0 < num := lt_min zero_lt_one (mul_pos hq_pos hS_pos)
    let eps : ℝ := num / B
    have heps_pos : 0 < eps := div_pos hnum_pos hB_pos
    let w : Fin (q * r + 1) → ℝ := fun v => 1 + eps * h v
    have hw_nn : ∀ v : Fin (q * r + 1), 0 ≤ w v := fun v => by
      have hle1 : |h v| ≤ ∑ u : Fin (q * r + 1), |h u| :=
        Finset.single_le_sum (fun u _ => abs_nonneg (h u)) (Finset.mem_univ v)
      have hle2 : |h v| ≤ B := by
        have h3 : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        dsimp only [B]; linarith
      have hnum1 : num ≤ 1 := min_le_left _ _
      have habs : eps * |h v| ≤ 1 := by
        dsimp only [eps]
        rw [div_mul_eq_mul_div, div_le_one hB_pos]
        nlinarith only [hnum1, hle2, abs_nonneg (h v)]
      have hneg : -|h v| ≤ h v := neg_abs_le (h v)
      dsimp only [w]; nlinarith only [heps_pos, habs, hneg]
    have hW : (∑ v : Fin (q * r + 1), w v) = (n : ℝ) := by
      dsimp only [w]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hAw : ∀ u : Fin (q * r + 1), (∑ v ∈ outN D u, w v) = (r : ℝ) + eps * Ah u := fun u => by
      dsimp only [w, Ah]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hout u]
    have hbound := hphi w hw_nn
    unfold normUsqShift at hbound
    rw [hW] at hbound
    have hrew : ∀ u : Fin (q * r + 1), (n : ℝ) - (q : ℝ) * ∑ v ∈ outN D u, w v = 1 - (q : ℝ) * eps * Ah u := fun u => by
      rw [hAw u]
      have hn_cast : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by dsimp only [n]; push_cast; ring
      rw [hn_cast]; ring
    simp_rw [hrew] at hbound
    have hL : (∑ u : Fin (q * r + 1), (w u) ^ 2) = (n : ℝ) + eps ^ 2 * S := by
      have hterm : ∀ u : Fin (q * r + 1), (w u) ^ 2 = 1 + (2 * eps) * h u + eps ^ 2 * (h u) ^ 2 := fun u => by
        dsimp only [w]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rfl
    have hR : (∑ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ah u) ^ 2) =
        (n : ℝ) - 2 * (q : ℝ) * eps * S + eps ^ 2 * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2) := by
      have hterm : ∀ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ah u) ^ 2 =
          1 - (2 * (q : ℝ) * eps) * Ah u + (eps ^ 2 * (q : ℝ) ^ 2) * (Ah u) ^ 2 := fun u => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ah,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hL, hR] at hbound
    have hnum_qS : num ≤ (q : ℝ) * S := min_le_right _ _
    have hq2_le : (q : ℝ) ^ 2 * (∑ u : Fin (q * r + 1), (Ah u) ^ 2) ≤ B := by
      have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [B]; linarith
    have heps_q2 : eps * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2) ≤ (q : ℝ) * S := by
      dsimp only [eps]
      rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
      have hAh2_nn : 0 ≤ (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ah u) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact mul_le_mul hnum_qS hq2_le hAh2_nn (mul_pos hq_pos hS_pos).le
    have hqS_pos : 0 < (q : ℝ) * S := mul_pos hq_pos hS_pos
    nlinarith only [hbound, heps_q2, heps_pos, hqS_pos, hS_pos]
  intro v
  have hv0 : (h v) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (h u))).mp hS_zero v (Finset.mem_univ v)
  have hv : h v = 0 := sq_eq_zero_iff.mp hv0
  have hcast : ((inN D v).card : ℝ) = (r : ℝ) := by dsimp only [h] at hv; linarith
  exact Nat.cast_injective hcast

/-- **Extremal Rigidity Part 2 (Spectral Gap `‖Ax‖₂ ≥ ‖x‖₂/q` for `normUsqShift`):**
    On any `r`-diregular digraph `D` on `n = qr + 1` vertices satisfying `Φ_q ≥ 0` at `t = W`,
    every vector `x ⊥ 1` (`∑ x_v = 0`) satisfies `∑ x_v² ≤ q² ∑ (Ax)_u²`. -/
theorem normUsqShift_extremal_spectral_gap {q r : ℕ}
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (hphi : ∀ w : Fin (q * r + 1) → ℝ, (∀ v, 0 ≤ w v) →
      0 ≤ normUsqShift q D w (∑ v, w v))
    (x : Fin (q * r + 1) → ℝ) (hx_sum : (∑ v, x v) = 0) :
    (∑ v, (x v) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ u, (∑ v ∈ outN D u, x v) ^ 2 := by
  let n : ℕ := q * r + 1
  let B : ℝ := 1 + ∑ v : Fin (q * r + 1), |x v|
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ v : Fin (q * r + 1), |x v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [B]; linarith
  let eps : ℝ := 1 / B
  have heps_pos : 0 < eps := div_pos zero_lt_one hB_pos
  let w : Fin (q * r + 1) → ℝ := fun v => 1 + eps * x v
  have hw_nn : ∀ v : Fin (q * r + 1), 0 ≤ w v := fun v => by
    have hle1 : |x v| ≤ ∑ u : Fin (q * r + 1), |x u| :=
      Finset.single_le_sum (fun u _ => abs_nonneg (x u)) (Finset.mem_univ v)
    have hle2 : |x v| ≤ B := by dsimp only [B]; linarith
    have habs : eps * |x v| ≤ 1 := by
      dsimp only [eps]; rw [one_div_mul_eq_div, div_le_one hB_pos]; exact hle2
    have hneg : -|x v| ≤ x v := neg_abs_le (x v)
    dsimp only [w]; nlinarith only [heps_pos, habs, hneg]
  let Ax : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, x v
  have hsum_Ax : (∑ u : Fin (q * r + 1), Ax u) = 0 := by
    dsimp only [Ax]
    rw [sum_outN_eq_sum_inDeg_mul D x]
    have hconst : ∀ v : Fin (q * r + 1), ((inN D v).card : ℝ) * x v = (r : ℝ) * x v := fun v => by
      rw [(hreg v).2]
    simp_rw [hconst, ← Finset.mul_sum, hx_sum, mul_zero]
  have hW : (∑ v : Fin (q * r + 1), w v) = (n : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hAw : ∀ u : Fin (q * r + 1), (∑ v ∈ outN D u, w v) = (r : ℝ) + eps * Ax u := fun u => by
    dsimp only [w, Ax]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      (hreg u).1]
  have hbound := hphi w hw_nn
  unfold normUsqShift at hbound
  rw [hW] at hbound
  have hrew : ∀ u : Fin (q * r + 1), (n : ℝ) - (q : ℝ) * ∑ v ∈ outN D u, w v = 1 - (q : ℝ) * eps * Ax u := fun u => by
    rw [hAw u]
    have hn_cast : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by dsimp only [n]; push_cast; ring
    rw [hn_cast]; ring
  simp_rw [hrew] at hbound
  have hL : (∑ u : Fin (q * r + 1), (w u) ^ 2) = (n : ℝ) + eps ^ 2 * ∑ u : Fin (q * r + 1), (x u) ^ 2 := by
    have hterm : ∀ u : Fin (q * r + 1), (w u) ^ 2 = 1 + (2 * eps) * x u + eps ^ 2 * (x u) ^ 2 := fun u => by
      dsimp only [w]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  have hR : (∑ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ax u) ^ 2) =
      (n : ℝ) + eps ^ 2 * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ax u) ^ 2) := by
    have hterm : ∀ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ax u) ^ 2 =
        1 - (2 * (q : ℝ) * eps) * Ax u + (eps ^ 2 * (q : ℝ) ^ 2) * (Ax u) ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ax,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [hL, hR] at hbound
  have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps_pos
  nlinarith only [hbound, heps2]

/-- **Extremal Rigidity Part 2 (for Clipped `POS-NORM-USQ(q)`):**
    Same spectral gap `‖Ax‖₂ ≥ ‖x‖₂/q` follows even from clipped `POS-NORM-USQ(q)`. -/
theorem posNormUsq_extremal_spectral_gap {q r : ℕ}
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (hpos : ∀ w : Fin (q * r + 1) → ℝ, (∀ v, 0 ≤ w v) →
      (∑ u, (w u) ^ 2) ≤
        ∑ u, (max ((∑ v, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2)
    (x : Fin (q * r + 1) → ℝ) (hx_sum : (∑ v, x v) = 0) :
    (∑ v, (x v) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ u, (∑ v ∈ outN D u, x v) ^ 2 := by
  let n : ℕ := q * r + 1
  let Ax : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, x v
  let B : ℝ := 1 + (∑ v : Fin (q * r + 1), |x v|) + (q : ℝ) * (∑ u : Fin (q * r + 1), |Ax u|)
  have hB_pos : 0 < B := by
    have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |x v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ax u| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    dsimp only [B]; linarith
  let eps : ℝ := 1 / B
  have heps_pos : 0 < eps := div_pos zero_lt_one hB_pos
  let w : Fin (q * r + 1) → ℝ := fun v => 1 + eps * x v
  have hw_nn : ∀ v : Fin (q * r + 1), 0 ≤ w v := fun v => by
    have hle1 : |x v| ≤ ∑ u : Fin (q * r + 1), |x u| :=
      Finset.single_le_sum (fun u _ => abs_nonneg (x u)) (Finset.mem_univ v)
    have h2 : 0 ≤ (q : ℝ) * ∑ u : Fin (q * r + 1), |Ax u| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hle2 : |x v| ≤ B := by dsimp only [B]; linarith
    have habs : eps * |x v| ≤ 1 := by
      dsimp only [eps]; rw [one_div_mul_eq_div, div_le_one hB_pos]; exact hle2
    have hneg : -|x v| ≤ x v := neg_abs_le (x v)
    dsimp only [w]; nlinarith only [heps_pos, habs, hneg]
  have hsum_Ax : (∑ u : Fin (q * r + 1), Ax u) = 0 := by
    dsimp only [Ax]
    rw [sum_outN_eq_sum_inDeg_mul D x]
    have hconst : ∀ v : Fin (q * r + 1), ((inN D v).card : ℝ) * x v = (r : ℝ) * x v := fun v => by
      rw [(hreg v).2]
    simp_rw [hconst, ← Finset.mul_sum, hx_sum, mul_zero]
  have hW : (∑ v : Fin (q * r + 1), w v) = (n : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hAw : ∀ u : Fin (q * r + 1), (∑ v ∈ outN D u, w v) = (r : ℝ) + eps * Ax u := fun u => by
    dsimp only [w, Ax]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      (hreg u).1]
  have hgap_nn : ∀ u : Fin (q * r + 1), 0 ≤ 1 - (q : ℝ) * eps * Ax u := fun u => by
    have hle1 : |Ax u| ≤ ∑ v : Fin (q * r + 1), |Ax v| :=
      Finset.single_le_sum (fun v _ => abs_nonneg (Ax v)) (Finset.mem_univ u)
    have h1 : 0 ≤ ∑ v : Fin (q * r + 1), |x v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have h2 : (q : ℝ) * |Ax u| ≤ (q : ℝ) * ∑ v : Fin (q * r + 1), |Ax v| :=
      mul_le_mul_of_nonneg_left hle1 hq_nn
    have hle2 : (q : ℝ) * |Ax u| ≤ B := by dsimp only [B]; linarith
    have habs : (q : ℝ) * eps * |Ax u| ≤ 1 := by
      have hrew : (q : ℝ) * eps * |Ax u| = ((q : ℝ) * |Ax u|) / B := by
        dsimp only [eps]; ring
      rw [hrew, div_le_one hB_pos]; exact hle2
    have hle_abs : Ax u ≤ |Ax u| := le_abs_self (Ax u)
    have hqeps_nn : 0 ≤ (q : ℝ) * eps := mul_nonneg hq_nn heps_pos.le
    nlinarith only [hqeps_nn, habs, hle_abs]
  have hbound := hpos w hw_nn
  have hmax_eq : ∀ u : Fin (q * r + 1),
      max ((∑ v : Fin (q * r + 1), w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0 =
        1 - (q : ℝ) * eps * Ax u := fun u => by
    rw [hW, hAw u]
    have hn_cast : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by dsimp only [n]; push_cast; ring
    have heq : (n : ℝ) - (q : ℝ) * ((r : ℝ) + eps * Ax u) = 1 - (q : ℝ) * eps * Ax u := by
      rw [hn_cast]; ring
    rw [heq, max_eq_left (hgap_nn u)]
  simp_rw [hmax_eq] at hbound
  have hL : (∑ u : Fin (q * r + 1), (w u) ^ 2) = (n : ℝ) + eps ^ 2 * ∑ u : Fin (q * r + 1), (x u) ^ 2 := by
    have hterm : ∀ u : Fin (q * r + 1), (w u) ^ 2 = 1 + (2 * eps) * x u + eps ^ 2 * (x u) ^ 2 := fun u => by
      dsimp only [w]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  have hR : (∑ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ax u) ^ 2) =
      (n : ℝ) + eps ^ 2 * ((q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ax u) ^ 2) := by
    have hterm : ∀ u : Fin (q * r + 1), (1 - (q : ℝ) * eps * Ax u) ^ 2 =
        1 - (2 * (q : ℝ) * eps) * Ax u + (eps ^ 2 * (q : ℝ) ^ 2) * (Ax u) ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ax,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [hL, hR] at hbound
  have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps_pos
  nlinarith only [hbound, heps2]

/-- **Unconditional All-Cycle Closure for `normUsqShift` (Lemma A4):**
    For EVERY `q ≥ 1` and EVERY `m ≥ q + 1`, on the directed `m`-cycle `C_m`,
    `0 ≤ normUsqShift q C_m w t` for ALL signed `w : Fin m → ℝ` and ALL `t : ℝ`. -/
theorem normUsqShift_cycle_ge {q m : ℕ} (hq : 1 ≤ q) (hm : q + 1 ≤ m)
    (w : Fin m → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q (fun i j : Fin m => j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) w t := by
  let succF : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let C : Fin m → Fin m → Prop := fun i j => j = succF i
  have hbij : Function.Bijective succF := by
    refine (Fintype.bijective_iff_injective_and_card succF).mpr ⟨?_, rfl⟩
    intro i j hij
    have hv : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
    · have hj' : j.val + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
    · have hi' : i.val + 1 = m := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
    · omega
  have hout : ∀ i : Fin m, (∑ v ∈ outN C i, w v) = w (succF i) := fun i => by
    have hset : outN C i = {succF i} := by ext j; simp [outN, C]
    rw [hset, Finset.sum_singleton]
  have hsum_w : (∑ i : Fin m, w (succF i)) = ∑ i : Fin m, w i :=
    Fintype.sum_bijective succF hbij _ _ (fun _ => rfl)
  have hsum_w2 : (∑ i : Fin m, (w (succF i)) ^ 2) = ∑ i : Fin m, (w i) ^ 2 :=
    Fintype.sum_bijective succF hbij _ _ (fun _ => rfl)
  let W : ℝ := ∑ i : Fin m, w i
  let S2 : ℝ := ∑ i : Fin m, (w i) ^ 2
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hcs : W ^ 2 ≤ (m : ℝ) * S2 := by
    have h := sq_sum_mul_le_sum_sq_mul_sum_sq (fun _ : Fin m => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  have hphi_eq : ((m : ℝ) - 1) * normUsqShift q C w t =
      (((m : ℝ) - 1) * t - (q : ℝ) * W) ^ 2 +
      ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * S2 +
      (((m : ℝ) - 1) - (q : ℝ) ^ 2) * W ^ 2 := by
    unfold normUsqShift
    simp_rw [hout]
    have hsq : (∑ i : Fin m, (t - (q : ℝ) * w (succF i)) ^ 2) =
        (m : ℝ) * t ^ 2 - 2 * (q : ℝ) * t * W + (q : ℝ) ^ 2 * S2 := by
      have hterm : ∀ i : Fin m,
          (t - (q : ℝ) * w (succF i)) ^ 2 =
            t ^ 2 - (2 * (q : ℝ) * t) * w (succF i) + (q : ℝ) ^ 2 * (w (succF i)) ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_w, hsum_w2]
      rfl
    rw [hsq]
    change ((m : ℝ) - 1) * (((m : ℝ) * t ^ 2 - 2 * (q : ℝ) * t * W + (q : ℝ) ^ 2 * S2) -
        t ^ 2 + W ^ 2 - S2) = _
    ring
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmq : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hq2_nn : 0 ≤ (q : ℝ) ^ 2 - 1 := by nlinarith only [hq1]
  have hmul_nn : 0 ≤ (m : ℝ) * (((m : ℝ) - 1) * normUsqShift q C w t) := by
    rw [hphi_eq]
    have hstep1 : ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * W ^ 2 ≤
        (m : ℝ) * (((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * S2) := by
      have hc : 0 ≤ ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) := mul_nonneg hm1_pos.le hq2_nn
      have h1 : ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * W ^ 2 ≤
          ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * ((m : ℝ) * S2) := mul_le_mul_of_nonneg_left hcs hc
      linarith
    have hcomb : ((m : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * W ^ 2 +
        (m : ℝ) * ((((m : ℝ) - 1) - (q : ℝ) ^ 2) * W ^ 2) =
        (((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2) * W ^ 2 := by ring
    have hdiff_nn : 0 ≤ ((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2 := by nlinarith only [hq1, hmq]
    have hsq_nn : 0 ≤ (m : ℝ) * (((m : ℝ) - 1) * t - (q : ℝ) * W) ^ 2 :=
      mul_nonneg hm_pos.le (sq_nonneg _)
    have hW2_term : 0 ≤ (((m : ℝ) - 1) ^ 2 - (q : ℝ) ^ 2) * W ^ 2 :=
      mul_nonneg hdiff_nn (sq_nonneg W)
    linarith
  have hpos_prod : 0 < (m : ℝ) * ((m : ℝ) - 1) := mul_pos hm_pos hm1_pos
  nlinarith only [hpos_prod, hmul_nn]

/-- Base case: on the 2-vertex single arc `0 → 1`, `normUsqShift q = (t - q w 1)² + 2 w 0 w 1 ≥ 0`. -/
theorem normUsqShift_arc2 (q : ℕ) (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    0 ≤ normUsqShift q (fun i j : Fin 2 => i < j) w t := by
  have heq : normUsqShift q (fun i j : Fin 2 => i < j) w t =
      (t - (q : ℝ) * w 1) ^ 2 + 2 * (w 0 * w 1) := by
    unfold normUsqShift
    have ho0 : outN (fun a b : Fin 2 => a < b) 0 = {1} := by decide
    have ho1 : outN (fun a b : Fin 2 => a < b) 1 = ∅ := by decide
    simp [Fin.sum_univ_two, ho0, ho1]
    ring
  rw [heq]
  linarith [sq_nonneg (t - (q : ℝ) * w 1), mul_nonneg (hw 0) (hw 1)]

/-- Base case: on any edgeless digraph on a nonempty vertex set with `w ≥ 0`, `normUsqShift ≥ 0`. -/
theorem normUsqShift_empty {V : Type*} [Fintype V] [Nonempty V] (q : ℕ)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    0 ≤ normUsqShift q (fun _ _ : V => False) w t := by
  unfold normUsqShift
  have ho : ∀ u : V, outN (fun _ _ : V => False) u = ∅ := fun u => by ext v; simp [outN]
  simp only [ho, Finset.sum_empty, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hS2 : (∑ u : V, (w u) ^ 2) ≤ (∑ u : V, w u) ^ 2 := sum_sq_le_sq_sum_of_nonneg w hw
  nlinarith [sq_nonneg t]


/-! ### Part 17: Unification of `Φ_q` and `mSubMatForm`, Source-Padding Bridge,
    Contraction-`P` Master Theorem, Sink/DAG Closure, All-Shift Weak-Order `Ψ`,
    Separated Sullivan-2, and Direct `BCW(3)` / Eulerian `CH(3)` -/

/-- Helper: `matVec (adjMat D) w u = ∑ v ∈ outN D u, w v`. -/
private lemma matVec_adjMat_eq_sum_outN {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : V) :
    matVec (adjMat D) w u = ∑ v ∈ outN D u, w v := by
  rw [sum_outN_eq]
  dsimp only [matVec, adjMat]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

/-- **Exact Unification Identity (`normUsqShift` ↔ `mSubMatForm`):**
    For every `|V| ≥ 2`, every digraph `D`, every signed `w : V → ℝ`, and every `t ∈ ℝ`,
    `normUsqShift q D w t = mSubMatForm (adjMat D) q w + ((n - 1) t - q ∑ (Aw)_u)² / (n - 1)`.
    In particular, `min_{t ∈ ℝ} Φ_q(D, w, t) = mSubMatForm (adjMat D) q w`. -/
theorem normUsqShift_eq_mSubMatForm_add_sq {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    normUsqShift q D w t =
      mSubMatForm (adjMat D) q w +
      (((Fintype.card V : ℝ) - 1) * t - (q : ℝ) * ∑ u : V, ∑ v ∈ outN D u, w v) ^ 2 /
        ((Fintype.card V : ℝ) - 1) := by
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  unfold normUsqShift mSubMatForm
  simp_rw [matVec_adjMat_eq_sum_outN D w]
  have hsq : (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
      (Fintype.card V : ℝ) * t ^ 2 -
      2 * (q : ℝ) * t * (∑ u : V, ∑ v ∈ outN D u, w v) +
      (q : ℝ) ^ 2 * ∑ u : V, (∑ v ∈ outN D u, w v) ^ 2 := by
    have hterm : ∀ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 =
        t ^ 2 - (2 * (q : ℝ) * t) * (∑ v ∈ outN D u, w v) +
          (q : ℝ) ^ 2 * (∑ v ∈ outN D u, w v) ^ 2 := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsq]
  field_simp [hn1_ne]
  ring

/-- Immediate lower-bound corollary: `mSubMatForm (adjMat D) q w ≤ normUsqShift q D w t` for all `t`,
    with equality at `t* = q (∑ (Aw)_u) / (|V| - 1)`. -/
theorem mSubMatForm_le_normUsqShift {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    mSubMatForm (adjMat D) q w ≤ normUsqShift q D w t := by
  rw [normUsqShift_eq_mSubMatForm_add_sq hcard q D w t]
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hnn : 0 ≤ (((Fintype.card V : ℝ) - 1) * t - (q : ℝ) * ∑ u : V, ∑ v ∈ outN D u, w v) ^ 2 /
      ((Fintype.card V : ℝ) - 1) := div_nonneg (sq_nonneg _) hn1_pos.le
  linarith

/-- **Source-Padding Bridge (`t = W` Homogeneous Slice of `Φ_q` ⇒ Full Literal `CH`):**
    Even restricting `normUsqShift` to the `t = W` homogeneous slice at `w = 1` across all `q`-free
    digraphs implies `CH.CaccettaHaggkvistConjecture` (by padding any `n ≤ qr` counterexample with
    `qr - n` sources of out-degree `r`). -/
theorem literal_CH_of_normUsq_at_W
    (hslice : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
        IsQFree D q → 0 ≤ normUsqShift q D (fun _ => 1) (∑ _ : Fin m, (1 : ℝ))) :
    CH.CaccettaHaggkvistConjecture := by
  refine literal_CH_of_no_leastCounterexample ?_
  rintro q r n ⟨O⟩
  have hpinch := O.order_pinched
  have hq3 : 3 ≤ q := O.hq
  have hr2 : 2 ≤ r := hpinch.2.2.2
  have hn_le : n ≤ q * r := O.hnq
  have hq_mul : 3 * (r - 1) ≤ q * (r - 1) := Nat.mul_le_mul_right (r - 1) hq3
  have hr_lt_n : r < n := by omega
  have hqr_pos : 1 ≤ q * r := by nlinarith
  let D' : Fin (q * r) → Fin (q * r) → Prop := fun u v =>
    if hu : u.val < n then
      if hv : v.val < n then O.adjTrim ⟨u.val, hu⟩ ⟨v.val, hv⟩ else False
    else v.val < r
  have : DecidableRel D' := fun u v => by dsimp only [D']; infer_instance
  have htarget_lt : ∀ u v : Fin (q * r), D' u v → v.val < n := by
    intro u v huv
    dsimp only [D'] at huv
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte] at huv
      by_cases hv : v.val < n
      · exact hv
      · simp only [hv, ↓reduceDIte] at huv
    · simp only [hu, ↓reduceDIte] at huv
      omega
  have hwalk_end_lt : ∀ (k : ℕ) (u v : Fin (q * r)), 1 ≤ k → hasWalk D' k u v → v.val < n := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k ih =>
      intro u v _ ⟨w, huw, hwv⟩
      cases k with
      | zero =>
        change w = v at hwv
        subst hwv
        exact htarget_lt u w huw
      | succ k =>
        exact ih w v (by omega) hwv
  have hwalk_proj : ∀ (k : ℕ) (u v : Fin (q * r)) (hu : u.val < n) (hv : v.val < n),
      hasWalk D' k u v → hasWalk O.adjTrim k ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
    intro k
    induction k with
    | zero =>
      intro u v hu hv hw
      change u = v at hw
      subst hw
      rfl
    | succ k ih =>
      intro u v hu hv ⟨w, huw, hwv⟩
      have hw_lt : w.val < n := htarget_lt u w huw
      have harc : O.adjTrim ⟨u.val, hu⟩ ⟨w.val, hw_lt⟩ := by
        dsimp only [D'] at huw
        simpa [hu, hw_lt] using huw
      exact ⟨⟨w.val, hw_lt⟩, harc, ih w v hw_lt hv hwv⟩
  have hfree' : IsQFree D' q := by
    intro k hk1 hkq u hw
    have hu_lt : u.val < n := hwalk_end_lt k u u hk1 hw
    exact isQFree_mono O.hsub O.hfree k hk1 hkq ⟨u.val, hu_lt⟩ (hwalk_proj k u u hu_lt hu_lt hw)
  have hdeg' : ∀ u : Fin (q * r), (outN D' u).card = r := by
    intro u
    by_cases hu : u.val < n
    · let f : Fin n → Fin (q * r) := fun v => ⟨v.val, lt_of_lt_of_le v.isLt hn_le⟩
      have hf_inj : Function.Injective f :=
        fun a b hab => Fin.ext (congrArg (Fin.val : Fin (q * r) → ℕ) hab)
      have himg : outN D' u = (outN O.adjTrim ⟨u.val, hu⟩).image f := by
        ext v
        simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro huv
          have hv : v.val < n := htarget_lt u v huv
          dsimp only [D'] at huv
          simp only [hu, hv, ↓reduceDIte] at huv
          exact ⟨⟨v.val, hv⟩, huv, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩
          dsimp only [D', f]
          simp only [hu, a.isLt, ↓reduceDIte]
          exact ha
      rw [himg, Finset.card_image_of_injective _ hf_inj, O.hreg_trim ⟨u.val, hu⟩]
    · let g : Fin r → Fin (q * r) :=
        fun v => ⟨v.val, lt_of_lt_of_le (lt_trans v.isLt hr_lt_n) hn_le⟩
      have hg_inj : Function.Injective g :=
        fun a b hab => Fin.ext (congrArg (Fin.val : Fin (q * r) → ℕ) hab)
      have himg : outN D' u = (Finset.univ : Finset (Fin r)).image g := by
        ext v
        simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro huv
          dsimp only [D'] at huv
          simp only [hu, ↓reduceDIte] at huv
          exact ⟨⟨v.val, huv⟩, Fin.ext rfl⟩
        · rintro ⟨a, rfl⟩
          dsimp only [D', g]
          simp only [hu, ↓reduceDIte]
          exact a.isLt
      rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hnn := hslice q (q * r) hq3 hqr_pos D' hfree'
  unfold normUsqShift at hnn
  have hW : (∑ _ : Fin (q * r), (1 : ℝ)) = ((q * r : ℕ) : ℝ) := by simp
  have hout : ∀ u : Fin (q * r), (∑ _v ∈ outN D' u, (1 : ℝ)) = (r : ℝ) := fun u => by
    simp [hdeg' u]
  simp_rw [hW, hout] at hnn
  have hzero : (∑ _u : Fin (q * r), (((q * r : ℕ) : ℝ) - (q : ℝ) * (r : ℝ)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => ?_
    push_cast; ring
  rw [hzero] at hnn
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hnn
  have hqr_r : (0 : ℝ) < ((q * r : ℕ) : ℝ) := by exact_mod_cast hqr_pos
  linarith


/-- **Unconditional Sink / DAG Closure for `normUsqShift` (All `q`, All `w ≥ 0`, All `t ∈ ℝ`):**
    If `D` has a sink `v₀` (`outN D v₀ = ∅`, e.g. every DAG, transitive tournament, or star),
    then `0 ≤ normUsqShift q D w t`. -/
theorem normUsqShift_of_sink {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v₀ : V) (hsink : outN D v₀ = ∅)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  have hclosed : ∀ u ∈ ({v₀} : Finset V), ∀ v, D u v → v ∈ ({v₀} : Finset V) := by
    intro u hu v huv
    rw [Finset.mem_singleton] at hu
    rw [hu] at huv
    have hmem : v ∈ outN D v₀ := mem_outN.mpr huv
    rw [hsink] at hmem
    exact False.elim (Finset.notMem_empty _ hmem)
  have hge := normUsqShift_outClosed_ge q D {v₀} hclosed w hw t
  have hsub0 : normUsqShift q (fun u v : {x // x ∈ ({v₀} : Finset V)} => D u.1 v.1)
      (fun u => w u.1) t = 0 := by
    unfold normUsqShift
    have hout_empty : ∀ u : {x // x ∈ ({v₀} : Finset V)},
        outN (fun a b : {x // x ∈ ({v₀} : Finset V)} => D a.1 b.1) u = ∅ := by
      intro ⟨u, hu⟩
      rw [Finset.mem_singleton] at hu
      ext y
      simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hdy
      have hdy' : D v₀ y.1 := hu ▸ hdy
      have hmem : y.1 ∈ outN D v₀ := mem_outN.mpr hdy'
      rw [hsink] at hmem
      exact Finset.notMem_empty _ hmem
    simp [hout_empty]
  linarith


/-- Direct bridge: on any 3-free digraph without transitive triangles, `Φ_3(D, w, t) ≥ 0` holds for
    every Eulerian nonnegative weight `w ≥ 0` and every `t ∈ ℝ`. -/
theorem normUsqShift_q3_of_no_transitive_triangle_eulerian {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 3)
    (ht : ∀ u v z, D u v → D v z → ¬ D u z)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (heul : ∀ v, (∑ y ∈ outN D v, w y) = ∑ x ∈ inN D v, w x) (t : ℝ) :
    0 ≤ normUsqShift 3 D w t := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf k hk1 (by omega)
  have hE := conjectureE_of_no_transitive_triangle_eulerian D hf2 ht w hw heul
  have hE' : (∑ u : V, w u * ∑ v ∈ outN D u, w v) ≤ ∑ u : V, w u * ∑ v ∈ exactSecondN D u, w v := by
    simpa only [Finset.mul_sum] using hE
  exact normUsqShift_q3_of_weighted_conjE D hf w hw t hE'


/-! ### Part 21: Truncated Arc-Monotone `Φ_q^+`, Reverse-PSD Symmetry, and Maximal Pure-PSD Critical Obstruction -/

/-- Real-parameter all-shift quadratic functional `Φ_λ(D, w, t)` for any `λ : ℝ`. -/
def normUsqShiftR {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (t - lam * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- Real-parameter matrix all-shift quadratic functional `Φ_λ(B, w, t)` for any matrix `B`. -/
def normUsqShiftMat {V : Type*} [Fintype V] (lam : ℝ)
    (B : V → V → ℝ) (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (t - lam * matVec B w u) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- Truncated, arc-monotone all-shift functional
    `Φ_λ^+(D, w, t) = ∑_u max(t - λ (A w)_u, 0)² - t² + (∑ w)² - ∑ w²`. -/
def normUsqShiftPos {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- Real-parameter subdiagonal quadratic form `wᵀ M̃_{Φ_λ}(B) w` for any `λ : ℝ`. -/
def mSubMatFormR {V : Type*} [Fintype V] (B : V → V → ℝ) (lam : ℝ) (x : V → ℝ) : ℝ :=
  lam ^ 2 * ((∑ u : V, (matVec B x u) ^ 2) -
    (∑ u : V, matVec B x u) ^ 2 / ((Fintype.card V : ℝ) - 1)) +
    ((∑ u : V, x u) ^ 2 - ∑ u : V, (x u) ^ 2)

/-- Real-parameter `(n + 1) × (n + 1)` lift operator `C_λ(D) = [[-λ A, 1], [1ᵀ, 0]]`. -/
def liftMatR {V : Type*} (lam : ℝ) (D : V → V → Prop) [DecidableRel D] :
    Option V → Option V → ℝ
  | some u, some v => -lam * adjMat D u v
  | some _, none   => 1
  | none,   some _ => 1
  | none,   none   => 0

lemma matVec_adjMat_eq_outN {V : Type*} [Fintype V]
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : V) :
    matVec (adjMat D) w u = ∑ v ∈ outN D u, w v := by
  unfold matVec adjMat
  rw [sum_outN_eq D u w]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

lemma normUsqShiftR_eq_normUsqShiftMat {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    normUsqShiftR lam D w t = normUsqShiftMat lam (adjMat D) w t := by
  unfold normUsqShiftR normUsqShiftMat
  simp_rw [matVec_adjMat_eq_outN]

lemma normUsqShift_eq_normUsqShiftR {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    normUsqShift q D w t = normUsqShiftR (q : ℝ) D w t := rfl

lemma mSubMatFormR_eq_mSubMatForm_one {V : Type*} [Fintype V]
    (B : V → V → ℝ) (lam : ℝ) (x : V → ℝ) :
    mSubMatFormR B lam x = mSubMatForm (fun u v => lam * B u v) 1 x := by
  have hmv : ∀ u : V, matVec (fun a b => lam * B a b) x u = lam * matVec B x u := fun u => by
    unfold matVec
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  unfold mSubMatFormR mSubMatForm
  simp_rw [hmv, mul_pow, ← Finset.mul_sum]
  rw [mul_pow, Nat.cast_one, one_pow, one_mul]
  ring

lemma mSubMatFormR_eq_mSubMatForm {V : Type*} [Fintype V]
    (B : V → V → ℝ) (q : ℕ) (x : V → ℝ) :
    mSubMatFormR B (q : ℝ) x = mSubMatForm B q x := rfl

lemma normUsqShiftMat_eq_mSubMatFormR_add_sq {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (lam : ℝ) (B : V → V → ℝ) (w : V → ℝ) (t : ℝ) :
    normUsqShiftMat lam B w t =
      mSubMatFormR B lam w +
      ((Fintype.card V : ℝ) - 1) *
        (t - lam * (∑ u : V, matVec B w u) / ((Fintype.card V : ℝ) - 1)) ^ 2 := by
  have hm1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  unfold normUsqShiftMat mSubMatFormR
  have hsq : (∑ u : V, (t - lam * matVec B w u) ^ 2) =
      (Fintype.card V : ℝ) * t ^ 2 - 2 * t * (lam * ∑ u : V, matVec B w u) +
      lam ^ 2 * ∑ u : V, (matVec B w u) ^ 2 := by
    have ht : ∀ u : V, (t - lam * matVec B w u) ^ 2 =
        t ^ 2 - (2 * t * lam) * matVec B w u + lam ^ 2 * (matVec B w u) ^ 2 := fun u => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsq]
  field_simp [hm1_ne]
  ring

lemma mSubMatFormR_le_normUsqShiftMat {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (lam : ℝ) (B : V → V → ℝ) (w : V → ℝ) (t : ℝ) :
    mSubMatFormR B lam w ≤ normUsqShiftMat lam B w t := by
  rw [normUsqShiftMat_eq_mSubMatFormR_add_sq hcard lam B w t]
  have hm1_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  linarith [mul_nonneg hm1_nn (sq_nonneg (t - lam * (∑ u : V, matVec B w u) / ((Fintype.card V : ℝ) - 1)))]

/-- **Truncated Domination (`Φ_λ^+ ≤ Φ_λ`):** -/
theorem normUsqShiftPos_le_normUsqShiftR {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) :
    normUsqShiftPos lam D w t ≤ normUsqShiftR lam D w t := by
  unfold normUsqShiftPos normUsqShiftR
  have hle : (∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) ≤
      ∑ u : V, (t - lam * ∑ v ∈ outN D u, w v) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h : 0 ≤ t - lam * ∑ v ∈ outN D u, w v
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), zero_pow (by decide)]
      exact sq_nonneg _
  linarith

/-- **Unconditional Arc Monotonicity of `Φ_λ^+`:**
    Adding arcs to a digraph only decreases `Φ_λ^+(D, w, t)` for all `λ ≥ 0`, `w ≥ 0`, `t ∈ ℝ`. -/
theorem normUsqShiftPos_antitone_arcs {V : Type*} [Fintype V] (lam : ℝ) (hlam : 0 ≤ lam)
    (D₁ D₂ : V → V → Prop) [DecidableRel D₁] [DecidableRel D₂]
    (hsub : ∀ u v : V, D₁ u v → D₂ u v) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    normUsqShiftPos lam D₂ w t ≤ normUsqShiftPos lam D₁ w t := by
  unfold normUsqShiftPos
  have hle : (∑ u : V, (max (t - lam * ∑ v ∈ outN D₂ u, w v) 0) ^ 2) ≤
      ∑ u : V, (max (t - lam * ∑ v ∈ outN D₁ u, w v) 0) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hout : (∑ v ∈ outN D₁ u, w v) ≤ ∑ v ∈ outN D₂ u, w v :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun v hv => mem_outN.mpr (hsub u v (mem_outN.mp hv))) (fun v _ _ => hw v)
    have harg : t - lam * ∑ v ∈ outN D₂ u, w v ≤ t - lam * ∑ v ∈ outN D₁ u, w v := by
      nlinarith
    have hm : max (t - lam * ∑ v ∈ outN D₂ u, w v) 0 ≤
        max (t - lam * ∑ v ∈ outN D₁ u, w v) 0 := max_le_max harg le_rfl
    have hnn : 0 ≤ max (t - lam * ∑ v ∈ outN D₂ u, w v) 0 := le_max_right _ _
    nlinarith
  linarith

/-- **Universal Fractional-Box Domination (`Φ_λ^+(D, w, t) ≤ Φ_λ(B, w, t)` for all `0 ≤ B ≤ A_D`):** -/
theorem normUsqShiftPos_le_matBox {V : Type*} [Fintype V] (lam : ℝ) (hlam : 0 ≤ lam)
    (D : V → V → Prop) [DecidableRel D]
    (B : V → V → ℝ) (hB : ∀ u v : V, 0 ≤ B u v ∧ B u v ≤ adjMat D u v)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    normUsqShiftPos lam D w t ≤ normUsqShiftMat lam B w t := by
  unfold normUsqShiftPos normUsqShiftMat
  have hle : (∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) ≤
      ∑ u : V, (t - lam * matVec B w u) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hmv : matVec B w u ≤ ∑ v ∈ outN D u, w v := by
      rw [← matVec_adjMat_eq_outN D w u]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hB u v).2 (hw v)
    have harg : t - lam * ∑ v ∈ outN D u, w v ≤ t - lam * matVec B w u := by nlinarith
    by_cases h : 0 ≤ t - lam * ∑ v ∈ outN D u, w v
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h), zero_pow (by decide)]
      exact sq_nonneg _
  linarith

/-- **Exact Constructive Fractional-Box Attainment (`Φ_λ^+(D, w, t) = min_{0 ≤ B ≤ A_D} Φ_λ(B, w, t)`):**
    For `λ > 0`, `w ≥ 0`, `t ≥ 0`, row-rescaling every truncated row to hit `t / λ` produces an
    explicit `0 ≤ B ≤ A_D` attaining `normUsqShiftMat lam B w t = normUsqShiftPos lam D w t`. -/
theorem normUsqShiftPos_eq_matBox_attained {V : Type*} [Fintype V] (lam : ℝ) (hlam : 0 < lam)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (_hw : ∀ v, 0 ≤ w v) (t : ℝ) (ht : 0 ≤ t) :
    ∃ B : V → V → ℝ, (∀ u v : V, 0 ≤ B u v ∧ B u v ≤ adjMat D u v) ∧
      normUsqShiftMat lam B w t = normUsqShiftPos lam D w t := by
  let scale : V → ℝ := fun u =>
    if t < lam * ∑ v ∈ outN D u, w v then t / (lam * ∑ v ∈ outN D u, w v) else 1
  let B : V → V → ℝ := fun u v => scale u * adjMat D u v
  refine ⟨B, ?_, ?_⟩
  · intro u v
    have hA_nn : 0 ≤ adjMat D u v := by unfold adjMat; split_ifs <;> norm_num
    have hs_bounds : 0 ≤ scale u ∧ scale u ≤ 1 := by
      dsimp only [scale]
      split_ifs with hlt
      · have hden_pos : 0 < lam * ∑ v ∈ outN D u, w v := lt_of_le_of_lt ht hlt
        exact ⟨div_nonneg ht hden_pos.le, (div_le_one hden_pos).mpr hlt.le⟩
      · exact ⟨zero_le_one, le_rfl⟩
    exact ⟨mul_nonneg hs_bounds.1 hA_nn, by nlinarith [hs_bounds.2, hA_nn]⟩
  · unfold normUsqShiftMat normUsqShiftPos
    have hsum : (∑ u : V, (t - lam * matVec B w u) ^ 2) =
        ∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hmv : matVec B w u = scale u * ∑ v ∈ outN D u, w v := by
        rw [← matVec_adjMat_eq_outN D w u]
        unfold matVec B
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hmv]
      dsimp only [scale]
      split_ifs with hlt
      · have hden_ne : lam * ∑ v ∈ outN D u, w v ≠ 0 := ne_of_gt (lt_of_le_of_lt ht hlt)
        have hsum_ne : ∑ v ∈ outN D u, w v ≠ 0 := right_ne_zero_of_mul hden_ne
        have hmul : lam * (t / (lam * ∑ v ∈ outN D u, w v) * ∑ v ∈ outN D u, w v) = t := by
          field_simp [ne_of_gt hlam, hsum_ne]
        rw [hmul, sub_self, max_eq_right (by linarith)]
      · rw [one_mul, max_eq_left (by linarith)]
    rw [hsum]

private theorem normUsqShiftMat_of_weighted_arc_le {V : Type*} [Fintype V] [Nonempty V]
    (lam : ℝ) (hlam : 0 ≤ lam) (B : V → V → ℝ) (hB_nn : ∀ u v : V, 0 ≤ B u v)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ)
    (harc : lam * (∑ u : V, w u * matVec B w u) ≤ (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) :
    0 ≤ normUsqShiftMat lam B w t := by
  let W : ℝ := ∑ u : V, w u
  let S2 : ℝ := ∑ u : V, (w u) ^ 2
  have hS2_le : S2 ≤ W ^ 2 := sum_sq_le_sq_sum_of_nonneg w hw
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun u _ => hw u
  have hmv_nn : ∀ u : V, 0 ≤ matVec B w u := fun u =>
    Finset.sum_nonneg fun v _ => mul_nonneg (hB_nn u v) (hw v)
  by_cases ht0 : t ≤ 0
  · have hterm : ∀ u : V, t ^ 2 ≤ (t - lam * matVec B w u) ^ 2 := fun u => by
      have hqa : 0 ≤ lam * matVec B w u := mul_nonneg hlam (hmv_nn u)
      nlinarith only [ht0, hqa]
    let v0 : V := Classical.arbitrary V
    have hsum : t ^ 2 ≤ ∑ u : V, (t - lam * matVec B w u) ^ 2 :=
      le_trans (hterm v0)
        (Finset.single_le_sum (f := fun u => (t - lam * matVec B w u) ^ 2)
          (fun u _ => sq_nonneg _) (Finset.mem_univ v0))
    unfold normUsqShiftMat
    change 0 ≤ (∑ u : V, (t - lam * matVec B w u) ^ 2) - t ^ 2 + W ^ 2 - S2
    linarith
  push Not at ht0
  by_cases htW : W ≤ t
  · let c : ℝ := t - W
    have hc : 0 ≤ c := by dsimp only [c]; linarith
    let g : V → ℝ := fun u => W - w u - lam * matVec B w u
    have hrew : ∀ u : V, t - lam * matVec B w u = w u + (g u + c) := fun u => by
      dsimp only [c, g]; ring
    have hwg : (∑ u : V, w u * g u) = W ^ 2 - S2 - lam * ∑ u : V, w u * matVec B w u := by
      have hterm : ∀ u : V, w u * g u = W * w u - (w u) ^ 2 - lam * (w u * matVec B w u) :=
        fun u => by dsimp only [g]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change W * W - S2 - _ = _
      ring
    have hwg_nn : 0 ≤ ∑ u : V, w u * g u := by rw [hwg]; linarith
    have hid : normUsqShiftMat lam B w t =
        2 * (∑ u : V, w u * g u) + (∑ u : V, (g u + c) ^ 2) - c ^ 2 := by
      unfold normUsqShiftMat
      have hsq : ∀ u : V, (t - lam * matVec B w u) ^ 2 =
          (w u) ^ 2 + 2 * (w u * g u) + 2 * c * w u + (g u + c) ^ 2 := fun u => by
        rw [hrew u]; ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (S2 + 2 * ∑ u : V, w u * g u + 2 * c * W + ∑ u : V, (g u + c) ^ 2) -
          t ^ 2 + W ^ 2 - S2 = _
      have ht_eq : t = W + c := by dsimp only [c]; ring
      rw [ht_eq]; ring
    have hex : ∃ j : V, c ^ 2 ≤ (g j + c) ^ 2 := by
      by_contra hno
      push Not at hno
      have hneg : ∀ u : V, g u < 0 := fun u => by
        by_contra hu; push Not at hu
        exact (hno u).not_ge (by nlinarith only [hc, hu])
      have hw0 : ∀ u : V, w u = 0 := fun u => by
        by_contra hu
        have hwp : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hu)
        have hlt : (∑ v : V, w v * g v) < 0 :=
          (Finset.sum_lt_sum (s := Finset.univ) (f := fun v => w v * g v) (g := fun _ => (0 : ℝ))
            (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hw v) (hneg v).le)
            ⟨u, Finset.mem_univ u, mul_neg_of_pos_of_neg hwp (hneg u)⟩).trans_eq (by simp)
        linarith
      let v0 : V := Classical.arbitrary V
      have hg0 : g v0 = 0 := by
        dsimp only [g, W, matVec]
        simp [hw0]
      linarith [hneg v0]
    obtain ⟨j, hj⟩ := hex
    have hsum_gc : c ^ 2 ≤ ∑ u : V, (g u + c) ^ 2 :=
      le_trans hj (Finset.single_le_sum (fun u _ => sq_nonneg (g u + c)) (Finset.mem_univ j))
    rw [hid]; linarith
  push Not at htW
  by_cases hgap : S2 ≤ W ^ 2 - t ^ 2
  · unfold normUsqShiftMat
    have hsq_nn : 0 ≤ ∑ u : V, (t - lam * matVec B w u) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    change 0 ≤ (∑ u : V, (t - lam * matVec B w u) ^ 2) - t ^ 2 + W ^ 2 - S2
    linarith
  push Not at hgap
  have hW2t2_pos : 0 < W ^ 2 - t ^ 2 := by nlinarith only [ht0, htW]
  have hS2_pos : 0 < S2 := by linarith
  have hdot : S2 - W * (W - t) ≤ ∑ u : V, w u * (t - lam * matVec B w u) := by
    have hterm : ∀ u : V, w u * (t - lam * matVec B w u) =
        t * w u - lam * (w u * matVec B w u) := fun u => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change S2 - W * (W - t) ≤ t * W - lam * ∑ u : V, w u * matVec B w u
    linarith
  have hlhs_pos : 0 < S2 - W * (W - t) := by nlinarith only [ht0, htW, hgap]
  have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq w (fun u => t - lam * matVec B w u)
  have hsq_le : (S2 - W * (W - t)) ^ 2 ≤ (∑ u : V, w u * (t - lam * matVec B w u)) ^ 2 := by
    nlinarith only [hlhs_pos, hdot]
  have halg : (S2 - W * (W - t)) ^ 2 = S2 * (S2 - (W ^ 2 - t ^ 2)) + (W - t) ^ 2 * (W ^ 2 - S2) := by
    ring
  have hextra : 0 ≤ (W - t) ^ 2 * (W ^ 2 - S2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hprod_le : S2 * (S2 - (W ^ 2 - t ^ 2)) ≤ S2 * (∑ u : V, (t - lam * matVec B w u) ^ 2) := by
    linarith
  have hfinal : S2 - (W ^ 2 - t ^ 2) ≤ ∑ u : V, (t - lam * matVec B w u) ^ 2 := by
    nlinarith only [hS2_pos, hprod_le]
  unfold normUsqShiftMat
  change 0 ≤ (∑ u : V, (t - lam * matVec B w u) ^ 2) - t ^ 2 + W ^ 2 - S2
  linarith

/-- **Unconditional Fractional Oriented-Graph `Φ₂ ≥ 0` (`B ∈ matBox D`):**
    For EVERY oriented graph `D`, EVERY fractional subgraph `0 ≤ B ≤ A_D`, EVERY `w ≥ 0`,
    and EVERY `t ∈ ℝ`, `0 ≤ normUsqShiftMat 2 B w t`. -/
theorem normUsqShiftMat_q2_nonneg_of_matBox {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (B : V → V → ℝ) (hB : ∀ u v : V, 0 ≤ B u v ∧ B u v ≤ adjMat D u v)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    0 ≤ normUsqShiftMat 2 B w t := by
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u v : V, D u v → ¬ D v u := fun u v h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨v, h1, u, h2, rfl⟩
  refine normUsqShiftMat_of_weighted_arc_le 2 (by norm_num) B (fun u v => (hB u v).1) w hw t ?_
  have hpair : ∀ u v : V, (B u v + B v u) * (w u * w v) ≤ (if u = v then 0 else w u * w v) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have h0 : adjMat D u u = 0 := by simp [adjMat, hirr u]
      have hBuu : B u u = 0 := le_antisymm (by linarith [(hB u u).2]) (hB u u).1
      simp [hBuu]
    · simp only [huv, ↓reduceIte]
      have hsum1 : adjMat D u v + adjMat D v u ≤ 1 := by
        unfold adjMat
        by_cases h1 : D u v
        · simp [h1, hasym u v h1]
        · by_cases h2 : D v u <;> simp [h1, h2]
      have hBsum : B u v + B v u ≤ 1 := by linarith [(hB u v).2, (hB v u).2, hsum1]
      nlinarith [mul_nonneg (hw u) (hw v)]
  have h1 : (∑ u : V, w u * matVec B w u) = ∑ u : V, ∑ v : V, B u v * (w u * w v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold matVec; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : (∑ u : V, ∑ v : V, B v u * (w u * w v)) = ∑ u : V, ∑ v : V, B u v * (w u * w v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have h2sum : 2 * (∑ u : V, w u * matVec B w u) =
      ∑ u : V, ∑ v : V, (B u v + B v u) * (w u * w v) := by
    rw [h1, two_mul]
    conv_lhs => arg 2; rw [← h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hW2 : (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2 =
      ∑ u : V, ∑ v : V, if u = v then 0 else w u * w v := by
    have hsq : (∑ u : V, w u) ^ 2 = ∑ u : V, ∑ v : V, w u * w v := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    have hdiag : (∑ u : V, (w u) ^ 2) = ∑ u : V, ∑ v : V, if u = v then w u * w v else 0 := by
      refine Finset.sum_congr rfl fun u _ => by simp [sq]
    rw [hsq, hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [h2sum, hW2]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair u v

/-- **Unconditional Truncated `Φ₂^+ ≥ 0` on Every Oriented Graph (All `w ≥ 0`, All `t ≥ 0`):** -/
theorem normUsqShiftPos_q2_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ normUsqShiftPos 2 D w t := by
  obtain ⟨B, hB, hEq⟩ := normUsqShiftPos_eq_matBox_attained 2 (by norm_num) D w hw t ht
  rw [← hEq]
  exact normUsqShiftMat_q2_nonneg_of_matBox D hf B hB w hw t

/-- **Support Monotonicity of `Φ_λ^+`:** dropping zero-weight vertices only decreases `Φ_λ^+`. -/
theorem normUsqShiftPos_support_monotone {V : Type*} [Fintype V] [DecidableEq V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (S : Finset V) (w : V → ℝ)
    (hsupp : ∀ v, v ∉ S → w v = 0) (t : ℝ) :
    normUsqShiftPos lam (fun u v : {x // x ∈ S} => D u.1 v.1) (fun u => w u.1) t ≤
      normUsqShiftPos lam D w t := by
  classical
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u v => D u.1 v.1
  let ws : {x // x ∈ S} → ℝ := fun u => w u.1
  have hsum_sub : ∀ f : V → ℝ, (∀ v, v ∉ S → f v = 0) →
      (∑ u : {x // x ∈ S}, f u.1) = ∑ v : V, f v := fun f hf => by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := f)]
    exact Finset.sum_subset (Finset.subset_univ S) (fun v _ hvS => hf v hvS)
  have hW_eq : (∑ u : {x // x ∈ S}, ws u) = ∑ v : V, w v := hsum_sub w hsupp
  have hS2_eq : (∑ u : {x // x ∈ S}, (ws u) ^ 2) = ∑ v : V, (w v) ^ 2 :=
    hsum_sub (fun v => (w v) ^ 2) (fun v hv => by rw [hsupp v hv]; ring)
  have hout_eq : ∀ u : {x // x ∈ S}, (∑ v ∈ outN Ds u, ws v) = ∑ v ∈ outN D u.1, w v := fun u => by
    rw [sum_outN_eq Ds u ws, sum_outN_eq D u.1 w]
    exact hsum_sub (fun v => if D u.1 v then w v else 0) (fun v hv => by simp [hsupp v hv])
  have hsq_le : (∑ u : {x // x ∈ S}, (max (t - lam * ∑ v ∈ outN Ds u, ws v) 0) ^ 2) ≤
      ∑ u : V, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2 := by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  unfold normUsqShiftPos
  change (∑ u : {x // x ∈ S}, (max (t - lam * ∑ v ∈ outN Ds u, ws v) 0) ^ 2) - t ^ 2 +
      (∑ u : {x // x ∈ S}, ws u) ^ 2 - (∑ u : {x // x ∈ S}, (ws u) ^ 2) ≤ _
  rw [hW_eq, hS2_eq]
  linarith

/-- **Modular Substitution Inequality for `Φ_λ^+` (All `λ ≥ 0`, All Loopless Bases):** -/
theorem normUsqShiftPos_subst_ge {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] (lam : ℝ) (hlam : 0 ≤ lam)
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (w : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ) (hw : ∀ z, 0 ≤ w z) (t : ℝ) :
    normUsqShiftPos lam D₀ (substWeight x₀ w) t +
      normUsqShiftPos lam H (fun a => w (Sum.inr a))
        (max (t - lam * ∑ y ∈ outN D₀ x₀, substWeight x₀ w y) 0) ≤
      normUsqShiftPos lam (substAdj D₀ x₀ H) w t := by
  classical
  let D := substAdj D₀ x₀ H
  let w₀ := substWeight x₀ w
  let wH : U → ℝ := fun a => w (Sum.inr a)
  let WH : ℝ := ∑ a : U, wH a
  let tH : ℝ := t - lam * ∑ y ∈ outN D₀ x₀, w₀ y
  have hw₀_x : w₀ x₀ = WH := by simp [w₀, substWeight, WH, wH]
  have hw₀_ne : ∀ u : {u : V₀ // u ≠ x₀}, w₀ u.1 = w (Sum.inl u) := fun u => by
    simp [w₀, substWeight, u.2]
  have hout_inl : ∀ u : {u : V₀ // u ≠ x₀},
      (∑ y ∈ outN D (Sum.inl u), w y) = ∑ y ∈ outN D₀ u.1, w₀ y := fun u => by
    rw [sum_outN_eq D, sum_outN_eq D₀, Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => if D₀ u.1 v then w₀ v else 0)]
    dsimp only [D, substAdj]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
    · by_cases hux : D₀ u.1 x₀
      · simp [hux, hw₀_x, WH, wH]
      · simp [hux]
  have hout_inr : ∀ a : U,
      (∑ y ∈ outN D (Sum.inr a), w y) =
        (∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b := fun a => by
    rw [sum_outN_eq D, sum_outN_eq D₀, sum_outN_eq H, Fintype.sum_sum_type]
    dsimp only [D, substAdj]
    congr 1
    rw [← sum_ne_add_at x₀ (fun v => if D₀ x₀ v then w₀ v else 0)]
    simp only [hirr_x₀, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun v _ => by rw [hw₀_ne v]
  have hW_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, w u) = ∑ v : V₀, w₀ v := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ w₀, hw₀_x]
    congr 1; exact Finset.sum_congr rfl fun u _ => (hw₀_ne u).symm
  have hW2_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (w u) ^ 2) =
      (∑ v : V₀, (w₀ v) ^ 2) - WH ^ 2 + ∑ a : U, (wH a) ^ 2 := by
    rw [Fintype.sum_sum_type, ← sum_ne_add_at x₀ (fun v => (w₀ v) ^ 2), hw₀_x]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (w (Sum.inl u)) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (w₀ u.1) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hw₀_ne u]
    rw [h1]; dsimp only [wH]; ring
  have hterm_inr : ∀ a : U,
      (max (max tH 0 - lam * ∑ b ∈ outN H a, wH b) 0) ^ 2 =
        (max (t - lam * ∑ y ∈ outN D (Sum.inr a), w y) 0) ^ 2 := fun a => by
    rw [hout_inr a]
    have hnn : 0 ≤ lam * ∑ b ∈ outN H a, wH b :=
      mul_nonneg hlam (Finset.sum_nonneg fun b _ => hw (Sum.inr b))
    by_cases htH : 0 ≤ tH
    · rw [max_eq_left htH]
      have heq : tH - lam * ∑ b ∈ outN H a, wH b =
          t - lam * ((∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b) := by
        dsimp only [tH]; ring
      rw [heq]
    · push Not at htH
      rw [max_eq_right htH.le]
      have h1 : 0 - lam * ∑ b ∈ outN H a, wH b ≤ 0 := by linarith
      have h2 : t - lam * ((∑ y ∈ outN D₀ x₀, w₀ y) + ∑ b ∈ outN H a, wH b) ≤ 0 := by
        dsimp only [tH] at htH; linarith
      rw [max_eq_right h1, max_eq_right h2]
  have hsq_eq : (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) =
      (∑ v : V₀, (max (t - lam * ∑ y ∈ outN D₀ v, w₀ y) 0) ^ 2) - (max tH 0) ^ 2 +
      ∑ a : U, (max (max tH 0 - lam * ∑ b ∈ outN H a, wH b) 0) ^ 2 := by
    rw [Fintype.sum_sum_type,
      ← sum_ne_add_at x₀ (fun v => (max (t - lam * ∑ y ∈ outN D₀ v, w₀ y) 0) ^ 2)]
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, (max (t - lam * ∑ v ∈ outN D (Sum.inl u), w v) 0) ^ 2) =
        ∑ u : {u : V₀ // u ≠ x₀}, (max (t - lam * ∑ y ∈ outN D₀ u.1, w₀ y) 0) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hout_inl u]
    have h2 : (∑ a : U, (max (t - lam * ∑ v ∈ outN D (Sum.inr a), w v) 0) ^ 2) =
        ∑ a : U, (max (max tH 0 - lam * ∑ b ∈ outN H a, wH b) 0) ^ 2 :=
      Finset.sum_congr rfl fun a _ => (hterm_inr a).symm
    rw [h1, h2]; dsimp only [tH]; ring
  unfold normUsqShiftPos
  change _ ≤ (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (max (t - lam * ∑ v ∈ outN D u, w v) 0) ^ 2) - t ^ 2 +
      (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, w u) ^ 2 - (∑ u : {u : V₀ // u ≠ x₀} ⊕ U, (w u) ^ 2)
  rw [hsq_eq, hW_eq, hW2_eq]
  dsimp only [w₀, wH, WH, tH]
  linarith

/-- **Exact Reverse-Duality Identity for `Φ_λ^+`:**
    Whenever `w ≥ 0` (`∑ w = 1`), `r_u = max(t - λ (A w)_u, 0)` satisfies `∑ r = t`,
    `∀ v, λ (Aᵀ r)_v + w_v = 1 + ε`, and `Φ_λ^+(D, w, t) = -ε`, then on the reversed digraph `Dᵀ`,
    `Φ_λ^+(Dᵀ, r, 1 + ε) = -ε (1 + ε)`. -/
theorem normUsqShiftPos_reverse_duality {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ u : V, w u = 1)
    (t ε : ℝ)
    (hr_sum : ∑ u : V, max (t - lam * ∑ v ∈ outN D u, w v) 0 = t)
    (hKKT : ∀ v : V, lam * (∑ u ∈ outN (revAdj D) v, max (t - lam * ∑ z ∈ outN D u, w z) 0) +
      w v = 1 + ε)
    (hval : normUsqShiftPos lam D w t = -ε) :
    normUsqShiftPos lam (revAdj D) (fun u => max (t - lam * ∑ v ∈ outN D u, w v) 0) (1 + ε) =
      -ε * (1 + ε) := by
  let r : V → ℝ := fun u => max (t - lam * ∑ v ∈ outN D u, w v) 0
  have hrev_term : ∀ v : V,
      max ((1 + ε) - lam * ∑ u ∈ outN (revAdj D) v, r u) 0 = w v := fun v => by
    have hv := hKKT v
    have hdiff : (1 + ε) - lam * ∑ u ∈ outN (revAdj D) v, r u = w v := by
      dsimp only [r]; linarith
    rw [hdiff, max_eq_left (hw v)]
  unfold normUsqShiftPos at hval ⊢
  change (∑ v : V, (max ((1 + ε) - lam * ∑ u ∈ outN (revAdj D) v, r u) 0) ^ 2) - (1 + ε) ^ 2 +
      (∑ u : V, r u) ^ 2 - ∑ u : V, (r u) ^ 2 = -ε * (1 + ε)
  simp_rw [hrev_term]
  rw [hr_sum]
  change (∑ u : V, (r u) ^ 2) - t ^ 2 + (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2 = -ε at hval
  rw [hw1, one_pow] at hval
  linarith

/-- **Exact Transpose Identity for the `(n + 1)`-Dimensional Lift (`C_λ(D)ᵀ = C_λ(Dᵀ)`):** -/
theorem liftMatR_transpose_eq_revAdj {V : Type*} (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (o p : Option V) :
    liftMatR lam D p o = liftMatR lam (revAdj D) o p := by
  cases o with
  | none => cases p <;> rfl
  | some a =>
    cases p with
    | none => rfl
    | some b => by_cases h : D b a <;> simp [liftMatR, adjMat, revAdj, h]

/-- **Exact `(n + 1)`-Dimensional Factorization for Real-Parameter `normUsqShiftR`:** -/
theorem normUsqShiftR_eq_liftMatR_sq_sub {V : Type*} [Fintype V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] (z : Option V → ℝ) :
    normUsqShiftR lam D (fun u => z (some u)) (z none) =
      (∑ o : Option V, (matVec (liftMatR lam D) z o) ^ 2) - ∑ o : Option V, (z o) ^ 2 := by
  have hsome : ∀ u : V, matVec (liftMatR lam D) z (some u) =
      z none - lam * ∑ v ∈ outN D u, z (some v) := fun u => by
    unfold matVec
    rw [Fintype.sum_option]
    dsimp only [liftMatR]
    rw [one_mul, sum_outN_eq D u (fun v => z (some v))]
    have hpt : ∀ v : V, -lam * adjMat D u v * z (some v) =
        -lam * (if D u v then z (some v) else 0) := fun v => by
      unfold adjMat; split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum]
    ring
  have hnone : matVec (liftMatR lam D) z none = ∑ v : V, z (some v) := by
    unfold matVec
    rw [Fintype.sum_option]
    dsimp only [liftMatR]
    simp
  rw [Fintype.sum_option, Fintype.sum_option, hnone]
  simp_rw [hsome]
  unfold normUsqShiftR
  ring

lemma exists_liftR_contraction_inv {V : Type*} [Fintype V] [DecidableEq V]
    (lam : ℝ) (D : V → V → Prop) [DecidableRel D]
    (hpsd : ∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam D w t) :
    ∃ U : Option V → Option V → ℝ,
      (∀ y : Option V → ℝ,
        (∑ o : Option V, (∑ p : Option V, U o p * y p) ^ 2) ≤ ∑ p : Option V, (y p) ^ 2) ∧
      (∀ o p : Option V, (∑ a : Option V, U o a * liftMatR lam D a p) = if o = p then 1 else 0) ∧
      (∀ o p : Option V, (∑ a : Option V, liftMatR lam D o a * U a p) = if o = p then 1 else 0) := by
  have hnorm_ge : ∀ z : Option V → ℝ,
      (∑ o : Option V, (z o) ^ 2) ≤ ∑ o : Option V, (matVec (liftMatR lam D) z o) ^ 2 := fun z => by
    have h := hpsd (fun u => z (some u)) (z none)
    rw [normUsqShiftR_eq_liftMatR_sq_sub lam D z] at h
    linarith
  let L : (Option V → ℝ) →ₗ[ℝ] (Option V → ℝ) :=
    { toFun := matVec (liftMatR lam D)
      map_add' := fun a b => funext fun o => by
        dsimp only [matVec, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun o => by
        dsimp only [matVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 : (∑ o : Option V, (matVec (liftMatR lam D) z o) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      have ho : matVec (liftMatR lam D) z o = 0 := congrFun hz o
      rw [ho]; ring
    have hsq0 : (∑ o : Option V, (z o) ^ 2) = 0 :=
      le_antisymm ((hnorm_ge z).trans_eq h0) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext o
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq0 o (Finset.mem_univ o))
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  let e : (Option V → ℝ) ≃ₗ[ℝ] (Option V → ℝ) := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let U : Option V → Option V → ℝ := fun o a => e.symm (Pi.single a (1 : ℝ)) o
  have hUy : ∀ y : Option V → ℝ, ∀ o : Option V, (∑ a : Option V, U o a * y a) = e.symm y o := by
    intro y o
    have hy_decomp : y = ∑ a : Option V, y a • Pi.single a (1 : ℝ) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    have hsymm : e.symm y = ∑ a : Option V, y a • e.symm (Pi.single a (1 : ℝ)) := by
      conv_lhs => rw [hy_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul e.symm (y a) _
    rw [hsymm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, U]; ring
  refine ⟨U, ?_, ?_, ?_⟩
  · intro y
    have h1 : (∑ o : Option V, (∑ a : Option V, U o a * y a) ^ 2) = ∑ o : Option V, (e.symm y o) ^ 2 :=
      Finset.sum_congr rfl fun o _ => by rw [hUy y o]
    have h2 : (∑ o : Option V, (matVec (liftMatR lam D) (e.symm y) o) ^ 2) = ∑ o : Option V, (y o) ^ 2 :=
      Finset.sum_congr rfl fun o _ => by
        have he : matVec (liftMatR lam D) (e.symm y) o = y o := congrFun (e.apply_symm_apply y) o
        rw [he]
    rw [h1, ← h2]
    exact hnorm_ge (e.symm y)
  · intro o p
    have hcol : ∀ a : Option V, liftMatR lam D a p = L (Pi.single p (1 : ℝ)) a := fun a => by
      change liftMatR lam D a p = ∑ b : Option V, liftMatR lam D a b * (Pi.single p (1 : ℝ) : Option V → ℝ) b
      simp [Pi.single_apply]
    have hlhs : (∑ a : Option V, U o a * liftMatR lam D a p) = e.symm (e (Pi.single p (1 : ℝ))) o := by
      simp_rw [hcol]; exact hUy (L (Pi.single p (1 : ℝ))) o
    rw [hlhs, e.symm_apply_apply]; simp [Pi.single_apply]
  · intro o p
    have hright : (∑ a : Option V, liftMatR lam D o a * U a p) = e (e.symm (Pi.single p (1 : ℝ))) o := rfl
    rw [hright, e.apply_symm_apply]; simp [Pi.single_apply]

/-- **Exact Singular-Value Reverse-PSD Symmetry (`M̃_{Φ_λ}(D) ⪰ 0 ↔ M̃_{Φ_λ}(Dᵀ) ⪰ 0`):**
    Because `C_λ(D)ᵀ = C_λ(Dᵀ)` is a finite square operator, `‖C_λ(D) z‖₂ ≥ ‖z‖₂` for all `z`
    iff `‖C_λ(Dᵀ) z‖₂ ≥ ‖z‖₂` for all `z`. -/
theorem normUsqShiftR_psd_iff_revAdj {V : Type*} [Fintype V] [DecidableEq V] (lam : ℝ)
    (D : V → V → Prop) [DecidableRel D] :
    (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam D w t) ↔
      (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam (revAdj D) w t) := by
  have himp : ∀ (G : V → V → Prop) [DecidableRel G],
      (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam G w t) →
      (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShiftR lam (revAdj G) w t) := by
    intro G _ hpsd
    obtain ⟨U, hU_contr, _, hCU⟩ := exists_liftR_contraction_inv lam G hpsd
    have hUT_contr : ∀ x : Option V → ℝ,
        (∑ o : Option V, (∑ p : Option V, U p o * x p) ^ 2) ≤ ∑ p : Option V, (x p) ^ 2 := by
      intro x
      let y : Option V → ℝ := fun o => ∑ p : Option V, U p o * x p
      set Y2 : ℝ := ∑ o : Option V, (y o) ^ 2
      have hY2_nn : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rcases eq_or_lt_of_le hY2_nn with hY0 | hYpos
      · exact hY0.symm.trans_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · have hdot : Y2 = ∑ p : Option V, x p * (∑ o : Option V, U p o * y o) := by
          dsimp only [Y2]
          have h1 : (∑ o : Option V, (y o) ^ 2) = ∑ o : Option V, (∑ p : Option V, U p o * x p) * y o :=
            Finset.sum_congr rfl fun o _ => by dsimp only [y]; ring
          rw [h1]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => by ring
        have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq x (fun p => ∑ o : Option V, U p o * y o)
        rw [← hdot] at hcs
        have hUy := hU_contr y
        have hprod : Y2 * Y2 ≤ (∑ p : Option V, (x p) ^ 2) * Y2 := by
          calc Y2 * Y2 = Y2 ^ 2 := by ring
            _ ≤ (∑ p : Option V, (x p) ^ 2) * ∑ p : Option V, (∑ o : Option V, U p o * y o) ^ 2 := hcs
            _ ≤ (∑ p : Option V, (x p) ^ 2) * Y2 :=
                mul_le_mul_of_nonneg_left hUy (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact le_of_mul_le_mul_right hprod hYpos
    intro w t
    let z : Option V → ℝ := fun o => Option.elim o t w
    have hz_eq : normUsqShiftR lam (revAdj G) w t =
        (∑ o : Option V, (matVec (liftMatR lam (revAdj G)) z o) ^ 2) - ∑ o : Option V, (z o) ^ 2 := by
      simpa only [z, Option.elim_some, Option.elim_none] using
        normUsqShiftR_eq_liftMatR_sq_sub lam (revAdj G) z
    rw [hz_eq]
    let x : Option V → ℝ := matVec (liftMatR lam (revAdj G)) z
    have hrec : ∀ o : Option V, (∑ p : Option V, U p o * x p) = z o := fun o => by
      dsimp only [x, matVec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ q : Option V,
          (∑ p : Option V, U p o * (liftMatR lam (revAdj G) p q * z q)) =
          (if q = o then 1 else 0) * z q := fun q => by
        have h1 : (∑ p : Option V, U p o * (liftMatR lam (revAdj G) p q * z q)) =
            (∑ p : Option V, liftMatR lam G q p * U p o) * z q := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by
            rw [← liftMatR_transpose_eq_revAdj lam G p q]; ring
        rw [h1, hCU q o]
      simp_rw [hinner]
      simp
    have hle := hUT_contr x
    simp_rw [hrec] at hle
    linarith
  exact ⟨himp D, fun h => by
    have hrev : revAdj (revAdj D) = D := rfl
    have := himp (revAdj D) h
    simpa only [hrev] using this⟩

/-- **Exact Reverse-PSD Symmetry for Integer `q` (`M̃_{Φ_q}(D) ⪰ 0 ↔ M̃_{Φ_q}(Dᵀ) ⪰ 0`):** -/
theorem normUsqShift_psd_iff_revAdj {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] :
    (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShift q D w t) ↔
      (∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShift q (revAdj D) w t) :=
  normUsqShiftR_psd_iff_revAdj (q : ℝ) D


end

end LeanCH.DirectCapstone
