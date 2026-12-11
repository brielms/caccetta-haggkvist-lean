import Mathlib.Analysis.Matrix.Spectrum
import checkpoints.direct_capstone.DirectCH.Primitives
import checkpoints.direct_capstone.DirectCH.PhiFunctional

/-! # Direct Capstone §5.5: Vector-Valued `Φ_q`, `SPN` Duality, Contraction-`U`, & `OneNegSPN`

Vector-valued `Φ_q` (`vectorNormUsq`, `vectorNormUsqShift`), `SPN` duality,
doubly-stochastic `PA` master theorem, tight & interval circulants without
trigonometry, Contraction-`P` & symmetrized Contraction-`U` master theorems,
`PSD ⇒ Contraction-U`, the `(n + 1)`-dimensional lift `C_q`, and `OneNegSPN`
(unconditional `M̃_{Φ₂}(T) ∈ SPN` on every tournament).
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset

noncomputable section

/-! ### Part 16: Vector-Valued `QBQ` (`SPN` Dual), Doubly-Stochastic `PA` Master Theorem,
    Diregular Spectral-Gap Converse, and Unconditional All-`q` Interval & Tight Circulant Closures

Formalizes:
1. `vectorNormUsq` and `normUsq_of_vectorNormUsq`: vector-valued `QBQ` (`SPN` dual of
   `(J - q A)ᵀ (J - q A) - I`), whose nonnegativity on pairwise-nonnegative-inner-product vector
   weightings directly implies scalar `normUsqShift q D w (∑ w) ≥ 0` and hence literal `CH(q)`.
2. `vectorNormUsq_q2_nonneg`: unconditional vector-valued `QBQ` at `q = 2` for EVERY oriented
   graph (`(J - 2A)ᵀ(J - 2A) - I = (J - I - 2A)ᵀ(J - I - 2A) + 2(J - I - A - Aᵀ) ∈ SPN`).
3. `normUsqShift_of_diregular_spectral_gap`: exact converse of `normUsqShift_extremal_spectral_gap`
   for EVERY `r`-diregular digraph on `n ≥ qr + 1` vertices (all signed `w`, all `t ∈ ℝ`).
4. `normUsqShift_of_partition_perm_cover`: 3-line algebraic proof that any `r`-diregular digraph
   on `n = qr + 1` vertices admitting `q` permutations whose shifted out-neighborhoods partition
   `V \ {u}` satisfies `normUsqShift q D w t ≥ 0` for ALL signed `w` and ALL `t ∈ ℝ`.
5. `vectorNormUsq_of_doublyStochastic_PA` and `normUsqShift_of_doublyStochastic_PA`: master
   Jensen / Cauchy–Schwarz theorems proving BOTH vector-valued `QBQ` AND all-shift scalar
   `normUsqShift q D w t ≥ 0` whenever a sub-doubly-stochastic `P ≥ 0` satisfies `(PA)_{uu} = 0`
   and `q (PA)_{ux} ≤ 1`.
6. `normUsqShift_tightCirculant`, `vectorNormUsq_intervalCirculant`, and
   `normUsqShift_intervalCirculant`: unconditional all-`q`, all-`r` closures for EVERY tight
   circulant `C_{qr+1}(1..r)` (all signed `w`, all `t ∈ ℝ`, zero trigonometry!) and EVERY
   general interval circulant `C_n(1..r)` with `n ≥ qr + 1` (both Vector-QBQ and all-`t` scalar). -/

/-- Vector-valued `QBQ` / `SPN`-dual functional:
    `∑_u ‖(∑_x v_x) - q ∑_{z ∈ outN D u} v_z‖₂² - ∑_u ‖v_u‖₂²`.
    Nonnegativity for all vector families with `⟨v_u, v_z⟩ ≥ 0` is equivalent by SDP duality to
    `(J - q A)ᵀ (J - q A) - I ∈ PSD + ℝ_{≥0}^{n×n}` (`SPN`). -/
def vectorNormUsq {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) : ℝ :=
  (∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
    ∑ u : V, ∑ k : ι, (v u k) ^ 2

/-- Specialization of `vectorNormUsq` to 1D (`ι = Unit`) equals `normUsqShift` at `t = ∑ w`. -/
theorem normUsq_of_vectorNormUsq {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (hvec : 0 ≤ vectorNormUsq q D (fun u (_ : Unit) => w u)) :
    0 ≤ normUsqShift q D w (∑ u : V, w u) := by
  have heq : normUsqShift q D w (∑ u : V, w u) = vectorNormUsq q D (fun u (_ : Unit) => w u) := by
    unfold normUsqShift vectorNormUsq
    simp
  rw [heq]
  exact hvec

/-- **Unconditional Vector-Valued `QBQ` at `q = 2` (1-Line Exact `SPN` Decomposition):**
    For EVERY oriented graph `D` (`IsQFree D 2`) and EVERY vector weighting `v : V → ι → ℝ`
    with nonnegative Gram matrix `∀ u z, 0 ≤ ∑ k, v u k * v z k`, `0 ≤ vectorNormUsq 2 D v`. -/
theorem vectorNormUsq_q2_nonneg {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (D : V → V → Prop) [DecidableRel D] (hf : IsQFree D 2)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq 2 D v := by
  have hirr : ∀ u : V, ¬ D u u := fun u h => hf 1 (by decide) (by decide) u ⟨u, h, rfl⟩
  have hasym : ∀ u z : V, D u z → ¬ D z u := fun u z h1 h2 =>
    hf 2 (by decide) (by decide) u ⟨z, h1, u, h2, rfl⟩
  let g : V → ι → ℝ := fun u k =>
    (∑ x : V, v x k) - v u k - 2 * ∑ z ∈ outN D u, v z k
  have hsplit : vectorNormUsq 2 D v =
      (∑ u : V, ∑ k : ι, (g u k) ^ 2) + 2 * ∑ u : V, ∑ k : ι, v u k * g u k := by
    unfold vectorNormUsq
    have hterm : ∀ u : V, ∀ k : ι,
        ((∑ x : V, v x k) - (2 : ℕ) * ∑ z ∈ outN D u, v z k) ^ 2 - (v u k) ^ 2 =
          (g u k) ^ 2 + 2 * (v u k * g u k) := fun u k => by
      dsimp only [g]
      push_cast
      ring
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ u : V,
        (∑ k : ι, ((∑ x : V, v x k) - (2 : ℕ) * ∑ z ∈ outN D u, v z k) ^ 2) -
          (∑ k : ι, (v u k) ^ 2) =
        (∑ k : ι, (g u k) ^ 2) + 2 * (∑ k : ι, v u k * g u k) := fun u => by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm u, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  let G : V → V → ℝ := fun u z => ∑ k : ι, v u k * v z k
  have hG_sym : ∀ u z : V, G u z = G z u := fun u z => by
    dsimp only [G]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hcross_eq : (∑ u : V, ∑ k : ι, v u k * g u k) =
      ∑ u : V, ∑ z : V, (if u = z then 0 else if D u z then -G u z else G u z) := by
    have hrow : ∀ u : V, (∑ k : ι, v u k * g u k) =
        ∑ z : V, (if u = z then 0 else if D u z then -G u z else G u z) := by
      intro u
      have hterm : ∀ k : ι, v u k * g u k =
          ∑ z : V, v u k * (if u = z then 0 else if D u z then -v z k else v z k) := by
        intro k
        dsimp only [g]
        have hout : (∑ z ∈ outN D u, v z k) = ∑ z : V, if D u z then v z k else 0 :=
          sum_outN_eq D u (fun z => v z k)
        have hdiag : v u k = ∑ z : V, if u = z then v z k else 0 := by simp
        rw [hout, hdiag, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases huz : u = z
        · subst huz; simp [hirr u]
        · by_cases hduz : D u z
          · simp [huz, hduz]; ring
          · simp [huz, hduz]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases huz : u = z
      · simp [huz]
      · by_cases hduz : D u z
        · simp only [huz, ↓reduceIte, hduz, mul_neg, Finset.sum_neg_distrib]; rfl
        · simp only [huz, ↓reduceIte, hduz]; rfl
    simp_rw [hrow]
  have hcross_nn : 0 ≤ ∑ u : V, ∑ z : V, (if u = z then 0 else if D u z then -G u z else G u z) := by
    have hsplit_pair : ∀ u z : V,
        (if u = z then 0 else if D u z then -G u z else G u z) =
          (if ¬ u = z ∧ ¬ D u z ∧ ¬ D z u then G u z else 0) +
          ((if D z u then G u z else 0) - (if D u z then G u z else 0)) := by
      intro u z
      by_cases huz : u = z
      · subst huz; simp [hirr u]
      · by_cases hduz : D u z
        · simp [huz, hduz, hasym u z hduz]
        · by_cases hdzu : D z u
          · simp [huz, hduz, hdzu]
          · simp [huz, hduz, hdzu]
    simp_rw [hsplit_pair, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcancel : (∑ u : V, ∑ z : V, if D z u then G u z else 0) =
        ∑ u : V, ∑ z : V, if D u z then G u z else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hG_sym z u]
    have hne_nn : 0 ≤ ∑ u : V, ∑ z : V, if ¬ u = z ∧ ¬ D u z ∧ ¬ D z u then G u z else 0 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact hgram u z
        · exact le_rfl
    linarith
  have hg_nn : 0 ≤ ∑ u : V, ∑ k : ι, (g u k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsplit, hcross_eq]
  linarith

/-- **Exact Diregular Spectral-Gap Converse for `normUsqShift`:**
    For EVERY `r`-diregular digraph `D` on `n` vertices with `2 ≤ n` and `q * r + 1 ≤ n`,
    if `‖x‖₂² ≤ q² ‖A x‖₂²` for all `x ⊥ 1`, then `0 ≤ normUsqShift q D w t` for ALL signed
    `w : Fin n → ℝ` and ALL `t ∈ ℝ`. -/
theorem normUsqShift_of_diregular_spectral_gap {q r n : ℕ}
    (hn2 : 2 ≤ n) (hn : q * r + 1 ≤ n)
    (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (hgap : ∀ x : Fin n → ℝ, (∑ v, x v) = 0 →
      (∑ v, (x v) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ u, (∑ v ∈ outN D u, x v) ^ 2)
    (w : Fin n → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  let W : ℝ := ∑ v : Fin n, w v
  let α : ℝ := W / (n : ℝ)
  let x : Fin n → ℝ := fun v => w v - α
  have hx_sum : (∑ v : Fin n, x v) = 0 := by
    dsimp only [x, α, W]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (n : ℝ) * ((∑ v : Fin n, w v) / (n : ℝ)) = ∑ v : Fin n, w v :=
      mul_div_cancel₀ _ hn_pos.ne'
    linarith
  let Ax : Fin n → ℝ := fun u => ∑ v ∈ outN D u, x v
  have hsum_Ax : (∑ u : Fin n, Ax u) = 0 := by
    dsimp only [Ax]
    rw [sum_outN_eq_sum_inDeg_mul D x]
    have hconst : ∀ v : Fin n, ((inN D v).card : ℝ) * x v = (r : ℝ) * x v := fun v => by
      rw [(hreg v).2]
    simp_rw [hconst, ← Finset.mul_sum, hx_sum, mul_zero]
  have hAw : ∀ u : Fin n, (∑ v ∈ outN D u, w v) = (r : ℝ) * α + Ax u := fun u => by
    have hrew : ∀ v : Fin n, w v = α + x v := fun v => by dsimp only [x]; ring
    dsimp only [Ax]
    calc (∑ v ∈ outN D u, w v) = ∑ v ∈ outN D u, (α + x v) :=
          Finset.sum_congr rfl fun v _ => hrew v
      _ = (∑ _v ∈ outN D u, α) + ∑ v ∈ outN D u, x v := Finset.sum_add_distrib
      _ = (r : ℝ) * α + ∑ v ∈ outN D u, x v := by
          rw [Finset.sum_const, nsmul_eq_mul, (hreg u).1]
  have hS2 : (∑ v : Fin n, (w v) ^ 2) = (n : ℝ) * α ^ 2 + ∑ v : Fin n, (x v) ^ 2 := by
    have hterm : ∀ v : Fin n, (w v) ^ 2 = α ^ 2 + (2 * α) * x v + (x v) ^ 2 := fun v => by
      dsimp only [x]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hQ : (∑ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
      (n : ℝ) * (t - (q : ℝ) * (r : ℝ) * α) ^ 2 + (q : ℝ) ^ 2 * ∑ u : Fin n, (Ax u) ^ 2 := by
    have hterm : ∀ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 =
        (t - (q : ℝ) * (r : ℝ) * α) ^ 2 - (2 * (t - (q : ℝ) * (r : ℝ) * α) * (q : ℝ)) * Ax u +
          (q : ℝ) ^ 2 * (Ax u) ^ 2 := fun u => by rw [hAw u]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ax,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hW_eq : W = (n : ℝ) * α := by
    dsimp only [α]; exact (mul_div_cancel₀ W hn_pos.ne').symm
  have hgap_x : (∑ v : Fin n, (x v) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ u : Fin n, (Ax u) ^ 2 := hgap x hx_sum
  have hid : ((n : ℝ) - 1) * normUsqShift q D w t =
      (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 +
      (n : ℝ) * α ^ 2 * (((n : ℝ) - 1) ^ 2 - ((q : ℝ) * (r : ℝ)) ^ 2) +
      ((n : ℝ) - 1) * ((q : ℝ) ^ 2 * (∑ u : Fin n, (Ax u) ^ 2) - ∑ v : Fin n, (x v) ^ 2) := by
    unfold normUsqShift
    rw [hQ, hS2]
    change ((n : ℝ) - 1) * (((n : ℝ) * (t - (q : ℝ) * (r : ℝ) * α) ^ 2 +
        (q : ℝ) ^ 2 * ∑ u : Fin n, (Ax u) ^ 2) - t ^ 2 + W ^ 2 -
        ((n : ℝ) * α ^ 2 + ∑ v : Fin n, (x v) ^ 2)) = _
    rw [hW_eq]
    ring
  have hqr_le : (q : ℝ) * (r : ℝ) ≤ (n : ℝ) - 1 := by
    have : (q : ℝ) * (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hqr_nn : (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) := by positivity
  have hdiff_nn : 0 ≤ ((n : ℝ) - 1) ^ 2 - ((q : ℝ) * (r : ℝ)) ^ 2 := by
    nlinarith only [hqr_le, hqr_nn]
  have h1 : 0 ≤ (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (n : ℝ) * α ^ 2 * (((n : ℝ) - 1) ^ 2 - ((q : ℝ) * (r : ℝ)) ^ 2) :=
    mul_nonneg (mul_nonneg hn_pos.le (sq_nonneg α)) hdiff_nn
  have h3 : 0 ≤ ((n : ℝ) - 1) * ((q : ℝ) ^ 2 * (∑ u : Fin n, (Ax u) ^ 2) - ∑ v : Fin n, (x v) ^ 2) :=
    mul_nonneg hn1_pos.le (by linarith)
  have hprod_nn : 0 ≤ ((n : ℝ) - 1) * normUsqShift q D w t := by linarith
  nlinarith only [hn1_pos, hprod_nn]

/-- **3-Line Algebraic Partition-Permutation Theorem:**
    If an `r`-diregular digraph `D` on `n = q * r + 1` vertices (`q ≥ 1, r ≥ 1`) admits `q`
    permutations `π : Fin q → Equiv.Perm (Fin n)` whose shifted out-neighborhoods partition
    `V \ {u}` for every `u`, then `0 ≤ normUsqShift q D w t` for ALL signed `w` and ALL `t ∈ ℝ`. -/
theorem normUsqShift_of_partition_perm_cover {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (D : Fin (q * r + 1) → Fin (q * r + 1) → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (π : Fin q → Equiv.Perm (Fin (q * r + 1)))
    (hpart : ∀ u v : Fin (q * r + 1),
      (∑ j : Fin q, if D (π j u) v then (1 : ℝ) else 0) = if v = u then 0 else 1)
    (w : Fin (q * r + 1) → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  have hn2 : 2 ≤ q * r + 1 := by nlinarith
  refine normUsqShift_of_diregular_spectral_gap hn2 le_rfl D hreg ?_ w t
  intro x hx_sum
  let Ax : Fin (q * r + 1) → ℝ := fun u => ∑ v ∈ outN D u, x v
  have hneg : ∀ u : Fin (q * r + 1), (∑ j : Fin q, Ax (π j u)) = -x u := by
    intro u
    have hrew : ∀ j : Fin q, Ax (π j u) = ∑ v : Fin (q * r + 1), (if D (π j u) v then (1 : ℝ) else 0) * x v :=
      fun j => by
        dsimp only [Ax]
        rw [sum_outN_eq D (π j u) x]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ v : Fin (q * r + 1),
        (∑ j : Fin q, (if D (π j u) v then (1 : ℝ) else 0) * x v) =
          (if v = u then 0 else 1) * x v := fun v => by
      rw [← Finset.sum_mul, hpart u v]
    simp_rw [hinner]
    have hsplit : (∑ v : Fin (q * r + 1), (if v = u then (0 : ℝ) else 1) * x v) =
        (∑ v : Fin (q * r + 1), x v) - x u := by
      have hterm : ∀ v : Fin (q * r + 1),
          (if v = u then (0 : ℝ) else 1) * x v = x v - if v = u then x v else 0 := fun v => by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp
    rw [hsplit, hx_sum, zero_sub]
  have hpt : ∀ u : Fin (q * r + 1), (x u) ^ 2 ≤ (q : ℝ) * ∑ j : Fin q, (Ax (π j u)) ^ 2 := by
    intro u
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq (fun _ : Fin q => (1 : ℝ)) (fun j => Ax (π j u))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [hneg u, neg_sq] at hcs
    exact hcs
  calc (∑ u : Fin (q * r + 1), (x u) ^ 2)
      ≤ ∑ u : Fin (q * r + 1), (q : ℝ) * ∑ j : Fin q, (Ax (π j u)) ^ 2 :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = (q : ℝ) * ∑ j : Fin q, ∑ u : Fin (q * r + 1), (Ax (π j u)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (q : ℝ) * ∑ _j : Fin q, ∑ u : Fin (q * r + 1), (Ax u) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => Equiv.sum_comp (π j) (fun u => (Ax u) ^ 2)
    _ = (q : ℝ) ^ 2 * ∑ u : Fin (q * r + 1), (Ax u) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Doubly-Stochastic `PA` Master Theorem (Vector-Valued `QBQ` / `SPN`):**
    If a sub-doubly-stochastic matrix `P ≥ 0` satisfies `(PA)_{uu} = 0` and `q (PA)_{ux} ≤ 1`
    for all `u, x`, then `0 ≤ vectorNormUsq q D v` for EVERY vector weighting with `⟨v_u, v_z⟩ ≥ 0`. -/
theorem vectorNormUsq_of_doublyStochastic_PA {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) = 1)
    (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (hPA_diag : ∀ u, (∑ z : V, P u z * (if D z u then (1 : ℝ) else 0)) = 0)
    (hPA_le : ∀ u x, (q : ℝ) * (∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) ≤ 1)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  let R : V → V → ℝ := fun u x =>
    1 - (q : ℝ) * ∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)
  have hR_diag : ∀ u : V, R u u = 1 := fun u => by dsimp only [R]; rw [hPA_diag u]; ring
  have hR_nn : ∀ u x : V, 0 ≤ R u x := fun u x => by dsimp only [R]; linarith [hPA_le u x]
  let Y : V → ι → ℝ := fun z k => (∑ x : V, v x k) - (q : ℝ) * ∑ x ∈ outN D z, v x k
  have hPY : ∀ u : V, ∀ k : ι, (∑ z : V, P u z * Y z k) = ∑ x : V, R u x * v x k := by
    intro u k
    have hY_rew : ∀ z : V, Y z k =
        ∑ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k := fun z => by
      dsimp only [Y]
      rw [sum_outN_eq D z (fun x => v x k)]
      have hterm : ∀ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k =
          v x k - (q : ℝ) * (if D z x then v x k else 0) := fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hY_rew, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ z : V, P u z * ((1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k) =
        (P u z - (q : ℝ) * (P u z * (if D z x then (1 : ℝ) else 0))) * v x k := fun z => by ring
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, hP_row u, ← Finset.mul_sum]
    rfl
  have hjensen : ∀ u : V, ∀ k : ι, (∑ z : V, P u z * Y z k) ^ 2 ≤ ∑ z : V, P u z * (Y z k) ^ 2 := by
    intro u k
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq
      (fun z => Real.sqrt (P u z)) (fun z => Real.sqrt (P u z) * Y z k)
    have hl : (∑ z : V, Real.sqrt (P u z) * (Real.sqrt (P u z) * Y z k)) = ∑ z : V, P u z * Y z k :=
      Finset.sum_congr rfl fun z _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hP_nn u z)]
    have hr1 : (∑ z : V, (Real.sqrt (P u z)) ^ 2) = 1 := by
      calc (∑ z : V, (Real.sqrt (P u z)) ^ 2) = ∑ z : V, P u z :=
            Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP_nn u z)
        _ = 1 := hP_row u
    have hr2 : (∑ z : V, (Real.sqrt (P u z) * Y z k) ^ 2) = ∑ z : V, P u z * (Y z k) ^ 2 :=
      Finset.sum_congr rfl fun z _ => by
        rw [mul_pow, Real.sq_sqrt (hP_nn u z)]
    rw [hl, hr1, one_mul, hr2] at hcs
    exact hcs
  have hstep1 : (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) ≤
      ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := by
    calc (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2)
        = ∑ u : V, ∑ k : ι, (∑ z : V, P u z * Y z k) ^ 2 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by rw [hPY u k]
      _ ≤ ∑ u : V, ∑ k : ι, ∑ z : V, P u z * (Y z k) ^ 2 :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => hjensen u k
      _ = ∑ z : V, (∑ u : V, P u z) * (∑ k : ι, (Y z k) ^ 2) := by
          have hswap : ∀ u : V, (∑ k : ι, ∑ z : V, P u z * (Y z k) ^ 2) =
              ∑ z : V, P u z * (∑ k : ι, (Y z k) ^ 2) := fun u => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ z : V, 1 * (∑ k : ι, (Y z k) ^ 2) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (hP_col z) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := by simp
  have hstep2 : ∀ u : V, (∑ k : ι, (v u k) ^ 2) ≤ ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2 := by
    intro u
    have hexp : (∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) =
        ∑ x : V, ∑ y : V, (R u x * R u y) * (∑ k : ι, v x k * v y k) := by
      have hk : ∀ k : ι, (∑ x : V, R u x * v x k) ^ 2 =
          ∑ x : V, ∑ y : V, (R u x * R u y) * (v x k * v y k) := fun k => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hexp]
    have hdiag_term : (∑ k : ι, (v u k) ^ 2) =
        (R u u * R u u) * (∑ k : ι, v u k * v u k) := by
      rw [hR_diag u, one_mul, one_mul]
      refine Finset.sum_congr rfl fun k _ => sq (v u k)
    rw [hdiag_term]
    have hnn_inner : ∀ x y : V, 0 ≤ (R u x * R u y) * (∑ k : ι, v x k * v y k) := fun x y =>
      mul_nonneg (mul_nonneg (hR_nn u x) (hR_nn u y)) (hgram x y)
    refine le_trans ?_ (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnn_inner x y)
      (Finset.mem_univ u))
    exact Finset.single_le_sum (fun y _ => hnn_inner u y) (Finset.mem_univ u)
  have hsum2 : (∑ u : V, ∑ k : ι, (v u k) ^ 2) ≤
      ∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2 := Finset.sum_le_sum fun u _ => hstep2 u
  unfold vectorNormUsq
  linarith

/-- **Doubly-Stochastic `PA` Master Theorem (All Shifts `t ∈ ℝ`):**
    Under the exact same sub-doubly-stochastic hypothesis `(PA)_{uu} = 0` and `q (PA)_{ux} ≤ 1`,
    `0 ≤ normUsqShift q D w t` holds for EVERY `w ≥ 0` and EVERY `t ∈ ℝ`! -/
theorem normUsqShift_of_doublyStochastic_PA {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) = 1)
    (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (hPA_diag : ∀ u, (∑ z : V, P u z * (if D z u then (1 : ℝ) else 0)) = 0)
    (hPA_le : ∀ u x, (q : ℝ) * (∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) ≤ 1)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  let W : ℝ := ∑ u : V, w u
  let S2 : ℝ := ∑ u : V, (w u) ^ 2
  have hS2_le : S2 ≤ W ^ 2 := sum_sq_le_sq_sum_of_nonneg w hw
  let B : V → ℝ := fun u => (q : ℝ) * ∑ z : V, P u z * ∑ x ∈ outN D z, w x
  have hB_eq : ∀ u : V, B u =
      ∑ x : V, ((q : ℝ) * ∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) * w x := by
    intro u
    dsimp only [B]
    have hrew : ∀ z : V, P u z * ∑ x ∈ outN D z, w x =
        ∑ x : V, (P u z * (if D z x then (1 : ℝ) else 0)) * w x := fun z => by
      rw [sum_outN_eq D z w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, mul_assoc]
  have hB_nn : ∀ u : V, 0 ≤ B u := fun u => by
    dsimp only [B]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun z _ => mul_nonneg (hP_nn u z) (Finset.sum_nonneg fun x _ => hw x))
  have hB_le : ∀ u : V, B u ≤ W - w u := fun u => by
    rw [hB_eq u]
    have hW_sub : W - w u = ∑ x : V, (if x = u then (0 : ℝ) else 1) * w x := by
      have hterm : ∀ x : V, (if x = u then (0 : ℝ) else 1) * w x = w x - if x = u then w x else 0 :=
        fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp [W]
    rw [hW_sub]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxu : x = u
    · subst hxu; rw [hPA_diag x]; simp
    · simp only [hxu, ↓reduceIte, one_mul]
      have h1 := hPA_le u x
      have h2 := hw x
      nlinarith only [h1, h2]
  have hjensen : (∑ u : V, (t - B u) ^ 2) ≤ ∑ z : V, (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 := by
    have hrow_eq : ∀ u : V, t - B u = ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) := fun u => by
      dsimp only [B]
      have hterm : ∀ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) =
          P u z * t - (q : ℝ) * (P u z * ∑ x ∈ outN D z, w x) := fun z => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_row u, one_mul, ← Finset.mul_sum]
    have hpt : ∀ u : V, (t - B u) ^ 2 ≤ ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 := by
      intro u
      rw [hrow_eq u]
      have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq
        (fun z => Real.sqrt (P u z))
        (fun z => Real.sqrt (P u z) * (t - (q : ℝ) * ∑ x ∈ outN D z, w x))
      have hl : (∑ z : V, Real.sqrt (P u z) * (Real.sqrt (P u z) * (t - (q : ℝ) * ∑ x ∈ outN D z, w x))) =
          ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) :=
        Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, Real.mul_self_sqrt (hP_nn u z)]
      have hr1 : (∑ z : V, (Real.sqrt (P u z)) ^ 2) = 1 := by
        calc (∑ z : V, (Real.sqrt (P u z)) ^ 2) = ∑ z : V, P u z :=
              Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP_nn u z)
          _ = 1 := hP_row u
      have hr2 : (∑ z : V, (Real.sqrt (P u z) * (t - (q : ℝ) * ∑ x ∈ outN D z, w x)) ^ 2) =
          ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 :=
        Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hP_nn u z)]
      rw [hl, hr1, one_mul, hr2] at hcs
      exact hcs
    calc (∑ u : V, (t - B u) ^ 2)
        ≤ ∑ u : V, ∑ z : V, P u z * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 :=
          Finset.sum_le_sum fun u _ => hpt u
      _ = ∑ z : V, (∑ u : V, P u z) * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ z : V, 1 * (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hP_col z) (sq_nonneg _)
      _ = ∑ z : V, (t - (q : ℝ) * ∑ x ∈ outN D z, w x) ^ 2 := by simp
  have hlower : 0 ≤ (∑ u : V, (t - B u) ^ 2) - t ^ 2 + W ^ 2 - S2 := by
    by_cases ht0 : t ≤ 0
    · let v0 : V := Classical.arbitrary V
      have hterm : t ^ 2 ≤ (t - B v0) ^ 2 := by nlinarith only [ht0, hB_nn v0]
      have hsum : t ^ 2 ≤ ∑ u : V, (t - B u) ^ 2 :=
        le_trans hterm (Finset.single_le_sum (f := fun u => (t - B u) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ v0))
      linarith
    push Not at ht0
    by_cases htW : W ≤ t
    · let c : ℝ := t - W
      have hc : 0 ≤ c := by dsimp only [c]; linarith
      have hpt : ∀ u : V, (w u + c) ^ 2 ≤ (t - B u) ^ 2 := fun u => by
        have h1 : w u + c ≤ t - B u := by dsimp only [c]; linarith [hB_le u]
        have h2 : 0 ≤ w u + c := by linarith [hw u, hc]
        nlinarith only [h1, h2]
      have hsum : (∑ u : V, (w u + c) ^ 2) ≤ ∑ u : V, (t - B u) ^ 2 :=
        Finset.sum_le_sum fun u _ => hpt u
      have hexp : (∑ u : V, (w u + c) ^ 2) = S2 + 2 * c * W + (Fintype.card V : ℝ) * c ^ 2 := by
        have hterm : ∀ u : V, (w u + c) ^ 2 = (w u) ^ 2 + (2 * c) * w u + c ^ 2 := fun u => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        rfl
      have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      have ht_eq : t = W + c := by dsimp only [c]; ring
      rw [ht_eq] at hsum ⊢
      nlinarith only [hsum, hexp, hcard, sq_nonneg c]
    push Not at htW
    by_cases hgap : S2 ≤ W ^ 2 - t ^ 2
    · have hnn : 0 ≤ ∑ u : V, (t - B u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    push Not at hgap
    have hW2t2_pos : 0 < W ^ 2 - t ^ 2 := by nlinarith only [ht0, htW]
    have hS2_pos : 0 < S2 := by linarith
    have hwB : (∑ u : V, w u * B u) ≤ W ^ 2 - S2 := by
      have h1 : (∑ u : V, w u * B u) ≤ ∑ u : V, w u * (W - w u) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hB_le u) (hw u)
      have h2 : (∑ u : V, w u * (W - w u)) = W ^ 2 - S2 := by
        have hterm : ∀ u : V, w u * (W - w u) = W * w u - (w u) ^ 2 := fun u => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [W, S2]; ring
      linarith
    have hdot : S2 - W * (W - t) ≤ ∑ u : V, w u * (t - B u) := by
      have hterm : ∀ u : V, w u * (t - B u) = t * w u - w u * B u := fun u => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change S2 - W * (W - t) ≤ t * W - ∑ u : V, w u * B u
      linarith
    have hlhs_pos : 0 < S2 - W * (W - t) := by nlinarith only [ht0, htW, hgap]
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq w (fun u => t - B u)
    have hsq_le : (S2 - W * (W - t)) ^ 2 ≤ (∑ u : V, w u * (t - B u)) ^ 2 := by
      nlinarith only [hlhs_pos, hdot]
    have halg : (S2 - W * (W - t)) ^ 2 =
        S2 * (S2 - (W ^ 2 - t ^ 2)) + (W - t) ^ 2 * (W ^ 2 - S2) := by ring
    have hextra : 0 ≤ (W - t) ^ 2 * (W ^ 2 - S2) := mul_nonneg (sq_nonneg _) (by linarith)
    have hprod_le : S2 * (S2 - (W ^ 2 - t ^ 2)) ≤ S2 * (∑ u : V, (t - B u) ^ 2) := by linarith
    have hfinal : S2 - (W ^ 2 - t ^ 2) ≤ ∑ u : V, (t - B u) ^ 2 := by
      nlinarith only [hS2_pos, hprod_le]
    linarith
  unfold normUsqShift
  change 0 ≤ (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 + W ^ 2 - S2
  linarith

/-- **Doubly-Stochastic `PA` Criterion for Clipped `POS-NORM-USQ(q)` (Jensen):**
    under the sub-doubly-stochastic hypotheses of `normUsqShift_of_doublyStochastic_PA`
    (`P ≥ 0`, unit row sums, column sums `≤ 1`, `(PA)_{uu} = 0`, `q (PA)_{ux} ≤ 1`), the clipped
    inequality `∑ w_u² ≤ ∑_u max(W - q (Aw)_u, 0)²` holds for every `w ≥ 0`. This supplies the
    implication `(4) ⇒ (3)` of the extremal rigidity theorem whenever such a `P` exists
    (e.g. for every interval circulant `C_n(1, …, r)` with `n ≥ qr + 1`). -/
theorem posNormUsq_of_doublyStochastic_PA {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) = 1)
    (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (hPA_diag : ∀ u, (∑ z : V, P u z * (if D z u then (1 : ℝ) else 0)) = 0)
    (hPA_le : ∀ u x, (q : ℝ) * (∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) ≤ 1)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) :
    (∑ u : V, (w u) ^ 2) ≤
      ∑ u : V, (max ((∑ v : V, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2 := by
  let W : ℝ := ∑ u : V, w u
  let y : V → ℝ := fun z => W - (q : ℝ) * ∑ x ∈ outN D z, w x
  let B : V → ℝ := fun u => (q : ℝ) * ∑ z : V, P u z * ∑ x ∈ outN D z, w x
  have hB_eq : ∀ u : V, B u =
      ∑ x : V, ((q : ℝ) * ∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) * w x := by
    intro u
    dsimp only [B]
    have hrew : ∀ z : V, P u z * ∑ x ∈ outN D z, w x =
        ∑ x : V, (P u z * (if D z x then (1 : ℝ) else 0)) * w x := fun z => by
      rw [sum_outN_eq D z w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, mul_assoc]
  have hB_le : ∀ u : V, B u ≤ W - w u := fun u => by
    rw [hB_eq u]
    have hW_sub : W - w u = ∑ x : V, (if x = u then (0 : ℝ) else 1) * w x := by
      have hterm : ∀ x : V, (if x = u then (0 : ℝ) else 1) * w x = w x - if x = u then w x else 0 :=
        fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp [W]
    rw [hW_sub]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxu : x = u
    · subst hxu; rw [hPA_diag x]; simp
    · simp only [hxu, ↓reduceIte, one_mul]
      have h1 := hPA_le u x
      have h2 := hw x
      nlinarith only [h1, h2]
  have hrow_eq : ∀ u : V, W - B u = ∑ z : V, P u z * y z := fun u => by
    dsimp only [B, y]
    have hterm : ∀ z : V, P u z * (W - (q : ℝ) * ∑ x ∈ outN D z, w x) =
        P u z * W - (q : ℝ) * (P u z * ∑ x ∈ outN D z, w x) := fun z => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_row u, one_mul, ← Finset.mul_sum]
  -- pointwise: w_u ≤ W - B_u ≤ ∑_z P_uz max(y_z, 0)
  have hpt : ∀ u : V, (w u) ^ 2 ≤ ∑ z : V, P u z * (max (y z) 0) ^ 2 := by
    intro u
    have h0 : 0 ≤ w u := hw u
    have h1 : w u ≤ W - B u := by linarith [hB_le u]
    have h2 : W - B u ≤ ∑ z : V, P u z * max (y z) 0 := by
      rw [hrow_eq u]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hP_nn u z)
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq
      (fun z => Real.sqrt (P u z)) (fun z => Real.sqrt (P u z) * max (y z) 0)
    have hl : (∑ z : V, Real.sqrt (P u z) * (Real.sqrt (P u z) * max (y z) 0)) =
        ∑ z : V, P u z * max (y z) 0 :=
      Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, Real.mul_self_sqrt (hP_nn u z)]
    have hr1 : (∑ z : V, (Real.sqrt (P u z)) ^ 2) = 1 := by
      calc (∑ z : V, (Real.sqrt (P u z)) ^ 2) = ∑ z : V, P u z :=
            Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP_nn u z)
        _ = 1 := hP_row u
    have hr2 : (∑ z : V, (Real.sqrt (P u z) * max (y z) 0) ^ 2) =
        ∑ z : V, P u z * (max (y z) 0) ^ 2 :=
      Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hP_nn u z)]
    rw [hl, hr1, one_mul, hr2] at hcs
    have hsq : (w u) ^ 2 ≤ (∑ z : V, P u z * max (y z) 0) ^ 2 := by
      have h3 : w u ≤ ∑ z : V, P u z * max (y z) 0 := le_trans h1 h2
      nlinarith only [h0, h3]
    exact le_trans hsq hcs
  calc (∑ u : V, (w u) ^ 2)
      ≤ ∑ u : V, ∑ z : V, P u z * (max (y z) 0) ^ 2 := Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ z : V, (∑ u : V, P u z) * (max (y z) 0) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ z : V, 1 * (max (y z) 0) ^ 2 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hP_col z) (sq_nonneg _)
    _ = ∑ u : V, (max ((∑ v : V, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2 := by simp [y, W]

/-- Interval circulant `C_n(1, …, r)`: `i → j` iff `1 ≤ (j + n - i) % n ≤ r`. -/
def intervalCirculant (n r : ℕ) (i j : Fin n) : Prop :=
  1 ≤ (j.val + n - i.val) % n ∧ (j.val + n - i.val) % n ≤ r

instance instDecidableRelIntervalCirculant (n r : ℕ) : DecidableRel (intervalCirculant n r) := by
  intro i j; unfold intervalCirculant; infer_instance

/-- Cyclic addition permutation `i ↦ (i + k) % n` on `Fin n`. -/
private def cyclicShiftPerm {n : ℕ} (hn : 0 < n) (k : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.val + (n - k % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    have hk := Nat.mod_lt k hn
    dsimp only
    rw [Nat.mod_add_mod, add_assoc]
    have hmod : (k + (n - k % n)) % n = 0 := by
      have h1 : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
      have hmul : n * (k / n + 1) = n * (k / n) + n := by ring
      have h2 : k + (n - k % n) = n * (k / n + 1) := by omega
      rw [h2, Nat.mul_mod_right]
    rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    have hk := Nat.mod_lt k hn
    dsimp only
    rw [Nat.mod_add_mod, add_assoc]
    have hmod : ((n - k % n) + k) % n = 0 := by
      have h1 : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
      have hmul : n * (k / n + 1) = n * (k / n) + n := by ring
      have h2 : (n - k % n) + k = n * (k / n + 1) := by omega
      rw [h2, Nat.mul_mod_right]
    rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]

/-- Helper: cyclic distance after shifting source by `k`. -/
private lemma cyclic_dist_shift {n : ℕ} (hn : 0 < n) (u v : Fin n) (k : ℕ) :
    (v.val + n - (u.val + k) % n) % n = ((v.val + n - u.val) % n + (n - k % n)) % n := by
  have hu := u.isLt
  have hv := v.isLt
  have hk := Nat.mod_lt k hn
  have hum : (u.val + k) % n < n := Nat.mod_lt _ hn
  have h1 : (v.val + n - (u.val + k) % n) + (u.val + k) % n = v.val + n := by omega
  have hmod1 : ((v.val + n - (u.val + k) % n) + (u.val + k)) % n = v.val % n := by
    have : (v.val + n - (u.val + k) % n) + (u.val + k) =
        v.val + n + n * ((u.val + k) / n) := by
      have hdiv := Nat.div_add_mod (u.val + k) n
      omega
    rw [this]
    have : v.val + n + n * ((u.val + k) / n) = v.val + n * (1 + (u.val + k) / n) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  set d := (v.val + n - u.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn
  have hmod2 : ((d + (n - k % n)) + (u.val + k)) % n = v.val % n := by
    have hd_add : (d + u.val) % n = v.val % n := by
      have hdu : (v.val + n - u.val) + u.val = v.val + n := by omega
      calc (d + u.val) % n = ((v.val + n - u.val) + u.val) % n := by rw [Nat.mod_add_mod]
        _ = (v.val + n) % n := by rw [hdu]
        _ = v.val % n := Nat.add_mod_right _ _
    have hk_add : ((n - k % n) + k) % n = 0 := by
      have hdiv := Nat.div_add_mod k n
      have hmul : n * (k / n + 1) = n * (k / n) + n := by ring
      have : (n - k % n) + k = n * (k / n + 1) := by omega
      rw [this, Nat.mul_mod_right]
    have hrearr : (d + (n - k % n)) + (u.val + k) = (d + u.val) + ((n - k % n) + k) := by omega
    rw [hrearr, Nat.add_mod, hd_add, hk_add, add_zero, Nat.mod_mod]
  set a := (v.val + n - (u.val + k) % n) % n
  set b := (d + (n - k % n)) % n
  have ha : a < n := Nat.mod_lt _ hn
  have hb : b < n := Nat.mod_lt _ hn
  have heq : (a + (u.val + k)) % n = (b + (u.val + k)) % n := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, hmod1, hmod2]
  by_contra hne
  have hsub : (a + (u.val + k) % n) % n = (b + (u.val + k) % n) % n := by
    rw [Nat.add_mod, Nat.add_mod (a := b), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
    exact heq
  set m := (u.val + k) % n
  have hm : m < n := Nat.mod_lt _ hn
  by_cases ha1 : a + m < n <;> by_cases hb1 : b + m < n
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hsub; omega
  · have : (b + m) % n = b + m - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt ha1, this] at hsub; omega
  · have : (a + m) % n = a + m - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this, Nat.mod_eq_of_lt hb1] at hsub; omega
  · have h1' : (a + m) % n = a + m - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2' : (b + m) % n = b + m - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at hsub; omega

/-- Helper: `intervalCirculant n r` is `r`-diregular whenever `r < n`. -/
private lemma intervalCirculant_diregular {n r : ℕ} (hrn : r < n) :
    ∀ u : Fin n, (outN (intervalCirculant n r) u).card = r ∧ (inN (intervalCirculant n r) u).card = r := by
  have hn : 0 < n := by omega
  intro u
  constructor
  · have hset : outN (intervalCirculant n r) u =
        Finset.univ.image (fun s : Fin r => (⟨(u.val + s.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
      ext v
      simp only [outN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        set d := (v.val + n - u.val) % n
        refine ⟨⟨d - 1, by omega⟩, ?_⟩
        apply Fin.ext
        have hd_add : (u.val + d) % n = v.val := by
          have : (u.val + (v.val + n - u.val)) % n = v.val := by
            have h := u.isLt; have hv := v.isLt
            have heq : u.val + (v.val + n - u.val) = v.val + n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact this
        have hstep : u.val + (d - 1) + 1 = u.val + d := by omega
        dsimp only
        rw [hstep, hd_add]
      · rintro ⟨s, rfl⟩
        have hs := s.isLt
        have hdist : ((u.val + s.val + 1) % n + n - u.val) % n = s.val + 1 := by
          have h0 := cyclic_dist_shift hn ⟨0, hn⟩ ⟨(u.val + s.val + 1) % n, Nat.mod_lt _ hn⟩ u.val
          have hl : ((u.val + s.val + 1) % n + n - u.val) % n =
              ((u.val + s.val + 1) % n + n - (0 + u.val) % n) % n := by
            rw [zero_add, Nat.mod_eq_of_lt u.isLt]
          rw [hl, h0]
          have h1 : ((u.val + s.val + 1) % n + n - 0) % n = (u.val + s.val + 1) % n := by
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
          rw [h1, Nat.mod_add_mod]
          have h2 : u.val + s.val + 1 + (n - u.val % n) = (s.val + 1) + n := by
            rw [Nat.mod_eq_of_lt u.isLt]; omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [intervalCirculant]
        exact ⟨by omega, by omega⟩
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro s1 s2 h
      have hv : (u.val + s1.val + 1) % n = (u.val + s2.val + 1) % n := congrArg Fin.val h
      have h1 := s1.isLt; have h2 := s2.isLt; have hu := u.isLt
      apply Fin.ext
      by_cases c1 : u.val + s1.val + 1 < n <;> by_cases c2 : u.val + s2.val + 1 < n
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · have hmod2 : (u.val + s2.val + 1) % n = u.val + s2.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, hmod2] at hv; omega
      · have hmod1 : (u.val + s1.val + 1) % n = u.val + s1.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt c2] at hv; omega
      · have hmod1 : (u.val + s1.val + 1) % n = u.val + s1.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (u.val + s2.val + 1) % n = u.val + s2.val + 1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2] at hv; omega
  · have hset : inN (intervalCirculant n r) u =
        Finset.univ.image (fun s : Fin r => (⟨(u.val + (n - (s.val + 1))) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
      ext v
      simp only [inN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        set d := (u.val + n - v.val) % n
        refine ⟨⟨d - 1, by omega⟩, ?_⟩
        apply Fin.ext
        have hd_sub : (u.val + (n - d)) % n = v.val := by
          have hv := v.isLt; have hu := u.isLt
          have hdu : (v.val + d) % n = u.val := by
            have heq : v.val + (u.val + n - v.val) = u.val + n := by omega
            calc (v.val + d) % n = (v.val + (u.val + n - v.val)) % n := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (u.val + n) % n := by rw [heq]
              _ = u.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]
          have hd_lt : d < n := Nat.mod_lt _ hn
          calc (u.val + (n - d)) % n = ((v.val + d) % n + (n - d)) % n := by rw [hdu]
            _ = (v.val + d + (n - d)) % n := by rw [Nat.mod_add_mod]
            _ = (v.val + n) % n := by congr 1; omega
            _ = v.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        have hstep : d - 1 + 1 = d := by omega
        dsimp only
        rw [hstep, hd_sub]
      · rintro ⟨s, rfl⟩
        have hs := s.isLt
        have hdist : (u.val + n - (u.val + (n - (s.val + 1))) % n) % n = s.val + 1 := by
          rw [cyclic_dist_shift hn u u (n - (s.val + 1))]
          have hself : (u.val + n - u.val) % n = 0 := by
            have : u.val + n - u.val = n := by omega
            rw [this, Nat.mod_self]
          rw [hself, zero_add, Nat.mod_eq_of_lt (by omega : n - (s.val + 1) < n)]
          have hsub : n - (n - (s.val + 1)) = s.val + 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
        dsimp only [intervalCirculant]
        exact ⟨by omega, by omega⟩
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro s1 s2 h
      have hv : (u.val + (n - (s1.val + 1))) % n = (u.val + (n - (s2.val + 1))) % n :=
        congrArg Fin.val h
      have h1 := s1.isLt; have h2 := s2.isLt; have hu := u.isLt
      apply Fin.ext
      by_cases c1 : u.val + (n - (s1.val + 1)) < n <;> by_cases c2 : u.val + (n - (s2.val + 1)) < n
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · have hmod2 : (u.val + (n - (s2.val + 1))) % n = u.val + (n - (s2.val + 1)) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, hmod2] at hv; omega
      · have hmod1 : (u.val + (n - (s1.val + 1))) % n = u.val + (n - (s1.val + 1)) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt c2] at hv; omega
      · have hmod1 : (u.val + (n - (s1.val + 1))) % n = u.val + (n - (s1.val + 1)) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (u.val + (n - (s2.val + 1))) % n = u.val + (n - (s2.val + 1)) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2] at hv; omega

/-- Helper: shifted arc predicate on `intervalCirculant n r` under `cyclicShiftPerm hn (j * r)`. -/
private lemma intervalCirculant_shift_iff {q r n : ℕ} (hn : q * r + 1 ≤ n)
    (u v : Fin n) (j : Fin q) :
    intervalCirculant n r (cyclicShiftPerm (by omega) (j.val * r) u) v ↔
      j.val * r + 1 ≤ (v.val + n - u.val) % n ∧ (v.val + n - u.val) % n ≤ (j.val + 1) * r := by
  have hn_pos : 0 < n := by omega
  have hjr_lt : j.val * r < n := by
    have h1 : j.val + 1 ≤ q := j.isLt
    have h2 : (j.val + 1) * r ≤ q * r := Nat.mul_le_mul_right r h1
    nlinarith
  have hj1r_lt : (j.val + 1) * r < n := by
    have h1 : j.val + 1 ≤ q := j.isLt
    have h2 : (j.val + 1) * r ≤ q * r := Nat.mul_le_mul_right r h1
    omega
  set d := (v.val + n - u.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn_pos
  change 1 ≤ (v.val + n - (u.val + j.val * r) % n) % n ∧
      (v.val + n - (u.val + j.val * r) % n) % n ≤ r ↔
    j.val * r + 1 ≤ d ∧ d ≤ (j.val + 1) * r
  rw [cyclic_dist_shift hn_pos u v (j.val * r), Nat.mod_eq_of_lt hjr_lt]
  have hmul : (j.val + 1) * r = j.val * r + r := by ring
  by_cases hge : j.val * r ≤ d
  · have hmod : (d + (n - j.val * r)) % n = d - j.val * r := by
      have h1 : d + (n - j.val * r) = (d - j.val * r) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> omega
  · have hmod : (d + (n - j.val * r)) % n = d + n - j.val * r := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmod]
    constructor
    · intro ⟨_, h2⟩; omega
    · intro ⟨h1, _⟩; omega

/-- **Unconditional All-`q`, All-`r` Tight Circulant Closure (`normUsqShift ≥ 0`):**
    For EVERY `q ≥ 1`, EVERY `r ≥ 1`, EVERY signed `w : Fin (q * r + 1) → ℝ`, and EVERY `t ∈ ℝ`,
    `0 ≤ normUsqShift q (intervalCirculant (q * r + 1) r) w t`.
    Pure 3-line algebraic proof (zero trigonometry, zero complex numbers)! -/
theorem normUsqShift_tightCirculant {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (w : Fin (q * r + 1) → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q (intervalCirculant (q * r + 1) r) w t := by
  have hn_pos : 0 < q * r + 1 := by omega
  have hrn : r < q * r + 1 := by nlinarith
  refine normUsqShift_of_partition_perm_cover hq hr (intervalCirculant (q * r + 1) r)
    (intervalCirculant_diregular hrn) (fun j => cyclicShiftPerm hn_pos (j.val * r)) ?_ w t
  intro u v
  set d := (v.val + (q * r + 1) - u.val) % (q * r + 1)
  have hd_lt : d < q * r + 1 := Nat.mod_lt _ hn_pos
  have hcond : ∀ j : Fin q,
      intervalCirculant (q * r + 1) r (cyclicShiftPerm hn_pos (j.val * r) u) v ↔
        j.val * r + 1 ≤ d ∧ d ≤ (j.val + 1) * r :=
    fun j => intervalCirculant_shift_iff (le_refl (q * r + 1)) u v j
  by_cases hvu : v = u
  · subst hvu
    have hd0 : d = 0 := by
      dsimp only [d]
      have : v.val + (q * r + 1) - v.val = q * r + 1 := by omega
      rw [this, Nat.mod_self]
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ intervalCirculant (q * r + 1) r (cyclicShiftPerm hn_pos (j.val * r) v) v := by
      rw [hcond j, hd0]; omega
    simp [hnot]
  · simp only [hvu, ↓reduceIte]
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hu := u.isLt; have hv := v.isLt
      have hdiv : (q * r + 1) ∣ v.val + (q * r + 1) - u.val := Nat.dvd_of_mod_eq_zero hd0
      obtain ⟨k, hk⟩ := hdiv
      have : v.val = u.val := by
        rcases k with _ | _ | k
        · omega
        · omega
        · have hmul : (q * r + 1) * (k + 1 + 1) = (q * r + 1) * k + (q * r + 1) + (q * r + 1) := by ring
          omega
      exact hvu (Fin.ext this)
    have hq_pos : 0 < r := by omega
    have hd1 : d - 1 + 1 = d := by omega
    let j0 : Fin q := ⟨(d - 1) / r, by
      rw [Nat.div_lt_iff_lt_mul hq_pos]
      have : d ≤ q * r := by omega
      omega⟩
    have hj0_ok : intervalCirculant (q * r + 1) r (cyclicShiftPerm hn_pos (j0.val * r) u) v := by
      rw [hcond j0]
      have hdiv := Nat.div_add_mod (d - 1) r
      have hmod := Nat.mod_lt (d - 1) hq_pos
      have hcomm : (d - 1) / r * r = r * ((d - 1) / r) := Nat.mul_comm _ _
      dsimp only [j0]
      have hmul1 : ((d - 1) / r + 1) * r = r * ((d - 1) / r) + r := by ring
      omega
    have huniq : ∀ j : Fin q, j ≠ j0 →
        ¬ intervalCirculant (q * r + 1) r (cyclicShiftPerm hn_pos (j.val * r) u) v := by
      intro j hjne hok
      rw [hcond j] at hok
      rw [hcond j0] at hj0_ok
      have hne_val : j.val ≠ j0.val := fun h => hjne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have : j.val + 1 ≤ j0.val := hlt
        nlinarith
      · have : j0.val + 1 ≤ j.val := hgt
        nlinarith
    rw [Finset.sum_eq_single j0]
    · simp [hj0_ok]
    · intro j _ hjne; simp [huniq j hjne]
    · intro h; exact absurd (Finset.mem_univ j0) h

/-- Helper: build the doubly-stochastic shift matrix `P` for `intervalCirculant n r` (`n ≥ qr + 1`). -/
private lemma intervalCirculant_doublyStochastic {q r n : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hn : q * r + 1 ≤ n) :
    let P : Fin n → Fin n → ℝ := fun u z =>
      (∑ j : Fin q, if z = cyclicShiftPerm (by omega) (j.val * r) u then (1 : ℝ) else 0) / (q : ℝ)
    (∀ u z, 0 ≤ P u z) ∧
    (∀ u, (∑ z : Fin n, P u z) = 1) ∧
    (∀ z, (∑ u : Fin n, P u z) ≤ 1) ∧
    (∀ u, (∑ z : Fin n, P u z * (if intervalCirculant n r z u then (1 : ℝ) else 0)) = 0) ∧
    (∀ u x, (q : ℝ) * (∑ z : Fin n, P u z * (if intervalCirculant n r z x then (1 : ℝ) else 0)) ≤ 1) := by
  have hn_pos : 0 < n := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let π : Fin q → Equiv.Perm (Fin n) := fun j => cyclicShiftPerm hn_pos (j.val * r)
  let P : Fin n → Fin n → ℝ := fun u z =>
    (∑ j : Fin q, if z = π j u then (1 : ℝ) else 0) / (q : ℝ)
  have hPA_eval : ∀ u x : Fin n,
      (q : ℝ) * (∑ z : Fin n, P u z * (if intervalCirculant n r z x then (1 : ℝ) else 0)) =
        ∑ j : Fin q, if intervalCirculant n r (π j u) x then (1 : ℝ) else 0 := by
    intro u x
    dsimp only [P]
    rw [Finset.mul_sum]
    have hterm : ∀ z : Fin n,
        (q : ℝ) * (((∑ j : Fin q, if z = π j u then (1 : ℝ) else 0) / (q : ℝ)) *
          (if intervalCirculant n r z x then (1 : ℝ) else 0)) =
        ∑ j : Fin q, (if z = π j u then (1 : ℝ) else 0) *
          (if intervalCirculant n r z x then (1 : ℝ) else 0) := fun z => by
      rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne', Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (π j u)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ (π j u)) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u z
    exact div_nonneg (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num) hq_pos.le
  · intro u
    change (∑ z : Fin n, P u z) = 1
    dsimp only [P]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ j : Fin q, (∑ z : Fin n, if z = π j u then (1 : ℝ) else 0) = 1 := fun j => by
      simp
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hq_pos.ne']
  · intro z
    change (∑ u : Fin n, P u z) ≤ 1
    dsimp only [P]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ j : Fin q, (∑ u : Fin n, if z = π j u then (1 : ℝ) else 0) = 1 := fun j => by
      rw [Finset.sum_eq_single ((π j).symm z)]
      · simp
      · intro u _ hne
        have : z ≠ π j u := fun h => hne ((π j).symm_apply_eq.mpr h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ ((π j).symm z)) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hq_pos.ne', le_refl]
  · intro u
    change (∑ z : Fin n, P u z * (if intervalCirculant n r z u then (1 : ℝ) else 0)) = 0
    have hq_mul : (q : ℝ) * (∑ z : Fin n, P u z * (if intervalCirculant n r z u then (1 : ℝ) else 0)) = 0 := by
      rw [hPA_eval u u]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hd0 : (u.val + n - u.val) % n = 0 := by
        have : u.val + n - u.val = n := by omega
        rw [this, Nat.mod_self]
      have hnot : ¬ intervalCirculant n r (π j u) u := by
        rw [intervalCirculant_shift_iff hn u u j, hd0]; omega
      simp [hnot]
    exact (mul_eq_zero.mp hq_mul).resolve_left hq_pos.ne'
  · intro u x
    change (q : ℝ) * (∑ z : Fin n, P u z * (if intervalCirculant n r z x then (1 : ℝ) else 0)) ≤ 1
    rw [hPA_eval u x]
    set d := (x.val + n - u.val) % n
    by_cases hband : 1 ≤ d ∧ d ≤ q * r
    · have hr_pos : 0 < r := by omega
      have hd1 : d - 1 + 1 = d := by omega
      let j0 : Fin q := ⟨(d - 1) / r, by rw [Nat.div_lt_iff_lt_mul hr_pos]; omega⟩
      have huniq : ∀ j : Fin q, j ≠ j0 → ¬ intervalCirculant n r (π j u) x := by
        intro j hjne hok
        rw [intervalCirculant_shift_iff hn u x j] at hok
        change j.val * r + 1 ≤ d ∧ d ≤ (j.val + 1) * r at hok
        have hdiv := Nat.div_add_mod (d - 1) r
        have hmod := Nat.mod_lt (d - 1) hr_pos
        have hcomm : (d - 1) / r * r = r * ((d - 1) / r) := Nat.mul_comm _ _
        have hmul1 : ((d - 1) / r + 1) * r = r * ((d - 1) / r) + r := by ring
        have hj0_lo : j0.val * r + 1 ≤ d := by dsimp only [j0]; omega
        have hj0_hi : d ≤ (j0.val + 1) * r := by dsimp only [j0]; omega
        have hne_val : j.val ≠ j0.val := fun h => hjne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : j.val + 1 ≤ j0.val := hlt; nlinarith
        · have : j0.val + 1 ≤ j.val := hgt; nlinarith
      rw [Finset.sum_eq_single j0]
      · split_ifs <;> norm_num
      · intro j _ hjne; simp [huniq j hjne]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · have hzero : (∑ j : Fin q, if intervalCirculant n r (π j u) x then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ intervalCirculant n r (π j u) x := by
          rw [intervalCirculant_shift_iff hn u x j]
          intro ⟨h1, h2⟩
          have hj : j.val + 1 ≤ q := j.isLt
          have hle : (j.val + 1) * r ≤ q * r := Nat.mul_le_mul_right r hj
          exact hband ⟨by omega, by omega⟩
        simp [hnot]
      rw [hzero]; norm_num

/-- **Unconditional All-`q` Vector-Valued `QBQ` (`SPN`) on Every Interval Circulant `C_n(1..r)` (`n ≥ qr + 1`):**
    Covers even non-tight singular circulants such as `C_8(1,2)`, `C_12(1,2,3)`, `C_14(1,2,3,4)`. -/
theorem vectorNormUsq_intervalCirculant {q r n : ℕ} {ι : Type*} [Fintype ι]
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hn : q * r + 1 ≤ n)
    (v : Fin n → ι → ℝ) (hgram : ∀ u z : Fin n, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q (intervalCirculant n r) v := by
  have ⟨h1, h2, h3, h4, h5⟩ := intervalCirculant_doublyStochastic hq hr hn
  exact vectorNormUsq_of_doublyStochastic_PA q (intervalCirculant n r) _ h1 h2 h3 h4 h5 v hgram

/-- **Unconditional All-`q`, All-Shift `normUsqShift ≥ 0` on Every Interval Circulant `C_n(1..r)` (`n ≥ qr + 1`):**
    Holds for EVERY `w ≥ 0` and EVERY `t ∈ ℝ`! -/
theorem normUsqShift_intervalCirculant {q r n : ℕ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hn : q * r + 1 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ u, 0 ≤ w u) (t : ℝ) :
    0 ≤ normUsqShift q (intervalCirculant n r) w t := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have ⟨h1, h2, h3, h4, h5⟩ := intervalCirculant_doublyStochastic hq hr hn
  exact normUsqShift_of_doublyStochastic_PA q (intervalCirculant n r) _ h1 h2 h3 h4 h5 w hw t

/-- **Clipped `POS-NORM-USQ(q)` on Every Interval Circulant `C_n(1..r)` (`n ≥ qr + 1`):**
    the uniform shift average `P` is a doubly-stochastic `PA` witness, so the clipped inequality
    `∑ w_u² ≤ ∑_u max(W - q (Aw)_u, 0)²` holds for every `w ≥ 0`. -/
theorem posNormUsq_intervalCirculant {q r n : ℕ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hn : q * r + 1 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ u, 0 ≤ w u) :
    (∑ u : Fin n, (w u) ^ 2) ≤
      ∑ u : Fin n, (max ((∑ v : Fin n, w v) - (q : ℝ) * ∑ v ∈ outN (intervalCirculant n r) u, w v) 0) ^ 2 := by
  have ⟨h1, h2, h3, h4, h5⟩ := intervalCirculant_doublyStochastic hq hr hn
  exact posNormUsq_of_doublyStochastic_PA q (intervalCirculant n r) _ h1 h2 h3 h4 h5 w hw


/-- **Direct Bridge from Vector-Valued `Φ_q` (`SPN`) to Literal `CH`:** -/
theorem literal_CH_of_vectorNormUsq
    (hvec : ∀ q m : ℕ, 3 ≤ q → 1 ≤ m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q →
        ∀ (v : Fin m → Unit → ℝ), (∀ u z, 0 ≤ ∑ k : Unit, v u k * v z k) →
          0 ≤ vectorNormUsq q D v) :
    CH.CaccettaHaggkvistConjecture := by
  refine literal_CH_of_normUsq_at_W fun q m hq hm D _ hf => ?_
  exact normUsq_of_vectorNormUsq q D (fun _ => 1)
    (hvec q m hq hm D hf (fun _ _ => 1) (fun _ _ => by norm_num))

/-- **General Contraction-`P` Master Theorem (Vector-Valued `Φ_q` / `SPN`):**
    Drops nonnegativity of `P`: for ANY Euclidean contraction `P` (`‖Py‖₂ ≤ ‖y‖₂`) satisfying
    `P (J - q A) ≥ I` entrywise, `0 ≤ vectorNormUsq q D v` for every nonnegative-Gram vector family. -/
theorem vectorNormUsq_of_contraction {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_contr : ∀ y : V → ℝ, (∑ u : V, (∑ z : V, P u z * y z) ^ 2) ≤ ∑ z : V, (y z) ^ 2)
    (hR_ge : ∀ u x : V, (if u = x then (1 : ℝ) else 0) ≤
      ∑ z : V, P u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)))
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  let R : V → V → ℝ := fun u x =>
    ∑ z : V, P u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))
  have hR_nn : ∀ u x : V, 0 ≤ R u x := fun u x => by
    have h := hR_ge u x
    split_ifs at h <;> linarith
  have hR_diag : ∀ u : V, 1 ≤ R u u := fun u => by simpa [R] using hR_ge u u
  let Y : V → ι → ℝ := fun z k => (∑ x : V, v x k) - (q : ℝ) * ∑ x ∈ outN D z, v x k
  have hPY : ∀ u : V, ∀ k : ι, (∑ z : V, P u z * Y z k) = ∑ x : V, R u x * v x k := by
    intro u k
    have hY_rew : ∀ z : V, Y z k =
        ∑ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k := fun z => by
      dsimp only [Y]
      rw [sum_outN_eq D z (fun x => v x k)]
      have hterm : ∀ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k =
          v x k - (q : ℝ) * (if D z x then v x k else 0) := fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hY_rew, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ z : V, P u z * ((1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k) =
        (P u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))) * v x k := fun z => by ring
    simp_rw [hterm, ← Finset.sum_mul]
    rfl
  have hstep1 : (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) ≤
      ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := by
    calc (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2)
        = ∑ u : V, ∑ k : ι, (∑ z : V, P u z * Y z k) ^ 2 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by rw [hPY u k]
      _ = ∑ k : ι, ∑ u : V, (∑ z : V, P u z * Y z k) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : ι, ∑ z : V, (Y z k) ^ 2 :=
          Finset.sum_le_sum fun k _ => hP_contr (fun z => Y z k)
      _ = ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := Finset.sum_comm
  have hstep2 : ∀ u : V, (∑ k : ι, (v u k) ^ 2) ≤ ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2 := by
    intro u
    have hexp : (∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) =
        ∑ x : V, ∑ y : V, (R u x * R u y) * (∑ k : ι, v x k * v y k) := by
      have hk : ∀ k : ι, (∑ x : V, R u x * v x k) ^ 2 =
          ∑ x : V, ∑ y : V, (R u x * R u y) * (v x k * v y k) := fun k => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hexp]
    have hdiag_le : (∑ k : ι, (v u k) ^ 2) ≤ (R u u * R u u) * (∑ k : ι, v u k * v u k) := by
      have hsq : (∑ k : ι, (v u k) ^ 2) = ∑ k : ι, v u k * v u k :=
        Finset.sum_congr rfl fun k _ => sq (v u k)
      have h1 : 1 ≤ R u u * R u u := by nlinarith [hR_diag u]
      have hnn : 0 ≤ ∑ k : ι, v u k * v u k := hgram u u
      rw [hsq]
      nlinarith
    have hnn_inner : ∀ x y : V, 0 ≤ (R u x * R u y) * (∑ k : ι, v x k * v y k) := fun x y =>
      mul_nonneg (mul_nonneg (hR_nn u x) (hR_nn u y)) (hgram x y)
    refine le_trans hdiag_le (le_trans ?_
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnn_inner x y) (Finset.mem_univ u)))
    exact Finset.single_le_sum (fun y _ => hnn_inner u y) (Finset.mem_univ u)
  have hsum2 : (∑ u : V, ∑ k : ι, (v u k) ^ 2) ≤
      ∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2 := Finset.sum_le_sum fun u _ => hstep2 u
  unfold vectorNormUsq
  linarith

/-- Every sub-doubly-stochastic nonnegative matrix is a Euclidean contraction. -/
theorem subDoublyStochastic_isContraction {V : Type*} [Fintype V]
    (P : V → V → ℝ) (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) ≤ 1) (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (y : V → ℝ) :
    (∑ u : V, (∑ z : V, P u z * y z) ^ 2) ≤ ∑ z : V, (y z) ^ 2 := by
  have hpt : ∀ u : V, (∑ z : V, P u z * y z) ^ 2 ≤ ∑ z : V, P u z * (y z) ^ 2 := fun u => by
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq
      (fun z => Real.sqrt (P u z)) (fun z => Real.sqrt (P u z) * y z)
    have hl : (∑ z : V, Real.sqrt (P u z) * (Real.sqrt (P u z) * y z)) = ∑ z : V, P u z * y z :=
      Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, Real.mul_self_sqrt (hP_nn u z)]
    have hr1 : (∑ z : V, (Real.sqrt (P u z)) ^ 2) = ∑ z : V, P u z :=
      Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP_nn u z)
    have hr2 : (∑ z : V, (Real.sqrt (P u z) * y z) ^ 2) = ∑ z : V, P u z * (y z) ^ 2 :=
      Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hP_nn u z)]
    rw [hl, hr1, hr2] at hcs
    have hy2_nn : 0 ≤ ∑ z : V, P u z * (y z) ^ 2 :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hP_nn u z) (sq_nonneg _)
    exact le_trans hcs (by nlinarith [hP_row u])
  calc (∑ u : V, (∑ z : V, P u z * y z) ^ 2)
      ≤ ∑ u : V, ∑ z : V, P u z * (y z) ^ 2 := Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ z : V, (∑ u : V, P u z) * (y z) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ z : V, 1 * (y z) ^ 2 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hP_col z) (sq_nonneg _)
    _ = ∑ z : V, (y z) ^ 2 := by simp


/-- **Unconditional Sink / DAG Closure for Vector-Valued `Φ_q` (`SPN`, All `q`):**
    If `D` has a sink `v₀`, then `0 ≤ vectorNormUsq q D v` for every nonnegative-Gram vector family. -/
theorem vectorNormUsq_of_sink {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v₀ : V) (hsink : outN D v₀ = ∅)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  unfold vectorNormUsq
  have hterm : (∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D v₀, v z k) ^ 2) =
      ∑ x : V, ∑ y : V, ∑ k : ι, v x k * v y k := by
    rw [hsink]
    simp only [Finset.sum_empty, mul_zero, sub_zero]
    have hk : ∀ k : ι, (∑ x : V, v x k) ^ 2 = ∑ x : V, ∑ y : V, v x k * v y k := fun k => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    simp_rw [hk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hdiag : (∑ u : V, ∑ k : ι, (v u k) ^ 2) ≤ ∑ x : V, ∑ y : V, ∑ k : ι, v x k * v y k := by
    refine Finset.sum_le_sum fun x _ => ?_
    have heq : (∑ k : ι, (v x k) ^ 2) = ∑ k : ι, v x k * v x k :=
      Finset.sum_congr rfl fun k _ => sq (v x k)
    rw [heq]
    exact Finset.single_le_sum (fun y _ => hgram x y) (Finset.mem_univ x)
  have hle : (∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D v₀, v z k) ^ 2) ≤
      ∑ u : V, ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 :=
    Finset.single_le_sum (f := fun u => ∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2)
      (fun u _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ v₀)
  linarith


/-! ### Part 18: Symmetrized Contraction-`U` Master Theorem, All-Shift Vector `Φ_q`
    Modular Substitution & Strong-Connectivity Reduction, Strict Tight-Circulant
    Spectral Gap, and No-Tight-Boundary-Zero Theorem -/

/-- **Symmetrized Contraction-`U` Master Theorem (Unifies `q = 2` Exact `SPN` and Contraction-`P`):**
    For ANY Euclidean contraction `U : V → V → ℝ` (`‖Uy‖₂ ≤ ‖y‖₂`) satisfying the symmetrized
    entrywise inequality `(U (J - q A))_{ux} + (U (J - q A))_{xu} ≥ 2 · 1_{u=x}`,
    `0 ≤ vectorNormUsq q D v` for every nonnegative-Gram vector family (`M_{Φ_q}(D) ∈ SPN`).
    Taking `U = I` at `q = 2` recovers `vectorNormUsq_q2_nonneg` immediately. -/
theorem vectorNormUsq_of_symContraction {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (U : V → V → ℝ)
    (hU_contr : ∀ y : V → ℝ, (∑ u : V, (∑ z : V, U u z * y z) ^ 2) ≤ ∑ z : V, (y z) ^ 2)
    (hSym_ge : ∀ u x : V, (if u = x then (2 : ℝ) else 0) ≤
      (∑ z : V, U u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))) +
      (∑ z : V, U x z * (1 - (q : ℝ) * (if D z u then (1 : ℝ) else 0))))
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  let R : V → V → ℝ := fun u x =>
    ∑ z : V, U u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))
  let G : V → V → ℝ := fun u x => ∑ k : ι, v u k * v x k
  let Y : V → ι → ℝ := fun z k => (∑ x : V, v x k) - (q : ℝ) * ∑ x ∈ outN D z, v x k
  have hG_sym : ∀ u x : V, G u x = G x u := fun u x =>
    Finset.sum_congr rfl fun k _ => mul_comm (v u k) (v x k)
  have hUY : ∀ u : V, ∀ k : ι, (∑ z : V, U u z * Y z k) = ∑ x : V, R u x * v x k := by
    intro u k
    have hY_rew : ∀ z : V, Y z k =
        ∑ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k := fun z => by
      dsimp only [Y]
      rw [sum_outN_eq D z (fun x => v x k)]
      have hterm : ∀ x : V, (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k =
          v x k - (q : ℝ) * (if D z x then v x k else 0) := fun x => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hY_rew, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ z : V, U u z * ((1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0)) * v x k) =
        (U u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))) * v x k := fun z => by ring
    simp_rw [hterm, ← Finset.sum_mul]
    rfl
  have hstep1 : (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) ≤
      ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := by
    calc (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2)
        = ∑ u : V, ∑ k : ι, (∑ z : V, U u z * Y z k) ^ 2 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by rw [hUY u k]
      _ = ∑ k : ι, ∑ u : V, (∑ z : V, U u z * Y z k) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : ι, ∑ z : V, (Y z k) ^ 2 :=
          Finset.sum_le_sum fun k _ => hU_contr (fun z => Y z k)
      _ = ∑ z : V, ∑ k : ι, (Y z k) ^ 2 := Finset.sum_comm
  have hsq_lb : ∀ u : V, ∀ k : ι,
      2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2) ≤
        (∑ x : V, R u x * v x k) ^ 2 - (v u k) ^ 2 := fun u k => by
    have hnn : 0 ≤ ((∑ x : V, R u x * v x k) - v u k) ^ 2 := sq_nonneg _
    nlinarith only [hnn]
  have hcross_eq : (∑ u : V, ∑ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2)) =
      ∑ u : V, ∑ x : V, (R u x + R x u - if u = x then (2 : ℝ) else 0) * G u x := by
    have h1 : (∑ u : V, ∑ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2)) =
        2 * (∑ u : V, ∑ x : V, R u x * G u x) - 2 * (∑ u : V, G u u) := by
      have hA : (∑ u : V, ∑ k : ι, v u k * (∑ x : V, R u x * v x k)) =
          ∑ u : V, ∑ x : V, R u x * G u x := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hinner : ∀ k : ι, v u k * (∑ x : V, R u x * v x k) =
            ∑ x : V, R u x * (v u k * v x k) := fun k => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      have hB : (∑ u : V, ∑ k : ι, (v u k) ^ 2) = ∑ u : V, G u u := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => sq (v u k)
      have hpt : ∀ u : V, ∀ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2) =
          2 * (v u k * (∑ x : V, R u x * v x k)) - 2 * (v u k) ^ 2 := fun u k => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hB]
    have h2 : (∑ u : V, ∑ x : V, R x u * G u x) = ∑ u : V, ∑ x : V, R u x * G u x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by rw [hG_sym x u]
    have h3 : (∑ u : V, ∑ x : V, (if u = x then (2 : ℝ) else 0) * G u x) = 2 * ∑ u : V, G u u := by
      have hterm : ∀ u : V, (∑ x : V, (if u = x then (2 : ℝ) else 0) * G u x) = 2 * G u u := fun u => by
        simp [ite_mul, zero_mul]
      simp_rw [hterm, ← Finset.mul_sum]
    have h4 : (∑ u : V, ∑ x : V, (R u x + R x u - if u = x then (2 : ℝ) else 0) * G u x) =
        (∑ u : V, ∑ x : V, R u x * G u x) + (∑ u : V, ∑ x : V, R x u * G u x) -
        (∑ u : V, ∑ x : V, (if u = x then (2 : ℝ) else 0) * G u x) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h4, h2, h3]
    ring
  have hcross_nn : 0 ≤ ∑ u : V, ∑ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2) := by
    rw [hcross_eq]
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun x _ => ?_
    have hcoeff : 0 ≤ R u x + R x u - if u = x then (2 : ℝ) else 0 := by
      have h := hSym_ge u x
      dsimp only [R]
      linarith
    exact mul_nonneg hcoeff (hgram u x)
  have hsum_lb : (∑ u : V, ∑ k : ι, 2 * (v u k * (∑ x : V, R u x * v x k) - (v u k) ^ 2)) ≤
      (∑ u : V, ∑ k : ι, (∑ x : V, R u x * v x k) ^ 2) - ∑ u : V, ∑ k : ι, (v u k) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ => hsq_lb u k
  unfold vectorNormUsq
  linarith

/-- **Symmetrized Sub-Doubly-Stochastic `PA` Criterion (`SPN`):**
    Relaxes `q (PA)_{ux} ≤ 1` to the symmetrized pair bound `q ((PA)_{ux} + (PA)_{xu}) ≤ 2`
    (with `(PA)_{uu} = 0`), recovering `q = 2` at `P = I` and widening `q = 3` LP coverage by ~9x. -/
theorem vectorNormUsq_of_symDoublyStochastic_PA {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (P : V → V → ℝ)
    (hP_nn : ∀ u z, 0 ≤ P u z)
    (hP_row : ∀ u, (∑ z : V, P u z) = 1)
    (hP_col : ∀ z, (∑ u : V, P u z) ≤ 1)
    (hPA_diag : ∀ u, (∑ z : V, P u z * (if D z u then (1 : ℝ) else 0)) = 0)
    (hPA_sym : ∀ u x, (q : ℝ) *
      ((∑ z : V, P u z * (if D z x then (1 : ℝ) else 0)) +
       (∑ z : V, P x z * (if D z u then (1 : ℝ) else 0))) ≤ 2)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) :
    0 ≤ vectorNormUsq q D v := by
  refine vectorNormUsq_of_symContraction q D P
    (subDoublyStochastic_isContraction P hP_nn (fun u => (hP_row u).le) hP_col) ?_ v hgram
  intro u x
  have hrow : ∀ a b : V, (∑ z : V, P a z * (1 - (q : ℝ) * (if D z b then (1 : ℝ) else 0))) =
      1 - (q : ℝ) * ∑ z : V, P a z * (if D z b then (1 : ℝ) else 0) := fun a b => by
    have hterm : ∀ z : V, P a z * (1 - (q : ℝ) * (if D z b then (1 : ℝ) else 0)) =
        P a z - (q : ℝ) * (P a z * (if D z b then (1 : ℝ) else 0)) := fun z => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, hP_row a, ← Finset.mul_sum]
  rw [hrow u x, hrow x u]
  by_cases hux : u = x
  · subst hux
    simp only [↓reduceIte, hPA_diag u]
    linarith
  · simp only [hux, ↓reduceIte]
    linarith [hPA_sym u x]

/-- **Vector-Valued Density-Window Theorem at `t = W` (All `q`):**
    Whenever `q ∑_{u→z} ⟨v_u, v_z⟩ ≤ ‖∑ v_u‖₂² - ∑ ‖v_u‖₂²`, `0 ≤ vectorNormUsq q D v`. -/
theorem vectorNormUsq_of_gram_arc_le {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ)
    (hdens : (q : ℝ) * (∑ u : V, ∑ z ∈ outN D u, ∑ k : ι, v u k * v z k) ≤
      (∑ k : ι, (∑ u : V, v u k) ^ 2) - ∑ u : V, ∑ k : ι, (v u k) ^ 2) :
    0 ≤ vectorNormUsq q D v := by
  let g : V → ι → ℝ := fun u k => (∑ x : V, v x k) - v u k - (q : ℝ) * ∑ z ∈ outN D u, v z k
  have hexp : vectorNormUsq q D v =
      (∑ u : V, ∑ k : ι, (g u k) ^ 2) + 2 * (∑ u : V, ∑ k : ι, v u k * g u k) := by
    unfold vectorNormUsq
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ u : V,
        ((∑ k : ι, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
          ∑ k : ι, (v u k) ^ 2) =
        (∑ k : ι, (g u k) ^ 2) + 2 * (∑ k : ι, v u k * g u k) := fun u => by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [g]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : (∑ u : V, ∑ k : ι, v u k * g u k) =
      (∑ k : ι, (∑ u : V, v u k) ^ 2) - (∑ u : V, ∑ k : ι, (v u k) ^ 2) -
      (q : ℝ) * (∑ u : V, ∑ z ∈ outN D u, ∑ k : ι, v u k * v z k) := by
    have hpt : ∀ u : V, ∀ k : ι, v u k * g u k =
        v u k * (∑ x : V, v x k) - (v u k) ^ 2 - (q : ℝ) * (v u k * ∑ z ∈ outN D u, v z k) :=
      fun u k => by dsimp only [g]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, sq]
    · congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
  rw [hexp, hcross]
  have hg_nn : 0 ≤ ∑ u : V, ∑ k : ι, (g u k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **All-Shift Vector-Valued `Φ_q` Functional (`SPN` Dual of `M̃_{Φ_q}`):**
    `∑_k Φ_q(D, v_·k, t_k)`, whose minimum over `t ∈ ℝ^ι` equals `⟨M̃_{Φ_q}(D), G⟩`. -/
def vectorNormUsqShift {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) : ℝ :=
  ∑ k : ι, normUsqShift q D (fun u => v u k) (t k)

/-- At `t = ∑ u, v u`, `vectorNormUsqShift` reduces identically to `vectorNormUsq`. -/
theorem vectorNormUsqShift_at_sum {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) :
    vectorNormUsqShift q D v (fun k => ∑ u : V, v u k) = vectorNormUsq q D v := by
  unfold vectorNormUsqShift vectorNormUsq normUsqShift
  have hcancel : ∀ k : ι,
      ((∑ u : V, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
        (∑ x : V, v x k) ^ 2 + (∑ x : V, v x k) ^ 2 - ∑ u : V, (v u k) ^ 2) =
      (∑ u : V, ((∑ x : V, v x k) - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2) -
        ∑ u : V, (v u k) ^ 2 := fun k => by ring
  simp_rw [hcancel, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k u => (v u k) ^ 2)]

/-- **Exact Unification Identity for All-Shift Vector `Φ_q` (`M̃_{Φ_q} ∈ SPN`):**
    `vectorNormUsqShift q D v t = ⟨M̃_{Φ_q}(D), G⟩ + ‖(n - 1) t - q ∑_u (A v)_u‖₂² / (n - 1)`. -/
theorem vectorNormUsqShift_eq_mSubMatForm_sum {V ι : Type*} [Fintype V] [Fintype ι]
    (hcard : 2 ≤ Fintype.card V) (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) :
    vectorNormUsqShift q D v t =
      (∑ k : ι, mSubMatForm (adjMat D) q (fun u => v u k)) +
      ∑ k : ι, (((Fintype.card V : ℝ) - 1) * t k - (q : ℝ) * ∑ u : V, ∑ z ∈ outN D u, v z k) ^ 2 /
        ((Fintype.card V : ℝ) - 1) := by
  unfold vectorNormUsqShift
  simp_rw [normUsqShift_eq_mSubMatForm_add_sq hcard q D, Finset.sum_add_distrib]

/-- Nonnegative Gram matrices are preserved by modular quotient weighting `substWeight`. -/
theorem substWeight_gram_nonneg {V₀ U ι : Type*} [Fintype U] [DecidableEq V₀] [Fintype ι]
    (x₀ : V₀) (v : ({u : V₀ // u ≠ x₀} ⊕ U) → ι → ℝ)
    (hgram : ∀ a b, 0 ≤ ∑ k : ι, v a k * v b k) :
    ∀ u z : V₀, 0 ≤ ∑ k : ι,
      substWeight x₀ (fun a => v a k) u * substWeight x₀ (fun a => v a k) z := by
  intro u z
  by_cases hu : u = x₀ <;> by_cases hz : z = x₀
  · simp only [substWeight, hu, hz, ↓reduceDIte]
    have hrew : (∑ k : ι, (∑ a : U, v (Sum.inr a) k) * ∑ b : U, v (Sum.inr b) k) =
        ∑ a : U, ∑ b : U, ∑ k : ι, v (Sum.inr a) k * v (Sum.inr b) k := by
      have hk : ∀ k : ι, (∑ a : U, v (Sum.inr a) k) * (∑ b : U, v (Sum.inr b) k) =
          ∑ a : U, ∑ b : U, v (Sum.inr a) k * v (Sum.inr b) k := fun k => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      simp_rw [hk]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hrew]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hgram (Sum.inr a) (Sum.inr b)
  · simp only [substWeight, hu, hz, ↓reduceDIte]
    have hrew : (∑ k : ι, (∑ a : U, v (Sum.inr a) k) * v (Sum.inl ⟨z, hz⟩) k) =
        ∑ a : U, ∑ k : ι, v (Sum.inr a) k * v (Sum.inl ⟨z, hz⟩) k := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hrew]
    exact Finset.sum_nonneg fun a _ => hgram (Sum.inr a) (Sum.inl ⟨z, hz⟩)
  · simp only [substWeight, hu, hz, ↓reduceDIte]
    have hrew : (∑ k : ι, v (Sum.inl ⟨u, hu⟩) k * ∑ b : U, v (Sum.inr b) k) =
        ∑ b : U, ∑ k : ι, v (Sum.inl ⟨u, hu⟩) k * v (Sum.inr b) k := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hrew]
    exact Finset.sum_nonneg fun b _ => hgram (Sum.inl ⟨u, hu⟩) (Sum.inr b)
  · simp only [substWeight, hu, hz, ↓reduceDIte]
    exact hgram (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨z, hz⟩)

/-- **Exact Zero-Loss Modular Substitution for All-Shift Vector `Φ_q` (`M̃_{Φ_q} ∈ SPN`):**
    Hence `M̃_{Φ_q} ∈ SPN` is closed under modular substitution! -/
theorem vectorNormUsqShift_subst_eq {V₀ U ι : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U] [Fintype ι] (q : ℕ)
    (D₀ : V₀ → V₀ → Prop) [DecidableRel D₀] (x₀ : V₀) (hirr_x₀ : ¬ D₀ x₀ x₀)
    (H : U → U → Prop) [DecidableRel H]
    (v : ({u : V₀ // u ≠ x₀} ⊕ U) → ι → ℝ) (t : ι → ℝ) :
    vectorNormUsqShift q (substAdj D₀ x₀ H) v t =
      vectorNormUsqShift q D₀ (fun u k => substWeight x₀ (fun a => v a k) u) t +
      vectorNormUsqShift q H (fun a k => v (Sum.inr a) k)
        (fun k => t k - (q : ℝ) * ∑ y ∈ outN D₀ x₀, substWeight x₀ (fun a => v a k) y) := by
  unfold vectorNormUsqShift
  simp_rw [normUsqShift_subst_eq q D₀ x₀ hirr_x₀ H, Finset.sum_add_distrib]

/-- **Out-Closed / Strong-Connectivity Reduction for All-Shift Vector `Φ_q` (`M̃_{Φ_q} ∈ SPN`):**
    Any minimum-order counterexample to `M̃_{Φ_q}(D) ∈ SPN` is prime and strongly connected. -/
theorem vectorNormUsqShift_outClosed_ge {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ z, D u z → z ∈ S)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) (t : ι → ℝ) :
    vectorNormUsqShift q (fun u z : {x // x ∈ S} => D u.1 z.1) (fun u k => v u.1 k) t ≤
      vectorNormUsqShift q D v t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun u z => D u.1 z.1
  have hout_eq : ∀ u : {x // x ∈ S}, ∀ k : ι,
      (∑ z ∈ outN Ds u, v z.1 k) = ∑ z ∈ outN D u.1, v z k := fun u k => by
    rw [sum_outN_eq Ds, sum_outN_eq D]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun z => if D u.1 z then v z k else 0)]
    refine Finset.sum_subset (Finset.subset_univ S) fun z _ hzS => ?_
    have hnot : ¬ D u.1 z := fun h => hzS (hclosed u.1 u.2 z h)
    simp [hnot]
  have hsq_le : ∀ k : ι,
      (∑ u : {x // x ∈ S}, (t k - (q : ℝ) * ∑ z ∈ outN Ds u, v z.1 k) ^ 2) ≤
      ∑ u : V, (t k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 := fun k => by
    simp_rw [hout_eq]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := S) (f := fun u => (t k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have hsq_sum_le :
      (∑ k : ι, ∑ u : {x // x ∈ S}, (t k - (q : ℝ) * ∑ z ∈ outN Ds u, v z.1 k) ^ 2) ≤
      ∑ k : ι, ∑ u : V, (t k - (q : ℝ) * ∑ z ∈ outN D u, v z k) ^ 2 :=
    Finset.sum_le_sum fun k _ => hsq_le k
  have hoff_eq : ∀ T : Finset V,
      (∑ k : ι, ((∑ u ∈ T, v u k) ^ 2 - ∑ u ∈ T, (v u k) ^ 2)) =
      ∑ u ∈ T, ∑ z ∈ T, if u ≠ z then ∑ k : ι, v u k * v z k else 0 := fun T => by
    have hk : ∀ k : ι, ((∑ u ∈ T, v u k) ^ 2 - ∑ u ∈ T, (v u k) ^ 2) =
        ∑ u ∈ T, ∑ z ∈ T, if u ≠ z then v u k * v z k else 0 := fun k => by
      have h1 : (∑ u ∈ T, v u k) ^ 2 = ∑ u ∈ T, ∑ z ∈ T, v u k * v z k := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      have h2 : (∑ u ∈ T, (v u k) ^ 2) = ∑ u ∈ T, ∑ z ∈ T, if u = z then v u k * v z k else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        simp [hu, sq]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by by_cases h : u = z <;> simp [h]
    simp_rw [hk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by by_cases h : u ≠ z <;> simp [h]
  have hoff_le :
      (∑ k : ι, ((∑ u : {x // x ∈ S}, v u.1 k) ^ 2 - ∑ u : {x // x ∈ S}, (v u.1 k) ^ 2)) ≤
      ∑ k : ι, ((∑ u : V, v u k) ^ 2 - ∑ u : V, (v u k) ^ 2) := by
    have hS_rew : (∑ k : ι, ((∑ u : {x // x ∈ S}, v u.1 k) ^ 2 - ∑ u : {x // x ∈ S}, (v u.1 k) ^ 2)) =
        ∑ k : ι, ((∑ u ∈ S, v u k) ^ 2 - ∑ u ∈ S, (v u k) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := fun u => v u k),
        Finset.sum_attach (s := S) (f := fun u => (v u k) ^ 2)]
    rw [hS_rew, hoff_eq S, hoff_eq Finset.univ]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_)
    · refine Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun z _ _ => by
          split_ifs
          · exact hgram u z
          · exact le_rfl
    · intro u _ _
      refine Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact hgram u z
        · exact le_rfl
  unfold vectorNormUsqShift normUsqShift
  dsimp only
  have hrew : ∀ (a b c d : ι → ℝ), (∑ k : ι, (a k - b k + c k - d k)) =
      (∑ k : ι, a k) - (∑ k : ι, b k) + (∑ k : ι, (c k - d k)) := fun a b c d => by
    have : ∀ k : ι, a k - b k + c k - d k = (a k - b k) + (c k - d k) := fun k => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hrew _ _ _ _, hrew _ _ _ _]
  linarith

/-- **Unconditional All-Shift `SPN` Sink / DAG Closure (`M̃_{Φ_q}(D) ∈ SPN`):**
    If `D` has a sink `v₀`, then `0 ≤ vectorNormUsqShift q D v t` for every `v` with nonnegative
    Gram matrix and every vector shift `t`. -/
theorem vectorNormUsqShift_of_sink {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v₀ : V) (hsink : outN D v₀ = ∅)
    (v : V → ι → ℝ) (hgram : ∀ u z : V, 0 ≤ ∑ k : ι, v u k * v z k) (t : ι → ℝ) :
    0 ≤ vectorNormUsqShift q D v t := by
  have hclosed : ∀ u ∈ ({v₀} : Finset V), ∀ z, D u z → z ∈ ({v₀} : Finset V) := by
    intro u hu z huz
    rw [Finset.mem_singleton] at hu
    rw [hu] at huz
    have hmem : z ∈ outN D v₀ := mem_outN.mpr huz
    rw [hsink] at hmem
    exact False.elim (Finset.notMem_empty _ hmem)
  have hge := vectorNormUsqShift_outClosed_ge q D {v₀} hclosed v hgram t
  have hsub0 : vectorNormUsqShift q (fun u z : {x // x ∈ ({v₀} : Finset V)} => D u.1 z.1)
      (fun u k => v u.1 k) t = 0 := by
    unfold vectorNormUsqShift
    refine Finset.sum_eq_zero fun k _ => ?_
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

/-- **Strict Spectral Gap and Unique Zero Ray of Every Tight Circulant `C_{qr+1}(1, …, r)`:**
    Purely algebraic proof via `gcd(r, qr + 1) = 1` (zero trigonometry):
    for `q ≥ 2, r ≥ 1`, every nonzero `x ⊥ 1` satisfies `‖x‖₂² < q² ‖Ax‖₂²`,
    so `Φ_q(C_{qr+1}(1..r), w, t) = 0` holds iff `w = c · 1` and `t = (qr + 1) c`. -/
theorem tightCirculant_zero_iff {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (w : Fin (q * r + 1) → ℝ) (t : ℝ) :
    normUsqShift q (intervalCirculant (q * r + 1) r) w t = 0 ↔
      ∃ c : ℝ, (∀ u, w u = c) ∧ t = ((q * r + 1 : ℕ) : ℝ) * c := by
  let n := q * r + 1
  let D := intervalCirculant (q * r + 1) r
  have hn_pos : 0 < n := by omega
  have hrn : r < q * r + 1 := by nlinarith
  have hdir : (∀ u : Fin n, (outN D u).card = r) ∧ (∀ u : Fin n, (inN D u).card = r) :=
    ⟨fun u => (intervalCirculant_diregular hrn u).1, fun u => (intervalCirculant_diregular hrn u).2⟩
  constructor
  · intro hzero
    let W : ℝ := ∑ u : Fin n, w u
    let α : ℝ := W / (n : ℝ)
    let x : Fin n → ℝ := fun u => w u - α
    have hx_orth : (∑ u : Fin n, x u) = 0 := by
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, α, W]
      field_simp [hn_ne]
      ring
    have hAx_orth : (∑ u : Fin n, ∑ v ∈ outN D u, x v) = 0 := by
      have hswap : (∑ u : Fin n, ∑ v ∈ outN D u, x v) = ∑ v : Fin n, ((inN D v).card : ℝ) * x v := by
        simp_rw [sum_outN_eq D]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun u : Fin n => D u v) = inN D v := rfl
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      simp_rw [hdir.2, ← Finset.mul_sum, hx_orth, mul_zero]
    -- Exact algebraic expansion of (n - 1) * normUsqShift q D w t on r-diregular n = qr + 1
    have hAw : ∀ u : Fin n, (∑ v ∈ outN D u, w v) = (r : ℝ) * α + ∑ v ∈ outN D u, x v := fun u => by
      have hrew : ∀ v : Fin n, w v = α + x v := fun v => by dsimp only [x]; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, hdir.1 u, nsmul_eq_mul]
    have hS2 : (∑ u : Fin n, (w u) ^ 2) = (n : ℝ) * α ^ 2 + ∑ u : Fin n, (x u) ^ 2 := by
      have hrew : ∀ u : Fin n, (w u) ^ 2 = α ^ 2 + 2 * α * x u + (x u) ^ 2 := fun u => by
        dsimp only [x]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hx_orth, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq_sum : (∑ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
        (n : ℝ) * (t - (q : ℝ) * (r : ℝ) * α) ^ 2 +
        (q : ℝ) ^ 2 * ∑ u : Fin n, (∑ v ∈ outN D u, x v) ^ 2 := by
      have hrew : ∀ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 =
          (t - (q : ℝ) * (r : ℝ) * α) ^ 2 -
          (2 * (q : ℝ) * (t - (q : ℝ) * (r : ℝ) * α)) * (∑ v ∈ outN D u, x v) +
          (q : ℝ) ^ 2 * (∑ v ∈ outN D u, x v) ^ 2 := fun u => by rw [hAw u]; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hAx_orth, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hW_eq : W = (n : ℝ) * α := by
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      dsimp only [α]; field_simp [hn_ne]
    have hn_eq : (n : ℝ) - 1 = (q : ℝ) * (r : ℝ) := by
      dsimp only [n]; push_cast; ring
    have hexp : ((n : ℝ) - 1) * normUsqShift q D w t =
        (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 +
        ((n : ℝ) - 1) * ((q : ℝ) ^ 2 * (∑ u : Fin n, (∑ v ∈ outN D u, x v) ^ 2) - ∑ u : Fin n, (x u) ^ 2) := by
      unfold normUsqShift
      change ((n : ℝ) - 1) * ((∑ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
        W ^ 2 - ∑ u : Fin n, (w u) ^ 2) = _
      rw [hsq_sum, hS2, hW_eq]
      have hn_val : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by dsimp only [n]; push_cast; ring
      rw [hn_val]
      ring
    -- Partition-permutation cover of C_{qr+1}(1..r): y_u = (Ax)_u satisfies -x_u = ∑_{j<q} y_{u+jr}
    let y : Fin n → ℝ := fun u => ∑ v ∈ outN D u, x v
    let shift : Fin q → Equiv.Perm (Fin n) := fun j => cyclicShiftPerm hn_pos (j.val * r)
    have hcover : ∀ u : Fin n, -x u = ∑ j : Fin q, y (shift j u) := by
      intro u
      have hpart : ∀ v : Fin n,
          (∑ j : Fin q, if D (shift j u) v then (1 : ℝ) else 0) = if v = u then 0 else 1 := by
        intro v
        set d := (v.val + n - u.val) % n
        have hd_lt : d < n := Nat.mod_lt _ hn_pos
        have hcond : ∀ j : Fin q, D (shift j u) v ↔ j.val * r + 1 ≤ d ∧ d ≤ (j.val + 1) * r :=
          fun j => intervalCirculant_shift_iff (le_refl n) u v j
        by_cases hvu : v = u
        · subst hvu
          have hd0 : d = 0 := by
            dsimp only [d]
            have : v.val + n - v.val = n := by omega
            rw [this, Nat.mod_self]
          simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ D (shift j v) v := by rw [hcond j, hd0]; omega
          simp [hnot]
        · simp only [hvu, ↓reduceIte]
          have hd_pos : 1 ≤ d := by
            by_contra h0
            have hd0 : d = 0 := by omega
            have hu := u.isLt; have hv := v.isLt
            have hdiv : n ∣ v.val + n - u.val := Nat.dvd_of_mod_eq_zero hd0
            obtain ⟨k, hk⟩ := hdiv
            have : v.val = u.val := by
              rcases k with _ | _ | k
              · omega
              · omega
              · have hmul : n * (k + 1 + 1) = n * k + n + n := by ring
                omega
            exact hvu (Fin.ext this)
          have hr_pos : 0 < r := by omega
          let j0 : Fin q := ⟨(d - 1) / r, by
            rw [Nat.div_lt_iff_lt_mul hr_pos]
            have : d ≤ q * r := by dsimp only [n] at hd_lt; omega
            omega⟩
          have hj0_ok : D (shift j0 u) v := by
            rw [hcond j0]
            have hdiv := Nat.div_add_mod (d - 1) r
            have hmod := Nat.mod_lt (d - 1) hr_pos
            have hcomm : (d - 1) / r * r = r * ((d - 1) / r) := Nat.mul_comm _ _
            dsimp only [j0]
            have hmul1 : ((d - 1) / r + 1) * r = r * ((d - 1) / r) + r := by ring
            omega
          have huniq : ∀ j : Fin q, j ≠ j0 → ¬ D (shift j u) v := by
            intro j hjne hok
            rw [hcond j] at hok
            rw [hcond j0] at hj0_ok
            have hne_val : j.val ≠ j0.val := fun h => hjne (Fin.ext h)
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have : j.val + 1 ≤ j0.val := hlt; nlinarith
            · have : j0.val + 1 ≤ j.val := hgt; nlinarith
          rw [Finset.sum_eq_single j0]
          · simp [hj0_ok]
          · intro j _ hjne; simp [huniq j hjne]
          · intro h; exact absurd (Finset.mem_univ j0) h
      have hcalc : (∑ j : Fin q, y (shift j u)) =
          ∑ v : Fin n, (∑ j : Fin q, if D (shift j u) v then (1 : ℝ) else 0) * x v := by
        dsimp only [y]
        simp_rw [sum_outN_eq D]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hterm : ∀ j : Fin q, (if D (shift j u) v then x v else 0) =
            (if D (shift j u) v then (1 : ℝ) else 0) * x v := fun j => by split_ifs <;> ring
        simp_rw [hterm, ← Finset.sum_mul]
      rw [hcalc]
      simp_rw [hpart]
      have hterm : ∀ v : Fin n, (if v = u then (0 : ℝ) else 1) * x v =
          x v - if v = u then x v else 0 := fun v => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, hx_orth]
      simp
    -- Cauchy-Schwarz with exact remainder: q ∑_j y_{shift j u}^2 - (∑_j y_{shift j u})^2 ≥ 0
    have hcs_exact : ∀ u : Fin n,
        (q : ℝ) * (∑ j : Fin q, (y (shift j u)) ^ 2) - (x u) ^ 2 =
        (1 / 2 : ℝ) * ∑ j : Fin q, ∑ k : Fin q, (y (shift j u) - y (shift k u)) ^ 2 := fun u => by
      have hsqx : (x u) ^ 2 = (∑ j : Fin q, y (shift j u)) ^ 2 := by
        rw [← neg_sq (x u), hcover u]
      rw [hsqx]
      have hl : (∑ j : Fin q, ∑ k : Fin q, (y (shift j u) - y (shift k u)) ^ 2) =
          2 * ((q : ℝ) * (∑ j : Fin q, (y (shift j u)) ^ 2) - (∑ j : Fin q, y (shift j u)) ^ 2) := by
        have hterm : ∀ j k : Fin q, (y (shift j u) - y (shift k u)) ^ 2 =
            (y (shift j u)) ^ 2 + (y (shift k u)) ^ 2 - 2 * (y (shift j u) * y (shift k u)) :=
          fun j k => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hl]; ring
    have hsum_shift : (∑ u : Fin n, ∑ j : Fin q, (y (shift j u)) ^ 2) =
        (q : ℝ) * ∑ u : Fin n, (y u) ^ 2 := by
      rw [Finset.sum_comm]
      have hconst : ∀ j : Fin q, (∑ u : Fin n, (y (shift j u)) ^ 2) = ∑ u : Fin n, (y u) ^ 2 :=
        fun j => Equiv.sum_comp (shift j) (fun u => (y u) ^ 2)
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hgap_exact : (q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2 =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ j : Fin q, ∑ k : Fin q, (y (shift j u) - y (shift k u)) ^ 2 := by
      have h1 : (q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2 =
          ∑ u : Fin n, ((q : ℝ) * (∑ j : Fin q, (y (shift j u)) ^ 2) - (x u) ^ 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_shift]; ring
      rw [h1]
      simp_rw [hcs_exact, ← Finset.mul_sum]
    have hgap_nn : 0 ≤ (q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2 := by
      rw [hgap_exact]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : 2 ≤ n := by dsimp only [n]; nlinarith
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hzero, mul_zero] at hexp
    have hterm1_nn : 0 ≤ (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 := sq_nonneg _
    have hterm2_nn : 0 ≤ ((n : ℝ) - 1) * ((q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2) :=
      mul_nonneg hn1_pos.le hgap_nn
    have hterm1_0 : (((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α) ^ 2 = 0 := by
      change 0 = _ at hexp; linarith
    have hgap_0 : (q : ℝ) ^ 2 * (∑ u : Fin n, (y u) ^ 2) - ∑ u : Fin n, (x u) ^ 2 = 0 := by
      change 0 = _ at hexp; nlinarith only [hexp, hn1_pos, hterm1_nn, hgap_nn]
    rw [hgap_exact] at hgap_0
    -- Every (y (shift 0 u) - y (shift 1 u))^2 = 0, so y u = y (u + r mod n) for all u!
    have hstep_eq : ∀ u : Fin n, y u = y ⟨(u.val + r) % n, Nat.mod_lt _ hn_pos⟩ := by
      intro u
      have hsum0 : (∑ u : Fin n, ∑ j : Fin q, ∑ k : Fin q, (y (shift j u) - y (shift k u)) ^ 2) = 0 := by
        linarith
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 u (Finset.mem_univ u)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hu0 ⟨0, by omega⟩ (Finset.mem_univ _)
      have hk1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hj0
        ⟨1, by omega⟩ (Finset.mem_univ _)
      have hsub0 : y (shift ⟨0, by omega⟩ u) - y (shift ⟨1, by omega⟩ u) = 0 := sq_eq_zero_iff.mp hk1
      have hs0 : shift ⟨0, by omega⟩ u = u :=
        Fin.ext (by dsimp only [shift, cyclicShiftPerm]; simp [Nat.mod_eq_of_lt u.isLt])
      have hs1 : shift ⟨1, by omega⟩ u = ⟨(u.val + r) % n, Nat.mod_lt _ hn_pos⟩ :=
        Fin.ext (by dsimp only [shift, cyclicShiftPerm]; simp)
      rw [hs0, hs1] at hsub0
      linarith
    -- Iterating +r mod (qr+1) by q steps gives -1 mod (qr+1), so y is constant on all of Fin n!
    have hiter : ∀ m : ℕ, ∀ u : Fin n, y u = y ⟨(u.val + m * r) % n, Nat.mod_lt _ hn_pos⟩ := by
      intro m
      induction m with
      | zero =>
        intro u; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      | succ m ih =>
        intro u
        rw [ih u, hstep_eq ⟨(u.val + m * r) % n, Nat.mod_lt _ hn_pos⟩]
        congr 1; apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod]
        have : u.val + m * r + r = u.val + (m + 1) * r := by ring
        rw [this]
    have hstep_dec : ∀ u : Fin n, y u = y ⟨(u.val + (n - 1)) % n, Nat.mod_lt _ hn_pos⟩ := by
      intro u
      have := hiter q u
      have hqr_eq : q * r = n - 1 := by dsimp only [n]; omega
      rwa [hqr_eq] at this
    have hiter_dec : ∀ k : ℕ, ∀ u : Fin n, y u = y ⟨(u.val + k * (n - 1)) % n, Nat.mod_lt _ hn_pos⟩ := by
      intro k
      induction k with
      | zero => intro u; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      | succ k ih =>
        intro u
        rw [ih u, hstep_dec ⟨(u.val + k * (n - 1)) % n, Nat.mod_lt _ hn_pos⟩]
        congr 1; apply Fin.ext; dsimp only
        rw [Nat.mod_add_mod]
        have : u.val + k * (n - 1) + (n - 1) = u.val + (k + 1) * (n - 1) := by ring
        rw [this]
    have hy_const : ∀ u : Fin n, y u = y ⟨0, hn_pos⟩ := by
      intro u
      have h := hiter_dec u.val u
      have hmod : (u.val + u.val * (n - 1)) % n = 0 := by
        have h1 : u.val + u.val * (n - 1) = u.val * n := by
          have : 1 + (n - 1) = n := by omega
          calc u.val + u.val * (n - 1) = u.val * (1 + (n - 1)) := by ring
            _ = u.val * n := by rw [this]
        rw [h1, Nat.mul_mod_left]
      rw [h]; congr 1; exact Fin.ext hmod
    have hy0 : ∀ u : Fin n, y u = 0 := by
      have hsum_y : (∑ u : Fin n, y u) = 0 := hAx_orth
      simp_rw [hy_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_y
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have h0 : y ⟨0, hn_pos⟩ = 0 := (mul_eq_zero.mp hsum_y).resolve_left hn_ne
      intro u; rw [hy_const u, h0]
    have hx0 : ∀ u : Fin n, x u = 0 := fun u => by
      have hc := hcover u
      simp_rw [hy0, Finset.sum_const_zero] at hc
      linarith
    have hw_eq : ∀ u : Fin n, w u = α := fun u => by
      have := hx0 u; dsimp only [x] at this; linarith
    have ht_eq : t = (n : ℝ) * α := by
      have h0 : ((n : ℝ) - 1) * t - (n : ℝ) * (q : ℝ) * (r : ℝ) * α = 0 := sq_eq_zero_iff.mp hterm1_0
      have hfac : ((n : ℝ) - 1) * (t - (n : ℝ) * α) = 0 := by
        linear_combination h0 - (n : ℝ) * α * hn_eq
      linarith [(mul_eq_zero.mp hfac).resolve_left hn1_pos.ne']
    exact ⟨α, hw_eq, ht_eq⟩
  · rintro ⟨c, hw, ht⟩
    change (∑ u : Fin n, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) - t ^ 2 +
      (∑ u : Fin n, w u) ^ 2 - ∑ u : Fin n, (w u) ^ 2 = 0
    simp_rw [hw, ht, Finset.sum_const, hdir.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hqr_cast : ((q * r + 1 : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by push_cast; ring
    dsimp only [n]
    rw [hqr_cast]
    ring

/-- **No Tight Extremal Boundary-Zero Theorem for `Φ_q`:**
    If `S ⊊ V` is a proper subset of size `q r + 1` (`q ≥ 2`) on which `D[S]` has `Φ_q ≥ 0`
    and unique zero ray `w|_S = c · 1, t = (qr + 1) c` (e.g., any tight circulant `C_{qr+1}(1..r)`),
    then NO nonzero weight supported on `S` can vanish `Φ_q(D, w, t) = 0` at ANY `t ∈ ℝ`
    (because `q ∤ qr + 1` blocks every external vertex from matching `t = q (Aw)_u`). -/
theorem normUsqShift_pos_of_proper_extremal_support {V : Type*} [Fintype V] [DecidableEq V]
    (q r : ℕ) (hq : 2 ≤ q) (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) (hS_proper : ∃ u₀ : V, u₀ ∉ S)
    (hS_nn : ∀ (wS : {x // x ∈ S} → ℝ) (t : ℝ),
      0 ≤ normUsqShift q (fun a b : {x // x ∈ S} => D a.1 b.1) wS t)
    (hS_uniq : ∀ (wS : {x // x ∈ S} → ℝ) (t : ℝ),
      normUsqShift q (fun a b : {x // x ∈ S} => D a.1 b.1) wS t = 0 →
        ∃ c : ℝ, (∀ a, wS a = c) ∧ t = ((q * r + 1 : ℕ) : ℝ) * c)
    (w : V → ℝ) (hsupp : ∀ v, v ∉ S → w v = 0) (hw_nz : ∃ a ∈ S, w a ≠ 0) (t : ℝ) :
    0 < normUsqShift q D w t := by
  let Ds : {x // x ∈ S} → {x // x ∈ S} → Prop := fun a b => D a.1 b.1
  let ws : {x // x ∈ S} → ℝ := fun a => w a.1
  have hsum_sub : ∀ f : V → ℝ, (∀ v, v ∉ S → f v = 0) → (∑ a : {x // x ∈ S}, f a.1) = ∑ v : V, f v := by
    intro f hf
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := S) (f := f)]
    exact Finset.sum_subset (Finset.subset_univ S) fun v _ hv => hf v hv
  have hout_eq : ∀ a : {x // x ∈ S}, (∑ b ∈ outN Ds a, ws b) = ∑ v ∈ outN D a.1, w v := fun a => by
    rw [sum_outN_eq Ds, sum_outN_eq D]
    exact hsum_sub (fun v => if D a.1 v then w v else 0) fun v hv => by simp [hsupp v hv]
  have hW_eq : (∑ a : {x // x ∈ S}, ws a) = ∑ v : V, w v := hsum_sub w hsupp
  have hS2_eq : (∑ a : {x // x ∈ S}, (ws a) ^ 2) = ∑ v : V, (w v) ^ 2 :=
    hsum_sub (fun v => (w v) ^ 2) fun v hv => by simp [hsupp v hv]
  have hsplit : normUsqShift q D w t =
      normUsqShift q Ds ws t +
      ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S), (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
    unfold normUsqShift
    have hpart : (∑ u : V, (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) =
        (∑ a : {x // x ∈ S}, (t - (q : ℝ) * ∑ b ∈ outN Ds a, ws b) ^ 2) +
        ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S), (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun u : V => u ∈ S)
        (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)).symm
      rw [h1]
      congr 1
      have hfilt : Finset.univ.filter (fun u : V => u ∈ S) = S := by ext u; simp
      rw [hfilt, Finset.univ_eq_attach]
      simp_rw [hout_eq]
      exact (Finset.sum_attach (s := S) (f := fun u => (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2)).symm
    rw [hpart, hW_eq, hS2_eq]
    ring
  by_contra hle
  push Not at hle
  rw [hsplit] at hle
  have h1_nn : 0 ≤ normUsqShift q Ds ws t := hS_nn ws t
  have h2_nn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S),
      (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1_0 : normUsqShift q Ds ws t = 0 := by linarith
  have h2_0 : (∑ u ∈ Finset.univ.filter (fun u : V => u ∉ S),
      (t - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2) = 0 := by linarith
  obtain ⟨c, hwc, htc⟩ := hS_uniq ws t h1_0
  obtain ⟨a₀, ha₀S, ha₀nz⟩ := hw_nz
  have hc_ne : c ≠ 0 := by
    have := hwc ⟨a₀, ha₀S⟩
    dsimp only [ws] at this
    rwa [this] at ha₀nz
  obtain ⟨u₀, hu₀⟩ := hS_proper
  have hu₀_mem : u₀ ∈ Finset.univ.filter (fun u : V => u ∉ S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩
  have hu₀_sq : (t - (q : ℝ) * ∑ v ∈ outN D u₀, w v) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2_0 u₀ hu₀_mem
  have ht_u₀ : t = (q : ℝ) * ∑ v ∈ outN D u₀, w v := sub_eq_zero.mp (sq_eq_zero_iff.mp hu₀_sq)
  have hout_u₀ : (∑ v ∈ outN D u₀, w v) = (((outN D u₀ ∩ S).card : ℕ) : ℝ) * c := by
    have hsub_sum : (∑ v ∈ outN D u₀, w v) = ∑ v ∈ outN D u₀ ∩ S, w v :=
      (Finset.sum_subset Finset.inter_subset_left fun v _ hv =>
        hsupp v (fun hvS => hv (Finset.mem_inter.mpr ⟨by assumption, hvS⟩))).symm
    rw [hsub_sum]
    have hconst : ∀ v ∈ outN D u₀ ∩ S, w v = c := fun v hv =>
      hwc ⟨v, (Finset.mem_inter.mp hv).2⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [htc, hout_u₀] at ht_u₀
  have hcast : ((q * r + 1 : ℕ) : ℝ) = ((q * (outN D u₀ ∩ S).card : ℕ) : ℝ) := by
    have hmul : ((q * r + 1 : ℕ) : ℝ) * c = ((q * (outN D u₀ ∩ S).card : ℕ) : ℝ) * c := by
      push_cast at ht_u₀ ⊢; linarith
    exact mul_right_cancel₀ hc_ne hmul
  have hnat : q * r + 1 = q * (outN D u₀ ∩ S).card := by exact_mod_cast hcast
  have hmod := congrArg (· % q) hnat
  simp only [Nat.mul_add_mod, Nat.mul_mod_right] at hmod
  have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  omega


/-! #### Part 19B: Conjecture 7.2 — `PSD ⇒ Contraction-U`, `M̃_{Φ_q}` Rank-1 Defect,
    Clipped `Φ_q⁺ ⇒ SmallRow`, and Normal Spectral Commutator Splitting -/

/-- **Every `PSD` Graph Admits an Exact Contraction Left Inverse (`M_{Φ_q}(D) ⪰ 0 ⇒ Contraction-U`):**
    Whenever `M_{Φ_q}(D) ⪰ 0` (including every tight circulant and composite blowup such as
    `C₄[C₄]` where nonnegative `P ≥ 0` in the `PA`-LP fails), `B = J - qA` is bijective and
    `U = B⁻¹` is a Euclidean contraction (`‖U‖₂ ≤ 1`) satisfying `U(J - qA) = I` (hence
    `U(J - qA) + (J - qA)ᵀ Uᵀ = 2I`). Thus the symmetrized contraction-`U` master theorem strictly
    subsumes ALL `PSD` digraphs as well as all symmetrized `PA`-LP digraphs. -/
theorem exists_contraction_leftInv_of_normUsq_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (hpsd : ∀ x : V → ℝ, 0 ≤ normUsqShift q D x (∑ u : V, x u)) :
    ∃ U : V → V → ℝ,
      (∀ y : V → ℝ, (∑ u : V, (∑ z : V, U u z * y z) ^ 2) ≤ ∑ z : V, (y z) ^ 2) ∧
      (∀ u x : V, (∑ z : V, U u z * (1 - (q : ℝ) * (if D z x then (1 : ℝ) else 0))) =
        if u = x then 1 else 0) := by
  let B : V → V → ℝ := fun u v => 1 - (q : ℝ) * (if D u v then (1 : ℝ) else 0)
  have hBx : ∀ x : V → ℝ, ∀ u : V,
      matVec B x u = (∑ v : V, x v) - (q : ℝ) * ∑ v ∈ outN D u, x v := fun x u => by
    unfold matVec
    dsimp only [B]
    have hterm : ∀ v : V, (1 - (q : ℝ) * (if D u v then (1 : ℝ) else 0)) * x v =
        x v - (q : ℝ) * (if D u v then x v else 0) := fun v => by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_outN_eq D u x]
  have hnorm_ge : ∀ x : V → ℝ, (∑ u : V, (x u) ^ 2) ≤ ∑ u : V, (matVec B x u) ^ 2 := fun x => by
    have h := hpsd x
    unfold normUsqShift at h
    simp_rw [hBx x]
    linarith
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := matVec B
      map_add' := fun a b => funext fun u => by
        dsimp only [matVec, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun u => by
        dsimp only [matVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : (∑ u : V, (matVec B x u) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hu : matVec B x u = 0 := congrFun hx u
      rw [hu]; ring
    have hle : (∑ u : V, (x u) ^ 2) ≤ 0 := (hnorm_ge x).trans_eq h0
    have hsq0 : (∑ u : V, (x u) ^ 2) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext u
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq0 u (Finset.mem_univ u))
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  let e : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let U : V → V → ℝ := fun u z => e.symm (Pi.single z (1 : ℝ)) u
  have hUy : ∀ y : V → ℝ, ∀ u : V, (∑ z : V, U u z * y z) = e.symm y u := by
    intro y u
    have hy_decomp : y = ∑ z : V, y z • Pi.single z (1 : ℝ) := by
      funext v
      simp [Finset.sum_apply, Pi.single_apply]
    have hsymm : e.symm y = ∑ z : V, y z • e.symm (Pi.single z (1 : ℝ)) := by
      conv_lhs => rw [hy_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => map_smul e.symm (y z) _
    rw [hsymm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, U]
    ring
  refine ⟨U, ?_, ?_⟩
  · intro y
    have h1 : (∑ u : V, (∑ z : V, U u z * y z) ^ 2) = ∑ u : V, (e.symm y u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [hUy y u]
    have h2 : (∑ u : V, (matVec B (e.symm y) u) ^ 2) = ∑ u : V, (y u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have he : matVec B (e.symm y) u = y u := congrFun (e.apply_symm_apply y) u
      rw [he]
    rw [h1, ← h2]
    exact hnorm_ge (e.symm y)
  · intro u x
    have hcol : ∀ z : V, B z x = L (Pi.single x (1 : ℝ)) z := fun z => by
      change B z x = ∑ v : V, B z v * (Pi.single x (1 : ℝ) : V → ℝ) v
      simp [Pi.single_apply]
    have hlhs : (∑ z : V, U u z * B z x) = e.symm (e (Pi.single x (1 : ℝ))) u := by
      simp_rw [hcol]
      exact hUy (L (Pi.single x (1 : ℝ))) u
    change (∑ z : V, U u z * B z x) = if u = x then 1 else 0
    rw [hlhs, e.symm_apply_apply]
    simp [Pi.single_apply]

/-- **Exact `PSD` + Rank-1 Defect Decomposition of `M̃_{Φ_q}(D)` (All Digraphs, All `q`):**
    Splitting `I - J/(n-1) = (I - J/n) - J/(n(n-1))` isolates the exact non-`PSD` rank-1 defect
    `J - I - (q² / (n(n-1))) d⁻ (d⁻)ᵀ` from the always-`PSD` centered variance `q² ‖(I - J/n)Aw‖₂²`. -/
theorem mSubMatForm_eq_centered_var_add_rankOneDefect {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (q : ℕ) (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    mSubMatForm (adjMat D) q w =
      (q : ℝ) ^ 2 *
        (∑ u : V, (matVec (adjMat D) w u -
          (∑ z : V, matVec (adjMat D) w z) / (Fintype.card V : ℝ)) ^ 2) +
      (((∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) -
        (q : ℝ) ^ 2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
          (∑ u : V, ((inN D u).card : ℝ) * w u) ^ 2) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have h2n : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn1_ne : n - 1 ≠ 0 := hn1_pos.ne'
  set S : ℝ := ∑ u : V, matVec (adjMat D) w u
  have hS_inN : S = ∑ v : V, ((inN D v).card : ℝ) * w v := by
    dsimp only [S, matVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hfilt : (∑ u : V, adjMat D u v) = ∑ u ∈ inN D v, (1 : ℝ) := by
      unfold adjMat inN
      rw [Finset.sum_filter]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hvar : (∑ u : V, (matVec (adjMat D) w u - S / n) ^ 2) =
      (∑ u : V, (matVec (adjMat D) w u) ^ 2) - S ^ 2 / n := by
    have hterm : ∀ u : V, (matVec (adjMat D) w u - S / n) ^ 2 =
        (matVec (adjMat D) w u) ^ 2 - (2 * S / n) * matVec (adjMat D) w u + (S / n) ^ 2 :=
      fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ u : V, (matVec (adjMat D) w u) ^ 2) - (2 * S / n) * S + n * (S / n) ^ 2 =
      (∑ u : V, (matVec (adjMat D) w u) ^ 2) - S ^ 2 / n
    field_simp [hn_ne]
    ring
  unfold mSubMatForm
  change (q : ℝ) ^ 2 * ((∑ u : V, (matVec (adjMat D) w u) ^ 2) - S ^ 2 / (n - 1)) +
      ((∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) =
    (q : ℝ) ^ 2 * (∑ u : V, (matVec (adjMat D) w u - S / n) ^ 2) +
      (((∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2) -
        (q : ℝ) ^ 2 / (n * (n - 1)) * (∑ u : V, ((inN D u).card : ℝ) * w u) ^ 2)
  rw [hvar, ← hS_inN]
  field_simp [hn_ne, hn1_ne]
  ring

/-- **Exact Equalized-Equilibrium Identity for `Φ_q` (LCP Bridge):**
    At any equalized weight `(I + qA)w = c W · 1`, setting `t = c W` cancels `‖w‖₂²` identically
    and gives `Φ_q(D, w, c W) = (1 - c²) W²` (strictly negative whenever `W > 0, c > 1`). -/
theorem normUsqShift_of_equalized_row {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : ℝ)
    (heq : ∀ u : V, w u + (q : ℝ) * ∑ v ∈ outN D u, w v = c * ∑ v : V, w v) :
    normUsqShift q D w (c * ∑ v : V, w v) = (1 - c ^ 2) * (∑ v : V, w v) ^ 2 := by
  unfold normUsqShift
  have hpt : ∀ u : V, (c * (∑ v : V, w v) - (q : ℝ) * ∑ v ∈ outN D u, w v) ^ 2 = (w u) ^ 2 :=
    fun u => by congr 1; linarith [heq u]
  simp_rw [hpt]
  ring

/-- Shifted clipped quadratic functional `Φ_q⁺(D, w, t) = ∑ max(t - q(Aw)_u, 0)² - t² + W² - S₂`. -/
def posNormUsqShift {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ u : V, (max (t - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2) - t ^ 2 +
  (∑ u : V, w u) ^ 2 - ∑ u : V, (w u) ^ 2

/-- **Direct Clipped-`Φ_q⁺ ⇒ SmallRow` Theorem (Zero Minimality, Per-Graph):**
    If `posNormUsqShift q D w t ≥ 0` for all `t ∈ ℝ` at a nonnegative weight `w` with `W > 0`,
    then some vertex `u` satisfies `w_u + q(Aw)_u ≤ W`. -/
theorem smallRow_of_posNormUsqShift {V : Type*} [Fintype V] [Nonempty V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (hw : ∀ u : V, 0 ≤ w u) (hW : 0 < ∑ u : V, w u)
    (hpos : ∀ t : ℝ, 0 ≤ posNormUsqShift q D w t) :
    ∃ u : V, w u + (q : ℝ) * ∑ v ∈ outN D u, w v ≤ ∑ v : V, w v := by
  by_contra h
  push Not at h
  let f : V → ℝ := fun u => w u + (q : ℝ) * ∑ v ∈ outN D u, w v
  obtain ⟨u₀, _, hu₀_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set t : ℝ := f u₀
  have ht_gt : ∑ v : V, w v < t := h u₀
  have hsum_le : (∑ u : V, (max (t - (q : ℝ) * ∑ v ∈ outN D u, w v) 0) ^ 2) ≤
      ∑ u : V, (w u) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hle : t - (q : ℝ) * ∑ v ∈ outN D u, w v ≤ w u := by
      have hmin := hu₀_min u (Finset.mem_univ u)
      dsimp only [t, f] at hmin ⊢
      linarith
    have hmax_le : max (t - (q : ℝ) * ∑ v ∈ outN D u, w v) 0 ≤ w u := max_le hle (hw u)
    have hmax_nn : 0 ≤ max (t - (q : ℝ) * ∑ v ∈ outN D u, w v) 0 := le_max_right _ _
    nlinarith only [hmax_le, hmax_nn]
  have hge := hpos t
  unfold posNormUsqShift at hge
  nlinarith only [hge, hsum_le, ht_gt, hW]

/-- **Per-Graph Literal Out-Degree Bound from `Φ_q⁺(D, 1, t) ≥ 0` (Zero Minimality):** -/
theorem outdeg_bound_of_posNormUsqShift {V : Type*} [Fintype V] [Nonempty V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (hpos : ∀ t : ℝ, 0 ≤ posNormUsqShift q D (fun _ => 1) t) :
    ∃ u : V, q * (outN D u).card + 1 ≤ Fintype.card V := by
  have hW : (0 : ℝ) < ∑ _u : V, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos (α := V)
  obtain ⟨u, hu⟩ := smallRow_of_posNormUsqShift q D (fun _ => 1) (fun _ => zero_le_one) hW hpos
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hu
  refine ⟨u, ?_⟩
  have hcast : ((q * (outN D u).card + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    push_cast; linarith
  exact_mod_cast hcast

/-- Non-edge symmetric matrix `C = J - I - A - Aᵀ` (equals adjacency of `D̄` when `D` is oriented). -/
def nonEdgeMat {V : Type*} [DecidableEq V] (D : V → V → Prop) [DecidableRel D] (u v : V) : ℝ :=
  1 - (if u = v then 1 else 0) - adjMat D u v - adjMat D v u

/-- Skew-adjacency matrix `S = A - Aᵀ`. -/
def skewAdjMat {V : Type*} (D : V → V → Prop) [DecidableRel D] (u v : V) : ℝ :=
  adjMat D u v - adjMat D v u

/-- **Exact Spectral Commutator Identity (All Digraphs, All `x ⊥ 1`):**
    Writing `C = J - I - (A + Aᵀ)` and `S = A - Aᵀ`, every `x` with `∑ x = 0` satisfies
    `4 ‖Ax‖₂² = ‖(I + C)x‖₂² + ‖Sx‖₂² + xᵀ [S, C] x`. -/
theorem four_mul_adj_sq_eq_nonedge_add_skew_add_comm {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (hx : (∑ u : V, x u) = 0) :
    4 * (∑ u : V, (matVec (adjMat D) x u) ^ 2) =
      (∑ u : V, (x u + matVec (nonEdgeMat D) x u) ^ 2) +
      (∑ u : V, (matVec (skewAdjMat D) x u) ^ 2) +
      ∑ u : V, x u * (matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u -
        matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u) := by
  have h2A : ∀ u : V, 2 * matVec (adjMat D) x u =
      -(x u + matVec (nonEdgeMat D) x u) + matVec (skewAdjMat D) x u := fun u => by
    unfold matVec nonEdgeMat skewAdjMat
    have h1 : (∑ v : V, (1 - (if u = v then (1 : ℝ) else 0) - adjMat D u v - adjMat D v u) * x v) =
        (∑ v : V, x v) - x u - (∑ v : V, adjMat D u v * x v) - ∑ v : V, adjMat D v u * x v := by
      have hpt : ∀ v : V, (1 - (if u = v then (1 : ℝ) else 0) - adjMat D u v - adjMat D v u) * x v =
          x v - (if u = v then x v else 0) - adjMat D u v * x v - adjMat D v u * x v :=
        fun v => by split_ifs <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      have hdiag : (∑ v : V, if u = v then x v else 0) = x u := by simp
      rw [hdiag]
    have h2 : (∑ v : V, (adjMat D u v - adjMat D v u) * x v) =
        (∑ v : V, adjMat D u v * x v) - ∑ v : V, adjMat D v u * x v := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [h1, h2, hx]
    ring
  have hexp : 4 * (∑ u : V, (matVec (adjMat D) x u) ^ 2) =
      (∑ u : V, (x u + matVec (nonEdgeMat D) x u) ^ 2) +
      (∑ u : V, (matVec (skewAdjMat D) x u) ^ 2) -
      2 * (∑ u : V, (x u + matVec (nonEdgeMat D) x u) * matVec (skewAdjMat D) x u) := by
    rw [Finset.mul_sum]
    have hpt : ∀ u : V, 4 * (matVec (adjMat D) x u) ^ 2 =
        (x u + matVec (nonEdgeMat D) x u) ^ 2 + (matVec (skewAdjMat D) x u) ^ 2 -
        2 * ((x u + matVec (nonEdgeMat D) x u) * matVec (skewAdjMat D) x u) := fun u => by
      have hsq : 4 * (matVec (adjMat D) x u) ^ 2 = (2 * matVec (adjMat D) x u) ^ 2 := by ring
      rw [hsq, h2A u]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hxSx : (∑ u : V, x u * matVec (skewAdjMat D) x u) = 0 := by
    have hswap : (∑ u : V, x u * matVec (skewAdjMat D) x u) =
        -(∑ u : V, x u * matVec (skewAdjMat D) x u) := by
      unfold matVec skewAdjMat
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hC_sym : ∀ u v : V, nonEdgeMat D u v = nonEdgeMat D v u := fun u v => by
    unfold nonEdgeMat
    by_cases h : u = v
    · subst h; ring
    · have h' : v ≠ u := Ne.symm h
      simp only [h, h', ↓reduceIte]; ring
  have hS_skew : ∀ u v : V, skewAdjMat D u v = -skewAdjMat D v u := fun u v => by
    unfold skewAdjMat; ring
  have hCS : (∑ u : V, matVec (nonEdgeMat D) x u * matVec (skewAdjMat D) x u) =
      ∑ u : V, x u * matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u := by
    unfold matVec
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [hC_sym v u]; ring
  have hSC : (∑ u : V, matVec (nonEdgeMat D) x u * matVec (skewAdjMat D) x u) =
      -(∑ u : V, x u * matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u) := by
    let y : V → ℝ := matVec (nonEdgeMat D) x
    change (∑ u : V, y u * matVec (skewAdjMat D) x u) = -(∑ u : V, x u * matVec (skewAdjMat D) y u)
    unfold matVec
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hS_skew v u]; ring
  have hcross : (∑ u : V, (x u + matVec (nonEdgeMat D) x u) * matVec (skewAdjMat D) x u) =
      ∑ u : V, matVec (nonEdgeMat D) x u * matVec (skewAdjMat D) x u := by
    simp_rw [add_mul, Finset.sum_add_distrib, hxSx, zero_add]
  have hcomm : (∑ u : V, x u * (matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u -
      matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u)) =
      (∑ u : V, x u * matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u) -
      ∑ u : V, x u * matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hexp, hcross, hcomm]
  linarith

/-- **Normal Eulerian Spectral Splitting (`[S, C] = 0`, `4 ‖Ax‖₂² = ‖(I + C)x‖₂² + ‖Sx‖₂²`):**
    On every normal (`A Aᵀ = Aᵀ A`) Eulerian (`d⁺ = d⁻`) digraph (covering all Abelian Cayley
    digraphs, circulants, and normal association-scheme digraphs), `[S, C] = 0` identically. -/
theorem four_mul_adj_sq_normal_eulerian {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (heul : ∀ u : V, (outN D u).card = (inN D u).card)
    (hnorm : ∀ u v : V, (∑ z : V, adjMat D u z * adjMat D v z) =
      ∑ z : V, adjMat D z u * adjMat D z v)
    (x : V → ℝ) (hx : (∑ u : V, x u) = 0) :
    4 * (∑ u : V, (matVec (adjMat D) x u) ^ 2) =
      (∑ u : V, (x u + matVec (nonEdgeMat D) x u) ^ 2) +
      (∑ u : V, (matVec (skewAdjMat D) x u) ^ 2) := by
  have hS_row : ∀ u : V, (∑ z : V, skewAdjMat D u z) = 0 := fun u => by
    unfold skewAdjMat
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ z : V, adjMat D u z) = ((outN D u).card : ℝ) := by
      have : (∑ z : V, adjMat D u z) = ∑ z ∈ outN D u, (1 : ℝ) := by
        unfold adjMat outN; rw [Finset.sum_filter]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (∑ z : V, adjMat D z u) = ((inN D u).card : ℝ) := by
      have : (∑ z : V, adjMat D z u) = ∑ z ∈ inN D u, (1 : ℝ) := by
        unfold adjMat inN; rw [Finset.sum_filter]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, h2, heul u, sub_self]
  have hS_col : ∀ v : V, (∑ z : V, skewAdjMat D z v) = 0 := fun v => by
    have hneg : (∑ z : V, skewAdjMat D z v) = -(∑ z : V, skewAdjMat D v z) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ => by unfold skewAdjMat; ring
    rw [hneg, hS_row v, neg_zero]
  have hSC_eq : ∀ u v : V, (∑ z : V, skewAdjMat D u z * nonEdgeMat D z v) =
      ∑ z : V, nonEdgeMat D u z * skewAdjMat D z v := fun u v => by
    have hdiff : (∑ z : V, (skewAdjMat D u z * nonEdgeMat D z v -
        nonEdgeMat D u z * skewAdjMat D z v)) = 0 := by
      have hpt : ∀ z : V, skewAdjMat D u z * nonEdgeMat D z v -
          nonEdgeMat D u z * skewAdjMat D z v =
          (skewAdjMat D u z - skewAdjMat D z v) +
          ((if u = z then skewAdjMat D z v else 0) - (if z = v then skewAdjMat D u z else 0)) -
          2 * (adjMat D u z * adjMat D v z - adjMat D z u * adjMat D z v) := fun z => by
        unfold nonEdgeMat skewAdjMat
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hS_row u, hS_col v, sub_self, zero_add]
      have hd1 : (∑ z : V, if u = z then skewAdjMat D z v else 0) = skewAdjMat D u v := by simp
      have hd2 : (∑ z : V, if z = v then skewAdjMat D u z else 0) = skewAdjMat D u v := by simp
      rw [hd1, hd2, sub_self, hnorm u v, sub_self, mul_zero, sub_self]
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hcomm0 : ∀ u : V, matVec (skewAdjMat D) (matVec (nonEdgeMat D) x) u =
      matVec (nonEdgeMat D) (matVec (skewAdjMat D) x) u := fun u => by
    unfold matVec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hL : (∑ z : V, skewAdjMat D u z * (nonEdgeMat D z v * x v)) =
        (∑ z : V, skewAdjMat D u z * nonEdgeMat D z v) * x v := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
    have hR : (∑ z : V, nonEdgeMat D u z * (skewAdjMat D z v * x v)) =
        (∑ z : V, nonEdgeMat D u z * skewAdjMat D z v) * x v := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [hL, hR, hSC_eq u v]
  rw [four_mul_adj_sq_eq_nonedge_add_skew_add_comm D x hx]
  simp_rw [hcomm0, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Normal Diregular Non-Edge / Skew Spectral Criterion for All-Shift `Φ_q ≥ 0`:**
    On any normal `r`-diregular digraph of order `n ≥ qr + 1` (`n ≥ 2`), if every `x ⊥ 1`
    satisfies `4 ‖x‖₂² ≤ q² (‖(I + C)x‖₂² + ‖Sx‖₂²)`, then `Φ_q(D, w, t) ≥ 0` holds for every
    signed weight `w ∈ ℝ^n` and every shift `t ∈ ℝ`. -/
theorem normUsqShift_of_normal_diregular_nonedge_skew_gap {q r n : ℕ}
    (hn2 : 2 ≤ n) (hn : q * r + 1 ≤ n)
    (D : Fin n → Fin n → Prop) [DecidableRel D]
    (hreg : ∀ u, (outN D u).card = r ∧ (inN D u).card = r)
    (hnorm : ∀ u v : Fin n, (∑ z : Fin n, adjMat D u z * adjMat D v z) =
      ∑ z : Fin n, adjMat D z u * adjMat D z v)
    (hgap : ∀ x : Fin n → ℝ, (∑ u : Fin n, x u) = 0 →
      4 * (∑ u : Fin n, (x u) ^ 2) ≤
        (q : ℝ) ^ 2 * ((∑ u : Fin n, (x u + matVec (nonEdgeMat D) x u) ^ 2) +
          ∑ u : Fin n, (matVec (skewAdjMat D) x u) ^ 2))
    (w : Fin n → ℝ) (t : ℝ) :
    0 ≤ normUsqShift q D w t := by
  refine normUsqShift_of_diregular_spectral_gap hn2 hn D hreg ?_ w t
  intro x hx
  have heul : ∀ u : Fin n, (outN D u).card = (inN D u).card := fun u =>
    (hreg u).1.trans (hreg u).2.symm
  have hsplit := four_mul_adj_sq_normal_eulerian D heul hnorm x hx
  have hmat_eq : ∀ u : Fin n, matVec (adjMat D) x u = ∑ v ∈ outN D u, x v := fun u => by
    unfold matVec adjMat
    rw [sum_outN_eq D u x]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  simp_rw [hmat_eq] at hsplit
  have hg := hgap x hx
  rw [← hsplit] at hg
  linarith

/-! ### Part 20: Exact `(n + 1)`-Dimensional Lift `C_q = [[-qA, 1], [1ᵀ, 0]]` for All-Shift `Φ_q` -/

/-- Exact `(n + 1) × (n + 1)` linear operator `C_q(D) = [[-qA, 1], [1ᵀ, 0]]` on `Option V`:
    `some u` indexes vertices `V` and `none` indexes the free shift coordinate `t`. -/
def liftMat {V : Type*} (q : ℕ) (D : V → V → Prop) [DecidableRel D] :
    Option V → Option V → ℝ
  | some u, some v => -(q : ℝ) * adjMat D u v
  | some _, none   => 1
  | none,   some _ => 1
  | none,   none   => 0

/-- **Exact `(n + 1)`-Dimensional Factorization of All-Shift `Φ_q` (Zero `n - 1` Denominator):**
    For `z = (w, t) ∈ ℝ^{V ⊕ 1}`, `Φ_q(D, w, t) = ‖C_q z‖₂² - ‖z‖₂²` holds identically for all `n`. -/
theorem normUsqShift_eq_liftMat_sq_sub {V : Type*} [Fintype V] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (z : Option V → ℝ) :
    normUsqShift q D (fun u => z (some u)) (z none) =
      (∑ o : Option V, (matVec (liftMat q D) z o) ^ 2) - ∑ o : Option V, (z o) ^ 2 := by
  have hsome : ∀ u : V, matVec (liftMat q D) z (some u) =
      z none - (q : ℝ) * ∑ v ∈ outN D u, z (some v) := fun u => by
    unfold matVec
    rw [Fintype.sum_option]
    dsimp only [liftMat]
    rw [one_mul, sum_outN_eq D u (fun v => z (some v))]
    have hpt : ∀ v : V, -(q : ℝ) * adjMat D u v * z (some v) =
        -(q : ℝ) * (if D u v then z (some v) else 0) := fun v => by
      unfold adjMat; split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum]
    ring
  have hnone : matVec (liftMat q D) z none = ∑ v : V, z (some v) := by
    unfold matVec
    rw [Fintype.sum_option]
    dsimp only [liftMat]
    simp
  rw [Fintype.sum_option, Fintype.sum_option, hnone]
  simp_rw [hsome]
  unfold normUsqShift
  ring

/-- **Exact `(n + 1)`-Dimensional Vector Factorization of All-Shift `Φ_q^{vec}`:** -/
theorem vectorNormUsqShift_eq_liftMat {V ι : Type*} [Fintype V] [Fintype ι] (q : ℕ)
    (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) :
    let z : Option V → ι → ℝ := fun o k => Option.elim o (t k) (fun u => v u k)
    vectorNormUsqShift q D v t =
      (∑ o : Option V, ∑ k : ι, (∑ p : Option V, liftMat q D o p * z p k) ^ 2) -
        ∑ o : Option V, ∑ k : ι, (z o k) ^ 2 := by
  dsimp only
  let z : Option V → ι → ℝ := fun o k => Option.elim o (t k) (fun u => v u k)
  have hk : ∀ k : ι, normUsqShift q D (fun u => v u k) (t k) =
      (∑ o : Option V, (∑ p : Option V, liftMat q D o p * z p k) ^ 2) -
        ∑ o : Option V, (z o k) ^ 2 := fun k => by
    simpa only [z, Option.elim_some, Option.elim_none, matVec] using
      normUsqShift_eq_liftMat_sq_sub q D (fun o => z o k)
  unfold vectorNormUsqShift
  simp_rw [hk, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm (f := fun o k => (z o k) ^ 2)]

/-- **All-Shift Symmetrized Contraction-`U` Master Theorem on `ℝ^{n+1}` (`M̃_{Φ_q}(D) ∈ SPN`):**
    If an `(n + 1) × (n + 1)` Euclidean contraction `U` satisfies `R = U C_q` with
    `R_{ww} + R_{ww}ᵀ ≥ 2 I_n` (entrywise), `R_{wt} + R_{tw} = 0` (exact zero on the free-sign
    `w–t` block), and `R_{tt} ≥ 1`, then `0 ≤ vectorNormUsqShift q D v t` for every nonnegative-Gram
    vector family `v` and every vector shift `t` (hence `M̃_{Φ_q}(D) ∈ SPN`). -/
theorem vectorNormUsqShift_of_liftSymContraction {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (U : Option V → Option V → ℝ)
    (hU_contr : ∀ y : Option V → ℝ,
      (∑ o : Option V, (∑ p : Option V, U o p * y p) ^ 2) ≤ ∑ p : Option V, (y p) ^ 2)
    (hR_ww : ∀ u x : V, (if u = x then (2 : ℝ) else 0) ≤
      (∑ a : Option V, U (some u) a * liftMat q D a (some x)) +
      (∑ a : Option V, U (some x) a * liftMat q D a (some u)))
    (hR_wt : ∀ u : V,
      (∑ a : Option V, U (some u) a * liftMat q D a none) +
      (∑ a : Option V, U none a * liftMat q D a (some u)) = 0)
    (hR_tt : (1 : ℝ) ≤ ∑ a : Option V, U none a * liftMat q D a none)
    (v : V → ι → ℝ) (hgram : ∀ u x : V, 0 ≤ ∑ k : ι, v u k * v x k) (t : ι → ℝ) :
    0 ≤ vectorNormUsqShift q D v t := by
  let z : Option V → ι → ℝ := fun o k => Option.elim o (t k) (fun u => v u k)
  let R : Option V → Option V → ℝ := fun o p => ∑ a : Option V, U o a * liftMat q D a p
  let Y : Option V → ι → ℝ := fun a k => ∑ p : Option V, liftMat q D a p * z p k
  let G : Option V → Option V → ℝ := fun o p => ∑ k : ι, z o k * z p k
  have hG_sym : ∀ o p : Option V, G o p = G p o := fun o p =>
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hUY : ∀ o : Option V, ∀ k : ι, (∑ a : Option V, U o a * Y a k) = ∑ p : Option V, R o p * z p k := by
    intro o k
    dsimp only [Y, R]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpt : ∀ a : Option V, U o a * (liftMat q D a p * z p k) =
        (U o a * liftMat q D a p) * z p k := fun a => by ring
    simp_rw [hpt, ← Finset.sum_mul]
  have hstep1 : (∑ o : Option V, ∑ k : ι, (∑ p : Option V, R o p * z p k) ^ 2) ≤
      ∑ a : Option V, ∑ k : ι, (Y a k) ^ 2 := by
    calc (∑ o : Option V, ∑ k : ι, (∑ p : Option V, R o p * z p k) ^ 2)
        = ∑ o : Option V, ∑ k : ι, (∑ a : Option V, U o a * Y a k) ^ 2 :=
          Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun k _ => by rw [hUY o k]
      _ = ∑ k : ι, ∑ o : Option V, (∑ a : Option V, U o a * Y a k) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : ι, ∑ a : Option V, (Y a k) ^ 2 :=
          Finset.sum_le_sum fun k _ => hU_contr (fun a => Y a k)
      _ = ∑ a : Option V, ∑ k : ι, (Y a k) ^ 2 := Finset.sum_comm
  have hsq_lb : ∀ o : Option V, ∀ k : ι,
      2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2) ≤
        (∑ p : Option V, R o p * z p k) ^ 2 - (z o k) ^ 2 := fun o k => by
    have hnn : 0 ≤ ((∑ p : Option V, R o p * z p k) - z o k) ^ 2 := sq_nonneg _
    nlinarith only [hnn]
  have hcross_eq : (∑ o : Option V, ∑ k : ι, 2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2)) =
      ∑ o : Option V, ∑ p : Option V, (R o p + R p o - if o = p then (2 : ℝ) else 0) * G o p := by
    have hA : (∑ o : Option V, ∑ k : ι, z o k * (∑ p : Option V, R o p * z p k)) =
        ∑ o : Option V, ∑ p : Option V, R o p * G o p := by
      refine Finset.sum_congr rfl fun o _ => ?_
      have hinner : ∀ k : ι, z o k * (∑ p : Option V, R o p * z p k) =
          ∑ p : Option V, R o p * (z o k * z p k) := fun k => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    have hB : (∑ o : Option V, ∑ k : ι, (z o k) ^ 2) = ∑ o : Option V, G o o :=
      Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun k _ => sq (z o k)
    have h1 : (∑ o : Option V, ∑ k : ι, 2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2)) =
        2 * (∑ o : Option V, ∑ p : Option V, R o p * G o p) - 2 * (∑ o : Option V, G o o) := by
      have hpt : ∀ o : Option V, ∀ k : ι,
          2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2) =
          2 * (z o k * (∑ p : Option V, R o p * z p k)) - 2 * (z o k) ^ 2 := fun o k => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hB]
    have h2 : (∑ o : Option V, ∑ p : Option V, R p o * G o p) =
        ∑ o : Option V, ∑ p : Option V, R o p * G o p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ => by rw [hG_sym p o]
    have h3 : (∑ o : Option V, ∑ p : Option V, (if o = p then (2 : ℝ) else 0) * G o p) =
        2 * ∑ o : Option V, G o o := by
      have hterm : ∀ o : Option V, (∑ p : Option V, (if o = p then (2 : ℝ) else 0) * G o p) = 2 * G o o :=
        fun o => by simp [ite_mul, zero_mul]
      simp_rw [hterm, ← Finset.mul_sum]
    have h4 : (∑ o : Option V, ∑ p : Option V, (R o p + R p o - if o = p then (2 : ℝ) else 0) * G o p) =
        (∑ o : Option V, ∑ p : Option V, R o p * G o p) +
        (∑ o : Option V, ∑ p : Option V, R p o * G o p) -
        (∑ o : Option V, ∑ p : Option V, (if o = p then (2 : ℝ) else 0) * G o p) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h4, h2, h3]; ring
  have hcross_nn : 0 ≤ ∑ o : Option V, ∑ p : Option V,
      (R o p + R p o - if o = p then (2 : ℝ) else 0) * G o p := by
    rw [Fintype.sum_option]
    have hnone_row : (∑ p : Option V, (R none p + R p none - if none = p then (2 : ℝ) else 0) * G none p) =
        (R none none + R none none - 2) * G none none := by
      rw [Fintype.sum_option]
      simp only [↓reduceIte, reduceCtorEq]
      have hzero : (∑ u : V, (R none (some u) + R (some u) none - 0) * G none (some u)) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hwt := hR_wt u
        dsimp only [R] at hwt ⊢
        have : R none (some u) + R (some u) none - 0 = 0 := by linarith
        rw [this, zero_mul]
      rw [hzero, add_zero]
    have hsome_row : ∀ u : V, 0 ≤ ∑ p : Option V,
        (R (some u) p + R p (some u) - if some u = p then (2 : ℝ) else 0) * G (some u) p := fun u => by
      rw [Fintype.sum_option]
      have hwt0 : (R (some u) none + R none (some u) - if some u = none then (2 : ℝ) else 0) * G (some u) none = 0 := by
        simp only [reduceCtorEq, ↓reduceIte, sub_zero]
        have hwt := hR_wt u
        dsimp only [R] at hwt ⊢
        rw [hwt, zero_mul]
      rw [hwt0, zero_add]
      refine Finset.sum_nonneg fun x _ => ?_
      have hcoeff : 0 ≤ R (some u) (some x) + R (some x) (some u) -
          if some u = some x then (2 : ℝ) else 0 := by
        have hww := hR_ww u x
        dsimp only [R] at hww ⊢
        by_cases hux : u = x
        · subst hux; simp only [↓reduceIte] at hww ⊢; linarith
        · have hsne : (some u : Option V) ≠ some x := fun h => hux (Option.some.inj h)
          simp only [hux, hsne, ↓reduceIte] at hww ⊢; linarith
      exact mul_nonneg hcoeff (by simpa only [G, z, Option.elim_some] using hgram u x)
    have hGtt_nn : 0 ≤ G none none :=
      Finset.sum_nonneg fun k _ => by dsimp only [G, z]; exact mul_self_nonneg (t k)
    have htt_nn : 0 ≤ (R none none + R none none - 2) * G none none :=
      mul_nonneg (by dsimp only [R]; linarith) hGtt_nn
    rw [hnone_row]
    exact add_nonneg htt_nn (Finset.sum_nonneg fun u _ => hsome_row u)
  have hsum_lb : (∑ o : Option V, ∑ k : ι, 2 * (z o k * (∑ p : Option V, R o p * z p k) - (z o k) ^ 2)) ≤
      (∑ o : Option V, ∑ k : ι, (∑ p : Option V, R o p * z p k) ^ 2) - ∑ o : Option V, ∑ k : ι, (z o k) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ => hsq_lb o k
  rw [vectorNormUsqShift_eq_liftMat q D v t]
  change 0 ≤ (∑ a : Option V, ∑ k : ι, (Y a k) ^ 2) - ∑ o : Option V, ∑ k : ι, (z o k) ^ 2
  linarith

/-- **All-Shift `PSD ⇒` Exact `(n + 1)`-Dimensional Contraction Left Inverse (`U = C_q⁻¹`):**
    Whenever `Φ_q(D, w, t) ≥ 0` holds for all signed `w` and all `t` (i.e. `M̃_{Φ_q}(D) ⪰ 0`),
    `C_q` is bijective on `ℝ^{V ⊕ 1}` and `U = C_q⁻¹` is a contraction satisfying `U C_q = I_{n+1}`. -/
theorem exists_liftContraction_leftInv_of_normUsqShift_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (hpsd : ∀ (w : V → ℝ) (t : ℝ), 0 ≤ normUsqShift q D w t) :
    ∃ U : Option V → Option V → ℝ,
      (∀ y : Option V → ℝ,
        (∑ o : Option V, (∑ p : Option V, U o p * y p) ^ 2) ≤ ∑ p : Option V, (y p) ^ 2) ∧
      (∀ o p : Option V, (∑ a : Option V, U o a * liftMat q D a p) = if o = p then 1 else 0) := by
  have hnorm_ge : ∀ z : Option V → ℝ,
      (∑ o : Option V, (z o) ^ 2) ≤ ∑ o : Option V, (matVec (liftMat q D) z o) ^ 2 := fun z => by
    have h := hpsd (fun u => z (some u)) (z none)
    rw [normUsqShift_eq_liftMat_sq_sub q D z] at h
    linarith
  let L : (Option V → ℝ) →ₗ[ℝ] (Option V → ℝ) :=
    { toFun := matVec (liftMat q D)
      map_add' := fun a b => funext fun o => by
        dsimp only [matVec, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun o => by
        dsimp only [matVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 : (∑ o : Option V, (matVec (liftMat q D) z o) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      have ho : matVec (liftMat q D) z o = 0 := congrFun hz o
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
  refine ⟨U, ?_, ?_⟩
  · intro y
    have h1 : (∑ o : Option V, (∑ a : Option V, U o a * y a) ^ 2) = ∑ o : Option V, (e.symm y o) ^ 2 :=
      Finset.sum_congr rfl fun o _ => by rw [hUy y o]
    have h2 : (∑ o : Option V, (matVec (liftMat q D) (e.symm y) o) ^ 2) = ∑ o : Option V, (y o) ^ 2 := by
      refine Finset.sum_congr rfl fun o _ => ?_
      have he : matVec (liftMat q D) (e.symm y) o = y o := congrFun (e.apply_symm_apply y) o
      rw [he]
    rw [h1, ← h2]
    exact hnorm_ge (e.symm y)
  · intro o p
    have hcol : ∀ a : Option V, liftMat q D a p = L (Pi.single p (1 : ℝ)) a := fun a => by
      change liftMat q D a p = ∑ b : Option V, liftMat q D a b * (Pi.single p (1 : ℝ) : Option V → ℝ) b
      simp [Pi.single_apply]
    have hlhs : (∑ a : Option V, U o a * liftMat q D a p) = e.symm (e (Pi.single p (1 : ℝ))) o := by
      simp_rw [hcol]
      exact hUy (L (Pi.single p (1 : ℝ))) o
    rw [hlhs, e.symm_apply_apply]
    simp [Pi.single_apply]


/-! ### Part 25B: One-Negative-Eigenvalue Copositive ⇒ `SPN` & Unconditional All-Shift Tournament `M̃_{Φ_2}(T) ∈ SPN` -/

namespace OneNegSPN

private lemma orth2_trace_le {r : ℕ} (Q : Fin r → Fin r → ℝ)
    (hQ_psd : ∀ x : Fin r → ℝ, 0 ≤ ∑ i, ∑ j, x i * Q i j * x j)
    (e₁ e₂ : Fin r → ℝ) (he1 : ∑ i, (e₁ i) ^ 2 = 1) (he2 : ∑ i, (e₂ i) ^ 2 = 1)
    (he12 : ∑ i, e₁ i * e₂ i = 0) :
    (∑ i, ∑ j, e₁ i * Q i j * e₁ j) + (∑ i, ∑ j, e₂ i * Q i j * e₂ j) ≤ ∑ i, Q i i := by
  have hsum_nn : 0 ≤ ∑ k : Fin r,
      ∑ i : Fin r, ∑ j : Fin r,
        ((if i = k then (1 : ℝ) else 0) - e₁ k * e₁ i - e₂ k * e₂ i) * Q i j *
        ((if j = k then (1 : ℝ) else 0) - e₁ k * e₁ j - e₂ k * e₂ j) :=
    Finset.sum_nonneg fun k _ => hQ_psd _
  have hproj : ∀ i j : Fin r,
      ∑ k : Fin r,
        ((if i = k then (1 : ℝ) else 0) - e₁ k * e₁ i - e₂ k * e₂ i) *
        ((if j = k then (1 : ℝ) else 0) - e₁ k * e₁ j - e₂ k * e₂ j) =
      (if i = j then (1 : ℝ) else 0) - e₁ i * e₁ j - e₂ i * e₂ j := by
    intro i j
    have hexp : ∀ k : Fin r,
        ((if i = k then (1 : ℝ) else 0) - e₁ k * e₁ i - e₂ k * e₂ i) *
        ((if j = k then (1 : ℝ) else 0) - e₁ k * e₁ j - e₂ k * e₂ j) =
        (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)
        - (if i = k then (1 : ℝ) else 0) * (e₁ k * e₁ j)
        - (if i = k then (1 : ℝ) else 0) * (e₂ k * e₂ j)
        - (e₁ k * e₁ i) * (if j = k then (1 : ℝ) else 0)
        - (e₂ k * e₂ i) * (if j = k then (1 : ℝ) else 0)
        + (e₁ i * e₁ j) * (e₁ k) ^ 2
        + (e₂ i * e₂ j) * (e₂ k) ^ 2
        + (e₁ i * e₂ j + e₂ i * e₁ j) * (e₁ k * e₂ k) := fun k => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [he1, he2, he12]
    have hdd : ∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) =
        if i = j then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij, eq_comm]
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h1a : ∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (e₁ k * e₁ j) = e₁ i * e₁ j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2a : ∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (e₂ k * e₂ j) = e₂ i * e₂ j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h1b : ∑ k : Fin r, (e₁ k * e₁ i) * (if j = k then (1 : ℝ) else 0) = e₁ i * e₁ j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hkj; simp [hkj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2b : ∑ k : Fin r, (e₂ k * e₂ i) * (if j = k then (1 : ℝ) else 0) = e₂ i * e₂ j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hkj; simp [hkj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hdd, h1a, h2a, h1b, h2b]; ring
  have heq : ∑ k : Fin r,
      ∑ i : Fin r, ∑ j : Fin r,
        ((if i = k then (1 : ℝ) else 0) - e₁ k * e₁ i - e₂ k * e₂ i) * Q i j *
        ((if j = k then (1 : ℝ) else 0) - e₁ k * e₁ j - e₂ k * e₂ j) =
      (∑ i : Fin r, Q i i) - (∑ i, ∑ j, e₁ i * Q i j * e₁ j) - (∑ i, ∑ j, e₂ i * Q i j * e₂ j) := by
    have hswap : ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
        ((if i = k then (1 : ℝ) else 0) - e₁ k * e₁ i - e₂ k * e₂ i) * Q i j *
        ((if j = k then (1 : ℝ) else 0) - e₁ k * e₁ j - e₂ k * e₂ j) =
        ∑ i : Fin r, ∑ j : Fin r, Q i j *
          ∑ k : Fin r,
            ((if i = k then (1 : ℝ) else 0) - e₁ k * e₁ i - e₂ k * e₂ i) *
            ((if j = k then (1 : ℝ) else 0) - e₁ k * e₁ j - e₂ k * e₂ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]
    simp_rw [hproj, mul_sub, Finset.sum_sub_distrib]
    have htr : ∑ i : Fin r, ∑ j : Fin r, Q i j * (if i = j then (1 : ℝ) else 0) = ∑ i : Fin r, Q i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hq1 : ∑ i : Fin r, ∑ j : Fin r, Q i j * (e₁ i * e₁ j) = ∑ i, ∑ j, e₁ i * Q i j * e₁ j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hq2 : ∑ i : Fin r, ∑ j : Fin r, Q i j * (e₂ i * e₂ j) = ∑ i, ∑ j, e₂ i * Q i j * e₂ j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr, hq1, hq2]
  linarith

private lemma orth1_trace_le {r : ℕ} (Q : Fin r → Fin r → ℝ)
    (hQ_psd : ∀ x : Fin r → ℝ, 0 ≤ ∑ i, ∑ j, x i * Q i j * x j)
    (e : Fin r → ℝ) (he : ∑ i, (e i) ^ 2 = 1) :
    (∑ i, ∑ j, e i * Q i j * e j) ≤ ∑ i, Q i i := by
  have hsum_nn : 0 ≤ ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
      ((if i = k then (1 : ℝ) else 0) - e k * e i) * Q i j *
      ((if j = k then (1 : ℝ) else 0) - e k * e j) :=
    Finset.sum_nonneg fun k _ => hQ_psd _
  have hproj : ∀ i j : Fin r,
      ∑ k : Fin r, ((if i = k then (1 : ℝ) else 0) - e k * e i) *
        ((if j = k then (1 : ℝ) else 0) - e k * e j) =
      (if i = j then (1 : ℝ) else 0) - e i * e j := by
    intro i j
    have hexp : ∀ k : Fin r,
        ((if i = k then (1 : ℝ) else 0) - e k * e i) *
        ((if j = k then (1 : ℝ) else 0) - e k * e j) =
        (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)
        - (if i = k then (1 : ℝ) else 0) * (e k * e j)
        - (e k * e i) * (if j = k then (1 : ℝ) else 0)
        + (e i * e j) * (e k) ^ 2 := fun k => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [he]
    have hdd : ∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) =
        if i = j then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij, eq_comm]
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h1a : ∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (e k * e j) = e i * e j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h1b : ∑ k : Fin r, (e k * e i) * (if j = k then (1 : ℝ) else 0) = e i * e j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hkj; simp [hkj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hdd, h1a, h1b]; ring
  have heq : ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
      ((if i = k then (1 : ℝ) else 0) - e k * e i) * Q i j *
      ((if j = k then (1 : ℝ) else 0) - e k * e j) =
      (∑ i : Fin r, Q i i) - ∑ i, ∑ j, e i * Q i j * e j := by
    have hswap : ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
        ((if i = k then (1 : ℝ) else 0) - e k * e i) * Q i j *
        ((if j = k then (1 : ℝ) else 0) - e k * e j) =
        ∑ i : Fin r, ∑ j : Fin r, Q i j *
          ∑ k : Fin r, ((if i = k then (1 : ℝ) else 0) - e k * e i) *
            ((if j = k then (1 : ℝ) else 0) - e k * e j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]; simp_rw [hproj, mul_sub, Finset.sum_sub_distrib]
    have htr : ∑ i : Fin r, ∑ j : Fin r, Q i j * (if i = j then (1 : ℝ) else 0) = ∑ i : Fin r, Q i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hq1 : ∑ i : Fin r, ∑ j : Fin r, Q i j * (e i * e j) = ∑ i, ∑ j, e i * Q i j * e j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr, hq1]
  linarith

/-- **2-Vector Matrix-Supremum Trace Bound (Elementary, Zero Matrix Square Roots):** -/
theorem two_rank1_trace_lower_bound {r : ℕ} (Q : Fin r → Fin r → ℝ)
    (hQ_psd : ∀ x : Fin r → ℝ, 0 ≤ ∑ i, ∑ j, x i * Q i j * x j)
    (u₁ u₂ : Fin r → ℝ)
    (h1 : ∀ x : Fin r → ℝ, (∑ i, u₁ i * x i) ^ 2 ≤ ∑ i, ∑ j, x i * Q i j * x j)
    (h2 : ∀ x : Fin r → ℝ, (∑ i, u₂ i * x i) ^ 2 ≤ ∑ i, ∑ j, x i * Q i j * x j) :
    let S : ℝ := (∑ i, (u₁ i) ^ 2) + (∑ i, (u₂ i) ^ 2)
    let C : ℝ := ∑ i, u₁ i * u₂ i
    S + Real.sqrt (S ^ 2 - 4 * C ^ 2) ≤ 2 * ∑ i, Q i i := by
  dsimp only
  set n1 : ℝ := ∑ i, (u₁ i) ^ 2
  set n2 : ℝ := ∑ i, (u₂ i) ^ 2
  set S : ℝ := n1 + n2
  set C : ℝ := ∑ i, u₁ i * u₂ i
  have hn1_nn : 0 ≤ n1 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn2_nn : 0 ≤ n2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : C ^ 2 ≤ n1 * n2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u₁ u₂
  have hdisc_nn : 0 ≤ S ^ 2 - 4 * C ^ 2 := by
    have hident : S ^ 2 - 4 * C ^ 2 = (n1 - n2) ^ 2 + 4 * (n1 * n2 - C ^ 2) := by
      dsimp only [S]; ring
    linarith [sq_nonneg (n1 - n2)]
  by_cases hdep : n1 * n2 - C ^ 2 = 0
  · have hsqrt : Real.sqrt (S ^ 2 - 4 * C ^ 2) = |n1 - n2| := by
      have heq : S ^ 2 - 4 * C ^ 2 = (n1 - n2) ^ 2 := by dsimp only [S]; linarith
      rw [heq, Real.sqrt_sq_eq_abs]
    rw [hsqrt]
    have htr_nn : 0 ≤ ∑ i, Q i i := Finset.sum_nonneg fun k _ => by
      have hk := hQ_psd (fun i => if i = k then 1 else 0)
      have heqk : ∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * Q i j * (if j = k then (1 : ℝ) else 0) = Q k k := by
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro h; exact absurd (Finset.mem_univ k) h
        · intro i _ hik; simp [hik]
        · intro h; exact absurd (Finset.mem_univ k) h
      linarith
    have hle1 : n1 ≤ ∑ i, Q i i := by
      by_cases h0 : n1 = 0
      · linarith
      · have hpos : 0 < n1 := lt_of_le_of_ne hn1_nn (Ne.symm h0)
        set e : Fin r → ℝ := fun i => u₁ i / Real.sqrt n1
        have he1 : ∑ i, (e i) ^ 2 = 1 := by
          have : ∀ i, (e i) ^ 2 = (u₁ i) ^ 2 / n1 := fun i => by
            dsimp [e]; rw [div_pow, Real.sq_sqrt hn1_nn]
          simp_rw [this, ← Finset.sum_div]; exact div_self hpos.ne'
        have hdot : (∑ i, u₁ i * e i) ^ 2 = n1 := by
          have : ∀ i, u₁ i * e i = (u₁ i) ^ 2 / Real.sqrt n1 := fun i => by dsimp [e]; ring
          simp_rw [this, ← Finset.sum_div]
          rw [div_pow, Real.sq_sqrt hn1_nn]
          change n1 ^ 2 / n1 = n1
          field_simp [hpos.ne']
        exact (hdot ▸ h1 e).trans (orth1_trace_le Q hQ_psd e he1)
    have hle2 : n2 ≤ ∑ i, Q i i := by
      by_cases h0 : n2 = 0
      · linarith
      · have hpos : 0 < n2 := lt_of_le_of_ne hn2_nn (Ne.symm h0)
        set e : Fin r → ℝ := fun i => u₂ i / Real.sqrt n2
        have he2 : ∑ i, (e i) ^ 2 = 1 := by
          have : ∀ i, (e i) ^ 2 = (u₂ i) ^ 2 / n2 := fun i => by
            dsimp [e]; rw [div_pow, Real.sq_sqrt hn2_nn]
          simp_rw [this, ← Finset.sum_div]; exact div_self hpos.ne'
        have hdot : (∑ i, u₂ i * e i) ^ 2 = n2 := by
          have : ∀ i, u₂ i * e i = (u₂ i) ^ 2 / Real.sqrt n2 := fun i => by dsimp [e]; ring
          simp_rw [this, ← Finset.sum_div]
          rw [div_pow, Real.sq_sqrt hn2_nn]
          change n2 ^ 2 / n2 = n2
          field_simp [hpos.ne']
        exact (hdot ▸ h2 e).trans (orth1_trace_le Q hQ_psd e he2)
    rcases le_or_gt n2 n1 with h | h
    · rw [abs_of_nonneg (by linarith)]; dsimp only [S]; linarith
    · rw [abs_of_neg (by linarith)]; dsimp only [S]; linarith
  · have hdet_pos : 0 < n1 * n2 - C ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm hdep)
    have hn1_pos : 0 < n1 := by nlinarith [sq_nonneg C]
    set s1 : ℝ := Real.sqrt n1
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hn1_pos
    set b₁ : Fin r → ℝ := fun i => u₁ i / s1
    set α : ℝ := C / s1
    set β : ℝ := Real.sqrt (n1 * n2 - C ^ 2) / s1
    have hβ_pos : 0 < β := div_pos (Real.sqrt_pos.mpr hdet_pos) hs1_pos
    set b₂ : Fin r → ℝ := fun i => (u₂ i - α * b₁ i) / β
    have hb1_sq : ∑ i, (b₁ i) ^ 2 = 1 := by
      have : ∀ i, (b₁ i) ^ 2 = (u₁ i) ^ 2 / n1 := fun i => by dsimp [b₁, s1]; rw [div_pow, Real.sq_sqrt hn1_nn]
      simp_rw [this, ← Finset.sum_div]; exact div_self hn1_pos.ne'
    have hu1_b1 : ∑ i, u₁ i * b₁ i = s1 := by
      have : ∀ i, u₁ i * b₁ i = (u₁ i) ^ 2 / s1 := fun i => by dsimp [b₁]; ring
      simp_rw [this, ← Finset.sum_div]
      change n1 / s1 = s1
      have hs1sq : s1 ^ 2 = n1 := Real.sq_sqrt hn1_nn
      field_simp [hs1_pos.ne']; linarith
    have hu2_b1 : ∑ i, u₂ i * b₁ i = α := by
      have : ∀ i, u₂ i * b₁ i = (u₁ i * u₂ i) / s1 := fun i => by dsimp [b₁]; ring
      simp_rw [this, ← Finset.sum_div]; rfl
    have hb12 : ∑ i, b₁ i * b₂ i = 0 := by
      have : ∀ i, b₁ i * b₂ i = (u₂ i * b₁ i - α * (b₁ i) ^ 2) / β := fun i => by dsimp [b₂]; ring
      simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hu2_b1, hb1_sq]
      simp
    have hβ_sq : β ^ 2 = n2 - α ^ 2 := by
      dsimp only [β, α, s1]
      rw [div_pow, div_pow, Real.sq_sqrt hdet_pos.le, Real.sq_sqrt hn1_nn]
      field_simp [hn1_pos.ne']
    have hb2_sq : ∑ i, (b₂ i) ^ 2 = 1 := by
      have hnum : ∑ i, (u₂ i - α * b₁ i) ^ 2 = β ^ 2 := by
        have hexp : ∀ i, (u₂ i - α * b₁ i) ^ 2 = (u₂ i) ^ 2 - 2 * α * (u₂ i * b₁ i) + α ^ 2 * (b₁ i) ^ 2 :=
          fun i => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu2_b1, hb1_sq]
        have : ∑ i, (u₂ i) ^ 2 = n2 := rfl
        rw [this, hβ_sq]; ring
      have : ∀ i, (b₂ i) ^ 2 = (u₂ i - α * b₁ i) ^ 2 / β ^ 2 := fun i => by dsimp [b₂]; rw [div_pow]
      simp_rw [this, ← Finset.sum_div, hnum, div_self (sq_pos_of_pos hβ_pos).ne']
    have hu1_b2 : ∑ i, u₁ i * b₂ i = 0 := by
      have : ∀ i, u₁ i * b₂ i = s1 * (b₁ i * b₂ i) := fun i => by dsimp [b₁]; field_simp [hs1_pos.ne']
      simp_rw [this, ← Finset.mul_sum, hb12, mul_zero]
    have hu2_b2 : ∑ i, u₂ i * b₂ i = β := by
      have : ∀ i, u₂ i * b₂ i = (u₂ i - α * b₁ i) * b₂ i + α * (b₁ i * b₂ i) := fun i => by ring
      have h1' : ∀ i, (u₂ i - α * b₁ i) * b₂ i = β * (b₂ i) ^ 2 := fun i => by
        dsimp [b₂]; field_simp [hβ_pos.ne']
      simp_rw [this, Finset.sum_add_distrib, h1', ← Finset.mul_sum, hb2_sq, hb12]
      ring
    set A : ℝ := n1 - (α ^ 2 - β ^ 2)
    set B : ℝ := -2 * α * β
    set R : ℝ := Real.sqrt (S ^ 2 - 4 * C ^ 2)
    have hAB_eq : A ^ 2 + B ^ 2 = S ^ 2 - 4 * C ^ 2 := by
      have hα_sq : α ^ 2 = C ^ 2 / n1 := by dsimp [α, s1]; rw [div_pow, Real.sq_sqrt hn1_nn]
      dsimp only [A, B, S]
      have h1' : (n1 - (α ^ 2 - β ^ 2)) ^ 2 + (-2 * α * β) ^ 2 =
          (n1 + α ^ 2 + β ^ 2) ^ 2 - 4 * n1 * α ^ 2 := by ring
      rw [h1', hβ_sq]
      have h2' : n1 * α ^ 2 = C ^ 2 := by rw [hα_sq]; field_simp [hn1_pos.ne']
      nlinarith [h2']
    have hR_pos : 0 < R := by
      have hident : S ^ 2 - 4 * C ^ 2 = (n1 - n2) ^ 2 + 4 * (n1 * n2 - C ^ 2) := by
        dsimp only [S]; ring
      have hpos : 0 < S ^ 2 - 4 * C ^ 2 := by linarith [sq_nonneg (n1 - n2)]
      exact Real.sqrt_pos.mpr hpos
    have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := by rw [hAB_eq]; exact Real.sq_sqrt hdisc_nn
    have hA_le_R : |A| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [← hAB_eq]; nlinarith [sq_nonneg B])
    set c : ℝ := Real.sqrt ((R + A) / (2 * R))
    set s_mag : ℝ := Real.sqrt ((R - A) / (2 * R))
    set s : ℝ := if 0 ≤ B then s_mag else -s_mag
    have hc_sq : c ^ 2 = (R + A) / (2 * R) :=
      Real.sq_sqrt (div_nonneg (by linarith [(abs_le.mp hA_le_R).1]) (by linarith))
    have hs_sq : s ^ 2 = (R - A) / (2 * R) := by
      have h1' : s ^ 2 = s_mag ^ 2 := by dsimp only [s]; split_ifs <;> ring
      rw [h1']; exact Real.sq_sqrt (div_nonneg (by linarith [(abs_le.mp hA_le_R).2]) (by linarith))
    have hcs_one : c ^ 2 + s ^ 2 = 1 := by rw [hc_sq, hs_sq]; field_simp [hR_pos.ne']; ring
    have hcos2 : c ^ 2 - s ^ 2 = A / R := by rw [hc_sq, hs_sq]; field_simp [hR_pos.ne']; ring
    have hsin2 : 2 * c * s = B / R := by
      have hprod_sq : (2 * c * s_mag) ^ 2 = (B / R) ^ 2 := by
        have h1' : (2 * c * s_mag) ^ 2 = 4 * c ^ 2 * s_mag ^ 2 := by ring
        have hsm : s_mag ^ 2 = (R - A) / (2 * R) :=
          Real.sq_sqrt (div_nonneg (by linarith [(abs_le.mp hA_le_R).2]) (by linarith))
        have hBsq : B ^ 2 = R ^ 2 - A ^ 2 := by linarith [hR_sq]
        rw [h1', hc_sq, hsm, div_pow, hBsq]
        field_simp [hR_pos.ne']; ring
      have hmag : 2 * c * s_mag = |B / R| := by
        have hnn : 0 ≤ 2 * c * s_mag := by positivity
        rw [← Real.sqrt_sq hnn, hprod_sq, Real.sqrt_sq_eq_abs]
      dsimp only [s]
      split_ifs with hB
      · rw [hmag, abs_of_nonneg (div_nonneg hB hR_pos.le)]
      · have hBneg : B / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB) hR_pos.le
        have : 2 * c * (-s_mag) = -(2 * c * s_mag) := by ring
        rw [this, hmag, abs_of_nonpos hBneg]; ring
    set e₁ : Fin r → ℝ := fun i => c * b₁ i + s * b₂ i
    set e₂ : Fin r → ℝ := fun i => -s * b₁ i + c * b₂ i
    have he1_sq : ∑ i, (e₁ i) ^ 2 = 1 := by
      have hexp : ∀ i, (e₁ i) ^ 2 = c ^ 2 * (b₁ i) ^ 2 + 2 * c * s * (b₁ i * b₂ i) + s ^ 2 * (b₂ i) ^ 2 :=
        fun i => by dsimp [e₁]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hb1_sq, hb2_sq, hb12]; linarith
    have he2_sq : ∑ i, (e₂ i) ^ 2 = 1 := by
      have hexp : ∀ i, (e₂ i) ^ 2 = s ^ 2 * (b₁ i) ^ 2 - 2 * c * s * (b₁ i * b₂ i) + c ^ 2 * (b₂ i) ^ 2 :=
        fun i => by dsimp [e₂]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hb1_sq, hb2_sq, hb12]
      linarith
    have he12 : ∑ i, e₁ i * e₂ i = 0 := by
      have hexp : ∀ i, e₁ i * e₂ i = -c * s * (b₁ i) ^ 2 + (c ^ 2 - s ^ 2) * (b₁ i * b₂ i) + c * s * (b₂ i) ^ 2 :=
        fun i => by dsimp [e₁, e₂]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hb1_sq, hb2_sq, hb12]; ring
    have hd1 : ∑ i, u₁ i * e₁ i = c * s1 := by
      have hexp : ∀ i, u₁ i * e₁ i = c * (u₁ i * b₁ i) + s * (u₁ i * b₂ i) := fun i => by dsimp [e₁]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hu1_b1, hu1_b2]; ring
    have hd2 : ∑ i, u₂ i * e₂ i = -s * α + c * β := by
      have hexp : ∀ i, u₂ i * e₂ i = -s * (u₂ i * b₁ i) + c * (u₂ i * b₂ i) := fun i => by dsimp [e₂]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hu2_b1, hu2_b2]
    have hsum_dots : 2 * ((∑ i, u₁ i * e₁ i) ^ 2 + (∑ i, u₂ i * e₂ i) ^ 2) = S + R := by
      rw [hd1, hd2]
      have hs1sq : s1 ^ 2 = n1 := Real.sq_sqrt hn1_nn
      have hαβ : α ^ 2 + β ^ 2 = n2 := by linarith [hβ_sq]
      have htrig : 2 * ((c * s1) ^ 2 + (-s * α + c * β) ^ 2) =
          (n1 + (α ^ 2 + β ^ 2)) * (c ^ 2 + s ^ 2) + A * (c ^ 2 - s ^ 2) + B * (2 * c * s) := by
        have hc2s1 : (c * s1) ^ 2 = c ^ 2 * n1 := by rw [mul_pow, hs1sq]
        rw [hc2s1]; dsimp only [A, B]; ring
      rw [htrig, hcs_one, hcos2, hsin2, hαβ]
      have hAR : A * (A / R) + B * (B / R) = R := by
        field_simp [hR_pos.ne']; linarith [hR_sq]
      dsimp only [S]; linarith
    have hq_le := orth2_trace_le Q hQ_psd e₁ e₂ he1_sq he2_sq he12
    have h1e := h1 e₁
    have h2e := h2 e₂
    linarith

/-- **Key 3-Line Vector Inequality:**
    If `Q ⪰ (v+a)(v+a)ᵀ`, `Q ⪰ (-v+b)(-v+b)ᵀ`, and `⟨a, b⟩ ≥ 0`, then `tr(Q) ≥ ‖v‖²`. -/
theorem two_cone_dnn_key_ineq {r : ℕ} (Q : Fin r → Fin r → ℝ)
    (hQ_psd : ∀ x : Fin r → ℝ, 0 ≤ ∑ i, ∑ j, x i * Q i j * x j)
    (v a b : Fin r → ℝ) (hab : 0 ≤ ∑ i, a i * b i)
    (h1 : ∀ x : Fin r → ℝ, (∑ i, (v i + a i) * x i) ^ 2 ≤ ∑ i, ∑ j, x i * Q i j * x j)
    (h2 : ∀ x : Fin r → ℝ, (∑ i, (-v i + b i) * x i) ^ 2 ≤ ∑ i, ∑ j, x i * Q i j * x j) :
    ∑ i, (v i) ^ 2 ≤ ∑ i, Q i i := by
  have htr := two_rank1_trace_lower_bound Q hQ_psd (fun i => v i + a i) (fun i => -v i + b i) h1 h2
  dsimp only at htr
  set V2 : ℝ := ∑ i, (v i) ^ 2
  set S : ℝ := (∑ i, (v i + a i) ^ 2) + (∑ i, (-v i + b i) ^ 2)
  set C : ℝ := ∑ i, (v i + a i) * (-v i + b i)
  by_cases hSbig : 2 * V2 ≤ S
  · have hsq_nn : 0 ≤ Real.sqrt (S ^ 2 - 4 * C ^ 2) := Real.sqrt_nonneg _
    linarith
  · push Not at hSbig
    set d : Fin r → ℝ := fun i => v i + a i - b i
    set D2 : ℝ := ∑ i, (d i) ^ 2
    set VD : ℝ := ∑ i, v i * d i
    set γ : ℝ := ∑ i, a i * b i
    have hS_eq : S - V2 = D2 + 2 * γ := by
      have hterm : ∀ i, (v i + a i) ^ 2 + (-v i + b i) ^ 2 - (v i) ^ 2 = (d i) ^ 2 + 2 * (a i * b i) :=
        fun i => by dsimp [d]; ring
      dsimp only [S, V2, D2, γ]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hterm i,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hC_eq : -C = VD - γ := by
      have hterm : ∀ i, -((v i + a i) * (-v i + b i)) = v i * d i - a i * b i :=
        fun i => by dsimp [d]; ring
      dsimp only [C, VD, γ]
      rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
    have hcs : VD ^ 2 ≤ V2 * D2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v d
    have hvd_sq : 0 ≤ ∑ i, (v i + d i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hvd_exp : ∑ i, (v i + d i) ^ 2 = V2 + 2 * VD + D2 := by
      have : ∀ i, (v i + d i) ^ 2 = (v i) ^ 2 + 2 * (v i * d i) + (d i) ^ 2 := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hγ_lt : D2 + 2 * γ < V2 := by linarith
    have hpos_factor : 0 ≤ (V2 + 2 * VD + D2) + (V2 - D2 - γ) := by linarith
    have hkey : 0 ≤ V2 * (S - V2) - C ^ 2 := by
      have hident : V2 * (S - V2) - C ^ 2 =
          (V2 * D2 - VD ^ 2) + γ * ((V2 + 2 * VD + D2) + (V2 - D2 - γ)) := by
        have hC2 : C ^ 2 = (VD - γ) ^ 2 := by rw [← neg_sq C, hC_eq]
        rw [hS_eq, hC2]; ring
      rw [hident]
      exact add_nonneg (by linarith) (mul_nonneg hab hpos_factor)
    have hsq_le : (2 * V2 - S) ^ 2 ≤ S ^ 2 - 4 * C ^ 2 := by nlinarith
    have hsqrt_ge : 2 * V2 - S ≤ Real.sqrt (S ^ 2 - 4 * C ^ 2) := by
      have hnn : 0 ≤ 2 * V2 - S := by linarith
      calc 2 * V2 - S = Real.sqrt ((2 * V2 - S) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (S ^ 2 - 4 * C ^ 2) := Real.sqrt_le_sqrt hsq_le
    linarith

private lemma exists_nonneg_dual_of_pd_copos {n : ℕ}
    (Pε : Fin n → Fin n → ℝ) (hP_sym : ∀ i j, Pε i j = Pε j i)
    {ε : ℝ} (hε : 0 < ε)
    (hP_pd : ∀ x : Fin n → ℝ, (∑ i, (x i) ^ 2) * ε ≤ ∑ i, ∑ j, x i * Pε i j * x j)
    (w : Fin n → ℝ)
    (hw_cop : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∑ i, w i * x i) ^ 2 ≤ ∑ i, ∑ j, x i * Pε i j * x j) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧
      ∀ x : Fin n → ℝ, (∑ i, (w i + y i) * x i) ^ 2 ≤ ∑ i, ∑ j, x i * Pε i j * x j := by
  let bil : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x z => ∑ i, ∑ j, x i * Pε i j * z j
  have hbil_sym : ∀ x z, bil x z = bil z x := fun x z => by
    dsimp [bil]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hP_sym j i]; ring
  have hbil_nn : ∀ x, 0 ≤ bil x x := fun x =>
    le_trans (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hε.le) (hP_pd x)
  have hbil_add_l : ∀ x y z, bil (x + y) z = bil x z + bil y z := fun x y z => by
    dsimp only [bil]
    have ht : ∀ i j, (x + y) i * Pε i j * z j = x i * Pε i j * z j + y i * Pε i j * z j :=
      fun i j => by simp only [Pi.add_apply]; ring
    simp_rw [ht, Finset.sum_add_distrib]
  have hbil_add_r : ∀ x y z, bil x (y + z) = bil x y + bil x z := fun x y z => by
    rw [hbil_sym, hbil_add_l, hbil_sym y x, hbil_sym z x]
  have hbil_smul_l : ∀ (c : ℝ) x z, bil (c • x) z = c * bil x z := fun c x z => by
    dsimp only [bil]
    have ht : ∀ i j, (c • x) i * Pε i j * z j = c * (x i * Pε i j * z j) :=
      fun i j => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [ht, ← Finset.mul_sum]
  have hbil_smul_r : ∀ (c : ℝ) x z, bil x (c • z) = c * bil x z := fun c x z => by
    rw [hbil_sym, hbil_smul_l, hbil_sym z x]
  have hbil_cs : ∀ x z, (bil x z) ^ 2 ≤ bil x x * bil z z := fun x z => by
    have hpoly : ∀ t : ℝ, 0 ≤ bil x x * t ^ 2 + 2 * bil x z * t + bil z z := fun t => by
      have h := hbil_nn (t • x + z)
      have heq : bil (t • x + z) (t • x + z) = bil x x * t ^ 2 + 2 * bil x z * t + bil z z := by
        rw [hbil_add_l, hbil_add_r, hbil_add_r, hbil_smul_l, hbil_smul_r, hbil_smul_l, hbil_smul_r,
          hbil_sym z x]
        ring
      linarith
    by_cases hx0 : bil x x = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * bil x z * t + bil z z := fun t => by
        have := hpoly t; rw [hx0, zero_mul, zero_add] at this; exact this
      have hxz0 : bil x z = 0 := by
        by_contra hne
        have := hlin (-(bil z z + 1) / (2 * bil x z))
        have hmul : 2 * bil x z * (-(bil z z + 1) / (2 * bil x z)) = -(bil z z + 1) := by
          field_simp [hne]
        linarith
      rw [hx0, hxz0]; norm_num
    · have hx_pos : 0 < bil x x := lt_of_le_of_ne (hbil_nn x) (Ne.symm hx0)
      have h := hpoly (-(bil x z) / bil x x)
      have heq : bil x x * (-(bil x z) / bil x x) ^ 2 + 2 * bil x z * (-(bil x z) / bil x x) + bil z z =
          (bil x x * bil z z - (bil x z) ^ 2) / bil x x := by field_simp [hx_pos.ne']; ring
      rw [heq, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hbil_tri : ∀ x z, Real.sqrt (bil (x + z) (x + z)) ≤ Real.sqrt (bil x x) + Real.sqrt (bil z z) := by
    intro x z
    have hsq : bil (x + z) (x + z) ≤ (Real.sqrt (bil x x) + Real.sqrt (bil z z)) ^ 2 := by
      have heq : bil (x + z) (x + z) = bil x x + 2 * bil x z + bil z z := by
        rw [hbil_add_l, hbil_add_r, hbil_add_r, hbil_sym z x]; ring
      have hcs1 : bil x z ≤ Real.sqrt (bil x x) * Real.sqrt (bil z z) := by
        rw [← Real.sqrt_mul (hbil_nn x)]
        exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hbil_cs x z))
      have h1 := Real.sq_sqrt (hbil_nn x)
      have h2 := Real.sq_sqrt (hbil_nn z)
      nlinarith
    have hnn : 0 ≤ Real.sqrt (bil x x) + Real.sqrt (bil z z) := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc Real.sqrt (bil (x + z) (x + z))
        ≤ Real.sqrt ((Real.sqrt (bil x x) + Real.sqrt (bil z z)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (bil x x) + Real.sqrt (bil z z) := Real.sqrt_sq hnn
  have hbil_smul_sqrt : ∀ (c : ℝ), 0 ≤ c → ∀ x, Real.sqrt (bil (c • x) (c • x)) = c * Real.sqrt (bil x x) := by
    intro c hc x
    have heq : bil (c • x) (c • x) = c ^ 2 * bil x x := by
      rw [hbil_smul_l, hbil_smul_r]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  let L : Set (Fin n → ℝ) := {x | Real.sqrt (bil x x) < ∑ i, w i * x i}
  by_cases hLempty : L = ∅
  · refine ⟨0, fun _ => le_rfl, fun x => ?_⟩
    simp only [Pi.zero_apply, add_zero]
    have hnot : ∀ z : Fin n → ℝ, ∑ i, w i * z i ≤ Real.sqrt (bil z z) := fun z => by
      by_contra hlt; push Not at hlt
      have : z ∈ L := hlt
      rw [hLempty] at this; exact this
    have h1 := hnot x
    have h2 := hnot (-x)
    have hneg_bil : bil (-x) (-x) = bil x x := by
      dsimp [bil]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hneg_dot : ∑ i, w i * (-x) i = -(∑ i, w i * x i) := by
      simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [hneg_bil, hneg_dot] at h2
    have hsq : (∑ i, w i * x i) ^ 2 ≤ (Real.sqrt (bil x x)) ^ 2 := by nlinarith [Real.sqrt_nonneg (bil x x)]
    rw [Real.sq_sqrt (hbil_nn x)] at hsq
    exact hsq
  · have hLne : L.Nonempty := Set.nonempty_iff_ne_empty.mpr hLempty
    have hL_open : IsOpen L := by
      have hcont_bil : Continuous (fun x : Fin n → ℝ => bil x x) := by
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
      have hcont_dot : Continuous (fun x : Fin n → ℝ => ∑ i, w i * x i) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      exact isOpen_lt (Real.continuous_sqrt.comp hcont_bil) hcont_dot
    have hL_conv : Convex ℝ L := by
      intro x hx y hy a b ha hb hab
      have htri := hbil_tri (a • x) (b • y)
      rw [hbil_smul_sqrt a ha x, hbil_smul_sqrt b hb y] at htri
      have hdot : ∑ i, w i * (a • x + b • y) i = a * (∑ i, w i * x i) + b * (∑ i, w i * y i) := by
        have ht : ∀ i, w i * (a • x + b • y) i = a * (w i * x i) + b * (w i * y i) :=
          fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      change Real.sqrt (bil (a • x + b • y) (a • x + b • y)) < ∑ i, w i * (a • x + b • y) i
      rw [hdot]
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_mul, zero_add, one_mul] at htri ⊢; exact lt_of_le_of_lt htri hy
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * Real.sqrt (bil x x) < a * ∑ i, w i * x i := mul_lt_mul_of_pos_left hx hap
        have h2 : b * Real.sqrt (bil y y) ≤ b * ∑ i, w i * y i := mul_le_mul_of_nonneg_left hy.le hb
        linarith
    let K : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}
    have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb _ i =>
      add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    have hdisj : Disjoint L K := by
      rw [Set.disjoint_left]
      intro x hxL hxK
      have hcop := hw_cop x hxK
      have h1 : ∑ i, w i * x i ≤ Real.sqrt (bil x x) := by
        calc ∑ i, w i * x i ≤ |∑ i, w i * x i| := le_abs_self _
          _ = Real.sqrt ((∑ i, w i * x i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (bil x x) := Real.sqrt_le_sqrt hcop
      exact not_lt_of_ge h1 hxL
    obtain ⟨f, s, hL_lt, hK_ge⟩ := geometric_hahn_banach_open hL_conv hL_open hK_conv hdisj
    have hs_le0 : s ≤ 0 := by
      have h0 : (0 : Fin n → ℝ) ∈ K := fun _ => le_rfl
      simpa using hK_ge 0 h0
    let c : Fin n → ℝ := fun i => f (Pi.single i 1)
    have hf_eq : ∀ x : Fin n → ℝ, f x = ∑ i, c i * x i := fun x => by
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; dsimp [c]; ring
    have hc_nn : ∀ i, 0 ≤ c i := fun i => by
      by_contra hneg; push Not at hneg
      have hmem : ∀ t : ℝ, 0 ≤ t → t • Pi.single i (1 : ℝ) ∈ K := fun t ht j => by
        by_cases hij : j = i
        · subst hij; simp [ht]
        · simp [hij]
      have ht_pos : 0 ≤ (-s + 1) / (-c i) := div_nonneg (by linarith) (by linarith)
      have hge := hK_ge _ (hmem _ ht_pos)
      rw [map_smul] at hge
      have hval : (-s + 1) / (-c i) * c i = -(-s + 1) := by
        have hne : c i ≠ 0 := hneg.ne
        field_simp [hne]
      change s ≤ (-s + 1) / (-c i) * c i at hge
      linarith
    have hL_le0 : ∀ x ∈ L, ∑ i, c i * x i ≤ 0 := fun x hx => by
      have hlt := hL_lt x hx; rw [hf_eq] at hlt; linarith
    let Pmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of Pε
    have hlin_inj : Function.Injective (Matrix.mulVecLin Pmat) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h0 : bil x x = 0 := by
        dsimp [bil]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := congrFun hx i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Pmat, Matrix.of_apply] at hi
        have : ∑ j, x i * Pε i j * x j = x i * ∑ j, Pε i j * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hi, mul_zero]
      have hpd := hP_pd x
      have hsq0 : ∑ i, (x i) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      ext i
      have hi : (x i) ^ 2 ≤ 0 := hsq0 ▸ Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg (x i)))
    have hlin_surj : Function.Surjective (Matrix.mulVecLin Pmat) :=
      LinearMap.surjective_of_injective hlin_inj
    obtain ⟨a, ha⟩ := hlin_surj w
    obtain ⟨b, hb⟩ := hlin_surj c
    have ha_dot : ∀ x, bil a x = ∑ i, w i * x i := fun x => by
      have h1 : ∀ i, ∑ j, Pε i j * a j = w i := fun i => by
        have := congrFun ha i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pmat, Matrix.of_apply] using this
      rw [hbil_sym]; dsimp [bil]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j, x i * Pε i j * a j = x i * ∑ j, Pε i j * a j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, h1 i]; ring
    have hb_dot : ∀ x, bil b x = ∑ i, c i * x i := fun x => by
      have h1 : ∀ i, ∑ j, Pε i j * b j = c i := fun i => by
        have := congrFun hb i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pmat, Matrix.of_apply] using this
      rw [hbil_sym]; dsimp [bil]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j, x i * Pε i j * b j = x i * ∑ j, Pε i j * b j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, h1 i]; ring
    have ha_gt1 : 1 < bil a a := by
      obtain ⟨x₀, hx₀⟩ := hLne
      change Real.sqrt (bil x₀ x₀) < ∑ i, w i * x₀ i at hx₀
      rw [← ha_dot x₀] at hx₀
      have hcs := hbil_cs a x₀
      have hnn : 0 ≤ Real.sqrt (bil x₀ x₀) := Real.sqrt_nonneg _
      have hsq : bil x₀ x₀ < bil a a * bil x₀ x₀ := by
        have h1 : (Real.sqrt (bil x₀ x₀)) ^ 2 < (bil a x₀) ^ 2 := by nlinarith
        rw [Real.sq_sqrt (hbil_nn x₀)] at h1
        linarith
      have hx₀_pos : 0 < bil x₀ x₀ := by
        by_contra hle; push Not at hle
        have h0 : bil x₀ x₀ = 0 := le_antisymm hle (hbil_nn x₀)
        rw [h0, mul_zero] at hsq; linarith
      nlinarith
    have ha_pos : 0 < bil a a := by linarith
    have ha_in_L : a ∈ L := by
      change Real.sqrt (bil a a) < ∑ i, w i * a i
      rw [← ha_dot a]
      have hsq : (Real.sqrt (bil a a)) ^ 2 < (bil a a) ^ 2 := by
        rw [Real.sq_sqrt ha_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (bil a a)]
    set μ_vec : Fin n → ℝ := b - (bil b a / bil a a) • a
    have hμ_orth : bil a μ_vec = 0 := by
      have : μ_vec = b + (-(bil b a / bil a a)) • a := by ext i; simp [μ_vec, sub_eq_add_neg]
      rw [this, hbil_add_r, hbil_smul_r, hbil_sym a b]
      field_simp [ha_pos.ne']; ring
    have hμ_bound : ∀ α : ℝ, α ^ 2 * bil μ_vec μ_vec < bil a a * (bil a a - 1) →
        bil b a + α * bil μ_vec μ_vec ≤ 0 := by
      intro α hα
      have hx_in_L : a + α • μ_vec ∈ L := by
        change Real.sqrt (bil (a + α • μ_vec) (a + α • μ_vec)) < ∑ i, w i * (a + α • μ_vec) i
        rw [← ha_dot]
        have hdot : bil a (a + α • μ_vec) = bil a a := by
          rw [hbil_add_r, hbil_smul_r, hμ_orth]; ring
        have hnorm : bil (a + α • μ_vec) (a + α • μ_vec) = bil a a + α ^ 2 * bil μ_vec μ_vec := by
          rw [hbil_add_l, hbil_add_r, hbil_add_r, hbil_smul_l, hbil_smul_r, hbil_smul_l, hbil_smul_r,
            hbil_sym μ_vec a, hμ_orth]
          ring
        rw [hdot, hnorm]
        have hsq : bil a a + α ^ 2 * bil μ_vec μ_vec < (bil a a) ^ 2 := by nlinarith
        have hnn := hbil_nn (a + α • μ_vec)
        rw [hnorm] at hnn
        calc Real.sqrt (bil a a + α ^ 2 * bil μ_vec μ_vec)
            < Real.sqrt ((bil a a) ^ 2) := Real.sqrt_lt_sqrt hnn hsq
          _ = bil a a := Real.sqrt_sq ha_pos.le
      have hle := hL_le0 (a + α • μ_vec) hx_in_L
      rw [← hb_dot] at hle
      have hcalc : bil b (a + α • μ_vec) = bil b a + α * bil μ_vec μ_vec := by
        have hb_μ : bil b μ_vec = bil μ_vec μ_vec := by
          have : b = μ_vec + (bil b a / bil a a) • a := by ext i; simp [μ_vec]
          conv_lhs => rw [this]
          rw [hbil_add_l, hbil_smul_l, hμ_orth]; ring
        rw [hbil_add_r, hbil_smul_r, hb_μ]
      linarith
    have hba_neg : bil b a < 0 := by
      have hle0 : bil b a ≤ 0 := by
        have := hL_le0 a ha_in_L; rwa [← hb_dot] at this
      by_contra hge0; push Not at hge0
      have hba0 : bil b a = 0 := le_antisymm hle0 hge0
      have hμ0 : bil μ_vec μ_vec = 0 := by
        by_contra hne
        have hpos : 0 < bil μ_vec μ_vec := lt_of_le_of_ne (hbil_nn μ_vec) (Ne.symm hne)
        set α₀ : ℝ := Real.sqrt (bil a a * (bil a a - 1) / (2 * bil μ_vec μ_vec))
        have hα₀_pos : 0 < α₀ := Real.sqrt_pos.mpr (div_pos (by nlinarith) (by linarith))
        have hα₀_sq : α₀ ^ 2 = bil a a * (bil a a - 1) / (2 * bil μ_vec μ_vec) :=
          Real.sq_sqrt (div_nonneg (by nlinarith) (by linarith))
        have hcond : α₀ ^ 2 * bil μ_vec μ_vec < bil a a * (bil a a - 1) := by
          rw [hα₀_sq]; field_simp [hpos.ne']; nlinarith
        have h := hμ_bound α₀ hcond
        rw [hba0, zero_add] at h
        nlinarith
      obtain ⟨x₀, hx₀⟩ := hLne
      have hlt0 : bil b x₀ < 0 := by
        have := hL_lt x₀ hx₀; rw [hf_eq, ← hb_dot] at this; linarith
      have hb_eq_μ : b = μ_vec := by ext i; simp [μ_vec, hba0]
      have hbb0 : bil b b = 0 := hb_eq_μ ▸ hμ0
      have hcs := hbil_cs b x₀
      rw [hbb0, zero_mul] at hcs
      nlinarith
    have hμ_sq_le : bil a a * (bil a a - 1) * bil μ_vec μ_vec ≤ (bil b a) ^ 2 := by
      by_cases hμ0 : bil μ_vec μ_vec = 0
      · rw [hμ0, mul_zero]; exact sq_nonneg _
      · have hμ_pos : 0 < bil μ_vec μ_vec := lt_of_le_of_ne (hbil_nn μ_vec) (Ne.symm hμ0)
        by_contra hgt; push Not at hgt
        set R0 : ℝ := Real.sqrt (bil a a * (bil a a - 1) / bil μ_vec μ_vec)
        have hR0_sq : R0 ^ 2 = bil a a * (bil a a - 1) / bil μ_vec μ_vec :=
          Real.sq_sqrt (div_nonneg (by nlinarith) hμ_pos.le)
        have hR0_pos : 0 < R0 := Real.sqrt_pos.mpr (div_pos (by nlinarith) hμ_pos)
        have hba_lt : -bil b a < R0 * bil μ_vec μ_vec := by
          have hsq : (-bil b a) ^ 2 < (R0 * bil μ_vec μ_vec) ^ 2 := by
            have : (R0 * bil μ_vec μ_vec) ^ 2 = R0 ^ 2 * (bil μ_vec μ_vec) ^ 2 := by ring
            rw [this, hR0_sq]; field_simp [hμ_pos.ne']; nlinarith
          have hpos_r : 0 < R0 * bil μ_vec μ_vec := mul_pos hR0_pos hμ_pos
          nlinarith
        set α : ℝ := (-bil b a / bil μ_vec μ_vec + R0) / 2
        have hα_pos : 0 < α := by
          have : 0 < -bil b a / bil μ_vec μ_vec := div_pos (by linarith) hμ_pos
          dsimp [α]; linarith
        have hα_lt : α < R0 := by
          have : -bil b a / bil μ_vec μ_vec < R0 := (div_lt_iff₀ hμ_pos).mpr hba_lt
          dsimp [α]; linarith
        have hα_gt : -bil b a / bil μ_vec μ_vec < α := by
          have : -bil b a / bil μ_vec μ_vec < R0 := (div_lt_iff₀ hμ_pos).mpr hba_lt
          dsimp [α]; linarith
        have hcond : α ^ 2 * bil μ_vec μ_vec < bil a a * (bil a a - 1) := by
          have h1 : α ^ 2 < R0 ^ 2 := by nlinarith
          have h2 : R0 ^ 2 * bil μ_vec μ_vec = bil a a * (bil a a - 1) := by
            rw [hR0_sq]; field_simp [hμ_pos.ne']
          nlinarith
        have hbd := hμ_bound α hcond
        have hpos_lhs : 0 < bil b a + α * bil μ_vec μ_vec := by
          have := (div_lt_iff₀ hμ_pos).mp hα_gt; linarith
        linarith
    set t : ℝ := (bil a a - 1) / (-bil b a)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    refine ⟨t • c, fun i => mul_nonneg ht_pos.le (hc_nn i), fun x => ?_⟩
    have hnorm_le1 : bil (a + t • b) (a + t • b) ≤ 1 := by
      have hdecomp : a + t • b = (1 / bil a a) • a + t • μ_vec := by
        ext i
        change a i + t * b i = (1 / bil a a) * a i + t * (b i - (bil b a / bil a a) * a i)
        dsimp only [t]
        have hba_ne : bil b a ≠ 0 := hba_neg.ne
        field_simp [ha_pos.ne', hba_ne]; ring
      rw [hdecomp]
      have hexp : bil ((1 / bil a a) • a + t • μ_vec) ((1 / bil a a) • a + t • μ_vec) =
          (1 / bil a a) ^ 2 * bil a a + t ^ 2 * bil μ_vec μ_vec := by
        rw [hbil_add_l, hbil_add_r, hbil_add_r, hbil_smul_l, hbil_smul_r, hbil_smul_l, hbil_smul_r,
          hbil_smul_l, hbil_smul_r, hbil_smul_l, hbil_smul_r, hbil_sym μ_vec a, hμ_orth]
        ring
      rw [hexp]
      dsimp only [t]
      have hba_sq_pos : 0 < (-bil b a) ^ 2 := sq_pos_of_pos (by linarith)
      have h1 : (1 / bil a a) ^ 2 * bil a a = 1 / bil a a := by field_simp [ha_pos.ne']
      have h2 : ((bil a a - 1) / (-bil b a)) ^ 2 * bil μ_vec μ_vec ≤ (bil a a - 1) / bil a a := by
        rw [div_pow, mul_comm, ← mul_div_assoc, div_le_div_iff₀ hba_sq_pos ha_pos]
        nlinarith [hμ_sq_le]
      have h3 : 1 / bil a a + (bil a a - 1) / bil a a = 1 := by field_simp [ha_pos.ne']; ring
      linarith
    have hdot_eq : ∑ i, (w i + (t • c) i) * x i = bil (a + t • b) x := by
      rw [hbil_add_l, hbil_smul_l, ha_dot x, hb_dot x]
      simp_rw [Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot_eq]
    have hcs := hbil_cs (a + t • b) x
    have hnn := hbil_nn x
    nlinarith

/-- **Theorem B4 (One-Negative-Eigenvalue Copositive ⇒ Nonnegative-Gram / `SPN`, ALL `n, d`):**
    For every symmetric PSD `P ⪰ 0` and vector `v` such that `M = P - v vᵀ` is copositive
    (`∀ x ≥ 0, (vᵀ x)² ≤ xᵀ P x`), `M` is nonnegative on every nonnegative-Gram vector family
    `f : Fin n → Fin d → ℝ` (`⟨M, G_f⟩ ≥ 0`, equivalently `M ∈ SPN`). -/
theorem oneNegEig_copos_gram_nonneg {n d : ℕ}
    (P : Fin n → Fin n → ℝ) (hP_sym : ∀ i j, P i j = P j i)
    (hP_psd : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * P i j * x j)
    (v : Fin n → ℝ)
    (hcop : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∑ i, v i * x i) ^ 2 ≤ ∑ i, ∑ j, x i * P i j * x j)
    (f : Fin n → Fin d → ℝ)
    (hgram : ∀ i j : Fin n, 0 ≤ ∑ k : Fin d, f i k * f j k) :
    (∑ k : Fin d, (∑ i : Fin n, v i * f i k) ^ 2) ≤
      ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n, f i k * P i j * f j k := by
  suffices hpert : ∀ ε : ℝ, 0 < ε →
      (∑ k : Fin d, (∑ i : Fin n, v i * f i k) ^ 2) ≤
        (∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n, f i k * P i j * f j k) +
          ε * ∑ k : Fin d, ∑ i : Fin n, (f i k) ^ 2 by
    by_contra hlt
    push Not at hlt
    set trG : ℝ := ∑ k : Fin d, ∑ i : Fin n, (f i k) ^ 2
    have htrG_nn : 0 ≤ trG := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    set δ : ℝ := (∑ k, (∑ i, v i * f i k) ^ 2) - ∑ k, ∑ i, ∑ j, f i k * P i j * f j k
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have h := hpert (δ / (2 * (trG + 1))) (div_pos hδ_pos (by linarith))
    have hmul : δ / (2 * (trG + 1)) * trG < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (trG + 1))]
      nlinarith
    linarith
  intro ε hε
  let Pε : Fin n → Fin n → ℝ := fun i j => P i j + if i = j then ε else 0
  have hPε_sym : ∀ i j, Pε i j = Pε j i := fun i j => by
    dsimp [Pε]; rw [hP_sym i j]; by_cases h : i = j <;> simp [h, eq_comm]
  have hPε_quad : ∀ x : Fin n → ℝ,
      ∑ i, ∑ j, x i * Pε i j * x j = (∑ i, ∑ j, x i * P i j * x j) + ε * ∑ i, (x i) ^ 2 := fun x => by
    have hterm : ∀ i j, x i * Pε i j * x j =
        x i * P i j * x j + ε * (if i = j then (x i) ^ 2 else 0) := fun i j => by
      dsimp [Pε]
      by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hPε_pd : ∀ x : Fin n → ℝ, (∑ i, (x i) ^ 2) * ε ≤ ∑ i, ∑ j, x i * Pε i j * x j := fun x => by
    rw [hPε_quad]; linarith [hP_psd x]
  have hcop_ε : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i, v i * x i) ^ 2 ≤ ∑ i, ∑ j, x i * Pε i j * x j := fun x hx => by
    rw [hPε_quad]
    have hnn : 0 ≤ ε * ∑ i, (x i) ^ 2 := mul_nonneg hε.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith [hcop x hx]
  have hcop_neg_ε : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i, (-v i) * x i) ^ 2 ≤ ∑ i, ∑ j, x i * Pε i j * x j := fun x hx => by
    have hneg : (∑ i, (-v i) * x i) ^ 2 = (∑ i, v i * x i) ^ 2 := by
      have : ∑ i, (-v i) * x i = -(∑ i, v i * x i) := by simp_rw [neg_mul, Finset.sum_neg_distrib]
      rw [this, neg_sq]
    rw [hneg]; exact hcop_ε x hx
  obtain ⟨y₁, hy₁_nn, hy₁_bd⟩ := exists_nonneg_dual_of_pd_copos Pε hPε_sym hε hPε_pd v hcop_ε
  obtain ⟨y₂, hy₂_nn, hy₂_bd⟩ := exists_nonneg_dual_of_pd_copos Pε hPε_sym hε hPε_pd (fun i => -v i) hcop_neg_ε
  let Q : Fin d → Fin d → ℝ := fun k l => ∑ i, ∑ j, f i k * Pε i j * f j l
  let vv : Fin d → ℝ := fun k => ∑ i, v i * f i k
  let aa : Fin d → ℝ := fun k => ∑ i, y₁ i * f i k
  let bb : Fin d → ℝ := fun k => ∑ i, y₂ i * f i k
  have hQ_quad : ∀ x : Fin d → ℝ,
      ∑ k, ∑ l, x k * Q k l * x l =
        ∑ i, ∑ j, (∑ k, x k * f i k) * Pε i j * (∑ l, x l * f j l) := fun x => by
    have h1 : ∀ i j, (∑ k, x k * f i k) * Pε i j * (∑ l, x l * f j l) =
        ∑ k, ∑ l, x k * (f i k * Pε i j * f j l) * x l := fun i j => by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    have h2 : ∑ i, ∑ j, ∑ k, ∑ l, x k * (f i k * Pε i j * f j l) * x l =
        ∑ k, ∑ l, ∑ i, ∑ j, x k * (f i k * Pε i j * f j l) * x l := by
      calc ∑ i, ∑ j, ∑ k, ∑ l, x k * (f i k * Pε i j * f j l) * x l
          = ∑ i, ∑ k, ∑ j, ∑ l, x k * (f i k * Pε i j * f j l) * x l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ∑ l, x k * (f i k * Pε i j * f j l) * x l := Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ l, ∑ j, x k * (f i k * Pε i j * f j l) * x l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ l, ∑ i, ∑ j, x k * (f i k * Pε i j * f j l) * x l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    dsimp only [Q]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hQ_psd : ∀ x : Fin d → ℝ, 0 ≤ ∑ k, ∑ l, x k * Q k l * x l := fun x => by
    rw [hQ_quad]
    exact le_trans (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hε.le) (hPε_pd _)
  have hdot_lift : ∀ (u : Fin n → ℝ) (x : Fin d → ℝ),
      ∑ k, (∑ i, u i * f i k) * x k = ∑ i, u i * (∑ k, x k * f i k) := fun u x => by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have h1Q : ∀ x : Fin d → ℝ, (∑ k, (vv k + aa k) * x k) ^ 2 ≤ ∑ k, ∑ l, x k * Q k l * x l := fun x => by
    rw [hQ_quad]
    have heq : ∑ k, (vv k + aa k) * x k = ∑ i, (v i + y₁ i) * (∑ k, x k * f i k) := by
      have h1 : ∀ k, vv k + aa k = ∑ i, (v i + y₁ i) * f i k := fun k => by
        dsimp [vv, aa]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1]; exact hdot_lift (fun i => v i + y₁ i) x
    rw [heq]; exact hy₁_bd _
  have h2Q : ∀ x : Fin d → ℝ, (∑ k, (-vv k + bb k) * x k) ^ 2 ≤ ∑ k, ∑ l, x k * Q k l * x l := fun x => by
    rw [hQ_quad]
    have heq : ∑ k, (-vv k + bb k) * x k = ∑ i, (-v i + y₂ i) * (∑ k, x k * f i k) := by
      have h1 : ∀ k, -vv k + bb k = ∑ i, (-v i + y₂ i) * f i k := fun k => by
        dsimp [vv, bb]; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1]; exact hdot_lift (fun i => -v i + y₂ i) x
    rw [heq]; exact hy₂_bd _
  have hab : 0 ≤ ∑ k, aa k * bb k := by
    have heq : ∑ k, aa k * bb k = ∑ i, ∑ j, y₁ i * y₂ j * ∑ k, f i k * f j k := by
      have h1 : ∀ k, aa k * bb k = ∑ i, ∑ j, y₁ i * y₂ j * (f i k * f j k) := fun k => by
        dsimp only [aa, bb]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    rw [heq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hy₁_nn i) (hy₂_nn j)) (hgram i j)
  have hmain := two_cone_dnn_key_ineq Q hQ_psd vv aa bb hab h1Q h2Q
  have htr_eq : ∑ k, Q k k =
      (∑ k, ∑ i, ∑ j, f i k * P i j * f j k) + ε * ∑ k, ∑ i, (f i k) ^ 2 := by
    have h1 : ∀ k, Q k k = (∑ i, ∑ j, f i k * P i j * f j k) + ε * ∑ i, (f i k) ^ 2 :=
      fun k => hPε_quad (fun i => f i k)
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Universal Skew-Symmetric `SPN` Theorem (ALL `n ≥ 2`, ALL Real Skew-Symmetric `S`):**
    For every real skew-symmetric `S` (`S i j = -S j i`) and every nonnegative-Gram family `f`,
    `Sᵀ(I - J/(n-1))S` is nonnegative on `G_f` (equivalently `Sᵀ(I - J/(n-1))S ∈ SPN`). -/
theorem skew_centered_gram_nonneg {n d : ℕ} (hn : 2 ≤ n)
    (S : Fin n → Fin n → ℝ) (hS_skew : ∀ i j, S i j = -S j i)
    (f : Fin n → Fin d → ℝ)
    (hgram : ∀ i j : Fin n, 0 ≤ ∑ k : Fin d, f i k * f j k) :
    (∑ k : Fin d, (∑ i : Fin n, ∑ j : Fin n, S i j * f j k) ^ 2 / ((n : ℝ) - 1)) ≤
      ∑ k : Fin d, ∑ i : Fin n, (∑ j : Fin n, S i j * f j k) ^ 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let P : Fin n → Fin n → ℝ := fun i j => ∑ m : Fin n, S m i * S m j
  let u : Fin n → ℝ := fun j => ∑ i : Fin n, S i j
  let v : Fin n → ℝ := fun j => u j / Real.sqrt ((n : ℝ) - 1)
  have hP_sym : ∀ i j, P i j = P j i := fun i j =>
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hP_quad : ∀ x : Fin n → ℝ,
      ∑ i, ∑ j, x i * P i j * x j = ∑ m : Fin n, (∑ j, S m j * x j) ^ 2 := fun x => by
    have h1 : ∀ m, (∑ j, S m j * x j) ^ 2 = ∑ i, ∑ j, x i * (S m i * S m j) * x j := fun m => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, ∑ j, x i * P i j * x j = ∑ i, ∑ j, ∑ m, x i * (S m i * S m j) * x j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [P]; rw [Finset.mul_sum, Finset.sum_mul]
    rw [h2]
    simp_rw [h1]
    calc ∑ i, ∑ j, ∑ m, x i * (S m i * S m j) * x j
        = ∑ i, ∑ m, ∑ j, x i * (S m i * S m j) * x j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m, ∑ i, ∑ j, x i * (S m i * S m j) * x j := Finset.sum_comm
  have hP_psd : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * P i j * x j := fun x => by
    rw [hP_quad]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcop : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i, v i * x i) ^ 2 ≤ ∑ i, ∑ j, x i * P i j * x j := by
    intro x hx
    rw [hP_quad]
    set s : Fin n → ℝ := fun m => ∑ j, S m j * x j
    have hdot : ∑ j, v j * x j = (∑ m, s m) / Real.sqrt ((n : ℝ) - 1) := by
      have h1 : ∑ j, u j * x j = ∑ m, s m := by
        dsimp only [u, s]; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      have h2 : ∑ j, v j * x j = (∑ j, u j * x j) / Real.sqrt ((n : ℝ) - 1) := by
        dsimp only [v]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [h2, h1]
    rw [hdot, div_pow, Real.sq_sqrt hn1_pos.le, div_le_iff₀ hn1_pos]
    have hxs0 : ∑ m, x m * s m = 0 := by
      have h1 : ∑ m, x m * s m = ∑ m, ∑ j, x m * S m j * x j :=
        Finset.sum_congr rfl fun m _ => by
          dsimp only [s]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ m, ∑ j, x m * S m j * x j = -(∑ m, ∑ j, x m * S m j * x j) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => by rw [hS_skew j m]; ring
      linarith
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hcard_erase : ∀ k₀ : Fin n, ((Finset.univ.erase k₀ : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := fun k₀ => by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      have hn1 : 1 ≤ n := by omega
      simpa using (Nat.cast_sub (R := ℝ) hn1)
    by_cases hsum_s : 0 ≤ ∑ m, s m
    · have hex : ∃ k₀ : Fin n, s k₀ ≤ 0 := by
        by_contra hall; push Not at hall
        by_cases hx0 : ∀ m, x m = 0
        · have hs0 : ∀ m, s m = 0 := fun m => Finset.sum_eq_zero fun j _ => by rw [hx0 j, mul_zero]
          have := hall ⟨0, by omega⟩; linarith [hs0 ⟨0, by omega⟩]
        · push Not at hx0
          obtain ⟨k₁, hk₁⟩ := hx0
          have hk₁_pos : 0 < x k₁ := lt_of_le_of_ne (hx k₁) (Ne.symm hk₁)
          have hpos : 0 < ∑ m, x m * s m :=
            Finset.sum_pos' (fun m _ => mul_nonneg (hx m) (hall m).le)
              ⟨k₁, Finset.mem_univ _, mul_pos hk₁_pos (hall k₁)⟩
          linarith
      obtain ⟨k₀, hk₀⟩ := hex
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k₀) (fun _ => (1 : ℝ)) s
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase k₀] at hcs
      have hsum_split := Finset.add_sum_erase Finset.univ s (Finset.mem_univ k₀)
      have hsq_split := Finset.add_sum_erase Finset.univ (fun m => (s m) ^ 2) (Finset.mem_univ k₀)
      have h1 : ∑ m, s m ≤ ∑ m ∈ Finset.univ.erase k₀, s m := by linarith
      have h2 : (∑ m, s m) ^ 2 ≤ (∑ m ∈ Finset.univ.erase k₀, s m) ^ 2 := by nlinarith
      have h3 : ∑ m ∈ Finset.univ.erase k₀, (s m) ^ 2 ≤ ∑ m, (s m) ^ 2 := by linarith [sq_nonneg (s k₀)]
      nlinarith
    · push Not at hsum_s
      have hex : ∃ k₀ : Fin n, 0 ≤ s k₀ := by
        by_contra hall; push Not at hall
        by_cases hx0 : ∀ m, x m = 0
        · have hs0 : ∀ m, s m = 0 := fun m => Finset.sum_eq_zero fun j _ => by rw [hx0 j, mul_zero]
          have := hall ⟨0, by omega⟩; linarith [hs0 ⟨0, by omega⟩]
        · push Not at hx0
          obtain ⟨k₁, hk₁⟩ := hx0
          have hk₁_pos : 0 < x k₁ := lt_of_le_of_ne (hx k₁) (Ne.symm hk₁)
          have hneg : ∑ m, x m * s m < 0 := by
            have hpos : 0 < ∑ m, x m * (-s m) :=
              Finset.sum_pos' (fun m _ => mul_nonneg (hx m) (by linarith [hall m]))
                ⟨k₁, Finset.mem_univ _, mul_pos hk₁_pos (by linarith [hall k₁])⟩
            have : ∑ m, x m * (-s m) = -(∑ m, x m * s m) := by simp_rw [mul_neg, Finset.sum_neg_distrib]
            linarith
          linarith
      obtain ⟨k₀, hk₀⟩ := hex
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k₀) (fun _ => (1 : ℝ)) s
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase k₀] at hcs
      have hsum_split := Finset.add_sum_erase Finset.univ s (Finset.mem_univ k₀)
      have hsq_split := Finset.add_sum_erase Finset.univ (fun m => (s m) ^ 2) (Finset.mem_univ k₀)
      have h1 : ∑ m ∈ Finset.univ.erase k₀, s m ≤ ∑ m, s m := by linarith
      have h2 : (∑ m, s m) ^ 2 ≤ (∑ m ∈ Finset.univ.erase k₀, s m) ^ 2 := by nlinarith
      have h3 : ∑ m ∈ Finset.univ.erase k₀, (s m) ^ 2 ≤ ∑ m, (s m) ^ 2 := by linarith [sq_nonneg (s k₀)]
      nlinarith
  have hmain := oneNegEig_copos_gram_nonneg P hP_sym hP_psd v hcop f hgram
  have hlhs : ∑ k : Fin d, (∑ j : Fin n, v j * f j k) ^ 2 =
      ∑ k : Fin d, (∑ i : Fin n, ∑ j : Fin n, S i j * f j k) ^ 2 / ((n : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdot : ∑ j, v j * f j k = (∑ i, ∑ j, S i j * f j k) / Real.sqrt ((n : ℝ) - 1) := by
      have h1 : ∑ j, u j * f j k = ∑ i, ∑ j, S i j * f j k := by
        dsimp only [u]; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      have h2 : ∑ j, v j * f j k = (∑ j, u j * f j k) / Real.sqrt ((n : ℝ) - 1) := by
        dsimp only [v]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [h2, h1]
    rw [hdot, div_pow, Real.sq_sqrt hn1_pos.le]
  have hrhs : ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n, f i k * P i j * f j k =
      ∑ k : Fin d, ∑ m : Fin n, (∑ j : Fin n, S m j * f j k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => hP_quad (fun i => f i k)
  linarith

/-- **Theorem B5 (Unconditional All-Shift `M̃_{Φ_2}(T) ∈ SPN` for EVERY Finite Tournament `T`):**
    For every tournament `T` on `Fin n` (`n ≥ 2`), every nonnegative-Gram vector family
    `f : Fin n → Fin d → ℝ` (`∀ i j, 0 ≤ ⟨f i, f j⟩`), and every shift vector `t : Fin d → ℝ`,
    `0 ≤ vectorNormUsqShift 2 T f t`. -/
theorem vectorNormUsqShift_q2_tournament {n d : ℕ} (hn : 2 ≤ n)
    (T : Fin n → Fin n → Prop) [DecidableRel T]
    (hirrefl : ∀ u, ¬ T u u) (hasym : ∀ u v, T u v → ¬ T v u)
    (htotal : ∀ u v, u ≠ v → T u v ∨ T v u)
    (f : Fin n → Fin d → ℝ)
    (hgram : ∀ i j : Fin n, 0 ≤ ∑ k : Fin d, f i k * f j k)
    (t : Fin d → ℝ) :
    0 ≤ vectorNormUsqShift 2 T f t := by
  unfold vectorNormUsqShift normUsqShift outN
  simp only [Nat.cast_ofNat]
  let S : Fin n → Fin n → ℝ := fun i j => (if T i j then 1 else 0) - (if T j i then 1 else 0)
  have hS_skew : ∀ i j, S i j = -S j i := fun i j => by dsimp [S]; ring
  have h2A : ∀ (k : Fin d) (u : Fin n),
      2 * (∑ v ∈ Finset.univ.filter (fun v => T u v), f v k) =
        (∑ v : Fin n, f v k) - f u k + ∑ v : Fin n, S u v * f v k := by
    intro k u
    have hsum_t : ∑ v ∈ Finset.univ.filter (fun v => T u v), f v k =
        ∑ v : Fin n, (if T u v then (1 : ℝ) else 0) * f v k := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hsum_t, Finset.mul_sum]
    have hself : f u k = ∑ v : Fin n, (if u = v then (1 : ℝ) else 0) * f v k := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu.symm]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hself]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [S]
    by_cases huv : u = v
    · subst huv; simp [hirrefl u]
    · rcases htotal u v huv with h1 | h2
      · simp [huv, h1, hasym u v h1]; ring
      · simp [huv, h2, hasym v u h2]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hident : ∀ k : Fin d,
      ((∑ u : Fin n, (t k - 2 * ∑ v ∈ Finset.univ.filter (fun v => T u v), f v k) ^ 2) -
        (t k) ^ 2 + (∑ u : Fin n, f u k) ^ 2 - ∑ u : Fin n, (f u k) ^ 2) =
      ((∑ u : Fin n, (∑ v : Fin n, S u v * f v k) ^ 2) -
        (∑ u : Fin n, ∑ v : Fin n, S u v * f v k) ^ 2 / ((n : ℝ) - 1)) +
      ((n : ℝ) - 1) * ((t k - ∑ v : Fin n, f v k) -
        (∑ u : Fin n, ∑ v : Fin n, S u v * f v k) / ((n : ℝ) - 1)) ^ 2 := by
    intro k
    set W : ℝ := ∑ v : Fin n, f v k
    set c : ℝ := t k - W
    set s : Fin n → ℝ := fun u => ∑ v : Fin n, S u v * f v k
    have hfs : ∑ u : Fin n, f u k * s u = 0 := by
      have h1 : ∑ u, f u k * s u = ∑ u, ∑ v, f u k * S u v * f v k :=
        Finset.sum_congr rfl fun u _ => by
          dsimp only [s]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      have h2 : ∑ u, ∑ v, f u k * S u v * f v k = -(∑ u, ∑ v, f u k * S u v * f v k) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => by rw [hS_skew v u]; ring
      linarith
    have hterm : ∀ u : Fin n,
        (t k - 2 * ∑ v ∈ Finset.univ.filter (fun v => T u v), f v k) ^ 2 =
          (c - s u) ^ 2 + (2 * c) * f u k - 2 * (f u k * s u) + (f u k) ^ 2 := fun u => by
      rw [h2A k u]; dsimp only [W, c, s]; ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hfs]
    have hexp_cs : ∑ u : Fin n, (c - s u) ^ 2 =
        (n : ℝ) * c ^ 2 - 2 * c * (∑ u : Fin n, s u) + ∑ u : Fin n, (s u) ^ 2 := by
      have : ∀ u, (c - s u) ^ 2 = c ^ 2 - (2 * c) * s u + (s u) ^ 2 := fun u => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hexp_cs]
    have hW : ∑ u : Fin n, f u k = W := rfl
    have ht : t k = c + W := by dsimp [c]; ring
    rw [hW, ht]
    field_simp [hn1_pos.ne']; ring
  simp_rw [hident, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 := skew_centered_gram_nonneg hn S hS_skew f hgram
  have h2 : 0 ≤ ∑ k : Fin d, ((n : ℝ) - 1) * ((t k - ∑ v : Fin n, f v k) -
      (∑ u : Fin n, ∑ v : Fin n, S u v * f v k) / ((n : ℝ) - 1)) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg hn1_pos.le (sq_nonneg _)
  linarith

end OneNegSPN


end

end LeanCH.DirectCapstone
