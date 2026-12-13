import checkpoints.direct_capstone.DirectCH.CutStraddle
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Skew-Pencil Crossing Refutation (`n = 30`), `Skew.First` Sign & Pole Laws, Theorems M12–M13, and `StrictE` Backbone

Building directly on [CutStraddle](DirectCH/CutStraddle.lean) and [SeymourPack](DirectCH/SeymourPack.lean),
this module advances the `M_t = (I + 3 A - J) - t (A - Aᵀ)` (`0 ≤ t ≤ 1`) interpolation program in four parts:

1. **Exact `n = 30` (`s = 1`) Refutation of Unrestricted `¬ Skew.Crossing` (`exists_skewCrossing_s1_n30`):**
   Exhibits an explicit 30-vertex `IsQFree D 3`, `ShortReturnComplete D 3` digraph satisfying every
   clause of `Skew.Crossing` at `s = 1`: `M₁ u = 0`, `vᵀ M₁ = 0`, `u, v ∈ Δ₃₀`, `u ≠ v`,
   `min u = min v = 0`, strict `vᵀ A u = 1/2 > 0 = uᵀ A v`, and `IsUnit M₀` (proved purely algebraically
   via `(I - J)(I + J) = I` in `ZMod 3` since `30 ≡ 0 (mod 3)`, zero `native_decide`!).

2. **`Skew.First` Sign Obstruction & 2-Line Pencil Pole Floor (`W(r) ≥ 1 / (1 - r)`):**
   - `pencil_transpose_null_eq`: whenever `M_s u = 0`, `uᵀ M_r = -(3 - r - s) (K u)ᵀ` identically.
   - `skew_live_forces_neg_Ku` & `skew_live_forces_neg_vK`: any `Live D r` (`∃ x > 0, M_r x > 0`, `r < s`)
     forces `∃ w, (K u)_w < 0` and `∃ z, (vᵀ K)_z < 0`, immediately excluding nonnegatively-imbalanced
     crossings (such as every interior `s ∈ (0, 1)` crossing supported on `C_{3d+1}`).
   - `pencil_inv_seymour_ge` & `pencil_mass_pole_floor`: whenever `P_r ≥ 0` satisfies `P_r M_r = I`
     (`0 ≤ r < 1`), pairing with any `p⁻ ∈ 𝒮⁻(D)` (`seymourFisher_reverse`) gives
     `(1 - r) P_r K p⁻ ≥ p⁻`, `(1 - r) yᵀ K p⁻ ≥ 1`, and `W(r) ≥ 1 / (1 - r)` in 3 lines.
   - **Theorem M13 (`shiftInv_seymour_ge_two`, `shiftInv_sub_two_in_cone`, `twoEqualizer_seymour_gap_three`):**
     At `r = 0`, `w ≥ 2 p⁻ + P (I + 3 Aᵀ) p⁻`, `M₀ (w - 2 p⁻) ≥ 0` (inside `PoolDual`'s cone), and
     `3 ≤ ∑ (w_i - v_i) (p⁻_i + 3 p⁻(I_i))`.

3. **Theorem M12 (`seymour_mass_floor`, `shiftEqualizer_posImbalance_mass_ge_one`):**
   On every finite 3-free digraph with `w ≥ 0` and `τ > 0`, if `A_τ = {u : w(O_u) - w(E_u) < τ} ≠ univ`,
   then `τ ≤ ∑ u ∈ A_τ, w u`. On any shifted equalizer `w_i + 3 w(O_i) = W + 1`, the positive-imbalance
   set `{u : w(O_u) < w(I_u)}` carries weight at least `1`.

4. **`StrictE` (`STRICT-E SEYMOUR-CH(3)`) Complete Reduction Backbone:**
   `StrictE D := ∃ y ∈ Δ_V, (∀ i, y(I_i) ≤ y(E_i)) ∧ (∀ i, y_i + 3 y(I_i) ≤ 1)` kills `Live D t` across
   the entire pencil `t ∈ [0, 1]` simultaneously (`strictE_kills_live_pencil`), is closed under one-way
   cuts (`strictE_oneWayCut`), arbitrary modular substitution (`strictE_subst`), and arc deletion /
   completion to maximal 3-free (`strictE_of_arcSub`), and implies full literal `CH(3)` (`literal_CH3_of_strictE`).
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators Matrix
open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D]

/-! ### Pencil Matrix Definitions -/

/-- Skew turn matrix `K = A - Aᵀ` of a digraph `D`. -/
def turnMat (D : V → V → Prop) [DecidableRel D] : Matrix V V ℝ :=
  Matrix.of fun i j => (if D i j then (1 : ℝ) else 0) - (if D j i then 1 else 0)

/-- The `CH(3)`-to-Seymour matrix pencil `M_t = (I + 3 A - J) - t (A - Aᵀ)` for `t ∈ ℝ`. -/
def pencilMat (D : V → V → Prop) [DecidableRel D] (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) + (3 - t) * (if D i j then 1 else 0) +
      t * (if D j i then 1 else 0) - 1

lemma pencilMat_mulVec_apply (t : ℝ) (x : V → ℝ) (i : V) :
    (pencilMat D t *ᵥ x) i =
      x i + (3 - t) * outLoad D x i + t * inLoad D x i - ∑ j : V, x j := by
  simp only [pencilMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h1 : (∑ j : V, ((if i = j then (1 : ℝ) else 0) + (3 - t) * (if D i j then 1 else 0) +
      t * (if D j i then 1 else 0) - 1) * x j) =
      (∑ j : V, (if i = j then x j else 0)) +
      (3 - t) * (∑ j : V, if D i j then x j else 0) +
      t * (∑ j : V, if D j i then x j else 0) -
      ∑ j : V, x j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hdiag : (∑ j : V, if i = j then x j else 0) = x i := by simp
  have hout : (∑ j : V, if D i j then x j else 0) = outLoad D x i := by
    unfold outLoad outN; rw [sum_filter]
  have hin : (∑ j : V, if D j i then x j else 0) = inLoad D x i := by
    unfold inLoad inN; rw [sum_filter]
  rw [hdiag, hout, hin]

lemma vecMul_pencilMat_apply (t : ℝ) (y : V → ℝ) (j : V) :
    (y ᵥ* pencilMat D t) j =
      y j + t * outLoad D y j + (3 - t) * inLoad D y j - ∑ i : V, y i := by
  simp only [pencilMat, Matrix.vecMul, dotProduct, Matrix.of_apply]
  have h1 : (∑ i : V, y i * ((if i = j then (1 : ℝ) else 0) + (3 - t) * (if D i j then 1 else 0) +
      t * (if D j i then 1 else 0) - 1)) =
      (∑ i : V, (if i = j then y i else 0)) +
      t * (∑ i : V, if D j i then y i else 0) +
      (3 - t) * (∑ i : V, if D i j then y i else 0) -
      ∑ i : V, y i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hdiag : (∑ i : V, if i = j then y i else 0) = y j := by simp
  have hout : (∑ i : V, if D j i then y i else 0) = outLoad D y j := by
    unfold outLoad outN; rw [sum_filter]
  have hin : (∑ i : V, if D i j then y i else 0) = inLoad D y j := by
    unfold inLoad inN; rw [sum_filter]
  rw [hdiag, hout, hin]

omit [DecidableEq V] in
lemma turnMat_mulVec_apply (x : V → ℝ) (i : V) :
    (turnMat D *ᵥ x) i = outLoad D x i - inLoad D x i := by
  simp only [turnMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h1 : (∑ j : V, ((if D i j then (1 : ℝ) else 0) - (if D j i then 1 else 0)) * x j) =
      (∑ j : V, if D i j then x j else 0) - ∑ j : V, if D j i then x j else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hout : (∑ j : V, if D i j then x j else 0) = outLoad D x i := by
    unfold outLoad outN; rw [sum_filter]
  have hin : (∑ j : V, if D j i then x j else 0) = inLoad D x i := by
    unfold inLoad inN; rw [sum_filter]
  rw [hout, hin]

omit [DecidableEq V] in
lemma vecMul_turnMat_apply (y : V → ℝ) (j : V) :
    (y ᵥ* turnMat D) j = inLoad D y j - outLoad D y j := by
  simp only [turnMat, Matrix.vecMul, dotProduct, Matrix.of_apply]
  have h1 : (∑ i : V, y i * ((if D i j then (1 : ℝ) else 0) - (if D j i then 1 else 0))) =
      (∑ i : V, if D i j then y i else 0) - ∑ i : V, if D j i then y i else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hout : (∑ i : V, if D j i then y i else 0) = outLoad D y j := by
    unfold outLoad outN; rw [sum_filter]
  have hin : (∑ i : V, if D i j then y i else 0) = inLoad D y j := by
    unfold inLoad inN; rw [sum_filter]
  rw [hout, hin]

private lemma vertex_partition_2free_sp (hf2 : IsQFree D 2) (w : V → ℝ) (v : V) :
    w v + inLoad D w v + outLoad D w v + nonEdgeLoad D w v = ∑ i : V, w i := by
  have hdisj1 : Disjoint ({v} : Finset V) (inN D v) := by
    simp only [disjoint_singleton_left, mem_inN]
    exact fun h => hf2 1 (by omega) (by omega) v ⟨v, h, rfl⟩
  have hdisj2 : Disjoint ({v} ∪ inN D v) (outN D v) := by
    rw [disjoint_left]
    intro u hu1 hu2
    rcases mem_union.mp hu1 with hv | hin
    · rw [mem_singleton.mp hv] at hu2
      exact hf2 1 (by omega) (by omega) v ⟨v, mem_outN.mp hu2, rfl⟩
    · exact hf2 2 (by omega) (by omega) v ⟨u, mem_outN.mp hu2, ⟨v, mem_inN.mp hin, rfl⟩⟩
  have hne_eq : nonEdgeLoad D w v =
      ∑ u ∈ univ \ (({v} ∪ inN D v) ∪ outN D v), w u := by
    unfold nonEdgeLoad
    rw [sdiff_eq_filter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    simp only [mem_union, mem_singleton, mem_inN, mem_outN, not_or]
    by_cases h1 : v = u <;> by_cases h2 : D u v <;> by_cases h3 : D v u <;>
      simp [h1, Ne.symm, h2, h3]
  rw [hne_eq]
  have htot := sum_sdiff (subset_univ (({v} ∪ inN D v) ∪ outN D v)) (f := w)
  rw [sum_union hdisj2, sum_union hdisj1, sum_singleton] at htot
  unfold inLoad outLoad
  linarith

/-! ### Part 1: Exact `n = 30` (`s = 1`) Refutation of Unrestricted `¬ Skew.Crossing` -/

/-- Row bitmasks of the 30-vertex completed 3-free digraph witnessing `Skew.Crossing` at `s = 1`
(`S_u = {0,1,2,3} ≅ C₄`, `S_v = {4,5,6,7} ≅ C₄`, 22 helper vertices patched to `ShortReturnComplete`). -/
def skew30Masks (i : Fin 30) : ℕ :=
  match i.1 with
  | 0 => 545542402  | 1 => 143032580  | 2 => 503480328  | 3 => 905990145
  | 4 => 572993580  | 5 => 604816716  | 6 => 420529027  | 7 => 448927763
  | 8 => 17072132   | 9 => 843059353  | 10 => 420794822 | 11 => 851964217
  | 12 => 2097154   | 13 => 539252067 | 14 => 1048578   | 15 => 301990408
  | 16 => 908916073 | 17 => 33652744  | 18 => 557060    | 19 => 1041289932
  | 20 => 448959126 | 21 => 671400294 | 22 => 581316915 | 23 => 426036
  | 24 => 446091932 | 25 => 536883201 | 26 => 838881473 | 27 => 302155784
  | 28 => 37752833  | 29 => 17666     | _ => 0

/-- Column (in-neighbor) bitmasks of `skew30Adj`. -/
def skew30RevMasks (i : Fin 30) : ℕ :=
  match i.1 with
  | 0 => 373369544  | 1 => 544240833  | 2 => 29099314   | 3 => 151751220
  | 4 => 30411392   | 5 => 14755856   | 6 => 69805088   | 7 => 85460544
  | 8 => 543239267  | 9 => 18382912   | 10 => 536944672 | 11 => 134217856
  | 12 => 391720601 | 13 => 37816336  | 14 => 623455337 | 15 => 163515750
  | 16 => 133136    | 17 => 164628630 | 18 => 31534387  | 19 => 327712
  | 20 => 17318976  | 21 => 4272144   | 22 => 269486720 | 23 => 22022275
  | 24 => 1344      | 25 => 492538524 | 26 => 589868    | 27 => 20448454
  | 28 => 219778764 | 29 => 107555385 | _ => 0

/-- Boolean adjacency of the 30-vertex witness. -/
def skew30AdjBool (i j : Fin 30) : Bool := (skew30Masks i).testBit j.1

/-- Prop adjacency of the 30-vertex witness. -/
def skew30Adj (i j : Fin 30) : Prop := skew30AdjBool i j = true

instance : DecidableRel skew30Adj := fun i j => inferInstanceAs (Decidable (skew30AdjBool i j = true))

private lemma skew30_revMask_eq :
    ∀ i j : Fin 30, (skew30RevMasks j).testBit i.1 = skew30AdjBool i j := by decide

private lemma skew30_masks_lt : ∀ i : Fin 30, skew30Masks i < 2 ^ 30 := by decide

private lemma skew30_no_loop_b : ∀ i : Fin 30, skew30AdjBool i i = false := by decide

private lemma skew30_no_digon_b : ∀ i : Fin 30, (skew30Masks i &&& skew30RevMasks i) = 0 := by decide

private lemma skew30_no_tri_b :
    ∀ i j : Fin 30, skew30AdjBool i j = true → (skew30Masks j &&& skew30RevMasks i) = 0 := by decide

private lemma skew30_src_b :
    ∀ i j : Fin 30, i = j ∨ skew30AdjBool i j = true ∨ skew30AdjBool j i = true ∨
      (skew30Masks i &&& skew30RevMasks j) ≠ 0 := by decide

/-- The 30-vertex witness is 3-free (`IsQFree skew30Adj 3`). -/
theorem skew30_isQFree3 : IsQFree skew30Adj 3 := by
  intro k hk1 hk3 v hw
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · obtain ⟨u, hvu, rfl⟩ := hw
    have h0 := skew30_no_loop_b u
    exact Bool.false_ne_true (h0.symm.trans hvu)
  · obtain ⟨u, hvu, w, huw, rfl⟩ := hw
    have h0 := congrArg (fun n => n.testBit u.1) (skew30_no_digon_b w)
    rw [Nat.testBit_and, Nat.zero_testBit, skew30_revMask_eq u w] at h0
    change (skew30AdjBool w u && skew30AdjBool u w) = false at h0
    rw [hvu, huw] at h0
    exact Bool.noConfusion h0
  · obtain ⟨u, hvu, x, hux, w, hxw, rfl⟩ := hw
    have h0 := congrArg (fun n => n.testBit x.1) (skew30_no_tri_b w u hvu)
    rw [Nat.testBit_and, Nat.zero_testBit, skew30_revMask_eq x w] at h0
    change (skew30AdjBool u x && skew30AdjBool x w) = false at h0
    rw [hux, hxw] at h0
    exact Bool.noConfusion h0

/-- The 30-vertex witness is completed (`ShortReturnComplete skew30Adj 3`). -/
theorem skew30_shortReturnComplete3 : ShortReturnComplete skew30Adj 3 := by
  intro i j
  rcases skew30_src_b i j with rfl | hij | hji | hne
  · exact Or.inr ⟨0, by omega, rfl⟩
  · exact Or.inr ⟨1, by omega, ⟨j, hij, rfl⟩⟩
  · exact Or.inl hji
  · refine Or.inr ⟨2, by omega, ?_⟩
    set m := skew30Masks i &&& skew30RevMasks j
    have hm_ne : m ≠ 0 := hne
    have hm_le : m ≤ skew30Masks i := Nat.and_le_left
    have hm_lt : m < 2 ^ 30 := lt_of_le_of_lt hm_le (skew30_masks_lt i)
    have hlog_lt : Nat.log2 m < 30 := by
      have h1 : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm_ne
      have h2 : 2 ^ Nat.log2 m < 2 ^ 30 := lt_of_le_of_lt h1 hm_lt
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
    let k : Fin 30 := ⟨Nat.log2 m, hlog_lt⟩
    have hbit : m.testBit k.1 = true := Nat.testBit_log2 hm_ne
    rw [Nat.testBit_and, Bool.and_eq_true, skew30_revMask_eq k j] at hbit
    exact ⟨k, hbit.1, ⟨j, hbit.2, rfl⟩⟩

/-- Universal algebraic invertibility mod 3: for ANY digraph on `Fin 30` (indeed any `3 ∣ n`),
`M₀ = I + 3 A - J ≡ I - J (mod 3)` has exact inverse `I + J` in `ZMod 3`, so `M₀` is invertible
over `ℝ` with zero determinant computation! -/
theorem pencilMat_zero_isUnit_of_card_mod_three {n : ℕ} (hdiv : 3 ∣ n)
    (R : Fin n → Fin n → Prop) [DecidableRel R] :
    IsUnit (pencilMat R 0) := by
  let Mz : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => (if i = j then 1 else 0) + 3 * (if R i j then 1 else 0) - 1
  have hcast : pencilMat R 0 = (Int.castRingHom ℝ).mapMatrix Mz := by
    ext i j
    simp [pencilMat, Mz]
  rw [hcast, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
  intro hdet0
  have hdetZ : Mz.det = 0 := Int.cast_eq_zero.mp hdet0
  let M3 : Matrix (Fin n) (Fin n) (ZMod 3) := (Int.castRingHom (ZMod 3)).mapMatrix Mz
  let B3 : Matrix (Fin n) (Fin n) (ZMod 3) :=
    Matrix.of fun i j => (if i = j then (1 : ZMod 3) else 0) + 1
  have hn3 : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr hdiv
  have hmul : M3 * B3 = 1 := by
    ext i j
    simp only [M3, B3, Mz, RingHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.one_apply, eq_intCast, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    have hM : ∀ k : Fin n,
        ((if i = k then (1 : ZMod 3) else 0) + (3 : ZMod 3) * (if R i k then 1 else 0) - 1) =
        (if i = k then (1 : ZMod 3) else 0) - 1 := by
      intro k
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul, add_zero]
    simp_rw [hM]
    have hsum : (∑ k : Fin n, ((if i = k then (1 : ZMod 3) else 0) - 1) *
        ((if k = j then (1 : ZMod 3) else 0) + 1)) =
        (∑ k : Fin n, if i = k then (if k = j then (1 : ZMod 3) else 0) else 0) +
        (∑ k : Fin n, if i = k then (1 : ZMod 3) else 0) -
        (∑ k : Fin n, if k = j then (1 : ZMod 3) else 0) -
        ∑ _k : Fin n, (1 : ZMod 3) := by
      rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hsum]
    simp only [sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hn3]
    by_cases hij : i = j <;> simp [hij]
  have hdet3_one : M3.det * B3.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hdet3_zero : M3.det = 0 := by
    change ((Int.castRingHom (ZMod 3)).mapMatrix Mz).det = 0
    rw [← RingHom.map_det, hdetZ, map_zero]
  rw [hdet3_zero, zero_mul] at hdet3_one
  exact zero_ne_one hdet3_one

/-- Right probability null vector `u` (`1/4` on `{0,1,2,3}`, `0` elsewhere). -/
def skew30U (i : Fin 30) : ℝ := if i.1 < 4 then (1 / 4 : ℝ) else 0

/-- Left probability null vector `v` (`1/4` on `{4,5,6,7}`, `0` elsewhere). -/
def skew30V (i : Fin 30) : ℝ := if 4 ≤ i.1 ∧ i.1 < 8 then (1 / 4 : ℝ) else 0

private lemma skew30_u_row_eq :
    ∀ i : Fin 30,
      ((if i.1 < 4 then 1 else 0) +
        2 * (univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool i j = true).card +
        (univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool j i = true).card) = 4 := by
  decide

private lemma skew30_v_col_eq :
    ∀ j : Fin 30,
      ((if 4 ≤ j.1 ∧ j.1 < 8 then 1 else 0) +
        (univ.filter fun i : Fin 30 => (4 ≤ i.1 ∧ i.1 < 8) ∧ skew30AdjBool j i = true).card +
        2 * (univ.filter fun i : Fin 30 => (4 ≤ i.1 ∧ i.1 < 8) ∧ skew30AdjBool i j = true).card) = 4 := by
  decide

private lemma skew30_vAu_count :
    (∑ i : Fin 30, if 4 ≤ i.1 ∧ i.1 < 8 then
      (univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool i j = true).card else 0) = 8 := by
  decide

private lemma skew30_uAv_count :
    (∑ i : Fin 30, if i.1 < 4 then
      (univ.filter fun j : Fin 30 => (4 ≤ j.1 ∧ j.1 < 8) ∧ skew30AdjBool i j = true).card else 0) = 0 := by
  decide

private lemma skew30_u_sum : ∑ i : Fin 30, skew30U i = 1 := by
  have hc : (univ.filter fun i : Fin 30 => i.1 < 4).card = 4 := by decide
  have h1 : (∑ i : Fin 30, skew30U i) =
      ((univ.filter fun i : Fin 30 => i.1 < 4).card : ℝ) * (1 / 4 : ℝ) := by
    unfold skew30U
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [h1, hc]; norm_num

private lemma skew30_v_sum : ∑ i : Fin 30, skew30V i = 1 := by
  have hc : (univ.filter fun i : Fin 30 => 4 ≤ i.1 ∧ i.1 < 8).card = 4 := by decide
  have h1 : (∑ i : Fin 30, skew30V i) =
      ((univ.filter fun i : Fin 30 => 4 ≤ i.1 ∧ i.1 < 8).card : ℝ) * (1 / 4 : ℝ) := by
    unfold skew30V
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [h1, hc]; norm_num

/-- **Exact `n = 30` (`s = 1`) Refutation of Unrestricted `¬ Skew.Crossing`:**
There exists a completed (`ShortReturnComplete`), 3-free digraph on 30 vertices with invertible
`M₀ = I + 3 A - J` and distinct boundary probability null vectors `u, v ∈ Δ₃₀` satisfying
`M₁ u = 0`, `vᵀ M₁ = 0`, and strict signed arc imbalance `vᵀ A u = 1/2 > 0 = uᵀ A v`. -/
theorem exists_skewCrossing_s1_n30 :
    IsQFree skew30Adj 3 ∧ ShortReturnComplete skew30Adj 3 ∧
    IsUnit (pencilMat skew30Adj 0) ∧
    (∀ i, 0 ≤ skew30U i) ∧ (∀ i, 0 ≤ skew30V i) ∧
    (∑ i, skew30U i) = 1 ∧ (∑ i, skew30V i) = 1 ∧
    pencilMat skew30Adj 1 *ᵥ skew30U = 0 ∧
    skew30V ᵥ* pencilMat skew30Adj 1 = 0 ∧
    skew30U ≠ skew30V ∧
    (∃ i, skew30U i = 0) ∧ (∃ j, skew30V j = 0) ∧
    (∑ i, skew30U i * outLoad skew30Adj skew30V i) <
      ∑ i, skew30V i * outLoad skew30Adj skew30U i := by
  refine ⟨skew30_isQFree3, skew30_shortReturnComplete3,
    pencilMat_zero_isUnit_of_card_mod_three ⟨10, rfl⟩ skew30Adj,
    fun i => by unfold skew30U; split_ifs <;> norm_num,
    fun i => by unfold skew30V; split_ifs <;> norm_num,
    skew30_u_sum, skew30_v_sum, ?_, ?_, ?_,
    ⟨⟨4, by omega⟩, by simp [skew30U]⟩, ⟨⟨0, by omega⟩, by simp [skew30V]⟩, ?_⟩
  · ext i
    rw [pencilMat_mulVec_apply, skew30_u_sum, Pi.zero_apply]
    have hout : outLoad skew30Adj skew30U i =
        ((univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool i j = true).card : ℝ) * (1 / 4) := by
      unfold outLoad outN skew30U
      rw [sum_filter]
      have hrew : (∑ j : Fin 30, if skew30Adj i j then (if j.1 < 4 then (1 / 4 : ℝ) else 0) else 0) =
          ∑ j ∈ univ.filter (fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool i j = true), (1 / 4 : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h1 : j.1 < 4 <;> by_cases h2 : skew30AdjBool i j = true <;>
          simp [skew30Adj, h1, h2]
      rw [hrew, sum_const, nsmul_eq_mul]
    have hin : inLoad skew30Adj skew30U i =
        ((univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool j i = true).card : ℝ) * (1 / 4) := by
      unfold inLoad inN skew30U
      rw [sum_filter]
      have hrew : (∑ j : Fin 30, if skew30Adj j i then (if j.1 < 4 then (1 / 4 : ℝ) else 0) else 0) =
          ∑ j ∈ univ.filter (fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool j i = true), (1 / 4 : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h1 : j.1 < 4 <;> by_cases h2 : skew30AdjBool j i = true <;>
          simp [skew30Adj, h1, h2]
      rw [hrew, sum_const, nsmul_eq_mul]
    have hnat : ((if i.1 < 4 then (1 : ℝ) else 0) +
        2 * ((univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool i j = true).card : ℝ) +
        ((univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool j i = true).card : ℝ)) = 4 := by
      exact_mod_cast skew30_u_row_eq i
    rw [hout, hin]
    unfold skew30U
    split_ifs at hnat ⊢ <;> linarith
  · ext j
    rw [vecMul_pencilMat_apply, skew30_v_sum, Pi.zero_apply]
    have hout : outLoad skew30Adj skew30V j =
        ((univ.filter fun i : Fin 30 => (4 ≤ i.1 ∧ i.1 < 8) ∧ skew30AdjBool j i = true).card : ℝ) * (1 / 4) := by
      unfold outLoad outN skew30V
      rw [sum_filter]
      have hrew : (∑ i : Fin 30, if skew30Adj j i then (if 4 ≤ i.1 ∧ i.1 < 8 then (1 / 4 : ℝ) else 0) else 0) =
          ∑ i ∈ univ.filter (fun i : Fin 30 => (4 ≤ i.1 ∧ i.1 < 8) ∧ skew30AdjBool j i = true), (1 / 4 : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases h1 : 4 ≤ i.1 ∧ i.1 < 8 <;> by_cases h2 : skew30AdjBool j i = true <;>
          simp [skew30Adj, h1, h2]
      rw [hrew, sum_const, nsmul_eq_mul]
    have hin : inLoad skew30Adj skew30V j =
        ((univ.filter fun i : Fin 30 => (4 ≤ i.1 ∧ i.1 < 8) ∧ skew30AdjBool i j = true).card : ℝ) * (1 / 4) := by
      unfold inLoad inN skew30V
      rw [sum_filter]
      have hrew : (∑ i : Fin 30, if skew30Adj i j then (if 4 ≤ i.1 ∧ i.1 < 8 then (1 / 4 : ℝ) else 0) else 0) =
          ∑ i ∈ univ.filter (fun i : Fin 30 => (4 ≤ i.1 ∧ i.1 < 8) ∧ skew30AdjBool i j = true), (1 / 4 : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases h1 : 4 ≤ i.1 ∧ i.1 < 8 <;> by_cases h2 : skew30AdjBool i j = true <;>
          simp [skew30Adj, h1, h2]
      rw [hrew, sum_const, nsmul_eq_mul]
    have hnat : ((if 4 ≤ j.1 ∧ j.1 < 8 then (1 : ℝ) else 0) +
        ((univ.filter fun i : Fin 30 => (4 ≤ i.1 ∧ i.1 < 8) ∧ skew30AdjBool j i = true).card : ℝ) +
        2 * ((univ.filter fun i : Fin 30 => (4 ≤ i.1 ∧ i.1 < 8) ∧ skew30AdjBool i j = true).card : ℝ)) = 4 := by
      exact_mod_cast skew30_v_col_eq j
    rw [hout, hin]
    unfold skew30V
    split_ifs at hnat ⊢ <;> linarith
  · intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp [skew30U, skew30V] at h0
  · have hL : (∑ i : Fin 30, skew30U i * outLoad skew30Adj skew30V i) = 0 := by
      have h1 : (∑ i : Fin 30, skew30U i * outLoad skew30Adj skew30V i) =
          ((∑ i : Fin 30, if i.1 < 4 then
            (univ.filter fun j : Fin 30 => (4 ≤ j.1 ∧ j.1 < 8) ∧ skew30AdjBool i j = true).card else 0 : ℕ) : ℝ) *
            (1 / 16 : ℝ) := by
        rw [Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        unfold skew30U outLoad outN skew30V
        rw [sum_filter]
        have hrew : (∑ j : Fin 30, if skew30Adj i j then (if 4 ≤ j.1 ∧ j.1 < 8 then (1 / 4 : ℝ) else 0) else 0) =
            ((univ.filter fun j : Fin 30 => (4 ≤ j.1 ∧ j.1 < 8) ∧ skew30AdjBool i j = true).card : ℝ) * (1 / 4) := by
          have h2 : (∑ j : Fin 30, if skew30Adj i j then (if 4 ≤ j.1 ∧ j.1 < 8 then (1 / 4 : ℝ) else 0) else 0) =
              ∑ j ∈ univ.filter (fun j : Fin 30 => (4 ≤ j.1 ∧ j.1 < 8) ∧ skew30AdjBool i j = true), (1 / 4 : ℝ) := by
            rw [sum_filter]
            refine sum_congr rfl fun j _ => ?_
            by_cases h1 : 4 ≤ j.1 ∧ j.1 < 8 <;> by_cases h2 : skew30AdjBool i j = true <;>
              simp [skew30Adj, h1, h2]
          rw [h2, sum_const, nsmul_eq_mul]
        rw [hrew]
        split_ifs
        · simp; ring
        · simp
      rw [h1, skew30_uAv_count]; norm_num
    have hR : (∑ i : Fin 30, skew30V i * outLoad skew30Adj skew30U i) = (1 / 2 : ℝ) := by
      have h1 : (∑ i : Fin 30, skew30V i * outLoad skew30Adj skew30U i) =
          ((∑ i : Fin 30, if 4 ≤ i.1 ∧ i.1 < 8 then
            (univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool i j = true).card else 0 : ℕ) : ℝ) *
            (1 / 16 : ℝ) := by
        rw [Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        unfold skew30V outLoad outN skew30U
        rw [sum_filter]
        have hrew : (∑ j : Fin 30, if skew30Adj i j then (if j.1 < 4 then (1 / 4 : ℝ) else 0) else 0) =
            ((univ.filter fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool i j = true).card : ℝ) * (1 / 4) := by
          have h2 : (∑ j : Fin 30, if skew30Adj i j then (if j.1 < 4 then (1 / 4 : ℝ) else 0) else 0) =
              ∑ j ∈ univ.filter (fun j : Fin 30 => j.1 < 4 ∧ skew30AdjBool i j = true), (1 / 4 : ℝ) := by
            rw [sum_filter]
            refine sum_congr rfl fun j _ => ?_
            by_cases h1 : j.1 < 4 <;> by_cases h2 : skew30AdjBool i j = true <;>
              simp [skew30Adj, h1, h2]
          rw [h2, sum_const, nsmul_eq_mul]
        rw [hrew]
        split_ifs
        · simp; ring
        · simp
      rw [h1, skew30_vAu_count]; norm_num
    linarith

/-! ### Part 2: `Skew.First` Sign Obstruction, Exact Pencil Pole Floor (`W(r) ≥ 1/(1-r)`), & Theorem M13 -/

/-- Exact transpose identity for any right null vector of `M_s`:
if `M_s u = 0`, then `uᵀ M_r = -(3 - r - s) (K u)ᵀ` for every `r : ℝ`. -/
theorem pencil_transpose_null_eq {s r : ℝ} {u : V → ℝ}
    (hu : pencilMat D s *ᵥ u = 0) :
    u ᵥ* pencilMat D r = -((3 - r - s) • (turnMat D *ᵥ u)) := by
  ext i
  have hMs : (pencilMat D s *ᵥ u) i = 0 := congrFun hu i
  rw [pencilMat_mulVec_apply] at hMs
  rw [vecMul_pencilMat_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, turnMat_mulVec_apply]
  linarith

/-- **`Skew.First` Sign Obstruction (Right Null Vector):**
If `0 ≤ r < s ≤ 1`, `Live D r` holds (`∃ x > 0, M_r x > 0`), and `u ∈ Δ_V` satisfies `M_s u = 0`,
then `K u` MUST have a strictly negative coordinate `∃ w, (K u)_w < 0` (i.e. `u(O_w) < u(I_w)`).
Immediately rules out every `K u ≥ 0` crossing (including the `n = 100, s = 2/3` witness). -/
theorem skew_live_forces_neg_Ku {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1)
    {x u : V → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_live : ∀ i, 0 < (pencilMat D r *ᵥ x) i)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hu_null : pencilMat D s *ᵥ u = 0) :
    ∃ w : V, (turnMat D *ᵥ u) w < 0 := by
  have hpos : 0 < u ⬝ᵥ (pencilMat D r *ᵥ x) := by
    obtain ⟨j, _, hjne⟩ := exists_ne_zero_of_sum_ne_zero (hu_sum.trans_ne one_ne_zero)
    exact sum_pos' (fun i _ => mul_nonneg (hu_nn i) (hx_live i).le)
      ⟨j, mem_univ j, mul_pos ((hu_nn j).lt_of_ne hjne.symm) (hx_live j)⟩
  rw [Matrix.dotProduct_mulVec, pencil_transpose_null_eq hu_null] at hpos
  have hrew : (-((3 - r - s) • (turnMat D *ᵥ u))) ⬝ᵥ x =
      -((3 - r - s) * ∑ w : V, (turnMat D *ᵥ u) w * x w) := by
    simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [hrew] at hpos
  have hc : 0 < 3 - r - s := by linarith
  have hneg : ∑ w : V, (turnMat D *ᵥ u) w * x w < 0 := by nlinarith
  by_contra hnone
  push Not at hnone
  have hge : 0 ≤ ∑ w : V, (turnMat D *ᵥ u) w * x w :=
    sum_nonneg fun w _ => mul_nonneg (hnone w) (hx_pos w).le
  linarith

/-- Dual `Skew.First` sign obstruction for a left null vector `vᵀ M_s = 0`:
`Live D r` forces `∃ z, (vᵀ K)_z < 0` (i.e. `v(I_z) < v(O_z)`). -/
theorem skew_live_forces_neg_vK {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1)
    {y v : V → ℝ} (hy_pos : ∀ i, 0 < y i) (hy_live : ∀ i, 0 < (y ᵥ* pencilMat D r) i)
    (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i, v i = 1)
    (hv_null : v ᵥ* pencilMat D s = 0) :
    ∃ z : V, (v ᵥ* turnMat D) z < 0 := by
  have hpos : 0 < (y ᵥ* pencilMat D r) ⬝ᵥ v := by
    obtain ⟨j, _, hjne⟩ := exists_ne_zero_of_sum_ne_zero (hv_sum.trans_ne one_ne_zero)
    exact sum_pos' (fun i _ => mul_nonneg (hy_live i).le (hv_nn i))
      ⟨j, mem_univ j, mul_pos (hy_live j) ((hv_nn j).lt_of_ne hjne.symm)⟩
  have hMv : pencilMat D r *ᵥ v = (3 - r - s) • (-(v ᵥ* turnMat D)) := by
    ext i
    have hMs : (v ᵥ* pencilMat D s) i = 0 := congrFun hv_null i
    rw [vecMul_pencilMat_apply] at hMs
    rw [pencilMat_mulVec_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, vecMul_turnMat_apply]
    linarith
  rw [← Matrix.dotProduct_mulVec, hMv] at hpos
  have hrew : y ⬝ᵥ ((3 - r - s) • (-(v ᵥ* turnMat D))) =
      -((3 - r - s) * ∑ z : V, y z * (v ᵥ* turnMat D) z) := by
    simp only [dotProduct, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [hrew] at hpos
  have hc : 0 < 3 - r - s := by linarith
  have hneg : ∑ z : V, y z * (v ᵥ* turnMat D) z < 0 := by nlinarith
  by_contra hnone
  push Not at hnone
  have hge : 0 ≤ ∑ z : V, y z * (v ᵥ* turnMat D) z :=
    sum_nonneg fun z _ => mul_nonneg (hy_pos z).le (hnone z)
  linarith

/-- **Exact Pencil–Seymour Inverse Inequality (All `r < 1`):**
Whenever `P ≥ 0` satisfies `P * M_r = I` and `p ∈ Δ_V` is a reverse Seymour–Fisher distribution
(`A p ≤ E p`), `(1 - r) * (P * (K p)) k ≥ p k` holds entrywise for every `k ∈ V`. -/
theorem pencil_inv_seymour_ge (hf2 : IsQFree D 2) {r : ℝ}
    {P : Matrix V V ℝ} (hP_nn : ∀ i j, 0 ≤ P i j) (hP_inv : P * pencilMat D r = 1)
    {p : V → ℝ} (hp_sum : ∑ i, p i = 1) (hsey : ∀ i, outLoad D p i ≤ nonEdgeLoad D p i)
    (k : V) :
    p k ≤ (1 - r) * (P *ᵥ (turnMat D *ᵥ p)) k := by
  have hM1 : ∀ j : V, (pencilMat D 1 *ᵥ p) j ≤ 0 := by
    intro j
    rw [pencilMat_mulVec_apply, hp_sum]
    have hpart := vertex_partition_2free_sp hf2 p j
    linarith [hsey j]
  have hdiff : pencilMat D r - pencilMat D 1 = (1 - r) • turnMat D := by
    ext i j
    simp only [pencilMat, turnMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  have hnonneg : 0 ≤ (P *ᵥ (-(pencilMat D 1 *ᵥ p))) k := by
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
    refine sum_nonneg fun j _ => mul_nonneg (hP_nn k j) (neg_nonneg.mpr (hM1 j))
  have hid : P *ᵥ (-(pencilMat D 1 *ᵥ p)) =
      (1 - r) • (P *ᵥ (turnMat D *ᵥ p)) - p := by
    have h1 : -(pencilMat D 1 *ᵥ p) = (1 - r) • (turnMat D *ᵥ p) - pencilMat D r *ᵥ p := by
      have := congrArg (fun M : Matrix V V ℝ => M *ᵥ p) hdiff
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec] at this
      ext i
      have hi := congrFun this i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hPr : P *ᵥ (pencilMat D r *ᵥ p) = p := by
      rw [Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec]
    rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, hPr]
  rw [hid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnonneg
  linarith

/-- **2-Line Calculus-Free Pencil Pole Floor (`W(r) ≥ 1 / (1 - r)`):**
On any nonempty 3-free digraph with `r < 1` and a positive reverse pencil equalizer
`yᵀ M_r = 1` (`y ≥ 0`), `seymourFisher_reverse` immediately yields `(1 - r) yᵀ K p ≥ 1` and
`1 / (1 - r) ≤ ∑ y_i` (forcing mass blowup as `r ↑ 1` with zero exponential barrier). -/
theorem pencil_mass_pole_floor [Nonempty V] (hf3 : IsQFree D 3) {r : ℝ} (hr : r < 1)
    {y : V → ℝ} (hy_nn : ∀ i, 0 ≤ y i) (hy_eq : y ᵥ* pencilMat D r = 1) :
    1 / (1 - r) ≤ ∑ i : V, y i := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  obtain ⟨p, hp_nn, hp_sum, hsey⟩ := seymourFisher_reverse hf3
  have hM1 : ∀ j : V, (pencilMat D 1 *ᵥ p) j ≤ 0 := by
    intro j
    rw [pencilMat_mulVec_apply, hp_sum]
    have hpart := vertex_partition_2free_sp hf2 p j
    linarith [hsey j]
  have hdiff : pencilMat D r - pencilMat D 1 = (1 - r) • turnMat D := by
    ext i j
    simp only [pencilMat, turnMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  have hyM1 : y ⬝ᵥ (pencilMat D 1 *ᵥ p) ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hy_nn j) (hM1 j)
  have hyMr : y ⬝ᵥ (pencilMat D r *ᵥ p) = 1 := by
    rw [Matrix.dotProduct_mulVec, hy_eq]
    simpa [dotProduct] using hp_sum
  have hyK_ge : 1 ≤ (1 - r) * (y ⬝ᵥ (turnMat D *ᵥ p)) := by
    have h1 := congrArg (fun M : Matrix V V ℝ => y ⬝ᵥ (M *ᵥ p)) hdiff
    simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h1
    linarith
  have hK_le : y ⬝ᵥ (turnMat D *ᵥ p) ≤ ∑ i : V, y i := by
    simp only [dotProduct]
    refine sum_le_sum fun i _ => ?_
    rw [turnMat_mulVec_apply]
    have hout_le : outLoad D p i ≤ 1 := by
      unfold outLoad
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hp_nn j).trans_eq hp_sum
    have hin_nn : 0 ≤ inLoad D p i := sum_nonneg fun j _ => hp_nn j
    have h1 : outLoad D p i - inLoad D p i ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left h1 (hy_nn i)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr
  rw [div_le_iff₀ h1mr]
  nlinarith

/-- **Theorem M13 (Part A — Exact `r = 0` Shifted-Inverse Seymour Inequality):**
For `P = M₀⁻¹ ≥ 0`, `w = P 1`, and any reverse Seymour–Fisher distribution `p ∈ 𝒮⁻(D)`:
`2 p_k + (P * (p + 3 Aᵀ p))_k ≤ w_k` entrywise for every `k ∈ V`. -/
theorem shiftInv_seymour_ge_two (hf2 : IsQFree D 2)
    {P : Matrix V V ℝ} (hP_nn : ∀ i j, 0 ≤ P i j) (hP_inv : P * pencilMat D 0 = 1)
    {p : V → ℝ} (hp_sum : ∑ i, p i = 1) (hsey : ∀ i, outLoad D p i ≤ nonEdgeLoad D p i)
    (k : V) :
    2 * p k + (P *ᵥ (fun j => p j + 3 * inLoad D p j)) k ≤ ∑ j : V, P k j := by
  have hge := pencil_inv_seymour_ge hf2 hP_nn hP_inv hp_sum hsey k
  have hP0 : (P *ᵥ (pencilMat D 0 *ᵥ p)) k = p k := by
    rw [Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec]
  have hid : (fun j => 3 * (turnMat D *ᵥ p) j) =
      (pencilMat D 0 *ᵥ p) + (fun _ => (1 : ℝ)) - (fun j => p j + 3 * inLoad D p j) := by
    ext j
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [pencilMat_mulVec_apply, turnMat_mulVec_apply, hp_sum]
    ring
  have hP3 : 3 * (P *ᵥ (turnMat D *ᵥ p)) k =
      p k + (∑ j : V, P k j) - (P *ᵥ (fun j => p j + 3 * inLoad D p j)) k := by
    have h1 : 3 * (P *ᵥ (turnMat D *ᵥ p)) k = (P *ᵥ (fun j => 3 * (turnMat D *ᵥ p) j)) k := by
      simp only [Matrix.mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h1, hid, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, hP0]
    have hP1 : (P *ᵥ fun _ => (1 : ℝ)) k = ∑ j : V, P k j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hP1]
  linarith

/-- **Theorem M13 (Cone Membership in `PoolDual`):**
On any 2-free shifted equalizer `M₀ w = 1`, for every reverse Seymour–Fisher distribution
`p ∈ 𝒮⁻(D)`, the vector `z = w - 2 p` satisfies `M₀ (w - 2 p) ≥ p ≥ 0` entrywise. -/
theorem shiftInv_sub_two_in_cone (hf2 : IsQFree D 2) {w p : V → ℝ}
    (hw : pencilMat D 0 *ᵥ w = 1) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsey : ∀ i, outLoad D p i ≤ nonEdgeLoad D p i) (i : V) :
    p i ≤ (pencilMat D 0 *ᵥ (w - (2 : ℝ) • p)) i := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw,
    Pi.one_apply, pencilMat_mulVec_apply, hp_sum]
  have hpart := vertex_partition_2free_sp hf2 p i
  have hin_nn : 0 ≤ inLoad D p i := sum_nonneg fun j _ => hp_nn j
  linarith [hsey i]

/-- **Theorem M13 (Part B — Exact `3×` Two-Equalizer Gap):**
On any 2-free digraph with forward/reverse shifted equalizers `(w, v)` (`v ≥ 0`) and any reverse
Seymour–Fisher distribution `p ∈ 𝒮⁻(D)`:
`3 ≤ ∑_i (w_i - v_i) (p_i + 3 p(I_i))`. -/
theorem twoEqualizer_seymour_gap_three (hf2 : IsQFree D 2) {w v p : V → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i)
    (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1)
    (hv : ∀ i, v i + 3 * inLoad D v i = (∑ j : V, v j) + 1)
    (hp_sum : ∑ i : V, p i = 1)
    (hsey : ∀ i, outLoad D p i ≤ nonEdgeLoad D p i) :
    (3 : ℝ) ≤ ∑ i : V, (w i - v i) * (p i + 3 * inLoad D p i) := by
  have hW : (∑ j : V, v j) = ∑ j : V, w j := twoEqualizer_sum_eq hw hv
  set W := ∑ j : V, w j
  have hw_eval : (∑ i : V, w i * (p i + 3 * inLoad D p i)) = W + 1 := by
    have h1 : (∑ i : V, w i * (p i + 3 * inLoad D p i)) =
        (∑ i : V, p i * w i) + 3 * (∑ i : V, w i * inLoad D p i) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h1, sum_mul_inLoad_eq_outLoad D p w]
    calc
      (∑ i : V, p i * w i) + 3 * (∑ i : V, p i * outLoad D w i) =
          ∑ i : V, p i * (w i + 3 * outLoad D w i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : V, p i * (W + 1) := sum_congr rfl fun i _ => by rw [hw i]
      _ = (∑ i : V, p i) * (W + 1) := by rw [← sum_mul]
      _ = W + 1 := by rw [hp_sum, one_mul]
  have hv_eval : (∑ i : V, v i * (p i + 3 * inLoad D p i)) ≤ W - 2 := by
    have hpt : ∀ i : V, v i * (p i + 2 * outLoad D p i + inLoad D p i) ≤ v i := by
      intro i
      have hpart := vertex_partition_2free_sp hf2 p i
      have hle : p i + 2 * outLoad D p i + inLoad D p i ≤ 1 := by linarith [hsey i, hp_sum]
      simpa using mul_le_mul_of_nonneg_left hle (hv_nn i)
    have hsum_v : (∑ i : V, v i * p i) + 2 * (∑ i : V, v i * outLoad D p i) +
        (∑ i : V, v i * inLoad D p i) ≤ W := by
      have h1 := sum_le_sum fun i (_ : i ∈ univ) => hpt i
      have hL : (∑ i : V, v i * (p i + 2 * outLoad D p i + inLoad D p i)) =
          (∑ i : V, v i * p i) + 2 * (∑ i : V, v i * outLoad D p i) +
          (∑ i : V, v i * inLoad D p i) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith [hW]
    have hvAp : (∑ i : V, v i * outLoad D p i) = (W + 1 - ∑ i : V, v i * p i) / 3 := by
      rw [← sum_mul_inLoad_eq_outLoad D v p]
      have h2 : (∑ i : V, p i * (v i + 3 * inLoad D v i)) = W + 1 := by
        calc
          (∑ i : V, p i * (v i + 3 * inLoad D v i)) = ∑ i : V, p i * (W + 1) :=
            sum_congr rfl fun i _ => by rw [hv i, hW]
          _ = (∑ i : V, p i) * (W + 1) := by rw [← sum_mul]
          _ = W + 1 := by rw [hp_sum, one_mul]
      have h3 : (∑ i : V, p i * (v i + 3 * inLoad D v i)) =
          (∑ i : V, v i * p i) + 3 * (∑ i : V, p i * inLoad D v i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith
    have hrew : (∑ i : V, v i * (p i + 3 * inLoad D p i)) =
        (∑ i : V, v i * p i) + 3 * (∑ i : V, v i * inLoad D p i) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hsub : (∑ i : V, (w i - v i) * (p i + 3 * inLoad D p i)) =
      (∑ i : V, w i * (p i + 3 * inLoad D p i)) -
      (∑ i : V, v i * (p i + 3 * inLoad D p i)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-! ### Part 3: Theorem M12 — Quantitative Seymour Mass Floor -/

/-- **Theorem M12 (Quantitative Seymour Mass Floor):**
On any finite 3-free digraph `D` with nonnegative weights `w ≥ 0` and any threshold `τ > 0`,
if `A = {u : w(O_u) - w(E_u) < τ}` is not all of `V`, then `τ ≤ w(A)`.
(3-line proof: apply `weighted_secondNeighborhood_real` to `w` restricted to `V \ A`.) -/
theorem seymour_mass_floor (hf3 : IsQFree D 3) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {τ : ℝ} (hproper : (univ.filter fun u : V => outLoad D w u - nonEdgeLoad D w u < τ) ≠ univ) :
    τ ≤ ∑ u ∈ univ.filter (fun u : V => outLoad D w u - nonEdgeLoad D w u < τ), w u := by
  set A := univ.filter (fun u : V => outLoad D w u - nonEdgeLoad D w u < τ)
  have hne_compl : (univ \ A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    exact hproper (Subset.antisymm (subset_univ A) hemp)
  obtain ⟨v0, hv0⟩ := hne_compl
  let S := {u : V // u ∉ A}
  have : Nonempty S := ⟨⟨v0, (mem_sdiff.mp hv0).2⟩⟩
  let DS : S → S → Prop := fun a b => D a.1 b.1
  have hfreeS : IsQFree DS 3 := by
    intro k hk1 hk3 a hwS
    have hmap : ∀ (t : ℕ) (x y : S), hasWalk DS t x y → hasWalk D t x.1 y.1 := by
      intro t
      induction t with
      | zero => intro x y h; exact congrArg Subtype.val h
      | succ t ih =>
        intro x y ⟨z, hxz, hzy⟩
        exact ⟨z.1, hxz, ih z y hzy⟩
    exact hf3 k hk1 hk3 a.1 (hmap k a a hwS)
  obtain ⟨u, hu⟩ := weighted_secondNeighborhood_real (D := DS) hfreeS (w := fun a => w a.1)
    (fun a => hw a.1)
  have hu_ge : τ ≤ outLoad D w u.1 - nonEdgeLoad D w u.1 := by
    have hnot : u.1 ∉ A := u.2
    simp only [A, mem_filter, mem_univ, true_and, not_lt] at hnot
    exact hnot
  -- Relate `outLoad DS` and `nonEdgeLoad DS` to `outLoad D` and `nonEdgeLoad D` via `A`.
  have hout_split : outLoad D w u.1 = outLoad DS (fun a => w a.1) u +
      ∑ z ∈ outN D u.1 ∩ A, w z := by
    unfold outLoad outN
    have hsub : (∑ b ∈ univ.filter (fun b : S => DS u b), w b.1) =
        ∑ z ∈ univ.filter (fun z : V => D u.1 z) \ A, w z := by
      refine sum_nbij (fun b : S => b.1) ?_ ?_ ?_ ?_
      · intro b hb
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, b.2⟩
      · intro b1 _ b2 _ h; exact Subtype.ext h
      · intro z hz
        obtain ⟨hz1, hzA⟩ := mem_sdiff.mp hz
        exact ⟨⟨z, hzA⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz1).2⟩, rfl⟩
      · intro b _; rfl
    rw [hsub]
    have := sum_inter_add_sum_sdiff (univ.filter fun z : V => D u.1 z) A w
    linarith
  have hne_le : nonEdgeLoad DS (fun a => w a.1) u ≤ nonEdgeLoad D w u.1 := by
    unfold nonEdgeLoad
    have hsub : (∑ b : S, if u ≠ b ∧ ¬DS u b ∧ ¬DS b u then w b.1 else 0) =
        ∑ z ∈ univ \ A, if u.1 ≠ z ∧ ¬D u.1 z ∧ ¬D z u.1 then w z else 0 := by
      refine sum_nbij (fun b : S => b.1) ?_ ?_ ?_ ?_
      · intro b _; exact mem_sdiff.mpr ⟨mem_univ _, b.2⟩
      · intro b1 _ b2 _ h; exact Subtype.ext h
      · intro z hz; exact ⟨⟨z, (mem_sdiff.mp hz).2⟩, mem_univ _, rfl⟩
      · intro b _
        have hne_iff : (u ≠ b) ↔ (u.1 ≠ b.1) :=
          ⟨fun h heq => h (Subtype.ext heq), fun h heq => h (congrArg Subtype.val heq)⟩
        by_cases h1 : u.1 ≠ b.1 <;> by_cases h2 : D u.1 b.1 <;> by_cases h3 : D b.1 u.1 <;>
          simp [DS, hne_iff, h1, h2, h3]
    rw [hsub]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => ?_
    split_ifs
    · exact hw z
    · exact le_rfl
  have houtA_le : ∑ z ∈ outN D u.1 ∩ A, w z ≤ ∑ z ∈ A, w z :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun z _ _ => hw z
  linarith

/-- Immediate corollary of Theorem M12 on any 3-free shifted equalizer `w_i + 3 w(O_i) = W + 1`:
the excess-outload set `{u : w(I_u) < w(O_u)}` carries weight at least `1` (since `w(O_u) - w(E_u)
= w(I_u) - w(O_u) + 1 < 1 ↔ w(I_u) < w(O_u)` and `∑ w_u (O_u - I_u) = 0`). -/
theorem shiftEqualizer_outExcess_mass_ge_one [Nonempty V] (hf3 : IsQFree D 3) {w : V → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw : ∀ i, w i + 3 * outLoad D w i = (∑ j : V, w j) + 1) :
    (1 : ℝ) ≤ ∑ u ∈ univ.filter (fun u : V => inLoad D w u < outLoad D w u), w u := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  have hfilt : (univ.filter fun u : V => outLoad D w u - nonEdgeLoad D w u < 1) =
      univ.filter (fun u : V => inLoad D w u < outLoad D w u) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    have hpart := vertex_partition_2free_sp hf2 w u
    have hE : nonEdgeLoad D w u = 2 * outLoad D w u - inLoad D w u - 1 := by linarith [hw u]
    constructor <;> intro h <;> linarith
  rw [← hfilt]
  apply seymour_mass_floor hf3 (fun i => (hw_pos i).le)
  intro hall
  have hlt : ∀ u : V, inLoad D w u < outLoad D w u := by
    intro u
    have hu : u ∈ univ.filter (fun u : V => inLoad D w u < outLoad D w u) := by
      rw [← hfilt, hall]; exact mem_univ u
    exact (mem_filter.mp hu).2
  have hsum_pos : 0 < ∑ u : V, w u * (outLoad D w u - inLoad D w u) :=
    sum_pos (fun u _ => mul_pos (hw_pos u) (sub_pos.mpr (hlt u))) univ_nonempty
  have hsum_zero : (∑ u : V, w u * (outLoad D w u - inLoad D w u)) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib]
    linarith [sum_mul_inLoad_eq_outLoad D w w]
  linarith

/-! ### Part 4: Complete `StrictE` (`STRICT-E SEYMOUR-CH(3)`) Reduction Backbone -/

/-- **`STRICT-E SEYMOUR-CH(3)`:** Simultaneous forward Seymour–Fisher and `CH(3)` probability
certificate `y ∈ Δ_V` satisfying `yᵀ M₁ ≤ 0` (`Aᵀ y ≤ E y`) and `yᵀ M₀ ≤ 0` (`y + 3 Aᵀ y ≤ 1`). -/
def StrictE (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i : V, y i = 1) ∧
    (∀ i, inLoad D y i ≤ nonEdgeLoad D y i) ∧
    (∀ i, y i + 3 * inLoad D y i ≤ 1)

/-- **`StrictE` Kills `Live D t` Across the Entire Pencil `t ∈ [0, 1]` Simultaneously:** -/
theorem strictE_kills_live_pencil (hf2 : IsQFree D 2) (hSE : StrictE D)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : V → ℝ} (hx : ∀ i, 0 < x i)
    (hlive : ∀ i, 0 < (pencilMat D t *ᵥ x) i) : False := by
  obtain ⟨y, hy_nn, hy_sum, hsey, hch⟩ := hSE
  have hyMt : ∀ j : V, (y ᵥ* pencilMat D t) j ≤ 0 := by
    intro j
    rw [vecMul_pencilMat_apply, hy_sum]
    have hpart := vertex_partition_2free_sp hf2 y j
    have hM0 : y j + 3 * inLoad D y j - 1 ≤ 0 := by linarith [hch j]
    have hM1 : y j + outLoad D y j + 2 * inLoad D y j - 1 ≤ 0 := by linarith [hsey j, hy_sum]
    have hcomb : y j + t * outLoad D y j + (3 - t) * inLoad D y j - 1 =
        (1 - t) * (y j + 3 * inLoad D y j - 1) + t * (y j + outLoad D y j + 2 * inLoad D y j - 1) := by
      ring
    rw [hcomb]
    nlinarith
  have hpos : 0 < y ⬝ᵥ (pencilMat D t *ᵥ x) := by
    obtain ⟨j, _, hjne⟩ := exists_ne_zero_of_sum_ne_zero (hy_sum.trans_ne one_ne_zero)
    exact sum_pos' (fun i _ => mul_nonneg (hy_nn i) (hlive i).le)
      ⟨j, mem_univ j, mul_pos ((hy_nn j).lt_of_ne hjne.symm) (hlive j)⟩
  rw [Matrix.dotProduct_mulVec] at hpos
  have hle : (y ᵥ* pencilMat D t) ⬝ᵥ x ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hyMt j) (hx j).le
  linarith

/-- **One-Way Cut Closure of `StrictE`:** If `S ⊆ V` has no outgoing arcs to `V \ S` (a sink set)
and `D[S]` satisfies `StrictE`, then `D` itself satisfies `StrictE` (extending `y` by `0`). -/
theorem strictE_oneWayCut {S : Finset V} (hcut : ∀ u ∈ S, ∀ v, D u v → v ∈ S)
    (hS : StrictE (fun a b : {u : V // u ∈ S} => D a.1 b.1)) : StrictE D := by
  classical
  obtain ⟨ys, hys_nn, hys_sum, hys_sey, hys_ch⟩ := hS
  let y : V → ℝ := fun v => if hv : v ∈ S then ys ⟨v, hv⟩ else 0
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro i; unfold y; split_ifs with hi
    · exact hys_nn ⟨i, hi⟩
    · exact le_rfl
  · have h1 : (∑ i : V, y i) = ∑ a : {u : V // u ∈ S}, ys a := by
      have : (∑ i : V, y i) = ∑ i ∈ S, y i :=
        (sum_subset (subset_univ S) fun i _ hi => by simp [y, hi]).symm
      rw [this]
      refine (sum_nbij (fun a : {u : V // u ∈ S} => a.1) ?_ ?_ ?_ ?_).symm
      · intro a _; exact a.2
      · intro a1 _ a2 _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, hv⟩, mem_univ _, rfl⟩
      · intro a _; simp [y, a.2]
    rw [h1, hys_sum]
  · intro i
    by_cases hi : i ∈ S
    · have hin : inLoad D y i = inLoad (fun a b : {u : V // u ∈ S} => D a.1 b.1) ys ⟨i, hi⟩ := by
        unfold inLoad inN
        have h1 : (∑ v ∈ univ.filter (fun v : V => D v i), y v) =
            ∑ v ∈ univ.filter (fun v : V => D v i) ∩ S, y v := by
          refine (sum_subset inter_subset_left fun v _ hv => ?_).symm
          have hvS : v ∉ S := fun h => hv (mem_inter.mpr ⟨by assumption, h⟩)
          simp [y, hvS]
        rw [h1]
        refine (sum_nbij (fun a : {u : V // u ∈ S} => a.1) ?_ ?_ ?_ ?_).symm
        · intro a ha
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, a.2⟩
        · intro a1 _ a2 _ h; exact Subtype.ext h
        · intro v hv
          obtain ⟨hv1, hvS⟩ := mem_inter.mp hv
          exact ⟨⟨v, hvS⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv1).2⟩, rfl⟩
        · intro a _; simp [y, a.2]
      have hne : nonEdgeLoad D y i =
          nonEdgeLoad (fun a b : {u : V // u ∈ S} => D a.1 b.1) ys ⟨i, hi⟩ := by
        unfold nonEdgeLoad
        have h1 : (∑ v : V, if i ≠ v ∧ ¬D i v ∧ ¬D v i then y v else 0) =
            ∑ v ∈ S, if i ≠ v ∧ ¬D i v ∧ ¬D v i then y v else 0 := by
          refine (sum_subset (subset_univ S) fun v _ hv => ?_).symm
          simp [y, hv]
        rw [h1]
        refine (sum_nbij (fun a : {u : V // u ∈ S} => a.1) ?_ ?_ ?_ ?_).symm
        · intro a _; exact a.2
        · intro a1 _ a2 _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, hv⟩, mem_univ _, rfl⟩
        · intro a _
          have hne_iff : (⟨i, hi⟩ : {u : V // u ∈ S}) ≠ a ↔ i ≠ a.1 :=
            ⟨fun h heq => h (Subtype.ext heq), fun h heq => h (congrArg Subtype.val heq)⟩
          by_cases h1 : i ≠ a.1 <;> by_cases h2 : D i a.1 <;> by_cases h3 : D a.1 i <;>
            simp [y, a.2, hne_iff, h1, h2, h3]
      rw [hin, hne]
      exact hys_sey ⟨i, hi⟩
    · have hin0 : inLoad D y i = 0 := by
        unfold inLoad
        refine sum_eq_zero fun v hv => ?_
        have hvS : v ∉ S := fun hS => hi (hcut v hS i (mem_inN.mp hv))
        simp [y, hvS]
      rw [hin0]
      unfold nonEdgeLoad
      refine sum_nonneg fun v _ => ?_
      split_ifs
      · unfold y; split_ifs with hvS; exact hys_nn ⟨v, hvS⟩; exact le_rfl
      · exact le_rfl
  · intro i
    by_cases hi : i ∈ S
    · have hin : inLoad D y i = inLoad (fun a b : {u : V // u ∈ S} => D a.1 b.1) ys ⟨i, hi⟩ := by
        unfold inLoad inN
        have h1 : (∑ v ∈ univ.filter (fun v : V => D v i), y v) =
            ∑ v ∈ univ.filter (fun v : V => D v i) ∩ S, y v := by
          refine (sum_subset inter_subset_left fun v _ hv => ?_).symm
          have hvS : v ∉ S := fun h => hv (mem_inter.mpr ⟨by assumption, h⟩)
          simp [y, hvS]
        rw [h1]
        refine (sum_nbij (fun a : {u : V // u ∈ S} => a.1) ?_ ?_ ?_ ?_).symm
        · intro a ha
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, a.2⟩
        · intro a1 _ a2 _ h; exact Subtype.ext h
        · intro v hv
          obtain ⟨hv1, hvS⟩ := mem_inter.mp hv
          exact ⟨⟨v, hvS⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv1).2⟩, rfl⟩
        · intro a _; simp [y, a.2]
      rw [hin]
      simpa [y, hi] using hys_ch ⟨i, hi⟩
    · have hin0 : inLoad D y i = 0 := by
        unfold inLoad
        refine sum_eq_zero fun v hv => ?_
        have hvS : v ∉ S := fun hS => hi (hcut v hS i (mem_inN.mp hv))
        simp [y, hvS]
      simp [y, hi, hin0]

/-- **Arc-Addition Monotonicity of `StrictE` (Reduction to Maximal 3-Free):**
If `D` is a subgraph of a 2-free digraph `D'` (`∀ u v, D u v → D' u v`), then `StrictE D' → StrictE D`. -/
theorem strictE_of_arcSub {D' : V → V → Prop} [DecidableRel D']
    (hsub : ∀ u v, D u v → D' u v) (hSE' : StrictE D') : StrictE D := by
  obtain ⟨y, hy_nn, hy_sum, hsey', hch'⟩ := hSE'
  refine ⟨y, hy_nn, hy_sum, ?_, ?_⟩
  · intro i
    have hin_le : inLoad D y i ≤ inLoad D' y i := by
      unfold inLoad
      exact sum_le_sum_of_subset_of_nonneg
        (fun v hv => mem_inN.mpr (hsub v i (mem_inN.mp hv))) (fun v _ _ => hy_nn v)
    have hne_ge : nonEdgeLoad D' y i ≤ nonEdgeLoad D y i := by
      unfold nonEdgeLoad
      refine sum_le_sum fun v _ => ?_
      by_cases h1 : i ≠ v ∧ ¬D' i v ∧ ¬D' v i
      · have h2 : i ≠ v ∧ ¬D i v ∧ ¬D v i :=
          ⟨h1.1, fun h => h1.2.1 (hsub i v h), fun h => h1.2.2 (hsub v i h)⟩
        simp [h1, h2]
      · simp only [h1, ↓reduceIte]
        split_ifs
        · exact hy_nn v
        · exact le_rfl
    linarith [hsey' i]
  · intro i
    have hin_le : inLoad D y i ≤ inLoad D' y i := by
      unfold inLoad
      exact sum_le_sum_of_subset_of_nonneg
        (fun v hv => mem_inN.mpr (hsub v i (mem_inN.mp hv))) (fun v _ _ => hy_nn v)
    linarith [hch' i]

/-- **Modular Substitution Closure of `StrictE` (Reduction to Prime Digraphs):**
If `D₀` (loopless at `x₀`) and `H` both satisfy `StrictE`, then the modular substitution
`substAdj D₀ x₀ H` satisfies `StrictE` (with `y(inl u) = y₀ u` and `y(inr a) = y₀ x₀ * y_H a`). -/
theorem strictE_subst {V₀ U : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype U] [DecidableEq U]
    {D₀ : V₀ → V₀ → Prop} [DecidableRel D₀] (x₀ : V₀) (hloop0 : ¬ D₀ x₀ x₀)
    {H : U → U → Prop} [DecidableRel H]
    (hD₀ : StrictE D₀) (hH : StrictE H) : StrictE (substAdj D₀ x₀ H) := by
  classical
  obtain ⟨y0, hy0_nn, hy0_sum, hsey0, hch0⟩ := hD₀
  obtain ⟨yH, hyH_nn, hyH_sum, hseyH, hchH⟩ := hH
  let DS := substAdj D₀ x₀ H
  let y : ({u : V₀ // u ≠ x₀} ⊕ U) → ℝ
    | Sum.inl u => y0 u.1
    | Sum.inr a => y0 x₀ * yH a
  have hy_nn : ∀ z, 0 ≤ y z := by
    rintro (u | a)
    · exact hy0_nn u.1
    · exact mul_nonneg (hy0_nn x₀) (hyH_nn a)
  have hsum_inl : ∀ f : V₀ → ℝ, (∑ u : {u : V₀ // u ≠ x₀}, f u.1) + f x₀ = ∑ v : V₀, f v := by
    intro f
    have h1 : (∑ u : {u : V₀ // u ≠ x₀}, f u.1) = ∑ v ∈ univ.erase x₀, f v := by
      refine sum_nbij (fun u => u.1) ?_ ?_ ?_ ?_
      · intro u _; exact mem_erase.mpr ⟨u.2, mem_univ _⟩
      · intro u1 _ u2 _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, (mem_erase.mp hv).1⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [h1, sum_erase_add _ _ (mem_univ x₀)]
  have hsum_y : ∑ z : {u : V₀ // u ≠ x₀} ⊕ U, y z = 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ u : {u : V₀ // u ≠ x₀}, y0 u.1) + ∑ a : U, y0 x₀ * yH a = 1
    rw [← mul_sum, hyH_sum, mul_one, hsum_inl, hy0_sum]
  have hin_inl : ∀ u : {u : V₀ // u ≠ x₀}, inLoad DS y (Sum.inl u) = inLoad D₀ y0 u.1 := by
    intro u
    unfold inLoad inN
    rw [sum_filter, Fintype.sum_sum_type]
    change (∑ v : {v : V₀ // v ≠ x₀}, if D₀ v.1 u.1 then y0 v.1 else 0) +
      (∑ a : U, if D₀ x₀ u.1 then y0 x₀ * yH a else 0) =
      ∑ v ∈ univ.filter (fun v : V₀ => D₀ v u.1), y0 v
    rw [sum_filter]
    have h2 : (∑ a : U, if D₀ x₀ u.1 then y0 x₀ * yH a else 0) =
        if D₀ x₀ u.1 then y0 x₀ else 0 := by
      by_cases h : D₀ x₀ u.1
      · simp [h, ← mul_sum, hyH_sum]
      · simp [h]
    rw [h2]
    exact hsum_inl (fun v => if D₀ v u.1 then y0 v else 0)
  have hin_inr : ∀ a : U, inLoad DS y (Sum.inr a) = inLoad D₀ y0 x₀ + y0 x₀ * inLoad H yH a := by
    intro a
    unfold inLoad inN
    rw [sum_filter, Fintype.sum_sum_type]
    change (∑ v : {v : V₀ // v ≠ x₀}, if D₀ v.1 x₀ then y0 v.1 else 0) +
      (∑ b : U, if H b a then y0 x₀ * yH b else 0) =
      (∑ v ∈ univ.filter (fun v : V₀ => D₀ v x₀), y0 v) +
        y0 x₀ * ∑ b ∈ univ.filter (fun b : U => H b a), yH b
    rw [sum_filter, sum_filter, mul_sum]
    have h1 : (∑ v : {v : V₀ // v ≠ x₀}, if D₀ v.1 x₀ then y0 v.1 else 0) =
        ∑ v : V₀, if D₀ v x₀ then y0 v else 0 := by
      have := hsum_inl (fun v => if D₀ v x₀ then y0 v else 0)
      simp [hloop0] at this
      exact this
    have h2 : (∑ b : U, if H b a then y0 x₀ * yH b else 0) =
        ∑ b : U, y0 x₀ * if H b a then yH b else 0 :=
      sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [h1, h2]
  have hne_inl : ∀ u : {u : V₀ // u ≠ x₀},
      nonEdgeLoad DS y (Sum.inl u) = nonEdgeLoad D₀ y0 u.1 := by
    intro u
    unfold nonEdgeLoad
    rw [Fintype.sum_sum_type]
    change (∑ v : {v : V₀ // v ≠ x₀},
        if (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ∧ ¬D₀ u.1 v.1 ∧ ¬D₀ v.1 u.1
          then y0 v.1 else 0) +
      (∑ a : U,
        if (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr a ∧ ¬D₀ u.1 x₀ ∧ ¬D₀ x₀ u.1
          then y0 x₀ * yH a else 0) =
      ∑ v : V₀, if u.1 ≠ v ∧ ¬D₀ u.1 v ∧ ¬D₀ v u.1 then y0 v else 0
    have h1 : (∑ v : {v : V₀ // v ≠ x₀},
        if (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ∧ ¬D₀ u.1 v.1 ∧ ¬D₀ v.1 u.1
          then y0 v.1 else 0) =
        ∑ v : {v : V₀ // v ≠ x₀}, if u.1 ≠ v.1 ∧ ¬D₀ u.1 v.1 ∧ ¬D₀ v.1 u.1 then y0 v.1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      have hne : (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ↔ u.1 ≠ v.1 := by
        constructor <;> intro h heq
        · exact h (congrArg Sum.inl (Subtype.ext heq))
        · exact h (congrArg Subtype.val (Sum.inl.inj heq))
      by_cases h1 : u.1 ≠ v.1 <;> by_cases h2 : D₀ u.1 v.1 <;> by_cases h3 : D₀ v.1 u.1 <;>
        simp [hne, h1, h2, h3]
    have h2 : (∑ a : U,
        if (Sum.inl u : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr a ∧ ¬D₀ u.1 x₀ ∧ ¬D₀ x₀ u.1
          then y0 x₀ * yH a else 0) =
        if u.1 ≠ x₀ ∧ ¬D₀ u.1 x₀ ∧ ¬D₀ x₀ u.1 then y0 x₀ else 0 := by
      by_cases h : ¬D₀ u.1 x₀ ∧ ¬D₀ x₀ u.1
      · simp [u.2, h, ← mul_sum, hyH_sum]
      · simp [u.2, h]
    rw [h1, h2]
    exact hsum_inl (fun v => if u.1 ≠ v ∧ ¬D₀ u.1 v ∧ ¬D₀ v u.1 then y0 v else 0)
  have hne_inr : ∀ a : U,
      nonEdgeLoad DS y (Sum.inr a) = nonEdgeLoad D₀ y0 x₀ + y0 x₀ * nonEdgeLoad H yH a := by
    intro a
    unfold nonEdgeLoad
    rw [Fintype.sum_sum_type, mul_sum]
    change (∑ v : {v : V₀ // v ≠ x₀},
        if (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ∧ ¬D₀ x₀ v.1 ∧ ¬D₀ v.1 x₀
          then y0 v.1 else 0) +
      (∑ b : U,
        if (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr b ∧ ¬H a b ∧ ¬H b a
          then y0 x₀ * yH b else 0) =
      (∑ v : V₀, if x₀ ≠ v ∧ ¬D₀ x₀ v ∧ ¬D₀ v x₀ then y0 v else 0) +
      ∑ b : U, y0 x₀ * if a ≠ b ∧ ¬H a b ∧ ¬H b a then yH b else 0
    have h1 : (∑ v : {v : V₀ // v ≠ x₀},
        if (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inl v ∧ ¬D₀ x₀ v.1 ∧ ¬D₀ v.1 x₀
          then y0 v.1 else 0) =
        ∑ v : V₀, if x₀ ≠ v ∧ ¬D₀ x₀ v ∧ ¬D₀ v x₀ then y0 v else 0 := by
      have hs := hsum_inl (fun v => if x₀ ≠ v ∧ ¬D₀ x₀ v ∧ ¬D₀ v x₀ then y0 v else 0)
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero] at hs
      rw [← hs]
      refine sum_congr rfl fun v _ => ?_
      have hne : x₀ ≠ v.1 := v.2.symm
      by_cases h2 : D₀ x₀ v.1 <;> by_cases h3 : D₀ v.1 x₀ <;> simp [hne, h2, h3]
    have h2 : (∑ b : U,
        if (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr b ∧ ¬H a b ∧ ¬H b a
          then y0 x₀ * yH b else 0) =
        ∑ b : U, y0 x₀ * if a ≠ b ∧ ¬H a b ∧ ¬H b a then yH b else 0 := by
      refine sum_congr rfl fun b _ => ?_
      have hne : (Sum.inr a : {v : V₀ // v ≠ x₀} ⊕ U) ≠ Sum.inr b ↔ a ≠ b := by
        constructor <;> intro h heq
        · exact h (congrArg Sum.inr heq)
        · exact h (Sum.inr.inj heq)
      by_cases h1 : a ≠ b <;> by_cases h2 : H a b <;> by_cases h3 : H b a <;>
        simp [hne, h1, h2, h3]
    rw [h1, h2]
  refine ⟨y, hy_nn, hsum_y, ?_, ?_⟩
  · rintro (u | a)
    · rw [hin_inl u, hne_inl u]; exact hsey0 u.1
    · rw [hin_inr a, hne_inr a]
      have h1 := hsey0 x₀
      have h2 := mul_le_mul_of_nonneg_left (hseyH a) (hy0_nn x₀)
      linarith
  · rintro (u | a)
    · change y0 u.1 + 3 * inLoad DS y (Sum.inl u) ≤ 1
      rw [hin_inl u]; exact hch0 u.1
    · change y0 x₀ * yH a + 3 * inLoad DS y (Sum.inr a) ≤ 1
      rw [hin_inr a]
      have h1 := mul_le_mul_of_nonneg_left (hchH a) (hy0_nn x₀)
      have h2 := hch0 x₀
      linarith

/-- **Direct Bridge from `StrictE` to Full Literal `CH(3)`:**
If every finite nonempty 3-free digraph admits a `StrictE` certificate, then literal `CH(3)` holds
for all `n, r > 0` with `n ≤ 3 r`. -/
theorem literal_CH3_of_strictE {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (hSE : ∀ (R : Fin n → Fin n → Prop) [DecidableRel R], IsQFree R 3 → StrictE R) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le2
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfree : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  have hf2 : IsQFree (chAdj G n) 2 := fun k hk1 hk2 => hfree k hk1 (by omega)
  obtain ⟨y, hy_nn, hy_sum, _, hch⟩ := hSE (chAdj G n) hfree
  have hsum_le : (∑ i : Fin n, (y i + 3 * inLoad (chAdj G n) y i)) ≤ n := by
    calc
      (∑ i : Fin n, (y i + 3 * inLoad (chAdj G n) y i)) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        sum_le_sum fun i _ => hch i
      _ = (n : ℝ) := by simp
  have hsum_ge : 1 + 3 * (r : ℝ) ≤ ∑ i : Fin n, (y i + 3 * inLoad (chAdj G n) y i) := by
    have h1 : (∑ i : Fin n, (y i + 3 * inLoad (chAdj G n) y i)) =
        (∑ i : Fin n, y i) + 3 * (∑ i : Fin n, (1 : ℝ) * inLoad (chAdj G n) y i) := by
      rw [sum_add_distrib, ← mul_sum]
      congr 1; congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [h1, hy_sum, sum_mul_inLoad_eq_outLoad (chAdj G n) y (fun _ => 1)]
    have h2 : (r : ℝ) ≤ ∑ i : Fin n, y i * outLoad (chAdj G n) (fun _ => 1) i := by
      calc
        (r : ℝ) = (∑ i : Fin n, y i) * (r : ℝ) := by rw [hy_sum, one_mul]
        _ = ∑ i : Fin n, y i * (r : ℝ) := by rw [sum_mul]
        _ ≤ ∑ i : Fin n, y i * outLoad (chAdj G n) (fun _ => 1) i := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hy_nn i)
          unfold outLoad
          simp only [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast ch_minOutdeg_to_finset_card hmin i
    linarith
  have hnr_real : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hnr
  linarith

end

end LeanCH.DirectCapstone
