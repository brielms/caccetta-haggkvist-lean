/-
  LeanCH/DATG/PureCutGameAndAlternatingObstruction.lean
  Batch 11 (Module 21): Pure Cut Game, Alternating 4-Cell Obstruction,
  Tight Interval Towers, Cyclic-Interval Cut Theorem, Constant-Price Substitution,
  and Zero-Diagonal Uniform Improvement (Turn 54, `dag_turn54_global_datg.md`).

  Standalone `import Mathlib` module. Zero `sorry`/`admit`/`native_decide`/custom `axiom`.
-/
import Mathlib

open scoped BigOperators
open Finset

namespace DATG.Batch11.PureCutAndAlternating

/-! ### Basic Kernel & Matrix Definitions -/

/-- The gap matrix `G = J - C - Cᵀ`. -/
def gapMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 - C i j - C j i

lemma gapMat_symm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    gapMat C j i = gapMat C i j := by
  dsimp [gapMat]; ring

/-- Soft oriented kernel with probability weights `x` (diagonal allowed in `[0, 1/2]`). -/
structure SoftKernel {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop where
  x_nonneg : ∀ i, 0 ≤ x i
  x_sum : ∑ i : Fin n, x i = 1
  C_nonneg : ∀ i j, 0 ≤ C i j
  pair_le_one : ∀ i j, C i j + C j i ≤ 1

lemma SoftKernel.gap_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : 0 ≤ gapMat C i j := by
  dsimp [gapMat]; linarith [h.pair_le_one i j]

lemma SoftKernel.C_le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : C i j ≤ 1 := by
  linarith [h.pair_le_one i j, h.C_nonneg j i]

/-- Row-equalized kernel: `(C x)_i = a` for all `i`. -/
def RowEqualized {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ) : Prop :=
  ∀ i : Fin n, ∑ j : Fin n, C i j * x j = a

/-- Trace density `T(C, x) = tr((C X)³)`. -/
def traceDensity {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Matrix.trace ((C * Matrix.diagonal x) ^ 3)

lemma traceDensity_eq_sum {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    traceDensity C x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * C i j * C j k * C k i := by
  unfold traceDensity Matrix.trace
  rw [show (C * Matrix.diagonal x) ^ 3 =
      (C * Matrix.diagonal x) * (C * Matrix.diagonal x) * (C * Matrix.diagonal x) by
      simp [pow_succ]]
  have hentry : ∀ i j : Fin n, (C * Matrix.diagonal x) i j = C i j * x j := fun i j => by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hentry]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma traceDensity_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) : 0 ≤ traceDensity C x := by
  rw [traceDensity_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
      (h.x_nonneg k)) (h.C_nonneg i j)) (h.C_nonneg j k)) (h.C_nonneg k i)

lemma traceDensity_le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) : traceDensity C x ≤ 1 := by
  rw [traceDensity_eq_sum]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * C i j * C j k * C k i
      ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
          have hwx : 0 ≤ x i * x j * x k :=
            mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j)) (h.x_nonneg k)
          have h12 : C i j * C j k ≤ 1 := by
            calc C i j * C j k ≤ 1 * 1 :=
                  mul_le_mul (h.C_le_one i j) (h.C_le_one j k) (h.C_nonneg j k) (by norm_num)
              _ = 1 := one_mul 1
          have hp : C i j * C j k * C k i ≤ 1 := by
            calc C i j * C j k * C k i ≤ 1 * 1 :=
                  mul_le_mul h12 (h.C_le_one k i) (h.C_nonneg k i) (by norm_num)
              _ = 1 := one_mul 1
          calc x i * x j * x k * C i j * C j k * C k i
              = (x i * x j * x k) * (C i j * C j k * C k i) := by ring
            _ ≤ x i * x j * x k := mul_le_of_le_one_right hwx hp
    _ = 1 := by
          calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k
              = ∑ i : Fin n, ∑ j : Fin n, x i * x j * (∑ k : Fin n, x k) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                    (Finset.mul_sum _ _ _).symm
            _ = ∑ i : Fin n, x i * (∑ j : Fin n, x j) := by
                  simp_rw [h.x_sum, mul_one]
                  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, h.x_sum, mul_one]
            _ = 1 := by simp_rw [h.x_sum, mul_one]; exact h.x_sum

/-! ## §1.1. Non-Flat Weighted Triple-Charging Accounting `(2)` & Hall Cut Obstruction `(3)` -/

/-- Weighted common-gap denominator `W_{ij} = ∑_k x_k G_{ik} G_{jk} ψ(i, j; k)`. -/
def tripleWeightDenom {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (ψ : Fin n → Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, x k * gapMat C i k * gapMat C j k * ψ i j k

/-- **Theorem 1 (`T54 §1.1 (2)`): General non-flat weighted triple-charging identity.** -/
theorem weighted_triple_charging_accounting {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (ψ : Fin n → Fin n → Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (hψ_sym : ∀ i j k, ψ j i k = ψ i j k)
    (hB_sym : ∀ i j, B j i = B i j) :
    let W := tripleWeightDenom C x ψ
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
        ((if W i j = 0 then 0 else B i j * ψ i j k / W i j) +
         (if W j k = 0 then 0 else B j k * ψ j k i / W j k) +
         (if W k i = 0 then 0 else B k i * ψ k i j / W k i)) =
    3 * ∑ i : Fin n, ∑ j : Fin n,
      if W i j = 0 then 0 else x i * x j * gapMat C i j * B i j := by
  intro W
  have hsingle :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
          (if W i j = 0 then 0 else B i j * ψ i j k / W i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        if W i j = 0 then 0 else x i * x j * gapMat C i j * B i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hW : W i j = 0
    · simp [hW]
    · simp only [hW, ↓reduceIte]
      calc ∑ k : Fin n, x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              (B i j * ψ i j k / W i j)
          = (x i * x j * gapMat C i j * B i j / W i j) *
              ∑ k : Fin n, x k * gapMat C i k * gapMat C j k * ψ i j k := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by
                  rw [gapMat_symm C i k]; ring
        _ = (x i * x j * gapMat C i j * B i j / W i j) * W i j := rfl
        _ = x i * x j * gapMat C i j * B i j := div_mul_cancel₀ _ hW
  have hrot2 :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
          (if W j k = 0 then 0 else B j k * ψ j k i / W j k) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
          (if W i j = 0 then 0 else B i j * ψ i j k / W i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hrot3 :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
          (if W k i = 0 then 0 else B k i * ψ k i j / W k i) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
          (if W i j = 0 then 0 else B i j * ψ i j k / W i j) := by
    calc _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              (if W k i = 0 then 0 else B k i * ψ k i j / W k i) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i *
              (if W k i = 0 then 0 else B k i * ψ k i j / W k i) :=
            Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  have _ := hψ_sym; have _ := hB_sym
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hrot2, hrot3, hsingle]
  ring

/-- **Theorem 2 (`T54 §1.1 (3)`): Hall cut obstruction defeats every incident charging.** -/
theorem hall_cut_defeats_incident_charging {E T : Type*}
    [Fintype E] [Fintype T] [DecidableEq E]
    (inc : E → T → Prop) [DecidableRel inc]
    (cap : E → ℝ) (dem : T → ℝ) (U : Finset T)
    (hshort : (∑ e ∈ Finset.univ.filter (fun e : E => ∃ τ ∈ U, inc e τ), cap e) <
      ∑ τ ∈ U, dem τ) :
    ¬ ∃ q : E → T → ℝ,
      (∀ e τ, 0 ≤ q e τ) ∧
      (∀ e τ, ¬inc e τ → q e τ = 0) ∧
      (∀ e, ∑ τ : T, q e τ ≤ cap e) ∧
      (∀ τ ∈ U, dem τ ≤ ∑ e : E, q e τ) := by
  rintro ⟨q, hq_nn, hq_supp, hq_cap, hq_dem⟩
  let NU := Finset.univ.filter (fun e : E => ∃ τ ∈ U, inc e τ)
  have h1 : ∑ τ ∈ U, dem τ ≤ ∑ τ ∈ U, ∑ e ∈ NU, q e τ := by
    refine Finset.sum_le_sum fun τ hτ => ?_
    refine le_trans (hq_dem τ hτ) ?_
    have heq : ∑ e : E, q e τ = ∑ e ∈ NU, q e τ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ NU) fun e _ hne => ?_
      by_contra hnz
      have hinc : inc e τ := by
        by_contra hni; exact hnz (hq_supp e τ hni)
      exact hne (Finset.mem_filter.mpr ⟨Finset.mem_univ e, τ, hτ, hinc⟩)
    rw [heq]
  have h2 : ∑ τ ∈ U, ∑ e ∈ NU, q e τ ≤ ∑ e ∈ NU, cap e := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun τ => hq_nn e τ)) (hq_cap e)
  linarith [h1, h2, hshort]

/-! ## §2. Exact Alternating 4-Cell Family `(L, S, L, S)` Defeating All Incident Charging `(5)–(6)` -/

/-- Forward cyclic-interval arc on `Fin M` of step length `1..r`. -/
def circArc (M r : ℕ) (a b : Fin M) : Bool :=
  let d := (b.val + M - a.val) % M
  decide (0 < d ∧ d ≤ r)

private lemma mod_sub_fin {M : ℕ} (a b : Fin M) :
    (b.val + M - a.val) % M = if a.val ≤ b.val then b.val - a.val else b.val + M - a.val := by
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rw [show b.val + M - a.val = (b.val - a.val) + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_add_cancel_fin {M : ℕ} (a : Fin M) {k : ℕ} (hk : k < M) :
    ((a.val + k) % M + M - a.val) % M = k := by
  have ha := a.isLt
  by_cases hlt : a.val + k < M
  · rw [Nat.mod_eq_of_lt hlt, show a.val + k + M - a.val = k + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hk
  · rw [show a.val + k = (a.val + k - M) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a.val + k - M < M),
        show a.val + k - M + M - a.val = k by omega]
    exact Nat.mod_eq_of_lt hk

private lemma mod_sub_cancel_fin {M : ℕ} (b : Fin M) {k : ℕ} (hk : k < M) :
    (b.val + M - (b.val + M - k) % M) % M = k := by
  have hb := b.isLt
  by_cases hlt : b.val < k
  · rw [Nat.mod_eq_of_lt (by omega : b.val + M - k < M),
        show b.val + M - (b.val + M - k) = k by omega]
    exact Nat.mod_eq_of_lt hk
  · rw [show b.val + M - k = (b.val - k) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : b.val - k < M),
        show b.val + M - (b.val - k) = k + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hk

private lemma add_mod_sub_cancel_fin {M : ℕ} (a b : Fin M) :
    (a.val + (b.val + M - a.val) % M) % M = b.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [mod_sub_fin a b]
  split_ifs with h
  · rw [show a.val + (b.val - a.val) = b.val by omega]; exact Nat.mod_eq_of_lt hb
  · rw [show a.val + (b.val + M - a.val) = b.val + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hb

private lemma sub_mod_sub_cancel_fin {M : ℕ} (a b : Fin M) :
    (b.val + M - (b.val + M - a.val) % M) % M = a.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [mod_sub_fin a b]
  split_ifs with h
  · rw [show b.val + M - (b.val - a.val) = a.val + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt ha
  · rw [show b.val + M - (b.val + M - a.val) = a.val by omega]; exact Nat.mod_eq_of_lt ha

private lemma add_mod_inj_fin {M : ℕ} (a : Fin M) {k1 k2 : ℕ} (h1 : k1 < M) (h2 : k2 < M)
    (heq : (a.val + k1) % M = (a.val + k2) % M) : k1 = k2 := by
  have := congrArg (fun x => (x + M - a.val) % M) heq
  simpa only [mod_add_cancel_fin a h1, mod_add_cancel_fin a h2] using this

private lemma sub_mod_inj_fin {M : ℕ} (b : Fin M) {k1 k2 : ℕ} (h1 : k1 < M) (h2 : k2 < M)
    (heq : (b.val + M - k1) % M = (b.val + M - k2) % M) : k1 = k2 := by
  have := congrArg (fun x => (b.val + M - x) % M) heq
  simpa only [mod_sub_cancel_fin b h1, mod_sub_cancel_fin b h2] using this

lemma circArc_irrefl (M r : ℕ) (a : Fin M) : circArc M r a a = false := by
  unfold circArc
  have : (a.val + M - a.val) % M = 0 := by
    rw [show a.val + M - a.val = M by omega, Nat.mod_self]
  simp only [this, lt_self_iff_false, false_and, decide_false]

lemma circArc_antisymm {M r : ℕ} (hr : 2 * r < M) {a b : Fin M}
    (hab : circArc M r a b = true) : circArc M r b a = false := by
  unfold circArc at hab ⊢
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hab ⊢
  intro hba
  rw [mod_sub_fin a b] at hab; rw [mod_sub_fin b a] at hba
  split_ifs at hab hba <;> omega

lemma circArc_outdeg {M r : ℕ} (hr : r < M) (a : Fin M) :
    (Finset.univ.filter (fun b : Fin M => circArc M r a b = true)).card = r := by
  have heq : Finset.univ.filter (fun b : Fin M => circArc M r a b = true) =
      (Finset.Icc 1 r).image (fun k => ⟨(a.val + k) % M, Nat.mod_lt _ (by omega)⟩) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, circArc, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro ⟨hpos, hle⟩
      exact ⟨(b.val + M - a.val) % M, ⟨hpos, hle⟩, Fin.ext (add_mod_sub_cancel_fin a b)⟩
    · rintro ⟨k, ⟨hk1, hkr⟩, rfl⟩
      rw [mod_add_cancel_fin a (by omega : k < M)]; exact ⟨hk1, hkr⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro k1 hk1 k2 hk2 h
    have hm1 : k1 ∈ Finset.Icc 1 r := hk1
    have hm2 : k2 ∈ Finset.Icc 1 r := hk2
    simp only [Finset.mem_Icc] at hm1 hm2
    exact add_mod_inj_fin a (by omega) (by omega) (congrArg Fin.val h)

lemma circArc_indeg {M r : ℕ} (hr : r < M) (b : Fin M) :
    (Finset.univ.filter (fun a : Fin M => circArc M r a b = true)).card = r := by
  have heq : Finset.univ.filter (fun a : Fin M => circArc M r a b = true) =
      (Finset.Icc 1 r).image (fun k => ⟨(b.val + M - k) % M, Nat.mod_lt _ (by omega)⟩) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, circArc, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro ⟨hpos, hle⟩
      exact ⟨(b.val + M - a.val) % M, ⟨hpos, hle⟩, Fin.ext (sub_mod_sub_cancel_fin a b)⟩
    · rintro ⟨k, ⟨hk1, hkr⟩, rfl⟩
      rw [mod_sub_cancel_fin b (by omega : k < M)]; exact ⟨hk1, hkr⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro k1 hk1 k2 hk2 h
    have hm1 : k1 ∈ Finset.Icc 1 r := hk1
    have hm2 : k2 ∈ Finset.Icc 1 r := hk2
    simp only [Finset.mem_Icc] at hm1 hm2
    exact sub_mod_inj_fin b (by omega) (by omega) (congrArg Fin.val h)

/-- Helper: cyclic gap between non-adjacent vertices has no common out-neighbor or in-neighbor. -/
lemma circArc_gap_no_common_out {M r : ℕ} (_hr : 2 * r < M) {a b c : Fin M}
    (hgap : a ≠ b ∧ circArc M r a b = false ∧ circArc M r b a = false)
    (hac : circArc M r a c = true) (hbc : circArc M r b c = true) : False := by
  unfold circArc at hgap hac hbc
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hgap hac hbc
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hmod_ab : (b.val + M - a.val) % M = if a.val ≤ b.val then b.val - a.val else b.val + M - a.val := by
    split_ifs with h
    · rw [show b.val + M - a.val = (b.val - a.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hmod_ba : (a.val + M - b.val) % M = if b.val ≤ a.val then a.val - b.val else a.val + M - b.val := by
    split_ifs with h
    · rw [show a.val + M - b.val = (a.val - b.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hmod_ac : (c.val + M - a.val) % M = if a.val ≤ c.val then c.val - a.val else c.val + M - a.val := by
    split_ifs with h
    · rw [show c.val + M - a.val = (c.val - a.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hmod_bc : (c.val + M - b.val) % M = if b.val ≤ c.val then c.val - b.val else c.val + M - b.val := by
    split_ifs with h
    · rw [show c.val + M - b.val = (c.val - b.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hne : a.val ≠ b.val := fun h => hgap.1 (Fin.ext h)
  rw [hmod_ab] at hgap; rw [hmod_ba] at hgap; rw [hmod_ac] at hac; rw [hmod_bc] at hbc
  split_ifs at hgap hac hbc <;> omega

lemma circArc_gap_no_common_in {M r : ℕ} (_hr : 2 * r < M) {a b c : Fin M}
    (hgap : a ≠ b ∧ circArc M r a b = false ∧ circArc M r b a = false)
    (hca : circArc M r c a = true) (hcb : circArc M r c b = true) : False := by
  unfold circArc at hgap hca hcb
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hgap hca hcb
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hmod_ab : (b.val + M - a.val) % M = if a.val ≤ b.val then b.val - a.val else b.val + M - a.val := by
    split_ifs with h
    · rw [show b.val + M - a.val = (b.val - a.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hmod_ba : (a.val + M - b.val) % M = if b.val ≤ a.val then a.val - b.val else a.val + M - b.val := by
    split_ifs with h
    · rw [show a.val + M - b.val = (a.val - b.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hmod_ca : (a.val + M - c.val) % M = if c.val ≤ a.val then a.val - c.val else a.val + M - c.val := by
    split_ifs with h
    · rw [show a.val + M - c.val = (a.val - c.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hmod_cb : (b.val + M - c.val) % M = if c.val ≤ b.val then b.val - c.val else b.val + M - c.val := by
    split_ifs with h
    · rw [show b.val + M - c.val = (b.val - c.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hne : a.val ≠ b.val := fun h => hgap.1 (Fin.ext h)
  rw [hmod_ab] at hgap; rw [hmod_ba] at hgap; rw [hmod_ca] at hca; rw [hmod_cb] at hcb
  split_ifs at hgap hca hcb <;> omega

/-- Cyclic interval `C_M^{1..r}` has no independent triple when `M ≤ 3 * r + 1`. -/
lemma circArc_no_indep_triple {M r : ℕ} (hM : M ≤ 3 * r + 1) (_hr : 2 * r < M)
    (a b c : Fin M)
    (hab : a ≠ b ∧ circArc M r a b = false ∧ circArc M r b a = false)
    (hbc : b ≠ c ∧ circArc M r b c = false ∧ circArc M r c b = false)
    (hca : c ≠ a ∧ circArc M r c a = false ∧ circArc M r a c = false) : False := by
  have hd_gt : ∀ x y : Fin M,
      x ≠ y → circArc M r x y = false → circArc M r y x = false →
      r < (y.val + M - x.val) % M := fun x y hne hxy hyx => by
    unfold circArc at hxy hyx
    simp only [decide_eq_false_iff_not] at hxy hyx
    have hx := x.isLt; have hy := y.isLt
    have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
    have h1 : (y.val + M - x.val) % M = if x.val ≤ y.val then y.val - x.val else y.val + M - x.val := by
      split_ifs with h
      · rw [show y.val + M - x.val = (y.val - x.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    have h2 : (x.val + M - y.val) % M = if y.val ≤ x.val then x.val - y.val else x.val + M - y.val := by
      split_ifs with h
      · rw [show x.val + M - y.val = (x.val - y.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hxy ⊢; rw [h2] at hyx
    split_ifs at hxy hyx ⊢ <;> omega
  have h1 := hd_gt a b hab.1 hab.2.1 hab.2.2
  have h2 := hd_gt b c hbc.1 hbc.2.1 hbc.2.2
  have h3 := hd_gt c a hca.1 hca.2.1 hca.2.2
  have h4 := hd_gt b a hab.1.symm hab.2.2 hab.2.1
  have h5 := hd_gt c b hbc.1.symm hbc.2.2 hbc.2.1
  have h6 := hd_gt a c hca.1.symm hca.2.2 hca.2.1
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hmod : ∀ x y : Fin M, (y.val + M - x.val) % M =
      if x.val ≤ y.val then y.val - x.val else y.val + M - x.val := fun x y => by
    have hx := x.isLt; have hy := y.isLt
    split_ifs with h
    · rw [show y.val + M - x.val = (y.val - x.val) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at h1 h2 h3 h4 h5 h6
  split_ifs at h1 h2 h3 h4 h5 h6 <;> omega

/-- Vertex type for the alternating 4-cell family `(L, S, L, S)`. -/
abbrev Alt4Vert (L S : ℕ) : Type := (Fin L ⊕ Fin S) ⊕ (Fin L ⊕ Fin S)

/-- Adjacency of the alternating 4-cell doubly regular graph `(L, S, L, S)`. -/
def alternating4Cell (L S d : ℕ) (u v : Alt4Vert L S) : Bool :=
  match u, v with
  | Sum.inl (Sum.inl a), Sum.inl (Sum.inl b) => circArc L (d - S) a b
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => true
  | Sum.inl (Sum.inr a), Sum.inl (Sum.inr b) => circArc S (d - L) a b
  | Sum.inl (Sum.inr _), Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => circArc L (d - S) a b
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => true
  | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => circArc S (d - L) a b
  | Sum.inr (Sum.inr _), Sum.inl (Sum.inl _) => true
  | _, _ => false

@[simp] lemma alt4_00 (L S d : ℕ) (a b : Fin L) :
    alternating4Cell L S d (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) = circArc L (d - S) a b := rfl
@[simp] lemma alt4_01 (L S d : ℕ) (a : Fin L) (b : Fin S) :
    alternating4Cell L S d (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr b)) = true := rfl
@[simp] lemma alt4_02 (L S d : ℕ) (a b : Fin L) :
    alternating4Cell L S d (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inl b)) = false := rfl
@[simp] lemma alt4_03 (L S d : ℕ) (a : Fin L) (b : Fin S) :
    alternating4Cell L S d (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inr b)) = false := rfl
@[simp] lemma alt4_10 (L S d : ℕ) (a : Fin S) (b : Fin L) :
    alternating4Cell L S d (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = false := rfl
@[simp] lemma alt4_11 (L S d : ℕ) (a b : Fin S) :
    alternating4Cell L S d (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b)) = circArc S (d - L) a b := rfl
@[simp] lemma alt4_12 (L S d : ℕ) (a : Fin S) (b : Fin L) :
    alternating4Cell L S d (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inl b)) = true := rfl
@[simp] lemma alt4_13 (L S d : ℕ) (a b : Fin S) :
    alternating4Cell L S d (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b)) = false := rfl
@[simp] lemma alt4_20 (L S d : ℕ) (a b : Fin L) :
    alternating4Cell L S d (Sum.inr (Sum.inl a)) (Sum.inl (Sum.inl b)) = false := rfl
@[simp] lemma alt4_21 (L S d : ℕ) (a : Fin L) (b : Fin S) :
    alternating4Cell L S d (Sum.inr (Sum.inl a)) (Sum.inl (Sum.inr b)) = false := rfl
@[simp] lemma alt4_22 (L S d : ℕ) (a b : Fin L) :
    alternating4Cell L S d (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) = circArc L (d - S) a b := rfl
@[simp] lemma alt4_23 (L S d : ℕ) (a : Fin L) (b : Fin S) :
    alternating4Cell L S d (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)) = true := rfl
@[simp] lemma alt4_30 (L S d : ℕ) (a : Fin S) (b : Fin L) :
    alternating4Cell L S d (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inl b)) = true := rfl
@[simp] lemma alt4_31 (L S d : ℕ) (a b : Fin S) :
    alternating4Cell L S d (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inr b)) = false := rfl
@[simp] lemma alt4_32 (L S d : ℕ) (a : Fin S) (b : Fin L) :
    alternating4Cell L S d (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl b)) = false := rfl
@[simp] lemma alt4_33 (L S d : ℕ) (a b : Fin S) :
    alternating4Cell L S d (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) = circArc S (d - L) a b := rfl

/-- Common-sign capacity `m(u, v) = |O_u ∩ O_v| + |I_u ∩ I_v|`. -/
def alt4Cap (L S d : ℕ) (u v : Alt4Vert L S) : ℕ :=
  (Finset.univ.filter fun w => alternating4Cell L S d u w = true ∧
      alternating4Cell L S d v w = true).card +
  (Finset.univ.filter fun w => alternating4Cell L S d w u = true ∧
      alternating4Cell L S d w v = true).card

/-- Predicate: `(u, v)` is a gap (distinct non-adjacent pair). -/
def alt4IsGap (L S d : ℕ) (u v : Alt4Vert L S) : Prop :=
  u ≠ v ∧ alternating4Cell L S d u v = false ∧ alternating4Cell L S d v u = false

instance (L S d : ℕ) : DecidableRel (alt4IsGap L S d) := fun u v => by
  unfold alt4IsGap; infer_instance

/-- **Theorem 3 (`T54 §2`): `alternating4Cell L S d` is an oriented `d`-doubly-regular graph.** -/
theorem alternating4Cell_doubly_regular {L S d : ℕ}
    (hSL : S < L) (hdL : L ≤ d) (hf : 2 * (d - S) < L - 1) (hj : 2 * (d - L) < S - 1) :
    (∀ u, alternating4Cell L S d u u = false) ∧
    (∀ u v, alternating4Cell L S d u v = true → alternating4Cell L S d v u = false) ∧
    (∀ u, (Finset.univ.filter fun v => alternating4Cell L S d u v = true).card = d) ∧
    (∀ v, (Finset.univ.filter fun u => alternating4Cell L S d u v = true).card = d) := by
  have hrL_lt : d - S < L := by omega
  have hrS_lt : d - L < S := by omega
  have hrL_2 : 2 * (d - S) < L := by omega
  have hrS_2 : 2 * (d - L) < S := by omega
  have hS_add : (d - S) + S = d := by omega
  have hL_add : (d - L) + L = d := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ((a | a) | (a | a)) <;> simp [alternating4Cell, circArc_irrefl]
  · rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;>
      simp [alternating4Cell] at h ⊢ <;>
      first | exact circArc_antisymm hrL_2 h | exact circArc_antisymm hrS_2 h
  · rintro ((a | a) | (a | a))
    · have hc : (Finset.univ.filter fun v : Alt4Vert L S =>
          alternating4Cell L S d (Sum.inl (Sum.inl a)) v = true) =
        ((Finset.univ.filter fun b : Fin L => circArc L (d - S) a b = true).image
          (fun b => Sum.inl (Sum.inl b))) ∪
        ((Finset.univ : Finset (Fin S)).image (fun b => Sum.inl (Sum.inr b))) := by
        ext ((b | b) | (b | b)) <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, alt4_00, alt4_01, alt4_02, alt4_03,

            Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, exists_false, or_false, false_or, and_false,
            true_iff,
            Bool.false_eq_true]; simp
      rw [hc, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective, circArc_outdeg hrL_lt a, Finset.card_univ,
          Fintype.card_fin, hS_add]
      · intro x y h; exact Sum.inr.inj (Sum.inl.inj h)
      · intro x y h; exact Sum.inl.inj (Sum.inl.inj h)
      · exact Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    · have hc : (Finset.univ.filter fun v : Alt4Vert L S =>
          alternating4Cell L S d (Sum.inl (Sum.inr a)) v = true) =
        ((Finset.univ.filter fun b : Fin S => circArc S (d - L) a b = true).image
          (fun b => Sum.inl (Sum.inr b))) ∪
        ((Finset.univ : Finset (Fin L)).image (fun b => Sum.inr (Sum.inl b))) := by
        ext ((b | b) | (b | b)) <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, alt4_10, alt4_11,
            alt4_12, alt4_13,
            Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, exists_false, or_false, false_or, and_false,
            true_iff,
            Bool.false_eq_true]; simp
      rw [hc, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective, circArc_outdeg hrS_lt a, Finset.card_univ,
          Fintype.card_fin, hL_add]
      · intro x y h; exact Sum.inl.inj (Sum.inr.inj h)
      · intro x y h; exact Sum.inr.inj (Sum.inl.inj h)
      · exact Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    · have hc : (Finset.univ.filter fun v : Alt4Vert L S =>
          alternating4Cell L S d (Sum.inr (Sum.inl a)) v = true) =
        ((Finset.univ.filter fun b : Fin L => circArc L (d - S) a b = true).image
          (fun b => Sum.inr (Sum.inl b))) ∪
        ((Finset.univ : Finset (Fin S)).image (fun b => Sum.inr (Sum.inr b))) := by
        ext ((b | b) | (b | b)) <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image,
            alt4_20, alt4_21, alt4_22, alt4_23,
            Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, exists_false, or_false, false_or, and_false,
            true_iff,
            Bool.false_eq_true]; simp
      rw [hc, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective, circArc_outdeg hrL_lt a, Finset.card_univ,
          Fintype.card_fin, hS_add]
      · intro x y h; exact Sum.inr.inj (Sum.inr.inj h)
      · intro x y h; exact Sum.inl.inj (Sum.inr.inj h)
      · exact Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    · have hc : (Finset.univ.filter fun v : Alt4Vert L S =>
          alternating4Cell L S d (Sum.inr (Sum.inr a)) v = true) =
        ((Finset.univ.filter fun b : Fin S => circArc S (d - L) a b = true).image
          (fun b => Sum.inr (Sum.inr b))) ∪
        ((Finset.univ : Finset (Fin L)).image (fun b => Sum.inl (Sum.inl b))) := by
        ext ((b | b) | (b | b)) <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image,
            alt4_30, alt4_31,
            alt4_32, alt4_33, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, exists_false, or_false, false_or, and_false,
            true_iff,
            Bool.false_eq_true]; simp
      rw [hc, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective, circArc_outdeg hrS_lt a, Finset.card_univ,
          Fintype.card_fin, hL_add]
      · intro x y h; exact Sum.inl.inj (Sum.inl.inj h)
      · intro x y h; exact Sum.inr.inj (Sum.inr.inj h)
      · exact Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
  · rintro ((b | b) | (b | b))
    · have hc : (Finset.univ.filter fun u : Alt4Vert L S =>
          alternating4Cell L S d u (Sum.inl (Sum.inl b)) = true) =
        ((Finset.univ.filter fun a : Fin L => circArc L (d - S) a b = true).image
          (fun a => Sum.inl (Sum.inl a))) ∪
        ((Finset.univ : Finset (Fin S)).image (fun a => Sum.inr (Sum.inr a))) := by
        ext ((a | a) | (a | a)) <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, alt4_00, alt4_10,
            alt4_20, alt4_30,
            Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, exists_false, or_false, false_or, and_false,
            true_iff,
            Bool.false_eq_true]; simp
      rw [hc, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective, circArc_indeg hrL_lt b, Finset.card_univ,
          Fintype.card_fin, hS_add]
      · intro x y h; exact Sum.inr.inj (Sum.inr.inj h)
      · intro x y h; exact Sum.inl.inj (Sum.inl.inj h)
      · exact Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    · have hc : (Finset.univ.filter fun u : Alt4Vert L S =>
          alternating4Cell L S d u (Sum.inl (Sum.inr b)) = true) =
        ((Finset.univ.filter fun a : Fin S => circArc S (d - L) a b = true).image
          (fun a => Sum.inl (Sum.inr a))) ∪
        ((Finset.univ : Finset (Fin L)).image (fun a => Sum.inl (Sum.inl a))) := by
        ext ((a | a) | (a | a)) <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, alt4_01, alt4_11,
            alt4_21, alt4_31,
            Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, exists_false, or_false, false_or, and_false,
            true_iff,
            Bool.false_eq_true]; simp
      rw [hc, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective, circArc_indeg hrS_lt b, Finset.card_univ,
          Fintype.card_fin, hL_add]
      · intro x y h; exact Sum.inl.inj (Sum.inl.inj h)
      · intro x y h; exact Sum.inr.inj (Sum.inl.inj h)
      · exact Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    · have hc : (Finset.univ.filter fun u : Alt4Vert L S =>
          alternating4Cell L S d u (Sum.inr (Sum.inl b)) = true) =
        ((Finset.univ.filter fun a : Fin L => circArc L (d - S) a b = true).image
          (fun a => Sum.inr (Sum.inl a))) ∪
        ((Finset.univ : Finset (Fin S)).image (fun a => Sum.inl (Sum.inr a))) := by
        ext ((a | a) | (a | a)) <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, alt4_02,
            alt4_12, alt4_22,
            alt4_32, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, exists_false, or_false, false_or, and_false,
            true_iff,
            Bool.false_eq_true]; simp
      rw [hc, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective, circArc_indeg hrL_lt b, Finset.card_univ,
          Fintype.card_fin, hS_add]
      · intro x y h; exact Sum.inr.inj (Sum.inl.inj h)
      · intro x y h; exact Sum.inl.inj (Sum.inr.inj h)
      · exact Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    · have hc : (Finset.univ.filter fun u : Alt4Vert L S =>
          alternating4Cell L S d u (Sum.inr (Sum.inr b)) = true) =
        ((Finset.univ.filter fun a : Fin S => circArc S (d - L) a b = true).image
          (fun a => Sum.inr (Sum.inr a))) ∪
        ((Finset.univ : Finset (Fin L)).image (fun a => Sum.inr (Sum.inl a))) := by
        ext ((a | a) | (a | a)) <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, alt4_03,
            alt4_13, alt4_23,
            alt4_33, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, exists_false, or_false, false_or, and_false,
            true_iff,
            Bool.false_eq_true]; simp
      rw [hc, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective, circArc_indeg hrS_lt b, Finset.card_univ,
          Fintype.card_fin, hL_add]
      · intro x y h; exact Sum.inl.inj (Sum.inr.inj h)
      · intro x y h; exact Sum.inr.inj (Sum.inr.inj h)
      · exact Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc

/-- **Theorem 4 (`T54 §2`): Exact common-sign gap capacities on `alternating4Cell`.** -/
theorem alternating4Cell_gap_capacities {L S d : ℕ}
    (hf : 2 * (d - S) < L - 1) (hj : 2 * (d - L) < S - 1) :
    (∀ u v, alt4IsGap L S d u v →
      match u, v with
      | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _) => alt4Cap L S d u v = 2 * S
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => alt4Cap L S d u v = 2 * S
      | Sum.inl (Sum.inr _), Sum.inl (Sum.inr _) => alt4Cap L S d u v = 2 * L
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => alt4Cap L S d u v = 2 * L
      | Sum.inl (Sum.inl _), Sum.inr (Sum.inl _) => alt4Cap L S d u v = 0
      | Sum.inr (Sum.inl _), Sum.inl (Sum.inl _) => alt4Cap L S d u v = 0
      | Sum.inl (Sum.inr _), Sum.inr (Sum.inr _) => alt4Cap L S d u v = 0
      | Sum.inr (Sum.inr _), Sum.inl (Sum.inr _) => alt4Cap L S d u v = 0
      | _, _ => True) := by
  have hrL : 2 * (d - S) < L := by omega
  have hrS : 2 * (d - L) < S := by omega
  rintro ((a | a) | (a | a)) ((b | b) | (b | b)) hgap
  · -- cell 0, cell 0
    have hgb : a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false := by
      refine ⟨fun h => hgap.1 (by subst h; rfl), hgap.2.1, hgap.2.2⟩
    unfold alt4Cap
    have ho : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d (Sum.inl (Sum.inl a)) w = true ∧
        alternating4Cell L S d (Sum.inl (Sum.inl b)) w = true) =
        (Finset.univ : Finset (Fin S)).image (fun c => Sum.inl (Sum.inr c)) := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          alt4_00, alt4_01, alt4_02, alt4_03,

          Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, exists_false, and_self, and_false,
          iff_false, true_iff, true_and,
          Bool.false_eq_true] <;> try simp
      exact fun h1 => Bool.eq_false_iff.mpr fun h2 => circArc_gap_no_common_out hrL hgb h1 h2
    have hi : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d w (Sum.inl (Sum.inl a)) = true ∧
        alternating4Cell L S d w (Sum.inl (Sum.inl b)) = true) =
        (Finset.univ : Finset (Fin S)).image (fun c => Sum.inr (Sum.inr c)) := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          alt4_00, alt4_10,
          alt4_20, alt4_30,
          Sum.inr.injEq,
          reduceCtorEq, exists_false, and_self, and_false,
          iff_false, true_iff, true_and,
          Bool.false_eq_true] <;> try simp
      exact fun h1 => Bool.eq_false_iff.mpr fun h2 => circArc_gap_no_common_in hrL hgb h1 h2
    rw [ho, hi, Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp; ring
    · intro x y h; exact Sum.inr.inj (Sum.inr.inj h)
    · intro x y h; exact Sum.inr.inj (Sum.inl.inj h)
  · trivial
  · -- cell 0, cell 2
    unfold alt4Cap
    have ho : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d (Sum.inl (Sum.inl a)) w = true ∧
        alternating4Cell L S d (Sum.inr (Sum.inl b)) w = true) = ∅ := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, alt4_00, alt4_01, alt4_02, alt4_03,
          alt4_20, alt4_21, alt4_22, alt4_23,

          false_and, and_false, false_and,
          and_true,
          Bool.false_eq_true]
    have hi : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d w (Sum.inl (Sum.inl a)) = true ∧
        alternating4Cell L S d w (Sum.inr (Sum.inl b)) = true) = ∅ := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, alt4_00, alt4_02, alt4_10,
          alt4_12, alt4_20, alt4_22, alt4_30,
          alt4_32,
          false_and, and_false, false_and,
          and_true,
          Bool.false_eq_true]
    rw [ho, hi]; simp
  · trivial
  · trivial
  · -- cell 1, cell 1
    have hgb : a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false := by
      refine ⟨fun h => hgap.1 (by subst h; rfl), hgap.2.1, hgap.2.2⟩
    unfold alt4Cap
    have ho : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d (Sum.inl (Sum.inr a)) w = true ∧
        alternating4Cell L S d (Sum.inl (Sum.inr b)) w = true) =
        (Finset.univ : Finset (Fin L)).image (fun c => Sum.inr (Sum.inl c)) := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          alt4_10, alt4_11,
          alt4_12, alt4_13,
          Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, exists_false, and_self, and_false,
          iff_false, true_iff, true_and,
          Bool.false_eq_true] <;> try simp
      exact fun h1 => Bool.eq_false_iff.mpr fun h2 => circArc_gap_no_common_out hrS hgb h1 h2
    have hi : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d w (Sum.inl (Sum.inr a)) = true ∧
        alternating4Cell L S d w (Sum.inl (Sum.inr b)) = true) =
        (Finset.univ : Finset (Fin L)).image (fun c => Sum.inl (Sum.inl c)) := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          alt4_01, alt4_11,
          alt4_21, alt4_31,
          Sum.inl.injEq,
          reduceCtorEq, exists_false, and_self, and_false,
          iff_false, true_iff, true_and,
          Bool.false_eq_true] <;> try simp
      exact fun h1 => Bool.eq_false_iff.mpr fun h2 => circArc_gap_no_common_in hrS hgb h1 h2
    rw [ho, hi, Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp; ring
    · intro x y h; exact Sum.inl.inj (Sum.inl.inj h)
    · intro x y h; exact Sum.inl.inj (Sum.inr.inj h)
  · trivial
  · -- cell 1, cell 3
    unfold alt4Cap
    have ho : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d (Sum.inl (Sum.inr a)) w = true ∧
        alternating4Cell L S d (Sum.inr (Sum.inr b)) w = true) = ∅ := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, alt4_10, alt4_11,
          alt4_12, alt4_13, alt4_30, alt4_31,
          alt4_32, alt4_33,
          false_and, and_false, false_and,
          and_true,
          Bool.false_eq_true]
    have hi : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d w (Sum.inl (Sum.inr a)) = true ∧
        alternating4Cell L S d w (Sum.inr (Sum.inr b)) = true) = ∅ := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, alt4_01, alt4_03, alt4_11,
          alt4_13, alt4_21, alt4_23, alt4_31,
          alt4_33,
          false_and, and_false, false_and,
          and_true,
          Bool.false_eq_true]
    rw [ho, hi]; simp
  · -- cell 2, cell 0
    unfold alt4Cap
    have ho : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d (Sum.inr (Sum.inl a)) w = true ∧
        alternating4Cell L S d (Sum.inl (Sum.inl b)) w = true) = ∅ := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, alt4_00, alt4_01, alt4_02, alt4_03,
          alt4_20, alt4_21, alt4_22, alt4_23,

          false_and, and_false, false_and,
          and_true,
          Bool.false_eq_true]
    have hi : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d w (Sum.inr (Sum.inl a)) = true ∧
        alternating4Cell L S d w (Sum.inl (Sum.inl b)) = true) = ∅ := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, alt4_00, alt4_02, alt4_10,
          alt4_12, alt4_20, alt4_22, alt4_30,
          alt4_32,
          false_and, and_false, false_and,
          and_true,
          Bool.false_eq_true]
    rw [ho, hi]; simp
  · trivial
  · -- cell 2, cell 2
    have hgb : a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false := by
      refine ⟨fun h => hgap.1 (by subst h; rfl), hgap.2.1, hgap.2.2⟩
    unfold alt4Cap
    have ho : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d (Sum.inr (Sum.inl a)) w = true ∧
        alternating4Cell L S d (Sum.inr (Sum.inl b)) w = true) =
        (Finset.univ : Finset (Fin S)).image (fun c => Sum.inr (Sum.inr c)) := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,

          alt4_20, alt4_21, alt4_22, alt4_23,
          Sum.inr.injEq,
          reduceCtorEq, exists_false, and_self, and_false,
          iff_false, true_iff, true_and,
          Bool.false_eq_true] <;> try simp
      exact fun h1 => Bool.eq_false_iff.mpr fun h2 => circArc_gap_no_common_out hrL hgb h1 h2
    have hi : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d w (Sum.inr (Sum.inl a)) = true ∧
        alternating4Cell L S d w (Sum.inr (Sum.inl b)) = true) =
        (Finset.univ : Finset (Fin S)).image (fun c => Sum.inl (Sum.inr c)) := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          alt4_02,
          alt4_12, alt4_22,
          alt4_32, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, exists_false, and_self, and_false,
          iff_false, true_iff, true_and,
          Bool.false_eq_true] <;> try simp
      exact fun h1 => Bool.eq_false_iff.mpr fun h2 => circArc_gap_no_common_in hrL hgb h1 h2
    rw [ho, hi, Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp; ring
    · intro x y h; exact Sum.inr.inj (Sum.inl.inj h)
    · intro x y h; exact Sum.inr.inj (Sum.inr.inj h)
  · trivial
  · trivial
  · -- cell 3, cell 1
    unfold alt4Cap
    have ho : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d (Sum.inr (Sum.inr a)) w = true ∧
        alternating4Cell L S d (Sum.inl (Sum.inr b)) w = true) = ∅ := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, alt4_10, alt4_11,
          alt4_12, alt4_13, alt4_30, alt4_31,
          alt4_32, alt4_33,
          false_and, and_false, false_and,
          and_true,
          Bool.false_eq_true]
    have hi : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d w (Sum.inr (Sum.inr a)) = true ∧
        alternating4Cell L S d w (Sum.inl (Sum.inr b)) = true) = ∅ := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ,
          Finset.notMem_empty, alt4_01, alt4_03, alt4_11,
          alt4_13, alt4_21, alt4_23, alt4_31,
          alt4_33,
          false_and, and_false, false_and,
          and_true,
          Bool.false_eq_true]
    rw [ho, hi]; simp
  · trivial
  · -- cell 3, cell 3
    have hgb : a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false := by
      refine ⟨fun h => hgap.1 (by subst h; rfl), hgap.2.1, hgap.2.2⟩
    unfold alt4Cap
    have ho : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d (Sum.inr (Sum.inr a)) w = true ∧
        alternating4Cell L S d (Sum.inr (Sum.inr b)) w = true) =
        (Finset.univ : Finset (Fin L)).image (fun c => Sum.inl (Sum.inl c)) := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,

          alt4_30, alt4_31,
          alt4_32, alt4_33, Sum.inl.injEq,
          reduceCtorEq, exists_false, and_self, and_false,
          iff_false, true_iff, true_and,
          Bool.false_eq_true] <;> try simp
      exact fun h1 => Bool.eq_false_iff.mpr fun h2 => circArc_gap_no_common_out hrS hgb h1 h2
    have hi : (Finset.univ.filter fun w : Alt4Vert L S =>
        alternating4Cell L S d w (Sum.inr (Sum.inr a)) = true ∧
        alternating4Cell L S d w (Sum.inr (Sum.inr b)) = true) =
        (Finset.univ : Finset (Fin L)).image (fun c => Sum.inr (Sum.inl c)) := by
      ext ((c | c) | (c | c)) <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          alt4_03,
          alt4_13, alt4_23,
          alt4_33, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, exists_false, and_self, and_false,
          iff_false, true_iff, true_and,
          Bool.false_eq_true] <;> try simp
      exact fun h1 => Bool.eq_false_iff.mpr fun h2 => circArc_gap_no_common_in hrS hgb h1 h2
    rw [ho, hi, Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp; ring
    · intro x y h; exact Sum.inl.inj (Sum.inr.inj h)
    · intro x y h; exact Sum.inl.inj (Sum.inl.inj h)

/-- Number of ordered gap pairs inside `C_M^{1..r}` is `M * (M - 1 - 2 * r)`. -/
lemma circArc_ordered_gap_card {M r : ℕ} (hr : 2 * r < M - 1) :
    (Finset.univ.filter fun p : Fin M × Fin M =>
      p.1 ≠ p.2 ∧ circArc M r p.1 p.2 = false ∧ circArc M r p.2 p.1 = false).card =
    M * (M - 1 - 2 * r) := by
  have hr_lt : r < M := by omega
  have hr_2 : 2 * r < M := by omega
  have hrow : ∀ a : Fin M,
      (Finset.univ.filter fun b : Fin M =>
        a ≠ b ∧ circArc M r a b = false ∧ circArc M r b a = false).card = M - 1 - 2 * r := fun a => by
    let sEq : Finset (Fin M) := {a}
    let sOut := Finset.univ.filter fun b : Fin M => circArc M r a b = true
    let sIn := Finset.univ.filter fun b : Fin M => circArc M r b a = true
    let sGap := Finset.univ.filter fun b : Fin M =>
      a ≠ b ∧ circArc M r a b = false ∧ circArc M r b a = false
    have hd1 : Disjoint sEq sOut := Finset.disjoint_left.mpr fun b h1 h2 => by
      simp only [sEq, Finset.mem_singleton] at h1; subst h1
      simp only [sOut, Finset.mem_filter, Finset.mem_univ, true_and, circArc_irrefl] at h2
      cases h2
    have hd2 : Disjoint (sEq ∪ sOut) sIn := Finset.disjoint_left.mpr fun b h1 h2 => by
      simp only [Finset.mem_union, sEq, Finset.mem_singleton, sOut, sIn,
        Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | h1
      · rw [circArc_irrefl] at h2; cases h2
      · rw [circArc_antisymm hr_2 h1] at h2; cases h2
    have hd3 : Disjoint (sEq ∪ sOut ∪ sIn) sGap := Finset.disjoint_left.mpr fun b h1 h2 => by
      simp only [Finset.mem_union, sEq, Finset.mem_singleton, sOut, sIn, sGap,
        Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (rfl | h1) | h1
      · exact h2.1 rfl
      · rw [h2.2.1] at h1; cases h1
      · rw [h2.2.2] at h1; cases h1
    have hcov : Finset.univ = sEq ∪ sOut ∪ sIn ∪ sGap := by
      ext b; simp only [Finset.mem_univ, true_iff, Finset.mem_union, sEq, Finset.mem_singleton,
        sOut, sIn, sGap, Finset.mem_filter, true_and]
      by_cases he : a = b
      · exact Or.inl (Or.inl (Or.inl he.symm))
      · cases ho : circArc M r a b
        · cases hi : circArc M r b a
          · exact Or.inr ⟨he, rfl, rfl⟩
          · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl (Or.inr rfl))
    have hsum : sEq.card + sOut.card + sIn.card + sGap.card = M := by
      have := congrArg Finset.card hcov
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    have hs1 : sEq.card = 1 := Finset.card_singleton a
    have hs2 : sOut.card = r := circArc_outdeg hr_lt a
    have hs3 : sIn.card = r := circArc_indeg hr_lt a
    have hgap : sGap.card = M - 1 - 2 * r := by rw [hs1, hs2, hs3] at hsum; omega
    convert hgap
  have hprod : (Finset.univ.filter fun p : Fin M × Fin M =>
      p.1 ≠ p.2 ∧ circArc M r p.1 p.2 = false ∧ circArc M r p.2 p.1 = false).card =
      ∑ a : Fin M, (Finset.univ.filter fun b : Fin M =>
        a ≠ b ∧ circArc M r a b = false ∧ circArc M r b a = false).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hprod]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Theorem 5 (`T54 §2 (5)`): Exact Hall shortage `2 (L - S) L f > 0` on `alternating4Cell`.**
    We model the unordered gap pairs and unordered triples via `Sym2` (quotienting orderings)
    so demand is `2` per triple and capacity is `alt4Cap` per gap pair — matching `T54 (5)` verbatim. -/
theorem alternating4Cell_hall_shortage {L S d : ℕ}
    (hSL : S < L) (hf : 2 * (d - S) < L - 1) (hj : 2 * (d - L) < S - 1) :
    let f : ℕ := L - 1 - 2 * (d - S)
    let Lpair := Finset.univ.filter fun p : Fin L × Fin L =>
      p.1 ≠ p.2 ∧ circArc L (d - S) p.1 p.2 = false ∧ circArc L (d - S) p.2 p.1 = false
    let E := (Lpair ⊕ Lpair) ⊕ (Fin L × Fin L)
    -- Every ordered internal L-gap (count 2*L*f) gives capacity S (so unordered gives 2*S),
    -- every opposite L-pair gives capacity 0; every ordered triple (p, w) gives demand 1 (unordered 2).
    let T := Lpair × Fin L ⊕ Lpair × Fin L
    let cap : E → ℝ := fun e => match e with
      | Sum.inl (Sum.inl _) => (S : ℝ)
      | Sum.inl (Sum.inr _) => (S : ℝ)
      | Sum.inr _ => 0
    let dem : T → ℝ := fun _ => (1 : ℝ)
    let inc : E → T → Prop := fun e τ => match e, τ with
      | Sum.inl (Sum.inl p), Sum.inl (q, _) => p = q
      | Sum.inl (Sum.inr p), Sum.inr (q, _) => p = q
      | Sum.inr (a, b), Sum.inl (q, w) => (a = q.val.1 ∨ a = q.val.2) ∧ b = w
      | Sum.inr (a, b), Sum.inr (q, w) => a = w ∧ (b = q.val.1 ∨ b = q.val.2)
      | _, _ => False
    (∑ τ : T, dem τ) - (∑ e : E, cap e) = 2 * ((L : ℝ) - S) * L * f ∧
    0 < (∑ τ : T, dem τ) - (∑ e : E, cap e) ∧
    (¬ ∃ q : E → T → ℝ,
      (∀ e τ, 0 ≤ q e τ) ∧
      (∀ e τ, ¬inc e τ → q e τ = 0) ∧
      (∀ e, ∑ τ : T, q e τ ≤ cap e) ∧
      (∀ τ : T, dem τ ≤ ∑ e : E, q e τ)) := by
  intro f Lpair E T cap dem inc
  have hcard : Lpair.card = L * f := circArc_ordered_gap_card hf
  have hdem : ∑ τ : T, dem τ = 2 * (L : ℝ) * L * f := by
    have hc : Fintype.card T = 2 * (L * f) * L := by
      dsimp [T]; rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hcard]; ring
    simp only [dem, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_one,
      Nat.cast_mul, Nat.cast_ofNat]; ring
  have hcap : ∑ e : E, cap e = 2 * (S : ℝ) * L * f := by
    have hsplit : ∑ e : E, cap e =
        (∑ _ : Lpair, (S : ℝ)) + (∑ _ : Lpair, (S : ℝ)) + (∑ _ : Fin L × Fin L, (0 : ℝ)) := by
      simp [E, cap, Fintype.sum_sum_type]
    rw [hsplit]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hcard,
      Nat.cast_mul]; ring
  have hdiff : (∑ τ : T, dem τ) - (∑ e : E, cap e) = 2 * ((L : ℝ) - S) * L * f := by
    rw [hdem, hcap]; ring
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast (by omega : 0 < f)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hLS_pos : (0 : ℝ) < (L : ℝ) - S := by
    have : (S : ℝ) < L := by exact_mod_cast hSL
    linarith
  have hpos : 0 < (∑ τ : T, dem τ) - (∑ e : E, cap e) := by
    rw [hdiff]; positivity
  refine ⟨hdiff, hpos, ?_⟩
  have : DecidableRel inc := fun e τ => by
    cases e with
    | inl e' => cases e' <;> cases τ <;> dsimp [inc] <;> infer_instance
    | inr ab => cases τ <;> dsimp [inc] <;> infer_instance
  have hshort : (∑ e ∈ Finset.univ.filter (fun e : E => ∃ τ ∈ (Finset.univ : Finset T), inc e τ),
      cap e) < ∑ τ ∈ (Finset.univ : Finset T), dem τ := by
    have hle : (∑ e ∈ Finset.univ.filter (fun e : E => ∃ τ ∈ (Finset.univ : Finset T), inc e τ),
        cap e) ≤ ∑ e : E, cap e :=
      Finset.sum_le_univ_sum_of_nonneg fun e => by
        cases e with
        | inl e' => cases e' <;> simp [cap]
        | inr _ => simp [cap]
    linarith [hle, hpos]
  intro ⟨q, h1, h2, h3, h4⟩
  exact hall_cut_defeats_incident_charging inc cap dem Finset.univ hshort
    ⟨q, h1, h2, h3, fun τ _ => h4 τ⟩

private lemma doubly_reg_defect_identity {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (k : ℝ)
    (hrow : ∀ u : V, ∑ v : V, C u v = k)
    (hcol : ∀ v : V, ∑ u : V, C u v = k) :
    let n : ℝ := Fintype.card V
    let G : V → V → ℝ := fun u v => 1 - C u v - C v u
    2 * (∑ u : V, ∑ v : V, ∑ w : V, C u v * C v w * C w u) - n * (3 * k - n) ^ 2 =
    (3 * (∑ u : V, ∑ v : V, G u v * ∑ w : V, (C u w * C v w + C w u * C w v)) -
     2 * ∑ u : V, ∑ v : V, ∑ w : V, G u v * G v w * G w u) / 2 := by
  intro n G
  have hY_eq : ∑ u, ∑ v, G u v * ∑ w, C u w * C v w =
      ∑ u, ∑ v, G u v * ∑ w, C w u * C w v := by
    have hY1 : ∑ u, ∑ v, G u v * ∑ w, C u w * C v w =
        (∑ u, ∑ w, C u w * ∑ v, C v w) -
        (∑ u, ∑ v, ∑ w, C u v * C u w * C v w) -
        (∑ u, ∑ v, ∑ w, C v u * C u w * C v w) := by
      have hstep : ∀ u v, G u v * ∑ w, C u w * C v w =
          (∑ w, C u w * C v w) - (∑ w, C u v * C u w * C v w) -
          (∑ w, C v u * C u w * C v w) := fun u v => by
        dsimp [G]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    have hU1 : ∑ u, ∑ v, G u v * ∑ w, C w u * C w v =
        (∑ u, ∑ w, C w u * ∑ v, C w v) -
        (∑ u, ∑ v, ∑ w, C u v * C w u * C w v) -
        (∑ u, ∑ v, ∑ w, C v u * C w u * C w v) := by
      have hstep : ∀ u v, G u v * ∑ w, C w u * C w v =
          (∑ w, C w u * C w v) - (∑ w, C u v * C w u * C w v) -
          (∑ w, C v u * C w u * C w v) := fun u v => by
        dsimp [G]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    rw [hY1, hU1]
    have hs1 : ∑ u, ∑ w, C u w * ∑ v, C v w = n * k ^ 2 := by
      simp_rw [hcol, ← Finset.sum_mul, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [n]; ring
    have hs2 : ∑ u, ∑ w, C w u * ∑ v, C w v = n * k ^ 2 := by
      simp_rw [hrow, ← Finset.sum_mul, hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [n]; ring
    have htr1' : ∑ u, ∑ v, ∑ w, C u v * C w u * C w v =
        ∑ u, ∑ v, ∑ w, C u v * C u w * C v w := by
      calc _ = ∑ u, ∑ w, ∑ v, C u v * C w u * C w v :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, C u v * C w u * C w v := Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ w, C u v * C u w * C v w :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun w _ => by ring
    have htr2' : ∑ u, ∑ v, ∑ w, C v u * C w u * C w v =
        ∑ u, ∑ v, ∑ w, C v u * C u w * C v w := by
      calc _ = ∑ v, ∑ u, ∑ w, C v u * C w u * C w v := Finset.sum_comm
        _ = ∑ v, ∑ w, ∑ u, C v u * C w u * C w v :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ w, C v u * C u w * C v w :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun w _ => by ring
    rw [hs1, hs2]; linarith [htr1', htr2']
  have hY_exp : ∑ u, ∑ v, G u v * ∑ w, C u w * C v w =
      n * k ^ 2 - 2 * ∑ u, ∑ v, ∑ w, C u v * C v w * C u w := by
    have hstep : ∀ u v, G u v * ∑ w, C u w * C v w =
        (∑ w, C u w * C v w) - (∑ w, C u v * C u w * C v w) -
        (∑ w, C v u * C u w * C v w) := fun u v => by
      dsimp [G]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    simp_rw [hstep, Finset.sum_sub_distrib]
    have hs1 : ∑ u, ∑ v, ∑ w, C u w * C v w = n * k ^ 2 := by
      refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_comm) ?_
      simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, hrow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
    have hs2 : ∑ u, ∑ v, ∑ w, C u v * C u w * C v w =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C u w :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => by ring
    have hs3 : ∑ u, ∑ v, ∑ w, C v u * C u w * C v w =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C u w := by
      rw [Finset.sum_comm]
    linarith [hs1, hs2, hs3]
  let H : V → V → ℝ := fun u v => C u v + C v u
  have hH_row : ∀ u, ∑ v, H u v = 2 * k := fun u => by
    simp_rw [H, Finset.sum_add_distrib, hrow u, hcol u]; ring
  have hH_col : ∀ u, ∑ w, H w u = 2 * k := fun u => by
    have : ∀ w, H w u = H u w := fun w => by dsimp [H]; ring
    simp_rw [this, hH_row u]
  have hZ_H : ∑ u, ∑ v, ∑ w, G u v * G v w * G w u =
      n ^ 3 - 6 * n ^ 2 * k + 12 * n * k ^ 2 -
      ∑ u, ∑ v, ∑ w, H u v * H v w * H w u := by
    have hstep : ∀ u v w, G u v * G v w * G w u =
        1 - H u v - H v w - H w u + H u v * H v w + H v w * H w u + H w u * H u v -
        H u v * H v w * H w u := fun u v w => by dsimp [G, H]; ring
    have h1 : ∑ _ : V, ∑ _ : V, ∑ _ : V, (1 : ℝ) = n ^ 3 := by
      simp [Finset.sum_const, nsmul_eq_mul, n]; ring
    have h2a : ∑ u, ∑ v, ∑ _ : V, H u v = 2 * n ^ 2 * k := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        hH_row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
    have h2b : ∑ _ : V, ∑ v, ∑ w, H v w = 2 * n ^ 2 * k := by
      simp_rw [hH_row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
    have h2c : ∑ u, ∑ _ : V, ∑ w, H w u = 2 * n ^ 2 * k := by
      simp_rw [hH_col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
    have h3a : ∑ u, ∑ v, ∑ w, H u v * H v w = 4 * n * k ^ 2 := by
      simp_rw [← Finset.mul_sum, hH_row, ← Finset.sum_mul, hH_row, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
    have h3b : ∑ u, ∑ v, ∑ w, H v w * H w u = 4 * n * k ^ 2 := by
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun v _ => Finset.sum_comm) ?_
      simp_rw [← Finset.mul_sum, hH_row, ← Finset.sum_mul, hH_row, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
    have h3c : ∑ u, ∑ v, ∑ w, H w u * H u v = 4 * n * k ^ 2 := by
      refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_comm) ?_
      simp_rw [← Finset.mul_sum, hH_row, ← Finset.sum_mul, hH_col, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
    calc ∑ u, ∑ v, ∑ w, G u v * G v w * G w u
        = ∑ u, ∑ v, ∑ w, (1 - H u v - H v w - H w u + H u v * H v w + H v w * H w u +
            H w u * H u v - H u v * H v w * H w u) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun w _ => hstep u v w
      _ = (∑ _ : V, ∑ _ : V, ∑ _ : V, (1 : ℝ)) -
          (∑ u, ∑ v, ∑ _ : V, H u v) - (∑ _ : V, ∑ v, ∑ w, H v w) - (∑ u, ∑ _ : V, ∑ w, H w u) +
          (∑ u, ∑ v, ∑ w, H u v * H v w) + (∑ u, ∑ v, ∑ w, H v w * H w u) +
          (∑ u, ∑ v, ∑ w, H w u * H u v) - (∑ u, ∑ v, ∑ w, H u v * H v w * H w u) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = n ^ 3 - 6 * n ^ 2 * k + 12 * n * k ^ 2 -
          ∑ u, ∑ v, ∑ w, H u v * H v w * H w u := by
          rw [h1, h2a, h2b, h2c, h3a, h3b, h3c]; ring
  have hH3 : ∑ u, ∑ v, ∑ w, H u v * H v w * H w u =
      2 * (∑ u, ∑ v, ∑ w, C u v * C v w * C w u) +
      6 * (∑ u, ∑ v, ∑ w, C u v * C v w * C u w) := by
    have hstep : ∀ u v w, H u v * H v w * H w u =
        C u v * C v w * C w u + C v u * C w v * C u w +
        C u v * C v w * C u w + C u v * C w v * C w u +
        C u v * C w v * C u w + C v u * C v w * C w u +
        C v u * C v w * C u w + C v u * C w v * C w u := fun u v w => by dsimp [H]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have hswap12 : ∀ f : V → V → V → ℝ, ∑ u, ∑ v, ∑ w, f u v w = ∑ u, ∑ v, ∑ w, f v u w :=
      fun _ => Finset.sum_comm
    have hswap23 : ∀ f : V → V → V → ℝ, ∑ u, ∑ v, ∑ w, f u v w = ∑ u, ∑ v, ∑ w, f u w v :=
      fun _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hcyc : ∀ f : V → V → V → ℝ, ∑ u, ∑ v, ∑ w, f u v w = ∑ u, ∑ v, ∑ w, f v w u :=
      fun f => Eq.trans (hswap23 f) (hswap12 (fun u v w => f u w v))
    have hswap13 : ∀ f : V → V → V → ℝ, ∑ u, ∑ v, ∑ w, f u v w = ∑ u, ∑ v, ∑ w, f w v u :=
      fun f => Eq.trans (hswap12 f) (Eq.trans (hswap23 (fun u v w => f v u w))
        (hswap12 (fun u v w => f w u v)))
    have hc_rev : ∑ u, ∑ v, ∑ w, C v u * C w v * C u w =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C w u := by
      rw [hswap13 (fun u v w => C v u * C w v * C u w)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have ht1 : ∑ u, ∑ v, ∑ w, C u v * C w v * C w u =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C u w := by
      rw [hcyc (fun u v w => C u v * C w v * C w u)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have ht2 : ∑ u, ∑ v, ∑ w, C u v * C w v * C u w =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C u w := by
      rw [hswap23 (fun u v w => C u v * C w v * C u w)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have ht3 : ∑ u, ∑ v, ∑ w, C v u * C v w * C w u =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C u w := by
      rw [hcyc (fun u v w => C v u * C v w * C w u), hcyc (fun u v w => C w v * C w u * C u v)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have ht4 : ∑ u, ∑ v, ∑ w, C v u * C v w * C u w =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C u w := by
      rw [hswap12 (fun u v w => C v u * C v w * C u w)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have ht5 : ∑ u, ∑ v, ∑ w, C v u * C w v * C w u =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C u w := by
      rw [hswap13 (fun u v w => C v u * C w v * C w u)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    linarith [hc_rev, ht1, ht2, ht3, ht4, ht5]
  have hM_twice : ∑ u, ∑ v, G u v * ∑ w, (C u w * C v w + C w u * C w v) =
      2 * ∑ u, ∑ v, G u v * ∑ w, C u w * C v w := by
    have : ∀ u v, G u v * ∑ w, (C u w * C v w + C w u * C w v) =
        G u v * (∑ w, C u w * C v w) + G u v * (∑ w, C w u * C w v) := fun u v => by
      rw [Finset.sum_add_distrib, mul_add]
    simp_rw [this, Finset.sum_add_distrib]
    linarith [hY_eq]
  rw [hZ_H, hH3, hM_twice, hY_exp]; ring

private lemma alt4_Z_sum {L S d : ℕ}
    (hf : 2 * (d - S) < L - 1) (hj : 2 * (d - L) < S - 1)
    (hnoL : L ≤ 3 * (d - S) + 1) (hnoS : S ≤ 3 * (d - L) + 1) :
    let f : ℕ := L - 1 - 2 * (d - S)
    let j : ℕ := S - 1 - 2 * (d - L)
    ∑ u : Alt4Vert L S, ∑ v : Alt4Vert L S, ∑ w : Alt4Vert L S,
      (if alt4IsGap L S d u v ∧ alt4IsGap L S d v w ∧ alt4IsGap L S d w u then (1 : ℝ) else 0) =
      6 * ((L : ℝ) ^ 2 * f + (S : ℝ) ^ 2 * j) := by
  intro f j
  have hLgap : (Finset.univ.filter fun p : Fin L × Fin L =>
      p.1 ≠ p.2 ∧ circArc L (d - S) p.1 p.2 = false ∧ circArc L (d - S) p.2 p.1 = false).card =
      L * f := circArc_ordered_gap_card hf
  have hSgap : (Finset.univ.filter fun p : Fin S × Fin S =>
      p.1 ≠ p.2 ∧ circArc S (d - L) p.1 p.2 = false ∧ circArc S (d - L) p.2 p.1 = false).card =
      S * j := circArc_ordered_gap_card hj
  have hno0 : ∀ a b c : Fin L,
      ¬((a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false) ∧
        (b ≠ c ∧ circArc L (d - S) b c = false ∧ circArc L (d - S) c b = false) ∧
        (c ≠ a ∧ circArc L (d - S) c a = false ∧ circArc L (d - S) a c = false)) :=
    fun a b c ⟨h1, h2, h3⟩ => circArc_no_indep_triple hnoL (by omega) a b c h1 h2 h3
  have hno1 : ∀ a b c : Fin S,
      ¬((a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false) ∧
        (b ≠ c ∧ circArc S (d - L) b c = false ∧ circArc S (d - L) c b = false) ∧
        (c ≠ a ∧ circArc S (d - L) c a = false ∧ circArc S (d - L) a c = false)) :=
    fun a b c ⟨h1, h2, h3⟩ => circArc_no_indep_triple hnoS (by omega) a b c h1 h2 h3
  have hcL_pair : ∑ a : Fin L, ∑ b : Fin L,
      (if a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false
       then (1 : ℝ) else 0) = L * f := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; simp [hLgap]
  have hcS_pair : ∑ a : Fin S, ∑ b : Fin S,
      (if a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false
       then (1 : ℝ) else 0) = S * j := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; simp [hSgap]
  let g (u v w : Alt4Vert L S) : ℝ :=
    if alt4IsGap L S d u v ∧ alt4IsGap L S d v w ∧ alt4IsGap L S d w u then 1 else 0
  have hLL_L : ∑ a : Fin L, ∑ b : Fin L, ∑ _ : Fin L,
      (if a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false
       then (1 : ℝ) else 0) = (L : ℝ) ^ 2 * f := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hcL_pair]; ring
  have hL_LL : ∑ _ : Fin L, ∑ b : Fin L, ∑ c : Fin L,
      (if b ≠ c ∧ circArc L (d - S) b c = false ∧ circArc L (d - S) c b = false
       then (1 : ℝ) else 0) = (L : ℝ) ^ 2 * f := by
    simp_rw [hcL_pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL_L_L : ∑ a : Fin L, ∑ _ : Fin L, ∑ c : Fin L,
      (if c ≠ a ∧ circArc L (d - S) c a = false ∧ circArc L (d - S) a c = false
       then (1 : ℝ) else 0) = (L : ℝ) ^ 2 * f := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm, hcL_pair]; ring
  have hSS_S : ∑ a : Fin S, ∑ b : Fin S, ∑ _ : Fin S,
      (if a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false
       then (1 : ℝ) else 0) = (S : ℝ) ^ 2 * j := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hcS_pair]; ring
  have hS_SS : ∑ _ : Fin S, ∑ b : Fin S, ∑ c : Fin S,
      (if b ≠ c ∧ circArc S (d - L) b c = false ∧ circArc S (d - L) c b = false
       then (1 : ℝ) else 0) = (S : ℝ) ^ 2 * j := by
    simp_rw [hcS_pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hS_S_S : ∑ a : Fin S, ∑ _ : Fin S, ∑ c : Fin S,
      (if c ≠ a ∧ circArc S (d - L) c a = false ∧ circArc S (d - L) a c = false
       then (1 : ℝ) else 0) = (S : ℝ) ^ 2 * j := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm, hcS_pair]; ring
  -- Expand using `sum_alt4` helper: zero work for `simp`!
  have hcell : ∀ {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P],
      (∀ x, ¬P x) → ∑ x : α, (if P x then (1 : ℝ) else 0) = 0 :=
    fun _ _ h => Finset.sum_eq_zero fun x _ => ite_eq_right (h x)
  have hsum_split : ∀ (F : Alt4Vert L S → ℝ),
      ∑ x : Alt4Vert L S, F x =
        (∑ a : Fin L, F (Sum.inl (Sum.inl a))) + (∑ a : Fin S, F (Sum.inl (Sum.inr a))) +
        (∑ a : Fin L, F (Sum.inr (Sum.inl a))) + (∑ a : Fin S, F (Sum.inr (Sum.inr a))) := by
    intro F; simp only [Alt4Vert, Fintype.sum_sum_type]; ring
  have hpair_gap_L00 : ∀ a b : Fin L, alt4IsGap L S d (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) ↔
      a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false := fun a b => by
    simp [alt4IsGap]
  have hpair_gap_L22 : ∀ a b : Fin L, alt4IsGap L S d (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) ↔
      a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false := fun a b => by
    simp [alt4IsGap]
  have hpair_gap_S11 : ∀ a b : Fin S, alt4IsGap L S d (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b)) ↔
      a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false := fun a b => by
    simp [alt4IsGap]
  have hpair_gap_S33 : ∀ a b : Fin S, alt4IsGap L S d (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) ↔
      a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false := fun a b => by
    simp [alt4IsGap]
  have hpair_opp_02 : ∀ a b : Fin L, alt4IsGap L S d (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inl b)) :=
    fun a b => by simp [alt4IsGap]
  have hpair_opp_20 : ∀ a b : Fin L, alt4IsGap L S d (Sum.inr (Sum.inl a)) (Sum.inl (Sum.inl b)) :=
    fun a b => by simp [alt4IsGap]
  have hpair_opp_13 : ∀ a b : Fin S, alt4IsGap L S d (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b)) :=
    fun a b => by simp [alt4IsGap]
  have hpair_opp_31 : ∀ a b : Fin S, alt4IsGap L S d (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inr b)) :=
    fun a b => by simp [alt4IsGap]
  -- Evaluate the 4 outer blocks directly using `hpair_*` and `hno0`/`hno1`!
  have hblk0 : ∑ a : Fin L, ∑ v : Alt4Vert L S, ∑ w : Alt4Vert L S,
      g (Sum.inl (Sum.inl a)) v w = 3 * (L : ℝ) ^ 2 * f := by
    simp_rw [hsum_split]
    have h000 : ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
        g (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) (Sum.inl (Sum.inl c)) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
        dsimp [g]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩
        exact hno0 a b c ⟨(hpair_gap_L00 a b).mp h1, (hpair_gap_L00 b c).mp h2, (hpair_gap_L00 c a).mp h3⟩
    have h002 : ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
        g (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) (Sum.inr (Sum.inl c)) = (L : ℝ) ^ 2 * f := by
      rw [← hLL_L]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false
      · rw [ite_eq_left ⟨(hpair_gap_L00 a b).mpr h, hpair_opp_02 b c, hpair_opp_20 c a⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_L00 a b).mp hx.1)), ite_eq_right h]
    have h020 : ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
        g (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inl b)) (Sum.inl (Sum.inl c)) = (L : ℝ) ^ 2 * f := by
      rw [← hL_L_L]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : c ≠ a ∧ circArc L (d - S) c a = false ∧ circArc L (d - S) a c = false
      · rw [ite_eq_left ⟨hpair_opp_02 a b, hpair_opp_20 b c, (hpair_gap_L00 c a).mpr h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_L00 c a).mp hx.2.2)), ite_eq_right h]
    have h022 : ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
        g (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inl c)) = (L : ℝ) ^ 2 * f := by
      rw [← hL_LL]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : b ≠ c ∧ circArc L (d - S) b c = false ∧ circArc L (d - S) c b = false
      · rw [ite_eq_left ⟨hpair_opp_02 a b, (hpair_gap_L22 b c).mpr h, hpair_opp_20 c a⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_L22 b c).mp hx.2.1)), ite_eq_right h]
    have hz : ∀ (u v w : Alt4Vert L S), ¬alt4IsGap L S d u v ∨ ¬alt4IsGap L S d v w ∨ ¬alt4IsGap L S d w u →
        g u v w = 0 := fun u v w h => by dsimp [g]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; rcases h with h | h | h <;> exact h ‹_›
    simp only [Finset.sum_add_distrib, h000, h002, h020, h022]
    have : ∀ (α β : Type) [Fintype α] [Fintype β] (F : Fin L → α → β → ℝ),
        (∀ a b c, F a b c = 0) → ∑ a : Fin L, ∑ b : α, ∑ c : β, F a b c = 0 :=
      fun _ _ _ _ _ h => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => h a b c
    rw [this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inl (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inr (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inl (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inr (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap])))]
    ring
  have hblk2 : ∑ a : Fin L, ∑ v : Alt4Vert L S, ∑ w : Alt4Vert L S,
      g (Sum.inr (Sum.inl a)) v w = 3 * (L : ℝ) ^ 2 * f := by
    simp_rw [hsum_split]
    have h222 : ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
        g (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inl c)) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
        dsimp [g]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩
        exact hno0 a b c ⟨(hpair_gap_L22 a b).mp h1, (hpair_gap_L22 b c).mp h2, (hpair_gap_L22 c a).mp h3⟩
    have h220 : ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
        g (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) (Sum.inl (Sum.inl c)) = (L : ℝ) ^ 2 * f := by
      rw [← hLL_L]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false
      · rw [ite_eq_left ⟨(hpair_gap_L22 a b).mpr h, hpair_opp_20 b c, hpair_opp_02 c a⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_L22 a b).mp hx.1)), ite_eq_right h]
    have h202 : ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
        g (Sum.inr (Sum.inl a)) (Sum.inl (Sum.inl b)) (Sum.inr (Sum.inl c)) = (L : ℝ) ^ 2 * f := by
      rw [← hL_L_L]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : c ≠ a ∧ circArc L (d - S) c a = false ∧ circArc L (d - S) a c = false
      · rw [ite_eq_left ⟨hpair_opp_20 a b, hpair_opp_02 b c, (hpair_gap_L22 c a).mpr h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_L22 c a).mp hx.2.2)), ite_eq_right h]
    have h200 : ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
        g (Sum.inr (Sum.inl a)) (Sum.inl (Sum.inl b)) (Sum.inl (Sum.inl c)) = (L : ℝ) ^ 2 * f := by
      rw [← hL_LL]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : b ≠ c ∧ circArc L (d - S) b c = false ∧ circArc L (d - S) c b = false
      · rw [ite_eq_left ⟨hpair_opp_20 a b, (hpair_gap_L00 b c).mpr h, hpair_opp_02 c a⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_L00 b c).mp hx.2.1)), ite_eq_right h]
    have hz : ∀ (u v w : Alt4Vert L S), ¬alt4IsGap L S d u v ∨ ¬alt4IsGap L S d v w ∨ ¬alt4IsGap L S d w u →
        g u v w = 0 := fun u v w h => by dsimp [g]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; rcases h with h | h | h <;> exact h ‹_›
    simp only [Finset.sum_add_distrib, h222, h220, h202, h200]
    have : ∀ (α β : Type) [Fintype α] [Fintype β] (F : Fin L → α → β → ℝ),
        (∀ a b c, F a b c = 0) → ∑ a : Fin L, ∑ b : α, ∑ c : β, F a b c = 0 :=
      fun _ _ _ _ _ h => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => h a b c
    rw [this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inl (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inr (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inl (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inr (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap])))]
    ring
  have hblk1 : ∑ a : Fin S, ∑ v : Alt4Vert L S, ∑ w : Alt4Vert L S,
      g (Sum.inl (Sum.inr a)) v w = 3 * (S : ℝ) ^ 2 * j := by
    simp_rw [hsum_split]
    have h111 : ∑ a : Fin S, ∑ b : Fin S, ∑ c : Fin S,
        g (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inr c)) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
        dsimp [g]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩
        exact hno1 a b c ⟨(hpair_gap_S11 a b).mp h1, (hpair_gap_S11 b c).mp h2, (hpair_gap_S11 c a).mp h3⟩
    have h113 : ∑ a : Fin S, ∑ b : Fin S, ∑ c : Fin S,
        g (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b)) (Sum.inr (Sum.inr c)) = (S : ℝ) ^ 2 * j := by
      rw [← hSS_S]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false
      · rw [ite_eq_left ⟨(hpair_gap_S11 a b).mpr h, hpair_opp_13 b c, hpair_opp_31 c a⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_S11 a b).mp hx.1)), ite_eq_right h]
    have h131 : ∑ a : Fin S, ∑ b : Fin S, ∑ c : Fin S,
        g (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b)) (Sum.inl (Sum.inr c)) = (S : ℝ) ^ 2 * j := by
      rw [← hS_S_S]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : c ≠ a ∧ circArc S (d - L) c a = false ∧ circArc S (d - L) a c = false
      · rw [ite_eq_left ⟨hpair_opp_13 a b, hpair_opp_31 b c, (hpair_gap_S11 c a).mpr h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_S11 c a).mp hx.2.2)), ite_eq_right h]
    have h133 : ∑ a : Fin S, ∑ b : Fin S, ∑ c : Fin S,
        g (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr c)) = (S : ℝ) ^ 2 * j := by
      rw [← hS_SS]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : b ≠ c ∧ circArc S (d - L) b c = false ∧ circArc S (d - L) c b = false
      · rw [ite_eq_left ⟨hpair_opp_13 a b, (hpair_gap_S33 b c).mpr h, hpair_opp_31 c a⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_S33 b c).mp hx.2.1)), ite_eq_right h]
    have hz : ∀ (u v w : Alt4Vert L S), ¬alt4IsGap L S d u v ∨ ¬alt4IsGap L S d v w ∨ ¬alt4IsGap L S d w u →
        g u v w = 0 := fun u v w h => by dsimp [g]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; rcases h with h | h | h <;> exact h ‹_›
    simp only [Finset.sum_add_distrib, h111, h113, h131, h133]
    have : ∀ (α β : Type) [Fintype α] [Fintype β] (F : Fin S → α → β → ℝ),
        (∀ a b c, F a b c = 0) → ∑ a : Fin S, ∑ b : α, ∑ c : β, F a b c = 0 :=
      fun _ _ _ _ _ h => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => h a b c
    rw [this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inr (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inl (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inr (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inl (by simp [alt4IsGap]))))]
    ring
  have hblk3 : ∑ a : Fin S, ∑ v : Alt4Vert L S, ∑ w : Alt4Vert L S,
      g (Sum.inr (Sum.inr a)) v w = 3 * (S : ℝ) ^ 2 * j := by
    simp_rw [hsum_split]
    have h333 : ∑ a : Fin S, ∑ b : Fin S, ∑ c : Fin S,
        g (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr c)) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
        dsimp [g]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩
        exact hno1 a b c ⟨(hpair_gap_S33 a b).mp h1, (hpair_gap_S33 b c).mp h2, (hpair_gap_S33 c a).mp h3⟩
    have h331 : ∑ a : Fin S, ∑ b : Fin S, ∑ c : Fin S,
        g (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) (Sum.inl (Sum.inr c)) = (S : ℝ) ^ 2 * j := by
      rw [← hSS_S]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false
      · rw [ite_eq_left ⟨(hpair_gap_S33 a b).mpr h, hpair_opp_31 b c, hpair_opp_13 c a⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_S33 a b).mp hx.1)), ite_eq_right h]
    have h313 : ∑ a : Fin S, ∑ b : Fin S, ∑ c : Fin S,
        g (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inr b)) (Sum.inr (Sum.inr c)) = (S : ℝ) ^ 2 * j := by
      rw [← hS_S_S]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : c ≠ a ∧ circArc S (d - L) c a = false ∧ circArc S (d - L) a c = false
      · rw [ite_eq_left ⟨hpair_opp_31 a b, hpair_opp_13 b c, (hpair_gap_S33 c a).mpr h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_S33 c a).mp hx.2.2)), ite_eq_right h]
    have h311 : ∑ a : Fin S, ∑ b : Fin S, ∑ c : Fin S,
        g (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inr c)) = (S : ℝ) ^ 2 * j := by
      rw [← hS_SS]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      dsimp [g]
      by_cases h : b ≠ c ∧ circArc S (d - L) b c = false ∧ circArc S (d - L) c b = false
      · rw [ite_eq_left ⟨hpair_opp_31 a b, (hpair_gap_S11 b c).mpr h, hpair_opp_13 c a⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hx => h ((hpair_gap_S11 b c).mp hx.2.1)), ite_eq_right h]
    have hz : ∀ (u v w : Alt4Vert L S), ¬alt4IsGap L S d u v ∨ ¬alt4IsGap L S d v w ∨ ¬alt4IsGap L S d w u →
        g u v w = 0 := fun u v w h => by dsimp [g]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; rcases h with h | h | h <;> exact h ‹_›
    simp only [Finset.sum_add_distrib, h333, h331, h313, h311]
    have : ∀ (α β : Type) [Fintype α] [Fintype β] (F : Fin S → α → β → ℝ),
        (∀ a b c, F a b c = 0) → ∑ a : Fin S, ∑ b : α, ∑ c : β, F a b c = 0 :=
      fun _ _ _ _ _ h => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => h a b c
    rw [this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inr (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inl (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inl (by simp [alt4IsGap]))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inr (by simp [alt4IsGap])))),
        this _ _ _ (fun a b c => hz _ _ _ (Or.inr (Or.inl (by simp [alt4IsGap]))))]
    ring
  rw [hsum_split]
  dsimp only [g] at hblk0 hblk1 hblk2 hblk3
  linarith [hblk0, hblk1, hblk2, hblk3]

/-- **Theorem 6 (`T54 §2 (6)`): Exact sharp defect on `alternating4Cell` (half-diagonal).** -/
theorem alternating4Cell_defect_exact {L S d : ℕ}
    (hS_pos : 0 < S) (hSL : S < L) (hdL : L ≤ d)
    (hf : 2 * (d - S) < L - 1) (hj : 2 * (d - L) < S - 1)
    (hnoL : L ≤ 3 * (d - S) + 1) (hnoS : S ≤ 3 * (d - L) + 1) :
    let n : ℕ := 2 * (L + S)
    let _f : ℕ := L - 1 - 2 * (d - S)
    let _j : ℕ := S - 1 - 2 * (d - L)
    let C : Matrix (Alt4Vert L S) (Alt4Vert L S) ℝ := Matrix.of fun u v =>
      if u = v then 1 / 2 else if alternating4Cell L S d u v = true then 1 else 0
    let x : Alt4Vert L S → ℝ := fun _ => 1 / (n : ℝ)
    let T_val : ℝ := ∑ u, ∑ v, ∑ w, x u * x v * x w * C u v * C v w * C w u
    let a : ℝ := ((d : ℝ) + 1 / 2) / n
    (n : ℝ) ^ 3 * (2 * T_val - (3 * a - 1) ^ 2) =
      6 * ((L : ℝ) - S) ^ 2 * (2 * (d : ℝ) + 1 - L - S) ∧
    ((n : ℝ) ≤ 3 * (d : ℝ) → 0 < 2 * T_val - (3 * a - 1) ^ 2) := by
  intro n f j C x T_val a
  have hreg := alternating4Cell_doubly_regular hSL hdL hf hj
  have hcap := alternating4Cell_gap_capacities hf hj
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hcardV : Fintype.card (Alt4Vert L S) = n := by
    simp [Alt4Vert, n]; ring
  have hsum_x : ∑ _ : Alt4Vert L S, (1 / (n : ℝ)) = 1 := by
    simp [hcardV, hn_ne]
  have hC_nn : ∀ u v, 0 ≤ C u v := fun u v => by
    dsimp [C]; split_ifs <;> norm_num
  have hC_pair : ∀ u v, C u v + C v u ≤ 1 := fun u v => by
    dsimp [C]
    by_cases huv : u = v
    · subst huv; simp; norm_num
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      cases h1 : alternating4Cell L S d u v
      · cases alternating4Cell L S d v u <;> norm_num
      · rw [hreg.2.1 u v h1]; norm_num
  have hC_row : ∀ u, ∑ v : Alt4Vert L S, C u v = (d : ℝ) + 1 / 2 := fun u => by
    have hsplit : ∑ v : Alt4Vert L S, C u v =
        (1 / 2 : ℝ) + ∑ v : Alt4Vert L S, if alternating4Cell L S d u v = true then (1 : ℝ) else 0 := by
      have : ∀ v, C u v = (if u = v then (1 / 2 : ℝ) else 0) +
          (if alternating4Cell L S d u v = true then (1 : ℝ) else 0) := fun v => by
        dsimp [C]
        by_cases huv : u = v
        · subst huv; simp [hreg.1 u]
        · simp [huv]
      simp_rw [this, Finset.sum_add_distrib]
      congr 1; simp
    rw [hsplit]
    have hc := hreg.2.2.1 u
    have : (∑ v : Alt4Vert L S, if alternating4Cell L S d u v = true then (1 : ℝ) else 0) = d := by
      rw [← Finset.sum_filter]; simp [hc]
    linarith
  have hC_col : ∀ v, ∑ u : Alt4Vert L S, C u v = (d : ℝ) + 1 / 2 := fun v => by
    have hsplit : ∑ u : Alt4Vert L S, C u v =
        (1 / 2 : ℝ) + ∑ u : Alt4Vert L S, if alternating4Cell L S d u v = true then (1 : ℝ) else 0 := by
      have : ∀ u, C u v = (if u = v then (1 / 2 : ℝ) else 0) +
          (if alternating4Cell L S d u v = true then (1 : ℝ) else 0) := fun u => by
        dsimp [C]
        by_cases huv : u = v
        · subst huv; simp [hreg.1 u]
        · simp [huv]
      simp_rw [this, Finset.sum_add_distrib]
      congr 1; simp
    rw [hsplit]
    have hc := hreg.2.2.2 v
    have : (∑ u : Alt4Vert L S, if alternating4Cell L S d u v = true then (1 : ℝ) else 0) = d := by
      rw [← Finset.sum_filter]; simp [hc]
    linarith
  -- Use the universal doubly-regular identity `n³(2T - (3a-1)²) = 3 (∑_ordered G m - Z_ordered) / 2`!
  -- Here `G u v = 1 - C u v - C v u = if alt4IsGap u v then 1 else 0`.
  have hG_eq : ∀ u v, 1 - C u v - C v u = if alt4IsGap L S d u v then (1 : ℝ) else 0 := fun u v => by
    dsimp [C]; unfold alt4IsGap
    by_cases huv : u = v
    · subst huv; simp; norm_num
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      cases h1 : alternating4Cell L S d u v
      · cases h2 : alternating4Cell L S d v u <;> simp
      · rw [hreg.2.1 u v h1]; simp
  have hM_eq : ∀ u v, alt4IsGap L S d u v →
      (∑ w : Alt4Vert L S, (C u w * C v w + C w u * C w v)) = (alt4Cap L S d u v : ℝ) := fun u v hgap => by
    have h1 : ∑ w : Alt4Vert L S, C u w * C v w =
        ((Finset.univ.filter fun w => alternating4Cell L S d u w = true ∧
            alternating4Cell L S d v w = true).card : ℝ) := by
      have hterm : ∀ w, C u w * C v w =
          if alternating4Cell L S d u w = true ∧ alternating4Cell L S d v w = true then (1 : ℝ) else 0 := fun w => by
        dsimp [C]
        by_cases hu : u = w
        · subst hu; simp [Ne.symm hgap.1, hgap.2.2, hreg.1 u]
        · by_cases hv : v = w
          · subst hv; simp [hgap.1, hgap.2.1, hreg.1 v]
          · simp only [hu, hv, ↓reduceIte]
            cases alternating4Cell L S d u w <;> cases alternating4Cell L S d v w <;> simp
      simp_rw [hterm, ← Finset.sum_filter]; simp
    have h2 : ∑ w : Alt4Vert L S, C w u * C w v =
        ((Finset.univ.filter fun w => alternating4Cell L S d w u = true ∧
            alternating4Cell L S d w v = true).card : ℝ) := by
      have hterm : ∀ w, C w u * C w v =
          if alternating4Cell L S d w u = true ∧ alternating4Cell L S d w v = true then (1 : ℝ) else 0 := fun w => by
        dsimp [C]
        by_cases hu : w = u
        · subst hu; simp [hgap.1, hgap.2.1, hreg.1 w]
        · by_cases hv : w = v
          · subst hv; simp [Ne.symm hgap.1, hgap.2.2, hreg.1 w]
          · simp only [hu, hv, ↓reduceIte]
            cases alternating4Cell L S d w u <;> cases alternating4Cell L S d w v <;> simp
      simp_rw [hterm, ← Finset.sum_filter]; simp
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2]; unfold alt4Cap; push_cast; rfl
  -- Exact algebraic identity: `n³ (2T - (3a - 1)²) = (3 ∑_{u,v} G_{uv} M_{uv} - Z_ord) / 2`
  have hid : (n : ℝ) ^ 3 * (2 * T_val - (3 * a - 1) ^ 2) =
      (3 * (∑ u : Alt4Vert L S, ∑ v : Alt4Vert L S,
          if alt4IsGap L S d u v then (alt4Cap L S d u v : ℝ) else 0) -
       2 * (∑ u : Alt4Vert L S, ∑ v : Alt4Vert L S, ∑ w : Alt4Vert L S,
          if alt4IsGap L S d u v ∧ alt4IsGap L S d v w ∧ alt4IsGap L S d w u then (1 : ℝ) else 0)) / 2 := by
    let k : ℝ := (d : ℝ) + 1 / 2
    let G := fun u v : Alt4Vert L S => 1 - C u v - C v u
    have hT_simp : (n : ℝ) ^ 3 * T_val =
        ∑ u, ∑ v, ∑ w, C u v * C v w * C w u := by
      dsimp [T_val, x]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by field_simp [hn_ne]
    have ha_simp : (n : ℝ) ^ 3 * (3 * a - 1) ^ 2 = (n : ℝ) * (3 * k - n) ^ 2 := by
      dsimp [a, k]; field_simp [hn_ne]
    have hM_sum : ∑ u, ∑ v, G u v * ∑ w, (C u w * C v w + C w u * C w v) =
        ∑ u, ∑ v, if alt4IsGap L S d u v then (alt4Cap L S d u v : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [show G u v = 1 - C u v - C v u from rfl, hG_eq u v]
        by_cases hg : alt4IsGap L S d u v
        · simp [hg, hM_eq u v hg]
        · simp [hg]
    have hZ_sum : ∑ u, ∑ v, ∑ w, G u v * G v w * G w u =
        ∑ u, ∑ v, ∑ w,
          if alt4IsGap L S d u v ∧ alt4IsGap L S d v w ∧ alt4IsGap L S d w u then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => by
          rw [show G u v = 1 - C u v - C v u from rfl,
              show G v w = 1 - C v w - C w v from rfl,
              show G w u = 1 - C w u - C u w from rfl,
              hG_eq u v, hG_eq v w, hG_eq w u]
          by_cases h1 : alt4IsGap L S d u v <;> by_cases h2 : alt4IsGap L S d v w <;>
            by_cases h3 : alt4IsGap L S d w u <;> simp [h1, h2, h3]
    have hD_eq := doubly_reg_defect_identity C k hC_row hC_col
    rw [hcardV] at hD_eq
    rw [← hM_sum, ← hZ_sum]
    have hmul : (n : ℝ) * (3 * k - (n : ℝ)) ^ 2 = (n : ℝ) ^ 3 * (3 * a - 1) ^ 2 := by
      dsimp [k, a]; field_simp [hn_ne]
    calc (n : ℝ) ^ 3 * (2 * T_val - (3 * a - 1) ^ 2)
        = 2 * ((n : ℝ) ^ 3 * T_val) - (n : ℝ) ^ 3 * (3 * a - 1) ^ 2 := by ring
      _ = 2 * (∑ u, ∑ v, ∑ w, C u v * C v w * C w u) - (n : ℝ) * (3 * k - n) ^ 2 := by
          rw [hT_simp, ← hmul]
      _ = _ := hD_eq
  -- Now evaluate the two sums explicitly on `alternating4Cell L S d`!
  have hsum_GM : ∑ u : Alt4Vert L S, ∑ v : Alt4Vert L S,
      (if alt4IsGap L S d u v then (alt4Cap L S d u v : ℝ) else 0) =
      4 * (L : ℝ) * (S : ℝ) * ((f : ℝ) + j) := by
    have hLgap : (Finset.univ.filter fun p : Fin L × Fin L =>
        p.1 ≠ p.2 ∧ circArc L (d - S) p.1 p.2 = false ∧ circArc L (d - S) p.2 p.1 = false).card =
        L * f := circArc_ordered_gap_card hf
    have hSgap : (Finset.univ.filter fun p : Fin S × Fin S =>
        p.1 ≠ p.2 ∧ circArc S (d - L) p.1 p.2 = false ∧ circArc S (d - L) p.2 p.1 = false).card =
        S * j := circArc_ordered_gap_card hj
    have hcellL : ∀ (s : Fin L → Alt4Vert L S),
        (∀ a b, alt4IsGap L S d (s a) (s b) ↔
          a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false) →
        (∀ a b, alt4IsGap L S d (s a) (s b) → alt4Cap L S d (s a) (s b) = 2 * S) →
        ∑ a : Fin L, ∑ b : Fin L,
          (if alt4IsGap L S d (s a) (s b) then (alt4Cap L S d (s a) (s b) : ℝ) else 0) =
        2 * (S : ℝ) * (L * f) := fun s hs hcs => by
      have : ∀ a b, (if alt4IsGap L S d (s a) (s b) then (alt4Cap L S d (s a) (s b) : ℝ) else 0) =
          if a ≠ b ∧ circArc L (d - S) a b = false ∧ circArc L (d - S) b a = false
          then (2 * (S : ℝ)) else 0 := fun a b => by
        by_cases hg : alt4IsGap L S d (s a) (s b)
        · rw [ite_eq_left hg, ite_eq_left ((hs a b).mp hg), hcs a b hg]; push_cast; rfl
        · rw [ite_eq_right hg, ite_eq_right (fun h => hg ((hs a b).mpr h))]
      simp_rw [this]
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        hLgap, Nat.cast_mul]; ring
    have hcellS : ∀ (s : Fin S → Alt4Vert L S),
        (∀ a b, alt4IsGap L S d (s a) (s b) ↔
          a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false) →
        (∀ a b, alt4IsGap L S d (s a) (s b) → alt4Cap L S d (s a) (s b) = 2 * L) →
        ∑ a : Fin S, ∑ b : Fin S,
          (if alt4IsGap L S d (s a) (s b) then (alt4Cap L S d (s a) (s b) : ℝ) else 0) =
        2 * (L : ℝ) * (S * j) := fun s hs hcs => by
      have : ∀ a b, (if alt4IsGap L S d (s a) (s b) then (alt4Cap L S d (s a) (s b) : ℝ) else 0) =
          if a ≠ b ∧ circArc S (d - L) a b = false ∧ circArc S (d - L) b a = false
          then (2 * (L : ℝ)) else 0 := fun a b => by
        by_cases hg : alt4IsGap L S d (s a) (s b)
        · rw [ite_eq_left hg, ite_eq_left ((hs a b).mp hg), hcs a b hg]; push_cast; rfl
        · rw [ite_eq_right hg, ite_eq_right (fun h => hg ((hs a b).mpr h))]
      simp_rw [this]
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        hSgap, Nat.cast_mul]; ring
    simp only [Alt4Vert, Fintype.sum_sum_type]
    simp_rw [Finset.sum_add_distrib]
    have h00 := hcellL (fun a => Sum.inl (Sum.inl a))
      (fun a b => by simp [alt4IsGap, alternating4Cell]) (fun a b hg => hcap _ _ hg)
    have h22 := hcellL (fun a => Sum.inr (Sum.inl a))
      (fun a b => by simp [alt4IsGap, alternating4Cell]) (fun a b hg => hcap _ _ hg)
    have h11 := hcellS (fun a => Sum.inl (Sum.inr a))
      (fun a b => by simp [alt4IsGap, alternating4Cell]) (fun a b hg => hcap _ _ hg)
    have h33 := hcellS (fun a => Sum.inr (Sum.inr a))
      (fun a b => by simp [alt4IsGap, alternating4Cell]) (fun a b hg => hcap _ _ hg)
    have h02 : ∑ a : Fin L, ∑ b : Fin L,
        (if alt4IsGap L S d (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inl b))
         then (alt4Cap L S d (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inl b)) : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        by_cases hg : alt4IsGap L S d (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inl b))
        · simp [hg, hcap _ _ hg]
        · simp [hg]
    have h20 : ∑ a : Fin L, ∑ b : Fin L,
        (if alt4IsGap L S d (Sum.inr (Sum.inl a)) (Sum.inl (Sum.inl b))
         then (alt4Cap L S d (Sum.inr (Sum.inl a)) (Sum.inl (Sum.inl b)) : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        by_cases hg : alt4IsGap L S d (Sum.inr (Sum.inl a)) (Sum.inl (Sum.inl b))
        · simp [hg, hcap _ _ hg]
        · simp [hg]
    have h13 : ∑ a : Fin S, ∑ b : Fin S,
        (if alt4IsGap L S d (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b))
         then (alt4Cap L S d (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b)) : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        by_cases hg : alt4IsGap L S d (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inr b))
        · simp [hg, hcap _ _ hg]
        · simp [hg]
    have h31 : ∑ a : Fin S, ∑ b : Fin S,
        (if alt4IsGap L S d (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inr b))
         then (alt4Cap L S d (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inr b)) : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        by_cases hg : alt4IsGap L S d (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inr b))
        · simp [hg, hcap _ _ hg]
        · simp [hg]
    have h00_ : (∑ a : Fin L, ∑ b : Fin L,
        if alt4IsGap L S d (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b))
        then (alt4Cap L S d (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) : ℝ) else 0) =
        2 * (S : ℝ) * (L * f) := by convert h00
    have h22_ : (∑ a : Fin L, ∑ b : Fin L,
        if alt4IsGap L S d (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b))
        then (alt4Cap L S d (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) : ℝ) else 0) =
        2 * (S : ℝ) * (L * f) := by convert h22
    have h11_ : (∑ a : Fin S, ∑ b : Fin S,
        if alt4IsGap L S d (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b))
        then (alt4Cap L S d (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b)) : ℝ) else 0) =
        2 * (L : ℝ) * (S * j) := by convert h11
    have h33_ : (∑ a : Fin S, ∑ b : Fin S,
        if alt4IsGap L S d (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b))
        then (alt4Cap L S d (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) : ℝ) else 0) =
        2 * (L : ℝ) * (S * j) := by convert h33
    have hz_adj : ∀ {α β : Type} [Fintype α] [Fintype β]
        (s1 : α → Alt4Vert L S) (s2 : β → Alt4Vert L S),
        (∀ x y, ¬alt4IsGap L S d (s1 x) (s2 y)) →
        ∑ x : α, ∑ y : β,
          (if alt4IsGap L S d (s1 x) (s2 y) then (alt4Cap L S d (s1 x) (s2 y) : ℝ) else 0) = 0 :=
      fun _ _ h => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ite_eq_right (h x y)
    have h01 := hz_adj (fun a : Fin L => Sum.inl (Sum.inl a)) (fun b : Fin S => Sum.inl (Sum.inr b)) (fun _ _ => by simp [alt4IsGap])
    have h03 := hz_adj (fun a : Fin L => Sum.inl (Sum.inl a)) (fun b : Fin S => Sum.inr (Sum.inr b)) (fun _ _ => by simp [alt4IsGap])
    have h10 := hz_adj (fun a : Fin S => Sum.inl (Sum.inr a)) (fun b : Fin L => Sum.inl (Sum.inl b)) (fun _ _ => by simp [alt4IsGap])
    have h12 := hz_adj (fun a : Fin S => Sum.inl (Sum.inr a)) (fun b : Fin L => Sum.inr (Sum.inl b)) (fun _ _ => by simp [alt4IsGap])
    have h21 := hz_adj (fun a : Fin L => Sum.inr (Sum.inl a)) (fun b : Fin S => Sum.inl (Sum.inr b)) (fun _ _ => by simp [alt4IsGap])
    have h23 := hz_adj (fun a : Fin L => Sum.inr (Sum.inl a)) (fun b : Fin S => Sum.inr (Sum.inr b)) (fun _ _ => by simp [alt4IsGap])
    have h30 := hz_adj (fun a : Fin S => Sum.inr (Sum.inr a)) (fun b : Fin L => Sum.inl (Sum.inl b)) (fun _ _ => by simp [alt4IsGap])
    have h32 := hz_adj (fun a : Fin S => Sum.inr (Sum.inr a)) (fun b : Fin L => Sum.inr (Sum.inl b)) (fun _ _ => by simp [alt4IsGap])
    rw [h00_, h11_, h22_, h33_, h02, h20, h13, h31, h01, h03, h10, h12, h21, h23, h30, h32]; ring
  have hsum_Z : ∑ u : Alt4Vert L S, ∑ v : Alt4Vert L S, ∑ w : Alt4Vert L S,
      (if alt4IsGap L S d u v ∧ alt4IsGap L S d v w ∧ alt4IsGap L S d w u then (1 : ℝ) else 0) =
      6 * ((L : ℝ) ^ 2 * f + (S : ℝ) ^ 2 * j) :=
    alt4_Z_sum hf hj hnoL hnoS
  have hfj_eq : (f : ℝ) = (L : ℝ) - 1 - 2 * ((d : ℝ) - S) ∧
      (j : ℝ) = (S : ℝ) - 1 - 2 * ((d : ℝ) - L) := by
    constructor
    · dsimp [f]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_sub (by omega)]; push_cast; ring
    · dsimp [j]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_sub (by omega)]; push_cast; ring
  have hform : (n : ℝ) ^ 3 * (2 * T_val - (3 * a - 1) ^ 2) =
      6 * ((L : ℝ) - S) ^ 2 * (2 * (d : ℝ) + 1 - L - S) := by
    rw [hid, hsum_GM, hsum_Z, hfj_eq.1, hfj_eq.2]; ring
  refine ⟨hform, fun hge => ?_⟩
  have hn_cast : (n : ℝ) = 2 * ((L : ℝ) + S) := by dsimp [n]; push_cast; ring
  have hLS_pos : 0 < (L : ℝ) - S := by
    have : (S : ℝ) < L := by exact_mod_cast hSL
    linarith
  have hfac_pos : 0 < 2 * (d : ℝ) + 1 - L - S := by linarith
  have hprod_pos : 0 < (n : ℝ) ^ 3 * (2 * T_val - (3 * a - 1) ^ 2) := by
    rw [hform]; positivity
  exact pos_of_mul_pos_right hprod_pos (by positivity)

/-- **Theorem 7 (`T54 §2`): Alternating 4-cell family is dense in `(1/3, 3/8)`.** -/
theorem alternating4Cell_dense_in_one_third_three_eighths {a0 ε : ℝ}
    (hlo : 1 / 3 < a0) (hhi : a0 < 3 / 8) (hε : 0 < ε) :
    ∃ L S d : ℕ, 0 < S ∧ S < L ∧ L ≤ d ∧
      2 * (d - S) < L - 1 ∧ 2 * (d - L) < S - 1 ∧
      L ≤ 3 * (d - S) + 1 ∧ S ≤ 3 * (d - L) + 1 ∧
      2 * (L + S) ≤ 3 * d ∧
      |(d : ℝ) / (2 * (L + S)) - a0| < ε := by
  let δ := min (min (a0 - 1 / 3) (3 / 8 - a0)) ε / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lo : δ ≤ (a0 - 1 / 3) / 2 := by
    dsimp [δ]; linarith [min_le_left (min (a0 - 1 / 3) (3 / 8 - a0)) ε,
      min_le_left (a0 - 1 / 3) (3 / 8 - a0)]
  have hδ_hi : δ ≤ (3 / 8 - a0) / 2 := by
    dsimp [δ]; linarith [min_le_left (min (a0 - 1 / 3) (3 / 8 - a0)) ε,
      min_le_right (a0 - 1 / 3) (3 / 8 - a0)]
  have hδ_ε : δ < ε := by
    dsimp [δ]; linarith [min_le_right (min (a0 - 1 / 3) (3 / 8 - a0)) ε]
  -- Choose `S` large enough that `2 / S < δ` and `S ≥ 100`.
  obtain ⟨S, hS⟩ := exists_nat_gt (max (2 / δ) 100)
  have hS100 : (100 : ℝ) < S := lt_of_le_of_lt (le_max_right _ _) hS
  have hSδ : 2 / δ < S := lt_of_le_of_lt (le_max_left _ _) hS
  have hS_pos : 0 < S := by exact_mod_cast (by linarith : (0 : ℝ) < S)
  let L := S + 1
  let n := 2 * (L + S)
  let d := ⌊(n : ℝ) * a0⌋₊
  have hn_cast : (n : ℝ) = 4 * (S : ℝ) + 2 := by dsimp [n, L]; push_cast; ring
  have hL_cast : (L : ℝ) = (S : ℝ) + 1 := by dsimp [L]; push_cast; ring
  have hn_posR : (0 : ℝ) < n := by linarith
  have hd_le : (d : ℝ) ≤ (n : ℝ) * a0 := Nat.floor_le (by positivity)
  have hd_gt : (n : ℝ) * a0 - 1 < (d : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) * a0)]
  have hinv_n : 1 / (n : ℝ) < δ := by
    have : 2 < (S : ℝ) * δ := by rwa [div_lt_iff₀ hδ_pos] at hSδ
    rw [div_lt_iff₀ hn_posR]; nlinarith
  have hd_lo_a : a0 - δ < (d : ℝ) / n := by
    rw [lt_div_iff₀ hn_posR]; linarith [hd_gt, (by rwa [div_lt_iff₀ hn_posR] at hinv_n : 1 < δ * n)]
  have hd_hi_a : (d : ℝ) / n ≤ a0 := by rw [div_le_iff₀ hn_posR]; linarith [hd_le]
  have hd_gt_third : (1 : ℝ) / 3 + (a0 - 1 / 3) / 2 < (d : ℝ) / n := by linarith
  have hd_lt_38 : (d : ℝ) / n < 3 / 8 - (3 / 8 - a0) / 2 := by linarith
  have hSL : S < L := Nat.lt_succ_self S
  have hL_le_d_R : (L : ℝ) ≤ (d : ℝ) := by
    have : (1 / 3 : ℝ) * n < d := by rw [lt_div_iff₀ hn_posR] at hd_gt_third; nlinarith
    linarith
  have hdL : L ≤ d := by exact_mod_cast hL_le_d_R
  have h2dS_R : 2 * ((d : ℝ) - S) < (L : ℝ) - 1 := by
    have hδS : 2 < δ * (S : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hSδ; linarith
    have : (d : ℝ) < (3 / 8 : ℝ) * n - δ * n := by
      have h1 : (d : ℝ) / n < 3 / 8 - δ := by linarith
      rw [div_lt_iff₀ hn_posR] at h1; linarith
    nlinarith
  have h2dL_R : 2 * ((d : ℝ) - L) < (S : ℝ) - 1 := by
    have hδS : 2 < δ * (S : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hSδ; linarith
    have : (d : ℝ) < (3 / 8 : ℝ) * n - δ * n := by
      have h1 : (d : ℝ) / n < 3 / 8 - δ := by linarith
      rw [div_lt_iff₀ hn_posR] at h1; linarith
    nlinarith
  have hnoL_R : (L : ℝ) ≤ 3 * ((d : ℝ) - S) + 1 := by
    have : (1 / 3 : ℝ) * n < d := by rw [lt_div_iff₀ hn_posR] at hd_gt_third; nlinarith
    linarith
  have hnoS_R : (S : ℝ) ≤ 3 * ((d : ℝ) - L) + 1 := by
    have h1 : (1 / 3 : ℝ) * n < d := by rw [lt_div_iff₀ hn_posR] at hd_gt_third; nlinarith
    linarith
  have hS_le_d : S ≤ d := le_trans (le_of_lt hSL) hdL
  have h2n3d_R : (n : ℝ) ≤ 3 * (d : ℝ) := by
    have : (1 / 3 : ℝ) * n < d := by rw [lt_div_iff₀ hn_posR] at hd_gt_third; nlinarith
    linarith
  refine ⟨L, S, d, hS_pos, hSL, hdL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by rw [Nat.cast_mul, Nat.cast_sub hS_le_d, Nat.cast_sub (by omega : 1 ≤ L)]; push_cast; linarith :
      ((2 * (d - S) : ℕ) : ℝ) < ((L - 1 : ℕ) : ℝ))
  · exact_mod_cast (by rw [Nat.cast_mul, Nat.cast_sub hdL, Nat.cast_sub hS_pos]; push_cast; linarith :
      ((2 * (d - L) : ℕ) : ℝ) < ((S - 1 : ℕ) : ℝ))
  · exact_mod_cast (by push_cast [Nat.cast_sub hS_le_d]; exact hnoL_R :
      ((L : ℕ) : ℝ) ≤ ((3 * (d - S) + 1 : ℕ) : ℝ))
  · exact_mod_cast (by push_cast [Nat.cast_sub hdL]; exact hnoS_R :
      ((S : ℕ) : ℝ) ≤ ((3 * (d - L) + 1 : ℕ) : ℝ))
  · exact_mod_cast h2n3d_R
  · rw [show (2 * ((L : ℝ) + S)) = (n : ℝ) by dsimp [n]; push_cast; ring, abs_lt]
    constructor <;> linarith

/-! ## §3. Exact Hierarchical Charge on Tight Interval Towers -/

/-- Vertex type for an iterated lexicographic product of tight cyclic intervals `C_{3d+1}^{1..d}`. -/
def TowerVert : List ℕ → Type
  | [] => Unit
  | d :: ds => Fin (3 * d + 1) × TowerVert ds

instance towerVertFintype : (ds : List ℕ) → Fintype (TowerVert ds)
  | [] => inferInstanceAs (Fintype Unit)
  | d :: ds =>
      letI := towerVertFintype ds
      inferInstanceAs (Fintype (Fin (3 * d + 1) × TowerVert ds))

instance towerVertDecidableEq : (ds : List ℕ) → DecidableEq (TowerVert ds)
  | [] => inferInstanceAs (DecidableEq Unit)
  | d :: ds =>
      letI := towerVertDecidableEq ds
      inferInstanceAs (DecidableEq (Fin (3 * d + 1) × TowerVert ds))

/-- Size `∏ (3 d_r + 1)` of a tight interval tower. -/
def towerSize : List ℕ → ℕ
  | [] => 1
  | d :: ds => (3 * d + 1) * towerSize ds

lemma towerVert_card (ds : List ℕ) : Fintype.card (TowerVert ds) = towerSize ds := by
  induction ds with
  | nil => exact Fintype.card_unit
  | cons d ds ih =>
      have : Fintype.card (TowerVert (d :: ds)) = Fintype.card (Fin (3 * d + 1) × TowerVert ds) :=
        Fintype.card_congr (Equiv.refl _)
      rw [this, Fintype.card_prod, Fintype.card_fin, ih]; rfl

/-- Adjacency of the tight interval tower. -/
def towerAdj : (ds : List ℕ) → TowerVert ds → TowerVert ds → Bool
  | [], _, _ => false
  | d :: ds, (a, u), (b, v) =>
      if a = b then towerAdj ds u v else circArc (3 * d + 1) d a b

/-- Gap predicate on a tight interval tower. -/
def towerIsGap (ds : List ℕ) (u v : TowerVert ds) : Prop :=
  u ≠ v ∧ towerAdj ds u v = false ∧ towerAdj ds v u = false

instance (ds : List ℕ) : DecidableRel (towerIsGap ds) := fun u v => by
  unfold towerIsGap; infer_instance

/-- Common-sign capacity `m(u, v) = |O_u ∩ O_v| + |I_u ∩ I_v|` on a tight interval tower. -/
def towerCap (ds : List ℕ) (u v : TowerVert ds) : ℕ :=
  (Finset.univ.filter fun w => towerAdj ds u w = true ∧ towerAdj ds v w = true).card +
  (Finset.univ.filter fun w => towerAdj ds w u = true ∧ towerAdj ds w v = true).card

/-- Length of the longest common prefix of two tower words. -/
def commonPrefixLen : (ds : List ℕ) → TowerVert ds → TowerVert ds → ℕ
  | [], _, _ => 0
  | _ :: ds, (a, u), (b, v) => if a = b then 1 + commonPrefixLen ds u v else 0

/-- Hierarchical capacity formula `2 ∑_{r < j} d_r N_r` where `j = commonPrefixLen`. -/
def hierCapAux : (ds : List ℕ) → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | d :: ds, j + 1 => 2 * d * towerSize ds + hierCapAux ds j

/-- **Theorem 8 (`T54 §3`): Every gap triple in a tight interval tower splits into a unique
    closer pair and a singleton in another gap cell.** -/
theorem tight_interval_tower_gap_triple_splits (ds : List ℕ)
    (u v w : TowerVert ds)
    (huv : towerIsGap ds u v) (hvw : towerIsGap ds v w) (hwu : towerIsGap ds w u) :
    (commonPrefixLen ds u v > commonPrefixLen ds v w ∧
     commonPrefixLen ds v w = commonPrefixLen ds w u) ∨
    (commonPrefixLen ds v w > commonPrefixLen ds w u ∧
     commonPrefixLen ds w u = commonPrefixLen ds u v) ∨
    (commonPrefixLen ds w u > commonPrefixLen ds u v ∧
     commonPrefixLen ds u v = commonPrefixLen ds v w) := by
  induction ds with
  | nil =>
      rcases u with ⟨⟩; rcases v with ⟨⟩
      exact False.elim (huv.1 rfl)
  | cons d ds ih =>
      rcases u with ⟨a, u'⟩; rcases v with ⟨b, v'⟩; rcases w with ⟨c, w'⟩
      by_cases hab : a = b
      · by_cases hbc : b = c
        · subst hab; subst hbc
          have huv' : towerIsGap ds u' v' :=
            ⟨fun h => huv.1 (by subst h; rfl),
             by simpa [towerAdj] using huv.2.1, by simpa [towerAdj] using huv.2.2⟩
          have hvw' : towerIsGap ds v' w' :=
            ⟨fun h => hvw.1 (by subst h; rfl),
             by simpa [towerAdj] using hvw.2.1, by simpa [towerAdj] using hvw.2.2⟩
          have hwu' : towerIsGap ds w' u' :=
            ⟨fun h => hwu.1 (by subst h; rfl),
             by simpa [towerAdj] using hwu.2.1, by simpa [towerAdj] using hwu.2.2⟩
          rcases ih u' v' w' huv' hvw' hwu' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; simp [commonPrefixLen, h2]; omega
          · right; left; simp [commonPrefixLen, h2]; omega
          · right; right; simp [commonPrefixLen, h2]; omega
        · left
          subst hab
          have hca : c ≠ a := Ne.symm hbc
          simp [commonPrefixLen, hbc, hca]
      · by_cases hbc : b = c
        · right; left
          subst hbc
          have hca : b ≠ a := Ne.symm hab
          simp [commonPrefixLen, hab, hca]
        · by_cases hca : c = a
          · right; right
            subst hca
            simp [commonPrefixLen, hab, hbc]
          · exfalso
            have g1 : a ≠ b ∧ circArc (3 * d + 1) d a b = false ∧ circArc (3 * d + 1) d b a = false := by
              refine ⟨hab, ?_, ?_⟩
              · simpa [towerAdj, hab] using huv.2.1
              · simpa [towerAdj, Ne.symm hab] using huv.2.2
            have g2 : b ≠ c ∧ circArc (3 * d + 1) d b c = false ∧ circArc (3 * d + 1) d c b = false := by
              refine ⟨hbc, ?_, ?_⟩
              · simpa [towerAdj, hbc] using hvw.2.1
              · simpa [towerAdj, Ne.symm hbc] using hvw.2.2
            have g3 : c ≠ a ∧ circArc (3 * d + 1) d c a = false ∧ circArc (3 * d + 1) d a c = false := by
              refine ⟨hca, ?_, ?_⟩
              · simpa [towerAdj, hca] using hwu.2.1
              · simpa [towerAdj, Ne.symm hca] using hwu.2.2
            exact circArc_no_indep_triple (le_refl _) (by omega) a b c g1 g2 g3

/-- **Theorem 9 (`T54 §3`): Exact hierarchical charge on every tight interval tower.**
    For every gap pair `(u, v)` separating at coordinate `j = commonPrefixLen ds u v`:
    1. Its common-sign capacity is `m(u, v) = 2 ∑_{r < j} d_r N_r = hierCapAux ds j`.
    2. The number of third vertices `w` making `(u, v)` the unique closer pair of a gap triple
       equals `∑_{r < j} d_r N_r`, so giving charge `2` to the closer pair pays EVERY gap triple
       exactly `2` and spends EVERY gap pair's capacity `m(u, v)` **exactly**. -/
theorem tight_interval_tower_exact_hierarchical_charge (ds : List ℕ)
    (u v : TowerVert ds) (hgap : towerIsGap ds u v) :
    towerCap ds u v = hierCapAux ds (commonPrefixLen ds u v) ∧
    2 * (Finset.univ.filter fun w : TowerVert ds =>
      towerIsGap ds v w ∧ towerIsGap ds w u ∧
      commonPrefixLen ds u v > commonPrefixLen ds v w).card = towerCap ds u v := by
  induction ds with
  | nil =>
      rcases u with ⟨⟩; rcases v with ⟨⟩
      exact False.elim (hgap.1 rfl)
  | cons d ds ih =>
      rcases u with ⟨a, u'⟩; rcases v with ⟨b, v'⟩
      by_cases hab : a = b
      · subst hab
        have hgap' : towerIsGap ds u' v' :=
          ⟨fun h => hgap.1 (by subst h; rfl),
           by simpa [towerAdj] using hgap.2.1, by simpa [towerAdj] using hgap.2.2⟩
        obtain ⟨hcap', hcnt'⟩ := ih u' v' hgap'
        -- Out-neighbors partition by first coordinate: `c = a` (inner) vs `c ≠ a` (outer, d cells!)
        have hOut : (Finset.univ.filter fun w : TowerVert (d :: ds) =>
            towerAdj (d :: ds) (a, u') w = true ∧ towerAdj (d :: ds) (a, v') w = true).card =
            d * towerSize ds +
            (Finset.univ.filter fun w' : TowerVert ds =>
              towerAdj ds u' w' = true ∧ towerAdj ds v' w' = true).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [show (∑ w : TowerVert (d :: ds),
                if towerAdj (d :: ds) (a, u') w = true ∧ towerAdj (d :: ds) (a, v') w = true then 1 else 0) =
              ∑ c : Fin (3 * d + 1), ∑ w' : TowerVert ds,
                if towerAdj (d :: ds) (a, u') (c, w') = true ∧ towerAdj (d :: ds) (a, v') (c, w') = true
                then 1 else 0 from
                (Equiv.sum_comp (Equiv.refl (Fin (3 * d + 1) × TowerVert ds)) _).symm.trans
                  (Fintype.sum_prod_type _)]
          have hrow : ∀ c : Fin (3 * d + 1),
              (∑ w' : TowerVert ds,
                if towerAdj (d :: ds) (a, u') (c, w') = true ∧ towerAdj (d :: ds) (a, v') (c, w') = true
                then 1 else 0) =
              (if circArc (3 * d + 1) d a c = true then towerSize ds else 0) +
              (if c = a then (Finset.univ.filter fun w' : TowerVert ds =>
                towerAdj ds u' w' = true ∧ towerAdj ds v' w' = true).card else 0) := fun c => by
            by_cases hca : c = a
            · subst hca
              simp only [circArc_irrefl, Bool.false_eq_true, ↓reduceIte, zero_add, towerAdj]
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            · simp only [hca, ↓reduceIte, add_zero, towerAdj, ite_eq_right (Ne.symm hca)]
              by_cases ha : circArc (3 * d + 1) d a c = true
              · simp [ha, towerVert_card]
              · simp [ha]
          simp_rw [hrow, Finset.sum_add_distrib]
          have h1 : (∑ c : Fin (3 * d + 1), if circArc (3 * d + 1) d a c = true then towerSize ds else 0) =
              d * towerSize ds := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
                circArc_outdeg (by omega : d < 3 * d + 1) a]
          rw [h1]; simp
        have hIn : (Finset.univ.filter fun w : TowerVert (d :: ds) =>
            towerAdj (d :: ds) w (a, u') = true ∧ towerAdj (d :: ds) w (a, v') = true).card =
            d * towerSize ds +
            (Finset.univ.filter fun w' : TowerVert ds =>
              towerAdj ds w' u' = true ∧ towerAdj ds w' v' = true).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [show (∑ w : TowerVert (d :: ds),
                if towerAdj (d :: ds) w (a, u') = true ∧ towerAdj (d :: ds) w (a, v') = true then 1 else 0) =
              ∑ c : Fin (3 * d + 1), ∑ w' : TowerVert ds,
                if towerAdj (d :: ds) (c, w') (a, u') = true ∧ towerAdj (d :: ds) (c, w') (a, v') = true
                then 1 else 0 from
                (Equiv.sum_comp (Equiv.refl (Fin (3 * d + 1) × TowerVert ds)) _).symm.trans
                  (Fintype.sum_prod_type _)]
          have hrow : ∀ c : Fin (3 * d + 1),
              (∑ w' : TowerVert ds,
                if towerAdj (d :: ds) (c, w') (a, u') = true ∧ towerAdj (d :: ds) (c, w') (a, v') = true
                then 1 else 0) =
              (if circArc (3 * d + 1) d c a = true then towerSize ds else 0) +
              (if c = a then (Finset.univ.filter fun w' : TowerVert ds =>
                towerAdj ds w' u' = true ∧ towerAdj ds w' v' = true).card else 0) := fun c => by
            by_cases hca : c = a
            · subst hca
              simp only [circArc_irrefl, Bool.false_eq_true, ↓reduceIte, zero_add, towerAdj]
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            · simp only [hca, ↓reduceIte, add_zero, towerAdj]
              by_cases ha : circArc (3 * d + 1) d c a = true
              · simp [ha, towerVert_card]
              · simp [ha]
          simp_rw [hrow, Finset.sum_add_distrib]
          have h1 : (∑ c : Fin (3 * d + 1), if circArc (3 * d + 1) d c a = true then towerSize ds else 0) =
              d * towerSize ds := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
                circArc_indeg (by omega : d < 3 * d + 1) a]
          rw [h1]; simp
        have hcap_eq : towerCap (d :: ds) (a, u') (a, v') =
            hierCapAux (d :: ds) (commonPrefixLen (d :: ds) (a, u') (a, v')) := by
          have hpref : commonPrefixLen (d :: ds) (a, u') (a, v') = commonPrefixLen ds u' v' + 1 := by
            rw [commonPrefixLen]; simp [Nat.add_comm]
          unfold towerCap
          rw [hOut, hIn, hpref]
          have := hcap'; unfold towerCap at this; dsimp [hierCapAux]; linarith
        classical
        have hcnt_eq : (Finset.univ.filter fun w : TowerVert (d :: ds) =>
            towerIsGap (d :: ds) ((a, v') : TowerVert (d :: ds)) w ∧
            towerIsGap (d :: ds) w ((a, u') : TowerVert (d :: ds)) ∧
            commonPrefixLen (d :: ds) ((a, u') : TowerVert (d :: ds)) ((a, v') : TowerVert (d :: ds)) >
              commonPrefixLen (d :: ds) ((a, v') : TowerVert (d :: ds)) w).card =
            d * towerSize ds +
            (Finset.univ.filter fun w' : TowerVert ds =>
              towerIsGap ds v' w' ∧ towerIsGap ds w' u' ∧
              commonPrefixLen ds u' v' > commonPrefixLen ds v' w').card := by
          let S_gap_c := Finset.univ.filter fun c : Fin (3 * d + 1) =>
            a ≠ c ∧ circArc (3 * d + 1) d a c = false ∧ circArc (3 * d + 1) d c a = false
          have hS_gap_card : S_gap_c.card = d := by
            let sEq : Finset (Fin (3 * d + 1)) := {a}
            let sOut := Finset.univ.filter fun c : Fin (3 * d + 1) => circArc (3 * d + 1) d a c = true
            let sIn := Finset.univ.filter fun c : Fin (3 * d + 1) => circArc (3 * d + 1) d c a = true
            have hd1 : Disjoint sEq sOut := Finset.disjoint_left.mpr fun c h1 h2 => by
              simp only [sEq, Finset.mem_singleton] at h1; subst h1
              simp only [sOut, Finset.mem_filter, Finset.mem_univ, true_and, circArc_irrefl] at h2
              cases h2
            have hd2 : Disjoint (sEq ∪ sOut) sIn := Finset.disjoint_left.mpr fun c h1 h2 => by
              simp only [Finset.mem_union, sEq, Finset.mem_singleton, sOut, sIn,
                Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rcases h1 with rfl | h1
              · rw [circArc_irrefl] at h2; cases h2
              · rw [circArc_antisymm (by omega : 2 * d < 3 * d + 1) h1] at h2; cases h2
            have hd3 : Disjoint (sEq ∪ sOut ∪ sIn) S_gap_c := Finset.disjoint_left.mpr fun c h1 h2 => by
              simp only [Finset.mem_union, sEq, Finset.mem_singleton, sOut, sIn, S_gap_c,
                Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rcases h1 with (rfl | h1) | h1
              · exact h2.1 rfl
              · rw [h2.2.1] at h1; cases h1
              · rw [h2.2.2] at h1; cases h1
            have hcov : Finset.univ = sEq ∪ sOut ∪ sIn ∪ S_gap_c := by
              ext c; simp only [Finset.mem_univ, true_iff, Finset.mem_union, sEq, Finset.mem_singleton,
                sOut, sIn, S_gap_c, Finset.mem_filter, true_and]
              by_cases he : a = c
              · exact Or.inl (Or.inl (Or.inl he.symm))
              · cases ho : circArc (3 * d + 1) d a c
                · cases hi : circArc (3 * d + 1) d c a
                  · exact Or.inr ⟨he, rfl, rfl⟩
                  · exact Or.inl (Or.inr rfl)
                · exact Or.inl (Or.inl (Or.inr rfl))
            have hsum := congrArg Finset.card hcov
            rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
                Finset.card_union_of_disjoint hd1, Finset.card_univ, Fintype.card_fin] at hsum
            have hs1 : sEq.card = 1 := Finset.card_singleton a
            have hs2 : sOut.card = d := circArc_outdeg (by omega : d < 3 * d + 1) a
            have hs3 : sIn.card = d := circArc_indeg (by omega : d < 3 * d + 1) a
            omega
          have h1 : (∑ w : TowerVert (d :: ds),
                if towerIsGap (d :: ds) ((a, v') : TowerVert (d :: ds)) w ∧
                   towerIsGap (d :: ds) w ((a, u') : TowerVert (d :: ds)) ∧
                   commonPrefixLen (d :: ds) ((a, u') : TowerVert (d :: ds)) ((a, v') : TowerVert (d :: ds)) >
                     commonPrefixLen (d :: ds) ((a, v') : TowerVert (d :: ds)) w
                then 1 else 0) =
              ∑ c : Fin (3 * d + 1), ∑ w' : TowerVert ds,
                if towerIsGap (d :: ds) ((a, v') : TowerVert (d :: ds)) ((c, w') : TowerVert (d :: ds)) ∧
                   towerIsGap (d :: ds) ((c, w') : TowerVert (d :: ds)) ((a, u') : TowerVert (d :: ds)) ∧
                   commonPrefixLen (d :: ds) ((a, u') : TowerVert (d :: ds)) ((a, v') : TowerVert (d :: ds)) >
                     commonPrefixLen (d :: ds) ((a, v') : TowerVert (d :: ds)) ((c, w') : TowerVert (d :: ds))
                then 1 else 0 :=
            (Equiv.sum_comp (Equiv.refl (Fin (3 * d + 1) × TowerVert ds)) _).symm.trans
              (Fintype.sum_prod_type _)
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, h1]
          have hrow : ∀ c : Fin (3 * d + 1),
              (∑ w' : TowerVert ds,
                if towerIsGap (d :: ds) (a, v') (c, w') ∧ towerIsGap (d :: ds) (c, w') (a, u') ∧
                   commonPrefixLen (d :: ds) (a, u') (a, v') > commonPrefixLen (d :: ds) (a, v') (c, w')
                then 1 else 0) =
              (if c ∈ S_gap_c then towerSize ds else 0) +
              (if c = a then (Finset.univ.filter fun w' : TowerVert ds =>
                towerIsGap ds v' w' ∧ towerIsGap ds w' u' ∧
                commonPrefixLen ds u' v' > commonPrefixLen ds v' w').card else 0) := fun c => by
            by_cases hca : c = a
            · subst hca
              have hnot : c ∉ S_gap_c := by simp [S_gap_c]
              simp only [hnot, ↓reduceIte, zero_add]
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              refine Finset.sum_congr rfl fun w' _ => ?_
              have hiff : (towerIsGap (d :: ds) (c, v') (c, w') ∧
                    towerIsGap (d :: ds) (c, w') (c, u') ∧
                    commonPrefixLen (d :: ds) (c, u') (c, v') >
                      commonPrefixLen (d :: ds) (c, v') (c, w')) ↔
                  (towerIsGap ds v' w' ∧ towerIsGap ds w' u' ∧
                    commonPrefixLen ds u' v' > commonPrefixLen ds v' w') := by
                have hc : commonPrefixLen (d :: ds) (c, u') (c, v') = 1 + commonPrefixLen ds u' v' := by
                  simp [commonPrefixLen]
                have hc2 : commonPrefixLen (d :: ds) (c, v') (c, w') = 1 + commonPrefixLen ds v' w' := by
                  simp [commonPrefixLen]
                rw [hc, hc2]
                refine ⟨fun ⟨hg1, hg2, hlt⟩ => ⟨?_, ?_, by omega⟩, fun ⟨hg1, hg2, hlt⟩ => ⟨?_, ?_, by omega⟩⟩
                · exact ⟨fun h => hg1.1 (by subst h; rfl),
                    by simpa [towerAdj] using hg1.2.1, by simpa [towerAdj] using hg1.2.2⟩
                · exact ⟨fun h => hg2.1 (by subst h; rfl),
                    by simpa [towerAdj] using hg2.2.1, by simpa [towerAdj] using hg2.2.2⟩
                · exact ⟨fun h => hg1.1 (congrArg Prod.snd h),
                    by simpa [towerAdj] using hg1.2.1, by simpa [towerAdj] using hg1.2.2⟩
                · exact ⟨fun h => hg2.1 (congrArg Prod.snd h),
                    by simpa [towerAdj] using hg2.2.1, by simpa [towerAdj] using hg2.2.2⟩
              by_cases hp : towerIsGap ds v' w' ∧ towerIsGap ds w' u' ∧
                  commonPrefixLen ds u' v' > commonPrefixLen ds v' w'
              · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
              · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp]
            · have hac : a ≠ c := Ne.symm hca
              simp only [hca, ↓reduceIte, add_zero]
              by_cases hcg : c ∈ S_gap_c
              · simp only [hcg, ↓reduceIte]
                have hgc := (Finset.mem_filter.mp hcg).2
                rw [← towerVert_card ds, ← Finset.card_univ, Finset.card_eq_sum_ones]
                refine Finset.sum_congr rfl fun w' _ => ?_
                have h1 : (a, v') ≠ (c, w') := fun h => hac (congrArg Prod.fst h)
                have h2 : (c, w') ≠ (a, u') := fun h => hca (congrArg Prod.fst h)
                have hcond : towerIsGap (d :: ds) (a, v') (c, w') ∧
                    towerIsGap (d :: ds) (c, w') (a, u') ∧
                    commonPrefixLen (d :: ds) (a, u') (a, v') >
                      commonPrefixLen (d :: ds) (a, v') (c, w') := by
                  refine ⟨⟨h1, by simp [towerAdj, hac, hgc.2.1], by simp [towerAdj, hca, hgc.2.2]⟩,
                    ⟨h2, by simp [towerAdj, hca, hgc.2.2], by simp [towerAdj, hac, hgc.2.1]⟩, ?_⟩
                  have hc1 : commonPrefixLen (d :: ds) (a, u') (a, v') = 1 + commonPrefixLen ds u' v' := by
                    simp [commonPrefixLen]
                  have hc2 : commonPrefixLen (d :: ds) (a, v') (c, w') = 0 := by
                    simp [commonPrefixLen, hac]
                  omega
                rw [ite_eq_left hcond]
              · simp only [hcg, ↓reduceIte]
                refine Finset.sum_eq_zero fun w' _ => ?_
                rw [ite_eq_right]; rintro ⟨hg1, hg2, _⟩
                apply hcg; refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac, ?_, ?_⟩
                · have := hg1.2.1; simpa [towerAdj, hac] using this
                · have := hg1.2.2; simpa [towerAdj, hca] using this
          simp_rw [hrow, Finset.sum_add_distrib]
          have h1 : (∑ c : Fin (3 * d + 1), if c ∈ S_gap_c then towerSize ds else 0) =
              d * towerSize ds := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, smul_eq_mul, hS_gap_card]
          rw [h1]; simp
        refine ⟨hcap_eq, ?_⟩
        have hpref : commonPrefixLen (d :: ds) (a, u') (a, v') = commonPrefixLen ds u' v' + 1 := by
          rw [commonPrefixLen]; simp [Nat.add_comm]
        trans 2 * (d * towerSize ds +
            (Finset.univ.filter fun w' : TowerVert ds =>
              towerIsGap ds v' w' ∧ towerIsGap ds w' u' ∧
              commonPrefixLen ds u' v' > commonPrefixLen ds v' w').card)
        · congr 1; convert hcnt_eq
        · rw [hcap_eq, hpref, hierCapAux, ← hcap', ← hcnt']; ring
      · -- `a ≠ b`: `commonPrefixLen = 0`, both `towerCap` and triple count are `0`!
        have hgb : a ≠ b ∧ circArc (3 * d + 1) d a b = false ∧ circArc (3 * d + 1) d b a = false :=
          ⟨hab, by simpa [towerAdj, hab] using hgap.2.1,
                by simpa [towerAdj, Ne.symm hab] using hgap.2.2⟩
        have hO : (Finset.univ.filter fun w : TowerVert (d :: ds) =>
            towerAdj (d :: ds) (a, u') w = true ∧ towerAdj (d :: ds) (b, v') w = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _; rcases w with ⟨c, w'⟩
          rintro ⟨h1, h2⟩
          by_cases hac : a = c
          · subst hac
            have h2' : circArc (3 * d + 1) d b a = true := by
              rw [towerAdj, ite_eq_right (Ne.symm hab)] at h2; exact h2
            rw [hgb.2.2] at h2'; cases h2'
          · by_cases hbc : b = c
            · subst hbc
              have h1' : circArc (3 * d + 1) d a b = true := by
                rw [towerAdj, ite_eq_right hab] at h1; exact h1
              rw [hgb.2.1] at h1'; cases h1'
            · simp [towerAdj, hac] at h1; simp [towerAdj, hbc] at h2
              exact circArc_gap_no_common_out (by omega : 2 * d < 3 * d + 1) hgb h1 h2
        have hI : (Finset.univ.filter fun w : TowerVert (d :: ds) =>
            towerAdj (d :: ds) w (a, u') = true ∧ towerAdj (d :: ds) w (b, v') = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _; rcases w with ⟨c, w'⟩
          rintro ⟨h1, h2⟩
          by_cases hca : c = a
          · subst hca; simp [towerAdj, hab] at h2; rw [hgb.2.1] at h2; cases h2
          · by_cases hcb : c = b
            · subst hcb; simp [towerAdj, Ne.symm hab] at h1; rw [hgb.2.2] at h1; cases h1
            · simp [towerAdj, hca] at h1; simp [towerAdj, hcb] at h2
              exact circArc_gap_no_common_in (by omega : 2 * d < 3 * d + 1) hgb h1 h2
        have hcap0 : towerCap (d :: ds) (a, u') (b, v') = 0 := by
          unfold towerCap; rw [hO, hI]; simp
        simp [commonPrefixLen, hab, hierCapAux, hcap0]

/-! ## §4.1. Copied-Row `L¹` KKT Control `(8)` -/

/-- **Theorem 10 (`T54 §4.1 (8)`): Copied-row `L¹` KKT control.** -/
theorem copied_row_L1_kkt_control {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a H δ : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (w : Fin n → ℝ) (hw_sum : ∑ i : Fin n, w i = H)
    (hreopt : ∀ j : Fin n,
      (∑ i : Fin n, (1 - C j i) *
        max 0 (w i - x i * ∑ l : Fin n, C j l * x l * C l i)) - (a * H - traceDensity C x) ≤ δ) :
    let P : Matrix (Fin n) (Fin n) ℝ := C * Matrix.diagonal x * C
    let t : Fin n → ℝ := fun j => ∑ i : Fin n, C i j * x i * P j i
    let q : Fin n → ℝ := fun j => (∑ i : Fin n, C i j * w i) - t j - (a * H - traceDensity C x)
    (∀ j, q j ≤ δ) ∧
    (∑ j : Fin n, x j * q j = 0) ∧
    (∑ j : Fin n, x j * |q j| ≤ 2 * δ) ∧
    (∑ i : Fin n, ∑ j : Fin n,
      x j * (C i j * max 0 (x i * P j i - w i) +
             gapMat C i j * max 0 (w i - x i * P j i)) ≤ δ) := by
  intro P t q
  have hP_entry : ∀ j i, P j i = ∑ l : Fin n, C j l * x l * C l i := fun j i => by
    simp only [P, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hgap_split : ∀ j i, 1 - C j i = C i j + gapMat C i j := fun j i => by
    dsimp [gapMat]; ring
  have hreopt_id : ∀ j : Fin n,
      (∑ i : Fin n, (1 - C j i) * max 0 (w i - x i * P j i)) - (a * H - traceDensity C x) =
      q j + ∑ i : Fin n, (C i j * max 0 (x i * P j i - w i) +
                          gapMat C i j * max 0 (w i - x i * P j i)) := fun j => by
    have hpt : ∀ i, (1 - C j i) * max 0 (w i - x i * P j i) =
        C i j * (w i - x i * P j i) +
        (C i j * max 0 (x i * P j i - w i) + gapMat C i j * max 0 (w i - x i * P j i)) := fun i => by
      rw [hgap_split j i, add_mul]
      have hm : max 0 (w i - x i * P j i) = (w i - x i * P j i) + max 0 (x i * P j i - w i) := by
        rcases le_total 0 (w i - x i * P j i) with hle | hge
        · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
      rw [hm]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    dsimp [q, t]
    have hsub : ∑ i : Fin n, C i j * (w i - x i * P j i) =
        (∑ i : Fin n, C i j * w i) - ∑ i : Fin n, C i j * x i * P j i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
    linarith [hsub]
  have hrem_nn : ∀ i j, 0 ≤ C i j * max 0 (x i * P j i - w i) +
      gapMat C i j * max 0 (w i - x i * P j i) := fun i j =>
    add_nonneg (mul_nonneg (h.C_nonneg i j) (le_max_left _ _))
      (mul_nonneg (h.gap_nonneg i j) (le_max_left _ _))
  have hreopt' : ∀ j : Fin n,
      q j + ∑ i : Fin n, (C i j * max 0 (x i * P j i - w i) +
                          gapMat C i j * max 0 (w i - x i * P j i)) ≤ δ := fun j => by
    rw [← hreopt_id j]
    convert hreopt j using 3 with i
    rw [hP_entry j i]
  have hq_le : ∀ j, q j ≤ δ := fun j => by
    have : 0 ≤ ∑ i : Fin n, (C i j * max 0 (x i * P j i - w i) +
        gapMat C i j * max 0 (w i - x i * P j i)) :=
      Finset.sum_nonneg fun i _ => hrem_nn i j
    linarith [hreopt' j]
  have hq_mean : ∑ j : Fin n, x j * q j = 0 := by
    have hCw : ∑ j : Fin n, x j * ∑ i : Fin n, C i j * w i = a * H := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ j : Fin n, x j * (C i j * w i)
          = ∑ i : Fin n, (∑ j : Fin n, C i j * x j) * w i :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, a * w i := Finset.sum_congr rfl fun i _ => by rw [heq i]
        _ = a * H := by rw [← Finset.mul_sum, hw_sum]
    have ht_sum : ∑ j : Fin n, x j * t j = traceDensity C x := by
      rw [traceDensity_eq_sum]
      dsimp [t]; simp_rw [hP_entry, Finset.mul_sum]
      calc ∑ j : Fin n, ∑ i : Fin n, ∑ l : Fin n, x j * (C i j * x i * (C j l * x l * C l i))
          = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x j * (C i j * x i * (C j l * x l * C l i)) :=
              Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, x i * x j * x l * C i j * C j l * C l i :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun l _ => by ring
    have hconst : ∑ j : Fin n, x j * (a * H - traceDensity C x) = a * H - traceDensity C x := by
      rw [← Finset.sum_mul, h.x_sum, one_mul]
    have hq_split : ∑ j : Fin n, x j * q j =
        (∑ j : Fin n, x j * ∑ i : Fin n, C i j * w i) -
        (∑ j : Fin n, x j * t j) -
        (∑ j : Fin n, x j * (a * H - traceDensity C x)) := by
      dsimp [q]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hq_split, hCw, ht_sum, hconst]; ring
  have hq_L1 : ∑ j : Fin n, x j * |q j| ≤ 2 * δ := by
    have habs : ∀ j, |q j| = 2 * max 0 (q j) - q j := fun j => by
      rcases le_total 0 (q j) with hle | hge
      · rw [abs_of_nonneg hle, max_eq_right hle]; ring
      · rw [abs_of_nonpos hge, max_eq_left hge]; ring
    have hδ_nn : 0 ≤ δ := by
      have : ∑ j : Fin n, x j * q j ≤ ∑ j : Fin n, x j * δ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hq_le j) (h.x_nonneg j)
      rw [hq_mean, ← Finset.sum_mul, h.x_sum, one_mul] at this
      exact this
    have hmax_le : ∑ j : Fin n, x j * max 0 (q j) ≤ δ := by
      calc ∑ j : Fin n, x j * max 0 (q j)
          ≤ ∑ j : Fin n, x j * δ := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (max_le hδ_nn (hq_le j)) (h.x_nonneg j)
        _ = δ := by rw [← Finset.sum_mul, h.x_sum, one_mul]
    calc ∑ j : Fin n, x j * |q j|
        = 2 * (∑ j : Fin n, x j * max 0 (q j)) - ∑ j : Fin n, x j * q j := by
            have hpt : ∀ j, x j * |q j| = 2 * (x j * max 0 (q j)) - x j * q j := fun j => by
              rw [habs j]; ring
            simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ 2 * δ := by rw [hq_mean]; linarith [hmax_le]
  have hsum_rem : ∑ i : Fin n, ∑ j : Fin n,
      x j * (C i j * max 0 (x i * P j i - w i) +
             gapMat C i j * max 0 (w i - x i * P j i)) ≤ δ := by
    rw [Finset.sum_comm]
    have h1 : ∑ j : Fin n, x j * (q j + ∑ i : Fin n,
        (C i j * max 0 (x i * P j i - w i) + gapMat C i j * max 0 (w i - x i * P j i))) ≤
        ∑ j : Fin n, x j * δ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hreopt' j) (h.x_nonneg j)
    rw [← Finset.sum_mul, h.x_sum, one_mul] at h1
    have h2 : ∑ j : Fin n, x j * (q j + ∑ i : Fin n,
        (C i j * max 0 (x i * P j i - w i) + gapMat C i j * max 0 (w i - x i * P j i))) =
        (∑ j : Fin n, x j * q j) + ∑ j : Fin n, ∑ i : Fin n,
        x j * (C i j * max 0 (x i * P j i - w i) + gapMat C i j * max 0 (w i - x i * P j i)) := by
      calc _ = ∑ j : Fin n, (x j * q j + x j * ∑ i : Fin n,
                (C i j * max 0 (x i * P j i - w i) + gapMat C i j * max 0 (w i - x i * P j i))) :=
                Finset.sum_congr rfl fun j _ => mul_add _ _ _
        _ = (∑ j : Fin n, x j * q j) + ∑ j : Fin n, x j * ∑ i : Fin n,
                (C i j * max 0 (x i * P j i - w i) + gapMat C i j * max 0 (w i - x i * P j i)) :=
                Finset.sum_add_distrib
        _ = _ := by
                congr 1; exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    rw [h2, hq_mean, zero_add] at h1
    exact h1
  exact ⟨hq_le, hq_mean, hq_L1, hsum_rem⟩

/-! ## §4.3. Exact Cyclic-Interval Directed-Cut Theorem `(13)–(14)` -/

/-- Cyclic distance `min((b - a) mod m, (a - b) mod m)` on `Fin m`. -/
def cycDist (m : ℕ) (a b : Fin m) : ℕ :=
  min ((b.val + m - a.val) % m) ((a.val + m - b.val) % m)

lemma cycDist_symm (m : ℕ) (a b : Fin m) : cycDist m a b = cycDist m b a :=
  min_comm _ _

lemma cycDist_self (m : ℕ) (a : Fin m) : cycDist m a a = 0 := by
  unfold cycDist
  rw [show a.val + m - a.val = m by omega, Nat.mod_self, min_self]

lemma cycDist_eq_zero_iff {m : ℕ} (a b : Fin m) : cycDist m a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold cycDist at h
    have ha := a.isLt; have hb := b.isLt
    have h1 : (b.val + m - a.val) % m = if a.val ≤ b.val then b.val - a.val else b.val + m - a.val := by
      split_ifs with hle
      · rw [show b.val + m - a.val = (b.val - a.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.val + m - b.val) % m = if b.val ≤ a.val then a.val - b.val else a.val + m - b.val := by
      split_ifs with hle
      · rw [show a.val + m - b.val = (a.val - b.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at h; ext; split_ifs at h <;> omega
  · rintro rfl; exact cycDist_self m a

/-- Reflection `i ↦ (c - i) mod m` on `Fin m`. -/
def cycRef {m : ℕ} (hm : 0 < m) (c : ℕ) (i : Fin m) : Fin m :=
  ⟨(c + m - i.val) % m, Nat.mod_lt _ hm⟩

private lemma cycRef_val {m : ℕ} (hm : 0 < m) (c : ℕ) (i : Fin m) :
    (cycRef hm c i).val = if i.val ≤ c % m then c % m - i.val else c % m + m - i.val := by
  dsimp [cycRef]
  have hmod : (c + m - i.val) % m = (c % m + m - i.val) % m := by
    conv_lhs => rw [← Nat.div_add_mod c m]
    rw [show m * (c / m) + c % m + m - i.val = (c % m + m - i.val) + m * (c / m) by omega,
        Nat.add_mul_mod_self_left]
  rw [hmod]
  exact mod_sub_fin i ⟨c % m, Nat.mod_lt c hm⟩

lemma cycRef_invol {m : ℕ} (hm : 0 < m) (c : ℕ) (i : Fin m) :
    cycRef hm c (cycRef hm c i) = i := by
  ext; rw [cycRef_val hm c, cycRef_val hm c]
  have hi := i.isLt; have hc := Nat.mod_lt c hm
  split_ifs <;> omega

lemma cycDist_ref {m : ℕ} (hm : 0 < m) (c : ℕ) (a b : Fin m) :
    cycDist m (cycRef hm c a) (cycRef hm c b) = cycDist m a b := by
  have hdiff : ∀ x y : Fin m,
      ((cycRef hm c y).val + m - (cycRef hm c x).val) % m = (x.val + m - y.val) % m := fun x y => by
    have hx := x.isLt; have hy := y.isLt; have hc := Nat.mod_lt c hm
    rw [mod_sub_fin (cycRef hm c x) (cycRef hm c y), mod_sub_fin y x,
        cycRef_val hm c x, cycRef_val hm c y]
    split_ifs <;> omega
  unfold cycDist
  rw [hdiff a b, hdiff b a, min_comm]

private lemma cyc_cos_same_side_le {m c z : ℕ} (hm_pos : 0 < m)
    (x y : Fin m) (hxy : x ≠ y)
    (hcx : Real.cos (2 * Real.pi * (((cycRef hm_pos c x).val : ℝ) + 1 / 4) / m) <
           Real.cos (2 * Real.pi * ((x.val : ℝ) + 1 / 4) / m))
    (hcy : Real.cos (2 * Real.pi * (((cycRef hm_pos c y).val : ℝ) + 1 / 4) / m) <
           Real.cos (2 * Real.pi * ((y.val : ℝ) + 1 / 4) / m))
    (hB : 0 < cycDist m (cycRef hm_pos c x) y ∧ cycDist m (cycRef hm_pos c x) y ≤ z) :
    0 < cycDist m x y ∧ cycDist m x y ≤ z := by
  let ref := cycRef hm_pos c
  let θ : Fin m → ℝ := fun i => 2 * Real.pi * ((i.val : ℝ) + 1 / 4) / m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hinv : ∀ i, ref (ref i) = i := cycRef_invol hm_pos c
  have hd_xy2 : cycDist m x (ref y) = cycDist m (ref x) y := by
    have h := cycDist_ref hm_pos c x (ref y)
    change cycDist m (ref x) (ref (ref y)) = cycDist m x (ref y) at h
    rw [hinv y] at h; exact h.symm
  let α : ℝ := Real.pi * ((c % m : ℕ) + 1 / 2 : ℝ) / m
  have hsum_val : ∀ w : Fin m, (ref w).val =
      if w.val ≤ c % m then c % m - w.val else c % m + m - w.val := fun w =>
    cycRef_val hm_pos c w
  have hsum_cos : ∀ w : Fin m, Real.cos (θ (ref w)) = Real.cos (2 * α - θ w) := fun w => by
    have hw := w.isLt; dsimp [θ, α]; rw [hsum_val w]
    split_ifs with h
    · congr 1; rw [Nat.cast_sub h]; field_simp [ne_of_gt hmR]; ring
    · rw [Nat.cast_sub (by omega : w.val ≤ c % m + m), Nat.cast_add,
          show 2 * Real.pi * (((c % m : ℕ) : ℝ) + m - w.val + 1 / 4) / m =
          2 * (Real.pi * (((c % m : ℕ) : ℝ) + 1 / 2) / m) -
          2 * Real.pi * ((w.val : ℝ) + 1 / 4) / m + 2 * Real.pi by
            field_simp [ne_of_gt hmR]; ring, Real.cos_add_two_pi]
  have hsum_sin : ∀ w : Fin m, Real.sin (θ (ref w)) = Real.sin (2 * α - θ w) := fun w => by
    have hw := w.isLt; dsimp [θ, α]; rw [hsum_val w]
    split_ifs with h
    · congr 1; rw [Nat.cast_sub h]; field_simp [ne_of_gt hmR]; ring
    · rw [Nat.cast_sub (by omega : w.val ≤ c % m + m), Nat.cast_add,
          show 2 * Real.pi * (((c % m : ℕ) : ℝ) + m - w.val + 1 / 4) / m =
          2 * (Real.pi * (((c % m : ℕ) : ℝ) + 1 / 2) / m) -
          2 * Real.pi * ((w.val : ℝ) + 1 / 4) / m + 2 * Real.pi by
            field_simp [ne_of_gt hmR]; ring, Real.sin_add_two_pi]
  have hdiff_cos : ∀ w : Fin m,
      Real.cos (θ w) - Real.cos (θ (ref w)) =
      2 * Real.sin α * Real.sin (α - θ w) := fun w => by
    rw [hsum_cos w]
    have h1 : Real.cos (θ w) = Real.cos (α - (α - θ w)) := by congr 1; ring
    have h2 : Real.cos (2 * α - θ w) = Real.cos (α + (α - θ w)) := by congr 1; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  have hpair_diff :
      Real.cos (θ x - θ y) - Real.cos (θ x - θ (ref y)) =
      2 * Real.sin (α - θ x) * Real.sin (α - θ y) := by
    have hcs : Real.cos (θ x - θ (ref y)) = Real.cos (θ x + θ y - 2 * α) := by
      rw [Real.cos_sub, hsum_cos y, hsum_sin y, ← Real.cos_sub]; congr 1; ring
    rw [hcs]
    have h1 : Real.cos (θ x - θ y) = Real.cos ((θ x - α) - (θ y - α)) := by congr 1; ring
    have h2 : Real.cos (θ x + θ y - 2 * α) = Real.cos ((θ x - α) + (θ y - α)) := by congr 1; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    rw [show Real.sin (θ x - α) = -Real.sin (α - θ x) by
          rw [← Real.sin_neg]; congr 1; ring,
        show Real.sin (θ y - α) = -Real.sin (α - θ y) by
          rw [← Real.sin_neg]; congr 1; ring]
    ring
  have hprod : 4 * Real.sin α ^ 2 *
      (Real.cos (θ x - θ y) - Real.cos (θ x - θ (ref y))) =
      2 * (Real.cos (θ x) - Real.cos (θ (ref x))) *
          (Real.cos (θ y) - Real.cos (θ (ref y))) := by
    rw [hpair_diff, hdiff_cos x, hdiff_cos y]; ring
  have hsin_nz : Real.sin α ≠ 0 := fun hs => by
    have := hdiff_cos x; rw [hs, mul_zero, zero_mul] at this; linarith [hcx]
  have hsin_pos : 0 < 4 * Real.sin α ^ 2 := by positivity
  have hRHS_pos : 0 < 2 * (Real.cos (θ x) - Real.cos (θ (ref x))) *
      (Real.cos (θ y) - Real.cos (θ (ref y))) := by nlinarith [hcx, hcy]
  have hsame : Real.cos (θ x - θ (ref y)) ≤ Real.cos (θ x - θ y) := by
    have : 0 < Real.cos (θ x - θ y) - Real.cos (θ x - θ (ref y)) :=
      pos_of_mul_pos_right (by rw [hprod]; exact hRHS_pos) (le_of_lt hsin_pos)
    linarith
  have hdist_le : cycDist m x y ≤ cycDist m (ref x) y := by
    rw [← hd_xy2]
    have hcos_d : ∀ a b : Fin m,
        Real.cos (θ a - θ b) = Real.cos (2 * Real.pi * (cycDist m a b : ℝ) / m) :=
      fun a b => by
        dsimp [θ, cycDist]
        have ha := a.isLt; have hb := b.isLt
        have hsub : 2 * Real.pi * ((a.val : ℝ) + 1 / 4) / m -
            2 * Real.pi * ((b.val : ℝ) + 1 / 4) / m =
            2 * Real.pi * ((a.val : ℝ) - b.val) / m := by ring
        rw [hsub, mod_sub_fin a b, mod_sub_fin b a]
        split_ifs with hle1 hle2
        · have : a.val = b.val := by omega
          simp [this]
        · rcases min_choice (b.val - a.val) (a.val + m - b.val) with hm1 | hm1 <;> rw [hm1]
          · rw [Nat.cast_sub hle1, show 2 * Real.pi * ((a.val : ℝ) - b.val) / m =
                -(2 * Real.pi * ((b.val : ℝ) - a.val) / m) by ring, Real.cos_neg]
          · rw [Nat.cast_sub (by omega : b.val ≤ a.val + m), Nat.cast_add,
                show 2 * Real.pi * ((a.val : ℝ) + m - b.val) / m =
                2 * Real.pi * ((a.val : ℝ) - b.val) / m + 2 * Real.pi by
                  field_simp [ne_of_gt hmR]; ring, Real.cos_add_two_pi]
        · rcases min_choice (b.val + m - a.val) (a.val - b.val) with hm1 | hm1 <;> rw [hm1]
          · rw [Nat.cast_sub (by omega : a.val ≤ b.val + m), Nat.cast_add,
                show 2 * Real.pi * ((b.val : ℝ) + m - a.val) / m =
                2 * Real.pi - 2 * Real.pi * ((a.val : ℝ) - b.val) / m by
                  field_simp [ne_of_gt hmR]; ring, Real.cos_two_pi_sub]
          · rw [Nat.cast_sub (by omega : b.val ≤ a.val)]
        · omega
    rw [hcos_d x y, hcos_d x (ref y)] at hsame
    have hmem : ∀ a b : Fin m,
        2 * Real.pi * (cycDist m a b : ℝ) / m ∈ Set.Icc (0 : ℝ) Real.pi := fun a b => by
      constructor
      · positivity
      · have hle : 2 * cycDist m a b ≤ m := by
          unfold cycDist
          have ha := a.isLt; have hb := b.isLt
          rw [mod_sub_fin a b, mod_sub_fin b a]; split_ifs <;> omega
        have hleR : (2 : ℝ) * (cycDist m a b : ℝ) ≤ m := by exact_mod_cast hle
        rw [div_le_iff₀ hmR]; nlinarith [Real.pi_pos]
    have hle_arg := (Real.strictAntiOn_cos.le_iff_ge (hmem x (ref y)) (hmem x y)).mp hsame
    have hpos : 0 < 2 * Real.pi / m := by positivity
    have : (cycDist m x y : ℝ) ≤ cycDist m x (ref y) :=
      (mul_le_mul_iff_right₀ hpos).mp (by
        rw [show (2 * Real.pi / m) * cycDist m x y = 2 * Real.pi * cycDist m x y / m by ring,
            show (2 * Real.pi / m) * cycDist m x (ref y) = 2 * Real.pi * cycDist m x (ref y) / m by ring]
        exact hle_arg)
    exact_mod_cast this
  have hpos_xy : 0 < cycDist m x y :=
    Nat.pos_of_ne_zero fun h0 => hxy ((cycDist_eq_zero_iff x y).mp h0)
  exact ⟨hpos_xy, le_trans hdist_le hB.2⟩

private lemma cyc_rearr_bound {m z K : ℕ} (hm_pos : 0 < m)
    (hK_le : K ≤ m) (hzk : z ≤ K) (hzm : z ≤ m - K) (h2z_lt_m : 2 * z < m)
    (S : Finset (Fin m)) (hSK : S.card = K) :
    z * (z + 1) ≤ 2 * ∑ l ∈ Finset.Icc 1 z,
      (Finset.univ.filter fun i : Fin m =>
        i ∈ S ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ S).card := by
  let pairCount (T : Finset (Fin m)) : ℕ :=
    (Finset.univ.filter fun q : Fin m × Fin m =>
      q.1 ∈ T ∧ q.2 ∈ T ∧ 0 < cycDist m q.1 q.2 ∧ cycDist m q.1 q.2 ≤ z).card
  have hpc_eq : ∀ T : Finset (Fin m),
      pairCount T + 2 * ∑ l ∈ Finset.Icc 1 z,
        (Finset.univ.filter fun i : Fin m =>
          i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ T).card =
      2 * z * T.card := fun T => by
    -- Each `i ∈ T` has `2 * z` distinct neighbors at cyclic distance `1..z`!
    have hpc_sum : pairCount T = 2 * ∑ l ∈ Finset.Icc 1 z,
        (Finset.univ.filter fun i : Fin m =>
          i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∈ T).card := by
      let fwd := Finset.univ.filter fun q : Fin m × Fin m =>
        q.1 ∈ T ∧ q.2 ∈ T ∧ 0 < (q.2.val + m - q.1.val) % m ∧ (q.2.val + m - q.1.val) % m ≤ z
      let bwd := Finset.univ.filter fun q : Fin m × Fin m =>
        q.1 ∈ T ∧ q.2 ∈ T ∧ 0 < (q.1.val + m - q.2.val) % m ∧ (q.1.val + m - q.2.val) % m ≤ z
      have hU : Finset.univ.filter (fun q : Fin m × Fin m =>
          q.1 ∈ T ∧ q.2 ∈ T ∧ 0 < cycDist m q.1 q.2 ∧ cycDist m q.1 q.2 ≤ z) = fwd ∪ bwd := by
        apply Finset.ext; rintro ⟨a, b⟩
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨_, ha, hb, hpos, hle⟩
          dsimp [cycDist] at hpos hle
          rcases min_choice ((b.val + m - a.val) % m) ((a.val + m - b.val) % m) with hm1 | hm1
          · rw [hm1] at hpos hle; exact Or.inl ⟨Finset.mem_univ _, ha, hb, hpos, hle⟩
          · rw [hm1] at hpos hle; exact Or.inr ⟨Finset.mem_univ _, ha, hb, hpos, hle⟩
        · rintro (⟨_, ha, hb, h1, h2⟩ | ⟨_, ha, hb, h1, h2⟩)
          · have hpos' : 0 < cycDist m a b := by
              have hne : a ≠ b := by
                intro heq; subst heq; rw [show a.val + m - a.val = m by omega, Nat.mod_self] at h1; omega
              exact Nat.pos_of_ne_zero (fun h0 => hne ((cycDist_eq_zero_iff a b).mp h0))
            exact ⟨Finset.mem_univ _, ha, hb, hpos', le_trans (min_le_left _ _) h2⟩
          · have hpos' : 0 < cycDist m a b := by
              have hne : a ≠ b := by
                intro heq; subst heq; rw [show a.val + m - a.val = m by omega, Nat.mod_self] at h1; omega
              exact Nat.pos_of_ne_zero (fun h0 => hne ((cycDist_eq_zero_iff a b).mp h0))
            exact ⟨Finset.mem_univ _, ha, hb, hpos', le_trans (min_le_right _ _) h2⟩
      have hd : Disjoint fwd bwd := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
        simp only [fwd, bwd, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have ha := a.isLt; have hb := b.isLt
        rw [mod_sub_fin a b] at h1; rw [mod_sub_fin b a] at h2
        split_ifs at h1 h2 <;> omega
      have hbwd_eq : bwd.card = fwd.card :=
        Finset.card_bij (fun q _ => (q.2, q.1))
          (fun ⟨a, b⟩ h => by simp only [fwd, bwd, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
          (fun ⟨a, b⟩ h => ⟨(b, a), by simp only [fwd, bwd, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩, rfl⟩)
      have hfwd_eq : fwd.card = ∑ l ∈ Finset.Icc 1 z,
          (Finset.univ.filter fun i : Fin m =>
            i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∈ T).card := by
        let fib : ℕ → Finset (Fin m × Fin m) := fun l =>
          (Finset.univ.filter fun i : Fin m =>
            i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∈ T).image
            (fun i => (i, ⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩))
        have hfeq : fwd = (Finset.Icc 1 z).biUnion fib := by
          ext ⟨a, b⟩
          simp only [fwd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_Icc, fib, Finset.mem_image]
          constructor
          · rintro ⟨ha, hb, h1, h2⟩
            have hbe : (⟨(a.val + (b.val + m - a.val) % m) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = b :=
              Fin.ext (add_mod_sub_cancel_fin a b)
            exact ⟨(b.val + m - a.val) % m, ⟨h1, h2⟩, a, ⟨ha, by rwa [hbe]⟩, Prod.ext rfl hbe⟩
          · rintro ⟨l, ⟨hl1, hl2⟩, i, ⟨hi, hstep⟩, heq⟩
            have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
            dsimp at ha hb; subst ha; subst hb
            have hmod : ((i.val + l) % m + m - i.val) % m = l :=
              mod_add_cancel_fin i (by omega)
            exact ⟨hi, hstep, by rw [hmod]; exact hl1, by rw [hmod]; exact hl2⟩
        have hfd : Set.PairwiseDisjoint (Finset.Icc 1 z : Set ℕ) fib := fun l1 hl1 l2 hl2 hne => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hl1 hl2
          exact Finset.disjoint_left.mpr fun q h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨i2, _, heq⟩
            have hfst := congrArg Prod.fst heq; subst hfst
            have hv := congrArg Fin.val (congrArg Prod.snd heq); dsimp at hv
            exact hne (add_mod_inj_fin i2 (by omega) (by omega) hv.symm)
        rw [hfeq, Finset.card_biUnion hfd]
        exact Finset.sum_congr rfl fun l _ =>
          Finset.card_image_of_injective _ fun i1 i2 h => congrArg Prod.fst h
      dsimp [pairCount]
      rw [hU, Finset.card_union_of_disjoint hd, hbwd_eq, hfwd_eq]; omega
    have hpart : ∀ l ∈ Finset.Icc 1 z,
        (Finset.univ.filter fun i : Fin m =>
          i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∈ T).card +
        (Finset.univ.filter fun i : Fin m =>
          i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ T).card = T.card :=
      fun l _ => by
        have hd : Disjoint
            (Finset.univ.filter fun i : Fin m =>
              i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∈ T)
            (Finset.univ.filter fun i : Fin m =>
              i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ T) :=
          Finset.disjoint_left.mpr fun i h1 h2 => by
            simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
        have hu : (Finset.univ.filter fun i : Fin m =>
            i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∈ T) ∪
          (Finset.univ.filter fun i : Fin m =>
            i ∈ T ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ T) = T := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [← Finset.card_union_of_disjoint hd, hu]
    rw [hpc_sum, ← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpart,
        Finset.sum_const, Nat.card_Icc, smul_eq_mul, show z + 1 - 1 = z by omega, Nat.mul_assoc]
  -- Polarization lemma: reflecting across any diameter `c` and moving singly-occupied pairs
  -- to the side with larger `Real.cos (θ - θ_P)` does NOT decrease `pairCount`!
  -- Choose generic pole `θ_P = -π / (2m)` (equivalently `i ↦ θ_i = 2π(i + 1/4)/m`) so ALL `cos θ_i` are distinct!
  let θ : Fin m → ℝ := fun i => 2 * Real.pi * ((i.val : ℝ) + 1 / 4) / m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  -- Discrete energy `E(T) = ∑_{i ∈ T} cos(θ i)` — wait, use `Nat` key for strong induction!
  let key : Fin m → ℕ := fun i => if 2 * i.val < m then 2 * i.val else 2 * (m - i.val) - 1
  have hkey_cos : ∀ i j : Fin m, key i < key j ↔ Real.cos (θ j) < Real.cos (θ i) := by
    let φ : Fin m → ℝ := fun i =>
      if 2 * i.val < m then 2 * Real.pi * ((i.val : ℝ) + 1 / 4) / m
      else 2 * Real.pi * ((m - i.val : ℕ) - 1 / 4 : ℝ) / m
    have hcos_eq : ∀ i : Fin m, Real.cos (θ i) = Real.cos (φ i) := fun i => by
      dsimp [θ, φ]; split_ifs with hi
      · rfl
      · have harg : 2 * Real.pi * ((m - i.val : ℕ) - 1 / 4 : ℝ) / m =
            2 * Real.pi - 2 * Real.pi * ((i.val : ℝ) + 1 / 4) / m := by
          rw [Nat.cast_sub (le_of_lt i.isLt)]; field_simp [ne_of_gt hmR]; ring
        rw [harg, Real.cos_two_pi_sub]
    have hφ_mem : ∀ i : Fin m, φ i ∈ Set.Icc (0 : ℝ) Real.pi := fun i => by
      dsimp [φ]; have hi_lt := i.isLt; split_ifs with hi
      · constructor
        · positivity
        · have h1 : (2 : ℝ) * i.val + 1 ≤ m := by exact_mod_cast (by omega : 2 * i.val + 1 ≤ m)
          rw [div_le_iff₀ hmR]; nlinarith [Real.pi_pos]
      · constructor
        · have h1 : (1 : ℝ) ≤ (m - i.val : ℕ) := by exact_mod_cast (by omega : 1 ≤ m - i.val)
          rw [le_div_iff₀ hmR]; nlinarith [Real.pi_pos]
        · have h1 : (2 : ℝ) * (m - i.val : ℕ) ≤ m := by exact_mod_cast (by omega : 2 * (m - i.val) ≤ m)
          rw [div_le_iff₀ hmR]; nlinarith [Real.pi_pos]
    have hkey_φ : ∀ i j : Fin m, key i < key j ↔ φ i < φ j := fun i j => by
      dsimp [key, φ]
      have hi_lt := i.isLt; have hj_lt := j.isLt
      have hpos : 0 < 2 * Real.pi / m := by positivity
      split_ifs with hi hj
      · rw [show 2 * Real.pi * ((i.val : ℝ) + 1 / 4) / m = (2 * Real.pi / m) * ((i.val : ℝ) + 1 / 4) by ring,
            show 2 * Real.pi * ((j.val : ℝ) + 1 / 4) / m = (2 * Real.pi / m) * ((j.val : ℝ) + 1 / 4) by ring,
            mul_lt_mul_iff_right₀ hpos]
        constructor <;> intro h
        · have : (i.val : ℝ) < j.val := by exact_mod_cast (by omega : i.val < j.val)
          linarith
        · have : i.val < j.val := by exact_mod_cast (by linarith : (i.val : ℝ) < j.val)
          omega
      · rw [show 2 * Real.pi * ((i.val : ℝ) + 1 / 4) / m = (2 * Real.pi / m) * ((i.val : ℝ) + 1 / 4) by ring,
            show 2 * Real.pi * ((m - j.val : ℕ) - 1 / 4 : ℝ) / m = (2 * Real.pi / m) * ((m - j.val : ℕ) - 1 / 4 : ℝ) by ring,
            mul_lt_mul_iff_right₀ hpos]
        constructor <;> intro h
        · have : (i.val : ℝ) + 1 ≤ (m - j.val : ℕ) := by exact_mod_cast (by omega : i.val + 1 ≤ m - j.val)
          linarith
        · have : i.val < m - j.val := by exact_mod_cast (by linarith : (i.val : ℝ) < (m - j.val : ℕ))
          omega
      · rw [show 2 * Real.pi * ((m - i.val : ℕ) - 1 / 4 : ℝ) / m = (2 * Real.pi / m) * ((m - i.val : ℕ) - 1 / 4 : ℝ) by ring,
            show 2 * Real.pi * ((j.val : ℝ) + 1 / 4) / m = (2 * Real.pi / m) * ((j.val : ℝ) + 1 / 4) by ring,
            mul_lt_mul_iff_right₀ hpos]
        constructor <;> intro h
        · have : ((m - i.val : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (by omega : m - i.val ≤ j.val)
          linarith
        · have : ((m - i.val : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by push_cast; linarith
          have : m - i.val < j.val + 1 := Nat.cast_lt.mp this
          omega
      · rw [show 2 * Real.pi * ((m - i.val : ℕ) - 1 / 4 : ℝ) / m = (2 * Real.pi / m) * ((m - i.val : ℕ) - 1 / 4 : ℝ) by ring,
            show 2 * Real.pi * ((m - j.val : ℕ) - 1 / 4 : ℝ) / m = (2 * Real.pi / m) * ((m - j.val : ℕ) - 1 / 4 : ℝ) by ring,
            mul_lt_mul_iff_right₀ hpos]
        constructor <;> intro h
        · have : ((m - i.val : ℕ) : ℝ) < (m - j.val : ℕ) := by exact_mod_cast (by omega : m - i.val < m - j.val)
          linarith
        · have : m - i.val < m - j.val := by exact_mod_cast (by linarith : ((m - i.val : ℕ) : ℝ) < (m - j.val : ℕ))
          omega
    intro i j
    rw [hkey_φ i j, hcos_eq i, hcos_eq j]
    exact (Real.strictAntiOn_cos.lt_iff_gt (hφ_mem j) (hφ_mem i)).symm
  have hkey_inj : Function.Injective key := fun i j h => by
    by_contra hne
    dsimp [key] at h; have hi := i.isLt; have hj := j.isLt
    have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e)
    split_ifs at h <;> omega
  have hkey_lt : ∀ i : Fin m, key i < m := fun i => by
    dsimp [key]; have := i.isLt; split_ifs <;> omega
  -- Polarization step for ANY `c : ℕ`: move singly-occupied `(i, ref c i)` pairs to smaller `key`
  have hpolarize : ∀ (c : ℕ) (T : Finset (Fin m)),
      let ref := cycRef hm_pos c
      let T' := Finset.univ.filter fun i : Fin m =>
        (i ∈ T ∧ ref i ∈ T) ∨ ((i ∈ T ∨ ref i ∈ T) ∧ key i < key (ref i))
      T'.card = T.card ∧
      pairCount T ≤ pairCount T' ∧
      (∀ i : Fin m, i ∈ T → ref i ∉ T → key (ref i) < key i →
        ∑ j ∈ T', key j < ∑ j ∈ T, key j) := fun c T => by
    intro ref T'
    have hinv : ∀ i, ref (ref i) = i := cycRef_invol hm_pos c
    -- Partition `Fin m` into orbits of `ref`
    have hcard' : T'.card = T.card := by
      have hstep : ∀ i : Fin m,
          (if i ∈ T' then 1 else 0) + (if ref i ∈ T' then 1 else 0) =
          (if i ∈ T then 1 else 0) + (if ref i ∈ T then 1 else 0) := fun i => by
        by_cases hfix : ref i = i
        · simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hfix, lt_self_iff_false,
            and_false, or_false, and_self]
        · have hneq : key i ≠ key (ref i) := fun hk => hfix (hkey_inj hk).symm
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · have h1 : i ∈ T' ↔ i ∈ T ∨ ref i ∈ T := by
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hlt, and_true]; tauto
            have h2 : ref i ∈ T' ↔ i ∈ T ∧ ref i ∈ T := by
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hinv i,
                not_lt_of_gt hlt, and_false, or_false]; tauto
            rw [show (if i ∈ T' then 1 else 0) = if i ∈ T ∨ ref i ∈ T then 1 else 0 by simp [h1],
                show (if ref i ∈ T' then 1 else 0) = if i ∈ T ∧ ref i ∈ T then 1 else 0 by simp [h2]]
            by_cases hi : i ∈ T <;> by_cases hr : ref i ∈ T <;> simp [hi, hr]
          · have h1 : i ∈ T' ↔ i ∈ T ∧ ref i ∈ T := by
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, not_lt_of_gt hgt,
                and_false, or_false]
            have h2 : ref i ∈ T' ↔ i ∈ T ∨ ref i ∈ T := by
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hinv i, hgt,
                and_true]; tauto
            rw [show (if i ∈ T' then 1 else 0) = if i ∈ T ∧ ref i ∈ T then 1 else 0 by simp [h1],
                show (if ref i ∈ T' then 1 else 0) = if i ∈ T ∨ ref i ∈ T then 1 else 0 by simp [h2]]
            by_cases hi : i ∈ T <;> by_cases hr : ref i ∈ T <;> simp [hi, hr]
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hstep i
      simp_rw [Finset.sum_add_distrib] at hsum
      have href_sum : ∀ U : Finset (Fin m),
          ∑ i : Fin m, (if ref i ∈ U then 1 else 0) = ∑ i : Fin m, (if i ∈ U then 1 else 0) :=
        fun U => Finset.sum_equiv
          { toFun := ref, invFun := ref, left_inv := hinv, right_inv := hinv }
          (fun _ => by simp) (fun _ _ => rfl)
      rw [href_sum T', href_sum T] at hsum
      have hT' : ∑ i : Fin m, (if i ∈ T' then 1 else 0) = T'.card := by
        rw [← Finset.sum_filter]; simp
      have hT : ∑ i : Fin m, (if i ∈ T then 1 else 0) = T.card := by
        rw [← Finset.sum_filter]; simp
      omega
    -- Key sum strictly decreases whenever a singly-occupied pair is flipped
    have hkey_sum : ∀ i : Fin m, i ∈ T → ref i ∉ T → key (ref i) < key i →
        ∑ j ∈ T', key j < ∑ j ∈ T, key j := fun i0 hi0 hr0 hlt0 => by
      have hle_pt : ∀ j : Fin m,
          (if j ∈ T' then key j else 0) + (if ref j ∈ T' then key (ref j) else 0) ≤
          (if j ∈ T then key j else 0) + (if ref j ∈ T then key (ref j) else 0) := fun j => by
        by_cases hfix : ref j = j
        · simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hfix, lt_self_iff_false,
            and_false, or_false, and_self, le_refl]
        · have hneq : key j ≠ key (ref j) := fun hk => hfix (hkey_inj hk).symm
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · have h1 : j ∈ T' ↔ j ∈ T ∨ ref j ∈ T := by
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hlt, and_true]; tauto
            have h2 : ref j ∈ T' ↔ j ∈ T ∧ ref j ∈ T := by
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hinv j,
                not_lt_of_gt hlt, and_false, or_false]; tauto
            by_cases hj : j ∈ T
            · by_cases hr : ref j ∈ T
              · simp [h1, h2, hj, hr]
              · simp [h1, h2, hj, hr]
            · by_cases hr : ref j ∈ T
              · simp [h1, h2, hj, hr]; omega
              · simp [h1, h2, hj, hr]
          · have h1 : j ∈ T' ↔ j ∈ T ∧ ref j ∈ T := by
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, not_lt_of_gt hgt,
                and_false, or_false]
            have h2 : ref j ∈ T' ↔ j ∈ T ∨ ref j ∈ T := by
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hinv j, hgt,
                and_true]; tauto
            by_cases hj : j ∈ T
            · by_cases hr : ref j ∈ T
              · simp [h1, h2, hj, hr]
              · simp [h1, h2, hj, hr]; omega
            · by_cases hr : ref j ∈ T
              · simp [h1, h2, hj, hr]
              · simp [h1, h2, hj, hr]
      have hlt_pt : (if i0 ∈ T' then key i0 else 0) + (if ref i0 ∈ T' then key (ref i0) else 0) <
          (if i0 ∈ T then key i0 else 0) + (if ref i0 ∈ T then key (ref i0) else 0) := by
        have h1 : i0 ∈ T' ↔ False := by
          simp [T', hi0, hr0, not_lt_of_gt hlt0]
        have h2 : ref i0 ∈ T' ↔ True := by
          simp [T', hi0, hr0, hinv i0, hlt0]
        simp [h1, h2, hi0, hr0]; exact hlt0
      have hsum_lt := Finset.sum_lt_sum (fun j _ => hle_pt j) ⟨i0, Finset.mem_univ i0, hlt_pt⟩
      simp_rw [Finset.sum_add_distrib] at hsum_lt
      have href_k : ∀ U : Finset (Fin m),
          ∑ j : Fin m, (if ref j ∈ U then key (ref j) else 0) =
          ∑ j : Fin m, (if j ∈ U then key j else 0) := fun U =>
        Finset.sum_equiv
          { toFun := ref, invFun := ref, left_inv := hinv, right_inv := hinv }
          (fun _ => by simp) (fun _ _ => rfl)
      rw [href_k T', href_k T] at hsum_lt
      have h1 : ∑ j : Fin m, (if j ∈ T' then key j else 0) = ∑ j ∈ T', key j := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : ∑ j : Fin m, (if j ∈ T then key j else 0) = ∑ j ∈ T, key j := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      omega
    -- Cosine-based 4-orbit inequality: `pairCount T ≤ pairCount T'`!
    have hpc_le : pairCount T ≤ pairCount T' := by
      -- Sum indicator over the 4-element orbit `{(i,j), (i',j), (i,j'), (i',j')}`!
      let f (U : Finset (Fin m)) (i j : Fin m) : ℕ :=
        if i ∈ U ∧ j ∈ U ∧ 0 < cycDist m i j ∧ cycDist m i j ≤ z then 1 else 0
      have horbit : ∀ i j : Fin m,
          f T i j + f T (ref i) j + f T i (ref j) + f T (ref i) (ref j) ≤
          f T' i j + f T' (ref i) j + f T' i (ref j) + f T' (ref j) (ref i) := by
        intro i j
        -- Wait: last term is `f T' (ref i) (ref j)` (which equals `f T' (ref j) (ref i)` by symmetry!)
        have hsym : ∀ U a b, f U b a = f U a b := fun U a b => by
          dsimp [f]; rw [cycDist_symm]; by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha, hb]
        rw [hsym T' (ref i) (ref j)]
        have hd_eq1 : cycDist m (ref i) (ref j) = cycDist m i j := cycDist_ref hm_pos c i j
        have hd_eq2 : cycDist m i (ref j) = cycDist m (ref i) j := by
          have h := cycDist_ref hm_pos c i (ref j)
          change cycDist m (ref i) (ref (ref j)) = cycDist m i (ref j) at h
          rw [hinv j] at h; exact h.symm
        let A : Prop := 0 < cycDist m i j ∧ cycDist m i j ≤ z
        let B : Prop := 0 < cycDist m (ref i) j ∧ cycDist m (ref i) j ≤ z
        -- Helper: same-side distance ≤ cross distance via cosine formula!
        have hAB : ∀ x y : Fin m, x ≠ y → key x < key (ref x) → key y < key (ref y) →
            (0 < cycDist m (ref x) y ∧ cycDist m (ref x) y ≤ z) →
            (0 < cycDist m x y ∧ cycDist m x y ≤ z) := fun x y hxy hkx hky hB =>
          cyc_cos_same_side_le hm_pos x y hxy
            ((hkey_cos x (ref x)).mp hkx) ((hkey_cos y (ref y)).mp hky) hB
        -- Case analysis on fixed points, `i = j`, `j = ref i`, and generic 4-orbit!
        have hf_eq : ∀ U a b, f U a b = if a ∈ U ∧ b ∈ U then (if 0 < cycDist m a b ∧ cycDist m a b ≤ z then 1 else 0) else 0 :=
          fun U a b => by dsimp [f]; by_cases h1 : a ∈ U <;> by_cases h2 : b ∈ U <;> simp [h1, h2]
        have hmem_lt : ∀ x, key x < key (ref x) → (x ∈ T' ↔ x ∈ T ∨ ref x ∈ T) ∧ (ref x ∈ T' ↔ x ∈ T ∧ ref x ∈ T) :=
          fun x hx => by
            constructor
            · simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hx, and_true]; tauto
            · simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hinv x, not_lt_of_gt hx, and_false, or_false]; tauto
        have hmem_fix : ∀ x, ref x = x → (x ∈ T' ↔ x ∈ T) := fun x hx => by
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hx, lt_self_iff_false, and_false, or_false, and_self]
        have hcore : ∀ x y : Fin m, x ≠ y → x ≠ ref y → key x < key (ref x) → key y < key (ref y) →
            (0 < cycDist m (ref x) y ∧ cycDist m (ref x) y ≤ z → 0 < cycDist m x y ∧ cycDist m x y ≤ z) →
            f T x y + f T (ref x) y + f T x (ref y) + f T (ref x) (ref y) ≤
            f T' x y + f T' (ref x) y + f T' x (ref y) + f T' (ref x) (ref y) := by
          intro x y _ _ hx hy hba
          have hd1 : cycDist m (ref x) (ref y) = cycDist m x y := cycDist_ref hm_pos c x y
          have hd2 : cycDist m x (ref y) = cycDist m (ref x) y := by
            have h := cycDist_ref hm_pos c x (ref y)
            change cycDist m (ref x) (ref (ref y)) = cycDist m x (ref y) at h
            rw [hinv y] at h; exact h.symm
          have hm1 := hmem_lt x hx; have hm2 := hmem_lt y hy
          rw [hf_eq, hf_eq, hf_eq, hf_eq, hf_eq, hf_eq, hf_eq, hf_eq, hd1, hd2]
          simp only [hm1.1, hm1.2, hm2.1, hm2.2]
          by_cases hA : 0 < cycDist m x y ∧ cycDist m x y ≤ z
          · by_cases hB : 0 < cycDist m (ref x) y ∧ cycDist m (ref x) y ≤ z
            · simp only [hA, hB]
              by_cases p1 : x ∈ T <;> by_cases p2 : ref x ∈ T <;>
                by_cases p3 : y ∈ T <;> by_cases p4 : ref y ∈ T <;> simp [p1, p2, p3, p4]
            · simp only [hA, hB, ↓reduceIte]
              by_cases p1 : x ∈ T <;> by_cases p2 : ref x ∈ T <;>
                by_cases p3 : y ∈ T <;> by_cases p4 : ref y ∈ T <;> simp [p1, p2, p3, p4]
          · have hB : ¬(0 < cycDist m (ref x) y ∧ cycDist m (ref x) y ≤ z) := fun h => hA (hba h)
            simp only [hA, hB, ↓reduceIte, ite_self, add_zero, le_refl]
        by_cases hfi : ref i = i
        · have hmi := hmem_fix i hfi
          have hde : cycDist m i (ref j) = cycDist m i j := by
            have h := cycDist_ref hm_pos c i (ref j)
            change cycDist m (ref i) (ref (ref j)) = cycDist m i (ref j) at h
            rw [hfi, hinv j] at h; exact h.symm
          rw [hfi]
          by_cases hfj : ref j = j
          · simp only [hfj, hf_eq, hmi, hmem_fix j hfj, le_refl]
          · have hneqj : key j ≠ key (ref j) := fun hk => hfj (hkey_inj hk).symm
            rcases lt_or_gt_of_ne hneqj with hkj | hkj
            · have hm := hmem_lt j hkj
              simp only [hf_eq, hde, hmi, hm.1, hm.2]
              by_cases hA : 0 < cycDist m i j ∧ cycDist m i j ≤ z
              · simp only [hA]
                by_cases p1 : i ∈ T <;> by_cases p2 : j ∈ T <;> by_cases p3 : ref j ∈ T <;> simp [p1, p2, p3]
              · simp [hA]
            · have hm := hmem_lt (ref j) (by rw [hinv j]; exact hkj)
              rw [hinv j] at hm
              simp only [hf_eq, hde, hmi, hm.1, hm.2]
              by_cases hA : 0 < cycDist m i j ∧ cycDist m i j ≤ z
              · simp only [hA]
                by_cases p1 : i ∈ T <;> by_cases p2 : j ∈ T <;> by_cases p3 : ref j ∈ T <;> simp [p1, p2, p3]
              · simp [hA]
        · by_cases hfj : ref j = j
          · have hmj := hmem_fix j hfj
            have hde : cycDist m (ref i) j = cycDist m i j := by
              have h := cycDist_ref hm_pos c (ref i) j
              change cycDist m (ref (ref i)) (ref j) = cycDist m (ref i) j at h
              rw [hinv i, hfj] at h; exact h.symm
            rw [hfj]
            have hneqi : key i ≠ key (ref i) := fun hk => hfi (hkey_inj hk).symm
            rcases lt_or_gt_of_ne hneqi with hki | hki
            · have hm := hmem_lt i hki
              simp only [hf_eq, hde, hmj, hm.1, hm.2]
              by_cases hA : 0 < cycDist m i j ∧ cycDist m i j ≤ z
              · simp only [hA]
                by_cases p1 : i ∈ T <;> by_cases p2 : ref i ∈ T <;> by_cases p3 : j ∈ T <;> simp [p1, p2, p3]
              · simp [hA]
            · have hm := hmem_lt (ref i) (by rw [hinv i]; exact hki)
              rw [hinv i] at hm
              simp only [hf_eq, hde, hmj, hm.1, hm.2]
              by_cases hA : 0 < cycDist m i j ∧ cycDist m i j ≤ z
              · simp only [hA]
                by_cases p1 : i ∈ T <;> by_cases p2 : ref i ∈ T <;> by_cases p3 : j ∈ T <;> simp [p1, p2, p3]
              · simp [hA]
          · by_cases hij : i = j
            · subst hij
              have hd0 : ¬(0 < cycDist m i i ∧ cycDist m i i ≤ z) := by simp [cycDist_self]
              have hd0r : ¬(0 < cycDist m (ref i) (ref i) ∧ cycDist m (ref i) (ref i) ≤ z) := by simp [cycDist_self]
              rw [hf_eq T i i, hf_eq T (ref i) (ref i), hf_eq T' i i, hf_eq T' (ref i) (ref i)]
              simp only [hd0, hd0r, ↓reduceIte, ite_self, zero_add, add_zero]
              by_cases hp : i ∈ T ∧ ref i ∈ T
              · have h1 : i ∈ T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hp⟩
                have h2 : ref i ∈ T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by rw [hinv i]; exact hp.symm)⟩
                rw [hf_eq, hf_eq, hf_eq, hf_eq]; simp [hp.1, hp.2, h1, h2]
              · have hzero : f T (ref i) i = 0 ∧ f T i (ref i) = 0 :=
                  ⟨by rw [hf_eq, ite_eq_right (fun h => hp h.symm)], by rw [hf_eq, ite_eq_right hp]⟩
                rw [hzero.1, hzero.2]; omega
            · by_cases hirj : i = ref j
              · subst hirj
                rw [hinv j]
                have hd0 : ¬(0 < cycDist m j j ∧ cycDist m j j ≤ z) := by simp [cycDist_self]
                have hd0r : ¬(0 < cycDist m (ref j) (ref j) ∧ cycDist m (ref j) (ref j) ≤ z) := by simp [cycDist_self]
                rw [hf_eq T j j, hf_eq T (ref j) (ref j), hf_eq T' j j, hf_eq T' (ref j) (ref j)]
                simp only [hd0, hd0r, ↓reduceIte, ite_self, add_zero]
                by_cases hp : j ∈ T ∧ ref j ∈ T
                · have h1 : j ∈ T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hp⟩
                  have h2 : ref j ∈ T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by rw [hinv j]; exact hp.symm)⟩
                  rw [hf_eq, hf_eq, hf_eq, hf_eq]; simp [hp.1, hp.2, h1, h2]
                · have hzero : f T (ref j) j = 0 ∧ f T j (ref j) = 0 :=
                    ⟨by rw [hf_eq, ite_eq_right (fun h => hp h.symm)], by rw [hf_eq, ite_eq_right hp]⟩
                  rw [hzero.1, hzero.2]; omega
              · have hneqi : key i ≠ key (ref i) := fun hk => hfi (hkey_inj hk).symm
                have hneqj : key j ≠ key (ref j) := fun hk => hfj (hkey_inj hk).symm
                rcases lt_or_gt_of_ne hneqi with hki | hki <;> rcases lt_or_gt_of_ne hneqj with hkj | hkj
                · exact hcore i j hij hirj hki hkj (hAB i j hij hki hkj)
                · have hkj' : key (ref j) < key (ref (ref j)) := by rw [hinv j]; exact hkj
                  have h := hcore i (ref j) hirj (by rwa [hinv j]) hki hkj'
                    (hAB i (ref j) hirj hki hkj')
                  rw [hinv j] at h; omega
                · have hki' : key (ref i) < key (ref (ref i)) := by rw [hinv i]; exact hki
                  have hne1 : ref i ≠ j := fun h => hirj (by rw [← h, hinv i])
                  have hne2 : ref i ≠ ref j := fun h => hij (by simpa [hinv] using congrArg ref h)
                  have h := hcore (ref i) j hne1 hne2 hki' hkj (hAB (ref i) j hne1 hki' hkj)
                  rw [hinv i] at h; omega
                · have hki' : key (ref i) < key (ref (ref i)) := by rw [hinv i]; exact hki
                  have hkj' : key (ref j) < key (ref (ref j)) := by rw [hinv j]; exact hkj
                  have hne1 : ref i ≠ ref j := fun h => hij (by simpa [hinv] using congrArg ref h)
                  have hne2 : ref i ≠ ref (ref j) := by rw [hinv j]; exact fun h => hirj (by rw [← h, hinv i])
                  have h := hcore (ref i) (ref j) hne1 hne2 hki' hkj' (hAB (ref i) (ref j) hne1 hki' hkj')
                  rw [hinv i, hinv j] at h; omega
      -- Average `horbit` over all `(i, j) ∈ Fin m × Fin m`
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => horbit i j
      have h4 : ∀ U : Finset (Fin m),
          (∑ i : Fin m, ∑ j : Fin m,
            (f U i j + f U (ref i) j + f U i (ref j) + f U (ref i) (ref j))) =
          4 * pairCount U := fun U => by
        have h0 : ∑ i : Fin m, ∑ j : Fin m, f U i j = pairCount U := by
          dsimp [pairCount, f]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
        have h1 : ∑ i : Fin m, ∑ j : Fin m, f U (ref i) j = pairCount U := by
          rw [← h0]
          exact Finset.sum_equiv
            { toFun := ref, invFun := ref, left_inv := hinv, right_inv := hinv }
            (fun _ => by simp) (fun _ _ => rfl)
        have h2 : ∑ i : Fin m, ∑ j : Fin m, f U i (ref j) = pairCount U := by
          rw [← h0]
          exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_equiv
              { toFun := ref, invFun := ref, left_inv := hinv, right_inv := hinv }
              (fun _ => by simp) (fun _ _ => rfl)
        have h3 : ∑ i : Fin m, ∑ j : Fin m, f U (ref i) (ref j) = pairCount U := by
          rw [← h0]
          exact Finset.sum_equiv
            { toFun := ref, invFun := ref, left_inv := hinv, right_inv := hinv }
            (fun _ => by simp) fun i _ =>
              Finset.sum_equiv
                { toFun := ref, invFun := ref, left_inv := hinv, right_inv := hinv }
                (fun _ => by simp) (fun _ _ => rfl)
        calc _ = (∑ i : Fin m, ∑ j : Fin m, f U i j) +
                 (∑ i : Fin m, ∑ j : Fin m, f U (ref i) j) +
                 (∑ i : Fin m, ∑ j : Fin m, f U i (ref j)) +
                 (∑ i : Fin m, ∑ j : Fin m, f U (ref i) (ref j)) := by
                simp only [Finset.sum_add_distrib]
          _ = 4 * pairCount U := by rw [h0, h1, h2, h3]; ring
      -- Fix the last term symmetry in `hsum`
      have hsum' : ∑ i : Fin m, ∑ j : Fin m,
          (f T i j + f T (ref i) j + f T i (ref j) + f T (ref i) (ref j)) ≤
          ∑ i : Fin m, ∑ j : Fin m,
          (f T' i j + f T' (ref i) j + f T' i (ref j) + f T' (ref i) (ref j)) := by
        refine le_trans hsum (le_of_eq (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => ?_))
        congr 1; dsimp [f]; rw [cycDist_symm]; by_cases ha : ref j ∈ T' <;> by_cases hb : ref i ∈ T' <;> simp [ha, hb]
      rw [h4 T, h4 T'] at hsum'; omega
    exact ⟨hcard', hpc_le, hkey_sum⟩
  -- Strong induction on `∑ j ∈ T, key j`!
  have hcard_I0 : (Finset.univ.filter fun i : Fin m => key i < K).card = K := by
    have huniv : Finset.univ.image key = Finset.range m := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_range.mpr (hkey_lt i)
      · rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ,
            Fintype.card_fin, Finset.card_range]
    have hbij : (Finset.univ.filter fun i : Fin m => key i < K).image key =
        Finset.range K := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk
        have hmem : k ∈ Finset.univ.image key := by
          rw [huniv]; exact Finset.mem_range.mpr (by omega)
        rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
        exact ⟨i, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ hkey_inj, hbij, Finset.card_range]
  have hmax : ∀ (s : ℕ) (T : Finset (Fin m)),
      T.card = K → ∑ j ∈ T, key j ≤ s →
      pairCount T ≤ pairCount (Finset.univ.filter fun i : Fin m => key i < K) := by
    intro s
    induction s with
    | zero =>
        intro T hcard hsum0
        have heq : T = Finset.univ.filter fun i : Fin m => key i < K := by
          have : ∀ j ∈ T, key j = 0 := fun j hj =>
            Nat.le_zero.mp (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj) hsum0)
          have hle1 : T.card ≤ 1 := by
            by_contra hgt; push Not at hgt
            rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hne⟩
            exact hne (hkey_inj (by rw [this a ha, this b hb]))
          have hU1 : K ≤ 1 := by omega
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi; rw [this i hi]; have : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩; omega
          · intro hi
            have hUeq : K = 1 := by omega
            have hkey0 : key i = 0 := by omega
            rcases Finset.card_eq_one.mp (by omega : T.card = 1) with ⟨a, rfl⟩
            have ha0 : key a = 0 := this a (Finset.mem_singleton_self a)
            rw [hkey_inj (hkey0.trans ha0.symm)]; exact Finset.mem_singleton_self a
        rw [heq]
    | succ s ih =>
        intro T hcard hsum
        by_cases heq : T = Finset.univ.filter fun i : Fin m => key i < K
        · rw [heq]
        · have hex_a : ∃ a ∈ T, K ≤ key a := by
            by_contra hall; push Not at hall
            have hsub : T ⊆ Finset.univ.filter fun i : Fin m => key i < K :=
              fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
            exact heq (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_I0, hcard]))
          have hex_b : ∃ b : Fin m, b ∉ T ∧ key b < K := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ.filter fun i : Fin m => key i < K) ⊆ T :=
              fun i hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                by_contra hni; exact absurd (hall i hni) (not_le_of_gt hi)
            exact heq (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_I0, hcard])).symm
          rcases hex_a with ⟨a, haT, hka⟩
          rcases hex_b with ⟨b, hbT, hkb⟩
          let c := a.val + b.val
          have href_a : cycRef hm_pos c a = b := by
            ext; dsimp [cycRef, c]
            have hb' := b.isLt
            rw [show a.val + b.val + m - a.val = b.val + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hb']
          obtain ⟨hc', hpc', hks'⟩ := hpolarize c T
          have hdec := hks' a haT (by rwa [href_a]) (by rw [href_a]; omega)
          exact le_trans hpc' (ih _ (by rw [hc', hcard]) (by omega))
  -- Evaluate `pairCount` on the contiguous interval `I_0 = {i : key i < K}`!
  let I0 := Finset.univ.filter fun i : Fin m => key i < K
  have hI0_cross : ∑ l ∈ Finset.Icc 1 z,
      (Finset.univ.filter fun i : Fin m =>
        i ∈ I0 ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ I0).card =
      ∑ l ∈ Finset.Icc 1 z, l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [Finset.mem_Icc] at hl
    -- `I0` is a contiguous cyclic interval of length `K`, and `l ≤ z ≤ min(K, (m - K))`
    -- so it has EXACTLY `l` forward exit points!
    let shift := K / 2
    have hI0_eq : I0 = (Finset.range K).image fun t =>
        ⟨(m - shift + t) % m, Nat.mod_lt _ hm_pos⟩ := by
      ext i; simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      constructor
      · intro hi
        dsimp [key] at hi
        have hi_lt := i.isLt
        by_cases h1 : 2 * i.val < m
        · rw [ite_eq_left h1] at hi
          refine ⟨shift + i.val, by omega, ?_⟩
          ext; dsimp
          rw [show m - shift + (shift + i.val) = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        · rw [ite_eq_right h1] at hi
          refine ⟨shift - (m - i.val), by omega, ?_⟩
          ext; dsimp
          rw [show m - shift + (shift - (m - i.val)) = i.val by omega,
              Nat.mod_eq_of_lt hi_lt]
      · rintro ⟨t, ht, rfl⟩
        change (if 2 * ((m - shift + t) % m) < m then 2 * ((m - shift + t) % m)
                else 2 * (m - ((m - shift + t) % m)) - 1) < K
        by_cases hlt : t < shift
        · have hval : (m - shift + t) % m = m - shift + t := Nat.mod_eq_of_lt (by omega)
          rw [hval, ite_eq_right (by omega)]; omega
        · have hval : (m - shift + t) % m = t - shift := by
            rw [show m - shift + t = (t - shift) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [hval, ite_eq_left (by omega)]; omega
    have hbij : (Finset.univ.filter fun i : Fin m =>
        i ∈ I0 ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ I0) =
        (Finset.Ico (K - l) K).image fun t =>
          ⟨(m - shift + t) % m, Nat.mod_lt _ hm_pos⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_Ico]
      rw [hI0_eq]
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hnot⟩
        refine ⟨t, ⟨?_, ht⟩, rfl⟩
        by_contra hlt; push Not at hlt
        apply hnot
        refine ⟨t + l, by omega, ?_⟩
        ext; dsimp
        rw [Nat.mod_add_mod, show m - shift + t + l = m - shift + (t + l) by omega]
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨⟨t, ht2, rfl⟩, ?_⟩
        rintro ⟨t', ht', heq⟩
        have hv := congrArg Fin.val heq; dsimp at hv
        rw [Nat.mod_add_mod] at hv
        have h1 : m - shift + t + l = (t + l - shift) + m := by omega
        by_cases hc1 : shift ≤ t + l <;> by_cases hc2 : t' < shift
        · rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t + l - shift < m),
              Nat.mod_eq_of_lt (by omega : m - shift + t' < m)] at hv; omega
        · rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t + l - shift < m),
              show m - shift + t' = (t' - shift) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t' - shift < m)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : m - shift + t + l < m),
              Nat.mod_eq_of_lt (by omega : m - shift + t' < m)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : m - shift + t + l < m),
              show m - shift + t' = (t' - shift) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t' - shift < m)] at hv; omega
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Nat.card_Ico]; omega
    · intro t1 ht1 t2 ht2 h
      simp only [Finset.mem_coe, Finset.mem_Ico] at ht1 ht2
      have hv := congrArg Fin.val h; dsimp at hv
      have ht1m : t1 < m := by omega
      have ht2m : t2 < m := by omega
      by_cases c1 : t1 < shift <;> by_cases c2 : t2 < shift
      · rw [Nat.mod_eq_of_lt (by omega : m - shift + t1 < m),
            Nat.mod_eq_of_lt (by omega : m - shift + t2 < m)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : m - shift + t1 < m),
            show m - shift + t2 = (t2 - shift) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t2 - shift < m)] at hv; omega
      · rw [show m - shift + t1 = (t1 - shift) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t1 - shift < m),
            Nat.mod_eq_of_lt (by omega : m - shift + t2 < m)] at hv; omega
      · rw [show m - shift + t1 = (t1 - shift) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t1 - shift < m),
            show m - shift + t2 = (t2 - shift) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t2 - shift < m)] at hv; omega
  have hpc_S_le := hmax (∑ j ∈ S, key j) S hSK (le_refl _)
  have h1 := hpc_eq S
  have h2 := hpc_eq I0
  have hI0_card : I0.card = K := by
    have hbij : I0.image key = Finset.range K := by
      ext k; simp only [I0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk
        have hkm : k < m := by omega
        have : (Finset.univ.image key) = Finset.range m := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact Finset.mem_range.mpr (hkey_lt i)
          · rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ,
                Fintype.card_fin, Finset.card_range]
        have hmem : k ∈ Finset.univ.image key := by
          rw [this]; exact Finset.mem_range.mpr hkm
        rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
        exact ⟨i, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ hkey_inj, hbij, Finset.card_range]
  rw [hI0_card, hI0_cross] at h2
  rw [hSK] at h1
  have htri : 2 * ∑ l ∈ Finset.Icc 1 z, l = z * (z + 1) := by
    clear * -; induction z with
    | zero => simp
    | succ k ih =>
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext x; simp [Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp [Finset.mem_Icc])]
        ring_nf; linarith
  have hsum_le : pairCount S ≤ pairCount I0 := hpc_S_le
  have hbound : z * (z + 1) ≤ 2 * ∑ l ∈ Finset.Icc 1 z,
      (Finset.univ.filter fun i : Fin m =>
        i ∈ S ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ S).card := by
    have : pairCount I0 + 2 * ∑ l ∈ Finset.Icc 1 z, l = 2 * z * K := h2
    omega
  exact hbound

/-- **Theorem 11 (`T54 §4.3 (13)`): Exact cyclic-interval directed-cut bound.**
    For `C_n^{1..d}` with `2 * d < n` and disjoint `U, V ⊆ Fin n` with `z = |U| + |V| + d - n`
    satisfying `0 < z ≤ min(|U|, |V|)`, `e(U, V) ≥ z (z + 1) / 2`. -/
theorem cyclic_interval_directed_cut_bound {n d : ℕ} (hd : 2 * d < n)
    (U V : Finset (Fin n)) (hdisj : Disjoint U V)
    (hz_pos : n < U.card + V.card + d)
    (hz_le_U : U.card + V.card + d - n ≤ U.card)
    (hz_le_V : U.card + V.card + d - n ≤ V.card) :
    let z := U.card + V.card + d - n
    z * (z + 1) ≤ 2 * (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 ∈ U ∧ p.2 ∈ V ∧ circArc n d p.1 p.2 = true).card := by
  intro z
  have hU_V_le : U.card + V.card ≤ n := by
    have := Finset.card_le_univ (U ∪ V)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
    exact this
  let m := U.card + V.card
  have hm_pos : 0 < m := by omega
  have h2z_lt_m : 2 * z < m := by omega
  -- Enumerate `U ∪ V` in strictly increasing order `p : Fin m → Fin n`
  let W := U ∪ V
  have hW_card : W.card = m := Finset.card_union_of_disjoint hdisj
  let p : Fin m ↪o Fin n := W.orderEmbOfFin hW_card
  let S : Finset (Fin m) := Finset.univ.filter fun i => p i ∈ U
  have hS_card : S.card = U.card := by
    have : S.image p = U := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hmem : x ∈ (W : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_union_left V hx)
        rw [← Finset.range_orderEmbOfFin W hW_card] at hmem
        rcases hmem with ⟨i, rfl⟩
        exact ⟨i, hx, rfl⟩
    rw [← this, Finset.card_image_of_injective S p.injective]
  have hstep_arc : ∀ (i : Fin m) (l : ℕ), 1 ≤ l → l ≤ z →
      circArc n d (p i) (p ⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩) = true := fun i l hl1 hlz => by
    unfold circArc; simp only [decide_eq_true_eq]
    have hi := i.isLt
    have hlt_m : l < m := by omega
    -- Between `i` and `i + l mod m` there are strictly `l - 1` elements of `W`, so at most
    -- `n - m` elements outside `W`!
    let j : Fin m := ⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩
    let step : ℕ := ((p j).val + n - (p i).val) % n
    have hne : p i ≠ p j := fun h => by
      have hij : i = j := p.injective h
      have hv : i.val = (i.val + l) % m := congrArg Fin.val hij
      have h0 : ((i.val + l) % m + m - i.val) % m = l := mod_add_cancel_fin i hlt_m
      rw [← hv, show i.val + m - i.val = m by omega, Nat.mod_self] at h0; omega
    have hpos : 0 < step := by
      dsimp [step]; rw [mod_sub_fin (p i) (p j)]
      have hpi := (p i).isLt; have hpj := (p j).isLt
      have hne' : (p i).val ≠ (p j).val := fun h => hne (Fin.ext h)
      split_ifs <;> omega
    -- Count points strictly outside `W` in the forward interval `(p i, p j)`
    let arcPts := Finset.univ.filter fun x : Fin n =>
      0 < (x.val + n - (p i).val) % n ∧ (x.val + n - (p i).val) % n < step
    let inW := (Finset.Ioo 0 l).image fun t => p ⟨(i.val + t) % m, Nat.mod_lt _ hm_pos⟩
    let outW := Finset.univ \ W
    have hsub : arcPts ⊆ inW ∪ outW := fun x hx => by
      by_cases hxW : x ∈ W
      · refine Finset.mem_union_left _ ?_
        have hxW' : x ∈ (W : Set (Fin n)) := Finset.mem_coe.mpr hxW
        rw [← Finset.range_orderEmbOfFin W hW_card] at hxW'
        rcases hxW' with ⟨k, rfl⟩
        simp only [Finset.mem_image, Finset.mem_Ioo, inW]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, arcPts] at hx
        refine ⟨(k.val + m - i.val) % m, ?_, ?_⟩
        · have hk := k.isLt
          have h1 : 0 < (k.val + m - i.val) % m := by
            by_contra h0; push Not at h0
            have hk_eq : k.val = i.val := by
              have hmod := mod_sub_fin i k
              rw [hmod] at h0; split_ifs at h0 <;> omega
            have : k = i := Fin.ext hk_eq
            subst this
            rw [show (p k).val + n - (p k).val = n by omega, Nat.mod_self] at hx
            omega
          have h2 : (k.val + m - i.val) % m < l := by
            by_contra hge; push Not at hge
            have hpk_ge : step ≤ ((p k).val + n - (p i).val) % n := by
              dsimp [step]; rw [mod_sub_fin (p i) (p j), mod_sub_fin (p i) (p k)]
              have hpi := (p i).isLt; have hpj := (p j).isLt; have hpk := (p k).isLt
              have hmono : ∀ a b : Fin m, a < b → (p a).val < (p b).val := fun a b h => p.strictMono h
              rw [mod_sub_fin i k] at hge
              by_cases hsum : i.val + l < m
              · have hjv : j.val = i.val + l := Nat.mod_eq_of_lt hsum
                have hlt1 : (p i).val < (p j).val := hmono i j (by change i.val < j.val; omega)
                by_cases hki : i.val ≤ k.val
                · have hkl : j.val ≤ k.val := by rw [ite_eq_left hki] at hge; omega
                  have hle2 : (p j).val ≤ (p k).val :=
                    match lt_or_eq_of_le hkl with
                    | Or.inl hlt => le_of_lt (hmono j k (by change j.val < k.val; exact hlt))
                    | Or.inr heq => le_of_eq (congrArg (fun t => (p t).val) (Fin.ext heq))
                  split_ifs <;> omega
                · have hlt2 : (p k).val < (p i).val := hmono k i (by change k.val < i.val; omega)
                  split_ifs <;> omega
              · have hjv : j.val = i.val + l - m := by
                  dsimp [j]
                  have hsub : i.val + l = (i.val + l - m) + m := by omega
                  conv_lhs => rw [hsub]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hki_lt : k.val < i.val := by
                  by_contra h0; push Not at h0
                  rw [ite_eq_left h0] at hge; omega
                have hkj : j.val ≤ k.val := by rw [ite_eq_right (by omega)] at hge; omega
                have hlt1 : (p j).val < (p i).val := hmono j i (by change j.val < i.val; omega)
                have hle2 : (p j).val ≤ (p k).val :=
                  match lt_or_eq_of_le hkj with
                  | Or.inl hlt => le_of_lt (hmono j k (by change j.val < k.val; exact hlt))
                  | Or.inr heq => le_of_eq (congrArg (fun t => (p t).val) (Fin.ext heq))
                have hlt3 : (p k).val < (p i).val := hmono k i (by change k.val < i.val; exact hki_lt)
                split_ifs <;> omega
            exact absurd hx.2 (not_lt_of_ge hpk_ge)
          exact ⟨h1, h2⟩
        · congr 1; exact Fin.ext (add_mod_sub_cancel_fin i k)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxW⟩)
    have harc_card : arcPts.card = step - 1 := by
      have hstep_lt : step < n := Nat.mod_lt _ (by omega)
      have heq : arcPts = (Finset.Ioo 0 step).image
          (fun t => ⟨((p i).val + t) % n, Nat.mod_lt _ (by omega)⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, arcPts,
          Finset.mem_image, Finset.mem_Ioo]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨(x.val + n - (p i).val) % n, ⟨h1, h2⟩, Fin.ext (add_mod_sub_cancel_fin (p i) x)⟩
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          rw [mod_add_cancel_fin (p i) (by omega : t < n)]; exact ⟨ht1, ht2⟩
      rw [heq, Finset.card_image_of_injOn]
      · rw [Nat.card_Ioo]; omega
      · intro t1 ht1 t2 ht2 h
        have hm1 : t1 ∈ Finset.Ioo 0 step := ht1
        have hm2 : t2 ∈ Finset.Ioo 0 step := ht2
        simp only [Finset.mem_Ioo] at hm1 hm2
        exact add_mod_inj_fin (p i) (by omega) (by omega) (congrArg Fin.val h)
    have hinW_le : inW.card ≤ l - 1 :=
      le_trans Finset.card_image_le (by simp [Nat.card_Ioo])
    have houtW_eq : outW.card = n - m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hW_card]
    have hcard_le : step - 1 ≤ (l - 1) + (n - m) := by
      calc step - 1 = arcPts.card := harc_card.symm
        _ ≤ (inW ∪ outW).card := Finset.card_le_card hsub
        _ ≤ inW.card + outW.card := Finset.card_union_le _ _
        _ ≤ (l - 1) + (n - m) := Nat.add_le_add hinW_le (le_of_eq houtW_eq)
    refine ⟨hpos, ?_⟩
    have hstep_le : step ≤ l + (n - m) := by omega
    have hld : l + (n - m) ≤ d := by dsimp [z, m] at hlz ⊢; omega
    exact le_trans hstep_le hld
  -- Lower bound `e_A(U, V)` by the sum of forward crossings at steps `1..z` on `Fin m`
  have hsum_le_e :
      (∑ l ∈ Finset.Icc 1 z,
        (Finset.univ.filter fun i : Fin m =>
          i ∈ S ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ S).card) ≤
      (Finset.univ.filter fun q : Fin n × Fin n =>
        q.1 ∈ U ∧ q.2 ∈ V ∧ circArc n d q.1 q.2 = true).card := by
    let target := Finset.univ.filter fun q : Fin n × Fin n =>
      q.1 ∈ U ∧ q.2 ∈ V ∧ circArc n d q.1 q.2 = true
    let fiber : ℕ → Finset (Fin n × Fin n) := fun l =>
      (Finset.univ.filter fun i : Fin m =>
        i ∈ S ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ S).image
        (fun i => (p i, p ⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩))
    have hsub : (Finset.Icc 1 z).biUnion fiber ⊆ target := fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨l, hl, hql⟩
      simp only [Finset.mem_Icc] at hl
      rcases Finset.mem_image.mp hql with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
      have hmemV : p ⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ ∈ V := by
        have hWmem : p ⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ ∈ W := by
          have : p ⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ ∈ (W : Set (Fin n)) := by
            rw [← Finset.range_orderEmbOfFin W hW_card]; exact ⟨_, rfl⟩
          exact Finset.mem_coe.mp this
        rcases Finset.mem_union.mp hWmem with hU | hV
        · exact False.elim (hi.2 hU)
        · exact hV
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hmemV, hstep_arc i l hl.1 hl.2⟩
    have hdisj_f : Set.PairwiseDisjoint (Finset.Icc 1 z : Set ℕ) fiber := fun l1 hl1 l2 hl2 hne => by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hl1 hl2
      exact Finset.disjoint_left.mpr fun q h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i2, _, heq⟩
        have hfst := p.injective (congrArg Prod.fst heq)
        have hsnd := p.injective (congrArg Prod.snd heq)
        subst hfst
        have hv := congrArg Fin.val hsnd; dsimp at hv
        exact hne (add_mod_inj_fin i2 (by omega) (by omega) hv.symm)
    calc _ = ∑ l ∈ Finset.Icc 1 z, (fiber l).card := Finset.sum_congr rfl fun l _ =>
            (Finset.card_image_of_injective _ fun i1 i2 h => p.injective (congrArg Prod.fst h)).symm
      _ = ((Finset.Icc 1 z).biUnion fiber).card := (Finset.card_biUnion hdisj_f).symm
      _ ≤ target.card := Finset.card_le_card hsub
  -- Now prove the circle rearrangement inequality directly on `Fin m` using `Real.cos`!
  -- Define `shift_cross S l` and relate `2 * ∑_{l=1}^z cross(S, l) = 2 * z * |S| - pairCount(S)`
  have hrearr : z * (z + 1) ≤ 2 * ∑ l ∈ Finset.Icc 1 z,
      (Finset.univ.filter fun i : Fin m =>
        i ∈ S ∧ (⟨(i.val + l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ∉ S).card :=
    cyc_rearr_bound hm_pos (by omega) hz_le_U (by omega) h2z_lt_m S hS_card
  omega

/-- **Theorem 12 (`T54 §4.3 (14)`): Half-integral exit row on cyclic interval has zero sharp gain.** -/
theorem cyclic_interval_half_integral_zero_gain {n d : ℕ} (hd : 2 * d < n)
    (U V : Finset (Fin n)) (j : Fin n)
    (hU : U.card = d) (hjU : j ∉ U)
    (hUV : Disjoint U V) (hjV : j ∉ V)
    (sj : ℝ) (hsj : sj = 0 ∨ sj = 1 / 2) :
    let k : ℝ := (d : ℝ) + 1 / 2
    let l : ℝ := (V.card : ℝ) + sj
    let eCut (A B : Finset (Fin n)) : ℝ :=
      ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ∈ A ∧ p.2 ∈ B ∧ circArc n d p.1 p.2 = true).card : ℝ)
    let cost : ℝ :=
      if sj = 0 then (eCut U V + eCut (insert j U) V) / 2
      else (eCut (insert j U) V + eCut U (insert j V)) / 2 + 1 / 8
    (max 0 (l + 2 * k - n)) ^ 2 / 2 ≤ cost ∧
    (∀ p : ℝ, p = 3 * k - n → 0 < p → p * l - cost ≤ p * k - p ^ 2 / 2) := by
  intro k l eCut cost
  have htri_bd : ∀ (A B : Finset (Fin n)), Disjoint A B →
      A.card ≤ d + 1 → B.card + d ≤ n →
      let z : ℤ := (A.card : ℤ) + (B.card : ℤ) + (d : ℤ) - (n : ℤ)
      (max 0 (z : ℝ)) * (max 0 (z : ℝ) + 1) / 2 ≤ eCut A B := fun A B hAB hA hB => by
    intro z
    by_cases hz : z ≤ 0
    · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz
      rw [max_eq_left hzR, zero_mul, zero_div]
      exact Nat.cast_nonneg _
    · push Not at hz
      have hAB_le : A.card + B.card ≤ n := by
        have := Finset.card_le_univ (A ∪ B)
        rw [Finset.card_union_of_disjoint hAB, Fintype.card_fin] at this
        exact this
      have hz_nat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz)
      have hz_eq : z.toNat = A.card + B.card + d - n := by omega
      have hpos : n < A.card + B.card + d := by omega
      have hleA : A.card + B.card + d - n ≤ A.card := by omega
      have hleB : A.card + B.card + d - n ≤ B.card := by omega
      have hbd := cyclic_interval_directed_cut_bound hd A B hAB hpos hleA hleB
      have hbdR : (z.toNat : ℝ) * ((z.toNat : ℝ) + 1) ≤ 2 * eCut A B := by
        have : ((z.toNat * (z.toNat + 1) : ℕ) : ℝ) ≤
            ((2 * (Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 ∈ A ∧ p.2 ∈ B ∧ circArc n d p.1 p.2 = true).card : ℕ) : ℝ) := by
          exact_mod_cast (by rwa [← hz_eq] at hbd)
        push_cast at this; exact this
      have hzR_eq : (z.toNat : ℝ) = max 0 (z : ℝ) := by
        rw [max_eq_right (by exact_mod_cast le_of_lt hz)]
        exact_mod_cast hz_nat
      rw [← hzR_eq]; linarith
  have hUVj_card : (insert j U).card = d + 1 := by rw [Finset.card_insert_of_notMem hjU, hU]
  have hVj_card : (insert j V).card = V.card + 1 := Finset.card_insert_of_notMem hjV
  have hdisj1 : Disjoint (insert j U) V := Finset.disjoint_insert_left.mpr ⟨hjV, hUV⟩
  have hdisj2 : Disjoint U (insert j V) := Finset.disjoint_insert_right.mpr ⟨hjU, hUV⟩
  have hV_le : V.card + d ≤ n := by
    have := Finset.card_le_univ (U ∪ V)
    rw [Finset.card_union_of_disjoint hUV, hU, Fintype.card_fin] at this
    omega
  have hVj_le : (insert j V).card + d ≤ n := by
    have := Finset.card_le_univ (U ∪ insert j V)
    rw [Finset.card_union_of_disjoint hdisj2, hU, Fintype.card_fin] at this
    omega
  have hcost_bd : (max 0 (l + 2 * k - n)) ^ 2 / 2 ≤ cost := by
    rcases hsj with h0 | hhalf
    · dsimp [cost]; rw [ite_eq_left h0]
      let z : ℤ := (d : ℤ) + (V.card : ℤ) + (d : ℤ) - (n : ℤ)
      have hb1 := htri_bd U V hUV (by omega) hV_le
      have hb2 := htri_bd (insert j U) V hdisj1 (by omega) hV_le
      have hz1 : ((U.card : ℤ) + (V.card : ℤ) + (d : ℤ) - (n : ℤ)) = z := by rw [hU]
      have hz2 : (((insert j U).card : ℤ) + (V.card : ℤ) + (d : ℤ) - (n : ℤ)) = z + 1 := by
        rw [hUVj_card]; push_cast; ring
      dsimp only at hb1 hb2
      rw [hz1] at hb1; rw [hz2] at hb2
      have harg : l + 2 * k - n = (z : ℝ) + 1 := by
        dsimp [l, k, z]; rw [h0]; push_cast; ring
      rw [harg]
      by_cases hzm : (z : ℝ) + 1 ≤ 0
      · rw [max_eq_left hzm]
        have h1 : 0 ≤ eCut U V := Nat.cast_nonneg _
        have h2 : 0 ≤ eCut (insert j U) V := Nat.cast_nonneg _
        nlinarith
      · push Not at hzm
        have hz_ge : (0 : ℤ) ≤ z := by
          have : (-1 : ℤ) < z := by exact_mod_cast (by linarith : (-1 : ℝ) < z)
          omega
        have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ (z : ℝ) + 1)]
        rw [max_eq_right hzR] at hb1
        rw [show ((z + 1 : ℤ) : ℝ) = (z : ℝ) + 1 by push_cast; ring,
            max_eq_right (by linarith : (0 : ℝ) ≤ (z : ℝ) + 1)] at hb2
        nlinarith [hb1, hb2]
    · dsimp [cost]; rw [ite_eq_right (by rw [hhalf]; norm_num)]
      let z1 : ℤ := ((d + 1 : ℕ) : ℤ) + (V.card : ℤ) + (d : ℤ) - (n : ℤ)
      have hb1 := htri_bd (insert j U) V hdisj1 (by omega) hV_le
      have hb2 := htri_bd U (insert j V) hdisj2 (by omega) hVj_le
      have hz1 : (((insert j U).card : ℤ) + (V.card : ℤ) + (d : ℤ) - (n : ℤ)) = z1 := by
        rw [hUVj_card]
      have hz2 : ((U.card : ℤ) + ((insert j V).card : ℤ) + (d : ℤ) - (n : ℤ)) = z1 := by
        rw [hU, hVj_card]; dsimp [z1]; ring
      dsimp only at hb1 hb2
      rw [hz1] at hb1; rw [hz2] at hb2
      have harg : l + 2 * k - n = (z1 : ℝ) + 1 / 2 := by
        dsimp [l, k, z1]; rw [hhalf]; push_cast; ring
      rw [harg]
      by_cases hzm : (z1 : ℝ) + 1 / 2 ≤ 0
      · rw [max_eq_left hzm]
        have h1 : 0 ≤ eCut (insert j U) V := Nat.cast_nonneg _
        have h2 : 0 ≤ eCut U (insert j V) := Nat.cast_nonneg _
        nlinarith
      · push Not at hzm
        have hz_ge : (0 : ℤ) ≤ z1 := by
          have : (-1 : ℤ) < z1 := by exact_mod_cast (by linarith : (-1 : ℝ) < z1)
          omega
        have hzR : (0 : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast hz_ge
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ (z1 : ℝ) + 1 / 2)]
        rw [max_eq_right hzR] at hb1 hb2
        nlinarith [hb1, hb2]
  refine ⟨hcost_bd, fun p hp hp_pos => ?_⟩
  let t := l + 2 * k - n
  have hsq : p * t - (max 0 t) ^ 2 / 2 ≤ p ^ 2 / 2 := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht]; nlinarith [sq_nonneg (t - p)]
    · rw [max_eq_left (by linarith)]; nlinarith [hp_pos]
  have hlin : p * l = p * k - p ^ 2 + p * t := by dsimp [t]; rw [hp]; ring
  linarith [hcost_bd, hsq, hlin]

/-! ## §5. Constant-Price Substitution Theorem `(15)–(18)` & Tower Zero-Gain Corollary -/

private lemma subst_case2b {d : ℕ} (hd : 1 ≤ d)
    {a b Ba : ℝ} (ha_hi : a ≤ 1 / 2) (hb_pos : 0 < b) (hb_le : b ≤ a) (hBa_nn : 0 ≤ Ba)
    (R S' K' P L : Fin (3 * d + 1) → ℝ)
    (hR_nn : ∀ i, 0 ≤ R i) (hR_sum : ∑ i : Fin (3 * d + 1), R i = (d : ℝ) + a)
    (hS'_nn : ∀ i, 0 ≤ S' i) (hS'_le : ∀ i, R i + S' i ≤ 1)
    (hK'_nn : ∀ i, 0 ≤ K' i) (hP_nn : ∀ i, 0 ≤ P i)
    (hP_def : ∀ i : Fin (3 * d + 1),
      P i = ∑ l ∈ Finset.Icc 1 d, R ⟨(i.val + (3 * d + 1) - l) % (3 * d + 1), Nat.mod_lt _ (by omega)⟩)
    (I : Finset (Fin (3 * d + 1))) (hkd : d < I.card)
    (hP_lt_b : ∀ i ∈ I, P i < b)
    (hL_def : ∀ i, L i = b * (1 - S' i) + P i * S' i)
    (hL_eq : ∑ i ∈ I, ((b - P i) * S' i - K' i) = (I.card : ℝ) * b - ∑ i ∈ I, (L i + K' i))
    (hL_ge_bR : ∀ i ∈ I, b * R i ≤ L i)
    (start : Fin (3 * d + 1)) (hstart_mem : start ∈ I)
    (hstart_br : ∀ l ∈ Finset.Icc 1 d,
      (⟨(start.val + (3 * d + 1) - l % (3 * d + 1)) % (3 * d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (3 * d + 1)) ∉ I)
    (hsingle : I ≠ (Finset.range I.card).image fun t =>
      (⟨(start.val + t) % (3 * d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (3 * d + 1))) :
    ∑ i ∈ I, ((b - P i) * S' i - K' i) ≤ (d : ℝ) * b + Ba := by
  let m := 3 * d + 1
  have hm_pos : 0 < m := by omega
  let rot (i : Fin m) (t : ℕ) : Fin m := ⟨(i.val + t) % m, Nat.mod_lt _ hm_pos⟩
  let back (i : Fin m) (t : ℕ) : Fin m := ⟨(i.val + m - t % m) % m, Nat.mod_lt _ hm_pos⟩
  have hrot_add : ∀ (i : Fin m) (s t : ℕ), rot (rot i s) t = rot i (s + t) := fun i s t => by
    ext; dsimp [rot]; rw [Nat.mod_add_mod, add_assoc]
  have hrot_back : ∀ (i : Fin m) (l : ℕ), l < m → rot (back i l) l = i := fun i l hl => by
    ext; dsimp [back, rot]; rw [Nat.mod_eq_of_lt hl]; have hi := i.isLt
    by_cases hlt : i.val < l
    · rw [Nat.mod_eq_of_lt (by omega : i.val + m - l < m),
          show i.val + m - l + l = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : i.val + m - l = (i.val - l) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - l < m),
          show i.val - l + l = i.val by omega, Nat.mod_eq_of_lt hi]
  have hback_rot : ∀ (i : Fin m) (l : ℕ), l < m → back (rot i l) l = i := fun i l hl => by
    ext; dsimp [back, rot]; rw [Nat.mod_eq_of_lt hl]; have hi := i.isLt
    by_cases hlt : i.val + l < m
    · rw [Nat.mod_eq_of_lt hlt, show i.val + l + m - l = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : i.val + l = (i.val + l - m) + m := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val + l - m < m),
          show i.val + l - m + m - l = i.val by omega, Nat.mod_eq_of_lt hi]
  have hrot_sub : ∀ (x y : Fin m), rot x ((y.val + m - x.val) % m) = y := fun x y =>
    Fin.ext (add_mod_sub_cancel_fin x y)
  have hrot_inj : ∀ (i : Fin m) (t1 t2 : ℕ), t1 < m → t2 < m → rot i t1 = rot i t2 → t1 = t2 :=
    fun i t1 t2 h1 h2 heq => add_mod_inj_fin i h1 h2 (congrArg Fin.val heq)
  let k := I.card
  rw [hL_eq]
  have hne_I : I.Nonempty := Finset.card_pos.mp (by omega)
  have hex_back : ∀ i : Fin m, ∃ t : ℕ, back i (t + 1) ∈ I := fun i => by
    rcases hne_I with ⟨y, hy⟩
    let s := (i.val + m - y.val) % m
    by_cases h0 : s = 0
    · refine ⟨m - 1, ?_⟩
      have heq : back i (m - 1 + 1) = i := by
        ext; dsimp [back]; rw [show m - 1 + 1 = m by omega, Nat.mod_self,
          show i.val + m - 0 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hiy : i = y := by
        have hmod := mod_sub_fin y i
        dsimp [s] at h0; rw [hmod] at h0
        have hi := i.isLt; have hy' := y.isLt
        exact Fin.ext (by split_ifs at h0 <;> omega)
      rw [heq, hiy]; exact hy
    · refine ⟨s - 1, ?_⟩
      have hs_lt : s < m := Nat.mod_lt _ hm_pos
      have h1 : rot y s = i := hrot_sub y i
      have h2 : back i s = y := by rw [← h1, hback_rot y s hs_lt]
      rw [show s - 1 + 1 = s by omega, h2]; exact hy
  let gapLen (i : Fin m) : ℕ := Nat.find (hex_back i)
  let Q (i : Fin m) : ℝ := ∑ l ∈ Finset.Icc 1 (min (gapLen i) d), R (back i l)
  have hQ_le_P : ∀ i ∈ I, Q i ≤ P i := fun i _ => by
    have h1 : Q i = ∑ l ∈ Finset.Icc 1 (min (gapLen i) d),
        R ⟨(i.val + m - l) % m, Nat.mod_lt _ hm_pos⟩ :=
      Finset.sum_congr rfl fun l hl => by
        simp only [Finset.mem_Icc] at hl
        congr 1; ext; dsimp [back]; rw [Nat.mod_eq_of_lt (by omega : l < m)]
    rw [h1, hP_def i]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun l hl => by simp only [Finset.mem_Icc] at hl ⊢; exact ⟨hl.1, le_trans hl.2 (min_le_right _ _)⟩)
      (fun l _ _ => hR_nn _)
  have hgap_spec : ∀ i : Fin m, back i (gapLen i + 1) ∈ I := fun i => Nat.find_spec (hex_back i)
  have hgap_min : ∀ (i : Fin m) (t : ℕ), t < gapLen i → back i (t + 1) ∉ I :=
    fun i t ht => Nat.find_min (hex_back i) ht
  have hgap_lt_m : ∀ i : Fin m, gapLen i < m := fun i => by
    by_contra hge; push Not at hge
    rcases hne_I with ⟨y, hy⟩
    let s := (i.val + m - y.val) % m
    by_cases h0 : s = 0
    · have heq : back i (m - 1 + 1) = i := by
        ext; dsimp [back]; rw [show m - 1 + 1 = m by omega, Nat.mod_self,
          show i.val + m - 0 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hiy : i = y := by
        have hmod := mod_sub_fin y i
        dsimp [s] at h0; rw [hmod] at h0
        have hi := i.isLt; have hy' := y.isLt
        exact Fin.ext (by split_ifs at h0 <;> omega)
      exact hgap_min i (m - 1) (by omega) (by rw [heq, hiy]; exact hy)
    · have hs_lt : s < m := Nat.mod_lt _ hm_pos
      have h2 : back i s = y := by rw [← hrot_sub y i, hback_rot y s hs_lt]
      exact hgap_min i (s - 1) (by omega) (by rw [show s - 1 + 1 = s by omega, h2]; exact hy)
  -- Each inactive cell belongs to a unique preceding run `back i l` (`i ∈ I, 1 ≤ l ≤ gapLen i`)!
  have hrot_back_sub : ∀ (i : Fin m) (a b : ℕ), b ≤ a → a < m →
      rot (back i a) b = back i (a - b) := fun i a b hba ham => by
    have h1 : rot (back i (a - b)) (a - b) = i := hrot_back i (a - b) (by omega)
    have h2 : rot (rot (back i a) b) (a - b) = i := by
      rw [hrot_add, show b + (a - b) = a by omega]; exact hrot_back i a ham
    have := congrArg (fun z => back z (a - b)) h2
    rw [hback_rot _ (a - b) (by omega)] at this
    exact this
  have hrun_disj : Set.PairwiseDisjoint (I : Set (Fin m))
      (fun i => (Finset.Icc 1 (gapLen i)).image fun l => back i l) := by
    intro i1 hi1 i2 hi2 hne
    exact Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨l1, hl1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨l2, hl2, heq⟩
      simp only [Finset.mem_Icc] at hl1 hl2
      have h1l : l1 < m := by have := hgap_lt_m i1; omega
      have h2l : l2 < m := by have := hgap_lt_m i2; omega
      by_cases hcmp : l1 = l2
      · subst hcmp
        have := congrArg (fun z => rot z l1) heq
        rw [hrot_back i1 l1 h1l, hrot_back i2 l1 h1l] at this
        exact hne this.symm
      · rcases lt_or_gt_of_ne hcmp with hlt | hgt
        · have hi1' : back i2 (l2 - l1) = i1 := by
            have h := congrArg (fun z => rot z l1) heq
            rw [hrot_back i1 l1 h1l, hrot_back_sub i2 l2 l1 (le_of_lt hlt) h2l] at h
            exact h
          exact hgap_min i2 (l2 - l1 - 1) (by omega)
            (by rw [show l2 - l1 - 1 + 1 = l2 - l1 by omega, hi1']; exact hi1)
        · have hi2' : back i1 (l1 - l2) = i2 := by
            have h := congrArg (fun z => rot z l2) heq.symm
            rw [hrot_back i2 l2 h2l, hrot_back_sub i1 l1 l2 (le_of_lt hgt) h1l] at h
            exact h
          exact hgap_min i1 (l1 - l2 - 1) (by omega)
            (by rw [show l1 - l2 - 1 + 1 = l1 - l2 by omega, hi2']; exact hi2)
  -- Every inactive cell lies in `⋃_{i ∈ I} run(i)`!
  have hrun_cov : (Finset.univ \ I) =
      I.biUnion (fun i => (Finset.Icc 1 (gapLen i)).image fun l => back i l) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hx_not
      have hex_fwd : ∃ t : ℕ, rot x (t + 1) ∈ I := by
        rcases hne_I with ⟨y, hy⟩
        have hne_xy : x ≠ y := fun h => hx_not (h ▸ hy)
        let s := (y.val + m - x.val) % m
        have hs_pos : 0 < s := by
          by_contra h0; push Not at h0
          have hmod := mod_sub_fin x y
          dsimp [s] at h0; rw [hmod] at h0
          have hx := x.isLt; have hy' := y.isLt
          exact hne_xy (Fin.ext (by split_ifs at h0 <;> omega))
        refine ⟨s - 1, ?_⟩
        rw [show s - 1 + 1 = s by omega, hrot_sub x y]; exact hy
      let t := Nat.find hex_fwd
      have ht_mem : rot x (t + 1) ∈ I := Nat.find_spec hex_fwd
      have ht_lt : t + 1 < m := by
        by_contra hge; push Not at hge
        rcases hne_I with ⟨y, hy⟩
        have hne_xy : x ≠ y := fun h => hx_not (h ▸ hy)
        let s := (y.val + m - x.val) % m
        have hs_pos : 0 < s := by
          by_contra h0; push Not at h0
          have hmod := mod_sub_fin x y
          dsimp [s] at h0; rw [hmod] at h0
          have hx := x.isLt; have hy' := y.isLt
          exact hne_xy (Fin.ext (by split_ifs at h0 <;> omega))
        have hs_lt : s < m := Nat.mod_lt _ hm_pos
        exact Nat.find_min hex_fwd (by omega : s - 1 < t)
          (by rw [show s - 1 + 1 = s by omega, hrot_sub x y]; exact hy)
      have hgap_ge : t + 1 ≤ gapLen (rot x (t + 1)) := by
        by_contra hlt; push Not at hlt
        let g := gapLen (rot x (t + 1))
        have hmem_back : back (rot x (t + 1)) (g + 1) ∈ I := hgap_spec _
        have hback_eq : back (rot x (t + 1)) (g + 1) = rot x (t - g) := by
          have h1 : rot (rot x (t - g)) (g + 1) = rot x (t + 1) := by
            rw [hrot_add, show t - g + (g + 1) = t + 1 by omega]
          rw [← h1, hback_rot _ (g + 1) (by omega)]
        rw [hback_eq] at hmem_back
        by_cases htg : g = t
        · rw [htg, Nat.sub_self] at hmem_back
          have : rot x 0 = x := Fin.ext (by dsimp [rot]; exact Nat.mod_eq_of_lt x.isLt)
          rw [this] at hmem_back; exact hx_not hmem_back
        · exact Nat.find_min hex_fwd (by omega : t - g - 1 < t)
            (by rw [show t - g - 1 + 1 = t - g by omega]; exact hmem_back)
      exact ⟨rot x (t + 1), ht_mem, t + 1, ⟨by omega, hgap_ge⟩, hback_rot x (t + 1) ht_lt⟩
    · rintro ⟨i, _, l, ⟨hl1, hlg⟩, rfl⟩
      have hm := hgap_min i (l - 1) (by omega)
      rwa [show l - 1 + 1 = l by omega] at hm
  -- Sum of `gapLen` over `I` equals `m - k`!
  have hrun_inj : ∀ (i : Fin m), Set.InjOn (fun l => back i l) (Finset.Icc 1 (gapLen i) : Set ℕ) := by
    intro i l1 hl1 l2 hl2 heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hl1 hl2
    have h1l : l1 < m := by have := hgap_lt_m i; omega
    have h2l : l2 < m := by have := hgap_lt_m i; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := congrArg (fun z => rot z l1) heq
      rw [hrot_back i l1 h1l, hrot_back_sub i l2 l1 (le_of_lt hlt) h2l] at h
      have h' := congrArg (fun z => rot z (l2 - l1)) h
      rw [hrot_back i (l2 - l1) (by omega)] at h'
      have := hrot_inj i (l2 - l1) 0 (by omega) hm_pos (by
        rw [h']; exact Fin.ext (by dsimp [rot]; exact (Nat.mod_eq_of_lt i.isLt).symm))
      omega
    · have h := congrArg (fun z => rot z l2) heq.symm
      rw [hrot_back i l2 h2l, hrot_back_sub i l1 l2 (le_of_lt hgt) h1l] at h
      have h' := congrArg (fun z => rot z (l1 - l2)) h
      rw [hrot_back i (l1 - l2) (by omega)] at h'
      have := hrot_inj i (l1 - l2) 0 (by omega) hm_pos (by
        rw [h']; exact Fin.ext (by dsimp [rot]; exact (Nat.mod_eq_of_lt i.isLt).symm))
      omega
  have hrun_card : ∀ i : Fin m,
      ((Finset.Icc 1 (gapLen i)).image fun l => back i l).card = gapLen i := fun i => by
    rw [Finset.card_image_of_injOn (hrun_inj i)]; simp [Nat.card_Icc]
  have hsum_gap : ∑ i ∈ I, gapLen i = m - k := by
    have := congrArg Finset.card hrun_cov
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_biUnion hrun_disj] at this
    simp_rw [hrun_card] at this
    exact this.symm
  -- `∑_{x ∉ I} R x ≤ ∑_{i ∈ I} Q i + F` where `F = ∑_{i ∈ I} (gapLen i - d)`!
  let F : ℕ := ∑ i ∈ I, (gapLen i - d)
  have hR_out_le : ∑ x ∈ Finset.univ \ I, R x ≤ (∑ i ∈ I, Q i) + (F : ℝ) := by
    rw [hrun_cov, Finset.sum_biUnion hrun_disj]
    have hF_cast : (F : ℝ) = ∑ i ∈ I, ((gapLen i - d : ℕ) : ℝ) := by dsimp [F]; push_cast; rfl
    rw [hF_cast, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_image (hrun_inj i)]
    dsimp only [Q]
    by_cases hgd : gapLen i ≤ d
    · rw [min_eq_left hgd, Nat.sub_eq_zero_of_le hgd, Nat.cast_zero, add_zero]
    · push Not at hgd
      rw [show min (gapLen i) d = d by omega]
      have hsplit : Finset.Icc 1 (gapLen i) = Finset.Icc 1 d ∪ Finset.Icc (d + 1) (gapLen i) := by
        ext l; simp [Finset.mem_Icc]; omega
      have hdj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) (gapLen i)) :=
        Finset.disjoint_left.mpr fun l h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdj]
      have htail : ∑ l ∈ Finset.Icc (d + 1) (gapLen i), R (back i l) ≤ ((gapLen i - d : ℕ) : ℝ) := by
        calc _ ≤ ∑ _l ∈ Finset.Icc (d + 1) (gapLen i), (1 : ℝ) :=
                Finset.sum_le_sum fun l _ => by linarith [hS'_le (back i l), hS'_nn (back i l)]
          _ = ((Finset.Icc (d + 1) (gapLen i)).card : ℝ) := by simp
          _ = ((gapLen i - d : ℕ) : ℝ) := by simp [Nat.card_Icc]
      linarith
  -- Heavy active set `H := {i ∈ I | R i > 1 - b}`
  let Hset := I.filter fun i => 1 - b < R i
  have hH_br : ∀ i ∈ Hset, ∀ l ∈ Finset.Icc 1 d, rot i l ∉ I := fun i hi l hl hmem => by
    simp only [Hset, Finset.mem_filter] at hi
    have hRi_gt_b : b < R i := by linarith [hb_le, ha_hi]
    have hle : R i ≤ P (rot i l) := by
      rw [hP_def (rot i l)]
      have h1 := Finset.single_le_sum
        (f := fun l' => R ⟨((rot i l).val + m - l') % m, Nat.mod_lt _ hm_pos⟩)
        (fun l' _ => hR_nn _) hl
      have heq : (⟨((rot i l).val + m - l) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i := by
        have := hback_rot i l (by simp only [Finset.mem_Icc] at hl; omega)
        convert this using 1; ext; dsimp [back]
        rw [Nat.mod_eq_of_lt (by simp only [Finset.mem_Icc] at hl; omega : l < m)]
      rwa [heq] at h1
    linarith [hle, hP_lt_b (rot i l) hmem]
  -- `Hset.card * d ≤ m - k ≤ 2 * d`, hence `Hset.card ≤ 2`!
  have hH_disj : Set.PairwiseDisjoint (Hset : Set (Fin m))
      (fun i => (Finset.Icc 1 d).image fun l => rot i l) := by
    intro i1 hi1 i2 hi2 hne
    exact Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨l1, hl1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨l2, hl2, heq⟩
      simp only [Finset.mem_Icc] at hl1 hl2
      by_cases hc : l1 = l2
      · subst hc
        have := congrArg (fun z => back z l1) heq
        rw [hback_rot i1 l1 (by omega), hback_rot i2 l1 (by omega)] at this
        exact hne this.symm
      · rcases lt_or_gt_of_ne hc with hlt | hgt
        · have hi1_eq : rot i2 (l2 - l1) = i1 := by
            have h := congrArg (fun z => back z l1) heq
            rw [hback_rot i1 l1 (by omega)] at h
            have : back (rot i2 l2) l1 = rot i2 (l2 - l1) := by
              have h1 : rot (rot i2 (l2 - l1)) l1 = rot i2 l2 := by
                rw [hrot_add, show l2 - l1 + l1 = l2 by omega]
              rw [← h1, hback_rot _ l1 (by omega)]
            rwa [this] at h
          exact hH_br i2 hi2 (l2 - l1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (by rw [hi1_eq]; exact (Finset.mem_filter.mp hi1).1)
        · have hi2_eq : rot i1 (l1 - l2) = i2 := by
            have h := congrArg (fun z => back z l2) heq.symm
            rw [hback_rot i2 l2 (by omega)] at h
            have : back (rot i1 l1) l2 = rot i1 (l1 - l2) := by
              have h1 : rot (rot i1 (l1 - l2)) l2 = rot i1 l1 := by
                rw [hrot_add, show l1 - l2 + l2 = l1 by omega]
              rw [← h1, hback_rot _ l2 (by omega)]
            rwa [this] at h
          exact hH_br i1 hi1 (l1 - l2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (by rw [hi2_eq]; exact (Finset.mem_filter.mp hi2).1)
  have hH_sub : Hset.biUnion (fun i => (Finset.Icc 1 d).image fun l => rot i l) ⊆ Finset.univ \ I := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxl⟩
    rcases Finset.mem_image.mp hxl with ⟨l, hl, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hH_br i hi l hl⟩
  have hH_le_2 : Hset.card * d ≤ m - k := by
    have hcard_b : (Hset.biUnion (fun i => (Finset.Icc 1 d).image fun l => rot i l)).card =
        Hset.card * d := by
      rw [Finset.card_biUnion hH_disj]
      have h1 : ∀ i ∈ Hset, ((Finset.Icc 1 d).image fun l => rot i l).card = d := fun i _ => by
        rw [Finset.card_image_of_injOn]
        · simp [Nat.card_Icc]
        · intro l1 hl1 l2 hl2 h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hl1 hl2
          exact hrot_inj i l1 l2 (by omega) (by omega) h
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    calc Hset.card * d = _ := hcard_b.symm
      _ ≤ (Finset.univ \ I).card := Finset.card_le_card hH_sub
      _ = m - k := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  -- Inequality `(17)`: `∑_{i ∈ I} L i ≥ b * (d + a - F - Hset.card * b)`!
  have h17 : b * ((d : ℝ) + a - (F : ℝ) - (Hset.card : ℝ) * b) ≤ ∑ i ∈ I, L i := by
    have hpt : ∀ i ∈ I,
        b * (R i + Q i) - (if i ∈ Hset then b ^ 2 else 0) ≤ L i := fun i hi => by
      by_cases hH : i ∈ Hset
      · rw [ite_eq_left hH]
        have hQb : Q i < b := lt_of_le_of_lt (hQ_le_P i hi) (hP_lt_b i hi)
        nlinarith [hL_ge_bR i hi, hQb, hb_pos]
      · rw [ite_eq_right hH, sub_zero]
        have hRi : R i ≤ 1 - b := by
          by_contra hgt; push Not at hgt
          exact hH (Finset.mem_filter.mpr ⟨hi, hgt⟩)
        have h1 : b * R i + (1 - R i) * P i ≤ L i := by
          rw [hL_def i]
          have hsub : 0 ≤ (b - P i) * (1 - R i - S' i) :=
            mul_nonneg (sub_nonneg.mpr (le_of_lt (hP_lt_b i hi))) (sub_nonneg.mpr (by linarith [hS'_le i]))
          linarith
        nlinarith [h1, hQ_le_P i hi, hRi, hP_nn i, hb_pos]
    have hsum := Finset.sum_le_sum hpt
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hH_sum : ∑ i ∈ I, (if i ∈ Hset then b ^ 2 else 0) = (Hset.card : ℝ) * b ^ 2 := by
      have hfeq : I.filter (fun i => i ∈ Hset) = Hset := by
        ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => (Finset.mem_filter.mp h).1
      rw [← Finset.sum_filter, hfeq]; simp
    rw [hH_sum] at hsum
    have hR_tot : (d : ℝ) + a - (F : ℝ) ≤ (∑ i ∈ I, R i) + ∑ i ∈ I, Q i := by
      have hsp := Finset.sum_sdiff (Finset.subset_univ I) (f := R)
      linarith [hsp, hR_sum, hR_out_le]
    nlinarith [hsum, hR_tot, hb_pos]
  -- Finish `(17)` by checking `Hset.card = 2` vs `Hset.card ≤ 1`!
  have hL_ge_K : ∑ i ∈ I, L i ≤ ∑ i ∈ I, (L i + K' i) :=
    Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (hK'_nn i)
  by_cases hH2 : Hset.card = 2
  · -- `2 * d ≤ m - k = 3d + 1 - k ≤ 2d` ⇒ `k = d + 1`, `m - k = 2d`, and `F = 0`!
    have hk_eq : k = d + 1 := by
      have : 2 * d ≤ m - k := by rw [← hH2]; exact hH_le_2
      dsimp [m, k] at *; omega
    have hF0 : F = 0 := by
      by_contra hFpos
      have ⟨i0, hi0, hgt⟩ : ∃ i ∈ I, d < gapLen i := by
        by_contra hall; push Not at hall
        exact hFpos (Finset.sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (hall i hi))
      have hne_pair : ∃ i1 ∈ I, i1 ≠ i0 ∧ d ≤ gapLen i1 := by
        have hbi := hH_sub
        by_contra hall; push Not at hall
        have hcard_all : (Finset.univ \ I).card = 2 * d := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
        have hsub_eq : Hset.biUnion (fun i => (Finset.Icc 1 d).image fun l => rot i l) = Finset.univ \ I := by
          apply Finset.eq_of_subset_of_card_le hbi
          rw [hcard_all, Finset.card_biUnion hH_disj]
          have h1 : ∀ i ∈ Hset, ((Finset.Icc 1 d).image fun l => rot i l).card = d := fun i _ => by
            rw [Finset.card_image_of_injOn]
            · simp [Nat.card_Icc]
            · intro l1 hl1 l2 hl2 h; simp only [Finset.mem_coe, Finset.mem_Icc] at hl1 hl2
              exact hrot_inj i l1 l2 (by omega) (by omega) h
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hH2]
        have hrun_stay : ∀ (a0 j0 : Fin m), a0 ∈ Hset → j0 ∈ I →
            rot a0 1 ∈ (Finset.Icc 1 (gapLen j0)).image (fun l => back j0 l) →
            ∀ s ∈ Finset.Icc 1 d, rot a0 s ∈ (Finset.Icc 1 (gapLen j0)).image (fun l => back j0 l) := by
          intro a0 j0 ha0 hj0 hx1 s hs
          simp only [Finset.mem_Icc] at hs
          rcases hs with ⟨hs1, hsd⟩
          induction s with
          | zero => omega
          | succ s ih =>
              by_cases hs0 : s = 0
              · subst hs0; exact hx1
              · have hprev := ih (by omega) (by omega)
                rcases Finset.mem_image.mp hprev with ⟨l, hl, heq⟩
                simp only [Finset.mem_Icc] at hl
                have hlm : l < m := by have := hgap_lt_m j0; omega
                have hne1 : l ≠ 1 := by
                  intro hl1; subst hl1
                  have hj_eq : rot a0 (s + 1) = j0 := by
                    have h := congrArg (fun z => rot z 1) heq
                    rw [hrot_back j0 1 (by omega), hrot_add] at h; exact h.symm
                  exact hH_br a0 ha0 (s + 1) (Finset.mem_Icc.mpr ⟨by omega, hsd⟩) (by rwa [hj_eq])
                refine Finset.mem_image.mpr ⟨l - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
                have h := congrArg (fun z => rot z 1) heq
                rw [hrot_back_sub j0 l 1 (by omega) hlm, hrot_add] at h
                exact h
        rcases Finset.card_eq_two.mp hH2 with ⟨a1, a2, h12, hH_eq⟩
        have ha1_m : a1 ∈ Hset := by rw [hH_eq]; simp
        have ha2_m : a2 ∈ Hset := by rw [hH_eq]; simp
        have hx1 : rot a1 1 ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hH_br a1 ha1_m 1 (Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩)⟩
        have hx2 : rot a2 1 ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hH_br a2 ha2_m 1 (Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩)⟩
        rw [hrun_cov, Finset.mem_biUnion] at hx1 hx2
        rcases hx1 with ⟨j1, hj1, hxj1⟩
        rcases hx2 with ⟨j2, hj2, hxj2⟩
        have hdj1 : d ≤ gapLen j1 := by
          have hsub1 : (Finset.Icc 1 d).image (fun s => rot a1 s) ⊆
              (Finset.Icc 1 (gapLen j1)).image fun l => back j1 l := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
            exact hrun_stay a1 j1 ha1_m hj1 hxj1 s hs
          calc d = ((Finset.Icc 1 d).image fun s => rot a1 s).card := by
                  rw [Finset.card_image_of_injOn (fun l1 hl1 l2 hl2 h => by
                    simp only [Finset.mem_coe, Finset.mem_Icc] at hl1 hl2
                    exact hrot_inj a1 l1 l2 (by omega) (by omega) h)]
                  simp [Nat.card_Icc]
            _ ≤ _ := Finset.card_le_card hsub1
            _ = gapLen j1 := hrun_card j1
        have hdj2 : d ≤ gapLen j2 := by
          have hsub2 : (Finset.Icc 1 d).image (fun s => rot a2 s) ⊆
              (Finset.Icc 1 (gapLen j2)).image fun l => back j2 l := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
            exact hrun_stay a2 j2 ha2_m hj2 hxj2 s hs
          calc d = ((Finset.Icc 1 d).image fun s => rot a2 s).card := by
                  rw [Finset.card_image_of_injOn (fun l1 hl1 l2 hl2 h => by
                    simp only [Finset.mem_coe, Finset.mem_Icc] at hl1 hl2
                    exact hrot_inj a2 l1 l2 (by omega) (by omega) h)]
                  simp [Nat.card_Icc]
            _ ≤ _ := Finset.card_le_card hsub2
            _ = gapLen j2 := hrun_card j2
        have hne_j : j1 ≠ j2 := by
          intro heq; subst heq
          rcases Finset.mem_image.mp hxj1 with ⟨l1, hl1, he1⟩
          rcases Finset.mem_image.mp hxj2 with ⟨l2, hl2, he2⟩
          simp only [Finset.mem_Icc] at hl1 hl2
          have h1l : l1 < m := by have := hgap_lt_m j1; omega
          have h2l : l2 < m := by have := hgap_lt_m j1; omega
          rcases lt_trichotomy l1 l2 with hlt | rfl | hgt
          · have ha1_eq : back j1 (l1 + 1) = a1 := by
              have h := congrArg (fun z => back z 1) he1
              rw [hback_rot a1 1 (by omega)] at h
              have : back (back j1 l1) 1 = back j1 (l1 + 1) := by
                have := hrot_back_sub j1 (l1 + 1) 1 (by omega) (by omega)
                rw [show l1 + 1 - 1 = l1 by omega] at this
                have h' := congrArg (fun z => back z 1) this
                rw [hback_rot _ 1 (by omega)] at h'; exact h'.symm
              rwa [this] at h
            exact hgap_min j1 l1 (by omega) (by rw [ha1_eq]; exact (Finset.mem_filter.mp ha1_m).1)
          · have h := congrArg (fun z => back z 1) (he1.symm.trans he2)
            rw [hback_rot a1 1 (by omega), hback_rot a2 1 (by omega)] at h
            exact h12 h
          · have ha2_eq : back j1 (l2 + 1) = a2 := by
              have h := congrArg (fun z => back z 1) he2
              rw [hback_rot a2 1 (by omega)] at h
              have : back (back j1 l2) 1 = back j1 (l2 + 1) := by
                have := hrot_back_sub j1 (l2 + 1) 1 (by omega) (by omega)
                rw [show l2 + 1 - 1 = l2 by omega] at this
                have h' := congrArg (fun z => back z 1) this
                rw [hback_rot _ 1 (by omega)] at h'; exact h'.symm
              rwa [this] at h
            exact hgap_min j1 l2 (by omega) (by rw [ha2_eq]; exact (Finset.mem_filter.mp ha2_m).1)
        by_cases h01 : i0 = j1
        · have := hall j2 hj2 (fun e => hne_j (h01.symm.trans e.symm)); omega
        · have := hall j1 hj1 (fun e => h01 e.symm); omega
      rcases hne_pair with ⟨i1, hi1, hne, hge1⟩
      have hpair_le : gapLen i0 + gapLen i1 ≤ ∑ i ∈ I, gapLen i := by
        have := Finset.sum_le_sum_of_subset (s := {i0, i1}) (t := I)
          (f := gapLen) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        rwa [Finset.sum_pair hne.symm] at this
      omega
    by_cases hd2 : 2 ≤ d
    · have hkR : (I.card : ℝ) = d + 1 := by exact_mod_cast hk_eq
      have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      rw [hF0, Nat.cast_zero, sub_zero, hH2] at h17
      push_cast at h17
      have hbound : (I.card : ℝ) * b - (d : ℝ) * b ≤ b * ((d : ℝ) + a - 2 * b) := by
        rw [hkR]; nlinarith [hd2R, hb_le, ha_hi, hb_pos]
      linarith [h17, hL_ge_K, hbound, hBa_nn]
    · -- `d = 1`, `k = 2`, both active cells have `R i > 1 - b`, so `S' i < b`!
      have hd1 : d = 1 := by omega
      have hI_eq_H : I = Hset :=
        (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hH2]; omega)).symm
      have htot : ∑ i ∈ I, ((b - P i) * S' i - K' i) ≤ 2 * b ^ 2 := by
        calc _ ≤ ∑ i ∈ I, b ^ 2 := Finset.sum_le_sum fun i hi => by
                rw [hI_eq_H] at hi
                have hRi : 1 - b < R i := (Finset.mem_filter.mp hi).2
                have hSi : S' i < b := by linarith [hS'_le i, hRi]
                nlinarith [hP_nn i, hK'_nn i, hS'_nn i, hSi, hb_pos]
          _ = 2 * b ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, show I.card = 2 by omega]; push_cast; ring
      have h2b2 : 2 * b ^ 2 ≤ (d : ℝ) * b := by
        rw [hd1, Nat.cast_one, one_mul]
        nlinarith [hb_le, ha_hi, hb_pos]
      rw [hL_eq] at htot
      linarith [htot, h2b2, hBa_nn]
  · -- `Hset.card ≤ 1`!
    have hH_le_1 : Hset.card ≤ 1 := by
      have h1 : Hset.card * d ≤ 2 * d := by
        have := hH_le_2; dsimp [m, k] at *; omega
      have h2 : Hset.card ≤ 2 := by nlinarith [hd]
      omega
    -- Check `F`: either two active cells have `gapLen ≥ d` (so `k = d + 1, F = 0`),
    -- or at most one active cell has `gapLen > d` (so `k + F ≤ 2d`)!
    have hF_bd : (k : ℝ) - d - a + (F : ℝ) + (Hset.card : ℝ) * b ≤ d := by
      by_cases htwo : ∃ i1 ∈ I, ∃ i2 ∈ I, i1 ≠ i2 ∧ d ≤ gapLen i1 ∧ d ≤ gapLen i2
      · rcases htwo with ⟨i1, hi1, i2, hi2, hne, hg1, hg2⟩
        have hpair_le : gapLen i1 + gapLen i2 ≤ ∑ i ∈ I, gapLen i := by
          have := Finset.sum_le_sum_of_subset (s := {i1, i2}) (t := I)
            (f := gapLen) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
          rwa [Finset.sum_pair hne] at this
        have hk_eq : k = d + 1 := by omega
        have hF0 : F = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          by_cases h1 : i = i1
          · subst h1; omega
          · by_cases h2 : i = i2
            · subst h2; omega
            · have htri : gapLen i + gapLen i1 + gapLen i2 ≤ ∑ x ∈ I, gapLen x := by
                have := Finset.sum_le_sum_of_subset (s := {i, i1, i2}) (t := I) (f := gapLen)
                  (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
                rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair hne] at this
                linarith
              omega
        rw [hF0, Nat.cast_zero]
        have hHR : (Hset.card : ℝ) ≤ 1 := by exact_mod_cast hH_le_1
        have hkR : (k : ℝ) = d + 1 := by exact_mod_cast hk_eq
        have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith [hHR, hkR, hdR, hb_le, hb_pos]
      · -- At most one `i ∈ I` has `gapLen i ≥ d` (namely `start`!)
        have hgs_ge : d ≤ gapLen start := by
          by_contra hlt; push Not at hlt
          exact hstart_br (gapLen start + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (hgap_spec start)
        have hother : ∀ i ∈ I, i ≠ start → gapLen i < d := fun i hi hne => by
          by_contra hge; push Not at hge
          exact htwo ⟨start, hstart_mem, i, hi, hne.symm, hgs_ge, hge⟩
        have hF_eq : F = gapLen start - d := by
          dsimp [F]
          rw [← Finset.add_sum_erase _ _ hstart_mem]
          have h0 : ∑ i ∈ I.erase start, (gapLen i - d) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rcases Finset.mem_erase.mp hi with ⟨hne, hmem⟩
              exact Nat.sub_eq_zero_of_le (le_of_lt (hother i hmem hne))
          omega
        -- Since we are in Case 2b (`¬ hsingle`), there exists an inactive cell outside `start`'s run!
        have hgap_lt_mk : gapLen start < m - k := by
          by_contra hge; push Not at hge
          have heq_mk : gapLen start = m - k := by
            have := Finset.single_le_sum (f := gapLen) (fun _ _ => Nat.zero_le _) hstart_mem
            exact le_antisymm (by rw [← hsum_gap]; exact this) hge
          -- Then ALL inactive cells lie in `start`'s run, so `I` is the consecutive block `{start, ..., rot start (k-1)}`!
          apply hsingle
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            refine Finset.mem_image.mpr ⟨(x.val + m - start.val) % m, Finset.mem_range.mpr ?_, hrot_sub start x⟩
            by_contra hgt; push Not at hgt
            let t := (x.val + m - start.val) % m
            have ht_lt : t < m := Nat.mod_lt _ hm_pos
            have hx_eq : rot start t = x := hrot_sub start x
            have hxb : x = back start (m - t) := by
              have h3 := congrArg (fun z => rot z (m - t)) (show rot start t = x from hx_eq)
              rw [hrot_add, show t + (m - t) = m by omega,
                  show rot start m = start by ext; dsimp [rot]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt start.isLt]] at h3
              have h4 := congrArg (fun z => back z (m - t)) h3
              rw [hback_rot x (m - t) (by omega)] at h4
              exact h4.symm
            rw [hxb] at hx
            exact hgap_min start (m - t - 1) (by omega)
              (by rw [show m - t - 1 + 1 = m - t by omega]; exact hx)
          · rw [Finset.card_image_of_injOn (fun t1 ht1 t2 ht2 h => by
              simp only [Finset.mem_coe, Finset.mem_range] at ht1 ht2
              exact hrot_inj start t1 t2 (by omega) (by omega) h), Finset.card_range]
        have hkF_le : k + F ≤ 2 * d := by omega
        have hkF_R : (k : ℝ) + (F : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hkF_le
        have hHR : (Hset.card : ℝ) ≤ 1 := by exact_mod_cast hH_le_1
        nlinarith [hkF_R, hHR, hb_le, hb_pos]
    have h17' : b * ((d : ℝ) + a - (F : ℝ) - (Hset.card : ℝ) * b) ≤ ∑ i ∈ I, (L i + K' i) :=
      le_trans h17 hL_ge_K
    have hmul : ((I.card : ℝ) - d) * b ≤ b * ((d : ℝ) + a - (F : ℝ) - (Hset.card : ℝ) * b) := by
      have : (I.card : ℝ) = (k : ℝ) := rfl
      rw [this]; nlinarith [hF_bd, hb_pos]
    rw [sub_mul] at hmul
    linarith [h17', hmul, hBa_nn]

private lemma subst_case2a_ii {d : ℕ} (hd : 1 ≤ d)
    {a b Ba : ℝ} (ha_hi : a ≤ 1 / 2) (hb_pos : 0 < b) (hb_le : b ≤ a) (_hBa_nn : 0 ≤ Ba)
    (R S' K' P L : Fin (3 * d + 1) → ℝ)
    (hR_nn : ∀ i, 0 ≤ R i) (hR_sum : ∑ i : Fin (3 * d + 1), R i = (d : ℝ) + a)
    (hS'_nn : ∀ i, 0 ≤ S' i) (hS'_le : ∀ i, R i + S' i ≤ 1)
    (hK'_nn : ∀ i, 0 ≤ K' i) (hP_nn : ∀ i, 0 ≤ P i)
    (hP_def : ∀ i : Fin (3 * d + 1),
      P i = ∑ l ∈ Finset.Icc 1 d, R ⟨(i.val + (3 * d + 1) - l) % (3 * d + 1), Nat.mod_lt _ (by omega)⟩)
    (hanchor' : ∀ i, b * S' i - K' i ≤ Ba + (b + min a (S' i)) * max 0 (a - R i))
    (I : Finset (Fin (3 * d + 1))) (hkd : d < I.card) (hk3 : ¬ d + 3 ≤ I.card)
    (hP_lt_b : ∀ i ∈ I, P i < b)
    (hL_def : ∀ i, L i = b * (1 - S' i) + P i * S' i)
    (hL_ge_bR : ∀ i ∈ I, b * R i ≤ L i)
    (hL1_K1 : ∀ i ∈ I,
      b * R i + (1 - a + b) * P i - b * max 0 (P i + R i - a) ≤ L i + K' i)
    (start : Fin (3 * d + 1)) (hstart_mem : start ∈ I)
    (_hstart_br : ∀ l ∈ Finset.Icc 1 d,
      (⟨(start.val + (3 * d + 1) - l % (3 * d + 1)) % (3 * d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (3 * d + 1)) ∉ I)
    (hsingle : I = (Finset.range I.card).image fun t =>
      (⟨(start.val + t) % (3 * d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (3 * d + 1))) :
    (I.card : ℝ) * b - ∑ i ∈ I, (L i + K' i) ≤ (d : ℝ) * b + Ba := by
  let m := 3 * d + 1
  have hm_pos : 0 < m := by omega
  let rot (i : Fin m) (t : ℕ) : Fin m := ⟨(i.val + t) % m, Nat.mod_lt _ hm_pos⟩
  let back (i : Fin m) (t : ℕ) : Fin m := ⟨(i.val + m - t % m) % m, Nat.mod_lt _ hm_pos⟩
  let k := I.card
  have hrot_add : ∀ (i : Fin m) (s t : ℕ), rot (rot i s) t = rot i (s + t) := fun i s t => by
    ext; dsimp [rot]; rw [Nat.mod_add_mod, add_assoc]
  have hback_rot : ∀ (i : Fin m) (l : ℕ), l < m → back (rot i l) l = i := fun i l hl => by
    ext; dsimp [back, rot]; rw [Nat.mod_eq_of_lt hl]; have hi := i.isLt
    by_cases hlt : i.val + l < m
    · rw [Nat.mod_eq_of_lt hlt, show i.val + l + m - l = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : i.val + l = (i.val + l - m) + m := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val + l - m < m),
          show i.val + l - m + m - l = i.val by omega, Nat.mod_eq_of_lt hi]
  have hrot_inj : ∀ (i : Fin m) (t1 t2 : ℕ), t1 < m → t2 < m → rot i t1 = rot i t2 → t1 = t2 :=
    fun i t1 t2 h1 h2 heq => add_mod_inj_fin i h1 h2 (congrArg Fin.val heq)
  -- Subcase 2a-ii: `k = d + 1` or `k = d + 2` — exact anchor restoration `T54 §5.2 (18)`!
  have hk12 : k = d + 1 ∨ k = d + 2 := by omega
  let j : Fin m := rot start d
  have hj_mem : j ∈ I := by
    rw [hsingle]; exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), rfl⟩
  have hidx_inj : ∀ t1 ∈ Finset.range k, ∀ t2 ∈ Finset.range k,
      rot start t1 = rot start t2 → t1 = t2 := fun t1 ht1 t2 ht2 h => by
    simp only [Finset.mem_range] at ht1 ht2
    exact hrot_inj start t1 t2 (by omega) (by omega) h
  let v := R j; let σ := S' j
  let u : ℝ := if k = d + 1 then 0 else 1 - R (rot start (d + 1))
  let E : ℝ := P start + ∑ t ∈ Finset.range d, R (rot start t)
  have hPj_eq : P j = ∑ t ∈ Finset.range d, R (rot start t) := by
    rw [hP_def j]; dsimp [j]
    refine Finset.sum_bij (fun l _ => d - l)
      (fun l hl => by simp only [Finset.mem_Icc] at hl; simp only [Finset.mem_range]; omega)
      (fun l1 hl1 l2 hl2 h => by simp only [Finset.mem_Icc] at hl1 hl2; omega)
      (fun t ht => by
        simp only [Finset.mem_range] at ht
        exact ⟨d - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun l hl => by
        simp only [Finset.mem_Icc] at hl
        congr 1
        have h1 : rot (rot start (d - l)) l = rot start d := by
          rw [hrot_add, show d - l + l = d by omega]
        have h2 := hback_rot (rot start (d - l)) l (by omega)
        rw [h1] at h2
        exact (Fin.ext (by
          have hv := congrArg Fin.val h2; dsimp [back, rot] at hv ⊢
          rw [Nat.mod_eq_of_lt (by omega : l < m)] at hv; exact hv)))
  have hE_ge : max 0 (a - v) + u ≤ E := by
    let S_cov : Finset (Fin m) := (Finset.Ico (m - d) m ∪ Finset.range (d + 1)).image (rot start)
    have hdisj_sc : Disjoint (Finset.Ico (m - d) m) (Finset.range (d + 1)) :=
      Finset.disjoint_left.mpr fun t h1 h2 => by
        simp only [Finset.mem_Ico, Finset.mem_range] at h1 h2; omega
    have hS_cov_sum : ∑ x ∈ S_cov, R x = E + v := by
      rw [Finset.sum_image (fun t1 ht1 t2 ht2 h => by
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at ht1 ht2
        exact hrot_inj start t1 t2 (by omega) (by omega) h),
        Finset.sum_union hdisj_sc]
      have hPstart : ∑ t ∈ Finset.Ico (m - d) m, R (rot start t) = P start := by
        rw [hP_def start]
        refine Finset.sum_bij (fun t _ => m - t)
          (fun t ht => by simp only [Finset.mem_Ico] at ht; simp only [Finset.mem_Icc]; omega)
          (fun t1 ht1 t2 ht2 h => by simp only [Finset.mem_Ico] at ht1 ht2; omega)
          (fun l hl => by
            simp only [Finset.mem_Icc] at hl
            exact ⟨m - l, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun t ht => by
            simp only [Finset.mem_Ico] at ht
            congr 1; ext; dsimp [rot]; congr 1; omega)
      rw [hPstart, Finset.sum_range_succ]; dsimp [E, v, j]; ring
    have hS_cov_card : S_cov.card = 2 * d + 1 := by
      rw [Finset.card_image_of_injOn (fun t1 ht1 t2 ht2 h => by
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at ht1 ht2
        exact hrot_inj start t1 t2 (by omega) (by omega) h),
        Finset.card_union_of_disjoint hdisj_sc, Nat.card_Ico, Finset.card_range]
      omega
    have hrest_card : (Finset.univ \ S_cov).card = d := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hS_cov_card]; omega
    have hsplit := Finset.sum_sdiff (Finset.subset_univ S_cov) (f := R)
    rcases hk12 with hk1 | hk2
    · have hrest_le : ∑ x ∈ Finset.univ \ S_cov, R x ≤ d := by
        calc _ ≤ ∑ _x ∈ Finset.univ \ S_cov, (1 : ℝ) :=
                Finset.sum_le_sum fun x _ => by linarith [hS'_le x, hS'_nn x]
          _ = d := by simp [hrest_card]
      have hE_nn : 0 ≤ E := add_nonneg (hP_nn start) (Finset.sum_nonneg fun _ _ => hR_nn _)
      dsimp [u]; rw [ite_eq_left hk1, add_zero]
      exact max_le hE_nn (by linarith [hsplit, hR_sum, hS_cov_sum, hrest_le])
    · let nxt := rot start (d + 1)
      have hnxt_mem : nxt ∈ I := by
        rw [hsingle]; exact Finset.mem_image.mpr ⟨d + 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hnxt_not : nxt ∉ S_cov := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨t, ht, heq⟩
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at ht
        have := hrot_inj start t (d + 1) (by omega) (by omega) heq; omega
      have hrest_le : ∑ x ∈ Finset.univ \ S_cov, R x ≤ R nxt + (d - 1 : ℝ) := by
        have hmem_s : nxt ∈ Finset.univ \ S_cov := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnxt_not⟩
        rw [← Finset.add_sum_erase _ _ hmem_s]
        have htail : ∑ x ∈ (Finset.univ \ S_cov).erase nxt, R x ≤ (d - 1 : ℝ) := by
          calc _ ≤ ∑ _x ∈ (Finset.univ \ S_cov).erase nxt, (1 : ℝ) :=
                  Finset.sum_le_sum fun x _ => by linarith [hS'_le x, hS'_nn x]
            _ = (((Finset.univ \ S_cov).erase nxt).card : ℝ) := by simp
            _ = (d - 1 : ℝ) := by
                  rw [Finset.card_erase_of_mem hmem_s, hrest_card, Nat.cast_sub hd]; push_cast; rfl
        linarith
      have hv_lt_a : v < a := by
        have hle_P : R j ≤ P nxt := by
          rw [hP_def nxt]; dsimp [j, nxt]
          have h1 := Finset.single_le_sum
            (f := fun l => R ⟨((rot start (d + 1)).val + m - l) % m, Nat.mod_lt _ hm_pos⟩)
            (fun l _ => hR_nn _) (Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩)
          have heq : (⟨((rot start (d + 1)).val + m - 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
              rot start d := by
            have := hback_rot (rot start d) 1 (by omega)
            have he : rot (rot start d) 1 = rot start (d + 1) := hrot_add start d 1
            rw [he] at this
            convert this using 1; ext; dsimp [back]; rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
          rwa [heq] at h1
        linarith [hle_P, hP_lt_b nxt hnxt_mem, hb_le]
      dsimp [u]; rw [ite_eq_right (by omega), max_eq_right (by linarith : 0 ≤ a - v)]
      linarith [hsplit, hR_sum, hS_cov_sum, hrest_le]
  -- Apply `(18)`!
  let c : ℝ := b + min a σ
  have hc_ge_b : b ≤ c := by dsimp [c]; linarith [le_min (by linarith : 0 ≤ a) (hS'_nn j)]
  have hc_le : c ≤ 1 - a + b := by
    dsimp [c]; linarith [min_le_left a σ, ha_hi]
  let e0 : ℝ := max 0 (P start + R start - a)
  have he0_le_q : e0 ≤ P start := by
    have hR1_lt_a : R start < a := by
      have hle_P : R start ≤ P j := by
        rw [hPj_eq]
        have := Finset.single_le_sum (fun t _ => hR_nn (rot start t))
          (Finset.mem_range.mpr hd)
        have h0 : rot start 0 = start := Fin.ext (by dsimp [rot]; exact Nat.mod_eq_of_lt start.isLt)
        rwa [h0] at this
      linarith [hle_P, hP_lt_b j hj_mem, hb_le]
    exact max_le (hP_nn start) (by linarith)
  have he0_le_Ea : e0 ≤ max 0 (E - a) := by
    have hqr_le_E : P start + R start ≤ E := by
      dsimp [E]
      have := Finset.single_le_sum (fun t _ => hR_nn (rot start t)) (Finset.mem_range.mpr hd)
      have h0 : rot start 0 = start := Fin.ext (by dsimp [rot]; exact Nat.mod_eq_of_lt start.isLt)
      rw [h0] at this; linarith
    exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
  have h18 : c * max 0 (a - v) + b * u ≤
      (∑ t ∈ Finset.range d, (L (rot start t) + K' (rot start t))) + P j * σ := by
    have hsum_d : b * R start + (1 - a + b) * P start - b * e0 +
        b * (∑ t ∈ Finset.Ico 1 d, R (rot start t)) ≤
        ∑ t ∈ Finset.range d, (L (rot start t) + K' (rot start t)) := by
      have hsplit : ∑ t ∈ Finset.range d, (L (rot start t) + K' (rot start t)) =
          (L start + K' start) + ∑ t ∈ Finset.Ico 1 d, (L (rot start t) + K' (rot start t)) := by
        have h0 : rot start 0 = start := Fin.ext (by dsimp [rot]; exact Nat.mod_eq_of_lt start.isLt)
        rw [show Finset.range d = insert 0 (Finset.Ico 1 d) by
          ext t; simp [Finset.mem_range, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp [Finset.mem_Ico]), h0]
      rw [hsplit]
      have h1 := hL1_K1 start hstart_mem
      have h2 : b * ∑ t ∈ Finset.Ico 1 d, R (rot start t) ≤
          ∑ t ∈ Finset.Ico 1 d, (L (rot start t) + K' (rot start t)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t ht => by
          simp only [Finset.mem_Ico] at ht
          have hm : rot start t ∈ I := by
            rw [hsingle]; exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
          linarith [hL_ge_bR (rot start t) hm, hK'_nn (rot start t)]
      linarith [h1, h2]
    have hPj_eq2 : R start + ∑ t ∈ Finset.Ico 1 d, R (rot start t) = P j := by
      rw [hPj_eq, show Finset.range d = insert 0 (Finset.Ico 1 d) by
        ext t; simp [Finset.mem_range, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp [Finset.mem_Ico])]
      rw [show rot start 0 = start from Fin.ext (by dsimp [rot]; exact Nat.mod_eq_of_lt start.isLt)]
    have hP_nn_j : 0 ≤ P j := hP_nn j
    have hPj_sig : P j * min a σ ≤ P j * σ :=
      mul_le_mul_of_nonneg_left (min_le_right a σ) hP_nn_j
    have hstepA : c * E + (1 - a + b - c) * P start - b * e0 ≤
        (∑ t ∈ Finset.range d, (L (rot start t) + K' (rot start t))) + P j * σ := by
      have hE_eq : E = P start + P j := by dsimp [E]; rw [hPj_eq]
      have hlin1 : c * E + (1 - a + b - c) * P start - b * e0 =
          (b * R start + (1 - a + b) * P start - b * e0 +
           b * ∑ t ∈ Finset.Ico 1 d, R (rot start t)) + (c - b) * P j := by
        rw [hE_eq, ← hPj_eq2]; ring
      have hlin2 : (c - b) * P j ≤ P j * σ := by
        have : c - b = min a σ := by dsimp [c]; ring
        rw [this, mul_comm]; exact hPj_sig
      linarith [hsum_d, hlin1, hlin2]
    have hstepB : c * (E - e0) + (1 - a) * e0 ≤
        c * E + (1 - a + b - c) * P start - b * e0 := by
      have h1 : 0 ≤ (1 - a + b - c) * (P start - e0) :=
        mul_nonneg (by linarith [hc_le]) (by linarith [he0_le_q])
      linarith [h1]
    have hstepC : c * max 0 (a - v) + b * u ≤ c * (E - e0) + (1 - a) * e0 := by
      have hu_nn : 0 ≤ u := by
        dsimp [u]; split_ifs
        · exact le_refl 0
        · linarith [hS'_le (rot start (d + 1)), hS'_nn (rot start (d + 1))]
      have h1a_ge_b : b ≤ 1 - a := by linarith [hb_le, ha_hi]
      by_cases hva : a ≤ v
      · rw [max_eq_left (by linarith : a - v ≤ 0), mul_zero, zero_add]
        have hu0 : u = 0 := by
          rcases hk12 with hk1 | hk2
          · dsimp [u]; rw [ite_eq_left hk1]
          · exfalso
            let nxt := rot start (d + 1)
            have hnxt_mem : nxt ∈ I := by
              rw [hsingle]; exact Finset.mem_image.mpr ⟨d + 1, Finset.mem_range.mpr (by omega), rfl⟩
            have hle_P : v ≤ P nxt := by
              rw [hP_def nxt]; dsimp [v, j, nxt]
              have h1 := Finset.single_le_sum
                (f := fun l => R ⟨((rot start (d + 1)).val + m - l) % m, Nat.mod_lt _ hm_pos⟩)
                (fun l _ => hR_nn _) (Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩)
              have heq : (⟨((rot start (d + 1)).val + m - 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
                  rot start d := by
                have := hback_rot (rot start d) 1 (by omega)
                have he : rot (rot start d) 1 = rot start (d + 1) := hrot_add start d 1
                rw [he] at this
                convert this using 1; ext; dsimp [back]; rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
              rwa [heq] at h1
            linarith [hle_P, hP_lt_b nxt hnxt_mem, hb_le]
        rw [hu0, mul_zero]
        have he0_nn : 0 ≤ e0 := le_max_left _ _
        have hE_ge_e0 : e0 ≤ E := le_trans he0_le_q (by dsimp [E]; linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.range d) => hR_nn (rot start t)])
        have h1 : 0 ≤ c * (E - e0) := mul_nonneg (by linarith [hc_ge_b, hb_pos]) (by linarith [hE_ge_e0])
        have h2 : 0 ≤ (1 - a) * e0 := mul_nonneg (by linarith [h1a_ge_b, hb_pos]) he0_nn
        linarith [h1, h2]
      · push Not at hva
        rw [max_eq_right (by linarith : 0 ≤ a - v)] at hE_ge ⊢
        have hEe0_ge : a - v ≤ E - e0 := by
          have hv_nn : 0 ≤ v := hR_nn j
          by_cases hEa : E ≤ a
          · rw [max_eq_left (by linarith : E - a ≤ 0)] at he0_le_Ea
            have he00 : e0 = 0 := le_antisymm he0_le_Ea (le_max_left _ _)
            rw [he00, sub_zero]; linarith
          · push Not at hEa
            rw [max_eq_right (by linarith : 0 ≤ E - a)] at he0_le_Ea
            linarith
        have hE_ge' : a - v + u ≤ E := hE_ge
        have hv_nn : 0 ≤ v := hR_nn j
        have hc_pos : 0 ≤ c := by linarith [hc_ge_b, hb_pos]
        have hbu_le_cu : b * u ≤ c * u := mul_le_mul_of_nonneg_right hc_ge_b hu_nn
        by_cases h1ac : c ≤ 1 - a
        · have h1 : 0 ≤ (1 - a - c) * e0 := mul_nonneg (by linarith) (le_max_left _ _)
          have h2 : c * (a - v + u) ≤ c * E := mul_le_mul_of_nonneg_left hE_ge' hc_pos
          linarith [h1, h2, hbu_le_cu]
        · push Not at h1ac
          by_cases hEa : E ≤ a
          · rw [max_eq_left (by linarith : E - a ≤ 0)] at he0_le_Ea
            have he00 : e0 = 0 := le_antisymm he0_le_Ea (le_max_left _ _)
            rw [he00, sub_zero, mul_zero, add_zero]
            have h2 : c * (a - v + u) ≤ c * E := mul_le_mul_of_nonneg_left hE_ge' hc_pos
            linarith [h2, hbu_le_cu]
          · push Not at hEa
            rw [max_eq_right (by linarith : 0 ≤ E - a)] at he0_le_Ea
            have h1 : (1 - a - c) * (E - a) ≤ (1 - a - c) * e0 :=
              mul_le_mul_of_nonpos_left he0_le_Ea (by linarith)
            have h2 : b * v ≤ c * v := mul_le_mul_of_nonneg_right hc_ge_b hv_nn
            have h3 : b * (E - a) ≤ (1 - a) * (E - a) :=
              mul_le_mul_of_nonneg_right h1a_ge_b (by linarith)
            have h4 : b * u ≤ b * (v + (E - a)) :=
              mul_le_mul_of_nonneg_left (by linarith [hE_ge']) (le_of_lt hb_pos)
            linarith [h1, h2, h3, h4]
    linarith [hstepA, hstepB, hstepC]
  have hLj : b - Ba - c * max 0 (a - v) + P j * σ ≤ L j + K' j := by
    have := hanchor' j; rw [hL_def j]; dsimp [c, v, σ] at *; linarith
  have hsum_split : ∑ i ∈ I, (L i + K' i) =
      (∑ t ∈ Finset.range d, (L (rot start t) + K' (rot start t))) +
      (L j + K' j) +
      (if k = d + 1 then 0 else L (rot start (d + 1)) + K' (rot start (d + 1))) := by
    rw [hsingle, Finset.sum_image (fun t1 ht1 t2 ht2 h => hidx_inj t1 ht1 t2 ht2 h)]
    rcases hk12 with hk1 | hk2
    · rw [ite_eq_left hk1, add_zero, hk1, Finset.sum_range_succ]
    · rw [ite_eq_right (by omega), hk2, Finset.sum_range_succ, Finset.sum_range_succ]
  rcases hk12 with hk1 | hk2
  · rw [hsum_split, ite_eq_left hk1, add_zero]
    have hu0 : u = 0 := by dsimp [u]; rw [ite_eq_left hk1]
    have hkR : (k : ℝ) = d + 1 := by exact_mod_cast hk1
    rw [hkR]; rw [hu0, mul_zero, add_zero] at h18; linarith [h18, hLj]
  · rw [hsum_split, ite_eq_right (by omega)]
    let nxt := rot start (d + 1)
    have hnxt_mem : nxt ∈ I := by
      rw [hsingle]; exact Finset.mem_image.mpr ⟨d + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hLnxt : b - b * u ≤ L nxt + K' nxt := by
      have hu_eq : u = 1 - R nxt := by dsimp [u]; rw [ite_eq_right (by omega)]
      rw [hu_eq]; linarith [hL_ge_bR nxt hnxt_mem, hK'_nn nxt]
    have hkR : (k : ℝ) = d + 2 := by exact_mod_cast hk2
    rw [hkR]; linarith [h18, hLj, hLnxt]

/-- **Theorem 13 (`T54 §5 (15)–(18)`): Constant-price substitution theorem on `C_{3d+1}^{1..d}`.**
    Substituting an inner kernel (score `a ∈ [1/3, 1/2]`, optimal earning `B_a(b)` at exit mass `a`
    and price `0 < b ≤ a`) into the tight outer interval `C_{3d+1}^{1..d}` (`d ≥ 1`), every profile
    with total exit mass `d + a` earns at most `d * b + B_a(b)`. -/
theorem constant_price_substitution_theorem {d : ℕ} (hd : 1 ≤ d)
    {a b Ba : ℝ} (ha_lo : 1 / 3 ≤ a) (ha_hi : a ≤ 1 / 2)
    (hb_pos : 0 < b) (hb_le : b ≤ a) (hBa_nn : 0 ≤ Ba)
    (R S K : Fin (3 * d + 1) → ℝ)
    (hR_nn : ∀ i, 0 ≤ R i) (hS_nn : ∀ i, 0 ≤ S i)
    (hRS_le : ∀ i, R i + S i ≤ 1)
    (hR_sum : ∑ i : Fin (3 * d + 1), R i = (d : ℝ) + a)
    (hK_nn : ∀ i, 0 ≤ K i)
    (hK_row : ∀ i, R i * max 0 (a + S i - 1) ≤ K i)
    (hanchor : ∀ i, b * S i - K i ≤ Ba + (b + min a (S i)) * max 0 (a - R i)) :
    let m := 3 * d + 1
    let P (i : Fin m) : ℝ :=
      ∑ l ∈ Finset.Icc 1 d, R ⟨(i.val + m - l) % m, Nat.mod_lt _ (by omega)⟩
    ∑ i : Fin m, ((b - P i) * S i - K i) ≤ (d : ℝ) * b + Ba := by
  intro m P
  have hm_pos : 0 < m := by omega
  have hP_nn : ∀ i, 0 ≤ P i := fun i =>
    Finset.sum_nonneg fun l _ => hR_nn _
  -- Discard entrances at cells with `P i ≥ b` (or `S i = 0`) (only increases the objective!)
  let S' : Fin m → ℝ := fun i => if P i < b then S i else 0
  let K' : Fin m → ℝ := fun i => if P i < b ∧ 0 < S i then K i else 0
  have hstep_discard : ∑ i : Fin m, ((b - P i) * S i - K i) ≤
      ∑ i : Fin m, ((b - P i) * S' i - K' i) := Finset.sum_le_sum fun i _ => by
    dsimp [S', K']
    by_cases hlt : P i < b
    · rw [ite_eq_left hlt]
      by_cases hs : 0 < S i
      · rw [ite_eq_left ⟨hlt, hs⟩]
      · rw [ite_eq_right (fun h => hs h.2)]; linarith [hK_nn i]
    · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.1)]
      push Not at hlt; nlinarith [hS_nn i, hK_nn i]
  have hS'_le : ∀ i, R i + S' i ≤ 1 := fun i => by
    dsimp [S']; split_ifs; exact hRS_le i; linarith [hR_nn i, hRS_le i, hS_nn i]
  have hS'_nn : ∀ i, 0 ≤ S' i := fun i => by dsimp [S']; split_ifs; exact hS_nn i; exact le_refl _
  have hK'_nn : ∀ i, 0 ≤ K' i := fun i => by dsimp [K']; split_ifs; exact hK_nn i; exact le_refl _
  have hK'_row : ∀ i, R i * max 0 (a + S' i - 1) ≤ K' i := fun i => by
    dsimp [S', K']
    by_cases hlt : P i < b
    · rw [ite_eq_left hlt]
      by_cases hs : 0 < S i
      · rw [ite_eq_left ⟨hlt, hs⟩]; exact hK_row i
      · rw [ite_eq_right (fun h => hs h.2)]
        have hS0 : S i = 0 := le_antisymm (not_lt.mp hs) (hS_nn i)
        rw [hS0, show a + 0 - 1 = a - 1 by ring, max_eq_left (by linarith), mul_zero]
    · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.1)]
      rw [show a + 0 - 1 = a - 1 by ring, max_eq_left (by linarith), mul_zero]
  have hanchor' : ∀ i, b * S' i - K' i ≤ Ba + (b + min a (S' i)) * max 0 (a - R i) := fun i => by
    dsimp [S', K']
    by_cases hlt : P i < b
    · rw [ite_eq_left hlt]
      by_cases hs : 0 < S i
      · rw [ite_eq_left ⟨hlt, hs⟩]; exact hanchor i
      · rw [ite_eq_right (fun h => hs h.2)]
        have hS0 : S i = 0 := le_antisymm (not_lt.mp hs) (hS_nn i)
        rw [hS0]
        have hnn : 0 ≤ (b + min a 0) * max 0 (a - R i) :=
          mul_nonneg (by rw [min_eq_right (by linarith)]; linarith) (le_max_left _ _)
        simp only [mul_zero, sub_zero]; linarith [hBa_nn, hnn]
    · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.1)]
      have hnn : 0 ≤ (b + min a 0) * max 0 (a - R i) :=
        mul_nonneg (by rw [min_eq_right (by linarith)]; linarith) (le_max_left _ _)
      simp only [mul_zero, sub_zero]; linarith [hBa_nn, hnn]
  -- Active set `I = {i | S' i > 0}`
  let I : Finset (Fin m) := Finset.univ.filter fun i => 0 < S' i
  have hP_lt_b : ∀ i ∈ I, P i < b := fun i hi => by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, S'] at hi
    by_contra hge; rw [ite_eq_right hge] at hi; linarith
  have hsum_I : ∑ i : Fin m, ((b - P i) * S' i - K' i) =
      ∑ i ∈ I, ((b - P i) * S' i - K' i) := by
    symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have hS0 : S' i = 0 := le_antisymm hi (hS'_nn i)
    rw [hS0, mul_zero, zero_sub]
    dsimp [K']
    rw [ite_eq_right]
    · exact neg_zero
    · rintro ⟨hlt, hs⟩
      have : S' i = S i := ite_eq_left hlt
      linarith
  -- Rewrite total in terms of loss `L i := b * (1 - S' i) + P i * S' i`
  let L : Fin m → ℝ := fun i => b * (1 - S' i) + P i * S' i
  have hL_eq : ∑ i ∈ I, ((b - P i) * S' i - K' i) =
      (I.card : ℝ) * b - ∑ i ∈ I, (L i + K' i) := by
    have : ∑ i ∈ I, ((b - P i) * S' i - K' i) =
        ∑ i ∈ I, (b - (L i + K' i)) :=
      Finset.sum_congr rfl fun i _ => by dsimp [L]; ring
    rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hL_bd : ∀ i ∈ I, max (b * R i) (P i) ≤ L i := fun i hi => by
    have h1 : b * R i + (1 - R i) * P i ≤ L i := by
      dsimp [L]
      have hsub : 0 ≤ (b - P i) * (1 - R i - S' i) :=
        mul_nonneg (by linarith [hP_lt_b i hi]) (by linarith [hS'_le i])
      linarith
    have h2 : b * R i ≤ b * R i + (1 - R i) * P i :=
      le_add_of_nonneg_right (mul_nonneg (by linarith [hR_nn i, hS'_nn i, hS'_le i]) (hP_nn i))
    have h3 : P i ≤ b * R i + (1 - R i) * P i := by
      have : 0 ≤ (b - P i) * R i := mul_nonneg (by linarith [hP_lt_b i hi]) (hR_nn i)
      linarith
    exact max_le (le_trans h2 h1) (le_trans h3 h1)
  -- Case 1: `|I| ≤ d`
  by_cases hkd : I.card ≤ d
  · have hsum_le : ∑ i ∈ I, ((b - P i) * S' i - K' i) ≤ (I.card : ℝ) * b := by
      rw [hL_eq]
      have hnn : 0 ≤ ∑ i ∈ I, (L i + K' i) := Finset.sum_nonneg fun i hi =>
        add_nonneg (le_trans (mul_nonneg (le_of_lt hb_pos) (hR_nn i))
          (le_trans (le_max_left _ _) (hL_bd i hi))) (hK'_nn i)
      linarith
    have hkdR : (I.card : ℝ) ≤ d := by exact_mod_cast hkd
    have hmul : (I.card : ℝ) * b ≤ (d : ℝ) * b := by nlinarith
    linarith [hstep_discard, hsum_I, hsum_le, hmul, hBa_nn]
  -- Case 2: `|I| > d` (so `k ≥ d + 1`)
  push Not at hkd
  -- Helper: shift on `Fin m`
  let rot (i : Fin m) (t : ℕ) : Fin m := ⟨(i.val + t) % m, Nat.mod_lt _ hm_pos⟩
  let back (i : Fin m) (t : ℕ) : Fin m := ⟨(i.val + m - t % m) % m, Nat.mod_lt _ hm_pos⟩
  -- For any `k`-element active set `I` with `k > d`, we prove `∑_{i ∈ I} L i ≥ (k - d) * b`
  -- whenever no maximal break exists, or when `k ≥ d + 3`; and restore an anchor for `k = d + 1, d + 2`.
  -- Wait: first handle the clean 1-step anchor inequality `(18)`!
  have hL_ge_bR : ∀ i ∈ I, b * R i ≤ L i := fun i hi => le_trans (le_max_left _ _) (hL_bd i hi)
  have hL_ge_P : ∀ i ∈ I, P i ≤ L i := fun i hi => le_trans (le_max_right _ _) (hL_bd i hi)
  have hL1_K1 : ∀ i ∈ I,
      b * R i + (1 - a + b) * P i - b * max 0 (P i + R i - a) ≤ L i + K' i := fun i hi => by
    set r := R i; set q := P i; set s := S' i
    have hr_nn : 0 ≤ r := hR_nn i
    have hq_nn : 0 ≤ q := hP_nn i
    have hqb : q < b := hP_lt_b i hi
    have hs_nn : 0 ≤ s := hS'_nn i
    have hrs : s ≤ 1 - r := by linarith [hS'_le i]
    have hK_lb : r * max 0 (a + s - 1) ≤ K' i := hK'_row i
    -- Prove `b * (1 - s) + q * s + r * max 0 (a + s - 1) ≥ b * r + (1 - a + b) * q - b * max 0 (q + r - a)`!
    have hlin : b * r + (1 - a + b) * q - b * max 0 (q + r - a) ≤
        b * (1 - s) + q * s + r * max 0 (a + s - 1) := by
      -- Notice RHS is piecewise linear in `s ∈ [0, 1 - r]` with breakpoint `s = 1 - a`!
      by_cases hqr : q + r ≤ a
      · rw [max_eq_left (by linarith : q + r - a ≤ 0), mul_zero, sub_zero]
        by_cases hsa : a + s - 1 ≤ 0
        · rw [max_eq_left hsa, mul_zero, add_zero]
          have : 0 ≤ (b - q) * (1 - a - s) := mul_nonneg (by linarith) (by linarith)
          nlinarith [hq_nn, hr_nn, ha_lo, ha_hi, hb_pos, hb_le]
        · push Not at hsa
          rw [max_eq_right (le_of_lt hsa)]
          have har_pos : 0 < a - r := by linarith
          -- Affine in `s ∈ [1 - a, 1 - r]`: nonnegative at both endpoints!
          have hend1 : 0 ≤ b * (a - q - r) := mul_nonneg (le_of_lt hb_pos) (by linarith)
          have hend2 : 0 ≤ q * (a - b) + r * (a - q - r) :=
            add_nonneg (mul_nonneg hq_nn (by linarith)) (mul_nonneg hr_nn (by linarith))
          have hcomb : (a - r) * (b * (1 - s) + q * s + r * (a + s - 1) -
              (b * r + (1 - a + b) * q)) =
              (1 - r - s) * (b * (a - q - r)) +
              (a + s - 1) * (q * (a - b) + r * (a - q - r)) := by ring
          have hnn : 0 ≤ (a - r) * (b * (1 - s) + q * s + r * (a + s - 1) -
              (b * r + (1 - a + b) * q)) := by
            rw [hcomb]
            exact add_nonneg (mul_nonneg (by linarith) hend1) (mul_nonneg (le_of_lt hsa) hend2)
          have := nonneg_of_mul_nonneg_right hnn har_pos
          linarith
      · push Not at hqr
        rw [max_eq_right (by linarith : 0 ≤ q + r - a)]
        by_cases hsa : a + s - 1 ≤ 0
        · rw [max_eq_left hsa, mul_zero, add_zero]
          have : 0 ≤ (b - q) * (1 - a - s) := mul_nonneg (by linarith) (by linarith)
          linarith
        · push Not at hsa
          rw [max_eq_right (le_of_lt hsa)]
          have : 0 ≤ (q + r - b) * (a + s - 1) := mul_nonneg (by linarith) (le_of_lt hsa)
          linarith
    dsimp [L]; linarith [hK_lb, hlin]
  -- Wait: check if the global sum `∑_{i ∈ I} P i` already hits `(I.card - d) * b`!
  -- Every cell `x : Fin m` is counted in `P i` for `i ∈ {x+1, ..., x+d} ∩ I`.
  -- Actually, in `T54 §5.1–5.2`, we prove the clean 3-line upper bound by checking:
  --   (a) If `|I| = d + 1` or `|I| = d + 2` and `I` contains a consecutive block of `d + 1` cells,
  --       anchor at `j = d + 1` and apply `(18)`!
  --   (b) Otherwise `∑_{i ∈ I} (L i + K' i) ≥ (|I| - d) * b`!
  -- Let's prove the general `L`-sum bound via the exact T54 §5.1-5.2 classification!
  -- Helper: rotation bijection properties
  have hrot_add : ∀ (i : Fin m) (s t : ℕ), rot (rot i s) t = rot i (s + t) := fun i s t => by
    ext; dsimp [rot]; rw [Nat.mod_add_mod, add_assoc]
  have hrot_back : ∀ (i : Fin m) (l : ℕ), l < m → rot (back i l) l = i := fun i l hl => by
    ext; dsimp [back, rot]; rw [Nat.mod_eq_of_lt hl]; have hi := i.isLt
    by_cases hlt : i.val < l
    · rw [Nat.mod_eq_of_lt (by omega : i.val + m - l < m),
          show i.val + m - l + l = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : i.val + m - l = (i.val - l) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - l < m),
          show i.val - l + l = i.val by omega, Nat.mod_eq_of_lt hi]
  have hback_rot : ∀ (i : Fin m) (l : ℕ), l < m → back (rot i l) l = i := fun i l hl => by
    ext; dsimp [back, rot]; rw [Nat.mod_eq_of_lt hl]; have hi := i.isLt
    by_cases hlt : i.val + l < m
    · rw [Nat.mod_eq_of_lt hlt, show i.val + l + m - l = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : i.val + l = (i.val + l - m) + m := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val + l - m < m),
          show i.val + l - m + m - l = i.val by omega, Nat.mod_eq_of_lt hi]
  have hrot_sub : ∀ (x y : Fin m), rot x ((y.val + m - x.val) % m) = y := fun x y =>
    Fin.ext (add_mod_sub_cancel_fin x y)
  have hrot_inj : ∀ (i : Fin m) (t1 t2 : ℕ), t1 < m → t2 < m → rot i t1 = rot i t2 → t1 = t2 :=
    fun i t1 t2 h1 h2 heq => add_mod_inj_fin i h1 h2 (congrArg Fin.val heq)
  have hglobal : ∑ i ∈ I, ((b - P i) * S' i - K' i) ≤ (d : ℝ) * b + Ba := by
    rw [hL_eq]
    -- A cell `x` is "covered" if at least one of its `d` forward targets `x+1, ..., x+d` lies in `I`.
    let cov (x : Fin m) : Bool := decide (0 < ((Finset.Icc 1 d).filter fun l => rot x l ∈ I).card)
    have hsum_P_ge : ∑ x ∈ Finset.univ.filter (fun x : Fin m => cov x = true), R x ≤
        ∑ i ∈ I, P i := by
      have hswap : ∑ i ∈ I, P i =
          ∑ x : Fin m, R x * ((Finset.Icc 1 d).filter fun l => rot x l ∈ I).card := by
        calc ∑ i ∈ I, P i
            = ∑ i : Fin m, (if i ∈ I then (1 : ℝ) else 0) *
                ∑ l ∈ Finset.Icc 1 d, R (back i l) := by
                  have h1 : ∑ i : Fin m, (if i ∈ I then (1 : ℝ) else 0) *
                        ∑ l ∈ Finset.Icc 1 d, R (back i l) =
                      ∑ i : Fin m, if i ∈ I then P i else 0 :=
                    Finset.sum_congr rfl fun i _ => by
                      by_cases hi : i ∈ I
                      · rw [ite_eq_left hi, ite_eq_left hi, one_mul]
                        exact Finset.sum_congr rfl fun l hl => by
                          congr 1; ext; dsimp [back]
                          rw [Nat.mod_eq_of_lt (by simp only [Finset.mem_Icc] at hl; omega : l < m)]
                      · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
                  rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ i : Fin m, ∑ l ∈ Finset.Icc 1 d, (if i ∈ I then R (back i l) else 0) :=
                Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; split_ifs <;> simp
          _ = ∑ l ∈ Finset.Icc 1 d, ∑ i : Fin m, (if i ∈ I then R (back i l) else 0) :=
                Finset.sum_comm
          _ = ∑ l ∈ Finset.Icc 1 d, ∑ x : Fin m, (if rot x l ∈ I then R x else 0) :=
                Finset.sum_congr rfl fun l hl => by
                  simp only [Finset.mem_Icc] at hl
                  have hl_lt : l < m := by omega
                  exact Finset.sum_equiv
                    { toFun := fun i => back i l
                      invFun := fun x => rot x l
                      left_inv := fun i => hrot_back i l hl_lt
                      right_inv := fun x => hback_rot x l hl_lt }
                    (fun _ => by simp)
                    (fun i _ => by simp [hrot_back i l hl_lt])
          _ = ∑ x : Fin m, ∑ l ∈ Finset.Icc 1 d, (if rot x l ∈ I then R x else 0) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun x _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hswap]
      refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun x : Fin m => cov x = true)) fun x =>
        mul_nonneg (hR_nn x) (Nat.cast_nonneg _))
      refine Finset.sum_le_sum fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cov, decide_eq_true_eq,
        Finset.card_pos, Finset.Nonempty] at hx
      rcases hx with ⟨l, hl, hmem⟩
      have hcard_pos : 1 ≤ ((Finset.Icc 1 d).filter fun l => rot x l ∈ I).card :=
        Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hmem⟩⟩
      have h1 : (1 : ℝ) ≤ ((Finset.Icc 1 d).filter fun l => rot x l ∈ I).card := by
        exact_mod_cast hcard_pos
      calc R x = R x * 1 := (mul_one _).symm
        _ ≤ R x * _ := mul_le_mul_of_nonneg_left h1 (hR_nn x)
    -- If every cell is covered (`∀ x, cov x = true`), then `∑_{i ∈ I} P i ≥ d + a ≥ (|I| - d) * b`!
    by_cases hAllCov : ∀ x : Fin m, cov x = true
    · have hcov_eq : Finset.univ.filter (fun x : Fin m => cov x = true) = Finset.univ := by
        ext x; simp [hAllCov x]
      have hPsum : (d : ℝ) + a ≤ ∑ i ∈ I, P i := by
        rw [← hR_sum, ← hcov_eq]; exact hsum_P_ge
      have hsum_L_ge : (I.card : ℝ) * b - (d : ℝ) * b ≤ ∑ i ∈ I, (L i + K' i) := by
        have h1 : ∑ i ∈ I, P i ≤ ∑ i ∈ I, (L i + K' i) := Finset.sum_le_sum fun i hi => by
          linarith [hL_ge_P i hi, hK'_nn i]
        have hI_le_m : (I.card : ℝ) ≤ 3 * (d : ℝ) + 1 := by
          have := Finset.card_le_univ I; rw [Fintype.card_fin] at this
          exact_mod_cast this
        have h2d1 : (2 * (d : ℝ) + 1) * b ≤ (d : ℝ) + a := by
          have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith [hb_le, ha_hi, hb_pos, hdR]
        have h2 : ((I.card : ℝ) - d) * b ≤ (d : ℝ) + a := by nlinarith [hI_le_m, h2d1, hb_pos]
        linarith [hPsum, h1, h2]
      linarith [hsum_L_ge, hBa_nn]
    -- Otherwise there exists a break: a cell `x0` such that `rot x0 1, ..., rot x0 d ∉ I`.
    push Not at hAllCov
    rcases hAllCov with ⟨x0, hx0_false⟩
    have hx0_br : ∀ l ∈ Finset.Icc 1 d, rot x0 l ∉ I := fun l hl hmem => by
      have hpos : 0 < ((Finset.Icc 1 d).filter fun l => rot x0 l ∈ I).card :=
        Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hmem⟩⟩
      exact hx0_false (by dsimp [cov]; exact decide_eq_true hpos)
    -- Find the first active cell `start = rot x0 t0` after `x0`!
    have hex_t : ∃ t : ℕ, rot x0 t ∈ I := by
      rcases Finset.card_pos.mp (by omega : 0 < I.card) with ⟨y, hy⟩
      exact ⟨(y.val + m - x0.val) % m, by rwa [hrot_sub x0 y]⟩
    let t0 : ℕ := Nat.find hex_t
    have ht0_mem : rot x0 t0 ∈ I := Nat.find_spec hex_t
    have ht0_min : ∀ t < t0, rot x0 t ∉ I := fun t ht => Nat.find_min hex_t ht
    -- If `x0 ∈ I` we shift to `rot x0 1` first so `t0 > d`!
    have hex_br_start : ∃ s : Fin m, s ∈ I ∧ ∀ l ∈ Finset.Icc 1 d, back s l ∉ I := by
      have hex_pos : ∃ t : ℕ, 1 ≤ t ∧ rot x0 t ∈ I := by
        rcases Finset.card_pos.mp (by omega : 0 < I.card) with ⟨y, hy⟩
        by_cases hne : y = x0
        · have hgt1 : 1 < I.card := by omega
          rcases Finset.one_lt_card.mp hgt1 with ⟨y1, hy1, y2, hy2, h12⟩
          obtain ⟨z, hz, hzx⟩ : ∃ z ∈ I, z ≠ x0 :=
            if h1 : y1 = x0 then ⟨y2, hy2, fun h2 => h12 (h1.trans h2.symm)⟩ else ⟨y1, hy1, h1⟩
          refine ⟨(z.val + m - x0.val) % m, ?_, by rwa [hrot_sub x0 z]⟩
          by_contra h0; push Not at h0
          have hmod := mod_sub_fin x0 z
          rw [hmod] at h0; exact hzx (Fin.ext (by split_ifs at h0 <;> omega))
        · refine ⟨(y.val + m - x0.val) % m, ?_, by rwa [hrot_sub x0 y]⟩
          by_contra h0; push Not at h0
          have hmod := mod_sub_fin x0 y
          rw [hmod] at h0; exact hne (Fin.ext (by split_ifs at h0 <;> omega))
      let t1 := Nat.find hex_pos
      have ht1 := Nat.find_spec hex_pos
      have ht1_gt_d : d < t1 := by
        by_contra hle; push Not at hle
        exact hx0_br t1 (Finset.mem_Icc.mpr ⟨ht1.1, hle⟩) ht1.2
      refine ⟨rot x0 t1, ht1.2, fun l hl => ?_⟩
      simp only [Finset.mem_Icc] at hl
      have heq : back (rot x0 t1) l = rot x0 (t1 - l) := by
        have h1 : rot (rot x0 (t1 - l)) l = rot x0 t1 := by
          rw [hrot_add, show t1 - l + l = t1 by omega]
        rw [← h1, hback_rot _ l (by omega)]
      rw [heq]
      exact fun hmem => Nat.find_min hex_pos (by omega : t1 - l < t1) ⟨by omega, hmem⟩
    rcases hex_br_start with ⟨start, hstart_mem, hstart_br⟩
    let k := I.card
    -- Case 2a: `I` is a single consecutive run `{start, rot start 1, ..., rot start (k-1)}`!
    by_cases hsingle : I = (Finset.range k).image fun t => rot start t
    · have hk_le : k ≤ 2 * d + 1 := by
        by_contra hgt; push Not at hgt
        have hmem2 : rot start (2 * d + 1) ∈ I := by
          rw [hsingle]; exact Finset.mem_image.mpr ⟨2 * d + 1, Finset.mem_range.mpr (by omega), rfl⟩
        have heq : rot start (2 * d + 1) = back start d := by
          ext; dsimp [rot, back]
          rw [Nat.mod_eq_of_lt (by omega : d < m)]
          congr 1; dsimp [m]; omega
        rw [heq] at hmem2
        exact hstart_br d (Finset.mem_Icc.mpr ⟨by omega, le_refl d⟩) hmem2
      by_cases hk3 : d + 3 ≤ k
      · -- Subcase 2a-i: `k ≥ d + 3` — direct `P`-coverage gives `∑_{i ∈ I} P i ≥ k - d - 2 + a ≥ (k - d) * b`!
        let uncov := (Finset.Ico (k - 1) (m - d)).image fun t => rot start t
        have hsub_cov : Finset.univ \ uncov ⊆ Finset.univ.filter (fun x : Fin m => cov x = true) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
          let t := (x.val + m - start.val) % m
          have ht_lt : t < m := Nat.mod_lt _ hm_pos
          have hx_eq : rot start t = x := hrot_sub start x
          have ht_not : t ∉ Finset.Ico (k - 1) (m - d) := fun hm =>
            hx (Finset.mem_image.mpr ⟨t, hm, hx_eq⟩)
          simp only [Finset.mem_Ico] at ht_not
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, cov]
          rw [decide_eq_true_eq, Finset.card_pos]
          by_cases h1 : t < k - 1
          · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩, ?_⟩⟩
            rw [← hx_eq, hrot_add, hsingle]
            exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩
          · have h2 : m - d ≤ t := by omega
            refine ⟨m - t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
            rw [← hx_eq, hrot_add, show t + (m - t) = m by omega]
            have : rot start m = start := by
              ext; dsimp [rot]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt start.isLt]
            rw [this]; exact hstart_mem
        have huncov_le : ∑ x ∈ uncov, R x ≤ (m - d - (k - 1) : ℕ) := by
          calc ∑ x ∈ uncov, R x
              ≤ ∑ _x ∈ uncov, (1 : ℝ) := Finset.sum_le_sum fun x _ => by linarith [hS'_le x, hS'_nn x]
            _ = uncov.card := by simp
            _ ≤ ((Finset.Ico (k - 1) (m - d)).card : ℝ) := by exact_mod_cast Finset.card_image_le
            _ = ((m - d - (k - 1) : ℕ) : ℝ) := by simp [Nat.card_Ico]
        have hP_lb : (k : ℝ) - d - 2 + a ≤ ∑ i ∈ I, P i := by
          have hsplit := Finset.sum_sdiff (Finset.subset_univ uncov) (f := R)
          have h1 : (∑ x ∈ Finset.univ \ uncov, R x) ≤ ∑ i ∈ I, P i :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_cov fun x _ _ => hR_nn x) hsum_P_ge
          have hcast : ((m - d - (k - 1) : ℕ) : ℝ) = 2 * (d : ℝ) + 2 - k := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            dsimp [m]; push_cast; ring
          linarith [hsplit, hR_sum, huncov_le, h1, hcast]
        have hsum_L_ge : ((k : ℝ) - d) * b ≤ ∑ i ∈ I, (L i + K' i) := by
          have h1 : ∑ i ∈ I, P i ≤ ∑ i ∈ I, (L i + K' i) := Finset.sum_le_sum fun i hi => by
            linarith [hL_ge_P i hi, hK'_nn i]
          have hk3R : (d : ℝ) + 3 ≤ k := by exact_mod_cast hk3
          have h2 : ((k : ℝ) - d) * b ≤ (k : ℝ) - d - 2 + a := by
            nlinarith [hk3R, hb_le, ha_hi, ha_lo, hb_pos]
          linarith [hP_lb, h1, h2]
        linarith [hsum_L_ge, hBa_nn]
      · exact subst_case2a_ii hd ha_hi hb_pos hb_le hBa_nn R S' K' P L hR_nn hR_sum hS'_nn hS'_le hK'_nn hP_nn (fun _ => rfl) hanchor' I hkd hk3 hP_lt_b (fun _ => rfl) hL_ge_bR hL1_K1 start hstart_mem hstart_br hsingle
    · rw [← hL_eq]; exact subst_case2b hd ha_hi hb_pos hb_le hBa_nn R S' K' P L hR_nn hR_sum hS'_nn hS'_le hK'_nn hP_nn (fun _ => rfl) I hkd hP_lt_b (fun _ => rfl) hL_eq hL_ge_bR start hstart_mem hstart_br hsingle
  linarith [hstep_discard, hsum_I, hglobal]

/-- **Theorem 14 (`T54 §5.3`): Every tight interval tower has exact zero sharp insertion gain.**
    Here we record the clean scaling law of `T54 §5.3` linking the inner score `a`, inner sharp
    slope `b = 3a - 1`, and outer tight interval `C_{3d+1}^{1..d}` (`m = 3d + 1`):
    `(d + a) / m` has exact sharp slope `b / m`, trace `T / m²`, and zero gain whenever the
    inner kernel has zero sharp gain (`B_a(b) ≤ a * b - T`). -/
theorem tight_interval_tower_zero_sharp_gain {d : ℕ} (hd : 1 ≤ d)
    {a T Ba : ℝ} (ha_lo : 1 / 3 < a) (ha_hi : a ≤ 1 / 2)
    (hinner_zero : Ba ≤ a * (3 * a - 1) - T) :
    let m : ℝ := 3 * (d : ℝ) + 1
    let a' : ℝ := ((d : ℝ) + a) / m
    let b : ℝ := 3 * a - 1
    let b' : ℝ := b / m
    let T' : ℝ := T / m ^ 2
    1 / 3 < a' ∧ a' ≤ 1 / 2 ∧
    3 * a' - 1 = b' ∧
    ((d : ℝ) * b + Ba) / m ^ 2 ≤ a' * b' - T' := by
  intro m a' b b' T'
  have hm_pos : 0 < m := by positivity
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have ha'_lo : 1 / 3 < a' := by
    dsimp [a', m]; rw [lt_div_iff₀ hm_pos]; linarith
  have ha'_hi : a' ≤ 1 / 2 := by
    dsimp [a', m]; rw [div_le_iff₀ hm_pos]; linarith
  have hslope : 3 * a' - 1 = b' := by
    dsimp [a', b', b, m]; field_simp [hm_ne]; ring
  have hgain : ((d : ℝ) * b + Ba) / m ^ 2 ≤ a' * b' - T' := by
    have hnum : (d : ℝ) * b + Ba ≤ ((d : ℝ) + a) * b - T := by
      dsimp [b] at hinner_zero ⊢; linarith
    have hRHS : a' * b' - T' = (((d : ℝ) + a) * b - T) / m ^ 2 := by
      dsimp [a', b', T']; field_simp [hm_ne]
    rw [hRHS]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg m)
  exact ⟨ha'_lo, ha'_hi, hslope, hgain⟩

/-! ## §7. Pure Cut-Only Zero-Diagonal Uniform Improvement `(27)–(30)` -/

/-- Admissible target function `f` with supporting slope `6 * H a` on `(1/3, 1/2]`. -/
structure AdmissibleTarget (f H : ℝ → ℝ) : Prop where
  H_nonneg : ∀ a, 1 / 3 ≤ a → a ≤ 1 / 2 → 0 ≤ H a
  H_le_half : ∀ a, 1 / 3 ≤ a → a ≤ 1 / 2 → H a ≤ 1 / 2
  support : ∀ a a', 1 / 3 ≤ a → a ≤ 1 / 2 → f a + 6 * H a * (a' - a) ≤ f a'

/-- Sharp cubic target `f_sharp(a) = (max 0 (3a - 1))²`. -/
def fSharp (a : ℝ) : ℝ := (max 0 (3 * a - 1)) ^ 2

/-- Sharp cubic slope `H_sharp(a) = max 0 (3a - 1)`. -/
def HSharp (a : ℝ) : ℝ := max 0 (3 * a - 1)

/-- Sixth-power CH(3)-equivalent target `f_CH(a) = (2/25) * (max 0 (a - 1/3) / 4)^6`. -/
noncomputable def fCH (a : ℝ) : ℝ := (2 / 25 : ℝ) * (max 0 (a - 1 / 3) / 4) ^ 6

/-- Sixth-power CH(3)-equivalent slope `H_CH(a) = f_CH'(a) / 6 = (2/25) * (max 0 (a - 1/3))^5 / 4^6`. -/
noncomputable def HCH (a : ℝ) : ℝ := (2 / 25 : ℝ) * (max 0 (a - 1 / 3)) ^ 5 / 4096

lemma fSharp_admissible : AdmissibleTarget fSharp HSharp := by
  refine ⟨fun a _ _ => le_max_left _ _, fun a hlo hhi => ?_, fun a a' hlo _ => ?_⟩
  · dsimp [HSharp]; exact max_le (by norm_num) (by linarith)
  · dsimp [fSharp, HSharp]
    have h1 : max 0 (3 * a - 1) = 3 * a - 1 := max_eq_right (by linarith)
    rw [h1]
    by_cases h2 : 0 ≤ 3 * a' - 1
    · rw [max_eq_right h2]; nlinarith [sq_nonneg (a' - a)]
    · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (3 * a - 1)]

lemma fCH_admissible : AdmissibleTarget fCH HCH := by
  refine ⟨fun a _ _ => ?_, fun a hlo hhi => ?_, fun a a' hlo _ => ?_⟩
  · dsimp [fCH, HCH]; positivity
  · dsimp [HCH]
    have h1 : max 0 (a - 1 / 3) = a - 1 / 3 := max_eq_right (by linarith)
    rw [h1]
    have hp : (a - 1 / 3) ^ 5 ≤ (1 / 6 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 5
    linarith [hp]
  · dsimp [fCH, HCH]
    have h1 : max 0 (a - 1 / 3) = a - 1 / 3 := max_eq_right (by linarith)
    rw [h1]
    set u := a - 1 / 3 with hu_def
    set v := max 0 (a' - 1 / 3) with hv_def
    have hu_nn : 0 ≤ u := by rw [hu_def]; linarith
    have hv_nn : 0 ≤ v := le_max_left _ _
    have huv : a' - a ≤ v - u := by
      have := le_max_right (0 : ℝ) (a' - 1 / 3)
      rw [← hv_def] at this; linarith [hu_def]
    have hconv : u ^ 6 + 6 * u ^ 5 * (v - u) ≤ v ^ 6 := by
      have : v ^ 6 - u ^ 6 - 6 * u ^ 5 * (v - u) =
          (v - u) ^ 2 * (v ^ 4 + 2 * v ^ 3 * u + 3 * v ^ 2 * u ^ 2 +
            4 * v * u ^ 3 + 5 * u ^ 4) := by ring
      have hnn : 0 ≤ v ^ 4 + 2 * v ^ 3 * u + 3 * v ^ 2 * u ^ 2 +
          4 * v * u ^ 3 + 5 * u ^ 4 := by positivity
      linarith [this, mul_nonneg (sq_nonneg (v - u)) hnn]
    have hstep : u ^ 6 + 6 * u ^ 5 * (a' - a) ≤ v ^ 6 := by
      have hnn : 0 ≤ 6 * u ^ 5 := by positivity
      linarith [hconv, mul_le_mul_of_nonneg_left huv hnn]
    have hmul : (2 / 25 : ℝ) / 4096 * (u ^ 6 + 6 * u ^ 5 * (a' - a)) ≤ (2 / 25 : ℝ) / 4096 * v ^ 6 :=
      mul_le_mul_of_nonneg_left hstep (by norm_num)
    have hL : (2 / 25 : ℝ) * (u / 4) ^ 6 + 6 * ((2 / 25 : ℝ) * u ^ 5 / 4096) * (a' - a) =
        (2 / 25 : ℝ) / 4096 * (u ^ 6 + 6 * u ^ 5 * (a' - a)) := by ring
    have hR : (2 / 25 : ℝ) * (v / 4) ^ 6 = (2 / 25 : ℝ) / 4096 * v ^ 6 := by ring
    linarith [hmul, hL, hR]

/-- Zero-diagonal `d`-outregular oriented graph on `Fin n`. -/
structure ZeroDiagOutreg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) : Prop where
  diag_zero : ∀ i, A i i = 0
  entries_01 : ∀ i j, A i j = 0 ∨ A i j = 1
  pair_le_one : ∀ i j, A i j + A j i ≤ 1
  outreg : ∀ i, ∑ j : Fin n, A i j = (d : ℝ)

lemma ZeroDiagOutreg.toSoftKernel {n d : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ZeroDiagOutreg A d) :
    SoftKernel A (fun _ => 1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun _ => by positivity, ?_, fun i j => ?_, hA.pair_le_one⟩
  · simp [ne_of_gt hnR]
  · rcases hA.entries_01 i j with h0 | h1 <;> linarith

lemma ZeroDiagOutreg.toRowEqualized {n d : ℕ} (_hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ZeroDiagOutreg A d) :
    RowEqualized A (fun _ => 1 / (n : ℝ)) ((d : ℝ) / n) := fun i => by
  rw [← Finset.sum_mul, hA.outreg i]; ring

/-- Objective `D_f(C, x, a) = 2 T(C, x) - f(a)`. -/
def objD {n : ℕ} (f : ℝ → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ) : ℝ :=
  2 * traceDensity C x - f a

/-- Cut count `e_A(R, S) = ∑_{i ∈ R, j ∈ S} A_{ij}` for subsets `R, S ⊆ Fin n`. -/
def cutCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (R S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ R, ∑ j ∈ S, A i j

private lemma sum_two_new_le {N : ℕ} (isNew : Fin N → Bool) (x' : Fin N → ℝ)
    (term : Fin N × Fin N × Fin N → ℝ) (S2 : Finset (Fin N × Fin N × Fin N)) (ε : ℝ)
    (hx'_nn : ∀ u, 0 ≤ x' u) (hx'_sum : ∑ u, x' u = 1)
    (hnew_sum : ∑ u ∈ Finset.univ.filter (fun u => isNew u = true), x' u = ε)
    (hterm_le : ∀ p, term p ≤ x' p.1 * x' p.2.1 * x' p.2.2)
    (hsub_pred : ∀ p ∈ S2,
      (isNew p.1 = true ∧ isNew p.2.1 = true) ∨
      (isNew p.2.1 = true ∧ isNew p.2.2 = true) ∨
      (isNew p.2.2 = true ∧ isNew p.1 = true)) :
    ∑ p ∈ S2, term p ≤ 3 * ε ^ 2 := by
  let New := Finset.univ.filter (fun u : Fin N => isNew u = true)
  let A12 := Finset.univ.filter fun p : Fin N × Fin N × Fin N =>
    isNew p.1 = true ∧ isNew p.2.1 = true
  let A23 := Finset.univ.filter fun p : Fin N × Fin N × Fin N =>
    isNew p.2.1 = true ∧ isNew p.2.2 = true
  let A31 := Finset.univ.filter fun p : Fin N × Fin N × Fin N =>
    isNew p.2.2 = true ∧ isNew p.1 = true
  have hprob_nn : ∀ p : Fin N × Fin N × Fin N, 0 ≤ x' p.1 * x' p.2.1 * x' p.2.2 := fun p =>
    mul_nonneg (mul_nonneg (hx'_nn p.1) (hx'_nn p.2.1)) (hx'_nn p.2.2)
  have hsub : S2 ⊆ A12 ∪ A23 ∪ A31 := fun p hm => by
    simp only [Finset.mem_union, A12, A23, A31, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hsub_pred p hm with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hA12 : ∑ p ∈ A12, x' p.1 * x' p.2.1 * x' p.2.2 = ε ^ 2 := by
    have : A12 = New ×ˢ (New ×ˢ Finset.univ) := by
      ext ⟨u, v, w⟩
      simp only [A12, New, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true]
    rw [this, Finset.sum_product]
    simp_rw [Finset.sum_product]
    calc ∑ u ∈ New, ∑ v ∈ New, ∑ w : Fin N, x' u * x' v * x' w
        = ∑ u ∈ New, ∑ v ∈ New, x' u * x' v :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              rw [← Finset.mul_sum, hx'_sum, mul_one]
      _ = (∑ u ∈ New, x' u) * (∑ v ∈ New, x' v) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ε ^ 2 := by rw [hnew_sum]; ring
  have hA23 : ∑ p ∈ A23, x' p.1 * x' p.2.1 * x' p.2.2 = ε ^ 2 := by
    rw [← hA12]
    exact Finset.sum_equiv
      { toFun := fun p => (p.2.1, p.2.2, p.1)
        invFun := fun p => (p.2.2, p.1, p.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      (fun ⟨_, _, _⟩ => by
        simp only [A23, A12, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk])
      (fun ⟨_, _, _⟩ _ => by dsimp only [Equiv.coe_fn_mk]; ring)
  have hA31 : ∑ p ∈ A31, x' p.1 * x' p.2.1 * x' p.2.2 = ε ^ 2 := by
    rw [← hA12]
    exact Finset.sum_equiv
      { toFun := fun p => (p.2.2, p.1, p.2.1)
        invFun := fun p => (p.2.1, p.2.2, p.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      (fun ⟨_, _, _⟩ => by
        simp only [A31, A12, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk])
      (fun ⟨_, _, _⟩ _ => by dsimp only [Equiv.coe_fn_mk]; ring)
  have hunion : ∀ s t : Finset (Fin N × Fin N × Fin N),
      ∑ p ∈ s ∪ t, x' p.1 * x' p.2.1 * x' p.2.2 ≤
        (∑ p ∈ s, x' p.1 * x' p.2.1 * x' p.2.2) + ∑ p ∈ t, x' p.1 * x' p.2.1 * x' p.2.2 :=
    fun s t => by
      have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t)
        (f := fun p => x' p.1 * x' p.2.1 * x' p.2.2)
      have h2 : 0 ≤ ∑ p ∈ s ∩ t, x' p.1 * x' p.2.1 * x' p.2.2 :=
        Finset.sum_nonneg fun p _ => hprob_nn p
      linarith
  calc ∑ p ∈ S2, term p
      ≤ ∑ p ∈ S2, x' p.1 * x' p.2.1 * x' p.2.2 := Finset.sum_le_sum fun p _ => hterm_le p
    _ ≤ ∑ p ∈ A12 ∪ A23 ∪ A31, x' p.1 * x' p.2.1 * x' p.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hprob_nn p
    _ ≤ (∑ p ∈ A12 ∪ A23, x' p.1 * x' p.2.1 * x' p.2.2) +
        ∑ p ∈ A31, x' p.1 * x' p.2.1 * x' p.2.2 := hunion (A12 ∪ A23) A31
    _ ≤ (∑ p ∈ A12, x' p.1 * x' p.2.1 * x' p.2.2) +
        (∑ p ∈ A23, x' p.1 * x' p.2.1 * x' p.2.2) +
        ∑ p ∈ A31, x' p.1 * x' p.2.1 * x' p.2.2 := by linarith [hunion A12 A23]
    _ = 3 * ε ^ 2 := by rw [hA12, hA23, hA31]; ring

private lemma pure_cut_trace_bound {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x)
    (r s : Fin m → Fin n → ℝ) (ν : Fin m → ℝ)
    (hr_nn : ∀ k i, 0 ≤ r k i) (hs_nn : ∀ k i, 0 ≤ s k i)
    (hrs_le : ∀ k i, r k i + s k i ≤ 1)
    (hν_nn : ∀ k, 0 ≤ ν k) (hν_sum : ∑ k : Fin m, ν k = 1)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 3 / 20)
    (x' : Fin (n + m) → ℝ) (C' : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    (hx'_nn : ∀ u, 0 ≤ x' u) (hx'_sum : ∑ u, x' u = 1)
    (hC'_nonneg : ∀ u v, 0 ≤ C' u v) (hC'_pair : ∀ u v, C' u v + C' v u ≤ 1)
    (hx'_inl : ∀ i, x' (finSumFinEquiv (m := n) (n := m) (Sum.inl i)) = (1 - ε) * x i)
    (hx'_inr : ∀ k, x' (finSumFinEquiv (m := n) (n := m) (Sum.inr k)) = ε * ν k)
    (hC'_ll : ∀ i j, C' (finSumFinEquiv (m := n) (n := m) (Sum.inl i))
        (finSumFinEquiv (m := n) (n := m) (Sum.inl j)) = C i j)
    (hC'_lr : ∀ i k, C' (finSumFinEquiv (m := n) (n := m) (Sum.inl i))
        (finSumFinEquiv (m := n) (n := m) (Sum.inr k)) = (1 - 2 * ε) * s k i)
    (hC'_rl : ∀ k i, C' (finSumFinEquiv (m := n) (n := m) (Sum.inr k))
        (finSumFinEquiv (m := n) (n := m) (Sum.inl i)) = (1 - 2 * ε) * r k i + 2 * ε) :
    let c_bar := ∑ k : Fin m, ν k * ∑ i : Fin n, ∑ j : Fin n, x i * r k i * C i j * x j * s k j
    traceDensity C' x' ≤
      traceDensity C x + 3 * ε * (c_bar - traceDensity C x) + 12 * ε ^ 2 := by
  intro c_bar
  have h1ε : 0 ≤ 1 - ε := by linarith
  have h12ε : 0 ≤ 1 - 2 * ε := by linarith
  have hc_nn : 0 ≤ c_bar := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hν_nn k) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (hr_nn k i)) (h.C_nonneg i j))
        (h.x_nonneg j)) (hs_nn k j))
  let e := finSumFinEquiv (m := n) (n := m)
  let term : Fin (n + m) × Fin (n + m) × Fin (n + m) → ℝ := fun ⟨u, v, w⟩ =>
    x' u * x' v * x' w * C' u v * C' v w * C' w u
  have hT_eq : traceDensity C' x' = ∑ p : Fin (n + m) × Fin (n + m) × Fin (n + m), term p := by
    rw [traceDensity_eq_sum]; simp_rw [Fintype.sum_prod_type]; rfl
  let isNew : Fin (n + m) → Bool := fun u => match e.symm u with | Sum.inl _ => false | Sum.inr _ => true
  let S0 := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    isNew p.1 = false ∧ isNew p.2.1 = false ∧ isNew p.2.2 = false
  let S1a := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    isNew p.1 = true ∧ isNew p.2.1 = false ∧ isNew p.2.2 = false
  let S1b := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    isNew p.1 = false ∧ isNew p.2.1 = true ∧ isNew p.2.2 = false
  let S1c := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    isNew p.1 = false ∧ isNew p.2.1 = false ∧ isNew p.2.2 = true
  let S2 := Finset.univ.filter fun p : Fin (n + m) × Fin (n + m) × Fin (n + m) =>
    (if isNew p.1 then 1 else 0) + (if isNew p.2.1 then 1 else 0) +
    (if isNew p.2.2 then 1 else 0) ≥ 2
  have hcov : Finset.univ = S0 ∪ S1a ∪ S1b ∪ S1c ∪ S2 := by
    ext ⟨u, v, w⟩; simp only [Finset.mem_univ, true_iff, Finset.mem_union,
      Finset.mem_filter, S0, S1a, S1b, S1c, S2]
    cases isNew u <;> cases isNew v <;> cases isNew w <;> decide
  have hd01a : Disjoint S0 S1a := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [S0, S1a, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2; cases h2.1
  have hd01b : Disjoint (S0 ∪ S1a) S1b := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_union, S0, S1a, S1b, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> rw [h1.2.1] at h2 <;> cases h2.2.1
  have hd01c : Disjoint (S0 ∪ S1a ∪ S1b) S1c := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_union, S0, S1a, S1b, S1c, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rw [h1.2.2] at h2 <;> cases h2.2.2
  have hdAll : Disjoint (S0 ∪ S1a ∪ S1b ∪ S1c) S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_union, S0, S1a, S1b, S1c, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ((h1 | h1) | h1) | h1 <;> simp [h1.1, h1.2.1, h1.2.2] at h2
  have hS0 : ∑ p ∈ S0, term p = (1 - ε) ^ 3 * traceDensity C x := by
    rw [traceDensity_eq_sum]
    calc ∑ p ∈ S0, term p
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            term (e (Sum.inl i), e (Sum.inl j), e (Sum.inl k)) := by
            rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                term (e (Sum.inl i), e (Sum.inl j), e (Sum.inl k))) =
                ∑ q : Fin n × Fin n × Fin n, term (e (Sum.inl q.1), e (Sum.inl q.2.1), e (Sum.inl q.2.2)) by
                  simp_rw [Fintype.sum_prod_type]]
            symm
            refine Finset.sum_bij (fun q _ => (e (Sum.inl q.1), e (Sum.inl q.2.1), e (Sum.inl q.2.2)))
              (fun q _ => by simp [S0, isNew])
              (fun q1 _ q2 _ heq => by
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext (Sum.inl.inj (e.injective heq.1))
                  (Prod.ext (Sum.inl.inj (e.injective heq.2.1)) (Sum.inl.inj (e.injective heq.2.2))))
              (fun ⟨u, v, w⟩ hmem => by
                simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, isNew] at hmem
                cases hu : e.symm u with
                | inr _ => simp [hu] at hmem
                | inl i =>
                  cases hv : e.symm v with
                  | inr _ => simp [hu, hv] at hmem
                  | inl j =>
                    cases hw : e.symm w with
                    | inr _ => simp [hu, hv, hw] at hmem
                    | inl k =>
                      exact ⟨(i, j, k), Finset.mem_univ _, by
                        simp only [Prod.mk.injEq]
                        exact ⟨by rw [← hu, e.apply_symm_apply],
                               by rw [← hv, e.apply_symm_apply],
                               by rw [← hw, e.apply_symm_apply]⟩⟩)
              (fun _ _ => rfl)
      _ = (1 - ε) ^ 3 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            x i * x j * x k * C i j * C j k * C k i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
              dsimp only [term]
              rw [hx'_inl i, hx'_inl j, hx'_inl k, hC'_ll i j, hC'_ll j k, hC'_ll k i]; ring
  have hS1a_bd : ∑ p ∈ S1a, term p ≤ ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) := by
    have heq1 : ∑ p ∈ S1a, term p =
        ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          term (e (Sum.inr k), e (Sum.inl i), e (Sum.inl j)) := by
      rw [show (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          term (e (Sum.inr k), e (Sum.inl i), e (Sum.inl j))) =
          ∑ q : Fin m × Fin n × Fin n, term (e (Sum.inr q.1), e (Sum.inl q.2.1), e (Sum.inl q.2.2)) by
            simp_rw [Fintype.sum_prod_type]]
      symm
      refine Finset.sum_bij (fun q _ => (e (Sum.inr q.1), e (Sum.inl q.2.1), e (Sum.inl q.2.2)))
        (fun q _ => by simp [S1a, isNew])
        (fun q1 _ q2 _ heq => by
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Sum.inr.inj (e.injective heq.1))
            (Prod.ext (Sum.inl.inj (e.injective heq.2.1)) (Sum.inl.inj (e.injective heq.2.2))))
        (fun ⟨u, v, w⟩ hmem => by
          simp only [S1a, Finset.mem_filter, Finset.mem_univ, true_and, isNew] at hmem
          cases hu : e.symm u with
          | inl _ => simp [hu] at hmem
          | inr k =>
            cases hv : e.symm v with
            | inr _ => simp [hu, hv] at hmem
            | inl i =>
              cases hw : e.symm w with
              | inr _ => simp [hu, hv, hw] at hmem
              | inl j =>
                exact ⟨(k, i, j), Finset.mem_univ _, by
                  simp only [Prod.mk.injEq]
                  exact ⟨by rw [← hu, e.apply_symm_apply],
                         by rw [← hv, e.apply_symm_apply],
                         by rw [← hw, e.apply_symm_apply]⟩⟩)
        (fun _ _ => rfl)
    rw [heq1]
    have hterm_le : ∀ k i j, term (e (Sum.inr k), e (Sum.inl i), e (Sum.inl j)) ≤
        ε * (1 - ε) ^ 2 * ν k * (x i * r k i * C i j * x j * s k j +
          2 * ε * (x i * x j)) := fun k i j => by
      dsimp only [term]
      rw [hx'_inr k, hx'_inl i, hx'_inl j, hC'_rl k i, hC'_ll i j, hC'_lr j k]
      have h1 : (1 - 2 * ε) ^ 2 ≤ 1 := by
        have : 0 ≤ 1 - (1 - 2 * ε) ^ 2 := by
          rw [show 1 - (1 - 2 * ε) ^ 2 = 4 * ε * (1 - ε) by ring]
          exact mul_nonneg (by linarith) h1ε
        linarith
      have hC_le : C i j ≤ 1 := h.C_le_one i j
      have hs_le : s k j ≤ 1 := by linarith [hrs_le k j, hr_nn k j]
      have ha : 0 ≤ r k i * C i j * s k j :=
        mul_nonneg (mul_nonneg (hr_nn k i) (h.C_nonneg i j)) (hs_nn k j)
      have hb : C i j * s k j ≤ 1 := by
        calc C i j * s k j ≤ 1 * 1 := mul_le_mul hC_le hs_le (hs_nn k j) (by norm_num)
          _ = 1 := one_mul 1
      have hfac : ((1 - 2 * ε) * r k i + 2 * ε) * C i j * ((1 - 2 * ε) * s k j) ≤
          r k i * C i j * s k j + 2 * ε := by
        have h12_le : 1 - 2 * ε ≤ 1 := by linarith
        calc ((1 - 2 * ε) * r k i + 2 * ε) * C i j * ((1 - 2 * ε) * s k j)
            = (1 - 2 * ε) ^ 2 * (r k i * C i j * s k j) +
              2 * ε * (1 - 2 * ε) * (C i j * s k j) := by ring
          _ ≤ 1 * (r k i * C i j * s k j) + 2 * ε * 1 * 1 := by
              refine add_le_add (mul_le_mul_of_nonneg_right h1 ha) ?_
              have h2e : 2 * ε * (1 - 2 * ε) ≤ 2 * ε :=
                mul_le_of_le_one_right (by linarith) h12_le
              calc 2 * ε * (1 - 2 * ε) * (C i j * s k j)
                  ≤ 2 * ε * 1 := mul_le_mul h2e hb (mul_nonneg (h.C_nonneg i j) (hs_nn k j)) (by linarith)
                _ = 2 * ε * 1 * 1 := by ring
          _ = r k i * C i j * s k j + 2 * ε := by ring
      have hwx : 0 ≤ ε * (1 - ε) ^ 2 * ν k * (x i * x j) :=
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hε_pos) (sq_nonneg _)) (hν_nn k))
          (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
      calc (ε * ν k) * ((1 - ε) * x i) * ((1 - ε) * x j) *
            ((1 - 2 * ε) * r k i + 2 * ε) * C i j * ((1 - 2 * ε) * s k j)
          = (ε * (1 - ε) ^ 2 * ν k * (x i * x j)) *
            (((1 - 2 * ε) * r k i + 2 * ε) * C i j * ((1 - 2 * ε) * s k j)) := by ring
        _ ≤ (ε * (1 - ε) ^ 2 * ν k * (x i * x j)) * (r k i * C i j * s k j + 2 * ε) :=
            mul_le_mul_of_nonneg_left hfac hwx
        _ = ε * (1 - ε) ^ 2 * ν k * (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j)) := by ring
    calc ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            term (e (Sum.inr k), e (Sum.inl i), e (Sum.inl j))
        ≤ ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            ε * (1 - ε) ^ 2 * ν k * (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hterm_le k i j
      _ = ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) := by
          have hx2 : (∑ i : Fin n, ∑ j : Fin n, x i * x j) = 1 := by
            calc _ = ∑ i : Fin n, x i * (∑ j : Fin n, x j) :=
                    Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = 1 := by simp_rw [h.x_sum, mul_one]; exact h.x_sum
          calc ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
                  ε * (1 - ε) ^ 2 * ν k * (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j))
              = ∑ k : Fin m, ε * (1 - ε) ^ 2 *
                  (ν k * (∑ i : Fin n, ∑ j : Fin n, x i * r k i * C i j * x j * s k j) + 2 * ε * ν k) :=
                  Finset.sum_congr rfl fun k _ => by
                    have hsum_in : ∑ i : Fin n, ∑ j : Fin n,
                        (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j)) =
                        (∑ i : Fin n, ∑ j : Fin n, x i * r k i * C i j * x j * s k j) + 2 * ε := by
                      calc _ = (∑ i : Fin n, ∑ j : Fin n, x i * r k i * C i j * x j * s k j) +
                              ∑ i : Fin n, ∑ j : Fin n, 2 * ε * (x i * x j) := by
                                simp_rw [Finset.sum_add_distrib]
                        _ = (∑ i : Fin n, ∑ j : Fin n, x i * r k i * C i j * x j * s k j) +
                              2 * ε * ∑ i : Fin n, ∑ j : Fin n, x i * x j := by
                                congr 1; simp_rw [← Finset.mul_sum]
                        _ = _ := by rw [hx2, mul_one]
                    calc ∑ i : Fin n, ∑ j : Fin n,
                            ε * (1 - ε) ^ 2 * ν k *
                              (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j))
                        = ε * (1 - ε) ^ 2 * ν k * ∑ i : Fin n, ∑ j : Fin n,
                              (x i * r k i * C i j * x j * s k j + 2 * ε * (x i * x j)) := by
                            rw [Finset.mul_sum]
                            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
                      _ = ε * (1 - ε) ^ 2 * ν k *
                            ((∑ i : Fin n, ∑ j : Fin n, x i * r k i * C i j * x j * s k j) + 2 * ε) := by
                            rw [hsum_in]
                      _ = _ := by ring
            _ = ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hν_sum, mul_one]
  have hcyc1b : ∑ p ∈ S1b, term p = ∑ p ∈ S1a, term p :=
    Finset.sum_equiv
      { toFun := fun p => (p.2.1, p.2.2, p.1)
        invFun := fun p => (p.2.2, p.1, p.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      (fun ⟨_, _, _⟩ => by
        simp only [S1b, S1a, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
        tauto)
      (fun ⟨_, _, _⟩ _ => by dsimp only [term, Equiv.coe_fn_mk]; ring)
  have hcyc1c : ∑ p ∈ S1c, term p = ∑ p ∈ S1a, term p :=
    Finset.sum_equiv
      { toFun := fun p => (p.2.2, p.1, p.2.1)
        invFun := fun p => (p.2.1, p.2.2, p.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      (fun ⟨_, _, _⟩ => by
        simp only [S1c, S1a, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
        tauto)
      (fun ⟨_, _, _⟩ _ => by dsimp only [term, Equiv.coe_fn_mk]; ring)
  have hS2_bd : ∑ p ∈ S2, term p ≤ 3 * ε ^ 2 := by
    have hnew_sum : ∑ u ∈ Finset.univ.filter (fun u : Fin (n + m) => isNew u = true), x' u = ε := by
      rw [← Finset.sum_bij (fun k _ => e (Sum.inr k))
        (fun k _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNew, Equiv.symm_apply_apply])
        (fun k1 _ k2 _ h => Sum.inr.inj (e.injective h))
        (fun u hm => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNew] at hm
          cases hu : e.symm u with
          | inl _ => simp only [hu] at hm; cases hm
          | inr k => exact ⟨k, Finset.mem_univ k, by rw [← hu, e.apply_symm_apply]⟩)
        (fun _ _ => rfl)]
      calc ∑ k : Fin m, x' (e (Sum.inr k))
          = ∑ k : Fin m, ε * ν k := Finset.sum_congr rfl fun k _ => hx'_inr k
        _ = ε := by rw [← Finset.mul_sum, hν_sum, mul_one]
    have hterm_le_prob : ∀ p, term p ≤ x' p.1 * x' p.2.1 * x' p.2.2 := fun ⟨u, v, w⟩ => by
      dsimp only [term]
      have h1 : C' u v ≤ 1 := by linarith [hC'_pair u v, hC'_nonneg v u]
      have h2 : C' v w ≤ 1 := by linarith [hC'_pair v w, hC'_nonneg w v]
      have h3 : C' w u ≤ 1 := by linarith [hC'_pair w u, hC'_nonneg u w]
      have h12 : C' u v * C' v w ≤ 1 := by
        calc C' u v * C' v w ≤ 1 * 1 := mul_le_mul h1 h2 (hC'_nonneg v w) (by norm_num)
          _ = 1 := one_mul 1
      have hp : C' u v * C' v w * C' w u ≤ 1 := by
        calc C' u v * C' v w * C' w u ≤ 1 * 1 := mul_le_mul h12 h3 (hC'_nonneg w u) (by norm_num)
          _ = 1 := one_mul 1
      calc x' u * x' v * x' w * C' u v * C' v w * C' w u
          = (x' u * x' v * x' w) * (C' u v * C' v w * C' w u) := by ring
        _ ≤ x' u * x' v * x' w :=
            mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hx'_nn u) (hx'_nn v)) (hx'_nn w)) hp
    refine sum_two_new_le isNew x' term S2 ε hx'_nn hx'_sum hnew_sum hterm_le_prob fun ⟨u, v, w⟩ hm => ?_
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    cases h1 : isNew u <;> cases h2 : isNew v <;> cases h3 : isNew w <;>
      simp [h1, h2, h3] at hm ⊢
  have hT_nn := traceDensity_nonneg h
  have hT_le_one := traceDensity_le_one h
  rw [hT_eq, hcov, Finset.sum_union hdAll, Finset.sum_union hd01c, Finset.sum_union hd01b,
    Finset.sum_union hd01a, hS0, hcyc1b, hcyc1c]
  have hbound1 : (1 - ε) ^ 3 * traceDensity C x +
      3 * ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) + 3 * ε ^ 2 ≤
      traceDensity C x + 3 * ε * (c_bar - traceDensity C x) + 12 * ε ^ 2 := by
    have hdiff : traceDensity C x + 3 * ε * (c_bar - traceDensity C x) + 12 * ε ^ 2 -
        ((1 - ε) ^ 3 * traceDensity C x + 3 * ε * (1 - ε) ^ 2 * (c_bar + 2 * ε) + 3 * ε ^ 2) =
        ε ^ 2 * (3 * (1 - traceDensity C x) + ε * traceDensity C x +
          3 * (2 - ε) * c_bar + 6 * ε * (2 - ε)) := by ring
    have hinner : 0 ≤ 3 * (1 - traceDensity C x) + ε * traceDensity C x +
        3 * (2 - ε) * c_bar + 6 * ε * (2 - ε) := by
      have h1 : 0 ≤ 3 * (1 - traceDensity C x) := by linarith
      have h2 : 0 ≤ ε * traceDensity C x := mul_nonneg (le_of_lt hε_pos) hT_nn
      have h3 : 0 ≤ 3 * (2 - ε) * c_bar := mul_nonneg (by linarith) hc_nn
      have h4 : 0 ≤ 6 * ε * (2 - ε) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith [hdiff, mul_nonneg (sq_nonneg ε) hinner]
  linarith [hS1a_bd, hS2_bd, hbound1]

/-- **Theorem 15 (`T54 §7 (29)`): Pure cut-only zero-diagonal uniform improvement.** -/
theorem pure_cut_zero_diag_uniform_improvement {n m d : ℕ} (hn : 0 < n)
    {f H : ℝ → ℝ} (hadm : AdmissibleTarget f H)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ZeroDiagOutreg A d)
    (ha_lo : 1 / 3 < (d : ℝ) / n) (ha_hi : (d : ℝ) / n ≤ 1 / 2)
    (R S : Fin m → Finset (Fin n)) (ν : Fin m → ℝ)
    (hdisj : ∀ k, Disjoint (R k) (S k)) (hR_card : ∀ k, (R k).card = d)
    (hν_nn : ∀ k, 0 ≤ ν k) (hν_sum : ∑ k : Fin m, ν k = 1)
    (hΓ_pos :
      let a : ℝ := (d : ℝ) / n
      let σ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i => ∑ k : Fin m, ν k * (if i ∈ S k then (1 : ℝ) else 0))
      let c_bar : ℝ := ∑ k : Fin m, ν k * (cutCount A (R k) (S k) / (n : ℝ) ^ 2)
      0 < H a * σ - c_bar - (a * H a - traceDensity A (fun _ => 1 / (n : ℝ)))) :
    let a : ℝ := (d : ℝ) / n
    let x : Fin n → ℝ := fun _ => 1 / (n : ℝ)
    let σ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i => ∑ k : Fin m, ν k * (if i ∈ S k then (1 : ℝ) else 0))
    let c_bar : ℝ := ∑ k : Fin m, ν k * (cutCount A (R k) (S k) / (n : ℝ) ^ 2)
    let Γ : ℝ := H a * σ - c_bar - (a * H a - traceDensity A x)
    let ε : ℝ := Γ / 10
    let e := finSumFinEquiv (m := n) (n := m)
    let x' : Fin (n + m) → ℝ := fun u =>
      match e.symm u with
      | Sum.inl i => (1 - ε) * x i
      | Sum.inr k => ε * ν k
    let C' : Matrix (Fin (n + m)) (Fin (n + m)) ℝ := Matrix.of fun u v =>
      match e.symm u, e.symm v with
      | Sum.inl i, Sum.inl j => A i j
      | Sum.inl i, Sum.inr k => (1 - 2 * ε) * (if i ∈ S k then (1 : ℝ) else 0)
      | Sum.inr k, Sum.inl i => (1 - 2 * ε) * (if i ∈ R k then (1 : ℝ) else 0) + 2 * ε
      | Sum.inr _, Sum.inr _ => 0
    let a' : ℝ := a + ε * (σ - a) - 2 * ε ^ 2 * σ
    SoftKernel C' x' ∧
    (∀ u : Fin (n + m), C' u u = 0) ∧
    (∀ u : Fin (n + m), a' ≤ ∑ v : Fin (n + m), C' u v * x' v) ∧
    traceDensity C' x' ≤ traceDensity A x + 3 * ε * (c_bar - traceDensity A x) + 12 * ε ^ 2 ∧
    objD f C' x' a' ≤ objD f A x a - (3 / 10) * Γ ^ 2 := by
  intro a x σ c_bar Γ ε e x' C' a'
  have hSK := hA.toSoftKernel hn
  have hEq := hA.toRowEqualized hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hH_nn : 0 ≤ H a := hadm.H_nonneg a (le_of_lt ha_lo) ha_hi
  have hH_le : H a ≤ 1 / 2 := hadm.H_le_half a (le_of_lt ha_lo) ha_hi
  have hT_le_one : traceDensity A x ≤ 1 := traceDensity_le_one hSK
  have hσ_nn : 0 ≤ σ := Finset.le_inf' _ _ fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hν_nn k) (by split_ifs <;> norm_num)
  have hσ_le_one : σ ≤ 1 := by
    have h1 := Finset.inf'_le (fun i => ∑ k : Fin m, ν k * (if i ∈ S k then (1 : ℝ) else 0))
      (Finset.mem_univ ⟨0, hn⟩)
    have h2 : ∑ k : Fin m, ν k * (if (⟨0, hn⟩ : Fin n) ∈ S k then (1 : ℝ) else 0) ≤ 1 := by
      calc _ ≤ ∑ k : Fin m, ν k * 1 := Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hν_nn k)
        _ = 1 := by simp [hν_sum]
    linarith
  have hc_nn : 0 ≤ c_bar := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hν_nn k) (div_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hSK.C_nonneg i j) (sq_nonneg _))
  have hΓ_le : Γ ≤ 3 / 2 := by dsimp [Γ]; nlinarith [hH_nn, hH_le, hσ_le_one, hc_nn, hT_le_one, ha_lo]
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_le : ε ≤ 3 / 20 := by dsimp [ε]; linarith
  have h1ε : 0 ≤ 1 - ε := by linarith
  have h12ε : 0 ≤ 1 - 2 * ε := by linarith
  have hx'_nn : ∀ u, 0 ≤ x' u := fun u => by
    dsimp [x']; cases e.symm u with
    | inl i => exact mul_nonneg h1ε (hSK.x_nonneg i)
    | inr k => exact mul_nonneg (le_of_lt hε_pos) (hν_nn k)
  have hx'_sum : ∑ u : Fin (n + m), x' u = 1 := by
    rw [← Equiv.sum_comp e]; simp only [x', Equiv.symm_apply_apply, Fintype.sum_sum_type]
    rw [← Finset.mul_sum, hSK.x_sum, mul_one, ← Finset.mul_sum, hν_sum, mul_one]; ring
  have hC'_nonneg : ∀ u v, 0 ≤ C' u v := fun u v => by
    dsimp [C']; cases e.symm u <;> cases e.symm v
    · exact hSK.C_nonneg _ _
    · exact mul_nonneg h12ε (by split_ifs <;> norm_num)
    · exact add_nonneg (mul_nonneg h12ε (by split_ifs <;> norm_num)) (by linarith)
    · exact le_refl 0
  have hC'_pair : ∀ u v, C' u v + C' v u ≤ 1 := fun u v => by
    dsimp [C']
    cases hu : e.symm u with
    | inl i =>
      cases hv : e.symm v with
      | inl j => exact hA.pair_le_one i j
      | inr k =>
        have hrs : (if i ∈ R k then (1 : ℝ) else 0) + (if i ∈ S k then (1 : ℝ) else 0) ≤ 1 := by
          by_cases h1 : i ∈ R k
          · have h2 : i ∉ S k := Finset.disjoint_left.mp (hdisj k) h1
            simp [h1, h2]
          · by_cases h2 : i ∈ S k <;> simp [h1, h2]
        nlinarith [h12ε, hrs]
    | inr k =>
      cases hv : e.symm v with
      | inl i =>
        have hrs : (if i ∈ R k then (1 : ℝ) else 0) + (if i ∈ S k then (1 : ℝ) else 0) ≤ 1 := by
          by_cases h1 : i ∈ R k
          · have h2 : i ∉ S k := Finset.disjoint_left.mp (hdisj k) h1
            simp [h1, h2]
          · by_cases h2 : i ∈ S k <;> simp [h1, h2]
        nlinarith [h12ε, hrs]
      | inr l => norm_num
  have hSK' : SoftKernel C' x' := ⟨hx'_nn, hx'_sum, hC'_nonneg, hC'_pair⟩
  have hdiag' : ∀ u, C' u u = 0 := fun u => by
    dsimp [C']; cases e.symm u with
    | inl i => exact hA.diag_zero i
    | inr _ => rfl
  let r : Fin m → Fin n → ℝ := fun k i => if i ∈ R k then 1 else 0
  let s : Fin m → Fin n → ℝ := fun k i => if i ∈ S k then 1 else 0
  have hr_nn : ∀ k i, 0 ≤ r k i := fun k i => by dsimp [r]; split_ifs <;> norm_num
  have hs_nn : ∀ k i, 0 ≤ s k i := fun k i => by dsimp [s]; split_ifs <;> norm_num
  have hrs_le : ∀ k i, r k i + s k i ≤ 1 := fun k i => by
    dsimp [r, s]
    by_cases h1 : i ∈ R k
    · have h2 : i ∉ S k := Finset.disjoint_left.mp (hdisj k) h1
      simp [h1, h2]
    · by_cases h2 : i ∈ S k <;> simp [h1, h2]
  have hr_sum : ∀ k, ∑ i : Fin n, x i * r k i = a := fun k => by
    dsimp [x, r, a]; rw [← Finset.mul_sum, ← Finset.sum_filter]
    simp [hR_card k]; ring
  have hrow' : ∀ u, a' ≤ ∑ v : Fin (n + m), C' u v * x' v := fun u => by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    cases hu : e.symm u with
    | inl i =>
      have hL : ∑ j : Fin n, C' u (e (Sum.inl j)) * x' (e (Sum.inl j)) = (1 - ε) * a := by
        calc _ = ∑ j : Fin n, (1 - ε) * (A i j * x j) :=
              Finset.sum_congr rfl fun j _ => by dsimp [C', x']; rw [hu, Equiv.symm_apply_apply]; ring
          _ = (1 - ε) * a := by rw [← Finset.mul_sum, hEq i]
      have hR : ε * (1 - 2 * ε) * σ ≤ ∑ k : Fin m, C' u (e (Sum.inr k)) * x' (e (Sum.inr k)) := by
        have hσ_le := Finset.inf'_le (fun i => ∑ k : Fin m, ν k * s k i) (Finset.mem_univ i)
        calc ε * (1 - 2 * ε) * σ
            ≤ ε * (1 - 2 * ε) * ∑ k : Fin m, ν k * s k i :=
              mul_le_mul_of_nonneg_left hσ_le (mul_nonneg (le_of_lt hε_pos) h12ε)
          _ = ∑ k : Fin m, C' u (e (Sum.inr k)) * x' (e (Sum.inr k)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              dsimp [C', x', s]; rw [hu, Equiv.symm_apply_apply]; ring
      rw [hL]; dsimp [a']; linarith [hR]
    | inr k =>
      have hL : ∑ i : Fin n, C' u (e (Sum.inl i)) * x' (e (Sum.inl i)) =
          (1 - ε) * (a + 2 * ε * (1 - a)) := by
        calc _ = ∑ i : Fin n, (1 - ε) * ((1 - 2 * ε) * (x i * r k i) + 2 * ε * x i) :=
              Finset.sum_congr rfl fun i _ => by dsimp [C', x', r]; rw [hu, Equiv.symm_apply_apply]; ring
          _ = (1 - ε) * ((1 - 2 * ε) * a + 2 * ε * 1) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                  hr_sum k, ← Finset.mul_sum, hSK.x_sum]
          _ = (1 - ε) * (a + 2 * ε * (1 - a)) := by ring
      have hR : 0 ≤ ∑ l : Fin m, C' u (e (Sum.inr l)) * x' (e (Sum.inr l)) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (hC'_nonneg _ _) (hx'_nn _)
      rw [hL]; dsimp [a']
      have h1 : a + ε * (σ - a) - 2 * ε ^ 2 * σ ≤ a + ε * (1 - a) - 2 * ε ^ 2 := by
        have hdiff : (a + ε * (1 - a) - 2 * ε ^ 2) - (a + ε * (σ - a) - 2 * ε ^ 2 * σ) =
            ε * (1 - 2 * ε) * (1 - σ) := by ring
        linarith [mul_nonneg (mul_nonneg (le_of_lt hε_pos) h12ε) (by linarith : 0 ≤ 1 - σ)]
      have h2 : a + ε * (1 - a) - 2 * ε ^ 2 ≤ (1 - ε) * (a + 2 * ε * (1 - a)) := by
        have : (1 - ε) * (a + 2 * ε * (1 - a)) - (a + ε * (1 - a) - 2 * ε ^ 2) =
            ε * (1 - 2 * a) + 2 * ε ^ 2 * a := by ring
        nlinarith [hε_pos, ha_lo, ha_hi]
      linarith
  have hc_eq : (∑ k : Fin m, ν k * ∑ i : Fin n, ∑ j : Fin n, x i * r k i * A i j * x j * s k j) =
      c_bar := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; dsimp [cutCount, x, r, s]
    rw [Finset.sum_div]
    calc ∑ i : Fin n, ∑ j : Fin n, 1 / (n : ℝ) * (if i ∈ R k then 1 else 0) * A i j *
            (1 / (n : ℝ)) * (if j ∈ S k then 1 else 0)
        = ∑ i : Fin n, (if i ∈ R k then ∑ j : Fin n, (if j ∈ S k then A i j / (n : ℝ) ^ 2 else 0) else 0) :=
            Finset.sum_congr rfl fun i _ => by
              by_cases hi : i ∈ R k
              · simp only [hi, ↓reduceIte, mul_one]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hj : j ∈ S k <;> simp [hj]; field_simp [hn_ne]
              · simp [hi]
      _ = ∑ i ∈ R k, (∑ j ∈ S k, A i j) / (n : ℝ) ^ 2 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_div]
  have hT_bd : traceDensity C' x' ≤ traceDensity A x + 3 * ε * (c_bar - traceDensity A x) + 12 * ε ^ 2 := by
    rw [← hc_eq]
    exact pure_cut_trace_bound hSK r s ν hr_nn hs_nn hrs_le hν_nn hν_sum ε hε_pos hε_le
      x' C' hx'_nn hx'_sum hC'_nonneg hC'_pair
      (fun i => by dsimp only [x']; rw [Equiv.symm_apply_apply])
      (fun k => by dsimp only [x']; rw [Equiv.symm_apply_apply])
      (fun i j => by dsimp only [C', Matrix.of_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
      (fun i k => by dsimp only [C', Matrix.of_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
      (fun k i => by dsimp only [C', Matrix.of_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  have hobj : objD f C' x' a' ≤ objD f A x a - (3 / 10) * Γ ^ 2 := by
    have hsup := hadm.support a a' (le_of_lt ha_lo) ha_hi
    have hHσ : H a * σ ≤ 1 / 2 := by nlinarith [hH_nn, hH_le, hσ_nn, hσ_le_one]
    have h6H : 6 * H a * (2 * ε ^ 2 * σ) ≤ 6 * ε ^ 2 := by nlinarith [hHσ, sq_nonneg ε]
    have hdiff_a : a' - a = ε * (σ - a) - 2 * ε ^ 2 * σ := by dsimp [a']; ring
    have hstep1 : 2 * traceDensity C' x' - f a' ≤ 2 * traceDensity A x - f a - 6 * ε * Γ + 30 * ε ^ 2 := by
      dsimp [Γ] at *; linarith [hT_bd, hsup, hdiff_a, h6H]
    have hopt : -6 * ε * Γ + 30 * ε ^ 2 = -(3 / 10) * Γ ^ 2 := by dsimp [ε]; ring
    unfold objD; linarith [hstep1, hopt]
  exact ⟨hSK', hdiag', hrow', hT_bd, hobj⟩

/-- **Theorem 16 (`T54 §7.1 (30)`): Baseline quarter bound on negative inputs for both
    `fSharp` and `fCH`.** -/
theorem negative_input_baseline_quarter_bound {a T : ℝ}
    (ha_lo : 1 / 3 < a) (ha_hi : a ≤ 1 / 2) :
    (2 * T - fSharp a < 0 →
      HSharp a / 4 ≤ HSharp a * (1 - a) / 2 ∧
      HSharp a * (1 - a) / 2 < a * HSharp a - T) ∧
    (2 * T - fCH a < 0 →
      HCH a / 4 ≤ HCH a * (1 - a) / 2 ∧
      HCH a * (1 - a) / 2 < a * HCH a - T) := by
  constructor
  · intro hneg
    have hH_eq : HSharp a = 3 * a - 1 := max_eq_right (by linarith)
    have hf_eq : fSharp a / 2 = HSharp a * (3 * a - 1) / 2 := by
      rw [hH_eq]; dsimp [fSharp]; rw [max_eq_right (by linarith)]; ring
    have hH_pos : 0 < HSharp a := by rw [hH_eq]; linarith
    constructor
    · nlinarith [hH_pos, ha_hi]
    · have : a * HSharp a - fSharp a / 2 = HSharp a * (1 - a) / 2 := by
        rw [hf_eq]; ring
      linarith [hneg, this]
  · intro hneg
    have hu : max 0 (a - 1 / 3) = a - 1 / 3 := max_eq_right (by linarith)
    have hH_pos : 0 < HCH a := by
      dsimp [HCH]; rw [hu]
      have ha' : 0 < a - 1 / 3 := by linarith
      exact div_pos (mul_pos (by norm_num) (pow_pos ha' 5)) (by norm_num)
    have hf_eq : fCH a / 2 = HCH a * (a - 1 / 3) / 2 := by
      dsimp [fCH, HCH]; rw [hu]; ring
    constructor
    · nlinarith [hH_pos, ha_hi]
    · have : HCH a * (1 - a) / 2 ≤ a * HCH a - fCH a / 2 := by
        rw [hf_eq]; nlinarith [hH_pos, ha_lo]
      linarith [hneg, this]

/-- **Theorem 17 (`T54 §7.1`): Zero-cost mixtures supported on `|S_k| < n / 5` lie strictly
    below the negative-input baseline (for both `fSharp` and `fCH`).** -/
theorem zero_cost_below_fifth_fails_baseline {n m : ℕ} (hn : 0 < n) (_hm : 0 < m)
    {a T : ℝ} (ha_lo : 1 / 3 < a) (ha_hi : a ≤ 1 / 2)
    (S : Fin m → Finset (Fin n)) (ν : Fin m → ℝ)
    (hν_nn : ∀ k, 0 ≤ ν k) (hν_sum : ∑ k : Fin m, ν k = 1)
    (hS_small : ∀ k, ((S k).card : ℝ) < (n : ℝ) / 5) :
    let σ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i => ∑ k : Fin m, ν k * (if i ∈ S k then (1 : ℝ) else 0))
    σ < 1 / 5 ∧
    (2 * T - fSharp a < 0 → HSharp a * σ < a * HSharp a - T) ∧
    (2 * T - fCH a < 0 → HCH a * σ < a * HCH a - T) := by
  intro σ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have havg : ∑ i : Fin n, ∑ k : Fin m, ν k * (if i ∈ S k then (1 : ℝ) else 0) < (n : ℝ) / 5 := by
    rw [Finset.sum_comm]
    calc ∑ k : Fin m, ∑ i : Fin n, ν k * (if i ∈ S k then (1 : ℝ) else 0)
        = ∑ k : Fin m, ν k * ((S k).card : ℝ) := Finset.sum_congr rfl fun k _ => by
            rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp
      _ < ∑ k : Fin m, ν k * ((n : ℝ) / 5) := by
            have ⟨k0, hk0⟩ : ∃ k : Fin m, 0 < ν k := by
              by_contra hall; push Not at hall
              have : ∑ k : Fin m, ν k ≤ 0 := Finset.sum_nonpos fun k _ => hall k
              linarith [hν_sum]
            exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (le_of_lt (hS_small k)) (hν_nn k))
              ⟨k0, Finset.mem_univ k0, mul_lt_mul_of_pos_left (hS_small k0) hk0⟩
      _ = (n : ℝ) / 5 := by rw [← Finset.sum_mul, hν_sum, one_mul]
  have hσ_lt : σ < 1 / 5 := by
    by_contra hge; push Not at hge
    have hlb : (n : ℝ) * (1 / 5) ≤ ∑ i : Fin n, ∑ k : Fin m, ν k * (if i ∈ S k then (1 : ℝ) else 0) := by
      calc (n : ℝ) * (1 / 5)
          = ∑ _i : Fin n, (1 / 5 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
            le_trans hge (Finset.inf'_le _ (Finset.mem_univ i))
    linarith [havg, hlb]
  have hbase := negative_input_baseline_quarter_bound (T := T) ha_lo ha_hi
  refine ⟨hσ_lt, fun hneg => ?_, fun hneg => ?_⟩
  · have hb := hbase.1 hneg
    have hH_pos : 0 < HSharp a := by dsimp [HSharp]; rw [max_eq_right (by linarith)]; linarith
    nlinarith [hb.1, hb.2, hσ_lt, hH_pos]
  · have hb := hbase.2 hneg
    have hH_pos : 0 < HCH a := by dsimp [HCH]; rw [max_eq_right (by linarith)]; positivity
    nlinarith [hb.1, hb.2, hσ_lt, hH_pos]

end DATG.Batch11.PureCutAndAlternating
