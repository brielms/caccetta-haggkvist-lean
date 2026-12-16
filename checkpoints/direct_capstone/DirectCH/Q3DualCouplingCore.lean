import checkpoints.direct_capstone.DirectCH.Q3FarkasSeymourCore

/-! # `C.hsub` Deletion Dual, Nonnegative Shift Inverse `P = (I + 3A - J)⁻¹`, & Dual Weight Coupling

This module establishes the self-contained primal-dual matrix and coupling core on every
`ShiftCore D w` (with ZERO extra hypotheses beyond `ShiftCore`), wired directly to full all-`r`
literal `CH(3)`:

1. **Exact `C.hsub` Deletion Dual (`shiftCore_deletion_dual`, `shiftCore_single_deletion_dual`):**
   For every nonempty proper `T ⊂ univ`, there exists `q ∈ Δ(V \ T)` with
   `∀ u ∉ T, q u + 3 * q(inN D u) ≤ 1` and `w(T) + 1 ≤ 3 * ∑_{t ∈ T} w t * q(inN D t)`.
2. **In-Neighborhood Dominating-Vertex Weight Floor (`shiftCore_weight_ge_three_halves_of_inSink`):**
   If `inN D x` has a dominating vertex `v*` with an out-neighbor `z ≠ x` (e.g., whenever `inN D x`
   is a tournament on a prime `ShiftCore`), then `q^{(x)}(inN D x) ≤ 5 / 9` and **`3 / 2 ≤ w x`**
   (a `3×` lift over the universal `1 / 2 ≤ w x` floor).
3. **Self-Contained Nonnegative Shift Inverse `P = (I + 3A - J)⁻¹ ≥ 0` (`shiftCore_shiftInv_nonneg`):**
   Every `ShiftCore D w` has invertible `shiftMat D := 1 + 3 • A - J` with entrywise nonnegative
   inverse `P := (shiftMat D)⁻¹ ≥ 0`, exact row sums `w i = ∑ j, P i j`, exact reverse weights
   `w' j = ∑ i, P i j > 0` satisfying `w' j + 3 * w'(inN D j) = W + 1`, exact total-weight match
   `∑ v, w' v = ∑ v, w v`, diagonal cap `3 * P x x ≤ min (w x) (w' x)`, and exact column
   quadratic-form congruence `∑_{u→v} P u j * P v j - ∑_{u~v} P u j * P v j = P j j ≥ 0`.
4. **Opposite-Sign Farkas--Seymour Coupling & Unconditional L1 Asymmetry Floor (`shiftCore_dual_L1_ge_two`):**
   Every Farkas--Seymour distribution `p` of `D` satisfies the exact column identity
   `∑_k (p(I_k) - p(O_k)) * P k j = p j + ∑_k (p(Z_k) - p(I_k)) * P k j ≥ p j`,
   simultaneous opposite-sign drift `1 ≤ ∑_u p u (w(O_u) - w(I_u))` and
   `1/2 ≤ ∑_u p u (w'(I_u) - w'(O_u))`, and the unconditional forward/reverse asymmetry floor
   **`2 ≤ ∑ v, |w v - w' v|`** (plus direct reduction `literal_CH3_of_dual_L1_lt_two`).
5. **General-Subset Farkas--Seymour Boundary Transfer (`shiftCore_subset_farkas_transfer`):**
   For every nonempty `U ⊆ univ`, there exists `p_U ∈ Δ(U)` transferring `w(O_u) - w(Z_u)` across
   the cut `(U, univ \ U)`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Q3DualCouplingCore

open Finset
open scoped Classical Matrix
open LeanCH.DirectCapstone.ResidualFlow
open LeanCH.DirectCapstone.HarmonicBootstrap
open LeanCH.DirectCapstone.Q3ClosureCore
open LeanCH.DirectCapstone.Q3DualMaximalCore
open LeanCH.DirectCapstone.Q3ArcHeadClosure
open LeanCH.DirectCapstone.Q3KirchhoffClosure
open LeanCH.DirectCapstone.Q3BoxGapCore
open LeanCH.DirectCapstone.Q3PeakKirchhoff
open LeanCH.DirectCapstone.Q3ThreeFreeCore
open LeanCH.DirectCapstone.Q3WithinRowCore
open LeanCH.DirectCapstone.Q3RegimeBCore
open LeanCH.DirectCapstone.Q3FarkasSeymourCore

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: Exact `C.hsub` Deletion Dual & Dominating-In-Neighbor `3/2` Weight Floor -/

/-- **Exact `C.hsub` Deletion Dual (`shiftCore_deletion_dual`):**
For EVERY nonempty proper subset `T ⊂ univ` of ANY `ShiftCore D w`, there exists a probability
distribution `q : V → ℝ` supported on `V \ T` (`q = 0` on `T`, `0 ≤ q`, `∑ q = 1`) such that:
1. `∀ u ∉ T, q u + 3 * q(inN D u) ≤ 1`,
2. `(∑ t ∈ T, w t) + 1 ≤ 3 * ∑ t ∈ T, w t * ∑ v ∈ inN D t, q v`. -/
theorem shiftCore_deletion_dual [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {T : Finset V} (hTne : T.Nonempty) (hTssub : T ⊂ univ) :
    ∃ q : V → ℝ,
      (∀ v : V, 0 ≤ q v) ∧
      (∀ t ∈ T, q t = 0) ∧
      (∑ v : V, q v = 1) ∧
      (∀ u : V, u ∉ T → q u + 3 * (∑ v ∈ inN D u, q v) ≤ 1) ∧
      (∑ t ∈ T, w t) + 1 ≤ 3 * ∑ t ∈ T, w t * ∑ v ∈ inN D t, q v := by
  let U : Finset V := univ \ T
  have hUne : U.Nonempty := by
    obtain ⟨u, _, huT⟩ := exists_of_ssubset hTssub
    exact ⟨u, mem_sdiff.mpr ⟨mem_univ u, huT⟩⟩
  have hUssub : U ⊂ univ := by
    obtain ⟨t0, ht0⟩ := hTne
    refine ⟨subset_univ U, fun huniv => ?_⟩
    exact (mem_sdiff.mp (huniv (mem_univ t0))).2 ht0
  let _ : Nonempty U := hUne.to_subtype
  -- Apply finite Farkas duality (`fair_of_no_bad`) on `U` to `Q a b = 1 - δ_{ab} - 3 * 1_{D a b}`!
  let Q : U → U → ℝ := fun a b =>
    1 - (if a = b then (1 : ℝ) else 0) - 3 * (if D a.val b.val then (1 : ℝ) else 0)
  have hno_bad : ¬ ∃ y ∈ LeanCH.BR.FiniteDual.simplex (V := U),
      ∀ a : U, LeanCH.BR.FiniteDual.row Q y a < 0 := by
    rintro ⟨y, ⟨hy_nn, hy_sum⟩, hy_neg⟩
    let S : Finset V := U.filter fun v => ∃ h : v ∈ U, 0 < y ⟨v, h⟩
    have hSne : S.Nonempty := by
      by_contra hemp
      have h0 : ∀ a : U, y a = 0 := fun a => by
        have hle : y a ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hemp ⟨a.val, mem_filter.mpr ⟨a.property, a.property, hpos⟩⟩
        exact le_antisymm hle (hy_nn a)
      have : ∑ a : U, y a = 0 := sum_eq_zero fun a _ => h0 a
      linarith
    have hS_sub_U : S ⊆ U := filter_subset _ _
    have hSssub : S ⊂ univ := lt_of_le_of_lt hS_sub_U hUssub
    let yV : V → ℝ := fun v => if h : v ∈ U then y ⟨v, h⟩ else 0
    have hyV_pos : ∀ v ∈ S, 0 < yV v := fun v hv => by
      obtain ⟨hvU, hpos⟩ := (mem_filter.mp hv).2
      simp only [yV, hvU, ↓reduceDIte]; exact hpos
    obtain ⟨u0, hu0S, hu0_le⟩ := C.hsub S hSne hSssub yV hyV_pos
    have hu0U : u0 ∈ U := hS_sub_U hu0S
    let a0 : U := ⟨u0, hu0U⟩
    have hy_zero_out : ∀ b : U, b.val ∉ S → y b = 0 := fun b hb => by
      have hle : y b ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hb (mem_filter.mpr ⟨b.property, b.property, hpos⟩)
      exact le_antisymm hle (hy_nn b)
    have hsumS : ∑ v ∈ S, yV v = 1 := by
      have h1 : (∑ v ∈ S, yV v) = ∑ v ∈ U, yV v :=
        sum_subset hS_sub_U fun v hvU hvS => by
          simp only [yV, hvU, ↓reduceDIte]
          exact hy_zero_out ⟨v, hvU⟩ hvS
      rw [h1, ← U.sum_coe_sort yV]
      have h2 : ∀ b : U, yV b.val = y b := fun b => by simp only [yV, b.property, ↓reduceDIte]
      simp_rw [h2]; exact hy_sum
    have houtS : (∑ v ∈ outN D u0 ∩ S, yV v) = ∑ b : U, if D a0.val b.val then y b else 0 := by
      have h1 : (∑ v ∈ outN D u0 ∩ S, yV v) = ∑ v ∈ S, if D u0 v then yV v else 0 := by
        rw [← sum_filter]; congr 1; ext v; simp [mem_inter, mem_outN, and_comm]
      have h2 : (∑ v ∈ S, if D u0 v then yV v else 0) = ∑ v ∈ U, if D u0 v then yV v else 0 :=
        sum_subset hS_sub_U fun v hvU hvS => by
          split_ifs
          · simp only [yV, hvU, ↓reduceDIte]; exact hy_zero_out ⟨v, hvU⟩ hvS
          · rfl
      rw [h1, h2, ← U.sum_coe_sort (fun v => if D u0 v then yV v else 0)]
      refine sum_congr rfl fun b _ => ?_
      simp only [yV, b.property, ↓reduceDIte, a0]
    have hrow_ge : 0 ≤ LeanCH.BR.FiniteDual.row Q y a0 := by
      unfold LeanCH.BR.FiniteDual.row Q
      have hpt : ∀ b : U, (1 - (if a0 = b then (1 : ℝ) else 0) - 3 * (if D a0.val b.val then (1 : ℝ) else 0)) * y b =
          y b - (if a0 = b then y b else 0) - 3 * (if D a0.val b.val then y b else 0) := fun b => by
        split_ifs <;> ring
      simp_rw [hpt, sum_sub_distrib, ← mul_sum]
      have hdiag : (∑ b : U, if a0 = b then y b else 0) = y a0 := by
        simp only [sum_ite_eq, mem_univ, ↓reduceIte]
      rw [hdiag, hy_sum, ← houtS]
      have hyV_a0 : yV u0 = y a0 := by simp only [yV, hu0U, ↓reduceDIte, a0]
      linarith
    linarith [hy_neg a0]
  obtain ⟨qU, ⟨hqU_nn, hqU_sum⟩, hcol_nn⟩ := LeanCH.BR.FiniteDual.fair_of_no_bad Q hno_bad
  let q : V → ℝ := fun v => if h : v ∈ U then qU ⟨v, h⟩ else 0
  have hq_nn : ∀ v : V, 0 ≤ q v := fun v => by
    dsimp only [q]; split_ifs with hv; exact hqU_nn ⟨v, hv⟩; exact le_rfl
  have hq_T : ∀ t ∈ T, q t = 0 := fun t ht => by
    have hnot : t ∉ U := fun h => (mem_sdiff.mp h).2 ht
    simp only [q, hnot, ↓reduceDIte]
  have hq_sum : ∑ v : V, q v = 1 := by
    have h1 : ∑ v : V, q v = ∑ v ∈ U, q v :=
      (sum_subset (subset_univ U) fun v _ hv => by simp only [q, hv, ↓reduceDIte]).symm
    rw [h1, ← U.sum_coe_sort q]
    have h2 : ∀ a : U, q a.val = qU a := fun a => by simp only [q, a.property, ↓reduceDIte]
    simp_rw [h2]; exact hqU_sum
  have hq_le : ∀ u : V, u ∉ T → q u + 3 * (∑ v ∈ inN D u, q v) ≤ 1 := fun u huT => by
    have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u, huT⟩
    let b0 : U := ⟨u, huU⟩
    have hcb := hcol_nn b0
    unfold LeanCH.BR.FiniteDual.col Q at hcb
    have hpt : ∀ a : U, qU a * (1 - (if a = b0 then (1 : ℝ) else 0) - 3 * (if D a.val b0.val then (1 : ℝ) else 0)) =
        qU a - (if a = b0 then qU a else 0) - 3 * (if D a.val u then qU a else 0) := fun a => by
      dsimp only [b0]; split_ifs <;> ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum] at hcb
    have hdiag : (∑ a : U, if a = b0 then qU a else 0) = q u := by
      simp only [sum_ite_eq', mem_univ, ↓reduceIte, q, huU, ↓reduceDIte, b0]
    have hin_eq : (∑ a : U, if D a.val u then qU a else 0) = ∑ v ∈ inN D u, q v := by
      have h1 : (∑ a : U, if D a.val u then qU a else 0) = ∑ v ∈ U, if D v u then q v else 0 := by
        rw [← U.sum_coe_sort (fun v => if D v u then q v else 0)]
        refine sum_congr rfl fun a _ => by simp only [q, a.property, ↓reduceDIte]
      rw [h1, inN, sum_filter]
      exact sum_subset (subset_univ U) fun v _ hv => by simp only [q, hv, ↓reduceDIte, ite_self]
    rw [hqU_sum, hdiag, hin_eq] at hcb
    linarith
  -- Step 2: Weighted sum over all `u : V` against `C.heq` yields `w(T) + 1 ≤ 3 ∑_{t ∈ T} w_t q(I_t)`!
  have htotal : (∑ u : V, w u * (q u + 3 * ∑ v ∈ inN D u, q v)) = (∑ x : V, w x) + 1 := by
    have hswap : (∑ u : V, w u * ∑ v ∈ inN D u, q v) = ∑ v : V, q v * ∑ u ∈ outN D v, w u := by
      have ha : ∀ u : V, w u * ∑ v ∈ inN D u, q v = ∑ v : V, if D v u then w u * q v else 0 := fun u => by
        rw [mul_sum, inN, sum_filter]
      have hb : ∀ v : V, q v * ∑ u ∈ outN D v, w u = ∑ u : V, if D v u then w u * q v else 0 := fun v => by
        rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
    have hpt1 : ∀ u : V, w u * (q u + 3 * ∑ v ∈ inN D u, q v) =
        q u * w u + 3 * (w u * ∑ v ∈ inN D u, q v) := fun _ => by ring
    have h1 : (∑ u : V, w u * (q u + 3 * ∑ v ∈ inN D u, q v)) =
        (∑ u : V, q u * w u) + 3 * (∑ u : V, w u * ∑ v ∈ inN D u, q v) := by
      rw [sum_congr rfl fun u _ => hpt1 u, sum_add_distrib, ← mul_sum]
    rw [h1, hswap, mul_sum, ← sum_add_distrib]
    have hpt2 : ∀ v : V, q v * w v + 3 * (q v * ∑ u ∈ outN D v, w u) =
        q v * ((∑ x : V, w x) + 1) := fun v => by
      have heq := C.heq v; linear_combination q v * heq
    rw [sum_congr rfl fun v _ => hpt2 v, ← sum_mul, hq_sum, one_mul]
  have hsplit : (∑ u : V, w u * (q u + 3 * ∑ v ∈ inN D u, q v)) =
      (∑ t ∈ T, w t * (q t + 3 * ∑ v ∈ inN D t, q v)) +
      ∑ u ∈ U, w u * (q u + 3 * ∑ v ∈ inN D u, q v) := by
    rw [add_comm, sum_sdiff (subset_univ T)]
  have hU_le : (∑ u ∈ U, w u * (q u + 3 * ∑ v ∈ inN D u, q v)) ≤ ∑ u ∈ U, w u :=
    sum_le_sum fun u hu => by
      have hle := hq_le u (mem_sdiff.mp hu).2
      nlinarith [C.hw_pos u]
  have hT_eq : (∑ t ∈ T, w t * (q t + 3 * ∑ v ∈ inN D t, q v)) =
      3 * ∑ t ∈ T, w t * ∑ v ∈ inN D t, q v := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => by rw [hq_T t ht, zero_add]; ring
  have hW_split : (∑ x : V, w x) = (∑ t ∈ T, w t) + ∑ u ∈ U, w u := by
    rw [add_comm, sum_sdiff (subset_univ T)]
  refine ⟨q, hq_nn, hq_T, hq_sum, hq_le, ?_⟩
  linarith

/-- **Single-Vertex `C.hsub` Deletion Dual (`shiftCore_single_deletion_dual`):**
For EVERY vertex `x : V` of ANY `ShiftCore D w` (with `2 ≤ |V|`), there exists `q ∈ Δ(V \ {x})`
with `q x = 0`, `∀ u ≠ x, q u + 3 * q(inN D u) ≤ 1`, and `w x + 1 ≤ 3 * w x * q(inN D x)`. -/
theorem shiftCore_single_deletion_dual [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (x : V) :
    ∃ q : V → ℝ,
      (∀ v : V, 0 ≤ q v) ∧
      q x = 0 ∧
      (∑ v : V, q v = 1) ∧
      (∀ u : V, u ≠ x → q u + 3 * (∑ v ∈ inN D u, q v) ≤ 1) ∧
      w x + 1 ≤ 3 * w x * ∑ v ∈ inN D x, q v := by
  have hssub : ({x} : Finset V) ⊂ univ := by
    refine ⟨subset_univ _, fun huniv => ?_⟩
    have hf2 : IsQFree D 2 := fun k hk hle => C.hf k hk (by omega)
    have hirr : ¬ D x x := isQFree_irrefl (by omega) hf2 x
    have hout_emp : outN D x = ∅ := by
      ext u; simp only [mem_outN, notMem_empty, iff_false]
      have hux : u = x := mem_singleton.mp (huniv (mem_univ u))
      rw [hux]; exact hirr
    have heq := C.heq x
    rw [hout_emp, sum_empty, mul_zero, add_zero] at heq
    have hle : w x ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ x)
    linarith
  obtain ⟨q, hnn, hT, hsum, hle, hbound⟩ :=
    shiftCore_deletion_dual C (singleton_nonempty x) hssub
  refine ⟨q, hnn, hT x (mem_singleton_self x), hsum, fun u hne => hle u (by simp [hne]), ?_⟩
  simpa [sum_singleton, mul_assoc] using hbound

/-- **Dominating-In-Neighbor Weight Floor (`shiftCore_weight_ge_three_halves_of_inSink`):**
If vertex `x : V` of ANY `ShiftCore D w` has a vertex `v* ∈ inN D x` that dominates all other
vertices of `inN D x` (e.g., whenever `inN D x` is a tournament!) and `v*` has an out-neighbor
`z ≠ x`, then `3 / 2 ≤ w x` (a `3×` lift over the universal `1 / 2 ≤ w x` bound)! -/
theorem shiftCore_weight_ge_three_halves_of_inSink [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {x vStar z : V}
    (hvStar : vStar ∈ inN D x)
    (hdom : ∀ u ∈ inN D x, u ≠ vStar → D u vStar)
    (hz_ne : z ≠ x) (hvStar_z : D vStar z) :
    (3 : ℝ) / 2 ≤ w x := by
  have hf2 : IsQFree D 2 := fun k hk hle => C.hf k hk (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hvStar_x : D vStar x := mem_inN.mp hvStar
  have hvStar_ne_x : vStar ≠ x := fun h => hirr x (h ▸ hvStar_x)
  obtain ⟨q, hq_nn, _, _, hq_le, hbound⟩ := shiftCore_single_deletion_dual C x
  -- From `z ≠ x` and `vStar → z`: `3 * q vStar ≤ q z + 3 * q(inN D z) ≤ 1`, hence `q vStar ≤ 1/3`!
  have hqv_le : 3 * q vStar ≤ 1 := by
    have h1 : q vStar ≤ ∑ v ∈ inN D z, q v :=
      single_le_sum (fun v _ => hq_nn v) (mem_inN.mpr hvStar_z)
    linarith [hq_le z hz_ne, hq_nn z]
  -- From `vStar ≠ x` and `inN D x \ {vStar} ⊆ inN D vStar`:
  have hsub : (inN D x).erase vStar ⊆ inN D vStar := fun u hu => by
    obtain ⟨hne, huIx⟩ := mem_erase.mp hu
    exact mem_inN.mpr (hdom u huIx hne)
  have hrest_le : q vStar + 3 * (∑ u ∈ (inN D x).erase vStar, q u) ≤ 1 := by
    have h1 : (∑ u ∈ (inN D x).erase vStar, q u) ≤ ∑ u ∈ inN D vStar, q u :=
      sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hq_nn u
    linarith [hq_le vStar hvStar_ne_x]
  have hsplit : (∑ u ∈ inN D x, q u) = q vStar + ∑ u ∈ (inN D x).erase vStar, q u :=
    (add_sum_erase (inN D x) q hvStar).symm
  have hqIx_le : ∑ u ∈ inN D x, q u ≤ (5 : ℝ) / 9 := by linarith
  have hwx : 0 < w x := C.hw_pos x
  nlinarith

/-! ## Section 2: Self-Contained Nonnegative Shift Inverse `P = (I + 3A - J)⁻¹ ≥ 0` -/

/-- The shifted slack matrix `H = I + 3A - J` of a digraph `D`. -/
def shiftMat3 (D : V → V → Prop) [DecidableRel D] : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) + 3 * (if D i j then (1 : ℝ) else 0) - 1

/-- The shift inverse `P = (I + 3A - J)⁻¹`. -/
def shiftInv3 (D : V → V → Prop) [DecidableRel D] : Matrix V V ℝ :=
  (shiftMat3 D)⁻¹

lemma shiftMat3_mulVec (D : V → V → Prop) [DecidableRel D] (z : V → ℝ) (i : V) :
    (shiftMat3 D *ᵥ z) i = z i + 3 * (∑ j ∈ outN D i, z j) - ∑ j : V, z j := by
  change (∑ j : V, ((if i = j then (1 : ℝ) else 0) + 3 * (if D i j then (1 : ℝ) else 0) - 1) * z j) = _
  have hpt : ∀ j : V, ((if i = j then (1 : ℝ) else 0) + 3 * (if D i j then (1 : ℝ) else 0) - 1) * z j =
      (if i = j then z j else 0) + 3 * (if D i j then z j else 0) - z j := fun j => by
    split_ifs <;> ring
  simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, outN, sum_filter]

lemma shiftMat3_transpose_mulVec (D : V → V → Prop) [DecidableRel D] (z : V → ℝ) (j : V) :
    ((shiftMat3 D)ᵀ *ᵥ z) j = z j + 3 * (∑ i ∈ inN D j, z i) - ∑ i : V, z i := by
  change (∑ i : V, ((if i = j then (1 : ℝ) else 0) + 3 * (if D i j then (1 : ℝ) else 0) - 1) * z i) = _
  have hpt : ∀ i : V, ((if i = j then (1 : ℝ) else 0) + 3 * (if D i j then (1 : ℝ) else 0) - 1) * z i =
      (if i = j then z i else 0) + 3 * (if D i j then z i else 0) - z i := fun i => by
    split_ifs <;> ring
  simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, inN, sum_filter]

/-- **Inverse-Positivity of `I + 3A - J` on EVERY `ShiftCore D w`:**
Any signed vector `z : V → ℝ` with `∀ i, 0 ≤ ((I + 3A - J) *ᵥ z) i` satisfies `∀ i, 0 ≤ z i`! -/
theorem shiftCore_signed_nonneg [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (z : V → ℝ)
    (hz : ∀ i : V, 0 ≤ (shiftMat3 D *ᵥ z) i) : ∀ i : V, 0 ≤ z i := by
  intro i
  by_contra hlt; push Not at hlt
  obtain ⟨j, _, hmax⟩ := exists_max_image univ (fun k : V => -(z k) / w k) univ_nonempty
  let t : ℝ := -(z j) / w j
  have ht_pos : 0 < t := (div_pos (neg_pos.mpr hlt) (C.hw_pos i)).trans_le (hmax i (mem_univ i))
  let v : V → ℝ := fun k => z k + t * w k
  have hv_nn : ∀ k : V, 0 ≤ v k := fun k => by
    have hk := (div_le_iff₀ (C.hw_pos k)).mp (hmax k (mem_univ k))
    dsimp only [v]; linarith
  have hv_j0 : v j = 0 := by
    dsimp only [v, t]; rw [div_mul_cancel₀ _ (C.hw_pos j).ne']; ring
  have hv_strict : ∀ k : V, 0 < (shiftMat3 D *ᵥ v) k := fun k => by
    have hlin : (shiftMat3 D *ᵥ v) k = (shiftMat3 D *ᵥ z) k + t * (shiftMat3 D *ᵥ w) k := by
      have hv_eq : v = z + t • w := rfl
      rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hw_one : (shiftMat3 D *ᵥ w) k = 1 := by
      rw [shiftMat3_mulVec]; linarith [C.heq k]
    rw [hlin, hw_one]; linarith [hz k]
  let S : Finset V := univ.filter fun k : V => 0 < v k
  have hSne : S.Nonempty := by
    by_contra hemp
    have hv0 : ∀ k : V, v k = 0 := fun k => by
      have hle : v k ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hemp ⟨k, mem_filter.mpr ⟨mem_univ k, hpos⟩⟩
      exact le_antisymm hle (hv_nn k)
    have h1 := hv_strict j
    rw [shiftMat3_mulVec] at h1
    simp [hv0] at h1
  have hSssub : S ⊂ univ := by
    refine ⟨subset_univ S, fun huniv => ?_⟩
    have := (mem_filter.mp (huniv (mem_univ j))).2
    linarith
  obtain ⟨k, hkS, hk_le⟩ := C.hsub S hSne hSssub v (fun u hu => (mem_filter.mp hu).2)
  have hv_out0 : ∀ u : V, u ∉ S → v u = 0 := fun u hu => by
    have hle : v u ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hu (mem_filter.mpr ⟨mem_univ u, hpos⟩)
    exact le_antisymm hle (hv_nn u)
  have hsumS : ∑ u ∈ S, v u = ∑ u : V, v u :=
    sum_subset (subset_univ S) fun u _ hu => hv_out0 u hu
  have houtS : (∑ u ∈ outN D k ∩ S, v u) = ∑ u ∈ outN D k, v u :=
    sum_subset inter_subset_left fun u _ hu => hv_out0 u fun huS => hu (mem_inter.mpr ⟨by assumption, huS⟩)
  have hpos_k := hv_strict k
  rw [shiftMat3_mulVec] at hpos_k
  linarith

/-- `shiftMat3 D` is invertible on EVERY `ShiftCore D w`! -/
theorem shiftCore_shiftMat3_isUnit [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) : IsUnit (shiftMat3 D) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy => funext fun i => ?_
  have h1 := shiftCore_signed_nonneg C (x - y) (fun k => by simp [Matrix.mulVec_sub, hxy]) i
  have h2 := shiftCore_signed_nonneg C (y - x) (fun k => by simp [Matrix.mulVec_sub, hxy]) i
  change 0 ≤ x i - y i at h1; change 0 ≤ y i - x i at h2
  linarith

theorem shiftCore_mul_shiftInv3 [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) : shiftMat3 D * shiftInv3 D = 1 :=
  Matrix.mul_nonsing_inv _ ((shiftMat3 D).isUnit_iff_isUnit_det.mp (shiftCore_shiftMat3_isUnit C))

theorem shiftCore_shiftInv3_mul [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) : shiftInv3 D * shiftMat3 D = 1 :=
  Matrix.nonsing_inv_mul _ ((shiftMat3 D).isUnit_iff_isUnit_det.mp (shiftCore_shiftMat3_isUnit C))

/-- Exact column equation of `P = (I + 3A - J)⁻¹`: `P i j + 3 * ∑_{k ∈ outN i} P k j - ∑_k P k j = δ_{ij}`. -/
theorem shiftCore_shiftInv3_col [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i j : V) :
    shiftInv3 D i j + 3 * (∑ k ∈ outN D i, shiftInv3 D k j) - ∑ k : V, shiftInv3 D k j =
      if i = j then 1 else 0 := by
  rw [← shiftMat3_mulVec D (fun k => shiftInv3 D k j) i]
  change (shiftMat3 D * shiftInv3 D) i j = _
  rw [shiftCore_mul_shiftInv3 C, Matrix.one_apply]

/-- Exact row equation of `P = (I + 3A - J)⁻¹`: `P i j + 3 * ∑_{k ∈ inN j} P i k - ∑_k P i k = δ_{ij}`. -/
theorem shiftCore_shiftInv3_row [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i j : V) :
    shiftInv3 D i j + 3 * (∑ k ∈ inN D j, shiftInv3 D i k) - ∑ k : V, shiftInv3 D i k =
      if i = j then 1 else 0 := by
  have hmul : (shiftMat3 D)ᵀ * (shiftInv3 D)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, shiftCore_shiftInv3_mul C, Matrix.transpose_one]
  rw [← shiftMat3_transpose_mulVec D (fun k => shiftInv3 D i k) j]
  change ((shiftMat3 D)ᵀ * (shiftInv3 D)ᵀ) j i = _
  rw [hmul, Matrix.one_apply]
  simp only [eq_comm]

/-- **Entrywise Nonnegativity of `P = (I + 3A - J)⁻¹` on EVERY `ShiftCore D w`!** -/
theorem shiftCore_shiftInv3_nonneg [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i j : V) : 0 ≤ shiftInv3 D i j := by
  refine shiftCore_signed_nonneg C (fun k => shiftInv3 D k j) (fun k => ?_) i
  rw [shiftMat3_mulVec, shiftCore_shiftInv3_col C k j]
  split_ifs <;> norm_num

/-- **Row sums of `P = (I + 3A - J)⁻¹` equal `w` identically!** -/
theorem shiftCore_shiftInv3_row_sum [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (i : V) : (∑ j : V, shiftInv3 D i j) = w i := by
  have h1 : shiftMat3 D *ᵥ w = fun _ => 1 := funext fun k => by
    rw [shiftMat3_mulVec]; linarith [C.heq k]
  have h2 : shiftInv3 D *ᵥ (fun _ => 1) = w := by
    rw [← h1, Matrix.mulVec_mulVec, shiftCore_shiftInv3_mul C, Matrix.one_mulVec]
  have hi := congrFun h2 i
  simpa only [Matrix.mulVec, dotProduct, mul_one] using hi

/-- **Exact Reverse Weights `w' j := ∑ i, P i j` on EVERY `ShiftCore D w`:**
1. `0 < w' j` for every `j`,
2. `∑ v, w' v = ∑ v, w v` (exact total-weight equality `W' = W`),
3. `w' j + 3 * ∑ i ∈ inN D j, w' i = (∑ x, w' x) + 1` (exact reverse equalizer),
4. `3 * P x x ≤ w x` and `3 * P x x ≤ w' x` (universal diagonal cap). -/
theorem shiftCore_reverse_weights_core [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) :
    let w' : V → ℝ := fun j => ∑ i : V, shiftInv3 D i j
    (∀ j : V, 0 < w' j) ∧
    (∑ j : V, w' j) = (∑ i : V, w i) ∧
    (∀ j : V, w' j + 3 * (∑ i ∈ inN D j, w' i) = (∑ x : V, w' x) + 1) ∧
    (∀ x : V, 3 * shiftInv3 D x x ≤ w x) ∧
    (∀ x : V, 3 * shiftInv3 D x x ≤ w' x) := by
  intro w'
  have hW_eq : (∑ j : V, w' j) = ∑ i : V, w i := by
    dsimp only [w']; rw [sum_comm]
    refine sum_congr rfl fun i _ => shiftCore_shiftInv3_row_sum C i
  have hw'_pos : ∀ j : V, 0 < w' j := fun j => by
    have hnn : 0 ≤ w' j := sum_nonneg fun i _ => shiftCore_shiftInv3_nonneg C i j
    by_contra hle; push Not at hle
    have h0 : w' j = 0 := le_antisymm hle hnn
    have hall0 : ∀ i : V, shiftInv3 D i j = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun k _ => shiftCore_shiftInv3_nonneg C k j).mp h0 i (mem_univ i)
    have hc := shiftCore_shiftInv3_col C j j
    simp [hall0] at hc
  have hw'_eq : ∀ j : V, w' j + 3 * (∑ i ∈ inN D j, w' i) = (∑ x : V, w' x) + 1 := fun j => by
    have hsum := sum_congr (s₁ := univ) rfl fun i _ => shiftCore_shiftInv3_row C i j
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte] at hsum
    have hswap_in : (∑ i : V, ∑ k ∈ inN D j, shiftInv3 D i k) = ∑ k ∈ inN D j, ∑ i : V, shiftInv3 D i k :=
      sum_comm
    have h1 : (∑ i : V, ∑ k : V, shiftInv3 D i k) = ∑ x : V, w' x := by rw [sum_comm]
    rw [hswap_in, h1] at hsum
    change w' j + 3 * (∑ i ∈ inN D j, w' i) - (∑ x : V, w' x) = 1 at hsum
    linarith
  have hf2 : IsQFree D 2 := fun k hk hle => C.hf k hk (by omega)
  have hirr : ∀ v, ¬ D v v := isQFree_irrefl (by omega) hf2
  have hdiag_w : ∀ x : V, 3 * shiftInv3 D x x ≤ w x := fun x => by
    have hOx_ne : (outN D x).Nonempty := by
      by_contra hemp
      have heq := C.heq x
      rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty, mul_zero, add_zero] at heq
      have hle : w x ≤ ∑ v : V, w v := single_le_sum (fun v _ => (C.hw_pos v).le) (mem_univ x)
      linarith
    obtain ⟨z, hz⟩ := hOx_ne
    have hxz : D x z := mem_outN.mp hz
    have hne : x ≠ z := fun h => hirr x (h ▸ hxz)
    have hr := shiftCore_shiftInv3_row C x z
    simp only [hne, ↓reduceIte, shiftCore_shiftInv3_row_sum C x] at hr
    have hle1 : shiftInv3 D x x ≤ ∑ k ∈ inN D z, shiftInv3 D x k :=
      single_le_sum (fun k _ => shiftCore_shiftInv3_nonneg C x k) (mem_inN.mpr hxz)
    linarith [shiftCore_shiftInv3_nonneg C x z]
  have hdiag_w' : ∀ x : V, 3 * shiftInv3 D x x ≤ w' x := fun x => by
    have hIx_ne : (inN D x).Nonempty := by
      by_contra hemp
      have heq := hw'_eq x
      rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty, mul_zero, add_zero] at heq
      have hle : w' x ≤ ∑ v : V, w' v := single_le_sum (fun v _ => (hw'_pos v).le) (mem_univ x)
      linarith
    obtain ⟨u, hu⟩ := hIx_ne
    have hux : D u x := mem_inN.mp hu
    have hne : u ≠ x := fun h => hirr x (h ▸ hux)
    have hc := shiftCore_shiftInv3_col C u x
    simp only [hne, ↓reduceIte] at hc
    have hle1 : shiftInv3 D x x ≤ ∑ k ∈ outN D u, shiftInv3 D k x :=
      single_le_sum (fun k _ => shiftCore_shiftInv3_nonneg C k x) (mem_outN.mpr hux)
    change shiftInv3 D u x + 3 * (∑ k ∈ outN D u, shiftInv3 D k x) - w' x = 0 at hc
    linarith [shiftCore_shiftInv3_nonneg C u x]
  exact ⟨hw'_pos, hW_eq, hw'_eq, hdiag_w, hdiag_w'⟩

/-- **Column Quadratic-Form Congruence (`shiftCore_column_quadratic_form`):**
For EVERY column `j` of `P = (I + 3A - J)⁻¹` on ANY `ShiftCore D w`,
`∑_{u→v} P u j * P v j - ∑_{u~v} P u j * P v j = P j j ≥ 0`! -/
theorem shiftCore_column_quadratic_form [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (j : V) :
    (∑ u : V, shiftInv3 D u j * ∑ v ∈ outN D u, shiftInv3 D v j) -
      (∑ u : V, shiftInv3 D u j * ∑ v ∈ gapN D u, shiftInv3 D v j) = shiftInv3 D j j := by
  have hf2 : IsQFree D 2 := fun k hk hle => C.hf k hk (by omega)
  let c : V → ℝ := fun u => shiftInv3 D u j
  have hcol : ∀ u : V, c u + 3 * (∑ v ∈ outN D u, c v) - ∑ v : V, c v = if u = j then 1 else 0 :=
    fun u => shiftCore_shiftInv3_col C u j
  have h4 : ∀ u : V, c u + (∑ v ∈ outN D u, c v) + (∑ v ∈ inN D u, c v) + (∑ v ∈ gapN D u, c v) =
      ∑ v : V, c v := fun u => four_way_sum hf2 c u
  have hpt : ∀ u : V, c u * (2 * (∑ v ∈ outN D u, c v) - (∑ v ∈ inN D u, c v) - (∑ v ∈ gapN D u, c v)) =
      if u = j then c j else 0 := fun u => by
    have hdiff : 2 * (∑ v ∈ outN D u, c v) - (∑ v ∈ inN D u, c v) - (∑ v ∈ gapN D u, c v) =
        if u = j then 1 else 0 := by linarith [hcol u, h4 u]
    rw [hdiff]; split_ifs with huj
    · subst huj; ring
    · ring
  have hsum := sum_congr (s₁ := univ) rfl fun u _ => hpt u
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at hsum
  have hIO : (∑ u : V, c u * ∑ v ∈ inN D u, c v) = ∑ u : V, c u * ∑ v ∈ outN D u, c v := by
    have ha : ∀ u : V, c u * ∑ v ∈ inN D u, c v = ∑ v : V, if D v u then c u * c v else 0 := fun u => by
      rw [mul_sum, inN, sum_filter]
    have hb : ∀ u : V, c u * ∑ v ∈ outN D u, c v = ∑ v : V, if D u v then c u * c v else 0 := fun u => by
      rw [mul_sum, outN, sum_filter]
    simp_rw [ha, hb]; rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> ring
  have hexp : ∀ u : V, c u * (2 * (∑ v ∈ outN D u, c v) - (∑ v ∈ inN D u, c v) - (∑ v ∈ gapN D u, c v)) =
      2 * (c u * ∑ v ∈ outN D u, c v) - (c u * ∑ v ∈ inN D u, c v) - (c u * ∑ v ∈ gapN D u, c v) :=
    fun _ => by ring
  simp_rw [hexp, sum_sub_distrib, ← mul_sum, hIO] at hsum
  change (∑ u : V, c u * ∑ v ∈ outN D u, c v) - (∑ u : V, c u * ∑ v ∈ gapN D u, c v) = c j
  linarith

/-! ## Section 3: Farkas--Seymour Column Identity & Unconditional Dual Asymmetry Floor `‖w - w'‖₁ ≥ 2` -/

/-- **Exact Farkas--Seymour Column Identity on `P = (I + 3A - J)⁻¹`:**
For EVERY probability distribution `p : V → ℝ` and EVERY column `j : V` on ANY `ShiftCore D w`,
`∑_k (p(I_k) - p(O_k)) * P k j = p j + ∑_k (p(Z_k) - p(I_k)) * P k j`!
In particular, for any Farkas--Seymour distribution (`p(I_k) ≤ p(Z_k)`), `p j ≤ ∑_k (p(I_k) - p(O_k)) * P k j`. -/
theorem shiftCore_farkas_column_identity [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) (p : V → ℝ) (j : V) :
    (∑ k : V, ((∑ u ∈ inN D k, p u) - ∑ u ∈ outN D k, p u) * shiftInv3 D k j) =
      p j + ∑ k : V, ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u) * shiftInv3 D k j := by
  have hf2 : IsQFree D 2 := fun k hk hle => C.hf k hk (by omega)
  let c : V → ℝ := fun k => shiftInv3 D k j
  have hO_swap : (∑ k : V, (∑ u ∈ inN D k, p u) * c k) = ∑ u : V, p u * ∑ k ∈ outN D u, c k := by
    have ha : ∀ k : V, (∑ u ∈ inN D k, p u) * c k = ∑ u : V, if D u k then p u * c k else 0 := fun k => by
      rw [sum_mul, inN, sum_filter]
    have hb : ∀ u : V, p u * ∑ k ∈ outN D u, c k = ∑ k : V, if D u k then p u * c k else 0 := fun u => by
      rw [mul_sum, outN, sum_filter]
    simp_rw [ha, hb]; rw [sum_comm]
  have hI_swap : (∑ k : V, (∑ u ∈ outN D k, p u) * c k) = ∑ u : V, p u * ∑ k ∈ inN D u, c k := by
    have ha : ∀ k : V, (∑ u ∈ outN D k, p u) * c k = ∑ u : V, if D k u then p u * c k else 0 := fun k => by
      rw [sum_mul, outN, sum_filter]
    have hb : ∀ u : V, p u * ∑ k ∈ inN D u, c k = ∑ k : V, if D k u then p u * c k else 0 := fun u => by
      rw [mul_sum, inN, sum_filter]
    simp_rw [ha, hb]; rw [sum_comm]
  have hZ_swap : (∑ k : V, (∑ u ∈ gapN D k, p u) * c k) = ∑ u : V, p u * ∑ k ∈ gapN D u, c k := by
    have ha : ∀ k : V, (∑ u ∈ gapN D k, p u) * c k = ∑ u : V, if u ∈ gapN D k then p u * c k else 0 := fun k => by
      rw [sum_mul, ← sum_filter]; congr 1; ext u; simp
    have hb : ∀ u : V, p u * ∑ k ∈ gapN D u, c k = ∑ k : V, if k ∈ gapN D u then p u * c k else 0 := fun u => by
      rw [mul_sum, ← sum_filter]; congr 1; ext k; simp
    simp_rw [ha, hb]; rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun k _ => ?_
    have hsym : (u ∈ gapN D k) ↔ (k ∈ gapN D u) := by
      simp only [mem_gapN]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    simp only [hsym]
  have hLHS : (∑ k : V, ((∑ u ∈ inN D k, p u) - ∑ u ∈ outN D k, p u) * c k) =
      ∑ u : V, p u * ((∑ k ∈ outN D u, c k) - ∑ k ∈ inN D u, c k) := by
    simp_rw [sub_mul, sum_sub_distrib, hO_swap, hI_swap, ← sum_sub_distrib, ← mul_sub]
  have hRHS : (∑ k : V, ((∑ u ∈ gapN D k, p u) - ∑ u ∈ inN D k, p u) * c k) =
      ∑ u : V, p u * ((∑ k ∈ gapN D u, c k) - ∑ k ∈ outN D u, c k) := by
    simp_rw [sub_mul, sum_sub_distrib, hZ_swap, hO_swap, ← sum_sub_distrib, ← mul_sub]
  rw [hLHS, hRHS]
  have hpt : ∀ u : V, p u * ((∑ k ∈ outN D u, c k) - ∑ k ∈ inN D u, c k) -
      p u * ((∑ k ∈ gapN D u, c k) - ∑ k ∈ outN D u, c k) = if u = j then p j else 0 := fun u => by
    have hc := shiftCore_shiftInv3_col C u j
    have h4 := four_way_sum hf2 c u
    have hdiff : ((∑ k ∈ outN D u, c k) - ∑ k ∈ inN D u, c k) -
        ((∑ k ∈ gapN D u, c k) - ∑ k ∈ outN D u, c k) = if u = j then 1 else 0 := by linarith
    calc p u * ((∑ k ∈ outN D u, c k) - ∑ k ∈ inN D u, c k) -
          p u * ((∑ k ∈ gapN D u, c k) - ∑ k ∈ outN D u, c k)
        = p u * (((∑ k ∈ outN D u, c k) - ∑ k ∈ inN D u, c k) -
            ((∑ k ∈ gapN D u, c k) - ∑ k ∈ outN D u, c k)) := by ring
      _ = p u * (if u = j then 1 else 0) := by rw [hdiff]
      _ = if u = j then p j else 0 := by
          split_ifs with huj
          · subst huj; ring
          · ring
  have hsub_sum : (∑ u : V, p u * ((∑ k ∈ outN D u, c k) - ∑ k ∈ inN D u, c k)) -
      (∑ u : V, p u * ((∑ k ∈ gapN D u, c k) - ∑ k ∈ outN D u, c k)) = p j := by
    rw [← sum_sub_distrib, sum_congr rfl fun u _ => hpt u]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  linarith

/-- **Opposite-Sign Farkas--Seymour Asymmetry & Unconditional L1 Floor (`shiftCore_dual_L1_ge_two`):**
On EVERY `ShiftCore D w` with reverse weights `w' j := ∑ i, shiftInv3 D i j`:
1. For EVERY Farkas--Seymour distribution `p` of `D`,
   `1 ≤ ∑ u, p u * (w(O_u) - w(I_u))` AND `1/2 ≤ ∑ u, p u * (w'(I_u) - w'(O_u))`,
2. **Unconditional Forward/Reverse L1 Asymmetry Floor:** `2 ≤ ∑ v, |w v - w' v|`! -/
theorem shiftCore_dual_L1_ge_two [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) :
    let w' : V → ℝ := fun j => ∑ i : V, shiftInv3 D i j
    (2 : ℝ) ≤ ∑ v : V, |w v - w' v| := by
  intro w'
  have hf2 : IsQFree D 2 := fun k hk hle => C.hf k hk (by omega)
  obtain ⟨hw'_pos, hW_eq, hw'_eq, _, _⟩ := shiftCore_reverse_weights_core C
  obtain ⟨p, hp_nn, hp_sum, hp_fs⟩ := exists_farkas_seymour_dist C.hf
  -- Helper swap identity for any weight vector `f : V → ℝ`:
  have hswap_ZO : ∀ f : V → ℝ,
      (∑ u : V, p u * ((∑ k ∈ gapN D u, f k) - ∑ k ∈ outN D u, f k)) =
      ∑ v : V, f v * ((∑ u ∈ gapN D v, p u) - ∑ u ∈ inN D v, p u) := fun f => by
    have hZ : (∑ u : V, p u * ∑ k ∈ gapN D u, f k) = ∑ v : V, f v * ∑ u ∈ gapN D v, p u := by
      have ha : ∀ u : V, p u * ∑ k ∈ gapN D u, f k = ∑ v : V, if v ∈ gapN D u then p u * f v else 0 := fun u => by
        rw [mul_sum, ← sum_filter]; congr 1; ext v; simp
      have hb : ∀ v : V, f v * ∑ u ∈ gapN D v, p u = ∑ u : V, if u ∈ gapN D v then p u * f v else 0 := fun v => by
        rw [mul_sum, ← sum_filter]; have heq : univ.filter (· ∈ gapN D v) = gapN D v := by ext u; simp
        rw [heq]; refine sum_congr rfl fun u _ => by ring
      simp_rw [ha, hb]; rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      have hsym : (v ∈ gapN D u) ↔ (u ∈ gapN D v) := by
        simp only [mem_gapN]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      simp only [hsym]
    have hO : (∑ u : V, p u * ∑ k ∈ outN D u, f k) = ∑ v : V, f v * ∑ u ∈ inN D v, p u := by
      have ha : ∀ u : V, p u * ∑ k ∈ outN D u, f k = ∑ v : V, if D u v then p u * f v else 0 := fun u => by
        rw [mul_sum, outN, sum_filter]
      have hb : ∀ v : V, f v * ∑ u ∈ inN D v, p u = ∑ u : V, if D u v then p u * f v else 0 := fun v => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
    simp_rw [mul_sub, sum_sub_distrib, hZ, hO]
  -- 1. Forward drift: `1 ≤ ∑_u p u * (w(O_u) - w(I_u))`!
  have hfwd : (1 : ℝ) ≤ ∑ u : V, p u * ((∑ k ∈ outN D u, w k) - ∑ k ∈ inN D u, w k) := by
    have hnn : 0 ≤ ∑ u : V, p u * ((∑ k ∈ gapN D u, w k) - ∑ k ∈ outN D u, w k) := by
      rw [hswap_ZO w]
      exact sum_nonneg fun v _ => mul_nonneg (C.hw_pos v).le (sub_nonneg.mpr (hp_fs v))
    have hpt : ∀ u : V, p u * ((∑ k ∈ gapN D u, w k) - ∑ k ∈ outN D u, w k) =
        p u * ((∑ k ∈ outN D u, w k) - ∑ k ∈ inN D u, w k) - p u := fun u => by
      have h4 := four_way_sum hf2 w u; have heq := C.heq u
      have hdiff : (∑ k ∈ gapN D u, w k) - ∑ k ∈ outN D u, w k =
          ((∑ k ∈ outN D u, w k) - ∑ k ∈ inN D u, w k) - 1 := by linarith
      rw [hdiff]; ring
    simp_rw [hpt, sum_sub_distrib, hp_sum] at hnn; linarith
  -- 2. Reverse drift: `1/2 ≤ ∑_u p u * (w'(I_u) - w'(O_u))`!
  have hrev : (1 : ℝ) / 2 ≤ ∑ u : V, p u * ((∑ k ∈ inN D u, w' k) - ∑ k ∈ outN D u, w' k) := by
    have hnn : 0 ≤ ∑ u : V, p u * ((∑ k ∈ gapN D u, w' k) - ∑ k ∈ outN D u, w' k) := by
      rw [hswap_ZO w']
      exact sum_nonneg fun v _ => mul_nonneg (hw'_pos v).le (sub_nonneg.mpr (hp_fs v))
    have hpt : ∀ u : V, p u * ((∑ k ∈ gapN D u, w' k) - ∑ k ∈ outN D u, w' k) =
        2 * (p u * ((∑ k ∈ inN D u, w' k) - ∑ k ∈ outN D u, w' k)) - p u := fun u => by
      have h4 := four_way_sum hf2 w' u; have heq := hw'_eq u
      have hdiff : (∑ k ∈ gapN D u, w' k) - ∑ k ∈ outN D u, w' k =
          2 * ((∑ k ∈ inN D u, w' k) - ∑ k ∈ outN D u, w' k) - 1 := by linarith
      rw [hdiff]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, hp_sum] at hnn; linarith
  -- 3. Combine: `3/2 ≤ ∑_v (w v - w' v) * (p(I_v) - p(O_v)) = ∑_v (w v - w' v) * (p(I_v) - p(O_v) + 1/4)`!
  let Δ : V → ℝ := fun v => w v - w' v
  have hΔ_sum0 : ∑ v : V, Δ v = 0 := by
    dsimp only [Δ]; rw [sum_sub_distrib, hW_eq, sub_self]
  have hΔ_swap : (∑ u : V, p u * ((∑ k ∈ outN D u, Δ k) - ∑ k ∈ inN D u, Δ k)) =
      ∑ v : V, Δ v * ((∑ u ∈ inN D v, p u) - ∑ u ∈ outN D v, p u) := by
    have h1 : (∑ u : V, p u * ∑ k ∈ outN D u, Δ k) = ∑ v : V, Δ v * ∑ u ∈ inN D v, p u := by
      have ha : ∀ u : V, p u * ∑ k ∈ outN D u, Δ k = ∑ v : V, if D u v then p u * Δ v else 0 := fun u => by
        rw [mul_sum, outN, sum_filter]
      have hb : ∀ v : V, Δ v * ∑ u ∈ inN D v, p u = ∑ u : V, if D u v then p u * Δ v else 0 := fun v => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
    have h2 : (∑ u : V, p u * ∑ k ∈ inN D u, Δ k) = ∑ v : V, Δ v * ∑ u ∈ outN D v, p u := by
      have ha : ∀ u : V, p u * ∑ k ∈ inN D u, Δ k = ∑ v : V, if D v u then p u * Δ v else 0 := fun u => by
        rw [mul_sum, inN, sum_filter]
      have hb : ∀ v : V, Δ v * ∑ u ∈ outN D v, p u = ∑ u : V, if D v u then p u * Δ v else 0 := fun v => by
        rw [mul_sum, outN, sum_filter]; refine sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
    simp_rw [mul_sub, sum_sub_distrib, h1, h2]
  have hΔ_ge : (3 : ℝ) / 2 ≤ ∑ v : V, Δ v * ((∑ u ∈ inN D v, p u) - ∑ u ∈ outN D v, p u) := by
    rw [← hΔ_swap]
    have hsplit : (∑ u : V, p u * ((∑ k ∈ outN D u, Δ k) - ∑ k ∈ inN D u, Δ k)) =
        (∑ u : V, p u * ((∑ k ∈ outN D u, w k) - ∑ k ∈ inN D u, w k)) +
        (∑ u : V, p u * ((∑ k ∈ inN D u, w' k) - ∑ k ∈ outN D u, w' k)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      dsimp only [Δ]; rw [sum_sub_distrib, sum_sub_distrib]; ring
    linarith
  -- Shift by constant `+ 1/4` (valid since `∑ Δ = 0`) and bound `|p(I_v) - p(O_v) + 1/4| ≤ 3/4`!
  have hshift : (∑ v : V, Δ v * ((∑ u ∈ inN D v, p u) - (∑ u ∈ outN D v, p u) + 1 / 4)) =
      ∑ v : V, Δ v * ((∑ u ∈ inN D v, p u) - ∑ u ∈ outN D v, p u) := by
    have hpt : ∀ v : V, Δ v * ((∑ u ∈ inN D v, p u) - (∑ u ∈ outN D v, p u) + 1 / 4) =
        Δ v * ((∑ u ∈ inN D v, p u) - ∑ u ∈ outN D v, p u) + (1 / 4) * Δ v := fun _ => by ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hΔ_sum0, mul_zero, add_zero]
  have hcoef_le : ∀ v : V, |(∑ u ∈ inN D v, p u) - (∑ u ∈ outN D v, p u) + 1 / 4| ≤ (3 : ℝ) / 4 := fun v => by
    have h4 := four_way_sum hf2 p v; rw [hp_sum] at h4
    have hO_nn : 0 ≤ ∑ u ∈ outN D v, p u := sum_nonneg fun u _ => hp_nn u
    have hI_nn : 0 ≤ ∑ u ∈ inN D v, p u := sum_nonneg fun u _ => hp_nn u
    have h4p : p v + (∑ u ∈ outN D v, p u) + 2 * (∑ u ∈ inN D v, p u) ≤ 1 := by linarith [hp_fs v]
    rw [abs_le]; constructor <;> linarith [hp_nn v]
  have hL1_ub : (∑ v : V, Δ v * ((∑ u ∈ inN D v, p u) - (∑ u ∈ outN D v, p u) + 1 / 4)) ≤
      (3 / 4 : ℝ) * ∑ v : V, |Δ v| := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h1 : Δ v * ((∑ u ∈ inN D v, p u) - (∑ u ∈ outN D v, p u) + 1 / 4) ≤
        |Δ v * ((∑ u ∈ inN D v, p u) - (∑ u ∈ outN D v, p u) + 1 / 4)| := le_abs_self _
    rw [abs_mul] at h1
    have h2 : |Δ v| * |(∑ u ∈ inN D v, p u) - (∑ u ∈ outN D v, p u) + 1 / 4| ≤ |Δ v| * (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (hcoef_le v) (abs_nonneg _)
    linarith
  linarith

/-- **Direct Full-`CH(3)` Closure Reduction via Forward/Reverse Weight Asymmetry:**
Proving `∑ v, |w v - w' v| < 2` on every prime, strongly connected `ShiftCore D w` (where
`w' j := ∑ i, shiftInv3 D i j`) immediately proves **full all-`r` literal `CH(3)`**! -/
theorem literal_CH3_of_dual_L1_lt_two
    (hL1 :
      ∀ (m : ℕ) (_ : 0 < m) (D : Fin m → Fin m → Prop) [DecidableRel D] (w : Fin m → ℝ),
        ShiftCore D w →
        IsStronglyConnected D →
        (∀ M : Finset (Fin m), IsModule D M → 2 ≤ M.card → M.card < m → False) →
        (∑ v : Fin m, |w v - ∑ i : Fin m, shiftInv3 D i v|) < 2) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_peak_overflow fun m hm D _ w _ _ C hsc hprime _ _ _ _ _ _ _ _ => ?_
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hge := shiftCore_dual_L1_ge_two C
  have hlt := hL1 m hm D w C hsc hprime
  linarith

/-! ## Section 4: General-Subset Farkas--Seymour Boundary Transfer -/

/-- **General-Subset Farkas--Seymour Boundary Transfer (`shiftCore_subset_farkas_transfer`):**
For EVERY nonempty subset `U ⊆ univ` on ANY `ShiftCore D w`, there exists a probability
distribution `pU` supported on `U` such that
`∑_{u ∈ U} pU u * (w(O_u) - w(Z_u)) ≤ ∑_{v ∈ univ \ U} w v * (pU(I_v) - pU(Z_v))`! -/
theorem shiftCore_subset_farkas_transfer [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} (C : ShiftCore D w) {U : Finset V} (hUne : U.Nonempty) :
    ∃ pU : V → ℝ,
      (∀ v : V, 0 ≤ pU v) ∧
      (∀ v : V, v ∉ U → pU v = 0) ∧
      (∑ u ∈ U, pU u = 1) ∧
      (∑ u ∈ U, pU u * ((∑ j ∈ outN D u, w j) - ∑ k ∈ gapN D u, w k)) ≤
        ∑ v ∈ univ \ U, w v * ((∑ u ∈ inN D v, pU u) - ∑ u ∈ gapN D v, pU u) := by
  let R : U → U → Prop := fun a b => D a.val b.val
  let _ : DecidableRel R := fun a b => inferInstanceAs (Decidable (D a.val b.val))
  let _ : Nonempty U := hUne.to_subtype
  have h3R : IsQFree R 3 := isQFree_subtype C.hf (· ∈ U)
  obtain ⟨pSub, hp_nn, hp_sum, hp_fs⟩ := exists_farkas_seymour_dist h3R
  let pU : V → ℝ := fun v => if h : v ∈ U then pSub ⟨v, h⟩ else 0
  have hpU_nn : ∀ v : V, 0 ≤ pU v := fun v => by
    dsimp only [pU]; split_ifs with hv; exact hp_nn ⟨v, hv⟩; exact le_rfl
  have hpU_out : ∀ v : V, v ∉ U → pU v = 0 := fun v hv => by simp only [pU, hv, ↓reduceDIte]
  have hpU_sumU : ∑ u ∈ U, pU u = 1 := by
    rw [← U.sum_coe_sort pU]
    have h1 : ∀ a : U, pU a.val = pSub a := fun a => by simp only [pU, a.property, ↓reduceDIte]
    simp_rw [h1]; exact hp_sum
  have hpU_inU : ∀ v ∈ U, (∑ u ∈ inN D v, pU u) ≤ ∑ u ∈ gapN D v, pU u := fun v hvU => by
    let b : U := ⟨v, hvU⟩
    have hle := hp_fs b
    have hI : (∑ a ∈ inN R b, pSub a) = ∑ u ∈ inN D v, pU u := by
      rw [inN, sum_filter, inN, sum_filter]
      have h1 : (∑ a : U, if R a b then pSub a else 0) = ∑ u ∈ U, if D u v then pU u else 0 := by
        rw [← U.sum_coe_sort (fun u => if D u v then pU u else 0)]
        refine sum_congr rfl fun a _ => by simp only [R, b, pU, a.property, ↓reduceDIte]
      rw [h1]
      exact sum_subset (subset_univ U) fun u _ hu => by simp only [pU, hu, ↓reduceDIte, ite_self]
    have hZ : (∑ a ∈ gapN R b, pSub a) = ∑ u ∈ gapN D v, pU u := by
      rw [gapN, sum_filter, gapN, sum_filter]
      have h1 : (∑ a : U, if a ≠ b ∧ ¬ R b a ∧ ¬ R a b then pSub a else 0) =
          ∑ u ∈ U, if u ≠ v ∧ ¬ D v u ∧ ¬ D u v then pU u else 0 := by
        rw [← U.sum_coe_sort (fun u => if u ≠ v ∧ ¬ D v u ∧ ¬ D u v then pU u else 0)]
        refine sum_congr rfl fun a _ => by
          simp only [R, b, pU, a.property, ↓reduceDIte, ne_eq, Subtype.ext_iff]
      rw [h1]
      exact sum_subset (subset_univ U) fun u _ hu => by simp only [pU, hu, ↓reduceDIte, ite_self]
    linarith
  have hswap : (∑ u : V, pU u * ((∑ j ∈ outN D u, w j) - ∑ k ∈ gapN D u, w k)) =
      ∑ v : V, w v * ((∑ u ∈ inN D v, pU u) - ∑ u ∈ gapN D v, pU u) := by
    have hO : (∑ u : V, pU u * ∑ j ∈ outN D u, w j) = ∑ v : V, w v * ∑ u ∈ inN D v, pU u := by
      have ha : ∀ u : V, pU u * ∑ j ∈ outN D u, w j = ∑ v : V, if D u v then pU u * w v else 0 := fun u => by
        rw [mul_sum, outN, sum_filter]
      have hb : ∀ v : V, w v * ∑ u ∈ inN D v, pU u = ∑ u : V, if D u v then pU u * w v else 0 := fun v => by
        rw [mul_sum, inN, sum_filter]; refine sum_congr rfl fun u _ => by split_ifs <;> ring
      simp_rw [ha, hb]; rw [sum_comm]
    have hZ : (∑ u : V, pU u * ∑ k ∈ gapN D u, w k) = ∑ v : V, w v * ∑ u ∈ gapN D v, pU u := by
      have ha : ∀ u : V, pU u * ∑ k ∈ gapN D u, w k = ∑ v : V, if v ∈ gapN D u then pU u * w v else 0 := fun u => by
        rw [mul_sum, ← sum_filter]; congr 1; ext v; simp
      have hb : ∀ v : V, w v * ∑ u ∈ gapN D v, pU u = ∑ u : V, if u ∈ gapN D v then pU u * w v else 0 := fun v => by
        rw [mul_sum, ← sum_filter]; have heq : univ.filter (· ∈ gapN D v) = gapN D v := by ext u; simp
        rw [heq]; refine sum_congr rfl fun u _ => by ring
      simp_rw [ha, hb]; rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      have hsym : (v ∈ gapN D u) ↔ (u ∈ gapN D v) := by
        simp only [mem_gapN]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      simp only [hsym]
    simp_rw [mul_sub, sum_sub_distrib, hO, hZ]
  have hLHS_eq : (∑ u ∈ U, pU u * ((∑ j ∈ outN D u, w j) - ∑ k ∈ gapN D u, w k)) =
      ∑ u : V, pU u * ((∑ j ∈ outN D u, w j) - ∑ k ∈ gapN D u, w k) :=
    sum_subset (subset_univ U) fun u _ hu => by rw [hpU_out u hu, zero_mul]
  have hRHS_split : (∑ v : V, w v * ((∑ u ∈ inN D v, pU u) - ∑ u ∈ gapN D v, pU u)) =
      (∑ v ∈ U, w v * ((∑ u ∈ inN D v, pU u) - ∑ u ∈ gapN D v, pU u)) +
      ∑ v ∈ univ \ U, w v * ((∑ u ∈ inN D v, pU u) - ∑ u ∈ gapN D v, pU u) := by
    rw [add_comm, sum_sdiff (subset_univ U)]
  have hU_np : (∑ v ∈ U, w v * ((∑ u ∈ inN D v, pU u) - ∑ u ∈ gapN D v, pU u)) ≤ 0 :=
    sum_nonpos fun v hvU => mul_nonpos_of_nonneg_of_nonpos (C.hw_pos v).le (sub_nonpos.mpr (hpU_inU v hvU))
  refine ⟨pU, hpU_nn, hpU_out, hpU_sumU, ?_⟩
  linarith

/-! ## Section 5: Exact Single-Arc `ShortReturnComplete` Peak-Slack Inequality (`♠`) -/

/-- **Exact Single-Arc `ShortReturnComplete` Peak-Slack Lower Bound (`shiftCore_single_arc_peak_bound`):**
On EVERY `ShiftCore D w` with `RowRates h` (`h > 0`) and EVERY arc `D j k`, splitting
`inN D j = (gapN D k ∩ inN D j) ⊔ (inN D k ∩ inN D j)` (by `3`-freeness) and using
`C.hB` (`ShortReturnComplete`) + `rowRates_quote_sum_eq` yields the exact pointwise inequality:
`2 * (w(I_j) - w(O_j)) + (w(I_k) - w(O_k)) + 2 + ∑_{i ∈ I_k ∩ I_j} w i * (arcPeak D h i j - 1) ≤`
`∑_{i ∈ gapN D k \ I_j} w i * (arcQuote D h k i - 1)`! -/
theorem shiftCore_single_arc_peak_bound [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h : V → V → ℝ} (C : ShiftCore D w)
    (hH : ∀ i, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) (h i))
    {j k : V} (hjk : D j k) :
    2 * ((∑ i ∈ inN D j, w i) - ∑ u ∈ outN D j, w u) +
      ((∑ i ∈ inN D k, w i) - ∑ u ∈ outN D k, w u) + 2 +
      (∑ i ∈ inN D k ∩ inN D j, w i * (arcPeak D h i j - 1)) ≤
    ∑ i ∈ gapN D k \ inN D j, w i * (arcQuote D h k i - 1) := by
  have hf2 : IsQFree D 2 := fun t ht hle => C.hf t ht (by omega)
  have hasym : ∀ u v, D u v → ¬ D v u := fun _ _ h => isQFree_asymm (le_refl 2) hf2 h
  have hnotri : ∀ a b c, D a b → D b c → ¬ D c a := fun _ _ _ => isQFree_no_tri C.hf
  -- 1. By 3-freeness, `inN D j = (gapN D k ∩ inN D j) ∪ (inN D k ∩ inN D j)` (disjoint)!
  have hIj_eq : inN D j = (gapN D k ∩ inN D j) ∪ (inN D k ∩ inN D j) := by
    ext i; simp only [mem_union, mem_inter, mem_inN, mem_gapN]
    constructor
    · intro hij
      by_cases hik : D i k
      · exact Or.inr ⟨hik, hij⟩
      · refine Or.inl ⟨⟨?_, ?_, hik⟩, hij⟩
        · intro heq; exact hasym j k hjk (heq ▸ hij)
        · intro hki; exact hnotri j k i hjk hki hij
    · rintro (⟨_, hij⟩ | ⟨_, hij⟩) <;> exact hij
  have hIj_disj : Disjoint (gapN D k ∩ inN D j) (inN D k ∩ inN D j) :=
    disjoint_left.mpr fun i h1 h2 => (mem_gapN.mp (mem_inter.mp h1).1).2.2 (mem_inN.mp (mem_inter.mp h2).1)
  -- 2. On `i ∈ gapN D k ∩ inN D j`, `k ∈ (gapN D i).filter (D j)`, so `arcQuote D h k i ≤ arcPeak D h i j`!
  have hQ_le_p : ∀ i ∈ gapN D k ∩ inN D j, arcQuote D h k i ≤ arcPeak D h i j := fun i hi => by
    have hik_gap := mem_gapN.mp (mem_inter.mp hi).1
    have hk_mem : k ∈ (gapN D i).filter (D j) :=
      mem_filter.mpr ⟨mem_gapN.mpr ⟨hik_gap.1.symm, hik_gap.2.2, hik_gap.2.1⟩, hjk⟩
    have hne : ((gapN D i).filter (D j)).Nonempty := ⟨k, hk_mem⟩
    unfold arcPeak
    simp only [hne, ↓reduceDIte]
    exact le_sup' (fun u => arcQuote D h u i) hk_mem
  -- 3. `rowRates_quote_sum_eq` at `k`: `∑_{i ∈ gapN D k} w i * arcQuote D h k i = ∑_{u ∈ outN D k} w u`!
  have hQsum : (∑ i ∈ gapN D k, w i * arcQuote D h k i) = ∑ u ∈ outN D k, w u :=
    rowRates_quote_sum_eq C hH k
  have hEk_split : (∑ i ∈ gapN D k, w i * arcQuote D h k i) =
      (∑ i ∈ gapN D k ∩ inN D j, w i * arcQuote D h k i) +
      ∑ i ∈ gapN D k \ inN D j, w i * arcQuote D h k i := by
    have heq : gapN D k \ (gapN D k ∩ inN D j) = gapN D k \ inN D j := by ext x; simp [mem_sdiff]
    rw [add_comm, ← heq, sum_sdiff inter_subset_left]
  have hEk_w_split : (∑ i ∈ gapN D k, w i) =
      (∑ i ∈ gapN D k ∩ inN D j, w i) + ∑ i ∈ gapN D k \ inN D j, w i := by
    have heq : gapN D k \ (gapN D k ∩ inN D j) = gapN D k \ inN D j := by ext x; simp [mem_sdiff]
    rw [add_comm, ← heq, sum_sdiff inter_subset_left]
  have hIj_w_split : (∑ i ∈ inN D j, w i) =
      (∑ i ∈ gapN D k ∩ inN D j, w i) + ∑ i ∈ inN D k ∩ inN D j, w i := by
    conv_lhs => rw [hIj_eq, sum_union hIj_disj]
  have hTj_split : (∑ i ∈ inN D j, w i * arcPeak D h i j) =
      (∑ i ∈ gapN D k ∩ inN D j, w i * arcPeak D h i j) +
      ∑ i ∈ inN D k ∩ inN D j, w i * arcPeak D h i j := by
    conv_lhs => rw [hIj_eq, sum_union hIj_disj]
  have hpart_ge : (∑ i ∈ gapN D k ∩ inN D j, w i * arcQuote D h k i) ≤
      ∑ i ∈ gapN D k ∩ inN D j, w i * arcPeak D h i j :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hQ_le_p i hi) (C.hw_pos i).le
  have hcap_j : (∑ i ∈ inN D j, w i * arcPeak D h i j) ≤ ∑ u ∈ gapN D j, w u :=
    peak_cap C.hf C.hw_pos hH j
  -- 4. Expand `w i * (x - 1)` sums and combine with `four_way_sum` + `C.heq` at `j` and `k`!
  have hsub_p : (∑ i ∈ inN D k ∩ inN D j, w i * (arcPeak D h i j - 1)) =
      (∑ i ∈ inN D k ∩ inN D j, w i * arcPeak D h i j) - ∑ i ∈ inN D k ∩ inN D j, w i := by
    have hpt : ∀ i, w i * (arcPeak D h i j - 1) = w i * arcPeak D h i j - w i := fun _ => by ring
    simp_rw [hpt, sum_sub_distrib]
  have hsub_q : (∑ i ∈ gapN D k \ inN D j, w i * (arcQuote D h k i - 1)) =
      (∑ i ∈ gapN D k \ inN D j, w i * arcQuote D h k i) - ∑ i ∈ gapN D k \ inN D j, w i := by
    have hpt : ∀ i, w i * (arcQuote D h k i - 1) = w i * arcQuote D h k i - w i := fun _ => by ring
    simp_rw [hpt, sum_sub_distrib]
  have h4j := four_way_sum hf2 w j; have heqj := C.heq j
  have h4k := four_way_sum hf2 w k; have heqk := C.heq k
  linarith

end

/-! ## Section 6: Axiom Guards -/

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_deletion_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_deletion_dual

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_single_deletion_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_single_deletion_dual

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_weight_ge_three_halves_of_inSink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_weight_ge_three_halves_of_inSink

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_shiftInv3_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_shiftInv3_nonneg

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_reverse_weights_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_reverse_weights_core

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_column_quadratic_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_column_quadratic_form

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_farkas_column_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_farkas_column_identity

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_dual_L1_ge_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_dual_L1_ge_two

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.literal_CH3_of_dual_L1_lt_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms literal_CH3_of_dual_L1_lt_two

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_subset_farkas_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_subset_farkas_transfer

/--
info: 'LeanCH.DirectCapstone.Q3DualCouplingCore.shiftCore_single_arc_peak_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftCore_single_arc_peak_bound

end LeanCH.DirectCapstone.Q3DualCouplingCore
