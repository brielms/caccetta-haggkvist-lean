import checkpoints.direct_capstone.DirectCH.SkewPencil

/-! # Structural Laws on `Tangent.Critical`, `Tangent.InverseTest`, and `RowChoice.Core`

Building directly on [SkewPencil](DirectCH/SkewPencil.lean) and matching [TangentThree](DirectCH/TangentThree.lean)
and [RowThree](DirectCH/RowThree.lean) 1-to-1, this module proves four suites of exact-`3` and genuinely
3-free structural theorems targeting the unified full-support prime endgame `Tangent.Critical D s u v`:

1. **Symmetric–Skew Normal Form (`T = I + 3 E`), Energy Identities & Isotropic 2-Plane (Theorem T5):**
   - `nonEdgeShift_isUnit`: `T = I + 3 E` is unconditionally invertible (`T ≡ I (mod 3)`).
   - `pair_sym_skew_system`: `M_s u = 0 ∧ vᵀ M_s = 0` (`∑ u = ∑ v = 1`) is equivalent to
     `T p - (3 - 2 s) K q = 1` and `T q = (3 - 2 s) K p` (`p = (u + v)/2`, `q = (u - v)/2`).
   - `pair_T_orth_and_energy`: `pᵀ T q = 0`, `pᵀ T p = 1 + ((3 - 2 s)/2) vᵀ K u`,
     `qᵀ T q = -((3 - 2 s)/2) vᵀ K u`, and `(u - v)ᵀ M₀ (u - v) = (3 - 2 s) vᵀ K u`.
   - `stationary_isotropic_plane` & `stationary_boundary_isotropic`: when `vᵀ K u = 0` (Branch 2 of
     `Tangent.Critical`), the entire 2-plane `span(u, v)` is totally isotropic for `M_r` (all `r`)
     and `A - E`; tilting to the boundary `z⁺ = u - λ_min v` gives a proper-support nonnegative
     isotropic vector with `M_s z⁺ = -λ_min(3 - 2 s) K v` and `(z⁺)ᵀ M_s = -(3 - 2 s) (K u)ᵀ`.
   - `pair_skew_entry_bound` & `pair_seymour_sign_coincidence`: `(3 - 2 s) |(K p)_i| < p_i + 3 p(E_i)`,
     and `u(E_i) - u(O_i) = (1 - s) (K u)_i`, `u(E_i) - u(I_i) = (2 - s) (K u)_i`.

2. **Exact 9-Cell 3-Free Arc-Difference Identity & Global Non-Edge Budget (Theorem T11):**
   - `arc_diff_nine_cell` & `arc_diff_le_nonedge`: for every arc `i → j` in any 3-free digraph with
     `M_s u = 0`, subtracting row `j` from row `i` eliminates `I_i ∩ O_j = ∅` by 3-freeness and puts
     every negative entry inside `E_i`.
   - `arc_diff_avg_identity` & `global_nonedge_l2_budget`: averaging over `j ∈ O_i` cancels `s` from
     both positive residual terms, proving `(1 - s) u_i + ((3 - 2 s)/2) u(O_i) < (3 - s) u(E_i)`
     (smashing the fractional 3-cycle `(1, 2/3, 1/2)` at every vertex!) and the sharp global budget
     `(3 - 2 s) ‖u‖₂² + ∑_i u_i (S_{O_i} + 3 E_{O_i} + 2 s u|_{O_i}ᵀ E u|_{I_i}) / u(O_i) ≤ 1`
     (exact equality `1 = 1` on `C_4` at `s = 0`).
   - `outN_sub_floor_and_l2_bound`: applying `¬Live D[O_i] s` gives `(1 - s) u_i + (2 - s) u(O_i) ≤ (3 - s) u(E_i)`
     and `(4 - 3 s) ‖u‖₂² ≤ 1` (hence `‖u‖₂² ≤ 1/4` at `s = 0`).

3. **Universal Maximal 3-Free One-Sided Merge & Contraction Obstructions (Theorems T1, T2, T6, T12):**
   - `oneSidedMerge_isQFree3`: contracting any `X ⊆ V` to `c` with `I_G(c) = ⋃_{x ∈ X} (I_x \ X)`
     and maximal 3-free `O_G(c) = {y ∉ X ∪ I_G(c) : O_y ∩ I_G(c) = ∅}` is unconditionally 3-free.
   - `shift_pos_mod3`, `zero_merge_max_bound` (T2/T12), & `zero_pair_strict_incomparable` (T1):
     at `s = 0` with no smaller `r = 0` live 3-free graph, `u(X) + 3 u(O_G^{max}(X)) ≤ 1` for every
     `|X| ≥ 2`, and strictly `< 1` for every pair `a ≠ b` on `ShortReturnComplete` graphs (`O_a ⊈ O_b`).
   - `rigidBelow_no_oneSided_twins` & `rigidBelow_neighborhood_floors` (T6): for `0 ≤ s < 1` under
     `RigidBelow`, no two distinct vertices share out- or in-neighborhoods, and every `a ∈ V` obeys
     `(1 - s) u(I_a) < (2 - s) u(E_a)` and `u_a < (2 - s) u(I_a)`.

4. **Inverse-Mass Mirror Symmetry, `s = 0` Joint Rigidity, & `RowChoice.Core` Dual Law (Theorem R1):**
   - `inverseMass_mirror_symm`: `B_{3 - t} = B_tᵀ` and `1ᵀ B_{3 - t}⁻¹ 1 = 1ᵀ B_t⁻¹ 1`.
   - `joint_implies_inverse_symmetry_zero`: `StrictE D ∨ StrictE (revAdj D)` forces `u = v` at `s = 0`.
   - `core_dual_block_identities` & `core_exists_pureT_dual`: exact-`3` identities `M₀ = 2 M₁ - M₁ᵀ`,
     `M₁ᵀ = 2 M₁ - M₀`, `M₀ᵀ = 3 M₁ - 2 M₀` exclude `StrictE (revAdj D)` (`Joint D`), and whenever
     `¬StrictE D` (`¬Joint (revAdj D)`) yield a pure-`T` probability vector `y ∈ Δ_T` with
     `0 < (y ᵥ* (M₁ᵀ * P)) j` strictly on all of `V`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators Matrix
open Finset BR.FiniteDual

noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D]

private lemma vertex_partition_2free_sp (hf2 : IsQFree D 2) (x : V → ℝ) (i : V) :
    x i + outLoad D x i + inLoad D x i + nonEdgeLoad D x i = ∑ j : V, x j := by
  unfold outLoad inLoad nonEdgeLoad outN inN
  rw [sum_filter, sum_filter]
  have h1 : x i = ∑ j : V, if j = i then x j else 0 := by simp
  rw [h1, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp [isQFree_irrefl (by decide) hf2 j]
  by_cases h1 : D i j <;> by_cases h2 : D j i
  · exact (isQFree_asym le_rfl hf2 h1 h2).elim
  · simp [hji, Ne.symm hji, h1, h2]
  · simp [hji, Ne.symm hji, h1, h2]
  · simp [hji, Ne.symm hji, h1, h2]

/-! ### Part 1: Symmetric–Skew Normal Form (`T = I + 3 E`), Energy Identities & Isotropic 2-Plane -/

/-- Non-edge neighborhood `E_i = {j : j ≠ i ∧ ¬D i j ∧ ¬D j i}`. -/
def nonEdgeN (D : V → V → Prop) [DecidableRel D] (i : V) : Finset V :=
  univ.filter fun j => j ≠ i ∧ ¬D i j ∧ ¬D j i

lemma mem_nonEdgeN {i j : V} : j ∈ nonEdgeN D i ↔ j ≠ i ∧ ¬D i j ∧ ¬D j i := by
  simp [nonEdgeN]

lemma sum_nonEdgeN_eq_nonEdgeLoad (x : V → ℝ) (i : V) :
    (∑ j ∈ nonEdgeN D i, x j) = nonEdgeLoad D x i := by
  unfold nonEdgeN nonEdgeLoad
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h1 : j = i <;> by_cases h2 : D i j <;> by_cases h3 : D j i <;>
    simp [h1, Ne.symm, h2, h3]

/-- Symmetric non-edge shift matrix `T = I + 3 E`. -/
def nonEdgeShiftMat (D : V → V → Prop) [DecidableRel D] : Matrix V V ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) + 3 * (if i ≠ j ∧ ¬D i j ∧ ¬D j i then 1 else 0)

omit [Fintype V] in
lemma nonEdgeShiftMat_transpose : (nonEdgeShiftMat D)ᵀ = nonEdgeShiftMat D := by
  ext i j
  simp only [Matrix.transpose_apply, nonEdgeShiftMat, Matrix.of_apply]
  by_cases h1 : i = j <;> by_cases h2 : D i j <;> by_cases h3 : D j i <;>
    simp [h1, eq_comm, h2, h3, and_comm]

lemma nonEdgeShiftMat_mulVec_apply (x : V → ℝ) (i : V) :
    (nonEdgeShiftMat D *ᵥ x) i = x i + 3 * nonEdgeLoad D x i := by
  simp only [nonEdgeShiftMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h1 : (∑ j : V, ((if i = j then (1 : ℝ) else 0) +
      3 * (if i ≠ j ∧ ¬D i j ∧ ¬D j i then 1 else 0)) * x j) =
      (∑ j : V, if i = j then x j else 0) +
      3 * ∑ j : V, if i ≠ j ∧ ¬D i j ∧ ¬D j i then x j else 0 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hdiag : (∑ j : V, if i = j then x j else 0) = x i := by simp
  rw [hdiag]
  rfl

/-- `T = I + 3 E` is unconditionally invertible for every finite digraph (`T ≡ I (mod 3)`). -/
theorem nonEdgeShift_isUnit (D : V → V → Prop) [DecidableRel D] :
    IsUnit (nonEdgeShiftMat D) := by
  let Mz : Matrix V V ℤ := Matrix.of fun i j =>
    (if i = j then (1 : ℤ) else 0) + 3 * (if i ≠ j ∧ ¬D i j ∧ ¬D j i then 1 else 0)
  have hcast : (Int.castRingHom ℝ).mapMatrix Mz = nonEdgeShiftMat D := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Mz, nonEdgeShiftMat,
      Matrix.of_apply]
    push_cast
    split_ifs <;> norm_num
  have hmod : (Int.castRingHom (ZMod 3)).mapMatrix Mz = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Mz, Matrix.of_apply,
      Matrix.one_apply]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, add_zero]
  have hdet_mod : ((Mz.det : ℤ) : ZMod 3) = 1 := by
    have h1 := RingHom.map_det (Int.castRingHom (ZMod 3)) Mz
    rw [hmod, Matrix.det_one] at h1
    exact h1
  have hdet_ne : Mz.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hdet_mod
    exact (by decide : (0 : ZMod 3) ≠ 1) hdet_mod
  have hdetR : (nonEdgeShiftMat D).det ≠ 0 := by
    rw [← hcast, ← RingHom.map_det (Int.castRingHom ℝ) Mz]
    exact Int.cast_ne_zero.mpr hdet_ne
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetR)

omit [DecidableEq V] in
lemma dotProduct_turnMat_self (x : V → ℝ) :
    x ⬝ᵥ (turnMat D *ᵥ x) = 0 := by
  have hpair : (∑ i : V, ∑ j : V, x i * if D i j then x j else 0) =
      ∑ i : V, ∑ j : V, x i * if D j i then x j else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp only [dotProduct, turnMat_mulVec_apply, mul_sub, sum_sub_distrib, outLoad, inLoad,
    outN, inN, sum_filter, mul_sum]
  linarith

omit [DecidableEq V] in
lemma dotProduct_turnMat_skew (x y : V → ℝ) :
    x ⬝ᵥ (turnMat D *ᵥ y) = -(y ⬝ᵥ (turnMat D *ᵥ x)) := by
  have h1 := dotProduct_turnMat_self (D := D) (x + y)
  have h2 := dotProduct_turnMat_self (D := D) x
  have h3 := dotProduct_turnMat_self (D := D) y
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at h1
  linarith

/-- **Theorem T5a (Exact Symmetric–Skew Normal Form):**
On any oriented graph (`IsQFree D 2`), `M_s u = 0 ∧ vᵀ M_s = 0` (`∑ u = ∑ v = 1`) yields
the symmetric–skew system `T p - (3 - 2 s) K q = 1` and `T q = (3 - 2 s) K p` for
`p = (u + v)/2`, `q = (u - v)/2`, `T = I + 3 E`. -/
theorem pair_sym_skew_system (hf2 : IsQFree D 2) {s : ℝ} {u v : V → ℝ}
    (hu_sum : ∑ i, u i = 1) (hv_sum : ∑ i, v i = 1)
    (hu_null : pencilMat D s *ᵥ u = 0) (hv_null : v ᵥ* pencilMat D s = 0) :
    let p := fun i => (u i + v i) / 2
    let q := fun i => (u i - v i) / 2
    (∀ i, (nonEdgeShiftMat D *ᵥ p) i - (3 - 2 * s) * (turnMat D *ᵥ q) i = 1) ∧
    (∀ i, (nonEdgeShiftMat D *ᵥ q) i = (3 - 2 * s) * (turnMat D *ᵥ p) i) := by
  intro p q
  have hlin_u : ∀ i : V, u i + 3 * nonEdgeLoad D u i - (3 - 2 * s) * (outLoad D u i - inLoad D u i) = 1 := by
    intro i
    have h0 : (pencilMat D s *ᵥ u) i = 0 := congrFun hu_null i
    rw [pencilMat_mulVec_apply, hu_sum] at h0
    have hpart := vertex_partition_2free_sp hf2 u i
    rw [hu_sum] at hpart
    linarith
  have hlin_v : ∀ i : V, v i + 3 * nonEdgeLoad D v i + (3 - 2 * s) * (outLoad D v i - inLoad D v i) = 1 := by
    intro i
    have h0 : (v ᵥ* pencilMat D s) i = 0 := congrFun hv_null i
    rw [vecMul_pencilMat_apply, hv_sum] at h0
    have hpart := vertex_partition_2free_sp hf2 v i
    rw [hv_sum] at hpart
    linarith
  have hp_out : ∀ i, outLoad D p i = (outLoad D u i + outLoad D v i) / 2 := fun i => by
    unfold p outLoad; rw [← sum_div, sum_add_distrib]
  have hp_in : ∀ i, inLoad D p i = (inLoad D u i + inLoad D v i) / 2 := fun i => by
    unfold p inLoad; rw [← sum_div, sum_add_distrib]
  have hp_ne : ∀ i, nonEdgeLoad D p i = (nonEdgeLoad D u i + nonEdgeLoad D v i) / 2 := fun i => by
    rw [← sum_nonEdgeN_eq_nonEdgeLoad, ← sum_nonEdgeN_eq_nonEdgeLoad, ← sum_nonEdgeN_eq_nonEdgeLoad]
    unfold p; rw [← sum_div, sum_add_distrib]
  have hq_out : ∀ i, outLoad D q i = (outLoad D u i - outLoad D v i) / 2 := fun i => by
    unfold q outLoad; rw [← sum_div, sum_sub_distrib]
  have hq_in : ∀ i, inLoad D q i = (inLoad D u i - inLoad D v i) / 2 := fun i => by
    unfold q inLoad; rw [← sum_div, sum_sub_distrib]
  have hq_ne : ∀ i, nonEdgeLoad D q i = (nonEdgeLoad D u i - nonEdgeLoad D v i) / 2 := fun i => by
    rw [← sum_nonEdgeN_eq_nonEdgeLoad, ← sum_nonEdgeN_eq_nonEdgeLoad, ← sum_nonEdgeN_eq_nonEdgeLoad]
    unfold q; rw [← sum_div, sum_sub_distrib]
  constructor
  · intro i
    rw [nonEdgeShiftMat_mulVec_apply, turnMat_mulVec_apply, hp_ne, hq_out, hq_in]
    dsimp only [p]
    linarith [hlin_u i, hlin_v i]
  · intro i
    rw [nonEdgeShiftMat_mulVec_apply, turnMat_mulVec_apply, hq_ne, hp_out, hp_in]
    dsimp only [q]
    linarith [hlin_u i, hlin_v i]

/-- **Theorem T5b + Difference–Skew Energy Law:**
For any `M_s u = 0, vᵀ M_s = 0` (`∑ u = ∑ v = 1`) on an oriented graph, `p = (u+v)/2` and
`q = (u-v)/2` are `T`-orthogonal, obey exact energy identities in terms of `vᵀ K u`, and
`(u - v)ᵀ M₀ (u - v) = (3 - 2 s) vᵀ K u`. -/
theorem pair_T_orth_and_energy (hf2 : IsQFree D 2) {s : ℝ} {u v : V → ℝ}
    (hu_sum : ∑ i, u i = 1) (hv_sum : ∑ i, v i = 1)
    (hu_null : pencilMat D s *ᵥ u = 0) (hv_null : v ᵥ* pencilMat D s = 0) :
    let p := fun i => (u i + v i) / 2
    let q := fun i => (u i - v i) / 2
    p ⬝ᵥ (nonEdgeShiftMat D *ᵥ q) = 0 ∧
    p ⬝ᵥ (nonEdgeShiftMat D *ᵥ p) = 1 + ((3 - 2 * s) / 2) * (v ⬝ᵥ (turnMat D *ᵥ u)) ∧
    q ⬝ᵥ (nonEdgeShiftMat D *ᵥ q) = -((3 - 2 * s) / 2) * (v ⬝ᵥ (turnMat D *ᵥ u)) ∧
    (u - v) ⬝ᵥ (pencilMat D 0 *ᵥ (u - v)) = (3 - 2 * s) * (v ⬝ᵥ (turnMat D *ᵥ u)) := by
  intro p q
  obtain ⟨hsys1, hsys2⟩ := pair_sym_skew_system hf2 hu_sum hv_sum hu_null hv_null
  have hTp : nonEdgeShiftMat D *ᵥ p = (1 : V → ℝ) + (3 - 2 * s) • (turnMat D *ᵥ q) := by
    ext i
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hsys1 i]
  have hTq : nonEdgeShiftMat D *ᵥ q = (3 - 2 * s) • (turnMat D *ᵥ p) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hsys2 i
  have hp_sum : ∑ i, p i = 1 := by
    unfold p; rw [← sum_div, sum_add_distrib, hu_sum, hv_sum]; norm_num
  have hq_sum : ∑ i, q i = 0 := by
    unfold q; rw [← sum_div, sum_sub_distrib, hu_sum, hv_sum]; norm_num
  have hp_eq : p = (1 / 2 : ℝ) • (u + v) := by
    ext i; simp only [p, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hq_eq : q = (1 / 2 : ℝ) • (u - v) := by
    ext i; simp only [q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hpKq : p ⬝ᵥ (turnMat D *ᵥ q) = (1 / 2 : ℝ) * (v ⬝ᵥ (turnMat D *ᵥ u)) := by
    rw [hp_eq, hq_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Matrix.mulVec_sub,
      dotProduct_sub, add_dotProduct, add_dotProduct, dotProduct_turnMat_self,
      dotProduct_turnMat_self, dotProduct_turnMat_skew u v]
    simp only [smul_eq_mul]
    ring
  have hqKp : q ⬝ᵥ (turnMat D *ᵥ p) = -(1 / 2 : ℝ) * (v ⬝ᵥ (turnMat D *ᵥ u)) := by
    rw [dotProduct_turnMat_skew q p, hpKq]
    ring
  have horth : p ⬝ᵥ (nonEdgeShiftMat D *ᵥ q) = 0 := by
    rw [hTq, dotProduct_smul, dotProduct_turnMat_self, smul_zero]
  have hpTp : p ⬝ᵥ (nonEdgeShiftMat D *ᵥ p) = 1 + ((3 - 2 * s) / 2) * (v ⬝ᵥ (turnMat D *ᵥ u)) := by
    rw [hTp, dotProduct_add, dotProduct_smul, dotProduct_one, hp_sum, hpKq]
    simp only [smul_eq_mul]
    ring
  have hqTq : q ⬝ᵥ (nonEdgeShiftMat D *ᵥ q) = -((3 - 2 * s) / 2) * (v ⬝ᵥ (turnMat D *ᵥ u)) := by
    rw [hTq, dotProduct_smul, hqKp]
    simp only [smul_eq_mul]
    ring
  have hdiff_M0 : (u - v) ⬝ᵥ (pencilMat D 0 *ᵥ (u - v)) = (3 - 2 * s) * (v ⬝ᵥ (turnMat D *ᵥ u)) := by
    have hM0_q : ∀ i : V, (pencilMat D 0 *ᵥ q) i =
        -(1 / 2 : ℝ) * (nonEdgeShiftMat D *ᵥ q) i + (3 / 2 : ℝ) * (turnMat D *ᵥ q) i := by
      intro i
      rw [pencilMat_mulVec_apply, nonEdgeShiftMat_mulVec_apply, turnMat_mulVec_apply, hq_sum]
      have hpart := vertex_partition_2free_sp hf2 q i
      rw [hq_sum] at hpart
      linarith
    have hqM0q : q ⬝ᵥ (pencilMat D 0 *ᵥ q) = -(1 / 2 : ℝ) * (q ⬝ᵥ (nonEdgeShiftMat D *ᵥ q)) := by
      have h1 : q ⬝ᵥ (pencilMat D 0 *ᵥ q) =
          -(1 / 2 : ℝ) * (q ⬝ᵥ (nonEdgeShiftMat D *ᵥ q)) +
          (3 / 2 : ℝ) * (q ⬝ᵥ (turnMat D *ᵥ q)) := by
        simp only [dotProduct, hM0_q, mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> refine sum_congr rfl fun i _ => by ring
      rw [h1, dotProduct_turnMat_self, mul_zero, add_zero]
    have huv : u - v = (2 : ℝ) • q := by
      ext i; simp only [q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [huv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hqM0q, hqTq]
    simp only [smul_eq_mul]
    ring
  exact ⟨horth, hpTp, hqTq, hdiff_M0⟩

/-- **Branch-2 Totally Isotropic 2-Plane:**
When `vᵀ K u = 0` (the stationary descent branch of `Tangent.Critical`), EVERY vector
`x = α u + β v ∈ span(u, v)` satisfies `xᵀ M_r x = 0` for all `r : ℝ` and
`∑ x_i (x(O_i) - x(E_i)) = 0`. -/
theorem stationary_isotropic_plane (hf2 : IsQFree D 2) {s : ℝ} {u v : V → ℝ}
    (hu_sum : ∑ i, u i = 1) (hv_sum : ∑ i, v i = 1)
    (hu_null : pencilMat D s *ᵥ u = 0) (hv_null : v ᵥ* pencilMat D s = 0)
    (hstat : v ⬝ᵥ (turnMat D *ᵥ u) = 0) (α β r : ℝ) :
    let x := α • u + β • v
    x ⬝ᵥ (pencilMat D r *ᵥ x) = 0 ∧
    ∑ i : V, x i * (outLoad D x i - nonEdgeLoad D x i) = 0 := by
  intro x
  have hMr_eq : ∀ (t : ℝ) (y : V → ℝ), y ⬝ᵥ (pencilMat D t *ᵥ y) = y ⬝ᵥ (pencilMat D 0 *ᵥ y) := by
    intro t y
    have hdiff : pencilMat D t *ᵥ y = pencilMat D 0 *ᵥ y - t • (turnMat D *ᵥ y) := by
      ext i
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pencilMat_mulVec_apply, pencilMat_mulVec_apply,
        turnMat_mulVec_apply]
      ring
    rw [hdiff, dotProduct_sub, dotProduct_smul, dotProduct_turnMat_self, smul_zero, sub_zero]
  have hu0 : u ⬝ᵥ (pencilMat D 0 *ᵥ u) = 0 := by
    rw [← hMr_eq s u, hu_null, dotProduct_zero]
  have hv0 : v ⬝ᵥ (pencilMat D 0 *ᵥ v) = 0 := by
    rw [← hMr_eq s v, Matrix.dotProduct_mulVec, hv_null, zero_dotProduct]
  have hdiff0 := (pair_T_orth_and_energy hf2 hu_sum hv_sum hu_null hv_null).2.2.2
  rw [hstat, mul_zero] at hdiff0
  have hcross : u ⬝ᵥ (pencilMat D 0 *ᵥ v) + v ⬝ᵥ (pencilMat D 0 *ᵥ u) = 0 := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hu0, hv0] at hdiff0
    linarith
  have hx0 : x ⬝ᵥ (pencilMat D 0 *ᵥ x) = 0 := by
    dsimp only [x]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, hu0, hv0]
    simp only [smul_eq_mul]
    have hrew : α * (α * 0) + β * (α * v ⬝ᵥ pencilMat D 0 *ᵥ u) +
        (α * (β * u ⬝ᵥ pencilMat D 0 *ᵥ v) + β * (β * 0)) =
        α * β * (u ⬝ᵥ pencilMat D 0 *ᵥ v + v ⬝ᵥ pencilMat D 0 *ᵥ u) := by ring
    rw [hrew, hcross, mul_zero]
  refine ⟨(hMr_eq r x).trans hx0, ?_⟩
  have hM1 : x ⬝ᵥ (pencilMat D 1 *ᵥ x) = 0 := (hMr_eq 1 x).trans hx0
  have heq : x ⬝ᵥ (pencilMat D 1 *ᵥ x) = ∑ i : V, x i * (outLoad D x i - nonEdgeLoad D x i) := by
    simp only [dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [pencilMat_mulVec_apply]
    have hpart := vertex_partition_2free_sp hf2 x i
    congr 1
    linarith
  rw [← heq]
  exact hM1

/-- **Branch-2 Boundary Isotropic Vector (`z⁺ = u - λ_min v`):**
For distinct positive null laws `u ≠ v` with `vᵀ K u = 0`, tilting to the first zero yields a
proper-support nonzero nonnegative vector `z` inside the isotropic 2-plane whose pencil actions are
exact scalar multiples of `K v` and `K u`. -/
theorem stationary_boundary_isotropic [Nonempty V] (hf2 : IsQFree D 2) {s : ℝ} {u v : V → ℝ}
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hu_sum : ∑ i, u i = 1) (hv_sum : ∑ i, v i = 1) (hne : u ≠ v)
    (hu_null : pencilMat D s *ᵥ u = 0) (hv_null : v ᵥ* pencilMat D s = 0)
    (hstat : v ⬝ᵥ (turnMat D *ᵥ u) = 0) :
    ∃ (lam : ℝ) (z : V → ℝ), 0 < lam ∧ lam < 1 ∧
      (∀ i, 0 ≤ z i) ∧ (0 < ∑ i, z i) ∧ (∃ j, z j = 0) ∧
      (∀ r, z ⬝ᵥ (pencilMat D r *ᵥ z) = 0) ∧
      pencilMat D s *ᵥ z = -((lam * (3 - 2 * s)) • (turnMat D *ᵥ v)) ∧
      z ᵥ* pencilMat D s = -((3 - 2 * s) • (turnMat D *ᵥ u)) := by
  obtain ⟨j₀, _, hj₀⟩ := exists_min_image univ (fun i => u i / v i) univ_nonempty
  let lam := u j₀ / v j₀
  have hlam_pos : 0 < lam := div_pos (hu_pos j₀) (hv_pos j₀)
  have hlam_le : ∀ i, lam * v i ≤ u i := fun i =>
    (le_div_iff₀ (hv_pos i)).mp (hj₀ i (mem_univ i))
  have hlam_lt : lam < 1 := by
    by_contra hge
    push Not at hge
    have hge_all : ∀ i, v i ≤ u i := fun i => by nlinarith [hlam_le i, hv_pos i]
    have heq : ∀ i, u i = v i := fun i => by
      have h0 : ∑ k : V, (u k - v k) = 0 := by rw [sum_sub_distrib, hu_sum, hv_sum, sub_self]
      have hnn : ∀ k ∈ (univ : Finset V), 0 ≤ u k - v k := fun k _ => sub_nonneg.mpr (hge_all k)
      have := (sum_eq_zero_iff_of_nonneg hnn).mp h0 i (mem_univ i)
      linarith
    exact hne (funext heq)
  let z : V → ℝ := (1 : ℝ) • u + (-lam) • v
  have hz_nn : ∀ i, 0 ≤ z i := fun i => by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    linarith [hlam_le i]
  have hz_sum : 0 < ∑ i, z i := by
    have h1 : ∑ i, z i = 1 - lam := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, sum_add_distrib,
        neg_mul, sum_neg_distrib, ← mul_sum, hu_sum, hv_sum]
      ring
    linarith
  have hz_zero : z j₀ = 0 := by
    simp only [z, lam, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul]
    rw [div_mul_cancel₀ _ (hv_pos j₀).ne']
    ring
  have hMs_v : pencilMat D s *ᵥ v = (3 - 2 * s) • (turnMat D *ᵥ v) := by
    ext i
    have hv0 : (v ᵥ* pencilMat D s) i = 0 := congrFun hv_null i
    rw [vecMul_pencilMat_apply] at hv0
    rw [pencilMat_mulVec_apply, Pi.smul_apply, smul_eq_mul, turnMat_mulVec_apply]
    linarith
  have hu_Ms : u ᵥ* pencilMat D s = -((3 - 2 * s) • (turnMat D *ᵥ u)) := by
    simpa [show 3 - s - s = 3 - 2 * s by ring] using
      pencil_transpose_null_eq (D := D) (s := s) (r := s) hu_null
  have hz_right : pencilMat D s *ᵥ z = -((lam * (3 - 2 * s)) • (turnMat D *ᵥ v)) := by
    rw [show z = (1 : ℝ) • u + (-lam) • v from rfl, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hu_null, hMs_v, smul_zero, zero_add]
    ext i
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hz_left : z ᵥ* pencilMat D s = -((3 - 2 * s) • (turnMat D *ᵥ u)) := by
    rw [show z = (1 : ℝ) • u + (-lam) • v from rfl, Matrix.add_vecMul, Matrix.smul_vecMul,
      Matrix.smul_vecMul, hv_null, hu_Ms, smul_zero, add_zero, one_smul]
  refine ⟨lam, z, hlam_pos, hlam_lt, hz_nn, hz_sum, ⟨j₀, hz_zero⟩,
    fun r => (stationary_isotropic_plane hf2 hu_sum hv_sum hu_null hv_null hstat 1 (-lam) r).1,
    hz_right, hz_left⟩

/-- Entrywise skew bound from `T q = (3 - 2 s) K p` and `|q_i| < p_i` (`u, v > 0`). -/
theorem pair_skew_entry_bound (hf2 : IsQFree D 2) {s : ℝ} (hs : s < 3 / 2) {u v : V → ℝ}
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hu_sum : ∑ i, u i = 1) (hv_sum : ∑ i, v i = 1)
    (hu_null : pencilMat D s *ᵥ u = 0) (hv_null : v ᵥ* pencilMat D s = 0) (i : V) :
    let p := fun j => (u j + v j) / 2
    (3 - 2 * s) * |(turnMat D *ᵥ p) i| < p i + 3 * nonEdgeLoad D p i := by
  intro p
  let q := fun j => (u j - v j) / 2
  have hsys := (pair_sym_skew_system hf2 hu_sum hv_sum hu_null hv_null).2 i
  have hqp : ∀ j, |q j| < p j := fun j => by
    rw [abs_lt]
    dsimp only [p, q]
    constructor <;> linarith [hu_pos j, hv_pos j]
  have hne_bound : |nonEdgeLoad D q i| ≤ nonEdgeLoad D p i := by
    rw [← sum_nonEdgeN_eq_nonEdgeLoad, ← sum_nonEdgeN_eq_nonEdgeLoad]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (hqp j).le)
  have hgam : 0 < 3 - 2 * s := by linarith
  have h1 : (3 - 2 * s) * |(turnMat D *ᵥ p) i| = |(nonEdgeShiftMat D *ᵥ q) i| := by
    rw [hsys, abs_mul, abs_of_pos hgam]
  rw [h1, nonEdgeShiftMat_mulVec_apply]
  have h2 : |q i + 3 * nonEdgeLoad D q i| ≤ |q i| + 3 * |nonEdgeLoad D q i| := by
    calc |q i + 3 * nonEdgeLoad D q i|
        ≤ |q i| + |3 * nonEdgeLoad D q i| := abs_add_le _ _
      _ = |q i| + 3 * |nonEdgeLoad D q i| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [h2, hqp i, hne_bound]

/-- **Forward–Reverse Seymour Sign Coincidence (`0 ≤ s < 1`):**
At any `M_s u = 0`, `u(E_i) - u(O_i) = (1 - s) (K u)_i` and `u(E_i) - u(I_i) = (2 - s) (K u)_i`. -/
theorem pair_seymour_sign_coincidence (hf2 : IsQFree D 2) {s : ℝ} {u : V → ℝ}
    (hu_null : pencilMat D s *ᵥ u = 0) (i : V) :
    nonEdgeLoad D u i - outLoad D u i = (1 - s) * (turnMat D *ᵥ u) i ∧
    nonEdgeLoad D u i - inLoad D u i = (2 - s) * (turnMat D *ᵥ u) i := by
  have h0 : (pencilMat D s *ᵥ u) i = 0 := congrFun hu_null i
  rw [pencilMat_mulVec_apply] at h0
  rw [turnMat_mulVec_apply]
  have hpart := vertex_partition_2free_sp hf2 u i
  constructor <;> linarith

/-! ### Part 2: Exact 9-Cell 3-Free Arc-Difference Identity & Global Non-Edge Budget (Theorem T11) -/

/-- **Exact 9-Cell 3-Free Arc-Difference Identity:**
For every arc `i → j` in a 3-free digraph with `M_s u = 0`, subtracting row `j` from row `i`
cancels `O_i ∩ O_j`, `I_i ∩ I_j`, `E_i ∩ E_j` and kills `I_i ∩ O_j = ∅` by 3-freeness, placing
every negative coefficient strictly inside `E_i`. -/
theorem arc_diff_nine_cell (hf3 : IsQFree D 3) {s : ℝ} {u : V → ℝ}
    (hu_null : pencilMat D s *ᵥ u = 0) {i j : V} (hij : D i j) :
    (1 - s) * u i + (2 - s) * u j +
      (3 - 2 * s) * (∑ k ∈ outN D i ∩ inN D j, u k) +
      (3 - s) * (∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
      s * (∑ k ∈ inN D i ∩ nonEdgeN D j, u k) =
    (3 - s) * (∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
      s * (∑ k ∈ nonEdgeN D i ∩ inN D j, u k) := by
  have hi0 : (pencilMat D s *ᵥ u) i = 0 := congrFun hu_null i
  have hj0 : (pencilMat D s *ᵥ u) j = 0 := congrFun hu_null j
  have hdiff : ∑ k : V, (pencilMat D s i k - pencilMat D s j k) * u k = 0 := by
    have h : (pencilMat D s *ᵥ u) i - (pencilMat D s *ᵥ u) j = 0 := by linarith
    simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul] at h
    exact h
  have hne_ij : i ≠ j := fun h => isQFree_irrefl (by decide) hf3 i (h ▸ hij)
  have hno_ji : ¬D j i := isQFree_asym (by decide) hf3 hij
  have hs1 : (1 - s) * u i = ∑ k : V, (if k = i then (1 - s) else 0) * u k := by simp
  have hs2 : (2 - s) * u j = ∑ k : V, (if k = j then (2 - s) else 0) * u k := by simp
  have hs_ind : ∀ (S : Finset V) (c : ℝ),
      c * (∑ k ∈ S, u k) = ∑ k : V, (if k ∈ S then c else 0) * u k := fun S c => by
    rw [mul_sum]
    have h1 : (∑ k ∈ S, c * u k) = ∑ k : V, if k ∈ S then c * u k else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h1]
    refine sum_congr rfl fun k _ => by split_ifs <;> ring
  suffices hpt : ∀ k : V,
      ((if k = i then (1 - s) else 0) + (if k = j then (2 - s) else 0) +
        (if k ∈ outN D i ∩ inN D j then (3 - 2 * s) else 0) +
        (if k ∈ outN D i ∩ nonEdgeN D j then (3 - s) else 0) +
        (if k ∈ inN D i ∩ nonEdgeN D j then s else 0) -
        (if k ∈ nonEdgeN D i ∩ outN D j then (3 - s) else 0) -
        (if k ∈ nonEdgeN D i ∩ inN D j then s else 0)) * u k =
      (pencilMat D s i k - pencilMat D s j k) * u k by
    have htot : ∑ k : V,
        ((if k = i then (1 - s) else 0) + (if k = j then (2 - s) else 0) +
          (if k ∈ outN D i ∩ inN D j then (3 - 2 * s) else 0) +
          (if k ∈ outN D i ∩ nonEdgeN D j then (3 - s) else 0) +
          (if k ∈ inN D i ∩ nonEdgeN D j then s else 0) -
          (if k ∈ nonEdgeN D i ∩ outN D j then (3 - s) else 0) -
          (if k ∈ nonEdgeN D i ∩ inN D j then s else 0)) * u k = 0 :=
      (sum_congr rfl fun k _ => hpt k).trans hdiff
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib] at htot
    rw [← hs1, ← hs2, ← hs_ind, ← hs_ind, ← hs_ind, ← hs_ind, ← hs_ind] at htot
    linarith
  intro k
  congr 1
  simp only [pencilMat, Matrix.of_apply, mem_inter, mem_outN, mem_inN, mem_nonEdgeN]
  by_cases hki : k = i
  · subst hki
    have hni : ¬D k k := isQFree_irrefl (by decide) hf3 k
    simp [hne_ij, Ne.symm hne_ij, hij, hno_ji, hni]
  by_cases hkj : k = j
  · subst hkj
    have hnj : ¬D k k := isQFree_irrefl (by decide) hf3 k
    simp [hne_ij, Ne.symm hne_ij, hij, hno_ji, hnj]
    ring
  have hik_ne : i ≠ k := Ne.symm hki
  have hjk_ne : j ≠ k := Ne.symm hkj
  by_cases h1 : D i k <;> by_cases h2 : D k i <;> by_cases h3 : D j k <;> by_cases h4 : D k j
  · exact (isQFree_asym (by decide) hf3 h1 h2).elim
  · exact (isQFree_asym (by decide) hf3 h1 h2).elim
  · exact (isQFree_asym (by decide) hf3 h1 h2).elim
  · exact (isQFree_asym (by decide) hf3 h1 h2).elim
  · exact (isQFree_asym (by decide) hf3 h3 h4).elim
  · simp [hki, hkj, hik_ne, hjk_ne, h1, h2, h3, h4]
  · simp [hki, hkj, hik_ne, hjk_ne, h1, h2, h3, h4]; ring
  · simp [hki, hkj, hik_ne, hjk_ne, h1, h2, h3, h4]
  · exact (isQFree_asym (by decide) hf3 h3 h4).elim
  · exact (isQFree_no_tri le_rfl hf3 hij h3 h2).elim
  · simp [hki, hkj, hik_ne, hjk_ne, h1, h2, h3, h4]
  · simp [hki, hkj, hik_ne, hjk_ne, h1, h2, h3, h4]
  · exact (isQFree_asym (by decide) hf3 h3 h4).elim
  · simp [hki, hkj, hik_ne, hjk_ne, h1, h2, h3, h4]; ring
  · simp [hki, hkj, hik_ne, hjk_ne, h1, h2, h3, h4]; ring
  · simp [hki, hkj, hik_ne, hjk_ne, h1, h2, h3, h4]

/-- Corollary of `arc_diff_nine_cell`: for `s ≤ 3/2` and `u ≥ 0`, every arc `i → j` bounds
the 5-term left-hand side by `(3 - s) u(E_i)` (exact equality on `C_4` and `C_7(1,2)`). -/
theorem arc_diff_le_nonedge (hf3 : IsQFree D 3) {s : ℝ} (hs : s ≤ 3 / 2) {u : V → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hu_null : pencilMat D s *ᵥ u = 0) {i j : V} (hij : D i j) :
    (1 - s) * u i + (2 - s) * u j +
      (3 - 2 * s) * (∑ k ∈ outN D i ∩ inN D j, u k) +
      (3 - s) * (∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
      s * (∑ k ∈ inN D i ∩ nonEdgeN D j, u k) ≤
    (3 - s) * nonEdgeLoad D u i := by
  rw [arc_diff_nine_cell hf3 hu_null hij, ← sum_nonEdgeN_eq_nonEdgeLoad]
  have hdisj : Disjoint (nonEdgeN D i ∩ outN D j) (nonEdgeN D i ∩ inN D j) :=
    disjoint_left.mpr fun k hk1 hk2 =>
      isQFree_asym (by decide) hf3 (mem_outN.mp (mem_inter.mp hk1).2)
        (mem_inN.mp (mem_inter.mp hk2).2)
  have hsub : (nonEdgeN D i ∩ outN D j) ∪ (nonEdgeN D i ∩ inN D j) ⊆ nonEdgeN D i :=
    union_subset inter_subset_left inter_subset_left
  have hs_le : s ≤ 3 - s := by linarith
  have h1 : s * (∑ k ∈ nonEdgeN D i ∩ inN D j, u k) ≤
      (3 - s) * (∑ k ∈ nonEdgeN D i ∩ inN D j, u k) :=
    mul_le_mul_of_nonneg_right hs_le (sum_nonneg fun k _ => hu_nn k)
  have h2 : (3 - s) * (∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
      (3 - s) * (∑ k ∈ nonEdgeN D i ∩ inN D j, u k) ≤
      (3 - s) * (∑ k ∈ nonEdgeN D i, u k) := by
    rw [← mul_add, ← sum_union hdisj]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hu_nn k) (by linarith)
  linarith

/-- **Theorem T11a (Exact `O_i`-Averaged 9-Cell Identity — Pure `InverseTest`, Zero `Skew.First`):**
Multiplying `arc_diff_nine_cell` by `u_j` and summing over `j ∈ O_i` cancels `s` identically
out of both residual terms `∑_{j ∈ O_i} u_j²` and `u|_{O_i}ᵀ E u|_{O_i}`. -/
theorem arc_diff_avg_identity (hf3 : IsQFree D 3) {s : ℝ} {u : V → ℝ}
    (hu_null : pencilMat D s *ᵥ u = 0) (i : V) :
    (1 - s) * u i * outLoad D u i +
      ((3 - 2 * s) / 2) * (outLoad D u i) ^ 2 +
      (1 / 2 : ℝ) * (∑ j ∈ outN D i, (u j) ^ 2) +
      (3 / 2 : ℝ) * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
      s * (∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k) =
    (3 - s) * (∑ j ∈ outN D i, u j * ∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
      s * (∑ j ∈ outN D i, u j * ∑ k ∈ nonEdgeN D i ∩ inN D j, u k) := by
  have hsum : ∑ j ∈ outN D i, u j *
      ((1 - s) * u i + (2 - s) * u j +
        (3 - 2 * s) * (∑ k ∈ outN D i ∩ inN D j, u k) +
        (3 - s) * (∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
        s * (∑ k ∈ inN D i ∩ nonEdgeN D j, u k)) =
      ∑ j ∈ outN D i, u j *
        ((3 - s) * (∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
          s * (∑ k ∈ nonEdgeN D i ∩ inN D j, u k)) :=
    sum_congr rfl fun j hj => congrArg (u j * ·) (arc_diff_nine_cell hf3 hu_null (mem_outN.mp hj))
  have hsq : (outLoad D u i) ^ 2 =
      (∑ j ∈ outN D i, (u j) ^ 2) +
      2 * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ inN D j, u k) +
      (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) := by
    have h1 : (outLoad D u i) ^ 2 = ∑ j ∈ outN D i, u j * (∑ k ∈ outN D i, u k) := by
      unfold outLoad; rw [sq, sum_mul]
    have hswap : (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ outN D j, u k) =
        ∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ inN D j, u k := by
      simp only [mul_sum]
      have hl : (∑ j ∈ outN D i, ∑ k ∈ outN D i ∩ outN D j, u j * u k) =
          ∑ j ∈ outN D i, ∑ k ∈ outN D i, if D j k then u j * u k else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [show outN D i ∩ outN D j = (outN D i).filter (D j ·) by ext k; simp [mem_outN], sum_filter]
      have hr : (∑ j ∈ outN D i, ∑ k ∈ outN D i ∩ inN D j, u j * u k) =
          ∑ j ∈ outN D i, ∑ k ∈ outN D i, if D k j then u j * u k else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [show outN D i ∩ inN D j = (outN D i).filter (D · j) by ext k; simp [mem_inN], sum_filter]
      rw [hl, hr, sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by split_ifs <;> ring
    have hpart_O : ∀ j ∈ outN D i,
        (∑ k ∈ outN D i, u k) = u j + (∑ k ∈ outN D i ∩ outN D j, u k) +
          (∑ k ∈ outN D i ∩ inN D j, u k) + (∑ k ∈ outN D i ∩ nonEdgeN D j, u k) := by
      intro j hj
      have hdisj1 : Disjoint ({j} : Finset V) (outN D i ∩ outN D j) :=
        disjoint_singleton_left.mpr fun h =>
          isQFree_irrefl (by decide) hf3 j (mem_outN.mp (mem_inter.mp h).2)
      have hdisj2 : Disjoint ({j} ∪ (outN D i ∩ outN D j)) (outN D i ∩ inN D j) := by
        refine disjoint_left.mpr fun k hk1 hk2 => ?_
        have hkj : D k j := mem_inN.mp (mem_inter.mp hk2).2
        rcases mem_union.mp hk1 with h | h
        · rw [mem_singleton.mp h] at hkj; exact isQFree_irrefl (by decide) hf3 j hkj
        · exact isQFree_asym (by decide) hf3 (mem_outN.mp (mem_inter.mp h).2) hkj
      have hdisj3 : Disjoint ({j} ∪ (outN D i ∩ outN D j) ∪ (outN D i ∩ inN D j))
          (outN D i ∩ nonEdgeN D j) := by
        refine disjoint_left.mpr fun k hk1 hk2 => ?_
        have hne := mem_nonEdgeN.mp (mem_inter.mp hk2).2
        rcases mem_union.mp hk1 with h | h
        · rcases mem_union.mp h with h' | h'
          · exact hne.1 (mem_singleton.mp h')
          · exact hne.2.1 (mem_outN.mp (mem_inter.mp h').2)
        · exact hne.2.2 (mem_inN.mp (mem_inter.mp h).2)
      have hunion : {j} ∪ (outN D i ∩ outN D j) ∪ (outN D i ∩ inN D j) ∪
          (outN D i ∩ nonEdgeN D j) = outN D i := by
        ext k
        simp only [mem_union, mem_singleton, mem_inter, mem_outN, mem_inN, mem_nonEdgeN]
        constructor
        · rintro (((rfl | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)
          · exact mem_outN.mp hj
          · exact h
          · exact h
          · exact h
        · intro hk
          by_cases hkj : k = j
          · exact Or.inl (Or.inl (Or.inl hkj))
          by_cases h1 : D j k
          · exact Or.inl (Or.inl (Or.inr ⟨hk, h1⟩))
          by_cases h2 : D k j
          · exact Or.inl (Or.inr ⟨hk, h2⟩)
          exact Or.inr ⟨hk, hkj, h1, h2⟩
      conv_lhs => rw [← hunion]
      rw [sum_union hdisj3, sum_union hdisj2, sum_union hdisj1, sum_singleton]
    rw [h1, sum_congr rfl fun j hj => congrArg (u j * ·) (hpart_O j hj)]
    simp only [mul_add, sum_add_distrib]
    have hsq2 : (∑ j ∈ outN D i, u j * u j) = ∑ j ∈ outN D i, (u j) ^ 2 :=
      sum_congr rfl fun j _ => (sq (u j)).symm
    rw [hsq2, hswap]
    ring
  have hlhs : (∑ j ∈ outN D i, u j *
      ((1 - s) * u i + (2 - s) * u j +
        (3 - 2 * s) * (∑ k ∈ outN D i ∩ inN D j, u k) +
        (3 - s) * (∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
        s * (∑ k ∈ inN D i ∩ nonEdgeN D j, u k))) =
      (1 - s) * u i * outLoad D u i +
      (2 - s) * (∑ j ∈ outN D i, (u j) ^ 2) +
      (3 - 2 * s) * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ inN D j, u k) +
      (3 - s) * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
      s * (∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k) := by
    have h1 : ∀ j ∈ outN D i, u j *
        ((1 - s) * u i + (2 - s) * u j +
          (3 - 2 * s) * (∑ k ∈ outN D i ∩ inN D j, u k) +
          (3 - s) * (∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
          s * (∑ k ∈ inN D i ∩ nonEdgeN D j, u k)) =
        (1 - s) * u i * u j + (2 - s) * (u j) ^ 2 +
          (3 - 2 * s) * (u j * ∑ k ∈ outN D i ∩ inN D j, u k) +
          (3 - s) * (u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
          s * (u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k) := fun j _ => by ring
    rw [sum_congr rfl h1]
    simp only [sum_add_distrib, ← mul_sum]
    rfl
  have hrhs : (∑ j ∈ outN D i, u j *
      ((3 - s) * (∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
        s * (∑ k ∈ nonEdgeN D i ∩ inN D j, u k))) =
      (3 - s) * (∑ j ∈ outN D i, u j * ∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
      s * (∑ j ∈ outN D i, u j * ∑ k ∈ nonEdgeN D i ∩ inN D j, u k) := by
    have h1 : ∀ j ∈ outN D i, u j *
        ((3 - s) * (∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
          s * (∑ k ∈ nonEdgeN D i ∩ inN D j, u k)) =
        (3 - s) * (u j * ∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
          s * (u j * ∑ k ∈ nonEdgeN D i ∩ inN D j, u k) := fun j _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [hlhs, hrhs] at hsum
  have h2A : (3 - 2 * s) * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ inN D j, u k) =
      ((3 - 2 * s) / 2) * ((outLoad D u i) ^ 2 - (∑ j ∈ outN D i, (u j) ^ 2) -
        (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k)) := by
    have hA : 2 * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ inN D j, u k) =
        (outLoad D u i) ^ 2 - (∑ j ∈ outN D i, (u j) ^ 2) -
          (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) := by linarith [hsq]
    rw [← hA]; ring
  rw [h2A] at hsum
  linarith

/-- **Theorem T11b (Per-Vertex Floor & Global Non-Edge + `L²` Budget — Pure `InverseTest`):**
On any 3-free digraph with `M_s u = 0` (`u > 0`, `∑ u = 1`, `0 ≤ s ≤ 3/2`, `outLoad D u i > 0`):
1. Every vertex `i` satisfies `(1 - s) u_i + ((3 - 2 s)/2) u(O_i) < (3 - s) u(E_i)`;
2. Summing against `2 u_i / u(O_i)` cancels `s` from the RHS and yields the sharp global budget
   `(3 - 2 s) ‖u‖₂² + ∑_i u_i (S_{O_i} + 3 E_{O_i} + 2 s u|_{O_i}ᵀ E u|_{I_i}) / u(O_i) ≤ 1`
   (exact equality `1 = 1` on `C_4` at `s = 0`). -/
theorem global_nonedge_l2_budget (hf3 : IsQFree D 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 3 / 2)
    {u : V → ℝ} (hu_pos : ∀ i, 0 < u i) (hu_sum : ∑ i, u i = 1)
    (hu_null : pencilMat D s *ᵥ u = 0) (hout_pos : ∀ i, 0 < outLoad D u i) :
    (∀ i : V, (1 - s) * u i + ((3 - 2 * s) / 2) * outLoad D u i < (3 - s) * nonEdgeLoad D u i) ∧
    (3 - 2 * s) * (∑ i : V, (u i) ^ 2) +
      ∑ i : V, u i * ((∑ j ∈ outN D i, (u j) ^ 2) +
        3 * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
        2 * s * (∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k)) / outLoad D u i ≤ 1 := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  have hrow_le : ∀ i : V,
      (1 - s) * u i * outLoad D u i +
        ((3 - 2 * s) / 2) * (outLoad D u i) ^ 2 +
        (1 / 2 : ℝ) * (∑ j ∈ outN D i, (u j) ^ 2) +
        (3 / 2 : ℝ) * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
        s * (∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k) ≤
      (3 - s) * outLoad D u i * nonEdgeLoad D u i := by
    intro i
    rw [arc_diff_avg_identity hf3 hu_null i]
    have hpt : ∀ j ∈ outN D i,
        (3 - s) * (u j * ∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
          s * (u j * ∑ k ∈ nonEdgeN D i ∩ inN D j, u k) ≤
        (3 - s) * (u j * nonEdgeLoad D u i) := by
      intro j _
      have hdisj : Disjoint (nonEdgeN D i ∩ outN D j) (nonEdgeN D i ∩ inN D j) :=
        disjoint_left.mpr fun k hk1 hk2 =>
          isQFree_asym (by decide) hf3 (mem_outN.mp (mem_inter.mp hk1).2)
            (mem_inN.mp (mem_inter.mp hk2).2)
      have hsub : (nonEdgeN D i ∩ outN D j) ∪ (nonEdgeN D i ∩ inN D j) ⊆ nonEdgeN D i :=
        union_subset inter_subset_left inter_subset_left
      have h1 : s * (u j * ∑ k ∈ nonEdgeN D i ∩ inN D j, u k) ≤
          (3 - s) * (u j * ∑ k ∈ nonEdgeN D i ∩ inN D j, u k) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (hu_pos j).le (sum_nonneg fun k _ => (hu_pos k).le))
      have h2 : (3 - s) * (u j * ∑ k ∈ nonEdgeN D i ∩ outN D j, u k) +
          (3 - s) * (u j * ∑ k ∈ nonEdgeN D i ∩ inN D j, u k) ≤
          (3 - s) * (u j * nonEdgeLoad D u i) := by
        rw [← sum_nonEdgeN_eq_nonEdgeLoad, ← mul_add, ← mul_add, ← sum_union hdisj]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hu_pos k).le) (hu_pos j).le)
          (by linarith)
      linarith
    have htot := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul] at htot
    unfold outLoad
    linarith
  constructor
  · intro i
    have hO_ne : (outN D i).Nonempty := by
      by_contra hemp
      have h0 := hout_pos i
      rw [outLoad, not_nonempty_iff_eq_empty.mp hemp, sum_empty] at h0
      linarith
    obtain ⟨j₀, hj₀⟩ := hO_ne
    have hS_pos : 0 < ∑ j ∈ outN D i, (u j) ^ 2 :=
      sum_pos (fun j _ => sq_pos_of_pos (hu_pos j)) ⟨j₀, hj₀⟩
    have hE1_nn : 0 ≤ ∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k :=
      sum_nonneg fun j _ => mul_nonneg (hu_pos j).le (sum_nonneg fun k _ => (hu_pos k).le)
    have hE2_nn : 0 ≤ ∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k :=
      sum_nonneg fun j _ => mul_nonneg (hu_pos j).le (sum_nonneg fun k _ => (hu_pos k).le)
    have hstrict : (1 - s) * u i * outLoad D u i + ((3 - 2 * s) / 2) * (outLoad D u i) ^ 2 <
        (3 - s) * outLoad D u i * nonEdgeLoad D u i := by
      nlinarith [hrow_le i, hS_pos, hE1_nn, hE2_nn, hs0]
    have hO := hout_pos i
    nlinarith
  · have hterm : ∀ i : V,
        2 * (1 - s) * (u i) ^ 2 + (3 - 2 * s) * (u i * outLoad D u i) +
          u i * ((∑ j ∈ outN D i, (u j) ^ 2) +
            3 * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
            2 * s * (∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k)) / outLoad D u i ≤
        2 * (3 - s) * (u i * nonEdgeLoad D u i) := by
      intro i
      have hO := hout_pos i
      have hdiv : ((1 - s) * u i * outLoad D u i +
          ((3 - 2 * s) / 2) * (outLoad D u i) ^ 2 +
          (1 / 2 : ℝ) * (∑ j ∈ outN D i, (u j) ^ 2) +
          (3 / 2 : ℝ) * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
          s * (∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k)) * (2 * u i / outLoad D u i) ≤
          ((3 - s) * outLoad D u i * nonEdgeLoad D u i) * (2 * u i / outLoad D u i) :=
        mul_le_mul_of_nonneg_right (hrow_le i) (div_nonneg (by linarith [hu_pos i]) hO.le)
      have hl : ((1 - s) * u i * outLoad D u i +
          ((3 - 2 * s) / 2) * (outLoad D u i) ^ 2 +
          (1 / 2 : ℝ) * (∑ j ∈ outN D i, (u j) ^ 2) +
          (3 / 2 : ℝ) * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
          s * (∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k)) * (2 * u i / outLoad D u i) =
          2 * (1 - s) * (u i) ^ 2 + (3 - 2 * s) * (u i * outLoad D u i) +
          u i * ((∑ j ∈ outN D i, (u j) ^ 2) +
            3 * (∑ j ∈ outN D i, u j * ∑ k ∈ outN D i ∩ nonEdgeN D j, u k) +
            2 * s * (∑ j ∈ outN D i, u j * ∑ k ∈ inN D i ∩ nonEdgeN D j, u k)) / outLoad D u i := by
        field_simp [hO.ne']; ring
      have hr : ((3 - s) * outLoad D u i * nonEdgeLoad D u i) * (2 * u i / outLoad D u i) =
          2 * (3 - s) * (u i * nonEdgeLoad D u i) := by
        field_simp [hO.ne']
      linarith
    have hsum_le := sum_le_sum fun i (_ : i ∈ univ) => hterm i
    simp only [sum_add_distrib, ← mul_sum] at hsum_le
    have hu_sym : ∑ i : V, u i * outLoad D u i = ∑ i : V, u i * inLoad D u i := by
      have h0 := dotProduct_turnMat_self (D := D) u
      simp only [dotProduct, turnMat_mulVec_apply, mul_sub, sum_sub_distrib] at h0
      linarith
    have hu_A : 3 * (∑ i : V, u i * outLoad D u i) = 1 - ∑ i : V, (u i) ^ 2 := by
      have h0 : ∑ i : V, u i * (pencilMat D s *ᵥ u) i = 0 := by simp [hu_null]
      have h1 : ∑ i : V, u i * (pencilMat D s *ᵥ u) i =
          (∑ i : V, (u i) ^ 2) + (3 - s) * (∑ i : V, u i * outLoad D u i) +
          s * (∑ i : V, u i * inLoad D u i) - 1 := by
        have hpt : ∀ i : V, u i * (pencilMat D s *ᵥ u) i =
            (u i) ^ 2 + (3 - s) * (u i * outLoad D u i) + s * (u i * inLoad D u i) - u i := fun i => by
          rw [pencilMat_mulVec_apply, hu_sum]; ring
        rw [sum_congr rfl fun i _ => hpt i]
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hu_sum]
      rw [← hu_sym] at h1
      have h3s : (3 - s) * (∑ i : V, u i * outLoad D u i) + s * (∑ i : V, u i * outLoad D u i) =
          3 * (∑ i : V, u i * outLoad D u i) := by ring
      linarith
    have hu_E : ∑ i : V, u i * nonEdgeLoad D u i = ∑ i : V, u i * outLoad D u i := by
      have htot : (∑ i : V, (u i) ^ 2) + (∑ i : V, u i * outLoad D u i) +
          (∑ i : V, u i * inLoad D u i) + (∑ i : V, u i * nonEdgeLoad D u i) = 1 := by
        have hpt : ∀ i : V, (u i) ^ 2 + u i * outLoad D u i + u i * inLoad D u i +
            u i * nonEdgeLoad D u i = u i := fun i => by
          have hp := vertex_partition_2free_sp hf2 u i
          rw [hu_sum] at hp
          have hm := congrArg (u i * ·) hp
          linarith [show u i * (u i + outLoad D u i + inLoad D u i + nonEdgeLoad D u i) =
            (u i) ^ 2 + u i * outLoad D u i + u i * inLoad D u i + u i * nonEdgeLoad D u i by ring]
        have hsum1 : ∑ i : V, ((u i) ^ 2 + u i * outLoad D u i + u i * inLoad D u i +
            u i * nonEdgeLoad D u i) = ∑ i : V, u i := sum_congr rfl fun i _ => hpt i
        simp only [sum_add_distrib, hu_sum] at hsum1
        exact hsum1
      linarith
    have hcomb : 2 * (3 - s) * (∑ i : V, u i * nonEdgeLoad D u i) -
        (3 - 2 * s) * (∑ i : V, u i * outLoad D u i) =
        3 * (∑ i : V, u i * outLoad D u i) := by rw [hu_E]; ring
    have hsq_lin : 2 * (1 - s) * (∑ i : V, (u i) ^ 2) + (∑ i : V, (u i) ^ 2) =
        (3 - 2 * s) * (∑ i : V, (u i) ^ 2) := by ring
    linarith [hsum_le, hu_A, hcomb, hsq_lin]

/-- Helper: restricting `M_s u = 0` to any subset `S` expresses `(M_s(D[S]) u|_S) i` via outside `S`. -/
lemma restrict_pencilMat_of_null (hf2 : IsQFree D 2) {s : ℝ} {u : V → ℝ}
    (hu_null : pencilMat D s *ᵥ u = 0) (S : Finset V) (i : S) :
    (pencilMat (fun x y : S => D x.1 y.1) s *ᵥ (fun x : S => u x.1)) i =
      (∑ j ∈ nonEdgeN D i.1 \ S, u j) + (1 - s) * (∑ j ∈ inN D i.1 \ S, u j) -
      (2 - s) * (∑ j ∈ outN D i.1 \ S, u j) := by
  have h0 : (pencilMat D s *ᵥ u) i.1 = 0 := congrFun hu_null i.1
  rw [pencilMat_mulVec_apply] at h0 ⊢
  have hpart := vertex_partition_2free_sp hf2 u i.1
  have hout : outLoad (fun x y : S => D x.1 y.1) (fun x : S => u x.1) i =
      outLoad D u i.1 - ∑ j ∈ outN D i.1 \ S, u j := by
    unfold outLoad outN
    have h2 : (∑ x ∈ univ.filter (fun y : S => D i.1 y.1), u x.1) =
        ∑ j ∈ univ.filter (fun j => j ∈ S ∧ D i.1 j), u j := by
      rw [sum_filter, sum_coe_sort S (fun j => if D i.1 j then u j else 0),
        ← sum_filter, show S.filter (fun j => D i.1 j) = univ.filter (fun j => j ∈ S ∧ D i.1 j) by
          ext j; simp]
    rw [h2]
    have h3 := sum_inter_add_sum_sdiff (univ.filter (D i.1 ·)) S u
    have h4 : univ.filter (D i.1 ·) ∩ S = univ.filter (fun j => j ∈ S ∧ D i.1 j) := by
      ext j; simp [and_comm]
    rw [h4] at h3
    linarith
  have hin : inLoad (fun x y : S => D x.1 y.1) (fun x : S => u x.1) i =
      inLoad D u i.1 - ∑ j ∈ inN D i.1 \ S, u j := by
    unfold inLoad inN
    have h2 : (∑ x ∈ univ.filter (fun y : S => D y.1 i.1), u x.1) =
        ∑ j ∈ univ.filter (fun j => j ∈ S ∧ D j i.1), u j := by
      rw [sum_filter, sum_coe_sort S (fun j => if D j i.1 then u j else 0),
        ← sum_filter, show S.filter (fun j => D j i.1) = univ.filter (fun j => j ∈ S ∧ D j i.1) by
          ext j; simp]
    rw [h2]
    have h3 := sum_inter_add_sum_sdiff (univ.filter (D · i.1)) S u
    have h4 : univ.filter (D · i.1) ∩ S = univ.filter (fun j => j ∈ S ∧ D j i.1) := by
      ext j; simp [and_comm]
    rw [h4] at h3
    linarith
  have hsum : (∑ x : S, u x.1) = (∑ j : V, u j) -
      ((∑ j ∈ outN D i.1 \ S, u j) + (∑ j ∈ inN D i.1 \ S, u j) + (∑ j ∈ nonEdgeN D i.1 \ S, u j)) := by
    have hS : (∑ x : S, u x.1) = ∑ j ∈ S, u j := sum_coe_sort S u
    rw [hS]
    have hcomp := sum_inter_add_sum_sdiff (univ : Finset V) S u
    rw [univ_inter] at hcomp
    have hdisj1 : Disjoint (outN D i.1 \ S) (inN D i.1 \ S) :=
      disjoint_left.mpr fun j hj1 hj2 =>
        isQFree_asym le_rfl hf2 (mem_outN.mp (mem_sdiff.mp hj1).1) (mem_inN.mp (mem_sdiff.mp hj2).1)
    have hdisj2 : Disjoint ((outN D i.1 \ S) ∪ (inN D i.1 \ S)) (nonEdgeN D i.1 \ S) := by
      refine disjoint_left.mpr fun j hj1 hj2 => ?_
      have hne := mem_nonEdgeN.mp (mem_sdiff.mp hj2).1
      rcases mem_union.mp hj1 with h | h
      · exact hne.2.1 (mem_outN.mp (mem_sdiff.mp h).1)
      · exact hne.2.2 (mem_inN.mp (mem_sdiff.mp h).1)
    have hunion : (outN D i.1 \ S) ∪ (inN D i.1 \ S) ∪ (nonEdgeN D i.1 \ S) = univ \ S := by
      ext j
      simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_outN, mem_inN, mem_nonEdgeN]
      constructor
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
      · intro hjS
        have hji : j ≠ i.1 := fun h => hjS (h ▸ i.2)
        by_cases h1 : D i.1 j
        · exact Or.inl (Or.inl ⟨h1, hjS⟩)
        by_cases h2 : D j i.1
        · exact Or.inl (Or.inr ⟨h2, hjS⟩)
        exact Or.inr ⟨⟨hji, h1, h2⟩, hjS⟩
    rw [← sum_union hdisj1, ← sum_union hdisj2, hunion]
    linarith
  rw [hout, hin, hsum]
  linarith

/-- **Theorem T11c (Sharpened `D[O_i]` Floor & `(4 - 3 s) ‖u‖₂² ≤ 1` for ALL `0 ≤ s < 1`):**
Whenever no strictly smaller 3-free digraph is live at `s ∈ [0, 1)` (`F.least`), restricting `u`
to `D[O_i]` gives `(1 - s) u_i + (2 - s) u(O_i) ≤ (3 - s) u(E_i)` for every `i ∈ V` and
`(4 - 3 s) ‖u‖₂² ≤ 1` (hence `‖u‖₂² ≤ 1/4` at `s = 0`). -/
theorem outN_sub_floor_and_l2_bound (hf3 : IsQFree D 3) (hcard : 2 ≤ Fintype.card V)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hleast_s : ∀ (U : Type u) [Fintype U] [DecidableEq U] [Nonempty U],
      Fintype.card U < Fintype.card V → ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ∀ w : U → ℝ, (∀ i, 0 < w i) → ∃ i, (pencilMat G s *ᵥ w) i ≤ 0)
    {u : V → ℝ} (hu_pos : ∀ i, 0 < u i) (hu_sum : ∑ i, u i = 1)
    (hu_null : pencilMat D s *ᵥ u = 0) :
    (∀ i : V, (1 - s) * u i + (2 - s) * outLoad D u i ≤ (3 - s) * nonEdgeLoad D u i) ∧
    (4 - 3 * s) * (∑ i : V, (u i) ^ 2) ≤ 1 := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  have hrow : ∀ i : V, (1 - s) * u i + (2 - s) * outLoad D u i ≤ (3 - s) * nonEdgeLoad D u i := by
    intro i
    have hi0 : (pencilMat D s *ᵥ u) i = 0 := congrFun hu_null i
    rw [pencilMat_mulVec_apply, hu_sum] at hi0
    have hpart := vertex_partition_2free_sp hf2 u i
    rw [hu_sum] at hpart
    have hO_pos : 0 < outLoad D u i := by
      have hlt_tot : u i < 1 := by
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨b, hb⟩ := exists_ne i
        have h1 : u i + u b ≤ ∑ j : V, u j := by
          rw [← sum_pair (Ne.symm hb)]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (hu_pos j).le
        linarith [hu_pos b, hu_sum]
      have hI_nn : 0 ≤ inLoad D u i := sum_nonneg fun j _ => (hu_pos j).le
      have hE_nn : 0 ≤ nonEdgeLoad D u i := by
        rw [← sum_nonEdgeN_eq_nonEdgeLoad]; exact sum_nonneg fun j _ => (hu_pos j).le
      have hrel : (2 - s) * outLoad D u i = (1 - s) * inLoad D u i + nonEdgeLoad D u i := by linarith
      have hsum_pos : 0 < (1 - s) * (outLoad D u i + inLoad D u i + nonEdgeLoad D u i) :=
        mul_pos (by linarith) (by linarith)
      have hmulE : 0 ≤ s * nonEdgeLoad D u i := mul_nonneg hs0 hE_nn
      have h32 : (3 - 2 * s) * outLoad D u i =
          (1 - s) * (outLoad D u i + inLoad D u i + nonEdgeLoad D u i) + s * nonEdgeLoad D u i := by
        linarith [show (3 - 2 * s) * outLoad D u i = (2 - s) * outLoad D u i + (1 - s) * outLoad D u i by ring]
      have hpos32 : 0 < (3 - 2 * s) * outLoad D u i := by linarith
      by_contra hle; push Not at hle
      have : (3 - 2 * s) * outLoad D u i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    obtain ⟨j₀, hj₀⟩ : (outN D i).Nonempty := by
      by_contra hemp
      rw [outLoad, not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hO_pos
      linarith
    let S := outN D i
    have hi_not : i ∉ S := fun h => isQFree_irrefl (by decide) hf3 i (mem_outN.mp h)
    have hS_lt : Fintype.card S < Fintype.card V := by
      rw [Fintype.card_coe]; exact card_lt_univ_of_notMem hi_not
    let _ : Nonempty S := ⟨⟨j₀, hj₀⟩⟩
    obtain ⟨j, hj_le⟩ := hleast_s S hS_lt (fun x y : S => D x.1 y.1)
      (isQFree_subtype hf3 (· ∈ S)) (fun x : S => u x.1) (fun x => hu_pos x.1)
    rw [restrict_pencilMat_of_null hf2 hu_null S j] at hj_le
    have hOj_eq : outN D j.1 \ S = outN D j.1 ∩ nonEdgeN D i := by
      ext k
      simp only [mem_sdiff, mem_inter, S, mem_outN, mem_nonEdgeN]
      constructor
      · rintro ⟨hjk, hnik⟩
        refine ⟨hjk, fun hki => isQFree_asym (by decide) hf3 (mem_outN.mp j.2) (hki ▸ hjk),
          hnik, fun hki => isQFree_no_tri le_rfl hf3 (mem_outN.mp j.2) hjk hki⟩
      · rintro ⟨hjk, _, hnik, _⟩; exact ⟨hjk, hnik⟩
    have htot_out : (∑ k ∈ nonEdgeN D j.1 \ S, u k) + (∑ k ∈ inN D j.1 \ S, u k) +
        (∑ k ∈ outN D j.1 \ S, u k) = 1 - outLoad D u i := by
      have hd1 : Disjoint (nonEdgeN D j.1 \ S) (inN D j.1 \ S) :=
        disjoint_left.mpr fun k hk1 hk2 =>
          (mem_nonEdgeN.mp (mem_sdiff.mp hk1).1).2.2 (mem_inN.mp (mem_sdiff.mp hk2).1)
      have hd2 : Disjoint ((nonEdgeN D j.1 \ S) ∪ (inN D j.1 \ S)) (outN D j.1 \ S) := by
        refine disjoint_left.mpr fun k hk1 hk2 => ?_
        have hjk := mem_outN.mp (mem_sdiff.mp hk2).1
        rcases mem_union.mp hk1 with h | h
        · exact (mem_nonEdgeN.mp (mem_sdiff.mp h).1).2.1 hjk
        · exact isQFree_asym (by decide) hf3 hjk (mem_inN.mp (mem_sdiff.mp h).1)
      have hunion : (nonEdgeN D j.1 \ S) ∪ (inN D j.1 \ S) ∪ (outN D j.1 \ S) = univ \ S := by
        ext k
        simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_outN, mem_inN, mem_nonEdgeN]
        constructor
        · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
        · intro hkS
          have hkj : k ≠ j.1 := fun h => hkS (h ▸ j.2)
          by_cases h1 : D j.1 k
          · exact Or.inr ⟨h1, hkS⟩
          by_cases h2 : D k j.1
          · exact Or.inl (Or.inr ⟨h2, hkS⟩)
          exact Or.inl (Or.inl ⟨⟨hkj, h1, h2⟩, hkS⟩)
      rw [← sum_union hd1, ← sum_union hd2, hunion]
      have hcomp := sum_inter_add_sum_sdiff (univ : Finset V) S u
      rw [univ_inter] at hcomp
      unfold outLoad
      linarith
    have hne_nn : 0 ≤ ∑ k ∈ nonEdgeN D j.1 \ S, u k := sum_nonneg fun k _ => (hu_pos k).le
    have hsub_E : ∑ k ∈ outN D j.1 ∩ nonEdgeN D i, u k ≤ nonEdgeLoad D u i := by
      rw [← sum_nonEdgeN_eq_nonEdgeLoad]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun k _ _ => (hu_pos k).le
    rw [hOj_eq] at hj_le htot_out
    have h1 : (1 - s) * (1 - outLoad D u i) ≤ (3 - 2 * s) * (∑ k ∈ outN D j.1 ∩ nonEdgeN D i, u k) := by
      have hmul : 0 ≤ s * (∑ k ∈ nonEdgeN D j.1 \ S, u k) := mul_nonneg hs0 hne_nn
      have hsub1 : (1 - s) * ((∑ k ∈ nonEdgeN D j.1 \ S, u k) + (∑ k ∈ inN D j.1 \ S, u k) +
          (∑ k ∈ outN D j.1 ∩ nonEdgeN D i, u k)) = (1 - s) * (1 - outLoad D u i) :=
        congrArg ((1 - s) * ·) htot_out
      linarith
    have h2 : (3 - 2 * s) * (∑ k ∈ outN D j.1 ∩ nonEdgeN D i, u k) ≤ (3 - 2 * s) * nonEdgeLoad D u i :=
      mul_le_mul_of_nonneg_left hsub_E (by linarith)
    have h3 : (1 - s) * (1 - outLoad D u i) =
        (1 - s) * u i + (1 - s) * inLoad D u i + (1 - s) * nonEdgeLoad D u i := by
      have : 1 - outLoad D u i = u i + inLoad D u i + nonEdgeLoad D u i := by linarith
      rw [this]; ring
    have h4 : (1 - s) * inLoad D u i = (2 - s) * outLoad D u i - nonEdgeLoad D u i := by
      linarith
    linarith
  refine ⟨hrow, ?_⟩
  have hsum_le := sum_le_sum fun i (_ : i ∈ univ) =>
    mul_le_mul_of_nonneg_left (hrow i) (hu_pos i).le
  have hlhs : (∑ i : V, u i * ((1 - s) * u i + (2 - s) * outLoad D u i)) =
      (1 - s) * (∑ i : V, (u i) ^ 2) + (2 - s) * (∑ i : V, u i * outLoad D u i) := by
    have h1 : ∀ i : V, u i * ((1 - s) * u i + (2 - s) * outLoad D u i) =
        (1 - s) * (u i) ^ 2 + (2 - s) * (u i * outLoad D u i) := fun i => by ring
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hrhs : (∑ i : V, u i * ((3 - s) * nonEdgeLoad D u i)) =
      (3 - s) * (∑ i : V, u i * nonEdgeLoad D u i) := by
    have h1 : ∀ i : V, u i * ((3 - s) * nonEdgeLoad D u i) =
        (3 - s) * (u i * nonEdgeLoad D u i) := fun i => by ring
    rw [sum_congr rfl fun i _ => h1 i, ← mul_sum]
  rw [hlhs, hrhs] at hsum_le
  have hu_sym : ∑ i : V, u i * outLoad D u i = ∑ i : V, u i * inLoad D u i := by
    have h0 := dotProduct_turnMat_self (D := D) u
    simp only [dotProduct, turnMat_mulVec_apply, mul_sub, sum_sub_distrib] at h0
    linarith
  have hu_A : 3 * (∑ i : V, u i * outLoad D u i) = 1 - ∑ i : V, (u i) ^ 2 := by
    have h0 : ∑ i : V, u i * (pencilMat D s *ᵥ u) i = 0 := by simp [hu_null]
    have h1 : ∑ i : V, u i * (pencilMat D s *ᵥ u) i =
        (∑ i : V, (u i) ^ 2) + (3 - s) * (∑ i : V, u i * outLoad D u i) +
        s * (∑ i : V, u i * inLoad D u i) - 1 := by
      have hpt : ∀ i : V, u i * (pencilMat D s *ᵥ u) i =
          (u i) ^ 2 + (3 - s) * (u i * outLoad D u i) + s * (u i * inLoad D u i) - u i := fun i => by
        rw [pencilMat_mulVec_apply, hu_sum]; ring
      rw [sum_congr rfl fun i _ => hpt i]
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hu_sum]
    rw [← hu_sym] at h1
    have h3s : (3 - s) * (∑ i : V, u i * outLoad D u i) + s * (∑ i : V, u i * outLoad D u i) =
        3 * (∑ i : V, u i * outLoad D u i) := by ring
    linarith
  have hu_E : ∑ i : V, u i * nonEdgeLoad D u i = ∑ i : V, u i * outLoad D u i := by
    have htot : (∑ i : V, (u i) ^ 2) + (∑ i : V, u i * outLoad D u i) +
        (∑ i : V, u i * inLoad D u i) + (∑ i : V, u i * nonEdgeLoad D u i) = 1 := by
      have hpt : ∀ i : V, (u i) ^ 2 + u i * outLoad D u i + u i * inLoad D u i +
          u i * nonEdgeLoad D u i = u i := fun i => by
        have hp := vertex_partition_2free_sp hf2 u i
        rw [hu_sum] at hp
        have hm := congrArg (u i * ·) hp
        linarith [show u i * (u i + outLoad D u i + inLoad D u i + nonEdgeLoad D u i) =
          (u i) ^ 2 + u i * outLoad D u i + u i * inLoad D u i + u i * nonEdgeLoad D u i by ring]
      have hsum1 : ∑ i : V, ((u i) ^ 2 + u i * outLoad D u i + u i * inLoad D u i +
          u i * nonEdgeLoad D u i) = ∑ i : V, u i := sum_congr rfl fun i _ => hpt i
      simp only [sum_add_distrib, hu_sum] at hsum1
      exact hsum1
    linarith
  have hcomb : (3 - s) * (∑ i : V, u i * nonEdgeLoad D u i) -
      (2 - s) * (∑ i : V, u i * outLoad D u i) =
      ∑ i : V, u i * outLoad D u i := by rw [hu_E]; ring
  have hlin : (4 - 3 * s) * (∑ i : V, (u i) ^ 2) =
      3 * (1 - s) * (∑ i : V, (u i) ^ 2) + (∑ i : V, (u i) ^ 2) := by ring
  linarith

/-! ### Part 3: Universal Maximal 3-Free One-Sided Merge & Contraction Obstructions (T1, T2, T6, T12) -/

/-- Contracted vertex type replacing `X : Finset V` by a single vertex `none`. -/
abbrev MergeV (X : Finset V) := Option {v : V // v ∉ X}

/-- Maximal 3-free one-sided merge of `X` into `none`:
- `I_G(none) = ⋃_{x ∈ X} (I_x \ X)`
- `O_G(none) = {z ∉ X ∪ I_G(none) : O_z ∩ I_G(none) = ∅}` (containing `⋂_{x ∈ X} (O_x \ X)`). -/
def oneSidedMerge (D : V → V → Prop) (X : Finset V) : MergeV X → MergeV X → Prop
  | .some y, .some z => D y.1 z.1
  | .some y, .none => ∃ x ∈ X, D y.1 x
  | .none, .some z => (∀ x ∈ X, ¬D z.1 x) ∧ ∀ w : V, w ∉ X → D z.1 w → ∀ x ∈ X, ¬D w x
  | .none, .none => False

instance instDecidableOneSidedMerge (X : Finset V) : DecidableRel (oneSidedMerge D X) := by
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact isFalse id
    | some z => unfold oneSidedMerge; infer_instance
  | some y =>
    cases b with
    | none => unfold oneSidedMerge; infer_instance
    | some z => unfold oneSidedMerge; infer_instance

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma mem_oneSidedMerge_of_common_out (hf3 : IsQFree D 3) {X : Finset V}
    {z : {v : V // v ∉ X}} (hall : ∀ x ∈ X, D x z.1) :
    oneSidedMerge D X .none (.some z) :=
  ⟨fun x hx hzx => isQFree_asym (by decide) hf3 (hall x hx) hzx,
    fun w _ hzw x hx hwx => isQFree_no_tri le_rfl hf3 (hall x hx) hzw hwx⟩

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
/-- **Universal Maximal 3-Free One-Sided Merge:**
Contracting ANY subset `X ⊆ V` via `oneSidedMerge D X` is unconditionally 3-free. -/
theorem oneSidedMerge_isQFree3 (hf3 : IsQFree D 3) (X : Finset V) :
    IsQFree (oneSidedMerge D X) 3 := by
  intro k hk1 hk3 a hwalk
  have h1 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h1 with rfl | rfl | rfl
  · obtain ⟨b, hab, hba⟩ := hwalk
    subst b
    cases a with
    | none => exact hab
    | some y => exact isQFree_irrefl (by decide) hf3 y.1 hab
  · obtain ⟨b, hab, c, hbc, hca⟩ := hwalk
    subst c
    cases a with
    | none =>
      cases b with
      | none => exact hab
      | some z => obtain ⟨x, hx, hzx⟩ := hbc; exact hab.1 x hx hzx
    | some y =>
      cases b with
      | none => obtain ⟨x, hx, hyx⟩ := hab; exact hbc.1 x hx hyx
      | some z => exact isQFree_asym (by decide) hf3 hab hbc
  · obtain ⟨b, hab, c, hbc, d, hcd, hda⟩ := hwalk
    subst d
    cases a with
    | none =>
      cases b with
      | none => exact hab
      | some z =>
        cases c with
        | none => obtain ⟨x, hx, hzx⟩ := hbc; exact hab.1 x hx hzx
        | some w => obtain ⟨x, hx, hwx⟩ := hcd; exact hab.2 w.1 w.2 hbc x hx hwx
    | some y =>
      cases b with
      | none =>
        cases c with
        | none => exact hbc
        | some z => obtain ⟨x, hx, hyx⟩ := hab; exact hbc.2 y.1 y.2 hcd x hx hyx
      | some z =>
        cases c with
        | none => obtain ⟨x, hx, hzx⟩ := hbc; exact hcd.2 z.1 z.2 hab x hx hzx
        | some w => exact isQFree_no_tri le_rfl hf3 hab hbc hcd

lemma card_mergeV_lt {X : Finset V} (hX : 2 ≤ X.card) :
    Fintype.card (MergeV X) < Fintype.card V := by
  have hle : X.card ≤ Fintype.card V := card_le_univ X
  have hsub : Fintype.card {v : V // v ∉ X} = Fintype.card V - X.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Fintype.card_option, hsub]
  omega

/-- Pure `ZMod 3` positivity (`RowBalance.shift_pos` standalone):
if `x ≥ 0`, `∑ x = 1`, and `x_i + 3 x(O_i) = 1` for all `i`, then `0 < x_k` for all `k`. -/
theorem shift_pos_mod3 {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hflat : ∀ i, x i + 3 * outLoad D x i = 1) (k : V) : 0 < x k := by
  by_contra hno
  push Not at hno
  have hxk : x k = 0 := le_antisymm hno (hx_nn k)
  let Mz : Matrix V V ℤ := Matrix.of fun i j =>
    (if i = j then (1 : ℤ) else 0) +
      3 * ((if D i j then 1 else 0) - (if D k j then 1 else 0))
  have hmod : (Int.castRingHom (ZMod 3)).mapMatrix Mz = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Mz, Matrix.of_apply,
      Matrix.one_apply]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, add_zero]
  have hdet_mod : ((Mz.det : ℤ) : ZMod 3) = 1 := by
    have h1 := RingHom.map_det (Int.castRingHom (ZMod 3)) Mz
    rw [hmod, Matrix.det_one] at h1
    exact h1
  have hdet_ne : Mz.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hdet_mod
    exact (by decide : (0 : ZMod 3) ≠ 1) hdet_mod
  let MR : Matrix V V ℝ := (Int.castRingHom ℝ).mapMatrix Mz
  have hunit : IsUnit MR := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
    rw [← RingHom.map_det (Int.castRingHom ℝ) Mz]
    exact Int.cast_ne_zero.mpr hdet_ne
  have hmul : MR *ᵥ x = 0 := by
    ext i
    simp only [MR, RingHom.mapMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      eq_intCast, Mz, Matrix.of_apply, Pi.zero_apply]
    have h1 : (∑ j : V, (((if i = j then (1 : ℤ) else 0) +
        3 * ((if D i j then 1 else 0) - (if D k j then 1 else 0)) : ℤ) : ℝ) * x j) =
        (∑ j : V, if i = j then x j else 0) +
        3 * ((∑ j : V, if D i j then x j else 0) - ∑ j : V, if D k j then x j else 0) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      split_ifs <;> ring
    rw [h1]
    have hdiag : (∑ j : V, if i = j then x j else 0) = x i := by simp
    have hoi : (∑ j : V, if D i j then x j else 0) = outLoad D x i := by
      unfold outLoad outN; rw [sum_filter]
    have hok : (∑ j : V, if D k j then x j else 0) = outLoad D x k := by
      unfold outLoad outN; rw [sum_filter]
    rw [hdiag, hoi, hok]
    linarith [hflat i, hflat k, hxk]
  have hx0 : x = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    (hmul.trans (Matrix.mulVec_zero _).symm)
  simp [hx0] at hx_sum

/-- Helper: on a smaller order with no `r = 0` live 3-free digraph, Farkas + `shift_pos_mod3`
forces every positive weak solution `M₀ w ≥ 0` to satisfy `M₀ w = 0` identically. -/
lemma zero_weak_forces_eq_zero {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    {G : U → U → Prop} [DecidableRel G]
    (hno : ∀ z : U → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i = 1) → ∃ i, (pencilMat G 0 *ᵥ z) i ≤ 0)
    {w : U → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_ge : ∀ i, 0 ≤ (pencilMat G 0 *ᵥ w) i) :
    pencilMat G 0 *ᵥ w = 0 := by
  let M : U → U → ℝ := fun i j => -(pencilMat G 0 i j)
  have hnobad : ¬∃ z ∈ BR.FiniteDual.simplex (V := U), ∀ i, row M z i < 0 := by
    rintro ⟨z, hz, hlt⟩
    obtain ⟨i, hi⟩ := hno z hz.1 hz.2
    have hri : row M z i = -(pencilMat G 0 *ᵥ z) i := by
      unfold row M
      simp only [Matrix.mulVec, dotProduct, neg_mul, sum_neg_distrib]
    linarith [hlt i]
  obtain ⟨q, hq, hcol⟩ := fair_of_no_bad M hnobad
  have hqM : ∀ j : U, (q ᵥ* pencilMat G 0) j ≤ 0 := fun j => by
    have hc := hcol j
    have heq : col M q j = -(q ᵥ* pencilMat G 0) j := by
      unfold col M
      simp only [Matrix.vecMul, dotProduct, mul_neg, sum_neg_distrib]
    linarith
  have hdot_le : q ⬝ᵥ (pencilMat G 0 *ᵥ w) ≤ 0 := by
    rw [Matrix.dotProduct_mulVec]
    exact sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hqM j) (hw_pos j).le
  have hdot_ge : 0 ≤ q ⬝ᵥ (pencilMat G 0 *ᵥ w) :=
    sum_nonneg fun i _ => mul_nonneg (hq.1 i) (hw_ge i)
  have hdot0 : q ⬝ᵥ (pencilMat G 0 *ᵥ w) = 0 := le_antisymm hdot_le hdot_ge
  have hqM0 : ∀ j : U, (q ᵥ* pencilMat G 0) j = 0 := by
    rw [Matrix.dotProduct_mulVec] at hdot0
    have hnn : ∀ j ∈ (univ : Finset U), 0 ≤ -((q ᵥ* pencilMat G 0) j * w j) :=
      fun j _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hqM j) (hw_pos j).le)
    have hsum0 : ∑ j : U, -((q ᵥ* pencilMat G 0) j * w j) = 0 := by
      rw [sum_neg_distrib]; exact neg_eq_zero.mpr hdot0
    intro j
    have hj := neg_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp hsum0 j (mem_univ j))
    exact (mul_eq_zero.mp hj).resolve_right (hw_pos j).ne'
  have hq_flat : ∀ j : U, q j + 3 * outLoad (revAdj G) q j = 1 := fun j => by
    have hj := hqM0 j
    rw [vecMul_pencilMat_apply, hq.2] at hj
    have hin : outLoad (revAdj G) q j = inLoad G q j := rfl
    linarith
  have hq_pos : ∀ i : U, 0 < q i := shift_pos_mod3 (D := revAdj G) hq.1 hq.2 hq_flat
  have hnn2 : ∀ i ∈ (univ : Finset U), 0 ≤ q i * (pencilMat G 0 *ᵥ w) i :=
    fun i _ => mul_nonneg (hq.1 i) (hw_ge i)
  ext i
  have hi := (sum_eq_zero_iff_of_nonneg hnn2).mp hdot0 i (mem_univ i)
  exact (mul_eq_zero.mp hi).resolve_left (hq_pos i).ne'

/-- **Theorems T2 & T12 (Maximal 3-Free One-Sided `X`-Merge Bound at `s = 0`):**
If no strictly smaller 3-free digraph is live at `r = 0` and `M₀ u = 0` (`u > 0, ∑ u = 1`),
then for EVERY subset `X ⊆ V` with `|X| ≥ 2`, `u(X) + 3 u(O_G^{max}(X)) ≤ 1` (in particular
`u(X) + 3 u(⋂_{x ∈ X} (O_x \ X)) ≤ 1`). -/
theorem zero_merge_max_bound (hf3 : IsQFree D 3)
    (hleast0 : ∀ (U : Type u) [Fintype U] [DecidableEq U] [Nonempty U],
      Fintype.card U < Fintype.card V → ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ∀ z : U → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i = 1) →
      ∃ i, (pencilMat G 0 *ᵥ z) i ≤ 0)
    {u : V → ℝ} (hu_pos : ∀ i, 0 < u i) (hu_sum : ∑ i, u i = 1)
    (hu_null : pencilMat D 0 *ᵥ u = 0) {X : Finset V} (hX : 2 ≤ X.card) :
    (∑ x ∈ X, u x) + 3 * (∑ z ∈ univ.filter (fun z => z ∉ X ∧ (∀ x ∈ X, ¬D z x) ∧
      ∀ w : V, w ∉ X → D z w → ∀ x ∈ X, ¬D w x), u z) ≤ 1 := by
  let G := oneSidedMerge D X
  let w : MergeV X → ℝ := fun a => match a with
    | .none => ∑ x ∈ X, u x
    | .some y => u y.1
  have hw_pos : ∀ a : MergeV X, 0 < w a := fun a => by
    cases a with
    | none =>
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
      exact sum_pos (fun i _ => hu_pos i) ⟨x, hx⟩
    | some y => exact hu_pos y.1
  have hw_sum : ∑ a : MergeV X, w a = 1 := by
    rw [Fintype.sum_option]
    have hcomp : (∑ y : {v : V // v ∉ X}, u y.1) = ∑ v ∈ univ.filter (· ∉ X), u v := by
      rw [← sum_coe_sort (univ.filter (· ∉ X))]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v => by simp) _ _ fun _ => rfl
    rw [hcomp, ← hu_sum]
    have hsplit := sum_filter_add_sum_filter_not univ (fun v => v ∈ X) u
    have h1 : (∑ v ∈ univ.filter (· ∈ X), u v) = ∑ x ∈ X, u x := by
      rw [filter_mem_eq_inter, univ_inter]
    linarith
  have hw_some_ge : ∀ y : {v : V // v ∉ X}, 0 ≤ (pencilMat G 0 *ᵥ w) (.some y) := by
    intro y
    rw [pencilMat_mulVec_apply, hw_sum]
    have hy0 : (pencilMat D 0 *ᵥ u) y.1 = 0 := congrFun hu_null y.1
    rw [pencilMat_mulVec_apply, hu_sum] at hy0
    have hout_ge : outLoad D u y.1 ≤ outLoad G w (.some y) := by
      unfold outLoad outN
      rw [sum_filter, sum_filter, Fintype.sum_option]
      have hout_out : (∑ z : {v : V // v ∉ X}, if G (.some y) (.some z) then w (.some z) else 0) =
          ∑ v ∈ univ.filter (· ∉ X), if D y.1 v then u v else 0 := by
        rw [← sum_coe_sort (univ.filter (· ∉ X))]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v => by simp) _ _ fun _ => rfl
      rw [hout_out]
      have hsplit := sum_filter_add_sum_filter_not univ (fun v => v ∈ X) (fun v => if D y.1 v then u v else 0)
      have h1 : (∑ v ∈ univ.filter (· ∈ X), if D y.1 v then u v else 0) =
          ∑ x ∈ X, if D y.1 x then u x else 0 := by
        rw [filter_mem_eq_inter, univ_inter]
      have hinX : (∑ x ∈ X, if D y.1 x then u x else 0) ≤
          (if G (.some y) .none then ∑ x ∈ X, u x else 0) := by
        by_cases hex : ∃ x ∈ X, D y.1 x
        · have hG : G (.some y) .none := hex
          simp only [hG, ↓reduceIte]
          exact sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact (hu_pos x).le
        · have hG : ¬G (.some y) .none := hex
          simp only [hG, ↓reduceIte]
          have hz : (∑ x ∈ X, if D y.1 x then u x else 0) = 0 :=
            sum_eq_zero fun x hx => ite_eq_right fun h => (hex ⟨x, hx, h⟩).elim
          linarith
      linarith
    dsimp only [w]
    linarith
  have hout_c_eq : outLoad G w .none =
      ∑ z ∈ univ.filter (fun z => z ∉ X ∧ (∀ x ∈ X, ¬D z x) ∧
        ∀ w' : V, w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x), u z := by
    unfold outLoad outN
    rw [sum_filter, Fintype.sum_option, ite_eq_right (fun h : G .none .none => h.elim), zero_add]
    have hcomp : (∑ z : {v : V // v ∉ X}, if G .none (.some z) then u z.1 else 0) =
        ∑ z ∈ univ.filter (· ∉ X),
          if (∀ x ∈ X, ¬D z x) ∧ ∀ w', w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x then u z else 0 := by
      rw [← sum_coe_sort (univ.filter (· ∉ X))]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
    dsimp only [w]
    rw [hcomp, ← sum_filter]
    congr 1
    ext z
    simp
  by_contra hgt
  push Not at hgt
  have hwc_pos : 0 < (pencilMat G 0 *ᵥ w) .none := by
    rw [pencilMat_mulVec_apply, hw_sum, hout_c_eq]
    dsimp only [w]
    linarith
  have hw_ge : ∀ a : MergeV X, 0 ≤ (pencilMat G 0 *ᵥ w) a := fun a => by
    cases a with
    | none => exact hwc_pos.le
    | some y => exact hw_some_ge y
  have heq0 := zero_weak_forces_eq_zero
    (hleast0 (MergeV X) (card_mergeV_lt hX) G (oneSidedMerge_isQFree3 hf3 X)) hw_pos hw_ge
  have hc0 : (pencilMat G 0 *ᵥ w) .none = 0 := congrFun heq0 .none
  linarith

/-- **Theorem T1 (Strict Pair Incomparability at `s = 0`):**
On a `ShortReturnComplete` 3-free digraph at `s = 0` (`M₀ u = 0, vᵀ M₀ = 0, u, v > 0`,
no smaller `r = 0` live 3-free graph), EVERY pair `a ≠ b` satisfies
`u_a + u_b + 3 u((O_a ∩ O_b) \ {a, b}) < 1`, forcing `O_a ⊈ O_b` (and symmetrically `I_a ⊈ I_b`). -/
theorem zero_pair_strict_incomparable (hf3 : IsQFree D 3) (hsrc : ShortReturnComplete D 3)
    (hleast0 : ∀ (U : Type u) [Fintype U] [DecidableEq U] [Nonempty U],
      Fintype.card U < Fintype.card V → ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ∀ z : U → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i = 1) →
      ∃ i, (pencilMat G 0 *ᵥ z) i ≤ 0)
    {u v : V → ℝ} (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hu_sum : ∑ i, u i = 1) (hv_sum : ∑ i, v i = 1)
    (hu_null : pencilMat D 0 *ᵥ u = 0) (hv_null : v ᵥ* pencilMat D 0 = 0)
    {a b : V} (hab : a ≠ b) :
    u a + u b + 3 * (∑ z ∈ univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ D a z ∧ D b z), u z) < 1 ∧
    ¬(outN D a ⊆ outN D b) := by
  let X : Finset V := {a, b}
  have hXcard : X.card = 2 := card_pair hab
  have hmax := zero_merge_max_bound hf3 hleast0 hu_pos hu_sum hu_null (by omega : 2 ≤ X.card)
  have hsumX : ∑ x ∈ X, u x = u a + u b := sum_pair hab
  have hsub_O : univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ D a z ∧ D b z) ⊆
      univ.filter (fun z => z ∉ X ∧ (∀ x ∈ X, ¬D z x) ∧
        ∀ w' : V, w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x) := by
    intro z hz
    obtain ⟨hza, hzb, haz, hbz⟩ := by simpa [mem_filter] using hz
    have hzX : z ∉ X := by simp [X, hza, hzb]
    have hmem := mem_oneSidedMerge_of_common_out hf3 (X := X) (z := ⟨z, hzX⟩) fun x hx => by
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact mem_filter.mpr ⟨mem_univ _, hzX, hmem.1, hmem.2⟩
  have hle_sum : (∑ z ∈ univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ D a z ∧ D b z), u z) ≤
      ∑ z ∈ univ.filter (fun z => z ∉ X ∧ (∀ x ∈ X, ¬D z x) ∧
        ∀ w' : V, w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x), u z :=
    sum_le_sum_of_subset_of_nonneg hsub_O fun z _ _ => (hu_pos z).le
  have hle : u a + u b +
      3 * (∑ z ∈ univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ D a z ∧ D b z), u z) ≤ 1 := by
    rw [hsumX] at hmax; linarith
  have hlt : u a + u b +
      3 * (∑ z ∈ univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ D a z ∧ D b z), u z) < 1 := by
    refine lt_of_le_of_ne hle fun heq => ?_
    let G := oneSidedMerge D X
    let w : MergeV X → ℝ := fun p => match p with
      | .none => ∑ x ∈ X, u x
      | .some y => u y.1
    have hw_pos : ∀ p : MergeV X, 0 < w p := fun p => by
      cases p with
      | none => dsimp only [w]; rw [hsumX]; linarith [hu_pos a, hu_pos b]
      | some y => exact hu_pos y.1
    have hw_sum : ∑ p : MergeV X, w p = 1 := by
      rw [Fintype.sum_option]
      have hcomp : (∑ y : {v : V // v ∉ X}, u y.1) = ∑ z ∈ univ.filter (· ∉ X), u z := by
        rw [← sum_coe_sort (univ.filter (· ∉ X))]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
      rw [hcomp, ← hu_sum]
      have hsplit := sum_filter_add_sum_filter_not univ (fun z => z ∈ X) u
      have h1 : (∑ z ∈ univ.filter (· ∈ X), u z) = ∑ x ∈ X, u x := by
        rw [filter_mem_eq_inter, univ_inter]
      linarith
    have hout_c_eq : outLoad G w .none =
        ∑ z ∈ univ.filter (fun z => z ∉ X ∧ (∀ x ∈ X, ¬D z x) ∧
          ∀ w' : V, w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x), u z := by
      unfold outLoad outN
      rw [sum_filter, Fintype.sum_option, ite_eq_right (fun h : G .none .none => h.elim), zero_add]
      have hcomp : (∑ z : {v : V // v ∉ X}, if G .none (.some z) then u z.1 else 0) =
          ∑ z ∈ univ.filter (· ∉ X),
            if (∀ x ∈ X, ¬D z x) ∧ ∀ w', w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x then u z else 0 := by
        rw [← sum_coe_sort (univ.filter (· ∉ X))]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
      dsimp only [w]
      rw [hcomp, ← sum_filter]
      congr 1; ext z; simp
    have hw_some_ge : ∀ y : {v : V // v ∉ X}, 0 ≤ (pencilMat G 0 *ᵥ w) (.some y) := by
      intro y
      rw [pencilMat_mulVec_apply, hw_sum]
      have hy0 : (pencilMat D 0 *ᵥ u) y.1 = 0 := congrFun hu_null y.1
      rw [pencilMat_mulVec_apply, hu_sum] at hy0
      have hout_ge : outLoad D u y.1 ≤ outLoad G w (.some y) := by
        unfold outLoad outN
        rw [sum_filter, sum_filter, Fintype.sum_option]
        have hout_out : (∑ z : {v : V // v ∉ X}, if G (.some y) (.some z) then w (.some z) else 0) =
            ∑ z ∈ univ.filter (· ∉ X), if D y.1 z then u z else 0 := by
          rw [← sum_coe_sort (univ.filter (· ∉ X))]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
        rw [hout_out]
        have hsplit := sum_filter_add_sum_filter_not univ (fun z => z ∈ X) (fun z => if D y.1 z then u z else 0)
        have h1 : (∑ z ∈ univ.filter (· ∈ X), if D y.1 z then u z else 0) =
            ∑ x ∈ X, if D y.1 x then u x else 0 := by
          rw [filter_mem_eq_inter, univ_inter]
        have hinX : (∑ x ∈ X, if D y.1 x then u x else 0) ≤
            (if G (.some y) .none then ∑ x ∈ X, u x else 0) := by
          by_cases hex : ∃ x ∈ X, D y.1 x
          · have hG : G (.some y) .none := hex
            simp only [hG, ↓reduceIte]
            exact sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact (hu_pos x).le
          · have hG : ¬G (.some y) .none := hex
            simp only [hG, ↓reduceIte]
            have hz : (∑ x ∈ X, if D y.1 x then u x else 0) = 0 :=
              sum_eq_zero fun x hx => ite_eq_right fun h => (hex ⟨x, hx, h⟩).elim
            linarith
        linarith
      dsimp only [w]
      linarith
    have hw_ge : ∀ p : MergeV X, 0 ≤ (pencilMat G 0 *ᵥ w) p := fun p => by
      cases p with
      | none =>
        rw [pencilMat_mulVec_apply, hw_sum, hout_c_eq]
        dsimp only [w]; rw [hsumX]; linarith
      | some y => exact hw_some_ge y
    have heq0 := zero_weak_forces_eq_zero
      (hleast0 (MergeV X) (card_mergeV_lt (by omega : 2 ≤ X.card)) G (oneSidedMerge_isQFree3 hf3 X))
      hw_pos hw_ge
    have hsame_in : ∀ y : V, y ≠ a → y ≠ b → (D y a ↔ D y b) := by
      intro y hya hyb
      have hyX : y ∉ X := by simp [X, hya, hyb]
      have hyG : (pencilMat G 0 *ᵥ w) (.some ⟨y, hyX⟩) = 0 := congrFun heq0 (.some ⟨y, hyX⟩)
      have hyD : (pencilMat D 0 *ᵥ u) y = 0 := congrFun hu_null y
      rw [pencilMat_mulVec_apply, hw_sum] at hyG
      rw [pencilMat_mulVec_apply, hu_sum] at hyD
      have hout_eq : outLoad G w (.some ⟨y, hyX⟩) = outLoad D u y := by
        dsimp only [w] at hyG; linarith
      unfold outLoad outN at hout_eq
      rw [sum_filter, sum_filter, Fintype.sum_option] at hout_eq
      have hout_out : (∑ z : {v : V // v ∉ X}, if G (.some ⟨y, hyX⟩) (.some z) then w (.some z) else 0) =
          ∑ z ∈ univ.filter (· ∉ X), if D y z then u z else 0 := by
        rw [← sum_coe_sort (univ.filter (· ∉ X))]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
      rw [hout_out] at hout_eq
      have hsplit := sum_filter_add_sum_filter_not univ (fun z => z ∈ X) (fun z => if D y z then u z else 0)
      have h1 : (∑ z ∈ univ.filter (· ∈ X), if D y z then u z else 0) =
          (if D y a then u a else 0) + (if D y b then u b else 0) := by
        rw [filter_mem_eq_inter, univ_inter, sum_pair hab]
      have hinX_eq : (if G (.some ⟨y, hyX⟩) .none then u a + u b else 0) =
          (if D y a then u a else 0) + (if D y b then u b else 0) := by
        dsimp only [w] at hout_eq; rw [hsumX] at hout_eq; linarith
      constructor <;> intro h
      · by_contra hnb
        have hG : G (.some ⟨y, hyX⟩) .none := ⟨a, by simp [X], h⟩
        simp [hG, h, hnb] at hinX_eq
        linarith [hu_pos b]
      · by_contra hna
        have hG : G (.some ⟨y, hyX⟩) .none := ⟨b, by simp [X], h⟩
        simp [hG, hna, h] at hinX_eq
        linarith [hu_pos a]
    by_cases h1 : D a b
    · have hva : v a + 3 * inLoad D v a = 1 := by
        have h := congrFun hv_null a; rw [vecMul_pencilMat_apply, hv_sum, Pi.zero_apply] at h; linarith
      have hvb : v b + 3 * inLoad D v b = 1 := by
        have h := congrFun hv_null b; rw [vecMul_pencilMat_apply, hv_sum, Pi.zero_apply] at h; linarith
      have hin_rel : inLoad D v b = inLoad D v a + v a := by
        unfold inLoad inN
        rw [sum_filter, sum_filter]
        have hsub : (∑ y : V, if D y b then v y else 0) - (∑ y : V, if D y a then v y else 0) = v a := by
          rw [← sum_sub_distrib]
          have hpt : ∀ y : V, (if D y b then v y else 0) - (if D y a then v y else 0) =
              if y = a then v a else 0 := by
            intro y
            by_cases hya : y = a
            · subst hya; simp [h1, isQFree_irrefl (by decide) hf3 y]
            by_cases hyb : y = b
            · subst hyb; simp [hya, isQFree_irrefl (by decide) hf3 y, isQFree_asym (by decide) hf3 h1]
            simp [hya, hsame_in y hya hyb]
          rw [sum_congr rfl fun y _ => hpt y]
          simp
        linarith
      linarith [hv_pos a, hv_pos b]
    by_cases h2 : D b a
    · have hva : v a + 3 * inLoad D v a = 1 := by
        have h := congrFun hv_null a; rw [vecMul_pencilMat_apply, hv_sum, Pi.zero_apply] at h; linarith
      have hvb : v b + 3 * inLoad D v b = 1 := by
        have h := congrFun hv_null b; rw [vecMul_pencilMat_apply, hv_sum, Pi.zero_apply] at h; linarith
      have hin_rel : inLoad D v a = inLoad D v b + v b := by
        unfold inLoad inN
        rw [sum_filter, sum_filter]
        have hsub : (∑ y : V, if D y a then v y else 0) - (∑ y : V, if D y b then v y else 0) = v b := by
          rw [← sum_sub_distrib]
          have hpt : ∀ y : V, (if D y a then v y else 0) - (if D y b then v y else 0) =
              if y = b then v b else 0 := by
            intro y
            by_cases hyb : y = b
            · subst hyb; simp [h2, isQFree_irrefl (by decide) hf3 y]
            by_cases hya : y = a
            · subst hya; simp [hyb, isQFree_irrefl (by decide) hf3 y, isQFree_asym (by decide) hf3 h2]
            simp [hyb, hsame_in y hya hyb]
          rw [sum_congr rfl fun y _ => hpt y]
          simp
        linarith
      linarith [hv_pos a, hv_pos b]
    rcases hsrc a b with hba | ⟨k, hklt, hwalk⟩
    · exact (h2 hba).elim
    have hk0 : k ≠ 0 := by rintro rfl; exact hab hwalk
    have hk1 : k ≠ 1 := by
      rintro rfl; obtain ⟨w, haw, hwb⟩ := hwalk; subst w; exact h1 haw
    have hkeq : k = 2 := by omega
    subst hkeq
    obtain ⟨y, hay, z, hyb, hzb⟩ := hwalk
    subst z
    have hya : y ≠ a := fun h => isQFree_irrefl (by decide) hf3 a (h ▸ hay)
    have hyb_ne : y ≠ b := fun h => isQFree_irrefl (by decide) hf3 b (h ▸ hyb)
    have hya_arc : D y a := (hsame_in y hya hyb_ne).mpr hyb
    exact isQFree_asym (by decide) hf3 hay hya_arc
  refine ⟨hlt, fun hsub => ?_⟩
  have ha0 : (pencilMat D 0 *ᵥ u) a = 0 := congrFun hu_null a
  rw [pencilMat_mulVec_apply, hu_sum] at ha0
  have hO_sub : outN D a ⊆ univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ D a z ∧ D b z) := by
    intro z hz
    have haz : D a z := mem_outN.mp hz
    have hbz : D b z := mem_outN.mp (hsub hz)
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, haz, hbz⟩
    · exact fun h => isQFree_irrefl (by decide) hf3 a (h ▸ haz)
    · exact fun h => isQFree_irrefl (by decide) hf3 b (h ▸ hbz)
  have hle_out : outLoad D u a ≤
      ∑ z ∈ univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ D a z ∧ D b z), u z :=
    sum_le_sum_of_subset_of_nonneg hO_sub fun z _ _ => (hu_pos z).le
  linarith [hu_pos b]

/-- **Theorem T6a (No One-Sided Twins under `RigidBelow` — Strictly Stronger Than `Prime`):**
If every strictly smaller 3-free digraph obeys `RigidBelow` at `s ∈ [0, 1)`, then any `u > 0` with
`M_s u = 0` forbids distinct vertices with identical out-neighborhoods `O_a \ {b} = O_b \ {a}`
(and symmetrically identical in-neighborhoods `I_a \ {b} = I_b \ {a}`). -/
theorem rigidBelow_no_oneSided_twins (hf3 : IsQFree D 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hrig : ∀ (U : Type u) [Fintype U] [DecidableEq U] [Nonempty U],
      Fintype.card U < Fintype.card V → ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ∀ w : U → ℝ, (∀ i, 0 < w i) → (∀ i, 0 ≤ (pencilMat G s *ᵥ w) i) →
      pencilMat G s *ᵥ w = 0)
    {u : V → ℝ} (hu_pos : ∀ i, 0 < u i) (hu_sum : ∑ i, u i = 1)
    (hu_null : pencilMat D s *ᵥ u = 0) {a b : V} (hab : a ≠ b)
    (htwin : ∀ j : V, j ≠ a → j ≠ b → (D a j ↔ D b j)) : False := by
  let X : Finset V := {a, b}
  let G := oneSidedMerge D X
  let w : MergeV X → ℝ := fun p => match p with
    | .none => u a + u b
    | .some y => u y.1
  have hw_pos : ∀ p : MergeV X, 0 < w p := fun p => by
    cases p with
    | none => linarith [hu_pos a, hu_pos b]
    | some y => exact hu_pos y.1
  have hw_sum : ∑ p : MergeV X, w p = 1 := by
    rw [Fintype.sum_option]
    have hcomp : (∑ y : {v : V // v ∉ X}, u y.1) = ∑ z ∈ univ.filter (· ∉ X), u z := by
      rw [← sum_coe_sort (univ.filter (· ∉ X))]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
    rw [hcomp, ← hu_sum]
    have hsplit := sum_filter_add_sum_filter_not univ (fun z => z ∈ X) u
    have h1 : (∑ z ∈ univ.filter (· ∈ X), u z) = u a + u b := by
      rw [filter_mem_eq_inter, univ_inter, sum_pair hab]
    linarith
  have hsome_ge : ∀ y : {v : V // v ∉ X}, 0 ≤ (pencilMat G s *ᵥ w) (.some y) := by
    intro y
    have hya : y.1 ≠ a := fun h => y.2 (by simp [X, h])
    have hyb : y.1 ≠ b := fun h => y.2 (by simp [X, h])
    rw [pencilMat_mulVec_apply, hw_sum]
    have hy0 : (pencilMat D s *ᵥ u) y.1 = 0 := congrFun hu_null y.1
    rw [pencilMat_mulVec_apply, hu_sum] at hy0
    have hout_eq : outLoad G w (.some y) =
        (if G (.some y) .none then u a + u b else 0) +
        ∑ z ∈ univ.filter (· ∉ X), if D y.1 z then u z else 0 := by
      unfold outLoad outN; rw [sum_filter, Fintype.sum_option]
      congr 1
      rw [← sum_coe_sort (univ.filter (· ∉ X))]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
    have hin_eq : inLoad G w (.some y) =
        (if G .none (.some y) then u a + u b else 0) +
        ∑ z ∈ univ.filter (· ∉ X), if D z y.1 then u z else 0 := by
      unfold inLoad inN; rw [sum_filter, Fintype.sum_option]
      congr 1
      rw [← sum_coe_sort (univ.filter (· ∉ X))]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
    have hDout : outLoad D u y.1 =
        (if D y.1 a then u a else 0) + (if D y.1 b then u b else 0) +
        ∑ z ∈ univ.filter (· ∉ X), if D y.1 z then u z else 0 := by
      unfold outLoad outN; rw [sum_filter]
      have hsplit := sum_filter_add_sum_filter_not univ (fun z => z ∈ X) (fun z => if D y.1 z then u z else 0)
      have h1 : (∑ z ∈ univ.filter (· ∈ X), if D y.1 z then u z else 0) =
          (if D y.1 a then u a else 0) + (if D y.1 b then u b else 0) := by
        rw [filter_mem_eq_inter, univ_inter, sum_pair hab]
      linarith
    have hDin : inLoad D u y.1 =
        (if D a y.1 then u a else 0) + (if D b y.1 then u b else 0) +
        ∑ z ∈ univ.filter (· ∉ X), if D z y.1 then u z else 0 := by
      unfold inLoad inN; rw [sum_filter]
      have hsplit := sum_filter_add_sum_filter_not univ (fun z => z ∈ X) (fun z => if D z y.1 then u z else 0)
      have h1 : (∑ z ∈ univ.filter (· ∈ X), if D z y.1 then u z else 0) =
          (if D a y.1 then u a else 0) + (if D b y.1 then u b else 0) := by
        rw [filter_mem_eq_inter, univ_inter, sum_pair hab]
      linarith
    have hterm_ge : (3 - s) * ((if D y.1 a then u a else 0) + (if D y.1 b then u b else 0)) +
        s * ((if D a y.1 then u a else 0) + (if D b y.1 then u b else 0)) ≤
        (3 - s) * (if G (.some y) .none then u a + u b else 0) +
        s * (if G .none (.some y) then u a + u b else 0) := by
      by_cases hGout : G (.some y) .none
      · simp only [hGout, ↓reduceIte]
        have h2 : (3 - s) * (if D y.1 a then u a else 0) + s * (if D a y.1 then u a else 0) ≤
            (3 - s) * u a := by
          by_cases hya1 : D y.1 a
          · simp only [hya1, isQFree_asym (by decide) hf3 hya1, ↓reduceIte]; linarith
          · simp only [hya1, ↓reduceIte]; split_ifs <;> nlinarith [hu_pos a, hs0, hs1]
        have h3 : (3 - s) * (if D y.1 b then u b else 0) + s * (if D b y.1 then u b else 0) ≤
            (3 - s) * u b := by
          by_cases hyb1 : D y.1 b
          · simp only [hyb1, isQFree_asym (by decide) hf3 hyb1, ↓reduceIte]; linarith
          · simp only [hyb1, ↓reduceIte]; split_ifs <;> nlinarith [hu_pos b, hs0, hs1]
        have h4 : 0 ≤ s * (if G .none (.some y) then u a + u b else 0) := by
          split_ifs <;> nlinarith [hu_pos a, hu_pos b, hs0]
        linarith
      · simp only [hGout, ↓reduceIte]
        have hnoa : ¬D y.1 a := fun h => hGout ⟨a, by simp [X], h⟩
        have hnob : ¬D y.1 b := fun h => hGout ⟨b, by simp [X], h⟩
        simp only [hnoa, hnob, ↓reduceIte]
        by_cases hay : D a y.1
        · have hby : D b y.1 := (htwin y.1 hya hyb).mp hay
          have hGin : G .none (.some y) := mem_oneSidedMerge_of_common_out hf3 fun x hx => by
            simp only [X, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          simp only [hay, hby, hGin, ↓reduceIte]; linarith
        · have hnby : ¬D b y.1 := fun h => hay ((htwin y.1 hya hyb).mpr h)
          simp only [hay, hnby, ↓reduceIte]
          split_ifs <;> nlinarith [hu_pos a, hu_pos b, hs0]
    dsimp only [w]
    have hexp1 : (3 - s) * outLoad G w (.some y) + s * inLoad G w (.some y) =
        (3 - s) * (if G (.some y) .none then u a + u b else 0) +
        s * (if G .none (.some y) then u a + u b else 0) +
        (3 - s) * (∑ z ∈ univ.filter (· ∉ X), if D y.1 z then u z else 0) +
        s * (∑ z ∈ univ.filter (· ∉ X), if D z y.1 then u z else 0) := by
      rw [hout_eq, hin_eq]; ring
    have hexp2 : (3 - s) * outLoad D u y.1 + s * inLoad D u y.1 =
        (3 - s) * ((if D y.1 a then u a else 0) + (if D y.1 b then u b else 0)) +
        s * ((if D a y.1 then u a else 0) + (if D b y.1 then u b else 0)) +
        (3 - s) * (∑ z ∈ univ.filter (· ∉ X), if D y.1 z then u z else 0) +
        s * (∑ z ∈ univ.filter (· ∉ X), if D z y.1 then u z else 0) := by
      rw [hDout, hDin]; ring
    linarith
  have hc_pos : 0 < (pencilMat G s *ᵥ w) .none := by
    have hfrom : ∀ x₀ x₁ : V, x₀ ∈ X → x₁ ∈ X → x₀ ≠ x₁ → ¬D x₀ x₁ →
        (∀ z : V, z ≠ a → z ≠ b → (D x₀ z ↔ D a z)) →
        0 < (pencilMat G s *ᵥ w) .none := by
      intro x₀ x₁ hx₀ hx₁ hne hno hsame
      rw [pencilMat_mulVec_apply, hw_sum]
      have hx0 : (pencilMat D s *ᵥ u) x₀ = 0 := congrFun hu_null x₀
      rw [pencilMat_mulVec_apply, hu_sum] at hx0
      have hout_le : outLoad D u x₀ ≤ outLoad G w .none := by
        unfold outLoad outN
        rw [sum_filter, sum_filter, Fintype.sum_option, ite_eq_right (fun h : G .none .none => h.elim), zero_add]
        have hcomp2 : (∑ z : {v : V // v ∉ X}, if G .none (.some z) then w (.some z) else 0) =
            ∑ z ∈ univ.filter (· ∉ X),
              if (∀ x ∈ X, ¬D z x) ∧ ∀ w', w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x then u z else 0 := by
          rw [← sum_coe_sort (univ.filter (· ∉ X))]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
        rw [hcomp2]
        have hsplit := sum_filter_add_sum_filter_not univ (fun z => z ∈ X) (fun z => if D x₀ z then u z else 0)
        have hX0 : (∑ z ∈ univ.filter (· ∈ X), if D x₀ z then u z else 0) = 0 := by
          rw [filter_mem_eq_inter, univ_inter]
          refine sum_eq_zero fun z hz => ite_eq_right fun h => ?_
          have hpair : z = x₀ ∨ z = x₁ := by
            simp only [X, mem_insert, mem_singleton] at hx₀ hx₁ hz
            rcases hx₀ with rfl | rfl <;> rcases hx₁ with rfl | rfl <;> tauto
          rcases hpair with rfl | rfl
          · exact isQFree_irrefl (by decide) hf3 z h
          · exact hno h
        have hle_ext : (∑ z ∈ univ.filter (· ∉ X), if D x₀ z then u z else 0) ≤
            ∑ z ∈ univ.filter (· ∉ X),
              if (∀ x ∈ X, ¬D z x) ∧ ∀ w', w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x then u z else 0 := by
          refine sum_le_sum fun z hz => ?_
          have hzX : z ∉ X := (mem_filter.mp hz).2
          have hza : z ≠ a := fun h => hzX (by simp [X, h])
          have hzb : z ≠ b := fun h => hzX (by simp [X, h])
          by_cases hxz : D x₀ z
          · have haz : D a z := (hsame z hza hzb).mp hxz
            have hbz : D b z := (htwin z hza hzb).mp haz
            have hG : (∀ x ∈ X, ¬D z x) ∧ ∀ w', w' ∉ X → D z w' → ∀ x ∈ X, ¬D w' x :=
              mem_oneSidedMerge_of_common_out hf3 (z := ⟨z, hzX⟩) fun x hx => by
                simp only [X, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
            simp only [hxz, ↓reduceIte]; rw [ite_eq_left hG]
          · simp only [hxz, ↓reduceIte]; split_ifs; exact (hu_pos z).le; exact le_rfl
        linarith
      have hin_le : inLoad D u x₀ - (if D x₁ x₀ then u x₁ else 0) ≤ inLoad G w .none := by
        unfold inLoad inN
        rw [sum_filter, sum_filter, Fintype.sum_option, ite_eq_right (fun h : G .none .none => h.elim), zero_add]
        have hcomp2 : (∑ z : {v : V // v ∉ X}, if G (.some z) .none then w (.some z) else 0) =
            ∑ z ∈ univ.filter (· ∉ X), if ∃ x ∈ X, D z x then u z else 0 := by
          rw [← sum_coe_sort (univ.filter (· ∉ X))]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun z => by simp) _ _ fun _ => rfl
        rw [hcomp2]
        have hsplit := sum_filter_add_sum_filter_not univ (fun z => z ∈ X) (fun z => if D z x₀ then u z else 0)
        have hX1 : (∑ z ∈ univ.filter (· ∈ X), if D z x₀ then u z else 0) =
            if D x₁ x₀ then u x₁ else 0 := by
          rw [filter_mem_eq_inter, univ_inter]
          have hXeq : X = {x₀, x₁} := by
            ext z; simp only [X, mem_insert, mem_singleton] at hx₀ hx₁ ⊢
            rcases hx₀ with rfl | rfl <;> rcases hx₁ with rfl | rfl <;> tauto
          rw [hXeq, sum_pair hne, ite_eq_right (fun h => (isQFree_irrefl (by decide) hf3 x₀ h).elim), zero_add]
        have hle_ext : (∑ z ∈ univ.filter (· ∉ X), if D z x₀ then u z else 0) ≤
            ∑ z ∈ univ.filter (· ∉ X), if ∃ x ∈ X, D z x then u z else 0 := by
          refine sum_le_sum fun z _ => ?_
          by_cases hzx : D z x₀
          · simp only [hzx, ↓reduceIte]; rw [ite_eq_left ⟨x₀, hx₀, hzx⟩]
          · simp only [hzx, ↓reduceIte]; split_ifs; exact (hu_pos z).le; exact le_rfl
        linarith
      have hw_eq : w .none = u x₀ + u x₁ := by
        dsimp only [w]
        simp only [X, mem_insert, mem_singleton] at hx₀ hx₁
        rcases hx₀ with rfl | rfl <;> rcases hx₁ with rfl | rfl
        · exact (hne rfl).elim
        · rfl
        · ring
        · exact (hne rfl).elim
      have hrem : s * (if D x₁ x₀ then u x₁ else 0) < u x₁ := by
        split_ifs
        · have : 0 < (1 - s) * u x₁ := mul_pos (by linarith) (hu_pos x₁); linarith
        · rw [mul_zero]; exact hu_pos x₁
      rw [hw_eq]
      have h1 : (3 - s) * outLoad D u x₀ ≤ (3 - s) * outLoad G w .none :=
        mul_le_mul_of_nonneg_left hout_le (by linarith)
      have h2 : s * (inLoad D u x₀ - (if D x₁ x₀ then u x₁ else 0)) ≤ s * inLoad G w .none :=
        mul_le_mul_of_nonneg_left hin_le hs0
      linarith
    by_cases hba : D a b
    · exact hfrom b a (by simp [X]) (by simp [X]) (Ne.symm hab)
        (isQFree_asym (by decide) hf3 hba) (fun z hza hzb => (htwin z hza hzb).symm)
    · exact hfrom a b (by simp [X]) (by simp [X]) hab hba (fun _ _ _ => Iff.rfl)
  have hw_ge : ∀ p : MergeV X, 0 ≤ (pencilMat G s *ᵥ w) p := fun p => by
    cases p with
    | none => exact hc_pos.le
    | some y => exact hsome_ge y
  have hzero := hrig (MergeV X) (card_mergeV_lt (by rw [card_pair hab])) G
    (oneSidedMerge_isQFree3 hf3 X) w hw_pos hw_ge
  have hc0 : (pencilMat G s *ᵥ w) .none = 0 := congrFun hzero .none
  linarith

/-- **Theorem T6b (3-Free Neighborhood Mass Floors under `RigidBelow`):**
For `0 ≤ s < 1` under `RigidBelow` on smaller 3-free graphs (`|V| ≥ 2`) and `M_s u = 0` (`u > 0`),
applying `RigidBelow` to `S = {a} ∪ O_a` and `S = O_a ∪ E_a` yields for every vertex `a ∈ V`:
1. `∃ x ∈ O_a, (1 - s) (u(I_a) + u(E_a)) < (3 - 2 s) u(O_x ∩ E_a)` and `(1 - s) u(I_a) < (2 - s) u(E_a)`;
2. `∃ e ∈ E_a, u_a + (1 - s) u(I_a) < (3 - 2 s) u(O_e ∩ I_a)` and `u_a < (2 - s) u(I_a)`. -/
theorem rigidBelow_neighborhood_floors (hf3 : IsQFree D 3) (hcard : 2 ≤ Fintype.card V)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hrig : ∀ (U : Type u) [Fintype U] [DecidableEq U] [Nonempty U],
      Fintype.card U < Fintype.card V → ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ∀ w : U → ℝ, (∀ i, 0 < w i) → (∀ i, 0 ≤ (pencilMat G s *ᵥ w) i) →
      pencilMat G s *ᵥ w = 0)
    {u : V → ℝ} (hu_pos : ∀ i, 0 < u i) (hu_null : pencilMat D s *ᵥ u = 0) (a : V) :
    ((∃ x ∈ outN D a, (1 - s) * (inLoad D u a + nonEdgeLoad D u a) <
        (3 - 2 * s) * (∑ j ∈ outN D x ∩ nonEdgeN D a, u j)) ∧
      (1 - s) * inLoad D u a < (2 - s) * nonEdgeLoad D u a) ∧
    ((∃ e ∈ nonEdgeN D a, u a + (1 - s) * inLoad D u a <
        (3 - 2 * s) * (∑ j ∈ outN D e ∩ inN D a, u j)) ∧
      u a < (2 - s) * inLoad D u a) := by
  have hf2 : IsQFree D 2 := fun k hk1 hk2 => hf3 k hk1 (by omega)
  have hI_nn_a : 0 ≤ inLoad D u a := sum_nonneg fun j _ => (hu_pos j).le
  have hE_nn_a : 0 ≤ nonEdgeLoad D u a := by
    rw [← sum_nonEdgeN_eq_nonEdgeLoad]; exact sum_nonneg fun j _ => (hu_pos j).le
  have ha0 : (pencilMat D s *ᵥ u) a = 0 := congrFun hu_null a
  rw [pencilMat_mulVec_apply] at ha0
  have hpart_a := vertex_partition_2free_sp hf2 u a
  have hrel_a : (2 - s) * outLoad D u a = (1 - s) * inLoad D u a + nonEdgeLoad D u a := by linarith
  have hIE_pos : 0 < inLoad D u a + nonEdgeLoad D u a := by
    have hlt_tot : u a < ∑ j : V, u j := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨b, hb⟩ := exists_ne a
      have h1 : u a + u b ≤ ∑ j : V, u j := by
        rw [← sum_pair (Ne.symm hb)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (hu_pos j).le
      linarith [hu_pos b]
    by_contra hle; push Not at hle
    have hI0 : inLoad D u a = 0 := by linarith
    have hE0 : nonEdgeLoad D u a = 0 := by linarith
    have hO0 : (2 - s) * outLoad D u a = 0 := by rw [hI0, hE0] at hrel_a; linarith
    have : outLoad D u a = 0 := (mul_eq_zero.mp hO0).resolve_left (by linarith)
    linarith
  have hO_pos : 0 < outLoad D u a := by
    have hpos1 : 0 < (1 - s) * (inLoad D u a + nonEdgeLoad D u a) := mul_pos (by linarith) hIE_pos
    have hpos2 : 0 ≤ s * nonEdgeLoad D u a := mul_nonneg hs0 hE_nn_a
    have hpos3 : 0 < (2 - s) * outLoad D u a := by linarith
    by_contra hle; push Not at hle
    have : (2 - s) * outLoad D u a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
    linarith
  have hpart1 : (∃ x ∈ outN D a, (1 - s) * (inLoad D u a + nonEdgeLoad D u a) <
      (3 - 2 * s) * (∑ j ∈ outN D x ∩ nonEdgeN D a, u j)) ∧
      (1 - s) * inLoad D u a < (2 - s) * nonEdgeLoad D u a := by
    let S₁ : Finset V := insert a (outN D a)
    have hS₁_ne : ∃ j, j ∉ S₁ := by
      by_contra hall
      push Not at hall
      have hI0 : inLoad D u a = 0 := sum_eq_zero fun j hj => by
        have := hall j
        simp only [S₁, mem_insert, mem_outN] at this
        rcases this with rfl | h
        · exact (isQFree_irrefl (by decide) hf3 j (mem_inN.mp hj)).elim
        · exact (isQFree_asym (by decide) hf3 h (mem_inN.mp hj)).elim
      have hE0 : nonEdgeLoad D u a = 0 := by
        rw [← sum_nonEdgeN_eq_nonEdgeLoad]
        exact sum_eq_zero fun j hj => by
          have := hall j
          have hne := mem_nonEdgeN.mp hj
          simp only [S₁, mem_insert, mem_outN] at this
          rcases this with rfl | h
          · exact (hne.1 rfl).elim
          · exact (hne.2.1 h).elim
      linarith [hIE_pos]
    obtain ⟨j_out, hj_out⟩ := hS₁_ne
    have hS₁_lt : Fintype.card S₁ < Fintype.card V := by
      rw [Fintype.card_coe]; exact card_lt_univ_of_notMem hj_out
    let _ : Nonempty S₁ := ⟨⟨a, mem_insert_self a _⟩⟩
    have ha_pos : 0 < (pencilMat (fun x y : S₁ => D x.1 y.1) s *ᵥ (fun x : S₁ => u x.1))
        ⟨a, mem_insert_self a _⟩ := by
      rw [restrict_pencilMat_of_null hf2 hu_null S₁ ⟨a, mem_insert_self a _⟩]
      have ho0 : outN D a \ S₁ = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => (mem_sdiff.mp hj).2 (mem_insert_of_mem (mem_sdiff.mp hj).1)
      have hi_eq : inN D a \ S₁ = inN D a := by
        ext j; simp only [mem_sdiff, S₁, mem_insert, mem_outN, mem_inN, not_or, and_iff_left_iff_imp]
        intro hja; exact ⟨fun h => isQFree_irrefl (by decide) hf3 a (h ▸ hja),
          isQFree_asym (by decide) hf3 hja⟩
      have he_eq : nonEdgeN D a \ S₁ = nonEdgeN D a := by
        ext j; simp only [mem_sdiff, S₁, mem_insert, mem_outN, mem_nonEdgeN, not_or, and_iff_left_iff_imp]
        intro h; exact ⟨h.1, h.2.1⟩
      rw [ho0, sum_empty, hi_eq, he_eq, sum_nonEdgeN_eq_nonEdgeLoad]
      have hpos1 : 0 < (1 - s) * (inLoad D u a + nonEdgeLoad D u a) := mul_pos (by linarith) hIE_pos
      have hpos2 : 0 ≤ s * nonEdgeLoad D u a := mul_nonneg hs0 hE_nn_a
      change 0 < nonEdgeLoad D u a + (1 - s) * inLoad D u a - (2 - s) * 0
      linarith
    have hex_neg : ∃ x : S₁, (pencilMat (fun x y : S₁ => D x.1 y.1) s *ᵥ (fun x : S₁ => u x.1)) x < 0 := by
      by_contra hall
      push Not at hall
      have hzero := hrig S₁ hS₁_lt (fun x y : S₁ => D x.1 y.1)
        (isQFree_subtype hf3 (· ∈ S₁)) (fun x : S₁ => u x.1) (fun x => hu_pos x.1) hall
      have := congrFun hzero ⟨a, mem_insert_self a _⟩
      rw [Pi.zero_apply] at this; linarith
    obtain ⟨x, hx_neg⟩ := hex_neg
    have hxa : x.1 ≠ a := fun h => by
      have : x = ⟨a, mem_insert_self a _⟩ := Subtype.ext h
      subst this; linarith
    have hxO : x.1 ∈ outN D a := (mem_insert.mp x.2).resolve_left hxa
    rw [restrict_pencilMat_of_null hf2 hu_null S₁ x] at hx_neg
    have hOx_eq : outN D x.1 \ S₁ = outN D x.1 ∩ nonEdgeN D a := by
      ext j
      simp only [mem_sdiff, mem_inter, S₁, mem_insert, mem_outN, mem_nonEdgeN, not_or]
      constructor
      · rintro ⟨hxj, ⟨hja, hna⟩⟩
        exact ⟨hxj, hja, hna, fun hja_arc => isQFree_no_tri le_rfl hf3 (mem_outN.mp hxO) hxj hja_arc⟩
      · rintro ⟨hxj, hja, hna, _⟩; exact ⟨hxj, hja, hna⟩
    have hcomp_sum : (∑ j ∈ inN D x.1 \ S₁, u j) + (∑ j ∈ nonEdgeN D x.1 \ S₁, u j) +
        (∑ j ∈ outN D x.1 \ S₁, u j) = inLoad D u a + nonEdgeLoad D u a := by
      have h1 : (inN D x.1 \ S₁) ∪ (nonEdgeN D x.1 \ S₁) ∪ (outN D x.1 \ S₁) =
          inN D a ∪ nonEdgeN D a := by
        ext j
        simp only [mem_union, mem_sdiff, S₁, mem_insert, mem_outN, mem_inN, mem_nonEdgeN, not_or]
        constructor
        · rintro ((⟨_, hja, hna⟩ | ⟨_, hja, hna⟩) | ⟨_, hja, hna⟩) <;>
            by_cases h : D j a <;> [exact Or.inl h; exact Or.inr ⟨hja, hna, h⟩;
              exact Or.inl h; exact Or.inr ⟨hja, hna, h⟩; exact Or.inl h; exact Or.inr ⟨hja, hna, h⟩]
        · intro hj
          have hnotS : j ≠ a ∧ ¬D a j := by
            rcases hj with h | ⟨hja, hna, _⟩
            · exact ⟨fun h' => isQFree_irrefl (by decide) hf3 a (h' ▸ h), isQFree_asym (by decide) hf3 h⟩
            · exact ⟨hja, hna⟩
          have hjx : j ≠ x.1 := fun h => hnotS.2 (h ▸ mem_outN.mp hxO)
          by_cases h1 : D j x.1
          · exact Or.inl (Or.inl ⟨h1, hnotS⟩)
          by_cases h2 : D x.1 j
          · exact Or.inr ⟨h2, hnotS⟩
          exact Or.inl (Or.inr ⟨⟨hjx, h2, h1⟩, hnotS⟩)
      have hd1 : Disjoint (inN D x.1 \ S₁) (nonEdgeN D x.1 \ S₁) :=
        disjoint_left.mpr fun j hj1 hj2 => (mem_nonEdgeN.mp (mem_sdiff.mp hj2).1).2.2 (mem_inN.mp (mem_sdiff.mp hj1).1)
      have hd2 : Disjoint ((inN D x.1 \ S₁) ∪ (nonEdgeN D x.1 \ S₁)) (outN D x.1 \ S₁) := by
        refine disjoint_left.mpr fun j hj1 hj2 => ?_
        have hxj := mem_outN.mp (mem_sdiff.mp hj2).1
        rcases mem_union.mp hj1 with h | h
        · exact isQFree_asym (by decide) hf3 hxj (mem_inN.mp (mem_sdiff.mp h).1)
        · exact (mem_nonEdgeN.mp (mem_sdiff.mp h).1).2.1 hxj
      have hd3 : Disjoint (inN D a) (nonEdgeN D a) :=
        disjoint_left.mpr fun j hj1 hj2 => (mem_nonEdgeN.mp hj2).2.2 (mem_inN.mp hj1)
      rw [← sum_union hd1, ← sum_union hd2, h1, sum_union hd3, sum_nonEdgeN_eq_nonEdgeLoad]
      rfl
    have hne_nn : 0 ≤ ∑ j ∈ nonEdgeN D x.1 \ S₁, u j := sum_nonneg fun j _ => (hu_pos j).le
    rw [hOx_eq] at hx_neg hcomp_sum
    have hstrict : (1 - s) * (inLoad D u a + nonEdgeLoad D u a) <
        (3 - 2 * s) * (∑ j ∈ outN D x.1 ∩ nonEdgeN D a, u j) := by
      have hmul : 0 ≤ s * (∑ j ∈ nonEdgeN D x.1 \ S₁, u j) := mul_nonneg hs0 hne_nn
      have h1 : (1 - s) * ((∑ j ∈ inN D x.1 \ S₁, u j) + (∑ j ∈ nonEdgeN D x.1 \ S₁, u j) +
          (∑ j ∈ outN D x.1 ∩ nonEdgeN D a, u j)) =
          (1 - s) * (inLoad D u a + nonEdgeLoad D u a) := congrArg ((1 - s) * ·) hcomp_sum
      linarith
    have hsub_E : ∑ j ∈ outN D x.1 ∩ nonEdgeN D a, u j ≤ nonEdgeLoad D u a := by
      rw [← sum_nonEdgeN_eq_nonEdgeLoad]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun j _ _ => (hu_pos j).le
    have hmulE : (3 - 2 * s) * (∑ j ∈ outN D x.1 ∩ nonEdgeN D a, u j) ≤
        (3 - 2 * s) * nonEdgeLoad D u a := mul_le_mul_of_nonneg_left hsub_E (by linarith)
    exact ⟨⟨x.1, hxO, hstrict⟩, by linarith⟩
  have hpart2 : (∃ e ∈ nonEdgeN D a, u a + (1 - s) * inLoad D u a <
      (3 - 2 * s) * (∑ j ∈ outN D e ∩ inN D a, u j)) ∧
      u a < (2 - s) * inLoad D u a := by
    let S₂ : Finset V := outN D a ∪ nonEdgeN D a
    have ha_not : a ∉ S₂ := by
      simp only [S₂, mem_union, mem_outN, mem_nonEdgeN, not_or]
      exact ⟨isQFree_irrefl (by decide) hf3 a, fun h => h.1 rfl⟩
    have hS₂_lt : Fintype.card S₂ < Fintype.card V := by
      rw [Fintype.card_coe]; exact card_lt_univ_of_notMem ha_not
    obtain ⟨x₀, hx₀⟩ : (outN D a).Nonempty := by
      by_contra hemp
      rw [outLoad, not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hO_pos
      linarith
    let _ : Nonempty S₂ := ⟨⟨x₀, mem_union_left _ hx₀⟩⟩
    have hx₀_pos : 0 < (pencilMat (fun x y : S₂ => D x.1 y.1) s *ᵥ (fun x : S₂ => u x.1))
        ⟨x₀, mem_union_left _ hx₀⟩ := by
      rw [restrict_pencilMat_of_null hf2 hu_null S₂ ⟨x₀, mem_union_left _ hx₀⟩]
      have ho0 : outN D x₀ \ S₂ = ∅ := by
        ext j
        simp only [mem_sdiff, S₂, mem_union, mem_outN, mem_nonEdgeN, not_or, notMem_empty, iff_false]
        rintro ⟨hxj, hna, hne⟩
        by_cases hja : j = a
        · subst hja; exact isQFree_asym (by decide) hf3 (mem_outN.mp hx₀) hxj
        by_cases hja_arc : D j a
        · exact isQFree_no_tri le_rfl hf3 (mem_outN.mp hx₀) hxj hja_arc
        exact hne ⟨hja, hna, hja_arc⟩
      have ha_in : a ∈ inN D x₀ \ S₂ := mem_sdiff.mpr ⟨mem_inN.mpr (mem_outN.mp hx₀), ha_not⟩
      have hi_ge : u a ≤ ∑ j ∈ inN D x₀ \ S₂, u j :=
        single_le_sum (fun j _ => (hu_pos j).le) ha_in
      have he_nn : 0 ≤ ∑ j ∈ nonEdgeN D x₀ \ S₂, u j := sum_nonneg fun j _ => (hu_pos j).le
      rw [ho0, sum_empty]
      nlinarith [hi_ge, he_nn, hu_pos a, hs1]
    have hex_neg : ∃ e : S₂, (pencilMat (fun x y : S₂ => D x.1 y.1) s *ᵥ (fun x : S₂ => u x.1)) e < 0 := by
      by_contra hall
      push Not at hall
      have hzero := hrig S₂ hS₂_lt (fun x y : S₂ => D x.1 y.1)
        (isQFree_subtype hf3 (· ∈ S₂)) (fun x : S₂ => u x.1) (fun x => hu_pos x.1) hall
      have := congrFun hzero ⟨x₀, mem_union_left _ hx₀⟩
      rw [Pi.zero_apply] at this; linarith
    obtain ⟨e, he_neg⟩ := hex_neg
    have he_not_O : e.1 ∉ outN D a := by
      intro heO
      rw [restrict_pencilMat_of_null hf2 hu_null S₂ e] at he_neg
      have ho0 : outN D e.1 \ S₂ = ∅ := by
        ext j
        simp only [mem_sdiff, S₂, mem_union, mem_outN, mem_nonEdgeN, not_or, notMem_empty, iff_false]
        rintro ⟨hej, hna, hne⟩
        by_cases hja : j = a
        · subst hja; exact isQFree_asym (by decide) hf3 (mem_outN.mp heO) hej
        by_cases hja_arc : D j a
        · exact isQFree_no_tri le_rfl hf3 (mem_outN.mp heO) hej hja_arc
        exact hne ⟨hja, hna, hja_arc⟩
      have hi_nn : 0 ≤ ∑ j ∈ inN D e.1 \ S₂, u j := sum_nonneg fun j _ => (hu_pos j).le
      have he_nn : 0 ≤ ∑ j ∈ nonEdgeN D e.1 \ S₂, u j := sum_nonneg fun j _ => (hu_pos j).le
      rw [ho0, sum_empty] at he_neg
      nlinarith [hi_nn, he_nn, hs1]
    have heE : e.1 ∈ nonEdgeN D a := (mem_union.mp e.2).resolve_left he_not_O
    rw [restrict_pencilMat_of_null hf2 hu_null S₂ e] at he_neg
    have hOe_eq : outN D e.1 \ S₂ = outN D e.1 ∩ inN D a := by
      ext j
      simp only [mem_sdiff, mem_inter, S₂, mem_union, mem_outN, mem_inN, mem_nonEdgeN, not_or]
      constructor
      · rintro ⟨hej, hna, hne⟩
        have hja : j ≠ a := fun h => (mem_nonEdgeN.mp heE).2.2 (h ▸ hej)
        refine ⟨hej, ?_⟩
        by_contra hn
        exact hne ⟨hja, hna, hn⟩
      · rintro ⟨hej, hja⟩
        exact ⟨hej, isQFree_asym (by decide) hf3 hja, fun h => h.2.2 hja⟩
    have ha_ne_e : a ∈ nonEdgeN D e.1 \ S₂ := by
      have h := mem_nonEdgeN.mp heE
      exact mem_sdiff.mpr ⟨mem_nonEdgeN.mpr ⟨Ne.symm h.1, h.2.2, h.2.1⟩, ha_not⟩
    have hcomp_sum : (∑ j ∈ inN D e.1 \ S₂, u j) + (∑ j ∈ nonEdgeN D e.1 \ S₂, u j) +
        (∑ j ∈ outN D e.1 \ S₂, u j) = u a + inLoad D u a := by
      have h1 : (inN D e.1 \ S₂) ∪ (nonEdgeN D e.1 \ S₂) ∪ (outN D e.1 \ S₂) =
          insert a (inN D a) := by
        ext j
        simp only [mem_union, mem_sdiff, S₂, mem_insert, mem_outN, mem_inN, mem_nonEdgeN, not_or]
        constructor
        · rintro ((⟨_, hna, hne⟩ | ⟨_, hna, hne⟩) | ⟨_, hna, hne⟩) <;>
            by_cases hja : j = a <;> [exact Or.inl hja; exact Or.inr (by_contra fun h => hne ⟨hja, hna, h⟩);
              exact Or.inl hja; exact Or.inr (by_contra fun h => hne ⟨hja, hna, h⟩);
              exact Or.inl hja; exact Or.inr (by_contra fun h => hne ⟨hja, hna, h⟩)]
        · intro hj
          have hnotS : ¬D a j ∧ ¬(j ≠ a ∧ ¬D a j ∧ ¬D j a) := by
            rcases hj with rfl | h
            · exact ⟨isQFree_irrefl (by decide) hf3 j, fun h => h.1 rfl⟩
            · exact ⟨isQFree_asym (by decide) hf3 h, fun h' => h'.2.2 h⟩
          have hje : j ≠ e.1 := fun h => by
            subst h
            exact (mem_nonEdgeN.mp heE).2.1 (by_contra fun hna =>
              hnotS.2 ⟨(mem_nonEdgeN.mp heE).1, hna, (mem_nonEdgeN.mp heE).2.2⟩)
          by_cases h1 : D j e.1
          · exact Or.inl (Or.inl ⟨h1, hnotS⟩)
          by_cases h2 : D e.1 j
          · exact Or.inr ⟨h2, hnotS⟩
          exact Or.inl (Or.inr ⟨⟨hje, h2, h1⟩, hnotS⟩)
      have hd1 : Disjoint (inN D e.1 \ S₂) (nonEdgeN D e.1 \ S₂) :=
        disjoint_left.mpr fun j hj1 hj2 => (mem_nonEdgeN.mp (mem_sdiff.mp hj2).1).2.2 (mem_inN.mp (mem_sdiff.mp hj1).1)
      have hd2 : Disjoint ((inN D e.1 \ S₂) ∪ (nonEdgeN D e.1 \ S₂)) (outN D e.1 \ S₂) := by
        refine disjoint_left.mpr fun j hj1 hj2 => ?_
        have hej := mem_outN.mp (mem_sdiff.mp hj2).1
        rcases mem_union.mp hj1 with h | h
        · exact isQFree_asym (by decide) hf3 hej (mem_inN.mp (mem_sdiff.mp h).1)
        · exact (mem_nonEdgeN.mp (mem_sdiff.mp h).1).2.1 hej
      have ha_not_in : a ∉ inN D a := fun h => isQFree_irrefl (by decide) hf3 a (mem_inN.mp h)
      rw [← sum_union hd1, ← sum_union hd2, h1, sum_insert ha_not_in]
      rfl
    have he_ge_ua : u a ≤ ∑ j ∈ nonEdgeN D e.1 \ S₂, u j :=
      single_le_sum (fun j _ => (hu_pos j).le) ha_ne_e
    rw [hOe_eq] at he_neg hcomp_sum
    have hstrict : u a + (1 - s) * inLoad D u a <
        (3 - 2 * s) * (∑ j ∈ outN D e.1 ∩ inN D a, u j) := by
      have hmul : s * u a ≤ s * (∑ j ∈ nonEdgeN D e.1 \ S₂, u j) :=
        mul_le_mul_of_nonneg_left he_ge_ua hs0
      have h1 : (1 - s) * ((∑ j ∈ inN D e.1 \ S₂, u j) + (∑ j ∈ nonEdgeN D e.1 \ S₂, u j) +
          (∑ j ∈ outN D e.1 ∩ inN D a, u j)) =
          (1 - s) * (u a + inLoad D u a) := congrArg ((1 - s) * ·) hcomp_sum
      linarith
    have hsub_I : ∑ j ∈ outN D e.1 ∩ inN D a, u j ≤ inLoad D u a :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun j _ _ => (hu_pos j).le
    have hmulI : (3 - 2 * s) * (∑ j ∈ outN D e.1 ∩ inN D a, u j) ≤
        (3 - 2 * s) * inLoad D u a := mul_le_mul_of_nonneg_left hsub_I (by linarith)
    exact ⟨⟨e.1, heE, hstrict⟩, by linarith⟩
  exact ⟨hpart1, hpart2⟩

/-! ### Part 4: Inverse-Mass Mirror Symmetry, `s = 0` Joint Rigidity, & `RowChoice.Core` Dual Law -/

/-- The load matrix `B_t = I + (3 - t) A + t Aᵀ = M_t + J` (matching `Tangent.loads`). -/
def loadsMat (D : V → V → Prop) [DecidableRel D] (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) + (3 - t) * (if D i j then 1 else 0) +
      t * (if D j i then 1 else 0)

/-- Exact mirror symmetry `B_{3 - t} = B_tᵀ`, hence `1ᵀ B_{3 - t}⁻¹ 1 = 1ᵀ B_t⁻¹ 1`. -/
theorem inverseMass_mirror_symm (D : V → V → Prop) [DecidableRel D] (t : ℝ) :
    loadsMat D (3 - t) = (loadsMat D t)ᵀ ∧
    (1 : V → ℝ) ⬝ᵥ ((loadsMat D (3 - t))⁻¹ *ᵥ (1 : V → ℝ)) =
      (1 : V → ℝ) ⬝ᵥ ((loadsMat D t)⁻¹ *ᵥ (1 : V → ℝ)) := by
  have htr : loadsMat D (3 - t) = (loadsMat D t)ᵀ := by
    ext i j
    simp only [loadsMat, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h, Ne.symm h]; ring
  refine ⟨htr, ?_⟩
  rw [htr, ← Matrix.transpose_nonsing_inv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, dotProduct_comm]

/-- **`Joint` (`StrictE`) Forces Inverse Symmetry Even at `s = 0`:**
If `StrictE D` (or `StrictE (revAdj D)`) holds and `u, v > 0` (`∑ u = ∑ v = 1`) span the right
and left kernels of `M₀`, then `u = v`. -/
theorem joint_implies_inverse_symmetry_zero (hf2 : IsQFree D 2) {u v : V → ℝ}
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hu_sum : ∑ i, u i = 1) (hv_sum : ∑ i, v i = 1)
    (hu_null : pencilMat D 0 *ᵥ u = 0) (hv_null : v ᵥ* pencilMat D 0 = 0)
    (hu_uniq : ∀ z : V → ℝ, pencilMat D 0 *ᵥ z = 0 → z = (∑ i, z i) • u)
    (hv_uniq : ∀ z : V → ℝ, z ᵥ* pencilMat D 0 = 0 → z = (∑ i, z i) • v)
    (hjoint : StrictE D ∨ StrictE (revAdj D)) : u = v := by
  rcases hjoint with ⟨y, hy_nn, hy_sum, hy_sey, hy_ch⟩ | ⟨y, hy_nn, hy_sum, hy_sey, hy_ch⟩
  · have hyM0 : ∀ j, (y ᵥ* pencilMat D 0) j ≤ 0 := fun j => by
      rw [vecMul_pencilMat_apply, hy_sum]; linarith [hy_ch j]
    have hyM1 : ∀ j, (y ᵥ* pencilMat D 1) j ≤ 0 := fun j => by
      rw [vecMul_pencilMat_apply, hy_sum]
      have hpart := vertex_partition_2free_sp hf2 y j
      rw [hy_sum] at hpart
      linarith [hy_sey j]
    have hdot : y ⬝ᵥ (pencilMat D 0 *ᵥ u) = 0 := by rw [hu_null, dotProduct_zero]
    rw [Matrix.dotProduct_mulVec] at hdot
    have hyM0_eq : y ᵥ* pencilMat D 0 = 0 := by
      have hnn : ∀ j ∈ (univ : Finset V), 0 ≤ -((y ᵥ* pencilMat D 0) j * u j) :=
        fun j _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hyM0 j) (hu_pos j).le)
      have hsum0 : ∑ j : V, -((y ᵥ* pencilMat D 0) j * u j) = 0 := by
        rw [sum_neg_distrib]; exact neg_eq_zero.mpr hdot
      ext j
      have hj := neg_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp hsum0 j (mem_univ j))
      exact (mul_eq_zero.mp hj).resolve_right (hu_pos j).ne'
    have hyv : y = v := by
      have := hv_uniq y hyM0_eq; rwa [hy_sum, one_smul] at this
    subst y
    have hvM1_dot : (v ᵥ* pencilMat D 1) ⬝ᵥ v = 0 := by
      rw [← Matrix.dotProduct_mulVec]
      have hdiff : pencilMat D 1 *ᵥ v = pencilMat D 0 *ᵥ v - turnMat D *ᵥ v := by
        ext i; rw [Pi.sub_apply, pencilMat_mulVec_apply, pencilMat_mulVec_apply,
          turnMat_mulVec_apply]; ring
      rw [hdiff, dotProduct_sub, dotProduct_turnMat_self, sub_zero,
        Matrix.dotProduct_mulVec, hv_null, zero_dotProduct]
    have hvM1_eq : v ᵥ* pencilMat D 1 = 0 := by
      have hnn : ∀ j ∈ (univ : Finset V), 0 ≤ -((v ᵥ* pencilMat D 1) j * v j) :=
        fun j _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hyM1 j) (hv_pos j).le)
      have hsum0 : ∑ j : V, -((v ᵥ* pencilMat D 1) j * v j) = 0 := by
        rw [sum_neg_distrib]; exact neg_eq_zero.mpr hvM1_dot
      ext j
      have hj := neg_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp hsum0 j (mem_univ j))
      exact (mul_eq_zero.mp hj).resolve_right (hv_pos j).ne'
    have hv_right : pencilMat D 0 *ᵥ v = 0 := by
      ext i
      have h0 : (v ᵥ* pencilMat D 0) i = 0 := congrFun hv_null i
      have h1 : (v ᵥ* pencilMat D 1) i = 0 := congrFun hvM1_eq i
      rw [vecMul_pencilMat_apply] at h0 h1
      rw [pencilMat_mulVec_apply]
      norm_num at h0 h1 ⊢
      linarith
    have := hu_uniq v hv_right
    rw [hv_sum, one_smul] at this
    exact this.symm
  · have hyM0 : ∀ i, (pencilMat D 0 *ᵥ y) i ≤ 0 := fun i => by
      rw [pencilMat_mulVec_apply, hy_sum]
      have hout : outLoad D y i = inLoad (revAdj D) y i := rfl
      linarith [hy_ch i]
    have hyM1 : ∀ i, (pencilMat D 1 *ᵥ y) i ≤ 0 := fun i => by
      rw [pencilMat_mulVec_apply, hy_sum]
      have hpart := vertex_partition_2free_sp hf2 y i
      rw [hy_sum] at hpart
      have hout : outLoad D y i = inLoad (revAdj D) y i := rfl
      have hne : nonEdgeLoad (revAdj D) y i = nonEdgeLoad D y i := by
        unfold nonEdgeLoad revAdj
        refine sum_congr rfl fun j _ => ?_
        by_cases h1 : i ≠ j <;> by_cases h2 : D i j <;> by_cases h3 : D j i <;> simp [h1, h2, h3]
      linarith [hy_sey i]
    have hdot : v ⬝ᵥ (pencilMat D 0 *ᵥ y) = 0 := by
      rw [Matrix.dotProduct_mulVec, hv_null, zero_dotProduct]
    have hyM0_eq : pencilMat D 0 *ᵥ y = 0 := by
      have hnn : ∀ i ∈ (univ : Finset V), 0 ≤ -(v i * (pencilMat D 0 *ᵥ y) i) :=
        fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hv_pos i).le (hyM0 i))
      have hsum0 : ∑ i : V, -(v i * (pencilMat D 0 *ᵥ y) i) = 0 := by
        rw [sum_neg_distrib]; exact neg_eq_zero.mpr hdot
      ext i
      have hi := neg_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (mem_univ i))
      exact (mul_eq_zero.mp hi).resolve_left (hv_pos i).ne'
    have hyu : y = u := by
      have := hu_uniq y hyM0_eq; rwa [hy_sum, one_smul] at this
    subst y
    have huM1_dot : u ⬝ᵥ (pencilMat D 1 *ᵥ u) = 0 := by
      have hdiff : pencilMat D 1 *ᵥ u = pencilMat D 0 *ᵥ u - turnMat D *ᵥ u := by
        ext i; rw [Pi.sub_apply, pencilMat_mulVec_apply, pencilMat_mulVec_apply,
          turnMat_mulVec_apply]; ring
      rw [hdiff, dotProduct_sub, dotProduct_turnMat_self, hu_null, dotProduct_zero, sub_zero]
    have huM1_eq : pencilMat D 1 *ᵥ u = 0 := by
      have hnn : ∀ i ∈ (univ : Finset V), 0 ≤ -(u i * (pencilMat D 1 *ᵥ u) i) :=
        fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hu_pos i).le (hyM1 i))
      have hsum0 : ∑ i : V, -(u i * (pencilMat D 1 *ᵥ u) i) = 0 := by
        rw [sum_neg_distrib]; exact neg_eq_zero.mpr huM1_dot
      ext i
      have hi := neg_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (mem_univ i))
      exact (mul_eq_zero.mp hi).resolve_left (hu_pos i).ne'
    have hu_left : u ᵥ* pencilMat D 0 = 0 := by
      ext j
      have h0 : (pencilMat D 0 *ᵥ u) j = 0 := congrFun hu_null j
      have h1 : (pencilMat D 1 *ᵥ u) j = 0 := congrFun huM1_eq j
      rw [pencilMat_mulVec_apply] at h0 h1
      rw [vecMul_pencilMat_apply]
      norm_num at h0 h1 ⊢
      linarith
    have := hv_uniq u hu_left
    rwa [hu_sum, one_smul] at this

/-- Row-selection matrix `pick D S` matching `RowChoice.pick`: row `i ∈ S` is `M₀`, row `i ∉ S` is `M₁`. -/
def rowPickMat (D : V → V → Prop) [DecidableRel D] (S : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => if i ∈ S then pencilMat D 0 i j else pencilMat D 1 i j

/-- **Theorem R1a (Exact-`3` Matrix Identities & Dual Cone Dichotomy on `RowChoice.Core`):**
On every digraph, `M₀ = 2 M₁ - M₁ᵀ`, `M₁ᵀ = 2 M₁ - M₀`, and `M₀ᵀ = 3 M₁ - 2 M₀` hold identically.
Whenever `B = rowPickMat D S` admits `P ≥ 0` with `B * P = 1`, `P * B = 1`, and `(M₁ * P)_S ≤ 0`:
1. `StrictE (revAdj D)` (`Joint D`: `M₀ y ≤ 0 ∧ M₁ y ≤ 0`) is unconditionally impossible;
2. For every `c ≥ 0` (`x = P *ᵥ c`), `(M₁ᵀ *ᵥ x)_S ≤ -(M₀ *ᵥ x)_S ≤ 0` and
   `(M₀ᵀ *ᵥ x)_S ≤ -2 (M₀ *ᵥ x)_S ≤ 0`;
3. If `¬StrictE D` (`¬Joint (revAdj D)`), then NO nonzero `c ≥ 0` satisfies `(M₁ᵀ *ᵥ (P *ᵥ c))_T ≤ 0`! -/
theorem core_dual_block_identities (hf2 : IsQFree D 2) (S : Finset V)
    {P : Matrix V V ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hBP : rowPickMat D S * P = 1) (hPB : P * rowPickMat D S = 1)
    (hFP : ∀ i ∈ S, ∀ j : V, (pencilMat D 1 * P) i j ≤ 0) :
    (pencilMat D 0 = (2 : ℝ) • pencilMat D 1 - (pencilMat D 1)ᵀ ∧
     (pencilMat D 1)ᵀ = (2 : ℝ) • pencilMat D 1 - pencilMat D 0 ∧
     (pencilMat D 0)ᵀ = (3 : ℝ) • pencilMat D 1 - (2 : ℝ) • pencilMat D 0) ∧
    ¬StrictE (revAdj D) ∧
    (∀ c : V → ℝ, (∀ j, 0 ≤ c j) → ∀ i ∈ S,
      ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c)) i ≤ -(pencilMat D 0 *ᵥ (P *ᵥ c)) i ∧
      ((pencilMat D 0)ᵀ *ᵥ (P *ᵥ c)) i ≤ -2 * (pencilMat D 0 *ᵥ (P *ᵥ c)) i) ∧
    (¬StrictE D → ∀ c : V → ℝ, (∀ j, 0 ≤ c j) → (∃ j, 0 < c j) →
      ∃ t : V, t ∉ S ∧ 0 < ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c)) t) := by
  have hM1T : (pencilMat D 1)ᵀ = (2 : ℝ) • pencilMat D 1 - pencilMat D 0 := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      pencilMat, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; split_ifs <;> ring
  have hM0_id : pencilMat D 0 = (2 : ℝ) • pencilMat D 1 - (pencilMat D 1)ᵀ := by
    rw [hM1T]; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hM0T : (pencilMat D 0)ᵀ = (3 : ℝ) • pencilMat D 1 - (2 : ℝ) • pencilMat D 0 := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      pencilMat, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; split_ifs <;> ring
  have hB_eq : ∀ c : V → ℝ, rowPickMat D S *ᵥ (P *ᵥ c) = c := fun c => by
    rw [Matrix.mulVec_mulVec, hBP, Matrix.one_mulVec]
  have hM0_S : ∀ (c : V → ℝ) (i : V), i ∈ S → (pencilMat D 0 *ᵥ (P *ᵥ c)) i = c i := fun c i hi => by
    have h := congrFun (hB_eq c) i
    simpa only [rowPickMat, Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ↓reduceIte] using h
  have hM1_T : ∀ (c : V → ℝ) (i : V), i ∉ S → (pencilMat D 1 *ᵥ (P *ᵥ c)) i = c i := fun c i hi => by
    have h := congrFun (hB_eq c) i
    simpa only [rowPickMat, Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ↓reduceIte] using h
  have hM1_S_le : ∀ (c : V → ℝ), (∀ j, 0 ≤ c j) → ∀ i ∈ S, (pencilMat D 1 *ᵥ (P *ᵥ c)) i ≤ 0 := by
    intro c hc i hi
    rw [Matrix.mulVec_mulVec]
    exact sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hFP i hi j) (hc j)
  have hno_rev : ¬StrictE (revAdj D) := by
    rintro ⟨y, hy_nn, hy_sum, hy_sey, hy_ch⟩
    have hyB : ∀ i, (rowPickMat D S *ᵥ y) i ≤ 0 := fun i => by
      simp only [rowPickMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        change (pencilMat D 0 *ᵥ y) i ≤ 0
        rw [pencilMat_mulVec_apply, hy_sum]
        have hout : outLoad D y i = inLoad (revAdj D) y i := rfl
        linarith [hy_ch i]
      · simp only [hi, ↓reduceIte]
        change (pencilMat D 1 *ᵥ y) i ≤ 0
        rw [pencilMat_mulVec_apply, hy_sum]
        have hpart := vertex_partition_2free_sp hf2 y i
        rw [hy_sum] at hpart
        have hout : outLoad D y i = inLoad (revAdj D) y i := rfl
        have hne : nonEdgeLoad (revAdj D) y i = nonEdgeLoad D y i := by
          unfold nonEdgeLoad revAdj
          refine sum_congr rfl fun j _ => ?_
          by_cases h1 : i ≠ j <;> by_cases h2 : D i j <;> by_cases h3 : D j i <;> simp [h1, h2, h3]
        linarith [hy_sey i]
    have hy_le0 : ∀ i, y i ≤ 0 := fun i => by
      have h1 : y i = (P *ᵥ (rowPickMat D S *ᵥ y)) i := by
        rw [Matrix.mulVec_mulVec, hPB, Matrix.one_mulVec]
      rw [h1]
      exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hP_nn i j) (hyB j)
    have hsum_le : ∑ i, y i ≤ 0 := sum_nonpos fun i _ => hy_le0 i
    linarith
  have hS_bounds : ∀ c : V → ℝ, (∀ j, 0 ≤ c j) → ∀ i ∈ S,
      ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c)) i ≤ -(pencilMat D 0 *ᵥ (P *ᵥ c)) i ∧
      ((pencilMat D 0)ᵀ *ᵥ (P *ᵥ c)) i ≤ -2 * (pencilMat D 0 *ᵥ (P *ᵥ c)) i := by
    intro c hc i hi
    have h1 : ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c)) i =
        2 * (pencilMat D 1 *ᵥ (P *ᵥ c)) i - (pencilMat D 0 *ᵥ (P *ᵥ c)) i := by
      rw [hM1T, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : ((pencilMat D 0)ᵀ *ᵥ (P *ᵥ c)) i =
        3 * (pencilMat D 1 *ᵥ (P *ᵥ c)) i - 2 * (pencilMat D 0 *ᵥ (P *ᵥ c)) i := by
      rw [hM0T, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hF := hM1_S_le c hc i hi
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hM0_id, hM1T, hM0T⟩, hno_rev, hS_bounds, ?_⟩
  intro hno_fwd c hc ⟨j₀, hj₀⟩
  by_contra hall
  push Not at hall
  let x := P *ᵥ c
  have hx_nn : ∀ i, 0 ≤ x i := fun i => sum_nonneg fun j _ => mul_nonneg (hP_nn i j) (hc j)
  have hx_sum_pos : 0 < ∑ i, x i := by
    by_contra hle
    push Not at hle
    have hx0 : x = 0 := funext fun i =>
      (sum_eq_zero_iff_of_nonneg fun k _ => hx_nn k).mp
        (le_antisymm hle (sum_nonneg fun k _ => hx_nn k)) i (mem_univ i)
    have hc0 : c j₀ = 0 := by
      have := congrFun (hB_eq c) j₀
      rw [show P *ᵥ c = 0 from hx0, Matrix.mulVec_zero, Pi.zero_apply] at this
      exact this.symm
    linarith
  have hM1T_le : ∀ i, ((pencilMat D 1)ᵀ *ᵥ x) i ≤ 0 := fun i => by
    by_cases hi : i ∈ S
    · have h := (hS_bounds c hc i hi).1
      rw [hM0_S c i hi] at h
      linarith [hc i]
    · exact hall i hi
  have hM0T_le : ∀ i, ((pencilMat D 0)ᵀ *ᵥ x) i ≤ 0 := fun i => by
    by_cases hi : i ∈ S
    · have h := (hS_bounds c hc i hi).2
      rw [hM0_S c i hi] at h
      linarith [hc i]
    · have hrel : ((pencilMat D 0)ᵀ *ᵥ x) i =
          2 * ((pencilMat D 1)ᵀ *ᵥ x) i - (pencilMat D 1 *ᵥ x) i := by
        have hid : (pencilMat D 0)ᵀ = (2 : ℝ) • (pencilMat D 1)ᵀ - pencilMat D 1 := by
          rw [hM1T, hM0T]; ext a b; simp; ring
        rw [hid, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrel, hM1_T c i hi]
      linarith [hall i hi, hc i]
  let y : V → ℝ := (∑ i, x i)⁻¹ • x
  have hy_nn : ∀ i, 0 ≤ y i := fun i => mul_nonneg (inv_nonneg.mpr hx_sum_pos.le) (hx_nn i)
  have hy_sum : ∑ i, y i = 1 := by
    simp only [y, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hx_sum_pos.ne'
  apply hno_fwd
  refine ⟨y, hy_nn, hy_sum, fun i => ?_, fun i => ?_⟩
  · have h1 : (y ᵥ* pencilMat D 1) i ≤ 0 := by
      rw [← Matrix.mulVec_transpose, show y = (∑ k, x k)⁻¹ • x from rfl, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx_sum_pos.le) (hM1T_le i)
    rw [vecMul_pencilMat_apply, hy_sum] at h1
    have hpart := vertex_partition_2free_sp hf2 y i
    rw [hy_sum] at hpart
    linarith
  · have h0 : (y ᵥ* pencilMat D 0) i ≤ 0 := by
      rw [← Matrix.mulVec_transpose, show y = (∑ k, x k)⁻¹ • x from rfl, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx_sum_pos.le) (hM0T_le i)
    rw [vecMul_pencilMat_apply, hy_sum] at h0
    linarith

/-- **Theorem R1b (Pure-`T` Dual Witness on `RowChoice.Core`):**
Under the hypotheses of `core_dual_block_identities` plus `¬StrictE D`, there exists a probability
vector `y ∈ Δ_V` supported PURELY on `T = Sᶜ` (`∀ i ∈ S, y i = 0`) such that
`(y ᵥ* ((pencilMat D 1)ᵀ * P)) j ≥ 0` on all of `V` — and strictly `> 0` on all of `V`! -/
theorem core_exists_pureT_dual [Nonempty V] (hf2 : IsQFree D 2) (S : Finset V)
    {P : Matrix V V ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hBP : rowPickMat D S * P = 1) (hPB : P * rowPickMat D S = 1)
    (hFP : ∀ i ∈ S, ∀ j : V, (pencilMat D 1 * P) i j ≤ 0)
    (hno_fwd : ¬StrictE D) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧ (∀ i ∈ S, y i = 0) ∧
      ∀ j : V, 0 < (y ᵥ* ((pencilMat D 1)ᵀ * P)) j := by
  have hex_pos := (core_dual_block_identities hf2 S hP_nn hBP hPB hFP).2.2.2 hno_fwd
  -- `T = {t : V // t ∉ S}` is nonempty (apply `hex_pos` to `c = 1`)
  obtain ⟨t₀, ht₀, _⟩ := hex_pos (fun _ => 1) (fun _ => zero_le_one) ⟨Classical.arbitrary V, one_pos⟩
  let T := {t : V // t ∉ S}
  let _ : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  -- Compactness on the simplex Δ_V yields a uniform positive margin δ > 0
  let Δ : Set (V → ℝ) := {c | (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 1}
  have hΔ_comp : IsCompact Δ := by
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {c : V → ℝ | ∀ j, 0 ≤ c j} := by
        have heq : {c : V → ℝ | ∀ j, 0 ≤ c j} = ⋂ j : V, {c : V → ℝ | 0 ≤ c j} := by ext c; simp
        rw [heq]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
      have h2 : IsClosed {c : V → ℝ | ∑ j, c j = 1} :=
        isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
      exact h1.inter h2
    have hsub : Δ ⊆ Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) 1 := by
      intro c ⟨hc_nn, hc_sum⟩ j _
      refine ⟨hc_nn j, ?_⟩
      have hle : c j ≤ ∑ k : V, c k := single_le_sum (fun k _ => hc_nn k) (mem_univ j)
      linarith
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hΔ_ne : Δ.Nonempty := by
    let v₀ : V := Classical.arbitrary V
    refine ⟨fun j => if j = v₀ then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, by simp⟩
  let f : (V → ℝ) → ℝ := fun c =>
    (univ : Finset T).sup' univ_nonempty fun t => ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c)) t.1
  have hf_cont : Continuous f := by
    have hpt : ∀ t ∈ (univ : Finset T), Continuous fun c : V → ℝ => ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c)) t.1 := by
      intro t _
      have hrew : (fun c : V → ℝ => ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c)) t.1) =
          fun c => ∑ j : V, (((pencilMat D 1)ᵀ * P) t.1 j) * c j := by
        ext c; rw [Matrix.mulVec_mulVec]; rfl
      rw [hrew]
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    exact Continuous.finset_sup'_apply univ_nonempty hpt
  obtain ⟨c_min, hc_min_mem, hc_min⟩ := hΔ_comp.exists_isMinOn hΔ_ne hf_cont.continuousOn
  have hδ_pos : 0 < f c_min := by
    obtain ⟨j₀, _, hj₀⟩ := exists_ne_zero_of_sum_ne_zero (hc_min_mem.2.trans_ne one_ne_zero)
    obtain ⟨t, ht, hpos⟩ := hex_pos c_min hc_min_mem.1 ⟨j₀, (hc_min_mem.1 j₀).lt_of_ne hj₀.symm⟩
    exact hpos.trans_le (le_sup' (fun t : T => ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c_min)) t.1) (mem_univ ⟨t, ht⟩))
  let δ := f c_min / 2
  have hδ : 0 < δ := half_pos hδ_pos
  -- Square padded matrix M : V → V → ℝ: -1 on rows i ∈ S, (M₁ᵀ * P) i j - δ on rows i ∉ S
  let M : V → V → ℝ := fun i j => if i ∈ S then -1 else ((pencilMat D 1)ᵀ * P) i j - δ
  have hnobad : ¬∃ c ∈ BR.FiniteDual.simplex (V := V), ∀ i : V, row M c i < 0 := by
    rintro ⟨c, hc, hlt⟩
    have hfc_ge : f c_min ≤ f c := hc_min ⟨hc.1, hc.2⟩
    have hfc_lt : f c < δ := by
      refine (sup'_lt_iff univ_nonempty).mpr fun t _ => ?_
      have ht := hlt t.1
      have hrow : row M c t.1 = ((pencilMat D 1)ᵀ *ᵥ (P *ᵥ c)) t.1 - δ := by
        unfold row M
        rw [Matrix.mulVec_mulVec]
        simp only [t.2, ↓reduceIte, Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib,
          ← mul_sum, hc.2, mul_one]
      linarith
    dsimp only [δ] at hfc_lt
    linarith
  obtain ⟨q, hq, hcol⟩ := fair_of_no_bad M hnobad
  let mT : ℝ := ∑ i ∈ univ.filter (· ∉ S), q i
  let mS : ℝ := ∑ i ∈ univ.filter (· ∈ S), q i
  have hm_sum : mS + mT = 1 := by
    unfold mS mT
    exact (sum_filter_add_sum_filter_not univ (· ∈ S) q).trans hq.2
  have hmS_nn : 0 ≤ mS := sum_nonneg fun i _ => hq.1 i
  have hmT_pos : 0 < mT := by
    by_contra hle; push Not at hle
    have hmT0 : mT = 0 := le_antisymm hle (sum_nonneg fun i _ => hq.1 i)
    have hq_off : ∀ i, i ∉ S → q i = 0 := fun i hi =>
      (sum_eq_zero_iff_of_nonneg fun k _ => hq.1 k).mp hmT0 i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    have hc0 := hcol (Classical.arbitrary V)
    have hval : col M q (Classical.arbitrary V) = -mS := by
      unfold col M mS
      have h1 : (∑ i : V, q i * if i ∈ S then (-1 : ℝ) else ((pencilMat D 1)ᵀ * P) i (Classical.arbitrary V) - δ) =
          ∑ i : V, if i ∈ S then -q i else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]; ring
        · simp only [hi, ↓reduceIte, hq_off i hi, zero_mul]
      rw [h1, ← sum_filter, sum_neg_distrib]
    linarith
  let y : V → ℝ := fun i => if i ∉ S then q i / mT else 0
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by
    unfold y; split_ifs
    · exact le_rfl
    · exact div_nonneg (hq.1 i) hmT_pos.le
  have hy_S : ∀ i ∈ S, y i = 0 := fun i hi => by simp [y, hi]
  have hy_sum : ∑ i : V, y i = 1 := by
    unfold y
    rw [← sum_filter, ← sum_div]
    exact div_self hmT_pos.ne'
  refine ⟨y, hy_nn, hy_sum, hy_S, fun j => ?_⟩
  have hcj := hcol j
  have hcol_split : col M q j = -mS + mT * ((y ᵥ* ((pencilMat D 1)ᵀ * P)) j - δ) := by
    have hy_vec : mT * (y ᵥ* ((pencilMat D 1)ᵀ * P)) j =
        ∑ i ∈ univ.filter (· ∉ S), q i * (((pencilMat D 1)ᵀ * P) i j) := by
      simp only [Matrix.vecMul, dotProduct, mul_sum, y]
      have h1 : (∑ i : V, mT * ((if i ∉ S then q i / mT else 0) * ((pencilMat D 1)ᵀ * P) i j)) =
          ∑ i : V, if i ∉ S then q i * (((pencilMat D 1)ᵀ * P) i j) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∉ S
        · simp [hi]; field_simp [hmT_pos.ne']
        · simp [hi]
      rw [h1, ← sum_filter]
    have hsplit := sum_filter_add_sum_filter_not univ (· ∈ S) (fun i => q i * M i j)
    have hS_part : (∑ i ∈ univ.filter (· ∈ S), q i * M i j) = -mS := by
      unfold mS
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hiS : i ∈ S := (mem_filter.mp hi).2
      simp only [M, hiS, ↓reduceIte]; ring
    have hT_part : (∑ i ∈ univ.filter (· ∉ S), q i * M i j) =
        (∑ i ∈ univ.filter (· ∉ S), q i * (((pencilMat D 1)ᵀ * P) i j)) - mT * δ := by
      unfold mT
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hiS : i ∉ S := (mem_filter.mp hi).2
      simp only [M, hiS, ↓reduceIte]; ring
    unfold col
    linarith
  have hpos_rhs : 0 < mT * (y ᵥ* ((pencilMat D 1)ᵀ * P)) j := by
    have : 0 < mT * δ := mul_pos hmT_pos hδ
    linarith
  exact pos_of_mul_pos_right hpos_rhs hmT_pos.le

end
end LeanCH.DirectCapstone
