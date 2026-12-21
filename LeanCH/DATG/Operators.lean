import Mathlib

/-!
# DATG Module 2: Arithmetic Operators, Equalizers, and Minimal Strict Inverse

Formalizes `dag_foundation.md` §2 and `dag_turn7_dagt.md` §1 for all integers `q ≥ 3`:
1. Oriented digraph matrices `A`, `F`, `J`, `B = I + qA`, `K = B - J` over `ℤ`, `ℚ`, and `ℝ`,
   and the exact identity `(q - 2) • 1 + q • F = q • J - B - Bᵀ`.
2. `det_B_mod_q` and `det_B_ne_zero_{int,rat,real}`:
   `det(I + qA) ≡ 1 (mod q)` in `ℤ` via `ZMod q`, hence `B` is invertible over `ℚ` and `ℝ`,
   yielding unique equalizers `p = B⁻¹ 1`, `r = B⁻ᵀ 1` with common sum `P = ∑ p = ∑ r`.
3. `equalizer_identities` (`dag_foundation.md` eqs. (2)–(3)):
   exact height identities for `z = ((q - 2) I + q F) p = (qP - 1) 1 - Bᵀ p`,
   `D = z - (q - 2) 1`, `E = R D`, `b = (q - 2) R (1/z) - 1`:
   - `p ⬝ᵥ D = P * δ`
   - `r ⬝ᵥ E = P * δ`
   - `p ⬝ᵥ E = P * δ - ∑ i, p i * (D i - δ)^2`
   - `E i = -(q - 2) * b i + ∑ j, R i j * (D j)^2 / z j` (when `∀ j, z j ≠ 0`).
4. `minimal_strict_inv_nonneg`:
   at a minimum-order strict failure (`K u > 0, u ≥ 0`, no proper induced subgraph has one),
   every strict witness is strictly positive, `K` is invertible with `K⁻¹ ≥ 0` entrywise,
   and consequently `p > 0`, `r > 0`, and `P < 1`.
-/

namespace DATG.Operators

open scoped BigOperators Matrix
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite loopless oriented digraph given by out-neighborhoods `out`. -/
structure OrientedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ v, v ∉ out v
  oriented : ∀ v u, u ∈ out v → v ∉ out u

/-- The undirected gap predicate: distinct vertices with no arc in either direction. -/
def OrientedDigraph.gap (D : OrientedDigraph V) (i j : V) : Prop :=
  i ≠ j ∧ j ∉ D.out i ∧ i ∉ D.out j

instance (D : OrientedDigraph V) (i j : V) : Decidable (D.gap i j) := by
  unfold OrientedDigraph.gap
  infer_instance

/-- Induced subgraph obtained by deleting a single vertex `v`. -/
def OrientedDigraph.deleteVertex (D : OrientedDigraph V) (v : V) :
    OrientedDigraph {w : V // w ≠ v} where
  out x := Finset.univ.filter fun y => y.val ∈ D.out x.val
  loopless x h := D.loopless x.val (Finset.mem_filter.mp h).2
  oriented x y hxy hyx :=
    D.oriented x.val y.val (Finset.mem_filter.mp hxy).2 (Finset.mem_filter.mp hyx).2

/-! ### 1. Integral operators and exact matrix identity -/

/-- Outgoing adjacency matrix `A` over `ℤ`. -/
def adjZ (D : OrientedDigraph V) : Matrix V V ℤ :=
  fun i j => if j ∈ D.out i then 1 else 0

/-- Undirected gap matrix `F = J - I - A - Aᵀ` over `ℤ`. -/
def gapZ (D : OrientedDigraph V) : Matrix V V ℤ :=
  fun i j => if D.gap i j then 1 else 0

/-- All-ones matrix `J` over `ℤ`. -/
def allOnesZ (V : Type*) : Matrix V V ℤ :=
  fun _ _ => 1

/-- Closed CH operator `B = I + q A` over `ℤ`. -/
def BZ (q : ℕ) (D : OrientedDigraph V) : Matrix V V ℤ :=
  (1 : Matrix V V ℤ) + (q : ℤ) • adjZ D

/-- Strict CH operator `K = B - J` over `ℤ`. -/
def KZ (q : ℕ) (D : OrientedDigraph V) : Matrix V V ℤ :=
  BZ q D - allOnesZ V

/-- Exact integral matrix identity `(q - 2) I + q F = q J - B - Bᵀ`. -/
theorem gap_matrix_identity_int (q : ℕ) (D : OrientedDigraph V) :
    ((q : ℤ) - 2) • (1 : Matrix V V ℤ) + (q : ℤ) • gapZ D =
      (q : ℤ) • allOnesZ V - BZ q D - (BZ q D)ᵀ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul, BZ, adjZ, gapZ, allOnesZ]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, OrientedDigraph.gap, ne_eq, not_true_eq_false, false_and, D.loopless i]
    ring
  · by_cases hji : j ∈ D.out i
    · have hij' : i ∉ D.out j := D.oriented i j hji
      have hne' : j ≠ i := Ne.symm hij
      simp only [hij, hne', hji, hij', ↓reduceIte, OrientedDigraph.gap, and_false, false_and,
        not_true_eq_false]
      ring
    · by_cases hij' : i ∈ D.out j
      · have hne' : j ≠ i := Ne.symm hij
        simp only [hij, hne', hji, hij', ↓reduceIte, OrientedDigraph.gap, and_false,
          not_true_eq_false]
        ring
      · have hne' : j ≠ i := Ne.symm hij
        simp only [hij, hne', hji, hij', ↓reduceIte, OrientedDigraph.gap, ne_eq,
          not_false_eq_true, and_self]
        ring

/-! ### 2. `det B ≡ 1 (mod q)` and invertibility over `ℚ` and `ℝ` -/

/-- `det(I + q A) ≡ 1 (mod q)` in `ℤ`. -/
theorem det_B_mod_q (q : ℕ) (D : OrientedDigraph V) :
    (BZ q D).det ≡ 1 [ZMOD (q : ℤ)] := by
  have hmap : (BZ q D).map (Int.castRingHom (ZMod q)) = (1 : Matrix V V (ZMod q)) := by
    ext i j
    simp only [Matrix.map_apply, BZ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
    by_cases hij : i = j <;> simp [hij]
  have hdet : ((BZ q D).det : ZMod q) = 1 := by
    have h1 := (Int.castRingHom (ZMod q)).map_det (BZ q D)
    rw [RingHom.mapMatrix_apply, hmap, Matrix.det_one] at h1
    simpa using h1
  exact (ZMod.intCast_eq_intCast_iff (BZ q D).det 1 q).mp (by simpa using hdet)

/-- For `q ≥ 2`, `det(I + q A) ≠ 0` in `ℤ`. -/
theorem det_B_ne_zero_int {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    (BZ q D).det ≠ 0 := by
  intro h0
  have hmod := det_B_mod_q q D
  rw [h0] at hmod
  have hdvd : (q : ℤ) ∣ 1 - 0 := hmod.dvd
  have : (q : ℤ) ∣ 1 := by simpa using hdvd
  have hle : q ≤ 1 := by
    have := Int.le_of_dvd one_pos this
    exact_mod_cast this
  omega

/-- Cast of a `ℤ`-matrix to a commutative ring `R`. -/
def matCast (R : Type*) [CommRing R] (M : Matrix V V ℤ) : Matrix V V R :=
  M.map (Int.castRingHom R)

/-- Over `ℚ`, `det(I + q A) ≠ 0` for `q ≥ 2`. -/
theorem det_B_ne_zero_rat {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    (matCast ℚ (BZ q D)).det ≠ 0 := by
  have h1 := (Int.castRingHom ℚ).map_det (BZ q D)
  rw [RingHom.mapMatrix_apply] at h1
  change ((BZ q D).det : ℚ) = (matCast ℚ (BZ q D)).det at h1
  rw [← h1]
  exact_mod_cast det_B_ne_zero_int hq D

/-- Over `ℝ`, `det(I + q A) ≠ 0` for `q ≥ 2`. -/
theorem det_B_ne_zero_real {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    (matCast ℝ (BZ q D)).det ≠ 0 := by
  have h1 := (Int.castRingHom ℝ).map_det (BZ q D)
  rw [RingHom.mapMatrix_apply] at h1
  change ((BZ q D).det : ℝ) = (matCast ℝ (BZ q D)).det at h1
  rw [← h1]
  exact_mod_cast det_B_ne_zero_int hq D

/-- Closed CH operator `B = I + q A` over `ℝ`. -/
noncomputable def BR (q : ℕ) (D : OrientedDigraph V) : Matrix V V ℝ := matCast ℝ (BZ q D)

/-- Strict CH operator `K = B - J` over `ℝ`. -/
noncomputable def KR (q : ℕ) (D : OrientedDigraph V) : Matrix V V ℝ := matCast ℝ (KZ q D)

/-- Gap matrix `F` over `ℝ`. -/
noncomputable def FR (D : OrientedDigraph V) : Matrix V V ℝ := matCast ℝ (gapZ D)

/-- All-ones matrix `J` over `ℝ`. -/
noncomputable def JR (V : Type*) : Matrix V V ℝ := matCast ℝ (allOnesZ V)

/-- Closed CH operator `B = I + q A` over `ℚ`. -/
def BQ (q : ℕ) (D : OrientedDigraph V) : Matrix V V ℚ := matCast ℚ (BZ q D)

/-- Over `ℚ`, `B = I + q A` is invertible for `q ≥ 2`. -/
lemma isUnit_det_B_rat {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    IsUnit (BQ q D).det :=
  (det_B_ne_zero_rat hq D).isUnit

/-- Over `ℝ`, `B = I + q A` is invertible for `q ≥ 2`. -/
lemma isUnit_det_B_real {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    IsUnit (BR q D).det :=
  (det_B_ne_zero_real hq D).isUnit

/-- Unique rational right equalizer `p = B⁻¹ 1`. -/
noncomputable def pQ (q : ℕ) (D : OrientedDigraph V) : V → ℚ := (BQ q D)⁻¹.mulVec (fun _ => 1)

/-- Unique rational left equalizer `r = B⁻ᵀ 1`. -/
noncomputable def rQ (q : ℕ) (D : OrientedDigraph V) : V → ℚ := (BQ q D)ᵀ⁻¹.mulVec (fun _ => 1)

/-- Unique real right equalizer `p = B⁻¹ 1`. -/
noncomputable def pR (q : ℕ) (D : OrientedDigraph V) : V → ℝ := (BR q D)⁻¹.mulVec (fun _ => 1)

/-- Unique real left equalizer `r = B⁻ᵀ 1`. -/
noncomputable def rR (q : ℕ) (D : OrientedDigraph V) : V → ℝ := (BR q D)ᵀ⁻¹.mulVec (fun _ => 1)

/-- Common equalizer mass `P = ∑ p = ∑ r` over `ℝ`. -/
noncomputable def massP (q : ℕ) (D : OrientedDigraph V) : ℝ := ∑ i : V, pR q D i

lemma BR_mulVec_pR {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    (BR q D).mulVec (pR q D) = fun _ => 1 := by
  unfold pR
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_B_real hq D), Matrix.one_mulVec]

lemma BR_transpose_mulVec_rR {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    (BR q D)ᵀ.mulVec (rR q D) = fun _ => 1 := by
  have hu : IsUnit (BR q D)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_det_B_real hq D
  unfold rR
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

lemma eq_pR_of_mulVec_eq_one {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) {u : V → ℝ}
    (hu : (BR q D).mulVec u = fun _ => 1) : u = pR q D := by
  unfold pR
  rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_B_real hq D),
    Matrix.one_mulVec]

lemma eq_rR_of_transpose_mulVec_eq_one {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) {u : V → ℝ}
    (hu : (BR q D)ᵀ.mulVec u = fun _ => 1) : u = rR q D := by
  have hdet : IsUnit (BR q D)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_det_B_real hq D
  unfold rR
  rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Rational right equalizer satisfies `B p = 1` and is unique. -/
theorem BQ_mulVec_pQ_unique {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    (BQ q D).mulVec (pQ q D) = (fun _ => 1) ∧
    ∀ u : V → ℚ, (BQ q D).mulVec u = (fun _ => 1) → u = pQ q D := by
  refine ⟨?_, ?_⟩
  · unfold pQ
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_B_rat hq D), Matrix.one_mulVec]
  · intro u hu
    unfold pQ
    rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_B_rat hq D),
      Matrix.one_mulVec]

/-- Common equalizer mass: `∑ p_i = ∑ r_i` over `ℚ`. -/
theorem sum_pQ_eq_sum_rQ {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    ∑ i : V, pQ q D i = ∑ i : V, rQ q D i := by
  have hp : (BQ q D).mulVec (pQ q D) = fun _ => 1 := (BQ_mulVec_pQ_unique hq D).1
  have hu : IsUnit (BQ q D)ᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_det_B_rat hq D
  have hr : (BQ q D)ᵀ.mulVec (rQ q D) = fun _ => 1 := by
    unfold rQ
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  calc ∑ i : V, pQ q D i
      = (fun _ => (1 : ℚ)) ⬝ᵥ pQ q D := by simp [dotProduct]
    _ = ((BQ q D)ᵀ.mulVec (rQ q D)) ⬝ᵥ pQ q D := by rw [hr]
    _ = rQ q D ⬝ᵥ ((BQ q D).mulVec (pQ q D)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = rQ q D ⬝ᵥ (fun _ => 1) := by rw [hp]
    _ = ∑ i : V, rQ q D i := by simp [dotProduct]

/-- Common equalizer mass: `∑ p_i = ∑ r_i` over `ℝ`. -/
theorem sum_pR_eq_sum_rR {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    ∑ i : V, pR q D i = ∑ i : V, rR q D i := by
  have hp := BR_mulVec_pR hq D
  have hr := BR_transpose_mulVec_rR hq D
  calc ∑ i : V, pR q D i
      = (fun _ => (1 : ℝ)) ⬝ᵥ pR q D := by simp [dotProduct]
    _ = ((BR q D)ᵀ.mulVec (rR q D)) ⬝ᵥ pR q D := by rw [hr]
    _ = rR q D ⬝ᵥ ((BR q D).mulVec (pR q D)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = rR q D ⬝ᵥ (fun _ => 1) := by rw [hp]
    _ = ∑ i : V, rR q D i := by simp [dotProduct]

/-! ### 3. Equalizer height identities (`dag_foundation.md` eqs. (2)–(3)) -/

/-- Exact real matrix identity `(q - 2) I + q F = q J - B - Bᵀ`. -/
theorem gap_matrix_identity_real (q : ℕ) (D : OrientedDigraph V) :
    ((q : ℝ) - 2) • (1 : Matrix V V ℝ) + (q : ℝ) • FR D =
      (q : ℝ) • JR V - BR q D - (BR q D)ᵀ := by
  have h := congrArg (matCast ℝ) (gap_matrix_identity_int q D)
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [matCast, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul, Int.coe_castRingHom] at hij ⊢
  simpa [FR, JR, BR, matCast, Matrix.transpose_apply, Matrix.one_apply] using hij

/-- Stochastic matrix `R = B diag(p)`. -/
noncomputable def Rmat (q : ℕ) (D : OrientedDigraph V) : Matrix V V ℝ :=
  BR q D * Matrix.diagonal (pR q D)

/-- Height vector `z = ((q - 2) I + q F) p`. -/
noncomputable def heightZ (q : ℕ) (D : OrientedDigraph V) : V → ℝ :=
  (((q : ℝ) - 2) • (1 : Matrix V V ℝ) + (q : ℝ) • FR D).mulVec (pR q D)

/-- Height deviation `D_i = z_i - (q - 2)`. -/
noncomputable def devD (q : ℕ) (D : OrientedDigraph V) : V → ℝ :=
  fun i => heightZ q D i - ((q : ℝ) - 2)

/-- Arithmetic row quantity `E = R D`. -/
noncomputable def rowE (q : ℕ) (D : OrientedDigraph V) : V → ℝ :=
  (Rmat q D).mulVec (devD q D)

/-- Reciprocal row quantity `b = (q - 2) R (1 / z) - 1`. -/
noncomputable def recB (q : ℕ) (D : OrientedDigraph V) : V → ℝ :=
  fun i => ((q : ℝ) - 2) * (Rmat q D).mulVec (fun j => (heightZ q D j)⁻¹) i - 1

/-- Every row of `R = B diag(p)` sums to `1`. -/
lemma Rmat_row_sum {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) (i : V) :
    ∑ j : V, Rmat q D i j = 1 := by
  have h1 : (Rmat q D).mulVec (fun _ => 1) = (BR q D).mulVec (pR q D) := by
    unfold Rmat
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext j
    simp [Matrix.mulVec_diagonal]
  have := congrFun h1 i
  rw [BR_mulVec_pR hq D] at this
  simpa [Matrix.mulVec, dotProduct] using this

/-- `rᵀ R = pᵀ`. -/
lemma rR_vecMul_Rmat {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) :
    (Rmat q D).vecMul (rR q D) = pR q D := by
  have : (rR q D) ᵥ* (Rmat q D) = ((rR q D) ᵥ* (BR q D)) ᵥ* Matrix.diagonal (pR q D) := by
    unfold Rmat
    exact (Matrix.vecMul_vecMul _ _ _).symm
  have hrB : (rR q D) ᵥ* (BR q D) = fun _ => 1 := by
    rw [← Matrix.mulVec_transpose]
    exact BR_transpose_mulVec_rR hq D
  change (rR q D) ᵥ* (Rmat q D) = pR q D
  rw [this, hrB]
  ext j
  simp [Matrix.vecMul_diagonal]

/-- When `p > 0` and `q ≥ 3`, every height `z_i` is strictly positive. -/
theorem heightZ_pos_of_pR_pos {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    (hp : ∀ i, 0 < pR q D i) (i : V) :
    0 < heightZ q D i := by
  have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hgap_nn : 0 ≤ (FR D).mulVec (pR q D) i := by
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [FR, matCast, Matrix.map_apply, gapZ, Int.coe_castRingHom]
    by_cases hg : D.gap i j
    · simp only [hg, ↓reduceIte, Int.cast_one, one_mul]; exact (hp j).le
    · simp [hg]
  have hz_eq : heightZ q D i = ((q : ℝ) - 2) * pR q D i + (q : ℝ) * (FR D).mulVec (pR q D) i := by
    simp [heightZ, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hz_eq]
  have h1 : 0 < ((q : ℝ) - 2) * pR q D i := mul_pos hqm2 (hp i)
  have h2 : 0 ≤ (q : ℝ) * (FR D).mulVec (pR q D) i := mul_nonneg (Nat.cast_nonneg q) hgap_nn
  linarith

/-- All equalizer height identities from `dag_foundation.md` eqs. (2)–(3). -/
theorem equalizer_identities {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) :
    let P := massP q D
    let δ := (q : ℝ) * (P - 1)
    let p := pR q D
    let r := rR q D
    let z := heightZ q D
    let d := devD q D
    let E := rowE q D
    let R := Rmat q D
    let h := (q : ℝ) - 2
    -- (a) z = (qP - 1) 1 - Bᵀ p
    (∀ i, z i = ((q : ℝ) * P - 1) - ((BR q D)ᵀ.mulVec p) i) ∧
    -- (b) Bᵀ p = (1 + δ) 1 - D
    (∀ i, ((BR q D)ᵀ.mulVec p) i = (1 + δ) - d i) ∧
    -- (c) pᵀ D = P * δ
    (p ⬝ᵥ d = P * δ) ∧
    -- (d) rᵀ E = P * δ
    (r ⬝ᵥ E = P * δ) ∧
    -- (e) pᵀ E = P * δ - ∑ i, p_i * (D_i - δ)^2
    (p ⬝ᵥ E = P * δ - ∑ i : V, p i * (d i - δ) ^ 2) ∧
    -- (f) E_i = -h * b_i + ∑ j, R_{ij} D_j^2 / z_j (whenever ∀ j, z_j ≠ 0)
    ((∀ j, z j ≠ 0) → ∀ i, E i = -h * recB q D i + ∑ j : V, R i j * (d j) ^ 2 / z j) := by
  intro P δ p r z d E R h
  have hq2 : 2 ≤ q := by omega
  have hBp : (BR q D).mulVec p = fun _ => 1 := BR_mulVec_pR hq2 D
  have hJp : ∀ i : V, (JR V).mulVec p i = P := by
    intro i
    simp [JR, matCast, allOnesZ, Matrix.mulVec, dotProduct, P, massP, p]
  have ha : ∀ i, z i = ((q : ℝ) * P - 1) - ((BR q D)ᵀ.mulVec p) i := by
    intro i
    have hid := gap_matrix_identity_real q D
    have hmv := congrFun (congrArg (fun M => M.mulVec p) hid) i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hBp, hJp] at hmv
    exact hmv
  have hb : ∀ i, ((BR q D)ᵀ.mulVec p) i = (1 + δ) - d i := by
    intro i
    have hi := ha i
    simp only [d, devD, z, δ] at hi ⊢
    linarith
  have hpp : p ⬝ᵥ ((BR q D)ᵀ.mulVec p) = P := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBp]
    simp [dotProduct, P, massP, p]
  have hc : p ⬝ᵥ d = P * δ := by
    have hsum : p ⬝ᵥ ((BR q D)ᵀ.mulVec p) = (1 + δ) * P - p ⬝ᵥ d := by
      calc p ⬝ᵥ ((BR q D)ᵀ.mulVec p)
          = ∑ i : V, p i * ((1 + δ) - d i) :=
            Finset.sum_congr rfl fun i _ => by rw [hb i]
        _ = (1 + δ) * ∑ i : V, p i - ∑ i : V, p i * d i := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (∑ i, p i)]
        _ = (1 + δ) * P - p ⬝ᵥ d := rfl
    linarith only [hpp, hsum]
  have hd : r ⬝ᵥ E = P * δ := by
    change r ⬝ᵥ (R.mulVec d) = P * δ
    rw [Matrix.dotProduct_mulVec]
    have hrR : r ᵥ* R = p := rR_vecMul_Rmat hq2 D
    rw [hrR]
    exact hc
  have he : p ⬝ᵥ E = P * δ - ∑ i : V, p i * (d i - δ) ^ 2 := by
    have hpR : ∀ j : V, (p ᵥ* R) j = p j * (1 + δ - d j) := by
      intro j
      have h1 : (p ᵥ* R) j = ((p ᵥ* BR q D) ᵥ* Matrix.diagonal p) j := by
        change (p ᵥ* (BR q D * Matrix.diagonal p)) j = _
        rw [Matrix.vecMul_vecMul]
      have h2 : (p ᵥ* BR q D) j = ((BR q D)ᵀ.mulVec p) j := by
        rw [← Matrix.mulVec_transpose]
      rw [h1, Matrix.vecMul_diagonal, h2, hb j]
      ring
    have hlhs : p ⬝ᵥ E = ∑ j : V, p j * ((1 + δ - d j) * d j) := by
      change p ⬝ᵥ (R.mulVec d) = _
      rw [Matrix.dotProduct_mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpR j]; ring
    have hrhs_exp : ∑ i : V, p i * (d i - δ) ^ 2 =
        (∑ i : V, p i * (d i) ^ 2) - 2 * δ * (p ⬝ᵥ d) + δ ^ 2 * P := by
      have hterm : ∀ i : V, p i * (d i - δ) ^ 2 =
          p i * (d i) ^ 2 - (2 * δ) * (p i * d i) + δ ^ 2 * p i := fun i => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    have hlhs_exp : ∑ j : V, p j * ((1 + δ - d j) * d j) =
        (1 + δ) * (p ⬝ᵥ d) - ∑ j : V, p j * (d j) ^ 2 := by
      have hterm : ∀ j : V, p j * ((1 + δ - d j) * d j) =
          (1 + δ) * (p j * d j) - p j * (d j) ^ 2 := fun j => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hlhs, hlhs_exp, hrhs_exp, hc]
    ring
  have hf : (∀ j, z j ≠ 0) → ∀ i, E i = -h * recB q D i + ∑ j : V, R i j * (d j) ^ 2 / z j := by
    intro hz i
    have hsumR : ∑ j : V, R i j = 1 := Rmat_row_sum hq2 D i
    have hpt : ∀ j : V, -h * (h * (R i j * (z j)⁻¹)) + R i j * (d j) ^ 2 / z j =
        R i j * (d j - h) := by
      intro j
      have hzj : z j ≠ 0 := hz j
      have hdj : d j = z j - h := rfl
      rw [hdj]
      field_simp
      ring
    symm
    calc -h * recB q D i + ∑ j : V, R i j * (d j) ^ 2 / z j
        = -h * (h * ∑ j : V, R i j * (z j)⁻¹ - 1) + ∑ j : V, R i j * (d j) ^ 2 / z j := rfl
      _ = h + ∑ j : V, (-h * (h * (R i j * (z j)⁻¹)) + R i j * (d j) ^ 2 / z j) := by
            rw [Finset.sum_add_distrib]
            have hneg : ∑ j : V, -h * (h * (R i j * (z j)⁻¹)) =
                -(h * (h * ∑ j : V, R i j * (z j)⁻¹)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hneg]
            ring
      _ = h + ∑ j : V, R i j * (d j - h) := by
            congr 1; exact Finset.sum_congr rfl fun j _ => hpt j
      _ = h + (∑ j : V, R i j * d j - h * ∑ j : V, R i j) := by
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = E i := by rw [hsumR, mul_one]; change h + (E i - h) = E i; ring
  exact ⟨ha, hb, hc, hd, he, hf⟩

/-! ### 4. Minimal strict CH obstruction: `K⁻¹ ≥ 0`, `p > 0`, `r > 0`, `P < 1` -/

/-- A strict CH(`q`) witness on `D`: `u ≥ 0` and `(K u)_i > 0` for all `i`. -/
def IsStrictWitness (q : ℕ) (D : OrientedDigraph V) (u : V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ i, 0 < ((KR q D).mulVec u) i)

/-- Entrywise formula for `(K u)_i = u_i + q ∑_{j ∈ O_i} u_j - ∑_j u_j`. -/
lemma KR_mulVec_apply {W : Type*} [Fintype W] [DecidableEq W]
    (q : ℕ) (M : OrientedDigraph W) (u : W → ℝ) (i : W) :
    ((KR q M).mulVec u) i = u i + (q : ℝ) * ∑ j ∈ M.out i, u j - ∑ j : W, u j := by
  simp only [KR, matCast, KZ, BZ, adjZ, allOnesZ, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Int.coe_castRingHom]
  have hsplit : ∑ j : W, ((if i = j then (1 : ℤ) else 0) +
        (q : ℤ) * (if j ∈ M.out i then 1 else 0) - 1 : ℤ) * u j =
      (∑ j : W, if i = j then u j else 0) +
      (q : ℝ) * (∑ j : W, if j ∈ M.out i then u j else 0) -
      ∑ j : W, u j := by
    have hpt : ∀ j : W, (((if i = j then (1 : ℤ) else 0) +
          (q : ℤ) * (if j ∈ M.out i then 1 else 0) - 1 : ℤ) : ℝ) * u j =
        (if i = j then u j else 0) + (q : ℝ) * (if j ∈ M.out i then u j else 0) - u j := by
      intro j
      by_cases h1 : i = j <;> by_cases h2 : j ∈ M.out i <;> simp [h1, h2]
      ring
    calc ∑ j : W, (((if i = j then (1 : ℤ) else 0) +
            (q : ℤ) * (if j ∈ M.out i then 1 else 0) - 1 : ℤ) : ℝ) * u j
        = ∑ j : W, ((if i = j then u j else 0) +
            (q : ℝ) * (if j ∈ M.out i then u j else 0) - u j) :=
          Finset.sum_congr rfl fun j _ => hpt j
      _ = (∑ j : W, if i = j then u j else 0) +
          (q : ℝ) * (∑ j : W, if j ∈ M.out i then u j else 0) -
          ∑ j : W, u j := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ j : W, if i = j then u j else 0) = u i := by simp
  have h2 : (∑ j : W, if j ∈ M.out i then u j else 0) = ∑ j ∈ M.out i, u j := by
    rw [← Finset.sum_filter]
    congr 1; ext j; simp
  simpa [h1, h2] using hsplit

/-- At a minimum-order strict CH(`q`) failure (one admitting a strict witness `K u > 0, u ≥ 0`
such that no single-vertex deletion admits one):
1. every strict witness is strictly positive;
2. `K v ≥ 0 ⇒ v ≥ 0`;
3. `K` is invertible with `K⁻¹ ≥ 0` entrywise;
4. `p > 0`, `r > 0`, and `P < 1`. -/
theorem minimal_strict_inv_nonneg {q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    (hwin : ∃ u : V → ℝ, IsStrictWitness q D u)
    (hmin : ∀ v : V, ¬ ∃ u : {w : V // w ≠ v} → ℝ, IsStrictWitness q (D.deleteVertex v) u) :
    (∀ u : V → ℝ, IsStrictWitness q D u → ∀ i, 0 < u i) ∧
    (∀ v : V → ℝ, (∀ i, 0 ≤ ((KR q D).mulVec v) i) → ∀ i, 0 ≤ v i) ∧
    IsUnit (KR q D).det ∧
    (∀ i j, 0 ≤ (KR q D)⁻¹ i j) ∧
    (∀ i, 0 < pR q D i) ∧
    (∀ i, 0 < rR q D i) ∧
    massP q D < 1 := by
  -- (1) Every strict witness is strictly positive.
  have hstrict_pos : ∀ u : V → ℝ, IsStrictWitness q D u → ∀ i, 0 < u i := by
    intro u ⟨hu_nn, hu_pos⟩ i
    by_contra hle
    have hui : u i = 0 := le_antisymm (not_lt.mp hle) (hu_nn i)
    refine hmin i ⟨fun x => u x.val, fun x => hu_nn x.val, fun x => ?_⟩
    have hsub_eq : ((KR q (D.deleteVertex i)).mulVec (fun y => u y.val)) x =
        ((KR q D).mulVec u) x.val := by
      rw [KR_mulVec_apply, KR_mulVec_apply]
      have hout : ∑ y ∈ (D.deleteVertex i).out x, u y.val = ∑ j ∈ D.out x.val, u j := by
        have h1 : ∑ y ∈ (D.deleteVertex i).out x, u y.val =
            ∑ j ∈ (D.out x.val).erase i, u j := by
          refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
          · intro y hy
            exact Finset.mem_erase.mpr ⟨y.property, (Finset.mem_filter.mp hy).2⟩
          · intro y₁ _ y₂ _ hEq; exact Subtype.ext hEq
          · intro j hj
            have ⟨hji, hjo⟩ := Finset.mem_erase.mp hj
            exact ⟨⟨j, hji⟩, Finset.mem_filter.mpr ⟨mem_univ _, hjo⟩, rfl⟩
          · intro _ _; rfl
        rw [h1]
        by_cases hmem : i ∈ D.out x.val
        · rw [← Finset.add_sum_erase _ _ hmem, hui, zero_add]
        · rw [Finset.erase_eq_of_notMem hmem]
      have hall : ∑ y : {w : V // w ≠ i}, u y.val = ∑ j : V, u j := by
        have h1 : ∑ y : {w : V // w ≠ i}, u y.val = ∑ j ∈ (univ : Finset V).erase i, u j := by
          refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
          · intro y _; exact Finset.mem_erase.mpr ⟨y.property, mem_univ _⟩
          · intro y₁ _ y₂ _ hEq; exact Subtype.ext hEq
          · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [h1, ← Finset.add_sum_erase _ _ (mem_univ i), hui, zero_add]
      rw [hout, hall]
    rw [hsub_eq]
    exact hu_pos x.val
  -- (2) Monotonicity: K v ≥ 0 ⇒ v ≥ 0.
  have hmono : ∀ v : V → ℝ, (∀ i, 0 ≤ ((KR q D).mulVec v) i) → ∀ i, 0 ≤ v i := by
    intro v hv_K i
    by_contra hneg
    have hvi : v i < 0 := not_le.mp hneg
    obtain ⟨u, hu⟩ := hwin
    have hu_pos : ∀ k, 0 < u k := hstrict_pos u hu
    let S : Finset V := Finset.univ.filter fun k => v k < 0
    have hS_ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hvi⟩⟩
    obtain ⟨j0, hj0_mem, hj0_min⟩ :=
      Finset.exists_min_image S (fun k => u k / (-v k)) hS_ne
    have hvj0 : v j0 < 0 := (Finset.mem_filter.mp hj0_mem).2
    set t : ℝ := u j0 / (-v j0) with ht_def
    have ht_pos : 0 < t := div_pos (hu_pos j0) (neg_pos.mpr hvj0)
    let w : V → ℝ := fun k => u k + t * v k
    have hw_nn : ∀ k, 0 ≤ w k := by
      intro k
      by_cases hk : v k < 0
      · have hle : t ≤ u k / (-v k) := hj0_min k (Finset.mem_filter.mpr ⟨mem_univ k, hk⟩)
        have hm := mul_le_mul_of_nonneg_right hle (neg_pos.mpr hk).le
        rw [div_mul_cancel₀ _ (neg_pos.mpr hk).ne'] at hm
        change 0 ≤ u k + t * v k
        linarith only [hm]
      · have hvk : 0 ≤ v k := not_lt.mp hk
        exact add_nonneg (hu_pos k).le (mul_nonneg ht_pos.le hvk)
    have hw_K : ∀ k, 0 < ((KR q D).mulVec w) k := by
      intro k
      have hlin : ((KR q D).mulVec w) k =
          ((KR q D).mulVec u) k + t * ((KR q D).mulVec v) k := by
        have hw_eq : w = u + t • v := rfl
        rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul]
        rfl
      rw [hlin]
      exact add_pos_of_pos_of_nonneg (hu.2 k) (mul_nonneg ht_pos.le (hv_K k))
    have hw_j0 : w j0 = 0 := by
      change u j0 + (u j0 / (-v j0)) * v j0 = 0
      field_simp [hvj0.ne]
      ring
    exact (hstrict_pos w ⟨hw_nn, hw_K⟩ j0).ne' hw_j0
  -- (3) Invertibility of KR.
  have hinj : Function.Injective (KR q D).mulVec := by
    intro v₁ v₂ hEq
    have hzero : (KR q D).mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    have hnn : ∀ i, 0 ≤ (v₁ - v₂) i := hmono (v₁ - v₂) fun i => by rw [hzero]; exact le_rfl
    have hnp : ∀ i, 0 ≤ -(v₁ - v₂) i := hmono (-(v₁ - v₂)) fun i => by
      rw [Matrix.mulVec_neg, hzero, neg_zero]; exact le_rfl
    ext i
    have h1 := hnn i
    have h2 := hnp i
    simp only [Pi.sub_apply] at h1 h2
    linarith only [h1, h2]
  have hunitK : IsUnit (KR q D).det := by
    have hdet_ne : (KR q D).det ≠ 0 := by
      intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hv_ne (hinj (by rw [hv0, Matrix.mulVec_zero]))
    exact hdet_ne.isUnit
  -- (4) Entrywise nonnegativity of H = KR⁻¹.
  set H : Matrix V V ℝ := (KR q D)⁻¹ with hH_def
  have hKH : KR q D * H = 1 := Matrix.mul_nonsing_inv _ hunitK
  have hHK : H * KR q D = 1 := Matrix.nonsing_inv_mul _ hunitK
  have hH_nn : ∀ i j, 0 ≤ H i j := by
    intro i j
    have hv : ∀ k, 0 ≤ ((KR q D).mulVec (fun l => H l j)) k := by
      intro k
      have h1 : ((KR q D).mulVec (fun l => H l j)) k = (KR q D * H) k j := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [h1, hKH, Matrix.one_apply]
      by_cases hkj : k = j <;> simp [hkj]
    exact hmono (fun l => H l j) hv i
  -- (5) p > 0, r > 0, P < 1.
  let w : V → ℝ := H.mulVec (fun _ => 1)
  let w' : V → ℝ := Hᵀ.mulVec (fun _ => 1)
  have hKw : (KR q D).mulVec w = fun _ => 1 := by
    change (KR q D).mulVec (H.mulVec (fun _ => 1)) = _
    rw [Matrix.mulVec_mulVec, hKH, Matrix.one_mulVec]
  have hw_nn : ∀ i, 0 ≤ w i := fun i => by
    simp only [w, Matrix.mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg fun j _ => hH_nn i j
  have hw_pos : ∀ i, 0 < w i := hstrict_pos w ⟨hw_nn, fun i => by rw [hKw]; exact zero_lt_one⟩
  set S : ℝ := ∑ i : V, w i with hS_def
  have hS_pos : 0 < S := by
    obtain ⟨i0⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (hw_pos i0) (Finset.single_le_sum (fun i _ => hw_nn i) (mem_univ i0))
  have h1S_pos : 0 < 1 + S := by linarith only [hS_pos]
  have hBR_KR : BR q D = KR q D + JR V := by
    ext i j
    simp only [BR, KR, JR, matCast, KZ, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Int.coe_castRingHom, Int.cast_sub]
    ring
  have hp_eq : pR q D = fun i => (1 + S)⁻¹ * w i := by
    symm
    refine eq_pR_of_mulVec_eq_one hq D ?_
    ext i
    have hsm : (BR q D).mulVec (fun j => (1 + S)⁻¹ * w j) i =
        (1 + S)⁻¹ * ((BR q D).mulVec w i) := by
      have : (fun j => (1 + S)⁻¹ * w j) = (1 + S)⁻¹ • w := rfl
      rw [this, Matrix.mulVec_smul]; rfl
    rw [hsm, hBR_KR, Matrix.add_mulVec, Pi.add_apply, hKw]
    have hJw : (JR V).mulVec w i = S := by
      simp [JR, matCast, allOnesZ, Matrix.mulVec, dotProduct, S]
    rw [hJw]
    field_simp [h1S_pos.ne']
  have hp_pos : ∀ i, 0 < pR q D i := by
    intro i; rw [hp_eq]; exact mul_pos (inv_pos.mpr h1S_pos) (hw_pos i)
  have hP_lt : massP q D < 1 := by
    unfold massP
    rw [hp_eq, ← Finset.mul_sum, ← hS_def]
    rw [inv_mul_lt_iff₀ h1S_pos]
    linarith only [hS_pos]
  have hKw' : (KR q D)ᵀ.mulVec w' = fun _ => 1 := by
    change (KR q D)ᵀ.mulVec (Hᵀ.mulVec (fun _ => 1)) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hHK, Matrix.transpose_one, Matrix.one_mulVec]
  have hw'_eq : ∀ i, w' i = ∑ j : V, H j i := fun i => by
    simp [w', Matrix.mulVec, dotProduct]
  have hw_eq : ∀ i, w i = ∑ j : V, H i j := fun i => by
    simp [w, Matrix.mulVec, dotProduct]
  have hS'_eq : ∑ i : V, w' i = S := by
    simp_rw [hw'_eq]
    rw [Finset.sum_comm]
    change ∑ j : V, ∑ i : V, H j i = ∑ i : V, w i
    simp_rw [hw_eq]
  have hr_eq : rR q D = fun i => (1 + S)⁻¹ * w' i := by
    symm
    refine eq_rR_of_transpose_mulVec_eq_one hq D ?_
    ext i
    have hsm : (BR q D)ᵀ.mulVec (fun j => (1 + S)⁻¹ * w' j) i =
        (1 + S)⁻¹ * ((BR q D)ᵀ.mulVec w' i) := by
      have : (fun j => (1 + S)⁻¹ * w' j) = (1 + S)⁻¹ • w' := rfl
      rw [this, Matrix.mulVec_smul]; rfl
    rw [hsm, hBR_KR, Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply, hKw']
    have hJw' : (JR V)ᵀ.mulVec w' i = S := by
      simp [JR, matCast, allOnesZ, Matrix.mulVec, dotProduct, hS'_eq]
    rw [hJw']
    field_simp [h1S_pos.ne']
  have hw'_pos : ∀ i, 0 < w' i := by
    intro i
    have hne : ∃ j : V, H j i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hcol := congrFun (congrFun hKH i) i
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hcol
      have : ∑ k : V, KR q D i k * H k i = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hall k, mul_zero]
      linarith only [hcol, this]
    obtain ⟨j, hj⟩ := hne
    have hj_pos : 0 < H j i := lt_of_le_of_ne (hH_nn j i) (Ne.symm hj)
    rw [hw'_eq]
    exact lt_of_lt_of_le hj_pos
      (Finset.single_le_sum (f := fun k : V => H k i) (fun k _ => hH_nn k i) (mem_univ j))
  have hr_pos : ∀ i, 0 < rR q D i := by
    intro i; rw [hr_eq]; exact mul_pos (inv_pos.mpr h1S_pos) (hw'_pos i)
  exact ⟨hstrict_pos, hmono, hunitK, hH_nn, hp_pos, hr_pos, hP_lt⟩

end DATG.Operators
