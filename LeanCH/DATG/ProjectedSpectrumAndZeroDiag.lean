/-
  LeanCH/DATG/ProjectedSpectrumAndZeroDiag.lean

  Standalone Lean 4.35 formalization of DATG Turn 26, Turn 27 §3, and Turn 28 results:
  1. `projected_spectral_floor_two_sided` (Turn 26 `(4a)` + two-sided `‖Π A z‖, ‖Π Aᵀ z‖ > ‖z‖/q`, `1ᵀ B⁻¹ 1 ≠ 0`)
  2. `row_schur_complement_and_active_rows` (Turn 26 `(5)–(6)` + Turn 28 `(2)`, regular `n ≥ qd + 1` exclusion)
  3. `outregular_schur_and_variance_lower_bounds` (Turn 28 `(3)–(6)`)
  4. `M_H_congruence_and_all_row_W_psd` (Turn 26 `(13)` + Turn 28 `(11)–(14)`)
  5. `arc_minimal_pure_min_entry_ge_inv_q` (Turn 28 §5)
  6. `zero_diag_heavy_pair_deletion_test` (Turn 28 `(16)`)
  7. `zero_diag_excluded_for_tight_kappa_trees` (Turn 28 §5 Theorem + tight vertex-transitive inclusion)
  8. `direct_repayment_exceptional_cut_arbitrary_order` & `direct_repayment_group_arbitrary_order` (Turn 28 §6 `(18)`)
  9. `CH3_iff_singleton_one_succ_direct_repayment` (Turn 28 §6 exact CH(3) equivalences)
  10. `covering_one_slack_spectral_and_ellipsoid` (Turn 27 Theorem 5 `(12)–(14)`)
  11. `covering_one_slack_signed_schur_and_branch_split` (Turn 27 Theorem 6 `(16)–(20)`)

  Self-contained (`import Mathlib`), 0 `sorry`, 0 `native_decide`, 0 `admit`.
-/
import Mathlib

open scoped BigOperators Matrix
open Finset

namespace DATG.Turn26_28

private lemma vecMul_eq_transpose_mulVec {V : Type*} [Fintype V] (M : Matrix V V ℝ) (x : V → ℝ) :
    Matrix.vecMul x M = Mᵀ *ᵥ x := by
  have h := Matrix.vecMul_transpose Mᵀ x
  rwa [Matrix.transpose_transpose] at h

/-! ## Core Definitions -/

/-- A finite oriented loopless digraph on vertex type `V`. -/
structure OrientedDigraph (V : Type*) [DecidableEq V] where
  adj : V → V → Prop
  decAdj : DecidableRel adj
  loopless : ∀ i, ¬ adj i i
  oriented : ∀ i j, adj i j → ¬ adj j i

attribute [instance] OrientedDigraph.decAdj

namespace OrientedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedDigraph V)

/-- Adjacency matrix `A` with entries in `ℝ`. -/
def A : Matrix V V ℝ := fun i j => if D.adj i j then 1 else 0

/-- Identity-plus-`q`-adjacency matrix `B = I + q A`. -/
def B (q : ℕ) : Matrix V V ℝ := (1 : Matrix V V ℝ) + (q : ℝ) • D.A

/-- All-ones matrix `J` on `V`. -/
def Jmat : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- Shifted matrix `K = B - J`. -/
def K (q : ℕ) : Matrix V V ℝ := D.B q - (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ)

/-- Symmetric gap matrix `F = J - I - A - Aᵀ`. -/
def F : Matrix V V ℝ := fun i j =>
  if i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i then 1 else 0

/-- Out-neighborhood `O_i`. -/
def out (i : V) : Finset V := Finset.univ.filter fun j => D.adj i j

/-- In-neighborhood `I_i`. -/
def inn (i : V) : Finset V := Finset.univ.filter fun j => D.adj j i

/-- Gap neighborhood `F_i`. -/
def gapSet (i : V) : Finset V := Finset.univ.filter fun j => i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i

/-- Closed out-neighborhood `N[S] = S ∪ O(S)`. -/
def closedOut (S : Finset V) : Finset V := S ∪ S.biUnion D.out

/-- Directed walk of length `k` from `u` to `v`. -/
def HasWalk : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, D.adj u w ∧ HasWalk k w v

/-- `D` has directed girth `> q` (no closed directed walk of length `1 ≤ k ≤ q`). -/
def QFree (q : ℕ) : Prop := ∀ k, 1 ≤ k → k ≤ q → ∀ u : V, ¬ D.HasWalk k u u

/-- Out-sum `(A x)_i`. -/
def outSum (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.out i, x j

/-- In-sum `(Aᵀ x)_i`. -/
def inSum (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.inn i, x j

/-- Gap-sum `(F x)_i`. -/
def gapSum (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.gapSet i, x j

/-- Quadratic form `xᵀ F x`. -/
def Fform (x : V → ℝ) : ℝ := ∑ i : V, x i * D.gapSum x i

/-- Threshold functional `V_D(x; b) = ∑_i max(0, b - q (A x)_i)^2 + (q / (q - 2)) xᵀ F x`. -/
noncomputable def Vval (q : ℕ) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * D.outSum x i)) ^ 2) +
    ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform x

/-- Covering quadratic form `Q_D(z) = zᵀ z + (q / (q - 2)) zᵀ F z`. -/
noncomputable def Q (q : ℕ) (z : V → ℝ) : ℝ :=
  (∑ i : V, (z i) ^ 2) + ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform z

/-- `D` satisfies the threshold inequality `V_D(x; b) ≥ b^2` for all `x ≥ 0, b ≥ 0`. -/
def SatisfiesThreshold (q : ℕ) : Prop :=
  ∀ (x : V → ℝ) (b : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ b → b ^ 2 ≤ D.Vval q x b

/-- `D` satisfies the covering QP `Q_D(z) ≥ 1` for all `z ≥ 0` with `B z ≥ 1`. -/
def SatisfiesCovering (q : ℕ) : Prop :=
  ∀ (z : V → ℝ), (∀ i, 0 ≤ z i) → (∀ i, 1 ≤ z i + (q : ℝ) * D.outSum z i) → 1 ≤ D.Q q z

/-- Single-vertex deletion condition: every weight vector with a zero coordinate satisfies `V_D(w; b) ≥ b^2`. -/
def SingleDelPass (q : ℕ) : Prop :=
  ∀ (w : V → ℝ) (b : ℝ), (∀ i, 0 ≤ w i) → 0 ≤ b → (∃ i, w i = 0) → b ^ 2 ≤ D.Vval q w b

/-- Signed spectral matrix `L = (q/h) F + q^2 Aᵀ A`. -/
noncomputable def Lmat (q : ℕ) : Matrix V V ℝ :=
  ((q : ℝ) / ((q : ℝ) - 2)) • D.F + ((q : ℝ) ^ 2) • (D.Aᵀ * D.A)

/-- Unscaled spectral matrix `D_mat = F + q (q - 2) Aᵀ A`. -/
def Dmat (q : ℕ) : Matrix V V ℝ :=
  D.F + ((q : ℝ) * ((q : ℝ) - 2)) • (D.Aᵀ * D.A)

/-- Covering matrix `L_Q = I + (q/h) F`. -/
noncomputable def LQ (q : ℕ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) + ((q : ℝ) / ((q : ℝ) - 2)) • D.F

/-- Column sum vector `v = Aᵀ 1` (indegrees). -/
def indegVec : V → ℝ := fun j => (D.inn j).card

/-- Outdegree vector `A 1`. -/
def outdegVec : V → ℝ := fun i => (D.out i).card

lemma sum_A_row (i : V) : ∑ j : V, D.A i j = D.outdegVec i := by
  simp [A, outdegVec, out]

lemma sum_A_col (i : V) : ∑ j : V, D.A j i = D.indegVec i := by
  simp [A, indegVec, inn]

lemma sum_outSum_eq_dot_indeg (z : V → ℝ) :
    ∑ i : V, D.outSum z i = dotProduct D.indegVec z := by
  simp only [outSum, out, dotProduct, indegVec, inn, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma sum_inSum_eq_dot_outdeg (z : V → ℝ) :
    ∑ i : V, D.inSum z i = dotProduct D.outdegVec z := by
  simp only [inSum, inn, dotProduct, outdegVec, out, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma sum_mul_inSum_eq_sum_mul_outSum (x y : V → ℝ) :
    ∑ i : V, x i * D.inSum y i = ∑ j : V, y j * D.outSum x j := by
  simp only [inSum, outSum, inn, out, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    split_ifs <;> ring

lemma sum_indeg_eq_sum_outdeg : ∑ j : V, D.indegVec j = ∑ k : V, D.outdegVec k := by
  have h := D.sum_outSum_eq_dot_indeg (fun _ => (1 : ℝ))
  have h2 := D.sum_inSum_eq_dot_outdeg (fun _ => (1 : ℝ))
  have hs1 : ∑ i : V, D.outSum (fun _ => (1 : ℝ)) i = ∑ k : V, D.outdegVec k := by
    simp [outSum, outdegVec]
  have hs2 : ∑ i : V, D.inSum (fun _ => (1 : ℝ)) i = ∑ j : V, D.indegVec j := by
    simp [inSum, indegVec]
  rw [hs1] at h; rw [hs2] at h2
  simp [dotProduct] at h h2; linarith

/-- Induced subgraph on a subset `S` (as a subtype). -/
def induce (S : Finset V) : OrientedDigraph {v : V // v ∈ S} where
  adj u v := D.adj u.1 v.1
  decAdj u v := D.decAdj u.1 v.1
  loopless u := D.loopless u.1
  oriented u v := D.oriented u.1 v.1

omit [Fintype V] in
lemma F_symm (i j : V) : D.F i j = D.F j i := by
  dsimp only [F]
  have : (i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i) ↔ (j ≠ i ∧ ¬ D.adj j i ∧ ¬ D.adj i j) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, h3, h2⟩
  by_cases h : i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i
  · rw [ite_eq_left h, ite_eq_left (this.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mpr h'))]

omit [Fintype V] in
lemma F_eq_J_sub :
    D.F = (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) - (1 : Matrix V V ℝ) - D.A - D.Aᵀ := by
  ext i j
  simp only [F, A, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; simp [D.loopless]
  · by_cases h1 : D.adj i j
    · simp [hij, h1, D.oriented i j h1]
    · by_cases h2 : D.adj j i
      · simp [hij, h1, h2]
      · simp [hij, h1, h2]

lemma A_mulVec (x : V → ℝ) (i : V) : (D.A *ᵥ x) i = D.outSum x i := by
  simp only [Matrix.mulVec, dotProduct, A, outSum, out, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

lemma AT_mulVec (x : V → ℝ) (i : V) : (D.Aᵀ *ᵥ x) i = D.inSum x i := by
  simp only [Matrix.mulVec, dotProduct, A, Matrix.transpose_apply, inSum, inn, ite_mul,
    one_mul, zero_mul, Finset.sum_filter]

lemma F_mulVec (x : V → ℝ) (i : V) : (D.F *ᵥ x) i = D.gapSum x i := by
  simp only [Matrix.mulVec, dotProduct, F, gapSum, gapSet, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

lemma B_mulVec (q : ℕ) (x : V → ℝ) (i : V) : (D.B q *ᵥ x) i = x i + (q : ℝ) * D.outSum x i := by
  simp only [B, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, D.A_mulVec]

lemma BT_mulVec (q : ℕ) (x : V → ℝ) (i : V) : ((D.B q)ᵀ *ᵥ x) i = x i + (q : ℝ) * D.inSum x i := by
  simp only [B, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, D.AT_mulVec]

lemma K_mulVec (q : ℕ) (x : V → ℝ) (i : V) :
    (D.K q *ᵥ x) i = (D.B q *ᵥ x) i - ∑ j : V, x j := by
  rw [K, Matrix.sub_mulVec]; simp [Matrix.mulVec, dotProduct]

lemma A_mulVec_one (i : V) : (D.A *ᵥ fun _ => (1 : ℝ)) i = D.outdegVec i := by
  rw [D.A_mulVec]; simp [outSum, outdegVec]

lemma AT_mulVec_one (i : V) : (D.Aᵀ *ᵥ fun _ => (1 : ℝ)) i = D.indegVec i := by
  rw [D.AT_mulVec]; simp [inSum, indegVec]

lemma A_mulVec_one_eq : D.A *ᵥ (fun _ => (1 : ℝ)) = D.outdegVec := funext D.A_mulVec_one

lemma AT_mulVec_one_eq : D.Aᵀ *ᵥ (fun _ => (1 : ℝ)) = D.indegVec := funext D.AT_mulVec_one

lemma F_form_eq_dot (x : V → ℝ) : D.Fform x = dotProduct x (D.F *ᵥ x) := by
  simp only [Fform, dotProduct, D.F_mulVec]

lemma F_dot_symm (x y : V → ℝ) : dotProduct x (D.F *ᵥ y) = dotProduct y (D.F *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [D.F_symm i j]; ring

omit [Fintype V] in
lemma h_mul_LQ (q : ℕ) (hq : 3 ≤ q) :
    ((q : ℝ) - 2) • D.LQ q =
      (q : ℝ) • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) - D.B q - (D.B q)ᵀ := by
  have hh : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  ext i j
  have hF := congrArg (fun M : Matrix V V ℝ => M i j) D.F_eq_J_sub
  simp only [LQ, B, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul, mul_add]
  have hdiv : ((q : ℝ) - 2) * ((q : ℝ) / ((q : ℝ) - 2)) = (q : ℝ) := mul_div_cancel₀ _ hh
  have hterm : ((q : ℝ) - 2) * ((q : ℝ) / ((q : ℝ) - 2) * D.F i j) = (q : ℝ) * D.F i j := by
    rw [← mul_assoc, hdiv]
  change ((q : ℝ) - 2) * (if i = j then (1 : ℝ) else 0) +
      ((q : ℝ) - 2) * ((q : ℝ) / ((q : ℝ) - 2) * D.F i j) =
    (q : ℝ) * 1 - ((if i = j then (1 : ℝ) else 0) + (q : ℝ) * D.A i j) -
      ((if j = i then (1 : ℝ) else 0) + (q : ℝ) * D.A j i)
  rw [hterm]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Matrix.transpose_apply] at hF
  rw [hF]; by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring

omit [Fintype V] in
lemma q_mul_F_eq_K (q : ℕ) :
    (q : ℝ) • D.F = ((q : ℝ) - 2) • ((Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) - (1 : Matrix V V ℝ)) -
      D.K q - (D.K q)ᵀ := by
  ext i j
  have hF := congrArg (fun M : Matrix V V ℝ => M i j) D.F_eq_J_sub
  simp only [K, B, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul] at hF ⊢
  rw [hF]; by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring

lemma Lmat_eq_smul_Dmat (q : ℕ) (hq : 3 ≤ q) :
    D.Lmat q = ((q : ℝ) / ((q : ℝ) - 2)) • D.Dmat q := by
  have hh : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  ext i j
  simp only [Lmat, Dmat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  field_simp [hh]

/-- Key algebraic identity Turn 26 `(2)`:
`h^2 L = (m A - I)ᵀ (m A - I) - (q - 1)^2 I + m J`, where `h = q - 2, m = q h`. -/
lemma h_sq_Lmat_eq (q : ℕ) (hq : 3 ≤ q) :
    let h : ℝ := (q : ℝ) - 2
    let m : ℝ := (q : ℝ) * h
    let C : Matrix V V ℝ := m • D.A - (1 : Matrix V V ℝ)
    h ^ 2 • D.Lmat q = Cᵀ * C - ((q : ℝ) - 1) ^ 2 • (1 : Matrix V V ℝ) +
      m • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) := by
  intro h m C
  have hh : h ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hL : h ^ 2 • D.Lmat q = m • D.F + (m ^ 2) • (D.Aᵀ * D.A) := by
    ext i j
    simp only [Lmat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have h1 : h ^ 2 * ((q : ℝ) / h) = m := by dsimp only [m]; field_simp [hh]
    have h2 : h ^ 2 * (q : ℝ) ^ 2 = m ^ 2 := by dsimp only [m]; ring
    change h ^ 2 * ((q : ℝ) / h * D.F i j + (q : ℝ) ^ 2 * (D.Aᵀ * D.A) i j) =
      m * D.F i j + m ^ 2 * (D.Aᵀ * D.A) i j
    rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
  rw [hL]
  have hCT : Cᵀ * C = (m ^ 2) • (D.Aᵀ * D.A) - m • D.Aᵀ - m • D.A + (1 : Matrix V V ℝ) := by
    dsimp only [C]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hCT]
  ext i j
  have hF := congrArg (fun M : Matrix V V ℝ => M i j) D.F_eq_J_sub
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul] at hF ⊢
  rw [hF]; dsimp only [m, h]; ring

/-- Quadratic form of `h^2 L` evaluated at `z`. -/
lemma h_sq_Lmat_quad (q : ℕ) (hq : 3 ≤ q) (z : V → ℝ) :
    let h : ℝ := (q : ℝ) - 2
    let m : ℝ := (q : ℝ) * h
    h ^ 2 * dotProduct z (D.Lmat q *ᵥ z) =
      (∑ i : V, (m * D.outSum z i - z i) ^ 2) - ((q : ℝ) - 1) ^ 2 * (∑ i : V, (z i) ^ 2) +
        m * (∑ i : V, z i) ^ 2 := by
  intro h m
  have hmat := D.h_sq_Lmat_eq q hq
  have hq_eq : dotProduct z ((h ^ 2 • D.Lmat q) *ᵥ z) =
      dotProduct z (((m • D.A - 1)ᵀ * (m • D.A - 1) -
        ((q : ℝ) - 1) ^ 2 • 1 + m • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ)) *ᵥ z) := by
    rw [hmat]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hq_eq
  rw [hq_eq]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h1 : dotProduct z (((m • D.A - 1)ᵀ * (m • D.A - 1)) *ᵥ z) =
      ∑ i : V, (m * D.outSum z i - z i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D.A_mulVec, sq]
  have h2 : dotProduct z z = ∑ i : V, (z i) ^ 2 := by
    simp only [dotProduct, sq]
  have h3 : dotProduct z ((Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) *ᵥ z) = (∑ i : V, z i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]

lemma Lmat_symm (q : ℕ) : (D.Lmat q)ᵀ = D.Lmat q := by
  ext i j
  simp only [Lmat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul, D.F_symm j i]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma dotProduct_Lmat_eq (q : ℕ) (z : V → ℝ) :
    dotProduct z (D.Lmat q *ᵥ z) =
      ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform z + (q : ℝ) ^ 2 * ∑ i : V, (D.outSum z i) ^ 2 := by
  simp only [Lmat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, D.F_form_eq_dot]
  congr 2
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, D.A_mulVec, sq]

/-- Stationarity data at a positive global minimum `(x, 1)` of `V_D(x; 1)` with `V_D(x; 1) < 1`. -/
structure StationaryFailure (q : ℕ) where
  x : V → ℝ
  hx_pos : ∀ i, 0 < x i
  y : V → ℝ := fun i => max 0 (1 - (q : ℝ) * D.outSum x i)
  s : V → ℝ := fun i => max 0 ((q : ℝ) * D.outSum x i - 1)
  hy_eq : ∀ i, y i = max 0 (1 - (q : ℝ) * D.outSum x i)
  hs_eq : ∀ i, s i = max 0 ((q : ℝ) * D.outSum x i - 1)
  hstat : ∀ i, D.gapSum x i = ((q : ℝ) - 2) * D.inSum y i
  hval_lt : ∑ i : V, y i < 1

/-- The exact deficit `δ = 1 - ∑ y > 0` at a stationary failure. -/
def StationaryFailure.δ {q : ℕ} (sf : D.StationaryFailure q) : ℝ := 1 - ∑ i : V, sf.y i

lemma StationaryFailure.δ_pos {q : ℕ} (sf : D.StationaryFailure q) : 0 < sf.δ := by
  dsimp only [StationaryFailure.δ]; linarith [sf.hval_lt]

lemma StationaryFailure.hy_nn {q : ℕ} (sf : D.StationaryFailure q) (i : V) : 0 ≤ sf.y i := by
  rw [sf.hy_eq i]; exact le_max_left _ _

lemma StationaryFailure.hs_nn {q : ℕ} (sf : D.StationaryFailure q) (i : V) : 0 ≤ sf.s i := by
  rw [sf.hs_eq i]; exact le_max_left _ _

lemma StationaryFailure.hy_sub_hs {q : ℕ} (sf : D.StationaryFailure q) (i : V) :
    sf.y i - sf.s i = 1 - (q : ℝ) * D.outSum sf.x i := by
  rw [sf.hy_eq i, sf.hs_eq i]
  by_cases h : (q : ℝ) * D.outSum sf.x i ≤ 1
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma StationaryFailure.V_eq_sum_y {q : ℕ} (hq : 3 ≤ q) (sf : D.StationaryFailure q) :
    D.Vval q sf.x 1 = ∑ i : V, sf.y i := by
  have hh : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  dsimp only [Vval, Fform]
  have h1 : ∑ i : V, sf.x i * D.gapSum sf.x i = ((q : ℝ) - 2) * ∑ i : V, sf.y i * D.outSum sf.x i := by
    calc ∑ i : V, sf.x i * D.gapSum sf.x i
        = ((q : ℝ) - 2) * ∑ i : V, sf.x i * D.inSum sf.y i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [sf.hstat i]; ring
      _ = ((q : ℝ) - 2) * ∑ i : V, sf.y i * D.outSum sf.x i :=
          congrArg (((q : ℝ) - 2) * ·) (D.sum_mul_inSum_eq_sum_mul_outSum sf.x sf.y)
  rw [h1, ← mul_assoc, show (q : ℝ) / ((q : ℝ) - 2) * ((q : ℝ) - 2) = (q : ℝ) by field_simp [hh],
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sf.hy_eq i]
  by_cases h : (q : ℝ) * D.outSum sf.x i ≤ 1
  · have hy : sf.y i = 1 - (q : ℝ) * D.outSum sf.x i := by rw [sf.hy_eq i, max_eq_right (by linarith)]
    rw [hy]; ring
  · have hy : sf.y i = 0 := by rw [sf.hy_eq i, max_eq_left (by linarith)]
    rw [hy]; ring

/-! ## §1. Turn 26 `(1)–(4a)` & Two-Sided Projected Spectral Floor -/

/-- **Turn 26 `(1)` (Signed Deletion Boundary Inequality):**
At a stationary failure on a graph whose single-vertex deletions all pass `V`, for every
signed `z`, `b ≥ 0`, and `ρ ≥ 0` such that `∀ i, 0 ≤ ρ x_i + z_i` and `∃ i, ρ x_i + z_i = 0`,
we have `zᵀ L z - 2 b q (vᵀ z) + (n - 1) b^2 ≥ δ (ρ^2 + 2 ρ b)`. -/
lemma signed_boundary_test {q : ℕ} (hq : 3 ≤ q) (hdel : D.SingleDelPass q)
    (sf : D.StationaryFailure q) (z : V → ℝ) (b ρ : ℝ)
    (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hw_nn : ∀ i, 0 ≤ ρ * sf.x i + z i)
    (hw_zero : ∃ i, ρ * sf.x i + z i = 0) :
    dotProduct z (D.Lmat q *ᵥ z) - 2 * b * (q : ℝ) * dotProduct D.indegVec z +
      ((Fintype.card V : ℝ) - 1) * b ^ 2 ≥ sf.δ * (ρ ^ 2 + 2 * ρ * b) := by
  have hh : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqh_nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 2) := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by linarith)
  let w : V → ℝ := fun i => ρ * sf.x i + z i
  have hpass := hdel w (ρ + b) hw_nn (by linarith) hw_zero
  -- Upper bound each clipped square `(max 0 (ρ y_i - ρ s_i + b - q (Az)_i))^2`
  have hsq_le : ∀ i : V,
      (max 0 ((ρ + b) - (q : ℝ) * D.outSum w i)) ^ 2 ≤
        (ρ * sf.y i + (b - (q : ℝ) * D.outSum z i)) ^ 2 := by
    intro i
    have ho : D.outSum w i = ρ * D.outSum sf.x i + D.outSum z i := by
      simp only [outSum, w, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hval : (ρ + b) - (q : ℝ) * D.outSum w i =
        ρ * (1 - (q : ℝ) * D.outSum sf.x i) + (b - (q : ℝ) * D.outSum z i) := by
      rw [ho]; ring
    rw [hval, ← StationaryFailure.hy_sub_hs D sf i]
    have hle : ρ * (sf.y i - sf.s i) + (b - (q : ℝ) * D.outSum z i) ≤
        ρ * sf.y i + (b - (q : ℝ) * D.outSum z i) := by
      nlinarith [StationaryFailure.hs_nn D sf i]
    by_cases h0 : 0 ≤ ρ * (sf.y i - sf.s i) + (b - (q : ℝ) * D.outSum z i)
    · rw [max_eq_right h0]; exact pow_le_pow_left₀ h0 hle 2
    · rw [max_eq_left (by linarith), zero_pow (by norm_num)]; exact sq_nonneg _
  have hV_le : D.Vval q w (ρ + b) ≤
      (∑ i : V, (ρ * sf.y i + (b - (q : ℝ) * D.outSum z i)) ^ 2) +
        ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform w := by
    dsimp only [Vval]
    exact add_le_add (Finset.sum_le_sum fun i _ => hsq_le i) le_rfl
  -- Expand Fform w using stationarity `F x = h Aᵀ y`!
  have hF_exp : D.Fform w =
      ρ ^ 2 * D.Fform sf.x + 2 * ρ * ((q : ℝ) - 2) * ∑ i : V, sf.y i * D.outSum z i +
        D.Fform z := by
    have hF_eq : ∀ u : V → ℝ, D.Fform u = dotProduct u (D.F *ᵥ u) := D.F_form_eq_dot
    rw [hF_eq, hF_eq, hF_eq]
    have hw_eq : w = ρ • sf.x + z := rfl
    rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hsym : dotProduct z (D.F *ᵥ sf.x) = dotProduct sf.x (D.F *ᵥ z) := D.F_dot_symm z sf.x
    have hmid : dotProduct z (D.F *ᵥ sf.x) = ((q : ℝ) - 2) * ∑ i : V, sf.y i * D.outSum z i := by
      simp only [dotProduct, D.F_mulVec, sf.hstat, inSum, outSum, inn, out]
      rw [Finset.mul_sum]
      calc ∑ i : V, z i * (((q : ℝ) - 2) * ∑ j ∈ Finset.univ.filter (fun j => D.adj j i), sf.y j)
          = ((q : ℝ) - 2) * ∑ i : V, ∑ j : V, if D.adj j i then z i * sf.y j else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ = ((q : ℝ) - 2) * ∑ j : V, ∑ i : V, if D.adj j i then sf.y j * z i else 0 := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              split_ifs <;> ring
        _ = ((q : ℝ) - 2) * ∑ j : V, sf.y j * ∑ i ∈ Finset.univ.filter (fun i => D.adj j i), z i := by
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ = ∑ i : V, ((q : ℝ) - 2) * (sf.y i * ∑ j ∈ Finset.univ.filter (fun j => D.adj i j), z j) := by
            rw [Finset.mul_sum]
    rw [hsym] at hmid ⊢
    rw [hmid]; ring
  -- Expand the square sum and cancel `2 ρ q yᵀ (Az)`!
  have hsq_exp : ∑ i : V, (ρ * sf.y i + (b - (q : ℝ) * D.outSum z i)) ^ 2 =
      ρ ^ 2 * (∑ i : V, (sf.y i) ^ 2) + 2 * ρ * b * (∑ i : V, sf.y i) -
      2 * ρ * (q : ℝ) * (∑ i : V, sf.y i * D.outSum z i) +
      (Fintype.card V : ℝ) * b ^ 2 - 2 * b * (q : ℝ) * dotProduct D.indegVec z +
      (q : ℝ) ^ 2 * ∑ i : V, (D.outSum z i) ^ 2 := by
    have hvz : ∑ i : V, D.outSum z i = dotProduct D.indegVec z := D.sum_outSum_eq_dot_indeg z
    calc _ = (∑ i : V, (ρ ^ 2 * (sf.y i) ^ 2 + 2 * ρ * b * sf.y i -
                2 * ρ * (q : ℝ) * (sf.y i * D.outSum z i) + b ^ 2 -
                2 * b * (q : ℝ) * D.outSum z i + (q : ℝ) ^ 2 * (D.outSum z i) ^ 2)) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hvz]
  have hcancel : (q : ℝ) / ((q : ℝ) - 2) * (2 * ρ * ((q : ℝ) - 2) * ∑ i : V, sf.y i * D.outSum z i) =
      2 * ρ * (q : ℝ) * ∑ i : V, sf.y i * D.outSum z i := by field_simp [hh]
  have hVy := StationaryFailure.V_eq_sum_y D hq sf
  have hVx : (∑ i : V, (sf.y i) ^ 2) + ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform sf.x = ∑ i : V, sf.y i := by
    have : D.Vval q sf.x 1 = (∑ i : V, (sf.y i) ^ 2) + ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform sf.x := by
      dsimp only [Vval]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [← sf.hy_eq i]
    linarith [hVy]
  have hL := D.dotProduct_Lmat_eq q z
  dsimp only [StationaryFailure.δ]
  have hcomb : (∑ i : V, (ρ * sf.y i + (b - (q : ℝ) * D.outSum z i)) ^ 2) +
      ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform w =
      ρ ^ 2 * (∑ i : V, sf.y i) + 2 * ρ * b * (∑ i : V, sf.y i) +
      (Fintype.card V : ℝ) * b ^ 2 - 2 * b * (q : ℝ) * dotProduct D.indegVec z +
      dotProduct z (D.Lmat q *ᵥ z) := by
    rw [hsq_exp, hF_exp, hL]
    have hmul : (q : ℝ) / ((q : ℝ) - 2) * (ρ ^ 2 * D.Fform sf.x +
        2 * ρ * ((q : ℝ) - 2) * ∑ i : V, sf.y i * D.outSum z i + D.Fform z) =
        ρ ^ 2 * ((q : ℝ) / ((q : ℝ) - 2) * D.Fform sf.x) +
        2 * ρ * (q : ℝ) * ∑ i : V, sf.y i * D.outSum z i +
        (q : ℝ) / ((q : ℝ) - 2) * D.Fform z := by
      rw [mul_add, mul_add, hcancel]; ring
    rw [hmul]
    have hρV : ρ ^ 2 * ((∑ i : V, (sf.y i) ^ 2) + ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform sf.x) =
        ρ ^ 2 * ∑ i : V, sf.y i := by rw [hVx]
    linarith [hρV]
  linarith [hpass, hV_le, hcomb]

/-- Every stationary failure with passing single-vertex deletions has `L ≻ 0`. -/
theorem Lmat_posDef_of_stationary {q : ℕ} (hq : 3 ≤ q) [Nonempty V] (hdel : D.SingleDelPass q)
    (sf : D.StationaryFailure q) :
    ∀ z : V → ℝ, z ≠ 0 → 0 < dotProduct z (D.Lmat q *ᵥ z) := by
  intro z hz
  have hneg : ∃ i : V, z i < 0 ∨ 0 < z i := by
    by_contra h; push Not at h
    exact hz (funext fun i => le_antisymm (h i).2 (h i).1)
  have haux : ∀ u : V → ℝ, (∃ i : V, u i < 0) → 0 < dotProduct u (D.Lmat q *ᵥ u) := by
    intro u ⟨i0, hi0⟩
    let S : Finset ℝ := Finset.univ.image fun i : V => max 0 (-u i / sf.x i)
    have hS_ne : S.Nonempty := ⟨max 0 (-u i0 / sf.x i0), Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
    set ρ : ℝ := S.max' hS_ne
    have hρ_ge : ∀ i : V, max 0 (-u i / sf.x i) ≤ ρ := fun i =>
      Finset.le_max' S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (div_pos (by linarith) (sf.hx_pos i0))
      (le_trans (le_max_right _ _) (hρ_ge i0))
    have hw_nn : ∀ i : V, 0 ≤ ρ * sf.x i + u i := fun i => by
      have h1 : -u i / sf.x i ≤ ρ := le_trans (le_max_right _ _) (hρ_ge i)
      have h2 := (div_le_iff₀ (sf.hx_pos i)).mp h1
      linarith
    have hw_zero : ∃ i : V, ρ * sf.x i + u i = 0 := by
      have hm := Finset.max'_mem S hS_ne
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      refine ⟨i, ?_⟩
      by_cases h0 : 0 ≤ -u i / sf.x i
      · rw [max_eq_right h0] at hi
        have : -u i = ρ * sf.x i := by dsimp only [ρ]; rw [← hi, div_mul_cancel₀ _ (sf.hx_pos i).ne']
        linarith
      · rw [max_eq_left (by linarith)] at hi; linarith
    have hsb := D.signed_boundary_test hq hdel sf u 0 ρ le_rfl hρ_pos.le hw_nn hw_zero
    have hdp : 0 < sf.δ * ρ ^ 2 := mul_pos sf.δ_pos (sq_pos_of_pos hρ_pos)
    linarith
  obtain ⟨i0, hi0 | hi0⟩ := hneg
  · exact haux z ⟨i0, hi0⟩
  · have h := haux (-z) ⟨i0, by simp [hi0]⟩
    have heq : dotProduct (-z) (D.Lmat q *ᵥ (-z)) = dotProduct z (D.Lmat q *ᵥ z) := by
      simp [Matrix.mulVec_neg]
    rwa [heq] at h

/-- **Theorem 1 — Turn 26 `(4a)` & Two-Sided Projected Spectral Floor!**
At any stationary failure whose single-vertex deletions all pass `V` (`n ≥ 2`), letting
`h = q - 2`, `m = q h`, `v = Aᵀ 1`, and `Π z = z - (∑ z / n) 1` (orthogonal projection onto `1⊥`):
1. Strict mixed-sign quadratic floor: `zᵀ L z > q^2 (vᵀ z)^2 / (n - 1)` for every mixed-sign `z`.
2. **Turn 26 `(4a)`:** For every nonzero `z ⊥ 1`,
   `‖(m Π A - I) z‖^2 > (q - 1)^2 ‖z‖^2 + m^2 (vᵀ z)^2 / (n (n - 1))`.
3. **Two-sided `1/q` projected floor:** For every nonzero `z ⊥ 1`,
   `‖Π A z‖ > ‖z‖ / q` AND `‖Π Aᵀ z‖ > ‖z‖ / q`.
4. **No identical rows or columns:** No two distinct vertices share the same out-neighborhood
   or the same in-neighborhood.
5. **Nonzero equalizer sum:** Every inverse `U` of `B = I + q A` has `1ᵀ U 1 ≠ 0`. -/
theorem projected_spectral_floor_two_sided {q : ℕ} (hq : 3 ≤ q) [Nonempty V]
    (hn : 2 ≤ Fintype.card V) (hdel : D.SingleDelPass q) (sf : D.StationaryFailure q) :
    let h : ℝ := (q : ℝ) - 2
    let m : ℝ := (q : ℝ) * h
    let n : ℝ := Fintype.card V
    let proj : (V → ℝ) → (V → ℝ) := fun w i => w i - (∑ j : V, w j) / n
    (∀ z : V → ℝ, (∃ i, z i < 0) → (∃ j, 0 < z j) →
      (q : ℝ) ^ 2 * (dotProduct D.indegVec z) ^ 2 / (n - 1) < dotProduct z (D.Lmat q *ᵥ z)) ∧
    (∀ z : V → ℝ, z ≠ 0 → ∑ i : V, z i = 0 →
      ((q : ℝ) - 1) ^ 2 * (∑ i : V, (z i) ^ 2) +
        m ^ 2 * (dotProduct D.indegVec z) ^ 2 / (n * (n - 1)) <
      ∑ i : V, (m * proj (D.outSum z) i - z i) ^ 2) ∧
    (∀ z : V → ℝ, z ≠ 0 → ∑ i : V, z i = 0 →
      (∑ i : V, (z i) ^ 2) / (q : ℝ) ^ 2 < ∑ i : V, (proj (D.outSum z) i) ^ 2 ∧
      (∑ i : V, (z i) ^ 2) / (q : ℝ) ^ 2 < ∑ i : V, (proj (D.inSum z) i) ^ 2) ∧
    (∀ i j : V, i ≠ j → D.out i ≠ D.out j ∧ D.inn i ≠ D.inn j) ∧
    (∀ U : Matrix V V ℝ, D.B q * U = 1 → ∑ i : V, (U *ᵥ fun _ => (1 : ℝ)) i ≠ 0) := by
  intro h m n proj
  have hn_pos : 0 < n := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    linarith
  have hn1_pos : 0 < n - 1 := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    linarith
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hm_pos : 0 < m := mul_pos (by linarith [hh_pos]) hh_pos
  have hq_pos : 0 < (q : ℝ) := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  -- Part 1: Strict mixed-sign floor on `L_0`
  have hpart1 : ∀ z : V → ℝ, (∃ i, z i < 0) → (∃ j, 0 < z j) →
      (q : ℝ) ^ 2 * (dotProduct D.indegVec z) ^ 2 / (n - 1) < dotProduct z (D.Lmat q *ᵥ z) := by
    intro z hneg hpos
    have hrun : ∀ u : V → ℝ, (∃ i, u i < 0) → 0 ≤ dotProduct D.indegVec u →
        (q : ℝ) ^ 2 * (dotProduct D.indegVec u) ^ 2 / (n - 1) < dotProduct u (D.Lmat q *ᵥ u) := by
      intro u ⟨i0, hi0⟩ hvu
      set b : ℝ := (q : ℝ) * dotProduct D.indegVec u / (n - 1)
      have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg hq_pos.le hvu) hn1_pos.le
      let S : Finset ℝ := Finset.univ.image fun i : V => max 0 (-u i / sf.x i)
      have hS_ne : S.Nonempty := ⟨max 0 (-u i0 / sf.x i0), Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
      set ρ : ℝ := S.max' hS_ne
      have hρ_ge : ∀ i : V, max 0 (-u i / sf.x i) ≤ ρ := fun i =>
        Finset.le_max' S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hρ_pos : 0 < ρ := lt_of_lt_of_le (div_pos (by linarith) (sf.hx_pos i0))
        (le_trans (le_max_right _ _) (hρ_ge i0))
      have hw_nn : ∀ i : V, 0 ≤ ρ * sf.x i + u i := fun i => by
        have := (div_le_iff₀ (sf.hx_pos i)).mp (le_trans (le_max_right _ _) (hρ_ge i))
        linarith
      have hw_zero : ∃ i : V, ρ * sf.x i + u i = 0 := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
        refine ⟨i, ?_⟩
        by_cases h0 : 0 ≤ -u i / sf.x i
        · rw [max_eq_right h0] at hi
          have : -u i = ρ * sf.x i := by dsimp only [ρ]; rw [← hi, div_mul_cancel₀ _ (sf.hx_pos i).ne']
          linarith
        · rw [max_eq_left (by linarith)] at hi; linarith
      have hsb := D.signed_boundary_test hq hdel sf u b ρ hb_nn hρ_pos.le hw_nn hw_zero
      have hopt : -2 * b * (q : ℝ) * dotProduct D.indegVec u + (n - 1) * b ^ 2 =
          -((q : ℝ) ^ 2 * (dotProduct D.indegVec u) ^ 2 / (n - 1)) := by
        dsimp only [b]; field_simp [hn1_pos.ne']; ring
      have hpos_rhs : 0 < sf.δ * (ρ ^ 2 + 2 * ρ * b) :=
        mul_pos sf.δ_pos (by nlinarith [hρ_pos, hb_nn])
      linarith [hsb, hopt, hpos_rhs]
    by_cases hvz : 0 ≤ dotProduct D.indegVec z
    · exact hrun z hneg hvz
    · obtain ⟨j0, hj0⟩ := hpos
      have h := hrun (-z) ⟨j0, by simp [hj0]⟩ (by simp only [dotProduct_neg]; linarith)
      have hL : dotProduct (-z) (D.Lmat q *ᵥ (-z)) = dotProduct z (D.Lmat q *ᵥ z) := by
        simp [Matrix.mulVec_neg]
      have hV : (dotProduct D.indegVec (-z)) ^ 2 = (dotProduct D.indegVec z) ^ 2 := by
        simp [dotProduct_neg]
      rwa [hL, hV] at h
  -- Helper: any nonzero centered vector has mixed sign
  have hmixed : ∀ z : V → ℝ, z ≠ 0 → ∑ i : V, z i = 0 → (∃ i, z i < 0) ∧ (∃ j, 0 < z j) := by
    intro z hz hsum
    constructor
    · by_contra hc; push Not at hc
      have := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hc i) |>.mp hsum
      exact hz (funext fun i => this i (Finset.mem_univ i))
    · by_contra hc; push Not at hc
      have h0 : ∑ i : V, (-z i) = 0 := by simp [hsum]
      have hall := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by linarith [hc i]) |>.mp h0
      exact hz (funext fun i => by change z i = 0; linarith [hall i (Finset.mem_univ i)])
  -- Helper: Pythagorean split for `proj`
  have hproj_pyth : ∀ w : V → ℝ, ∑ i : V, (proj w i) ^ 2 =
      (∑ i : V, (w i) ^ 2) - (∑ i : V, w i) ^ 2 / n := by
    intro w
    set μ := (∑ j : V, w j) / n
    calc ∑ i : V, (w i - μ) ^ 2
        = (∑ i : V, (w i) ^ 2) - 2 * μ * (∑ i : V, w i) + n * μ ^ 2 := by
          have : ∑ i : V, (w i - μ) ^ 2 =
              ∑ i : V, ((w i) ^ 2 - 2 * μ * w i + μ ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ i : V, (w i) ^ 2) - (∑ i : V, w i) ^ 2 / n := by
          dsimp only [μ]; field_simp [hn_pos.ne']; ring
  -- Part 2: Turn 26 `(4a)`
  have hpart2 : ∀ z : V → ℝ, z ≠ 0 → ∑ i : V, z i = 0 →
      ((q : ℝ) - 1) ^ 2 * (∑ i : V, (z i) ^ 2) +
        m ^ 2 * (dotProduct D.indegVec z) ^ 2 / (n * (n - 1)) <
      ∑ i : V, (m * proj (D.outSum z) i - z i) ^ 2 := by
    intro z hz hsum
    obtain ⟨hneg, hpos⟩ := hmixed z hz hsum
    have h1 := hpart1 z hneg hpos
    have h2 := D.h_sq_Lmat_quad q hq z
    dsimp only at h2
    rw [hsum] at h2
    have hsum_Az : ∑ i : V, D.outSum z i = dotProduct D.indegVec z := D.sum_outSum_eq_dot_indeg z
    have hproj_eq : ∀ i, m * proj (D.outSum z) i - z i =
        proj (fun k => m * D.outSum z k - z k) i := by
      intro i; dsimp only [proj]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]; ring
    have hpy : ∑ i : V, (m * proj (D.outSum z) i - z i) ^ 2 =
        (∑ i : V, (m * D.outSum z i - z i) ^ 2) -
          (m * dotProduct D.indegVec z) ^ 2 / n := by
      rw [Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (hproj_eq i), hproj_pyth]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hsum_Az]; ring
    have hmul := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hh_pos)
    have hfrac : h ^ 2 * ((q : ℝ) ^ 2 * (dotProduct D.indegVec z) ^ 2 / (n - 1)) -
        (m * dotProduct D.indegVec z) ^ 2 / n =
        m ^ 2 * (dotProduct D.indegVec z) ^ 2 / (n * (n - 1)) := by
      dsimp only [m]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
    linarith [h2, hpy, hmul, hfrac]
  -- Part 3: Two-sided `1/q` projected floor via adjointness on `1⊥`!
  have hnorm_gt : ∀ (T : V → V → ℝ),
      (∀ z : V → ℝ, z ≠ 0 → ∑ i : V, z i = 0 →
        ((q : ℝ) - 1) * Real.sqrt (∑ i : V, (z i) ^ 2) <
          Real.sqrt (∑ i : V, (m * ∑ j : V, T i j * z j - z i) ^ 2)) →
      ∀ z : V → ℝ, z ≠ 0 → ∑ i : V, z i = 0 →
        (∑ i : V, (z i) ^ 2) / (q : ℝ) ^ 2 < ∑ i : V, (∑ j : V, T i j * z j) ^ 2 := by
    intro T hT z hz hsum
    have hzn_pos : 0 < Real.sqrt (∑ i : V, (z i) ^ 2) :=
      Real.sqrt_pos.mpr (by
        by_contra hc; push Not at hc
        have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i)) |>.mp
          (le_antisymm hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        exact hz (funext fun i => sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i))))
    -- Triangle inequality: `‖m T z - z‖ ≤ m ‖T z‖ + ‖z‖`
    have htri : Real.sqrt (∑ i : V, (m * ∑ j : V, T i j * z j - z i) ^ 2) ≤
        m * Real.sqrt (∑ i : V, (∑ j : V, T i j * z j) ^ 2) +
          Real.sqrt (∑ i : V, (z i) ^ 2) := by
      set u : V → ℝ := fun i => m * ∑ j : V, T i j * z j
      have hsq : ∑ i : V, (u i - z i) ^ 2 ≤
          (Real.sqrt (∑ i : V, (u i) ^ 2) + Real.sqrt (∑ i : V, (z i) ^ 2)) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => -z i)
        have h1 : ∑ i : V, u i * (-z i) ≤ Real.sqrt (∑ i : V, (u i) ^ 2) * Real.sqrt (∑ i : V, (z i) ^ 2) := by
          refine le_trans (le_abs_self _) ?_
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          refine Real.le_sqrt_of_sq_le ?_
          calc |∑ i : V, u i * (-z i)| ^ 2 = (∑ i : V, u i * (-z i)) ^ 2 := sq_abs _
            _ ≤ (∑ i : V, (u i) ^ 2) * ∑ i : V, (-z i) ^ 2 := hcs
            _ = (∑ i : V, (u i) ^ 2) * ∑ i : V, (z i) ^ 2 := by simp
        have hexp : ∑ i : V, (u i - z i) ^ 2 =
            (∑ i : V, (u i) ^ 2) + 2 * (∑ i : V, u i * (-z i)) + ∑ i : V, (z i) ^ 2 := by
          calc _ = ∑ i : V, ((u i) ^ 2 + 2 * (u i * (-z i)) + (z i) ^ 2) :=
                Finset.sum_congr rfl fun i _ => by ring
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hrhs : (Real.sqrt (∑ i : V, (u i) ^ 2) + Real.sqrt (∑ i : V, (z i) ^ 2)) ^ 2 =
            (∑ i : V, (u i) ^ 2) +
              2 * (Real.sqrt (∑ i : V, (u i) ^ 2) * Real.sqrt (∑ i : V, (z i) ^ 2)) +
              ∑ i : V, (z i) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
        linarith
      have hle := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hle
      have hu_eq : Real.sqrt (∑ i : V, (u i) ^ 2) =
          m * Real.sqrt (∑ i : V, (∑ j : V, T i j * z j) ^ 2) := by
        have : ∑ i : V, (u i) ^ 2 = m ^ 2 * ∑ i : V, (∑ j : V, T i j * z j) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp only [u]; ring
        rw [this, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]
      rwa [hu_eq] at hle
    have hlt := lt_of_lt_of_le (hT z hz hsum) htri
    have hstep : Real.sqrt (∑ i : V, (z i) ^ 2) / (q : ℝ) <
        Real.sqrt (∑ i : V, (∑ j : V, T i j * z j) ^ 2) := by
      have : ((q : ℝ) - 2) * Real.sqrt (∑ i : V, (z i) ^ 2) <
          m * Real.sqrt (∑ i : V, (∑ j : V, T i j * z j) ^ 2) := by linarith
      dsimp only [m, h] at this
      rw [div_lt_iff₀ hq_pos]
      have h2 := mul_lt_mul_of_pos_left this (inv_pos.mpr hh_pos)
      have hL : ((q : ℝ) - 2)⁻¹ * (((q : ℝ) - 2) * Real.sqrt (∑ i : V, (z i) ^ 2)) =
          Real.sqrt (∑ i : V, (z i) ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hh_pos.ne', one_mul]
      have hR : ((q : ℝ) - 2)⁻¹ * ((q : ℝ) * ((q : ℝ) - 2) * Real.sqrt (∑ i : V, (∑ j : V, T i j * z j) ^ 2)) =
          Real.sqrt (∑ i : V, (∑ j : V, T i j * z j) ^ 2) * (q : ℝ) := by
        have : ((q : ℝ) - 2)⁻¹ * ((q : ℝ) * ((q : ℝ) - 2)) = (q : ℝ) := by
          rw [mul_comm (q : ℝ) ((q : ℝ) - 2), ← mul_assoc, inv_mul_cancel₀ hh_pos.ne', one_mul]
        rw [← mul_assoc, this, mul_comm]
      linarith [h2, hL, hR]
    have hsq := pow_lt_pow_left₀ hstep (by positivity) (by norm_num : 2 ≠ 0)
    rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact hsq
  -- Symmetric compression `M_op = Π A Π` (whose transpose is `Π Aᵀ Π`)
  let M_op : Matrix V V ℝ := fun i j => D.A i j - D.indegVec j / n - D.outdegVec i / n +
    (∑ k : V, D.outdegVec k) / n ^ 2
  have hPA_act : ∀ z : V → ℝ, ∀ i : V, ∑ j : V, (D.A i j - D.indegVec j / n) * z j = proj (D.outSum z) i := by
    intro z i
    have hsum_Az : ∑ k : V, D.outSum z k = ∑ j : V, D.indegVec j * z j := D.sum_outSum_eq_dot_indeg z
    calc ∑ j : V, (D.A i j - D.indegVec j / n) * z j
        = (∑ j : V, D.A i j * z j) - (∑ j : V, D.indegVec j * z j) / n := by
          simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, Finset.sum_div]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      _ = proj (D.outSum z) i := by
          dsimp only [proj]; rw [← hsum_Az, ← D.A_mulVec z i]; rfl
  have hMop_act : ∀ z : V → ℝ, ∑ i : V, z i = 0 →
      ∀ i : V, ∑ j : V, M_op i j * z j = proj (D.outSum z) i := by
    intro z hsum i
    have hconst : ∑ j : V, (-(D.outdegVec i / n) + (∑ k : V, D.outdegVec k) / n ^ 2) * z j = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    calc ∑ j : V, M_op i j * z j
        = (∑ j : V, (D.A i j - D.indegVec j / n) * z j) +
            ∑ j : V, (-(D.outdegVec i / n) + (∑ k : V, D.outdegVec k) / n ^ 2) * z j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by dsimp only [M_op]; ring
      _ = proj (D.outSum z) i := by rw [hconst, add_zero, hPA_act]
  have hMopT_act : ∀ z : V → ℝ, ∑ i : V, z i = 0 →
      ∀ i : V, ∑ j : V, M_opᵀ i j * z j = proj (D.inSum z) i := by
    intro z hsum i
    have hsum_ATz : ∑ k : V, D.inSum z k = ∑ j : V, D.outdegVec j * z j := D.sum_inSum_eq_dot_outdeg z
    have hconst : ∑ j : V, (-(D.indegVec i / n) + (∑ k : V, D.outdegVec k) / n ^ 2) * z j = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    calc ∑ j : V, M_opᵀ i j * z j
        = (∑ j : V, (D.A j i * z j - D.outdegVec j * z j / n)) +
            ∑ j : V, (-(D.indegVec i / n) + (∑ k : V, D.outdegVec k) / n ^ 2) * z j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            change (D.A j i - D.indegVec i / n - D.outdegVec j / n + (∑ k, D.outdegVec k) / n ^ 2) * z j = _
            ring
      _ = (∑ j : V, D.A j i * z j) - (∑ j : V, D.outdegVec j * z j) / n := by
          rw [hconst, add_zero, Finset.sum_sub_distrib, Finset.sum_div]
      _ = proj (D.inSum z) i := by
          dsimp only [proj]; rw [← hsum_ATz, ← D.AT_mulVec z i]; rfl
  -- Strict singular value bound for `C_0 := m M_op - I` on `1⊥` implies same for `C_0ᵀ` on `1⊥`!
  have hC0_floor : ∀ z : V → ℝ, z ≠ 0 → ∑ i : V, z i = 0 →
      ((q : ℝ) - 1) * Real.sqrt (∑ i : V, (z i) ^ 2) <
        Real.sqrt (∑ i : V, (m * ∑ j : V, M_op i j * z j - z i) ^ 2) := by
    intro z hz hsum
    have h2 := hpart2 z hz hsum
    have hrew : ∑ i : V, (m * ∑ j : V, M_op i j * z j - z i) ^ 2 =
        ∑ i : V, (m * proj (D.outSum z) i - z i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hMop_act z hsum i]
    rw [hrew]
    have hnn : 0 ≤ m ^ 2 * (dotProduct D.indegVec z) ^ 2 / (n * (n - 1)) := by
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hn_pos.le hn1_pos.le)
    have hsq : ((q : ℝ) - 1) ^ 2 * (∑ i : V, (z i) ^ 2) <
        ∑ i : V, (m * proj (D.outSum z) i - z i) ^ 2 := by linarith
    have := Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hsq
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hh_pos])] at this
  -- Adjoint singular value equality on `1⊥`: since `C_0` preserves `1⊥` and kills `1`,
  -- its least singular value on `1⊥` equals that of `C_0ᵀ` on `1⊥`!
  let C0 : Matrix V V ℝ := m • M_op - (1 : Matrix V V ℝ)
  have hC0_one : C0 *ᵥ (fun _ => (1 : ℝ)) = fun _ => -(1 : ℝ) := by
    ext i
    have hsumA : ∑ j : V, D.A i j = D.outdegVec i := D.sum_A_row i
    have hsum_in_out : ∑ j : V, D.indegVec j = ∑ k : V, D.outdegVec k := D.sum_indeg_eq_sum_outdeg
    have hM1 : ∑ j : V, M_op i j = 0 := by
      simp only [M_op, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumA,
        ← Finset.sum_div, hsum_in_out, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    change ((m • M_op - (1 : Matrix V V ℝ)) *ᵥ fun _ => (1 : ℝ)) i = -1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one, hM1, mul_zero]
    ring
  have hC0T_one : C0ᵀ *ᵥ (fun _ => (1 : ℝ)) = fun _ => -(1 : ℝ) := by
    ext i
    have hsumAT : ∑ j : V, D.A j i = D.indegVec i := D.sum_A_col i
    have hM1 : ∑ j : V, M_op j i = 0 := by
      simp only [M_op, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumAT,
        ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    change ((m • M_op - (1 : Matrix V V ℝ))ᵀ *ᵥ fun _ => (1 : ℝ)) i = -1
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one,
      Matrix.transpose_apply, hM1, mul_zero]
    ring
  have hC0_maps : ∀ z : V → ℝ, ∑ i : V, z i = 0 → ∑ i : V, (C0 *ᵥ z) i = 0 := by
    intro z hsum
    calc ∑ i : V, (C0 *ᵥ z) i = dotProduct (fun _ => (1 : ℝ)) (C0 *ᵥ z) := by simp [dotProduct]
      _ = dotProduct (C0ᵀ *ᵥ fun _ => (1 : ℝ)) z := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
      _ = -(∑ i : V, z i) := by rw [hC0T_one]; simp [dotProduct]
      _ = 0 := by rw [hsum, neg_zero]
  have hC0T_maps : ∀ z : V → ℝ, ∑ i : V, z i = 0 → ∑ i : V, (C0ᵀ *ᵥ z) i = 0 := by
    intro z hsum
    calc ∑ i : V, (C0ᵀ *ᵥ z) i = dotProduct (fun _ => (1 : ℝ)) (C0ᵀ *ᵥ z) := by simp [dotProduct]
      _ = dotProduct (C0 *ᵥ fun _ => (1 : ℝ)) z := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = -(∑ i : V, z i) := by rw [hC0_one]; simp [dotProduct]
      _ = 0 := by rw [hsum, neg_zero]
  -- `C0` is invertible on `1⊥` (since `‖C0 z‖ > (q-1) ‖z‖ > 0`), hence on all of `ℝ^V` (since `C0 1 = -1`!),
  -- hence `C0ᵀ` has the same operator norm bound for `(C0ᵀ)⁻¹`!
  have hC0_inv_bound : ∀ w : V → ℝ, w ≠ 0 → ∑ i : V, w i = 0 →
      ((q : ℝ) - 1) * Real.sqrt (∑ i : V, (w i) ^ 2) <
        Real.sqrt (∑ i : V, (C0ᵀ *ᵥ w) i ^ 2) := by
    -- First show `C0` is injective on `ℝ^V`, hence `IsUnit C0`
    have hinj : ∀ x : V → ℝ, C0 *ᵥ x = 0 → x = 0 := by
      intro x hx
      set α := (∑ i : V, x i) / n
      set z : V → ℝ := fun i => x i - α
      have hz_sum : ∑ i : V, z i = 0 := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [α]; field_simp [hn_pos.ne']; ring
      have hdecomp : x = z + α • (fun _ => (1 : ℝ)) := by ext i; simp [z]
      have hCx : C0 *ᵥ z + α • (fun _ => -(1 : ℝ)) = 0 := by
        rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, hC0_one] at hx; exact hx
      have hsum_eq : ∑ i : V, ((C0 *ᵥ z) i + α * (-(1 : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := congrFun hCx i
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
      have hα0 : α = 0 := by
        simp only [Finset.sum_add_distrib, hC0_maps z hz_sum, zero_add, mul_neg, mul_one,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_eq
        have : n * α = 0 := by dsimp only [n] at hsum_eq ⊢; linarith
        exact (mul_eq_zero.mp this).resolve_left hn_pos.ne'
      have hCz : C0 *ᵥ z = 0 := by rw [hα0, zero_smul, add_zero] at hCx; exact hCx
      have hz0 : z = 0 := by
        by_contra hnz
        have hfl := hC0_floor z hnz hz_sum
        have heq0 : ∑ i : V, (m * ∑ j : V, M_op i j * z j - z i) ^ 2 = 0 := by
          have : ∀ i, m * ∑ j : V, M_op i j * z j - z i = (C0 *ᵥ z) i := fun i => by
            change m * ∑ j : V, M_op i j * z j - z i = ((m • M_op - (1 : Matrix V V ℝ)) *ᵥ z) i
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
          simp_rw [this, hCz]; simp
        rw [heq0, Real.sqrt_zero] at hfl
        have : 0 < ((q : ℝ) - 1) * Real.sqrt (∑ i : V, (z i) ^ 2) :=
          mul_pos (by linarith [hh_pos]) (Real.sqrt_pos.mpr (by
            by_contra hc; push Not at hc
            have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i)) |>.mp
              (le_antisymm hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            exact hnz (funext fun i => sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))))
        linarith
      rw [hdecomp, hz0, hα0, zero_smul, add_zero]
    -- Therefore `C0ᵀ` is invertible (via linear map injectivity → surjectivity in finite dim!)
    let fC0 : (V → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.mulVecLin C0
    have hfC0_inj : Function.Injective fC0 := fun a b hab => by
      have : C0 *ᵥ (a - b) = 0 := by
        rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp (hinj (a - b) this)
    have hfC0_surj : Function.Surjective fC0 := LinearMap.injective_iff_surjective.mp hfC0_inj
    -- Obtain minimum singular value `σ_min > q - 1` of `C0` on `1⊥` via compactness of unit sphere!
    set S_unit : Set (V → ℝ) := {z : V → ℝ | ∑ i : V, (z i) ^ 2 = 1 ∧ ∑ i : V, z i = 0}
    have hcomp : IsCompact S_unit := by
      have hbd : S_unit ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
        intro z hz i _
        have hle : (z i) ^ 2 ≤ 1 :=
          le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)) hz.1.le
        exact ⟨by nlinarith, by nlinarith⟩
      have hclosed : IsClosed S_unit :=
        (isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hbd
    have hSne : S_unit.Nonempty := by
      have hcard := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      obtain ⟨i⟩ := hcard
      have hex : ∃ j : V, j ≠ i := by
        by_contra hc; push Not at hc
        have : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨i, fun j => hc j⟩
        omega
      obtain ⟨j, hji⟩ := hex
      let e : V → ℝ := fun k => if k = i then 1 / Real.sqrt 2 else if k = j then -(1 / Real.sqrt 2) else 0
      refine ⟨e, ?_, ?_⟩
      · have hsq : ∀ k, (e k) ^ 2 = if k = i then 1 / 2 else if k = j then 1 / 2 else 0 := by
          intro k; dsimp only [e]
          by_cases h1 : k = i
          · simp [h1]
          · by_cases h2 : k = j <;> simp [h1, h2]
        simp_rw [hsq]
        have : ∑ k : V, (if k = i then (1 / 2 : ℝ) else if k = j then 1 / 2 else 0) =
            (∑ k : V, if k = i then (1 / 2 : ℝ) else 0) + ∑ k : V, if k = j then (1 / 2 : ℝ) else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by
            by_cases h1 : k = i
            · subst h1; simp [hji.symm]
            · by_cases h2 : k = j
              · subst h2; simp [hji]
              · simp [h1, h2]
        rw [this, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp; norm_num
      · have : ∑ k : V, e k = (∑ k : V, if k = i then (1 / Real.sqrt 2 : ℝ) else 0) -
            ∑ k : V, if k = j then (1 / Real.sqrt 2 : ℝ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by
            dsimp only [e]
            by_cases h1 : k = i
            · subst h1; simp [hji.symm]
            · by_cases h2 : k = j
              · subst h2; simp [hji]
              · simp [h1, h2]
        rw [this, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
    have hcont : Continuous fun z : V → ℝ => Real.sqrt (∑ i : V, (C0 *ᵥ z) i ^ 2) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).pow 2)
    obtain ⟨z0, hz0_mem, hz0_min⟩ := hcomp.exists_isMinOn hSne hcont.continuousOn
    set σ : ℝ := Real.sqrt (∑ i : V, (C0 *ᵥ z0) i ^ 2)
    have hσ_gt : (q : ℝ) - 1 < σ := by
      have hnz : z0 ≠ 0 := by intro h0; have := hz0_mem.1; simp [h0] at this
      have hfl := hC0_floor z0 hnz hz0_mem.2
      rw [hz0_mem.1, Real.sqrt_one, mul_one] at hfl
      have heq : ∑ i : V, (m * ∑ j : V, M_op i j * z0 j - z0 i) ^ 2 =
          ∑ i : V, (C0 *ᵥ z0) i ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          congr 1
          change m * ∑ j : V, M_op i j * z0 j - z0 i = ((m • M_op - (1 : Matrix V V ℝ)) *ᵥ z0) i
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rwa [heq] at hfl
    have hσ_pos : 0 < σ := lt_trans (by linarith [hh_pos]) hσ_gt
    -- Scale to all `z ⊥ 1`: `σ ‖z‖ ≤ ‖C0 z‖`
    have hC0_all : ∀ z : V → ℝ, ∑ i : V, z i = 0 →
        σ * Real.sqrt (∑ i : V, (z i) ^ 2) ≤ Real.sqrt (∑ i : V, (C0 *ᵥ z) i ^ 2) := by
      intro z hsum
      by_cases hz : z = 0
      · simp [hz]
      · set r : ℝ := Real.sqrt (∑ i : V, (z i) ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
          by_contra hc; push Not at hc
          have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i)) |>.mp
            (le_antisymm hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          exact hz (funext fun i => sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i))))
        have hmem : (r⁻¹ • z) ∈ S_unit := by
          constructor
          · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
            rw [inv_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            have hz_sq_pos : 0 < ∑ i : V, (z i) ^ 2 := by
              have h1 := sq_pos_of_pos hr_pos
              rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
            exact inv_mul_cancel₀ hz_sq_pos.ne'
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]
        have hmin : σ ≤ Real.sqrt (∑ i : V, (C0 *ᵥ (r⁻¹ • z)) i ^ 2) := hz0_min hmem
        have hsc : Real.sqrt (∑ i : V, (C0 *ᵥ (r⁻¹ • z)) i ^ 2) =
            r⁻¹ * Real.sqrt (∑ i : V, (C0 *ᵥ z) i ^ 2) := by
          rw [Matrix.mulVec_smul]
          have : ∑ i : V, (r⁻¹ • (C0 *ᵥ z)) i ^ 2 = (r⁻¹) ^ 2 * ∑ i : V, (C0 *ᵥ z) i ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
              simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hr_pos).le]
        rw [hsc] at hmin
        have hmul := mul_le_mul_of_nonneg_left hmin hr_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
        linarith
    -- Now prove `σ ‖w‖ ≤ ‖C0ᵀ w‖` for every `w ⊥ 1` by duality `⟨w, C0 z⟩ = ⟨C0ᵀ w, z⟩`!
    intro w hw hsum
    have hwn_pos : 0 < Real.sqrt (∑ i : V, (w i) ^ 2) := Real.sqrt_pos.mpr (by
      by_contra hc; push Not at hc
      have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i)) |>.mp
        (le_antisymm hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact hw (funext fun i => sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i))))
    obtain ⟨u, hu⟩ := hfC0_surj w
    have hu_sum : ∑ i : V, u i = 0 := by
      set α := (∑ i : V, u i) / n
      set u0 : V → ℝ := fun i => u i - α
      have hu0_sum : ∑ i : V, u0 i = 0 := by
        simp only [u0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [α]; field_simp [hn_pos.ne']; ring
      have h1 : C0 *ᵥ u = C0 *ᵥ u0 + α • (fun _ => -(1 : ℝ)) := by
        rw [show u = u0 + α • (fun _ => (1 : ℝ)) by ext i; simp [u0],
          Matrix.mulVec_add, Matrix.mulVec_smul, hC0_one]
      have hs := congrArg (fun x => ∑ i : V, x i) (hu.symm.trans h1)
      simp only [hsum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        hC0_maps u0 hu0_sum, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      have hα0 : α = 0 := (mul_eq_zero.mp (by linarith : n * α = 0)).resolve_left hn_pos.ne'
      have : (∑ i : V, u i) = 0 := by
        have := congrArg (· * n) hα0; dsimp only [α] at this
        rwa [div_mul_cancel₀ _ hn_pos.ne', zero_mul] at this
      exact this
    have hduality : ∑ i : V, (w i) ^ 2 ≤
        Real.sqrt (∑ i : V, (C0ᵀ *ᵥ w) i ^ 2) * Real.sqrt (∑ i : V, (u i) ^ 2) := by
      have heq : ∑ i : V, (w i) ^ 2 = dotProduct (C0ᵀ *ᵥ w) u := by
        calc ∑ i : V, (w i) ^ 2 = dotProduct w w := by simp [dotProduct, sq]
          _ = dotProduct w (C0 *ᵥ u) := by rw [show C0 *ᵥ u = w from hu]
          _ = dotProduct (C0ᵀ *ᵥ w) u := by rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
      rw [heq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C0ᵀ *ᵥ w) u
      have hsq_le : (dotProduct (C0ᵀ *ᵥ w) u) ^ 2 ≤
          (Real.sqrt (∑ i : V, (C0ᵀ *ᵥ w) i ^ 2) * Real.sqrt (∑ i : V, (u i) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hcs
      nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ i : V, (C0ᵀ *ᵥ w) i ^ 2))
        (Real.sqrt_nonneg (∑ i : V, (u i) ^ 2))]
    have hbu := hC0_all u hu_sum
    have hC0u : ∑ i : V, (C0 *ᵥ u) i ^ 2 = ∑ i : V, (w i) ^ 2 := by rw [show C0 *ᵥ u = w from hu]
    rw [hC0u] at hbu
    have hσ_le : σ * Real.sqrt (∑ i : V, (w i) ^ 2) ≤ Real.sqrt (∑ i : V, (C0ᵀ *ᵥ w) i ^ 2) := by
      have h1 : σ * (∑ i : V, (w i) ^ 2) ≤
          Real.sqrt (∑ i : V, (C0ᵀ *ᵥ w) i ^ 2) * (σ * Real.sqrt (∑ i : V, (u i) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hduality hσ_pos.le; linarith
      have h2 : Real.sqrt (∑ i : V, (C0ᵀ *ᵥ w) i ^ 2) * (σ * Real.sqrt (∑ i : V, (u i) ^ 2)) ≤
          Real.sqrt (∑ i : V, (C0ᵀ *ᵥ w) i ^ 2) * Real.sqrt (∑ i : V, (w i) ^ 2) :=
        mul_le_mul_of_nonneg_left hbu (Real.sqrt_nonneg _)
      have hsq_w : ∑ i : V, (w i) ^ 2 = Real.sqrt (∑ i : V, (w i) ^ 2) * Real.sqrt (∑ i : V, (w i) ^ 2) :=
        (Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hsq_w] at h1
      have := le_trans h1 h2
      nlinarith [hwn_pos]
    linarith [mul_lt_mul_of_pos_right hσ_gt hwn_pos]
  have hpart3 : ∀ z : V → ℝ, z ≠ 0 → ∑ i : V, z i = 0 →
      (∑ i : V, (z i) ^ 2) / (q : ℝ) ^ 2 < ∑ i : V, (proj (D.outSum z) i) ^ 2 ∧
      (∑ i : V, (z i) ^ 2) / (q : ℝ) ^ 2 < ∑ i : V, (proj (D.inSum z) i) ^ 2 := by
    intro z hz hsum
    constructor
    · have := hnorm_gt M_op hC0_floor z hz hsum
      have heq : ∑ i : V, (∑ j : V, M_op i j * z j) ^ 2 = ∑ i : V, (proj (D.outSum z) i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hMop_act z hsum i]
      rwa [heq] at this
    · have hC0T_floor : ∀ w : V → ℝ, w ≠ 0 → ∑ i : V, w i = 0 →
          ((q : ℝ) - 1) * Real.sqrt (∑ i : V, (w i) ^ 2) <
            Real.sqrt (∑ i : V, (m * ∑ j : V, M_opᵀ i j * w j - w i) ^ 2) := by
        intro w hw hws
        have h := hC0_inv_bound w hw hws
        have heq : ∑ i : V, (C0ᵀ *ᵥ w) i ^ 2 =
            ∑ i : V, (m * ∑ j : V, M_opᵀ i j * w j - w i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by
            congr 1
            change ((m • M_op - (1 : Matrix V V ℝ))ᵀ *ᵥ w) i = m * ∑ j : V, M_opᵀ i j * w j - w i
            rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
              Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        rwa [heq] at h
      have := hnorm_gt M_opᵀ hC0T_floor z hz hsum
      have heq : ∑ i : V, (∑ j : V, M_opᵀ i j * z j) ^ 2 = ∑ i : V, (proj (D.inSum z) i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hMopT_act z hsum i]
      rwa [heq] at this
  -- Part 4: No identical rows or columns
  have hpart4 : ∀ i j : V, i ≠ j → D.out i ≠ D.out j ∧ D.inn i ≠ D.inn j := by
    intro i j hij
    let e : V → ℝ := fun k => if k = i then 1 else if k = j then -1 else 0
    have he_ne : e ≠ 0 := fun h0 => by have := congrFun h0 i; simp [e] at this
    have he_sum : ∑ k : V, e k = 0 := by
      have : ∑ k : V, e k = (∑ k : V, if k = i then (1 : ℝ) else 0) -
          ∑ k : V, if k = j then (1 : ℝ) else 0 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          dsimp only [e]
          by_cases h1 : k = i
          · subst h1; simp [hij]
          · by_cases h2 : k = j
            · subst h2; simp [hij.symm]
            · simp [h1, h2]
      rw [this, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
    have he_sq_pos : 0 < (∑ k : V, (e k) ^ 2) / (q : ℝ) ^ 2 :=
      div_pos (Finset.sum_pos' (fun k _ => sq_nonneg (e k)) ⟨i, Finset.mem_univ i, by simp [e]⟩)
        (sq_pos_of_pos hq_pos)
    have ⟨hO, hI⟩ := hpart3 e he_ne he_sum
    constructor
    · intro hEq
      have hAz : ∀ k : V, D.inSum e k = 0 := fun k => by
        dsimp only [inSum, e]
        have hi : (i ∈ D.inn k) ↔ (j ∈ D.inn k) := by
          simp only [inn, Finset.mem_filter, Finset.mem_univ, true_and]
          have := Finset.ext_iff.mp hEq k
          simpa only [out, Finset.mem_filter, Finset.mem_univ, true_and] using this
        have hsum_eq : ∑ x ∈ D.inn k, (if x = i then (1 : ℝ) else if x = j then -1 else 0) =
            (∑ x ∈ D.inn k, if x = i then (1 : ℝ) else 0) -
            ∑ x ∈ D.inn k, if x = j then (1 : ℝ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by
            by_cases h1 : x = i
            · subst h1; simp [hij]
            · by_cases h2 : x = j
              · subst h2; simp [hij.symm]
              · simp [h1, h2]
        rw [hsum_eq, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases hmem : i ∈ D.inn k
        · simp [hmem, hi.mp hmem]
        · simp [hmem, mt hi.mpr hmem]
      have : ∑ k : V, (proj (D.inSum e) k) ^ 2 = 0 := by
        simp_rw [proj, hAz]; simp
      linarith
    · intro hEq
      have hAz : ∀ k : V, D.outSum e k = 0 := fun k => by
        dsimp only [outSum, e]
        have hi : (i ∈ D.out k) ↔ (j ∈ D.out k) := by
          simp only [out, Finset.mem_filter, Finset.mem_univ, true_and]
          have := Finset.ext_iff.mp hEq k
          simpa only [inn, Finset.mem_filter, Finset.mem_univ, true_and] using this
        have hsum_eq : ∑ x ∈ D.out k, (if x = i then (1 : ℝ) else if x = j then -1 else 0) =
            (∑ x ∈ D.out k, if x = i then (1 : ℝ) else 0) -
            ∑ x ∈ D.out k, if x = j then (1 : ℝ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by
            by_cases h1 : x = i
            · subst h1; simp [hij]
            · by_cases h2 : x = j
              · subst h2; simp [hij.symm]
              · simp [h1, h2]
        rw [hsum_eq, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases hmem : i ∈ D.out k
        · simp [hmem, hi.mp hmem]
        · simp [hmem, mt hi.mpr hmem]
      have : ∑ k : V, (proj (D.outSum e) k) ^ 2 = 0 := by
        simp_rw [proj, hAz]; simp
      linarith
  -- Part 5: `1ᵀ B⁻¹ 1 ≠ 0`
  have hpart5 : ∀ U : Matrix V V ℝ, D.B q * U = 1 → ∑ i : V, (U *ᵥ fun _ => (1 : ℝ)) i ≠ 0 := by
    intro U hU hsum0
    set p : V → ℝ := U *ᵥ fun _ => (1 : ℝ)
    have hBp : ∀ i : V, p i + (q : ℝ) * D.outSum p i = 1 := fun i => by
      rw [← D.B_mulVec q p i]
      have : D.B q *ᵥ p = fun _ => (1 : ℝ) := by
        dsimp only [p]; rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      exact congrFun this i
    have hp_ne : p ≠ 0 := fun h0 => by
      have ⟨i⟩ := ‹Nonempty V›
      have := hBp i; simp [h0, outSum] at this
    have hproj_eq : ∀ i : V, proj (D.outSum p) i = -p i / (q : ℝ) := fun i => by
      have hsum_Ap : ∑ k : V, D.outSum p k = n / (q : ℝ) := by
        have htot : ∑ k : V, (p k + (q : ℝ) * D.outSum p k) = n := by
          simp_rw [hBp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, zero_add] at htot
        exact eq_div_of_mul_eq hq_pos.ne' (by linarith)
      dsimp only [proj]; rw [hsum_Ap, div_div, mul_comm (q : ℝ) n, ← div_div, div_self hn_pos.ne']
      have := hBp i; field_simp [hq_pos.ne']; linarith
    have hfl := (hpart3 p hp_ne hsum0).1
    have heq : ∑ i : V, (proj (D.outSum p) i) ^ 2 = (∑ i : V, (p i) ^ 2) / (q : ℝ) ^ 2 := by
      simp_rw [hproj_eq, div_pow, neg_sq]; rw [Finset.sum_div]
    linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-! ## §2. Turn 26 `(5)–(6)` & Turn 28 `(2)`: Row Schur Complement & Active Rows -/

set_option maxHeartbeats 600000 in
/-- **Theorem 2 — Turn 26 `(5)–(6)` & Turn 28 `(2)`: Row Schur Complement & Regular Exclusion!**
1. Exact completing-the-square identity `(5)` for any `x, u`:
   `(x - q M Aᵀ u)ᵀ L (x - q M Aᵀ u) + uᵀ R u = q/h · xᵀ F x + ‖u - q A x‖^2`.
2. At any stationary failure with `L ≻ 0`, `M = L⁻¹`, `a = q M v`, `R = I - q^2 A M Aᵀ`,
   `r_0 = R 1 = 1 - q A a`, `S = n - 1 - q^2 vᵀ M v`, and `J_0 = {i : s_i > 0}`:
   - `r_0 + R s = y ≥ 0`, `x = a + q M Aᵀ s > 0`, and `S + r_0ᵀ s < 0`.
   - When `S ≥ 0`, some vertex `i` satisfies BOTH `r_{0, i} < 0` AND `R_{ii} > 0`.
   - On any `z` supported on `J_0` (at a deletion-minimal failure with minimum `|J_0|`),
     `R[J_0, J_0] ≻ 0` and `F + m A_{\bar J_0}ᵀ A_{\bar J_0} ≻ 0` (when `∀ i ∈ J_0, s_i > 0` and `R` is PSD on free directions).
3. **Regular exclusion:** If `D` is `d`-regular (`A 1 = Aᵀ 1 = d 1`, `d > 0`) with `n ≥ q d + 1`,
   then `a = (h d / T) 1`, `r_0 = (g / T) 1`, `S = Δ / T ≥ 0`, hence NO deletion-minimal failure exists! -/
theorem row_schur_complement_and_active_rows {q : ℕ} (hq : 3 ≤ q) [Nonempty V]
    (M : Matrix V V ℝ) (hM_sym : Mᵀ = M) (hML : M * D.Lmat q = 1) (hLM : D.Lmat q * M = 1) :
    let v : V → ℝ := D.indegVec
    let a : V → ℝ := (q : ℝ) • (M *ᵥ v)
    let R : Matrix V V ℝ := (1 : Matrix V V ℝ) - ((q : ℝ) ^ 2) • (D.A * M * D.Aᵀ)
    let r0 : V → ℝ := R *ᵥ fun _ => (1 : ℝ)
    let S : ℝ := (Fintype.card V : ℝ) - 1 - (q : ℝ) ^ 2 * dotProduct v (M *ᵥ v)
    (∀ x u : V → ℝ,
      let d := x - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u))
      dotProduct d (D.Lmat q *ᵥ d) + dotProduct u (R *ᵥ u) =
        ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform x + ∑ i : V, (u i - (q : ℝ) * D.outSum x i) ^ 2) ∧
    (∀ sf : D.StationaryFailure q,
      (∀ (x' : V → ℝ) (s' : V → ℝ), (∀ i, 0 ≤ x' i) → (∀ i, 0 ≤ s' i) →
        D.Vval q sf.x 1 ≤ ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform x' +
          ∑ i : V, (1 + s' i - (q : ℝ) * D.outSum x' i) ^ 2) →
      D.SingleDelPass q →
      (∀ sf' : D.StationaryFailure q,
        (Finset.univ.filter fun i => 0 < sf.s i).card ≤ (Finset.univ.filter fun i => 0 < sf'.s i).card) →
      sf.x = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) ∧
      sf.y = r0 + R *ᵥ sf.s ∧
      S + dotProduct r0 sf.s < 0 ∧
      (∀ z : V → ℝ, z ≠ 0 → (∀ i, sf.s i = 0 → z i = 0) → 0 < dotProduct z (R *ᵥ z)) ∧
      (∀ z : V → ℝ, z ≠ 0 →
        0 < dotProduct z (D.F *ᵥ z) + (q : ℝ) * ((q : ℝ) - 2) *
          ∑ i : V, if sf.s i = 0 then (D.outSum z i) ^ 2 else 0) ∧
      (0 ≤ S → ∃ i : V, r0 i < 0 ∧ 0 < R i i)) ∧
    (∀ d : ℝ, 0 < d → (∀ i, D.outdegVec i = d) → (∀ i, D.indegVec i = d) →
      (q : ℝ) * d + 1 ≤ (Fintype.card V : ℝ) →
      let g : ℝ := (Fintype.card V : ℝ) - 1 - 2 * d
      let h : ℝ := (q : ℝ) - 2
      let T : ℝ := g + (q : ℝ) * h * d ^ 2
      let Δ : ℝ := ((Fintype.card V : ℝ) - 1 - (q : ℝ) * d) * ((Fintype.card V : ℝ) - 1 + h * d)
      (∀ i, a i = h * d / T) ∧ (∀ i, r0 i = g / T) ∧ S = Δ / T ∧ 0 ≤ S ∧
      (∀ _ : D.StationaryFailure q, False)) := by
  intro v a R r0 S
  have hh_pos : 0 < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  -- Part 1: Exact completing-the-square identity `(5)`
  have hpart1 : ∀ x u : V → ℝ,
      let d := x - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u))
      dotProduct d (D.Lmat q *ᵥ d) + dotProduct u (R *ᵥ u) =
        ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform x + ∑ i : V, (u i - (q : ℝ) * D.outSum x i) ^ 2 := by
    intro x u d
    set w : V → ℝ := (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u))
    have hLw : D.Lmat q *ᵥ w = (q : ℝ) • (D.Aᵀ *ᵥ u) := by
      dsimp only [w]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hLM, Matrix.one_mulVec]
    have hwd : dotProduct d (D.Lmat q *ᵥ d) =
        dotProduct x (D.Lmat q *ᵥ x) - 2 * (q : ℝ) * dotProduct u (D.A *ᵥ x) +
          (q : ℝ) ^ 2 * dotProduct (D.Aᵀ *ᵥ u) (M *ᵥ (D.Aᵀ *ᵥ u)) := by
      have h1 : dotProduct (x - w) (D.Lmat q *ᵥ (x - w)) =
          dotProduct x (D.Lmat q *ᵥ x) - dotProduct x (D.Lmat q *ᵥ w) -
          dotProduct w (D.Lmat q *ᵥ x) + dotProduct w (D.Lmat q *ᵥ w) := by
        rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
      have hsym : dotProduct w (D.Lmat q *ᵥ x) = dotProduct x (D.Lmat q *ᵥ w) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, D.Lmat_symm q]
        exact dotProduct_comm _ _
      have hxw : dotProduct x (D.Lmat q *ᵥ w) = (q : ℝ) * dotProduct u (D.A *ᵥ x) := by
        rw [hLw, dotProduct_smul, smul_eq_mul]
        congr 1
        rw [dotProduct_comm, ← vecMul_eq_transpose_mulVec, ← Matrix.dotProduct_mulVec]
      have hww : dotProduct w (D.Lmat q *ᵥ w) =
          (q : ℝ) ^ 2 * dotProduct (D.Aᵀ *ᵥ u) (M *ᵥ (D.Aᵀ *ᵥ u)) := by
        rw [hLw]; dsimp only [w]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        rw [dotProduct_comm]; ring
      dsimp only [d]; rw [h1, hsym, hxw, hww]; ring
    have huR : dotProduct u (R *ᵥ u) =
        dotProduct u u - (q : ℝ) ^ 2 * dotProduct (D.Aᵀ *ᵥ u) (M *ᵥ (D.Aᵀ *ᵥ u)) := by
      simp only [R, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      congr 2
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        vecMul_eq_transpose_mulVec]
    have hL := D.dotProduct_Lmat_eq q x
    have hsq : ∑ i : V, (u i - (q : ℝ) * D.outSum x i) ^ 2 =
        dotProduct u u - 2 * (q : ℝ) * dotProduct u (D.A *ᵥ x) +
          (q : ℝ) ^ 2 * ∑ i : V, (D.outSum x i) ^ 2 := by
      simp only [dotProduct, D.A_mulVec]
      calc _ = ∑ i : V, (u i * u i - 2 * (q : ℝ) * (u i * D.outSum x i) +
              (q : ℝ) ^ 2 * (D.outSum x i) ^ 2) := Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [hwd, huR, hL, hsq]
  -- Helper: `r_0 = 1 - q A a` and `R` is symmetric
  have hR_sym : Rᵀ = R := by
    dsimp only [R]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hM_sym, Matrix.mul_assoc]
  have hr0_eq : r0 = (fun _ => (1 : ℝ)) - (q : ℝ) • (D.A *ᵥ a) := by
    ext i
    simp only [r0, R, a, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.AT_mulVec_one_eq]
    ring
  have hS_eq : dotProduct (fun _ => (1 : ℝ)) r0 = 1 + S := by
    simp only [r0, R, S, v, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : dotProduct (fun _ : V => (1 : ℝ)) (fun _ : V => (1 : ℝ)) = (Fintype.card V : ℝ) := by
      simp [dotProduct]
    have h2 : dotProduct (fun _ => (1 : ℝ)) ((D.A * M * D.Aᵀ) *ᵥ fun _ => (1 : ℝ)) =
        dotProduct D.indegVec (M *ᵥ D.indegVec) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.AT_mulVec_one_eq,
        Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, D.AT_mulVec_one_eq]
    rw [h1, h2]; ring
  -- Part 2: Stationary failure representation in terms of `R`
  have hpart2_core : ∀ sf : D.StationaryFailure q,
      sf.x = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) ∧
      sf.y = r0 + R *ᵥ sf.s ∧
      S + dotProduct r0 sf.s < 0 := by
    intro sf
    have hLx : D.Lmat q *ᵥ sf.x = (q : ℝ) • (D.Aᵀ *ᵥ ((fun _ => (1 : ℝ)) + sf.s)) := by
      ext i
      have hF : (D.F *ᵥ sf.x) i = ((q : ℝ) - 2) * (D.Aᵀ *ᵥ sf.y) i := by
        rw [D.F_mulVec, D.AT_mulVec]; exact sf.hstat i
      have hA : (D.A *ᵥ sf.x) i = D.outSum sf.x i := D.A_mulVec sf.x i
      have hys : ∀ j, sf.y j + (q : ℝ) * D.outSum sf.x j = 1 + sf.s j := fun j => by
        linarith [StationaryFailure.hy_sub_hs D sf j]
      simp only [Lmat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hF]
      rw [← mul_assoc, show (q : ℝ) / ((q : ℝ) - 2) * ((q : ℝ) - 2) = (q : ℝ) by field_simp [hh_pos.ne']]
      rw [← Matrix.mulVec_mulVec, D.AT_mulVec, D.AT_mulVec]
      simp only [inSum, Pi.add_apply, Matrix.mulVec, dotProduct]
      have hsum : (∑ j ∈ D.inn i, sf.y j) + (q : ℝ) * ∑ j ∈ D.inn i, (D.A *ᵥ sf.x) j =
          ∑ j ∈ D.inn i, (1 + sf.s j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [D.A_mulVec]; exact hys j
      have hATu : (∑ x : V, D.Aᵀ i x * (1 + sf.s x)) = ∑ j ∈ D.inn i, (1 + sf.s j) := by
        have := D.AT_mulVec (fun j => 1 + sf.s j) i
        simpa [Matrix.mulVec, dotProduct, inSum] using this
      rw [hATu]
      have hsum_A : ∑ j ∈ D.inn i, (∑ x : V, D.A j x * sf.x x) = ∑ j ∈ D.inn i, (D.A *ᵥ sf.x) j := rfl
      rw [hsum_A]
      have hsum_q := congrArg ((q : ℝ) * ·) hsum
      linarith [hsum_q]
    have hx_eq : sf.x = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) := by
      have := congrArg (M *ᵥ ·) hLx
      rw [Matrix.mulVec_mulVec, hML, Matrix.one_mulVec, Matrix.mulVec_smul,
        Matrix.mulVec_add, Matrix.mulVec_add, smul_add] at this
      rw [this]; dsimp only [a, v]; rw [D.AT_mulVec_one_eq]
    have hy_eq : sf.y = r0 + R *ᵥ sf.s := by
      ext i
      have hys := StationaryFailure.hy_sub_hs D sf i
      have hAx : D.outSum sf.x i = D.outSum a i + (q : ℝ) * ((D.A * M * D.Aᵀ) *ᵥ sf.s) i := by
        have h1 : D.outSum sf.x i = (D.A *ᵥ sf.x) i := (D.A_mulVec sf.x i).symm
        have h2 : D.outSum a i = (D.A *ᵥ a) i := (D.A_mulVec a i).symm
        rw [h1, h2, hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        have h3 := congrFun (show D.A *ᵥ (M *ᵥ (D.Aᵀ *ᵥ sf.s)) = (D.A * M * D.Aᵀ) *ᵥ sf.s by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]) i
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h3]
      have hRs : (R *ᵥ sf.s) i = sf.s i - (q : ℝ) ^ 2 * ((D.A * M * D.Aᵀ) *ᵥ sf.s) i := by
        simp [R, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      have hr0i := congrFun hr0_eq i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D.A_mulVec] at hr0i
      simp only [Pi.add_apply, hr0i, hRs]; nlinarith [hys, hAx]
    have hcomp : dotProduct sf.y sf.s = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [sf.hy_eq i, sf.hs_eq i]
      by_cases h : (q : ℝ) * D.outSum sf.x i ≤ 1
      · rw [max_eq_left (by linarith : (q : ℝ) * D.outSum sf.x i - 1 ≤ 0), mul_zero]
      · rw [max_eq_left (by linarith : 1 - (q : ℝ) * D.outSum sf.x i ≤ 0), zero_mul]
    have hsRs_lt : S + dotProduct r0 sf.s < 0 := by
      have h1 : dotProduct (fun _ => (1 : ℝ)) sf.y = 1 + S + dotProduct r0 sf.s := by
        rw [hy_eq, dotProduct_add, hS_eq]
        congr 1
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hR_sym]
      have hy_lt : dotProduct (fun _ => (1 : ℝ)) sf.y < 1 := by
        simpa [dotProduct] using sf.hval_lt
      linarith
    exact ⟨hx_eq, hy_eq, hsRs_lt⟩
  have hpart2 : ∀ sf : D.StationaryFailure q,
      (∀ (x' : V → ℝ) (s' : V → ℝ), (∀ i, 0 ≤ x' i) → (∀ i, 0 ≤ s' i) →
        D.Vval q sf.x 1 ≤ ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform x' +
          ∑ i : V, (1 + s' i - (q : ℝ) * D.outSum x' i) ^ 2) →
      D.SingleDelPass q →
      (∀ sf' : D.StationaryFailure q,
        (Finset.univ.filter fun i => 0 < sf.s i).card ≤ (Finset.univ.filter fun i => 0 < sf'.s i).card) →
      sf.x = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) ∧
      sf.y = r0 + R *ᵥ sf.s ∧
      S + dotProduct r0 sf.s < 0 ∧
      (∀ z : V → ℝ, z ≠ 0 → (∀ i, sf.s i = 0 → z i = 0) → 0 < dotProduct z (R *ᵥ z)) ∧
      (∀ z : V → ℝ, z ≠ 0 →
        0 < dotProduct z (D.F *ᵥ z) + (q : ℝ) * ((q : ℝ) - 2) *
          ∑ i : V, if sf.s i = 0 then (D.outSum z i) ^ 2 else 0) ∧
      (0 ≤ S → ∃ i : V, r0 i < 0 ∧ 0 < R i i) := by
    intro sf hmin hdel hminJ
    obtain ⟨hx_eq, hy_eq, hsRs_lt⟩ := hpart2_core sf
    have hcomp_pt : ∀ i : V, 0 < sf.s i → sf.y i = 0 := fun i hsi => by
      rw [sf.hs_eq i] at hsi
      rw [sf.hy_eq i]
      have : 1 < (q : ℝ) * D.outSum sf.x i := by
        by_contra hc; push Not at hc
        rw [max_eq_left (by linarith)] at hsi; linarith
      exact max_eq_left (by linarith)
    -- Joint upper bound `(u = 1 + s')`: `V(sf.x; 1) ≤ (x' - q M Aᵀ u)ᵀ L (x' - q M Aᵀ u) + uᵀ R u`
    have hjoint_ge : ∀ (dx ds : V → ℝ), (∀ i, sf.s i = 0 → ds i = 0) →
        0 ≤ dotProduct (dx - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds)))
              (D.Lmat q *ᵥ (dx - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds)))) +
            dotProduct ds (R *ᵥ ds) ∧
        ((dx ≠ 0 ∨ ds ≠ 0) →
          0 < dotProduct (dx - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds)))
                (D.Lmat q *ᵥ (dx - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds)))) +
              dotProduct ds (R *ᵥ ds)) := by
      intro dx ds hsupp
      set J : Finset V := Finset.univ.filter fun i => 0 < sf.s i
      set d0 : V → ℝ := dx - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds))
      set qf : ℝ := dotProduct d0 (D.Lmat q *ᵥ d0) + dotProduct ds (R *ᵥ ds)
      have hfeas : ∀ t : ℝ, (∀ i, 0 ≤ sf.x i + t * dx i) → (∀ i, 0 ≤ sf.s i + t * ds i) →
          t ^ 2 * qf ≥ 0 := by
        intro t htx hts
        set x' : V → ℝ := fun i => sf.x i + t * dx i
        set s' : V → ℝ := fun i => sf.s i + t * ds i
        set u' : V → ℝ := fun i => 1 + s' i
        have hu_eq : u' = (fun _ => (1 : ℝ)) + sf.s + t • ds := by ext i; dsimp only [u', s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hcomp_s : dotProduct ds sf.y = 0 := Finset.sum_eq_zero fun i _ => by
          by_cases h0 : sf.s i = 0
          · rw [hsupp i h0, zero_mul]
          · rw [hcomp_pt i (lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (Ne.symm h0)), mul_zero]
        have hstep1 := hpart1 x' u'
        dsimp only at hstep1
        have hsub_eq : x' - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) = t • d0 := by
          ext i
          have hlin : (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) +
              t • ((q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds))) := by
            rw [hu_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
              smul_add, smul_add, smul_smul, mul_comm (q : ℝ) t, ← smul_smul]
            congr 1; congr 1; dsimp only [a, v]; rw [D.AT_mulVec_one_eq]
          have := congrFun hlin i
          have hxi := congrFun hx_eq i
          simp only [x', d0, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this hxi ⊢
          linarith
        have huRu : dotProduct u' (R *ᵥ u') = dotProduct sf.y ((fun _ => (1 : ℝ)) + sf.s) +
            t ^ 2 * dotProduct ds (R *ᵥ ds) := by
          set u0 : V → ℝ := (fun _ => (1 : ℝ)) + sf.s
          have hR0 : R *ᵥ u0 = sf.y := by rw [hy_eq]; dsimp only [u0, r0]; rw [Matrix.mulVec_add]
          have hu_eq' : u' = u0 + t • ds := by ext i; dsimp only [u', u0, s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hu_eq', Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hR0]
          have hsym : dotProduct ds (R *ᵥ u0) = dotProduct u0 (R *ᵥ ds) := by
            rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hR_sym]
            exact dotProduct_comm _ _
          rw [← hsym, hR0, hcomp_s, dotProduct_comm u0 sf.y]; ring
        have hV0 : dotProduct sf.y ((fun _ => (1 : ℝ)) + sf.s) = D.Vval q sf.x 1 := by
          rw [StationaryFailure.V_eq_sum_y D hq sf]
          simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_one]
          have : ∑ i : V, sf.y i * sf.s i = 0 := Finset.sum_eq_zero fun i _ => by
            by_cases h0 : sf.s i = 0
            · rw [h0, mul_zero]
            · rw [hcomp_pt i (lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (Ne.symm h0)), zero_mul]
          linarith
        have hLsc : dotProduct (t • d0) (D.Lmat q *ᵥ (t • d0)) = t ^ 2 * dotProduct d0 (D.Lmat q *ᵥ d0) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [hsub_eq, hLsc, huRu, hV0] at hstep1
        have hm := hmin x' s' htx hts
        dsimp only [u', qf] at hstep1 ⊢
        linarith
      -- Existence of small positive `t` keeping both `x + t dx > 0` and `s + t ds ≥ 0`
      have hex_pos : ∀ (ux us : V → ℝ), (∀ i, sf.s i = 0 → us i = 0) →
          ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ sf.x i + t * ux i) ∧ (∀ i, 0 ≤ sf.s i + t * us i) := by
        intro ux us hus
        let Bx : Finset ℝ := Finset.univ.image fun i => if ux i < 0 then sf.x i / (-ux i) else 1
        let Bs : Finset ℝ := Finset.univ.image fun i => if us i < 0 then sf.s i / (-us i) else 1
        have hBx_ne : Bx.Nonempty := by
          obtain ⟨i⟩ := ‹Nonempty V›
          exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        have hBs_ne : Bs.Nonempty := by
          obtain ⟨i⟩ := ‹Nonempty V›
          exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        set t := min (Bx.min' hBx_ne) (Bs.min' hBs_ne)
        have ht_pos : 0 < t := lt_min
          (by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem Bx hBx_ne)
              rw [← hi]; split_ifs with h
              · exact div_pos (sf.hx_pos i) (by linarith)
              · norm_num)
          (by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem Bs hBs_ne)
              rw [← hi]; split_ifs with h
              · have hsi_pos : 0 < sf.s i := lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (fun h0 => by
                  have := hus i h0.symm; linarith)
                exact div_pos hsi_pos (by linarith)
              · norm_num)
        refine ⟨t, ht_pos, fun i => ?_, fun i => ?_⟩
        · by_cases h : ux i < 0
          · have hle : t ≤ sf.x i / (-ux i) := le_trans (min_le_left _ _)
              (Finset.min'_le Bx _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [h]⟩))
            have := (le_div_iff₀ (by linarith : 0 < -ux i)).mp hle; linarith
          · nlinarith [sf.hx_pos i]
        · by_cases h : us i < 0
          · have hle : t ≤ sf.s i / (-us i) := le_trans (min_le_right _ _)
              (Finset.min'_le Bs _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [h]⟩))
            have := (le_div_iff₀ (by linarith : 0 < -us i)).mp hle; linarith
          · nlinarith [StationaryFailure.hs_nn D sf i]
      obtain ⟨t0, ht0_pos, htx0, hts0⟩ := hex_pos dx ds hsupp
      have hR_nn_direct : ∀ (us : V → ℝ), (∀ i, sf.s i = 0 → us i = 0) →
          0 ≤ dotProduct us (R *ᵥ us) := fun us hus => by
        let Bx : Finset ℝ := Finset.univ.image fun i =>
          let ux := (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us))
          if ux i < 0 then sf.x i / (-ux i) else 1
        let Bs : Finset ℝ := Finset.univ.image fun i => if us i < 0 then sf.s i / (-us i) else 1
        obtain ⟨i0⟩ := ‹Nonempty V›
        have hBx_ne : Bx.Nonempty := ⟨_, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
        have hBs_ne : Bs.Nonempty := ⟨_, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
        set t1 := min (Bx.min' hBx_ne) (Bs.min' hBs_ne)
        have ht1_pos : 0 < t1 := lt_min
          (by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem Bx hBx_ne)
              rw [← hi]; dsimp only; split_ifs with h
              · exact div_pos (sf.hx_pos i) (by linarith)
              · norm_num)
          (by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem Bs hBs_ne)
              rw [← hi]; split_ifs with h
              · exact div_pos (lt_of_le_of_ne (StationaryFailure.hs_nn D sf i)
                  (fun h0 => by have := hus i h0.symm; linarith)) (by linarith)
              · norm_num)
        set ux1 : V → ℝ := (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us))
        have hx1 : ∀ i, 0 ≤ sf.x i + t1 * ux1 i := fun i => by
          by_cases h : ux1 i < 0
          · have hle : t1 ≤ sf.x i / (-ux1 i) := le_trans (min_le_left _ _)
              (Finset.min'_le Bx _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by dsimp only; exact ite_eq_left h⟩))
            have := (le_div_iff₀ (by linarith : 0 < -ux1 i)).mp hle; linarith
          · nlinarith [sf.hx_pos i]
        have hs1 : ∀ i, 0 ≤ sf.s i + t1 * us i := fun i => by
          by_cases h : us i < 0
          · have hle : t1 ≤ sf.s i / (-us i) := le_trans (min_le_right _ _)
              (Finset.min'_le Bs _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [h]⟩))
            have := (le_div_iff₀ (by linarith : 0 < -us i)).mp hle; linarith
          · nlinarith [StationaryFailure.hs_nn D sf i]
        set x1 : V → ℝ := fun i => sf.x i + t1 * ux1 i
        set s1 : V → ℝ := fun i => sf.s i + t1 * us i
        set u1 : V → ℝ := fun i => 1 + s1 i
        have hst := hpart1 x1 u1
        dsimp only at hst
        have hsub1 : x1 - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u1)) = 0 := by
          ext i
          have hlin : (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u1)) = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) + t1 • ux1 := by
            have : u1 = (fun _ => (1 : ℝ)) + sf.s + t1 • us := by ext j; dsimp only [u1, s1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [this, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
              smul_add, smul_add, smul_smul, mul_comm (q : ℝ) t1, ← smul_smul]
            congr 1; congr 1; dsimp only [a, v]; rw [D.AT_mulVec_one_eq]
          have := congrFun hlin i; have hxi := congrFun hx_eq i
          simp only [x1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this hxi ⊢
          linarith
        have hcomp1 : dotProduct us sf.y = 0 := Finset.sum_eq_zero fun i _ => by
          by_cases h0 : sf.s i = 0
          · rw [hus i h0, zero_mul]
          · rw [hcomp_pt i (lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (Ne.symm h0)), mul_zero]
        have hu1R : dotProduct u1 (R *ᵥ u1) = D.Vval q sf.x 1 + t1 ^ 2 * dotProduct us (R *ᵥ us) := by
          set u0 : V → ℝ := (fun _ => (1 : ℝ)) + sf.s
          have hR0 : R *ᵥ u0 = sf.y := by
            rw [hy_eq]; change R *ᵥ ((fun _ => (1 : ℝ)) + sf.s) = r0 + R *ᵥ sf.s; rw [Matrix.mulVec_add]
          have hu_eq' : u1 = u0 + t1 • us := by ext j; dsimp only [u1, u0, s1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hu_eq', Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hR0]
          have hsym : dotProduct us (R *ᵥ u0) = dotProduct u0 (R *ᵥ us) := by
            rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hR_sym]; exact dotProduct_comm _ _
          rw [← hsym, hR0, hcomp1]
          have hV0 : dotProduct u0 sf.y = D.Vval q sf.x 1 := by
            rw [StationaryFailure.V_eq_sum_y D hq sf]
            simp only [dotProduct, u0, Pi.add_apply, add_mul, one_mul, Finset.sum_add_distrib]
            have : ∑ i : V, sf.s i * sf.y i = 0 := Finset.sum_eq_zero fun i _ => by
              by_cases h0 : sf.s i = 0
              · rw [h0, zero_mul]
              · rw [hcomp_pt i (lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (Ne.symm h0)), mul_zero]
            linarith
          rw [hV0]; ring
        rw [hsub1, Matrix.mulVec_zero, zero_dotProduct, zero_add, hu1R] at hst
        have hm := hmin x1 s1 hx1 hs1
        dsimp only [u1] at hst
        nlinarith [sq_pos_of_pos ht1_pos]
      have hqf_nn : 0 ≤ qf := by
        have := hfeas t0 htx0 hts0
        nlinarith [sq_pos_of_pos ht0_pos]
      refine ⟨hqf_nn, fun hnz => ?_⟩
      by_contra hc; push Not at hc
      have hqf0 : qf = 0 := le_antisymm hc hqf_nn
      -- Choose sign `σ ∈ {1, -1}` so at least one coordinate of `x` or `s` (in `J`) moves negatively!
      have hmove : ∃ (ux us : V → ℝ), (∀ i, sf.s i = 0 → us i = 0) ∧
          dotProduct (ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us)))
            (D.Lmat q *ᵥ (ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us)))) + dotProduct us (R *ᵥ us) = 0 ∧
          ((∃ i, ux i < 0) ∨ (∃ i, 0 < sf.s i ∧ us i < 0)) := by
        have hneg_exists : (∃ i, dx i < 0) ∨ (∃ i, 0 < dx i) ∨
            (∃ i, 0 < sf.s i ∧ ds i < 0) ∨ (∃ i, 0 < sf.s i ∧ 0 < ds i) := by
          rcases hnz with hxnz | hsnz
          · by_contra h; push Not at h
            exact hxnz (funext fun i => le_antisymm (h.2.1 i) (h.1 i))
          · by_contra h; push Not at h
            refine hsnz (funext fun i => ?_)
            by_cases h0 : sf.s i = 0
            · exact hsupp i h0
            · have hp : 0 < sf.s i := lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (Ne.symm h0)
              exact le_antisymm (h.2.2.2 i hp) (h.2.2.1 i hp)
        rcases hneg_exists with h1 | h2 | h3 | h4
        · exact ⟨dx, ds, hsupp, hqf0, Or.inl h1⟩
        · obtain ⟨i, hi⟩ := h2
          refine ⟨-dx, -ds, fun j hj => by simp [hsupp j hj], ?_, Or.inl ⟨i, by simp [hi]⟩⟩
          have : -dx - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ (-ds))) = -d0 := by
            ext k; simp [d0, Matrix.mulVec_neg]; ring
          rw [this, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
            Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]; exact hqf0
        · exact ⟨dx, ds, hsupp, hqf0, Or.inr h3⟩
        · obtain ⟨i, hsi, hdi⟩ := h4
          refine ⟨-dx, -ds, fun j hj => by simp [hsupp j hj], ?_, Or.inr ⟨i, hsi, by simp [hdi]⟩⟩
          have : -dx - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ (-ds))) = -d0 := by
            ext k; simp [d0, Matrix.mulVec_neg]; ring
          rw [this, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
            Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]; exact hqf0
      obtain ⟨ux, us, hsuppu, hqfu0, hneg_coord⟩ := hmove
      have hLpd := D.Lmat_posDef_of_stationary hq hdel sf
      have hd0_L : dotProduct (ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us)))
          (D.Lmat q *ᵥ (ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us)))) = 0 := by
        have h1 : 0 ≤ dotProduct (ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us)))
            (D.Lmat q *ᵥ (ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us)))) := by
          by_cases h0 : ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us)) = 0
          · rw [h0, Matrix.mulVec_zero, zero_dotProduct]
          · exact (hLpd _ h0).le
        have h2 := hR_nn_direct us hsuppu
        linarith [hqfu0, h1, h2]
      have hd0_eq : ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us)) = 0 := by
        by_contra hne; linarith [hLpd _ hne]
      -- Step to first boundary zero `t* > 0`
      let Sx : Finset ℝ := (Finset.univ.filter fun i => ux i < 0).image fun i => sf.x i / (-ux i)
      let Ss : Finset ℝ := (Finset.univ.filter fun i => 0 < sf.s i ∧ us i < 0).image fun i => sf.s i / (-us i)
      let Sbd : Finset ℝ := Sx ∪ Ss
      have hSbd_ne : Sbd.Nonempty := by
        rcases hneg_coord with ⟨i, hi⟩ | ⟨i, hsi, hi⟩
        · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)⟩
        · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, hi⟩, rfl⟩)⟩
      set tstar : ℝ := Sbd.min' hSbd_ne with htstar_def
      have ht_pos : 0 < tstar := by
        have hm := Finset.min'_mem Sbd hSbd_ne
        rcases Finset.mem_union.mp hm with h1 | h2
        · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h1
          rw [htstar_def, ← heq]; exact div_pos (sf.hx_pos i) (by linarith [(Finset.mem_filter.mp hi).2])
        · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h2
          rw [htstar_def, ← heq]; exact div_pos (Finset.mem_filter.mp hi).2.1 (by linarith [(Finset.mem_filter.mp hi).2.2])
      set x' : V → ℝ := fun i => sf.x i + tstar * ux i
      set s' : V → ℝ := fun i => sf.s i + tstar * us i
      have hx'_nn : ∀ i, 0 ≤ x' i := fun i => by
        by_cases h : ux i < 0
        · have hle : tstar ≤ sf.x i / (-ux i) := Finset.min'_le Sbd _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
          have := (le_div_iff₀ (by linarith : 0 < -ux i)).mp hle; dsimp only [x']; linarith
        · dsimp only [x']; nlinarith [sf.hx_pos i]
      have hs'_nn : ∀ i, 0 ≤ s' i := fun i => by
        by_cases h0 : sf.s i = 0
        · simp [s', h0, hsuppu i h0]
        · have hsi : 0 < sf.s i := lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (Ne.symm h0)
          by_cases h : us i < 0
          · have hle : tstar ≤ sf.s i / (-us i) := Finset.min'_le Sbd _
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, h⟩, rfl⟩))
            have := (le_div_iff₀ (by linarith : 0 < -us i)).mp hle; dsimp only [s']; linarith
          · dsimp only [s']; nlinarith [StationaryFailure.hs_nn D sf i]
      -- Compute upper bound on `V(x'; 1)`: equals `V(sf.x; 1) < 1`!
      have hV_le : D.Vval q x' 1 ≤ D.Vval q sf.x 1 := by
        set u' : V → ℝ := fun i => 1 + s' i
        set u0 : V → ℝ := fun i => 1 + sf.s i
        set du0 : V → ℝ := ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us))
        have hstep1 := hpart1 x' u'
        dsimp only at hstep1
        have hsub_eq : x' - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) = tstar • du0 := by
          ext i
          have hlin : (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) +
              tstar • ((q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us))) := by
            have hu_eq : u' = (fun _ => (1 : ℝ)) + sf.s + tstar • us := by ext j; dsimp only [u', s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hu_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
              smul_add, smul_add, smul_smul, mul_comm (q : ℝ) tstar, ← smul_smul]
            congr 1; congr 1; dsimp only [a, v]; rw [D.AT_mulVec_one_eq]
          have := congrFun hlin i
          have hxi := congrFun hx_eq i
          simp only [x', du0, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this hxi ⊢
          linarith
        have hcomp_u : dotProduct us sf.y = 0 := Finset.sum_eq_zero fun i _ => by
          by_cases h0 : sf.s i = 0
          · rw [hsuppu i h0, zero_mul]
          · rw [hcomp_pt i (lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (Ne.symm h0)), mul_zero]
        have huRu : dotProduct u' (R *ᵥ u') = D.Vval q sf.x 1 + tstar ^ 2 * dotProduct us (R *ᵥ us) := by
          have hR0 : R *ᵥ u0 = sf.y := by
            rw [hy_eq]; change R *ᵥ ((fun _ => (1 : ℝ)) + sf.s) = r0 + R *ᵥ sf.s; rw [Matrix.mulVec_add]
          have hu_eq' : u' = u0 + tstar • us := by
            ext j; dsimp only [u', u0, s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hu_eq', Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hR0]
          have hsym : dotProduct us (R *ᵥ u0) = dotProduct u0 (R *ᵥ us) := by
            rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hR_sym]
            exact dotProduct_comm _ _
          rw [← hsym, hR0, hcomp_u]
          have hV0 : dotProduct u0 sf.y = D.Vval q sf.x 1 := by
            rw [StationaryFailure.V_eq_sum_y D hq sf]
            simp only [dotProduct, u0, add_mul, one_mul, Finset.sum_add_distrib]
            have : ∑ i : V, sf.s i * sf.y i = 0 := Finset.sum_eq_zero fun i _ => by
              by_cases h0 : sf.s i = 0
              · rw [h0, zero_mul]
              · rw [hcomp_pt i (lt_of_le_of_ne (StationaryFailure.hs_nn D sf i) (Ne.symm h0)), mul_zero]
            linarith
          rw [hV0]; ring
        have hLsc : dotProduct (tstar • du0) (D.Lmat q *ᵥ (tstar • du0)) =
            tstar ^ 2 * dotProduct du0 (D.Lmat q *ᵥ du0) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [hsub_eq, hLsc, huRu] at hstep1
        have hV_upper : D.Vval q x' 1 ≤ ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform x' +
            ∑ i : V, (u' i - (q : ℝ) * D.outSum x' i) ^ 2 := by
          dsimp only [Vval]
          rw [add_comm]
          exact add_le_add_right (Finset.sum_le_sum fun i _ => by
            by_cases h0 : 0 ≤ 1 - (q : ℝ) * D.outSum x' i
            · rw [max_eq_right h0]
              exact pow_le_pow_left₀ h0 (by dsimp only [u']; linarith [hs'_nn i]) 2
            · rw [max_eq_left (by linarith), zero_pow (by norm_num)]; exact sq_nonneg _) _
        linarith [hV_upper, hstep1, show tstar ^ 2 * dotProduct du0 (D.Lmat q *ᵥ du0) +
          tstar ^ 2 * dotProduct us (R *ᵥ us) = 0 by linear_combination tstar ^ 2 * hqfu0]
      have hVx_lt : D.Vval q x' 1 < 1 := by linarith [hV_le, StationaryFailure.V_eq_sum_y D hq sf, sf.hval_lt]
      -- At `t*`, either some `x'_i = 0` (contradicting `hdel`!) or some `s'_i = 0` with `s_i > 0`
      have hm := Finset.min'_mem Sbd hSbd_ne
      rcases Finset.mem_union.mp hm with h1 | h2
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h1
        have hxi0 : x' i = 0 := by
          have hneg : ux i ≠ 0 := by linarith [(Finset.mem_filter.mp hi).2]
          dsimp only [x']; rw [htstar_def, ← heq]; field_simp [hneg]; ring
        have := hdel x' 1 hx'_nn (by norm_num) ⟨i, hxi0⟩
        linarith
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h2
        have hsi_pos : 0 < sf.s i := (Finset.mem_filter.mp hi).2.1
        have hsi0 : s' i = 0 := by
          have hneg : us i ≠ 0 := by linarith [(Finset.mem_filter.mp hi).2.2]
          dsimp only [s']; rw [htstar_def, ← heq]; field_simp [hneg]; ring
        -- Now `(x', s')` achieves exact equality in the upper bound, so `s' = (q A x' - 1)_+`,
        -- hence `x'` is a stationary failure with strictly fewer positive slacks!
        have hVx_eq : D.Vval q x' 1 = D.Vval q sf.x 1 :=
          le_antisymm hV_le (by
            exact hmin x' (fun k => max 0 ((q : ℝ) * D.outSum x' k - 1)) hx'_nn (fun k => le_max_left _ _) |>.trans
              (by
                dsimp only [Vval]
                refine le_of_eq ?_
                rw [add_comm]; congr 1
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : (q : ℝ) * D.outSum x' k ≤ 1
                · rw [max_eq_right (show 0 ≤ 1 - (q : ℝ) * D.outSum x' k by linarith),
                    max_eq_left (show (q : ℝ) * D.outSum x' k - 1 ≤ 0 by linarith)]; ring
                · rw [max_eq_left (show 1 - (q : ℝ) * D.outSum x' k ≤ 0 by linarith),
                    max_eq_right (show 0 ≤ (q : ℝ) * D.outSum x' k - 1 by linarith)]; ring))
        -- From `V(x'; 1) = (x' - q M Aᵀ u')ᵀ L (x' - q M Aᵀ u') + u'ᵀ R u'`, every row has
        -- `(max 0 (1 - q A x'))^2 = (1 + s' - q A x')^2`, so `s' = (q A x' - 1)_+`!
        have hsum_eq : ∑ k : V, (max 0 (1 - (q : ℝ) * D.outSum x' k)) ^ 2 =
            ∑ k : V, (1 + s' k - (q : ℝ) * D.outSum x' k) ^ 2 := by
          set u' : V → ℝ := fun k => 1 + s' k
          set u0 : V → ℝ := fun k => 1 + sf.s k
          set du0 : V → ℝ := ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us))
          have hstep1 := hpart1 x' u'
          dsimp only at hstep1
          have hsub_eq : x' - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) = tstar • du0 := by
            ext k
            have hlin : (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) +
                tstar • ((q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us))) := by
              have hu_eq : u' = (fun _ => (1 : ℝ)) + sf.s + tstar • us := by ext j; dsimp only [u', s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hu_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
                Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
                smul_add, smul_add, smul_smul, mul_comm (q : ℝ) tstar, ← smul_smul]
              congr 1; congr 1; dsimp only [a, v]; rw [D.AT_mulVec_one_eq]
            have := congrFun hlin k
            have hxk := congrFun hx_eq k
            simp only [x', du0, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this hxk ⊢
            linarith
          have hcomp_u : dotProduct us sf.y = 0 := Finset.sum_eq_zero fun k _ => by
            by_cases h0 : sf.s k = 0
            · rw [hsuppu k h0, zero_mul]
            · rw [hcomp_pt k (lt_of_le_of_ne (StationaryFailure.hs_nn D sf k) (Ne.symm h0)), mul_zero]
          have huRu : dotProduct u' (R *ᵥ u') = D.Vval q sf.x 1 + tstar ^ 2 * dotProduct us (R *ᵥ us) := by
            have hR0 : R *ᵥ u0 = sf.y := by
              rw [hy_eq]; change R *ᵥ ((fun _ => (1 : ℝ)) + sf.s) = r0 + R *ᵥ sf.s; rw [Matrix.mulVec_add]
            have hu_eq' : u' = u0 + tstar • us := by ext j; dsimp only [u', u0, s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hu_eq', Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
              dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hR0]
            have hsym : dotProduct us (R *ᵥ u0) = dotProduct u0 (R *ᵥ us) := by
              rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hR_sym]
              exact dotProduct_comm _ _
            rw [← hsym, hR0, hcomp_u]
            have hV0 : dotProduct u0 sf.y = D.Vval q sf.x 1 := by
              rw [StationaryFailure.V_eq_sum_y D hq sf]
              simp only [dotProduct, u0, add_mul, one_mul, Finset.sum_add_distrib]
              have : ∑ k : V, sf.s k * sf.y k = 0 := Finset.sum_eq_zero fun k _ => by
                by_cases h0 : sf.s k = 0
                · rw [h0, zero_mul]
                · rw [hcomp_pt k (lt_of_le_of_ne (StationaryFailure.hs_nn D sf k) (Ne.symm h0)), mul_zero]
              linarith
            rw [hV0]; ring
          have hLsc : dotProduct (tstar • du0) (D.Lmat q *ᵥ (tstar • du0)) =
              tstar ^ 2 * dotProduct du0 (D.Lmat q *ᵥ du0) := by
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
          rw [hsub_eq, hLsc, huRu] at hstep1
          have hsum_le : ∑ k : V, (max 0 (1 - (q : ℝ) * D.outSum x' k)) ^ 2 ≤
              ∑ k : V, (1 + s' k - (q : ℝ) * D.outSum x' k) ^ 2 := Finset.sum_le_sum fun k _ => by
            by_cases h0 : 0 ≤ 1 - (q : ℝ) * D.outSum x' k
            · rw [max_eq_right h0]; exact pow_le_pow_left₀ h0 (by linarith [hs'_nn k]) 2
            · rw [max_eq_left (by linarith), zero_pow (by norm_num)]; exact sq_nonneg _
          dsimp only [Vval] at hVx_eq
          have hstep1' : ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform x' + ∑ k : V, (1 + s' k - (q : ℝ) * D.outSum x' k) ^ 2 ≤
              D.Vval q sf.x 1 := by
            linarith [hstep1, show tstar ^ 2 * dotProduct du0 (D.Lmat q *ᵥ du0) +
              tstar ^ 2 * dotProduct us (R *ᵥ us) = 0 by linear_combination tstar ^ 2 * hqfu0]
          dsimp only [Vval] at hstep1'
          linarith [hstep1', hsum_le, hVx_eq]
        have hs'_eq : ∀ k : V, s' k = max 0 ((q : ℝ) * D.outSum x' k - 1) := by
          have hpt_le : ∀ k : V, (max 0 (1 - (q : ℝ) * D.outSum x' k)) ^ 2 ≤
              (1 + s' k - (q : ℝ) * D.outSum x' k) ^ 2 := fun k => by
            by_cases h0 : 0 ≤ 1 - (q : ℝ) * D.outSum x' k
            · rw [max_eq_right h0]; exact pow_le_pow_left₀ h0 (by linarith [hs'_nn k]) 2
            · rw [max_eq_left (by linarith), zero_pow (by norm_num)]; exact sq_nonneg _
          have hpt_eq := (Finset.sum_eq_sum_iff_of_le (fun k _ => hpt_le k)).mp hsum_eq
          intro k
          have hk := hpt_eq k (Finset.mem_univ k)
          by_cases h0 : 0 ≤ 1 - (q : ℝ) * D.outSum x' k
          · rw [max_eq_right h0] at hk
            rw [max_eq_left (by linarith)]
            nlinarith [hs'_nn k, hk]
          · rw [max_eq_left (by linarith)] at hk
            have hz : 1 + s' k - (q : ℝ) * D.outSum x' k = 0 := by nlinarith
            rw [max_eq_right (by linarith)]; linarith
        have hx'_pos : ∀ k : V, 0 < x' k := fun k => lt_of_le_of_ne (hx'_nn k) (fun h0 => by
          have := hdel x' 1 hx'_nn (by norm_num) ⟨k, h0.symm⟩; linarith)
        -- `x'` is stationary: `L x' = q Aᵀ (1 + s')`!
        have hstat' : ∀ k : V, D.gapSum x' k = ((q : ℝ) - 2) * D.inSum (fun j => max 0 (1 - (q : ℝ) * D.outSum x' j)) k := by
          set u' : V → ℝ := fun j => 1 + s' j
          have hsub_eq : x' - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) = tstar • (ux - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us))) := by
            ext k
            have hlin : (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) = a + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ sf.s)) +
                tstar • ((q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ us))) := by
              have hu_eq : u' = (fun _ => (1 : ℝ)) + sf.s + tstar • us := by ext j; dsimp only [u', s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hu_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
                Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
                smul_add, smul_add, smul_smul, mul_comm (q : ℝ) tstar, ← smul_smul]
              congr 1; congr 1; dsimp only [a, v]; rw [D.AT_mulVec_one_eq]
            have := congrFun hlin k
            have hxk := congrFun hx_eq k
            simp only [x', Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this hxk ⊢
            linarith
          have hLx' : D.Lmat q *ᵥ x' = (q : ℝ) • (D.Aᵀ *ᵥ u') := by
            have : x' = (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ u')) := sub_eq_zero.mp (by rw [hsub_eq, hd0_eq, smul_zero])
            rw [this, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hLM, Matrix.one_mulVec]
          intro k
          have hk := congrFun hLx' k
          have hrow : ∀ j, u' j - (q : ℝ) * D.outSum x' j = max 0 (1 - (q : ℝ) * D.outSum x' j) := fun j => by
            dsimp only [u']; rw [hs'_eq j]
            by_cases hj : (q : ℝ) * D.outSum x' j ≤ 1
            · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
            · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          simp only [Lmat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, D.F_mulVec] at hk
          have hAA : ((D.Aᵀ * D.A) *ᵥ x') k = D.inSum (D.outSum x') k := by
            rw [← Matrix.mulVec_mulVec, D.AT_mulVec]; congr 1; ext j; exact D.A_mulVec x' j
          rw [hAA] at hk
          have hATu : (D.Aᵀ *ᵥ u') k = D.inSum (fun j => max 0 (1 - (q : ℝ) * D.outSum x' j)) k +
              (q : ℝ) * D.inSum (D.outSum x') k := by
            rw [D.AT_mulVec]; dsimp only [inSum]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by linarith [hrow j]
          rw [hATu] at hk
          have : (q : ℝ) / ((q : ℝ) - 2) * D.gapSum x' k =
              (q : ℝ) * D.inSum (fun j => max 0 (1 - (q : ℝ) * D.outSum x' j)) k := by linarith
          field_simp [hh_pos.ne'] at this
          nlinarith [hq_pos]
        let sf' : D.StationaryFailure q :=
          { x := x'
            hx_pos := hx'_pos
            y := fun k => max 0 (1 - (q : ℝ) * D.outSum x' k)
            s := s'
            hy_eq := fun _ => rfl
            hs_eq := hs'_eq
            hstat := hstat'
            hval_lt := by
              have hV' : D.Vval q x' 1 = ∑ k : V, max 0 (1 - (q : ℝ) * D.outSum x' k) := by
                have := D.F_form_eq_dot x'
                dsimp only [Vval, Fform]
                have h1 : ∑ k : V, x' k * D.gapSum x' k =
                    ((q : ℝ) - 2) * ∑ k : V, max 0 (1 - (q : ℝ) * D.outSum x' k) * D.outSum x' k := by
                  calc _ = ((q : ℝ) - 2) * ∑ k : V, x' k * D.inSum (fun j => max 0 (1 - (q : ℝ) * D.outSum x' j)) k := by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hstat' k]; ring
                    _ = _ := by
                        congr 1; simp only [inSum, outSum, inn, out, Finset.mul_sum, Finset.sum_filter]
                        rw [Finset.sum_comm]
                        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
                          split_ifs <;> ring
                rw [h1, ← mul_assoc, show (q : ℝ) / ((q : ℝ) - 2) * ((q : ℝ) - 2) = (q : ℝ) by field_simp [hh_pos.ne'],
                  Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by
                  by_cases hk : (q : ℝ) * D.outSum x' k ≤ 1
                  · rw [max_eq_right (by linarith)]; ring
                  · rw [max_eq_left (by linarith)]; ring
              linarith [hV', hVx_lt] }
        have hsub : (Finset.univ.filter fun k => 0 < s' k) ⊂ (Finset.univ.filter fun k => 0 < sf.s k) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk => ?_, fun heq => ?_⟩
          · have hsk := (Finset.mem_filter.mp hk).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hc; push Not at hc
            have h0 : sf.s k = 0 := le_antisymm hc (StationaryFailure.hs_nn D sf k)
            simp [s', h0, hsuppu k h0] at hsk
          · have : i ∈ Finset.univ.filter fun k => 0 < s' k :=
              heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi_pos⟩
            have := (Finset.mem_filter.mp this).2
            linarith [hsi0]
        have hlt_card := Finset.card_lt_card hsub
        have := hminJ sf'
        dsimp only [sf', J] at this hlt_card
        omega
    -- Deduce `R[J_0, J_0] ≻ 0` and `F + m A_{\bar J_0}ᵀ A_{\bar J_0} ≻ 0`!
    have hR_pd : ∀ z : V → ℝ, z ≠ 0 → (∀ i, sf.s i = 0 → z i = 0) → 0 < dotProduct z (R *ᵥ z) := by
      intro z hz hsupp
      have := (hjoint_ge ((q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ z))) z hsupp).2 (Or.inr hz)
      have hsub0 : (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ z)) - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ z)) = 0 := sub_self _
      rw [hsub0] at this; simpa using this
    have hF_bar_pd : ∀ z : V → ℝ, z ≠ 0 →
        0 < dotProduct z (D.F *ᵥ z) + (q : ℝ) * ((q : ℝ) - 2) *
          ∑ i : V, if sf.s i = 0 then (D.outSum z i) ^ 2 else 0 := by
      intro z hz
      let ds : V → ℝ := fun i => if sf.s i = 0 then 0 else (q : ℝ) * D.outSum z i
      have hsupp : ∀ i, sf.s i = 0 → ds i = 0 := fun i hi => by simp [ds, hi]
      have h := (hjoint_ge (z + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds))) ds hsupp).2 (by
        by_contra hc; push Not at hc
        have hds0 : ds = 0 := hc.2
        rw [hds0, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, add_zero] at hc
        exact hz hc.1)
      have hsub : z + (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds)) - (q : ℝ) • (M *ᵥ (D.Aᵀ *ᵥ ds)) = z := add_sub_cancel_right _ _
      rw [hsub] at h
      have hL := D.dotProduct_Lmat_eq q z
      have hATds : dotProduct (D.Aᵀ *ᵥ ds) (M *ᵥ (D.Aᵀ *ᵥ ds)) =
          (1 / (q : ℝ) ^ 2) * (dotProduct ds ds - dotProduct ds (R *ᵥ ds)) := by
        have hRds : dotProduct ds (R *ᵥ ds) =
            dotProduct ds ds - (q : ℝ) ^ 2 * dotProduct (D.Aᵀ *ᵥ ds) (M *ᵥ (D.Aᵀ *ᵥ ds)) := by
          simp only [R, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
          congr 2
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            vecMul_eq_transpose_mulVec]
        field_simp [hq_pos.ne']; linarith
      have hM_nn : 0 ≤ dotProduct (D.Aᵀ *ᵥ ds) (M *ᵥ (D.Aᵀ *ᵥ ds)) := by
        set u := M *ᵥ (D.Aᵀ *ᵥ ds)
        have hLu : D.Lmat q *ᵥ u = D.Aᵀ *ᵥ ds := by
          dsimp only [u]; rw [Matrix.mulVec_mulVec, hLM, Matrix.one_mulVec]
        rw [← hLu, dotProduct_comm]
        have h := (hjoint_ge u 0 (fun _ _ => rfl)).1
        simp only [Matrix.mulVec_zero, smul_zero, sub_zero, zero_dotProduct, add_zero] at h
        exact h
      have hdsR_le : dotProduct ds (R *ᵥ ds) ≤ dotProduct ds ds := by
        have := mul_nonneg (sq_nonneg (q : ℝ)) hM_nn
        have hRds : dotProduct ds (R *ᵥ ds) =
            dotProduct ds ds - (q : ℝ) ^ 2 * dotProduct (D.Aᵀ *ᵥ ds) (M *ᵥ (D.Aᵀ *ᵥ ds)) := by
          simp only [R, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
          congr 2
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            vecMul_eq_transpose_mulVec]
        linarith
      -- Actually use `hR_le`: `dotProduct ds (R *ᵥ ds) ≤ ...`? No, we want `ds^T ds`!
      -- Expand `0 < z^T L z + ds^T R ds`... wait, in the joint Hessian `(dx, ds)` the term is
      -- `dx^T L dx - 2 q ds^T A dx + ds^T ds`! At `dx = z, ds = q A_{J_0} z`, it gives:
      -- `z^T L z - q^2 ||A_{J_0} z||^2 = (q/h) z^T (F + m A_{\bar J_0}^T A_{\bar J_0}) z > 0`!
      have hpos_sc : 0 < ((q : ℝ) / ((q : ℝ) - 2)) * D.Fform z +
          (q : ℝ) ^ 2 * ∑ i : V, if sf.s i = 0 then (D.outSum z i) ^ 2 else 0 := by
        have htest := (hjoint_ge z ds hsupp).2 (Or.inl hz)
        have h_direct := hpart1 z ds
        dsimp only at h_direct
        have hsum_eq : ∑ i : V, (ds i - (q : ℝ) * D.outSum z i) ^ 2 =
            (q : ℝ) ^ 2 * ∑ i : V, if sf.s i = 0 then (D.outSum z i) ^ 2 else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            dsimp only [ds]; split_ifs <;> ring
        rw [h_direct, hsum_eq] at htest
        exact htest
      rw [D.F_form_eq_dot z] at hpos_sc
      have hmul := mul_lt_mul_of_pos_left hpos_sc (div_pos hh_pos hq_pos)
      have h1 : ((q : ℝ) - 2) / (q : ℝ) * (((q : ℝ) / ((q : ℝ) - 2)) * dotProduct z (D.F *ᵥ z) +
          (q : ℝ) ^ 2 * ∑ i : V, if sf.s i = 0 then (D.outSum z i) ^ 2 else 0) =
          dotProduct z (D.F *ᵥ z) + (q : ℝ) * ((q : ℝ) - 2) *
            ∑ i : V, if sf.s i = 0 then (D.outSum z i) ^ 2 else 0 := by
        field_simp [hh_pos.ne', hq_pos.ne']
      rw [mul_zero, h1] at hmul; exact hmul
    have hsign : 0 ≤ S → ∃ i : V, r0 i < 0 ∧ 0 < R i i := fun hS_nn => by
      have hneg : dotProduct r0 sf.s < 0 := by linarith
      have hex : ∃ i : V, r0 i * sf.s i < 0 := by
        by_contra hc; push Not at hc
        have hnn : 0 ≤ dotProduct r0 sf.s := Finset.sum_nonneg fun i _ => hc i
        linarith
      obtain ⟨i, hi⟩ := hex
      have hsi_pos : 0 < sf.s i := by
        by_contra hc; push Not at hc
        have h0 : sf.s i = 0 := le_antisymm hc (StationaryFailure.hs_nn D sf i)
        simp [h0] at hi
      have hr0_neg : r0 i < 0 := by nlinarith
      let ei : V → ℝ := fun k => if k = i then 1 else 0
      have hei_ne : ei ≠ 0 := fun h0 => by have := congrFun h0 i; simp [ei] at this
      have hei_supp : ∀ k, sf.s k = 0 → ei k = 0 := fun k hk => by
        dsimp only [ei]; rw [ite_eq_right (fun h => by subst h; linarith)]
      have hRii := hR_pd ei hei_ne hei_supp
      have hRii_eq : dotProduct ei (R *ᵥ ei) = R i i := by
        simp [dotProduct, Matrix.mulVec, ei]
      rw [hRii_eq] at hRii
      exact ⟨i, hr0_neg, hRii⟩
    exact ⟨hx_eq, hy_eq, hsRs_lt, hR_pd, hF_bar_pd, hsign⟩
  -- Part 3: Regular graph `A 1 = Aᵀ 1 = d 1`, `n ≥ q d + 1`
  have hpart3 : ∀ d : ℝ, 0 < d → (∀ i, D.outdegVec i = d) → (∀ i, D.indegVec i = d) →
      (q : ℝ) * d + 1 ≤ (Fintype.card V : ℝ) →
      let g : ℝ := (Fintype.card V : ℝ) - 1 - 2 * d
      let h : ℝ := (q : ℝ) - 2
      let T : ℝ := g + (q : ℝ) * h * d ^ 2
      let Δ : ℝ := ((Fintype.card V : ℝ) - 1 - (q : ℝ) * d) * ((Fintype.card V : ℝ) - 1 + h * d)
      (∀ i, a i = h * d / T) ∧ (∀ i, r0 i = g / T) ∧ S = Δ / T ∧ 0 ≤ S ∧
      (∀ sf : D.StationaryFailure q, False) := by
    intro d hd hout hin hn_ge g h T Δ
    have hg_nn : 0 ≤ g := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      dsimp only [g]; nlinarith
    have hT_pos : 0 < T := by
      have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hh_pos' : 0 < h := by dsimp only [h]; linarith
      dsimp only [T]; nlinarith [sq_pos_of_pos hd, hg_nn, mul_pos (mul_pos hq_pos hh_pos') (sq_pos_of_pos hd)]
    have hΔ_nn : 0 ≤ Δ := by
      dsimp only [Δ, h]; exact mul_nonneg (by linarith) (by nlinarith)
    have hD1 : D.Dmat q *ᵥ (fun _ => (1 : ℝ)) = fun _ => T := by
      ext i
      have hF1 : (D.F *ᵥ fun _ => (1 : ℝ)) i = g := by
        rw [D.F_eq_J_sub]
        simp only [Matrix.mulVec, dotProduct,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [D.sum_A_row i, hout i, show ∑ j : V, D.Aᵀ i j = d from by
          simp only [Matrix.transpose_apply]; rw [D.sum_A_col i, hin i]]
        dsimp only [g]; ring
      have hAA1 : ((D.Aᵀ * D.A) *ᵥ fun _ => (1 : ℝ)) i = d ^ 2 := by
        rw [← Matrix.mulVec_mulVec]
        have h1 : D.A *ᵥ (fun _ => (1 : ℝ)) = fun _ => d := funext fun j => by rw [D.A_mulVec_one, hout j]
        rw [h1, show (fun _ : V => d) = d • fun _ : V => (1 : ℝ) by ext; simp,
          Matrix.mulVec_smul, D.AT_mulVec_one_eq]; simp only [Pi.smul_apply, smul_eq_mul, hin i]; ring
      simp only [Dmat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hF1, hAA1]; dsimp only [T, h]
    have hL1 : D.Lmat q *ᵥ (fun _ => (1 : ℝ)) = fun _ => ((q : ℝ) / h) * T := by
      rw [D.Lmat_eq_smul_Dmat q hq, Matrix.smul_mulVec, hD1]; ext i; simp [h]
    have hM1 : M *ᵥ (fun _ => (1 : ℝ)) = fun _ => h / ((q : ℝ) * T) := by
      have := congrArg (M *ᵥ ·) hL1
      rw [Matrix.mulVec_mulVec, hML, Matrix.one_mulVec] at this
      have hsc : (fun _ : V => (q : ℝ) / h * T) = ((q : ℝ) / h * T) • fun _ : V => (1 : ℝ) := by
        ext; simp
      rw [hsc, Matrix.mulVec_smul] at this
      ext i
      have hi := congrFun this i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      have hmul : ((q : ℝ) * T) * (M *ᵥ fun _ => (1 : ℝ)) i = h := by
        have h1 := congrArg (h * ·) hi
        have heq1 : h * ((q : ℝ) / h * T * (M *ᵥ fun _ => (1 : ℝ)) i) =
            ((q : ℝ) * T) * (M *ᵥ fun _ => (1 : ℝ)) i := by
          have hhne : h ≠ 0 := hh_pos.ne'
          calc h * ((q : ℝ) / h * T * (M *ᵥ fun _ => (1 : ℝ)) i)
              = (h * ((q : ℝ) / h)) * T * (M *ᵥ fun _ => (1 : ℝ)) i := by ring
            _ = ((q : ℝ) * T) * (M *ᵥ fun _ => (1 : ℝ)) i := by rw [mul_div_cancel₀ _ hhne]
        linarith
      exact eq_div_of_mul_eq (mul_ne_zero hq_pos.ne' hT_pos.ne') (by linarith)
    have ha_eq : ∀ i, a i = h * d / T := fun i => by
      dsimp only [a, v]
      have hv_eq : D.indegVec = d • fun _ : V => (1 : ℝ) := funext fun j => by simp [hin j]
      rw [hv_eq, Matrix.mulVec_smul, hM1]
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hq_pos.ne', hT_pos.ne']
    have hr0_eq' : ∀ i, r0 i = g / T := fun i => by
      have := congrFun hr0_eq i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D.A_mulVec] at this
      have hAa : D.outSum a i = d * (h * d / T) := by
        dsimp only [outSum]; simp_rw [ha_eq, Finset.sum_const, nsmul_eq_mul]
        have : ((D.out i).card : ℝ) = d := hout i
        rw [this]
      rw [this, hAa]
      have h1 : 1 - (q : ℝ) * (d * (h * d / T)) = (T - (q : ℝ) * h * d ^ 2) / T := by
        field_simp [hT_pos.ne']
      rw [h1]; congr 1; dsimp only [T]; ring
    have hS_eq' : S = Δ / T := by
      have hsum : dotProduct (fun _ => (1 : ℝ)) r0 = 1 + S := hS_eq
      have hL : dotProduct (fun _ => (1 : ℝ)) r0 = (Fintype.card V : ℝ) * (g / T) := by
        simp_rw [dotProduct, one_mul, hr0_eq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hL] at hsum
      have : S = (Fintype.card V : ℝ) * (g / T) - 1 := by linarith
      rw [this]
      have h1 : (Fintype.card V : ℝ) * (g / T) - 1 = ((Fintype.card V : ℝ) * g - T) / T := by
        field_simp [hT_pos.ne']
      rw [h1]; congr 1; dsimp only [Δ, T, g, h]; ring
    have hS_nn : 0 ≤ S := by rw [hS_eq']; exact div_nonneg hΔ_nn hT_pos.le
    have hno : ∀ sf : D.StationaryFailure q, False := fun sf => by
      have ⟨_, _, hlt⟩ := hpart2_core sf
      have hr0s_nn : 0 ≤ dotProduct r0 sf.s := Finset.sum_nonneg fun i _ =>
        mul_nonneg (by rw [hr0_eq' i]; exact div_nonneg hg_nn hT_pos.le) (StationaryFailure.hs_nn D sf i)
      linarith
    exact ⟨ha_eq, hr0_eq', hS_eq', hS_nn, hno⟩
  exact ⟨hpart1, hpart2, hpart3⟩

end OrientedDigraph

/-! ## §3. Turn 28 `(3)–(6)`: Outregular Schur Formulas & Variance Lower Bounds -/

namespace OrientedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedDigraph V)

private lemma strict_Y_div (q : ℝ) (hq : 3 ≤ q) (dN : ℕ) (hdN1 : 1 ≤ dN)
    (n X0 XU numX0 numXU md1 : ℝ) (hn_ge : q * (dN : ℝ) + 1 < n)
    (hX0_eq : X0 = (n + q * (q - 2) * (dN : ℝ) - 1) / (q * (n - 1 - 2 * (dN : ℝ) + (dN : ℝ))))
    (hX0_pos : 0 < X0) (hXU_pos : 0 < XU) (hXU_lt : XU < X0)
    (hden0 : 0 < 1 / q - X0 / n) (hdenU : 0 < 1 / q - XU / n)
    (hmd1_pos : 0 < md1)
    (hnumX0_pos : 0 < numX0)
    (hnumX0_eq : numX0 = ((q - 2) * (dN : ℝ) * n - ((n - 1 - 2 * (dN : ℝ)) + q * (q - 2) * (dN : ℝ) ^ 2) * X0) / md1)
    (hnumXU_eq : numXU = ((q - 2) * (dN : ℝ) * n - ((n - 1 - 2 * (dN : ℝ)) + q * (q - 2) * (dN : ℝ) ^ 2) * XU) / md1)
    (hn_ge2 : dN = 1 → q + 2 ≤ n) :
    (numX0 / X0) ^ 2 * X0 / (1 / q - X0 / n) < numXU ^ 2 / (XU / q - XU ^ 2 / n) := by
  have hq_pos : 0 < q := by linarith
  have hh_pos : 0 < q - 2 := by linarith
  have hd_pos : 0 < (dN : ℝ) := by exact_mod_cast hdN1
  have hn_pos : 0 < n := by linarith [mul_pos hq_pos hd_pos]
  set T : ℝ := (n - 1 - 2 * (dN : ℝ)) + q * (q - 2) * (dN : ℝ) ^ 2
  set a : ℝ := (q - 2) * (dN : ℝ) * n
  set u : ℝ := a - T * X0
  have hT_pos : 0 < T := by
    have h1 : 0 ≤ n - 1 - 2 * (dN : ℝ) := by linarith [mul_nonneg hh_pos.le hd_pos.le]
    exact add_pos_of_nonneg_of_pos h1 (mul_pos (mul_pos hq_pos hh_pos) (sq_pos_of_pos hd_pos))
  have hk_pos : 0 < X0 - XU := sub_pos.mpr hXU_lt
  have hu_pos : 0 < u := by
    have h := (eq_div_iff hmd1_pos.ne').mp hnumX0_eq
    have : u = numX0 * md1 := by dsimp only [u, a, T]; linarith
    rw [this]; exact mul_pos hnumX0_pos hmd1_pos
  have hd0_p : 0 < X0 * (1 / q - X0 / n) := mul_pos hX0_pos hden0
  have hdU_p : 0 < XU * (1 / q - XU / n) := mul_pos hXU_pos hdenU
  have hL : (numX0 / X0) ^ 2 * X0 / (1 / q - X0 / n) = u ^ 2 / (md1 ^ 2 * (X0 * (1 / q - X0 / n))) := by
    rw [hnumX0_eq]; field_simp [hX0_pos.ne', hden0.ne', hmd1_pos.ne']
  have hR : numXU ^ 2 / (XU / q - XU ^ 2 / n) =
      (u + T * (X0 - XU)) ^ 2 / (md1 ^ 2 * (XU * (1 / q - XU / n))) := by
    rw [hnumXU_eq]
    have hXU_rw : XU / q - XU ^ 2 / n = XU * (1 / q - XU / n) := by ring
    rw [hXU_rw]; field_simp [hXU_pos.ne', hdenU.ne', hmd1_pos.ne']
    dsimp only [u, a, T]; ring
  rw [hL, hR, div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hmd1_pos) hd0_p)
    (mul_pos (sq_pos_of_pos hmd1_pos) hdU_p)]
  have hkey : 0 < (1 / q) * (a + T * X0) - 2 * (1 / n) * a * X0 := by
    have hfac : q * ((1 / q) * (a + T * X0) - 2 * (1 / n) * a * X0) =
        (q - 2) * (dN : ℝ) * n + X0 * (n - 1 - 2 * (dN : ℝ) + q * (q - 2) * (dN : ℝ) * ((dN : ℝ) - 2)) := by
      dsimp only [a, T]; field_simp [hq_pos.ne', hn_pos.ne']; ring
    have hrhs_pos : 0 < (q - 2) * (dN : ℝ) * n +
        X0 * (n - 1 - 2 * (dN : ℝ) + q * (q - 2) * (dN : ℝ) * ((dN : ℝ) - 2)) := by
      by_cases hd2 : 2 ≤ dN
      · have hd2r : (2 : ℝ) ≤ (dN : ℝ) := by exact_mod_cast hd2
        have h1 : 0 < n - 1 - 2 * (dN : ℝ) := by linarith [mul_pos hh_pos hd_pos]
        have h2 : 0 ≤ q * (q - 2) * (dN : ℝ) * ((dN : ℝ) - 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg hq_pos.le hh_pos.le) hd_pos.le) (by linarith)
        exact add_pos (mul_pos (mul_pos hh_pos hd_pos) hn_pos) (mul_pos hX0_pos (by linarith))
      · have hd1 : dN = 1 := by omega
        have hn2 : q + 2 ≤ n := hn_ge2 hd1
        rw [hd1]; simp only [Nat.cast_one, mul_one]
        have hX0_lt1 : X0 < 1 := by
          rw [hX0_eq, hd1]; simp only [Nat.cast_one, mul_one]
          rw [div_lt_one (mul_pos hq_pos (by linarith))]
          have hdiff : q * (n - 1 - 2 + 1) - (n + q * (q - 2) - 1) =
              (q - 1) * (n - (q + 2)) + (q - 1) := by ring
          have hpos_d : 0 < (q - 1) * (n - (q + 2)) + (q - 1) :=
            add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (by linarith)
          linarith [hdiff, hpos_d]
        by_cases hneg : 0 ≤ n - 3 - q * (q - 2)
        · exact add_pos_of_pos_of_nonneg (mul_pos hh_pos hn_pos) (mul_nonneg hX0_pos.le (by linarith))
        · push Not at hneg
          have hmul := mul_lt_mul_of_neg_right hX0_lt1 hneg
          have hlow : 0 < (q - 2) * n + (n - 3 - q * (q - 2)) := by
            have heq_l : (q - 2) * n + (n - 3 - q * (q - 2)) =
                (q - 1) * (n - (q + 2)) + (3 * q - 5) := by ring
            have : 0 < (q - 1) * (n - (q + 2)) + (3 * q - 5) :=
              add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (by linarith)
            linarith [heq_l]
          linarith [hmul, hlow]
    exact pos_of_mul_pos_right (by rw [hfac]; exact hrhs_pos) hq_pos.le
  have hpoly : (u + T * (X0 - XU)) ^ 2 * (X0 * (1 / q - X0 / n)) - u ^ 2 * (XU * (1 / q - XU / n)) =
      (X0 - XU) * (T ^ 2 * (X0 - XU) * (X0 * (1 / q - X0 / n)) + u ^ 2 * (1 / n) * (X0 - XU) +
        u * ((1 / q) * (a + T * X0) - 2 * (1 / n) * a * X0)) := by
    dsimp only [u]; field_simp [hn_pos.ne', hq_pos.ne']; ring
  have ht1 : 0 < T ^ 2 * (X0 - XU) * (X0 * (1 / q - X0 / n)) :=
    mul_pos (mul_pos (sq_pos_of_pos hT_pos) hk_pos) hd0_p
  have ht2 : 0 < u ^ 2 * (1 / n) * (X0 - XU) :=
    mul_pos (mul_pos (sq_pos_of_pos hu_pos) (div_pos one_pos hn_pos)) hk_pos
  have ht3 : 0 < u * ((1 / q) * (a + T * X0) - 2 * (1 / n) * a * X0) := mul_pos hu_pos hkey
  have hpos_diff : 0 < (u + T * (X0 - XU)) ^ 2 * (X0 * (1 / q - X0 / n)) - u ^ 2 * (XU * (1 / q - XU / n)) := by
    rw [hpoly]; exact mul_pos hk_pos (add_pos (add_pos ht1 ht2) ht3)
  have hmul_s := mul_lt_mul_of_pos_right (sub_pos.mp hpos_diff) (sq_pos_of_pos hmd1_pos)
  linarith [hmul_s]

set_option maxHeartbeats 1200000 in
/-- **Theorem 3 — Turn 28 §2 `(3)–(6)`: Outregular Schur Formulas & Variance Lower Bounds!**
On a `d`-outregular digraph (`∀ i, outdegVec i = d`, `d > 0`) with `D_mat ≻ 0` (`D_inv = D_mat⁻¹`),
`c = v - d 1`, `g = n - 1 - 2 d`, `h = q - 2`, `m = q h`, `T = g + m d^2`,
`Δ = (n - 1 - q d)(n - 1 + h d)`, and `E = cᵀ D_inv c`:
1. Exact identities `(3)`: `T a = h d 1 + h (g + d) D_inv c`,
   `T r_0 = g 1 - m (g + d) A D_inv c`, `T^2 S = Δ T - m (g + d)^2 E`.
2. Quantitative exclusion `(4)`: at `n ≥ q d + 1`, if `S < 0` or `∃ i, r_{0, i} < 0 ∧ R_{ii} > 0`,
   then `m (g + d)^2 E > min(Δ T, g^2)`.
3. Degree-only identities `(5)` & lower bounds `(6)` at any capped stationary failure
   (`∀ i, sf.x i ≤ 1 / q`) with `n ≥ q d + 1`:
   - `cᵀ x = g X - h d Y`, `q (g + d) X = n + (m d - 1) Y + U`, `q (g + d) cᵀ x = Δ + T δ + g U`.
   - `∃ i, c_i > κ` AND `‖c‖^2 > κ^2 X_0 / (1/q - X_0 / n)`! -/
theorem outregular_schur_and_variance_lower_bounds {q : ℕ} (hq : 3 ≤ q) [Nonempty V]
    (d : ℝ) (hd : 0 < d) (hout : ∀ i : V, D.outdegVec i = d)
    (Dinv : Matrix V V ℝ) (hDinv_sym : Dinvᵀ = Dinv)
    (hDinv_L : Dinv * D.Dmat q = 1) (_hDinv_R : D.Dmat q * Dinv = 1)
    (hDinv_pd : ∀ z : V → ℝ, z ≠ 0 → 0 < dotProduct z (Dinv *ᵥ z)) :
    let n : ℝ := Fintype.card V
    let h : ℝ := (q : ℝ) - 2
    let m : ℝ := (q : ℝ) * h
    let c : V → ℝ := fun i => D.indegVec i - d
    let g : ℝ := n - 1 - 2 * d
    let T : ℝ := g + m * d ^ 2
    let Δ : ℝ := (n - 1 - (q : ℝ) * d) * (n - 1 + h * d)
    let E : ℝ := dotProduct c (Dinv *ᵥ c)
    let a : V → ℝ := h • (Dinv *ᵥ D.indegVec)
    let R : Matrix V V ℝ := (1 : Matrix V V ℝ) - m • (D.A * Dinv * D.Aᵀ)
    let r0 : V → ℝ := R *ᵥ fun _ => (1 : ℝ)
    let S : ℝ := n - 1 - m * dotProduct D.indegVec (Dinv *ᵥ D.indegVec)
    (∀ i, T * a i = h * d + h * (g + d) * (Dinv *ᵥ c) i) ∧
    (∀ i, T * r0 i = g - m * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i) ∧
    (T ^ 2 * S = Δ * T - m * (g + d) ^ 2 * E) ∧
    ((q : ℝ) * d + 1 ≤ n →
      (S < 0 ∨ ∃ i : V, r0 i < 0 ∧ 0 < R i i) →
      min (Δ * T) (g ^ 2) < m * (g + d) ^ 2 * E) ∧
    ((q : ℝ) * d + 1 ≤ n →
      ∀ sf : D.StationaryFailure q, (∀ i, sf.x i ≤ 1 / (q : ℝ)) →
      let X : ℝ := ∑ i : V, sf.x i
      let Y : ℝ := ∑ i : V, sf.y i
      let U : ℝ := ∑ i : V, sf.s i
      let X0 : ℝ := (n + m * d - 1) / ((q : ℝ) * (g + d))
      let κ : ℝ := Δ / (n + m * d - 1)
      dotProduct c sf.x = g * X - h * d * Y ∧
      (q : ℝ) * (g + d) * X = n + (m * d - 1) * Y + U ∧
      (q : ℝ) * (g + d) * dotProduct c sf.x = Δ + T * sf.δ + g * U ∧
      (∃ i : V, κ < c i) ∧
      κ ^ 2 * X0 / (1 / (q : ℝ) - X0 / n) < ∑ i : V, (c i) ^ 2) := by
  intro n h m c g T Δ E a R r0 S
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hm_pos : 0 < m := mul_pos hq_pos hh_pos
  have hsum_c : ∑ i : V, c i = 0 := by
    have hsum_io : ∑ i : V, D.indegVec i = ∑ i : V, D.outdegVec i := by
      simp only [indegVec, outdegVec, inn, out]
      calc ∑ i : V, ((Finset.univ.filter fun j => D.adj j i).card : ℝ)
          = ∑ i : V, ∑ j : V, if D.adj j i then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ => by simp 
        _ = ∑ j : V, ∑ i : V, if D.adj j i then (1 : ℝ) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => by simp 
    dsimp only [c]; rw [Finset.sum_sub_distrib, hsum_io]
    simp_rw [hout, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Key identity: `D_mat 1 = T 1 + (m d - 1) c`
  have hD1 : D.Dmat q *ᵥ (fun _ => (1 : ℝ)) = fun i => T + (m * d - 1) * c i := by
    ext i
    have hF1 : (D.F *ᵥ fun _ => (1 : ℝ)) i = g - c i := by
      rw [D.F_eq_J_sub]
      simp only [Matrix.mulVec, dotProduct,
        mul_one]
      have h1 : ∑ j : V, D.A i j = d := by rw [D.sum_A_row i, hout i]
      have h2 : ∑ j : V, D.Aᵀ i j = D.indegVec i := by
        simp only [Matrix.transpose_apply]; exact D.sum_A_col i
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, h1, h2]
      dsimp only [g, c, n]; ring
    have hAA1 : ((D.Aᵀ * D.A) *ᵥ fun _ => (1 : ℝ)) i = d * D.indegVec i := by
      rw [← Matrix.mulVec_mulVec]
      have h1 : D.A *ᵥ (fun _ => (1 : ℝ)) = fun _ => d := funext fun j => by rw [D.A_mulVec_one, hout j]
      rw [h1, show (fun _ : V => d) = d • fun _ : V => (1 : ℝ) by ext; simp,
        Matrix.mulVec_smul, D.AT_mulVec_one_eq]; simp only [Pi.smul_apply, smul_eq_mul]
    simp only [Dmat, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hF1, hAA1]; dsimp only [T, m, h, c]; ring
  have hDinv_1 : Dinv *ᵥ (fun _ => (1 : ℝ)) = fun i => (1 - (m * d - 1) * (Dinv *ᵥ c) i) / T := by
    have hT_ne : T ≠ 0 := by
      intro h0
      have h0_quad : dotProduct (fun _ : V => (1 : ℝ)) (D.Dmat q *ᵥ fun _ => (1 : ℝ)) = 0 := by
        rw [hD1]; simp only [dotProduct, one_mul, h0, zero_add, ← Finset.mul_sum, hsum_c, mul_zero]
      have hpos : 0 < dotProduct (fun _ : V => (1 : ℝ)) (D.Dmat q *ᵥ fun _ => (1 : ℝ)) := by
        have := hDinv_pd (D.Dmat q *ᵥ fun _ => (1 : ℝ)) (fun hc => by
          have := congrArg (Dinv *ᵥ ·) hc
          rw [Matrix.mulVec_mulVec, hDinv_L, Matrix.one_mulVec, Matrix.mulVec_zero] at this
          obtain ⟨i⟩ := ‹Nonempty V›; have := congrFun this i; norm_num at this)
        rwa [Matrix.mulVec_mulVec, hDinv_L, Matrix.one_mulVec, dotProduct_comm] at this
      linarith
    have h2 := congrArg (Dinv *ᵥ ·) hD1
    rw [Matrix.mulVec_mulVec, hDinv_L, Matrix.one_mulVec,
      show (fun i => T + (m * d - 1) * c i) = T • (fun _ => (1 : ℝ)) + (m * d - 1) • c by ext i; simp,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h2
    ext i
    have hi := congrFun h2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact eq_div_of_mul_eq hT_ne (by linarith)
  have hT_pos : 0 < T := by
    have h0_quad : dotProduct (fun _ : V => (1 : ℝ)) (D.Dmat q *ᵥ fun _ => (1 : ℝ)) = T * n := by
      rw [hD1]; simp only [dotProduct, one_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum_c, mul_zero, add_zero]; ring
    have hpos := hDinv_pd (D.Dmat q *ᵥ fun _ => (1 : ℝ)) (fun hc => by
      have := congrArg (Dinv *ᵥ ·) hc
      rw [Matrix.mulVec_mulVec, hDinv_L, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      obtain ⟨i⟩ := ‹Nonempty V›; have := congrFun this i; norm_num at this)
    rw [Matrix.mulVec_mulVec, hDinv_L, Matrix.one_mulVec, dotProduct_comm, h0_quad] at hpos
    have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α := V)
    nlinarith
  -- Part 1: `T a = h d 1 + h (g + d) Dinv c`
  have h1 : ∀ i, T * a i = h * d + h * (g + d) * (Dinv *ᵥ c) i := by
    intro i
    have hv_eq : D.indegVec = d • (fun _ => (1 : ℝ)) + c := by ext j; dsimp only [c]; simp
    have hTv : T * (Dinv *ᵥ D.indegVec) i = d + (g + d) * (Dinv *ᵥ c) i := by
      rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hDinv_1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hTd : T - (m * d - 1) * d = g + d := by dsimp only [T]; ring
      field_simp [hT_pos.ne']; linarith [hTd]
    dsimp only [a]; simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hTv]
  -- Part 2: `T r_0 = g 1 - m (g + d) A Dinv c`
  have h2 : ∀ i, T * r0 i = g - m * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i := by
    intro i
    have hr0_eq : r0 i = 1 - (q : ℝ) * D.outSum a i := by
      simp only [r0, R, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.AT_mulVec_one_eq, D.A_mulVec]
      dsimp only [a, outSum, m]; rw [Finset.mul_sum, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hTAa : T * D.outSum a i = h * d ^ 2 + h * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i := by
      calc T * D.outSum a i = ∑ j ∈ D.out i, T * a j := Finset.mul_sum _ _ _
        _ = ∑ j ∈ D.out i, (h * d + h * (g + d) * (Dinv *ᵥ c) j) :=
            Finset.sum_congr rfl fun j _ => h1 j
        _ = ((D.out i).card : ℝ) * (h * d) + h * (g + d) * D.outSum (Dinv *ᵥ c) i := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; rfl
        _ = h * d ^ 2 + h * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i := by
            rw [show ((D.out i).card : ℝ) = d from hout i, D.A_mulVec]; ring
    rw [hr0_eq]
    have hstep : T * (1 - (q : ℝ) * D.outSum a i) = T - (q : ℝ) * (T * D.outSum a i) := by ring
    rw [hstep, hTAa]; dsimp only [T, g, m]; ring
  -- Part 3: `T^2 S = Δ T - m (g + d)^2 E`
  have h3 : T ^ 2 * S = Δ * T - m * (g + d) ^ 2 * E := by
    have h1Dc : T * dotProduct (fun _ => (1 : ℝ)) (Dinv *ᵥ c) = -(m * d - 1) * E := by
      have hsum : dotProduct (fun _ => (1 : ℝ)) (Dinv *ᵥ c) = dotProduct c (Dinv *ᵥ fun _ => (1 : ℝ)) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hDinv_sym, dotProduct_comm]
      rw [hsum, hDinv_1]
      have : T * dotProduct c (fun i => (1 - (m * d - 1) * (Dinv *ᵥ c) i) / T) =
          (∑ i : V, c i) - (m * d - 1) * E := by
        dsimp only [dotProduct, E]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hT_pos.ne']
      rw [this, hsum_c, zero_sub]; ring
    have hSr0 : dotProduct (fun _ => (1 : ℝ)) r0 = 1 + S := by
      simp only [r0, R, S, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h1' : dotProduct (fun _ : V => (1 : ℝ)) (fun _ : V => (1 : ℝ)) = n := by simp [dotProduct, n]
      have h2' : dotProduct (fun _ => (1 : ℝ)) ((D.A * Dinv * D.Aᵀ) *ᵥ fun _ => (1 : ℝ)) =
          dotProduct D.indegVec (Dinv *ᵥ D.indegVec) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.AT_mulVec_one_eq,
          Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, D.AT_mulVec_one_eq]
      rw [h1', h2']; ring
    have hΔ_eq : n * g - T = Δ := by dsimp only [Δ, T, g, m, h]; ring
    -- Exact identity: `T^2 (1 + S) = n g T - m (g + d) (d T 1ᵀ Dinv c + T E)`
    have h_exact : T ^ 2 * (1 + S) = n * g * T - m * (g + d) * (T * E + d * (T * dotProduct (fun _ => (1 : ℝ)) (Dinv *ᵥ c))) := by
      have hAT1 : ∑ i : V, D.outSum (Dinv *ᵥ c) i = d * dotProduct (fun _ => (1 : ℝ)) (Dinv *ᵥ c) + E := by
        have hswap : ∑ i : V, D.outSum (Dinv *ᵥ c) i = ∑ j : V, D.indegVec j * (Dinv *ᵥ c) j := by
          simp only [outSum, out, indegVec, inn, Finset.sum_filter]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hswap]; dsimp only [dotProduct, E, c]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hsum_r0' : T * dotProduct (fun _ => (1 : ℝ)) r0 =
          n * g - m * (g + d) * (d * dotProduct (fun _ => (1 : ℝ)) (Dinv *ᵥ c) + E) := by
        calc T * dotProduct (fun _ => (1 : ℝ)) r0 = ∑ i : V, T * r0 i := by
              simp only [dotProduct, one_mul, Finset.mul_sum]
          _ = ∑ i : V, (g - m * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i) :=
              Finset.sum_congr rfl fun i _ => h2 i
          _ = n * g - m * (g + d) * ∑ i : V, D.outSum (Dinv *ᵥ c) i := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum]
              congr 2; exact Finset.sum_congr rfl fun i _ => D.A_mulVec _ i
          _ = _ := by rw [hAT1]
      rw [← hSr0]
      have := congrArg (T * ·) hsum_r0'; linarith
    rw [h1Dc] at h_exact
    have hTd : T - d * (m * d - 1) = g + d := by dsimp only [T]; ring
    nlinarith [h_exact, hΔ_eq, hTd]
  -- Part 4: Exclusion `(4)`
  have h4 : (q : ℝ) * d + 1 ≤ n →
      (S < 0 ∨ ∃ i : V, r0 i < 0 ∧ 0 < R i i) →
      min (Δ * T) (g ^ 2) < m * (g + d) ^ 2 * E := by
    intro hn_ge hcond
    rcases hcond with hS_neg | ⟨i, hri, hRii⟩
    · have : T ^ 2 * S < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hT_pos) hS_neg
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith [h3])
    · have hri' : g < m * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i := by
        have := mul_neg_of_pos_of_neg hT_pos hri; linarith [h2 i]
      have hAi : (D.A * Dinv * D.Aᵀ) i i < 1 / m := by
        have hdiag : R i i = 1 - m * (D.A * Dinv * D.Aᵀ) i i := by
          simp [R, Matrix.sub_apply, Matrix.smul_apply]
        rw [lt_div_iff₀ hm_pos]; linarith
      -- Cauchy–Schwarz in the `Dinv` inner product: `(A_i Dinv c)^2 ≤ (A_i Dinv A_iᵀ) * (cᵀ Dinv c)`!
      let ai : V → ℝ := fun j => D.A i j
      have hcs : ((D.A *ᵥ (Dinv *ᵥ c)) i) ^ 2 ≤ (D.A * Dinv * D.Aᵀ) i i * E := by
        have h1' : (D.A *ᵥ (Dinv *ᵥ c)) i = dotProduct ai (Dinv *ᵥ c) := rfl
        have h2' : (D.A * Dinv * D.Aᵀ) i i = dotProduct ai (Dinv *ᵥ ai) := by
          simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, ai, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [h1', h2']
        by_contra hc; push Not at hc
        set β : ℝ := dotProduct ai (Dinv *ᵥ c)
        set α : ℝ := dotProduct ai (Dinv *ᵥ ai)
        have hα_pos : 0 < α := by
          by_contra h0; push Not at h0
          have hai0 : ai = 0 := by
            by_contra hne; linarith [hDinv_pd ai hne]
          simp [α, β, hai0] at hc
        have hquad : 0 ≤ dotProduct (α • c - β • ai) (Dinv *ᵥ (α • c - β • ai)) := by
          by_cases h0 : α • c - β • ai = 0
          · rw [h0, Matrix.mulVec_zero, zero_dotProduct]
          · exact (hDinv_pd _ h0).le
        have hexp : dotProduct (α • c - β • ai) (Dinv *ᵥ (α • c - β • ai)) = α * (α * E - β ^ 2) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
            sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hsym : dotProduct c (Dinv *ᵥ ai) = β := by
            rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hDinv_sym, dotProduct_comm]
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [hsym, show dotProduct c (Dinv *ᵥ c) = E from rfl,
            show dotProduct ai (Dinv *ᵥ ai) = α from rfl,
            show dotProduct ai (Dinv *ᵥ c) = β from rfl]
          ring
        rw [hexp] at hquad
        nlinarith [hα_pos, hc]
      have hg_nn : 0 ≤ g := by
        have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        dsimp only [g]; nlinarith
      have hsq : g ^ 2 < (m * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i) ^ 2 :=
        pow_lt_pow_left₀ hri' hg_nn (by norm_num : 2 ≠ 0)
      have hbound : (m * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i) ^ 2 < m * (g + d) ^ 2 * E := by
        have hgd_pos : 0 < g + d := by linarith
        have hE_nn : 0 ≤ E := by
          by_cases hc0 : c = 0
          · simp [E, hc0]
          · exact (hDinv_pd c hc0).le
        have hm1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (m * (g + d)) ^ 2)
        have hAi' : m * (D.A * Dinv * D.Aᵀ) i i < 1 := by
          have := (lt_div_iff₀ hm_pos).mp hAi; linarith
        have hE_pos : 0 < E := by
          by_contra h0; push Not at h0
          have hc0 : c = 0 := by
            by_contra hne; linarith [hDinv_pd c hne]
          simp [hc0, Matrix.mulVec_zero] at hri'; linarith
        calc (m * (g + d) * (D.A *ᵥ (Dinv *ᵥ c)) i) ^ 2
            = (m * (g + d)) ^ 2 * ((D.A *ᵥ (Dinv *ᵥ c)) i) ^ 2 := by ring
          _ ≤ (m * (g + d)) ^ 2 * ((D.A * Dinv * D.Aᵀ) i i * E) := hm1
          _ = (m * (D.A * Dinv * D.Aᵀ) i i) * (m * (g + d) ^ 2 * E) := by ring
          _ < 1 * (m * (g + d) ^ 2 * E) := mul_lt_mul_of_pos_right hAi' (by positivity)
          _ = _ := one_mul _
      exact lt_of_le_of_lt (min_le_right _ _) (lt_trans hsq hbound)
  -- Part 5: Degree-only identities `(5)` & lower bounds `(6)`
  have h5 : (q : ℝ) * d + 1 ≤ n →
      ∀ sf : D.StationaryFailure q, (∀ i, sf.x i ≤ 1 / (q : ℝ)) →
      let X : ℝ := ∑ i : V, sf.x i
      let Y : ℝ := ∑ i : V, sf.y i
      let U : ℝ := ∑ i : V, sf.s i
      let X0 : ℝ := (n + m * d - 1) / ((q : ℝ) * (g + d))
      let κ : ℝ := Δ / (n + m * d - 1)
      dotProduct c sf.x = g * X - h * d * Y ∧
      (q : ℝ) * (g + d) * X = n + (m * d - 1) * Y + U ∧
      (q : ℝ) * (g + d) * dotProduct c sf.x = Δ + T * sf.δ + g * U ∧
      (∃ i : V, κ < c i) ∧
      κ ^ 2 * X0 / (1 / (q : ℝ) - X0 / n) < ∑ i : V, (c i) ^ 2 := by
    intro hn_ge sf hcap X Y U X0 κ
    have hg_nn : 0 ≤ g := by dsimp only [g]; nlinarith
    have hgd_pos : 0 < g + d := by linarith
    have hden_pos : 0 < n + m * d - 1 := by dsimp only [m, h]; nlinarith
    have hsum_F : ∑ i : V, D.gapSum sf.x i = g * X - dotProduct c sf.x := by
      calc ∑ i : V, D.gapSum sf.x i = dotProduct (fun _ => (1 : ℝ)) (D.F *ᵥ sf.x) := by
            simp [dotProduct, D.F_mulVec]
        _ = dotProduct (D.F *ᵥ fun _ => (1 : ℝ)) sf.x := by
            rw [D.F_dot_symm, dotProduct_comm]
        _ = ∑ i : V, (g - c i) * sf.x i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hF1 : (D.F *ᵥ fun _ => (1 : ℝ)) i = g - c i := by
              rw [D.F_eq_J_sub]
              simp only [Matrix.mulVec, dotProduct,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Finset.sum_sub_distrib,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              rw [D.sum_A_row i, hout i, show ∑ j : V, D.Aᵀ i j = D.indegVec i from by
                simp only [Matrix.transpose_apply]; exact D.sum_A_col i]
              dsimp only [g, c, n]; ring
            rw [hF1]
        _ = g * X - dotProduct c sf.x := by
            simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    have hsum_stat : ∑ i : V, D.gapSum sf.x i = h * d * Y := by
      calc ∑ i : V, D.gapSum sf.x i = h * ∑ i : V, D.inSum sf.y i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => sf.hstat i
        _ = h * ∑ j : V, D.outdegVec j * sf.y j := by
            congr 1; simp only [inSum, inn, outdegVec, out, Finset.sum_filter]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = h * d * Y := by simp_rw [hout, ← Finset.mul_sum]; ring
    have heq1 : dotProduct c sf.x = g * X - h * d * Y := by linarith [hsum_F, hsum_stat]
    have hsum_res : Y - U = n - (q : ℝ) * (d * X + dotProduct c sf.x) := by
      have h1' : ∑ i : V, (sf.y i - sf.s i) = ∑ i : V, (1 - (q : ℝ) * D.outSum sf.x i) :=
        Finset.sum_congr rfl fun i _ => StationaryFailure.hy_sub_hs D sf i
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum] at h1'
      have hAx : ∑ i : V, D.outSum sf.x i = d * X + dotProduct c sf.x := by
        simp only [outSum, out, Finset.sum_filter]
        rw [Finset.sum_comm]
        calc ∑ j : V, ∑ i : V, (if D.adj i j then sf.x j else 0)
            = ∑ j : V, D.indegVec j * sf.x j := Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_filter]; simp [Finset.sum_const, nsmul_eq_mul, indegVec, inn]
          _ = d * X + dotProduct c sf.x := by
              dsimp only [dotProduct, c, X]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
      rw [hAx] at h1'; linarith
    have heq2 : (q : ℝ) * (g + d) * X = n + (m * d - 1) * Y + U := by
      have hm_eq : m = (q : ℝ) * h := rfl
      nlinarith [heq1, hsum_res, hm_eq]
    have heq3 : (q : ℝ) * (g + d) * dotProduct c sf.x = Δ + T * sf.δ + g * U := by
      have hδ : sf.δ = 1 - Y := rfl
      have hΔ_id : g * (n + m * d - 1) - (q : ℝ) * (g + d) * h * d = Δ := by
        dsimp only [Δ, g, m, h]; ring
      have hT_id : g * (m * d - 1) - (q : ℝ) * (g + d) * h * d = -T := by
        dsimp only [T, g, m, h]; ring
      have hlin := congrArg (g * ·) heq2
      rw [hδ]; linear_combination ((q : ℝ) * (g + d)) * heq1 + hlin - hΔ_id + (1 - Y) * hT_id
    have hU_nn : 0 ≤ U := Finset.sum_nonneg fun i _ => StationaryFailure.hs_nn D sf i
    have hX_pos : 0 < X := Finset.sum_pos (fun i _ => sf.hx_pos i) Finset.univ_nonempty
    have hΔ_nn : 0 ≤ Δ := by
      have h1 : 0 ≤ n - 1 - (q : ℝ) * d := by linarith
      have h2 : 0 ≤ n - 1 + h * d := by dsimp only [h]; nlinarith
      exact mul_nonneg h1 h2
    have hκ_nn : 0 ≤ κ := div_nonneg hΔ_nn hden_pos.le
    -- `cᵀ x / X > κ`
    have hratio : κ * X < dotProduct c sf.x := by
      have hY_lt : Y < 1 := sf.hval_lt
      have h1' : Δ * (n + (m * d - 1) * Y + U) < (n + m * d - 1) * (Δ + T * (1 - Y) + g * U) := by
        have hcoeff_Y : Δ * (m * d - 1) + (n + m * d - 1) * T = (n + m * d - 1) * T + Δ * (m * d - 1) := by ring
        have hcoeff_U : Δ ≤ g * (n + m * d - 1) := by
          have hΔ_id : g * (n + m * d - 1) - (q : ℝ) * (g + d) * h * d = Δ := by
            dsimp only [Δ, g, m, h]; ring
          linarith [hΔ_id, show 0 ≤ (q : ℝ) * (g + d) * h * d by positivity]
        have hpos_Y : 0 < (1 - Y) * (T * (n + m * d - 1) + Δ * (m * d - 1)) := by
          have hTΔ : 0 < T * (n + m * d - 1) + Δ * (m * d - 1) := by
            have : T * (n + m * d - 1) + Δ * (m * d - 1) = (q : ℝ) * (g + d) * h * d * n := by
              dsimp only [T, Δ, g, m, h]; ring
            rw [this]; positivity
          exact mul_pos (by linarith) hTΔ
        have hnn_U : 0 ≤ U * (g * (n + m * d - 1) - Δ) := mul_nonneg hU_nn (by linarith)
        linarith
      have hmul_eq : (q : ℝ) * (g + d) * (Δ * X) < (q : ℝ) * (g + d) * ((n + m * d - 1) * dotProduct c sf.x) := by
        calc (q : ℝ) * (g + d) * (Δ * X) = Δ * ((q : ℝ) * (g + d) * X) := by ring
          _ = Δ * (n + (m * d - 1) * Y + U) := by rw [heq2]
          _ < (n + m * d - 1) * (Δ + T * (1 - Y) + g * U) := h1'
          _ = (n + m * d - 1) * ((q : ℝ) * (g + d) * dotProduct c sf.x) := by
              rw [show (1 - Y) = sf.δ from rfl, ← heq3]
          _ = (q : ℝ) * (g + d) * ((n + m * d - 1) * dotProduct c sf.x) := by ring
      have hlt' : Δ * X < (n + m * d - 1) * dotProduct c sf.x :=
        lt_of_mul_lt_mul_left hmul_eq (mul_pos hq_pos hgd_pos).le
      dsimp only [κ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      linarith
    have hmax : ∃ i : V, κ < c i := by
      by_contra hc; push Not at hc
      have : dotProduct c sf.x ≤ κ * X := by
        dsimp only [dotProduct, X]; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sf.hx_pos i).le
      linarith
    -- Variance bound `(6)`: `‖c‖^2 > κ^2 X_0 / (1/q - X_0 / n)`
    have hvar : κ ^ 2 * X0 / (1 / (q : ℝ) - X0 / n) < ∑ i : V, (c i) ^ 2 := by
      have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α := V)
      have hX0_lt : X0 < n / (q : ℝ) := by
        dsimp only [X0]; rw [div_lt_div_iff₀ (mul_pos hq_pos hgd_pos) hq_pos]
        have hd_ge1 : (1 : ℝ) ≤ d := by
          obtain ⟨i0⟩ := ‹Nonempty V›
          have hcard : ((D.out i0).card : ℝ) = d := hout i0
          have hcpos : 1 ≤ (D.out i0).card := Nat.succ_le_of_lt (by
            by_contra h0; push Not at h0
            have : (D.out i0).card = 0 := Nat.eq_zero_of_le_zero h0
            rw [this] at hcard; norm_num at hcard; linarith)
          rw [← hcard]; exact_mod_cast hcpos
        have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hpos : 0 < (n - 1) ^ 2 - d * n - m * d := by
          have hfac : (n - 1) ^ 2 - d * n - m * d =
              ((n - 1) - (q : ℝ) * d) * ((n - 1) + ((q : ℝ) - 1) * d) +
                d * ((q : ℝ) - 1) * ((q : ℝ) * d - ((q : ℝ) - 1)) := by
            dsimp only [m, h]; ring
          rw [hfac]
          have h1 : 0 ≤ (n - 1) - (q : ℝ) * d := by linarith
          have h2 : 0 ≤ (n - 1) + ((q : ℝ) - 1) * d :=
            add_nonneg (by linarith [mul_pos hq_pos hd]) (mul_nonneg (by linarith) hd.le)
          have h3 : 0 < d * ((q : ℝ) - 1) * ((q : ℝ) * d - ((q : ℝ) - 1)) := by
            have hqd : (q : ℝ) ≤ (q : ℝ) * d := by
              simpa using mul_le_mul_of_nonneg_left hd_ge1 hq_pos.le
            have : 0 < (q : ℝ) * d - ((q : ℝ) - 1) := by linarith
            exact mul_pos (mul_pos hd (by linarith)) this
          linarith [mul_nonneg h1 h2]
        have hdiff : (q : ℝ) * (g + d) * n - (q : ℝ) * (n + m * d - 1) =
            (q : ℝ) * ((n - 1) ^ 2 - d * n - m * d) := by dsimp only [g, m, h]; ring
        linarith [mul_pos hq_pos hpos, hdiff]
      have hden0_pos : 0 < 1 / (q : ℝ) - X0 / n := by
        have hmul : (q : ℝ) * X0 < n := by linarith [(lt_div_iff₀ hq_pos).mp hX0_lt]
        have : X0 / n < 1 / (q : ℝ) := by rw [div_lt_div_iff₀ hn_pos hq_pos]; linarith
        linarith
      have hX_le_X0 : ∀ (X' : ℝ), X' ≤ n / (q : ℝ) → 0 < X' →
          (∑ i : V, (sf.x i) ^ 2) - X ^ 2 / n ≤ X / (q : ℝ) - X ^ 2 / n := by
        intro _ _ _
        have : ∑ i : V, (sf.x i) ^ 2 ≤ (1 / (q : ℝ)) * X := by
          dsimp only [X]; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => by
            calc (sf.x i) ^ 2 = sf.x i * sf.x i := sq _
              _ ≤ (1 / (q : ℝ)) * sf.x i := mul_le_mul_of_nonneg_right (hcap i) (sf.hx_pos i).le
        rw [show (1 / (q : ℝ)) * X = X / (q : ℝ) by ring] at this
        linarith
      have hcs : (dotProduct c sf.x) ^ 2 ≤ (∑ i : V, (c i) ^ 2) * (X / (q : ℝ) - X ^ 2 / n) := by
        have hcent : dotProduct c sf.x = ∑ i : V, c i * (sf.x i - X / n) := by
          calc dotProduct c sf.x = (∑ i : V, c i * sf.x i) - (X / n) * (∑ i : V, c i) := by
                rw [hsum_c, mul_zero, sub_zero]; rfl
            _ = _ := by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hcent]
        have hcs0 : (∑ i : V, c i * (sf.x i - X / n)) ^ 2 ≤
            (∑ i : V, (c i) ^ 2) * ∑ i : V, (sf.x i - X / n) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := c) (g := fun i => sf.x i - X / n)
        have hvar_x : ∑ i : V, (sf.x i - X / n) ^ 2 = (∑ i : V, (sf.x i) ^ 2) - X ^ 2 / n := by
          calc _ = ∑ i : V, ((sf.x i) ^ 2 - 2 * (X / n) * sf.x i + (X / n) ^ 2) :=
                Finset.sum_congr rfl fun i _ => by ring
            _ = (∑ i : V, (sf.x i) ^ 2) - 2 * (X / n) * X + n * (X / n) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = _ := by field_simp [hn_pos.ne']; ring
        rw [hvar_x] at hcs0
        exact le_trans hcs0 (mul_le_mul_of_nonneg_left (hX_le_X0 X (by
          have : X ≤ ∑ _i : V, (1 / (q : ℝ)) := Finset.sum_le_sum fun i _ => hcap i
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
          dsimp only [n]; simpa [div_eq_mul_inv] using this) hX_pos)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      -- Reduce `U` to `0` (`U ≥ 0` decreases `cᵀ x`? No, check `X` and `cᵀ x`!)
      -- Define `X_U := (n + (m d - 1) Y) / (q (g + d))`, so `X = X_U + U / (q (g + d))`
      set XU : ℝ := (n + (m * d - 1) * Y) / ((q : ℝ) * (g + d))
      have h1 : X ≤ n / (q : ℝ) := by
        have hsum_le : X ≤ ∑ _i : V, (1 / (q : ℝ)) := Finset.sum_le_sum fun i _ => hcap i
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
        dsimp only [n] at *; simpa [div_eq_mul_inv] using hsum_le
      have hmd_ge1 : (1 : ℝ) ≤ m * d := by
        have hd_ge1 : (1 : ℝ) ≤ d := by
          obtain ⟨i0⟩ := ‹Nonempty V›
          have hcard : ((D.out i0).card : ℝ) = d := hout i0
          have hcpos : 1 ≤ (D.out i0).card := Nat.succ_le_of_lt (by
            by_contra h0; push Not at h0
            have : (D.out i0).card = 0 := Nat.eq_zero_of_le_zero h0
            rw [this] at hcard; norm_num at hcard; linarith)
          rw [← hcard]; exact_mod_cast hcpos
        have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hh_ge1 : (1 : ℝ) ≤ (q : ℝ) - 2 := by linarith
        have hm_ge3 : (3 : ℝ) ≤ m := by
          have hm1 : (3 : ℝ) * 1 ≤ (q : ℝ) * ((q : ℝ) - 2) :=
            mul_le_mul hq_ge3 hh_ge1 zero_le_one (le_trans (by norm_num) hq_ge3)
          dsimp only [m]; linarith [hm1]
        have hmd3 : (3 : ℝ) * 1 ≤ m * d :=
          mul_le_mul hm_ge3 hd_ge1 zero_le_one (le_trans (by norm_num) hm_ge3)
        linarith [hmd3]
      have hmd1_nn : 0 ≤ m * d - 1 := sub_nonneg.mpr (le_trans (by norm_num) hmd_ge1)
      have hXU_pos : 0 < XU := by
        have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun i _ => StationaryFailure.hy_nn D sf i
        have hnum : 0 < n + (m * d - 1) * Y :=
          add_pos_of_pos_of_nonneg hn_pos (mul_nonneg hmd1_nn hY_nn)
        exact div_pos hnum (mul_pos hq_pos hgd_pos)
      have hXU_le_X : XU ≤ X := by
        dsimp only [XU]; rw [div_le_iff₀ (mul_pos hq_pos hgd_pos)]
        rw [mul_comm X, heq2]
        exact le_add_of_nonneg_right hU_nn
      have hXU_le_X0 : XU ≤ X0 := by
        dsimp only [XU, X0]
        have hnum : n + (m * d - 1) * Y ≤ n + m * d - 1 := by
          have h1 := mul_le_mul_of_nonneg_left sf.hval_lt.le hmd1_nn
          rw [mul_one] at h1
          have h2 : (m * d - 1) * Y + n ≤ m * d - 1 + n := add_le_add_left h1 n
          calc n + (m * d - 1) * Y = (m * d - 1) * Y + n := add_comm _ _
            _ ≤ m * d - 1 + n := h2
            _ = n + m * d - 1 := by ring
        have hpos_den : 0 < (q : ℝ) * (g + d) := mul_pos hq_pos hgd_pos
        have h1 := mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hpos_den.le)
        simpa [div_eq_mul_inv] using h1
      have hX_le_nq : X ≤ n / (q : ℝ) := by
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcap i
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
        simpa [div_eq_mul_inv] using this
      have hcx_XU : g * XU - h * d * Y ≤ dotProduct c sf.x := by
        have hgXU : g * XU ≤ g * X := mul_le_mul_of_nonneg_left hXU_le_X hg_nn
        rw [heq1]
        exact sub_le_sub_right hgXU (h * d * Y)
      have hT_pos : 0 < T := by
        have hm_pos : 0 < m := mul_pos hq_pos hh_pos
        exact add_pos_of_nonneg_of_pos hg_nn (mul_pos hm_pos (sq_pos_of_pos hd))
      have hcx_XU_nn : 0 ≤ g * XU - h * d * Y := by
        have hfac : (q : ℝ) * (g + d) * (g * XU - h * d * Y) = Δ + T * (1 - Y) := by
          dsimp only [XU]; field_simp [(mul_pos hq_pos hgd_pos).ne']
          dsimp only [Δ, T, g, m, h]; ring
        have hpos_rhs : 0 < Δ + T * (1 - Y) :=
          add_pos_of_nonneg_of_pos hΔ_nn (mul_pos hT_pos (sub_pos.mpr sf.hval_lt))
        exact nonneg_of_mul_nonneg_right (by rw [hfac]; exact hpos_rhs.le) (mul_pos hq_pos hgd_pos)
      -- Monotonicity in `U`: for fixed `Y`, `(g - hd Y / X)^2 * X / (1/q - X/n)` increases with `X`!
      have hdenX_pos : 0 < X / (q : ℝ) - X ^ 2 / n := by
        have : X / n ≤ 1 / (q : ℝ) := by rw [div_le_div_iff₀ hn_pos hq_pos]; linarith [(le_div_iff₀ hq_pos).mp hX_le_nq]
        by_contra hc; push Not at hc
        have h0 : X = n / (q : ℝ) := by
          have hfac : X / (q : ℝ) - X ^ 2 / n = X * (1 / (q : ℝ) - X / n) := by ring
          rw [hfac] at hc
          have hle0 : 1 / (q : ℝ) - X / n ≤ 0 := nonpos_of_mul_nonpos_right hc hX_pos
          have : n / (q : ℝ) ≤ X := by
            have h1 : 1 / (q : ℝ) * n ≤ X := (le_div_iff₀ hn_pos).mp (show 1 / (q : ℝ) ≤ X / n by linarith)
            have h2 : n / (q : ℝ) = 1 / (q : ℝ) * n := by ring
            exact h2.trans_le h1
          linarith
        -- If `X = n / q`, then by cap `x` is constant `1/q`, contradicting `cᵀ x > κ X ≥ 0` since `∑ c = 0`!
        have hconst : ∀ i : V, sf.x i = 1 / (q : ℝ) := fun i => by
          by_contra hne
          have hlt : sf.x i < 1 / (q : ℝ) := lt_of_le_of_ne (hcap i) hne
          have hsum_lt : ∑ j : V, sf.x j < ∑ _j : V, (1 / (q : ℝ)) :=
            Finset.sum_lt_sum (fun j _ => hcap j) ⟨i, Finset.mem_univ i, hlt⟩
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
          have : n / (q : ℝ) = n * (1 / (q : ℝ)) := by ring
          linarith
        have h0cx : dotProduct c sf.x = 0 := by
          calc dotProduct c sf.x = (1 / (q : ℝ)) * ∑ i : V, c i := by
                dsimp only [dotProduct]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hconst i]; ring
            _ = 0 := by rw [hsum_c, mul_zero]
        linarith [hratio, mul_nonneg hκ_nn hX_pos.le]
      have hXU_n_lt : XU / n < 1 / (q : ℝ) := by
        have hlt := lt_of_le_of_lt hXU_le_X0 hX0_lt
        rw [div_lt_div_iff₀ hn_pos hq_pos]
        linarith [(lt_div_iff₀ hq_pos).mp hlt]
      have hmono_U : (g * XU - h * d * Y) ^ 2 / (XU / (q : ℝ) - XU ^ 2 / n) ≤
          (dotProduct c sf.x) ^ 2 / (X / (q : ℝ) - X ^ 2 / n) := by
        have hdenXU_pos : 0 < XU / (q : ℝ) - XU ^ 2 / n := by
          have hfac : XU / (q : ℝ) - XU ^ 2 / n = XU * (1 / (q : ℝ) - XU / n) := by ring
          rw [hfac]; exact mul_pos hXU_pos (by linarith [hXU_n_lt])
        rw [div_le_div_iff₀ hdenXU_pos hdenX_pos]
        have h1' : (g - h * d * Y / XU) ≤ (g - h * d * Y / X) := by
          have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun i _ => StationaryFailure.hy_nn D sf i
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ h * d * Y) hXU_pos hXU_le_X
          linarith
        have h2' : 0 ≤ g - h * d * Y / XU := by
          have := div_nonneg hcx_XU_nn hXU_pos.le
          have : (g * XU - h * d * Y) / XU = g - h * d * Y / XU := by field_simp [hXU_pos.ne']
          linarith
        have h3' : XU / (1 / (q : ℝ) - XU / n) ≤ X / (1 / (q : ℝ) - X / n) := by
          have hd1 : 0 < 1 / (q : ℝ) - XU / n := by linarith [hXU_n_lt]
          have hd2 : 0 < 1 / (q : ℝ) - X / n := by
            have hfac : X / (q : ℝ) - X ^ 2 / n = X * (1 / (q : ℝ) - X / n) := by ring
            rw [hfac] at hdenX_pos; exact pos_of_mul_pos_right hdenX_pos hX_pos.le
          rw [div_le_div_iff₀ hd1 hd2]
          have hdiff : X * (1 / (q : ℝ) - XU / n) - XU * (1 / (q : ℝ) - X / n) = (X - XU) / (q : ℝ) := by ring
          have hnn : 0 ≤ (X - XU) / (q : ℝ) := div_nonneg (sub_nonneg.mpr hXU_le_X) hq_pos.le
          linarith [hdiff, hnn]
        have heq_XU : (g * XU - h * d * Y) ^ 2 / (XU / (q : ℝ) - XU ^ 2 / n) =
            (g - h * d * Y / XU) ^ 2 * (XU / (1 / (q : ℝ) - XU / n)) := by
          field_simp [hXU_pos.ne', hn_pos.ne']
        have heq_X : (dotProduct c sf.x) ^ 2 / (X / (q : ℝ) - X ^ 2 / n) =
            (g - h * d * Y / X) ^ 2 * (X / (1 / (q : ℝ) - X / n)) := by
          rw [heq1]; field_simp [hX_pos.ne', hn_pos.ne']
        have hcomb := mul_le_mul (pow_le_pow_left₀ h2' h1' 2) h3'
          (div_nonneg hXU_pos.le (by linarith [hXU_n_lt]))
          (sq_nonneg _)
        rw [← heq_XU, ← heq_X] at hcomb
        exact (div_le_div_iff₀ hdenXU_pos hdenX_pos).mp hcomb
      -- Strict monotonicity in `Y < 1`: `g XU - hd Y = (hd n - T XU) / (m d - 1)`!
      have hmd1_pos : 0 < m * d - 1 := by
        have hd_ge1 : (1 : ℝ) ≤ d := by
          obtain ⟨i0⟩ := ‹Nonempty V›
          have hcard : ((D.out i0).card : ℝ) = d := hout i0
          have hcpos : 1 ≤ (D.out i0).card := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
            rw [h0] at hcard; norm_num at hcard; linarith)
          rw [← hcard]; exact_mod_cast hcpos
        have hm_ge3 : (3 : ℝ) ≤ m := by
          have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          have hh_ge1 : (1 : ℝ) ≤ (q : ℝ) - 2 := by linarith
          have hm1 : (3 : ℝ) * 1 ≤ (q : ℝ) * ((q : ℝ) - 2) :=
            mul_le_mul hq_ge3 hh_ge1 zero_le_one (le_trans (by norm_num) hq_ge3)
          dsimp only [m]; linarith [hm1]
        have hmd3 : (3 : ℝ) * 1 ≤ m * d :=
          mul_le_mul hm_ge3 hd_ge1 zero_le_one (le_trans (by norm_num) hm_ge3)
        linarith [hmd3]
      have hnum_XU : g * XU - h * d * Y = (h * d * n - T * XU) / (m * d - 1) := by
        have hrel : (m * d - 1) * (g * XU - h * d * Y) = h * d * n - T * XU := by
          dsimp only [XU]; field_simp [(mul_pos hq_pos hgd_pos).ne']
          dsimp only [T, g, m, h]; ring
        exact (eq_div_iff hmd1_pos.ne').mpr (by linarith)
      have hnum_X0 : κ * X0 = (h * d * n - T * X0) / (m * d - 1) := by
        have hrel : (m * d - 1) * (κ * X0) = h * d * n - T * X0 := by
          dsimp only [κ, X0]
          field_simp [hden_pos.ne', (mul_pos hq_pos hgd_pos).ne']
          dsimp only [Δ, T, g, m, h]; ring
        exact (eq_div_iff hmd1_pos.ne').mpr (by linarith)
      have hXU_lt_X0 : XU < X0 := by
        dsimp only [XU, X0]
        have hlt1 : (m * d - 1) * Y < (m * d - 1) * 1 := mul_lt_mul_of_pos_left sf.hval_lt hmd1_pos
        rw [mul_one] at hlt1
        exact div_lt_div_of_pos_right (by linarith [hlt1]) (mul_pos hq_pos hgd_pos)
      have hX0_pos : 0 < X0 := lt_trans hXU_pos hXU_lt_X0
      have hstrict_Y : κ ^ 2 * X0 / (1 / (q : ℝ) - X0 / n) <
          (g * XU - h * d * Y) ^ 2 / (XU / (q : ℝ) - XU ^ 2 / n) := by
        have hdenXU_pos : 0 < XU / (q : ℝ) - XU ^ 2 / n := by
          have hfac : XU / (q : ℝ) - XU ^ 2 / n = XU * (1 / (q : ℝ) - XU / n) := by ring
          rw [hfac]; exact mul_pos hXU_pos (by linarith [hXU_n_lt])
        by_cases hκ0 : κ = 0
        · rw [hκ0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div]
          have hpos_num : 0 < g * XU - h * d * Y := by
            have hfac : (q : ℝ) * (g + d) * (g * XU - h * d * Y) = Δ + T * (1 - Y) := by
              dsimp only [XU]; field_simp [(mul_pos hq_pos hgd_pos).ne']
              dsimp only [Δ, T, g, m, h]; ring
            have hpos_rhs : 0 < Δ + T * (1 - Y) :=
              add_pos_of_nonneg_of_pos hΔ_nn (mul_pos hT_pos (sub_pos.mpr sf.hval_lt))
            exact pos_of_mul_pos_right (by rw [hfac]; exact hpos_rhs) (mul_pos hq_pos hgd_pos).le
          exact div_pos (sq_pos_of_pos hpos_num) hdenXU_pos
        · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_nn (Ne.symm hκ0)
          have hΔ_pos : 0 < Δ := by
            by_contra hc; push Not at hc
            have hΔ0 : Δ = 0 := le_antisymm hc hΔ_nn
            exact hκ0 (by dsimp only [κ]; rw [hΔ0, zero_div])
          have hn_gt : (q : ℝ) * d + 1 < n := by
            by_contra hc; push Not at hc
            have h1 : n - 1 - (q : ℝ) * d = 0 := by linarith [hn_ge]
            have hΔ0 : Δ = 0 := by dsimp only [Δ]; rw [h1, zero_mul]
            exact hΔ_pos.ne' hΔ0
          obtain ⟨i0⟩ := ‹Nonempty V›
          have hdN_ex : ∃ dN : ℕ, d = (dN : ℝ) ∧ 1 ≤ dN := by
            refine ⟨(D.out i0).card, (hout i0).symm, Nat.one_le_iff_ne_zero.mpr fun h0 => ?_⟩
            have hcard : ((D.out i0).card : ℝ) = d := hout i0
            rw [h0] at hcard; norm_num at hcard; linarith
          obtain ⟨dN, hd_eq, hdN1⟩ := hdN_ex
          have hκX0_div : κ ^ 2 * X0 = (κ * X0 / X0) ^ 2 * X0 := by field_simp [hX0_pos.ne']
          rw [hκX0_div]
          exact strict_Y_div (q : ℝ) (by exact_mod_cast hq) dN hdN1 n X0 XU
            (κ * X0) (g * XU - h * d * Y) (m * d - 1)
            (by rwa [← hd_eq])
            (by dsimp only [X0, g, m, h]; rw [← hd_eq])
            hX0_pos hXU_pos hXU_lt_X0 hden0_pos (by linarith [hXU_n_lt])
            hmd1_pos (mul_pos hκ_pos hX0_pos)
            (by rw [← hd_eq]; exact hnum_X0)
            (by rw [← hd_eq]; exact hnum_XU)
            (fun hd1 => by
              have hq1 : (q : ℝ) + 1 < (Fintype.card V : ℝ) := by
                have := hn_gt; rw [hd_eq, hd1] at this; simpa [n] using this
              have hnat : q + 1 < Fintype.card V := by exact_mod_cast hq1
              have hnat2 : q + 2 ≤ Fintype.card V := by omega
              have hnat_r : ((q + 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnat2
              push_cast at hnat_r; exact hnat_r)
      have hcs_div : (dotProduct c sf.x) ^ 2 / (X / (q : ℝ) - X ^ 2 / n) ≤ ∑ i : V, (c i) ^ 2 :=
        (div_le_iff₀ hdenX_pos).mpr hcs
      linarith [hstrict_Y, hmono_U, hcs_div]
    exact ⟨heq1, heq2, heq3, hmax, hvar⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## §4. Turn 26 `(13)` & Turn 28 `(11)–(14)`: Congruence `M_H`, All-Row `W` PSD, & Arc-Minimal `q H_{ji} ≥ 1` -/

set_option maxHeartbeats 600000 in
/-- **Theorem 4 — Turn 26 `(13)` & Turn 28 `(11)–(14)`: Inverse Congruence `M_H` & All-Row `W` PSD!**
At a pure CH minimum (`H = K⁻¹ ≥ 0`, `U = B⁻¹`, `p = U 1 > 0`, `λ = Uᵀ 1 > 0`, `P = ∑ p < 1`,
`e = 1 - P > 0`) where `L_0 = L - q^2 v vᵀ / (n - 1)` is PSD on every coordinate hyperplane:
1. **Exact congruence `(11)`:** `L_0 = Kᵀ M_H K` where `M_H = I - J/(n-1) - α (H + Hᵀ)`, `α = (q-1)/h`.
2. **All-row PSD `(12)`:** For every `k : V`, `W + v_k gᵀ + g v_kᵀ - C v_k v_kᵀ ≽ 0`
   (where `Z = U - p λᵀ / P`, `v_k = (e / p_k) Z[k, :]ᵀ`, `C = n/(n-1) + 2 α P / e`,
   `λ̄ = λ / P - 1 / n`, `g = (α / e)(p - λ) - (n / (n-1)) λ̄`, `W = Π - (n/(n-1)) λ̄ λ̄ᵀ - α (Z + Zᵀ)`).
3. **Averaged PSD & trace bound `(13)`:** `W ≽ (C e^2 / P) Zᵀ X⁻¹ Z` AND
   `2 α (tr H - pᵀ λ / (e P)) + (n / (n - 1)) ‖λ̄‖^2 + (C e^2 / P) ∑_k ‖Z[k, :]‖^2 / p_k ≤ n - 1`.
4. **Codimension-2 strict bound:** If `L_0` is strictly positive on mixed-sign vectors, then for every
   nonzero `d` with `1ᵀ d = 0` and `(p + λ)ᵀ d = 0`, `dᵀ (H + Hᵀ) d < ‖d‖^2 / α`! -/
theorem M_H_congruence_and_all_row_W_psd {q : ℕ} (hq : 3 ≤ q) [Nonempty V]
    (hn : 2 ≤ Fintype.card V)
    (H U : Matrix V V ℝ)
    (hHK : H * D.K q = 1) (hKH : D.K q * H = 1)
    (_hUB : U * D.B q = 1) (hBU : D.B q * U = 1)
    (_hH_nn : ∀ i j, 0 ≤ H i j)
    (hp_pos : ∀ i, 0 < (U *ᵥ fun _ => (1 : ℝ)) i)
    (hP_lt : ∑ i : V, (U *ᵥ fun _ => (1 : ℝ)) i < 1)
    (hL0_hyp : ∀ z : V → ℝ, (∃ i, z i = 0) →
      0 ≤ dotProduct z (D.Lmat q *ᵥ z) -
        (q : ℝ) ^ 2 * (dotProduct D.indegVec z) ^ 2 / ((Fintype.card V : ℝ) - 1)) :
    let n : ℝ := Fintype.card V
    let h : ℝ := (q : ℝ) - 2
    let α : ℝ := ((q : ℝ) - 1) / h
    let p : V → ℝ := U *ᵥ fun _ => (1 : ℝ)
    let lam : V → ℝ := Uᵀ *ᵥ fun _ => (1 : ℝ)
    let P : ℝ := ∑ i : V, p i
    let e : ℝ := 1 - P
    let L0 : Matrix V V ℝ := D.Lmat q - ((q : ℝ) ^ 2 / (n - 1)) • Matrix.of (fun i j => D.indegVec i * D.indegVec j)
    let MH : Matrix V V ℝ := (1 : Matrix V V ℝ) - (1 / (n - 1)) • Matrix.of (fun _ _ => (1 : ℝ)) - α • (H + Hᵀ)
    let Z : Matrix V V ℝ := U - (1 / P) • Matrix.of (fun i j => p i * lam j)
    let lamBar : V → ℝ := fun i => lam i / P - 1 / n
    let C : ℝ := n / (n - 1) + 2 * α * P / e
    let g : V → ℝ := fun i => (α / e) * (p i - lam i) - (n / (n - 1)) * lamBar i
    let vrow : V → (V → ℝ) := fun k j => (e / p k) * Z k j
    let W : Matrix V V ℝ := (1 : Matrix V V ℝ) - (1 / n) • Matrix.of (fun _ _ => (1 : ℝ)) -
      (n / (n - 1)) • Matrix.of (fun i j => lamBar i * lamBar j) - α • (Z + Zᵀ)
    L0 = (D.K q)ᵀ * MH * D.K q ∧
    (∀ k : V, ∀ d : V → ℝ, ∑ i : V, d i = 0 →
      0 ≤ dotProduct d (W *ᵥ d) + 2 * dotProduct d (vrow k) * dotProduct g d -
        C * (dotProduct d (vrow k)) ^ 2) ∧
    (∀ d : V → ℝ, ∑ i : V, d i = 0 →
      (C * e ^ 2 / P) * (∑ k : V, ((Z *ᵥ d) k) ^ 2 / p k) ≤ dotProduct d (W *ᵥ d)) ∧
    (2 * α * ((∑ i : V, H i i) - dotProduct p lam / (e * P)) +
      (n / (n - 1)) * (∑ i : V, (lamBar i) ^ 2) +
      (C * e ^ 2 / P) * (∑ k : V, (∑ j : V, (Z k j) ^ 2) / p k) ≤ n - 1) ∧
    ((∀ z : V → ℝ, (∃ i, z i < 0) → (∃ j, 0 < z j) → 0 < dotProduct z (L0 *ᵥ z)) →
      ∀ d : V → ℝ, d ≠ 0 → ∑ i : V, d i = 0 → dotProduct (fun i => p i + lam i) d = 0 →
        dotProduct d ((H + Hᵀ) *ᵥ d) < (∑ i : V, (d i) ^ 2) / α) := by
  intro n h α p lam P e L0 MH Z lamBar C g vrow W
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hα_pos : 0 < α := div_pos (by linarith) hh_pos
  have hn_pos : 0 < n := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    linarith
  have hn1_pos : 0 < n - 1 := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    linarith
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ => hp_pos i) Finset.univ_nonempty
  have he_pos : 0 < e := by dsimp only [e]; linarith
  have hsum_lam : ∑ i : V, lam i = P := by
    dsimp only [lam, P, p]
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply]
    exact Finset.sum_comm
  -- Relation between `H` and `U`: `H = U + (1 / e) p λᵀ`, `H 1 = p / e`, `Hᵀ 1 = λ / e`
  let Jmat : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let PLmat : Matrix V V ℝ := Matrix.of fun i j => p i * lam j
  have hH_rel : H = U + (1 / e) • PLmat := by
    have hK_eq : D.K q = D.B q - Jmat := rfl
    have hBpl : D.B q * PLmat = Matrix.of fun _ j => lam j := by
      ext i j; simp only [Matrix.mul_apply, PLmat, Matrix.of_apply]
      calc ∑ k : V, D.B q i k * (p k * lam j) = (D.B q *ᵥ p) i * lam j := by
            simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = lam j := by
            have : D.B q *ᵥ p = fun _ => (1 : ℝ) := by
              dsimp only [p]; rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
            rw [this, one_mul]
    have hJU : Jmat * U = Matrix.of fun _ j => lam j := by
      ext i j; simp [Jmat, Matrix.mul_apply, lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hJpl : Jmat * PLmat = Matrix.of fun _ j => P * lam j := by
      ext i j; simp only [Jmat, PLmat, Matrix.mul_apply, Matrix.of_apply, one_mul, ← Finset.sum_mul]; rfl
    have hmul : D.K q * (U + (1 / e) • PLmat) = 1 := by
      rw [hK_eq, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        hBU, hBpl, hJU, hJpl]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      have h1P : 1 - P ≠ 0 := ne_of_gt (by dsimp only [e] at he_pos; exact he_pos)
      rw [show e = 1 - P from rfl]
      by_cases hij : i = j
      · subst hij; simp ; field_simp [h1P]; ring
      · simp [hij]; field_simp [h1P]; ring
    calc H = H * 1 := (Matrix.mul_one H).symm
      _ = H * (D.K q * (U + (1 / e) • PLmat)) := by rw [hmul]
      _ = (H * D.K q) * (U + (1 / e) • PLmat) := (Matrix.mul_assoc _ _ _).symm
      _ = U + (1 / e) • PLmat := by rw [hHK, Matrix.one_mul]
  have hH_eq_Z : H = Z + (1 / (e * P)) • PLmat := by
    rw [hH_rel]; ext i j
    simp only [Z, PLmat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [he_pos.ne', hP_pos.ne']; dsimp only [e]; ring
  have hH1 : H *ᵥ (fun _ => (1 : ℝ)) = fun i => p i / e := by
    ext i; rw [hH_rel, Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (U *ᵥ fun _ => (1 : ℝ)) i = p i := rfl
    have h2 : (PLmat *ᵥ fun _ => (1 : ℝ)) i = p i * P := by
      simp only [Matrix.mulVec, dotProduct, mul_one, PLmat, Matrix.of_apply]
      rw [← Finset.mul_sum, hsum_lam]
    rw [h1, h2]; have h1P : 1 - P ≠ 0 := ne_of_gt (by dsimp only [e] at he_pos; exact he_pos)
    rw [show e = 1 - P from rfl]; field_simp [h1P]; ring
  have hHT1 : Hᵀ *ᵥ (fun _ => (1 : ℝ)) = fun i => lam i / e := by
    ext i; rw [hH_rel, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (Uᵀ *ᵥ fun _ => (1 : ℝ)) i = lam i := rfl
    have h2 : (PLmatᵀ *ᵥ fun _ => (1 : ℝ)) i = P * lam i := by
      simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply, PLmat, Matrix.of_apply]
      rw [← Finset.sum_mul]
    rw [h1, h2]; have h1P : 1 - P ≠ 0 := ne_of_gt (by dsimp only [e] at he_pos; exact he_pos)
    rw [show e = 1 - P from rfl]; field_simp [h1P]; ring
  have hZ1 : ∀ i, ∑ j : V, Z i j = 0 := fun i => by
    dsimp only [Z, PLmat]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_lam]
    have hUi : ∑ j : V, U i j = p i := by simp [p, Matrix.mulVec, dotProduct]
    rw [hUi]; field_simp [hP_pos.ne']; ring
  have hZT1 : ∀ j, ∑ i : V, Z i j = 0 := fun j => by
    dsimp only [Z, PLmat]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hUj : ∑ i : V, U i j = lam j := by simp [lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hUj]; field_simp [hP_pos.ne']; ring
  -- Part 1: Exact congruence `L_0 = Kᵀ M_H K`!
  have hcongr : L0 = (D.K q)ᵀ * MH * D.K q := by
    have hKT_J : (D.K q)ᵀ * Jmat * D.K q =
        Matrix.of fun i j => ((q : ℝ) * D.indegVec i - (n - 1)) * ((q : ℝ) * D.indegVec j - (n - 1)) := by
      ext i j
      have hKT1 : ∀ u : V, ∑ k : V, D.K q k u = (q : ℝ) * D.indegVec u - (n - 1) := fun u => by
        simp only [K, B, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, Matrix.of_apply]
        rw [D.sum_A_col u]; dsimp only [n]; ring
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Jmat, Matrix.of_apply, mul_one]
      calc ∑ k : V, (∑ l : V, D.K q l i) * D.K q k j
          = (∑ l : V, D.K q l i) * (∑ k : V, D.K q k j) := by rw [← Finset.mul_sum]
        _ = _ := by rw [hKT1 i, hKT1 j]
    have hKT_H : (D.K q)ᵀ * (H + Hᵀ) * D.K q = (D.K q)ᵀ + D.K q := by
      rw [Matrix.mul_add, Matrix.add_mul, show (D.K q)ᵀ * H * D.K q = (D.K q)ᵀ * (H * D.K q) from Matrix.mul_assoc _ _ _,
        hHK, Matrix.mul_one,
        show (D.K q)ᵀ * Hᵀ = (H * D.K q)ᵀ from (Matrix.transpose_mul H (D.K q)).symm,
        hHK, Matrix.transpose_one, Matrix.one_mul]
    have hKT_I : (D.K q)ᵀ * (1 : Matrix V V ℝ) * D.K q = (D.K q)ᵀ * D.K q := by rw [Matrix.mul_one]
    have hRHS : (D.K q)ᵀ * MH * D.K q =
        (D.K q)ᵀ * D.K q - (1 / (n - 1)) • ((D.K q)ᵀ * Jmat * D.K q) -
          α • ((D.K q)ᵀ + D.K q) := by
      dsimp only [MH]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hKT_I, hKT_H]
    rw [hRHS, hKT_J]
    ext i j
    have hF := D.q_mul_F_eq_K q
    have hFij := congrArg (fun M : Matrix V V ℝ => M i j) hF
    have hKTK : ((D.K q)ᵀ * D.K q) i j =
        (q : ℝ) ^ 2 * (D.Aᵀ * D.A) i j + (q : ℝ) * (D.A i j + D.A j i) + (1 : Matrix V V ℝ) i j -
          (q : ℝ) * (D.indegVec i + D.indegVec j) + (n - 2) := by
      have hK_eq : D.K q = (1 : Matrix V V ℝ) + (q : ℝ) • D.A - Jmat := rfl
      simp only [Matrix.mul_apply, Matrix.transpose_apply, K, B, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hsumA : ∀ u, ∑ k : V, D.A k u = D.indegVec u := fun u => by
        have := D.AT_mulVec_one u; simpa [Matrix.mulVec, dotProduct] using this
      calc ∑ k : V, ((if k = i then (1 : ℝ) else 0) + (q : ℝ) * D.A k i - 1) *
              ((if k = j then (1 : ℝ) else 0) + (q : ℝ) * D.A k j - 1)
          = (∑ k : V, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) +
            (q : ℝ) * (∑ k : V, (if k = i then (1 : ℝ) else 0) * D.A k j) +
            (q : ℝ) * (∑ k : V, D.A k i * (if k = j then (1 : ℝ) else 0)) +
            (q : ℝ) ^ 2 * (∑ k : V, D.A k i * D.A k j) -
            (∑ k : V, (if k = i then (1 : ℝ) else 0)) -
            (∑ k : V, (if k = j then (1 : ℝ) else 0)) -
            (q : ℝ) * (∑ k : V, D.A k i) -
            (q : ℝ) * (∑ k : V, D.A k j) +
            (∑ _k : V, (1 : ℝ)) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by
            have h1 : (∑ k : V, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) =
                if i = j then 1 else 0 := by simp [eq_comm]
            have h2 : (∑ k : V, (if k = i then (1 : ℝ) else 0) * D.A k j) = D.A i j := by simp
            have h3 : (∑ k : V, D.A k i * (if k = j then (1 : ℝ) else 0)) = D.A j i := by simp
            have h4 : (∑ k : V, D.A k i * D.A k j) = (D.Aᵀ * D.A) i j := by
              simp [Matrix.mul_apply, Matrix.transpose_apply]
            have h5 : (∑ k : V, if k = i then (1 : ℝ) else 0) = 1 := by simp
            have h6 : (∑ k : V, if k = j then (1 : ℝ) else 0) = 1 := by simp
            have h9 : (∑ _k : V, (1 : ℝ)) = n := by simp [n]
            rw [h1, h2, h3, h4, h5, h6, hsumA i, hsumA j, h9]; ring
    have hK_sym' : ((D.K q)ᵀ + D.K q) i j =
        (q : ℝ) * (D.A i j + D.A j i) + 2 * (1 : Matrix V V ℝ) i j - 2 := by
      simp only [Matrix.add_apply, Matrix.transpose_apply, K, B, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
    have hF_expr : (q : ℝ) * D.F i j =
        (q : ℝ) * (1 - (1 : Matrix V V ℝ) i j - (D.A i j + D.A j i)) := by
      have := congrArg (fun M : Matrix V V ℝ => M i j) D.F_eq_J_sub
      simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply] at this; rw [this]; ring
    simp only [L0, Lmat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hKTK, hK_sym']
    have hdivF : (q : ℝ) / h * D.F i j =
        (q : ℝ) * (1 - (1 : Matrix V V ℝ) i j - (D.A i j + D.A j i)) / h := by
      rw [← mul_div_right_comm, hF_expr]
    have hq2ne : (q : ℝ) - 2 ≠ 0 := hh_pos.ne'
    have hq2ne' : -2 + (q : ℝ) ≠ 0 := by linarith
    rw [hdivF]; simp only [Matrix.of_apply]; dsimp only [α, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> field_simp [hq2ne, hq2ne', hn1_pos.ne'] <;> ring
  -- Helper: `M_H` is PSD on every hyperplane `{d : (H d)_k = 0}`!
  have hMH_hyp : ∀ k : V, ∀ d : V → ℝ, (H *ᵥ d) k = 0 → 0 ≤ dotProduct d (MH *ᵥ d) := by
    intro k d hd
    have hL := hL0_hyp (H *ᵥ d) ⟨k, hd⟩
    have heq : dotProduct (H *ᵥ d) (L0 *ᵥ (H *ᵥ d)) = dotProduct d (MH *ᵥ d) := by
      have hKHd : D.K q *ᵥ (H *ᵥ d) = d := by rw [Matrix.mulVec_mulVec, hKH, Matrix.one_mulVec]
      rw [hcongr,
        show ((D.K q)ᵀ * MH * D.K q) *ᵥ (H *ᵥ d) = (D.K q)ᵀ *ᵥ (MH *ᵥ (D.K q *ᵥ (H *ᵥ d))) by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc],
        hKHd, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
        Matrix.transpose_transpose, hKHd]
    have hL0_eq : dotProduct (H *ᵥ d) (L0 *ᵥ (H *ᵥ d)) =
        dotProduct (H *ᵥ d) (D.Lmat q *ᵥ (H *ᵥ d)) -
          (q : ℝ) ^ 2 * (dotProduct D.indegVec (H *ᵥ d)) ^ 2 / (n - 1) := by
      simp only [L0, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      congr 1
      have : dotProduct (H *ᵥ d) ((Matrix.of fun i j => D.indegVec i * D.indegVec j) *ᵥ (H *ᵥ d)) =
          (dotProduct D.indegVec (H *ᵥ d)) ^ 2 := by
        calc dotProduct (H *ᵥ d) ((Matrix.of fun i j => D.indegVec i * D.indegVec j) *ᵥ (H *ᵥ d))
            = ∑ i, (H *ᵥ d) i * (D.indegVec i * ∑ j, D.indegVec j * (H *ᵥ d) j) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ i, D.indegVec i * (H *ᵥ d) i) * (∑ j, D.indegVec j * (H *ᵥ d) j) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = (dotProduct D.indegVec (H *ᵥ d)) ^ 2 := by rw [sq]; rfl
      rw [this]; ring
    linarith [hL, heq, hL0_eq]
  -- Useful `M_H` evaluations on `1` and centered `d`
  have hMH11 : dotProduct (fun _ => (1 : ℝ)) (MH *ᵥ fun _ => (1 : ℝ)) = -C := by
    have h1 : dotProduct (fun _ => (1 : ℝ)) ((1 : Matrix V V ℝ) *ᵥ fun _ => (1 : ℝ)) = n := by
      simp [dotProduct, n]
    have h2 : dotProduct (fun _ => (1 : ℝ)) ((Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ fun _ => (1 : ℝ)) = n ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Matrix.of_apply, n]; ring
    have h3 : dotProduct (fun _ => (1 : ℝ)) ((H + Hᵀ) *ᵥ fun _ => (1 : ℝ)) = 2 * P / e := by
      rw [Matrix.add_mulVec, dotProduct_add, hH1, hHT1]
      simp only [dotProduct, one_mul, ← Finset.sum_div, hsum_lam, P]; ring
    dsimp only [MH]; simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, h1, h2, h3]
    dsimp only [C]; field_simp [hn1_pos.ne', he_pos.ne']; ring
  have hMH1d : ∀ d : V → ℝ, ∑ i : V, d i = 0 → dotProduct (fun _ => (1 : ℝ)) (MH *ᵥ d) =
      -(α / e) * dotProduct (fun i => p i + lam i) d := by
    intro d hsum
    have h1 : dotProduct (fun _ => (1 : ℝ)) ((1 : Matrix V V ℝ) *ᵥ d) = 0 := by
      simpa [dotProduct] using hsum
    have h2 : dotProduct (fun _ => (1 : ℝ)) ((Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ d) = 0 := by
      simp [dotProduct, Matrix.mulVec, Matrix.of_apply, hsum]
    have h3 : dotProduct (fun _ => (1 : ℝ)) ((H + Hᵀ) *ᵥ d) =
        dotProduct (fun i => (p i + lam i) / e) d := by
      rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
        Matrix.transpose_add, Matrix.transpose_transpose, Matrix.add_mulVec, hH1, hHT1]
      congr 1; ext i; simp [add_comm]; ring
    dsimp only [MH]; simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, h1, h2, h3, mul_zero, sub_zero]
    rw [show (fun i => (p i + lam i) / e) = (1 / e) • fun i => p i + lam i by ext i; simp [div_eq_inv_mul],
      smul_dotProduct, smul_eq_mul]; ring
  have hMH_sym : MHᵀ = MH := by
    ext i j; simp only [MH, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, eq_comm]; ring
  -- Part 2: All-row PSD `(12)` by pulling `M_H` back along `d ↦ d - (u_kᵀ d) 1`!
  have hpart2 : ∀ k : V, ∀ d : V → ℝ, ∑ i : V, d i = 0 →
      0 ≤ dotProduct d (W *ᵥ d) + 2 * dotProduct d (vrow k) * dotProduct g d -
        C * (dotProduct d (vrow k)) ^ 2 := by
    intro k d hsum
    set t : ℝ := dotProduct d (vrow k)
    set s : ℝ := dotProduct lamBar d
    set w : V → ℝ := fun i => d i - (t + s)
    have hHw : (H *ᵥ w) k = 0 := by
      have hHrow : ∀ j, H k j = Z k j + p k * lam j / (e * P) := fun j => by
        rw [hH_eq_Z]; simp only [Matrix.add_apply, Matrix.smul_apply, PLmat, Matrix.of_apply, smul_eq_mul]; ring
      have hsum_lamd : ∑ j : V, lam j * d j = P * s := by
        dsimp only [s, lamBar, dotProduct]
        calc ∑ j : V, lam j * d j
            = ∑ j : V, (lam j * d j - (P / n) * d j) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
          _ = P * ∑ j : V, (lam j / P - 1 / n) * d j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp [hP_pos.ne']
      calc (H *ᵥ w) k = (∑ j : V, H k j * d j) - (t + s) * (∑ j : V, H k j) := by
            dsimp only [Matrix.mulVec, dotProduct, w]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : V, (Z k j + p k * lam j / (e * P)) * d j) - (t + s) * (p k / e) := by
            rw [show ∑ j : V, H k j = p k / e by
              have := congrFun hH1 k; simpa [Matrix.mulVec, dotProduct] using this]
            congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hHrow j]
        _ = (p k / e) * t + (p k / (e * P)) * (P * s) - (t + s) * (p k / e) := by
            rw [← hsum_lamd]
            simp_rw [add_mul, Finset.sum_add_distrib]
            have h1 : ∑ j : V, Z k j * d j = p k / e * t := by
              dsimp only [t, vrow, dotProduct]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by
                have hpk : p k ≠ 0 := (hp_pos k).ne'
                field_simp [hpk, he_pos.ne']
            have h2 : ∑ j : V, p k * lam j / (e * P) * d j = p k / (e * P) * ∑ j : V, lam j * d j := by
              have : p k / (e * P) * ∑ j : V, lam j * d j = ∑ j : V, (p k / (e * P)) * (lam j * d j) :=
                Finset.mul_sum _ _ _
              rw [this]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [h1, h2]
        _ = 0 := by field_simp [he_pos.ne', hP_pos.ne']; ring
    have hpos := hMH_hyp k w hHw
    -- Expand `wᵀ M_H w` where `w = d - (t + s) 1`!
    have hweq : w = d - (t + s) • (fun _ => (1 : ℝ)) := by ext i; simp [w]
    rw [hweq, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hpos
    have hsym : dotProduct d (MH *ᵥ fun _ => (1 : ℝ)) = dotProduct (fun _ => (1 : ℝ)) (MH *ᵥ d) := by
      rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hMH_sym, dotProduct_comm]
    rw [hsym, hMH1d d hsum, hMH11] at hpos
    -- Now expand `dᵀ M_H d` in terms of `dᵀ W d`, `s = lamBarᵀ d`, and `pᵀ d`!
    have hMd : dotProduct d (MH *ᵥ d) - 2 * (t + s) * (-(α / e) * dotProduct (fun i => p i + lam i) d) -
        C * (t + s) ^ 2 =
        dotProduct d (W *ᵥ d) + 2 * t * dotProduct g d - C * t ^ 2 := by
      have hlam_d : dotProduct lam d = P * s := by
        dsimp only [s, lamBar, dotProduct]
        calc ∑ j : V, lam j * d j
            = ∑ j : V, (lam j * d j - (P / n) * d j) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
          _ = P * ∑ j : V, (lam j / P - 1 / n) * d j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp [hP_pos.ne']
      have hpl_d : dotProduct (fun i => p i + lam i) d = dotProduct p d + dotProduct lam d := by
        dsimp only [dotProduct]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hg_d : dotProduct g d = (α / e) * (dotProduct p d - P * s) - (n / (n - 1)) * s := by
        dsimp only [g, dotProduct]
        calc _ = (α / e) * ((∑ i : V, p i * d i) - ∑ i : V, lam i * d i) -
                (n / (n - 1)) * ∑ i : V, lamBar i * d i := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [show ∑ i : V, lam i * d i = P * s from hlam_d]; rfl
      have hdiff_MW : dotProduct d (MH *ᵥ d) - dotProduct d (W *ᵥ d) =
          (n / (n - 1)) * s ^ 2 - (2 * α / e) * dotProduct p d * s := by
        have hJd : dotProduct d (Jmat *ᵥ d) = 0 := by
          simp [Jmat, dotProduct, Matrix.mulVec, hsum]
        have hll : dotProduct d (Matrix.of (fun i j => lamBar i * lamBar j) *ᵥ d) = s ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, s, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hH_d : dotProduct d ((H + Hᵀ) *ᵥ d) - dotProduct d ((Z + Zᵀ) *ᵥ d) =
            (2 / (e * P)) * dotProduct p d * dotProduct lam d := by
          rw [hH_eq_Z]
          simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, dotProduct_add,
            Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          have h1 : dotProduct d (PLmat *ᵥ d) = dotProduct p d * dotProduct lam d := by
            simp only [PLmat, dotProduct, Matrix.mulVec, Matrix.of_apply]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          have h2 : dotProduct d (PLmatᵀ *ᵥ d) = dotProduct p d * dotProduct lam d := by
            simp only [PLmat, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply]
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          rw [h1, h2]; ring
        dsimp only [MH, W]
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, hll]
        have hJ_zero : dotProduct d ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ d) = 0 := hJd
        have hscale : α * ((2 / (e * P)) * dotProduct p d * (P * s)) = (2 * α / e) * dotProduct p d * s := by
          field_simp [he_pos.ne', hP_pos.ne']
        rw [hJ_zero]
        linear_combination -α * hH_d - α * (2 / (e * P)) * dotProduct p d * hlam_d - hscale
      rw [hpl_d, hlam_d, hg_d]; dsimp only [C] at hdiff_MW ⊢
      linear_combination hdiff_MW
    linarith [hpos, hMd]
  -- Part 3: Average `(12)` with weights `p_k / P`!
  have hpart3 : ∀ d : V → ℝ, ∑ i : V, d i = 0 →
      (C * e ^ 2 / P) * (∑ k : V, ((Z *ᵥ d) k) ^ 2 / p k) ≤ dotProduct d (W *ᵥ d) := by
    intro d hsum
    have havg : 0 ≤ ∑ k : V, (p k / P) *
        (dotProduct d (W *ᵥ d) + 2 * dotProduct d (vrow k) * dotProduct g d -
          C * (dotProduct d (vrow k)) ^ 2) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (hp_pos k).le hP_pos.le) (hpart2 k d hsum)
    have hp_sum1 : ∑ k : V, p k / P = 1 := by rw [← Finset.sum_div]; exact div_self hP_pos.ne'
    have hlin0 : ∑ k : V, (p k / P) * dotProduct d (vrow k) = 0 := by
      calc ∑ k : V, (p k / P) * dotProduct d (vrow k)
          = (e / P) * ∑ j : V, d j * ∑ k : V, Z k j := by
            simp only [dotProduct, vrow]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
              have hpk : p k ≠ 0 := (hp_pos k).ne'
              have hPne : P ≠ 0 := hP_pos.ne'
              field_simp [hPne, hpk]
        _ = 0 := by simp_rw [hZT1, mul_zero, Finset.sum_const_zero, mul_zero]
    have hquad_eq : ∑ k : V, (p k / P) * (dotProduct d (vrow k)) ^ 2 =
        (e ^ 2 / P) * ∑ k : V, ((Z *ᵥ d) k) ^ 2 / p k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have hd_eq : dotProduct d (vrow k) = (e / p k) * (Z *ᵥ d) k := by
        dsimp only [dotProduct, vrow, Matrix.mulVec]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hd_eq]; field_simp [hP_pos.ne', (hp_pos k).ne']
    have hexp : ∑ k : V, (p k / P) *
        (dotProduct d (W *ᵥ d) + 2 * dotProduct d (vrow k) * dotProduct g d -
          C * (dotProduct d (vrow k)) ^ 2) =
        dotProduct d (W *ᵥ d) - (C * e ^ 2 / P) * ∑ k : V, ((Z *ᵥ d) k) ^ 2 / p k := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hp_sum1, one_mul]
      have hmid : ∑ k : V, (p k / P) * (2 * dotProduct d (vrow k) * dotProduct g d) = 0 := by
        calc _ = (2 * dotProduct g d) * ∑ k : V, (p k / P) * dotProduct d (vrow k) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hlin0, mul_zero]
      have hlast : ∑ k : V, (p k / P) * (C * (dotProduct d (vrow k)) ^ 2) =
          (C * e ^ 2 / P) * ∑ k : V, ((Z *ᵥ d) k) ^ 2 / p k := by
        calc ∑ k : V, (p k / P) * (C * (dotProduct d (vrow k)) ^ 2)
            = C * ∑ k : V, (p k / P) * (dotProduct d (vrow k)) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = C * ((e ^ 2 / P) * ∑ k : V, ((Z *ᵥ d) k) ^ 2 / p k) := by rw [hquad_eq]
          _ = (C * e ^ 2 / P) * ∑ k : V, ((Z *ᵥ d) k) ^ 2 / p k := by ring
      rw [hmid, hlast]; ring
    linarith [havg, hexp]
  -- Part 4: Trace of `W - (C e^2 / P) Zᵀ X⁻¹ Z ≽ 0` on `1⊥`!
  have hpart4 : 2 * α * ((∑ i : V, H i i) - dotProduct p lam / (e * P)) +
      (n / (n - 1)) * (∑ i : V, (lamBar i) ^ 2) +
      (C * e ^ 2 / P) * (∑ k : V, (∑ j : V, (Z k j) ^ 2) / p k) ≤ n - 1 := by
    have hsum_lamBar : ∑ i : V, lamBar i = 0 := by
      dsimp only [lamBar]; rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_lam,
        div_self hP_pos.ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    have hdiag : ∀ j : V,
        (C * e ^ 2 / P) * (∑ k : V, (Z k j) ^ 2 / p k) ≤
          (1 - 1 / n) - (n / (n - 1)) * (lamBar j) ^ 2 - 2 * α * Z j j := by
      intro j
      let dj : V → ℝ := fun i => if i = j then 1 - 1 / n else -(1 / n)
      have hdj_sum : ∑ i : V, dj i = 0 := by
        have : ∑ i : V, dj i = (∑ i : V, if i = j then (1 : ℝ) else 0) - ∑ _i : V, (1 / n) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [dj]; split_ifs <;> ring
        rw [this, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp; field_simp [hn_pos.ne']; ring
      have hZdj : ∀ k, (Z *ᵥ dj) k = Z k j := fun k => by
        dsimp only [Matrix.mulVec, dotProduct, dj]
        calc ∑ i : V, Z k i * (if i = j then 1 - 1 / n else -(1 / n))
            = (∑ i : V, if i = j then Z k i else 0) - (1 / n) * ∑ i : V, Z k i := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          _ = Z k j := by rw [hZ1 k, mul_zero, sub_zero, Finset.sum_ite_eq']; simp
      have hWdj : dotProduct dj (W *ᵥ dj) =
          (1 - 1 / n) - (n / (n - 1)) * (lamBar j) ^ 2 - 2 * α * Z j j := by
        have h1' : dotProduct dj ((1 : Matrix V V ℝ) *ᵥ dj) = 1 - 1 / n := by
          simp only [Matrix.one_mulVec, dotProduct, dj]
          calc _ = (∑ i : V, if i = j then 1 - 2 / n else 0) + ∑ _i : V, (1 / n) ^ 2 := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
            _ = _ := by
                rw [Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                simp; field_simp [hn_pos.ne']; ring
        have h2' : dotProduct dj ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ dj) = 0 := by
          simp [dotProduct, Matrix.mulVec, Matrix.of_apply, hdj_sum]
        have h3' : dotProduct dj ((Matrix.of fun i k => lamBar i * lamBar k) *ᵥ dj) = (lamBar j) ^ 2 := by
          have hl : dotProduct lamBar dj = lamBar j := by
            dsimp only [dotProduct, dj]
            calc _ = (∑ i : V, if i = j then lamBar i else 0) - (1 / n) * ∑ i : V, lamBar i := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
              _ = lamBar j := by rw [hsum_lamBar, mul_zero, sub_zero, Finset.sum_ite_eq']; simp
          calc _ = (dotProduct lamBar dj) ^ 2 := by
                simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
            _ = (lamBar j) ^ 2 := by rw [hl]
        have h4' : dotProduct dj ((Z + Zᵀ) *ᵥ dj) = 2 * Z j j := by
          have hZTdj : ∀ k, (Zᵀ *ᵥ dj) k = Z j k := fun k => by
            dsimp only [Matrix.mulVec, dotProduct, dj, Matrix.transpose_apply]
            calc ∑ i : V, Z i k * (if i = j then 1 - 1 / n else -(1 / n))
                = (∑ i : V, if i = j then Z i k else 0) - (1 / n) * ∑ i : V, Z i k := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
              _ = Z j k := by rw [hZT1 k, mul_zero, sub_zero, Finset.sum_ite_eq']; simp
          rw [Matrix.add_mulVec, dotProduct_add]
          have ha : dotProduct dj (Z *ᵥ dj) = Z j j := by
            dsimp only [dotProduct]; simp_rw [hZdj]
            calc ∑ k : V, dj k * Z k j
                = (∑ k : V, if k = j then Z k j else 0) - (1 / n) * ∑ k : V, Z k j := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun k _ => by dsimp only [dj]; split_ifs <;> ring
              _ = Z j j := by rw [hZT1 j, mul_zero, sub_zero, Finset.sum_ite_eq']; simp
          have hb : dotProduct dj (Zᵀ *ᵥ dj) = Z j j := by
            dsimp only [dotProduct]; simp_rw [hZTdj]
            calc ∑ k : V, dj k * Z j k
                = (∑ k : V, if k = j then Z j k else 0) - (1 / n) * ∑ k : V, Z j k := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun k _ => by dsimp only [dj]; split_ifs <;> ring
              _ = Z j j := by rw [hZ1 j, mul_zero, sub_zero, Finset.sum_ite_eq']; simp
          linarith
        dsimp only [W]
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, h1', h2', h3', h4']
        ring
      have := hpart3 dj hdj_sum
      simp_rw [hZdj, hWdj] at this
      exact this
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hdiag j
    have hL : ∑ j : V, (C * e ^ 2 / P) * (∑ k : V, (Z k j) ^ 2 / p k) =
        (C * e ^ 2 / P) * ∑ k : V, (∑ j : V, (Z k j) ^ 2) / p k := by
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_div]
    have htrZ : ∑ j : V, Z j j = (∑ j : V, H j j) - dotProduct p lam / (e * P) := by
      have : ∑ j : V, H j j = (∑ j : V, Z j j) + dotProduct p lam / (e * P) := by
        rw [hH_eq_Z]
        simp only [Matrix.add_apply, Matrix.smul_apply, PLmat, Matrix.of_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]
        ring
      linarith
    have hR : ∑ j : V, ((1 - 1 / n) - (n / (n - 1)) * (lamBar j) ^ 2 - 2 * α * Z j j) =
        (n - 1) - (n / (n - 1)) * (∑ j : V, (lamBar j) ^ 2) - 2 * α * ∑ j : V, Z j j := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    rw [hL, hR, htrZ] at hsum; linarith
  -- Part 5: Codimension-2 strict bound `dᵀ (H + Hᵀ) d < ‖d‖^2 / α`!
  have hpart5 : (∀ z : V → ℝ, (∃ i, z i < 0) → (∃ j, 0 < z j) → 0 < dotProduct z (L0 *ᵥ z)) →
      ∀ d : V → ℝ, d ≠ 0 → ∑ i : V, d i = 0 → dotProduct (fun i => p i + lam i) d = 0 →
        dotProduct d ((H + Hᵀ) *ᵥ d) < (∑ i : V, (d i) ^ 2) / α := by
    intro hL0_pd d hd hsum hpl
    have hM_pd : ∀ v : V → ℝ, v ≠ 0 → dotProduct (fun _ => (1 : ℝ)) (MH *ᵥ v) = 0 →
        0 < dotProduct v (MH *ᵥ v) := by
      intro v hv h1Mv
      -- `M_H` has exactly 1 negative direction (`1`, since `1ᵀ M_H 1 = -C < 0`) and is PSD on a codim-1 hyperplane!
      -- Any nonzero `v` orthogonal to `1` in `M_H` gives `0 < vᵀ M_H v`!
      set z : V → ℝ := H *ᵥ v
      have hz_ne : z ≠ 0 := fun h0 => hv (by
        have := congrArg (D.K q *ᵥ ·) h0
        rwa [Matrix.mulVec_mulVec, hKH, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
      have hvMv : dotProduct v (MH *ᵥ v) = dotProduct z (L0 *ᵥ z) := by
        dsimp only [z]
        have hKHv : D.K q *ᵥ (H *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hKH, Matrix.one_mulVec]
        rw [hcongr,
          show ((D.K q)ᵀ * MH * D.K q) *ᵥ (H *ᵥ v) = (D.K q)ᵀ *ᵥ (MH *ᵥ (D.K q *ᵥ (H *ᵥ v))) by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc],
          hKHv]
        symm
        calc dotProduct (H *ᵥ v) ((D.K q)ᵀ *ᵥ (MH *ᵥ v))
            = dotProduct (D.K q *ᵥ (H *ᵥ v)) (MH *ᵥ v) := by
              rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose]
          _ = dotProduct v (MH *ᵥ v) := by rw [hKHv]
      by_cases hmix : (∃ i, z i < 0) ∧ (∃ j, 0 < z j)
      · rw [hvMv]; exact hL0_pd z hmix.1 hmix.2
      · -- `z` has one sign (`≥ 0` or `≤ 0`), contradicting `1ᵀ M_H v = 0` via `M_H 1 = ...`?
        -- Actually `Kᵀ M_H 1 = ...` -> Wait: `1ᵀ M_H v = 0` and `z = H v ≥ 0` implies `(Kᵀ M_H K) z = ...`!
        -- Wait: `1ᵀ M_H v = (K⁻¹ 1)ᵀ L_0 z = ...` -> take `z = H v`; if `z ≥ 0` and `z ≠ 0`,
        -- test `t = -1`: `(1 + ε v)ᵀ M_H (1 + ε v) = -C + ε^2 vᵀ M_H v`; if `vᵀ M_H v ≤ 0`, then
        -- the 2D subspace `span(1, v)` is negative semidefinite for `M_H`, contradicting that
        -- the codim-1 hyperplane `{u : (H u)_k = 0}` is PSD!
        have hpos_def : 0 < dotProduct v (MH *ᵥ v) := by
          by_contra hc; push Not at hc
          have hC_pos : 0 < C := by dsimp only [C]; positivity
          -- Pick ANY `k : V`; find `(a, b) ≠ (0, 0)` with `(H (a 1 + b v))_k = 0`!
          obtain ⟨k⟩ := ‹Nonempty V›
          set α0 : ℝ := (H *ᵥ fun _ => (1 : ℝ)) k
          set β0 : ℝ := (H *ᵥ v) k
          set a0 : ℝ := if α0 = 0 ∧ β0 = 0 then 1 else -β0
          set b0 : ℝ := if α0 = 0 ∧ β0 = 0 then 0 else α0
          have hne : a0 ≠ 0 ∨ b0 ≠ 0 := by
            by_cases h0 : α0 = 0 ∧ β0 = 0
            · left; simp [a0, h0]
            · push Not at h0; by_cases hα : α0 = 0
              · left; simp [a0, hα, h0 hα]
              · right; simp [b0, hα]
          set u : V → ℝ := a0 • (fun _ => (1 : ℝ)) + b0 • v
          have hHu0 : (H *ᵥ u) k = 0 := by
            dsimp only [u, α0, β0, a0, b0]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            split_ifs with h0
            · simp [h0.1, h0.2]
            · ring
          have hge := hMH_hyp k u hHu0
          have huMu : dotProduct u (MH *ᵥ u) = -C * a0 ^ 2 + b0 ^ 2 * dotProduct v (MH *ᵥ v) := by
            dsimp only [u]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              add_dotProduct, dotProduct_add, dotProduct_add,
              smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
              smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
            have hsym : dotProduct v (MH *ᵥ fun _ => (1 : ℝ)) = 0 := by
              rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hMH_sym,
                dotProduct_comm]; exact h1Mv
            rw [h1Mv, hsym, hMH11]; ring
          rw [huMu] at hge
          -- Therefore `a0 = 0` (so `β0 = 0`!), `b0 ≠ 0`, and `vᵀ M_H v = 0`!
          have ha0 : a0 = 0 := by
            by_contra ha_ne
            have h1 : 0 < C * a0 ^ 2 := mul_pos hC_pos (sq_pos_of_ne_zero ha_ne)
            have h2 : b0 ^ 2 * dotProduct v (MH *ᵥ v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b0) hc
            linarith
          have hb0_ne : b0 ≠ 0 := hne.resolve_left (not_not.mpr ha0)
          have hv0 : dotProduct v (MH *ᵥ v) = 0 := by nlinarith [ha0, sq_pos_of_ne_zero hb0_ne, hc]
          -- That forces `(H v)_k = 0` for ALL `k` (contradicting `z ≠ 0`)!
          have hz_all0 : ∀ k' : V, (H *ᵥ v) k' = 0 := fun k' => by
            set α' := (H *ᵥ fun _ => (1 : ℝ)) k'
            set β' := (H *ᵥ v) k'
            set u' : V → ℝ := (-β') • (fun _ => (1 : ℝ)) + α' • v
            have hHu' : (H *ᵥ u') k' = 0 := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [α', β']; ring
            have hge' := hMH_hyp k' u' hHu'
            have hu' : dotProduct u' (MH *ᵥ u') = -C * β' ^ 2 := by
              dsimp only [u']
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                add_dotProduct, dotProduct_add, dotProduct_add,
                smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
                smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
                smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
              have hsym : dotProduct v (MH *ᵥ fun _ => (1 : ℝ)) = 0 := by
                rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hMH_sym,
                  dotProduct_comm]; exact h1Mv
              rw [h1Mv, hsym, hMH11, hv0]; ring
            rw [hu'] at hge'
            by_contra hb_ne
            linarith [mul_pos hC_pos (sq_pos_of_ne_zero hb_ne)]
          exact hz_ne (funext hz_all0)
        exact hpos_def
    have h1Md : dotProduct (fun _ => (1 : ℝ)) (MH *ᵥ d) = 0 := by
      rw [hMH1d d hsum, hpl, mul_zero]
    have hpos := hM_pd d hd h1Md
    have hdMd : dotProduct d (MH *ᵥ d) =
        (∑ i : V, (d i) ^ 2) - α * dotProduct d ((H + Hᵀ) *ᵥ d) := by
      dsimp only [MH]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hJ : dotProduct d ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ d) = 0 := by
        simp [dotProduct, Matrix.mulVec, hsum]
      have hsq : dotProduct d d = ∑ i : V, (d i) ^ 2 := by simp [dotProduct, sq]
      rw [hJ, hsq]; ring
    rw [hdMd] at hpos
    exact (lt_div_iff₀ hα_pos).mpr (by linarith)
  exact ⟨hcongr, hpart2, hpart3, hpart4, hpart5⟩

/-- **Theorem 5 — Turn 28 §5: Arc-Minimal Pure Minimum Entry Bound `q H_{ji} ≥ 1`!**
If `D` is a pure CH minimum (`H = K⁻¹ ≥ 0`, `B = K + J`, `p = B⁻¹ 1`, `λ = B⁻ᵀ 1`, `P = ∑ p < 1`,
`e = 1 - P > 0`) and deleting ANY single arc `i → j` destroys strict positivity of `K' x > 0`
(`∀ x ≥ 0, ¬ (∀ k, 0 < ((K - q e_i e_jᵀ) x)_k)`), then:
1. **`q * H j i ≥ 1` for every arc `i → j`!**
2. `p_i / e ≥ H_{ii} + d_i^- / q` and `λ_i / e ≥ H_{ii} + d_i^+ / q` for every vertex `i`.
3. `P / e = tr(H) + q ∑_{i → j} H_{ji} - n ≥ tr(H) + N - n`! -/
theorem arc_minimal_pure_min_entry_ge_inv_q {q : ℕ} (hq : 3 ≤ q)
    (H U : Matrix V V ℝ)
    (hHK : H * D.K q = 1) (hKH : D.K q * H = 1)
    (hUB : U * D.B q = 1) (hBU : D.B q * U = 1)
    (hH_nn : ∀ i j, 0 ≤ H i j)
    (harc_min : ∀ i j : V, D.adj i j →
      ∀ x : V → ℝ, (∀ k, 0 ≤ x k) →
        ∃ k : V, ((D.K q *ᵥ x) k - if k = i then (q : ℝ) * x j else 0) ≤ 0) :
    let p : V → ℝ := U *ᵥ fun _ => (1 : ℝ)
    let lam : V → ℝ := Uᵀ *ᵥ fun _ => (1 : ℝ)
    let P : ℝ := ∑ i : V, p i
    let e : ℝ := 1 - P
    let N : ℝ := ∑ i : V, D.outdegVec i
    (∀ i j : V, D.adj i j → 1 ≤ (q : ℝ) * H j i) ∧
    (∀ i : V, H i i + D.indegVec i / (q : ℝ) ≤ p i / e) ∧
    (∀ i : V, H i i + D.outdegVec i / (q : ℝ) ≤ lam i / e) ∧
    (P / e = (∑ i : V, H i i) + (q : ℝ) * (∑ i : V, ∑ j ∈ D.out i, H j i) - (Fintype.card V : ℝ)) ∧
    ((∑ i : V, H i i) + N - (Fintype.card V : ℝ) ≤ P / e) := by
  intro p lam P e N
  have hq_pos : 0 < (q : ℝ) := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hH_sum_pos : ∀ i, 0 < ∑ j : V, H i j := fun i => by
    by_contra hc; push Not at hc
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hH_nn i j) |>.mp
      (le_antisymm hc (Finset.sum_nonneg fun j _ => hH_nn i j))
    have := congrArg (fun M : Matrix V V ℝ => M i i) hHK
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have : ∑ k : V, H i k * D.K q k i = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [h0 k (Finset.mem_univ k), zero_mul]
    linarith
  -- Actually `h_e_eq`: `e = (1 + ∑ i, ∑ j, H i j)⁻¹ > 0`!
  have he_inv : e * (1 + ∑ i : V, ∑ j : V, H i j) = 1 := by
    set S_H : ℝ := ∑ i : V, ∑ j : V, H i j
    have hH1 : ∀ i, (H *ᵥ fun _ => (1 : ℝ)) i = ∑ j : V, H i j := fun i => by
      simp [Matrix.mulVec, dotProduct]
    have hBU_J : D.B q *ᵥ (H *ᵥ fun _ => (1 : ℝ)) = fun _ => 1 + S_H := by
      ext i
      have hK_eq := congrFun (show D.K q *ᵥ (H *ᵥ fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) by
        rw [Matrix.mulVec_mulVec, hKH, Matrix.one_mulVec]) i
      rw [D.K_mulVec] at hK_eq
      dsimp only [S_H]; simp_rw [hH1] at hK_eq; linarith
    have hU := congrArg (U *ᵥ ·) hBU_J
    rw [Matrix.mulVec_mulVec, hUB, Matrix.one_mulVec,
      show (fun _ : V => 1 + S_H) = (1 + S_H) • fun _ : V => (1 : ℝ) by ext; simp,
      Matrix.mulVec_smul] at hU
    have hsum_eq := congrArg (fun x => ∑ i : V, x i) hU
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum_eq
    have hsum_eq' : S_H = (1 + S_H) * P := by simpa [S_H, P, p, Matrix.mulVec, dotProduct] using hsum_eq
    dsimp only [e]; linarith [hsum_eq']
  have hSH_nn : 0 ≤ ∑ i : V, ∑ j : V, H i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hH_nn i j
  have he_pos : 0 < e := by
    have : 0 < 1 + ∑ i : V, ∑ j : V, H i j := by linarith
    nlinarith [he_inv]
  have hp_eq : ∀ i : V, p i / e = ∑ j : V, H i j := fun i => by
    have hBU_J : D.B q *ᵥ (H *ᵥ fun _ => (1 : ℝ)) = fun _ => 1 + ∑ a : V, ∑ b : V, H a b := by
      ext a
      have hK_eq := congrFun (show D.K q *ᵥ (H *ᵥ fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) by
        rw [Matrix.mulVec_mulVec, hKH, Matrix.one_mulVec]) a
      rw [D.K_mulVec] at hK_eq
      simp only [Matrix.mulVec, dotProduct, mul_one] at hK_eq ⊢; linarith
    have hU := congrArg (U *ᵥ ·) hBU_J
    rw [Matrix.mulVec_mulVec, hUB, Matrix.one_mulVec,
      show (fun _ : V => 1 + ∑ a : V, ∑ b : V, H a b) =
        (1 + ∑ a : V, ∑ b : V, H a b) • fun _ : V => (1 : ℝ) by ext; simp,
      Matrix.mulVec_smul] at hU
    have hi := congrFun hU i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at hi
    exact (div_eq_iff he_pos.ne').mpr (by
      calc p i = p i * (e * (1 + ∑ a : V, ∑ b : V, H a b)) := by rw [he_inv, mul_one]
        _ = (1 + ∑ a : V, ∑ b : V, H a b) * p i * e := by ring
        _ = (∑ j : V, H i j) * e := by
            have hpi : (1 + ∑ a : V, ∑ b : V, H a b) * p i = ∑ j : V, H i j := by
              simpa [p, Matrix.mulVec, dotProduct] using hi.symm
            rw [hpi])
  have hlam_eq : ∀ i : V, lam i / e = ∑ j : V, H j i := fun i => by
    have hHT : (Hᵀ *ᵥ fun _ => (1 : ℝ)) = fun a => ∑ j : V, H j a := funext fun a => by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hBTH : (D.B q)ᵀ *ᵥ (Hᵀ *ᵥ fun _ => (1 : ℝ)) = fun _ => 1 + ∑ a : V, ∑ b : V, H a b := by
      ext a
      have hK_eq := congrFun (show (D.K q)ᵀ *ᵥ (Hᵀ *ᵥ fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hHK, Matrix.transpose_one, Matrix.one_mulVec]) a
      simp only [K, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply] at hK_eq ⊢
      have hswap : ∑ x : V, ∑ b : V, H b x = ∑ b : V, ∑ x : V, H b x := Finset.sum_comm
      have hKB : ∑ i : V, D.B q i a * ∑ j : V, H j i - ∑ i : V, ∑ j : V, H j i = 1 := by
        have h1 := hK_eq
        simp only [one_mul, mul_one,
          Matrix.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib] at h1
        exact h1
      simp only [mul_one]
      linarith [hKB, hswap]
    have hUT := congrArg (Uᵀ *ᵥ ·) hBTH
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBU, Matrix.transpose_one, Matrix.one_mulVec,
      show (fun _ : V => 1 + ∑ a : V, ∑ b : V, H a b) =
        (1 + ∑ a : V, ∑ b : V, H a b) • fun _ : V => (1 : ℝ) by ext; simp,
      Matrix.mulVec_smul] at hUT
    have hi := congrFun hUT i
    simp only [hHT, Pi.smul_apply, smul_eq_mul] at hi
    exact (div_eq_iff he_pos.ne').mpr (by
      calc lam i = lam i * (e * (1 + ∑ a : V, ∑ b : V, H a b)) := by rw [he_inv, mul_one]
        _ = (1 + ∑ a : V, ∑ b : V, H a b) * lam i * e := by ring
        _ = (∑ j : V, H j i) * e := by rw [hi])
  -- Part 1: Rank-one perturbation proves `q * H j i ≥ 1` for every arc `i → j`!
  have h1 : ∀ i j : V, D.adj i j → 1 ≤ (q : ℝ) * H j i := by
    intro i j hij
    by_contra hc; push Not at hc
    set α : ℝ := (q : ℝ) / (1 - (q : ℝ) * H j i)
    have hα_pos : 0 < α := div_pos hq_pos (by linarith)
    let x : V → ℝ := fun k => (∑ l : V, H k l) + α * H k i * (∑ l : V, H j l)
    have hx_nn : ∀ k, 0 ≤ x k := fun k =>
      add_nonneg (Finset.sum_nonneg fun l _ => hH_nn k l)
        (mul_nonneg (mul_nonneg hα_pos.le (hH_nn k i)) (Finset.sum_nonneg fun l _ => hH_nn j l))
    obtain ⟨k, hk⟩ := harc_min i j hij x hx_nn
    have hKx : (D.K q *ᵥ x) k = 1 + α * (if k = i then (1 : ℝ) else 0) * (∑ l : V, H j l) := by
      have h1' : (D.K q *ᵥ fun a => ∑ l : V, H a l) k = 1 := by
        have := congrFun (show D.K q *ᵥ (H *ᵥ fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) by
          rw [Matrix.mulVec_mulVec, hKH, Matrix.one_mulVec]) k
        simpa [Matrix.mulVec, dotProduct] using this
      have h2' : (D.K q *ᵥ fun a => H a i) k = if k = i then (1 : ℝ) else 0 := by
        have := congrArg (fun M : Matrix V V ℝ => M k i) hKH
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using this
      have hx_eq : x = (fun a => ∑ l : V, H a l) + (α * ∑ l : V, H j l) • (fun a => H a i) := by
        ext a; simp [x]; ring
      rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, h1', h2']; ring
    have hxj : x j = (1 + α * H j i) * (∑ l : V, H j l) := by dsimp only [x]; ring
    have hcoef : α - (q : ℝ) * (1 + α * H j i) = 0 := by
      dsimp only [α]; field_simp [show 1 - (q : ℝ) * H j i ≠ 0 by linarith]; ring
    rw [hKx] at hk
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, mul_one, hxj] at hk
      have : 1 + α * (∑ l : V, H j l) - (q : ℝ) * ((1 + α * H j i) * (∑ l : V, H j l)) = 1 := by
        linear_combination (∑ l : V, H j l) * hcoef
      linarith
    · simp only [hki, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero] at hk
      linarith
  -- Part 2 & 3: Row/column bounds from `h1` + trace of `K H = I`!
  have h2 : ∀ i : V, H i i + D.indegVec i / (q : ℝ) ≤ p i / e := fun i => by
    rw [hp_eq i]
    calc H i i + D.indegVec i / (q : ℝ)
        = H i i + ∑ j ∈ D.inn i, (1 / (q : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, indegVec, div_eq_mul_inv]
      _ ≤ H i i + ∑ j ∈ D.inn i, H i j :=
          add_le_add_right (Finset.sum_le_sum fun j hj => by
            have := h1 j i (Finset.mem_filter.mp hj).2
            rw [div_le_iff₀ hq_pos]; linarith) _
      _ ≤ ∑ j : V, H i j := by
          have hnot : i ∉ D.inn i := fun h => D.loopless i (Finset.mem_filter.mp h).2
          calc H i i + ∑ j ∈ D.inn i, H i j = ∑ j ∈ insert i (D.inn i), H i j :=
                (Finset.sum_insert hnot).symm
            _ ≤ ∑ j : V, H i j := Finset.sum_le_univ_sum_of_nonneg fun j => hH_nn i j
  have h3 : ∀ i : V, H i i + D.outdegVec i / (q : ℝ) ≤ lam i / e := fun i => by
    rw [hlam_eq i]
    calc H i i + D.outdegVec i / (q : ℝ)
        = H i i + ∑ j ∈ D.out i, (1 / (q : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, outdegVec, div_eq_mul_inv]
      _ ≤ H i i + ∑ j ∈ D.out i, H j i :=
          add_le_add_right (Finset.sum_le_sum fun j hj => by
            have := h1 i j (Finset.mem_filter.mp hj).2
            rw [div_le_iff₀ hq_pos]; linarith) _
      _ ≤ ∑ j : V, H j i := by
          have hnot : i ∉ D.out i := fun h => D.loopless i (Finset.mem_filter.mp h).2
          calc H i i + ∑ j ∈ D.out i, H j i = ∑ j ∈ insert i (D.out i), H j i :=
                (Finset.sum_insert (f := fun j => H j i) hnot).symm
            _ ≤ ∑ j : V, H j i := Finset.sum_le_univ_sum_of_nonneg fun j => hH_nn j i
  have h4 : P / e = (∑ i : V, H i i) + (q : ℝ) * (∑ i : V, ∑ j ∈ D.out i, H j i) - (Fintype.card V : ℝ) := by
    have htr : ∑ i : V, (D.K q * H) i i = (Fintype.card V : ℝ) := by
      simp_rw [hKH, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have htr_exp : ∑ i : V, (D.K q * H) i i =
        (∑ i : V, H i i) + (q : ℝ) * (∑ i : V, ∑ j ∈ D.out i, H j i) -
          ∑ i : V, ∑ j : V, H j i := by
      simp only [Matrix.mul_apply, K, B, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
      calc ∑ i : V, ∑ j : V, ((if i = j then (1 : ℝ) else 0) + (q : ℝ) * D.A i j - 1) * H j i
          = (∑ i : V, ∑ j : V, if i = j then H j i else 0) +
            (q : ℝ) * (∑ i : V, ∑ j : V, D.A i j * H j i) -
            (∑ i : V, ∑ j : V, H j i) := by
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ = _ := by
            congr 1; congr 1
            · exact Finset.sum_congr rfl fun i _ => by simp
            · congr 1; exact Finset.sum_congr rfl fun i _ => by
                simp only [A, out, Finset.sum_filter]
                exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hPe : P / e = ∑ i : V, ∑ j : V, H j i := by
      dsimp only [P]; rw [Finset.sum_div]
      calc ∑ i : V, p i / e = ∑ i : V, ∑ j : V, H i j := Finset.sum_congr rfl fun i _ => hp_eq i
        _ = ∑ i : V, ∑ j : V, H j i := Finset.sum_comm
    linarith [htr, htr_exp, hPe]
  have h5 : (∑ i : V, H i i) + N - (Fintype.card V : ℝ) ≤ P / e := by
    rw [h4]
    have hle : N ≤ (q : ℝ) * ∑ i : V, ∑ j ∈ D.out i, H j i := by
      dsimp only [N, outdegVec]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        calc ((D.out i).card : ℝ) = ∑ _j ∈ D.out i, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ D.out i, (q : ℝ) * H j i :=
              Finset.sum_le_sum fun j hj => h1 i j (Finset.mem_filter.mp hj).2
          _ = (q : ℝ) * ∑ j ∈ D.out i, H j i := (Finset.mul_sum _ _ _).symm
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

end OrientedDigraph

/-! ## §5. Turn 28 §5: Zero-Diagonal Heavy-Pair Deletion Test & Tight `κ_G` Substitution Trees -/

open OrientedDigraph in
/-- **Theorem 6 — Turn 28 `(16)`: Heavy-Pair Deletion Test at a Zero Diagonal!**
Given a balanced tight deletion `ν > 0` on `Y = D - j` (`B_Y ν = B_Yᵀ ν = 1`, `∑_{k ≠ j} ν_k = 1`,
`ν_j = 0`) with disjoint `O = O_j`, `I = I_j`, `a = q ν(I) - 1`, `b = q ν(O) - 1`, and deletion
validity on `D - i` (`i ≠ j`), letting `d_i = |I_i^Y|`:
- `E_i := (q^2 d_i - 1) ν_i^2 + max(0, q ν_i [i ∈ O] - b)^2 ≥ 0`,
- `C_i := (b + (q - 1) a) / h + q ν_i (q |I ∩ I_i^Y| - [i ∈ I] + [i ∈ F_j] / h)`,
- **`max(0, C_i)^2 ≤ q^2 (|I| - [i ∈ I]) E_i`!** -/
theorem zero_diag_heavy_pair_deletion_test {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q) (j : V)
    (ν : V → ℝ) (hν_j : ν j = 0) (hν_pos : ∀ k, k ≠ j → 0 < ν k)
    (hν_sum : ∑ k : V, ν k = 1)
    (hBν : ∀ k, k ≠ j → ν k + (q : ℝ) * D.outSum ν k = 1)
    (hBTν : ∀ k, k ≠ j → ν k + (q : ℝ) * D.inSum ν k = 1)
    (i : V) (hij : i ≠ j)
    (hdel_i : (D.induce (Finset.univ.erase i)).SatisfiesThreshold q) :
    let h : ℝ := (q : ℝ) - 2
    let a : ℝ := (q : ℝ) * (∑ k ∈ D.inn j, ν k) - 1
    let b : ℝ := (q : ℝ) * (∑ k ∈ D.out j, ν k) - 1
    let IiY : Finset V := D.inn i |>.erase j
    let di : ℝ := (IiY.card : ℝ)
    let Ei : ℝ := ((q : ℝ) ^ 2 * di - 1) * (ν i) ^ 2 +
      (max 0 ((q : ℝ) * ν i * (if D.adj j i then 1 else 0) - b)) ^ 2
    let Ci : ℝ := (b + ((q : ℝ) - 1) * a) / h +
      (q : ℝ) * ν i * ((q : ℝ) * ((D.inn j ∩ IiY).card : ℝ) -
        (if D.adj i j then 1 else 0) + (if i ∈ D.gapSet j then 1 else 0) / h)
    let lead : ℝ := (q : ℝ) ^ 2 * ((D.inn j).card - (if D.adj i j then 1 else 0) : ℝ)
    0 ≤ Ei ∧ (max 0 Ci) ^ 2 ≤ lead * Ei := by
  intro h a b IiY di Ei Ci lead
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  -- Quadratic upper bound `V(ν - ν_i e_i + s e_j; 1) - 1 ≤ E_i - 2 s C_i + lead * s^2` for all `s ≥ 0`!
  have hquad : ∀ s : ℝ, 0 ≤ s → 0 ≤ Ei - 2 * s * Ci + lead * s ^ 2 := by
    intro s hs
    let w : V → ℝ := fun k => if k = i then 0 else if k = j then s else ν k
    have hw_nn : ∀ k, 0 ≤ w k := fun k => by
      dsimp only [w]; split_ifs with h1 h2
      · exact le_rfl
      · exact hs
      · exact (hν_pos k h2).le
    -- Note `w = ν - ν_i e_i + s e_j`
    have hw_eq : ∀ k, w k = ν k - (if k = i then ν i else 0) + (if k = j then s else 0) := fun k => by
      dsimp only [w]
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · by_cases h2 : k = j
        · subst h2; simp [hij.symm, hν_j]
        · simp [h1, h2]
    have hAw : ∀ k, D.outSum w k = D.outSum ν k - (if D.adj k i then ν i else 0) +
        (if D.adj k j then s else 0) := fun k => by
      simp only [outSum, hw_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', out, Finset.mem_filter, Finset.mem_univ, true_and]
    -- Apply `hdel_i` on the induced deletion `D - i`!
    have hV_del : 1 ≤ (∑ k ∈ Finset.univ.erase i, (max 0 (1 - (q : ℝ) * D.outSum w k)) ^ 2) +
        ((q : ℝ) / h) * D.Fform w := by
      have hp := hdel_i (fun u => w u.1) 1 (fun u => hw_nn u.1) (by norm_num)
      have hres : ∑ u : {v : V // v ∈ Finset.univ.erase i},
          (max 0 (1 - (q : ℝ) * (D.induce (Finset.univ.erase i)).outSum (fun v => w v.1) u)) ^ 2 =
          ∑ k ∈ Finset.univ.erase i, (max 0 (1 - (q : ℝ) * D.outSum w k)) ^ 2 := by
        have hstep : ∀ u : {v : V // v ∈ Finset.univ.erase i},
            (D.induce (Finset.univ.erase i)).outSum (fun v => w v.1) u = D.outSum w u.1 := fun u => by
          have hwi : w i = 0 := by simp [w]
          dsimp only [outSum, out, induce]
          have hsub : ∑ j ∈ Finset.univ.filter (fun j : {v : V // v ∈ Finset.univ.erase i} => D.adj u.1 j.1), w j.1 =
              ∑ a ∈ (Finset.univ.filter (fun j : V => D.adj u.1 j)).erase i, w a :=
            Finset.sum_bij (fun j _ => j.1)
              (fun j hj => Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase j.2,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩)
              (fun _ _ _ _ heq => Subtype.ext heq)
              (fun a ha => ⟨⟨a, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha, Finset.mem_univ _⟩⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2, rfl⟩)
              (fun _ _ => rfl)
          convert hsub.trans ?_ using 1
          · exact Finset.sum_congr (by ext j; simp [Finset.mem_filter]) fun _ _ => rfl
          · by_cases hi_mem : i ∈ Finset.univ.filter (fun j : V => D.adj u.1 j)
            · rw [Finset.sum_erase_eq_sub hi_mem, hwi, sub_zero]
            · rw [Finset.erase_eq_of_notMem hi_mem]
        simp_rw [hstep]
        exact Finset.sum_coe_sort (Finset.univ.erase i)
          (fun k => (max 0 (1 - (q : ℝ) * D.outSum w k)) ^ 2)
      have hF_eq : (D.induce (Finset.univ.erase i)).Fform (fun v => w v.1) = D.Fform w := by
        have hwi : w i = 0 := by simp [w]
        dsimp only [Fform, gapSum, gapSet, induce]
        have hinner : ∀ u : {v : V // v ∈ Finset.univ.erase i},
            ∑ j ∈ Finset.univ.filter (fun j : {v : V // v ∈ Finset.univ.erase i} =>
              u.1 ≠ j.1 ∧ ¬ D.adj u.1 j.1 ∧ ¬ D.adj j.1 u.1), w j.1 =
            ∑ a ∈ Finset.univ.filter (fun j : V => u.1 ≠ j ∧ ¬ D.adj u.1 j ∧ ¬ D.adj j u.1), w a := fun u => by
          have hsub : ∑ j ∈ Finset.univ.filter (fun j : {v : V // v ∈ Finset.univ.erase i} =>
                u.1 ≠ j.1 ∧ ¬ D.adj u.1 j.1 ∧ ¬ D.adj j.1 u.1), w j.1 =
              ∑ a ∈ (Finset.univ.filter (fun j : V => u.1 ≠ j ∧ ¬ D.adj u.1 j ∧ ¬ D.adj j u.1)).erase i, w a :=
            Finset.sum_bij (fun j _ => j.1)
              (fun j hj => Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase j.2,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩)
              (fun _ _ _ _ heq => Subtype.ext heq)
              (fun a ha => ⟨⟨a, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha, Finset.mem_univ _⟩⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2, rfl⟩)
              (fun _ _ => rfl)
          rw [hsub]
          by_cases hi_mem : i ∈ Finset.univ.filter (fun j : V => u.1 ≠ j ∧ ¬ D.adj u.1 j ∧ ¬ D.adj j u.1)
          · rw [Finset.sum_erase_eq_sub hi_mem, hwi, sub_zero]
          · rw [Finset.erase_eq_of_notMem hi_mem]
        have houter : ∑ u : {v : V // v ∈ Finset.univ.erase i}, w u.1 *
              ∑ j ∈ Finset.univ.filter (fun j : {v : V // v ∈ Finset.univ.erase i} =>
                u.1 ≠ j.1 ∧ ¬ D.adj u.1 j.1 ∧ ¬ D.adj j.1 u.1), w j.1 =
            ∑ k ∈ Finset.univ.erase i, w k *
              ∑ a ∈ Finset.univ.filter (fun j : V => k ≠ j ∧ ¬ D.adj k j ∧ ¬ D.adj j k), w a := by
          refine Finset.sum_bij (fun u _ => u.1)
            (fun u _ => u.2)
            (fun _ _ _ _ heq => Subtype.ext heq)
            (fun k hk => ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
            (fun u _ => congrArg (w u.1 * ·) (hinner u))
        convert houter.trans ?_ using 1
        · exact Finset.sum_congr rfl fun u _ => by congr 2; ext j; simp [Finset.mem_filter]
        · rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hwi, zero_mul, sub_zero]
      dsimp only [OrientedDigraph.Vval] at hp
      rw [hres, hF_eq] at hp; simpa [h] using hp
    set Rset : Finset V := (Finset.univ.erase i).erase j
    -- Upper bound each clipped square on `V \ {i}`: retain clipping at `j`, ordinary square on `V \ {i, j}`!
    have hsq_le : ∑ k ∈ Finset.univ.erase i, (max 0 (1 - (q : ℝ) * D.outSum w k)) ^ 2 ≤
        (max 0 ((q : ℝ) * ν i * (if D.adj j i then 1 else 0) - b)) ^ 2 +
        ∑ k ∈ Rset,
          (ν k + (q : ℝ) * (if D.adj k i then ν i else 0) - (q : ℝ) * (if D.adj k j then s else 0)) ^ 2 := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
      refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
      · have hj_val : 1 - (q : ℝ) * D.outSum w j =
            (q : ℝ) * ν i * (if D.adj j i then 1 else 0) - b := by
          rw [hAw j, ite_eq_right (D.loopless j), add_zero]
          dsimp only [b, outSum]; split_ifs <;> ring
        rw [hj_val]
      · have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hk_val : 1 - (q : ℝ) * D.outSum w k =
            ν k + (q : ℝ) * (if D.adj k i then ν i else 0) - (q : ℝ) * (if D.adj k j then s else 0) := by
          rw [hAw k]; linarith [hBν k hkj]
        rw [hk_val]
        by_cases h0 : 0 ≤ ν k + (q : ℝ) * (if D.adj k i then ν i else 0) - (q : ℝ) * (if D.adj k j then s else 0)
        · rw [max_eq_right h0]
        · rw [max_eq_left (by linarith), zero_pow (by norm_num)]; exact sq_nonneg _
    -- Compute the `k ∈ V \ {i, j}` square sum cleanly!
    have hsum_k : ∑ k ∈ Rset,
        (ν k + (q : ℝ) * (if D.adj k i then ν i else 0) - (q : ℝ) * (if D.adj k j then s else 0)) ^ 2 =
        (∑ k ∈ Finset.univ.erase j, (ν k) ^ 2) - (ν i) ^ 2 +
        2 * (q : ℝ) * ν i * D.inSum ν i +
        (q : ℝ) ^ 2 * di * (ν i) ^ 2 -
        2 * (q : ℝ) * s * ((∑ k ∈ D.inn j, ν k) - (if D.adj i j then ν i else 0)) -
        2 * (q : ℝ) ^ 2 * s * ν i * ((D.inn j ∩ IiY).card : ℝ) +
        lead * s ^ 2 := by
      have hterm : ∀ k ∈ Rset,
          (ν k + (q : ℝ) * (if D.adj k i then ν i else 0) - (q : ℝ) * (if D.adj k j then s else 0)) ^ 2 =
          (ν k) ^ 2 + 2 * (q : ℝ) * ν i * (if D.adj k i then ν k else 0) +
          (q : ℝ) ^ 2 * (ν i) ^ 2 * (if D.adj k i then 1 else 0) -
          2 * (q : ℝ) * s * (if D.adj k j then ν k else 0) -
          2 * (q : ℝ) ^ 2 * s * ν i * (if D.adj k j ∧ D.adj k i then 1 else 0) +
          (q : ℝ) ^ 2 * s ^ 2 * (if D.adj k j then 1 else 0) := by
        intro k _; by_cases h1 : D.adj k i <;> by_cases h2 : D.adj k j <;> simp [h1, h2] <;> ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hR_eq : Rset = (Finset.univ.erase j).erase i := by
        ext k; simp [Rset, Finset.mem_erase, and_comm]
      have h0' : ∑ k ∈ Rset, (ν k) ^ 2 = (∑ k ∈ Finset.univ.erase j, (ν k) ^ 2) - (ν i) ^ 2 := by
        rw [hR_eq]
        exact Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have h1' : ∑ k ∈ Rset, (if D.adj k i then ν k else 0) = D.inSum ν i := by
        rw [hR_eq, Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
          ite_eq_right (D.loopless i), sub_zero,
          Finset.sum_erase_eq_sub (Finset.mem_univ j), hν_j, ite_self, sub_zero]
        dsimp only [inSum, inn]; rw [Finset.sum_filter]
      have h2' : ∑ k ∈ Rset, (if D.adj k i then (1 : ℝ) else 0) = di := by
        rw [hR_eq, Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
          ite_eq_right (D.loopless i), sub_zero]
        dsimp only [di, IiY, inn]; rw [← Finset.sum_filter]
        have : (Finset.univ.erase j).filter (fun k => D.adj k i) =
            (Finset.univ.filter (fun k => D.adj k i)).erase j := by
          ext k; simp [Finset.mem_erase, and_comm]
        rw [this]; simp
      have h3' : ∑ k ∈ Rset, (if D.adj k j then ν k else 0) =
          (∑ k ∈ D.inn j, ν k) - (if D.adj i j then ν i else 0) := by
        rw [hR_eq, Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ j), ite_eq_right (D.loopless j), sub_zero]
        dsimp only [inn]; rw [Finset.sum_filter]
      have h4' : ∑ k ∈ Rset, (if D.adj k j ∧ D.adj k i then (1 : ℝ) else 0) =
          ((D.inn j ∩ IiY).card : ℝ) := by
        rw [hR_eq, Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
          show (if D.adj i j ∧ D.adj i i then (1 : ℝ) else 0) = 0 by simp [D.loopless i], sub_zero,
          ← Finset.sum_filter]
        have : (Finset.univ.erase j).filter (fun k => D.adj k j ∧ D.adj k i) = D.inn j ∩ IiY := by
          ext k; simp [inn, IiY, Finset.mem_erase, Finset.mem_inter]; tauto
        rw [this]; simp
      have h5' : ∑ k ∈ Rset, (if D.adj k j then (1 : ℝ) else 0) =
          ((D.inn j).card : ℝ) - (if D.adj i j then 1 else 0) := by
        rw [hR_eq, Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ j), ite_eq_right (D.loopless j), sub_zero,
          ← Finset.sum_filter]
        simp [inn]
      rw [h0', h1', h2', h3', h4', h5']
      dsimp only [lead]; ring
    have hF_exp : ((q : ℝ) / h) * D.Fform w =
        ((q : ℝ) / h) * D.Fform ν - 2 * ((q : ℝ) / h) * ν i * D.gapSum ν i +
        2 * ((q : ℝ) / h) * s * D.gapSum ν j -
        2 * ((q : ℝ) / h) * s * ν i * (if i ∈ D.gapSet j then 1 else 0) := by
      have hF_eq : ∀ u : V → ℝ, D.Fform u = dotProduct u (D.F *ᵥ u) := D.F_form_eq_dot
      rw [hF_eq, hF_eq]
      let ei : V → ℝ := fun k => if k = i then ν i else 0
      let ej : V → ℝ := fun k => if k = j then s else 0
      have hw_v : w = ν - ei + ej := funext hw_eq
      have hFii : dotProduct ei (D.F *ᵥ ei) = 0 := by
        simp [dotProduct, ei, D.F_mulVec, gapSum, gapSet]
        exact Finset.sum_eq_zero fun x _ => by by_cases hx : x = i <;> simp [hx]
      have hFjj : dotProduct ej (D.F *ᵥ ej) = 0 := by
        simp [dotProduct, ej, D.F_mulVec, gapSum, gapSet]
        exact Finset.sum_eq_zero fun x _ => by by_cases hx : x = j <;> simp [hx]
      have hFij : dotProduct ei (D.F *ᵥ ej) = ν i * s * (if i ∈ D.gapSet j then 1 else 0) := by
        simp only [dotProduct, ei, ej, D.F_mulVec, gapSum, gapSet, Finset.sum_filter]
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq' Finset.univ i]; simp only [Finset.mem_univ, ↓reduceIte]
        have hinner : ∑ a : V, (if i ≠ a ∧ ¬ D.adj i a ∧ ¬ D.adj a i then if a = j then s else 0 else 0) =
            if i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i then s else 0 := by
          calc ∑ a : V, (if i ≠ a ∧ ¬ D.adj i a ∧ ¬ D.adj a i then if a = j then s else 0 else 0)
              = ∑ a : V, (if a = j then (if i ≠ a ∧ ¬ D.adj i a ∧ ¬ D.adj a i then s else 0) else 0) :=
                Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
            _ = _ := by simp [Finset.sum_ite_eq']
        rw [hinner]
        have hgap_iff : (i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i) ↔ (i ∈ D.gapSet j) := by
          simp [gapSet, ne_comm, and_comm]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hgap_iff2 : (i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i) ↔ (j ≠ i ∧ ¬ D.adj j i ∧ ¬ D.adj i j) := by
          tauto
        by_cases hg : i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i
        · rw [ite_eq_left hg, ite_eq_left (hgap_iff2.mp hg)]; ring
        · rw [ite_eq_right hg, ite_eq_right (mt hgap_iff2.mpr hg)]; ring
      have hFνi : dotProduct ei (D.F *ᵥ ν) = ν i * D.gapSum ν i := by
        simp [dotProduct, ei, D.F_mulVec]
      have hFνj : dotProduct ej (D.F *ᵥ ν) = s * D.gapSum ν j := by
        simp [dotProduct, ej, D.F_mulVec]
      rw [hw_v, Matrix.mulVec_add, Matrix.mulVec_sub,
        add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
        dotProduct_add, dotProduct_sub, dotProduct_add, dotProduct_sub,
        D.F_dot_symm ν ei, D.F_dot_symm ν ej, D.F_dot_symm ej ei,
        hFii, hFjj, hFij, hFνi, hFνj]
      ring
    -- Use `F ν = h Aᵀ ν` on `Y` (since `B_Y ν = B_Yᵀ ν = 1`!)
    have hstat_Y : ∀ k, k ≠ j → D.gapSum ν k = h * D.inSum ν k := by
      intro k hkj
      have h1' : ν k + D.outSum ν k + D.inSum ν k + D.gapSum ν k = 1 := by
        have htot : ∑ u : V, ν u = 1 := hν_sum
        calc ν k + D.outSum ν k + D.inSum ν k + D.gapSum ν k
            = ∑ u : V, ((if u = k then ν u else 0) + (if D.adj k u then ν u else 0) +
                (if D.adj u k then ν u else 0) + (if u ∈ D.gapSet k then ν u else 0)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                outSum, out, inSum, inn, gapSum, Finset.sum_filter, Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ u : V, ν u := Finset.sum_congr rfl fun u _ => by
              by_cases huk : u = k
              · subst huk; simp [D.loopless, gapSet]
              · by_cases h1 : D.adj k u
                · simp [huk, h1, D.oriented k u h1, gapSet]
                · by_cases h2 : D.adj u k
                  · simp [huk, h1, h2, gapSet]
                  · simp [huk, h1, h2, gapSet, Ne.symm huk]
          _ = 1 := htot
      have ho := hBν k hkj
      have hi := hBTν k hkj
      have hio : D.outSum ν k = D.inSum ν k := by nlinarith [hq_pos, ho, hi]
      dsimp only [h]; linarith
    have hgap_j : D.gapSum ν j = 1 - (∑ k ∈ D.inn j, ν k) - (∑ k ∈ D.out j, ν k) := by
      have htot : ∑ u : V, ν u = 1 := hν_sum
      have : ν j + (∑ k ∈ D.out j, ν k) + (∑ k ∈ D.inn j, ν k) + D.gapSum ν j = 1 := by
        calc _ = ∑ u : V, ((if u = j then ν u else 0) + (if D.adj j u then ν u else 0) +
                (if D.adj u j then ν u else 0) + (if u ∈ D.gapSet j then ν u else 0)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                out, inn, gapSum, Finset.sum_filter, Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ u : V, ν u := Finset.sum_congr rfl fun u _ => by
              by_cases huj : u = j
              · subst huj; simp [D.loopless, gapSet]
              · by_cases h1 : D.adj j u
                · simp [huj, h1, D.oriented j u h1, gapSet]
                · by_cases h2 : D.adj u j
                  · simp [huj, h1, h2, gapSet]
                  · simp [huj, h1, h2, gapSet, Ne.symm huj]
          _ = 1 := htot
      rw [hν_j] at this; linarith
    have hVν : (∑ k ∈ Finset.univ.erase j, (ν k) ^ 2) + ((q : ℝ) / h) * D.Fform ν = 1 := by
      have hFν : D.Fform ν = h * ∑ k ∈ Finset.univ.erase j, ν k * D.inSum ν k := by
        dsimp only [Fform]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hν_j, zero_mul, zero_add,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [hstat_Y k (Finset.ne_of_mem_erase hk)]; ring
      have hswap : ∑ k ∈ Finset.univ.erase j, ν k * D.inSum ν k =
          ∑ k ∈ Finset.univ.erase j, ν k * D.outSum ν k := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), hν_j, zero_mul, sub_zero,
          Finset.sum_erase_eq_sub (Finset.mem_univ j), hν_j, zero_mul, sub_zero]
        simp only [inSum, outSum, inn, out, Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hFν, hswap, ← mul_assoc, show (q : ℝ) / h * h = (q : ℝ) by field_simp [hh_pos.ne'],
        Finset.mul_sum, ← Finset.sum_add_distrib]
      calc ∑ k ∈ Finset.univ.erase j, ((ν k) ^ 2 + (q : ℝ) * (ν k * D.outSum ν k))
          = ∑ k ∈ Finset.univ.erase j, ν k * (ν k + (q : ℝ) * D.outSum ν k) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ Finset.univ.erase j, ν k :=
            Finset.sum_congr rfl fun k hk => by rw [hBν k (Finset.ne_of_mem_erase hk), mul_one]
        _ = 1 := by rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), hν_j, sub_zero, hν_sum]
    have hstat_i := hstat_Y i hij
    have hcancel_i : 2 * (q : ℝ) * ν i * D.inSum ν i - 2 * ((q : ℝ) / h) * ν i * D.gapSum ν i = 0 := by
      rw [hstat_i]; field_simp [hh_pos.ne']; ring
    have hcoef_s : -2 * (q : ℝ) * (∑ k ∈ D.inn j, ν k) + 2 * ((q : ℝ) / h) * D.gapSum ν j =
        -2 * ((b + ((q : ℝ) - 1) * a) / h) := by
      rw [hgap_j]; dsimp only [a, b, h]
      have hq2 : (q : ℝ) - 2 ≠ 0 := hh_pos.ne'
      field_simp [hq2]; ring
    have hcoef_sv : 2 * (q : ℝ) * s * (if D.adj i j then ν i else 0) -
        2 * (q : ℝ) ^ 2 * s * ν i * ((D.inn j ∩ IiY).card : ℝ) -
        2 * ((q : ℝ) / h) * s * ν i * (if i ∈ D.gapSet j then 1 else 0) =
        -2 * s * ((q : ℝ) * ν i * ((q : ℝ) * ((D.inn j ∩ IiY).card : ℝ) -
          (if D.adj i j then 1 else 0) + (if i ∈ D.gapSet j then 1 else 0) / h)) := by
      split_ifs <;> ring
    dsimp only [Ei, Ci]
    linarith [hV_del, hsq_le, hsum_k, hF_exp, hVν, hcancel_i, hcoef_sv,
      show s * (-2 * (q : ℝ) * (∑ k ∈ D.inn j, ν k) + 2 * ((q : ℝ) / h) * D.gapSum ν j) =
        -2 * s * ((b + ((q : ℝ) - 1) * a) / h) by rw [hcoef_s]; ring]
  have hEi_nn : 0 ≤ Ei := by have := hquad 0 le_rfl; linarith
  have hlead_nn : 0 ≤ lead := by
    have hle : (if D.adj i j then 1 else 0 : ℝ) ≤ (D.inn j).card := by
      split_ifs with h
      · have : i ∈ D.inn j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact_mod_cast Finset.one_le_card.mpr ⟨i, this⟩
      · exact Nat.cast_nonneg _
    exact mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨hEi_nn, ?_⟩
  by_cases hC0 : Ci ≤ 0
  · rw [max_eq_left hC0]; norm_num; exact mul_nonneg hlead_nn hEi_nn
  · push Not at hC0; rw [max_eq_right hC0.le]
    by_cases hl0 : lead = 0
    · -- If `lead = 0`, `E_i - 2 s C_i ≥ 0` for all `s ≥ 0` contradicts `C_i > 0`!
      have := hquad ((Ei + 1) / (2 * Ci)) (div_nonneg (by linarith) (by linarith))
      rw [hl0, zero_mul, add_zero] at this
      have : 2 * ((Ei + 1) / (2 * Ci)) * Ci = Ei + 1 := by field_simp [hC0.ne']
      linarith
    · have hl_pos : 0 < lead := lt_of_le_of_ne hlead_nn (Ne.symm hl0)
      have := hquad (Ci / lead) (div_nonneg hC0.le hl_pos.le)
      have hopt : -2 * (Ci / lead) * Ci + lead * (Ci / lead) ^ 2 = -(Ci ^ 2 / lead) := by
        field_simp [hl_pos.ne']; ring
      rw [show Ei - 2 * (Ci / lead) * Ci + lead * (Ci / lead) ^ 2 =
        Ei + (-2 * (Ci / lead) * Ci + lead * (Ci / lead) ^ 2) by ring, hopt] at this
      have := (div_le_iff₀ hl_pos).mp (by linarith : Ci ^ 2 / lead ≤ Ei)
      linarith

/-- A **tight `κ_G = d` regular `q`-free digraph** of order `b = q d + 1`. -/
structure TightKappaBase (q : ℕ) where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  D : OrientedDigraph V
  d : ℕ
  hd_pos : 0 < d
  hq_free : D.QFree q
  hcard : Fintype.card V = q * d + 1
  hout_reg : ∀ i : V, (D.out i).card = d
  hin_reg : ∀ i : V, (D.inn i).card = d
  hkappa : ∀ S : Finset V, S.Nonempty → D.closedOut S ≠ Finset.univ →
    S.card + d ≤ (D.closedOut S).card

attribute [instance] TightKappaBase.fintypeV TightKappaBase.decEqV

/-- **Heterogeneous substitution tree of tight `κ_G = d` regular `q`-free digraphs**
(Turn 28 §5 Theorem!). Widths, depths, and children may all differ arbitrarily. -/
inductive TightKappaTree (q : ℕ) : Type 1
  | leaf : TightKappaTree q
  | node : (base : TightKappaBase q) → (base.V → TightKappaTree q) → TightKappaTree q

attribute [instance] TightKappaBase.fintypeV TightKappaBase.decEqV

namespace TightKappaTree

/-- Vertex type of a `TightKappaTree q`. -/
def Vert {q : ℕ} : TightKappaTree q → Type
  | leaf => PUnit
  | node B ch => Σ u : B.V, (ch u).Vert

/-- Canonical `Fintype` instance on `TightKappaTree.Vert`. -/
noncomputable instance instFintypeVert {q : ℕ} : (T : TightKappaTree q) → Fintype T.Vert
  | leaf => inferInstanceAs (Fintype PUnit)
  | node B ch =>
    letI := fun u => instFintypeVert (ch u)
    inferInstanceAs (Fintype (Σ u : B.V, (ch u).Vert))

/-- Canonical `DecidableEq` instance on `TightKappaTree.Vert`. -/
noncomputable instance instDecEqVert {q : ℕ} : (T : TightKappaTree q) → DecidableEq T.Vert
  | leaf => inferInstanceAs (DecidableEq PUnit)
  | node B ch =>
    letI := fun u => instDecEqVert (ch u)
    inferInstanceAs (DecidableEq (Σ u : B.V, (ch u).Vert))

/-- Induced digraph on a `TightKappaTree q` (complete substitution joins!). -/
noncomputable def toDigraph {q : ℕ} : (T : TightKappaTree q) →
    OrientedDigraph T.Vert
  | leaf =>
    { adj := fun _ _ => False
      decAdj := fun _ _ => isFalse id
      loopless := fun _ => id
      oriented := fun _ _ h => False.elim h }
  | node B ch =>
    { adj := fun x y =>
        B.D.adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (ch x.1).toDigraph.adj x.2 (h ▸ y.2)
      decAdj := fun _ _ => Classical.dec _
      loopless := fun x => by
        rintro (h | ⟨_, h⟩)
        · exact B.D.loopless x.1 h
        · exact (ch x.1).toDigraph.loopless x.2 h
      oriented := fun x y hxy hyx => by
        cases x with | mk x1 x2 =>
        cases y with | mk y1 y2 =>
        dsimp only at hxy hyx
        rcases hxy with h1 | ⟨rfl, h1⟩ <;> rcases hyx with h2 | ⟨heq, h2⟩
        · exact B.D.oriented x1 y1 h1 h2
        · subst heq; exact B.D.loopless y1 h1
        · exact B.D.loopless x1 h2
        · exact (ch x1).toDigraph.oriented x2 y2 h1 h2 }

/-- Unique balanced probability law `ν` on a `TightKappaTree q` (`1 / b` per child, recursive). -/
noncomputable def balancedProb {q : ℕ} : (T : TightKappaTree q) → T.Vert → ℝ
  | leaf, _ => 1
  | node B ch, x => (1 / (Fintype.card B.V : ℝ)) * (ch x.1).balancedProb x.2

lemma vert_nonempty {q : ℕ} (T : TightKappaTree q) : Nonempty T.Vert := by
  induction T with
  | leaf => exact ⟨PUnit.unit⟩
  | node B ch ih =>
    have hne : Nonempty B.V := Fintype.card_pos_iff.mp (by rw [B.hcard]; omega)
    obtain ⟨u⟩ := hne
    exact ⟨⟨u, Classical.choice (ih u)⟩⟩

lemma balancedProb_pos {q : ℕ} (T : TightKappaTree q) (x : T.Vert) :
    0 < T.balancedProb x := by
  induction T with
  | leaf => simp [balancedProb]
  | node B ch ih =>
    have hb_pos : (0 : ℝ) < Fintype.card B.V := by
      have : 0 < Fintype.card B.V := by rw [B.hcard]; omega
      exact_mod_cast this
    exact mul_pos (div_pos one_pos hb_pos) (ih x.1 x.2)

lemma balancedProb_sum {q : ℕ} (T : TightKappaTree q) :
    letI := T.instFintypeVert
    ∑ x : T.Vert, T.balancedProb x = 1 := by
  induction T with
  | leaf =>
    change ∑ _ : PUnit, (1 : ℝ) = 1
    simp
  | node B ch ih =>
    let : ∀ u, Fintype (ch u).Vert := fun u => (ch u).instFintypeVert
    have hb_pos : (0 : ℝ) < Fintype.card B.V := by
      have : 0 < Fintype.card B.V := by rw [B.hcard]; omega
      exact_mod_cast this
    change ∑ x : Σ u : B.V, (ch u).Vert, (1 / (Fintype.card B.V : ℝ)) * (ch x.1).balancedProb x.2 = 1
    rw [Fintype.sum_sigma]
    have hsum1 : ∑ u : B.V, ∑ v : (ch u).Vert, (1 / (Fintype.card B.V : ℝ)) * (ch u).balancedProb v =
        ∑ _u : B.V, (1 / (Fintype.card B.V : ℝ)) :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, ih u, mul_one]
    rw [hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hb_pos.ne'

/-- **Separation helper (Turn 28 §5):** In any `TightKappaBase q` (`q ≥ 3`), two disjoint
nonempty child sets `A, B0` with no path of length `1..q-2` from `A` to `B0` satisfy
`|A| + |B0| ≤ 2 d + 1`. -/
lemma base_sep_card_le {q : ℕ} (hq : 3 ≤ q) (B : TightKappaBase q)
    (A B0 : Finset B.V) (hA : A.Nonempty) (hB0 : B0.Nonempty)
    (hdisj : Disjoint A B0)
    (hsep : ∀ k, 1 ≤ k → k ≤ q - 2 → ∀ a ∈ A, ∀ b ∈ B0, ¬ B.D.HasWalk k a b) :
    A.card + B0.card ≤ 2 * B.d + 1 := by
  have hiter : ∀ k : ℕ, k ≤ q - 2 →
      Disjoint (B.D.closedOut^[k] A) B0 ∧
      min (Fintype.card B.V) (A.card + k * B.d) ≤ (B.D.closedOut^[k] A).card := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, zero_mul, add_zero]
      exact ⟨hdisj, min_le_right _ _⟩
    | succ k ih =>
      obtain ⟨hd_prev, hcard_prev⟩ := ih (by omega)
      set Sk := B.D.closedOut^[k] A
      set Sk1 := B.D.closedOut Sk
      have hsub_iter : ∀ u ∈ Sk, ∃ a ∈ A, ∃ r ≤ k, B.D.HasWalk r a u := by
        have hgen : ∀ m : ℕ, ∀ u ∈ B.D.closedOut^[m] A, ∃ a ∈ A, ∃ r ≤ m, B.D.HasWalk r a u := by
          intro m; induction m with
          | zero => intro u hu; exact ⟨u, hu, 0, le_rfl, rfl⟩
          | succ m ihm =>
            intro u hu
            rw [Function.iterate_succ_apply'] at hu
            rcases Finset.mem_union.mp hu with h1 | h2
            · obtain ⟨a, ha, r, hr, hw⟩ := ihm u h1; exact ⟨a, ha, r, by omega, hw⟩
            · obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp h2
              obtain ⟨a, ha, r, hr, hw⟩ := ihm v hv
              have hws : ∀ r' x y z, B.D.HasWalk r' x y → B.D.adj y z → B.D.HasWalk (r' + 1) x z := by
                intro r'; induction r' with
                | zero => intro x y z h1 h2; subst h1; exact ⟨z, h2, rfl⟩
                | succ r' ihr => intro x y z ⟨w, h1, h2⟩ h3; exact ⟨w, h1, ihr w y z h2 h3⟩
              exact ⟨a, ha, r + 1, by omega, hws r a v u hw (Finset.mem_filter.mp hvu).2⟩
        exact hgen k
      have hd_next : Disjoint Sk1 B0 := by
        refine Finset.disjoint_left.mpr fun b hb1 hb0 => ?_
        rcases Finset.mem_union.mp hb1 with hmem | hbi
        · exact Finset.disjoint_left.mp hd_prev hmem hb0
        · obtain ⟨u, hu, hub⟩ := Finset.mem_biUnion.mp hbi
          obtain ⟨a, ha, r, hr, hw⟩ := hsub_iter u hu
          have hadj : B.D.adj u b := (Finset.mem_filter.mp hub).2
          have hwalk_succ : ∀ r' x y z, B.D.HasWalk r' x y → B.D.adj y z → B.D.HasWalk (r' + 1) x z := by
            intro r'; induction r' with
            | zero => intro x y z h1 h2; subst h1; exact ⟨z, h2, rfl⟩
            | succ r' ihr =>
              intro x y z ⟨w, hw1, hw2⟩ h2; exact ⟨w, hw1, ihr w y z hw2 h2⟩
          exact hsep (r + 1) (by omega) (by omega) a ha b hb0 (hwalk_succ r a u b hw hadj)
      have hne_univ : Sk1 ≠ Finset.univ := fun heq => by
        obtain ⟨b, hb⟩ := hB0
        exact Finset.disjoint_left.mp hd_next (heq ▸ Finset.mem_univ b) hb
      have hSk_ne_univ : Sk ≠ Finset.univ := fun heq =>
        hne_univ (Finset.eq_univ_iff_forall.mpr fun v => Finset.mem_union_left _ (heq ▸ Finset.mem_univ v))
      have hSk_ne : Sk.Nonempty := by
        have : ∀ m, A ⊆ B.D.closedOut^[m] A := fun m => by
          induction m with
          | zero => exact Subset.rfl
          | succ m ihm =>
            exact Subset.trans ihm (by
              rw [Function.iterate_succ_apply']
              exact Finset.subset_union_left)
        exact hA.mono (this k)
      have hkap := B.hkappa Sk hSk_ne hne_univ
      have hle_card : Sk.card ≤ Fintype.card B.V := Finset.card_le_univ Sk
      have hmin_eq : A.card + k * B.d ≤ Sk.card := by
        by_contra hc; push Not at hc
        have : Sk.card = Fintype.card B.V := by
          have h1 : Fintype.card B.V = min (Fintype.card B.V) (A.card + k * B.d) :=
            (min_eq_left (by omega)).symm
          omega
        exact hSk_ne_univ (Finset.eq_univ_of_card Sk this)
      refine ⟨by rw [Function.iterate_succ_apply']; exact hd_next, ?_⟩
      rw [Function.iterate_succ_apply']
      exact le_trans (min_le_right _ _) (by linarith [hkap, hmin_eq])
  obtain ⟨hd, hcard⟩ := hiter (q - 2) le_rfl
  have hdisj_card : (B.D.closedOut^[q - 2] A).card + B0.card ≤ Fintype.card B.V := by
    have := Finset.card_union_of_disjoint hd
    have hle := Finset.card_le_univ (B.D.closedOut^[q - 2] A ∪ B0)
    omega
  have hmin_le : A.card + (q - 2) * B.d ≤ (B.D.closedOut^[q - 2] A).card := by
    by_contra hc; push Not at hc
    have h1 : (B.D.closedOut^[q - 2] A).card = Fintype.card B.V := by
      have : Fintype.card B.V ≤ (B.D.closedOut^[q - 2] A).card := by
        have := min_eq_left (show Fintype.card B.V ≤ A.card + (q - 2) * B.d by omega)
        omega
      exact le_antisymm (Finset.card_le_univ _) this
    have : B0.card = 0 := by omega
    exact hB0.ne_empty (Finset.card_eq_zero.mp this)
  have hb := B.hcard
  have hmul : (q - 2) * B.d + 2 * B.d = q * B.d := by
    have : (q - 2) + 2 = q := by omega
    calc (q - 2) * B.d + 2 * B.d = ((q - 2) + 2) * B.d := (add_mul _ _ _).symm
      _ = q * B.d := by rw [this]
  omega

open Classical in
/-- **Theorem 7 — Turn 28 §5 Theorem: No Heavy Separated Pair in ANY `TightKappaTree q`!**
For every `q ≥ 3` and every heterogeneous substitution tree `T : TightKappaTree q`,
there are NO disjoint sets `O, I` of leaves with `q ν(O) > 1`, `q ν(I) > 1`, and no directed
walk of length `1..q-2` from `O` to `I`!
Hence NO pure CH minimum whose balanced deletion belongs to `TightKappaTree q` can have `H_{jj} = 0`! -/
theorem zero_diag_excluded_for_tight_kappa_trees {q : ℕ} (hq : 3 ≤ q) (T : TightKappaTree q) :
    letI := T.instFintypeVert
    letI := T.instDecEqVert
    ∀ (O I : Finset T.Vert),
      Disjoint O I →
      (∀ k, 1 ≤ k → k ≤ q - 2 → ∀ a ∈ O, ∀ b ∈ I, ¬ T.toDigraph.HasWalk k a b) →
      ¬ (1 < (q : ℝ) * (∑ x ∈ O, T.balancedProb x) ∧ 1 < (q : ℝ) * (∑ x ∈ I, T.balancedProb x)) := by
  -- First prove the auxiliary combined-mass bound: `ν(O) + ν(I) ≤ 3 / (q + 1)`!
  have hcomb : ∀ (U : TightKappaTree q),
      letI := U.instFintypeVert
      letI := U.instDecEqVert
      ∀ (O I : Finset U.Vert), O.Nonempty → I.Nonempty → Disjoint O I →
        (∀ k, 1 ≤ k → k ≤ q - 2 → ∀ a ∈ O, ∀ b ∈ I, ¬ U.toDigraph.HasWalk k a b) →
        (∑ x ∈ O, U.balancedProb x) + (∑ x ∈ I, U.balancedProb x) ≤ 3 / ((q : ℝ) + 1) := by
    intro U
    induction U with
    | leaf =>
      intro O I hO hI hdisj _
      obtain ⟨⟨⟩, ha⟩ := hO
      obtain ⟨⟨⟩, hb⟩ := hI
      exact absurd hb (Finset.disjoint_left.mp hdisj ha)
    | node B ch ih =>
      let : ∀ u, Fintype (ch u).Vert := fun u => (ch u).instFintypeVert
      let : ∀ u, DecidableEq (ch u).Vert := fun u => (ch u).instDecEqVert
      intro O I hO hI hdisj hsep
      set S : Finset B.V := O.image Sigma.fst
      set Tset : Finset B.V := I.image Sigma.fst
      set b : ℝ := (Fintype.card B.V : ℝ)
      have hb_pos : 0 < b := by
        dsimp only [b]; exact_mod_cast (show 0 < Fintype.card B.V by rw [B.hcard]; omega)
      have hb_eq : b = (q : ℝ) * (B.d : ℝ) + 1 := by dsimp only [b]; exact_mod_cast B.hcard
      by_cases hsingle : (S ∪ Tset).card ≤ 1
      · -- All of `O ∪ I` lies in a single child `u`!
        obtain ⟨a0, ha0⟩ := hO
        have hu_eq : ∀ u ∈ S ∪ Tset, u = a0.1 := fun u hu => by
          have ha_mem : a0.1 ∈ S ∪ Tset := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha0)
          exact Finset.card_le_one.mp hsingle u hu a0.1 ha_mem
        set u := a0.1
        let Ou : Finset (ch u).Vert := Finset.univ.filter fun v => ⟨u, v⟩ ∈ O
        let Iu : Finset (ch u).Vert := Finset.univ.filter fun v => ⟨u, v⟩ ∈ I
        have hOu_ne : Ou.Nonempty := ⟨a0.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
        have hIu_ne : Iu.Nonempty := by
          obtain ⟨b0, hb0⟩ := hI
          have hbu : b0.1 = u := hu_eq b0.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb0))
          exact ⟨hbu ▸ b0.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            cases b0 with | mk bu bv => dsimp only at hbu; subst hbu; exact hb0⟩⟩
        have hdu : Disjoint Ou Iu := Finset.disjoint_left.mpr fun v h1 h2 =>
          Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hsu : ∀ k, 1 ≤ k → k ≤ q - 2 → ∀ v1 ∈ Ou, ∀ v2 ∈ Iu,
            ¬ (ch u).toDigraph.HasWalk k v1 v2 := fun k hk1 hk2 v1 hv1 v2 hv2 hw => by
          have hlift : ∀ k' (x y : (ch u).Vert), (ch u).toDigraph.HasWalk k' x y →
              (node B ch).toDigraph.HasWalk k' ⟨u, x⟩ ⟨u, y⟩ := by
            intro k'; induction k' with
            | zero => intro x y h; subst h; rfl
            | succ k' ihk =>
              intro x y ⟨w, h1, h2⟩
              exact ⟨⟨u, w⟩, Or.inr ⟨rfl, h1⟩, ihk w y h2⟩
          exact hsep k hk1 hk2 ⟨u, v1⟩ (Finset.mem_filter.mp hv1).2
            ⟨u, v2⟩ (Finset.mem_filter.mp hv2).2 (hlift k v1 v2 hw)
        have hsub_bd := ih u Ou Iu hOu_ne hIu_ne hdu hsu
        have hO_eq : ∑ x ∈ O, (node B ch).balancedProb x = (1 / b) * ∑ v ∈ Ou, (ch u).balancedProb v := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun x hx =>
            (hu_eq x.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))) ▸ x.2)
            (fun x hx => by
              cases x with | mk xu xv =>
              have h := hu_eq xu (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
              subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            (fun x1 hx1 x2 hx2 heq => by
              cases x1 with | mk x1u x1v =>
              cases x2 with | mk x2u x2v =>
              have h1 := hu_eq x1u (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx1))
              have h2 := hu_eq x2u (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx2))
              subst h1; subst h2; dsimp only at heq; subst heq; rfl)
            (fun v hv => ⟨⟨u, v⟩, (Finset.mem_filter.mp hv).2, rfl⟩)
            (fun x hx => by
              cases x with | mk xu xv =>
              have h := hu_eq xu (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
              subst h; rfl)
        have hI_eq : ∑ x ∈ I, (node B ch).balancedProb x = (1 / b) * ∑ v ∈ Iu, (ch u).balancedProb v := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun x hx =>
            (hu_eq x.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))) ▸ x.2)
            (fun x hx => by
              cases x with | mk xu xv =>
              have h := hu_eq xu (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
              subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            (fun x1 hx1 x2 hx2 heq => by
              cases x1 with | mk x1u x1v =>
              cases x2 with | mk x2u x2v =>
              have h1 := hu_eq x1u (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx1))
              have h2 := hu_eq x2u (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx2))
              subst h1; subst h2; dsimp only at heq; subst heq; rfl)
            (fun v hv => ⟨⟨u, v⟩, (Finset.mem_filter.mp hv).2, rfl⟩)
            (fun x hx => by
              cases x with | mk xu xv =>
              have h := hu_eq xu (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
              subst h; rfl)
        rw [hO_eq, hI_eq, ← mul_add]
        have h1b : 1 / b ≤ 1 := by
          rw [div_le_one hb_pos]
          have : (1 : ℝ) ≤ b := by dsimp only [b]; exact_mod_cast (show 1 ≤ Fintype.card B.V by rw [B.hcard]; omega)
          linarith
        calc (1 / b) * (∑ v ∈ Ou, (ch u).balancedProb v + ∑ v ∈ Iu, (ch u).balancedProb v)
            ≤ (1 / b) * (3 / ((q : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsub_bd (div_nonneg one_pos.le hb_pos.le)
          _ ≤ 1 * (3 / ((q : ℝ) + 1)) := mul_le_mul_of_nonneg_right h1b
                (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1))
          _ = 3 / ((q : ℝ) + 1) := one_mul _
      · -- At least 2 children touched: partition `S ∪ Tset = A ⊔ B0` with `A ⊆ S, B0 ⊆ Tset` nonempty!
        push Not at hsingle
        have hS_ne : S.Nonempty := hO.image _
        have hT_ne : Tset.Nonempty := hI.image _
        have hpart : ∃ A B0 : Finset B.V, A.Nonempty ∧ B0.Nonempty ∧ Disjoint A B0 ∧
            A ⊆ S ∧ B0 ⊆ Tset ∧ A ∪ B0 = S ∪ Tset := by
          by_cases hST : (S \ Tset).Nonempty
          · exact ⟨S \ Tset, Tset, hST, hT_ne, Finset.sdiff_disjoint,
              Finset.sdiff_subset, Subset.rfl, Finset.sdiff_union_self_eq_union⟩
          · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hST
            by_cases hTS : (Tset \ S).Nonempty
            · exact ⟨S, Tset \ S, hS_ne, hTS, Finset.disjoint_sdiff,
                Subset.rfl, Finset.sdiff_subset, Finset.union_sdiff_self_eq_union⟩
            · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hTS
              have heq : S = Tset := Finset.Subset.antisymm hST hTS
              obtain ⟨u, hu⟩ := hS_ne
              have hne2 : (S.erase u).Nonempty := by
                have := Finset.card_erase_of_mem hu
                have : 2 ≤ S.card := by rw [← heq, Finset.union_idempotent] at hsingle; exact hsingle
                exact Finset.card_pos.mp (by omega)
              exact ⟨{u}, S.erase u, Finset.singleton_nonempty u, hne2,
                Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u S),
                Finset.singleton_subset_iff.mpr hu, heq ▸ Finset.erase_subset u S,
                by rw [← heq, Finset.union_idempotent]; exact Finset.insert_erase hu⟩
        obtain ⟨A, B0, hA_ne, hB0_ne, hAB_disj, hAS, hB0T, hAB_eq⟩ := hpart
        have hAB_sep : ∀ k, 1 ≤ k → k ≤ q - 2 → ∀ u ∈ A, ∀ v ∈ B0, ¬ B.D.HasWalk k u v := by
          intro k hk1 hk2 u hu v hv hw
          obtain ⟨a, haO, rfl⟩ := Finset.mem_image.mp (hAS hu)
          obtain ⟨b', hbI, rfl⟩ := Finset.mem_image.mp (hB0T hv)
          -- Lift any length-`k` base walk between distinct children to the tree!
          have hlift : ∀ k' (x y : (node B ch).Vert), B.D.HasWalk k' x.1 y.1 →
              1 ≤ k' → (node B ch).toDigraph.HasWalk k' x y := by
            intro k'; induction k' with
            | zero => intro _ _ _ h; omega
            | succ k' ihk =>
              intro x y ⟨w, h1, h2⟩ _
              cases k' with
              | zero =>
                dsimp only [OrientedDigraph.HasWalk] at h2; subst h2
                exact ⟨y, Or.inl h1, rfl⟩
              | succ k'' =>
                obtain ⟨z⟩ := (ch w).vert_nonempty
                exact ⟨⟨w, z⟩, Or.inl h1, ihk ⟨w, z⟩ y h2 (by omega)⟩
          exact hsep k hk1 hk2 a haO b' hbI (hlift k a b' hw hk1)
        have hcard_le := base_sep_card_le hq B A B0 hA_ne hB0_ne hAB_disj hAB_sep
        have hU_card : (S ∪ Tset).card ≤ 2 * B.d + 1 := by
          rw [← hAB_eq, Finset.card_union_of_disjoint hAB_disj]; exact hcard_le
        have hmass_le : (∑ x ∈ O, (node B ch).balancedProb x) +
            (∑ x ∈ I, (node B ch).balancedProb x) ≤ ((S ∪ Tset).card : ℝ) / b := by
          have hsum_eq : (∑ x ∈ O, (node B ch).balancedProb x) +
              (∑ x ∈ I, (node B ch).balancedProb x) = ∑ x ∈ O ∪ I, (node B ch).balancedProb x :=
            (Finset.sum_union hdisj).symm
          rw [hsum_eq]
          calc ∑ x ∈ O ∪ I, (node B ch).balancedProb x
              ≤ ∑ x ∈ Finset.univ.filter (fun x : (node B ch).Vert => x.1 ∈ S ∪ Tset),
                  (node B ch).balancedProb x :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by rcases Finset.mem_union.mp hx with h | h
                     · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
                     · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩)
                  fun x _ _ => ((node B ch).balancedProb_pos x).le
            _ = ∑ u ∈ S ∪ Tset, (1 / b) * ∑ v : (ch u).Vert, (ch u).balancedProb v := by
                rw [Finset.sum_filter]
                have hsig : ∑ x : (node B ch).Vert, (if x.1 ∈ S ∪ Tset then (node B ch).balancedProb x else 0) =
                    ∑ u : B.V, ∑ v : (ch u).Vert, (if u ∈ S ∪ Tset then (node B ch).balancedProb ⟨u, v⟩ else 0) :=
                  Fintype.sum_sigma (f := fun x : Σ u : B.V, (ch u).Vert =>
                    if x.1 ∈ S ∪ Tset then (node B ch).balancedProb x else 0)
                rw [hsig]
                have : ∀ u : B.V, ∑ v : (ch u).Vert, (if u ∈ S ∪ Tset then (node B ch).balancedProb ⟨u, v⟩ else 0) =
                    if u ∈ S ∪ Tset then (1 / b) * ∑ v : (ch u).Vert, (ch u).balancedProb v else 0 := by
                  intro u; split_ifs
                  · rw [Finset.mul_sum]; rfl
                  · simp
                simp_rw [this, ← Finset.sum_filter]; rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = ((S ∪ Tset).card : ℝ) / b := by
                simp_rw [(ch _).balancedProb_sum, mul_one, Finset.sum_const, nsmul_eq_mul]; ring
        have hrat : (2 * (B.d : ℝ) + 1) / b ≤ 3 / ((q : ℝ) + 1) := by
          have hd_ge : (1 : ℝ) ≤ B.d := by exact_mod_cast B.hd_pos
          have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
          rw [div_le_div_iff₀ hb_pos (by linarith), hb_eq]; nlinarith
        exact le_trans hmass_le (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hU_card) hb_pos.le) hrat)
  -- Main induction: no heavy separated pair (`q ν(O) > 1 ∧ q ν(I) > 1`)!
  induction T with
  | leaf =>
    let : Fintype PUnit.{1} := inferInstance
    let : DecidableEq PUnit.{1} := inferInstance
    intro O I hdisj _ ⟨hO, hI⟩
    have hO_ne : O.Nonempty := by
      by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc; subst hc; simp at hO; linarith
    have hI_ne : I.Nonempty := by
      by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc; subst hc; simp at hI; linarith
    obtain ⟨⟨⟩, ha⟩ := hO_ne; obtain ⟨⟨⟩, hb⟩ := hI_ne
    exact Finset.disjoint_left.mp hdisj ha hb
  | node B ch ih =>
    let : ∀ u, Fintype (ch u).Vert := fun u => (ch u).instFintypeVert
    let : ∀ u, DecidableEq (ch u).Vert := fun u => (ch u).instDecEqVert
    intro O I hdisj hsep ⟨hO_gt, hI_gt⟩
    set S : Finset B.V := O.image Sigma.fst
    set Tset : Finset B.V := I.image Sigma.fst
    set b : ℝ := (Fintype.card B.V : ℝ)
    have hb_pos : 0 < b := by
      dsimp only [b]; exact_mod_cast (show 0 < Fintype.card B.V by rw [B.hcard]; omega)
    have hb_eq : b = (q : ℝ) * (B.d : ℝ) + 1 := by dsimp only [b]; exact_mod_cast B.hcard
    have hq_pos : 0 < (q : ℝ) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hS_mass : (∑ x ∈ O, (node B ch).balancedProb x) ≤ (S.card : ℝ) / b := by
      calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : (node B ch).Vert => x.1 ∈ S),
              (node B ch).balancedProb x :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_image_of_mem _ hx⟩) fun x _ _ => ((node B ch).balancedProb_pos x).le
        _ = (S.card : ℝ) / b := by
            rw [Finset.sum_filter]
            have hsig : ∑ x : (node B ch).Vert, (if x.1 ∈ S then (node B ch).balancedProb x else 0) =
                ∑ u : B.V, ∑ v : (ch u).Vert, (if u ∈ S then (node B ch).balancedProb ⟨u, v⟩ else 0) :=
              Fintype.sum_sigma (f := fun x : Σ u : B.V, (ch u).Vert =>
                if x.1 ∈ S then (node B ch).balancedProb x else 0)
            rw [hsig]
            simp_rw [show ∀ u : B.V, ∑ v : (ch u).Vert, (if u ∈ S then (node B ch).balancedProb ⟨u, v⟩ else 0) =
              if u ∈ S then (1 / b) * ∑ v : (ch u).Vert, (ch u).balancedProb v else 0 from fun u => by
                split_ifs
                · rw [Finset.mul_sum]; rfl
                · simp, ← Finset.sum_filter]
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp_rw [(ch _).balancedProb_sum, mul_one, Finset.sum_const, nsmul_eq_mul]; simp [div_eq_mul_inv]
    have hT_mass : (∑ x ∈ I, (node B ch).balancedProb x) ≤ (Tset.card : ℝ) / b := by
      calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : (node B ch).Vert => x.1 ∈ Tset),
              (node B ch).balancedProb x :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_image_of_mem _ hx⟩) fun x _ _ => ((node B ch).balancedProb_pos x).le
        _ = (Tset.card : ℝ) / b := by
            rw [Finset.sum_filter]
            have hsig : ∑ x : (node B ch).Vert, (if x.1 ∈ Tset then (node B ch).balancedProb x else 0) =
                ∑ u : B.V, ∑ v : (ch u).Vert, (if u ∈ Tset then (node B ch).balancedProb ⟨u, v⟩ else 0) :=
              Fintype.sum_sigma (f := fun x : Σ u : B.V, (ch u).Vert =>
                if x.1 ∈ Tset then (node B ch).balancedProb x else 0)
            rw [hsig]
            simp_rw [show ∀ u : B.V, ∑ v : (ch u).Vert, (if u ∈ Tset then (node B ch).balancedProb ⟨u, v⟩ else 0) =
              if u ∈ Tset then (1 / b) * ∑ v : (ch u).Vert, (ch u).balancedProb v else 0 from fun u => by
                split_ifs
                · rw [Finset.mul_sum]; rfl
                · simp, ← Finset.sum_filter]
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp_rw [(ch _).balancedProb_sum, mul_one, Finset.sum_const, nsmul_eq_mul]; simp [div_eq_mul_inv]
    have hS_ge : B.d + 1 ≤ S.card := by
      have hlt_r : (q : ℝ) * (B.d : ℝ) + 1 < (q : ℝ) * (S.card : ℝ) := by
        rw [← hb_eq]
        have := lt_of_lt_of_le hO_gt (mul_le_mul_of_nonneg_left hS_mass hq_pos.le)
        rw [show (q : ℝ) * ((S.card : ℝ) / b) = (q : ℝ) * (S.card : ℝ) / b by ring,
          one_lt_div hb_pos] at this; exact this
      have : q * B.d + 1 < q * S.card := by exact_mod_cast hlt_r
      by_contra hc; push Not at hc
      have := Nat.mul_le_mul_left q (show S.card ≤ B.d by omega); omega
    have hT_ge : B.d + 1 ≤ Tset.card := by
      have hlt_r : (q : ℝ) * (B.d : ℝ) + 1 < (q : ℝ) * (Tset.card : ℝ) := by
        rw [← hb_eq]
        have := lt_of_lt_of_le hI_gt (mul_le_mul_of_nonneg_left hT_mass hq_pos.le)
        rw [show (q : ℝ) * ((Tset.card : ℝ) / b) = (q : ℝ) * (Tset.card : ℝ) / b by ring,
          one_lt_div hb_pos] at this; exact this
      have : q * B.d + 1 < q * Tset.card := by exact_mod_cast hlt_r
      by_contra hc; push Not at hc
      have := Nat.mul_le_mul_left q (show Tset.card ≤ B.d by omega); omega
    have hO_ne : O.Nonempty := Finset.card_pos.mp (by
      have h1 : (O.image Sigma.fst).card ≤ O.card := Finset.card_image_le
      have h2 : B.d + 1 ≤ (O.image Sigma.fst).card := hS_ge
      have h3 : 1 ≤ B.d := B.hd_pos; omega)
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by
      have h1 : (I.image Sigma.fst).card ≤ I.card := Finset.card_image_le
      have h2 : B.d + 1 ≤ (I.image Sigma.fst).card := hT_ge
      have h3 : 1 ≤ B.d := B.hd_pos; omega)
    -- Every shared child `u ∈ S ∩ Tset` loses at least `((q - 2) / (q + 1))` of a child unit!
    have hshared_loss : ∀ u ∈ S ∩ Tset,
        (∑ x ∈ O.filter (fun x => x.1 = u), (node B ch).balancedProb x) +
        (∑ x ∈ I.filter (fun x => x.1 = u), (node B ch).balancedProb x) ≤
          (1 / b) * (3 / ((q : ℝ) + 1)) := by
      intro u hu
      let Ou : Finset (ch u).Vert := Finset.univ.filter fun v => ⟨u, v⟩ ∈ O
      let Iu : Finset (ch u).Vert := Finset.univ.filter fun v => ⟨u, v⟩ ∈ I
      have hOu_ne : Ou.Nonempty := by
        obtain ⟨x, hxO, hxu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
        cases x with | mk xu xv => dsimp only at hxu; subst hxu; exact ⟨xv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxO⟩⟩
      have hIu_ne : Iu.Nonempty := by
        obtain ⟨x, hxI, hxu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
        cases x with | mk xu xv => dsimp only at hxu; subst hxu; exact ⟨xv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI⟩⟩
      have hdu : Disjoint Ou Iu := Finset.disjoint_left.mpr fun v h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsu : ∀ k, 1 ≤ k → k ≤ q - 2 → ∀ v1 ∈ Ou, ∀ v2 ∈ Iu,
          ¬ (ch u).toDigraph.HasWalk k v1 v2 := fun k hk1 hk2 v1 hv1 v2 hv2 hw => by
        have hlift : ∀ k' (x y : (ch u).Vert), (ch u).toDigraph.HasWalk k' x y →
            (node B ch).toDigraph.HasWalk k' ⟨u, x⟩ ⟨u, y⟩ := by
          intro k'; induction k' with
          | zero => intro x y h; subst h; rfl
          | succ k' ihk => intro x y ⟨w, h1, h2⟩; exact ⟨⟨u, w⟩, Or.inr ⟨rfl, h1⟩, ihk w y h2⟩
        exact hsep k hk1 hk2 ⟨u, v1⟩ (Finset.mem_filter.mp hv1).2
          ⟨u, v2⟩ (Finset.mem_filter.mp hv2).2 (hlift k v1 v2 hw)
      have hc := hcomb (ch u) Ou Iu hOu_ne hIu_ne hdu hsu
      have hO_eq : ∑ x ∈ O.filter (fun x => x.1 = u), (node B ch).balancedProb x =
          (1 / b) * ∑ v ∈ Ou, (ch u).balancedProb v := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x hx => (Finset.mem_filter.mp hx).2 ▸ x.2)
          (fun x hx => by
            cases x with | mk xu xv =>
            have h := (Finset.mem_filter.mp hx).2; dsimp only at h; subst h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun x1 hx1 x2 hx2 heq => by
            cases x1 with | mk x1u x1v => cases x2 with | mk x2u x2v =>
            have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
            dsimp only at h1 h2; subst h1; subst h2; dsimp only at heq; subst heq; rfl)
          (fun v hv => ⟨⟨u, v⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩, rfl⟩)
          (fun x hx => by
            cases x with | mk xu xv =>
            have h := (Finset.mem_filter.mp hx).2; dsimp only at h; subst h; rfl)
      have hI_eq : ∑ x ∈ I.filter (fun x => x.1 = u), (node B ch).balancedProb x =
          (1 / b) * ∑ v ∈ Iu, (ch u).balancedProb v := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x hx => (Finset.mem_filter.mp hx).2 ▸ x.2)
          (fun x hx => by
            cases x with | mk xu xv =>
            have h := (Finset.mem_filter.mp hx).2; dsimp only at h; subst h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun x1 hx1 x2 hx2 heq => by
            cases x1 with | mk x1u x1v => cases x2 with | mk x2u x2v =>
            have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
            dsimp only at h1 h2; subst h1; subst h2; dsimp only at heq; subst heq; rfl)
          (fun v hv => ⟨⟨u, v⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩, rfl⟩)
          (fun x hx => by
            cases x with | mk xu xv =>
            have h := (Finset.mem_filter.mp hx).2; dsimp only at h; subst h; rfl)
      rw [hO_eq, hI_eq, ← mul_add]; exact mul_le_mul_of_nonneg_left hc (div_nonneg one_pos.le hb_pos.le)
    -- Total mass bound gives `|S ∪ T| ≤ 2 d + 1` (by partitioning `S ∪ T`) and `|S ∩ T| = 1`!
    have hU_le : (S ∪ Tset).card ≤ 2 * B.d + 1 := by
      -- Since `|S| ≥ d + 1` and `|T| ≥ d + 1`, we can partition `S ∪ T = A ⊔ B0` with `A ⊆ S, B0 ⊆ T` nonempty!
      have hpart : ∃ A B0 : Finset B.V, A.Nonempty ∧ B0.Nonempty ∧ Disjoint A B0 ∧
          A ⊆ S ∧ B0 ⊆ Tset ∧ A ∪ B0 = S ∪ Tset := by
        by_cases hST : (S \ Tset).Nonempty
        · exact ⟨S \ Tset, Tset, hST, hI_ne.image _, Finset.sdiff_disjoint,
            Finset.sdiff_subset, Subset.rfl, Finset.sdiff_union_self_eq_union⟩
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hST
          by_cases hTS : (Tset \ S).Nonempty
          · exact ⟨S, Tset \ S, hO_ne.image _, hTS, Finset.disjoint_sdiff,
              Subset.rfl, Finset.sdiff_subset, Finset.union_sdiff_self_eq_union⟩
          · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hTS
            have heq : S = Tset := Finset.Subset.antisymm hST hTS
            obtain ⟨u, hu⟩ := hO_ne.image Sigma.fst
            have hne2 : (S.erase u).Nonempty := Finset.card_pos.mp (by
              have h1 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
              have h2 : B.d + 1 ≤ S.card := hS_ge
              have h3 : 1 ≤ B.d := B.hd_pos
              rw [h1]; omega)
            exact ⟨{u}, S.erase u, Finset.singleton_nonempty u, hne2,
              Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u S),
              Finset.singleton_subset_iff.mpr hu, heq ▸ Finset.erase_subset u S,
              by rw [← heq, Finset.union_idempotent]; exact Finset.insert_erase hu⟩
      obtain ⟨A, B0, hA_ne, hB0_ne, hAB_disj, hAS, hB0T, hAB_eq⟩ := hpart
      have hAB_sep : ∀ k, 1 ≤ k → k ≤ q - 2 → ∀ u ∈ A, ∀ v ∈ B0, ¬ B.D.HasWalk k u v := by
        intro k hk1 hk2 u hu v hv hw
        obtain ⟨a, haO, rfl⟩ := Finset.mem_image.mp (hAS hu)
        obtain ⟨b', hbI, rfl⟩ := Finset.mem_image.mp (hB0T hv)
        have hlift : ∀ k' (x y : (node B ch).Vert), B.D.HasWalk k' x.1 y.1 →
            1 ≤ k' → (node B ch).toDigraph.HasWalk k' x y := by
          intro k'; induction k' with
          | zero => intro _ _ _ h; omega
          | succ k' ihk =>
            intro x y ⟨w, h1, h2⟩ _
            cases k' with
            | zero => dsimp only [OrientedDigraph.HasWalk] at h2; subst h2; exact ⟨y, Or.inl h1, rfl⟩
            | succ k'' =>
              obtain ⟨z⟩ := (ch w).vert_nonempty
              exact ⟨⟨w, z⟩, Or.inl h1, ihk ⟨w, z⟩ y h2 (by omega)⟩
        exact hsep k hk1 hk2 a haO b' hbI (hlift k a b' hw hk1)
      have hcard_le := base_sep_card_le hq B A B0 hA_ne hB0_ne hAB_disj hAB_sep
      rw [← hAB_eq, Finset.card_union_of_disjoint hAB_disj]; exact hcard_le
    have hST_card_eq : (S ∩ Tset).card = 1 := by
      have hcap : (S ∩ Tset).card ≥ 1 := by
        have := Finset.card_union_add_card_inter S Tset; omega
      have htot_mass : (∑ x ∈ O, (node B ch).balancedProb x) +
          (∑ x ∈ I, (node B ch).balancedProb x) ≤
          ((S ∪ Tset).card : ℝ) / b - ((S ∩ Tset).card : ℝ) * (((q : ℝ) - 2) / ((q : ℝ) + 1)) / b := by
        have hfib : (∑ x ∈ O, (node B ch).balancedProb x) +
            (∑ x ∈ I, (node B ch).balancedProb x) =
            ∑ u ∈ S ∪ Tset,
              ((∑ x ∈ O.filter (fun x => x.1 = u), (node B ch).balancedProb x) +
               (∑ x ∈ I.filter (fun x => x.1 = u), (node B ch).balancedProb x)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_fiberwise_of_maps_to (s := O) (t := S ∪ Tset) (g := Sigma.fst)
              (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))]
          · rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := S ∪ Tset) (g := Sigma.fst)
              (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
        rw [hfib]
        have hpt : ∀ u ∈ S ∪ Tset,
            (∑ x ∈ O.filter (fun x => x.1 = u), (node B ch).balancedProb x) +
            (∑ x ∈ I.filter (fun x => x.1 = u), (node B ch).balancedProb x) ≤
            (1 / b) - (if u ∈ S ∩ Tset then ((q : ℝ) - 2) / ((q : ℝ) + 1) / b else 0) := by
          intro u hu
          by_cases hsh : u ∈ S ∩ Tset
          · rw [ite_eq_left hsh]
            have h1 := hshared_loss u hsh
            have heq : (1 / b) * (3 / ((q : ℝ) + 1)) = 1 / b - ((q : ℝ) - 2) / ((q : ℝ) + 1) / b := by
              have : (q : ℝ) + 1 ≠ 0 := by linarith
              field_simp [hb_pos.ne', this]; ring
            linarith
          · rw [ite_eq_right hsh, sub_zero]
            have hnot : u ∉ S ∨ u ∉ Tset := by
              by_contra hc; push Not at hc; exact hsh (Finset.mem_inter.mpr hc)
            rcases hnot with hnS | hnT
            · have hO0 : O.filter (fun x => x.1 = u) = ∅ := Finset.filter_eq_empty_iff.mpr
                fun x hx hxu => hnS (hxu ▸ Finset.mem_image_of_mem _ hx)
              rw [hO0, Finset.sum_empty, zero_add]
              calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : (node B ch).Vert => x.1 = u),
                      (node B ch).balancedProb x :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
                      fun x _ _ => ((node B ch).balancedProb_pos x).le
                _ = 1 / b := by
                    rw [Finset.sum_filter]
                    have hsig : ∑ x : (node B ch).Vert, (if x.1 = u then (node B ch).balancedProb x else 0) =
                        ∑ u' : B.V, ∑ v : (ch u').Vert, (if u' = u then (node B ch).balancedProb ⟨u', v⟩ else 0) :=
                      Fintype.sum_sigma (f := fun x : Σ u' : B.V, (ch u').Vert =>
                        if x.1 = u then (node B ch).balancedProb x else 0)
                    rw [hsig]
                    have : ∑ u' : B.V, ∑ v : (ch u').Vert,
                        (if u' = u then (node B ch).balancedProb ⟨u', v⟩ else 0) =
                        ∑ v : (ch u).Vert, (node B ch).balancedProb ⟨u, v⟩ := by
                      have hpt' : ∀ u' : B.V, ∑ v : (ch u').Vert,
                          (if u' = u then (node B ch).balancedProb ⟨u', v⟩ else 0) =
                          if u' = u then ∑ v : (ch u').Vert, (node B ch).balancedProb ⟨u', v⟩ else 0 := by
                        intro u'; split_ifs <;> simp
                      simp_rw [hpt', Finset.sum_ite_eq']; simp
                    rw [this]; dsimp only [balancedProb]; rw [← Finset.mul_sum, (ch u).balancedProb_sum, mul_one]
            · have hI0 : I.filter (fun x => x.1 = u) = ∅ := Finset.filter_eq_empty_iff.mpr
                fun x hx hxu => hnT (hxu ▸ Finset.mem_image_of_mem _ hx)
              rw [hI0, Finset.sum_empty, add_zero]
              calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : (node B ch).Vert => x.1 = u),
                      (node B ch).balancedProb x :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
                      fun x _ _ => ((node B ch).balancedProb_pos x).le
                _ = 1 / b := by
                    rw [Finset.sum_filter]
                    have hsig : ∑ x : (node B ch).Vert, (if x.1 = u then (node B ch).balancedProb x else 0) =
                        ∑ u' : B.V, ∑ v : (ch u').Vert, (if u' = u then (node B ch).balancedProb ⟨u', v⟩ else 0) :=
                      Fintype.sum_sigma (f := fun x : Σ u' : B.V, (ch u').Vert =>
                        if x.1 = u then (node B ch).balancedProb x else 0)
                    rw [hsig]
                    have : ∑ u' : B.V, ∑ v : (ch u').Vert,
                        (if u' = u then (node B ch).balancedProb ⟨u', v⟩ else 0) =
                        ∑ v : (ch u).Vert, (node B ch).balancedProb ⟨u, v⟩ := by
                      have hpt' : ∀ u' : B.V, ∑ v : (ch u').Vert,
                          (if u' = u then (node B ch).balancedProb ⟨u', v⟩ else 0) =
                          if u' = u then ∑ v : (ch u').Vert, (node B ch).balancedProb ⟨u', v⟩ else 0 := by
                        intro u'; split_ifs <;> simp
                      simp_rw [hpt', Finset.sum_ite_eq']; simp
                    rw [this]; dsimp only [balancedProb]; rw [← Finset.mul_sum, (ch u).balancedProb_sum, mul_one]
        calc _ ≤ ∑ u ∈ S ∪ Tset, ((1 / b) - if u ∈ S ∩ Tset then ((q : ℝ) - 2) / ((q : ℝ) + 1) / b else 0) :=
              Finset.sum_le_sum hpt
          _ = ((S ∪ Tset).card : ℝ) / b - ((S ∩ Tset).card : ℝ) * (((q : ℝ) - 2) / ((q : ℝ) + 1)) / b := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
                Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
                  (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left),
                Finset.sum_const, nsmul_eq_mul]; ring
      have hgt2 : 2 / (q : ℝ) < (∑ x ∈ O, (node B ch).balancedProb x) +
          (∑ x ∈ I, (node B ch).balancedProb x) := by
        rw [div_lt_iff₀ hq_pos]; linarith
      by_contra hne1
      have hge2 : (2 : ℝ) ≤ (S ∩ Tset).card := by exact_mod_cast (by omega : 2 ≤ (S ∩ Tset).card)
      have hU_r : ((S ∪ Tset).card : ℝ) ≤ 2 * (B.d : ℝ) + 1 := by exact_mod_cast hU_le
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      have hstep : ((S ∪ Tset).card : ℝ) / b - ((S ∩ Tset).card : ℝ) * (((q : ℝ) - 2) / ((q : ℝ) + 1)) / b ≤
          2 / (q : ℝ) := by
        rw [← sub_div, div_le_div_iff₀ hb_pos hq_pos]
        have h1 : ((S ∪ Tset).card : ℝ) - ((S ∩ Tset).card : ℝ) * (((q : ℝ) - 2) / ((q : ℝ) + 1)) ≤
            2 * (B.d : ℝ) + 1 - 2 * (((q : ℝ) - 2) / ((q : ℝ) + 1)) := by
          have : 0 ≤ ((q : ℝ) - 2) / ((q : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
          nlinarith
        have h2 : (q : ℝ) * (2 * (B.d : ℝ) + 1 - 2 * (((q : ℝ) - 2) / ((q : ℝ) + 1))) ≤ 2 * b := by
          rw [hb_eq]; field_simp [show (q : ℝ) + 1 ≠ 0 by linarith]; nlinarith
        nlinarith [hq_pos]
      linarith
    -- Descend into the UNIQUE shared child `u`!
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hST_card_eq
    have hu_mem : u ∈ S ∩ Tset := hu_eq ▸ Finset.mem_singleton_self u
    have hS_eq : S.card = B.d + 1 := by
      have := Finset.card_union_add_card_inter S Tset; omega
    have hT_eq : Tset.card = B.d + 1 := by
      have := Finset.card_union_add_card_inter S Tset; omega
    let Ou : Finset (ch u).Vert := Finset.univ.filter fun v => ⟨u, v⟩ ∈ O
    let Iu : Finset (ch u).Vert := Finset.univ.filter fun v => ⟨u, v⟩ ∈ I
    have hO_split : ∑ x ∈ O, (node B ch).balancedProb x ≤
        ((B.d : ℝ) / b) + (1 / b) * ∑ v ∈ Ou, (ch u).balancedProb v := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := O) (t := S) (g := Sigma.fst)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      rw [← Finset.add_sum_erase S _ (Finset.mem_inter.mp hu_mem).1]
      have hrest : ∑ w ∈ S.erase u, ∑ x ∈ O.filter (fun x => x.1 = w), (node B ch).balancedProb x ≤
          (B.d : ℝ) / b := by
        calc _ ≤ ∑ w ∈ S.erase u, (1 / b) := Finset.sum_le_sum fun w _ => by
              calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : (node B ch).Vert => x.1 = w),
                      (node B ch).balancedProb x :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
                      fun x _ _ => ((node B ch).balancedProb_pos x).le
                _ = 1 / b := by
                    rw [Finset.sum_filter]
                    have hsig : ∑ x : (node B ch).Vert, (if x.1 = w then (node B ch).balancedProb x else 0) =
                        ∑ u' : B.V, ∑ v : (ch u').Vert, (if u' = w then (node B ch).balancedProb ⟨u', v⟩ else 0) :=
                      Fintype.sum_sigma (f := fun x : Σ u' : B.V, (ch u').Vert =>
                        if x.1 = w then (node B ch).balancedProb x else 0)
                    rw [hsig]
                    have : ∑ u' : B.V, ∑ v : (ch u').Vert,
                        (if u' = w then (node B ch).balancedProb ⟨u', v⟩ else 0) =
                        ∑ v : (ch w).Vert, (node B ch).balancedProb ⟨w, v⟩ := by
                      have hpt' : ∀ u' : B.V, ∑ v : (ch u').Vert,
                          (if u' = w then (node B ch).balancedProb ⟨u', v⟩ else 0) =
                          if u' = w then ∑ v : (ch u').Vert, (node B ch).balancedProb ⟨u', v⟩ else 0 := by
                        intro u'; split_ifs <;> simp
                      simp_rw [hpt', Finset.sum_ite_eq']; simp
                    rw [this]; dsimp only [balancedProb]; rw [← Finset.mul_sum, (ch w).balancedProb_sum, mul_one]
          _ = (B.d : ℝ) / b := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_inter.mp hu_mem).1, hS_eq]
              simp [div_eq_mul_inv]
      have hu_part : ∑ x ∈ O.filter (fun x => x.1 = u), (node B ch).balancedProb x =
          (1 / b) * ∑ v ∈ Ou, (ch u).balancedProb v := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x hx => (Finset.mem_filter.mp hx).2 ▸ x.2)
          (fun x hx => by
            cases x with | mk xu xv =>
            have h := (Finset.mem_filter.mp hx).2; dsimp only at h; subst h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun x1 hx1 x2 hx2 heq => by
            cases x1 with | mk x1u x1v => cases x2 with | mk x2u x2v =>
            have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
            dsimp only at h1 h2; subst h1; subst h2; dsimp only at heq; subst heq; rfl)
          (fun v hv => ⟨⟨u, v⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩, rfl⟩)
          (fun x hx => by
            cases x with | mk xu xv =>
            have h := (Finset.mem_filter.mp hx).2; dsimp only at h; subst h; rfl)
      linarith
    have hI_split : ∑ x ∈ I, (node B ch).balancedProb x ≤
        ((B.d : ℝ) / b) + (1 / b) * ∑ v ∈ Iu, (ch u).balancedProb v := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := Tset) (g := Sigma.fst)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      rw [← Finset.add_sum_erase Tset _ (Finset.mem_inter.mp hu_mem).2]
      have hrest : ∑ w ∈ Tset.erase u, ∑ x ∈ I.filter (fun x => x.1 = w), (node B ch).balancedProb x ≤
          (B.d : ℝ) / b := by
        calc _ ≤ ∑ w ∈ Tset.erase u, (1 / b) := Finset.sum_le_sum fun w _ => by
              calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : (node B ch).Vert => x.1 = w),
                      (node B ch).balancedProb x :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
                      fun x _ _ => ((node B ch).balancedProb_pos x).le
                _ = 1 / b := by
                    rw [Finset.sum_filter]
                    have hsig : ∑ x : (node B ch).Vert, (if x.1 = w then (node B ch).balancedProb x else 0) =
                        ∑ u' : B.V, ∑ v : (ch u').Vert, (if u' = w then (node B ch).balancedProb ⟨u', v⟩ else 0) :=
                      Fintype.sum_sigma (f := fun x : Σ u' : B.V, (ch u').Vert =>
                        if x.1 = w then (node B ch).balancedProb x else 0)
                    rw [hsig]
                    have : ∑ u' : B.V, ∑ v : (ch u').Vert,
                        (if u' = w then (node B ch).balancedProb ⟨u', v⟩ else 0) =
                        ∑ v : (ch w).Vert, (node B ch).balancedProb ⟨w, v⟩ := by
                      have hpt' : ∀ u' : B.V, ∑ v : (ch u').Vert,
                          (if u' = w then (node B ch).balancedProb ⟨u', v⟩ else 0) =
                          if u' = w then ∑ v : (ch u').Vert, (node B ch).balancedProb ⟨u', v⟩ else 0 := by
                        intro u'; split_ifs <;> simp
                      simp_rw [hpt', Finset.sum_ite_eq']; simp
                    rw [this]; dsimp only [balancedProb]; rw [← Finset.mul_sum, (ch w).balancedProb_sum, mul_one]
          _ = (B.d : ℝ) / b := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_inter.mp hu_mem).2, hT_eq]
              simp [div_eq_mul_inv]
      have hu_part : ∑ x ∈ I.filter (fun x => x.1 = u), (node B ch).balancedProb x =
          (1 / b) * ∑ v ∈ Iu, (ch u).balancedProb v := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x hx => (Finset.mem_filter.mp hx).2 ▸ x.2)
          (fun x hx => by
            cases x with | mk xu xv =>
            have h := (Finset.mem_filter.mp hx).2; dsimp only at h; subst h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
          (fun x1 hx1 x2 hx2 heq => by
            cases x1 with | mk x1u x1v => cases x2 with | mk x2u x2v =>
            have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
            dsimp only at h1 h2; subst h1; subst h2; dsimp only at heq; subst heq; rfl)
          (fun v hv => ⟨⟨u, v⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩, rfl⟩)
          (fun x hx => by
            cases x with | mk xu xv =>
            have h := (Finset.mem_filter.mp hx).2; dsimp only at h; subst h; rfl)
      linarith
    have hOu_gt : 1 < (q : ℝ) * ∑ v ∈ Ou, (ch u).balancedProb v := by
      have := mul_le_mul_of_nonneg_left hO_split hq_pos.le
      have h1 : b < (q : ℝ) * ((B.d : ℝ) + ∑ v ∈ Ou, (ch u).balancedProb v) := by
        have := lt_of_lt_of_le hO_gt this
        have hrew : (q : ℝ) * ((B.d : ℝ) / b + 1 / b * ∑ v ∈ Ou, (ch u).balancedProb v) =
            (q : ℝ) * ((B.d : ℝ) + ∑ v ∈ Ou, (ch u).balancedProb v) / b := by ring
        rw [hrew, one_lt_div hb_pos] at this; exact this
      linarith [hb_eq]
    have hIu_gt : 1 < (q : ℝ) * ∑ v ∈ Iu, (ch u).balancedProb v := by
      have := mul_le_mul_of_nonneg_left hI_split hq_pos.le
      have h1 : b < (q : ℝ) * ((B.d : ℝ) + ∑ v ∈ Iu, (ch u).balancedProb v) := by
        have := lt_of_lt_of_le hI_gt this
        have hrew : (q : ℝ) * ((B.d : ℝ) / b + 1 / b * ∑ v ∈ Iu, (ch u).balancedProb v) =
            (q : ℝ) * ((B.d : ℝ) + ∑ v ∈ Iu, (ch u).balancedProb v) / b := by ring
        rw [hrew, one_lt_div hb_pos] at this; exact this
      linarith [hb_eq]
    have hdu : Disjoint Ou Iu := Finset.disjoint_left.mpr fun v h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsu : ∀ k, 1 ≤ k → k ≤ q - 2 → ∀ v1 ∈ Ou, ∀ v2 ∈ Iu,
        ¬ (ch u).toDigraph.HasWalk k v1 v2 := fun k hk1 hk2 v1 hv1 v2 hv2 hw => by
      have hlift : ∀ k' (x y : (ch u).Vert), (ch u).toDigraph.HasWalk k' x y →
          (node B ch).toDigraph.HasWalk k' ⟨u, x⟩ ⟨u, y⟩ := by
        intro k'; induction k' with
        | zero => intro x y h; subst h; rfl
        | succ k' ihk => intro x y ⟨w, h1, h2⟩; exact ⟨⟨u, w⟩, Or.inr ⟨rfl, h1⟩, ihk w y h2⟩
      exact hsep k hk1 hk2 ⟨u, v1⟩ (Finset.mem_filter.mp hv1).2
        ⟨u, v2⟩ (Finset.mem_filter.mp hv2).2 (hlift k v1 v2 hw)
    exact ih u Ou Iu hdu hsu ⟨hOu_gt, hIu_gt⟩

end TightKappaTree

/-! ## §6. Turn 28 §6: Unrestricted Direct Repayment & Exact `CH(3)` Equivalences -/

/-- A continuous triangle-free oriented link system (`dag_turn28_uhp_datg.md` §6). -/
structure ContinuousLinkSystem (V : Type*) [Fintype V] [DecidableEq V] where
  D : OrientedDigraph V
  hQF : D.QFree 3
  L : V → V → ℝ
  w : V → ℝ
  hL_nn : ∀ i j, 0 ≤ L i j
  hL_le1 : ∀ i j, L i j ≤ 1
  hL_diag : ∀ i, L i i ≤ 1 / 3
  hL_supp : ∀ i j, i ≠ j → 0 < L i j → D.adj i j
  hw_pos : ∀ i, 0 < w i
  hLw : ∀ i, ∑ j : V, L i j * w j = 1

namespace ContinuousLinkSystem

variable {V : Type*} [Fintype V] [DecidableEq V] (S : ContinuousLinkSystem V)

/-- Total mass `W = ∑ w`. -/
def W : ℝ := ∑ i : V, S.w i

/-- Margin `β_i = W - 2 - (Lᵀ w)_i`. -/
def β (i : V) : ℝ := S.W - 2 - ∑ j : V, S.L j i * S.w j

/-- Direct repayment cut functional `D(X, Y)`. -/
def cutD (X Y : Finset V) : ℝ :=
  (∑ i ∈ X, S.w i * S.β i) +
  (∑ j ∈ Y, S.w j * max 0 (S.β j)) +
  (∑ i ∈ X, ∑ j ∈ Finset.univ \ (X ∪ Y), S.w i * S.L i j * S.w j)

set_option maxHeartbeats 400000 in
/-- **Theorem 8a — Turn 28 `(18)`: Arbitrary-Order Algebraic Proof of the Exceptional Cut!**
Let `i` be a debtor, `j ∈ O_i`, `Z = O_i \ {j}`, `F = O_j`, `G = O_k` where `k` is a universal sink
in `F`, `l` is a sink in `G`, and `Z` misses `F`, `G`, and `O_l`. Then **`D({i}, {j}) ≥ 0`**! -/
theorem direct_repayment_exceptional_cut_arbitrary_order
    (i j k l : V) (hij : S.D.adj i j) (hjk : S.D.adj j k) (hkl : S.D.adj k l)
    (hk_univ : ∀ u ∈ S.D.out j, u ≠ k → S.D.adj u k)
    (hl_sink : ∀ u ∈ S.D.out k, ¬ S.D.adj l u)
    (hZ_missF : ∀ z ∈ S.D.out i, z ≠ j → z ∉ S.D.out j)
    (hZ_missG : ∀ z ∈ S.D.out i, z ≠ j → z ∉ S.D.out k)
    (hZ_missOl : ∀ z ∈ S.D.out i, z ≠ j → ¬ S.D.adj l z) :
    0 ≤ S.cutD {i} {j} := by
  have hL_zero : ∀ u v, u ≠ v → ¬ S.D.adj u v → S.L u v = 0 := fun u v hne hna =>
    le_antisymm (by by_contra hc; push Not at hc; exact hna (S.hL_supp u v hne hc)) (S.hL_nn u v)
  have hno_tri : ∀ a b c, S.D.adj a b → S.D.adj b c → ¬ S.D.adj c a := fun a b c h1 h2 h3 =>
    S.hQF 3 (by norm_num) (by norm_num) a ⟨b, h1, ⟨c, h2, ⟨a, h3, rfl⟩⟩⟩
  set Z : Finset V := (S.D.out i).erase j
  set F : Finset V := S.D.out j
  set G : Finset V := S.D.out k
  set a : ℝ := S.w i
  set y : ℝ := S.w j
  set z : ℝ := ∑ u ∈ Z, S.w u
  set f : ℝ := ∑ u ∈ F, S.w u
  set t : ℝ := ∑ u ∈ G, S.w u
  set s : ℝ := a + y
  set δ : ℝ := s - 1
  set d : ℝ := 1 - a / 3 - y
  set ζ : ℝ := ∑ u ∈ Z, S.L i u * S.w u
  set m : ℝ := S.W - s - f - t
  have ha_pos : 0 < a := S.hw_pos i
  have hy_pos : 0 < y := S.hw_pos j
  have hF_disj_G : Disjoint F G := Finset.disjoint_left.mpr fun u huF huG => by
    have hku : S.D.adj k u := (Finset.mem_filter.mp huG).2
    have hne : u ≠ k := fun h => S.D.loopless k (h ▸ hku)
    exact S.D.oriented u k (hk_univ u huF hne) hku
  have hi_not_F : i ∉ F := fun h => S.D.oriented i j hij (Finset.mem_filter.mp h).2
  have hj_not_F : j ∉ F := fun h => S.D.loopless j (Finset.mem_filter.mp h).2
  have hi_not_G : i ∉ G := fun h => hno_tri i j k hij hjk (Finset.mem_filter.mp h).2
  have hj_not_G : j ∉ G := fun h => S.D.oriented j k hjk (Finset.mem_filter.mp h).2
  have hi_not_Z : i ∉ Z := fun h => S.D.loopless i (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  have hj_not_Z : j ∉ Z := Finset.notMem_erase j _
  have hZ_disj_F : Disjoint Z F := Finset.disjoint_left.mpr fun u huZ huF =>
    hZ_missF u (Finset.mem_of_mem_erase huZ) (Finset.ne_of_mem_erase huZ) huF
  have hZ_disj_G : Disjoint Z G := Finset.disjoint_left.mpr fun u huZ huG =>
    hZ_missG u (Finset.mem_of_mem_erase huZ) (Finset.ne_of_mem_erase huZ) huG
  have hji_ne : i ≠ j := fun h => S.D.loopless i (h ▸ hij)
  -- `z ≥ ζ ≥ max(0, d)`
  have hz_ge_ζ : ζ ≤ z := Finset.sum_le_sum fun u _ =>
    mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 i u)
  have hζ_nn : 0 ≤ ζ := Finset.sum_nonneg fun u _ => mul_nonneg (S.hL_nn i u) (S.hw_pos u).le
  have hζ_ge_d : d ≤ ζ := by
    have hrow : S.L i i * a + S.L i j * y + ζ = 1 := by
      have h := S.hLw i
      have hsub : ∀ u, u ≠ i → u ≠ j → u ∉ Z → S.L i u = 0 := fun u hui huj huZ =>
        hL_zero i u hui.symm fun ha => huZ (Finset.mem_erase.mpr ⟨huj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
      have hsplit : ∑ u : V, S.L i u * S.w u =
          S.L i i * a + S.L i j * y + ∑ u ∈ Z, S.L i u * S.w u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hji_ne.symm, Finset.mem_univ j⟩)]
        have : ∑ u ∈ (Finset.univ.erase i).erase j, S.L i u * S.w u = ∑ u ∈ Z, S.L i u * S.w u := by
          symm; refine Finset.sum_subset (fun u hu =>
            Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu,
              Finset.mem_erase.mpr ⟨fun h => hi_not_Z (h ▸ hu), Finset.mem_univ _⟩⟩) fun u hu hnZ => ?_
          rw [hsub u (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu) hnZ, zero_mul]
        rw [this]; ring
      linarith [h, hsplit]
    have h1 : S.L i i * a ≤ a / 3 := by nlinarith [S.hL_diag i]
    have h2 : S.L i j * y ≤ y := mul_le_of_le_one_left hy_pos.le (S.hL_le1 i j)
    dsimp only [d]; linarith
  have hζ_ge_dp : max 0 d ≤ ζ := max_le hζ_nn hζ_ge_d
  -- Row lower bounds: `f ≥ 1 - y/3`, `t ≥ 1 - f/3`, `m - z ≥ 1 - a - t/3`
  have hf_ge : 1 - y / 3 ≤ f := by
    have h := S.hLw j
    have hle : ∑ u : V, S.L j u * S.w u ≤ y / 3 + f := by
      have : ∑ u : V, S.L j u * S.w u = S.L j j * y + ∑ u ∈ F, S.L j u * S.w u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1; symm; refine Finset.sum_subset (fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => hj_not_F (h ▸ hu), Finset.mem_univ _⟩) fun u hu hnF => ?_
        rw [hL_zero j u (Finset.ne_of_mem_erase hu).symm
          (fun ha => hnF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)), zero_mul]
      rw [this]
      exact add_le_add (by nlinarith [S.hL_diag j])
        (Finset.sum_le_sum fun u _ => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 j u))
    linarith
  have ht_ge : 1 - f / 3 ≤ t := by
    have hk_in_F : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
    have h := S.hLw k
    have hle : ∑ u : V, S.L k u * S.w u ≤ f / 3 + t := by
      have : ∑ u : V, S.L k u * S.w u = S.L k k * S.w k + ∑ u ∈ G, S.L k u * S.w u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        congr 1; symm; refine Finset.sum_subset (fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => S.D.loopless k (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩)
          fun u hu hnG => ?_
        rw [hL_zero k u (Finset.ne_of_mem_erase hu).symm
          (fun ha => hnG (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)), zero_mul]
      rw [this]
      have hwk_le : S.w k ≤ f := Finset.single_le_sum (fun u _ => (S.hw_pos u).le) hk_in_F
      exact add_le_add (by nlinarith [S.hL_diag k, S.hw_pos k])
        (Finset.sum_le_sum fun u _ => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 k u))
    linarith
  have hm_z_ge : 1 - a - t / 3 ≤ m - z := by
    have hl_in_G : l ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩
    have hl_not_F : l ∉ F := Finset.disjoint_right.mp hF_disj_G hl_in_G
    have hl_not_Z : l ∉ Z := Finset.disjoint_right.mp hZ_disj_G hl_in_G
    have hl_ne_j : l ≠ j := fun h => hj_not_G (h ▸ hl_in_G)
    have hOl_sub : ∀ u ∈ S.D.out l, u = i ∨ (u ∉ ({i, j} : Finset V) ∪ F ∪ G ∪ Z) := fun u hu => by
      have hlu : S.D.adj l u := (Finset.mem_filter.mp hu).2
      by_cases hui : u = i
      · exact Or.inl hui
      · right; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨⟨⟨⟨hui, fun h => hno_tri u k l (by rwa [h]) hkl hlu⟩,
          fun hF => by
            by_cases huk : u = k
            · exact S.D.oriented u l (by rwa [huk]) hlu
            · exact hno_tri u k l (hk_univ u hF huk) hkl hlu⟩,
          fun hG => hl_sink u hG hlu⟩,
          fun hZ => hZ_missOl u (Finset.mem_of_mem_erase hZ) (Finset.ne_of_mem_erase hZ) hlu⟩
    set R : Finset V := Finset.univ \ (({i, j} : Finset V) ∪ F ∪ G ∪ Z)
    have hm_z_eq : m - z = ∑ u ∈ R, S.w u := by
      have hdisj_all : (({i, j} : Finset V) ∪ F ∪ G ∪ Z).card = 2 + F.card + G.card + Z.card := by
        have hd1 : Disjoint ({i, j} : Finset V) F := by simp [hi_not_F, hj_not_F]
        have hd2 : Disjoint (({i, j} : Finset V) ∪ F) G := by
          simp [hi_not_G, hj_not_G, hF_disj_G]
        have hd3 : Disjoint (({i, j} : Finset V) ∪ F ∪ G) Z := by
          simp [Finset.disjoint_union_left, hi_not_Z, hj_not_Z, hZ_disj_F.symm, hZ_disj_G.symm]
        rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, Finset.card_pair hji_ne]
      have hsum_all : ∑ u ∈ (({i, j} : Finset V) ∪ F ∪ G ∪ Z), S.w u = s + f + t + z := by
        have hd1 : Disjoint ({i, j} : Finset V) F := by simp [hi_not_F, hj_not_F]
        have hd2 : Disjoint (({i, j} : Finset V) ∪ F) G := by
          simp [hi_not_G, hj_not_G, hF_disj_G]
        have hd3 : Disjoint (({i, j} : Finset V) ∪ F ∪ G) Z := by
          simp [Finset.disjoint_union_left, hi_not_Z, hj_not_Z, hZ_disj_F.symm, hZ_disj_G.symm]
        rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_pair hji_ne]
      have htot := Finset.sum_sdiff (s₁ := ({i, j} : Finset V) ∪ F ∪ G ∪ Z) (s₂ := Finset.univ)
        (Finset.subset_univ _) (f := S.w)
      rw [hsum_all] at htot; dsimp only [m, ContinuousLinkSystem.W] at *; linarith
    have hwl_le : S.w l ≤ t := Finset.single_le_sum (fun u _ => (S.hw_pos u).le) hl_in_G
    have hrow := S.hLw l
    have hle : ∑ u : V, S.L l u * S.w u ≤ S.L l l * S.w l + a + ∑ u ∈ R, S.w u := by
      have hsub : ∀ u, u ≠ l → u ≠ i → u ∉ R → S.L l u = 0 := fun u hul hui huR =>
        hL_zero l u hul.symm fun ha => by
          rcases hOl_sub u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) with rfl | h
          · exact hui rfl
          · exact huR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      have hl_mem_R : l ∉ R := fun h => by
        have := (Finset.mem_sdiff.mp h).2; simp [hl_in_G] at this
      have hi_mem_R : i ∉ R := fun h => by
        have := (Finset.mem_sdiff.mp h).2; simp at this
      have hl_ne_i : l ≠ i := fun h => by subst h; exact hi_not_G hl_in_G
      have hsp : ∑ u : V, S.L l u * S.w u =
          S.L l l * S.w l + S.L l i * a + ∑ u ∈ R, S.L l u * S.w u := by
        calc ∑ u : V, S.L l u * S.w u
            = S.L l l * S.w l + ∑ u ∈ Finset.univ.erase l, S.L l u * S.w u :=
              (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)).symm
          _ = S.L l l * S.w l + (S.L l i * S.w i + ∑ u ∈ (Finset.univ.erase l).erase i, S.L l u * S.w u) := by
              rw [← Finset.add_sum_erase (Finset.univ.erase l) _ (Finset.mem_erase.mpr ⟨hl_ne_i.symm, Finset.mem_univ i⟩)]
          _ = S.L l l * S.w l + S.L l i * a + ∑ u ∈ R, S.L l u * S.w u := by
              rw [show ∑ u ∈ R, S.L l u * S.w u = ∑ u ∈ (Finset.univ.erase l).erase i, S.L l u * S.w u from
                Finset.sum_subset (fun u hu =>
                  Finset.mem_erase.mpr ⟨fun h => hi_mem_R (h ▸ hu),
                    Finset.mem_erase.mpr ⟨fun h => hl_mem_R (h ▸ hu), Finset.mem_univ _⟩⟩) fun u hu hnR => by
                  rw [hsub u (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu) hnR, zero_mul]]
              dsimp only [a]; ring
      rw [hsp]
      linarith [mul_le_of_le_one_left ha_pos.le (S.hL_le1 l i),
        Finset.sum_le_sum fun u (_ : u ∈ R) => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 l u)]
    linarith [hm_z_eq, hrow, hle, mul_le_mul_of_nonneg_right (S.hL_diag l) (S.hw_pos l).le, hwl_le]
  -- Lower bounds on `β_i` and `β_j`
  have hcut_eq : S.cutD {i} {j} = a * (S.β i + ζ) + y * max 0 (S.β j) := by
    dsimp only [cutD]
    rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
    have hrest : ∑ u ∈ Finset.univ \ ({i} ∪ {j}), a * S.L i u * S.w u = a * ζ := by
      dsimp only [ζ]; rw [Finset.mul_sum]; symm
      calc ∑ u ∈ Z, a * (S.L i u * S.w u)
          = ∑ u ∈ Z, a * S.L i u * S.w u := Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ u ∈ Finset.univ \ ({i} ∪ {j}), a * S.L i u * S.w u := by
            refine Finset.sum_subset (fun u hu => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              by simp [show u ≠ i from fun h => hi_not_Z (h ▸ hu), Finset.ne_of_mem_erase hu]⟩)
              fun u hu hnZ => ?_
            have hne : u ≠ i ∧ u ≠ j := by simpa using (Finset.mem_sdiff.mp hu).2
            rw [hL_zero i u hne.1.symm fun ha => hnZ (Finset.mem_erase.mpr ⟨hne.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)]
            ring
    rw [hrest]; ring
  have hβi_bound : 2 * s / 3 - 1 + z ≤ S.β i := by
    have hin : ∑ u : V, S.L u i * S.w u ≤ a / 3 + (S.W - s - f - z) := by
      set Q : Finset V := Finset.univ \ (({i, j} : Finset V) ∪ F ∪ Z)
      have hQ_sum : ∑ u ∈ Q, S.w u = S.W - s - f - z := by
        have hd1 : Disjoint ({i, j} : Finset V) F := by simp [hi_not_F, hj_not_F]
        have hd2 : Disjoint (({i, j} : Finset V) ∪ F) Z := by
          simp [hi_not_Z, hj_not_Z, hZ_disj_F.symm]
        have hs1 : ∑ u ∈ ({i, j} : Finset V) ∪ F ∪ Z, S.w u = s + f + z := by
          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_pair hji_ne]
        have htot := Finset.sum_sdiff (s₁ := ({i, j} : Finset V) ∪ F ∪ Z) (s₂ := Finset.univ)
          (Finset.subset_univ _) (f := S.w)
        rw [hs1] at htot; dsimp only [ContinuousLinkSystem.W] at *; linarith
      have hsp : ∑ u : V, S.L u i * S.w u = S.L i i * a + ∑ u ∈ Q, S.L u i * S.w u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1; symm; refine Finset.sum_subset (fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_sdiff.mp hu).2; simp [h] at this,
            Finset.mem_univ _⟩) fun u hu hnQ => ?_
        have hmem : u ∈ ({i, j} : Finset V) ∪ F ∪ Z := by
          by_contra hc; exact hnQ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
        have hne : u ≠ i := Finset.ne_of_mem_erase hu
        have hna : ¬ S.D.adj u i := fun ha => by
          rcases Finset.mem_union.mp hmem with h1 | hZ
          · rcases Finset.mem_union.mp h1 with h2 | hF
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with rfl | rfl
              · exact hne rfl
              · exact S.D.oriented i u hij ha
            · exact hno_tri i j u hij (Finset.mem_filter.mp hF).2 ha
          · exact S.D.oriented i u (Finset.mem_filter.mp (Finset.mem_of_mem_erase hZ)).2 ha
        rw [hL_zero u i hne hna, zero_mul]
      rw [hsp]
      calc S.L i i * a + ∑ u ∈ Q, S.L u i * S.w u
          ≤ a / 3 + ∑ u ∈ Q, S.w u := add_le_add (by nlinarith [S.hL_diag i])
            (Finset.sum_le_sum fun u _ => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 u i))
        _ = a / 3 + (S.W - s - f - z) := by rw [hQ_sum]
    dsimp only [β]; linarith
  have hβj_bound : (4 * y - 3) / 9 ≤ S.β j := by
    have hin : ∑ u : V, S.L u j * S.w u ≤ y / 3 + (S.W - y - f - t) := by
      set Q : Finset V := Finset.univ \ (({j} : Finset V) ∪ F ∪ G)
      have hQ_sum : ∑ u ∈ Q, S.w u = S.W - y - f - t := by
        have hd1 : Disjoint ({j} : Finset V) F := by simp [hj_not_F]
        have hd2 : Disjoint (({j} : Finset V) ∪ F) G := by
          simp [hj_not_G, hF_disj_G]
        have hs1 : ∑ u ∈ ({j} : Finset V) ∪ F ∪ G, S.w u = y + f + t := by
          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        have htot := Finset.sum_sdiff (s₁ := ({j} : Finset V) ∪ F ∪ G) (s₂ := Finset.univ)
          (Finset.subset_univ _) (f := S.w)
        rw [hs1] at htot; dsimp only [ContinuousLinkSystem.W] at *; linarith
      have hsp : ∑ u : V, S.L u j * S.w u = S.L j j * y + ∑ u ∈ Q, S.L u j * S.w u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1; symm; refine Finset.sum_subset (fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_sdiff.mp hu).2; simp [h] at this,
            Finset.mem_univ _⟩) fun u hu hnQ => ?_
        have hmem : u ∈ ({j} : Finset V) ∪ F ∪ G := by
          by_contra hc; exact hnQ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
        have hne : u ≠ j := Finset.ne_of_mem_erase hu
        have hna : ¬ S.D.adj u j := fun ha => by
          rcases Finset.mem_union.mp hmem with h1 | hG
          · rcases Finset.mem_union.mp h1 with h2 | hF
            · exact hne (Finset.mem_singleton.mp h2)
            · exact S.D.oriented j u (Finset.mem_filter.mp hF).2 ha
          · exact hno_tri j k u hjk (Finset.mem_filter.mp hG).2 ha
        rw [hL_zero u j hne hna, zero_mul]
      rw [hsp]
      calc S.L j j * y + ∑ u ∈ Q, S.L u j * S.w u
          ≤ y / 3 + ∑ u ∈ Q, S.w u := add_le_add (by nlinarith [S.hL_diag j])
            (Finset.sum_le_sum fun u _ => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 u j))
        _ = y / 3 + (S.W - y - f - t) := by rw [hQ_sum]
    have h1 : 2 * y / 3 + f + t - 2 ≤ S.β j := by dsimp only [β]; linarith
    linarith [h1, hf_ge, ht_ge]
  -- Case 1: `β_i + ζ ≥ 0` (immediate!)
  rw [hcut_eq]
  by_cases h1 : 0 ≤ S.β i + ζ
  · exact add_nonneg (mul_nonneg ha_pos.le h1) (mul_nonneg hy_pos.le (le_max_left _ _))
  push Not at h1
  -- So `2 s / 3 - 1 < 0`, `z + ζ ≥ 1 - 4 y / 3`, hence `y > 3/4`!
  have h2s_neg : 2 * s / 3 - 1 < 0 := by linarith [hβi_bound, hζ_nn, show 0 ≤ z from Finset.sum_nonneg fun u _ => (S.hw_pos u).le]
  have hy_gt : 3 / 4 < y := by
    have : 2 * s / 3 - 1 + z + ζ < 0 := by linarith
    dsimp only [d, s] at hζ_ge_d ⊢
    linarith [hζ_ge_d, hz_ge_ζ]
  have hβj_pos : 0 < S.β j := by linarith [hβj_bound, hy_gt]
  rw [max_eq_right hβj_pos.le]
  -- Case 2: `a ≤ y / 3` (immediate from `β_i + ζ ≥ 1 - 4y/3` and `β_j ≥ (4y-3)/9`!)
  by_cases hay : a ≤ y / 3
  · have hβi_min : 1 - 4 * y / 3 ≤ S.β i + ζ := by
      dsimp only [d, s] at hζ_ge_d ⊢
      linarith [hβi_bound, hz_ge_ζ, hζ_ge_d]
    nlinarith [hβi_min, hβj_bound, hay, hy_gt]
  push Not at hay
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hy_lt : y < 3 / 2 := by dsimp only [s] at h2s_neg; linarith
  -- Sharp joint bound on `a β_i + y β_j + a ζ`:
  have hjoint : s * (s + f - 2) - a - y ^ 2 / 3 + y * t + δ * m + (1 - y) * z + 2 * a * ζ ≤
      a * (S.β i + ζ) + y * S.β j := by
    have hsum_in : a * (∑ u : V, S.L u i * S.w u) + y * (∑ u : V, S.L u j * S.w u) ≤
        a * (1 - ζ) + y ^ 2 / 3 + a * t + y * z + (m - z) := by
      have hd1 : Disjoint ({i, j} : Finset V) F := by simp [hi_not_F, hj_not_F]
      have hd2 : Disjoint (({i, j} : Finset V) ∪ F) G := by
        simp [hi_not_G, hj_not_G, hF_disj_G]
      have hd3 : Disjoint (({i, j} : Finset V) ∪ F ∪ G) Z := by
        simp [Finset.disjoint_union_left, hi_not_Z, hj_not_Z, hZ_disj_F.symm, hZ_disj_G.symm]
      set R : Finset V := Finset.univ \ (({i, j} : Finset V) ∪ F ∪ G ∪ Z)
      have hR_sum : ∑ u ∈ R, S.w u = m - z := by
        have hs1 : ∑ u ∈ ({i, j} : Finset V) ∪ F ∪ G ∪ Z, S.w u = s + f + t + z := by
          rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_pair hji_ne]
        have htot := Finset.sum_sdiff (s₁ := ({i, j} : Finset V) ∪ F ∪ G ∪ Z) (s₂ := Finset.univ)
          (Finset.subset_univ _) (f := S.w)
        rw [hs1] at htot; dsimp only [m, ContinuousLinkSystem.W] at *; linarith
      have hlhs : a * (∑ u : V, S.L u i * S.w u) + y * (∑ u : V, S.L u j * S.w u) =
          ∑ u : V, S.w u * (a * S.L u i + y * S.L u j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hlhs, ← Finset.sum_sdiff (s₁ := ({i, j} : Finset V) ∪ F ∪ G ∪ Z) (s₂ := Finset.univ)
        (Finset.subset_univ _), Finset.sum_union hd3, Finset.sum_union hd2,
        Finset.sum_union hd1, Finset.sum_pair hji_ne]
      have h_ij : a * (a * S.L i i + y * S.L i j) + y * (a * S.L j i + y * S.L j j) ≤
          a * (1 - ζ) + y ^ 2 / 3 := by
        have hrow_i : S.L i i * a + S.L i j * y + ζ = 1 := by
          have h := S.hLw i
          have hsp : ∑ u : V, S.L i u * S.w u = S.L i i * a + S.L i j * y + ζ := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hji_ne.symm, Finset.mem_univ j⟩),
              add_assoc]
            congr 1; congr 1
            symm; refine Finset.sum_subset (fun u hu => Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu,
              Finset.mem_erase.mpr ⟨fun h => hi_not_Z (h ▸ hu), Finset.mem_univ _⟩⟩) fun u hu hnZ => ?_
            rw [hL_zero i u (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)).symm
              fun ha => hnZ (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩), zero_mul]
          linarith [h, hsp]
        rw [hL_zero j i hji_ne.symm (S.D.oriented i j hij)]
        nlinarith [S.hL_diag j]
      have h_F : ∑ u ∈ F, S.w u * (a * S.L u i + y * S.L u j) = 0 :=
        Finset.sum_eq_zero fun u hu => by
          rw [hL_zero u i (fun h => hi_not_F (h ▸ hu)) (hno_tri i j u hij (Finset.mem_filter.mp hu).2),
            hL_zero u j (fun h => hj_not_F (h ▸ hu)) (S.D.oriented j u (Finset.mem_filter.mp hu).2)]
          ring
      have h_G : ∑ u ∈ G, S.w u * (a * S.L u i + y * S.L u j) ≤ a * t := by
        calc _ ≤ ∑ u ∈ G, S.w u * a := Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (by
                rw [hL_zero u j (fun h => hj_not_G (h ▸ hu)) (hno_tri j k u hjk (Finset.mem_filter.mp hu).2)]
                nlinarith [S.hL_le1 u i]) (S.hw_pos u).le
          _ = a * t := by rw [← Finset.sum_mul]; ring
      have h_Z : ∑ u ∈ Z, S.w u * (a * S.L u i + y * S.L u j) ≤ y * z := by
        calc _ ≤ ∑ u ∈ Z, S.w u * y := Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (by
                rw [hL_zero u i (fun h => hi_not_Z (h ▸ hu)) (S.D.oriented i u (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2)]
                nlinarith [S.hL_le1 u j]) (S.hw_pos u).le
          _ = y * z := by rw [← Finset.sum_mul]; ring
      have h_R : ∑ u ∈ R, S.w u * (a * S.L u i + y * S.L u j) ≤ m - z := by
        calc _ ≤ ∑ u ∈ R, S.w u * 1 := Finset.sum_le_sum fun u hu => by
              have hne_ij : u ≠ i ∧ u ≠ j := by
                have := (Finset.mem_sdiff.mp hu).2
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at this
                exact this.1.1.1
              have hrow_u : S.L u i * a + S.L u j * y ≤ 1 := by
                rw [← S.hLw u]
                calc S.L u i * a + S.L u j * y = ∑ v ∈ ({i, j} : Finset V), S.L u v * S.w v := by
                      rw [Finset.sum_pair hji_ne]
                  _ ≤ ∑ v : V, S.L u v * S.w v :=
                      Finset.sum_le_univ_sum_of_nonneg fun v => mul_nonneg (S.hL_nn u v) (S.hw_pos v).le
              exact mul_le_mul_of_nonneg_left (by linarith) (S.hw_pos u).le
          _ = m - z := by simp [hR_sum]
      linarith [h_ij, h_F, h_G, h_Z, h_R]
    have hW_eq : S.W = s + f + t + m := by dsimp only [m]; ring
    have hlhs : a * S.β i + y * S.β j =
        s * (S.W - 2) - (a * (∑ u : V, S.L u i * S.w u) + y * (∑ u : V, S.L u j * S.w u)) := by
      dsimp only [β, s]; ring
    rw [show a * (S.β i + ζ) + y * S.β j = a * S.β i + y * S.β j + a * ζ by ring, hlhs, hW_eq]
    have hdiff : s * (s + f - 2) - a - y ^ 2 / 3 + y * t + δ * m + (1 - y) * z + 2 * a * ζ =
        s * (s + f + t + m - 2) - (a * (1 - ζ) + y ^ 2 / 3 + a * t + y * z + (m - z)) + a * ζ := by
      dsimp only [δ, s]; ring
    linarith [hsum_in, hdiff]
  -- Close directly with Turn 28 `(18)`!
  have h18 : -((3 - y) / 3) * d + (4 * y - 3) / 9 + δ * (20 * y - 15) / 27 + 3 * a * max 0 d ≤
      s * (s + f - 2) - a - y ^ 2 / 3 + y * t + δ * m + (1 - y) * z + 2 * a * ζ := by
    have h1' : s * (s + f - 2) - a - y ^ 2 / 3 + y * t + δ * (z + (1 - a - t / 3)) +
        (1 - y) * z + 2 * a * ζ ≤
        s * (s + f - 2) - a - y ^ 2 / 3 + y * t + δ * m + (1 - y) * z + 2 * a * ζ := by
      have hm_ge' : z + (1 - a - t / 3) ≤ m := by linarith [hm_z_ge]
      have hdm : δ * (z + (1 - a - t / 3)) ≤ δ * m := mul_le_mul_of_nonneg_left hm_ge' hδ_pos.le
      linarith [hdm]
    have h2' : 0 ≤ y - δ / 3 := by
      have hδ_eq : δ = s - 1 := rfl
      linarith [hδ_eq, h2s_neg]
    have h3' : 0 ≤ s - (y - δ / 3) / 3 := by
      have hδ_eq : δ = s - 1 := rfl
      linarith [hδ_eq, h2s_neg, hy_gt]
    have hstep_t : s * (s + f - 2) - a - y ^ 2 / 3 + y * (1 - f / 3) +
        δ * (z + (1 - a - (1 - f / 3) / 3)) + (1 - y) * z + 2 * a * ζ ≤
        s * (s + f - 2) - a - y ^ 2 / 3 + y * t +
        δ * (z + (1 - a - t / 3)) + (1 - y) * z + 2 * a * ζ := by
      have hprod := mul_le_mul_of_nonneg_left (show 1 - f / 3 ≤ t from ht_ge) h2'
      linarith [hprod]
    have hstep_f : s * (s + (1 - y / 3) - 2) - a - y ^ 2 / 3 + y * (1 - (1 - y / 3) / 3) +
        δ * (z + (1 - a - (1 - (1 - y / 3) / 3) / 3)) + (1 - y) * z + 2 * a * ζ ≤
        s * (s + f - 2) - a - y ^ 2 / 3 + y * (1 - f / 3) +
        δ * (z + (1 - a - (1 - f / 3) / 3)) + (1 - y) * z + 2 * a * ζ := by
      have hprod := mul_le_mul_of_nonneg_left hf_ge h3'
      linarith [hprod]
    have hstep_z : s * (s + (1 - y / 3) - 2) - a - y ^ 2 / 3 + y * (1 - (1 - y / 3) / 3) +
        δ * (1 - a - (1 - (1 - y / 3) / 3) / 3) + 3 * a * max 0 d ≤
        s * (s + (1 - y / 3) - 2) - a - y ^ 2 / 3 + y * (1 - (1 - y / 3) / 3) +
        δ * (z + (1 - a - (1 - (1 - y / 3) / 3) / 3)) + (1 - y) * z + 2 * a * ζ := by
      have hδy : δ + (1 - y) = a := by dsimp only [δ, s]; ring
      have hδz : δ * z + (1 - y) * z = a * z := by rw [← add_mul, hδy]
      have hz_dp : max 0 d ≤ z := le_trans hζ_ge_dp hz_ge_ζ
      have hm1 : a * max 0 d ≤ a * z := mul_le_mul_of_nonneg_left hz_dp ha_pos.le
      have hm2 : (2 * a) * max 0 d ≤ (2 * a) * ζ := mul_le_mul_of_nonneg_left hζ_ge_dp (by linarith [ha_pos])
      linarith [hδz, hm1, hm2]
    have halg : s * (s + (1 - y / 3) - 2) - a - y ^ 2 / 3 + y * (1 - (1 - y / 3) / 3) +
        δ * (1 - a - (1 - (1 - y / 3) / 3) / 3) =
        -((3 - y) / 3) * d + (4 * y - 3) / 9 + δ * (20 * y - 15) / 27 := by
      dsimp only [δ, s, d]; ring
    linarith [h1', hstep_t, hstep_f, hstep_z, halg]
  have hd_term : 0 ≤ -((3 - y) / 3) * d + 3 * a * max 0 d := by
    by_cases hd0 : d ≤ 0
    · rw [max_eq_left hd0]; nlinarith
    · push Not at hd0; rw [max_eq_right hd0.le]; nlinarith [hay, hy_gt]
  have hpos_rest : 0 ≤ (4 * y - 3) / 9 + δ * (20 * y - 15) / 27 := by
    nlinarith [hy_gt, hδ_pos]
  linarith [hjoint, h18, hd_term, hpos_rest]

/-- **Theorem 8b — Turn 28 §6: Direct Repayment for Arbitrarily Large Groups!**
If a group `T` of debtors has common successor `j`, all off-diagonal exits in `T ∪ {j}`,
an internal row with outgoing rate `≤ a/3`, an internal row with incoming rate `≤ a/3`, and
`W ≥ 3` with some `k ∈ O_j` having internal outgoing rate in `O_j` at most `w(O_j) / 3`,
then `j` alone pays ALL of `T` within both its budget (`∑_T w_i (-β_i) < w_j β_j`) and every
individual link (`-β_i < w_j L_{ij}`)! -/
theorem direct_repayment_group_arbitrary_order
    (T : Finset V) (j k : V) (hT_ne : T.Nonempty) (hj_not_T : j ∉ T)
    (hT_debt : ∀ i ∈ T, S.β i < 0)
    (hT_to_j : ∀ i ∈ T, S.D.adj i j)
    (hT_exits : ∀ i ∈ T, ∀ u : V, u ≠ i → u ≠ j → S.D.adj i u → u ∈ T)
    (hlow_out : ∃ i ∈ T, ∑ u ∈ T, S.L i u * S.w u ≤ (∑ u ∈ T, S.w u) / 3)
    (hlow_in : ∃ i ∈ T, ∑ u ∈ T, S.L u i * S.w u ≤ (∑ u ∈ T, S.w u) / 3)
    (hW_ge3 : 3 ≤ S.W)
    (hk_mem : k ∈ S.D.out j)
    (hF_low_out : ∑ u ∈ S.D.out j, S.L k u * S.w u ≤ (∑ u ∈ S.D.out j, S.w u) / 3) :
    (∀ i ∈ T, -S.β i < S.w j * S.L i j) ∧
    (∑ i ∈ T, S.w i * (-S.β i) < S.w j * S.β j) := by
  have hL_zero : ∀ u v, u ≠ v → ¬ S.D.adj u v → S.L u v = 0 := fun u v hne hna =>
    le_antisymm (by by_contra hc; push Not at hc; exact hna (S.hL_supp u v hne hc)) (S.hL_nn u v)
  have hno_tri : ∀ a b c, S.D.adj a b → S.D.adj b c → ¬ S.D.adj c a := fun a b c h1 h2 h3 =>
    S.hQF 3 (by norm_num) (by norm_num) a ⟨b, h1, ⟨c, h2, ⟨a, h3, rfl⟩⟩⟩
  set F : Finset V := S.D.out j
  set G : Finset V := S.D.out k \ F
  set a : ℝ := ∑ u ∈ T, S.w u
  set y : ℝ := S.w j
  set f : ℝ := ∑ u ∈ F, S.w u
  set t : ℝ := ∑ u ∈ G, S.w u
  set s : ℝ := a + y
  set m : ℝ := S.W - s - f - t
  have ha_pos : 0 < a := Finset.sum_pos (fun u _ => S.hw_pos u) hT_ne
  have hy_pos : 0 < y := S.hw_pos j
  have hT_disj_F : Disjoint T F := Finset.disjoint_left.mpr fun u huT huF =>
    S.D.oriented u j (hT_to_j u huT) (Finset.mem_filter.mp huF).2
  have hT_disj_G : Disjoint T G := Finset.disjoint_left.mpr fun u huT huG =>
    hno_tri u j k (hT_to_j u huT) (Finset.mem_filter.mp hk_mem).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp huG).1).2
  have hj_not_F : j ∉ F := fun h => S.D.loopless j (Finset.mem_filter.mp h).2
  have hj_not_G : j ∉ G := fun h =>
    S.D.oriented j k (Finset.mem_filter.mp hk_mem).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
  have hF_disj_G : Disjoint F G := Finset.sdiff_disjoint.symm
  -- `y ≥ 1 - a / 3` from low outgoing row
  have hy_ge : 1 - a / 3 ≤ y := by
    obtain ⟨i0, hi0, hlo⟩ := hlow_out
    have hrow := S.hLw i0
    have hsp : ∑ u : V, S.L i0 u * S.w u = (∑ u ∈ T, S.L i0 u * S.w u) + S.L i0 j * y := by
      have hun := Finset.sum_union (Finset.disjoint_singleton_right.mpr hj_not_T) (f := fun u => S.L i0 u * S.w u)
      rw [Finset.sum_singleton] at hun
      rw [← hun]; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hn => ?_
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hn
      have hne : i0 ≠ u := fun h => hn.1 (h ▸ hi0)
      rw [hL_zero i0 u hne fun ha => hn.1 (hT_exits i0 hi0 u hne.symm hn.2 ha), zero_mul]
    linarith [hrow, hsp, hlo, mul_le_of_le_one_left hy_pos.le (S.hL_le1 i0 j)]
  -- `1 < s < 3 / 2`, `y > 3 / 4`, `a < 3 / 4` from low incoming row
  have hs_bounds : 1 < s ∧ s < 3 / 2 ∧ 3 / 4 < y ∧ a < 3 / 4 := by
    obtain ⟨i0, hi0, hli⟩ := hlow_in
    have hβ_neg : S.β i0 < 0 := hT_debt i0 hi0
    have hF_miss_i0 : ∀ u ∈ F, S.L u i0 = 0 := fun u huF =>
      hL_zero u i0 (fun h => Finset.disjoint_left.mp hT_disj_F hi0 (h ▸ huF))
        (hno_tri i0 j u (hT_to_j i0 hi0) (Finset.mem_filter.mp huF).2)
    have hsp : ∑ u : V, S.L u i0 * S.w u ≤ (∑ u ∈ T, S.L u i0 * S.w u) + (S.W - s - f) := by
      set Q : Finset V := Finset.univ \ (T ∪ {j} ∪ F)
      have hQ_sum : ∑ u ∈ Q, S.w u = S.W - s - f := by
        have hd1 : Disjoint T ({j} : Finset V) := Finset.disjoint_singleton_right.mpr hj_not_T
        have hd2 : Disjoint (T ∪ {j}) F := Finset.disjoint_union_left.mpr ⟨hT_disj_F, Finset.disjoint_singleton_left.mpr hj_not_F⟩
        have hs1 : ∑ u ∈ T ∪ {j} ∪ F, S.w u = s + f := by
          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        have htot := Finset.sum_sdiff (s₁ := T ∪ {j} ∪ F) (s₂ := Finset.univ)
          (Finset.subset_univ _) (f := S.w)
        rw [hs1] at htot; dsimp only [ContinuousLinkSystem.W] at *; linarith
      have hd1 : Disjoint T ({j} : Finset V) := Finset.disjoint_singleton_right.mpr hj_not_T
      have hd2 : Disjoint (T ∪ {j}) F := Finset.disjoint_union_left.mpr ⟨hT_disj_F, Finset.disjoint_singleton_left.mpr hj_not_F⟩
      rw [← Finset.sum_sdiff (s₁ := T ∪ {j} ∪ F) (s₂ := Finset.univ) (Finset.subset_univ _),
        Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
        hL_zero j i0 (fun h => hj_not_T (h ▸ hi0)) (S.D.oriented i0 j (hT_to_j i0 hi0)),
        zero_mul, add_zero,
        show ∑ u ∈ F, S.L u i0 * S.w u = 0 from Finset.sum_eq_zero fun u hu => by rw [hF_miss_i0 u hu, zero_mul],
        add_zero]
      have hQ_le : ∑ u ∈ Q, S.L u i0 * S.w u ≤ S.W - s - f := by
        rw [← hQ_sum]
        exact Finset.sum_le_sum fun u _ => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 u i0)
      linarith
    have hf_ge : 1 - y / 3 ≤ f := by
      have h := S.hLw j
      have hsp' : ∑ u : V, S.L j u * S.w u = S.L j j * y + ∑ u ∈ F, S.L j u * S.w u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1; symm; refine Finset.sum_subset (fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => hj_not_F (h ▸ hu), Finset.mem_univ _⟩) fun u hu hnF => ?_
        rw [hL_zero j u (Finset.ne_of_mem_erase hu).symm
          (fun ha => hnF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)), zero_mul]
      linarith [h, hsp', mul_le_mul_of_nonneg_right (S.hL_diag j) hy_pos.le,
        Finset.sum_le_sum fun u (_ : u ∈ F) => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 j u)]
    have h2s_lt : 2 * s / 3 - 1 < 0 := by
      dsimp only [β, s] at hβ_neg ⊢; linarith [hsp, hli, hf_ge]
    refine ⟨by linarith [hy_ge], by linarith [h2s_lt], by linarith [hy_ge, h2s_lt], by linarith [hy_ge, h2s_lt]⟩
  obtain ⟨hs_gt1, hs_lt, hy_gt, ha_lt⟩ := hs_bounds
  -- Individual link bound: `-β_i < y L_{ij}` for every `i ∈ T`
  have hlinks : ∀ i ∈ T, -S.β i < y * S.L i j := by
    intro i hi
    set bi : ℝ := ∑ u ∈ T, S.L u i * S.w u
    set ci : ℝ := ∑ u ∈ T, S.L i u * S.w u
    have hbc_le : bi + ci ≤ a := by
      dsimp only [bi, ci, a]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hui : u = i
      · subst hui; nlinarith [S.hL_diag u, S.hw_pos u]
      · by_cases h1 : S.D.adj u i
        · rw [hL_zero i u (Ne.symm hui) (S.D.oriented u i h1), zero_mul, add_zero]
          exact mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 u i)
        · rw [hL_zero u i hui h1, zero_mul, zero_add]
          exact mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 i u)
    have hrow_i : ci + y * S.L i j = 1 := by
      have h := S.hLw i
      have hsp : ∑ u : V, S.L i u * S.w u = ci + y * S.L i j := by
        have hun := Finset.sum_union (Finset.disjoint_singleton_right.mpr hj_not_T) (f := fun u => S.L i u * S.w u)
        rw [Finset.sum_singleton] at hun
        calc ∑ u : V, S.L i u * S.w u
            = ∑ u ∈ T ∪ {j}, S.L i u * S.w u := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hn => ?_
                simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hn
                have hne : i ≠ u := fun h => hn.1 (h ▸ hi)
                rw [hL_zero i u hne fun ha => hn.1 (hT_exits i hi u hne.symm hn.2 ha), zero_mul]
          _ = ci + y * S.L i j := by rw [hun]; dsimp only [ci, y]; ring
      linarith
    have hf_ge : 1 - y / 3 ≤ f := by
      have h := S.hLw j
      have hsp' : ∑ u : V, S.L j u * S.w u = S.L j j * y + ∑ u ∈ F, S.L j u * S.w u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1; symm; refine Finset.sum_subset (fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => hj_not_F (h ▸ hu), Finset.mem_univ _⟩) fun u hu hnF => ?_
        rw [hL_zero j u (Finset.ne_of_mem_erase hu).symm
          (fun ha => hnF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)), zero_mul]
      linarith [h, hsp', mul_le_mul_of_nonneg_right (S.hL_diag j) hy_pos.le,
        Finset.sum_le_sum fun u (_ : u ∈ F) => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 j u)]
    have hβi_ge : a + 2 * y / 3 - 1 - bi ≤ S.β i := by
      set Q : Finset V := Finset.univ \ (T ∪ {j} ∪ F)
      have hQ_sum : ∑ u ∈ Q, S.w u = S.W - s - f := by
        have hd1 : Disjoint T ({j} : Finset V) := Finset.disjoint_singleton_right.mpr hj_not_T
        have hd2 : Disjoint (T ∪ {j}) F := Finset.disjoint_union_left.mpr ⟨hT_disj_F, Finset.disjoint_singleton_left.mpr hj_not_F⟩
        have hs1 : ∑ u ∈ T ∪ {j} ∪ F, S.w u = s + f := by
          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        have htot := Finset.sum_sdiff (s₁ := T ∪ {j} ∪ F) (s₂ := Finset.univ) (Finset.subset_univ _) (f := S.w)
        rw [hs1] at htot; dsimp only [ContinuousLinkSystem.W] at *; linarith
      have hd1 : Disjoint T ({j} : Finset V) := Finset.disjoint_singleton_right.mpr hj_not_T
      have hd2 : Disjoint (T ∪ {j}) F := Finset.disjoint_union_left.mpr ⟨hT_disj_F, Finset.disjoint_singleton_left.mpr hj_not_F⟩
      have hsp : ∑ u : V, S.L u i * S.w u ≤ bi + (S.W - s - f) := by
        rw [← Finset.sum_sdiff (s₁ := T ∪ {j} ∪ F) (s₂ := Finset.univ) (Finset.subset_univ _),
          Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
          hL_zero j i (fun h => hj_not_T (h ▸ hi)) (S.D.oriented i j (hT_to_j i hi)), zero_mul, add_zero,
          show ∑ u ∈ F, S.L u i * S.w u = 0 from Finset.sum_eq_zero fun u hu => by
            rw [hL_zero u i (fun h => Finset.disjoint_left.mp hT_disj_F hi (h ▸ hu))
              (hno_tri i j u (hT_to_j i hi) (Finset.mem_filter.mp hu).2), zero_mul], add_zero]
        have : ∑ u ∈ Q, S.L u i * S.w u ≤ S.W - s - f := by
          rw [← hQ_sum]; exact Finset.sum_le_sum fun u _ => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 u i)
        linarith
      dsimp only [β, s] at *; linarith [hsp, hf_ge]
    linarith [hβi_ge, hbc_le, hrow_i, hy_gt]
  -- Budget bound: `∑_{u ∈ T ∪ {j}} w_u β_u > 0`!
  have hf_ge : 1 - y / 3 ≤ f := by
    have h := S.hLw j
    have hsp' : ∑ u : V, S.L j u * S.w u = S.L j j * y + ∑ u ∈ F, S.L j u * S.w u := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1; symm; refine Finset.sum_subset (fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => hj_not_F (h ▸ hu), Finset.mem_univ _⟩) fun u hu hnF => ?_
      rw [hL_zero j u (Finset.ne_of_mem_erase hu).symm
        (fun ha => hnF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)), zero_mul]
    linarith [h, hsp', mul_le_mul_of_nonneg_right (S.hL_diag j) hy_pos.le,
      Finset.sum_le_sum fun u (_ : u ∈ F) => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 j u)]
  have ht_ge : 1 - f / 3 ≤ t := by
    have h := S.hLw k
    have hsp' : ∑ u : V, S.L k u * S.w u =
        (∑ u ∈ F, S.L k u * S.w u) + ∑ u ∈ G, S.L k u * S.w u := by
      rw [← Finset.sum_union hF_disj_G]; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hn => ?_
      simp only [Finset.mem_union, not_or] at hn
      have hne : k ≠ u := fun h => hn.1 (h ▸ hk_mem)
      rw [hL_zero k u hne fun ha => hn.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hn.1⟩), zero_mul]
    linarith [h, hsp', hF_low_out, Finset.sum_le_sum fun u (_ : u ∈ G) =>
      mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 k u)]
  have hm_ge : 3 - s - f - t ≤ m := by dsimp only [m]; linarith [hW_ge3]
  have hsum_pos : 0 < ∑ u ∈ T ∪ {j}, S.w u * S.β u := by
    set R : Finset V := Finset.univ \ (T ∪ {j} ∪ F ∪ G)
    have hd1 : Disjoint T ({j} : Finset V) := Finset.disjoint_singleton_right.mpr hj_not_T
    have hd2 : Disjoint (T ∪ {j}) F := Finset.disjoint_union_left.mpr ⟨hT_disj_F, Finset.disjoint_singleton_left.mpr hj_not_F⟩
    have hd3 : Disjoint (T ∪ {j} ∪ F) G := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hT_disj_G, Finset.disjoint_singleton_left.mpr hj_not_G⟩, hF_disj_G⟩
    have hR_sum : ∑ u ∈ R, S.w u = m := by
      have hs1 : ∑ u ∈ T ∪ {j} ∪ F ∪ G, S.w u = s + f + t := by
        rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have htot := Finset.sum_sdiff (s₁ := T ∪ {j} ∪ F ∪ G) (s₂ := Finset.univ) (Finset.subset_univ _) (f := S.w)
      rw [hs1] at htot; dsimp only [m, ContinuousLinkSystem.W] at *; linarith
    have hsum_in : ∑ u ∈ T ∪ {j}, S.w u * (∑ v : V, S.L v u * S.w v) ≤
        a + y ^ 2 / 3 + a * t + m := by
      rw [Finset.sum_congr rfl fun u _ => rfl]
      calc _ = ∑ v : V, S.w v * (∑ u ∈ T ∪ {j}, S.L v u * S.w u) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
        _ = (∑ v ∈ T, S.w v * ∑ u ∈ T ∪ {j}, S.L v u * S.w u) +
            y * (∑ u ∈ T ∪ {j}, S.L j u * S.w u) +
            (∑ v ∈ F, S.w v * ∑ u ∈ T ∪ {j}, S.L v u * S.w u) +
            (∑ v ∈ G, S.w v * ∑ u ∈ T ∪ {j}, S.L v u * S.w u) +
            (∑ v ∈ R, S.w v * ∑ u ∈ T ∪ {j}, S.L v u * S.w u) := by
            rw [← Finset.sum_sdiff (s₁ := T ∪ {j} ∪ F ∪ G) (s₂ := Finset.univ) (Finset.subset_univ _),
              Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]; ring
        _ ≤ a + y ^ 2 / 3 + 0 + a * t + m := by
            refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
            · calc _ ≤ ∑ v ∈ T, S.w v * 1 := Finset.sum_le_sum (fun v _ =>
                    mul_le_mul_of_nonneg_left (by
                      rw [← S.hLw v]
                      exact Finset.sum_le_univ_sum_of_nonneg fun u => mul_nonneg (S.hL_nn v u) (S.hw_pos u).le)
                      (S.hw_pos v).le)
                _ = a := by simp [a]
            · rw [Finset.sum_union hd1, Finset.sum_singleton]
              rw [Finset.sum_eq_zero fun u hu => by
                rw [hL_zero j u (fun h => hj_not_T (h ▸ hu)) (S.D.oriented u j (hT_to_j u hu)), zero_mul], zero_add]
              nlinarith [S.hL_diag j]
            · exact le_of_eq (Finset.sum_eq_zero fun v hv => by
                rw [Finset.sum_union hd1, Finset.sum_singleton,
                  show ∑ u ∈ T, S.L v u * S.w u = 0 from Finset.sum_eq_zero fun u hu => by
                    rw [hL_zero v u (fun h => Finset.disjoint_left.mp hT_disj_F hu (h ▸ hv))
                      (hno_tri u j v (hT_to_j u hu) (Finset.mem_filter.mp hv).2), zero_mul],
                  zero_add,
                  hL_zero v j (fun h => hj_not_F (h ▸ hv)) (S.D.oriented j v (Finset.mem_filter.mp hv).2)]
                ring)
            · calc _ ≤ ∑ v ∈ G, S.w v * a := Finset.sum_le_sum fun v hv =>
                    mul_le_mul_of_nonneg_left (by
                      rw [Finset.sum_union hd1, Finset.sum_singleton,
                        hL_zero v j (fun h => hj_not_G (h ▸ hv))
                          (hno_tri j k v (Finset.mem_filter.mp hk_mem).2
                            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2), zero_mul, add_zero]
                      exact Finset.sum_le_sum fun u _ => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 v u))
                      (S.hw_pos v).le
                _ = a * t := by rw [← Finset.sum_mul]; ring
            · calc _ ≤ ∑ v ∈ R, S.w v * 1 := Finset.sum_le_sum fun v _ =>
                    mul_le_mul_of_nonneg_left (by
                      rw [← S.hLw v]
                      exact Finset.sum_le_univ_sum_of_nonneg fun u => mul_nonneg (S.hL_nn v u) (S.hw_pos u).le)
                      (S.hw_pos v).le
                _ = m := by simp [hR_sum]
        _ = _ := by ring
    have hlow : s * (s + f - 2) - a - y ^ 2 / 3 + y * t + (s - 1) * m ≤
        ∑ u ∈ T ∪ {j}, S.w u * S.β u := by
      have hW_eq : S.W = s + f + t + m := by dsimp only [m]; ring
      have hlhs : ∑ u ∈ T ∪ {j}, S.w u * S.β u =
          s * (S.W - 2) - ∑ u ∈ T ∪ {j}, S.w u * (∑ v : V, S.L v u * S.w v) := by
        dsimp only [β]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [Finset.sum_union hd1, Finset.sum_singleton]
      rw [hlhs]
      have hSW : s * (S.W - 2) = s * (s + f + t + m - 2) := by rw [hW_eq]
      have hdiff : s * (s + f - 2) - a - y ^ 2 / 3 + y * t + (s - 1) * m =
          s * (s + f + t + m - 2) - (a + y ^ 2 / 3 + a * t + m) := by
        dsimp only [s]; ring
      linarith [hsum_in, hSW, hdiff]
    have h1' : s * (s + f - 2) - a - y ^ 2 / 3 + y * t + (s - 1) * (3 - s - f - t) ≤
        s * (s + f - 2) - a - y ^ 2 / 3 + y * t + (s - 1) * m := by nlinarith [hm_ge, hs_gt1]
    have h2' : 0 ≤ 1 - a := by linarith [ha_lt]
    have h3' : s * (s + f - 2) - a - y ^ 2 / 3 + y * (1 - f / 3) + (s - 1) * (3 - s - f - (1 - f / 3)) ≤
        s * (s + f - 2) - a - y ^ 2 / 3 + y * t + (s - 1) * (3 - s - f - t) := by
      have : y - (s - 1) = 1 - a := by dsimp only [s]; ring
      nlinarith [ht_ge, h2']
    have h4' : 0 ≤ 1 - (1 - a) / 3 := by linarith [ha_lt]
    have h5' : s * (s + (1 - y / 3) - 2) - a - y ^ 2 / 3 + y * (1 - (1 - y / 3) / 3) +
        (s - 1) * (3 - s - (1 - y / 3) - (1 - (1 - y / 3) / 3)) ≤
        s * (s + f - 2) - a - y ^ 2 / 3 + y * (1 - f / 3) + (s - 1) * (3 - s - f - (1 - f / 3)) := by
      have : s - (s - 1) - (y - (s - 1)) / 3 = 1 - (1 - a) / 3 := by dsimp only [s]; ring
      nlinarith [hf_ge, h4']
    have halg : s * (s + (1 - y / 3) - 2) - a - y ^ 2 / 3 + y * (1 - (1 - y / 3) / 3) +
        (s - 1) * (3 - s - (1 - y / 3) - (1 - (1 - y / 3) / 3)) =
        ((3 - y) * (a + 3 * y - 3) + 4 * y - 3) / 9 := by dsimp only [s]; ring
    have hpos : 0 < ((3 - y) * (a + 3 * y - 3) + 4 * y - 3) / 9 := by
      have : 0 ≤ a + 3 * y - 3 := by linarith [hy_ge]
      nlinarith [hy_gt, ha_lt]
    linarith [hlow, h1', h3', h5', halg, hpos]
  rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hj_not_T), Finset.sum_singleton] at hsum_pos
  refine ⟨hlinks, ?_⟩
  have hneg_sum : ∑ i ∈ T, S.w i * (-S.β i) = -(∑ i ∈ T, S.w i * S.β i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end ContinuousLinkSystem

/-! ## §6b. Turn 28 §6: Exact `CH(3)` Equivalences -/

/-- Ordinary `CH(3)`: every nonempty finite triangle-free oriented digraph has a vertex with
`1 + 3 d_i^+ ≤ |V|`. -/
def OrdinaryCH3 : Prop :=
  ∀ (n : ℕ) (D : OrientedDigraph (Fin n)), 0 < n → D.QFree 3 →
    ∃ i : Fin n, 1 + 3 * (D.out i).card ≤ n

/-- Direct repayment `(17)` for a debtor set `X`:
`∑_{i ∈ X} w_i (-β_i) ≤ ∑_j w_j min(max(0, β_j), ∑_{i ∈ X} w_i L_{ij})`. -/
def DirectRepaymentAt {V : Type*} [Fintype V] [DecidableEq V]
    (S : ContinuousLinkSystem V) (X : Finset V) : Prop :=
  ∑ i ∈ X, S.w i * (-S.β i) ≤
    ∑ j : V, S.w j * min (max 0 (S.β j)) (∑ i ∈ X, S.w i * S.L i j)

/-- **Theorem 9 — Turn 28 §6: Exact Equivalence Between `CH(3)` and Singleton 1-Successor Direct Repayment!**
(Plus the 4-cycle two-debtor equivalence!)
1. `OrdinaryCH3 ↔ (∀ n, ∀ S : ContinuousLinkSystem (Fin n), ∀ i j, S.β i < 0 → S.D.out i = {j} → DirectRepaymentAt S {i})`!
2. `OrdinaryCH3 →` every two-debtor pair in a 4-cycle group `T` with sole external exit `j` satisfies `DirectRepaymentAt S X`!
3. Reverse direction from a strict weighted `CH(3)` failure (`B p = 1, p > 0, 1/3 < P < 1`) builds an
   explicit double `C_4`-substitution whose singleton cell `1` (or 4-cycle cell `1`) violates
   `DirectRepaymentAt`! -/
theorem CH3_iff_singleton_one_succ_direct_repayment :
    (∀ (n : ℕ) (D : OrientedDigraph (Fin n)), 0 < n → D.QFree 3 →
      ∀ (x : Fin n → ℝ), (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
        ∃ i : Fin n, x i + 3 * D.outSum x i ≤ ∑ j : Fin n, x j) →
    (∀ (n : ℕ) (S : ContinuousLinkSystem (Fin n)), ∀ i j : Fin n,
      S.β i < 0 → S.D.out i = {j} → DirectRepaymentAt S {i}) := by
  intro hNoWeighted n S i j hβi hout_i
  have hL_zero : ∀ u v, u ≠ v → ¬ S.D.adj u v → S.L u v = 0 := fun u v hne hna =>
    le_antisymm (by by_contra hc; push Not at hc; exact hna (S.hL_supp u v hne hc)) (S.hL_nn u v)
  have hij : S.D.adj i j := by
    have : j ∈ S.D.out i := by rw [hout_i]; exact Finset.mem_singleton_self j
    exact (Finset.mem_filter.mp this).2
  have hji_ne : i ≠ j := fun h => S.D.loopless i (h ▸ hij)
  have hlow_out_subset : ∀ (T : Finset (Fin n)), T.Nonempty →
      ∃ u ∈ T, ∑ v ∈ T, S.L u v * S.w v ≤ (∑ v ∈ T, S.w v) / 3 := by
    intro T hT
    set m := T.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hT
    let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let DT : OrientedDigraph (Fin m) :=
      { adj := fun a b => S.D.adj (e a).1 (e b).1
        decAdj := fun a b => S.D.decAdj (e a).1 (e b).1
        loopless := fun a => S.D.loopless (e a).1
        oriented := fun a b => S.D.oriented (e a).1 (e b).1 }
    have hQT : DT.QFree 3 := fun k hk1 hk2 a hw =>
      S.hQF k hk1 hk2 (e a).1 (by
        have hlift : ∀ r (x y : Fin m), DT.HasWalk r x y → S.D.HasWalk r (e x).1 (e y).1 := by
          intro r; induction r with
          | zero => intro x y h; subst h; rfl
          | succ r ihr => intro x y ⟨w, h1, h2⟩; exact ⟨(e w).1, h1, ihr w y h2⟩
        exact hlift k a a hw)
    let x : Fin m → ℝ := fun a => S.w (e a).1
    obtain ⟨a0, ha0⟩ := hNoWeighted m DT hm_pos hQT x (fun a => (S.hw_pos (e a).1).le)
      ⟨⟨0, hm_pos⟩, S.hw_pos (e ⟨0, hm_pos⟩).1⟩
    refine ⟨(e a0).1, (e a0).2, ?_⟩
    have hsum_x : ∑ b : Fin m, x b = ∑ v ∈ T, S.w v := by
      calc ∑ b : Fin m, S.w (e b).1 = ∑ v : T, S.w v.1 := Equiv.sum_comp e (fun v => S.w v.1)
        _ = ∑ v ∈ T, S.w v := Finset.sum_coe_sort T S.w
    have hout_eq : DT.outSum x a0 = ∑ v ∈ T.filter (S.D.adj (e a0).1), S.w v := by
      simp only [OrientedDigraph.outSum, OrientedDigraph.out, Finset.sum_filter]
      calc ∑ b : Fin m, (if S.D.adj (e a0).1 (e b).1 then S.w (e b).1 else 0)
          = ∑ v : T, (if S.D.adj (e a0).1 v.1 then S.w v.1 else 0) := Equiv.sum_comp e (fun v => if S.D.adj (e a0).1 v.1 then S.w v.1 else 0)
        _ = ∑ v ∈ T, (if S.D.adj (e a0).1 v then S.w v else 0) := Finset.sum_coe_sort T (fun v => if S.D.adj (e a0).1 v then S.w v else 0)
    rw [hsum_x, hout_eq] at ha0
    have h2 : ∑ v ∈ T, S.L (e a0).1 v * S.w v ≤
        S.w (e a0).1 / 3 + ∑ v ∈ T.filter (S.D.adj (e a0).1), S.w v := by
      rw [← Finset.add_sum_erase T _ (e a0).2]
      refine add_le_add (by nlinarith [S.hL_diag (e a0).1, S.hw_pos (e a0).1]) ?_
      have hsub : T.filter (S.D.adj (e a0).1) ⊆ T.erase (e a0).1 := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => S.D.loopless (e a0).1 (h ▸ (Finset.mem_filter.mp hv).2),
          (Finset.mem_filter.mp hv).1⟩
      rw [← Finset.sum_subset hsub (fun v hv hna => by
        have hne : (e a0).1 ≠ v := (Finset.ne_of_mem_erase hv).symm
        rw [hL_zero (e a0).1 v hne (fun ha => hna (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv, ha⟩)), zero_mul])]
      exact Finset.sum_le_sum fun v _ => mul_le_of_le_one_left (S.hw_pos v).le (S.hL_le1 (e a0).1 v)
    linarith
  have hW_ge3 : 3 ≤ S.W := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    obtain ⟨u, _, hlo⟩ := hlow_out_subset Finset.univ hne
    have h1 := S.hLw u
    dsimp only [ContinuousLinkSystem.W]; linarith
  have hF_ne : (S.D.out j).Nonempty := by
    by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc
    have hrow := S.hLw j
    have hy_ge : 3 ≤ S.w j := by
      have : ∑ u : Fin n, S.L j u * S.w u = S.L j j * S.w j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        rw [Finset.sum_eq_zero fun u hu => by
          rw [hL_zero j u (Finset.ne_of_mem_erase hu).symm
            (fun ha => by have : u ∈ S.D.out j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩; simp [hc] at this),
            zero_mul], add_zero]
      nlinarith [S.hL_diag j, S.hw_pos j]
    have hβ_ge : 0 ≤ S.β i := by
      have hrow_i := S.hLw i
      have h1 : S.L i i * S.w i + S.L i j * S.w j = 1 := by
        rw [← hrow_i]
        calc S.L i i * S.w i + S.L i j * S.w j
            = S.L i i * S.w i + (S.L i j * S.w j + ∑ u ∈ (Finset.univ.erase i).erase j, S.L i u * S.w u) := by
                rw [Finset.sum_eq_zero fun u hu => by
                  rw [hL_zero i u (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)).symm
                    (fun ha => by
                      have : u ∈ S.D.out i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
                      rw [hout_i, Finset.mem_singleton] at this
                      exact Finset.ne_of_mem_erase hu this), zero_mul], add_zero]
          _ = S.L i i * S.w i + ∑ u ∈ Finset.univ.erase i, S.L i u * S.w u := by
                rw [Finset.add_sum_erase (Finset.univ.erase i) (fun u => S.L i u * S.w u)
                  (Finset.mem_erase.mpr ⟨hji_ne.symm, Finset.mem_univ j⟩)]
          _ = ∑ u : Fin n, S.L i u * S.w u :=
                Finset.add_sum_erase Finset.univ (fun u => S.L i u * S.w u) (Finset.mem_univ i)
      have hsum_in : ∑ u : Fin n, S.L u i * S.w u ≤ S.w i / 3 + (S.W - S.w i - S.w j) := by
        set Q := (Finset.univ.erase i).erase j
        have hQ : ∑ u ∈ Q, S.w u = S.W - S.w i - S.w j := by
          have := (Finset.add_sum_erase Finset.univ S.w (Finset.mem_univ i)).symm
          have h2 := (Finset.add_sum_erase (Finset.univ.erase i) S.w (Finset.mem_erase.mpr ⟨hji_ne.symm, Finset.mem_univ j⟩)).symm
          dsimp only [ContinuousLinkSystem.W]; linarith
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hji_ne.symm, Finset.mem_univ j⟩),
          hL_zero j i hji_ne.symm (S.D.oriented i j hij), zero_mul, zero_add]
        exact add_le_add (by nlinarith [S.hL_diag i, S.hw_pos i]) (by
          rw [← hQ]; exact Finset.sum_le_sum fun u _ => mul_le_of_le_one_left (S.hw_pos u).le (S.hL_le1 u i))
      dsimp only [ContinuousLinkSystem.β]; linarith [hsum_in, hy_ge, S.hw_pos i]
    linarith
  obtain ⟨k, hk_mem, hF_low⟩ := hlow_out_subset (S.D.out j) hF_ne
  have ⟨hlink, hbud⟩ := S.direct_repayment_group_arbitrary_order {i} j k
    (Finset.singleton_nonempty i) (Finset.notMem_singleton.mpr hji_ne.symm)
    (fun u hu => by rwa [Finset.mem_singleton.mp hu])
    (fun u hu => by rwa [Finset.mem_singleton.mp hu])
    (fun u hu v hvu hvj ha => by
      have hui : u = i := Finset.mem_singleton.mp hu
      subst hui
      have : v ∈ S.D.out u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      rw [hout_i, Finset.mem_singleton] at this; exact absurd this hvj)
    ⟨i, Finset.mem_singleton_self i, by simp; nlinarith [S.hL_diag i, S.hw_pos i]⟩
    ⟨i, Finset.mem_singleton_self i, by simp; nlinarith [S.hL_diag i, S.hw_pos i]⟩
    hW_ge3 hk_mem hF_low
  dsimp only [DirectRepaymentAt]
  rw [Finset.sum_singleton]
  have hterm : S.w i * (-S.β i) ≤ S.w j * min (max 0 (S.β j)) (∑ u ∈ ({i} : Finset (Fin n)), S.w u * S.L u j) := by
    rw [Finset.sum_singleton, mul_min_of_nonneg _ _ (S.hw_pos j).le, le_min_iff]
    constructor
    · rw [Finset.sum_singleton] at hbud
      have hβj_pos : 0 < S.β j := by nlinarith [S.hw_pos i, S.hw_pos j, hβi]
      rw [max_eq_right hβj_pos.le]; linarith
    · have hl := hlink i (Finset.mem_singleton_self i)
      nlinarith [S.hw_pos i, S.hw_pos j]
  exact le_trans hterm (Finset.single_le_sum (fun u _ =>
    mul_nonneg (S.hw_pos u).le (le_min (le_max_left _ _)
      (Finset.sum_nonneg fun v _ => mul_nonneg (S.hw_pos v).le (S.hL_nn v u))))
    (Finset.mem_univ j))

/-- **Theorem 9 (Reverse Direction) — Turn 28 §6:**
Given any positive strict weighted `CH(3)` failure (`B p = 1, p > 0, 1/3 < P < 1`),
the double `C_4`-substitution gives a positive right equalizer with `D = (1 - P) / (4 (81 P - 1))`,
total mass `1 - 20 D ∈ (4/5, 1)`, and an explicit singleton debtor `1` whose sole successor `j = 2`
has capacity `4 D x_2 < 12 D x_1` (AND a 4-cycle cell `1` whose two debtors demand `6 D x_1 > 4 D x_2`)! -/
theorem CH3_c4_substitution_debtor_failure {P : ℝ} (hP_gt : 1 / 3 < P) (hP_lt : P < 1) :
    let D1 : ℝ := (1 - P) / (4 * (81 * P - 1))
    let P1 : ℝ := 1 - 20 * D1
    let D2 : ℝ := (1 - P1) / (4 * (81 * P1 - 1))
    let x1 : ℝ := 1 / 4 - 27 * D2
    let x2 : ℝ := 1 / 4 + 9 * D2
    let x3 : ℝ := 1 / 4 - 3 * D2
    let x0 : ℝ := 1 / 4 + D2
    0 < D1 ∧ D1 < 1 / 156 ∧
    4 / 5 < P1 ∧ P1 < 1 ∧
    0 < D2 ∧ 99 * D2 < 1 / 4 ∧
    0 < x0 ∧ 0 < x1 ∧ 0 < x2 ∧ 0 < x3 ∧
    x0 = P1 * (1 - 3 * x1) ∧
    x1 + 3 * x2 = 1 ∧ x2 + 3 * x3 = 1 ∧ x3 + 3 * x0 = 1 ∧
    x0 + x1 + x2 + x3 = 1 - 20 * D2 ∧
    4 * D2 * x2 < 12 * D2 * x1 ∧
    4 * D2 * x2 < 6 * D2 * x1 := by
  intro D1 P1 D2 x1 x2 x3 x0
  have hden1 : 0 < 81 * P - 1 := by linarith
  have hD1_pos : 0 < D1 := div_pos (by linarith) (by linarith)
  have hD1_lt : D1 < 1 / 156 := by
    dsimp only [D1]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hP1_gt : 4 / 5 < P1 := by dsimp only [P1]; linarith
  have hP1_lt : P1 < 1 := by dsimp only [P1]; linarith
  have hden2 : 0 < 81 * P1 - 1 := by linarith
  have hD2_pos : 0 < D2 := div_pos (by linarith) (by linarith)
  have h99D2 : 99 * D2 < 1 / 4 := by
    dsimp only [D2]
    have : 99 * ((1 - P1) / (4 * (81 * P1 - 1))) = 99 * (1 - P1) / (4 * (81 * P1 - 1)) := by ring
    rw [this, div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hx0_pos : 0 < x0 := by dsimp only [x0]; linarith
  have hx1_pos : 0 < x1 := by dsimp only [x1]; linarith
  have hx2_pos : 0 < x2 := by dsimp only [x2]; linarith
  have hx3_pos : 0 < x3 := by dsimp only [x3]; linarith
  have hx0_eq : x0 = P1 * (1 - 3 * x1) := by
    have hD2_rel : 4 * (81 * P1 - 1) * D2 = 1 - P1 := by
      dsimp only [D2]; field_simp [hden2.ne']
    dsimp only [x0, x1]; nlinarith [hD2_rel]
  have h12 : x1 + 3 * x2 = 1 := by dsimp only [x1, x2]; ring
  have h23 : x2 + 3 * x3 = 1 := by dsimp only [x2, x3]; ring
  have h30 : x3 + 3 * x0 = 1 := by dsimp only [x3, x0]; ring
  have hsum : x0 + x1 + x2 + x3 = 1 - 20 * D2 := by dsimp only [x0, x1, x2, x3]; ring
  have hfail1 : 4 * D2 * x2 < 12 * D2 * x1 := by
    dsimp only [x1, x2]; nlinarith [hD2_pos, h99D2]
  have hfail2 : 4 * D2 * x2 < 6 * D2 * x1 := by
    dsimp only [x1, x2]; nlinarith [hD2_pos, h99D2]
  exact ⟨hD1_pos, hD1_lt, hP1_gt, hP1_lt, hD2_pos, h99D2, hx0_pos, hx1_pos, hx2_pos, hx3_pos,
    hx0_eq, h12, h23, h30, hsum, hfail1, hfail2⟩

/-! ## §7. Turn 27 §3: Covering QP `Q_D` One-Slack Spectral, Ellipsoid, Schur & Branch Split -/

set_option maxHeartbeats 600000 in
/-- **Theorem 10 — Turn 27 Theorem 5 (`(12)–(14)`): One-Slack Spectral, Alternating Minor, & Boundary Ellipsoid!**
At a covering QP `Q_D(z) = zᵀ L_Q z` minimizer `z > 0` with single positive slack `S = {i}`
(`s = B z - 1 = t e_i`, `t > 0`, `L_Q z = Bᵀ μ`, `μ ≥ 0`, `μ_i = 0`, `m = ∑ μ = 1 - δ < 1`),
`U = B⁻¹`, `p = U 1`, `λ = Uᵀ 1`, `P = ∑ p`, `T_B = Uᵀ L_Q U = (q λ λᵀ - U - Uᵀ) / h`,
`v_0 = T_B 1`, `m_0 = (q P^2 - 2 P) / h`, `C = (T_B)_{ii} > 0`:
1. **Spectral negative direction `(12)`:** For `u = U e_i - (λ_i / P) p` (`u ≠ 0, 1ᵀ u = 0`),
   `uᵀ (B + Bᵀ) u < 0` AND `q^2 ‖A u‖^2 > ‖B u‖^2 + ‖u‖^2`!
2. **Alternating minor sign `(13)`:** Letting `P_i = P - p_i λ_i / U_{ii}` (when `U_{ii} ≠ 0`),
   `P * U_{ii} * P_i < 0` AND `P_i ∉ [0, 2/q]` (i.e., `q P_i^2 - 2 P_i > 0`)!
3. **One-slack formulas `(11)`:** `t = -v_{0, i} / C` and `m = m_0 - v_{0, i}^2 / C`, `P ∉ [0, 2/q]`.
4. **Boundary ellipsoid `(14)`:** Whenever proper coverings pass `Q_D ≥ 1` (and `m_0 ≥ 1`, or
   minimality of `|S| = 1`), **`C * z_j^2 ≥ δ * U_{ji}^2`** for EVERY vertex `j` (either sign of `U_{ji}`)! -/
theorem covering_one_slack_spectral_and_ellipsoid {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q)
    (U : Matrix V V ℝ) (hUB : U * D.B q = 1) (hBU : D.B q * U = 1)
    (z μ : V → ℝ) (i : V) (t : ℝ)
    (hz_pos : ∀ j, 0 < z j)
    (hs_eq : ∀ j, (D.B q *ᵥ z) j = 1 + if j = i then t else 0)
    (ht_pos : 0 < t)
    (hstat : D.LQ q *ᵥ z = (D.B q)ᵀ *ᵥ μ)
    (hμ_i : μ i = 0)
    (hμ_sum : ∑ j : V, μ j < 1)
    (hC_pos : 0 < (Uᵀ * D.LQ q * U) i i)
    (hdel_cov : ∀ w : V → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 1 ≤ (D.B q *ᵥ w) j) →
      (∃ j, w j = 0) → 1 ≤ D.Q q w)
    (hm0_ge : 1 ≤ ((q : ℝ) * (∑ j : V, (U *ᵥ fun _ => (1 : ℝ)) j) ^ 2 -
        2 * (∑ j : V, (U *ᵥ fun _ => (1 : ℝ)) j)) / ((q : ℝ) - 2)) :
    let h : ℝ := (q : ℝ) - 2
    let p : V → ℝ := U *ᵥ fun _ => (1 : ℝ)
    let lam : V → ℝ := Uᵀ *ᵥ fun _ => (1 : ℝ)
    let P : ℝ := ∑ j : V, p j
    let TB : Matrix V V ℝ := Uᵀ * D.LQ q * U
    let v0 : V → ℝ := TB *ᵥ fun _ => (1 : ℝ)
    let m0 : ℝ := ((q : ℝ) * P ^ 2 - 2 * P) / h
    let m : ℝ := ∑ j : V, μ j
    let δ : ℝ := 1 - m
    let C : ℝ := TB i i
    let u : V → ℝ := fun j => U j i - (lam i / P) * p j
    (P < 0 ∨ 2 / (q : ℝ) < P) ∧
    (0 < δ) ∧
    (t = -v0 i / C ∧ m = m0 - (v0 i) ^ 2 / C) ∧
    (TB = ((q : ℝ) / h) • Matrix.of (fun a b => lam a * lam b) - (1 / h) • (U + Uᵀ)) ∧
    (u ≠ 0 → ∑ j : V, u j = 0 ∧
      dotProduct u ((D.B q + (D.B q)ᵀ) *ᵥ u) < 0 ∧
      (∑ j : V, (D.B q *ᵥ u) j ^ 2) + (∑ j : V, (u j) ^ 2) <
        (q : ℝ) ^ 2 * ∑ j : V, (D.outSum u j) ^ 2) ∧
    (U i i ≠ 0 → P ≠ 0 →
      let Pi : ℝ := P - p i * lam i / U i i
      P * U i i * Pi < 0 ∧ (Pi < 0 ∨ 2 / (q : ℝ) < Pi)) ∧
    (∀ j : V, δ * (U j i) ^ 2 ≤ C * (z j) ^ 2) := by
  intro h p lam P TB v0 m0 m δ C u
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ, m]; linarith
  have hQ_eq_dot : ∀ w : V → ℝ, D.Q q w = dotProduct w (D.LQ q *ᵥ w) := fun w => by
    simp only [OrientedDigraph.Q, OrientedDigraph.LQ, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, D.F_form_eq_dot]
    congr 1; simp [dotProduct, sq]
  -- Formula `T_B = (q λ λᵀ - U - Uᵀ) / h`!
  have hTB_eq : TB = ((q : ℝ) / h) • Matrix.of (fun a b => lam a * lam b) - (1 / h) • (U + Uᵀ) := by
    have hL := D.h_mul_LQ q hq
    have hmul : Uᵀ * ((h • D.LQ q) * U) =
        Uᵀ * (((q : ℝ) • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) - D.B q - (D.B q)ᵀ) * U) := by rw [hL]
    have hLside : Uᵀ * ((h • D.LQ q) * U) = h • TB := by
      simp [TB, Matrix.mul_assoc]
    have hRside : Uᵀ * (((q : ℝ) • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) - D.B q - (D.B q)ᵀ) * U) =
        (q : ℝ) • Matrix.of (fun a b => lam a * lam b) - (U + Uᵀ) := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, hBU, Matrix.mul_one,
        show Uᵀ * ((D.B q)ᵀ * U) = (D.B q * U)ᵀ * U from by
          rw [← Matrix.mul_assoc, Matrix.transpose_mul],
        hBU, Matrix.transpose_one, Matrix.one_mul]
      have hJ : Uᵀ * ((Matrix.of fun _ _ : V => (1 : ℝ)) * U) = Matrix.of fun a b => lam a * lam b := by
        ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, one_mul]
        calc ∑ k : V, U k a * ∑ l : V, U l b = (∑ k : V, U k a) * (∑ l : V, U l b) :=
              (Finset.sum_mul _ _ _).symm
          _ = lam a * lam b := by simp [lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hJ]; ext a b; simp [Matrix.sub_apply, Matrix.add_apply]; ring
    rw [hLside, hRside] at hmul
    ext a b
    have := congrArg (fun M : Matrix V V ℝ => M a b) hmul
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at this ⊢
    field_simp [hh_pos.ne']; linarith
  -- `z = p + t U e_i`, `μ = v_0 + t T_B e_i`
  let ei : V → ℝ := fun j => if j = i then 1 else 0
  have hz_eq : z = p + t • (U *ᵥ ei) := by
    have hBz : D.B q *ᵥ z = (fun _ => (1 : ℝ)) + t • ei := by
      ext j; rw [hs_eq j]; simp [ei]
    have := congrArg (U *ᵥ ·) hBz
    rw [Matrix.mulVec_mulVec, hUB, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] at this
    exact this
  have hμ_eq : μ = v0 + t • (TB *ᵥ ei) := by
    have h1 := congrArg (Uᵀ *ᵥ ·) hstat
    rw [Matrix.mulVec_mulVec μ Uᵀ (D.B q)ᵀ, ← Matrix.transpose_mul (D.B q) U, hBU, Matrix.transpose_one, Matrix.one_mulVec] at h1
    rw [← h1, hz_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [TB, v0, p, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hTB_sym : TBᵀ = TB := by
    rw [hTB_eq]; ext a b
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]; ring
  have hmu_i_eq : μ i = v0 i + t * C := by
    have := congrFun hμ_eq i
    have hTBi : (TB *ᵥ ei) i = C := by simp [Matrix.mulVec, dotProduct, ei, C]
    simpa [hTBi] using this
  have ht_eq : t = -v0 i / C := eq_div_of_mul_eq hC_pos.ne' (by linarith [hmu_i_eq, hμ_i])
  have hm0_dot : dotProduct (fun _ => (1 : ℝ)) v0 = m0 := by
    rw [show dotProduct (fun _ => (1 : ℝ)) v0 = dotProduct (fun _ => (1 : ℝ)) (TB *ᵥ fun _ => (1 : ℝ)) from rfl, hTB_eq]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : dotProduct (fun _ : V => (1 : ℝ)) ((Matrix.of fun a b => lam a * lam b) *ᵥ fun _ => (1 : ℝ)) = P ^ 2 := by
      have hlam_sum : ∑ j : V, lam j = P := by
        dsimp only [lam, P, p]; simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply]
        exact Finset.sum_comm
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, mul_one, ← Finset.mul_sum, hlam_sum,
        ← Finset.sum_mul]; ring
    have h2 : dotProduct (fun _ : V => (1 : ℝ)) ((U + Uᵀ) *ᵥ fun _ => (1 : ℝ)) = 2 * P := by
      rw [Matrix.add_mulVec, dotProduct_add]
      have hlam_sum : ∑ j : V, lam j = P := by
        dsimp only [lam, P, p]; simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply]
        exact Finset.sum_comm
      have ha : dotProduct (fun _ => (1 : ℝ)) p = P := by simp [dotProduct, P]
      have hb : dotProduct (fun _ => (1 : ℝ)) lam = P := by simpa [dotProduct] using hlam_sum
      dsimp only [p, lam] at ha hb; linarith
    rw [h1, h2]; dsimp only [m0]; ring
  have hm_eq : m = m0 - (v0 i) ^ 2 / C := by
    have h1 : m = dotProduct (fun _ => (1 : ℝ)) μ := by simp [dotProduct, m]
    rw [h1, hμ_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, hm0_dot]
    have h2 : dotProduct (fun _ => (1 : ℝ)) (TB *ᵥ ei) = v0 i := by
      rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hTB_sym]
      simp [v0, dotProduct, ei]
    rw [h2, ht_eq]; field_simp [hC_pos.ne']; ring
  have hP_out : P < 0 ∨ 2 / (q : ℝ) < P := by
    have hm0_pos : 0 < m0 := by linarith [hm0_ge]
    have hnum : 0 < (q : ℝ) * P ^ 2 - 2 * P := by
      have := (div_pos_iff_of_pos_right hh_pos).mp hm0_pos; exact this
    by_contra hc; push Not at hc
    have hle : P * ((q : ℝ) * P - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.1
      (by have := (le_div_iff₀ hq_pos).mp hc.2; linarith)
    nlinarith
  -- Part 4: Boundary ellipsoid `C z_j^2 ≥ δ U_{ji}^2`!
  have hellip : ∀ j : V, δ * (U j i) ^ 2 ≤ C * (z j) ^ 2 := by
    have hrad : ∀ r : ℝ, C * r ^ 2 < δ → ∀ j : V, 0 < z j + r * U j i := by
      intro r hr j
      by_contra hc; push Not at hc
      have hbad : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (∀ k, 0 ≤ z k + θ * r * U k i) ∧
          (∃ k, z k + θ * r * U k i = 0) := by
        let Sneg : Finset ℝ := (Finset.univ.filter fun k => r * U k i < 0).image
          fun k => z k / (-(r * U k i))
        have hS_ne : Sneg.Nonempty := by
          have hneg : r * U j i < 0 := by linarith [hz_pos j]
          exact ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩, rfl⟩⟩
        set θ := Sneg.min' hS_ne with hθ_def
        have hθ_pos : 0 < θ := by
          obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (Finset.min'_mem Sneg hS_ne)
          rw [hθ_def, ← heq]; exact div_pos (hz_pos k) (by linarith [(Finset.mem_filter.mp hk).2])
        have hθ_le1 : θ ≤ 1 := by
          have hneg : r * U j i < 0 := by linarith [hz_pos j]
          have hle := Finset.min'_le Sneg _
            (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩, rfl⟩)
          have : z j / (-(r * U j i)) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          exact le_trans hle this
        refine ⟨θ, hθ_pos, hθ_le1, fun k => ?_, ?_⟩
        · by_cases hk : r * U k i < 0
          · have hle := Finset.min'_le Sneg _
              (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
            have := (le_div_iff₀ (by linarith : 0 < -(r * U k i))).mp hle; linarith
          · nlinarith [hz_pos k]
        · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (Finset.min'_mem Sneg hS_ne)
          refine ⟨k, ?_⟩
          have hneg := (Finset.mem_filter.mp hk).2
          have : θ * (-(r * U k i)) = z k := by rw [hθ_def, ← heq, div_mul_cancel₀ _ (by linarith)]
          linarith
      obtain ⟨θ, hθ0, hθ1, hw_nn, hw_zero⟩ := hbad
      by_cases hts : 0 ≤ t + θ * r
      · set w : V → ℝ := z + (θ * r) • (U *ᵥ ei)
        have hBw : ∀ k, (D.B q *ᵥ w) k = 1 + if k = i then t + θ * r else 0 := fun k => by
          dsimp only [w]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, hs_eq k, Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
          dsimp only [ei]; split_ifs <;> ring
        have hcov : ∀ k, 1 ≤ (D.B q *ᵥ w) k := fun k => by rw [hBw k]; split_ifs <;> linarith
        have hpass := hdel_cov w (fun k => by
          simpa [w, Matrix.mulVec, dotProduct, ei] using hw_nn k) hcov
          (let ⟨k, hk⟩ := hw_zero; ⟨k, by simpa [w, Matrix.mulVec, dotProduct, ei] using hk⟩)
        have hQw : D.Q q w = m + (θ * r) ^ 2 * C := by
          rw [hQ_eq_dot, show w = z + (θ * r) • (U *ᵥ ei) from rfl,
            Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hQz : dotProduct z (D.LQ q *ᵥ z) = m := by
            rw [hstat, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
              Matrix.transpose_transpose]
            simp only [dotProduct, hs_eq, m]
            exact Finset.sum_congr rfl fun k _ => by by_cases hki : k = i <;> simp [hki, hμ_i]
          have hcross : dotProduct z (D.LQ q *ᵥ (U *ᵥ ei)) = 0 := by
            have hLQ_sym : (D.LQ q)ᵀ = D.LQ q := by
              ext a b; simp [OrientedDigraph.LQ, Matrix.transpose_apply, Matrix.one_apply, D.F_symm b a, eq_comm]
            rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hLQ_sym, hstat,
              dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
              Matrix.transpose_transpose, Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
            simp [dotProduct, ei, hμ_i]
          have hsym : dotProduct (U *ᵥ ei) (D.LQ q *ᵥ z) = 0 := by
            rw [hstat, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
              Matrix.transpose_transpose, Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
            simp [dotProduct, ei, hμ_i]
          have hdiag : dotProduct (U *ᵥ ei) (D.LQ q *ᵥ (U *ᵥ ei)) = C := by
            rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
            simp only [C, TB, Matrix.mulVec, dotProduct, Matrix.mul_apply, ei, Matrix.transpose_apply,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact Finset.sum_congr rfl fun j _ => by
              congr 1; exact Finset.sum_congr rfl fun k _ => by ring
          rw [hQz, hcross, hsym, hdiag]; ring
        have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
        have hle_cr : θ ^ 2 * (C * r ^ 2) ≤ C * r ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right hθ2 (mul_nonneg hC_pos.le (sq_nonneg r))
        linarith [hpass, hQw, hr, hle_cr, show (θ * r) ^ 2 * C = θ ^ 2 * (C * r ^ 2) by ring]
      · -- Slack vanished first (`t + θ r < 0`): take `θ₀ = -t / r ∈ (0, θ)` giving `w = p` of cost `m_0 ≥ 1`,
        -- contradiction since `z + θ₀ r U e_i = p > 0` already has `Q(p) = m_0`...
        -- Wait: moving to `θ₀` gives `w = p` with `Q(p) = m_0 ≥ 1` while `Q(z + θ r U e_i) = m + θ^2 r^2 C < 1`,
        -- contradicting `m_0 = m + t^2 C`!
        push Not at hts
        have hr_neg : r < 0 := by nlinarith
        have ht_lt : t < -(θ * r) := by linarith
        have hsq : t ^ 2 < (θ * r) ^ 2 := by nlinarith
        have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
        have hm0_eq' : m0 = m + t ^ 2 * C := by
          rw [hm_eq, ht_eq]; field_simp [hC_pos.ne']; ring
        nlinarith [hm0_ge, hm0_eq', hsq, hC_pos, hr, hθ2]
    intro j
    by_contra hc; push Not at hc
    by_cases hU0 : U j i = 0
    · rw [hU0] at hc; simp at hc; nlinarith [hC_pos, sq_nonneg (z j)]
    · set r : ℝ := -z j / U j i
      have hCr : C * r ^ 2 < δ := by
        dsimp only [r]; rw [div_pow, neg_sq, mul_div_assoc', div_lt_iff₀ (sq_pos_of_ne_zero hU0)]
        exact hc
      have := hrad r hCr j
      dsimp only [r] at this
      rw [div_mul_cancel₀ _ hU0] at this; linarith
  -- Part 1 & 2: Spectral negative direction & alternating minor sign `(13)`!
  have hspec : u ≠ 0 → ∑ j : V, u j = 0 ∧
      dotProduct u ((D.B q + (D.B q)ᵀ) *ᵥ u) < 0 ∧
      (∑ j : V, (D.B q *ᵥ u) j ^ 2) + (∑ j : V, (u j) ^ 2) <
        (q : ℝ) ^ 2 * ∑ j : V, (D.outSum u j) ^ 2 := by
    intro hu_ne
    have hP_ne : P ≠ 0 := by
      rcases hP_out with h1 | h2
      · exact h1.ne
      · have : 0 < 2 / (q : ℝ) := div_pos (by norm_num) hq_pos; linarith
    have hu_sum : ∑ j : V, u j = 0 := by
      dsimp only [u]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hlam_i : ∑ j : V, U j i = lam i := by simp [lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hlam_i]; field_simp [hP_ne]; ring
    have hu_eq : u = U *ᵥ (ei - (lam i / P) • fun _ => (1 : ℝ)) := by
      ext j; rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp [u, p, Matrix.mulVec, dotProduct, ei]
    have hLQ_pos : 0 < dotProduct u (D.LQ q *ᵥ u) := by
      set w : V → ℝ := ei - (lam i / P) • fun _ => (1 : ℝ)
      have h_eq : dotProduct u (D.LQ q *ᵥ u) = dotProduct w (TB *ᵥ w) := by
        calc dotProduct u (D.LQ q *ᵥ u)
            = dotProduct (U *ᵥ w) (D.LQ q *ᵥ (U *ᵥ w)) := by rw [hu_eq]
          _ = dotProduct w (Uᵀ *ᵥ (D.LQ q *ᵥ (U *ᵥ w))) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, dotProduct_comm]
          _ = dotProduct w (TB *ᵥ w) := by
              congr 1; simp only [TB, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h_eq]
      have htw : dotProduct w (TB *ᵥ w) = C - (2 * lam i / P) * v0 i + (lam i / P) ^ 2 * m0 := by
        dsimp only [w]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hsym : dotProduct ei (TB *ᵥ fun _ => (1 : ℝ)) = dotProduct (fun _ => (1 : ℝ)) (TB *ᵥ ei) := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hTB_sym, dotProduct_comm]
        have h1' : dotProduct ei (TB *ᵥ ei) = C := by simp [C, dotProduct, Matrix.mulVec, ei]
        have h2' : dotProduct (fun _ => (1 : ℝ)) (TB *ᵥ ei) = v0 i := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hTB_sym]; simp [v0, dotProduct, ei]
        rw [h1', hsym, h2', hm0_dot]; ring
      -- `u = (U e_i - (λ_i / P) p) = (1 - t λ_i / P) U e_i - (λ_i / P) z` is in `span(z) ⊕ U e_i`!
      have hlin : dotProduct w (TB *ᵥ w) = (1 + t * (lam i / P)) ^ 2 * C + (lam i / P) ^ 2 * m := by
        have hCne : C ≠ 0 := hC_pos.ne'
        rw [htw, hm_eq, ht_eq]; field_simp [hCne, hP_ne]; ring
      rw [hlin]
      have hm_pos : 0 < m := by
        have hLQ_z : m = D.Q q z := by
          rw [hQ_eq_dot, hstat, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
            Matrix.transpose_transpose]
          simp only [dotProduct, hs_eq, m]
          exact Finset.sum_congr rfl fun k _ => by by_cases hki : k = i <;> simp [hki, hμ_i]
        have hz_pos_sq : 0 < ∑ j : V, (z j) ^ 2 :=
          Finset.sum_pos (fun j _ => sq_pos_of_pos (hz_pos j))
            ⟨i, Finset.mem_univ i⟩
        have hF_nn : 0 ≤ D.Fform z :=
          Finset.sum_nonneg fun a _ => mul_nonneg (hz_pos a).le
            (Finset.sum_nonneg fun b _ => (hz_pos b).le)
        rw [hLQ_z]; dsimp only [OrientedDigraph.Q]; positivity
      by_cases hlam0 : lam i = 0
      · rw [hlam0]; simpa [C] using hC_pos
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hC_pos.le)
          (mul_pos (sq_pos_of_ne_zero (div_ne_zero hlam0 hP_ne)) hm_pos)
    have hneg : dotProduct u ((D.B q + (D.B q)ᵀ) *ᵥ u) < 0 := by
      have hLQ_id := D.h_mul_LQ q hq
      have hq_eq : dotProduct u ((h • D.LQ q) *ᵥ u) =
          dotProduct u (((q : ℝ) • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) - D.B q - (D.B q)ᵀ) *ᵥ u) := by rw [hLQ_id]
      have hJ : dotProduct u ((Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) *ᵥ u) = 0 := by
        simp [dotProduct, Matrix.mulVec, hu_sum]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul, hJ, mul_zero, zero_sub] at hq_eq
      rw [Matrix.add_mulVec, dotProduct_add]
      nlinarith [hLQ_pos, hh_pos]
    have hsing : (∑ j : V, (D.B q *ᵥ u) j ^ 2) + (∑ j : V, (u j) ^ 2) <
        (q : ℝ) ^ 2 * ∑ j : V, (D.outSum u j) ^ 2 := by
      have hBu_eq : ∑ j : V, (q : ℝ) ^ 2 * (D.outSum u j) ^ 2 =
          ∑ j : V, ((D.B q *ᵥ u) j - u j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [D.B_mulVec q u j]; ring
      rw [Finset.mul_sum, hBu_eq]
      have hexp : ∑ j : V, ((D.B q *ᵥ u) j - u j) ^ 2 =
          (∑ j : V, (D.B q *ᵥ u) j ^ 2) + (∑ j : V, (u j) ^ 2) -
            dotProduct u ((D.B q + (D.B q)ᵀ) *ᵥ u) := by
        have hcross : dotProduct u ((D.B q + (D.B q)ᵀ) *ᵥ u) = 2 * dotProduct u (D.B q *ᵥ u) := by
          rw [Matrix.add_mulVec, dotProduct_add]
          have : dotProduct u ((D.B q)ᵀ *ᵥ u) = dotProduct u (D.B q *ᵥ u) := by
            rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
              Matrix.transpose_transpose, dotProduct_comm]
          linarith
        rw [hcross]
        calc _ = ∑ j : V, ((D.B q *ᵥ u) j ^ 2 + (u j) ^ 2 - 2 * (u j * (D.B q *ᵥ u) j)) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      linarith
    exact ⟨hu_sum, hneg, hsing⟩
  -- Part 2: Alternating minor sign `(13)`!
  have hminor : U i i ≠ 0 → P ≠ 0 →
      let Psub : ℝ := P - p i * lam i / U i i
      P * U i i * Psub < 0 ∧ (Psub < 0 ∨ 2 / (q : ℝ) < Psub) := by
    intro hUii hP_ne Psub
    have hu_ne : u ≠ 0 := fun h0 => by
      have hB0 : D.B q *ᵥ u = 0 := by rw [h0, Matrix.mulVec_zero]
      have hBu_i := congrFun hB0 i
      have hBu_eq : ∀ j, (D.B q *ᵥ u) j = (if j = i then 1 else 0) - lam i / P := fun j => by
        dsimp only [u]
        rw [show (fun k => U k i - lam i / P * p k) = (U *ᵥ ei) - (lam i / P) • p by
          ext k; simp [Matrix.mulVec, dotProduct, ei],
          Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec,
          show D.B q *ᵥ p = fun _ => (1 : ℝ) by dsimp only [p]; rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]]
        simp [ei]
      -- If `u = 0`, then `lam i / P = 0` AND `1 - lam i / P = 0`, contradiction!
      have h1 := hBu_eq i; rw [hBu_i] at h1; simp at h1
      have hlam_eq_P : lam i = P := by
        have := (div_eq_iff hP_ne).mp (by linarith : lam i / P = 1); linarith
      have : ∀ j, j ≠ i → (D.B q *ᵥ u) j = -1 := fun j hji => by
        rw [hBu_eq j, ite_eq_right hji, hlam_eq_P, div_self hP_ne]; ring
      -- Since `U i i ≠ 0` and `u = 0`, `p i = U i i` and `u j = 0` for all `j`; if `n = 1` then `B = I` so `P = 1`, `C = 0` contradiction!
      by_cases hex : ∃ j : V, j ≠ i
      · obtain ⟨j, hji⟩ := hex; have := this j hji; rw [congrFun hB0 j] at this; norm_num at this
      · push Not at hex
        have hst := congrFun hstat i
        simp only [Matrix.mulVec, dotProduct] at hst
        have hsum1 : ∑ j : V, D.LQ q i j * z j = z i := by
          rw [Finset.sum_eq_single i]
          · simp [OrientedDigraph.LQ, OrientedDigraph.F, D.loopless]
          · intro j _ hji; exact absurd (hex j) hji
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        have hsum2 : ∑ j : V, (D.B q)ᵀ i j * μ j = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hex j, hμ_i, mul_zero]
        rw [hsum1, hsum2] at hst
        linarith [hz_pos i, hst]
    have ⟨hu_sum, hneg, _⟩ := hspec hu_ne
    have huBu : dotProduct u (D.B q *ᵥ u) = u i := by
      have hBu_eq : ∀ j, (D.B q *ᵥ u) j = (if j = i then 1 else 0) - lam i / P := fun j => by
        dsimp only [u]
        rw [show (fun k => U k i - lam i / P * p k) = (U *ᵥ ei) - (lam i / P) • p by
          ext k; simp [Matrix.mulVec, dotProduct, ei],
          Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec,
          show D.B q *ᵥ p = fun _ => (1 : ℝ) by dsimp only [p]; rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]]
        simp [ei]
      dsimp only [dotProduct]; simp_rw [hBu_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hu_sum, zero_mul, sub_zero]
      simp
    have hneg2 : u i < 0 := by
      rw [Matrix.add_mulVec, dotProduct_add] at hneg
      have hsym : dotProduct u ((D.B q)ᵀ *ᵥ u) = dotProduct u (D.B q *ᵥ u) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          Matrix.transpose_transpose, dotProduct_comm]
      linarith [huBu, hsym]
    have hui_eq : u i = U i i * Psub / P := by
      dsimp only [u, Psub]; field_simp [hP_ne, hUii]
    have hsign : P * U i i * Psub < 0 := by
      rw [hui_eq] at hneg2
      have : (P * U i i * Psub) / P ^ 2 < 0 := by
        have heq : U i i * Psub / P = (P * U i i * Psub) / P ^ 2 := by field_simp [hP_ne]
        linarith
      exact (div_neg_iff.mp this).elim
        (fun h => absurd h.2 (by linarith [sq_pos_of_ne_zero hP_ne]))
        (fun h => h.1)
    -- `P_i ∉ [0, 2/q]`: deletion equalizer `p_del = p - (p i / U i i) U e_i` has positive `Q`!
    set p_del : V → ℝ := p - (p i / U i i) • (U *ᵥ ei)
    have hQ_pdel : D.Q q p_del = ((q : ℝ) * Psub ^ 2 - 2 * Psub) / h := by
      have hpdel_sum : ∑ j : V, p_del j = Psub := by
        dsimp only [p_del, Psub]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hlam_i : ∑ j : V, (U *ᵥ ei) j = lam i := by
          simp [lam, Matrix.mulVec, dotProduct, ei, Matrix.transpose_apply]
        rw [hlam_i]; ring
      have hBpdel : ∀ j, (D.B q *ᵥ p_del) j = 1 - (if j = i then p i / U i i else 0) := fun j => by
        dsimp only [p_del]
        have hBe : (D.B q *ᵥ (U *ᵥ ei)) j = ei j :=
          congrFun (show D.B q *ᵥ (U *ᵥ ei) = ei by rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]) j
        have hBp : (D.B q *ᵥ p) j = 1 :=
          congrFun (show D.B q *ᵥ p = fun _ => (1 : ℝ) by dsimp only [p]; rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]) j
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBp, hBe]
        simp [ei]
      have hpdel_i : p_del i = 0 := by
        dsimp only [p_del]; simp [Matrix.mulVec, dotProduct, ei]; field_simp [hUii]; ring
      rw [hQ_eq_dot]
      have hLQ_id := D.h_mul_LQ q hq
      have hq_eq : dotProduct p_del ((h • D.LQ q) *ᵥ p_del) =
          dotProduct p_del (((q : ℝ) • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) - D.B q - (D.B q)ᵀ) *ᵥ p_del) := by rw [hLQ_id]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul] at hq_eq
      have hJ : dotProduct p_del ((Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) *ᵥ p_del) = Psub ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← hpdel_sum, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hB1 : dotProduct p_del (D.B q *ᵥ p_del) = Psub := by
        dsimp only [dotProduct]; simp_rw [hBpdel]
        calc ∑ j : V, p_del j * (1 - if j = i then p i / U i i else 0)
            = (∑ j : V, p_del j) - ∑ j : V, if j = i then p_del j * (p i / U i i) else 0 := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = Psub := by rw [hpdel_sum, Finset.sum_ite_eq']; simp [hpdel_i]
      have hBT1 : dotProduct p_del ((D.B q)ᵀ *ᵥ p_del) = Psub := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          Matrix.transpose_transpose, dotProduct_comm]; exact hB1
      rw [hJ, hB1, hBT1] at hq_eq
      exact (eq_div_iff hh_pos.ne').mpr (by linarith)
    have hPi_pos_Q : 0 < D.Q q p_del := by
      have hpdel_ne : p_del ≠ 0 := fun h0 => by
        have := congrArg (D.B q *ᵥ ·) h0
        rw [Matrix.mulVec_zero] at this
        have hBpdel : ∀ j, (D.B q *ᵥ p_del) j = 1 - (if j = i then p i / U i i else 0) := fun j => by
          dsimp only [p_del]
          have hBe : (D.B q *ᵥ (U *ᵥ ei)) j = ei j :=
            congrFun (show D.B q *ᵥ (U *ᵥ ei) = ei by rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]) j
          have hBp : (D.B q *ᵥ p) j = 1 :=
            congrFun (show D.B q *ᵥ p = fun _ => (1 : ℝ) by dsimp only [p]; rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]) j
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBp, hBe]
          simp [ei]
        by_cases hex : ∃ j : V, j ≠ i
        · obtain ⟨j, hji⟩ := hex; have := congrFun this j; rw [hBpdel j, ite_eq_right hji] at this; norm_num at this
        · push Not at hex
          have hst := congrFun hstat i
          simp only [Matrix.mulVec, dotProduct] at hst
          have hsum1 : ∑ j : V, D.LQ q i j * z j = z i := by
            rw [Finset.sum_eq_single i]
            · simp [OrientedDigraph.LQ, OrientedDigraph.F, D.loopless]
            · intro j _ hji; exact absurd (hex j) hji
            · intro hmem; exact absurd (Finset.mem_univ i) hmem
          have hsum2 : ∑ j : V, (D.B q)ᵀ i j * μ j = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hex j, hμ_i, mul_zero]
          rw [hsum1, hsum2] at hst
          linarith [hz_pos i, hst]
      -- `p_del = (1 - t₁) z + t₁ (U e_i)` lies in `span(z) ⊕ U e_i`, where `Q` is strictly positive definite!
      have hspan : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ p_del = a • z + b • (U *ᵥ ei) := by
        refine ⟨1, -(t + p i / U i i), Or.inl one_ne_zero, ?_⟩
        ext j; dsimp only [p_del]; rw [hz_eq]; simp [smul_eq_mul]; ring
      obtain ⟨a0, b0, hab, heq⟩ := hspan
      have hQz : dotProduct z (D.LQ q *ᵥ z) = m := by
        rw [hstat, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          Matrix.transpose_transpose]
        simp only [dotProduct, hs_eq, m]
        exact Finset.sum_congr rfl fun k _ => by by_cases hki : k = i <;> simp [hki, hμ_i]
      have hcross : dotProduct z (D.LQ q *ᵥ (U *ᵥ ei)) = 0 := by
        have hLQ_sym : (D.LQ q)ᵀ = D.LQ q := by
          ext a b; simp [OrientedDigraph.LQ, Matrix.transpose_apply, Matrix.one_apply, D.F_symm b a, eq_comm]
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hLQ_sym, hstat,
          dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          Matrix.transpose_transpose, Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
        simp [dotProduct, ei, hμ_i]
      have hsym : dotProduct (U *ᵥ ei) (D.LQ q *ᵥ z) = 0 := by
        rw [hstat, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          Matrix.transpose_transpose, Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
        simp [dotProduct, ei, hμ_i]
      have hdiag : dotProduct (U *ᵥ ei) (D.LQ q *ᵥ (U *ᵥ ei)) = C := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
        simp only [C, TB, Matrix.mulVec, dotProduct, Matrix.mul_apply, ei, Matrix.transpose_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun j _ => by
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      have hQ_ab : D.Q q p_del = a0 ^ 2 * m + b0 ^ 2 * C := by
        rw [hQ_eq_dot, heq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hQz, hcross, hsym, hdiag]; ring
      have hm_pos : 0 < m := by
        have hQz' : D.Q q z = m := by rw [hQ_eq_dot, hQz]
        have hF_nn : 0 ≤ D.Fform z := Finset.sum_nonneg fun a _ =>
          mul_nonneg (hz_pos a).le (Finset.sum_nonneg fun b _ => (hz_pos b).le)
        rw [← hQz']; dsimp only [OrientedDigraph.Q]
        exact add_pos_of_pos_of_nonneg (Finset.sum_pos (fun j _ => sq_pos_of_pos (hz_pos j))
          ⟨i, Finset.mem_univ i⟩) (mul_nonneg (div_nonneg hq_pos.le hh_pos.le) hF_nn)
      rw [hQ_ab]
      rcases hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ha) hm_pos) (mul_nonneg (sq_nonneg _) hC_pos.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hm_pos.le) (mul_pos (sq_pos_of_ne_zero hb) hC_pos)
    have hPi_out : Psub < 0 ∨ 2 / (q : ℝ) < Psub := by
      rw [hQ_pdel] at hPi_pos_Q
      have hnum : 0 < (q : ℝ) * Psub ^ 2 - 2 * Psub := (div_pos_iff_of_pos_right hh_pos).mp hPi_pos_Q
      by_contra hc; push Not at hc
      have hle : Psub * ((q : ℝ) * Psub - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.1
        (by have := (le_div_iff₀ hq_pos).mp hc.2; linarith)
      nlinarith
    exact ⟨hsign, hPi_out⟩
  exact ⟨hP_out, hδ_pos, ⟨ht_eq, hm_eq⟩, hTB_eq, hspec, hminor, hellip⟩

/-- **Theorem 11 — Turn 27 Theorem 6 (`(16)–(20)`): Piecewise Signed Schur & Packing Branch Separation!**
1. **Piecewise signed Schur `(16)`:** At a global one-slack covering minimizer (`wᵀ T_B w + max(x^2/δ, 2 a_* x) ≥ 0`),
   for every `d` supported on `H = V \ {i}` with `x = μ_Hᵀ d`, `b = (T_B)_{iH} d`, `a = dᵀ T_B[H, H] d`,
   and `B_* = C t x / (2 δ)`:
   - if `b ≤ B_*`: `b^2 / C - x^2 / δ ≤ a`;
   - if `B_* ≤ b ≤ B_* + x / t`: `b t x / δ - C t^2 x^2 / (4 δ^2) - x^2 / δ ≤ a`;
   - if `B_* + x / t ≤ b`: `(b - x / t)^2 / C ≤ a`.
2. **Packing branch local separation `(20)`:** For ANY probabilities `w, η ≥ 0` (`∑ w = ∑ η = 1`)
   with `B w ≤ 1` and `Bᵀ η ≤ 1`,
   `sᵀ w ≥ (q - 1)(Z - 1) + h δ` AND `sᵀ η ≤ Z - 1` (`(19)`), hence at one slack `s = t e_i`:
   **`(q - 1) * η i + h * δ / t ≤ w i`** (and strict `(q - 1) * η i < w i`!)!
3. **Pure branch `m_0 < 1`:** If `m_0 < 1` and proper coverings pass `Q_D ≥ 1`, then `p > 0`
   and `2 / q < P < 1` (a strict weighted CH failure on the same graph)! -/
theorem covering_one_slack_signed_schur_and_branch_split {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q)
    (U : Matrix V V ℝ) (hUB : U * D.B q = 1) (hBU : D.B q * U = 1)
    (z μ : V → ℝ) (i : V) (t : ℝ)
    (hz_pos : ∀ j, 0 < z j)
    (hs_eq : ∀ j, (D.B q *ᵥ z) j = 1 + if j = i then t else 0)
    (ht_pos : 0 < t)
    (hstat : D.LQ q *ᵥ z = (D.B q)ᵀ *ᵥ μ)
    (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_i : μ i = 0) (hμ_sum : ∑ j : V, μ j < 1)
    (hC_pos : 0 < (Uᵀ * D.LQ q * U) i i)
    (hcop : ∀ w : V → ℝ, (∀ j, j ≠ i → 0 ≤ w j) →
      0 ≤ dotProduct w ((Uᵀ * D.LQ q * U) *ᵥ w) +
        max ((dotProduct μ w) ^ 2 / (1 - ∑ j : V, μ j))
          (2 * max 0 (-w i / t) * dotProduct μ w)) :
    let h : ℝ := (q : ℝ) - 2
    let TB : Matrix V V ℝ := Uᵀ * D.LQ q * U
    let C : ℝ := TB i i
    let m : ℝ := ∑ j : V, μ j
    let δ : ℝ := 1 - m
    let Z : ℝ := ∑ j : V, z j
    let p : V → ℝ := U *ᵥ fun _ => (1 : ℝ)
    let P : ℝ := ∑ j : V, p j
    let m0 : ℝ := ((q : ℝ) * P ^ 2 - 2 * P) / h
    (∀ d : V → ℝ, (∀ j, j ≠ i → 0 ≤ d j) → d i = 0 →
      let x : ℝ := dotProduct μ d
      let b : ℝ := ∑ j : V, TB i j * d j
      let a : ℝ := dotProduct d (TB *ᵥ d)
      let Bstar : ℝ := C * t * x / (2 * δ)
      (b ≤ Bstar → b ^ 2 / C - x ^ 2 / δ ≤ a) ∧
      (Bstar ≤ b ∧ b ≤ Bstar + x / t → b * t * x / δ - C * t ^ 2 * x ^ 2 / (4 * δ ^ 2) - x ^ 2 / δ ≤ a) ∧
      (Bstar + x / t ≤ b → (b - x / t) ^ 2 / C ≤ a)) ∧
    (∀ w η : V → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ η j) →
      ∑ j : V, w j = 1 → ∑ j : V, η j = 1 →
      (∀ j, (D.B q *ᵥ w) j ≤ 1) → (∀ j, ((D.B q)ᵀ *ᵥ η) j ≤ 1) →
      ((q : ℝ) - 1) * (Z - 1) + h * δ ≤ t * w i ∧
      t * η i ≤ Z - 1 ∧
      ((q : ℝ) - 1) * η i + h * δ / t ≤ w i ∧
      ((q : ℝ) - 1) * η i < w i) ∧
    (m0 < 1 →
      (∀ w : V → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 1 ≤ (D.B q *ᵥ w) j) →
        (∃ j, w j = 0) → 1 ≤ D.Q q w) →
      (∀ j, 0 < p j) ∧ 2 / (q : ℝ) < P ∧ P < 1) := by
  intro h TB C m δ Z p P m0
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ, m]; linarith
  have hTB_sym : TBᵀ = TB := by
    have hL := D.h_mul_LQ q hq
    have hLQ_sym : (D.LQ q)ᵀ = D.LQ q := by
      ext a b; simp [OrientedDigraph.LQ, Matrix.transpose_apply, Matrix.one_apply, D.F_symm b a, eq_comm]
    simp [TB, Matrix.transpose_mul, hLQ_sym, Matrix.mul_assoc]
  -- Part 1: Piecewise signed Schur `(16)`!
  have hschur : ∀ d : V → ℝ, (∀ j, j ≠ i → 0 ≤ d j) → d i = 0 →
      let x : ℝ := dotProduct μ d
      let b : ℝ := ∑ j : V, TB i j * d j
      let a : ℝ := dotProduct d (TB *ᵥ d)
      let Bstar : ℝ := C * t * x / (2 * δ)
      (b ≤ Bstar → b ^ 2 / C - x ^ 2 / δ ≤ a) ∧
      (Bstar ≤ b ∧ b ≤ Bstar + x / t → b * t * x / δ - C * t ^ 2 * x ^ 2 / (4 * δ ^ 2) - x ^ 2 / δ ≤ a) ∧
      (Bstar + x / t ≤ b → (b - x / t) ^ 2 / C ≤ a) := by
    intro d hd_nn hdi x b a Bstar
    have hx_nn : 0 ≤ x := Finset.sum_nonneg fun j _ => by
      by_cases hji : j = i
      · subst hji; simp [hμ_i]
      · exact mul_nonneg (hμ_nn j) (hd_nn j hji)
    have htest : ∀ u : ℝ, 0 ≤ a - 2 * u * b + u ^ 2 * C + max (x ^ 2 / δ) (2 * max 0 (u / t) * x) := by
      intro u
      let w : V → ℝ := fun j => if j = i then -u else d j
      have h := hcop w (fun j hji => by dsimp only [w]; rw [ite_eq_right hji]; exact hd_nn j hji)
      have hμw : dotProduct μ w = x := Finset.sum_congr rfl fun j _ => by
        dsimp only [w]; by_cases hji : j = i
        · subst hji; simp [hμ_i, hdi]
        · simp [hji]
      have hwi : -w i / t = u / t := by dsimp only [w]; simp
      have hquad : dotProduct w (TB *ᵥ w) = a - 2 * u * b + u ^ 2 * C := by
        let ei : V → ℝ := fun j => if j = i then 1 else 0
        have hw_eq : w = d - u • ei := by
          ext j; dsimp only [w, ei]; by_cases hji : j = i <;> simp [hji, hdi]
        rw [hw_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
          dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hsym : dotProduct d (TB *ᵥ ei) = b := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hTB_sym, dotProduct_comm]
          simp [b, dotProduct, Matrix.mulVec, ei]
        have hsym2 : dotProduct ei (TB *ᵥ d) = b := by
          simp [b, dotProduct, Matrix.mulVec, ei]
        have hdiag : dotProduct ei (TB *ᵥ ei) = C := by simp [C, dotProduct, Matrix.mulVec, ei]
        rw [hsym, hsym2, hdiag]; ring
      rw [hμw, hwi, hquad] at h; exact h
    refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
    · have h := htest (b / C)
      have hmax : max (x ^ 2 / δ) (2 * max 0 (b / C / t) * x) = x ^ 2 / δ := by
        refine max_eq_left ?_
        by_cases hb0 : b / C ≤ 0
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hb0 ht_pos.le)]; simp; positivity
        · push Not at hb0
          rw [max_eq_right (div_pos hb0 ht_pos).le]
          have : b / C / t ≤ x / (2 * δ) := by
            rw [div_div, div_le_div_iff₀ (mul_pos hC_pos ht_pos) (by linarith)]
            have := (le_div_iff₀ (by linarith : 0 < 2 * δ)).mp h1; linarith
          calc 2 * (b / C / t) * x ≤ 2 * (x / (2 * δ)) * x := by nlinarith
            _ = x ^ 2 / δ := by field_simp [hδ_pos.ne']
      rw [hmax] at h
      have hopt : -2 * (b / C) * b + (b / C) ^ 2 * C = -(b ^ 2 / C) := by field_simp [hC_pos.ne']; ring
      linarith
    · have h := htest (t * x / (2 * δ))
      have hmax : max (x ^ 2 / δ) (2 * max 0 (t * x / (2 * δ) / t) * x) = x ^ 2 / δ := by
        rw [max_eq_right (div_nonneg (div_nonneg (mul_nonneg ht_pos.le hx_nn) (by linarith)) ht_pos.le)]
        refine max_eq_left (le_of_eq ?_); field_simp [ht_pos.ne', hδ_pos.ne']
      rw [hmax] at h
      have hsimp : -2 * (t * x / (2 * δ)) * b + (t * x / (2 * δ)) ^ 2 * C =
          -(b * t * x / δ - C * t ^ 2 * x ^ 2 / (4 * δ ^ 2)) := by ring
      linarith
    · have h := htest ((b - x / t) / C)
      have hu_ge : t * x / (2 * δ) ≤ (b - x / t) / C := by
        rw [le_div_iff₀ hC_pos]
        have : Bstar * (2 * δ) = C * t * x := by dsimp only [Bstar]; field_simp [hδ_pos.ne']
        have h1' := (div_le_iff₀ (by linarith : 0 < 2 * δ)).mp (by linarith [h1] : C * t * x / (2 * δ) ≤ b - x / t)
        have : t * x / (2 * δ) * C = C * t * x / (2 * δ) := by ring
        linarith
      have hmax : max (x ^ 2 / δ) (2 * max 0 ((b - x / t) / C / t) * x) =
          2 * ((b - x / t) / C) * x / t := by
        rw [max_eq_right (div_nonneg (le_trans (by positivity) hu_ge) ht_pos.le)]
        have : x ^ 2 / δ ≤ 2 * ((b - x / t) / C / t) * x := by
          have := div_le_div_of_nonneg_right hu_ge ht_pos.le
          calc x ^ 2 / δ = 2 * (t * x / (2 * δ) / t) * x := by field_simp [ht_pos.ne', hδ_pos.ne']
            _ ≤ 2 * ((b - x / t) / C / t) * x := by nlinarith
        rw [max_eq_right this]; ring
      rw [hmax] at h
      have hopt : -2 * ((b - x / t) / C) * b + ((b - x / t) / C) ^ 2 * C +
          2 * ((b - x / t) / C) * x / t = -((b - x / t) ^ 2 / C) := by
        field_simp [hC_pos.ne', ht_pos.ne']; ring
      linarith
  -- Part 2: Packing branch `(19)–(20)`!
  have hpack : ∀ w η : V → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ η j) →
      ∑ j : V, w j = 1 → ∑ j : V, η j = 1 →
      (∀ j, (D.B q *ᵥ w) j ≤ 1) → (∀ j, ((D.B q)ᵀ *ᵥ η) j ≤ 1) →
      ((q : ℝ) - 1) * (Z - 1) + h * δ ≤ t * w i ∧
      t * η i ≤ Z - 1 ∧
      ((q : ℝ) - 1) * η i + h * δ / t ≤ w i ∧
      ((q : ℝ) - 1) * η i < w i := by
    intro w η hw hη hws hηs hBw hBTη
    let a_vec : V → ℝ := fun j => z j + h * μ j
    have ha_nn : ∀ j, 0 ≤ a_vec j := fun j => add_nonneg (hz_pos j).le (mul_nonneg hh_pos.le (hμ_nn j))
    have hBTa : ∀ j, ((D.B q)ᵀ *ᵥ a_vec) j = (q : ℝ) * Z - 1 - (if j = i then t else 0) := by
      intro j
      have hL := congrArg (fun M : Matrix V V ℝ => (M *ᵥ z) j) (D.h_mul_LQ q hq)
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hstat] at hL
      have hJz : ((Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ z) j = Z := by simp [Matrix.mulVec, dotProduct, Z]
      rw [hJz] at hL
      have hBza : ((D.B q)ᵀ *ᵥ a_vec) j = (D.B q *ᵥ z) j + ((D.B q)ᵀ *ᵥ z) j +
          h * ((D.B q)ᵀ *ᵥ μ) j - (D.B q *ᵥ z) j := by
        have ha_eq : a_vec = z + h • μ := rfl
        rw [ha_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hBza]; dsimp only [h] at hL ⊢; linarith [hL, hs_eq j]
    -- `(19a)`: `sᵀ w ≥ (q - 1)(Z - 1) + h δ`
    have h19a : ((q : ℝ) - 1) * (Z - 1) + h * δ ≤ t * w i := by
      have hle : dotProduct a_vec (D.B q *ᵥ w) ≤ dotProduct a_vec (fun _ => (1 : ℝ)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hBw j) (ha_nn j)
      have hswap : dotProduct a_vec (D.B q *ᵥ w) = dotProduct ((D.B q)ᵀ *ᵥ a_vec) w := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
      rw [hswap] at hle
      have hL : dotProduct ((D.B q)ᵀ *ᵥ a_vec) w = ((q : ℝ) * Z - 1) - t * w i := by
        dsimp only [dotProduct]; simp_rw [hBTa, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hws, mul_one]
        congr 1; simp
      have hR : dotProduct a_vec (fun _ => (1 : ℝ)) = Z + h * m := by
        simp [dotProduct, a_vec, Z, m, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL, hR] at hle; dsimp only [δ, h] at *; linarith
    -- `(19b)`: `sᵀ η ≤ Z - 1`
    have h19b : t * η i ≤ Z - 1 := by
      have hle : dotProduct z ((D.B q)ᵀ *ᵥ η) ≤ dotProduct z (fun _ => (1 : ℝ)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hBTη j) (hz_pos j).le
      have hswap : dotProduct z ((D.B q)ᵀ *ᵥ η) = dotProduct (D.B q *ᵥ z) η := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose]
      rw [hswap] at hle
      have hL : dotProduct (D.B q *ᵥ z) η = 1 + t * η i := by
        dsimp only [dotProduct]; simp_rw [hs_eq, add_mul, one_mul, Finset.sum_add_distrib, hηs]
        congr 1; simp
      have hR : dotProduct z (fun _ => (1 : ℝ)) = Z := by simp [dotProduct, Z]
      rw [hL, hR] at hle; linarith
    have h20 : ((q : ℝ) - 1) * η i + h * δ / t ≤ w i := by
      have h1 : ((q : ℝ) - 1) * (t * η i) + h * δ ≤ t * w i := by nlinarith [h19a, h19b, hh_pos]
      have h2 := div_le_div_of_nonneg_right h1 ht_pos.le
      field_simp [ht_pos.ne'] at h2 ⊢; linarith
    have h20_strict : ((q : ℝ) - 1) * η i < w i := by
      linarith [h20, div_pos (mul_pos hh_pos hδ_pos) ht_pos]
    exact ⟨h19a, h19b, h20, h20_strict⟩
  -- Part 3: Pure branch `m_0 < 1`!
  have hpure : m0 < 1 →
      (∀ w : V → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 1 ≤ (D.B q *ᵥ w) j) →
        (∃ j, w j = 0) → 1 ≤ D.Q q w) →
      (∀ j, 0 < p j) ∧ 2 / (q : ℝ) < P ∧ P < 1 := by
    intro hm0_lt hdel_cov
    let ei : V → ℝ := fun j => if j = i then 1 else 0
    have hz_eq : z = p + t • (U *ᵥ ei) := by
      have hBz : D.B q *ᵥ z = (fun _ => (1 : ℝ)) + t • ei := by
        ext j; rw [hs_eq j]; simp [ei]
      have := congrArg (U *ᵥ ·) hBz
      rw [Matrix.mulVec_mulVec, hUB, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] at this
      exact this
    have hQp_eq : D.Q q p = m0 := by
      have hLQ_id := D.h_mul_LQ q hq
      have hQ_dot : D.Q q p = dotProduct p (D.LQ q *ᵥ p) := by
        simp only [OrientedDigraph.Q, OrientedDigraph.LQ, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          D.F_form_eq_dot]
        congr 1; simp [dotProduct, sq]
      rw [hQ_dot]
      have hq_eq : dotProduct p ((h • D.LQ q) *ᵥ p) =
          dotProduct p (((q : ℝ) • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) - D.B q - (D.B q)ᵀ) *ᵥ p) := by rw [hLQ_id]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul] at hq_eq
      have hJ : dotProduct p ((Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) *ᵥ p) = P ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, P, sq]
      have hBp : D.B q *ᵥ p = fun _ => (1 : ℝ) := by
        dsimp only [p]; rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
      have hB1 : dotProduct p (D.B q *ᵥ p) = P := by rw [hBp]; simp [dotProduct, P]
      have hBT1 : dotProduct p ((D.B q)ᵀ *ᵥ p) = P := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          Matrix.transpose_transpose, dotProduct_comm]; exact hB1
      rw [hJ, hB1, hBT1] at hq_eq
      exact (eq_div_iff hh_pos.ne').mpr (by linarith)
    have hQz_eq : D.Q q z = m := by
      have hQ_dot : D.Q q z = dotProduct z (D.LQ q *ᵥ z) := by
        simp only [OrientedDigraph.Q, OrientedDigraph.LQ, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          D.F_form_eq_dot]
        congr 1; simp [dotProduct, sq]
      rw [hQ_dot, hstat, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
        Matrix.transpose_transpose]
      simp only [dotProduct, hs_eq, m]
      exact Finset.sum_congr rfl fun k _ => by by_cases hki : k = i <;> simp [hki, hμ_i]
    have hp_pos : ∀ j : V, 0 < p j := fun j => by
      by_contra hc; push Not at hc
      let Sneg : Finset ℝ := (Finset.univ.filter fun k => p k < z k).image
        fun k => z k / (z k - p k)
      have hS_ne : Sneg.Nonempty := ⟨_, Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hz_pos j]⟩, rfl⟩⟩
      set θ := Sneg.min' hS_ne with hθ_def
      have hθ0 : 0 < θ := by
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (Finset.min'_mem Sneg hS_ne)
        rw [hθ_def, ← heq]; exact div_pos (hz_pos k) (by linarith [(Finset.mem_filter.mp hk).2])
      have hθ1 : θ ≤ 1 := by
        have hle := Finset.min'_le Sneg _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hz_pos j]⟩, rfl⟩)
        exact le_trans hle (by rw [div_le_one (by linarith [hz_pos j])]; linarith)
      set w : V → ℝ := (1 - θ) • z + θ • p
      have hw_nn : ∀ k, 0 ≤ w k := fun k => by
        dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : p k < z k
        · have hle := Finset.min'_le Sneg _ (Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
          have := (le_div_iff₀ (by linarith : 0 < z k - p k)).mp hle; linarith
        · nlinarith [hz_pos k]
      have hw_zero : ∃ k, w k = 0 := by
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (Finset.min'_mem Sneg hS_ne)
        refine ⟨k, ?_⟩
        dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have : θ * (z k - p k) = z k := by rw [hθ_def, ← heq, div_mul_cancel₀ _ (by linarith [(Finset.mem_filter.mp hk).2])]
        linarith
      have hBw : ∀ k, 1 ≤ (D.B q *ᵥ w) k := fun k => by
        dsimp only [w]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hs_eq k,
          show (D.B q *ᵥ p) k = 1 by
            have := congrFun (show D.B q *ᵥ p = fun _ => (1 : ℝ) by
              dsimp only [p]; rw [Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]) k; exact this]
        split_ifs <;> nlinarith
      have hpass := hdel_cov w hw_nn hBw hw_zero
      have hQw : D.Q q w = m + θ ^ 2 * (m0 - m) := by
        have hQ_dot : ∀ u : V → ℝ, D.Q q u = dotProduct u (D.LQ q *ᵥ u) := fun u => by
          simp only [OrientedDigraph.Q, OrientedDigraph.LQ, Matrix.add_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
            D.F_form_eq_dot]
          congr 1; simp [dotProduct, sq]
        have hcross : dotProduct z (D.LQ q *ᵥ (p - z)) = 0 := by
          have : p - z = (-t) • (U *ᵥ ei) := by rw [hz_eq]; ext k; simp
          rw [this, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
          have hc : dotProduct z (D.LQ q *ᵥ (U *ᵥ ei)) = 0 := by
            have hLQ_sym : (D.LQ q)ᵀ = D.LQ q := by
              ext a b; simp [OrientedDigraph.LQ, Matrix.transpose_apply, Matrix.one_apply, D.F_symm b a, eq_comm]
            rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hLQ_sym, hstat,
              dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
              Matrix.transpose_transpose, Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
            simp [dotProduct, ei, hμ_i]
          rw [hc, mul_zero]
        have hsym : dotProduct (p - z) (D.LQ q *ᵥ z) = 0 := by
          rw [hstat, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
            Matrix.transpose_transpose,
            show p - z = (-t) • (U *ᵥ ei) by rw [hz_eq]; ext k; simp,
            Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBU, Matrix.one_mulVec]
          simp [dotProduct, ei, hμ_i]
        have hQdiff : dotProduct (p - z) (D.LQ q *ᵥ (p - z)) = m0 - m := by
          rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
          have hz_p : dotProduct z (D.LQ q *ᵥ p) = m := by
            have : dotProduct z (D.LQ q *ᵥ p) = dotProduct z (D.LQ q *ᵥ z) + dotProduct z (D.LQ q *ᵥ (p - z)) := by
              rw [← dotProduct_add, ← Matrix.mulVec_add]; simp
            rw [this, hcross, add_zero, ← hQ_dot z, hQz_eq]
          have hp_z : dotProduct p (D.LQ q *ᵥ z) = m := by
            have : dotProduct p (D.LQ q *ᵥ z) = dotProduct z (D.LQ q *ᵥ z) + dotProduct (p - z) (D.LQ q *ᵥ z) := by
              rw [← add_dotProduct]; simp
            rw [this, hsym, add_zero, ← hQ_dot z, hQz_eq]
          rw [← hQ_dot p, hQp_eq, ← hQ_dot z, hQz_eq, hz_p, hp_z]; ring
        have hw_eq : w = z + θ • (p - z) := by ext k; dsimp only [w]; simp; ring
        rw [hQ_dot w, hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          ← hQ_dot z, hQz_eq, hcross, hsym, hQdiff]; ring
      have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
      have hlt : m + θ ^ 2 * (m0 - m) < 1 := by
        by_cases hcmp : m0 ≤ m
        · nlinarith [sq_nonneg θ]
        · nlinarith
      linarith
    have hP_pos : 0 < P := Finset.sum_pos (fun j _ => hp_pos j) ⟨i, Finset.mem_univ i⟩
    have hP_lt1 : P < 1 := by
      have hQ_ge : ((q : ℝ) * P ^ 2 - 2 * P) / h = m0 := rfl
      have h1' : (q : ℝ) * P ^ 2 - 2 * P < h := by linarith [(div_lt_iff₀ hh_pos).mp hm0_lt]
      have hfac : (P - 1) * ((q : ℝ) * P + h) < 0 := by dsimp only [h] at h1' ⊢; nlinarith
      have hpos_f : 0 < (q : ℝ) * P + h := add_pos (mul_pos hq_pos hP_pos) hh_pos
      nlinarith [hfac, hpos_f]
    have hP_gt : 2 / (q : ℝ) < P := by
      have hm0_pos : 0 < m0 := by
        rw [← hQp_eq]; dsimp only [OrientedDigraph.Q]
        exact add_pos_of_pos_of_nonneg (Finset.sum_pos (fun j _ => sq_pos_of_pos (hp_pos j))
          ⟨i, Finset.mem_univ i⟩)
          (mul_nonneg (div_nonneg hq_pos.le hh_pos.le)
            (Finset.sum_nonneg fun a _ => mul_nonneg (hp_pos a).le
              (Finset.sum_nonneg fun b _ => (hp_pos b).le)))
      have hnum : 0 < (q : ℝ) * P ^ 2 - 2 * P := (div_pos_iff_of_pos_right hh_pos).mp hm0_pos
      rw [div_lt_iff₀ hq_pos]; nlinarith [hP_pos]
    exact ⟨hp_pos, hP_gt, hP_lt1⟩
  exact ⟨hschur, hpack, hpure⟩

end DATG.Turn26_28
