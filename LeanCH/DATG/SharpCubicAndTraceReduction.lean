import Mathlib

/-!
# DATG Batch 9 — Global Sharp Cubic, Trace Reduction & (G̃, K̃) Spectral Identity

Standalone Lean 4.35 formalization of the finite algebraic and combinatorial
theorems from Turn 52 (`research/dag_ch/dag_turn52_global_datg.md`) together
with the exact `(G̃, K̃)` symmetric-plus-skew spectral-trace identity and the
continuum-tournament sharp cubic theorem.

Main public theorems in `namespace DATG.Batch9.SharpCubic`:
1. `cubic_trace_gap_identity`
2. `cubic_Y_minus_Z_identity`
3. `vertex_wise_Y_Z_form`
4. `regular_tournament_blowup_trace`
5. `sharp_cubic_equiv_diagonal_correction`
6. `cyclic_interval_excess_trace_exact`
7. `subquadratic_triangle_barrier`
8. `weighted_cubic_endpoint_suffices`
9. `weighted_cubic_substitution_identity`
10. `cap_descent_q3`
11. `weighted_cubic_closed_under_substitution_q3`
12. `central_threshold_sum_form`
13. `weighted_cubic_ge_central_threshold`
14. `weighted_cubic_implies_weighted_CH`
15. `cyclic_interval_central_threshold_nonneg`
16. `weighted_cubic_nonneg_iterated_interval_q3`
17. `uncapped_cubic_ge_phi1`
18. `soft_kernel_GK_trace_identity`
19. `row_equalized_GK_identity`
20. `continuum_tournament_sharp_cubic`
-/

open scoped BigOperators Matrix
open Finset

namespace DATG.Batch9.SharpCubic

/-! ## §0. Small Cyclic-Arithmetic & Digraph Helpers -/

private lemma nat_sub_add_mod_self {a n : ℕ} (ha : n ≤ a) :
    a % n = (a - n) % n := by
  have : a = (a - n) + n := by omega
  conv_lhs => rw [this]
  exact Nat.add_mod_right (a - n) n

private lemma mod_diff_of_add {n u v : ℕ} (hu : u < n) (hv : v < n) :
    ((u + v) % n + n - u) % n = v := by
  by_cases hlt : u + v < n
  · rw [Nat.mod_eq_of_lt hlt, show u + v + n - u = v + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  · have hm : (u + v) % n = u + v - n := by
      rw [nat_sub_add_mod_self (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, show u + v - n + n - u = v by omega, Nat.mod_eq_of_lt hv]

private lemma mod_diff_shift {n i l x : ℕ} (hi : i < n) (hl : l < n) (hx : x < n) :
    (l + n - (i + x) % n) % n = ((l + n - i) % n + n - x) % n := by
  let p : ℕ := (i + x) % n
  let s : ℕ := (l + n - i) % n
  have hp : p < n := Nat.mod_lt _ (by omega)
  have hs : s < n := Nat.mod_lt _ (by omega)
  have h1 : (p + (l + n - p) % n) % n = l := by
    calc (p + (l + n - p) % n) % n
        = ((i + x) % n + (l + n - p) % n) % n := rfl
      _ = (i + x + (l + n - p)) % n := by rw [← Nat.add_mod]
      _ = ((i + x) % n + (l + n - p)) % n := by
            conv_lhs => rw [Nat.add_mod]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      _ = (p + (l + n - p)) % n := rfl
      _ = (l + n) % n := by rw [show p + (l + n - p) = l + n by omega]
      _ = l := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hl]
  have h2 : (p + (s + n - x) % n) % n = l := by
    dsimp [p, s]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i + x + ((l + n - i) % n + n - x) = i + (l + n - i) % n + n := by omega
    rw [this, Nat.add_mod_right, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i + (l + n - i) = l + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
  have hsum : (p + (l + n - p) % n) % n = (p + (s + n - x) % n) % n := by rw [h1, h2]
  set a := (l + n - p) % n
  set b := (s + n - x) % n
  have ha : a < n := Nat.mod_lt _ (by omega)
  have hb : b < n := Nat.mod_lt _ (by omega)
  have heq : ((p + a) % n + n - p) % n = ((p + b) % n + n - p) % n := by rw [hsum]
  rw [mod_diff_of_add hp ha, mod_diff_of_add hp hb] at heq
  exact heq

/-- A finite loopless oriented digraph on `Fin n`. -/
structure OrientedDigraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ i, adj i i = false
  oriented : ∀ i j, adj i j = true → adj j i = false

namespace OrientedDigraph

variable {n : ℕ} (D : OrientedDigraph n)

/-- Integer adjacency matrix entry `A_{ij} ∈ {0, 1}`. -/
def Aint (i j : Fin n) : ℤ := if D.adj i j then 1 else 0

/-- Real adjacency matrix entry `A_{ij} ∈ {0, 1}`. -/
def Areal (i j : Fin n) : ℝ := if D.adj i j then 1 else 0

/-- Real adjacency matrix `A`. -/
def Amat : Matrix (Fin n) (Fin n) ℝ := Matrix.of D.Areal

/-- Integer gap matrix entry `F_{ij} = 1 - δ_{ij} - A_{ij} - A_{ji} ∈ {0, 1}`. -/
def Fint (i j : Fin n) : ℤ :=
  if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then 1 else 0

/-- Real gap matrix entry `F_{ij}`. -/
def Freal (i j : Fin n) : ℝ :=
  if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then 1 else 0

/-- Integer matrix `G = I + F = J - A - Aᵀ`. -/
def Gint (i j : Fin n) : ℤ := (if i = j then 1 else 0) + D.Fint i j

/-- Out-neighborhood of `i`. -/
def O (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => D.adj i j

/-- Out-degree of vertex `i`. -/
def outDeg (i : Fin n) : ℕ := (D.O i).card

/-- Constant out-degree `d`. -/
def Outregular (d : ℕ) : Prop := ∀ i : Fin n, D.outDeg i = d

/-- No directed cycle of length `≤ k` (equivalently, no closed walk of length `1 ≤ l ≤ k`). -/
def NoShortCycle (k : ℕ) : Prop :=
  ∀ (l : ℕ) (hl : 1 ≤ l), l ≤ k →
    ∀ f : Fin l → Fin n,
      ¬ (∀ t : Fin l, D.adj (f t) (f ⟨(t.val + 1) % l, Nat.mod_lt _ (by omega)⟩) = true)

/-- Rooted `3`-return trace `tr(A³)` over `ℤ`. -/
def trace3 : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint i j * D.Aint j k * D.Aint k i

/-- Twice the marked-gap common-successor count `2 Y = ∑_{i,j} F_{ij} |O_i ∩ O_j|`. -/
def twoY : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, D.Fint i j * ∑ k : Fin n, D.Aint i k * D.Aint j k

/-- Six times the independent-triple count `6 Z = tr(F³)`. -/
def sixZ : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Fint i j * D.Fint j k * D.Fint k i

lemma Aint_diag (i : Fin n) : D.Aint i i = 0 := by simp [Aint, D.loopless i]

lemma Aint_mul_rev (i j : Fin n) : D.Aint i j * D.Aint j i = 0 := by
  unfold Aint
  cases h1 : D.adj i j
  · simp
  · simp [D.oriented i j h1]

lemma Fint_symm (i j : Fin n) : D.Fint i j = D.Fint j i := by
  unfold Fint
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    cases h1 : D.adj i j <;> cases h2 : D.adj j i <;> simp [h, h']

lemma Fint_diag (i : Fin n) : D.Fint i i = 0 := by simp [Fint]

lemma Gint_eq_J_sub (i j : Fin n) : D.Gint i j = 1 - D.Aint i j - D.Aint j i := by
  unfold Gint Fint Aint
  by_cases h : i = j
  · subst h; simp [D.loopless i]
  · cases h1 : D.adj i j
    · cases h2 : D.adj j i <;> simp [h]
    · simp [h, D.oriented i j h1]

lemma Fint_eq_J_sub (i j : Fin n) :
    D.Fint i j = 1 - (if i = j then 1 else 0) - D.Aint i j - D.Aint j i := by
  have h := D.Gint_eq_J_sub i j; unfold Gint at h; linarith

lemma Gint_symm (i j : Fin n) : D.Gint i j = D.Gint j i := by
  rw [D.Gint_eq_J_sub i j, D.Gint_eq_J_sub j i]; ring

lemma Aint_sq (i j : Fin n) : D.Aint i j * D.Aint i j = D.Aint i j := by
  unfold Aint; cases D.adj i j <;> norm_num

lemma Fint_sq (i j : Fin n) : D.Fint i j * D.Fint i j = D.Fint i j := by
  unfold Fint; split_ifs <;> norm_num

lemma sum_Aint_row (i : Fin n) : (∑ j : Fin n, D.Aint i j) = (D.outDeg i : ℤ) := by
  unfold Aint outDeg O; simp [Finset.sum_boole]

lemma sum_Aint_row_reg {d : ℕ} (hreg : D.Outregular d) (i : Fin n) :
    (∑ j : Fin n, D.Aint i j) = (d : ℤ) := by
  rw [D.sum_Aint_row i, hreg i]

lemma Areal_eq_cast (i j : Fin n) : D.Areal i j = (D.Aint i j : ℝ) := by
  unfold Areal Aint; cases D.adj i j <;> norm_num

lemma Freal_eq_cast (i j : Fin n) : D.Freal i j = (D.Fint i j : ℝ) := by
  unfold Freal Fint; split_ifs <;> norm_num

lemma Areal_nonneg (i j : Fin n) : 0 ≤ D.Areal i j := by
  unfold Areal; split_ifs <;> norm_num

end OrientedDigraph

/-- Weighted `q`-return trace `T_q(A, w) = tr((A diag w)^q)` (polymorphic vertex type). -/
noncomputable def weightedTraceQ {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → ℝ) (w : α → ℝ) (q : ℕ) : ℝ :=
  Matrix.trace ((Matrix.of A * Matrix.diagonal w) ^ q)

/-- Weighted 3-return trace `T_3(A, w) = ∑_{i,j,k} A_{ij} w_j A_{jk} w_k A_{ki} w_i`. -/
def weightedTrace3 {α : Type*} [Fintype α]
    (A : α → α → ℝ) (w : α → ℝ) : ℝ :=
  ∑ i : α, ∑ j : α, ∑ k : α, A i j * w j * A j k * w k * A k i * w i

lemma weightedTraceQ_three {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → ℝ) (w : α → ℝ) :
    weightedTraceQ A w 3 = weightedTrace3 A w := by
  unfold weightedTraceQ weightedTrace3 Matrix.trace
  simp only [pow_succ, pow_zero, one_mul, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Score vector `s_i(q) = ((I + q A - J) w)_i` (polymorphic vertex type). -/
def scoreVec {α : Type*} [Fintype α] (q : ℕ) (A : α → α → ℝ) (w : α → ℝ) (i : α) : ℝ :=
  w i + (q : ℝ) * (∑ j : α, A i j * w j) - ∑ j : α, w j

/-- Weighted cubic `B_q(A, w, H) = (q-1)! T_q(A, w) + ∑_i w_i (H - s_i)_+^{q-1} - W H^{q-1}`. -/
noncomputable def B_q {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ) (A : α → α → ℝ) (w : α → ℝ) (H : ℝ) : ℝ :=
  (Nat.factorial (q - 1) : ℝ) * weightedTraceQ A w q +
    (∑ i : α, w i * (max 0 (H - scoreVec q A w i)) ^ (q - 1)) -
    (∑ i : α, w i) * H ^ (q - 1)

/-- Normalized central threshold functional `V_*(w, b) = ∑_i (b - (Aw)_i)_+^2 + F[w]/(q(q-2)) - b^2`. -/
noncomputable def Vstar {n : ℕ} (q : ℕ) (D : OrientedDigraph n) (w : Fin n → ℝ) (b : ℝ) : ℝ :=
  (∑ i : Fin n, (max 0 (b - ∑ j : Fin n, D.Areal i j * w j)) ^ 2) +
    (∑ i : Fin n, ∑ j : Fin n, w i * D.Freal i j * w j) / ((q : ℝ) * ((q : ℝ) - 2)) - b ^ 2

/-- Two-cap functional `Φ_1(w, b) = V_*(w, b) - ∑_i (b - (Aw)_i - w_i / q)_+^2`. -/
noncomputable def Phi1 {n : ℕ} (q : ℕ) (D : OrientedDigraph n) (w : Fin n → ℝ) (b : ℝ) : ℝ :=
  Vstar q D w b - ∑ i : Fin n, (max 0 (b - (∑ j : Fin n, D.Areal i j * w j) - w i / (q : ℝ))) ^ 2

/-- Uncapped cubic `E(A, w, H)` at `q = 3` (`T52 (23)`). -/
noncomputable def E_uncapped {n : ℕ} (A : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (H : ℝ) : ℝ :=
  2 * weightedTrace3 A w +
    ∑ i : Fin n, w i * (
      (max 0 (H - scoreVec 3 A w i)) ^ 2 - H ^ 2 +
      2 * H * max 0 (H - scoreVec 3 A w i - w i / 2))

/-! ## §1. Exact Cubic Counting Identity & Vertex-Wise Form (`T52 §2.3`, `(10)–(11)`) -/

private lemma sum_swap3 {α : Type*} [Fintype α] {β : Type*} [AddCommMonoid β]
    (f : α → α → α → β) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ k : α, ∑ i : α, ∑ j : α, f i j k := by
  trans ∑ i : α, ∑ k : α, ∑ j : α, f i j k
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  · exact Finset.sum_comm

/-- **Theorem 1 (`T52 §2.3 (10)`): Exact cubic trace-gap identity.** -/
theorem cubic_trace_gap_identity {n d : ℕ} (D : OrientedDigraph n) (hreg : D.Outregular d) :
    let trGAAt : ℤ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      D.Gint i j * D.Aint j k * D.Aint i k
    let trG3 : ℤ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      D.Gint i j * D.Gint j k * D.Gint k i
    3 * trGAAt - trG3 = 2 * D.trace3 - (n : ℤ) * ((n : ℤ) - 3 * (d : ℤ)) ^ 2 := by
  intro trGAAt trG3
  let inDeg : Fin n → ℤ := fun j => ∑ i : Fin n, D.Aint i j
  let v : ℤ := ∑ j : Fin n, inDeg j ^ 2
  let t : ℤ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint i j * D.Aint j k * D.Aint i k
  have hrow : ∀ i : Fin n, ∑ j : Fin n, D.Aint i j = (d : ℤ) := D.sum_Aint_row_reg hreg
  have hsum_in : ∑ j : Fin n, inDeg j = (n : ℤ) * (d : ℤ) := by
    dsimp [inDeg]; rw [Finset.sum_comm]; simp [hrow]
  have htr1 : trGAAt = v - 2 * t := by
    have hstep : trGAAt = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (D.Aint j k * D.Aint i k - D.Aint i j * D.Aint j k * D.Aint i k -
          D.Aint j i * D.Aint j k * D.Aint i k) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by rw [D.Gint_eq_J_sub i j]; ring
    rw [hstep]
    simp only [Finset.sum_sub_distrib]
    have hA : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint j k * D.Aint i k) = v := by
      rw [sum_swap3]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [inDeg]; rw [sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have hC : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint j i * D.Aint j k * D.Aint i k) = t := by
      dsimp [t]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hA, hC]; ring
  let S : Fin n → Fin n → ℤ := fun i j => D.Aint i j + D.Aint j i
  have hS_symm : ∀ i j, S i j = S j i := fun i j => by dsimp [S]; ring
  have hS_row : ∀ i, ∑ j : Fin n, S i j = (d : ℤ) + inDeg i := fun i => by
    dsimp [S, inDeg]; rw [Finset.sum_add_distrib, hrow i]
  have hsum_S : ∑ i : Fin n, ∑ j : Fin n, S i j = 2 * (n : ℤ) * (d : ℤ) := by
    calc ∑ i : Fin n, ∑ j : Fin n, S i j
        = ∑ i : Fin n, ((d : ℤ) + inDeg i) := Finset.sum_congr rfl fun i _ => hS_row i
      _ = (n : ℤ) * (d : ℤ) + (n : ℤ) * (d : ℤ) := by
          rw [Finset.sum_add_distrib, hsum_in]; simp
      _ = 2 * (n : ℤ) * (d : ℤ) := by ring
  have hsum_Srow_sq : ∑ i : Fin n, (∑ j : Fin n, S i j) ^ 2 =
      3 * (n : ℤ) * (d : ℤ) ^ 2 + v := by
    calc ∑ i : Fin n, (∑ j : Fin n, S i j) ^ 2
        = ∑ i : Fin n, ((d : ℤ) ^ 2 + 2 * (d : ℤ) * inDeg i + inDeg i ^ 2) :=
            Finset.sum_congr rfl fun i _ => by rw [hS_row i]; ring
      _ = (n : ℤ) * (d : ℤ) ^ 2 + 2 * (d : ℤ) * ((n : ℤ) * (d : ℤ)) + v := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_in]; simp [v]
      _ = 3 * (n : ℤ) * (d : ℤ) ^ 2 + v := by ring
  have htrS3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S i j * S j k * S k i) =
      2 * D.trace3 + 6 * t := by
    have htr_rev : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        D.Aint j i * D.Aint k j * D.Aint i k) = D.trace3 := by
      unfold OrientedDigraph.trace3
      rw [sum_swap3]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have ht2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint i j * D.Aint k j * D.Aint k i) = t := by
      dsimp [t]; rw [sum_swap3]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    have ht3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint i j * D.Aint k j * D.Aint i k) = t := by
      dsimp [t]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring)
    have ht4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint j i * D.Aint j k * D.Aint k i) = t := by
      dsimp [t]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)
    have ht5 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint j i * D.Aint j k * D.Aint i k) = t := by
      dsimp [t]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have ht6 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint j i * D.Aint k j * D.Aint k i) = t := by
      dsimp [t]; rw [sum_swap3]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hterm : ∀ i j k,
        S i j * S j k * S k i =
          D.Aint i j * D.Aint j k * D.Aint k i +
          D.Aint j i * D.Aint k j * D.Aint i k +
          D.Aint i j * D.Aint j k * D.Aint i k +
          D.Aint i j * D.Aint k j * D.Aint k i +
          D.Aint i j * D.Aint k j * D.Aint i k +
          D.Aint j i * D.Aint j k * D.Aint k i +
          D.Aint j i * D.Aint j k * D.Aint i k +
          D.Aint j i * D.Aint k j * D.Aint k i := fun i j k => by dsimp [S]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have ht0 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint i j * D.Aint j k * D.Aint k i) =
        D.trace3 := rfl
    have ht1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Aint i j * D.Aint j k * D.Aint i k) =
        t := rfl
    rw [ht0, htr_rev, ht1, ht2, ht3, ht4, ht5, ht6]; ring
  have htr2 : trG3 = (n : ℤ) ^ 3 - 6 * (n : ℤ) ^ 2 * (d : ℤ) +
      3 * (3 * (n : ℤ) * (d : ℤ) ^ 2 + v) - 2 * D.trace3 - 6 * t := by
    have hterm : ∀ i j k,
        D.Gint i j * D.Gint j k * D.Gint k i =
          1 - S i j - S j k - S k i +
          S i j * S j k + S j k * S k i + S k i * S i j -
          S i j * S j k * S k i := fun i j k => by
      rw [D.Gint_eq_J_sub i j, D.Gint_eq_J_sub j k, D.Gint_eq_J_sub k i]; dsimp [S]; ring
    have hS1 : (∑ i : Fin n, ∑ j : Fin n, ∑ _k : Fin n, S i j) = 2 * (n : ℤ) ^ 2 * (d : ℤ) := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]; rw [hsum_S]; ring
    have hS2 : (∑ _i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S j k) = 2 * (n : ℤ) ^ 2 * (d : ℤ) := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_S]; ring
    have hS3 : (∑ i : Fin n, ∑ _j : Fin n, ∑ k : Fin n, S k i) = 2 * (n : ℤ) ^ 2 * (d : ℤ) := by
      calc ∑ i : Fin n, ∑ _j : Fin n, ∑ k : Fin n, S k i
          = (n : ℤ) * ∑ i : Fin n, ∑ k : Fin n, S i k := by
              simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← Finset.mul_sum]; congr 1
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hS_symm k i
        _ = 2 * (n : ℤ) ^ 2 * (d : ℤ) := by rw [hsum_S]; ring
    have hSS1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S i j * S j k) =
        3 * (n : ℤ) * (d : ℤ) ^ 2 + v := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S i j * S j k
          = ∑ j : Fin n, (∑ i : Fin n, S j i) ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hS_symm i j]
        _ = 3 * (n : ℤ) * (d : ℤ) ^ 2 + v := hsum_Srow_sq
    have hSS2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S j k * S k i) =
        3 * (n : ℤ) * (d : ℤ) ^ 2 + v := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S j k * S k i
          = ∑ k : Fin n, (∑ j : Fin n, S k j) ^ 2 := by
              rw [sum_swap3]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hS_symm j k]; ring
        _ = 3 * (n : ℤ) * (d : ℤ) ^ 2 + v := hsum_Srow_sq
    have hSS3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S k i * S i j) =
        3 * (n : ℤ) * (d : ℤ) ^ 2 + v := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S k i * S i j
          = ∑ i : Fin n, (∑ j : Fin n, S i j) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hS_symm k i]; ring
        _ = 3 * (n : ℤ) * (d : ℤ) ^ 2 + v := hsum_Srow_sq
    have h1 : (∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, (1 : ℤ)) = (n : ℤ) ^ 3 := by
      simp [pow_succ]; ring
    dsimp [trG3]
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, hS1, hS2, hS3, hSS1, hSS2, hSS3, htrS3]; ring
  rw [htr1, htr2]; ring

/-- **Theorem 2 (`T52 §2.3 (11)`): Exact independent-triple identity.** -/
theorem cubic_Y_minus_Z_identity {n d : ℕ} (D : OrientedDigraph n) (hreg : D.Outregular d) :
    let h : ℤ := 1 + 3 * (d : ℤ) - (n : ℤ)
    2 * D.trace3 = (n : ℤ) * h * (h + 1) + 3 * D.twoY - D.sixZ := by
  intro h
  have hgap := cubic_trace_gap_identity D hreg
  have hsumA : ∑ i : Fin n, ∑ j : Fin n, D.Aint i j = (n : ℤ) * (d : ℤ) := by
    simp [D.sum_Aint_row_reg hreg]
  have htr1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      D.Gint i j * D.Aint j k * D.Aint i k) = (n : ℤ) * (d : ℤ) + D.twoY := by
    have hterm : ∀ i j k,
        D.Gint i j * D.Aint j k * D.Aint i k =
          (if i = j then D.Aint i k else 0) + D.Fint i j * (D.Aint i k * D.Aint j k) := by
      intro i j k; unfold OrientedDigraph.Gint
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, D.Fint_diag]; linear_combination D.Aint_sq i k
      · simp [hij]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i = j then D.Aint i k else 0) =
        (n : ℤ) * (d : ℤ) := by
      rw [← hsumA]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstep : ∀ j : Fin n, (∑ k : Fin n, if i = j then D.Aint i k else 0) =
          if i = j then ∑ k : Fin n, D.Aint i k else 0 := fun j => by
        by_cases hij : i = j <;> simp [hij]
      simp_rw [hstep]; simp
    have hoff : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        D.Fint i j * (D.Aint i k * D.Aint j k)) = D.twoY := by
      unfold OrientedDigraph.twoY
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        (Finset.mul_sum _ _ _).symm
    rw [hdiag, hoff]
  have hF2 : (∑ i : Fin n, ∑ j : Fin n, D.Fint i j * D.Fint j i) =
      (n : ℤ) * ((n : ℤ) - 1 - 2 * (d : ℤ)) := by
    calc ∑ i : Fin n, ∑ j : Fin n, D.Fint i j * D.Fint j i
        = ∑ i : Fin n, ∑ j : Fin n, D.Fint i j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [D.Fint_symm j i, D.Fint_sq i j]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (1 - (if i = j then (1 : ℤ) else 0) - D.Aint i j - D.Aint j i) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => D.Fint_eq_J_sub i j
      _ = (n : ℤ) * (n : ℤ) - (n : ℤ) - (n : ℤ) * (d : ℤ) - (n : ℤ) * (d : ℤ) := by
            simp only [Finset.sum_sub_distrib]
            have hA2 : ∑ i : Fin n, ∑ j : Fin n, D.Aint j i = (n : ℤ) * (d : ℤ) := by
              rw [Finset.sum_comm]; exact hsumA
            rw [hsumA, hA2]; simp
      _ = (n : ℤ) * ((n : ℤ) - 1 - 2 * (d : ℤ)) := by ring
  have htr2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      D.Gint i j * D.Gint j k * D.Gint k i) =
      (n : ℤ) + 3 * (n : ℤ) * ((n : ℤ) - 1 - 2 * (d : ℤ)) + D.sixZ := by
    have hterm : ∀ i j k,
        D.Gint i j * D.Gint j k * D.Gint k i =
          (if i = j then (if j = k then (1 : ℤ) else 0) else 0) +
          (if i = j then D.Fint j k * D.Fint k i else 0) +
          (if j = k then D.Fint k i * D.Fint i j else 0) +
          (if k = i then D.Fint i j * D.Fint j k else 0) +
          D.Fint i j * D.Fint j k * D.Fint k i := by
      intro i j k; unfold OrientedDigraph.Gint
      by_cases h1 : i = j
      · subst h1
        by_cases h2 : i = k
        · subst h2; simp [D.Fint_diag]
        · have h2' : k ≠ i := Ne.symm h2
          simp [h2, h2', D.Fint_diag]
      · by_cases h2 : j = k
        · subst h2; have h1' : j ≠ i := Ne.symm h1
          simp [h1, h1', D.Fint_diag]; ring
        · by_cases h3 : k = i
          · subst h3; simp [h1, h2, D.Fint_diag]
          · simp [h1, h2, h3]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j then (if j = k then (1 : ℤ) else 0) else 0) = (n : ℤ) := by simp
    have hq1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j then D.Fint j k * D.Fint k i else 0) =
        (n : ℤ) * ((n : ℤ) - 1 - 2 * (d : ℤ)) := by
      rw [← hF2]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by simp
    have hq2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if j = k then D.Fint k i * D.Fint i j else 0) =
        (n : ℤ) * ((n : ℤ) - 1 - 2 * (d : ℤ)) := by
      rw [← hF2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [D.Fint_symm j i]
    have hq3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if k = i then D.Fint i j * D.Fint j k else 0) =
        (n : ℤ) * ((n : ℤ) - 1 - 2 * (d : ℤ)) := by
      rw [← hF2]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
    simp_rw [hterm, Finset.sum_add_distrib]
    have hZ : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D.Fint i j * D.Fint j k * D.Fint k i) =
        D.sixZ := rfl
    rw [h1, hq1, hq2, hq3, hZ]; ring
  rw [htr1, htr2] at hgap; dsimp [h]; linarith

private lemma symm_pair_even {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 ∣ ∑ i : Fin n, ∑ j : Fin n, f i j := by
  let S := (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
  refine ⟨∑ p ∈ S, f p.1 p.2, ?_⟩
  let S' := (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1)
  let EqS := (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2)
  have hprod : (∑ i : Fin n, ∑ j : Fin n, f i j) = ∑ p : Fin n × Fin n, f p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n => f p.1 p.2)).symm
  have hd1 : Disjoint S S' := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hd2 : Disjoint (S ∪ S') EqS := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_union, S, S', EqS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1
    · exact ne_of_lt h1 h2
    · exact ne_of_gt h1 h2
  have hcov : (Finset.univ : Finset (Fin n × Fin n)) = S ∪ S' ∪ EqS := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, S, S', EqS, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hEq0 : ∑ p ∈ EqS, f p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun ⟨i, j⟩ hm => by
      simp only [EqS, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      subst hm; exact hdiag i
  have hswap : ∑ p ∈ S', f p.1 p.2 = ∑ p ∈ S, f p.1 p.2 :=
    Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun ⟨a, b⟩ hp => by simp [S, S'] at hp ⊢; exact hp)
      (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h => by cases h; rfl)
      (fun ⟨a, b⟩ hp => ⟨(b, a), by simp [S, S'] at hp ⊢; exact hp, rfl⟩)
      (fun ⟨a, b⟩ _ => hsymm a b)
  rw [hprod, hcov, Finset.sum_union hd2, Finset.sum_union hd1, hswap, hEq0]; ring

private lemma six_dvd_symm_triple {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    6 ∣ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j * f j k * f k i := by
  let g : Fin n × Fin n × Fin n → ℤ := fun t => f t.1 t.2.1 * f t.2.1 t.2.2 * f t.2.2 t.1
  let T : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2
  refine ⟨∑ t ∈ T, g t, ?_⟩
  have hprod : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j * f j k * f k i) =
      ∑ t : Fin n × Fin n × Fin n, g t := by
    rw [Fintype.sum_prod_type (fun t : Fin n × Fin n × Fin n => g t)]
    exact Finset.sum_congr rfl fun i _ =>
      (Fintype.sum_prod_type (fun p : Fin n × Fin n => g (i, p))).symm
  let P (σ : Fin n × Fin n × Fin n → Prop) [DecidablePred σ] := Finset.univ.filter σ
  let P2 := P fun t => t.1 < t.2.2 ∧ t.2.2 < t.2.1
  let P3 := P fun t => t.2.1 < t.1 ∧ t.1 < t.2.2
  let P4 := P fun t => t.2.1 < t.2.2 ∧ t.2.2 < t.1
  let P5 := P fun t => t.2.2 < t.1 ∧ t.1 < t.2.1
  let P6 := P fun t => t.2.2 < t.2.1 ∧ t.2.1 < t.1
  let Ds := P fun t => t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.2.2 = t.1
  have hP2 : ∑ t ∈ P2, g t = ∑ t ∈ T, g t :=
    Finset.sum_bij (fun t _ => (t.1, t.2.2, t.2.1))
      (fun ⟨a, b, c⟩ h => by simp [P2, P, T] at h ⊢; exact h)
      (fun ⟨a, b, c⟩ _ ⟨d, e, k⟩ _ h => by cases h; rfl)
      (fun ⟨a, b, c⟩ h => ⟨(a, c, b), by simp [P2, P, T] at h ⊢; exact h, rfl⟩)
      (fun ⟨a, b, c⟩ _ => by dsimp [g]; rw [hsymm a b, hsymm b c, hsymm c a]; ring)
  have hP3 : ∑ t ∈ P3, g t = ∑ t ∈ T, g t :=
    Finset.sum_bij (fun t _ => (t.2.1, t.1, t.2.2))
      (fun ⟨a, b, c⟩ h => by simp [P3, P, T] at h ⊢; exact h)
      (fun ⟨a, b, c⟩ _ ⟨d, e, k⟩ _ h => by cases h; rfl)
      (fun ⟨a, b, c⟩ h => ⟨(b, a, c), by simp [P3, P, T] at h ⊢; exact h, rfl⟩)
      (fun ⟨a, b, c⟩ _ => by dsimp [g]; rw [hsymm a b, hsymm b c, hsymm c a]; ring)
  have hP4 : ∑ t ∈ P4, g t = ∑ t ∈ T, g t :=
    Finset.sum_bij (fun t _ => (t.2.1, t.2.2, t.1))
      (fun ⟨a, b, c⟩ h => by simp [P4, P, T] at h ⊢; exact h)
      (fun ⟨a, b, c⟩ _ ⟨d, e, k⟩ _ h => by cases h; rfl)
      (fun ⟨a, b, c⟩ h => ⟨(c, a, b), by simp [P4, P, T] at h ⊢; exact h, rfl⟩)
      (fun ⟨a, b, c⟩ _ => by dsimp [g]; ring)
  have hP5 : ∑ t ∈ P5, g t = ∑ t ∈ T, g t :=
    Finset.sum_bij (fun t _ => (t.2.2, t.1, t.2.1))
      (fun ⟨a, b, c⟩ h => by simp [P5, P, T] at h ⊢; exact h)
      (fun ⟨a, b, c⟩ _ ⟨d, e, k⟩ _ h => by cases h; rfl)
      (fun ⟨a, b, c⟩ h => ⟨(b, c, a), by simp [P5, P, T] at h ⊢; exact h, rfl⟩)
      (fun ⟨a, b, c⟩ _ => by dsimp [g]; ring)
  have hP6 : ∑ t ∈ P6, g t = ∑ t ∈ T, g t :=
    Finset.sum_bij (fun t _ => (t.2.2, t.2.1, t.1))
      (fun ⟨a, b, c⟩ h => by simp [P6, P, T] at h ⊢; exact h)
      (fun ⟨a, b, c⟩ _ ⟨d, e, k⟩ _ h => by cases h; rfl)
      (fun ⟨a, b, c⟩ h => ⟨(c, b, a), by simp [P6, P, T] at h ⊢; exact h, rfl⟩)
      (fun ⟨a, b, c⟩ _ => by dsimp [g]; rw [hsymm a b, hsymm b c, hsymm c a]; ring)
  have hDs : ∑ t ∈ Ds, g t = 0 := Finset.sum_eq_zero fun ⟨a, b, c⟩ hm => by
    simp only [Ds, P, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    dsimp [g]; rcases hm with h | h | h <;> subst h <;> simp [hdiag]
  have hcov : (Finset.univ : Finset (Fin n × Fin n × Fin n)) =
      T ∪ P2 ∪ P3 ∪ P4 ∪ P5 ∪ P6 ∪ Ds := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      T, P2, P3, P4, P5, P6, Ds, P]
    rcases lt_trichotomy a b with hab | hab | hab
    · rcases lt_trichotomy b c with hbc | hbc | hbc
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hab, hbc⟩)))))
      · exact Or.inr (Or.inr (Or.inl hbc))
      · rcases lt_trichotomy a c with hac | hac | hac
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hac, hbc⟩)))))
        · exact Or.inr (Or.inr (Or.inr hac.symm))
        · exact Or.inl (Or.inl (Or.inr ⟨hac, hab⟩))
    · exact Or.inr (Or.inl hab)
    · rcases lt_trichotomy a c with hac | hac | hac
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hab, hac⟩))))
      · exact Or.inr (Or.inr (Or.inr hac.symm))
      · rcases lt_trichotomy b c with hbc | hbc | hbc
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hbc, hac⟩)))
        · exact Or.inr (Or.inr (Or.inl hbc))
        · exact Or.inl (Or.inr ⟨hbc, hab⟩)
  have hd12 : Disjoint T P2 := Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => by
    simp only [T, P2, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1.2 h2.2
  have hd123 : Disjoint (T ∪ P2) P3 := Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => by
    simp only [Finset.mem_union, T, P2, P3, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1
    · exact lt_asymm h1.1 h2.1
    · exact lt_asymm (lt_trans h1.1 h1.2) h2.1
  have hd1234 : Disjoint (T ∪ P2 ∪ P3) P4 := Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => by
    simp only [Finset.mem_union, T, P2, P3, P4, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (h1 | h1) | h1
    · exact lt_asymm h1.1 (lt_trans h2.1 h2.2)
    · exact lt_asymm h1.2 h2.1
    · exact lt_asymm h1.2 h2.2
  have hd12345 : Disjoint (T ∪ P2 ∪ P3 ∪ P4) P5 := Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => by
    simp only [Finset.mem_union, T, P2, P3, P4, P5, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact lt_asymm (lt_trans h1.1 h1.2) h2.1
    · exact lt_asymm h1.1 h2.1
    · exact lt_asymm h1.2 h2.1
    · exact lt_asymm h1.1 (lt_trans h2.1 h2.2)
  have hd123456 : Disjoint (T ∪ P2 ∪ P3 ∪ P4 ∪ P5) P6 := Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => by
    simp only [Finset.mem_union, T, P2, P3, P4, P5, P6, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (((h1 | h1) | h1) | h1) | h1
    · exact lt_asymm h1.2 h2.1
    · exact lt_asymm h1.1 (lt_trans h2.1 h2.2)
    · exact lt_asymm (lt_trans h1.1 h1.2) h2.1
    · exact lt_asymm h1.1 h2.1
    · exact lt_asymm h1.2 h2.2
  have hdAll : Disjoint (T ∪ P2 ∪ P3 ∪ P4 ∪ P5 ∪ P6) Ds := Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => by
    simp only [Finset.mem_union, T, P2, P3, P4, P5, P6, Ds, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ((((h1 | h1) | h1) | h1) | h1) | h1 <;>
    rcases h2 with h2 | h2 | h2 <;>
    first | exact ne_of_lt h1.1 h2 | exact ne_of_gt h1.1 h2
          | exact ne_of_lt h1.2 h2 | exact ne_of_gt h1.2 h2
          | exact ne_of_lt (lt_trans h1.1 h1.2) h2 | exact ne_of_gt (lt_trans h1.1 h1.2) h2
  rw [hprod, hcov, Finset.sum_union hdAll, Finset.sum_union hd123456, Finset.sum_union hd12345,
    Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12,
    hP2, hP3, hP4, hP5, hP6, hDs]; ring

/-- **Theorem 3 (`T52 §2.3`): Vertex-wise `Y` and `3Z` decomposition.** -/
theorem vertex_wise_Y_Z_form {n d : ℕ} (D : OrientedDigraph n) (hreg : D.Outregular d) :
    let eFI : Fin n → ℤ := fun v =>
      (∑ i : Fin n, ∑ j : Fin n, D.Aint i v * D.Aint j v * D.Fint i j) / 2
    let eFF : Fin n → ℤ := fun v =>
      (∑ i : Fin n, ∑ j : Fin n, D.Fint v i * D.Fint v j * D.Fint i j) / 2
    let h : ℤ := 1 + 3 * (d : ℤ) - (n : ℤ)
    D.twoY / 2 = (∑ v : Fin n, eFI v) ∧
    3 * (D.sixZ / 6) = (∑ v : Fin n, eFF v) ∧
    (2 * D.trace3 ≥ (n : ℤ) * h * (h + 1) ↔ ∑ v : Fin n, (3 * eFI v - eFF v) ≥ 0) := by
  intro eFI eFF h
  have hY_even : ∀ v : Fin n, 2 ∣ ∑ i : Fin n, ∑ j : Fin n, D.Aint i v * D.Aint j v * D.Fint i j :=
    fun v => symm_pair_even (fun i j => D.Aint i v * D.Aint j v * D.Fint i j)
      (fun i j => by rw [D.Fint_symm i j]; ring) (fun i => by simp [D.Fint_diag])
  have hF_even : ∀ v : Fin n, 2 ∣ ∑ i : Fin n, ∑ j : Fin n, D.Fint v i * D.Fint v j * D.Fint i j :=
    fun v => symm_pair_even (fun i j => D.Fint v i * D.Fint v j * D.Fint i j)
      (fun i j => by rw [D.Fint_symm i j]; ring) (fun i => by simp [D.Fint_diag])
  have htwoY_eq : D.twoY = 2 * ∑ v : Fin n, eFI v := by
    have hsum : D.twoY = ∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        D.Aint i v * D.Aint j v * D.Fint i j := by
      unfold OrientedDigraph.twoY
      calc ∑ i : Fin n, ∑ j : Fin n, D.Fint i j * ∑ v : Fin n, D.Aint i v * D.Aint j v
          = ∑ i : Fin n, ∑ v : Fin n, ∑ j : Fin n, D.Aint i v * D.Aint j v * D.Fint i j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n, D.Aint i v * D.Aint j v * D.Fint i j :=
              Finset.sum_comm
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (Int.mul_ediv_cancel' (hY_even v)).symm
  have hsixZ_eq : D.sixZ = 2 * ∑ v : Fin n, eFF v := by
    have hsum : D.sixZ = ∑ v : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        D.Fint v i * D.Fint v j * D.Fint i j :=
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [D.Fint_symm j v]; ring
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (Int.mul_ediv_cancel' (hF_even v)).symm
  have hsixZ_div6 : 6 ∣ D.sixZ := six_dvd_symm_triple D.Fint D.Fint_symm D.Fint_diag
  refine ⟨by omega, by omega, ?_⟩
  have h11 := cubic_Y_minus_Z_identity D hreg
  have hsum_eq : ∑ v : Fin n, (3 * eFI v - eFF v) = 3 * (∑ v : Fin n, eFI v) - ∑ v : Fin n, eFF v := by
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_eq]; dsimp [h] at h11 ⊢; omega

/-! ## §2. Cyclic Intervals, Regular Tournaments & Substitution Equivalence (`T52 §2.2, §2.5`) -/

/-- Circulant cyclic interval digraph `C_n^{1..d}` on `Fin n`. -/
def cyclicInterval (n d : ℕ) (hd : 2 * d < n) : OrientedDigraph n where
  adj i j := decide (1 ≤ (j.val + n - i.val) % n ∧ (j.val + n - i.val) % n ≤ d)
  loopless i := by
    have : (i.val + n - i.val) % n = 0 := by rw [show i.val + n - i.val = n by omega, Nat.mod_self]
    simp
  oriented i j hij := by
    simp only [decide_eq_true_eq] at hij
    simp only [decide_eq_false_iff_not]
    intro hji
    have hsum : ((j.val + n - i.val) % n + (i.val + n - j.val) % n) % n = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show j.val + n - i.val + (i.val + n - j.val) = 2 * n by omega,
        Nat.mul_mod_left 2 n]
    have hpos : 0 < (j.val + n - i.val) % n + (i.val + n - j.val) % n := by omega
    have hlt : (j.val + n - i.val) % n + (i.val + n - j.val) % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hsum; omega

lemma cyclicInterval_outregular (n d : ℕ) (hd : 2 * d < n) :
    (cyclicInterval n d hd).Outregular d := by
  intro i
  unfold OrientedDigraph.outDeg OrientedDigraph.O
  have hcard : (Finset.Icc 1 d).card = d := by simp
  refine (Finset.card_bij (fun j _ => (j.val + n - i.val) % n) ?_ ?_ ?_).trans hcard
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval,
      decide_eq_true_eq] at hj
    exact Finset.mem_Icc.mpr hj
  · intro j1 hj1 j2 hj2 heq
    apply Fin.ext
    have hmod1 : (i.val + (j1.val + n - i.val) % n) % n = j1.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + (j1.val + n - i.val) = j1.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
    have hmod2 : (i.val + (j2.val + n - i.val) % n) % n = j2.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + (j2.val + n - i.val) = j2.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j2.isLt]
    rw [← hmod1, ← hmod2, heq]
  · intro s hs
    have hs' : 1 ≤ s ∧ s ≤ d := Finset.mem_Icc.mp hs
    refine ⟨⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩, ?_, mod_diff_of_add i.isLt (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval, decide_eq_true_eq]
    rw [mod_diff_of_add i.isLt (by omega)]; exact hs'

private lemma card_nat_triples_sum (s : ℕ) :
    2 * ((Finset.univ.filter fun t : Fin (s + 1) × Fin (s + 1) =>
      t.1.val + t.2.val ≤ s).card) = (s + 1) * (s + 2) := by
  induction s with
  | zero => decide
  | succ s ih =>
    let A := Finset.univ.filter fun t : Fin (s + 2) × Fin (s + 2) => t.1.val + t.2.val ≤ s
    let B := Finset.univ.filter fun t : Fin (s + 2) × Fin (s + 2) => t.1.val + t.2.val = s + 1
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun t h1 h2 => by
      simp [A, B] at h1 h2; omega
    have hun : (Finset.univ.filter fun t : Fin (s + 2) × Fin (s + 2) =>
        t.1.val + t.2.val ≤ s + 1) = A ∪ B := by ext t; simp [A, B]; omega
    have hA : A.card = (Finset.univ.filter fun t : Fin (s + 1) × Fin (s + 1) =>
        t.1.val + t.2.val ≤ s).card :=
      Finset.card_bij
        (fun t ht => (⟨t.1.val, by simp [A] at ht; omega⟩, ⟨t.2.val, by simp [A] at ht; omega⟩))
        (fun t ht => by simp [A] at ht ⊢; exact ht)
        (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h => by simp at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))
        (fun ⟨a, b⟩ h => ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩),
          by simp [A] at h ⊢; exact h, rfl⟩)
    have hB : B.card = s + 2 :=
      (Finset.card_bij (fun t _ => t.1) (fun _ _ => Finset.mem_univ _)
        (fun ⟨a, b⟩ ha ⟨c, d⟩ hc heq => by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
          have ha' : a.val + b.val = s + 1 := ha
          have hc' : c.val + d.val = s + 1 := hc
          have hv : a.val = c.val := congrArg Fin.val heq
          exact Prod.ext heq (Fin.ext (show b.val = d.val by omega)))
        (fun a _ => ⟨(a, ⟨s + 1 - a.val, by omega⟩), by simp [B]; omega, rfl⟩)).trans
        (by simp)
    rw [hun, Finset.card_union_of_disjoint hdisj, hA, hB]
    linarith [ih]

/-- **Theorem 6 (`T52 §2.2 & §2.5`): Exact rooted 3-cycle trace on `C_n^{1..d}`.** -/
theorem cyclic_interval_excess_trace_exact (n d : ℕ) (hd : 2 * d < n) (hn : n ≤ 3 * d) :
    let h : ℤ := 1 + 3 * (d : ℤ) - (n : ℤ)
    2 * (cyclicInterval n d hd).trace3 = (n : ℤ) * h * (h + 1) := by
  intro h
  set s : ℕ := 3 * d - n with hs_def
  have hsh : h = (s : ℤ) + 1 := by dsimp [h]; omega
  have hstep_sum : ∀ (i j k : Fin n),
      ((j.val + n - i.val) % n + (k.val + n - j.val) % n + (i.val + n - k.val) % n) % n = 0 := by
    intro i j k
    have h1 : ((j.val + n - i.val) % n + (k.val + n - j.val) % n + (i.val + n - k.val) % n) % n =
        ((j.val + n - i.val) + (k.val + n - j.val) + (i.val + n - k.val)) % n := by
      simp only [Nat.add_mod, Nat.mod_mod]
    have h2 : (j.val + n - i.val) + (k.val + n - j.val) + (i.val + n - k.val) = 3 * n := by omega
    rw [h1, h2, Nat.mul_mod_left]
  have hroot : ∀ i : Fin n,
      (∑ j : Fin n, ∑ k : Fin n,
        (cyclicInterval n d hd).Aint i j * (cyclicInterval n d hd).Aint j k *
          (cyclicInterval n d hd).Aint k i) =
      ((Finset.univ.filter fun t : Fin (s + 1) × Fin (s + 1) =>
        t.1.val + t.2.val ≤ s).card : ℤ) := by
    intro i
    let P := (Finset.univ.filter fun p : Fin n × Fin n =>
      (cyclicInterval n d hd).adj i p.1 = true ∧
      (cyclicInterval n d hd).adj p.1 p.2 = true ∧
      (cyclicInterval n d hd).adj p.2 i = true)
    have hsum : (∑ j : Fin n, ∑ k : Fin n,
        (cyclicInterval n d hd).Aint i j * (cyclicInterval n d hd).Aint j k *
          (cyclicInterval n d hd).Aint k i) = (P.card : ℤ) := by
      let g : Fin n × Fin n → ℤ := fun p =>
        (cyclicInterval n d hd).Aint i p.1 * (cyclicInterval n d hd).Aint p.1 p.2 *
          (cyclicInterval n d hd).Aint p.2 i
      rw [(Fintype.sum_prod_type g).symm]
      have : ∀ p : Fin n × Fin n, g p =
          if ((cyclicInterval n d hd).adj i p.1 = true ∧
              (cyclicInterval n d hd).adj p.1 p.2 = true ∧
              (cyclicInterval n d hd).adj p.2 i = true) then (1 : ℤ) else 0 := by
        intro p; dsimp [g]; unfold OrientedDigraph.Aint
        cases (cyclicInterval n d hd).adj i p.1 <;>
        cases (cyclicInterval n d hd).adj p.1 p.2 <;>
        cases (cyclicInterval n d hd).adj p.2 i <;> simp
      simp_rw [this]; simp [P, Finset.sum_boole]
    rw [hsum]; congr 1
    have htri_eq : ∀ p : Fin n × Fin n, p ∈ P →
        (p.1.val + n - i.val) % n + (p.2.val + n - p.1.val) % n + (i.val + n - p.2.val) % n = n := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval,
        decide_eq_true_eq] at hp
      have hm := hstep_sum i p.1 p.2
      set a := (p.1.val + n - i.val) % n
      set b := (p.2.val + n - p.1.val) % n
      set c := (i.val + n - p.2.val) % n
      have hpos : 0 < a + b + c := by omega
      have hlt : a + b + c < 2 * n := by omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm
      have hq1 : q = 1 := by nlinarith
      rw [hq, hq1, mul_one]
    refine Finset.card_bij
      (fun p hp =>
        let a := (p.1.val + n - i.val) % n
        let b := (p.2.val + n - p.1.val) % n
        (⟨d - a, by
            have heq := htri_eq p hp
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval,
              decide_eq_true_eq] at hp; omega⟩,
         ⟨d - b, by
            have heq := htri_eq p hp
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval,
              decide_eq_true_eq] at hp; omega⟩))
      ?_ ?_ ?_
    · intro p hp
      have heq := htri_eq p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval,
        decide_eq_true_eq] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro p1 hp1 p2 hp2 heq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval,
        decide_eq_true_eq] at hp1 hp2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      have ha : (p1.1.val + n - i.val) % n = (p2.1.val + n - i.val) % n := by omega
      have hj : p1.1 = p2.1 := Fin.ext <| by
        have h1 : (i.val + (p1.1.val + n - i.val) % n) % n = p1.1.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.val + (p1.1.val + n - i.val) = p1.1.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt p1.1.isLt]
        have h2 : (i.val + (p2.1.val + n - i.val) % n) % n = p2.1.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.val + (p2.1.val + n - i.val) = p2.1.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt p2.1.isLt]
        rw [← h1, ← h2, ha]
      rcases p1 with ⟨j1, k1⟩; rcases p2 with ⟨j2, k2⟩
      dsimp at hj heq hp1 hp2 ⊢
      subst hj
      have hb : (k1.val + n - j1.val) % n = (k2.val + n - j1.val) % n := by omega
      have hk : k1 = k2 := Fin.ext <| by
        have h1 : (j1.val + (k1.val + n - j1.val) % n) % n = k1.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j1.val + (k1.val + n - j1.val) = k1.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
        have h2 : (j1.val + (k2.val + n - j1.val) % n) % n = k2.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j1.val + (k2.val + n - j1.val) = k2.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k2.isLt]
        rw [← h1, ← h2, hb]
      exact Prod.ext rfl hk
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      let a := d - x.val
      let b := d - y.val
      let c := d - (s - x.val - y.val)
      have habc : a + b + c = n := by dsimp [a, b, c]; omega
      let j : Fin n := ⟨(i.val + a) % n, Nat.mod_lt _ (by omega)⟩
      let k : Fin n := ⟨(j.val + b) % n, Nat.mod_lt _ (by omega)⟩
      have ha_eq : (j.val + n - i.val) % n = a := mod_diff_of_add i.isLt (by omega)
      have hb_eq : (k.val + n - j.val) % n = b := mod_diff_of_add j.isLt (by omega)
      have hc_eq : (i.val + n - k.val) % n = c := by
        have hk_eq : k.val = (i.val + (a + b)) % n := by
          dsimp [k, j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hrem : (k.val + c) % n = i.val := by
          rw [hk_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, habc,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [← hrem]; exact mod_diff_of_add k.isLt (by omega)
      refine ⟨(j, k), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval,
          decide_eq_true_eq]
        rw [ha_eq, hb_eq, hc_eq]; dsimp [a, b, c]; omega
      · apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [ha_eq]; dsimp [a]; omega
        · rw [hb_eq]; dsimp [b]; omega
  unfold OrientedDigraph.trace3
  simp_rw [hroot]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcZ : (2 : ℤ) * ((Finset.univ.filter fun t : Fin (s + 1) × Fin (s + 1) =>
      t.1.val + t.2.val ≤ s).card : ℤ) = ((s : ℤ) + 1) * ((s : ℤ) + 2) := by
    exact_mod_cast card_nat_triples_sum s
  rw [hsh]; nlinarith [hcZ]

/-- Regular tournament of odd order `m = 2k + 1`. -/
def regTourn (k : ℕ) : OrientedDigraph (2 * k + 1) :=
  cyclicInterval (2 * k + 1) k (by omega)

/-- Lexicographic substitution `D[E]` on `Fin n × Fin m` (re-indexed via `finProdFinEquiv`). -/
def lexSubst {n m : ℕ} (D : OrientedDigraph n) (E : OrientedDigraph m) :
    OrientedDigraph (n * m) where
  adj u v :=
    let p := finProdFinEquiv.symm u
    let q := finProdFinEquiv.symm v
    if p.1 = q.1 then E.adj p.2 q.2 else D.adj p.1 q.1
  loopless u := by simp [E.loopless]
  oriented u v huv := by
    dsimp at huv ⊢
    by_cases h : (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1
    · rw [ite_eq_left h] at huv; rw [ite_eq_left h.symm]; exact E.oriented _ _ huv
    · rw [ite_eq_right h] at huv; rw [ite_eq_right (Ne.symm h)]; exact D.oriented _ _ huv

/-- **Theorem 4 (`T52 §2.2`): Regular-tournament blowup exact degree and cubic trace.** -/
theorem regular_tournament_blowup_trace {n d : ℕ} (D : OrientedDigraph n)
    (hreg : D.Outregular d) (k : ℕ) :
    let m : ℕ := 2 * k + 1
    let B := lexSubst D (regTourn k)
    let h : ℤ := 1 + 3 * (d : ℤ) - (n : ℤ)
    B.Outregular (m * d + k) ∧
    8 * (regTourn k).trace3 = (m : ℤ) * ((m : ℤ) ^ 2 - 1) ∧
    2 * (3 * ((m * d + k : ℕ) : ℤ) - ((n * m : ℕ) : ℤ)) = (m : ℤ) * (2 * h + 1) - 3 ∧
    8 * B.trace3 = 8 * (m : ℤ) ^ 3 * D.trace3 + (n : ℤ) * (m : ℤ) * ((m : ℤ) ^ 2 - 1) := by
  intro m B h
  have hT_reg : 8 * (regTourn k).trace3 = (m : ℤ) * ((m : ℤ) ^ 2 - 1) := by
    by_cases hk : k = 0
    · subst hk
      have htr : (regTourn 0).trace3 = 0 := by
        unfold OrientedDigraph.trace3; simp [OrientedDigraph.Aint, (regTourn 0).loopless]
      simp [htr, m]
    · have hc := cyclic_interval_excess_trace_exact (2 * k + 1) k (by omega) (by omega)
      change 2 * (regTourn k).trace3 = _ at hc
      have hval : (1 + 3 * (k : ℤ) - ((2 * k + 1 : ℕ) : ℤ)) = (k : ℤ) := by push_cast; ring
      rw [hval] at hc
      have hm : (m : ℤ) = 2 * (k : ℤ) + 1 := by dsimp [m]
      rw [hm]; nlinarith [hc]
  have hB_reg : B.Outregular (m * d + k) := by
    intro u
    unfold OrientedDigraph.outDeg OrientedDigraph.O
    let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
    let p := e.symm u
    have hbij : (Finset.univ.filter fun v : Fin (n * m) => B.adj u v = true).card =
        (Finset.univ.filter fun q : Fin n × Fin m =>
          (if p.1 = q.1 then (regTourn k).adj p.2 q.2 else D.adj p.1 q.1) = true).card :=
      Finset.card_bij (fun v _ => e.symm v)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv)
        (fun _ _ _ _ heq => e.symm.injective heq)
        (fun q hq => ⟨e q, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          change (if p.1 = (e.symm (e q)).1 then _ else _) = true
          rw [e.symm_apply_apply]; exact hq, e.symm_apply_apply q⟩)
    rw [hbij]
    let S1 := Finset.univ.filter fun q : Fin n × Fin m =>
      p.1 = q.1 ∧ (regTourn k).adj p.2 q.2 = true
    let S2 := Finset.univ.filter fun q : Fin n × Fin m =>
      p.1 ≠ q.1 ∧ D.adj p.1 q.1 = true
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun q h1 h2 => by
      simp [S1, S2] at h1 h2; exact h2.1 h1.1
    have hun : (Finset.univ.filter fun q : Fin n × Fin m =>
        (if p.1 = q.1 then (regTourn k).adj p.2 q.2 else D.adj p.1 q.1) = true) = S1 ∪ S2 := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
      by_cases heq : p.1 = q.1 <;> simp [heq]
    rw [hun, Finset.card_union_of_disjoint hdisj]
    have hS1 : S1.card = k :=
      (Finset.card_bij (fun q _ => q.2)
        (fun q hq => by simp [S1, OrientedDigraph.O] at hq ⊢; exact hq.2)
        (fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq => by
          simp [S1] at h1 h2; exact Prod.ext (h1.1.symm.trans h2.1) heq)
        (fun b hb => ⟨(p.1, b), by simp [S1, OrientedDigraph.O] at hb ⊢; exact hb⟩)).trans
        (cyclicInterval_outregular (2 * k + 1) k (Nat.lt_succ_self (2 * k)) p.2)
    have hS2 : S2.card = m * d := by
      have : S2 = (D.O p.1) ×ˢ (Finset.univ : Finset (Fin m)) := by
        ext ⟨i, j⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          OrientedDigraph.O, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; simp [D.loopless] at h, h⟩⟩
      rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      change D.outDeg p.1 * m = m * d; rw [hreg p.1, mul_comm]
    omega
  have hB_tr : B.trace3 = (m : ℤ) ^ 3 * D.trace3 + (n : ℤ) * (regTourn k).trace3 := by
    let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
    have hA : ∀ u v : Fin n × Fin m, B.Aint (e u) (e v) =
        if u.1 = v.1 then (regTourn k).Aint u.2 v.2 else D.Aint u.1 v.1 := by
      intro u v; unfold OrientedDigraph.Aint
      change (if (if (e.symm (e u)).1 = (e.symm (e v)).1
        then (regTourn k).adj (e.symm (e u)).2 (e.symm (e v)).2
        else D.adj (e.symm (e u)).1 (e.symm (e v)).1) then (1 : ℤ) else 0) = _
      rw [e.symm_apply_apply, e.symm_apply_apply]
      by_cases heq : u.1 = v.1 <;> simp [heq]
    have hB_sum : B.trace3 = ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m, ∑ r : Fin n × Fin m,
        (if p.1 = q.1 then (regTourn k).Aint p.2 q.2 else D.Aint p.1 q.1) *
        (if q.1 = r.1 then (regTourn k).Aint q.2 r.2 else D.Aint q.1 r.1) *
        (if r.1 = p.1 then (regTourn k).Aint r.2 p.2 else D.Aint r.1 p.1) := by
      unfold OrientedDigraph.trace3
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun r _ => by rw [hA, hA, hA]
    have hsplit : ∀ (p q r : Fin n × Fin m),
        (if p.1 = q.1 then (regTourn k).Aint p.2 q.2 else D.Aint p.1 q.1) *
        (if q.1 = r.1 then (regTourn k).Aint q.2 r.2 else D.Aint q.1 r.1) *
        (if r.1 = p.1 then (regTourn k).Aint r.2 p.2 else D.Aint r.1 p.1) =
        (if p.1 = q.1 ∧ q.1 = r.1 then
          (regTourn k).Aint p.2 q.2 * (regTourn k).Aint q.2 r.2 * (regTourn k).Aint r.2 p.2
         else 0) +
        D.Aint p.1 q.1 * D.Aint q.1 r.1 * D.Aint r.1 p.1 := by
      intro p q r
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : q.1 = r.1 <;> by_cases h3 : r.1 = p.1
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left ⟨h1, h2⟩,
          h1, D.Aint_diag]; ring
      · exact absurd (h1.trans h2).symm h3
      · exact absurd (h3.trans h1) (Ne.symm h2)
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
          ite_eq_right (fun hp => h2 hp.2), h1]
        have hzero : D.Aint q.1 r.1 * D.Aint r.1 q.1 = 0 := D.Aint_mul_rev q.1 r.1
        calc (regTourn k).Aint p.2 q.2 * D.Aint q.1 r.1 * D.Aint r.1 q.1
            = (regTourn k).Aint p.2 q.2 * (D.Aint q.1 r.1 * D.Aint r.1 q.1) := by ring
          _ = 0 := by rw [hzero, mul_zero]
          _ = 0 + D.Aint q.1 q.1 * D.Aint q.1 r.1 * D.Aint r.1 q.1 := by rw [D.Aint_diag]; ring
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3,
          ite_eq_right (fun hp => h1 hp.1), h2, h3, D.Aint_diag]; ring
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3,
          ite_eq_right (fun hp => h1 hp.1), h2]
        have hzero : D.Aint p.1 r.1 * D.Aint r.1 p.1 = 0 := D.Aint_mul_rev p.1 r.1
        calc D.Aint p.1 r.1 * (regTourn k).Aint q.2 r.2 * D.Aint r.1 p.1
            = (regTourn k).Aint q.2 r.2 * (D.Aint p.1 r.1 * D.Aint r.1 p.1) := by ring
          _ = 0 := by rw [hzero, mul_zero]
          _ = 0 + D.Aint p.1 r.1 * D.Aint r.1 r.1 * D.Aint r.1 p.1 := by rw [D.Aint_diag]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
          ite_eq_right (fun hp => h1 hp.1), h3]
        have := D.Aint_mul_rev p.1 q.1
        rw [D.Aint_diag]; simp [this]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          ite_eq_right (fun hp => h1 hp.1)]; ring
    rw [hB_sum]; simp_rw [hsplit, Finset.sum_add_distrib]
    have hinner : (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m, ∑ r : Fin n × Fin m,
        if p.1 = q.1 ∧ q.1 = r.1 then
          (regTourn k).Aint p.2 q.2 * (regTourn k).Aint q.2 r.2 * (regTourn k).Aint r.2 p.2
        else 0) = (n : ℤ) * (regTourn k).trace3 := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hcell : ∀ i : Fin n,
          (∑ x : Fin m, ∑ j : Fin n, ∑ y : Fin m, ∑ l : Fin n, ∑ z : Fin m,
            if i = j ∧ j = l then
              (regTourn k).Aint x y * (regTourn k).Aint y z * (regTourn k).Aint z x
            else 0) = (regTourn k).trace3 := by
        intro i; unfold OrientedDigraph.trace3
        refine Finset.sum_congr rfl fun x _ => ?_
        have hstep : ∀ j : Fin n,
            (∑ y : Fin m, ∑ l : Fin n, ∑ z : Fin m,
              if i = j ∧ j = l then
                (regTourn k).Aint x y * (regTourn k).Aint y z * (regTourn k).Aint z x
              else 0) =
            if i = j then ∑ y : Fin m, ∑ z : Fin m,
              (regTourn k).Aint x y * (regTourn k).Aint y z * (regTourn k).Aint z x
            else 0 := fun j => by by_cases hij : i = j <;> simp [hij]
        simp_rw [hstep]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
      simp_rw [hcell]; simp [Finset.sum_const]
    have houter : (∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m, ∑ r : Fin n × Fin m,
        D.Aint p.1 q.1 * D.Aint q.1 r.1 * D.Aint r.1 p.1) = (m : ℤ) ^ 3 * D.trace3 := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hconst : ∀ i : Fin n,
          (∑ _x : Fin m, ∑ j : Fin n, ∑ _y : Fin m, ∑ l : Fin n, ∑ _z : Fin m,
            D.Aint i j * D.Aint j l * D.Aint l i) =
          (m : ℤ) ^ 3 * ∑ j : Fin n, ∑ l : Fin n, D.Aint i j * D.Aint j l * D.Aint l i := by
        intro i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      simp_rw [hconst]; rw [← Finset.mul_sum]; rfl
    rw [hinner, houter]; ring
  refine ⟨hB_reg, hT_reg, ?_, ?_⟩
  · dsimp [m, h]; ring
  · rw [hB_tr]; linear_combination (n : ℤ) * hT_reg

/-- **Theorem 5 (`T52 §2.2 (9)`): Equivalence of sharp cubic and diagonal correction.** -/
theorem sharp_cubic_equiv_diagonal_correction :
    (∀ (n d : ℕ) (D : OrientedDigraph n), D.Outregular d → n < 3 * d →
      2 * D.trace3 ≥ (n : ℤ) * (3 * (d : ℤ) - (n : ℤ)) ^ 2) ↔
    (∀ (n d : ℕ) (D : OrientedDigraph n), D.Outregular d → n ≤ 3 * d + 1 →
      2 * D.trace3 ≥ (n : ℤ) * (1 + 3 * (d : ℤ) - (n : ℤ)) * (2 + 3 * (d : ℤ) - (n : ℤ))) := by
  constructor
  · intro hweak n d D hreg hn
    by_cases hn0 : n = 0
    · subst hn0; simp [OrientedDigraph.trace3]
    set h : ℤ := 1 + 3 * (d : ℤ) - (n : ℤ) with hh_def
    have hh_nn : 0 ≤ h := by omega
    by_cases hh0 : h = 0
    · rw [hh0]; simp
      have hT_nn : 0 ≤ D.trace3 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
          unfold OrientedDigraph.Aint; split_ifs <;> norm_num
      omega
    have hh_pos : 1 ≤ h := by omega
    let k : ℕ := 3 * n * (h.toNat + 1) + 2
    let m : ℕ := 2 * k + 1
    obtain ⟨hB_reg, _, hB_exc, hB_tr⟩ := regular_tournament_blowup_trace D hreg k
    change 2 * (3 * ((m * d + k : ℕ) : ℤ) - ((n * m : ℕ) : ℤ)) = (m : ℤ) * (2 * h + 1) - 3 at hB_exc
    change 8 * (lexSubst D (regTourn k)).trace3 =
      8 * (m : ℤ) ^ 3 * D.trace3 + (n : ℤ) * (m : ℤ) * ((m : ℤ) ^ 2 - 1) at hB_tr
    have hcast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh_nn
    have hm_gt : 3 * (n : ℤ) * (2 * h + 1) < (m : ℤ) := by
      dsimp [m, k]; rw [hcast]; nlinarith
    have hm_pos : (0 : ℤ) < (m : ℤ) := by dsimp [m]; positivity
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hB_pos : n * m < 3 * (m * d + k) := by
      have h1 : 3 < (m : ℤ) * (2 * h + 1) := by nlinarith [hm_gt, hh_pos, hn_pos]
      have h2 : 0 < 2 * (3 * ((m * d + k : ℕ) : ℤ) - ((n * m : ℕ) : ℤ)) := by
        rw [hB_exc]; linarith
      omega
    have hsharp := hweak (n * m) (m * d + k) (lexSubst D (regTourn k)) hB_reg hB_pos
    have h4 : 8 * (lexSubst D (regTourn k)).trace3 ≥
        (n : ℤ) * (m : ℤ) * ((m : ℤ) * (2 * h + 1) - 3) ^ 2 := by
      have hsq : (2 * (3 * ((m * d + k : ℕ) : ℤ) - ((n * m : ℕ) : ℤ))) ^ 2 =
          ((m : ℤ) * (2 * h + 1) - 3) ^ 2 := by rw [hB_exc]
      have : ((n * m : ℕ) : ℤ) = (n : ℤ) * (m : ℤ) := by push_cast; rfl
      rw [← hsq]; nlinarith [hsharp, this]
    rw [hB_tr] at h4
    have hmul : 4 * (m : ℤ) ^ 3 * (2 * D.trace3 - (n : ℤ) * h * (h + 1)) ≥
        -6 * (n : ℤ) * (m : ℤ) ^ 2 * (2 * h + 1) + 10 * (n : ℤ) * (m : ℤ) := by
      have hdiff : (8 * (m : ℤ) ^ 3 * D.trace3 + (n : ℤ) * (m : ℤ) * ((m : ℤ) ^ 2 - 1)) -
          (n : ℤ) * (m : ℤ) * ((m : ℤ) * (2 * h + 1) - 3) ^ 2 =
          4 * (m : ℤ) ^ 3 * (2 * D.trace3 - (n : ℤ) * h * (h + 1)) +
          6 * (n : ℤ) * (m : ℤ) ^ 2 * (2 * h + 1) - 10 * (n : ℤ) * (m : ℤ) := by ring
      linarith [h4, hdiff]
    have hlow : -4 * (m : ℤ) ^ 3 < -6 * (n : ℤ) * (m : ℤ) ^ 2 * (2 * h + 1) + 10 * (n : ℤ) * (m : ℤ) := by
      have h1 : 2 * (m : ℤ) ^ 2 * (3 * (n : ℤ) * (2 * h + 1)) < 2 * (m : ℤ) ^ 2 * (m : ℤ) :=
        mul_lt_mul_of_pos_left hm_gt (by positivity)
      have h2 : 0 < 10 * (n : ℤ) * (m : ℤ) := by positivity
      nlinarith [h1, h2, hm_pos]
    have hge0 : 0 ≤ 2 * D.trace3 - (n : ℤ) * h * (h + 1) := by
      by_contra hneg; push Not at hneg
      have hle : 4 * (m : ℤ) ^ 3 * (2 * D.trace3 - (n : ℤ) * h * (h + 1)) ≤ -4 * (m : ℤ) ^ 3 := by
        nlinarith [hneg, pow_pos hm_pos 3]
      linarith [hmul, hlow, hle]
    have hh2 : (2 + 3 * (d : ℤ) - (n : ℤ)) = h + 1 := by dsimp [h]; ring
    rw [hh2]; linarith [hge0]
  · intro hstr n d D hreg hn
    have h1 := hstr n d D hreg (by omega)
    have hx : (0 : ℤ) ≤ 3 * (d : ℤ) - (n : ℤ) := by omega
    nlinarith [h1, hx]

/-- **Theorem 7 (`T52 §2.5 (12)`): Subquadratic triangle-correction barrier.** -/
theorem subquadratic_triangle_barrier (α C₀ C₁ : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ (n d : ℕ) (hd : 2 * d < n), n < 3 * d ∧
      C₀ * ((cyclicInterval n d hd).trace3 : ℝ) / (n : ℝ) ^ 3 + C₁ / (n : ℝ) <
        (((3 * d - n : ℕ) : ℝ) / (n : ℝ)) ^ α := by
  let K : ℝ := (C₀ / 4 + C₁ / 2 + 1) * (6 : ℝ) ^ α
  have hK_pos : 0 < K := by positivity
  have hgap : 0 < 2 - α := by linarith
  obtain ⟨t0, ht0⟩ := exists_nat_gt (K ^ (1 / (2 - α)))
  let t : ℕ := max 2 t0
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_pow : K < (t : ℝ) ^ (2 - α) := by
    have hlt : K ^ (1 / (2 - α)) < (t : ℝ) :=
      lt_of_lt_of_le ht0 (by exact_mod_cast le_max_right 2 t0)
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hK_pos) _) hlt hgap
    rwa [← Real.rpow_mul (le_of_lt hK_pos), one_div_mul_cancel (ne_of_gt hgap), Real.rpow_one] at h1
  let d : ℕ := t ^ 2
  let n : ℕ := 3 * t ^ 2 + 1 - t
  have ht_le_sq : t ≤ t ^ 2 := by nlinarith [ht2]
  have hd : 2 * d < n := by dsimp [d, n]; omega
  have hlt3 : n < 3 * d := by dsimp [d, n]; omega
  refine ⟨n, d, hd, hlt3, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_lo : 2 * (t : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by dsimp [n]; omega : 2 * t ^ 2 ≤ n)
  have hn_hi : (n : ℝ) ≤ 3 * (t : ℝ) ^ 2 := by exact_mod_cast (by dsimp [n]; omega : n ≤ 3 * t ^ 2)
  have htr_exact : 2 * ((cyclicInterval n d hd).trace3 : ℝ) =
      (n : ℝ) * (t : ℝ) * ((t : ℝ) + 1) := by
    have hz := cyclic_interval_excess_trace_exact n d hd (le_of_lt hlt3)
    have hh : (1 + 3 * (d : ℤ) - (n : ℤ)) = (t : ℤ) := by
      have ht_le_z : (t : ℤ) ≤ 3 * (t : ℤ) ^ 2 + 1 := by nlinarith [ht2]
      have hn_eq : (n : ℤ) = 3 * (t : ℤ) ^ 2 + 1 - (t : ℤ) := by
        dsimp [n]; rw [Int.ofNat_sub (by omega : t ≤ 3 * t ^ 2 + 1)]; push_cast; rfl
      dsimp [d]; linarith
    rw [hh] at hz; exact_mod_cast hz
  have hRHS_le : C₀ * ((cyclicInterval n d hd).trace3 : ℝ) / (n : ℝ) ^ 3 + C₁ / (n : ℝ) ≤
      (C₀ / 4 + C₁ / 2) / (t : ℝ) ^ 2 := by
    have hT_le : ((cyclicInterval n d hd).trace3 : ℝ) / (n : ℝ) ^ 3 ≤ 1 / (4 * (t : ℝ) ^ 2) := by
      have ht1 : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
        linarith
      have hnum : (n : ℝ) * (t : ℝ) * ((t : ℝ) + 1) ≤ 2 * (n : ℝ) * (t : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left ht1 (mul_nonneg (le_of_lt hn_pos) (le_of_lt ht_pos))
        linarith
      have hdiv : ((cyclicInterval n d hd).trace3 : ℝ) / (n : ℝ) ^ 3 =
          (2 * ((cyclicInterval n d hd).trace3 : ℝ)) / (2 * (n : ℝ) ^ 3) := by ring
      rw [hdiv, htr_exact, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnsq : 4 * (t : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 := by nlinarith [hn_lo]
      nlinarith [hnum, hnsq, hn_pos]
    have hC1_le : C₁ / (n : ℝ) ≤ C₁ / (2 * (t : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hC₁ (by positivity) hn_lo
    have hC0_le : C₀ * ((cyclicInterval n d hd).trace3 : ℝ) / (n : ℝ) ^ 3 ≤ C₀ / (4 * (t : ℝ) ^ 2) := by
      calc C₀ * ((cyclicInterval n d hd).trace3 : ℝ) / (n : ℝ) ^ 3
          = C₀ * (((cyclicInterval n d hd).trace3 : ℝ) / (n : ℝ) ^ 3) := by ring
        _ ≤ C₀ * (1 / (4 * (t : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hT_le hC₀
        _ = C₀ / (4 * (t : ℝ) ^ 2) := by ring
    calc C₀ * ((cyclicInterval n d hd).trace3 : ℝ) / (n : ℝ) ^ 3 + C₁ / (n : ℝ)
        ≤ C₀ / (4 * (t : ℝ) ^ 2) + C₁ / (2 * (t : ℝ) ^ 2) := add_le_add hC0_le hC1_le
      _ = (C₀ / 4 + C₁ / 2) / (t : ℝ) ^ 2 := by ring
  have hLHS_ge : (6 * (t : ℝ)) ^ (-α) ≤ (((3 * d - n : ℕ) : ℝ) / (n : ℝ)) ^ α := by
    have hbase : (1 : ℝ) / (6 * (t : ℝ)) ≤ ((3 * d - n : ℕ) : ℝ) / (n : ℝ) := by
      have hnum : (t : ℝ) ≤ 2 * ((3 * d - n : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [d, n]; omega : t ≤ 2 * (3 * d - n))
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith [hnum, hn_hi]
    have h1 := Real.rpow_le_rpow (by positivity) hbase (le_of_lt hα0)
    rwa [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at h1
  have hstrict : (C₀ / 4 + C₁ / 2) / (t : ℝ) ^ 2 < (6 * (t : ℝ)) ^ (-α) := by
    have hmul : (6 * (t : ℝ)) ^ α * ((C₀ / 4 + C₁ / 2) / (t : ℝ) ^ 2) < 1 := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt ht_pos)]
      have ht_split : (t : ℝ) ^ α / (t : ℝ) ^ 2 = 1 / (t : ℝ) ^ (2 - α) := by
        rw [show (t : ℝ) ^ 2 = (t : ℝ) ^ ((2 : ℝ)) by norm_cast,
          ← Real.rpow_sub ht_pos, show α - 2 = -(2 - α) by ring,
          Real.rpow_neg (le_of_lt ht_pos), one_div]
      calc (6 : ℝ) ^ α * (t : ℝ) ^ α * ((C₀ / 4 + C₁ / 2) / (t : ℝ) ^ 2)
          = (C₀ / 4 + C₁ / 2) * (6 : ℝ) ^ α * ((t : ℝ) ^ α / (t : ℝ) ^ 2) := by ring
        _ = (C₀ / 4 + C₁ / 2) * (6 : ℝ) ^ α / (t : ℝ) ^ (2 - α) := by rw [ht_split]; ring
        _ < K / (t : ℝ) ^ (2 - α) :=
            div_lt_div_of_pos_right (by dsimp [K]; linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) α])
              (Real.rpow_pos_of_pos ht_pos _)
        _ < 1 := (div_lt_one (Real.rpow_pos_of_pos ht_pos _)).mpr ht_pow
    have hpos6 : 0 < (6 * (t : ℝ)) ^ α := Real.rpow_pos_of_pos (by positivity) α
    rw [Real.rpow_neg (by positivity)]
    have := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hpos6)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos6), one_mul, mul_one] at this
  exact lt_of_le_of_lt hRHS_le (lt_of_lt_of_le hstrict hLHS_ge)

/-! ## §3. Weighted Cubic `B_q`, Concavity, Cap Descent & Substitution Closure (`T52 §3–§3.1`) -/

/-- **Theorem 8 (`T52 §3`): One endpoint suffices for `B_3(A, w, H) ≥ 0`.** -/
theorem weighted_cubic_endpoint_suffices {n : ℕ} (A : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hT : 0 ≤ weightedTrace3 A w) (Hmax : ℝ) (hHmax : 0 ≤ Hmax)
    (hend : 0 ≤ B_q 3 A w Hmax) :
    ∀ H : ℝ, 0 ≤ H → H ≤ Hmax → 0 ≤ B_q 3 A w H := by
  intro H hH0 hH1
  by_cases hz : Hmax = 0
  · subst hz; have : H = 0 := le_antisymm hH1 hH0; subst this; exact hend
  have hHmax_pos : 0 < Hmax := lt_of_le_of_ne hHmax (Ne.symm hz)
  let t : ℝ := H / Hmax
  have ht0 : 0 ≤ t := div_nonneg hH0 hHmax
  have ht1 : t ≤ 1 := (div_le_one hHmax_pos).mpr hH1
  have hHt : H = t * Hmax := (div_mul_cancel₀ H (ne_of_gt hHmax_pos)).symm
  have hcoord : ∀ s : ℝ,
      (1 - t) * ((max 0 (0 - s)) ^ 2 - 0 ^ 2) + t * ((max 0 (Hmax - s)) ^ 2 - Hmax ^ 2) ≤
      (max 0 (H - s)) ^ 2 - H ^ 2 := by
    intro s; rw [hHt]
    by_cases hs : s ≤ 0
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by nlinarith)]
      ring_nf; linarith
    · push Not at hs
      rw [max_eq_left (by linarith)]
      by_cases h1 : Hmax ≤ s
      · rw [max_eq_left (by linarith), max_eq_left (by nlinarith)]
        nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg Hmax)]
      · push Not at h1
        rw [max_eq_right (by linarith)]
        by_cases h2 : t * Hmax ≤ s
        · rw [max_eq_left (by linarith)]
          nlinarith [mul_nonneg (le_of_lt hs) (sub_nonneg.mpr (le_of_lt h1)),
            mul_nonpos_of_nonneg_of_nonpos ht0
              (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs) (sub_nonpos.mpr (le_of_lt h1))),
            mul_le_mul_of_nonneg_right h2 (le_of_lt hs)]
        · push Not at h2
          rw [max_eq_right (by linarith)]
          nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg s)]
  have hB_rw : ∀ x : ℝ, B_q 3 A w x =
      2 * weightedTrace3 A w + ∑ i : Fin n, w i * ((max 0 (x - scoreVec 3 A w i)) ^ 2 - x ^ 2) := by
    intro x; unfold B_q
    rw [show (Nat.factorial (3 - 1) : ℝ) = 2 by norm_num [Nat.factorial], weightedTraceQ_three,
      show 3 - 1 = 2 by decide, Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hB0 : 0 ≤ B_q 3 A w 0 := by
    rw [hB_rw]; simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact add_nonneg (by linarith) (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hconc : (1 - t) * B_q 3 A w 0 + t * B_q 3 A w Hmax ≤ B_q 3 A w H := by
    rw [hB_rw 0, hB_rw Hmax, hB_rw H]
    have hsum_le :
        (1 - t) * ∑ i : Fin n, w i * ((max 0 (0 - scoreVec 3 A w i)) ^ 2 - 0 ^ 2) +
        t * ∑ i : Fin n, w i * ((max 0 (Hmax - scoreVec 3 A w i)) ^ 2 - Hmax ^ 2) ≤
        ∑ i : Fin n, w i * ((max 0 (H - scoreVec 3 A w i)) ^ 2 - H ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      linarith [mul_le_mul_of_nonneg_left (hcoord (scoreVec 3 A w i)) (hw i)]
    linarith [hsum_le]
  exact le_trans (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hB0) (mul_nonneg ht0 hend)) hconc

/-- Heterogeneous lexicographic substitution `D[D_i]` on sigma type `Σ i, Fin (m i)`. -/
def sigmaSubstAdj {n : ℕ} {m : Fin n → ℕ} (D : OrientedDigraph n)
    (Ds : ∀ i, OrientedDigraph (m i)) (u v : Σ i : Fin n, Fin (m i)) : ℝ :=
  if h : u.1 = v.1 then (Ds u.1).Areal u.2 (h ▸ v.2) else D.Areal u.1 v.1

private lemma walk_dichotomy {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (hshort : D.NoShortCycle (q - 1)) (f : Fin q → Fin n)
    (hf : ∀ t : Fin q, f t ≠ f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩ →
      D.adj (f t) (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) = true) :
    (∀ t : Fin q, f t = f ⟨0, by omega⟩) ∨
    (∀ t : Fin q, D.adj (f t) (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) = true) := by
  have hcompress : ∀ (l : ℕ) (hl1 : 1 ≤ l) (g : Fin l → Fin n), l ≤ q - 1 →
      (∀ t : Fin l, g t ≠ g ⟨(t.val + 1) % l, Nat.mod_lt _ (by omega)⟩ →
        D.adj (g t) (g ⟨(t.val + 1) % l, Nat.mod_lt _ (by omega)⟩) = true) →
      ∀ t : Fin l, g t = g ⟨0, by omega⟩ := by
    intro l
    induction l with
    | zero => intro hl1; omega
    | succ l ih =>
      intro _ g hlq hg
      by_cases hall : ∀ t : Fin (l + 1),
          g t ≠ g ⟨(t.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩
      · exact absurd (fun t => hg t (hall t)) (hshort (l + 1) (by omega) hlq g)
      · push Not at hall; obtain ⟨t0, ht0⟩ := hall
        cases l with
        | zero => intro t; congr 1; exact Fin.ext (by omega)
        | succ l =>
          let idx : Fin (l + 1) → Fin (l + 2) := fun t =>
            ⟨(t0.val + 1 + t.val) % (l + 2), Nat.mod_lt _ (by omega)⟩
          let g' : Fin (l + 1) → Fin n := fun t => g (idx t)
          have hg' : ∀ t : Fin (l + 1),
              g' t ≠ g' ⟨(t.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩ →
              D.adj (g' t) (g' ⟨(t.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩) = true := by
            intro t hne
            by_cases hlast : t.val = l
            · have hnext : idx ⟨(t.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩ =
                  ⟨(t0.val + 1) % (l + 2), Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext <| by dsimp [idx]; rw [hlast, Nat.mod_self, Nat.add_zero]
              have hsucc : (⟨((idx t).val + 1) % (l + 2), Nat.mod_lt _ (by omega)⟩ : Fin (l + 2)) = t0 :=
                Fin.ext <| by
                  dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show t0.val + 1 + t.val + 1 = t0.val + (l + 2) by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt t0.isLt]
              have hstep := hg (idx t); rw [hsucc, ht0] at hstep
              dsimp [g'] at hne ⊢; rw [hnext] at hne ⊢; exact hstep hne
            · have hsucc : (⟨((idx t).val + 1) % (l + 2), Nat.mod_lt _ (by omega)⟩ : Fin (l + 2)) =
                  idx ⟨(t.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext <| by
                  dsimp [idx]
                  rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < l + 1),
                    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              have hstep := hg (idx t); rw [hsucc] at hstep; exact hstep hne
          have hconst := ih (by omega) g' (by omega) hg'
          have hconst_all : ∀ s : Fin (l + 2), g s = g (idx ⟨0, by omega⟩) := by
            intro s
            by_cases hs : s = t0
            · subst hs; exact ht0
            · set p0 : ℕ := (t0.val + 1) % (l + 2)
              set d : ℕ := (s.val + (l + 2) - p0) % (l + 2)
              have hp0_lt : p0 < l + 2 := Nat.mod_lt _ (by omega)
              have hd_lt : d < l + 1 := by
                have hne : s.val ≠ t0.val := fun h => hs (Fin.ext h)
                have hdl : d < l + 2 := Nat.mod_lt _ (by omega)
                by_contra hge
                have hdeq : d = l + 1 := by omega
                have hsum : (p0 + d) % (l + 2) = s.val := by
                  calc (p0 + d) % (l + 2)
                      = (p0 % (l + 2) + d % (l + 2)) % (l + 2) := Nat.add_mod _ _ _
                    _ = (p0 + (s.val + (l + 2) - p0)) % (l + 2) := by
                          rw [Nat.mod_eq_of_lt hp0_lt]
                          dsimp only [p0, d]
                          simp only [Nat.add_mod_mod, Nat.mod_add_mod]
                    _ = (s.val + (l + 2)) % (l + 2) := by
                          rw [show p0 + (s.val + (l + 2) - p0) = s.val + (l + 2) by omega]
                    _ = s.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
                rw [hdeq] at hsum; dsimp only [p0] at hsum
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show t0.val + 1 + (l + 1) = t0.val + (l + 2) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt t0.isLt] at hsum
                exact hne hsum.symm
              have hsum : (t0.val + 1 + d) % (l + 2) = s.val := by
                calc (t0.val + 1 + d) % (l + 2)
                    = ((t0.val + 1) % (l + 2) + d % (l + 2)) % (l + 2) := Nat.add_mod _ _ _
                  _ = (p0 + (s.val + (l + 2) - p0)) % (l + 2) := by
                        dsimp only [p0, d]
                        simp only [Nat.add_mod_mod, Nat.mod_add_mod]
                  _ = (s.val + (l + 2)) % (l + 2) := by
                        rw [show p0 + (s.val + (l + 2) - p0) = s.val + (l + 2) by omega]
                  _ = s.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
              have hidx_eq : idx ⟨d, hd_lt⟩ = s := Fin.ext hsum
              rw [← hidx_eq]; exact hconst ⟨d, hd_lt⟩
          intro s; rw [hconst_all s, hconst_all ⟨0, by omega⟩]
  by_cases hall : ∀ t : Fin q, f t ≠ f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩
  · right; exact fun t => hf t (hall t)
  · left; push Not at hall; obtain ⟨t0, ht0⟩ := hall
    let idx : Fin (q - 1) → Fin q := fun t =>
      ⟨(t0.val + 1 + t.val) % q, Nat.mod_lt _ (by omega)⟩
    let g' : Fin (q - 1) → Fin n := fun t => f (idx t)
    have hg' : ∀ t : Fin (q - 1),
        g' t ≠ g' ⟨(t.val + 1) % (q - 1), Nat.mod_lt _ (by omega)⟩ →
        D.adj (g' t) (g' ⟨(t.val + 1) % (q - 1), Nat.mod_lt _ (by omega)⟩) = true := by
      intro t hne
      by_cases hlast : t.val + 1 = q - 1
      · have hnext : idx ⟨(t.val + 1) % (q - 1), Nat.mod_lt _ (by omega)⟩ =
            ⟨(t0.val + 1) % q, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext <| by dsimp [idx]; rw [hlast, Nat.mod_self, Nat.add_zero]
        have hsucc : (⟨((idx t).val + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = t0 :=
          Fin.ext <| by
            dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show t0.val + 1 + t.val + 1 = t0.val + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt t0.isLt]
        have hstep := hf (idx t); rw [hsucc, ht0] at hstep
        dsimp [g'] at hne ⊢; rw [hnext] at hne ⊢; exact hstep hne
      · have hsucc : (⟨((idx t).val + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) =
            idx ⟨(t.val + 1) % (q - 1), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext <| by
            dsimp [idx]
            rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < q - 1),
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hstep := hf (idx t); rw [hsucc] at hstep; exact hstep hne
    have hconst := hcompress (q - 1) (by omega) g' le_rfl hg'
    have hconst_all : ∀ s : Fin q, f s = f (idx ⟨0, by omega⟩) := by
      intro s
      by_cases hs : s = t0
      · subst hs; exact ht0
      · set p0 : ℕ := (t0.val + 1) % q
        set d : ℕ := (s.val + q - p0) % q
        have hp0_lt : p0 < q := Nat.mod_lt _ (by omega)
        have hd_lt : d < q - 1 := by
          have hne : s.val ≠ t0.val := fun h => hs (Fin.ext h)
          have hdl : d < q := Nat.mod_lt _ (by omega)
          by_contra hge
          have hdeq : d = q - 1 := by omega
          have hsum : (p0 + d) % q = s.val := by
            calc (p0 + d) % q
                = (p0 % q + d % q) % q := Nat.add_mod _ _ _
              _ = (p0 + (s.val + q - p0)) % q := by
                    rw [Nat.mod_eq_of_lt hp0_lt]
                    dsimp only [p0, d]
                    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
              _ = (s.val + q) % q := by rw [show p0 + (s.val + q - p0) = s.val + q by omega]
              _ = s.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
          rw [hdeq] at hsum; dsimp only [p0] at hsum
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show t0.val + 1 + (q - 1) = t0.val + q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt t0.isLt] at hsum
          exact hne hsum.symm
        have hidx_eq : idx ⟨d, hd_lt⟩ = s := Fin.ext <| by
          calc (t0.val + 1 + d) % q
              = ((t0.val + 1) % q + d % q) % q := Nat.add_mod _ _ _
            _ = (p0 + (s.val + q - p0)) % q := by
                  dsimp only [p0, d]
                  simp only [Nat.add_mod_mod, Nat.mod_add_mod]
            _ = (s.val + q) % q := by rw [show p0 + (s.val + q - p0) = s.val + q by omega]
            _ = s.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
        rw [← hidx_eq]; exact hconst ⟨d, hd_lt⟩
    intro s; rw [hconst_all s, hconst_all ⟨0, by omega⟩]

private lemma trace_eq_walk_sum {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → ℝ) (wt : α → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    weightedTraceQ A wt k =
    ∑ f : Fin k → α, ∏ t : Fin k, A (f t) (f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩) *
      wt (f ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  let M : Matrix α α ℝ := Matrix.of A * Matrix.diagonal wt
  have hM : ∀ a b, M a b = A a b * wt b := fun a b => by
    simp [M, Matrix.mul_apply, Matrix.diagonal_apply]
  have hpow : ∀ (l : ℕ), 1 ≤ l → ∀ (a b : α),
      (M ^ l) a b = ∑ g : Fin (l - 1) → α,
        ∏ t : Fin l, M (if h0 : t.val = 0 then a else g ⟨t.val - 1, by omega⟩)
                       (if h1 : t.val + 1 = l then b else g ⟨t.val, by omega⟩) := by
    intro l
    induction l with
    | zero => intro hl; omega
    | succ l ih =>
      intro _ a b
      cases l with
      | zero =>
        simp only [Nat.reduceAdd, pow_one]
        rw [Fintype.sum_eq_single (fun t : Fin 0 => Fin.elim0 t) fun g hg =>
          absurd (funext fun t => Fin.elim0 t) hg]
        simp
      | succ l =>
        rw [pow_succ, Matrix.mul_apply]
        simp_rw [ih (by omega) a, Finset.sum_mul]
        let e : (α × (Fin l → α)) ≃ (Fin (l + 1) → α) :=
          { toFun := fun ⟨c, g⟩ t => if ht : t.val < l then g ⟨t.val, ht⟩ else c
            invFun := fun f => (f ⟨l, by omega⟩, fun t => f ⟨t.val, by omega⟩)
            left_inv := fun ⟨c, g⟩ => Prod.ext (by simp) (by funext t; simp [t.isLt])
            right_inv := fun f => by
              funext t; by_cases ht : t.val < l
              · simp [ht]
              · have heq : t = ⟨l, Nat.lt_succ_self l⟩ :=
                  Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp ht) t.isLt)
                simp [heq] }
        let F : α × (Fin l → α) → ℝ := fun p =>
          (∏ t : Fin (l + 1), M (if h0 : t.val = 0 then a else p.2 ⟨t.val - 1, by omega⟩)
            (if h1 : t.val + 1 = l + 1 then p.1 else p.2 ⟨t.val, by omega⟩)) * M p.1 b
        let G : (Fin (l + 1) → α) → ℝ := fun g =>
          ∏ t : Fin (l + 2), M (if h0 : t.val = 0 then a else g ⟨t.val - 1, by omega⟩)
            (if h1 : t.val + 1 = l + 2 then b else g ⟨t.val, by omega⟩)
        have hstep : (∑ c : α, ∑ g : Fin l → α, F (c, g)) = ∑ p : α × (Fin l → α), F p :=
          (Fintype.sum_prod_type F).symm
        change (∑ c : α, ∑ g : Fin l → α, F (c, g)) = ∑ g : Fin (l + 1) → α, G g
        rw [hstep, ← Equiv.sum_comp e G]
        refine Finset.sum_congr rfl fun ⟨c, g⟩ _ => ?_
        dsimp only [F, G]
        conv_rhs => rw [Fin.prod_univ_castSucc]
        refine congrArg₂ (fun x y : ℝ => x * y) (Finset.prod_congr rfl fun t _ => ?_) ?_
        · dsimp [e]; simp only [show t.val + 1 ≠ l + 2 by omega]
          by_cases hlt : t.val < l
          · have h1 : t.val + 1 ≠ l + 1 := by omega
            simp only [h1, hlt, ↓reduceDIte, ↓reduceIte]
            by_cases h0 : t.val = 0
            · simp only [h0, ↓reduceDIte, ↓reduceIte]
            · simp only [h0, show t.val - 1 < l by omega, ↓reduceDIte, ↓reduceIte]
          · have h1 : t.val + 1 = l + 1 := by omega
            simp only [h1, hlt, ↓reduceDIte, ↓reduceIte]
            by_cases h0 : t.val = 0
            · simp only [h0, ↓reduceDIte, ↓reduceIte]
            · simp only [h0, show t.val - 1 < l by omega, ↓reduceDIte, ↓reduceIte]
        · dsimp [e]; simp
  unfold weightedTraceQ Matrix.trace
  change ∑ a : α, (M ^ k) a a = _
  simp_rw [hpow k hk]
  let e : (α × (Fin (k - 1) → α)) ≃ (Fin k → α) :=
    { toFun := fun ⟨a, g⟩ t => if h0 : t.val = 0 then a else g ⟨t.val - 1, by omega⟩
      invFun := fun f => (f ⟨0, by omega⟩, fun t => f ⟨t.val + 1, by omega⟩)
      left_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (by funext t; simp)
      right_inv := fun f => by
        funext t; by_cases h0 : t.val = 0
        · have heq : t = ⟨0, by omega⟩ := Fin.ext h0; simp [heq]
        · simp only [h0, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega }
  have hps := Fintype.sum_prod_type (fun p : α × (Fin (k - 1) → α) =>
    ∏ t : Fin k, M (if h0 : t.val = 0 then p.1 else p.2 ⟨t.val - 1, by omega⟩)
      (if h1 : t.val + 1 = k then p.1 else p.2 ⟨t.val, by omega⟩))
  rw [← hps, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨a, g⟩ _ => Finset.prod_congr rfl fun t _ => ?_
  rw [hM]; dsimp [e]
  by_cases h1 : t.val + 1 = k
  · simp [h1, Nat.mod_self]
  · have hlt : t.val + 1 < k := Nat.lt_of_le_of_ne t.isLt h1
    simp [h1, Nat.mod_eq_of_lt hlt]

private lemma sigmaSubst_scoreVec {n q : ℕ} {m : Fin n → ℕ}
    (D : OrientedDigraph n) (Ds : ∀ i, OrientedDigraph (m i))
    (w : (Σ i : Fin n, Fin (m i)) → ℝ) (i : Fin n) (j : Fin (m i)) :
    scoreVec q (sigmaSubstAdj D Ds) w ⟨i, j⟩ =
      scoreVec q D.Areal (fun a => ∑ l : Fin (m a), w ⟨a, l⟩) i +
      scoreVec q (Ds i).Areal (fun l => w ⟨i, l⟩) j := by
  unfold scoreVec
  have hsum_w : (∑ v : Σ a : Fin n, Fin (m a), w v) =
      ∑ a : Fin n, ∑ l : Fin (m a), w ⟨a, l⟩ := Fintype.sum_sigma _
  have hsum_Aw : (∑ v : Σ a : Fin n, Fin (m a), sigmaSubstAdj D Ds ⟨i, j⟩ v * w v) =
      (∑ a : Fin n, D.Areal i a * ∑ l : Fin (m a), w ⟨a, l⟩) +
      (∑ l : Fin (m i), (Ds i).Areal j l * w ⟨i, l⟩) := by
    rw [Fintype.sum_sigma]
    have hterm : ∀ a : Fin n,
        (∑ l : Fin (m a), sigmaSubstAdj D Ds ⟨i, j⟩ ⟨a, l⟩ * w ⟨a, l⟩) =
        if i = a then ∑ l : Fin (m i), (Ds i).Areal j l * w ⟨i, l⟩
        else D.Areal i a * ∑ l : Fin (m a), w ⟨a, l⟩ := fun a => by
      by_cases hia : i = a
      · subst hia; simp [sigmaSubstAdj]
      · simp only [sigmaSubstAdj, hia, ↓reduceDIte, ↓reduceIte, Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_ite]
    simp only [Finset.filter_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
    have hother : (∑ a ∈ Finset.univ.filter (fun a => ¬ i = a),
        D.Areal i a * ∑ l : Fin (m a), w ⟨a, l⟩) =
        ∑ a : Fin n, D.Areal i a * ∑ l : Fin (m a), w ⟨a, l⟩ := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro a _ ha; simp at ha; subst ha; simp [OrientedDigraph.Areal, D.loopless]
    rw [hother, add_comm]
  rw [hsum_w, hsum_Aw]; ring

/-- **Theorem 9 (`T52 §3.1 (15) & (17)`): Exact heterogeneous substitution identity.** -/
theorem weighted_cubic_substitution_identity {n q : ℕ} (hq : 3 ≤ q) {m : Fin n → ℕ}
    (D : OrientedDigraph n) (hshort : D.NoShortCycle (q - 1))
    (Ds : ∀ i, OrientedDigraph (m i)) (w : (Σ i : Fin n, Fin (m i)) → ℝ) (H : ℝ) :
    let x : Fin n → ℝ := fun i => ∑ j : Fin (m i), w ⟨i, j⟩
    let s : Fin n → ℝ := scoreVec q D.Areal x
    let u : ∀ i, Fin (m i) → ℝ := fun i => scoreVec q (Ds i).Areal (fun j => w ⟨i, j⟩)
    let Hi : Fin n → ℝ := fun i => H - s i
    let r : ℕ := q - 1
    let R : Fin n → ℝ := fun i =>
      (Nat.factorial r : ℝ) * weightedTraceQ (Ds i).Areal (fun j => w ⟨i, j⟩) q +
      (∑ j : Fin (m i), w ⟨i, j⟩ * (max 0 (Hi i - u i j)) ^ r) -
      x i * (max 0 (Hi i)) ^ r
    weightedTraceQ (sigmaSubstAdj D Ds) w q =
      weightedTraceQ D.Areal x q + ∑ i : Fin n, weightedTraceQ (Ds i).Areal (fun j => w ⟨i, j⟩) q ∧
    B_q q (sigmaSubstAdj D Ds) w H = B_q q D.Areal x H + ∑ i : Fin n, R i := by
  intro x s u Hi r R
  have hT_comp : weightedTraceQ (sigmaSubstAdj D Ds) w q =
      weightedTraceQ D.Areal x q +
      ∑ i : Fin n, weightedTraceQ (Ds i).Areal (fun j => w ⟨i, j⟩) q := by
    rw [trace_eq_walk_sum (sigmaSubstAdj D Ds) w q (by omega),
      trace_eq_walk_sum D.Areal x q (by omega)]
    simp_rw [trace_eq_walk_sum _ _ q (by omega)]
    let term : (Fin q → Σ i : Fin n, Fin (m i)) → ℝ := fun f =>
      ∏ t : Fin q, sigmaSubstAdj D Ds (f t) (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) *
        w (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩)
    let Same := Finset.univ.filter fun f : Fin q → Σ i : Fin n, Fin (m i) =>
      ∀ t : Fin q, (f t).1 = (f ⟨0, by omega⟩).1
    let Diff := Finset.univ.filter fun f : Fin q → Σ i : Fin n, Fin (m i) =>
      ∀ t : Fin q, D.adj (f t).1 (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩).1 = true
    have hdisj : Disjoint Same Diff := Finset.disjoint_left.mpr fun f h1 h2 => by
      simp only [Same, Diff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have h0 := h2 ⟨0, by omega⟩
      rw [h1 ⟨(0 + 1) % q, Nat.mod_lt _ (by omega)⟩, D.loopless] at h0; cases h0
    have hzero : ∀ f : Fin q → Σ i : Fin n, Fin (m i), f ∉ Same ∪ Diff → term f = 0 := by
      intro f hf
      simp only [Finset.mem_union, Same, Diff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hf
      have hbad : ∃ t : Fin q, (f t).1 ≠ (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩).1 ∧
          D.adj (f t).1 (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩).1 = false := by
        by_contra hok; push Not at hok
        have h' : ∀ t : Fin q, (f t).1 ≠ (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩).1 →
            D.adj (f t).1 (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩).1 = true := fun t hne => by
          cases hd : D.adj (f t).1 _
          · exact absurd hd (hok t hne)
          · rfl
        rcases walk_dichotomy hq D hshort (fun t => (f t).1) h' with h1 | h2
        · exact hf.1 h1
        · exact hf.2 h2
      obtain ⟨t, hne, hfalse⟩ := hbad
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by
        simp [sigmaSubstAdj, hne, OrientedDigraph.Areal, hfalse])
    have hsplit : ∑ f : Fin q → Σ i : Fin n, Fin (m i), term f =
        (∑ f ∈ Diff, term f) + (∑ f ∈ Same, term f) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Same ∪ Diff)) (fun f _ hf => hzero f hf),
        Finset.sum_union hdisj, add_comm]
    rw [hsplit]; congr 1
    · let Gset := Finset.univ.filter fun g : Fin q → Fin n =>
        ∀ t : Fin q, D.adj (g t) (g ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) = true
      have hG_zero : ∀ g : Fin q → Fin n, g ∉ Gset →
          (∏ t : Fin q, D.Areal (g t) (g ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) *
            x (g ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩)) = 0 := by
        intro g hg
        simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hg
        obtain ⟨t, ht⟩ := hg
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        have hfalse : D.adj (g t) (g ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) = false := by
          cases hd : D.adj (g t) _
          · rfl
          · exact absurd hd ht
        simp [OrientedDigraph.Areal, hfalse]
      rw [← Finset.sum_subset (Finset.subset_univ Gset) (fun g _ hg => hG_zero g hg)]
      have hDiff_fiber : (∑ f ∈ Diff, term f) =
          ∑ g ∈ Gset, ∑ h : ∀ t : Fin q, Fin (m (g t)),
            ∏ t : Fin q, D.Areal (g t) (g ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) *
              w ⟨g ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩,
                 h ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩⟩ := by
        have hsig := Finset.sum_sigma Gset (fun g => (Finset.univ : Finset (∀ t : Fin q, Fin (m (g t)))))
          (fun p => ∏ t : Fin q, D.Areal (p.1 t) (p.1 ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) *
            w ⟨p.1 ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩,
               p.2 ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩⟩)
        rw [← hsig]
        refine Finset.sum_bij (fun f _ => ⟨fun t => (f t).1, fun t => (f t).2⟩)
          (fun f hf => by
            simp only [Diff, Gset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
              true_and, and_true] at hf ⊢; exact hf)
          (fun f1 _ f2 _ heq => by
            funext t
            have h1 : (fun t => (f1 t).1) = (fun t => (f2 t).1) := congrArg Sigma.fst heq
            have h1t : (f1 t).1 = (f2 t).1 := congrFun h1 t
            have h2t : HEq (f1 t).2 (f2 t).2 :=
              congr_arg_heq (fun p : Σ g : Fin q → Fin n, ∀ s, Fin (m (g s)) => p.2 t) heq
            exact Sigma.ext h1t h2t)
          (fun ⟨g, h⟩ hgh => ⟨fun t => ⟨g t, h t⟩, by
            simp only [Diff, Gset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
              true_and, and_true] at hgh ⊢; exact hgh, rfl⟩)
          (fun f hf => by
            simp only [Diff, Finset.mem_filter, Finset.mem_univ, true_and] at hf
            refine Finset.prod_congr rfl fun t _ => ?_
            have hne : (f t).1 ≠ (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩).1 := fun heq => by
              have ht := hf t; rw [heq, D.loopless] at ht; cases ht
            simp [sigmaSubstAdj, hne])
      let σ : Fin q ≃ Fin q :=
        { toFun := fun t => ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩
          invFun := fun t => ⟨(t.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
          left_inv := fun t => Fin.ext <| by
            dsimp; by_cases hlt : t.val + 1 < q
            · rw [Nat.mod_eq_of_lt hlt, show t.val + 1 + q - 1 = t.val + q by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
            · rw [show t.val + 1 = q by omega, Nat.mod_self, show 0 + q - 1 = t.val by omega,
                Nat.mod_eq_of_lt t.isLt]
          right_inv := fun t => Fin.ext <| by
            dsimp; by_cases h0 : t.val = 0
            · rw [h0, show 0 + q - 1 = q - 1 by omega, Nat.mod_eq_of_lt (by omega : q - 1 < q),
                show q - 1 + 1 = q by omega, Nat.mod_self]
            · rw [show t.val + q - 1 = (t.val - 1) + q by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : t.val - 1 < q),
                show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt] }
      rw [hDiff_fiber]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hfactor : ∀ h : ∀ t : Fin q, Fin (m (g t)),
          (∏ t : Fin q, D.Areal (g t) (g (σ t)) * w ⟨g (σ t), h (σ t)⟩) =
          (∏ t : Fin q, D.Areal (g t) (g (σ t))) * (∏ t : Fin q, w ⟨g t, h t⟩) := fun h => by
        rw [Finset.prod_mul_distrib]; congr 1; exact Equiv.prod_comp σ (fun t => w ⟨g t, h t⟩)
      change (∑ h : ∀ t : Fin q, Fin (m (g t)), ∏ t : Fin q, D.Areal (g t) (g (σ t)) * w ⟨g (σ t), h (σ t)⟩) =
        ∏ t : Fin q, D.Areal (g t) (g (σ t)) * x (g (σ t))
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [(Fintype.prod_sum (fun t j => w ⟨g t, j⟩)).symm, Finset.prod_mul_distrib]
      congr 1; exact (Equiv.prod_comp σ (fun t => x (g t))).symm
    · have hsig := Fintype.sum_sigma (fun p : Σ i : Fin n, Fin q → Fin (m i) =>
        ∏ t : Fin q, (Ds p.1).Areal (p.2 t) (p.2 ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) *
          w ⟨p.1, p.2 ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩⟩)
      rw [← hsig]
      refine Finset.sum_bij
        (fun (f : Fin q → Σ i : Fin n, Fin (m i)) (hf : f ∈ Same) =>
          ⟨(f ⟨0, by omega⟩).1, fun t =>
            (show (f t).1 = (f ⟨0, by omega⟩).1 by
              simp only [Same, Finset.mem_filter, Finset.mem_univ, true_and] at hf; exact hf t) ▸
              (f t).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun f1 hf1 f2 hf2 heq => by
          simp only [Same, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
          have h1 : (f1 ⟨0, by omega⟩).1 = (f2 ⟨0, by omega⟩).1 :=
            congrArg (fun p : Σ i : Fin n, Fin q → Fin (m i) => p.1) heq
          funext t
          apply Sigma.ext ((hf1 t).trans (h1.trans (hf2 t).symm))
          have hrec_heq : ∀ {a b : Fin n} (h : a = b) (v : Fin (m a)), HEq (h ▸ v) v := by
            rintro a _ rfl v; rfl
          have h2t : HEq ((hf1 t) ▸ (f1 t).2) ((hf2 t) ▸ (f2 t).2) :=
            congr_arg_heq (fun p : Σ i : Fin n, Fin q → Fin (m i) => p.2 t) heq
          exact (hrec_heq (hf1 t) (f1 t).2).symm.trans (h2t.trans (hrec_heq (hf2 t) (f2 t).2)))
        (fun ⟨i, g⟩ _ => ⟨fun t => ⟨i, g t⟩, by simp [Same], rfl⟩)
        (fun f hf => by
          simp only [Same, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          refine Finset.prod_congr rfl fun t _ => ?_
          set i := (f ⟨0, by omega⟩).1
          have h1 : (f t).1 = i := hf t
          have h2 : (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩).1 = i := hf _
          dsimp only [sigmaSubstAdj]; rw [dite_eq_left (h1.trans h2.symm)]
          have haux : ∀ (x y : Σ a : Fin n, Fin (m a)) (hx : x.1 = i) (hy : y.1 = i),
              (Ds x.1).Areal x.2 (hy.trans hx.symm ▸ y.2) * w y =
              (Ds i).Areal (hx ▸ x.2) (hy ▸ y.2) * w ⟨i, hy ▸ y.2⟩ := by
            intro ⟨a, b⟩ ⟨c, d⟩ hx hy
            dsimp only at hx hy; subst hx; subst hy; rfl
          exact haux (f t) (f ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩) h1 h2)
  refine ⟨hT_comp, ?_⟩
  unfold B_q
  rw [hT_comp]
  have hsum_w : (∑ v : Σ a : Fin n, Fin (m a), w v) = ∑ a : Fin n, x a := Fintype.sum_sigma _
  have hsum_pow : (∑ v : Σ a : Fin n, Fin (m a),
      w v * (max 0 (H - scoreVec q (sigmaSubstAdj D Ds) w v)) ^ r) =
      ∑ i : Fin n, ∑ j : Fin (m i), w ⟨i, j⟩ * (max 0 (Hi i - u i j)) ^ r := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [sigmaSubst_scoreVec D Ds w i j]; dsimp [Hi, s, u, x]; ring_nf
  rw [hsum_w, hsum_pow]
  dsimp [R, Hi, r]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- **Theorem 10 (`T52 §3.1 (16)`): Cap descent at `q = 3` (orientation only).** -/
theorem cap_descent_q3 {m : ℕ} (D : OrientedDigraph m) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
    let W := ∑ j : Fin m, w j
    let u := scoreVec 3 D.Areal w
    ∑ j : Fin m, w j * (u j + w j / 2) ≤ W ^ 2 / 2 := by
  intro W u
  have hpair : 2 * (∑ i : Fin m, ∑ j : Fin m, w i * D.Areal i j * w j) ≤
      W ^ 2 - ∑ i : Fin m, w i ^ 2 := by
    have hsum : ∑ i : Fin m, ∑ j : Fin m, w i * (D.Areal i j + D.Areal j i) * w j =
        2 * ∑ i : Fin m, ∑ j : Fin m, w i * D.Areal i j * w j := by
      have h1 : ∑ i : Fin m, ∑ j : Fin m, w i * D.Areal j i * w j =
          ∑ i : Fin m, ∑ j : Fin m, w i * D.Areal i j * w j :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      calc ∑ i : Fin m, ∑ j : Fin m, w i * (D.Areal i j + D.Areal j i) * w j
          = (∑ i : Fin m, ∑ j : Fin m, w i * D.Areal i j * w j) +
            (∑ i : Fin m, ∑ j : Fin m, w i * D.Areal j i * w j) := by
              simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
        _ = 2 * ∑ i : Fin m, ∑ j : Fin m, w i * D.Areal i j * w j := by rw [h1]; ring
    have hle : ∑ i : Fin m, ∑ j : Fin m, w i * (D.Areal i j + D.Areal j i) * w j ≤
        ∑ i : Fin m, ∑ j : Fin m, w i * (1 - if i = j then 1 else 0) * w j := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hab : D.Areal i j + D.Areal j i ≤ 1 - if i = j then (1 : ℝ) else 0 := by
        unfold OrientedDigraph.Areal
        by_cases hij : i = j
        · subst hij; simp [D.loopless i]
        · cases h1 : D.adj i j
          · cases h2 : D.adj j i <;> simp [hij]
          · simp [hij, D.oriented i j h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (hw i)) (hw j)
    have hRHS : ∑ i : Fin m, ∑ j : Fin m, w i * (1 - if i = j then (1 : ℝ) else 0) * w j =
        W ^ 2 - ∑ i : Fin m, w i ^ 2 := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_one]
      congr 1
      · dsimp [W]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      · refine Finset.sum_congr rfl fun i _ => ?_
        have : ∀ j : Fin m, w i * (if i = j then (1 : ℝ) else 0) * w j =
            if i = j then w i ^ 2 else 0 := fun j => by by_cases hij : i = j <;> simp [hij, sq]
        simp_rw [this]; simp
    linarith [hsum, hle, hRHS]
  have hLHS : ∑ j : Fin m, w j * (u j + w j / 2) =
      (3 / 2) * (∑ j : Fin m, w j ^ 2) +
      3 * (∑ i : Fin m, ∑ j : Fin m, w i * D.Areal i j * w j) - W ^ 2 := by
    have h1 : ∀ j : Fin m, w j * (u j + w j / 2) =
        (3 / 2) * w j ^ 2 + 3 * (∑ l : Fin m, w j * D.Areal j l * w l) - w j * W := by
      intro j; dsimp [u, scoreVec, W]
      have hs : ∑ l : Fin m, w j * (D.Areal j l * w l) = ∑ l : Fin m, w j * D.Areal j l * w l :=
        Finset.sum_congr rfl fun l _ => by ring
      rw [← hs, ← Finset.mul_sum]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    change (3 / 2) * (∑ i : Fin m, w i ^ 2) + 3 * (∑ i : Fin m, ∑ l : Fin m, w i * D.Areal i l * w l) - W * W = _
    ring
  linarith [hLHS, hpair]

/-- Predicate: `D` satisfies `B_3(A, w, H) ≥ 0` on all nonnegative weights and admissible `H`. -/
def SatisfiesWeightedCubic3 {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ (w : Fin n → ℝ) (H : ℝ), (∀ i, 0 ≤ w i) → 0 ≤ H →
    (∀ i, H ≤ scoreVec 3 D.Areal w i + w i / 2) → 0 ≤ B_q 3 D.Areal w H

/-- **Theorem 11 (`T52 §3.1`): `B_3 ≥ 0` is closed under arbitrary heterogeneous substitution.** -/
theorem weighted_cubic_closed_under_substitution_q3 {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i, 0 < m i)
    (D : OrientedDigraph n) (hD : SatisfiesWeightedCubic3 D)
    (Ds : ∀ i, OrientedDigraph (m i)) (hDs : ∀ i, SatisfiesWeightedCubic3 (Ds i))
    (w : (Σ i : Fin n, Fin (m i)) → ℝ) (H : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hH0 : 0 ≤ H)
    (hcap : ∀ v, H ≤ scoreVec 3 (sigmaSubstAdj D Ds) w v + w v / 2) :
    0 ≤ B_q 3 (sigmaSubstAdj D Ds) w H := by
  have hshort : D.NoShortCycle 2 := by
    intro l hl1 hl2 f hf
    have hl : l = 1 ∨ l = 2 := by omega
    rcases hl with rfl | rfl
    · have h0 := hf ⟨0, by omega⟩; simp [D.loopless] at h0
    · have h0 := hf ⟨0, by omega⟩; have h1 := hf ⟨1, by omega⟩
      simp at h0 h1; rw [D.oriented _ _ h0] at h1; cases h1
  obtain ⟨_, hsubst⟩ := weighted_cubic_substitution_identity (q := 3) (by omega) D hshort Ds w H
  rw [hsubst]
  set x : Fin n → ℝ := fun i => ∑ j : Fin (m i), w ⟨i, j⟩
  set s : Fin n → ℝ := scoreVec 3 D.Areal x
  set u : ∀ i, Fin (m i) → ℝ := fun i => scoreVec 3 (Ds i).Areal (fun j => w ⟨i, j⟩)
  have hx_nn : ∀ i, 0 ≤ x i := fun i => Finset.sum_nonneg fun j _ => hw ⟨i, j⟩
  have houter_cap : ∀ i : Fin n, H ≤ s i + x i / 2 := by
    intro i
    by_cases hx0 : x i = 0
    · have h0 : ∀ j : Fin (m i), w ⟨i, j⟩ = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw ⟨i, k⟩)).mp hx0 j (Finset.mem_univ j)
      let j0 : Fin (m i) := ⟨0, hm i⟩
      have hc := hcap ⟨i, j0⟩; rw [sigmaSubst_scoreVec D Ds w i j0] at hc
      have hu0 : u i j0 = 0 := by dsimp [u, scoreVec]; simp [h0]
      change H ≤ s i + u i j0 + w ⟨i, j0⟩ / 2 at hc
      rw [hu0, h0 j0] at hc; rw [hx0]; linarith
    · have hx_pos : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hx0)
      have hdesc := cap_descent_q3 (Ds i) (fun j => w ⟨i, j⟩) (fun j => hw ⟨i, j⟩)
      have hge : (H - s i) * x i ≤ ∑ j : Fin (m i), w ⟨i, j⟩ * (u i j + w ⟨i, j⟩ / 2) := by
        dsimp [x]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        have hc := hcap ⟨i, j⟩; rw [sigmaSubst_scoreVec D Ds w i j] at hc
        nlinarith [hw ⟨i, j⟩, hc]
      nlinarith [hge, hdesc, hx_pos]
  refine add_nonneg (hD x H hx_nn hH0 houter_cap) (Finset.sum_nonneg fun i _ => ?_)
  by_cases hHi : H - s i < 0
  · rw [max_eq_left (le_of_lt hHi), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    have hT_nn : 0 ≤ weightedTraceQ (Ds i).Areal (fun j => w ⟨i, j⟩) 3 := by
      rw [weightedTraceQ_three]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((Ds i).Areal_nonneg a b)
          (hw ⟨i, b⟩)) ((Ds i).Areal_nonneg b c)) (hw ⟨i, c⟩)) ((Ds i).Areal_nonneg c a)) (hw ⟨i, a⟩)
    exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hw ⟨i, j⟩) (sq_nonneg _))
  · push Not at hHi
    have hinner := hDs i (fun j => w ⟨i, j⟩) (H - s i) (fun j => hw ⟨i, j⟩) hHi fun j => by
      have hc := hcap ⟨i, j⟩; rw [sigmaSubst_scoreVec D Ds w i j] at hc; linarith
    unfold B_q at hinner; rw [max_eq_right hHi]; exact hinner

/-! ## §4. All-`q` Central-Threshold Transfer, Equalizer Implication & Iterated Intervals (`T52 §4`) -/

/-- One-coordinate central-threshold summand `f(x, s) = (x - s)_+² - x² - 2 x s / (r - 1)`. -/
noncomputable def fCoord (r : ℕ) (x s : ℝ) : ℝ :=
  (max 0 (x - s)) ^ 2 - x ^ 2 - 2 * x * s / ((r : ℝ) - 1)

/-- **Theorem 12 (`T52 §4.1 (19)`): Sum form of central threshold `V_*(w, W / q)`.** -/
theorem central_threshold_sum_form {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (w : Fin n → ℝ) :
    let W := ∑ i : Fin n, w i
    let s := scoreVec q D.Areal w
    (q : ℝ) ^ 2 * Vstar q D w (W / (q : ℝ)) = ∑ i : Fin n, fCoord (q - 1) (w i) (s i) := by
  intro W s
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hh_ne : (q : ℝ) - 2 ≠ 0 := by linarith
  have hr1 : ((q - 1 : ℕ) : ℝ) - 1 = (q : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
  have hF_sum : (q : ℝ) * (∑ i : Fin n, ∑ j : Fin n, w i * D.Freal i j * w j) =
      ((q : ℝ) - 2) * (W ^ 2 - ∑ i : Fin n, w i ^ 2) - 2 * ∑ i : Fin n, w i * s i := by
    have hF_eq : ∀ i j, D.Freal i j = 1 - (if i = j then 1 else 0) - D.Areal i j - D.Areal j i := by
      intro i j; rw [D.Freal_eq_cast i j, D.Areal_eq_cast i j, D.Areal_eq_cast j i]
      exact_mod_cast D.Fint_eq_J_sub i j
    have hsym : ∑ i : Fin n, ∑ j : Fin n, w i * D.Areal j i * w j =
        ∑ i : Fin n, ∑ j : Fin n, w i * D.Areal i j * w j :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    have hF_expand : ∑ i : Fin n, ∑ j : Fin n, w i * D.Freal i j * w j =
        W ^ 2 - (∑ i : Fin n, w i ^ 2) - 2 * ∑ i : Fin n, ∑ j : Fin n, w i * D.Areal i j * w j := by
      simp_rw [hF_eq, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_one]
      have hW2 : ∑ i : Fin n, ∑ j : Fin n, w i * w j = W ^ 2 := by
        dsimp [W]; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hdiag : ∑ i : Fin n, ∑ j : Fin n, w i * (if i = j then (1 : ℝ) else 0) * w j =
          ∑ i : Fin n, w i ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          have : ∀ j : Fin n, w i * (if i = j then (1 : ℝ) else 0) * w j =
              if i = j then w i ^ 2 else 0 := fun j => by by_cases h : i = j <;> simp [h, sq]
          simp_rw [this]; simp
      rw [hW2, hdiag, hsym]; ring
    have hs_sum : ∑ i : Fin n, w i * s i =
        (∑ i : Fin n, w i ^ 2) + (q : ℝ) * (∑ i : Fin n, ∑ j : Fin n, w i * D.Areal i j * w j) - W ^ 2 := by
      have : ∀ i : Fin n, w i * s i =
          w i ^ 2 + (q : ℝ) * (∑ j : Fin n, w i * D.Areal i j * w j) - w i * W := fun i => by
        dsimp [s, scoreVec, W]
        have hs : ∑ j : Fin n, w i * (D.Areal i j * w j) = ∑ j : Fin n, w i * D.Areal i j * w j :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [← hs, ← Finset.mul_sum]; ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change (∑ x : Fin n, w x ^ 2) + (q : ℝ) * (∑ i : Fin n, ∑ j : Fin n, w i * D.Areal i j * w j) - W * W = _
      ring
    rw [hF_expand, hs_sum]; ring
  have hterm : ∀ i : Fin n,
      (q : ℝ) ^ 2 * (max 0 (W / (q : ℝ) - ∑ j : Fin n, D.Areal i j * w j)) ^ 2 =
      (max 0 (w i - s i)) ^ 2 := fun i => by
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by linarith
    have heq : (q : ℝ) * (W / (q : ℝ) - ∑ j : Fin n, D.Areal i j * w j) = w i - s i := by
      dsimp [s, scoreVec, W]; field_simp [hq_ne]; ring
    have hm : (q : ℝ) * max 0 (W / (q : ℝ) - ∑ j : Fin n, D.Areal i j * w j) =
        max 0 (w i - s i) := by
      rw [mul_max_of_nonneg _ _ hq_nn, mul_zero, heq]
    rw [← hm]; ring
  unfold Vstar fCoord
  simp_rw [hr1]
  rw [mul_sub, mul_add, Finset.mul_sum]
  simp_rw [hterm]
  have hdiv : (q : ℝ) ^ 2 * ((∑ i : Fin n, ∑ j : Fin n, w i * D.Freal i j * w j) /
      ((q : ℝ) * ((q : ℝ) - 2))) =
      (W ^ 2 - ∑ i : Fin n, w i ^ 2) - (2 * ∑ i : Fin n, w i * s i) / ((q : ℝ) - 2) := by
    field_simp [hq_ne, hh_ne]; linear_combination hF_sum
  have hqW : (q : ℝ) ^ 2 * (W / (q : ℝ)) ^ 2 = W ^ 2 := by field_simp [hq_ne]
  rw [hdiv, hqW]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  have : ∑ i : Fin n, 2 * w i * s i = 2 * ∑ i : Fin n, w i * s i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- **Theorem 13 (`T52 §4.1 (20)–(21)`): Pointwise transfer from central threshold to `B_q`.** -/
theorem weighted_cubic_ge_central_threshold {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (H : ℝ) (hH0 : 0 ≤ H)
    (hcap : ∀ i, H ≤ scoreVec q D.Areal w i + w i / ((q - 1 : ℕ) : ℝ)) :
    let r : ℕ := q - 1
    let W := ∑ i : Fin n, w i
    (Nat.factorial r : ℝ) * weightedTraceQ D.Areal w q +
      (((r : ℝ) - 1) * (q : ℝ) ^ 2 / 2) * H ^ (r - 1) * Vstar q D w (W / (q : ℝ)) ≤
      B_q q D.Areal w H := by
  intro r W
  have hr : 2 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hpt : ∀ (x s : ℝ), 0 ≤ x → H ≤ s + x / (r : ℝ) →
      ((r : ℝ) - 1) / 2 * H ^ (r - 1) * fCoord r x s ≤
      x * ((max 0 (H - s)) ^ r - H ^ r) := by
    intro x s hx hHs
    by_cases hx0 : x = 0
    · subst hx0; unfold fCoord
      simp only [zero_div, add_zero] at hHs
      rw [max_eq_left (by linarith [hH0, hHs] : 0 - s ≤ 0)]
      simp
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    by_cases hH : H = 0
    · subst hH; unfold fCoord
      simp only [zero_pow (by omega : r - 1 ≠ 0), zero_pow (by omega : r ≠ 0), mul_zero, zero_mul, sub_zero]
      exact mul_nonneg (le_of_lt hx_pos) (pow_nonneg (le_max_left _ _) _)
    have hH_pos : 0 < H := lt_of_le_of_ne hH0 (Ne.symm hH)
    by_cases hsx : x < s
    · unfold fCoord
      rw [max_eq_left (by linarith : x - s ≤ 0), zero_pow (by decide : 2 ≠ 0), zero_sub]
      have hdrop : -x * H ^ r ≤ x * ((max 0 (H - s)) ^ r - H ^ r) := by
        have := mul_nonneg (le_of_lt hx_pos) (pow_nonneg (le_max_left 0 (H - s)) r)
        linarith
      have hkey : x * H ≤ ((r : ℝ) - 1) / 2 * (x ^ 2 + 2 * x * s / ((r : ℝ) - 1)) := by
        have hid : ((r : ℝ) - 1) / 2 * (x ^ 2 + 2 * x * s / ((r : ℝ) - 1)) =
            x * (s + ((r : ℝ) - 1) * x / 2) := by field_simp [ne_of_gt hr1_pos]; ring
        rw [hid]
        have hstep : H ≤ s + ((r : ℝ) - 1) * x / 2 := by
          have : 1 / (r : ℝ) ≤ ((r : ℝ) - 1) / 2 := by
            rw [div_le_div_iff₀ hr_pos (by norm_num)]
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            nlinarith
          have hxmul := mul_le_mul_of_nonneg_right this (le_of_lt hx_pos)
          linarith [hHs, hxmul, show 1 / (r : ℝ) * x = x / (r : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left hstep (le_of_lt hx_pos)
      have hmul := mul_le_mul_of_nonneg_left hkey (pow_nonneg (le_of_lt hH_pos) (r - 1))
      have hHr : H ^ (r - 1) * (x * H) = x * H ^ r := by
        have : H ^ (r - 1) * H = H ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        rw [mul_left_comm, this]
      linarith [hmul, hHr, hdrop]
    · push Not at hsx
      set v : ℝ := s / H
      have hs_eq : s = v * H := (div_mul_cancel₀ s (ne_of_gt hH_pos)).symm
      have hnorm : ((r : ℝ) - 1) * H * v ^ 2 / (2 * x) ≤ (max 0 (1 - v)) ^ r - 1 + (r : ℝ) * v := by
        by_cases hv1 : v ≤ 1
        · rw [max_eq_right (sub_nonneg.mpr hv1)]
          have hbern : 1 - ((r : ℝ) - 1) * v ≤ (1 - v) ^ (r - 1) := by
            have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -v by linarith) (r - 1)
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at this
            simpa [sub_eq_add_neg, mul_comm, mul_neg] using this
          have hmul := mul_le_mul_of_nonneg_left hbern (sub_nonneg.mpr hv1)
          have hpow_eq : (1 - v) * (1 - v) ^ (r - 1) = (1 - v) ^ r := by
            conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
          have hleft : ((r : ℝ) - 1) * v ^ 2 ≤ (1 - v) ^ r - 1 + (r : ℝ) * v := by
            linarith [hmul, hpow_eq]
          have hH2x : H ≤ 2 * x := by
            have : x / (r : ℝ) ≤ x := div_le_self (le_of_lt hx_pos) (by exact_mod_cast (by omega : 1 ≤ r))
            linarith [hHs, hsx, this]
          have hfrac : ((r : ℝ) - 1) * H / (2 * x) ≤ (r : ℝ) - 1 := by
            rw [div_le_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left hH2x (le_of_lt hr1_pos)
          calc ((r : ℝ) - 1) * H * v ^ 2 / (2 * x)
              = (((r : ℝ) - 1) * H / (2 * x)) * v ^ 2 := by ring
            _ ≤ ((r : ℝ) - 1) * v ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg v)
            _ ≤ (1 - v) ^ r - 1 + (r : ℝ) * v := hleft
        · push Not at hv1
          rw [max_eq_left (by linarith), zero_pow (by omega : r ≠ 0), zero_sub]
          have h1 : ((r : ℝ) - 1) * H * v ^ 2 / (2 * x) ≤ ((r : ℝ) - 1) * v / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hsv : H * v ≤ x := by rw [mul_comm, ← hs_eq]; exact hsx
            have hr_v : 0 ≤ ((r : ℝ) - 1) * v := mul_nonneg (le_of_lt hr1_pos) (by linarith)
            nlinarith [mul_le_mul_of_nonneg_left hsv (mul_nonneg hr_v (by norm_num : (0 : ℝ) ≤ 2))]
          have h2 : ((r : ℝ) - 1) * v / 2 < (r : ℝ) * v - 1 := by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            nlinarith [hv1]
          linarith [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg (le_of_lt hx_pos) (pow_nonneg (le_of_lt hH_pos) r))
      have hHr : H ^ r = H ^ (r - 1) * H := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have hLHS_eq : x * H ^ r * (((r : ℝ) - 1) * H * v ^ 2 / (2 * x)) =
          ((r : ℝ) - 1) / 2 * H ^ (r - 1) * s ^ 2 := by
        rw [hHr, hs_eq]; field_simp [ne_of_gt hx_pos]
      have hRHS_eq : x * H ^ r * ((max 0 (1 - v)) ^ r - 1 + (r : ℝ) * v) =
          x * ((max 0 (H - s)) ^ r - H ^ r) + (r : ℝ) * H ^ (r - 1) * x * s := by
        have hmx : H * max 0 (1 - v) = max 0 (H - s) := by
          rw [mul_max_of_nonneg _ _ (le_of_lt hH_pos), mul_zero, hs_eq]; ring_nf
        have hpow_mx : H ^ r * (max 0 (1 - v)) ^ r = (max 0 (H - s)) ^ r := by
          rw [← mul_pow, hmx]
        calc x * H ^ r * ((max 0 (1 - v)) ^ r - 1 + (r : ℝ) * v)
            = x * (H ^ r * (max 0 (1 - v)) ^ r - H ^ r) + (r : ℝ) * H ^ r * x * v := by ring
          _ = x * ((max 0 (H - s)) ^ r - H ^ r) + (r : ℝ) * H ^ (r - 1) * x * (v * H) := by
              rw [hpow_mx, hHr]; ring
          _ = x * ((max 0 (H - s)) ^ r - H ^ r) + (r : ℝ) * H ^ (r - 1) * x * s := by rw [← hs_eq]
      have hf_eq : fCoord r x s = s ^ 2 - 2 * x * s * (r : ℝ) / ((r : ℝ) - 1) := by
        unfold fCoord; rw [max_eq_right (sub_nonneg.mpr hsx)]; field_simp [ne_of_gt hr1_pos]; ring
      rw [hf_eq]
      have hterm_eq : ((r : ℝ) - 1) / 2 * H ^ (r - 1) *
          (s ^ 2 - 2 * x * s * (r : ℝ) / ((r : ℝ) - 1)) =
          ((r : ℝ) - 1) / 2 * H ^ (r - 1) * s ^ 2 - (r : ℝ) * H ^ (r - 1) * x * s := by
        field_simp [ne_of_gt hr1_pos]
      linarith [hmul, hLHS_eq, hRHS_eq, hterm_eq]
  rw [show (((r : ℝ) - 1) * (q : ℝ) ^ 2 / 2) * H ^ (r - 1) * Vstar q D w (W / (q : ℝ)) =
      ((r : ℝ) - 1) / 2 * H ^ (r - 1) * ((q : ℝ) ^ 2 * Vstar q D w (W / (q : ℝ))) by ring]
  rw [central_threshold_sum_form hq D w, Finset.mul_sum]
  have hB : B_q q D.Areal w H = (Nat.factorial r : ℝ) * weightedTraceQ D.Areal w q +
      ∑ i : Fin n, w i * ((max 0 (H - scoreVec q D.Areal w i)) ^ r - H ^ r) := by
    unfold B_q; dsimp [r]
    rw [Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hB]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    hpt (w i) (scoreVec q D.Areal w i) (hw i) (hcap i)]

/-- **Theorem 14 (`T52 §4.1 (22)`): Exact equalizer identity & weighted CH(`q`) implication.** -/
theorem weighted_cubic_implies_weighted_CH {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q) (D : OrientedDigraph n)
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (heq : ∀ i, p i + (q : ℝ) * (∑ j : Fin n, D.Areal i j * p j) = 1) :
    let P := ∑ i : Fin n, p i
    let e := 1 - P
    B_q q D.Areal p e = (Nat.factorial (q - 1) : ℝ) * weightedTraceQ D.Areal p q - P * e ^ (q - 1) ∧
    (weightedTraceQ D.Areal p q = 0 → P < 1 →
      (∀ i, e ≤ scoreVec q D.Areal p i + p i / ((q - 1 : ℕ) : ℝ)) →
      B_q q D.Areal p e < 0) := by
  intro P e
  have hscore : ∀ i, scoreVec q D.Areal p i = e := fun i => by
    dsimp [scoreVec, e, P]; linarith [heq i]
  have hid : B_q q D.Areal p e =
      (Nat.factorial (q - 1) : ℝ) * weightedTraceQ D.Areal p q - P * e ^ (q - 1) := by
    unfold B_q
    simp_rw [hscore, sub_self, max_self, zero_pow (by omega : q - 1 ≠ 0), mul_zero,
      Finset.sum_const_zero, add_zero]
    rfl
  refine ⟨hid, fun hT hP _ => ?_⟩
  rw [hid, hT, mul_zero, zero_sub]
  have he_pos : 0 < e := by dsimp [e]; linarith
  have hP_pos : 0 < P :=
    Finset.sum_pos (fun i _ => hp i) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
  exact neg_neg_of_pos (mul_pos hP_pos (pow_pos he_pos _))

/-- Clean modular window-membership characterization for `C_{qd+1}^{1..d}` shifts. -/
private lemma cyclic_window_iff (q d s j : ℕ) (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hs1 : 1 ≤ s) (hsN : s ≤ q * d) (hj : j < q) :
    (1 ≤ (s + (q * d + 1) - j * d) % (q * d + 1) ∧
     (s + (q * d + 1) - j * d) % (q * d + 1) ≤ d) ↔ j = (s - 1) / d := by
  have hjd : j * d < q * d + 1 := by
    have : j * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
    have : q * d = (q - 1) * d + d := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, add_mul, one_mul]
    omega
  have hmod_gt : s < j * d → (s + (q * d + 1) - j * d) % (q * d + 1) = s + (q * d + 1) - j * d :=
    fun h => Nat.mod_eq_of_lt (by omega)
  have hmod_eq : j * d = s → (s + (q * d + 1) - j * d) % (q * d + 1) = 0 := fun h => by
    rw [show s + (q * d + 1) - j * d = q * d + 1 by omega, Nat.mod_self]
  have hmod_lt : j * d < s → (s + (q * d + 1) - j * d) % (q * d + 1) = s - j * d := fun h => by
    rw [show s + (q * d + 1) - j * d = (s - j * d) + (q * d + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro ⟨h1, h2⟩
    have hjs : j * d < s := by
      by_contra hge; push Not at hge
      rcases lt_or_eq_of_le hge with hlt | heq
      · rw [hmod_gt hlt] at h1 h2
        have hjd_le : j * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
        have hqd : q * d = (q - 1) * d + d := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, add_mul, one_mul]
        omega
      · rw [hmod_eq heq.symm] at h1; omega
    rw [hmod_lt hjs] at h1 h2
    have hle : j * d ≤ s - 1 := by omega
    have hlt : s - 1 < (j + 1) * d := by rw [add_mul, one_mul]; omega
    exact (Nat.div_eq_of_lt_le hle hlt).symm
  · intro heq; subst heq
    have hle : ((s - 1) / d) * d ≤ s - 1 := Nat.div_mul_le_self (s - 1) d
    have hlt : s - 1 < ((s - 1) / d + 1) * d := by
      have := Nat.lt_mul_div_succ (s - 1) (by omega : 0 < d); rwa [mul_comm] at this
    have hjs : ((s - 1) / d) * d < s := by omega
    rw [hmod_lt hjs]; rw [add_mul, one_mul] at hlt; constructor <;> omega

/-- **Theorem 15 (`T52 §4.2`): Central threshold `V_*(w, W / q) ≥ 0` on all tight cyclic intervals.** -/
theorem cyclic_interval_central_threshold_nonneg (q d : ℕ) (hq : 3 ≤ q) (hd : 1 ≤ d)
    (w : Fin (q * d + 1) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ Vstar q (cyclicInterval (q * d + 1) d (by nlinarith)) w
      ((∑ i : Fin (q * d + 1), w i) / (q : ℝ)) := by
  let N : ℕ := q * d + 1
  let D : OrientedDigraph N := cyclicInterval N d (by dsimp [N]; nlinarith)
  let W : ℝ := ∑ i : Fin N, w i
  change 0 ≤ Vstar q D w (W / (q : ℝ))
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqh_pos : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 2) := mul_pos (by linarith) (by linarith)
  let shift : ℕ → Fin N → Fin N := fun j i => ⟨(i.val + j * d) % N, Nat.mod_lt _ hN_pos⟩
  have hshift_bij : ∀ j : ℕ, Function.Bijective (shift j) := fun j => by
    have hjd : (j * d) % N < N := Nat.mod_lt _ hN_pos
    have hcancel : ∀ x : Fin N, ((x.val + j * d) % N + (N - (j * d) % N)) % N = x.val := fun x => by
      calc ((x.val + j * d) % N + (N - (j * d) % N)) % N
          = (x.val + j * d + (N - (j * d) % N)) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (x.val + ((j * d) + (N - (j * d) % N))) % N := by rw [Nat.add_assoc]
        _ = (x.val + ((j * d) % N + (N - (j * d) % N)) % N) % N := by
              conv_lhs => rw [Nat.add_mod]
              conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
              congr 1; congr 1
              conv_lhs => rw [Nat.add_mod]
              conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        _ = (x.val + N % N) % N := by rw [Nat.add_sub_cancel' (le_of_lt hjd)]
        _ = x.val := by rw [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
    refine ⟨fun i1 i2 heq => Fin.ext ?_, fun i => ?_⟩
    · have h2 := congrArg (fun x => (x + (N - (j * d) % N)) % N) (congrArg Fin.val heq)
      dsimp [shift] at h2; rwa [hcancel i1, hcancel i2] at h2
    · refine ⟨⟨(i.val + (N - (j * d) % N)) % N, Nat.mod_lt _ hN_pos⟩, Fin.ext ?_⟩
      calc ((i.val + (N - (j * d) % N)) % N + j * d) % N
          = (i.val + (N - (j * d) % N) + j * d) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (i.val + ((N - (j * d) % N) + j * d)) % N := by rw [Nat.add_assoc]
        _ = (i.val + ((N - (j * d) % N) + (j * d) % N) % N) % N := by
              conv_lhs => rw [Nat.add_mod]
              conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
              congr 1; congr 1
              conv_lhs => rw [Nat.add_mod]
              conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        _ = (i.val + N % N) % N := by rw [Nat.sub_add_cancel (le_of_lt hjd)]
        _ = i.val := by rw [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  have hadj_shift : ∀ (j : ℕ) (i l : Fin N), j < q →
      (D.adj (shift j i) l = true ↔
        let s := (l.val + N - i.val) % N
        1 ≤ (s + N - j * d) % N ∧ (s + N - j * d) % N ≤ d) := fun j i l hj => by
    have hjd : j * d < N := by dsimp [N]; nlinarith
    change decide (1 ≤ (l.val + N - (i.val + j * d) % N) % N ∧
      (l.val + N - (i.val + j * d) % N) % N ≤ d) = true ↔ _
    rw [decide_eq_true_eq, mod_diff_shift i.isLt l.isLt hjd]
  let v : Fin N → ℝ := fun i => W / (q : ℝ) - ∑ j : Fin N, D.Areal i j * w j
  let vp : Fin N → ℝ := fun i => max 0 (v i)
  have hvp_ge : ∀ i, v i ≤ vp i := fun i => le_max_right _ _
  have hvp_nn : ∀ i, 0 ≤ vp i := fun i => le_max_left _ _
  have hAw_part : ∀ i : Fin N, ∑ j : Fin q, ∑ l : Fin N, D.Areal (shift j.val i) l * w l = W - w i := by
    intro i; rw [Finset.sum_comm]
    have hcoeff : ∀ l : Fin N, (∑ j : Fin q, D.Areal (shift j.val i) l) = if l = i then 0 else 1 := by
      intro l
      set s : ℕ := (l.val + N - i.val) % N
      by_cases hli : l = i
      · subst hli; rw [ite_eq_left rfl]
        refine Finset.sum_eq_zero fun j _ => ?_
        unfold OrientedDigraph.Areal
        have hfalse : D.adj (shift j.val l) l = false := by
          cases hd' : D.adj (shift j.val l) l
          · rfl
          · exfalso
            have hh := (hadj_shift j.val l l j.isLt).mp hd'
            have hs0 : (l.val + N - l.val) % N = 0 := by
              rw [show l.val + N - l.val = N by omega, Nat.mod_self]
            dsimp at hh; rw [hs0, zero_add] at hh
            by_cases hj0 : j.val = 0
            · rw [hj0, zero_mul, Nat.sub_zero, Nat.mod_self] at hh; omega
            · have hltN : j.val * d < N := by dsimp [N]; nlinarith [j.isLt]
              have hsub_lt : N - j.val * d < N := by
                have := Nat.mul_pos (Nat.pos_of_ne_zero hj0) (by omega : 0 < d); omega
              rw [Nat.mod_eq_of_lt hsub_lt] at hh
              have hjb : j.val * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
              have hqd : q * d = (q - 1) * d + d := by
                conv_lhs => rw [show q = (q - 1) + 1 by omega, add_mul, one_mul]
              dsimp [N] at hh; omega
        simp [hfalse]
      · rw [ite_eq_right hli]
        have hs_lt : s < N := Nat.mod_lt _ hN_pos
        have hs_pos : 1 ≤ s := by
          by_contra h0; push Not at h0
          have hs0 : s = 0 := by omega
          have hrem : (i.val + s) % N = l.val := by
            dsimp [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + (l.val + N - i.val) = l.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]
          rw [hs0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hrem
          exact hli (Fin.ext hrem.symm)
        let j0 : Fin q := ⟨(s - 1) / d,
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp [N] at hs_lt; omega)⟩
        have hiff : ∀ j : Fin q, D.adj (shift j.val i) l = true ↔ j = j0 := fun j => by
          rw [hadj_shift j.val i l j.isLt, Fin.ext_iff]
          exact cyclic_window_iff q d s j.val hq hd hs_pos (by dsimp [N] at hs_lt; omega) j.isLt
        have hsum_eq : ∑ j : Fin q, D.Areal (shift j.val i) l =
            ∑ j : Fin q, if j = j0 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ => by
            unfold OrientedDigraph.Areal
            by_cases hj : j = j0
            · rw [ite_eq_left hj, ite_eq_left ((hiff j).mpr hj)]
            · rw [ite_eq_right hj]
              have hf : D.adj (shift j.val i) l = false := by
                cases hd' : D.adj (shift j.val i) l
                · rfl
                · exact absurd ((hiff j).mp hd') hj
              simp [hf]
        rw [hsum_eq]; simp
    simp_rw [← Finset.sum_mul, hcoeff]
    have hsub : ∑ l : Fin N, (if l = i then (0 : ℝ) else 1) * w l =
        ∑ l : Fin N, (w l - if l = i then w l else 0) :=
      Finset.sum_congr rfl fun l _ => by by_cases h : l = i <;> simp [h]
    rw [hsub, Finset.sum_sub_distrib]; simp [W]
  have hw_eq : ∀ i : Fin N, w i = ∑ j : Fin q, v (shift j.val i) := fun i => by
    dsimp [v]; rw [Finset.sum_sub_distrib, hAw_part i]
    have hconst : ∑ _j : Fin q, W / (q : ℝ) = W := by
      simp [Finset.sum_const]; field_simp [show (q : ℝ) ≠ 0 by linarith]
    rw [hconst]; ring
  have hFw_eq : ∀ i : Fin N, ∑ l : Fin N, D.Freal i l * w l =
      ((q : ℝ) - 2) * (W / (q : ℝ)) - ∑ j ∈ Finset.Icc 1 (q - 2), v (shift j i) := fun i => by
    have hF_part : ∑ j ∈ Finset.Icc 1 (q - 2), ∑ l : Fin N, D.Areal (shift j i) l * w l =
        ∑ l : Fin N, D.Freal i l * w l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_mul]; congr 1; symm
      set s : ℕ := (l.val + N - i.val) % N
      have hs_lt : s < N := Nat.mod_lt _ hN_pos
      have hq1_mul : (q - 1) * d = N - 1 - d := by
        have : q * d = (q - 1) * d + d := by conv_lhs => rw [show q = (q - 1) + 1 by omega, add_mul, one_mul]
        dsimp [N]; omega
      have hrem : (i.val + s) % N = l.val := by
        dsimp [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + (l.val + N - i.val) = l.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]
      have hF_iff : (i ≠ l ∧ D.adj i l = false ∧ D.adj l i = false) ↔
          d + 1 ≤ s ∧ s ≤ (q - 1) * d := by
        have hrev : (i.val + N - l.val) % N = if s = 0 then 0 else N - s := by
          by_cases hs0 : s = 0
          · rw [ite_eq_left hs0]
            have heq : i = l := Fin.ext (by rwa [hs0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hrem)
            subst heq; rw [show i.val + N - i.val = N by omega, Nat.mod_self]
          · rw [ite_eq_right hs0]
            have hrem' : (l.val + (N - s)) % N = i.val := by
              rw [← hrem, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
                Nat.add_sub_cancel' (le_of_lt hs_lt), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            rw [← hrem']; exact mod_diff_of_add l.isLt (by omega)
        change (i ≠ l ∧ decide (1 ≤ s ∧ s ≤ d) = false ∧
          decide (1 ≤ (i.val + N - l.val) % N ∧ (i.val + N - l.val) % N ≤ d) = false) ↔ _
        simp only [decide_eq_false_iff_not, hrev]
        constructor
        · intro ⟨hne, h1, h2⟩
          have hs0 : s ≠ 0 := fun h0 => hne (Fin.ext (by rwa [h0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hrem))
          rw [ite_eq_right hs0] at h2; omega
        · intro ⟨hlo, hhi⟩
          have hs0 : s ≠ 0 := by omega
          refine ⟨fun heq => by subst heq; dsimp [s] at hs0; simp [show i.val + N - i.val = N by omega] at hs0,
            by omega, by rw [ite_eq_right hs0]; omega⟩
      by_cases hF : d + 1 ≤ s ∧ s ≤ (q - 1) * d
      · have hs1 : 1 ≤ s := by omega
        have hF_val : D.Freal i l = 1 := by
          unfold OrientedDigraph.Freal; rw [ite_eq_left (hF_iff.mpr hF)]
        rw [hF_val]
        let j0 : ℕ := (s - 1) / d
        have hj0_mem : j0 ∈ Finset.Icc 1 (q - 2) := Finset.mem_Icc.mpr
          ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega), by
            have := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega : s - 1 < (q - 1) * d); omega⟩
        have hiff_j : ∀ j ∈ Finset.Icc 1 (q - 2),
            D.Areal (shift j i) l = if j = j0 then 1 else 0 := fun j hj => by
          rw [Finset.mem_Icc] at hj
          have hiff : D.adj (shift j i) l = true ↔ j = j0 := by
            rw [hadj_shift j i l (by omega)]
            exact cyclic_window_iff q d s j hq hd hs1 (by dsimp [N] at hs_lt; omega) (by omega)
          unfold OrientedDigraph.Areal
          by_cases heq : j = j0
          · rw [ite_eq_left heq, ite_eq_left (hiff.mpr heq)]
          · rw [ite_eq_right heq]
            have hf : D.adj (shift j i) l = false := by
              cases hd' : D.adj (shift j i) l
              · rfl
              · exact absurd (hiff.mp hd') heq
            simp [hf]
        rw [Finset.sum_congr rfl hiff_j]; simp [hj0_mem]
      · have hF_val : D.Freal i l = 0 := by
          unfold OrientedDigraph.Freal; rw [ite_eq_right (fun hc => hF (hF_iff.mp hc))]
        rw [hF_val]; symm
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        unfold OrientedDigraph.Areal
        have hf : D.adj (shift j i) l = false := by
          cases hd' : D.adj (shift j i) l
          · rfl
          · exfalso
            by_cases hs0 : s = 0
            · have hh : 1 ≤ (s + N - j * d) % N ∧ (s + N - j * d) % N ≤ d :=
                (hadj_shift j i l (by omega)).mp hd'
              rw [hs0, zero_add] at hh
              have hsub_lt : N - j * d < N := by
                have := Nat.mul_pos (by omega : 0 < j) (by omega : 0 < d); omega
              rw [Nat.mod_eq_of_lt hsub_lt] at hh
              have hjb : j * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
              have hqd : q * d = (q - 1) * d + d := by
                conv_lhs => rw [show q = (q - 1) + 1 by omega, add_mul, one_mul]
              dsimp [N] at hh; omega
            · have hjeq : j = (s - 1) / d :=
                (cyclic_window_iff q d s j hq hd (by omega) (by dsimp [N] at hs_lt; omega) (by omega)).mp
                  ((hadj_shift j i l (by omega)).mp hd')
              have hlo : d ≤ s - 1 := by
                calc d = 1 * d := (one_mul d).symm
                  _ ≤ j * d := Nat.mul_le_mul_right d hj.1
                  _ = ((s - 1) / d) * d := by rw [hjeq]
                  _ ≤ s - 1 := Nat.div_mul_le_self (s - 1) d
              have hhi : s - 1 < (q - 1) * d := by
                have hlt1 : (s - 1) / d < q - 1 := by rw [← hjeq]; omega
                exact (Nat.div_lt_iff_lt_mul (by omega)).mp hlt1
              exact hF ⟨by omega, by omega⟩
        simp [hf]
    rw [← hF_part]
    have hconst : ∑ _j ∈ Finset.Icc 1 (q - 2), W / (q : ℝ) = ((q : ℝ) - 2) * (W / (q : ℝ)) := by
      simp [Nat.cast_sub (by omega : 2 ≤ q)]
    rw [← hconst, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by dsimp [v]; ring
  have hsum_F : ∑ i : Fin N, w i * (∑ l : Fin N, D.Freal i l * w l) =
      ((q : ℝ) - 2) * (W / (q : ℝ)) * W -
      ∑ i : Fin N, w i * ∑ j ∈ Finset.Icc 1 (q - 2), v (shift j i) := by
    have : ∀ i : Fin N, w i * (∑ l : Fin N, D.Freal i l * w l) =
        ((q : ℝ) - 2) * (W / (q : ℝ)) * w i -
        w i * ∑ j ∈ Finset.Icc 1 (q - 2), v (shift j i) := fun i => by rw [hFw_eq i]; ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hinner_le : ∑ i : Fin N, w i * ∑ j ∈ Finset.Icc 1 (q - 2), v (shift j i) ≤
      (q : ℝ) * ((q : ℝ) - 2) * ∑ i : Fin N, vp i ^ 2 := by
    have hstep1 : ∑ i : Fin N, w i * ∑ j ∈ Finset.Icc 1 (q - 2), v (shift j i) ≤
        ∑ i : Fin N, (∑ a : Fin q, vp (shift a.val i)) *
          (∑ j ∈ Finset.Icc 1 (q - 2), vp (shift j i)) :=
      Finset.sum_le_sum fun i _ =>
        le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hvp_ge _) (hw i))
          (mul_le_mul_of_nonneg_right (by rw [hw_eq i]; exact Finset.sum_le_sum fun _ _ => hvp_ge _)
            (Finset.sum_nonneg fun _ _ => hvp_nn _))
    have hcs_shift : ∀ (a j : ℕ), ∑ i : Fin N, vp (shift a i) * vp (shift j i) ≤ ∑ i : Fin N, vp i ^ 2 := by
      intro a j
      have hnorm : ∀ k : ℕ, ∑ i : Fin N, vp (shift k i) ^ 2 = ∑ i : Fin N, vp i ^ 2 := fun k =>
        Fintype.sum_bijective (shift k) (hshift_bij k) _ _ fun _ => rfl
      have hsq : 0 ≤ ∑ i : Fin N, (vp (shift a i) - vp (shift j i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i : Fin N, (vp (shift a i) - vp (shift j i)) ^ 2 =
          (∑ i : Fin N, vp (shift a i) ^ 2) + (∑ i : Fin N, vp (shift j i) ^ 2) -
          2 * ∑ i : Fin N, vp (shift a i) * vp (shift j i) := by
        have : ∀ i : Fin N, (vp (shift a i) - vp (shift j i)) ^ 2 =
            vp (shift a i) ^ 2 + vp (shift j i) ^ 2 - 2 * (vp (shift a i) * vp (shift j i)) :=
          fun _ => by ring
        simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hnorm a, hnorm j] at hexp; linarith
    have hstep2 : ∑ i : Fin N, (∑ a : Fin q, vp (shift a.val i)) *
        (∑ j ∈ Finset.Icc 1 (q - 2), vp (shift j i)) ≤
        (q : ℝ) * ((q : ℝ) - 2) * ∑ i : Fin N, vp i ^ 2 :=
      calc ∑ i : Fin N, (∑ a : Fin q, vp (shift a.val i)) * (∑ j ∈ Finset.Icc 1 (q - 2), vp (shift j i))
          = ∑ a : Fin q, ∑ j ∈ Finset.Icc 1 (q - 2), ∑ i : Fin N, vp (shift a.val i) * vp (shift j i) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ ≤ ∑ _a : Fin q, ∑ _j ∈ Finset.Icc 1 (q - 2), ∑ i : Fin N, vp i ^ 2 :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => hcs_shift a.val j
        _ = (q : ℝ) * ((q : ℝ) - 2) * ∑ i : Fin N, vp i ^ 2 := by
              simp [Finset.sum_const, Nat.cast_sub (by omega : 2 ≤ q)]; ring
    exact le_trans hstep1 hstep2
  have hV_eq : (q : ℝ) * ((q : ℝ) - 2) * Vstar q D w (W / (q : ℝ)) =
      (q : ℝ) * ((q : ℝ) - 2) * (∑ i : Fin N, vp i ^ 2) -
      ∑ i : Fin N, w i * ∑ j ∈ Finset.Icc 1 (q - 2), v (shift j i) := by
    unfold Vstar
    have hF_assoc : ∑ i : Fin N, ∑ j : Fin N, w i * D.Freal i j * w j =
        ∑ i : Fin N, w i * ∑ j : Fin N, D.Freal i j * w j :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    change (q : ℝ) * ((q : ℝ) - 2) * ((∑ i : Fin N, vp i ^ 2) +
      (∑ i : Fin N, ∑ j : Fin N, w i * D.Freal i j * w j) / ((q : ℝ) * ((q : ℝ) - 2)) -
      (W / (q : ℝ)) ^ 2) = _
    rw [hF_assoc, hsum_F]
    field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 2 ≠ 0 by linarith]; ring
  exact nonneg_of_mul_nonneg_right (by rw [hV_eq]; linarith [hinner_le]) hqh_pos

/-- Finite heterogeneous iterated tight cyclic-interval substitution tree at `q = 3`. -/
inductive IntervalTree3 : Type
  | leaf (d : ℕ) (hd : 1 ≤ d)
  | node (d : ℕ) (hd : 1 ≤ d) (children : Fin (3 * d + 1) → IntervalTree3)

namespace IntervalTree3

def size : IntervalTree3 → ℕ
  | leaf d _ => 3 * d + 1
  | node d _ ch => ∑ i : Fin (3 * d + 1), (ch i).size

def digraph : (T : IntervalTree3) → OrientedDigraph T.size
  | leaf d hd => cyclicInterval (3 * d + 1) d (by omega)
  | node d hd ch =>
    let D := cyclicInterval (3 * d + 1) d (by omega)
    let e := (finSigmaFinEquiv : (Σ i : Fin (3 * d + 1), Fin (ch i).size) ≃ Fin (∑ i, (ch i).size))
    { adj := fun u v =>
        let a := e.symm u; let b := e.symm v
        if h : a.1 = b.1 then (ch a.1).digraph.adj a.2 (h ▸ b.2) else D.adj a.1 b.1
      loopless := fun u => by simp [(ch _).digraph.loopless]
      oriented := fun u v huv => by
        dsimp at huv ⊢
        set a := e.symm u; set b := e.symm v
        by_cases h : a.1 = b.1
        · rw [dite_eq_left h] at huv; rw [dite_eq_left h.symm]
          revert huv
          exact match a, b, h with
          | ⟨i, x⟩, ⟨_, y⟩, rfl => fun h' => (ch i).digraph.oriented x y h'
        · rw [dite_eq_right h] at huv; rw [dite_eq_right (Ne.symm h)]
          exact D.oriented a.1 b.1 huv }

theorem size_pos : (T : IntervalTree3) → 0 < T.size
  | leaf d _ => by dsimp [size]; omega
  | node d _ ch => by
    dsimp [size]
    exact Finset.sum_pos (fun i _ => size_pos (ch i))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)

end IntervalTree3

private lemma cyclicInterval3_satisfies_weighted_cubic (d : ℕ) (hd : 1 ≤ d) :
    SatisfiesWeightedCubic3 (cyclicInterval (3 * d + 1) d (by omega)) := by
  let D := cyclicInterval (3 * d + 1) d (by omega)
  intro w H hw hH0 hcap
  have hV := cyclic_interval_central_threshold_nonneg 3 d (by omega) hd w hw
  have htr := weighted_cubic_ge_central_threshold (q := 3) (by omega) D w hw H hH0 hcap
  have hT_nn : 0 ≤ weightedTraceQ D.Areal w 3 := by
    rw [weightedTraceQ_three]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (D.Areal_nonneg a b) (hw b))
        (D.Areal_nonneg b c)) (hw c)) (D.Areal_nonneg c a)) (hw a)
  dsimp only at htr
  rw [show (3 - 1 : ℕ) = 2 by decide, show (2 - 1 : ℕ) = 1 by decide,
    show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial], pow_one] at htr
  have hterm : 0 ≤ (((2 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ) ^ 2 / 2 * H *
      Vstar 3 D w ((∑ i, w i) / ((3 : ℕ) : ℝ)) := by
    have hcoeff : (0 : ℝ) ≤ (((2 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ) ^ 2 / 2 * H := by
      push_cast; linarith
    exact mul_nonneg hcoeff hV
  linarith [htr, hT_nn, hterm]

/-- **Theorem 16 (`T52 §4.2`): `B_3 ≥ 0` on every weighting of every iterated tight interval tree.** -/
theorem weighted_cubic_nonneg_iterated_interval_q3 (T : IntervalTree3) :
    SatisfiesWeightedCubic3 T.digraph := by
  induction T with
  | leaf d hd => exact cyclicInterval3_satisfies_weighted_cubic d hd
  | node d hd ch ih =>
    intro w H hw hH0 hcap
    let D := cyclicInterval (3 * d + 1) d (by omega)
    let e : (Σ i : Fin (3 * d + 1), Fin (ch i).size) ≃ Fin (∑ i, (ch i).size) :=
      finSigmaFinEquiv
    let ws : (Σ i : Fin (3 * d + 1), Fin (ch i).size) → ℝ := fun v => w (e v)
    let G : OrientedDigraph (∑ i : Fin (3 * d + 1), (ch i).size) :=
      (IntervalTree3.node d hd ch).digraph
    have hD_sat : SatisfiesWeightedCubic3 D := cyclicInterval3_satisfies_weighted_cubic d hd
    have hA_eq : ∀ u v, sigmaSubstAdj D (fun i => (ch i).digraph) u v = G.Areal (e u) (e v) := by
      intro u v
      change (if h : u.1 = v.1 then (ch u.1).digraph.Areal u.2 (h ▸ v.2) else D.Areal u.1 v.1) =
        (if (if h : (e.symm (e u)).1 = (e.symm (e v)).1
              then (ch (e.symm (e u)).1).digraph.adj (e.symm (e u)).2 (h ▸ (e.symm (e v)).2)
              else D.adj (e.symm (e u)).1 (e.symm (e v)).1) then (1 : ℝ) else 0)
      rw [e.symm_apply_apply, e.symm_apply_apply]
      unfold OrientedDigraph.Areal
      by_cases h : u.1 = v.1
      · rw [dite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, dite_eq_right h]
    have hsc : ∀ v, scoreVec 3 (sigmaSubstAdj D (fun i => (ch i).digraph)) ws v =
        scoreVec 3 G.Areal w (e v) := fun v => by
      unfold scoreVec
      rw [← Equiv.sum_comp e w, ← Equiv.sum_comp e (fun y => G.Areal (e v) y * w y)]
      dsimp [ws]; simp_rw [hA_eq]
    have hT_eq : weightedTraceQ (sigmaSubstAdj D (fun i => (ch i).digraph)) ws 3 =
        weightedTraceQ G.Areal (w : Fin (∑ i, (ch i).size) → ℝ) 3 := by
      rw [weightedTraceQ_three (sigmaSubstAdj D (fun i => (ch i).digraph)) ws,
        weightedTraceQ_three G.Areal (w : Fin (∑ i, (ch i).size) → ℝ)]
      unfold weightedTrace3
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun c _ => by dsimp [ws]; simp_rw [hA_eq]
    have hB_eq : B_q 3 (sigmaSubstAdj D (fun i => (ch i).digraph)) ws H = B_q 3 G.Areal w H := by
      unfold B_q; rw [hT_eq, ← Equiv.sum_comp e w]
      congr 1; congr 1
      rw [← Equiv.sum_comp e (fun y => w y * (max 0 (H - scoreVec 3 G.Areal w y)) ^ (3 - 1))]
      exact Finset.sum_congr rfl fun v _ => by dsimp [ws]; rw [hsc v]
    change 0 ≤ B_q 3 G.Areal w H
    rw [← hB_eq]
    exact weighted_cubic_closed_under_substitution_q3 (fun i => (ch i).size_pos)
      D hD_sat (fun i => (ch i).digraph) ih ws H
      (fun v => hw (e v)) hH0 fun v => by rw [hsc v]; exact hcap (e v)

/-- **Theorem 17 (`T52 §4.3 (23)`): Uncapped cubic dominates `(9H/2) Φ_1(w, W / 3)`.** -/
theorem uncapped_cubic_ge_phi1 {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (H : ℝ) (hH : 0 ≤ H) :
    let W := ∑ i : Fin n, w i
    2 * weightedTrace3 D.Areal w + (9 * H / 2) * Phi1 3 D w (W / 3) ≤
      E_uncapped D.Areal w H := by
  intro W
  have hPhi_sum : (9 : ℝ) * Phi1 3 D w (W / 3) =
      ∑ i : Fin n, (fCoord 2 (w i) (scoreVec 3 D.Areal w i) -
        (max 0 (-scoreVec 3 D.Areal w i)) ^ 2) := by
    unfold Phi1
    have hct := central_threshold_sum_form (q := 3) (by omega) D w
    dsimp only at hct
    rw [show (3 - 1 : ℕ) = 2 by decide, show ((3 : ℕ) : ℝ) = 3 by norm_num] at hct
    rw [mul_sub, show (9 : ℝ) = 3 ^ 2 by norm_num, hct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; congr 1
    have hval : (3 : ℝ) * (W / 3 - (∑ j : Fin n, D.Areal i j * w j) - w i / (3 : ℝ)) =
        -scoreVec 3 D.Areal w i := by dsimp [scoreVec, W]; ring
    have hm : (3 : ℝ) * max 0 (W / 3 - (∑ j : Fin n, D.Areal i j * w j) - w i / (3 : ℝ)) =
        max 0 (-scoreVec 3 D.Areal w i) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), mul_zero, hval]
    change (3 : ℝ) ^ 2 * max 0 (W / 3 - (∑ j : Fin n, D.Areal i j * w j) - w i / (3 : ℝ)) ^ 2 = _
    rw [← hm]; ring
  have hpt : ∀ x s : ℝ, 0 ≤ x →
      (H / 2) * (fCoord 2 x s - (max 0 (-s)) ^ 2) ≤
      x * ((max 0 (H - s)) ^ 2 - H ^ 2 + 2 * H * max 0 (H - s - x / 2)) := by
    intro x s hx; unfold fCoord
    rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one]
    by_cases hs0 : s < 0
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith [mul_nonneg hx (mul_nonneg (by linarith : 0 ≤ 2 * H) (le_max_left 0 (H - s - x / 2))),
        sq_nonneg s, hx, hH]
    · push Not at hs0
      rw [max_eq_left (by linarith : -s ≤ 0), zero_pow (by decide : 2 ≠ 0), sub_zero]
      by_cases hsx : x ≤ s
      · rw [max_eq_left (by linarith), zero_pow (by decide : 2 ≠ 0), zero_sub]
        have hp : 0 ≤ x * (max 0 (H - s)) ^ 2 := mul_nonneg hx (sq_nonneg _)
        by_cases hHle : H ≤ s + x / 2
        · have hpen_nn : 0 ≤ 2 * H * max 0 (H - s - x / 2) :=
            mul_nonneg (by linarith) (le_max_left _ _)
          have hrem : -x * H ^ 2 - H / 2 * (-x ^ 2 - 2 * x * s) =
              H * x * (s + x / 2 - H) := by ring
          nlinarith [hp, mul_nonneg hx hpen_nn, mul_nonneg (mul_nonneg hH hx) (sub_nonneg.mpr hHle), hrem]
        · push Not at hHle
          rw [max_eq_right (by linarith : 0 ≤ H - s - x / 2), max_eq_right (by linarith : 0 ≤ H - s)]
          have hrem : x * ((H - s) ^ 2 - H ^ 2 + 2 * H * (H - s - x / 2)) - H / 2 * (-x ^ 2 - 2 * x * s) =
              x * ((H - s) * (2 * H - s) - H * x / 2) := by ring
          have hfac : H * x / 2 ≤ (H - s) * (2 * H - s) := by
            nlinarith [mul_le_mul (by linarith : x / 2 ≤ H - s) (by linarith : H ≤ 2 * H - s)
              hH (by linarith : 0 ≤ H - s)]
          nlinarith [mul_nonneg hx (sub_nonneg.mpr hfac), hrem]
      · push Not at hsx
        rw [max_eq_right (by linarith)]
        by_cases hsH : H ≤ s
        · rw [max_eq_left (by linarith), zero_pow (by decide : 2 ≠ 0)]
          have hp : 0 ≤ 2 * H * max 0 (H - s - x / 2) := mul_nonneg (by linarith) (le_max_left _ _)
          have hrem : x * (0 - H ^ 2) - H / 2 * ((x - s) ^ 2 - x ^ 2 - 2 * x * s) =
              H * (x * (s - H) + s * (x - s / 2)) := by ring
          have hr_nn : 0 ≤ x * (s - H) + s * (x - s / 2) :=
            add_nonneg (mul_nonneg hx (by linarith)) (mul_nonneg hs0 (by linarith))
          nlinarith [mul_nonneg hx hp, mul_nonneg hH hr_nn, hrem]
        · push Not at hsH
          rw [max_eq_right (by linarith)]
          by_cases hH2x : H ≤ 2 * x
          · nlinarith [mul_nonneg hx (mul_nonneg (by linarith : 0 ≤ 2 * H) (le_max_left 0 (H - s - x / 2))),
              mul_nonneg (sub_nonneg.mpr hH2x) (sq_nonneg s)]
          · push Not at hH2x
            have hmax : H / 4 ≤ max 0 (H - s - x / 2) := le_trans (by linarith) (le_max_right _ _)
            have hs_sq : s ^ 2 ≤ x ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hmax (mul_nonneg hx (by linarith : 0 ≤ 2 * H)),
              mul_nonneg hH (sub_nonneg.mpr hs_sq), mul_nonneg hx (sq_nonneg s)]
  unfold E_uncapped
  rw [show (9 * H / 2) * Phi1 3 D w (W / 3) = (H / 2) * ((9 : ℝ) * Phi1 3 D w (W / 3)) by ring,
    hPhi_sum, Finset.mul_sum]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    hpt (w i) (scoreVec 3 D.Areal w i) (hw i)]

/-! ## §5. Exact `(G̃, K̃)` Spectral-Trace Identity & Continuum-Tournament Theorem -/

/-- **Theorem 18: Exact `(G̃, K̃)` symmetric-plus-skew spectral-trace identity.** -/
theorem soft_kernel_GK_trace_identity {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hxsum : ∑ i : Fin n, x i = 1) (a : ℝ) :
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => 1 - C i j - C j i
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (C i j - C j i) / 2
    let u : Fin n → ℝ := fun i => Real.sqrt (x i)
    let Gtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * G * Matrix.diagonal u
    let Ktilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * K * Matrix.diagonal u
    let δ : Fin n → ℝ := fun i => (∑ j : Fin n, C i j * x j) - a
    let gi : Fin n → ℝ := fun i => ∑ j : Fin n, G i j * x j
    let g : ℝ := ∑ i : Fin n, x i * gi i
    4 * (2 * Matrix.trace ((C * Matrix.diagonal x) ^ 3) - (3 * a - 1) ^ 2) =
      12 * Matrix.trace (Gtilde * Ktildeᵀ * Ktilde) -
      Matrix.trace (Gtilde ^ 3) +
      12 * a * (1 - 2 * a) - 3 * g -
      12 * ∑ i : Fin n, x i * δ i * (gi i + δ i) := by
  intro G K u Gtilde Ktilde δ gi g
  have hu_sq : ∀ i, u i * u i = x i := fun i => Real.mul_self_sqrt (hx i)
  have hu_norm : ∑ i : Fin n, u i * u i = 1 := by simp_rw [hu_sq]; exact hxsum
  let Jtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => u i * u j
  let S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (Jtilde - Gtilde)
  let Ctilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * C * Matrix.diagonal u
  have hC_decomp : Ctilde = S + Ktilde := by
    ext i j; simp [Ctilde, S, Jtilde, Gtilde, Ktilde, G, K, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have hS_symm : Sᵀ = S := by
    ext i j; simp [S, Jtilde, Gtilde, G, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have hG_symm : Gtildeᵀ = Gtilde := by
    ext i j; simp [Gtilde, G, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have hK_skew : Ktildeᵀ = -Ktilde := by
    ext i j; simp [Ktilde, K, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  have htr_sim : Matrix.trace ((C * Matrix.diagonal x) ^ 3) = Matrix.trace (Ctilde ^ 3) := by
    have hD : Matrix.diagonal x = Matrix.diagonal u * Matrix.diagonal u := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hu_sq i]
      · simp [hij]
    have h1 : (C * Matrix.diagonal x) ^ 3 =
        (C * Matrix.diagonal u) * (Matrix.diagonal u * C * Matrix.diagonal u) *
        (Matrix.diagonal u * C * Matrix.diagonal u) * Matrix.diagonal u := by
      rw [hD]; simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Ctilde, pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  have htr_S2K : Matrix.trace (S * S * Ktilde) = 0 := by
    have ht : Matrix.trace ((S * S * Ktilde)ᵀ) = Matrix.trace (S * S * Ktilde) := Matrix.trace_transpose _
    rw [Matrix.transpose_mul (S * S) Ktilde, Matrix.transpose_mul S S, hK_skew, hS_symm,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm, Matrix.mul_assoc] at ht
    rw [show S * (S * Ktilde) = S * S * Ktilde by rw [Matrix.mul_assoc]] at ht
    linarith
  have htr_K3 : Matrix.trace (Ktilde * Ktilde * Ktilde) = 0 := by
    have ht : Matrix.trace ((Ktilde * Ktilde * Ktilde)ᵀ) = Matrix.trace (Ktilde * Ktilde * Ktilde) :=
      Matrix.trace_transpose _
    rw [Matrix.transpose_mul (Ktilde * Ktilde) Ktilde, Matrix.transpose_mul Ktilde Ktilde, hK_skew] at ht
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.trace_neg] at ht
    rw [← Matrix.mul_assoc] at ht; linarith
  have h8tr : 8 * Matrix.trace (Ctilde ^ 3) =
      Matrix.trace ((Jtilde - Gtilde) ^ 3) -
      12 * Matrix.trace ((Jtilde - Gtilde) * Ktildeᵀ * Ktilde) := by
    have hC3 : Ctilde ^ 3 = S * S * S + S * S * Ktilde + S * Ktilde * S + Ktilde * S * S +
        S * Ktilde * Ktilde + Ktilde * S * Ktilde + Ktilde * Ktilde * S + Ktilde * Ktilde * Ktilde := by
      rw [hC_decomp, pow_succ, pow_succ, pow_one]
      simp only [Matrix.add_mul, Matrix.mul_add, add_assoc]; abel
    have hcyc1 : Matrix.trace (S * Ktilde * S) = Matrix.trace (S * S * Ktilde) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hcyc2 : Matrix.trace (Ktilde * S * S) = Matrix.trace (S * S * Ktilde) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have hcyc3 : Matrix.trace (Ktilde * S * Ktilde) = Matrix.trace (S * Ktilde * Ktilde) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hcyc4 : Matrix.trace (Ktilde * Ktilde * S) = Matrix.trace (S * Ktilde * Ktilde) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [hC3]
    simp only [Matrix.trace_add, hcyc1, hcyc2, hcyc3, hcyc4, htr_S2K, htr_K3, add_zero]
    have hS3 : Matrix.trace (S * S * S) = (1 / 8 : ℝ) * Matrix.trace ((Jtilde - Gtilde) ^ 3) := by
      rw [show (Jtilde - Gtilde) ^ 3 = (Jtilde - Gtilde) * (Jtilde - Gtilde) * (Jtilde - Gtilde) by
        simp [pow_succ, pow_zero]]
      dsimp [S]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      ring
    have hSK2 : Matrix.trace (S * Ktilde * Ktilde) =
        -(1 / 2 : ℝ) * Matrix.trace ((Jtilde - Gtilde) * Ktildeᵀ * Ktilde) := by
      rw [hK_skew, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
      dsimp [S]; simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]; ring
    rw [hS3, hSK2]; ring
  have hJG3 : Matrix.trace ((Jtilde - Gtilde) ^ 3) =
      1 - 3 * g + 3 * (∑ i : Fin n, x i * gi i ^ 2) - Matrix.trace (Gtilde ^ 3) := by
    have hexp : (Jtilde - Gtilde) ^ 3 =
        Jtilde * Jtilde * Jtilde - Jtilde * Jtilde * Gtilde - Jtilde * Gtilde * Jtilde -
        Gtilde * Jtilde * Jtilde + Jtilde * Gtilde * Gtilde + Gtilde * Jtilde * Gtilde +
        Gtilde * Gtilde * Jtilde - Gtilde ^ 3 := by
      rw [show (Jtilde - Gtilde) ^ 3 = (Jtilde - Gtilde) * (Jtilde - Gtilde) * (Jtilde - Gtilde) by
        simp [pow_succ],
        show Gtilde ^ 3 = Gtilde * Gtilde * Gtilde by simp [pow_succ]]
      noncomm_ring
    have hJ2 : Jtilde * Jtilde = Jtilde := by
      ext i j; simp only [Matrix.mul_apply, Jtilde, Matrix.of_apply]
      calc ∑ k : Fin n, (u i * u k) * (u k * u j)
          = u i * (∑ k : Fin n, u k * u k) * u j := by
              rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = u i * u j := by rw [hu_norm, mul_one]
    have htrJ : Matrix.trace Jtilde = 1 := by unfold Matrix.trace; simp [Jtilde]; exact hu_norm
    have htrJG : Matrix.trace (Jtilde * Gtilde) = g := by
      unfold Matrix.trace; simp only [Matrix.diag_apply, Matrix.mul_apply, Jtilde, Gtilde,
        Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [g, gi]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hGs : G j i = G i j := by dsimp [G]; ring
      rw [hGs]; linear_combination (G i j * (u j * u j)) * hu_sq i + (G i j * x i) * hu_sq j
    have htrJG2 : Matrix.trace (Jtilde * Gtilde * Gtilde) = ∑ i : Fin n, x i * gi i ^ 2 := by
      have hGu : ∀ i : Fin n, ∑ j : Fin n, Gtilde i j * u j = u i * gi i := fun i => by
        simp only [Gtilde, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp [gi]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by linear_combination (u i * G i j) * hu_sq j
      have h1 : Matrix.trace (Jtilde * Gtilde * Gtilde) =
          ∑ j : Fin n, (∑ i : Fin n, Gtilde j i * u i) ^ 2 := by
        rw [Matrix.mul_assoc]; unfold Matrix.trace
        simp only [Matrix.diag_apply, Matrix.mul_apply, Jtilde, Matrix.of_apply]
        calc ∑ i : Fin n, ∑ k : Fin n, (u i * u k) * ∑ j : Fin n, Gtilde k j * Gtilde j i
            = ∑ j : Fin n, (∑ i : Fin n, Gtilde j i * u i) * (∑ k : Fin n, Gtilde j k * u k) := by
                conv_lhs =>
                  arg 2; ext i; arg 2; ext k; rw [Finset.mul_sum]
                rw [sum_swap3]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hGs : Gtilde k j = Gtilde j k := by
                  have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j k) hG_symm
                  simpa using this
                rw [hGs]; ring
          _ = ∑ j : Fin n, (∑ i : Fin n, Gtilde j i * u i) ^ 2 :=
                Finset.sum_congr rfl fun j _ => by rw [sq]
      rw [h1]; simp_rw [hGu]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (gi i ^ 2) * hu_sq i
    rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    have c1 : Matrix.trace (Jtilde * Jtilde * Jtilde) = 1 := by rw [hJ2, hJ2, htrJ]
    have c2 : Matrix.trace (Jtilde * Jtilde * Gtilde) = g := by rw [hJ2, htrJG]
    have c3 : Matrix.trace (Jtilde * Gtilde * Jtilde) = g := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ2, htrJG]
    have c4 : Matrix.trace (Gtilde * Jtilde * Jtilde) = g := by
      rw [Matrix.mul_assoc, hJ2, Matrix.trace_mul_comm, htrJG]
    have c6 : Matrix.trace (Gtilde * Gtilde * Jtilde) = ∑ i : Fin n, x i * gi i ^ 2 := by
      rw [Matrix.trace_mul_comm (Gtilde * Gtilde) Jtilde, ← Matrix.mul_assoc Jtilde Gtilde Gtilde, htrJG2]
    have c5 : Matrix.trace (Gtilde * Jtilde * Gtilde) = ∑ i : Fin n, x i * gi i ^ 2 := by
      rw [Matrix.trace_mul_comm (Gtilde * Jtilde) Gtilde, ← Matrix.mul_assoc Gtilde Gtilde Jtilde, c6]
    rw [c1, c2, c3, c4, htrJG2, c5, c6]; ring
  have hJK2 : Matrix.trace (Jtilde * Ktildeᵀ * Ktilde) =
      ∑ i : Fin n, x i * (∑ j : Fin n, K i j * x j) ^ 2 := by
    have hKu : ∀ i : Fin n, ∑ j : Fin n, Ktilde i j * u j = u i * ∑ j : Fin n, K i j * x j := fun i => by
      simp only [Ktilde, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by linear_combination (u i * K i j) * hu_sq j
    have h1 : Matrix.trace (Jtilde * Ktildeᵀ * Ktilde) =
        ∑ j : Fin n, (∑ i : Fin n, Ktilde j i * u i) ^ 2 := by
      rw [Matrix.mul_assoc]; unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, Jtilde, Matrix.of_apply, Matrix.transpose_apply]
      calc ∑ i : Fin n, ∑ k : Fin n, (u i * u k) * ∑ j : Fin n, Ktilde j k * Ktilde j i
          = ∑ j : Fin n, (∑ i : Fin n, Ktilde j i * u i) * (∑ k : Fin n, Ktilde j k * u k) := by
              conv_lhs =>
                arg 2; ext i; arg 2; ext k; rw [Finset.mul_sum]
              rw [sum_swap3]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j : Fin n, (∑ i : Fin n, Ktilde j i * u i) ^ 2 :=
              Finset.sum_congr rfl fun j _ => by rw [sq]
    rw [h1]; simp_rw [hKu]
    exact Finset.sum_congr rfl fun i _ => by linear_combination ((∑ j, K i j * x j) ^ 2) * hu_sq i
  have hKx_eq : ∀ i : Fin n, 2 * (∑ j : Fin n, K i j * x j) = (2 * a - 1) + 2 * δ i + gi i := fun i => by
    dsimp [K, G, δ, gi]; rw [Finset.mul_sum]
    have : ∑ j : Fin n, 2 * ((C i j - C j i) / 2 * x j) =
        ∑ j : Fin n, (2 * (C i j * x j) + (1 - C i j - C j i) * x j - x j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hxsum]; ring
  have hδ_sum : 2 * (∑ i : Fin n, x i * δ i) + g = 1 - 2 * a := by
    have hC_quad : 2 * (∑ i : Fin n, ∑ j : Fin n, x i * C i j * x j) = 1 - g := by
      have hsym : ∑ i : Fin n, ∑ j : Fin n, x i * C j i * x j =
          ∑ i : Fin n, ∑ j : Fin n, x i * C i j * x j :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      have hg_exp : g = 1 - 2 * ∑ i : Fin n, ∑ j : Fin n, x i * C i j * x j := by
        dsimp [g, gi, G]
        have : ∀ i : Fin n, x i * ∑ j : Fin n, (1 - C i j - C j i) * x j =
            x i * (∑ j : Fin n, x j) - (∑ j : Fin n, x i * C i j * x j) -
            (∑ j : Fin n, x i * C j i * x j) := fun i => by
          simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
          congr 1
          · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
          · exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [this, Finset.sum_sub_distrib, hxsum, mul_one, hxsum, hsym]; ring
      linarith
    have hδ_exp : ∑ i : Fin n, x i * δ i = (∑ i : Fin n, ∑ j : Fin n, x i * C i j * x j) - a := by
      dsimp [δ]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_mul, hxsum, one_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith [hC_quad, hδ_exp]
  have h4JK2 : 4 * Matrix.trace (Jtilde * Ktildeᵀ * Ktilde) =
      -(2 * a - 1) ^ 2 + (∑ i : Fin n, x i * gi i ^ 2) +
      4 * (∑ i : Fin n, x i * δ i * (gi i + δ i)) := by
    rw [hJK2, Finset.mul_sum]
    have hterm : ∀ i : Fin n, 4 * (x i * (∑ j : Fin n, K i j * x j) ^ 2) =
        x i * ((2 * a - 1) + 2 * δ i + gi i) ^ 2 := fun i => by
      linear_combination x i * (2 * (∑ j, K i j * x j) + ((2 * a - 1) + 2 * δ i + gi i)) * hKx_eq i
    simp_rw [hterm]
    have hexp : ∀ i : Fin n, x i * ((2 * a - 1) + 2 * δ i + gi i) ^ 2 =
        (2 * a - 1) ^ 2 * x i + x i * gi i ^ 2 +
        2 * (2 * a - 1) * (2 * (x i * δ i) + x i * gi i) +
        4 * (x i * δ i * (gi i + δ i)) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hxsum]
    have h2 : ∑ i : Fin n, (2 * (x i * δ i) + x i * gi i) = 1 - 2 * a := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; exact hδ_sum
    rw [h2]; ring
  rw [htr_sim]
  have hsplit : Matrix.trace ((Jtilde - Gtilde) * Ktildeᵀ * Ktilde) =
      Matrix.trace (Jtilde * Ktildeᵀ * Ktilde) - Matrix.trace (Gtilde * Ktildeᵀ * Ktilde) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub]
  rw [hsplit, hJG3] at h8tr; linarith [h8tr, h4JK2]

/-- **Theorem 19: Row-equalized `(G̃, K̃)` identity.** -/
theorem row_equalized_GK_identity {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hxsum : ∑ i : Fin n, x i = 1) (a : ℝ)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, C i j * x j = a) :
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => 1 - C i j - C j i
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (C i j - C j i) / 2
    let u : Fin n → ℝ := fun i => Real.sqrt (x i)
    let Gtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * G * Matrix.diagonal u
    let Ktilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u * K * Matrix.diagonal u
    let gi : Fin n → ℝ := fun i => ∑ j : Fin n, G i j * x j
    let g : ℝ := ∑ i : Fin n, x i * gi i
    g = 1 - 2 * a ∧
    (∀ i : Fin n, 2 * (∑ j : Fin n, K i j * x j) = gi i - g) ∧
    4 * (2 * Matrix.trace ((C * Matrix.diagonal x) ^ 3) - (3 * a - 1) ^ 2) =
      12 * Matrix.trace (Gtilde * Ktildeᵀ * Ktilde) - Matrix.trace (Gtilde ^ 3) + 3 * g * (1 - 2 * g) := by
  intro G K u Gtilde Ktilde gi g
  have hδ0 : ∀ i : Fin n, (∑ j : Fin n, C i j * x j) - a = 0 := fun i => by rw [hrow i, sub_self]
  have hg_eq : g = 1 - 2 * a := by
    have hsym : ∑ i : Fin n, ∑ j : Fin n, x i * C j i * x j =
        ∑ i : Fin n, ∑ j : Fin n, x i * C i j * x j :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    have hC_sum : ∑ i : Fin n, ∑ j : Fin n, x i * C i j * x j = a := by
      have : ∀ i : Fin n, ∑ j : Fin n, x i * C i j * x j = x i * a := fun i => by
        rw [← hrow i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, ← Finset.sum_mul, hxsum, one_mul]
    dsimp [g, gi, G]
    have : ∀ i : Fin n, x i * ∑ j : Fin n, (1 - C i j - C j i) * x j =
        x i * (∑ j : Fin n, x j) - (∑ j : Fin n, x i * C i j * x j) -
        (∑ j : Fin n, x i * C j i * x j) := fun i => by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this, Finset.sum_sub_distrib, hxsum, mul_one, hxsum, hsym, hC_sum]; ring
  have hK_eq : ∀ i : Fin n, 2 * (∑ j : Fin n, K i j * x j) = gi i - g := fun i => by
    dsimp [K, gi, G]; rw [hg_eq, Finset.mul_sum]
    have : ∑ j : Fin n, 2 * ((C i j - C j i) / 2 * x j) =
        ∑ j : Fin n, (2 * (C i j * x j) + (1 - C i j - C j i) * x j - x j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrow i, hxsum]; ring
  have hmain := soft_kernel_GK_trace_identity C x hx hxsum a
  dsimp only at hmain
  refine ⟨hg_eq, hK_eq, ?_⟩
  have hδ_zero_sum : ∑ i : Fin n, x i * (∑ j : Fin n, C i j * x j - a) *
      ((∑ j : Fin n, G i j * x j) + (∑ j : Fin n, C i j * x j - a)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hδ0 i]; ring
  rw [hδ_zero_sum, mul_zero, sub_zero] at hmain
  have hconst : 12 * a * (1 - 2 * a) - 3 * g = 3 * g * (1 - 2 * g) := by rw [hg_eq]; ring
  linarith [hmain, hconst]

/-- **Theorem 20: 3-line Continuum-Tournament Sharp Cubic Theorem.** -/
theorem continuum_tournament_sharp_cubic {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK_skew : Kᵀ = -K) (hK_bdd : ∀ i j, |K i j| ≤ 1 / 2)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hxsum : ∑ i : Fin n, x i = 1)
    (m0 : ℝ) (hm0_nn : 0 ≤ m0) (hm0_lt : m0 < 1 / 6)
    (hmin : ∀ i : Fin n, -m0 ≤ ∑ j : Fin n, K i j * x j) :
    let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => 1 / 2 + K i j
    let a : ℝ := 1 / 2 - m0
    let Kx : Fin n → ℝ := fun i => ∑ j : Fin n, K i j * x j
    2 * Matrix.trace ((C * Matrix.diagonal x) ^ 3) - (3 * a - 1) ^ 2 =
      3 * (m0 - 3 * m0 ^ 2 - ∑ i : Fin n, x i * Kx i ^ 2) ∧
    3 * m0 * (3 * a - 1) ≤ 2 * Matrix.trace ((C * Matrix.diagonal x) ^ 3) - (3 * a - 1) ^ 2 ∧
    0 ≤ 2 * Matrix.trace ((C * Matrix.diagonal x) ^ 3) - (3 * a - 1) ^ 2 := by
  intro C a Kx
  have hK_ji : ∀ i j, K j i = -K i j := fun i j => by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hK_skew
    simpa using this
  have hG0 : (Matrix.of fun i j => 1 - C i j - C j i) = (0 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp [C, hK_ji i j]; ring
  have hmain := soft_kernel_GK_trace_identity C x hx hxsum a
  dsimp only at hmain
  rw [hG0] at hmain
  have hzero_mul : ∀ (i : Fin n), ∑ j : Fin n, (0 : Matrix (Fin n) (Fin n) ℝ) i j * x j = 0 :=
    fun _ => by simp
  simp only [Matrix.zero_mul, zero_pow (by decide : 3 ≠ 0),
    Matrix.trace_zero, mul_zero, zero_add, sub_zero, hzero_mul] at hmain
  have hδ_eq : ∀ i, (∑ j : Fin n, C i j * x j) - a = Kx i + m0 := fun i => by
    dsimp [C, a, Kx]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hxsum, mul_one]; ring
  have hKx_mean : ∑ i : Fin n, x i * Kx i = 0 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, x i * K i j * x j =
        -(∑ i : Fin n, ∑ j : Fin n, x i * K i j * x j) :=
      calc ∑ i : Fin n, ∑ j : Fin n, x i * K i j * x j
          = ∑ i : Fin n, ∑ j : Fin n, -(x j * K j i * x i) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [hK_ji i j]; ring
        _ = -(∑ i : Fin n, ∑ j : Fin n, x j * K j i * x i) := by
              simp_rw [Finset.sum_neg_distrib]
        _ = -(∑ j : Fin n, ∑ i : Fin n, x j * K j i * x i) := by rw [Finset.sum_comm]
    have heq : ∑ i : Fin n, x i * Kx i = ∑ i : Fin n, ∑ j : Fin n, x i * K i j * x j :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [Kx]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith [h1, heq]
  have hmain_simp : 4 * (2 * Matrix.trace ((C * Matrix.diagonal x) ^ 3) - (3 * a - 1) ^ 2) =
      12 * a * (1 - 2 * a) - 12 * ∑ i : Fin n, x i * ((∑ j : Fin n, C i j * x j) - a) ^ 2 := by
    simp only [Finset.sum_const_zero, mul_zero, sub_zero] at hmain
    have : ∑ i : Fin n, x i * ((∑ j : Fin n, C i j * x j) - a) *
        ((∑ j : Fin n, C i j * x j) - a) =
        ∑ i : Fin n, x i * ((∑ j : Fin n, C i j * x j) - a) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by ring
    linarith [hmain, this]
  have hδ_sq : ∑ i : Fin n, x i * ((∑ j : Fin n, C i j * x j) - a) ^ 2 =
      (∑ i : Fin n, x i * Kx i ^ 2) + m0 ^ 2 := by
    simp_rw [hδ_eq]
    have : ∀ i, x i * (Kx i + m0) ^ 2 =
        x i * Kx i ^ 2 + 2 * m0 * (x i * Kx i) + m0 ^ 2 * x i := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hKx_mean, hxsum]; ring
  have hid : 2 * Matrix.trace ((C * Matrix.diagonal x) ^ 3) - (3 * a - 1) ^ 2 =
      3 * (m0 - 3 * m0 ^ 2 - ∑ i : Fin n, x i * Kx i ^ 2) := by
    rw [hδ_sq] at hmain_simp
    have ha_val : 12 * a * (1 - 2 * a) = 24 * m0 * (1 / 2 - m0) := by dsimp [a]; ring
    linarith [hmain_simp, ha_val]
  have hvar : ∑ i : Fin n, x i * Kx i ^ 2 ≤ m0 / 2 := by
    have hhi : ∀ i : Fin n, Kx i ≤ 1 / 2 := fun i =>
      calc ∑ j : Fin n, K i j * x j
          ≤ ∑ j : Fin n, (1 / 2 : ℝ) * x j :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right ((abs_le.mp (hK_bdd i j)).2) (hx j)
        _ = 1 / 2 := by rw [← Finset.mul_sum, hxsum, mul_one]
    have hbd : 0 ≤ ∑ i : Fin n, x i * ((1 / 2 - Kx i) * (Kx i + m0)) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hx i) (mul_nonneg (sub_nonneg.mpr (hhi i)) (by linarith [hmin i]))
    have hexp : ∑ i : Fin n, x i * ((1 / 2 - Kx i) * (Kx i + m0)) =
        (m0 / 2) * (∑ i : Fin n, x i) + (1 / 2 - m0) * (∑ i : Fin n, x i * Kx i) -
        ∑ i : Fin n, x i * Kx i ^ 2 := by
      have : ∀ i : Fin n, x i * ((1 / 2 - Kx i) * (Kx i + m0)) =
          (m0 / 2) * x i + (1 / 2 - m0) * (x i * Kx i) - x i * Kx i ^ 2 := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hxsum, hKx_mean] at hbd; linarith
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]; dsimp [a]; linarith [hvar]
  · have hpos : 0 ≤ 3 * m0 * (3 * a - 1) := mul_nonneg (by linarith) (by dsimp [a]; linarith)
    rw [hid]; dsimp [a] at hpos ⊢; linarith [hvar, hpos]

end DATG.Batch9.SharpCubic
